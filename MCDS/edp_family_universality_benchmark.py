"""Exploratory clamped Galerkin comparison, not a proof of PDE universality.

The three models use the same forced equilibrium u0=x²(1-x)².  The
parabolic parameter nu multiplies -u_xx and is not an inertial viscosity.
"""

import argparse
import json
import platform
from pathlib import Path

import numpy as np
import scipy
from scipy.integrate import solve_ivp, trapezoid
from scipy.linalg import eig, eigvals, solve
from scipy.optimize import brentq, root
from scipy.special import xlogy

import edp079_capture_analysis as capture
import edp079_hopf_branch as hopf
import edp079_reentrant_limit_cycle as reference


class Comparison:
    """Finite clamped-mode discretization of the three weak equations."""

    def __init__(self, data, kappa=6500.0, epsilon=13.0, c=1.0, gamma=1.0):
        self.x, self.weights, self.phi, self.slope, self.curve = data
        self.kappa, self.epsilon, self.c, self.gamma = kappa, epsilon, c, gamma
        self.mass = (self.phi * self.weights) @ self.phi.T
        self.gradient = (self.slope * self.weights) @ self.slope.T
        self.transport = (self.phi * self.weights) @ self.slope.T
        self.bending = epsilon * (self.curve * self.weights) @ self.curve.T
        self.u0 = self.x**2 * (1 - self.x)**2
        self.p0 = 2 * self.x * (1 - self.x) * (1 - 2 * self.x)
        self.w0 = 2 * (1 - 6 * self.x + 6 * self.x**2)
        self.g0 = self.slope @ (self.weights * self.p0)
        self.p0_sq = float(self.weights @ self.p0**2)
        if not all(np.isfinite(v) for v in (kappa, epsilon, c, gamma)):
            raise ValueError("Model parameters must be finite")
        if epsilon <= 0 or c < 0 or gamma < 0:
            raise ValueError("Require epsilon > 0, c >= 0 and gamma >= 0")
        if np.linalg.norm(self.transport + self.transport.T, ord=np.inf) > 1e-8:
            raise ArithmeticError("Transport quadrature is not antisymmetric")
        for matrix in (self.mass, self.bending):
            if np.linalg.eigvalsh(matrix)[0] <= 0:
                raise ArithmeticError("Mass and bending matrices must be positive definite")
            diag = np.diag(np.diag(matrix))
            if not np.allclose(matrix, diag, rtol=0, atol=1e-8 * np.max(np.diag(matrix))):
                raise ArithmeticError("Diagnostics require a diagonal clamped modal basis")

    def force(self, family, q):
        if family == "A":
            data = (self.x, self.weights, self.slope, self.curve)
            return self.c * reference.nonlinear_force(q, *data)
        if family == "B":
            p = self.p0 + q @ self.slope
            g = self.slope @ (self.weights * p)
            return self.c * (float(self.weights @ p**2) * g - self.p0_sq * self.g0)
        if family == "C":
            u = self.u0 + q @ self.phi
            return self.c * (self.phi @ (self.weights * (u**3 - self.u0**3)))
        raise ValueError(f"Unknown family: {family}")

    def tangent(self, family, q):
        if family == "A":
            return self.c * reference.nonlinear_jacobian(
                q, self.x, self.weights, self.slope, self.curve)
        if family == "B":
            p = self.p0 + q @ self.slope
            g = self.slope @ (self.weights * p)
            return self.c * (float(self.weights @ p**2) * self.gradient + 2 * np.outer(g, g))
        if family == "C":
            u = self.u0 + q @ self.phi
            return 3 * self.c * (self.phi * (self.weights * u**2)) @ self.phi.T
        raise ValueError(f"Unknown family: {family}")

    def generator(self, family, nu):
        if not np.isfinite(nu) or nu < 0:
            raise ValueError("nu must be finite and nonnegative")
        n = len(self.mass)
        stiffness = self.bending + self.kappa * self.transport + self.tangent(family, np.zeros(n))
        if family == "C":
            return -solve(self.mass, stiffness + nu * self.gradient, assume_a="pos")
        if family not in ("A", "B"):
            raise ValueError(f"Unknown family: {family}")
        damping = self.gamma * self.mass + nu * self.gradient
        return np.block([[np.zeros_like(self.mass), np.eye(n)],
                         [-solve(self.mass, stiffness, assume_a="pos"),
                          -solve(self.mass, damping, assume_a="pos")]])

    def rhs(self, family, nu, state):
        n = len(self.mass)
        q = state[:n]
        elastic = self.bending @ q
        transport = self.kappa * (self.transport @ q)
        nonlinear = self.force(family, q)
        if family == "C":
            return solve(self.mass, -elastic - transport - nu * (self.gradient @ q) - nonlinear,
                         assume_a="pos")
        if family not in ("A", "B"):
            raise ValueError(f"Unknown family: {family}")
        v = state[n:]
        damping = (self.gamma * self.mass + nu * self.gradient) @ v
        return np.r_[v, solve(self.mass, -elastic - transport - nonlinear - damping,
                              assume_a="pos")]

    def jacobian(self, family, nu, state):
        n = len(self.mass)
        stiffness = self.bending + self.kappa * self.transport + self.tangent(family, state[:n])
        if family == "C":
            return -solve(self.mass, stiffness + nu * self.gradient, assume_a="pos")
        if family not in ("A", "B"):
            raise ValueError(f"Unknown family: {family}")
        return np.block([[np.zeros_like(self.mass), np.eye(n)],
                         [-solve(self.mass, stiffness, assume_a="pos"),
                          -solve(self.mass, self.gamma * self.mass + nu * self.gradient,
                                 assume_a="pos")]])

    def abscissa(self, family, nu):
        values = eigvals(self.generator(family, nu))
        if not np.all(np.isfinite(values)):
            raise ArithmeticError("Non-finite eigenvalue")
        return float(np.max(values.real))


def spectral_window(model, family, grid, tolerance=1e-7):
    """Report only sign changes resolved by the supplied grid."""
    grid = np.asarray(grid, dtype=float)
    if (grid.ndim != 1 or len(grid) < 2 or not np.all(np.isfinite(grid))
            or grid[0] < 0 or np.any(np.diff(grid) <= 0)):
        raise ValueError("Viscosity grid must be finite, nonnegative and strictly increasing")
    rates = np.array([model.abscissa(family, nu) for nu in grid])
    signs = np.where(rates > tolerance, 1, np.where(rates < -tolerance, -1, 0))
    resolved = np.flatnonzero(signs)
    transitions = []
    for i, j in zip(resolved[:-1], resolved[1:]):
        if signs[i] != signs[j]:
            root = brentq(lambda nu: model.abscissa(family, nu), grid[i], grid[j], xtol=1e-9)
            transitions.append({"nu": float(root), "from": int(signs[i]), "to": int(signs[j])})
    reentrant = any(a["from"] == -1 and a["to"] == 1
                    and b["from"] == 1 and b["to"] == -1
                    for a, b in zip(transitions[:-1], transitions[1:]))
    return {"viscosities": grid.tolist(), "abscissas": rates.tolist(),
            "sign_tolerance": tolerance, "transitions": transitions,
            "reentrant_detected": reentrant,
            "unresolved_samples": int(np.count_nonzero(signs == 0))}


def modal_diagnostics(model, q, floor_ratio=1e-14):
    """Bending-energy modal probabilities, same displacement observable for all."""
    energy = 0.5 * np.diag(model.bending)[:, None] * q**2
    total = energy.sum(axis=0)
    peak = float(np.max(total))
    if not np.isfinite(peak) or peak <= 0:
        raise ValueError("Initial and sampled bending energies must not all vanish")
    valid = np.isfinite(total) & (total > floor_ratio * peak)
    p = energy[:, valid] / total[valid]
    dim = 1 / np.sum(p**2, axis=0)
    entropy = -np.sum(xlogy(p, p), axis=0)
    return total, valid, dim, entropy


def trajectory(model, family, nu, duration, amplitude, sample_step, rtol):
    if not all(np.isfinite(v) and v > 0 for v in (duration, amplitude, sample_step, rtol)):
        raise ValueError("duration, amplitude, sample step and rtol must be positive and finite")
    n = len(model.mass)
    linear_values = eigvals(model.generator(family, nu))
    max_frequency = float(np.max(np.abs(linear_values.imag)) / (2 * np.pi))
    if max_frequency * sample_step >= 0.5:
        raise ValueError("Sample step does not resolve the linearized Nyquist frequency")
    q0 = np.zeros(n)
    q0[0] = amplitude / np.max(np.abs(model.phi[0]))
    initial = q0 if family == "C" else np.r_[q0, np.zeros(n)]
    times = np.linspace(0, duration, int(np.ceil(duration / sample_step)) + 1)
    decay_scale = float(np.max(np.maximum(-linear_values.real, 0)))
    if decay_scale > 0:
        slow_decay = float(-np.max(linear_values.real))
        fast_end = min(duration, 30 / (slow_decay if slow_decay > 0 else decay_scale))
        fast_start = min(fast_end, 0.001 / decay_scale)
        times = np.unique(np.r_[times, np.geomspace(fast_start, fast_end, 1000)])
    result = solve_ivp(lambda _, y: model.rhs(family, nu, y), (0, duration), initial,
                       jac=lambda _, y: model.jacobian(family, nu, y), method="Radau",
                       t_eval=times, rtol=rtol, atol=rtol * 1e-6)
    if not result.success or not np.all(np.isfinite(result.y)):
        raise RuntimeError(f"Integration failed for family {family}: {result.message}")
    q = result.y[:n]
    total, valid, dim, entropy = modal_diagnostics(model, q)
    tail_start = times[-1] * 0.75
    tail = times >= tail_start
    valid_tail = valid & tail
    metrics = {"valid_samples": int(valid.sum()), "total_samples": len(times),
               "tail_valid_fraction": float(valid_tail.sum() / tail.sum()),
               "tail_mean_effective_dimension": None, "tail_mean_entropy": None,
               "initial_bending_energy": float(total[0]),
               "final_bending_energy": float(total[-1])}
    if np.all(valid[tail]) and valid_tail.sum() >= 2:
        means = capture.tail_means(times[valid], (dim, entropy), 0.25)
        metrics["tail_mean_effective_dimension"] = float(means[0])
        metrics["tail_mean_entropy"] = float(means[1])
        if family in ("A", "B"):
            total_dim, total_entropy, _ = capture.modal_diagnostics(
                result.y[:, valid], model.mass, model.bending,
                model.gamma * model.mass + nu * model.gradient)
            total_means = capture.tail_means(times[valid], (total_dim, total_entropy), 0.25)
            metrics["tail_mean_total_energy_dimension"] = float(total_means[0])
            metrics["tail_mean_total_energy_entropy"] = float(total_means[1])
    effective_series = [None] * len(times)
    entropy_series = [None] * len(times)
    for index, dimension, value in zip(np.flatnonzero(valid), dim, entropy):
        effective_series[index] = float(dimension)
        entropy_series[index] = float(value)
    metrics["times"] = times.tolist()
    metrics["effective_dimension"] = effective_series
    metrics["entropy"] = entropy_series
    metrics["bending_energy"] = total.tolist()
    # Instantaneous chain-rule identity, with separate physical contributions.
    residuals = []
    powers = []
    modal_powers = []
    for state in result.y.T:
        q = state[:n]
        dq = model.rhs(family, nu, state)
        if family == "C":
            gradient = model.bending @ q
            components = [-model.bending @ q, -nu * model.gradient @ q,
                          -model.kappa * model.transport @ q, -model.force(family, q)]
            mode_terms = np.array([gradient * solve(model.mass, f, assume_a="pos")
                                   for f in components])
            rate = float(gradient @ dq)
        else:
            v = state[n:]
            mode_terms = np.array([np.zeros(n),
                                   -v * ((model.gamma * model.mass + nu * model.gradient) @ v),
                                   -model.kappa * v * (model.transport @ q),
                                   -v * model.force(family, q)])
            rate = float((model.bending @ q) @ v + (model.mass @ v) @ dq[n:])
        terms = mode_terms.sum(axis=1)
        residuals.append(abs(rate - sum(terms)) / max(1.0, abs(rate), sum(map(abs, terms))))
        powers.append(terms)
        modal_powers.append(mode_terms)
    powers = np.asarray(powers)
    modal_powers = np.asarray(modal_powers)
    metrics["power_labels"] = ["bending_decay_C_only", "damping_or_diffusion",
                               "transport_work", "nonlinear_work"]
    metrics["max_relative_power_balance_residual"] = float(max(residuals))
    metrics["tail_mean_powers"] = (capture.tail_means(times, powers.T, 0.25).tolist()
                                   if np.all(valid[tail]) else None)
    elastic = 0.5 * np.einsum("it,ij,jt->t", result.y[:n], model.bending, result.y[:n])
    kinetic = (np.zeros(len(times)) if family == "C" else
               0.5 * np.einsum("it,ij,jt->t", result.y[n:], model.mass, result.y[n:]))
    energy_change = float((elastic + kinetic)[-1] - (elastic + kinetic)[0])
    integrated = trapezoid(powers, times, axis=0)
    residual = float(energy_change - np.sum(integrated))
    scale = max(abs(energy_change), float(np.sum(np.abs(integrated))), np.finfo(float).tiny)
    metrics["energy_change"] = energy_change
    metrics["integrated_powers"] = integrated.tolist()
    metrics["integrated_modal_powers"] = trapezoid(modal_powers, times, axis=0).tolist()
    metrics["integrated_balance_relative_residual"] = abs(residual) / scale
    metrics["nfev"] = int(result.nfev)
    metrics["spectral_abscissa"] = model.abscissa(family, nu)
    metrics["max_linear_frequency"] = max_frequency
    return metrics


def harmonic_branch(model, family, threshold, amplitudes, harmonics=3):
    """Finite-dimensional harmonic balance; residuals do not certify a stable orbit."""
    if family not in ("A", "B"):
        raise ValueError("Harmonic continuation is only implemented for A and B")
    amplitudes = np.asarray(amplitudes, dtype=float)
    if (harmonics < 1 or amplitudes.ndim != 1 or len(amplitudes) < 2
            or not np.all(np.isfinite(amplitudes)) or np.any(amplitudes <= 0)
            or len(np.unique(amplitudes)) != len(amplitudes)):
        raise ValueError("At least two distinct positive amplitudes and one harmonic are required")
    n = len(model.mass)
    values, vectors = eig(model.generator(family, threshold))
    idx = np.argmax(values.real)
    omega = float(abs(values[idx].imag))
    vector = vectors[:n, idx] if values[idx].imag >= 0 else vectors[:n, idx].conj()
    probe_index = int(np.argmin(abs(model.x - 0.37)))
    probe = model.phi[:, probe_index]
    observation = probe @ vector
    if omega <= 0 or abs(observation) < 1e-10 or abs(values[idx].real) > 1e-6:
        raise ArithmeticError("Crossing is not a resolved oscillatory eigenmode")
    vector /= observation
    phase_count = 8 * harmonics + 1
    phase = 2 * np.pi * np.arange(phase_count) / phase_count
    scale = np.maximum(np.abs(np.diag(model.bending + model.tangent(family, np.zeros(n)))), 1)
    linear = model.bending + model.kappa * model.transport
    rows = []
    previous = None

    def fourier_forces(coefficients):
        samples = hopf.reconstruct(coefficients, phase)
        return np.fft.rfft(np.array([model.force(family, q) for q in samples]), axis=0) / phase_count

    def residual(coefficients, frequency, nu):
        modes = fourier_forces(coefficients)
        damping = model.gamma * model.mass + nu * model.gradient
        out = np.empty_like(coefficients)
        out[0] = linear @ coefficients[0] + modes[0].real
        for k in range(1, harmonics + 1):
            dynamic = linear - (k * frequency)**2 * model.mass
            cosine, sine = coefficients[k], coefficients[harmonics + k]
            out[k] = dynamic @ cosine + k * frequency * damping @ sine + 2 * modes[k].real
            out[harmonics + k] = (dynamic @ sine - k * frequency * damping @ cosine
                                   - 2 * modes[k].imag)
        return out, modes

    for amplitude in amplitudes:
        coefficients = np.zeros((2 * harmonics + 1, n))
        if previous is None:
            coefficients[1] = amplitude * vector.real
            coefficients[harmonics + 1] = -amplitude * vector.imag
            initial_nu, initial_omega = threshold, omega
        else:
            coefficients = previous["coefficients"] * (amplitude / previous["amplitude"])
            initial_nu, initial_omega = previous["nu"], previous["omega"]

        def equations(z):
            coeff = z[:-2].reshape(2 * harmonics + 1, n)
            result, _ = residual(coeff, z[-2], z[-1])
            return np.r_[(result / scale).ravel(), probe @ coeff[1] - amplitude,
                         probe @ coeff[harmonics + 1]]

        solution = root(equations, np.r_[coefficients.ravel(), initial_omega, initial_nu],
                        tol=1e-10)
        error = float(np.max(np.abs(equations(solution.x))))
        if not solution.success or error > 1e-9:
            raise RuntimeError(f"{family} harmonic balance failed at {amplitude}: "
                               f"{solution.message}; residual={error}")
        coefficients = solution.x[:-2].reshape(2 * harmonics + 1, n)
        omega, nu = solution.x[-2:]
        delta = float(nu - threshold)
        if omega <= 0 or abs(delta) < 1e-12:
            raise ArithmeticError("Unresolved branch shift or nonpositive frequency")
        _, forces = residual(coefficients, omega, nu)
        omitted = forces[harmonics + 1:3 * harmonics + 1] / scale
        defect = float(np.sqrt(2 * np.sum(np.abs(omitted)**2)) / amplitude)
        phases = np.linspace(0, 2 * np.pi, 4097)
        measured = float(np.ptp(hopf.reconstruct(coefficients, phases) @ probe) / 2)
        rows.append({"amplitude": measured, "prescribed_amplitude": float(amplitude),
                     "nu": float(nu), "omega": float(omega), "delta_nu": delta,
                     "scaled_retained_residual": error,
                     "scaled_omitted_rms_relative_to_amplitude": defect})
        previous = {"coefficients": coefficients, "nu": nu, "omega": omega,
                    "amplitude": amplitude}
    exponent, intercept = np.polyfit(np.log(np.abs([x["delta_nu"] for x in rows])),
                                     np.log([x["amplitude"] for x in rows]), 1)
    return {"threshold": float(threshold), "harmonics": harmonics, "samples": rows,
            "loglog_exponent": float(exponent), "loglog_prefactor": float(np.exp(intercept)),
            "note": "Numerical harmonic-balance branch; stability and PDE limit not certified"}


def strong_comparison(model, grid, duration, amplitude, sample_step, rtol):
    """Sample each detected reentrant interval and both local oscillatory branches."""
    fractions = (0.02, 0.25, 0.5, 0.75, 0.98)
    result = {}
    for family in ("A", "B"):
        window = spectral_window(model, family, grid)
        transitions = window["transitions"]
        pairs = [(a, b) for a, b in zip(transitions[:-1], transitions[1:])
                 if a["from"] == -1 and a["to"] == 1
                 and b["from"] == 1 and b["to"] == -1]
        if len(pairs) != 1:
            raise ValueError(f"{family}: expected exactly one resolved reentrant window")
        lower, upper = (p["nu"] for p in pairs[0])
        trajectories = []
        for fraction in fractions:
            nu = lower + fraction * (upper - lower)
            trajectories.append({"fraction": fraction, "nu": nu,
                                 "diagnostics": trajectory(model, family, nu, duration,
                                                           amplitude, sample_step, rtol)})
        result[family] = {
            "window": window, "trajectories": trajectories,
            "branches": {name: harmonic_branch(model, family, threshold, [0.02, 0.04, 0.08, 0.12])
                         for name, threshold in (("lower", lower), ("upper", upper))},
        }
    return result


def upper_window_convergence(mode_counts=(4, 6, 8), fractions=(0.75, 0.98),
                             durations=(1.0, 2.0, 4.0),
                             sample_steps=(0.0005, 0.00025), quadrature=80,
                             precision=50, kappa=6500.0, amplitude=0.005,
                             rtol=1e-7):
    """Compare upper-window transient tails across modes, duration and output step."""
    mode_counts = tuple(mode_counts)
    fractions = tuple(fractions)
    durations = tuple(durations)
    sample_steps = tuple(sample_steps)
    if (not mode_counts or any(n < 2 for n in mode_counts)
            or len(set(mode_counts)) != len(mode_counts)):
        raise ValueError("Mode counts must be distinct integers of at least two")
    if not fractions or any(not np.isfinite(x) or not 0 < x < 1 for x in fractions):
        raise ValueError("Window fractions must lie strictly between zero and one")
    if (len(durations) < 2 or any(not np.isfinite(x) or x <= 0 for x in durations)
            or len(set(durations)) != len(durations)):
        raise ValueError("Durations must be distinct positive finite values")
    if (len(sample_steps) < 2 or any(not np.isfinite(x) or x <= 0 for x in sample_steps)
            or len(set(sample_steps)) != len(sample_steps)):
        raise ValueError("Sample steps must be distinct positive finite values")

    grid = np.linspace(0, 5, 101)
    results = {}
    for n in mode_counts:
        order = max(quadrature, 10 * n)
        data = reference.modal_data(n, order=order, dps=precision)
        model = Comparison(data, kappa=kappa)
        for family in ("A", "B"):
            window = spectral_window(model, family, grid)
            pairs = [(lower, upper)
                     for lower, upper in zip(window["transitions"][:-1],
                                              window["transitions"][1:])
                     if lower["from"] == -1 and lower["to"] == 1
                     and upper["from"] == 1 and upper["to"] == -1]
            if len(pairs) != 1:
                raise ValueError(f"{family}, N={n}: expected one resolved reentrant window")
            lower, upper = (edge["nu"] for edge in pairs[0])
            for fraction in fractions:
                nu = lower + fraction * (upper - lower)
                key = f"{family}_N{n}_f{fraction:g}"
                runs = []
                for duration in durations:
                    for sample_step in sample_steps:
                        metrics = trajectory(model, family, nu, duration, amplitude,
                                             sample_step, rtol)
                        runs.append({
                            "duration": float(duration),
                            "sample_step": float(sample_step),
                            "tail_mean_effective_dimension":
                                metrics.get("tail_mean_total_energy_dimension"),
                            "tail_mean_entropy":
                                metrics.get("tail_mean_total_energy_entropy"),
                            "tail_mean_bending_dimension":
                                metrics["tail_mean_effective_dimension"],
                            "tail_mean_bending_entropy":
                                metrics["tail_mean_entropy"],
                            "tail_valid_fraction": metrics["tail_valid_fraction"],
                            "bending_energy_final_to_initial":
                                metrics["final_bending_energy"] /
                                metrics["initial_bending_energy"],
                            "integrated_balance_relative_residual":
                                metrics["integrated_balance_relative_residual"],
                            "nfev": metrics["nfev"],
                        })
                results[key] = {
                    "family": family, "modes": n, "fraction": float(fraction),
                    "nu": float(nu), "window": [float(lower), float(upper)],
                    "quadrature_order": order, "runs": runs,
                }

    sensitivity = {}
    for key, case in results.items():
        by_pair = {(run["duration"], run["sample_step"]): run for run in case["runs"]}
        longest = max(durations)
        coarse_step, fine_step = max(sample_steps), min(sample_steps)
        coarse = by_pair[(longest, coarse_step)]
        fine = by_pair[(longest, fine_step)]
        first_duration = min(durations)
        long_duration = by_pair[(longest, fine_step)]
        short_duration = by_pair[(first_duration, fine_step)]
        sensitivity[key] = {
            "resolution_comparison_duration": float(longest),
            "coarse_sample_step": float(coarse_step),
            "fine_sample_step": float(fine_step),
            "absolute_resolution_delta_D_eff": (
                abs(coarse["tail_mean_effective_dimension"] -
                    fine["tail_mean_effective_dimension"])
                if coarse["tail_mean_effective_dimension"] is not None
                and fine["tail_mean_effective_dimension"] is not None else None),
            "absolute_resolution_delta_entropy": (
                abs(coarse["tail_mean_entropy"] - fine["tail_mean_entropy"])
                if coarse["tail_mean_entropy"] is not None
                and fine["tail_mean_entropy"] is not None else None),
            "duration_comparison_sample_step": float(fine_step),
            "short_duration": float(first_duration),
            "long_duration": float(longest),
            "absolute_duration_delta_D_eff": (
                abs(short_duration["tail_mean_effective_dimension"] -
                    long_duration["tail_mean_effective_dimension"])
                if short_duration["tail_mean_effective_dimension"] is not None
                and long_duration["tail_mean_effective_dimension"] is not None else None),
            "absolute_duration_delta_entropy": (
                abs(short_duration["tail_mean_entropy"] - long_duration["tail_mean_entropy"])
                if short_duration["tail_mean_entropy"] is not None
                and long_duration["tail_mean_entropy"] is not None else None),
        }
    return {
        "status": "exploratory finite-dimensional transient comparison; not an asymptotic proof",
        "parameters": {
            "kappa": kappa, "mode_counts": list(mode_counts), "fractions": list(fractions),
            "durations": list(durations), "sample_steps": list(sample_steps),
            "amplitude": amplitude, "rtol": rtol, "precision": precision,
            "requested_quadrature_order": quadrature,
            "observable": "total diagonal modal energy: mass kinetic plus bending",
            "tail": "last quarter of [0,T]",
        },
        "results": results,
        "sensitivity": sensitivity,
    }


def fit_delta_two_edge_points(points):
    """Fit Δ₂ against threshold distance using only validated stationary points."""
    fit = {
        "validated_point_count": len(points),
        "linear_fit_available": len(points) >= 3,
        "fractions": [point["fraction"] for point in points],
        "distance_to_threshold": [point["distance"] for point in points],
        "validated_delta_two": [point["delta_two"] for point in points],
        "slope": None,
        "intercept": None,
        "r_squared": None,
        "fitted_delta_two": [],
        "residuals": [],
    }
    if len(points) >= 3:
        distances = np.asarray(fit["distance_to_threshold"])
        excesses = np.asarray(fit["validated_delta_two"])
        slope, intercept = np.polyfit(distances, excesses, 1)
        fitted = slope * distances + intercept
        residual_sum = float(np.sum((excesses - fitted) ** 2))
        total_sum = float(np.sum((excesses - np.mean(excesses)) ** 2))
        fit.update({
            "slope": float(slope),
            "intercept": float(intercept),
            "r_squared": (float(1 - residual_sum / total_sum)
                          if total_sum > 0 else None),
            "fitted_delta_two": fitted.tolist(),
            "residuals": (excesses - fitted).tolist(),
        })
    return fit


def bifurcation_edge_stationarity(mode_counts=(6, 8), fractions=(0.5, 0.9, 0.95, 0.98, 0.99),
                                  durations=(4.0, 8.0, 16.0), sample_step=0.001,
                                  quadrature=80, precision=50, kappa=6500.0,
                                  amplitude=0.005, rtol=1e-7,
                                  stationarity_tolerance=0.001):
    """Test late-tail stationarity and edge-mode condensation for families A/B."""
    mode_counts = tuple(mode_counts)
    fractions = tuple(fractions)
    durations = tuple(durations)
    if (not mode_counts or any(n < 2 for n in mode_counts)
            or len(set(mode_counts)) != len(mode_counts)):
        raise ValueError("Mode counts must be distinct integers of at least two")
    if not fractions or any(not np.isfinite(x) or not 0 < x < 1 for x in fractions):
        raise ValueError("Window fractions must lie strictly between zero and one")
    if (len(durations) < 3 or any(not np.isfinite(x) or x <= 0 for x in durations)
            or any(a >= b for a, b in zip(durations[:-1], durations[1:]))):
        raise ValueError("At least three strictly increasing positive durations are required")
    if (not np.isfinite(sample_step) or sample_step <= 0
            or not np.isfinite(stationarity_tolerance) or stationarity_tolerance <= 0):
        raise ValueError("Sample step and stationarity tolerance must be positive and finite")

    grid = np.linspace(0, 5, 101)
    cases = {}
    for n in mode_counts:
        order = max(quadrature, 10 * n)
        model = Comparison(reference.modal_data(n, order=order, dps=precision), kappa=kappa)
        for family in ("A", "B"):
            window = spectral_window(model, family, grid)
            pairs = [(lower, upper)
                     for lower, upper in zip(window["transitions"][:-1],
                                              window["transitions"][1:])
                     if lower["from"] == -1 and lower["to"] == 1
                     and upper["from"] == 1 and upper["to"] == -1]
            if len(pairs) != 1:
                raise ValueError(f"{family}, N={n}: expected one resolved reentrant window")
            lower, upper = (edge["nu"] for edge in pairs[0])
            for fraction in fractions:
                nu = lower + fraction * (upper - lower)
                key = f"{family}_N{n}_f{fraction:g}"
                runs = []
                for duration in durations:
                    metrics = trajectory(model, family, nu, duration, amplitude,
                                         sample_step, rtol)
                    runs.append({
                        "duration": float(duration),
                        "tail_mean_D_eff": metrics.get("tail_mean_total_energy_dimension"),
                        "tail_delta_two": (
                            metrics["tail_mean_total_energy_dimension"] - 2
                            if metrics.get("tail_mean_total_energy_dimension") is not None
                            else None),
                        "tail_mean_entropy": metrics.get("tail_mean_total_energy_entropy"),
                        "tail_valid_fraction": metrics["tail_valid_fraction"],
                        "bending_energy_final_to_initial":
                            metrics["final_bending_energy"] /
                            metrics["initial_bending_energy"],
                        "integrated_balance_relative_residual":
                            metrics["integrated_balance_relative_residual"],
                        "nfev": metrics["nfev"],
                    })
                deltas = []
                for previous, current in zip(runs[:-1], runs[1:]):
                    deltas.append({
                        "from_duration": previous["duration"],
                        "to_duration": current["duration"],
                        "absolute_delta_D_eff": (
                            abs(current["tail_mean_D_eff"] - previous["tail_mean_D_eff"])
                            if current["tail_mean_D_eff"] is not None
                            and previous["tail_mean_D_eff"] is not None else None),
                        "absolute_delta_entropy": (
                            abs(current["tail_mean_entropy"] - previous["tail_mean_entropy"])
                            if current["tail_mean_entropy"] is not None
                            and previous["tail_mean_entropy"] is not None else None),
                    })
                stationary = (
                    len(deltas) >= 2
                    and all(delta["absolute_delta_D_eff"] is not None
                            and delta["absolute_delta_entropy"] is not None
                            and delta["absolute_delta_D_eff"] <= stationarity_tolerance
                            and delta["absolute_delta_entropy"] <= stationarity_tolerance
                            for delta in deltas[-2:])
                    and all(run["tail_valid_fraction"] == 1.0 for run in runs[-3:])
                )
                cases[key] = {
                    "family": family, "modes": n, "fraction": float(fraction),
                    "nu": float(nu), "upper_threshold": float(upper),
                    "distance_to_upper_threshold": float(upper - nu),
                    "window": [float(lower), float(upper)],
                    "runs": runs, "successive_duration_deltas": deltas,
                    "stationarity_tolerance_D_eff_entropy": stationarity_tolerance,
                    "stationarity_validated": bool(stationary),
                    "validated_D_eff": runs[-1]["tail_mean_D_eff"] if stationary else None,
                    "validated_delta_two": runs[-1]["tail_delta_two"] if stationary else None,
                    "validated_entropy": runs[-1]["tail_mean_entropy"] if stationary else None,
                }

    excess_fits = {}
    for n in mode_counts:
        for family in ("A", "B"):
            validated = [
                {
                    "fraction": float(fraction),
                    "distance": cases[f"{family}_N{n}_f{fraction:g}"][
                        "distance_to_upper_threshold"],
                    "delta_two": cases[f"{family}_N{n}_f{fraction:g}"][
                        "validated_delta_two"],
                }
                for fraction in fractions
                if cases[f"{family}_N{n}_f{fraction:g}"]["stationarity_validated"]
            ]
            excess_fits[f"{family}_N{n}"] = fit_delta_two_edge_points(validated)

    paired_gaps = {}
    for n in mode_counts:
        for fraction in fractions:
            a = cases[f"A_N{n}_f{fraction:g}"]
            b = cases[f"B_N{n}_f{fraction:g}"]
            a_last, b_last = a["runs"][-1], b["runs"][-1]
            paired_gaps[f"N{n}_f{fraction:g}"] = {
                "nu_A": a["nu"], "nu_B": b["nu"],
                "absolute_D_eff_gap_at_max_duration": (
                    abs(a_last["tail_mean_D_eff"] - b_last["tail_mean_D_eff"])
                    if a_last["tail_mean_D_eff"] is not None
                    and b_last["tail_mean_D_eff"] is not None else None),
                "both_stationary_validated":
                    a["stationarity_validated"] and b["stationarity_validated"],
            }
    return {
        "status": "exploratory finite-dimensional trajectories; stationarity is a numerical criterion, not a proof",
        "parameters": {
            "kappa": kappa, "mode_counts": list(mode_counts), "fractions": list(fractions),
            "durations": list(durations), "sample_step": sample_step,
            "amplitude": amplitude, "rtol": rtol, "precision": precision,
            "requested_quadrature_order": quadrature,
            "stationarity_tolerance_D_eff_entropy": stationarity_tolerance,
            "stationarity_rule": "last two successive duration shifts below tolerance; last three tails valid",
            "observable": "total diagonal modal energy: mass kinetic plus bending",
            "tail": "last quarter of [0,T]",
        },
        "cases": cases,
        "validated_delta_two_linear_fits": excess_fits,
        "paired_family_gaps": paired_gaps,
    }


def run(args):
    data = reference.modal_data(args.modes, order=args.quadrature, dps=args.precision)
    model = Comparison(data, kappa=args.kappa)
    grid = np.linspace(0, args.nu_max, args.nu_points)
    cases = {}
    for family in ("A", "B", "C"):
        cases[family] = {
            "window": spectral_window(model, family, grid),
            "trajectory": trajectory(model, family, args.trajectory_nu, args.duration,
                                     args.amplitude, args.sample_step, args.rtol),
        }
    result = {"status": "exploratory finite-dimensional numerical computation",
            "domain": [0.0, 1.0], "background": "x^2*(1-x)^2; fixed load per family",
            "parameters": vars(args) | {"output": str(args.output)},
            "software": {"python": platform.python_version(), "numpy": np.__version__,
                         "scipy": scipy.__version__},
            "modal_observable": "p_i proportional to bending_ii * q_i^2; no kinetic energy",
            "parabolic_nu": "coefficient of -nu*u_xx, not internal inertial viscosity",
            "families": cases}
    if args.strong_comparison:
        result["strong_comparison"] = strong_comparison(
            model, grid, args.duration, args.amplitude, args.sample_step, args.rtol)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--modes", type=int, default=4)
    parser.add_argument("--quadrature", type=int, default=60)
    parser.add_argument("--precision", type=int, default=40)
    parser.add_argument("--kappa", type=float, default=6500.0)
    parser.add_argument("--nu-max", type=float, default=5.0)
    parser.add_argument("--nu-points", type=int, default=101)
    parser.add_argument("--trajectory-nu", type=float, default=0.2)
    parser.add_argument("--duration", type=float, default=1.0)
    parser.add_argument("--sample-step", type=float, default=0.001)
    parser.add_argument("--amplitude", type=float, default=0.005)
    parser.add_argument("--rtol", type=float, default=1e-7)
    parser.add_argument("--strong-comparison", action="store_true")
    parser.add_argument("--upper-convergence", action="store_true")
    parser.add_argument("--convergence-modes", type=int, nargs="+", default=[4, 6, 8])
    parser.add_argument("--convergence-durations", type=float, nargs="+", default=[1, 2, 4])
    parser.add_argument("--convergence-sample-steps", type=float, nargs="+",
                        default=[0.0005, 0.00025])
    parser.add_argument("--bifurcation-edge", action="store_true")
    parser.add_argument("--edge-modes", type=int, nargs="+", default=[6, 8])
    parser.add_argument("--edge-fractions", type=float, nargs="+",
                        default=[0.5, 0.9, 0.95, 0.98, 0.99])
    parser.add_argument("--edge-durations", type=float, nargs="+", default=[4, 8, 16])
    parser.add_argument("--edge-sample-step", type=float, default=0.001)
    parser.add_argument("--stationarity-tolerance", type=float, default=0.001)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if args.modes < 2 or args.quadrature < args.modes or args.precision < 20:
        parser.error("Use at least two modes, sufficient quadrature, and precision >= 20")
    if args.upper_convergence:
        result = upper_window_convergence(
            args.convergence_modes, (0.75, 0.98), args.convergence_durations,
            args.convergence_sample_steps, args.quadrature, args.precision,
            args.kappa, args.amplitude, args.rtol)
        args.output.write_text(json.dumps(result, indent=2, allow_nan=False) + "\n",
                               encoding="utf-8")
        print(json.dumps(result["sensitivity"], indent=2, allow_nan=False))
        return
    if args.bifurcation_edge:
        result = bifurcation_edge_stationarity(
            args.edge_modes, args.edge_fractions, args.edge_durations,
            args.edge_sample_step, args.quadrature, args.precision,
            args.kappa, args.amplitude, args.rtol, args.stationarity_tolerance)
        args.output.write_text(json.dumps(result, indent=2, allow_nan=False) + "\n",
                               encoding="utf-8")
        print(json.dumps(result["paired_family_gaps"], indent=2, allow_nan=False))
        return
    result = run(args)
    args.output.write_text(json.dumps(result, indent=2, allow_nan=False) + "\n", encoding="utf-8")
    print(json.dumps({f: {"transitions": case["window"]["transitions"],
                          "reentrant": case["window"]["reentrant_detected"],
                          "tail_mean_effective_dimension":
                              case["trajectory"]["tail_mean_effective_dimension"],
                          "tail_mean_entropy": case["trajectory"]["tail_mean_entropy"],
                          "tail_valid_fraction": case["trajectory"]["tail_valid_fraction"],
                          "max_relative_power_balance_residual":
                              case["trajectory"]["max_relative_power_balance_residual"]}
                      for f, case in result["families"].items()}, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()

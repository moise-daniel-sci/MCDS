"""Numerical harmonic-balance continuation near the first EDP079 Hopf crossing.

The computed finite-dimensional periodic branches are not certified orbits
and their stability is not determined by the harmonic-balance equations.
"""

import argparse
import json
from pathlib import Path

import numpy as np
from scipy.linalg import eig, solve
from scipy.integrate import solve_ivp
from scipy.optimize import brentq, root

import edp079_reentrant_limit_cycle as model


def force_samples(q, x, weights, slope, curve):
    """Evaluate the same fixed-background nonlinear force at several phases."""
    p0 = 2*x*(1-x)*(1-2*x)
    w0 = 2*(1-6*x+6*x*x)
    p = p0 + q @ slope
    w = w0 + q @ curve
    return ((weights * (p*w*w - p0*w0*w0)) @ slope.T
            + (weights * (p*p*w - p0*p0*w0)) @ curve.T)


def reconstruct(coefficients, phase):
    """Rows are constant, cosine harmonics, then sine harmonics."""
    harmonics = (len(coefficients)-1)//2
    angles = np.outer(phase, np.arange(1, harmonics+1))
    return (coefficients[0] + np.cos(angles) @ coefficients[1:harmonics+1]
            + np.sin(angles) @ coefficients[harmonics+1:])


def balance_residual(coefficients, omega, nu, data, sample_count):
    """Unscaled Galerkin residual coefficients using dealiased quadrature."""
    x, weights, _, slope, curve = data
    mass, _, transport, gradient, bending = model.matrices(*data)
    harmonics = (len(coefficients)-1)//2
    if sample_count < 4*harmonics+1:
        raise ValueError("At least 4H+1 phase samples are required for cubic dealiasing")
    phase = 2*np.pi*np.arange(sample_count)/sample_count
    q = reconstruct(coefficients, phase)
    forcing = force_samples(q, x, weights, slope, curve)
    modes = np.fft.rfft(forcing, axis=0)/sample_count
    residual = np.empty_like(coefficients)
    linear = bending + model.KAPPA*transport
    damping = mass + nu*gradient
    residual[0] = linear @ coefficients[0] + modes[0].real
    for j in range(1, harmonics+1):
        cosine = coefficients[j]
        sine = coefficients[harmonics+j]
        dynamic = linear - (j*omega)**2*mass
        residual[j] = dynamic @ cosine + j*omega*damping @ sine + 2*modes[j].real
        residual[harmonics+j] = (dynamic @ sine - j*omega*damping @ cosine
                                 - 2*modes[j].imag)
    return residual


def omitted_harmonic_defect(coefficients, data, scale):
    """Scaled RMS forcing outside the retained range, through cubic order."""
    x, weights, _, slope, curve = data
    harmonics = (len(coefficients)-1)//2
    count = 8*harmonics+1
    phase = 2*np.pi*np.arange(count)/count
    forcing = force_samples(reconstruct(coefficients, phase), x, weights, slope, curve)
    modes = np.fft.rfft(forcing, axis=0)/count
    omitted = modes[harmonics+1:3*harmonics+1]/scale
    return float(np.sqrt(2*np.sum(np.abs(omitted)**2)))


def critical_mode(data, crossing="lower"):
    mass, stiffness, transport, gradient, _ = model.matrices(*data)
    if crossing not in ("lower", "upper"):
        raise ValueError("Crossing must be 'lower' or 'upper'")
    bracket = (0.16, 0.22) if crossing == "lower" else (2.4, 3.0)
    threshold = brentq(lambda nu: model.spectral_abscissa(
        mass, stiffness, transport, gradient, nu), *bracket, xtol=1e-12)
    n = len(mass)
    generator = np.block([
        [np.zeros_like(mass), np.eye(n)],
        [-solve(mass, stiffness + model.KAPPA*transport, assume_a="pos"),
         -solve(mass, mass + threshold*gradient, assume_a="pos")]])
    values, vectors = eig(generator)
    index = np.argmax(values.real)
    if values[index].imag < 0:
        vector = vectors[:n, index].conj()
    else:
        vector = vectors[:n, index]
    return float(threshold), float(abs(values[index].imag)), vector


def floquet_diagnostic(coefficients, omega, nu, data):
    """Integrate the variational equation along the approximate periodic orbit."""
    x, weights, _, slope, curve = data
    mass, _, transport, gradient, bending = model.matrices(*data)
    n = len(mass)
    damping = solve(mass, mass + nu*gradient, assume_a="pos")
    linear = bending + model.KAPPA*transport
    upper = np.c_[np.zeros((n, n)), np.eye(n)]

    def variation(phase, values):
        q = reconstruct(coefficients, np.array([phase]))[0]
        tangent = linear + model.nonlinear_jacobian(q, x, weights, slope, curve)
        lower = np.c_[-solve(mass, tangent, assume_a="pos"), -damping]
        matrix = np.r_[upper, lower]
        return (matrix @ values.reshape(2*n, 2*n)).ravel()/omega

    solution = solve_ivp(variation, (0, 2*np.pi), np.eye(2*n).ravel(),
                         method="DOP853", rtol=2e-8, atol=2e-10)
    if not solution.success:
        raise RuntimeError(f"Variational integration failed: {solution.message}")
    multipliers = np.linalg.eigvals(solution.y[:, -1].reshape(2*n, 2*n))
    phase_index = int(np.argmin(np.abs(multipliers-1)))
    return {"phase_multiplier_error": float(abs(multipliers[phase_index]-1)),
            "max_transverse_multiplier": float(np.max(np.abs(np.delete(multipliers, phase_index)))),
            "rtol": 2e-8, "atol": 2e-10}


def branch(data, harmonics, amplitudes, probe_x=0.37, floquet=False, crossing="lower"):
    if harmonics < 1 or any(a <= 0 for a in amplitudes):
        raise ValueError("Harmonics and prescribed amplitudes must be positive")
    x, _, phi, _, _ = data
    n = len(phi)
    probe_index = int(np.argmin(abs(x-probe_x)))
    probe = phi[:, probe_index]
    threshold, omega, vector = critical_mode(data, crossing)
    linear_omega = omega
    observation = probe @ vector
    if abs(observation) < 1e-10:
        raise ValueError("Critical mode is nearly invisible at the requested probe")
    vector /= observation
    phase_count = 8*harmonics+1
    stiffness = model.matrices(*data)[1]
    scale = np.maximum(np.abs(np.diag(stiffness)), 1.0)
    previous = None
    rows = []
    for amplitude in amplitudes:
        coefficients = np.zeros((2*harmonics+1, n))
        if previous is None:
            coefficients[1] = amplitude * vector.real
            coefficients[harmonics+1] = -amplitude * vector.imag
            initial_nu, initial_omega = threshold, omega
        else:
            coefficients = previous["coefficients"] * (amplitude/previous["amplitude"])
            initial_nu, initial_omega = previous["nu"], previous["omega"]
        initial = np.r_[coefficients.ravel(), initial_omega, initial_nu]

        def equations(z):
            coeff = z[:-2].reshape(2*harmonics+1, n)
            residual = balance_residual(coeff, z[-2], z[-1], data, phase_count)
            return np.r_[(residual/scale).ravel(),
                         (probe @ coeff[1]-amplitude), probe @ coeff[harmonics+1]]

        solution = root(equations, initial, tol=1e-10)
        residual_error = float(np.max(np.abs(equations(solution.x))))
        if not solution.success:
            raise RuntimeError(f"Harmonic balance failed for A={amplitude}: {solution.message}")
        if residual_error > 1e-9:
            raise ArithmeticError(f"Harmonic balance residual too large: {residual_error}")
        coefficients = solution.x[:-2].reshape(2*harmonics+1, n)
        omega, nu = solution.x[-2:]
        if omega <= 0 or nu == threshold:
            raise ArithmeticError("Degenerate branch point or nonpositive frequency")
        phases = np.linspace(0, 2*np.pi, 4097)
        signal = reconstruct(coefficients, phases) @ probe
        true_amplitude = float(np.ptp(signal)/2)
        residual = balance_residual(coefficients, omega, nu, data, 16*harmonics+1)
        row = {"first_harmonic_amplitude": float(amplitude),
                     "peak_to_peak_half_amplitude": true_amplitude,
                     "nu": float(nu), "omega": float(omega),
                     "frequency": float(omega/(2*np.pi)),
                     "scaled_retained_residual": float(np.max(np.abs(residual/scale))),
                     "scaled_omitted_rms_relative_to_amplitude": (
                         omitted_harmonic_defect(coefficients, data, scale)/amplitude),
                     "ratio_A2_over_delta_nu": float(true_amplitude**2/(nu-threshold))}
        if floquet:
            row["floquet"] = floquet_diagnostic(coefficients, omega, nu, data)
        rows.append(row)
        previous = {"coefficients": coefficients, "nu": nu, "omega": omega,
                    "amplitude": amplitude}
    delta = np.array([row["nu"]-threshold for row in rows])
    measured = np.array([row["peak_to_peak_half_amplitude"] for row in rows])
    exponent, intercept = np.polyfit(np.log(np.abs(delta)), np.log(measured), 1)
    return {"modes": n, "harmonics": harmonics, "probe_x": float(x[probe_index]),
            "crossing": crossing, "linear_threshold": threshold,
            "linear_omega": linear_omega, "samples": rows,
            "branch_side": "above" if np.all(delta > 0) else
                "below" if np.all(delta < 0) else "mixed",
            "loglog_exponent": float(exponent), "loglog_prefactor": float(np.exp(intercept)),
            "note": "Finite-dimensional numerical branch; existence and stability are not certified."}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--modes", type=int, nargs="+", default=[8, 12])
    parser.add_argument("--harmonics", type=int, nargs="+", default=[3, 5])
    parser.add_argument("--amplitudes", type=float, nargs="+",
                        default=[0.01, 0.02, 0.03, 0.04, 0.05])
    parser.add_argument("--floquet", action="store_true")
    parser.add_argument("--crossing", choices=["lower", "upper"], default="lower")
    parser.add_argument("--output", type=Path,
                        default=Path(__file__).with_name("edp079_hopf_branch_results.json"))
    args = parser.parse_args()
    if len(args.amplitudes) < 2:
        parser.error("At least two amplitudes are needed for a log-log fit")
    if len(set(args.amplitudes)) != len(args.amplitudes) or min(args.modes) < 1:
        parser.error("Mode counts must be positive and amplitudes distinct")
    results = []
    for n in args.modes:
        data = model.modal_data(n, order=100, dps=50)
        for harmonics in args.harmonics:
            result = branch(data, harmonics, args.amplitudes, floquet=args.floquet,
                            crossing=args.crossing)
            results.append(result)
            print(json.dumps(result, ensure_ascii=False), flush=True)
    args.output.write_text(json.dumps(results, indent=2, ensure_ascii=False)+"\n", encoding="utf-8")


if __name__ == "__main__":
    main()

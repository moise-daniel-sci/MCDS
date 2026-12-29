"""Reproducible counterparts of the historical EDP 079 notebook experiments.

The figures are finite-dimensional numerical observations, not proofs of
periodicity, universality, or infinite-dimensional spectral convergence.
"""
import argparse
import json
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import matplotlib.pyplot as plt
import numpy as np
from scipy.integrate import trapezoid
from scipy.interpolate import CubicHermiteSpline
from scipy.special import xlogy

import edp079_reentrant_limit_cycle as model


def modal_diagnostics(states, mass, bending, damping):
    """Return diagonal modal energies, effective dimension, entropy and work."""
    n = len(mass)
    if states.ndim != 2 or states.shape[0] != 2 * n or states.shape[1] == 0:
        raise ValueError("States must have shape (2 * mode count, number of samples)")
    for matrix, name in ((mass, "mass"), (bending, "bending")):
        diagonal = np.diag(matrix)
        if (not np.all(np.isfinite(matrix)) or np.any(diagonal <= 0)
                or not np.allclose(matrix, np.diag(diagonal), rtol=0,
                                   atol=1e-8 * np.max(diagonal))):
            raise ValueError(f"{name} must be positive diagonal in the modal basis")
    if damping.shape != (n, n) or not np.all(np.isfinite(damping)):
        raise ValueError("Damping matrix has invalid shape or entries")
    if not np.all(np.isfinite(states)):
        raise ValueError("States must be finite")
    q, v = states[:n], states[n:]
    energy = 0.5 * (np.diag(mass)[:, None] * v**2
                    + np.diag(bending)[:, None] * q**2)
    total = np.sum(energy, axis=0)
    if np.any(~np.isfinite(total)) or np.any(total <= 0):
        raise ValueError("Modal diagnostics are undefined at zero or non-finite energy")
    p = energy / total
    effective = 1 / np.sum(p**2, axis=0)
    entropy = -np.sum(xlogy(p, p), axis=0)
    work = np.einsum("it,ij,jt->t", v, damping, v)
    return effective, entropy, work / effective


def tail_means(times, series, tail_fraction=0.25):
    if not 0 < tail_fraction <= 1:
        raise ValueError("Tail fraction must be in (0, 1]")
    if len(times) < 2 or np.any(np.diff(times) <= 0):
        raise ValueError("At least two samples are required in the averaging tail")
    start = times[-1] - tail_fraction * (times[-1] - times[0])
    keep = times > start
    t = np.r_[start, times[keep]]
    return np.array([trapezoid(np.r_[np.interp(start, times, s), s[keep]], t)
                     / (t[-1] - start) for s in series])


def probe_values(data, states, probe_x):
    x, _, phi, slope, _ = data
    if not x[0] <= probe_x <= x[-1]:
        raise ValueError("Probe must lie within the quadrature nodes")
    interpolated = CubicHermiteSpline(x, phi, slope, axis=1)(probe_x)
    return interpolated @ states[:len(phi)]


def run_trajectory(data, nu, duration, amplitude, rtol, sample_step, initial_type):
    times, states, eigenvalues, evaluations = model.integrate_trajectory(
        data, nu, duration, amplitude, rtol, sample_step, initial_type)
    nyquist = 0.5 / np.max(np.diff(times))
    max_linear_frequency = float(np.max(np.abs(eigenvalues.imag)) / (2 * np.pi))
    if nyquist <= max_linear_frequency:
        raise ValueError(
            f"Output Nyquist frequency {nyquist:.3g} does not exceed the largest "
            f"linearized frequency {max_linear_frequency:.3g}; reduce sample step")
    return times, states, eigenvalues, evaluations, nyquist, max_linear_frequency


def window_sample(task):
    data, nu, duration, amplitude, rtol, sample_step, probe_x, tail_fraction = task
    t, state, _, nfev, nyquist, frequency = run_trajectory(
        data, nu, duration, amplitude, rtol, sample_step, "eigenmode")
    probe = probe_values(data, state, probe_x)
    late = probe[t >= t[-1] - tail_fraction * t[-1]]
    if len(late) < 2:
        raise ValueError("At least two samples are required in the tail")
    return (float((np.max(late) - np.min(late)) / 2),
            {"nu": nu, "nfev": nfev, "nyquist": nyquist,
             "max_linear_frequency": frequency})


def run_experiment(args):
    data = model.modal_data(args.modes, order=args.quadrature, dps=50)
    mass, stiffness, transport, gradient, bending = model.matrices(*data)
    summary = {"experiment": args.experiment, "modes": args.modes,
               "quadrature": args.quadrature, "kappa": model.KAPPA,
               "duration": args.duration, "requested_sample_step": args.sample_step,
               "rtol": args.rtol, "amplitude": args.amplitude,
               "probe_x": args.probe_x, "tail_fraction": args.tail_fraction}
    if args.experiment == "window":
        if args.viscosity_points < 2:
            raise ValueError("At least two viscosity points are required")
        rate = lambda nu: model.spectral_abscissa(mass, stiffness, transport, gradient, nu)
        sweep = model.windows(rate)
        nus = np.linspace(0, 3.5, args.viscosity_points)
        rates = [float(rate(nu)) for nu in nus]
        tasks = [(data, float(nu), args.duration, args.amplitude, args.rtol,
                  args.sample_step, args.probe_x, args.tail_fraction) for nu in nus]
        if args.workers == 1:
            samples = list(map(window_sample, tasks))
        else:
            with ProcessPoolExecutor(max_workers=args.workers) as executor:
                samples = list(executor.map(window_sample, tasks))
        amplitudes, runs = map(list, zip(*samples))
        fig, ax = plt.subplots(2, 1, sharex=True)
        ax[0].plot(nus, rates, "o-")
        ax[0].axhline(0, color="black", linewidth=0.8)
        ax[1].plot(nus, amplitudes, "o-")
        for transition in sweep["transitions"]:
            for panel in ax:
                panel.axvline(transition["nu"], color="grey", linestyle="--")
        ax[0].set_ylabel("Spectral abscissa")
        ax[1].set_ylabel("Late probe amplitude")
        ax[1].set_xlabel("Viscosity")
        summary.update({"viscosities": nus.tolist(), "spectral_abscissas": rates,
                        "late_amplitudes": amplitudes, "transitions": sweep["transitions"],
                        "runs": runs})
    else:
        scenarios = ([(args.modes, nu, "eigenmode") for nu in (0.01, 0.2, 3.0)]
                     if args.experiment == "trajectories"
                     else [(args.modes, args.diagnostic_nu, kind) for kind in
                           ("eigenmode", "multimodal_shock", "high_freq_packet")])
        fig, ax = plt.subplots(3, 1, sharex=True)
        runs = []
        for i, (_, nu, kind) in enumerate(scenarios):
            t, state, eigenvalues, nfev, nyquist, frequency = run_trajectory(
                data, nu, args.duration, args.amplitude, args.rtol, args.sample_step, kind)
            entry = {"nu": nu, "initial_condition": kind, "nfev": nfev,
                     "actual_sample_step": float(t[1] - t[0]), "nyquist": nyquist,
                     "max_linear_frequency": frequency}
            if args.experiment == "trajectories":
                ax[i].plot(t, probe_values(data, state, args.probe_x))
                ax[i].set_ylabel(f"nu={nu:g}")
            else:
                series = modal_diagnostics(state, mass, bending, mass + nu * gradient)
                fine = tail_means(t, series, args.tail_fraction)
                indices = np.unique(np.r_[np.arange(0, len(t), 2), len(t) - 1])
                coarse = tail_means(t[indices], [s[indices] for s in series], args.tail_fraction)
                entry.update({"tail_means": fine.tolist(),
                              "coarsened_tail_means": coarse.tolist(),
                              "sampling_difference": np.abs(fine - coarse).tolist(),
                              "largest_eigenvalue_magnitude":
                                  float(np.max(np.abs(eigenvalues)))})
                for j, values in enumerate(series):
                    ax[j].plot(t, values, label=kind)
            runs.append(entry)
        if args.experiment == "diagnostics":
            for panel, label in zip(ax, ("Effective dimension", "Entropy", "Damping work / dimension")):
                panel.set_ylabel(label)
                panel.legend()
        ax[-1].set_xlabel("Time")
        summary["runs"] = runs
    fig.suptitle(f"Finite Galerkin experiment: N={args.modes}, kappa={model.KAPPA:g}")
    fig.tight_layout()
    fig.savefig(args.output, dpi=150)
    plt.close(fig)
    if args.summary:
        Path(args.summary).write_text(json.dumps(summary, indent=2, allow_nan=False) + "\n",
                                      encoding="utf-8")
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("experiment", choices=("window", "trajectories", "diagnostics"))
    parser.add_argument("--output", required=True, help="Output figure path")
    parser.add_argument("--summary", help="Optional JSON summary path")
    parser.add_argument("--modes", type=int, default=8)
    parser.add_argument("--quadrature", type=int, default=100)
    parser.add_argument("--duration", type=float, default=10)
    parser.add_argument("--sample-step", type=float, default=0.0001)
    parser.add_argument("--amplitude", type=float, default=0.005)
    parser.add_argument("--rtol", type=float, default=1e-6)
    parser.add_argument("--probe-x", type=float, default=0.37)
    parser.add_argument("--tail-fraction", type=float, default=0.25)
    parser.add_argument("--diagnostic-nu", type=float, default=0.2)
    parser.add_argument("--viscosity-points", type=int, default=21)
    parser.add_argument("--workers", type=int, default=1,
                        help="Parallel processes for the window experiment")
    args = parser.parse_args()
    if args.modes < 3 or args.quadrature < args.modes:
        parser.error("Use at least three modes and at least as many quadrature points")
    if not 0 < args.tail_fraction <= 1:
        parser.error("Tail fraction must be in (0, 1]")
    if args.workers < 1:
        parser.error("Workers must be positive")
    run_experiment(args)


if __name__ == "__main__":
    main()

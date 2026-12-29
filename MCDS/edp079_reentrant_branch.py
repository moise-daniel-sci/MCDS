"""Numerical continuation of the nonzero EDP079 harmonic-balance branch."""

import argparse
import json
from pathlib import Path

import numpy as np
from scipy.interpolate import CubicHermiteSpline
from scipy.optimize import root

import edp079_hopf_branch as hopf
import edp079_reentrant_limit_cycle as model


def continue_branch(data, viscosities, harmonics=5, probe_x=0.37, floquet=False):
    if harmonics < 1 or len(viscosities) < 1:
        raise ValueError("A positive harmonic count and a nonempty viscosity grid are required")
    x, _, phi, slope, _ = data
    n = len(phi)
    if not x[0] <= probe_x <= x[-1]:
        raise ValueError("The probe must lie inside the sampled domain")
    probe = CubicHermiteSpline(x, phi.T, slope.T, axis=0)(probe_x)
    lower, omega, vector = hopf.critical_mode(data, "lower")
    upper, _, _ = hopf.critical_mode(data, "upper")
    if any(not lower < nu < upper for nu in viscosities):
        raise ValueError("All requested points must lie inside the computed linear window")
    if any(a >= b for a, b in zip(viscosities, viscosities[1:])):
        raise ValueError("The continuation grid must be strictly increasing")
    observation = probe @ vector
    if abs(observation) < 1e-10:
        raise ValueError("The probe is nearly orthogonal to the critical mode")
    vector /= observation
    scale = np.maximum(np.abs(np.diag(model.matrices(*data)[1])), 1.0)
    count = 8*harmonics+1
    amplitude = 0.02
    coefficients = np.zeros((2*harmonics+1, n))
    coefficients[1] = amplitude*vector.real
    coefficients[harmonics+1] = -amplitude*vector.imag

    def starting_equations(z):
        coeff = z[:-2].reshape(2*harmonics+1, n)
        residual = hopf.balance_residual(coeff, z[-2], z[-1], data, count)
        return np.r_[(residual/scale).ravel(),
                     probe @ coeff[1]-amplitude, probe @ coeff[harmonics+1]]

    initial = root(starting_equations, np.r_[coefficients.ravel(), omega, lower], tol=1e-10)
    if not initial.success or np.max(np.abs(starting_equations(initial.x))) > 1e-9:
        raise RuntimeError(f"Unable to initialize the nonzero branch: {initial.message}")
    coefficients = initial.x[:-2].reshape(2*harmonics+1, n)
    omega, previous_nu = initial.x[-2:]
    rows = []
    for nu in viscosities:
        if previous_nu < lower + 0.03:
            multiplier = np.sqrt((nu-lower)/(previous_nu-lower))
        elif nu > upper - 0.1:
            multiplier = np.sqrt((upper-nu)/(upper-previous_nu))
        else:
            multiplier = 1.0
        initial_coeff = coefficients*multiplier

        def fixed_equations(z):
            coeff = z[:-1].reshape(2*harmonics+1, n)
            residual = hopf.balance_residual(coeff, z[-1], nu, data, count)
            return np.r_[(residual/scale).ravel(), probe @ coeff[harmonics+1]]

        solution = root(fixed_equations, np.r_[initial_coeff.ravel(), omega], tol=1e-10)
        error = float(np.max(np.abs(fixed_equations(solution.x))))
        if not solution.success or error > 1e-9:
            raise RuntimeError(f"Continuation failed at nu={nu}: {solution.message}; residual={error}")
        coefficients = solution.x[:-1].reshape(2*harmonics+1, n)
        omega = float(solution.x[-1])
        first = float(probe @ coefficients[1])
        if omega <= 0 or first < 1e-5:
            raise ArithmeticError(f"Continuation reached a trivial or invalid solution at nu={nu}")
        phase = np.linspace(0, 2*np.pi, 4097)
        signal = hopf.reconstruct(coefficients, phase) @ probe
        row = {"nu": float(nu), "first_harmonic_amplitude": first,
               "peak_to_peak_half_amplitude": float(np.ptp(signal)/2),
               "omega": omega, "frequency": float(omega/(2*np.pi)),
               "scaled_retained_residual": error,
               "scaled_omitted_rms_relative_to_amplitude":
                   hopf.omitted_harmonic_defect(coefficients, data, scale)/first}
        if floquet:
            row["floquet"] = hopf.floquet_diagnostic(coefficients, omega, nu, data)
        rows.append(row)
        previous_nu = nu
    return {"modes": n, "harmonics": harmonics, "probe_x": float(probe_x),
            "lower_threshold": lower, "upper_threshold": upper, "samples": rows,
            "note": "Numerical continuation; no existence or stability theorem."}


def plot_branch(result, output):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    samples = result["samples"]
    viscosity = [row["nu"] for row in samples]
    fig, axes = plt.subplots(2, 1, sharex=True, figsize=(7, 6), constrained_layout=True)
    for axis, key, label in (
        (axes[0], "peak_to_peak_half_amplitude", "Demi-amplitude"),
        (axes[1], "frequency", "Fréquence"),
    ):
        axis.plot(viscosity, [row[key] for row in samples], "o-", markersize=3)
        axis.axvline(result["lower_threshold"], color="gray", linestyle="--")
        axis.axvline(result["upper_threshold"], color="gray", linestyle="--")
        axis.set_ylabel(label)
        axis.grid(True, alpha=0.3)
    axes[0].set_title(f"Branche numérique à x={result['probe_x']}, N={result['modes']}")
    axes[1].set_xlabel("Viscosité ν")
    fig.savefig(output, dpi=160)
    plt.close(fig)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--modes", type=int, default=12)
    parser.add_argument("--harmonics", type=int, default=5)
    parser.add_argument("--viscosities", type=float, nargs="+",
                        default=[0.2, *np.arange(0.3, 2.71, 0.1), 2.74, 2.75])
    parser.add_argument("--hermite-elements", type=int)
    parser.add_argument("--floquet", action="store_true")
    parser.add_argument("--plot", type=Path, help="Save a plot of amplitude and frequency")
    parser.add_argument("--output", type=Path,
                        default=Path(__file__).with_name("edp079_reentrant_branch_results.json"))
    args = parser.parse_args()
    data = (model.hermite_reduced_data(args.hermite_elements, args.modes)
            if args.hermite_elements else model.modal_data(args.modes, order=100, dps=50))
    result = continue_branch(data, args.viscosities, args.harmonics, floquet=args.floquet)
    if args.hermite_elements and args.modes == 2*(args.hermite_elements-1):
        result["discretization"] = "full Hermite in an invertible bending-mode basis"
    elif args.hermite_elements:
        result["discretization"] = "Hermite projected onto bending modes"
    else:
        result["discretization"] = "clamped biharmonic modes"
    result["hermite_elements"] = args.hermite_elements
    args.output.write_text(json.dumps(result, indent=2, ensure_ascii=False)+"\n", encoding="utf-8")
    if args.plot:
        plot_branch(result, args.plot)
    print(json.dumps(result, ensure_ascii=False), flush=True)


if __name__ == "__main__":
    main()

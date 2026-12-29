#!/usr/bin/env python3
"""Reproducible, hypothetical calibration; not a measured Si3N4 device.

The frequencies are those of the free clamped biharmonic reference, and the
transit time is a frozen acoustic approximation on a strictly positive patch.
Neither establishes a THz response of the full nonlinear, dispersive PDE.
"""

import argparse
import math

from pde079_vide_actif_solver import compute_spectral_table


def uniform_transit_time(length_m: float, rho_kg_m: float, stiffness_n: float) -> float:
    if not all(math.isfinite(x) and x > 0 for x in (length_m, rho_kg_m, stiffness_n)):
        raise ValueError("length, mass density, and stiffness must be finite and positive")
    return length_m / math.sqrt(stiffness_n / rho_kg_m)


def normalized_polynomial_stiffness(x: float) -> float:
    p = x - 3 * x**2 + 2 * x**3
    w = 1 - 6 * x + 6 * x**2
    r = -6 + 12 * x
    return -(3 * w**2 + 4 * p * r)


def bracketed_degeneracy(left: float, right: float) -> float:
    fleft = normalized_polynomial_stiffness(left)
    if fleft * normalized_polynomial_stiffness(right) >= 0:
        raise ValueError("the bracket must have opposite endpoint signs")
    for _ in range(60):
        middle = (left + right) / 2
        if fleft * normalized_polynomial_stiffness(middle) <= 0:
            right = middle
        else:
            left = middle
            fleft = normalized_polynomial_stiffness(left)
    return (left + right) / 2


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--observed-shift-fs",
        type=float,
        help="optional observed pump-minus-reference transit shift in femtoseconds",
    )
    args = parser.parse_args()
    if args.observed_shift_fs is not None and not math.isfinite(args.observed_shift_fs):
        parser.error("--observed-shift-fs must be finite")

    # Purely illustrative line-density/beam parameters in SI units.
    length = 1.0e-8  # m
    rho = 1.0e-12  # kg/m
    epsilon = 3.6e-23  # N m^2
    kappa = 100.0  # N/m, coefficient of u_x, not a tension
    nu = 1.0e-22  # kg m/s
    gamma = 1.0e-3  # kg/(m s)
    c = epsilon  # N m^2

    print("Hypothetical continuum example, not a material calibration.")
    print(f"L={length:.6g} m; rho={rho:.6g} kg/m; epsilon={epsilon:.6g} N m^2")
    print(f"kappa={kappa:.6g} N/m; nu={nu:.6g} kg m/s; gamma={gamma:.6g} kg/(m s); c={c:.6g} N m^2")
    print(f"Transport/bending scale (epsilon/kappa)^(1/3): {(epsilon / kappa) ** (1 / 3):.6g} m")
    print("Free biharmonic modes and isolated-mode Q proxies:")
    for row in compute_spectral_table(4):
        beta = float(row["y_k"])
        gradient = float(row["g_k_L1"]) / length**2
        omega = math.sqrt(epsilon / rho) * beta**2 / length**2
        hz = omega / (2 * math.pi)
        quality = rho * omega / (gamma + nu * gradient)
        in_band = 1.0e11 <= hz <= 1.0e13
        print(f"  k={row['k']}: f={hz:.6g} Hz, Q_proxy={quality:.6g}, candidate_THz={in_band}")

    # Uniform coefficients are an assumed acoustic patch, not a constructed PDE background.
    patch_length = 2.0e-9
    reference_stiffness = 4.0e-6  # N
    pumped_stiffness = 4.4e-6  # N
    tau_ref = uniform_transit_time(patch_length, rho, reference_stiffness)
    tau_pump = uniform_transit_time(patch_length, rho, pumped_stiffness)
    shift = tau_pump - tau_ref
    # Illustrative independent 1-sigma timing errors, without model uncertainty.
    sigma_each = 5.0e-15
    threshold = 3 * math.hypot(sigma_each, sigma_each)
    print("Uniform positive acoustic patch, assumed independently of the beam modes:")
    print(f"  tau_ref={tau_ref:.6g} s; tau_pump={tau_pump:.6g} s; shift={shift:.6g} s")
    print(f"  conditional 3-sigma discrepancy threshold={threshold:.6g} s")
    print("  The threshold excludes model/systematic uncertainty and requires independent Gaussian timing errors.")
    roots = [bracketed_degeneracy(a, b) for a, b in
             ((0.0, 0.25), (0.25, 0.5), (0.5, 0.75), (0.75, 1.0))]
    print("Dimensionless clamped-polynomial acoustic degeneracies x/L:")
    print(" ", ", ".join(f"{root:.9g}" for root in roots))
    print("  These are candidate acoustic cone degeneracies, not established physical event horizons.")
    if args.observed_shift_fs is not None:
        discrepancy = abs(args.observed_shift_fs * 1.0e-15 - shift)
        print(f"  discrepancy={discrepancy:.6g} s; exceeds threshold={discrepancy > threshold}")
        print("  This comparison is conditional on the assumed model and uncertainty, not a measured refutation.")


if __name__ == "__main__":
    main()

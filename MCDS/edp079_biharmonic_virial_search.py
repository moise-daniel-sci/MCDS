"""Numerical search for the half-spectral virial sign in clamped modes."""

import argparse
import json
from pathlib import Path

import numpy as np
from scipy.linalg import eigh
from scipy.optimize import minimize

import edp079_reentrant_limit_cycle as model


class KrylovRankError(ArithmeticError):
    """The requested Krylov subspace has insufficient numerical rank."""


def virial_and_gradient(z, weights, slope, curve):
    """Evaluate the quartic flux and its gradient on the unit sphere."""
    norm = np.linalg.norm(z)
    if norm == 0:
        raise ValueError("The coefficient vector must be nonzero")
    z = z / norm
    curvature_norms = np.sqrt((curve * curve) @ weights)
    if not np.all(np.isfinite(curvature_norms)) or np.any(curvature_norms <= 0):
        raise ArithmeticError("Invalid modal curvature norms")
    unit_slopes = slope / curvature_norms[:, None]
    unit_curves = curve / curvature_norms[:, None]
    p = z @ unit_slopes
    q = z @ unit_curves
    test_p = z @ slope
    test_q = z @ curve
    value = np.dot(weights, p * q**2 * test_p + p**2 * q * test_q)
    gradient = (
        unit_slopes @ (weights * (q**2 * test_p + 2 * p * q * test_q))
        + unit_curves @ (weights * (2 * p * q * test_p + p**2 * test_q))
        + slope @ (weights * p * q**2)
        + curve @ (weights * p**2 * q)
    )
    return float(value), (gradient - z * np.dot(z, gradient)) / norm


def half_spectral_gram(weights, slope, curve):
    """Return one symmetric Gram matrix on curvature-normalized modal monomials."""
    curvature_norms = np.sqrt((curve * curve) @ weights)
    if not np.all(np.isfinite(curvature_norms)) or np.any(curvature_norms <= 0):
        raise ArithmeticError("Invalid modal curvature norms")
    p = slope / curvature_norms[:, None]
    q = curve / curvature_norms[:, None]
    pairs = [(i, j) for i in range(len(p)) for j in range(i, len(p))]

    def product_coefficients(left, right):
        return np.array([
            left[i] * right[i] if i == j
            else left[i] * right[j] + left[j] * right[i]
            for i, j in pairs
        ])

    pp = product_coefficients(p, p)
    qq = product_coefficients(q, q)
    ptest = product_coefficients(p, slope)
    qtest = product_coefficients(q, curve)
    cross = (ptest * weights) @ qq.T + (pp * weights) @ qtest.T
    return pairs, (cross + cross.T) / 2


def search_witness(count, starts, order, dps, seed=2027):
    if count < 1 or starts < 1:
        raise ValueError("Mode and starting-point counts must be positive")
    _, weights, _, slope, curve = model.modal_data(count, order=order, dps=dps)
    rng = np.random.default_rng(seed)
    best = None
    for initial in rng.normal(size=(starts, count)):
        result = minimize(
            virial_and_gradient, initial, args=(weights, slope, curve), jac=True,
            method="BFGS", options={"gtol": 1e-8, "maxiter": 600},
        )
        if not np.isfinite(result.fun):
            raise ArithmeticError("The virial optimization returned a non-finite value")
        if best is None or result.fun < best.fun:
            best = result
    z = best.x / np.linalg.norm(best.x)
    return {
        "modes": count, "starts": starts, "seed": seed,
        "quadrature_order": order, "precision": dps,
        "normalized_coefficients": z.tolist(), "flux": float(best.fun),
        "optimizer_success": bool(best.success),
        "gradient_norm": float(np.linalg.norm(best.jac)),
    }


def krylov_ritz_flux(z, weights, slope, curve, dimension=4):
    """Evaluate the same profile with the half-power of a smaller Ritz space."""
    if not 1 <= dimension <= len(z):
        raise ValueError("Invalid Ritz dimension")
    z = z / np.linalg.norm(z)
    eigenvalues = (curve * curve) @ weights
    coefficients = z / np.sqrt(eigenvalues)
    basis = np.column_stack([
        coefficients * (eigenvalues / np.max(eigenvalues)) ** (j / 2)
        for j in range(dimension)
    ])
    basis, factor = np.linalg.qr(basis)
    if np.min(np.abs(np.diag(factor))) < 1e-14:
        raise KrylovRankError("The Krylov Ritz space is numerically rank deficient")
    bending = basis.T @ (eigenvalues[:, None] * basis)
    values, vectors = eigh(bending)
    if np.any(values <= 0):
        raise ArithmeticError("The Ritz bending matrix is not positive definite")
    test = basis @ (vectors @ (np.sqrt(values) * (vectors.T @ (basis.T @ coefficients))))
    p = coefficients @ slope
    q = coefficients @ curve
    test_p = test @ slope
    test_q = test @ curve
    return float(np.dot(weights, p * q**2 * test_p + p**2 * q * test_q))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--modes", type=int, nargs="+", default=[32, 40])
    parser.add_argument("--starts", type=int, default=24)
    parser.add_argument("--order", type=int, default=180)
    parser.add_argument("--precision", type=int, default=100)
    parser.add_argument("--refined-order", type=int, default=240)
    parser.add_argument("--refined-precision", type=int, default=110)
    parser.add_argument("--gram-diagnostic", action="store_true",
                        help="include eigenvalues of one chosen quartic Gram representation")
    parser.add_argument("--output", type=Path, default=Path(__file__).with_name(
        "edp079_biharmonic_virial_search_results.json"))
    args = parser.parse_args()
    rows = []
    for count in args.modes:
        row = search_witness(count, args.starts, args.order, args.precision)
        _, weights, phi, slope, curve = model.modal_data(
            count, order=args.refined_order, dps=args.refined_precision)
        z = np.asarray(row["normalized_coefficients"])
        refined, _ = virial_and_gradient(
            z, weights, slope, curve)
        mass = (phi * weights) @ phi.T
        curvature_norms = np.sqrt((curve * curve) @ weights)
        curvature_gram = (curve / curvature_norms[:, None] * weights) @ (
            curve / curvature_norms[:, None]).T
        mass_error = float(np.max(np.abs(mass - np.eye(count))))
        curvature_error = float(np.max(np.abs(curvature_gram - np.eye(count))))
        if mass_error > 1e-8 or curvature_error > 1e-8:
            raise ArithmeticError("Modal orthogonality is insufficient for this diagnostic")
        rational_coefficients = [f"{value:.12f}" for value in z / curvature_norms]
        rounded_z = np.asarray([float(value) for value in rational_coefficients]) * curvature_norms
        rational_flux, _ = virial_and_gradient(rounded_z, weights, slope, curve)
        row["refined_flux"] = refined
        row["mass_orthogonality_error"] = mass_error
        row["curvature_orthogonality_error"] = curvature_error
        row["rational_modal_coefficients"] = rational_coefficients
        row["rational_coefficients_flux"] = rational_flux
        for dimension, name in ((3, "three"), (4, "four")):
            if count >= dimension:
                try:
                    row[f"refined_{name}_dimensional_ritz_flux"] = krylov_ritz_flux(
                        z, weights, slope, curve, dimension=dimension)
                except KrylovRankError as exc:
                    row[f"{name}_dimensional_ritz_status"] = str(exc)
        row["refined_quadrature_order"] = args.refined_order
        row["refined_precision"] = args.refined_precision
        if args.gram_diagnostic:
            pairs, gram = half_spectral_gram(weights, slope, curve)
            row["gram_monomial_pairs"] = pairs
            row["gram_matrix"] = gram.tolist()
            row["gram_eigenvalues"] = np.linalg.eigvalsh(gram).tolist()
        rows.append(row)
    result = {
        "results": rows,
        "note": "Numerical evidence only; no interval or Lean certificate.",
    }
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result), flush=True)


if __name__ == "__main__":
    main()

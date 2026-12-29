"""Exact polynomial Ritz integrals and numerical multimodal virial searches."""

import argparse
from fractions import Fraction as F
import itertools
import json
from pathlib import Path

import numpy as np
from scipy.linalg import eigh
from scipy.optimize import minimize


def product(*polynomials):
    result = [F(1)]
    for polynomial in polynomials:
        updated = [F(0)]*(len(result)+len(polynomial)-1)
        for i, a in enumerate(result):
            for j, b in enumerate(polynomial):
                updated[i+j] += a*b
        result = updated
    return result


def derivative(polynomial):
    return [i*coefficient for i, coefficient in enumerate(polynomial)][1:]


def integral(*polynomials):
    return sum((coefficient/F(i+1) for i, coefficient in
                enumerate(product(*polynomials))), F(0))


def exact_ritz_integrals(n):
    """Monomials x²(1-x)²(2x-1)^j, with exact rational integration."""
    if not 1 <= n <= 4:
        raise ValueError("This exact rational search supports 1 to 4 modes")
    base = [F(0), F(0), F(1), F(-2), F(1)]
    factor = [F(-1), F(2)]
    polynomials = [product(base, *(factor for _ in range(j))) for j in range(n)]
    slopes = [derivative(p) for p in polynomials]
    curves = [derivative(p) for p in slopes]
    mass = [[integral(a, b) for b in polynomials] for a in polynomials]
    bending = [[integral(a, b) for b in curves] for a in curves]
    tensor = {}
    for i, j, k, ell in itertools.product(range(n), repeat=4):
        tensor[i, j, k, ell] = (
            integral(slopes[i], curves[j], curves[k], slopes[ell])
            + integral(slopes[i], slopes[j], curves[k], curves[ell]))
    return mass, bending, tensor


def numerical_search(n, starts=40, seed=2026):
    mass, bending, exact = exact_ritz_integrals(n)
    m = np.asarray(mass, dtype=float)
    k = np.asarray(bending, dtype=float)
    tensor = np.empty((n, n, n, n))
    for index, value in exact.items():
        tensor[index] = float(value)
    eigenvalues, vectors = eigh(k, m)
    if np.min(eigenvalues) <= 0:
        raise ArithmeticError("The Ritz bending matrix is not positive definite")
    sqrt_eigenvalues = np.sqrt(eigenvalues)

    def flux(z):
        z = z/np.linalg.norm(z)
        coefficients = vectors @ (z/sqrt_eigenvalues)
        test = vectors @ z
        return np.einsum("ijkl,i,j,k,l", tensor, coefficients, coefficients,
                         coefficients, test, optimize=True)

    rng = np.random.default_rng(seed)
    results = [minimize(flux, z, method="BFGS", options={"maxiter": 500, "gtol": 1e-9})
               for z in rng.normal(size=(starts, n))]
    best = min(results, key=lambda value: value.fun)
    if not np.isfinite(best.fun):
        raise ArithmeticError("Non-finite virial search result")
    z = best.x/np.linalg.norm(best.x)
    return {"modes": n, "starts": starts, "seed": seed,
            "candidate_minimum": float(best.fun), "normalized_coefficients": z.tolist(),
            "converged_starts": sum(bool(item.success) for item in results),
            "eigenvalues": eigenvalues.tolist(),
            "note": "The optimizer is numerical; this is not a certified global minimum."}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--starts", type=int, default=40)
    parser.add_argument("--output", type=Path,
                        default=Path(__file__).with_name("edp079_virial_multimodal_results.json"))
    args = parser.parse_args()
    if args.starts < 1:
        parser.error("At least one optimizer start is required")
    result = [numerical_search(n, args.starts) for n in (2, 3, 4)]
    args.output.write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print(json.dumps(result), flush=True)


if __name__ == "__main__":
    main()

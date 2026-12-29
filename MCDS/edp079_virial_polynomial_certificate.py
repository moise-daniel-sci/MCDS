"""Exact rational virial counterexample in a smooth polynomial Ritz space."""

import argparse
from fractions import Fraction as F
import json
from pathlib import Path

import edp079_virial_rational_certificate as exact


COEFFICIENTS = (
    (8, 0, 5, 0, 2, 0, 1, 0, 1, 0, 0, 0),
    (0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0),
    (0, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0),
)

COMPACT_TEST = (F(88607, 1000), F(416109, 1000), F(467057, 1000))


def shifted_legendre(count):
    if count < 2:
        raise ValueError("At least two shifted Legendre polynomials are required")
    polynomials = [[F(1)], [F(-1), F(2)]]
    for degree in range(1, count - 1):
        first = exact.poly_product([F(-1), F(2)], polynomials[degree])
        second = polynomials[degree - 1] + [F(0)] * (
            len(first) - len(polynomials[degree - 1]))
        polynomials.append([((2*degree + 1)*a - degree*b) / (degree + 1)
                            for a, b in zip(first, second)])
    return polynomials


def derivative(polynomial):
    return [i*coefficient for i, coefficient in enumerate(polynomial)][1:]


def polynomial_basis(coefficients):
    if len(coefficients) != 3 or any(len(row) != 12 for row in coefficients):
        raise ValueError("The witness requires three 12-term coefficient vectors")
    legendre = shifted_legendre(12)
    clamped = [F(0), F(0), F(1), F(-2), F(1)]
    result = []
    for row in coefficients:
        polynomial = [F(0)] * 12
        for coefficient, term in zip(row, legendre):
            for i, value in enumerate(term):
                polynomial[i] += F(coefficient) * value
        result.append(exact.poly_product(clamped, polynomial))
    return result


def polynomial_forms(coefficients):
    basis = polynomial_basis(coefficients)
    slopes = [derivative(p) for p in basis]
    curves = [derivative(p) for p in slopes]
    mass = [[exact.integral(a, b) for b in basis] for a in basis]
    bending = [[exact.integral(a, b) for b in curves] for a in curves]
    p, q = slopes[0], curves[0]
    flux = [exact.integral(p, q, q, slopes[i]) + exact.integral(p, p, q, curves[i])
            for i in range(3)]
    return mass, bending, flux


def verify_certificate(result):
    coefficients = [[F(value) for value in row] for row in result["basis_coefficients"]]
    return exact.verify_forms(*polynomial_forms(coefficients), result)


def verify_compact_forms(mass, bending, flux, test):
    """Verify a coarser rational square-root approximation with a negative margin."""
    if not exact.positive_definite(mass) or not exact.positive_definite(bending):
        raise ArithmeticError("Mass or bending matrix is not positive definite")
    mass_inverse = exact.inverse(mass)
    a = exact.matmul(mass_inverse, bending)
    a2 = exact.matmul(a, a)
    identity = [[F(i == j) for j in range(3)] for i in range(3)]
    krylov = [[identity[i][0], a[i][0], a2[i][0]] for i in range(3)]
    coefficients = exact.matmul(exact.inverse(krylov), [[value] for value in test])
    b = [[sum((coefficients[k][0] * matrix[i][j]
               for k, matrix in enumerate((identity, a, a2))), F(0))
          for j in range(3)] for i in range(3)]
    if not exact.positive_definite(exact.matmul(
            mass, [[b[i][j] - identity[i][j] for j in range(3)] for i in range(3)])):
        raise ArithmeticError("The square-root approximation is not above one")
    b2 = exact.matmul(b, b)
    residual = [[a[i][j] - b2[i][j] for j in range(3)] for i in range(3)]
    residual2 = exact.matmul(residual, residual)
    trace = sum((residual2[i][i] for i in range(3)), F(0))
    force_norm_sq = exact.matmul([flux], exact.matmul(
        mass_inverse, [[value] for value in flux]))[0][0]
    if not (0 <= trace < 4 and 0 <= force_norm_sq < 798**2
            and 0 <= mass[0][0] < F(13, 50)**2):
        raise ArithmeticError("Compact residual or norm bounds failed")
    approximate_flux = sum((flux[i] * test[i] for i in range(3)), F(0))
    upper_bound = approximate_flux + 798 * F(13, 50) * 2
    if upper_bound >= 0:
        raise ArithmeticError("The compact certificate does not give a negative bound")
    return upper_bound, [coefficient[0] for coefficient in coefficients]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path(__file__).with_name(
        "edp079_virial_polynomial_certificate_results.json"))
    parser.add_argument("--verify-only", action="store_true")
    args = parser.parse_args()
    if args.verify_only:
        result = json.loads(args.output.read_text(encoding="utf-8"))
    else:
        coefficients = [[F(value) for value in row] for row in COEFFICIENTS]
        result = exact.certify_forms(*polynomial_forms(coefficients))
        result["basis_coefficients"] = [[str(value) for value in row] for row in coefficients]
        result["basis_definition"] = "x^2*(1-x)^2 times shifted Legendre polynomials"
        result["note"] = "Exact rational inequalities with analytic spectral comparison; not a Lean certificate."
    bound = verify_certificate(result)
    compact_coefficients = [[F(value) for value in row]
                            for row in result["basis_coefficients"]]
    compact_bound, _ = verify_compact_forms(
        *polynomial_forms(compact_coefficients), COMPACT_TEST)
    if not args.verify_only:
        args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(f"Verified negative upper bound: {float(bound):.12g}; "
          f"normalized: {float(F(result['normalized_upper_bound'])):.12g}", flush=True)
    print(f"Verified compact rational upper bound: {float(compact_bound):.12g}", flush=True)


if __name__ == "__main__":
    main()

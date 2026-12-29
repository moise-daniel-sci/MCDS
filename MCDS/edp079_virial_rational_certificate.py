"""Exact rational certificate for a three-dimensional Hermite Ritz witness.

The square-root comparison uses the mass inner product. All certificate
inequalities are checked with Fraction; floating point only chooses the
rational Hermite functions and an approximating polynomial.
"""

import argparse
from fractions import Fraction as F
import json
import math
from pathlib import Path

import mpmath as mp
import numpy as np

import edp079_real_transport_spectrum as modes


def matmul(a, b):
    return [[sum((a[i][k] * b[k][j] for k in range(len(b))), F(0))
             for j in range(len(b[0]))] for i in range(len(a))]


def inverse(a):
    n = len(a)
    rows = [list(row) + [F(i == j) for j in range(n)] for i, row in enumerate(a)]
    for i in range(n):
        pivot = next((j for j in range(i, n) if rows[j][i]), None)
        if pivot is None:
            raise ArithmeticError("Singular rational matrix")
        rows[i], rows[pivot] = rows[pivot], rows[i]
        scale = rows[i][i]
        rows[i] = [x / scale for x in rows[i]]
        for j in range(n):
            if j != i:
                scale = rows[j][i]
                rows[j] = [x - scale * y for x, y in zip(rows[j], rows[i])]
    return [row[n:] for row in rows]


def determinant(a):
    if len(a) == 1:
        return a[0][0]
    return sum(((-1) ** j * a[0][j] * determinant(
        [row[:j] + row[j + 1:] for row in a[1:]])
        for j in range(len(a))), F(0))


def positive_definite(a):
    if any(a[i][j] != a[j][i] for i in range(len(a)) for j in range(len(a))):
        raise ArithmeticError("The exact matrix is not symmetric")
    return all(determinant([row[:k] for row in a[:k]]) > 0
               for k in range(1, len(a) + 1))


def poly_product(*polynomials):
    result = [F(1)]
    for polynomial in polynomials:
        out = [F(0)] * (len(result) + len(polynomial) - 1)
        for i, x in enumerate(result):
            for j, y in enumerate(polynomial):
                out[i + j] += x * y
        result = out
    return result


def integral(*polynomials):
    return sum((x / (i + 1) for i, x in enumerate(poly_product(*polynomials))), F(0))


def local_fields(values, h):
    v0, s0, v1, s1 = values
    p = [v0, h * s0, -3*v0 - 2*h*s0 + 3*v1 - h*s1,
         2*v0 + h*s0 - 2*v1 + h*s1]
    slope = [i * p[i] / h for i in range(1, 4)]
    curve = [i * slope[i] / h for i in range(1, 3)]
    return p, slope, curve


def exact_forms(basis, elements):
    h = F(1, elements)
    mass = [[F(0) for _ in range(3)] for _ in range(3)]
    bending = [[F(0) for _ in range(3)] for _ in range(3)]
    flux = [F(0) for _ in range(3)]
    for element in range(elements):
        fields = [local_fields(row[2*element:2*element+4], h) for row in basis]
        p, q = fields[0][1:]
        for i in range(3):
            vi, si, ci = fields[i]
            flux[i] += h * (integral(p, q, q, si) + integral(p, p, q, ci))
            for j in range(3):
                vj, _, cj = fields[j]
                mass[i][j] += h * integral(vi, vj)
                bending[i][j] += h * integral(ci, cj)
    return mass, bending, flux


def approximate_basis(coefficients, elements, digits):
    """Choose rational nodal values; the subsequent proof does not use this approximation."""
    with mp.workdps(100):
        roots = [mp.findroot(lambda x: mp.cos(x) - 1/mp.cosh(x),
                             (i + mp.mpf("1.5")) * mp.pi)
                 for i in range(len(coefficients))]
        nodal = np.zeros((3, 2 * (elements + 1)))
        for i in range(1, elements):
            x = mp.mpf(i) / elements
            for coefficient, root in zip(coefficients, roots):
                value, slope, _ = modes.mode_fields(root, x)
                for power in range(3):
                    weight = mp.mpf(coefficient) * (root / roots[-1]) ** (2 * power)
                    nodal[power, 2*i] += float(weight * value)
                    nodal[power, 2*i + 1] += float(weight * slope)
    h = 1 / elements
    local_mass = h / 420 * np.array([
        [156, 22*h, 54, -13*h],
        [22*h, 4*h*h, 13*h, -3*h*h],
        [54, 13*h, 156, -22*h],
        [-13*h, -3*h*h, -22*h, 4*h*h],
    ])

    def inner(x, y):
        return sum(x[2*i:2*i+4] @ local_mass @ y[2*i:2*i+4]
                   for i in range(elements))

    for i in range(3):
        for j in range(i):
            nodal[i] -= inner(nodal[i], nodal[j]) * nodal[j]
        norm = math.sqrt(inner(nodal[i], nodal[i]))
        if norm <= 1e-14:
            raise ArithmeticError("The tentative Hermite basis has insufficient rank")
        nodal[i] /= norm
    return [[F(f"{value:.{digits}f}") for value in row] for row in nodal]


def sqrt_ceiling(value):
    if value < 0:
        raise ArithmeticError("Negative squared norm")
    n = math.isqrt(value.numerator // value.denominator)
    return n if F(n*n) == value else n + 1


def certify_forms(mass, bending, flux):
    if not positive_definite(mass) or not positive_definite(bending):
        raise ArithmeticError("Mass or bending matrix is not positive definite")
    mass_inv = inverse(mass)
    a = matmul(mass_inv, bending)
    scale = F(100_000_000)
    scaled = [[x / scale for x in row] for row in a]
    scaled2 = matmul(scaled, scaled)
    with mp.workdps(100):
        def as_mp(x):
            return mp.mpf(x.numerator) / x.denominator
        eigs = mp.eig(mp.matrix([[as_mp(x) for x in row] for row in a]),
                      left=False, right=False)
        if any(abs(mp.im(x)) > mp.mpf("1e-50") or mp.re(x) <= 0 for x in eigs):
            raise ArithmeticError("Invalid approximate eigenvalues")
        eigs = sorted(mp.re(x) for x in eigs)
        interpolation = mp.matrix([[1, x / as_mp(scale), (x / as_mp(scale))**2]
                                   for x in eigs])
        coeff = mp.lu_solve(interpolation, mp.matrix([mp.sqrt(x) for x in eigs]))
        coeff = [F(mp.nstr(x, 45)) for x in coeff]
    identity = [[F(i == j) for j in range(3)] for i in range(3)]
    b = [[coeff[0]*identity[i][j] + coeff[1]*scaled[i][j] + coeff[2]*scaled2[i][j]
          for j in range(3)] for i in range(3)]
    mb_minus_m = matmul(mass, [[b[i][j] - identity[i][j] for j in range(3)]
                               for i in range(3)])
    if not positive_definite(mb_minus_m):
        raise ArithmeticError("The rational square-root approximation is not above one")
    b2 = matmul(b, b)
    residual = [[a[i][j] - b2[i][j] for j in range(3)] for i in range(3)]
    residual2 = matmul(residual, residual)
    trace = sum((residual2[i][i] for i in range(3)), F(0))
    if trace < 0:
        raise ArithmeticError("Negative exact residual trace")
    delta = F(0) if trace == 0 else F(1)
    if delta * delta < trace:
        raise ArithmeticError("The square-root approximation is too inaccurate")
    while trace > 0 and (delta / 10) ** 2 >= trace:
        delta /= 10
    g_norm_sq = matmul([flux], matmul(mass_inv, [[x] for x in flux]))[0][0]
    g_bound = sqrt_ceiling(g_norm_sq)
    u_bound = sqrt_ceiling(mass[0][0])
    approximate_flux = sum((flux[i] * b[i][0] for i in range(3)), F(0))
    margin = approximate_flux + g_bound * delta * u_bound
    if margin >= 0:
        raise ArithmeticError("The rational error bound does not certify a negative flux")
    return {
        "square_root_polynomial": [str(x) for x in coeff],
        "polynomial_scale": str(scale),
        "residual_trace": str(trace),
        "residual_bound": str(delta),
        "force_dual_norm_bound": g_bound,
        "profile_mass_norm_bound": u_bound,
        "approximate_flux": str(approximate_flux),
        "certified_upper_bound": str(margin),
        "normalized_upper_bound": str(margin / bending[0][0]**2),
        "approximate_flux_float": float(approximate_flux),
        "certified_upper_bound_float": float(margin),
        "note": "Exact rational inequalities, with an analytic square-root comparison; not a Lean certificate.",
    }


def certify(basis, elements):
    result = certify_forms(*exact_forms(basis, elements))
    result["elements"] = elements
    result["basis_nodal_coefficients"] = [[str(x) for x in row] for row in basis]
    return result


def verify_forms(mass, bending, flux, result):
    """Recheck exact forms and a rational square-root approximation."""
    coeff = [F(value) for value in result["square_root_polynomial"]]
    scale = F(result["polynomial_scale"])
    if len(coeff) != 3 or scale <= 0:
        raise ValueError("Invalid square-root polynomial")
    if not positive_definite(mass) or not positive_definite(bending):
        raise ArithmeticError("Mass or bending matrix is not positive definite")
    mass_inv = inverse(mass)
    a = matmul(mass_inv, bending)
    scaled = [[x / scale for x in row] for row in a]
    scaled2 = matmul(scaled, scaled)
    identity = [[F(i == j) for j in range(3)] for i in range(3)]
    b = [[coeff[0]*identity[i][j] + coeff[1]*scaled[i][j] + coeff[2]*scaled2[i][j]
          for j in range(3)] for i in range(3)]
    if not positive_definite(matmul(
            mass, [[b[i][j] - identity[i][j] for j in range(3)] for i in range(3)])):
        raise ArithmeticError("The square-root approximation is not above one")
    b2 = matmul(b, b)
    residual = [[a[i][j] - b2[i][j] for j in range(3)] for i in range(3)]
    residual2 = matmul(residual, residual)
    trace = sum((residual2[i][i] for i in range(3)), F(0))
    delta = F(result["residual_bound"])
    if trace < 0 or delta < 0 or trace > delta**2:
        raise ArithmeticError("Invalid square-root residual bound")
    g_norm_sq = matmul([flux], matmul(mass_inv, [[x] for x in flux]))[0][0]
    g_bound = result["force_dual_norm_bound"]
    u_bound = result["profile_mass_norm_bound"]
    if g_bound < 0 or u_bound < 0 or g_norm_sq > g_bound**2 or mass[0][0] > u_bound**2:
        raise ArithmeticError("Invalid norm bound")
    approximate_flux = sum((flux[i] * b[i][0] for i in range(3)), F(0))
    margin = approximate_flux + g_bound * delta * u_bound
    if (trace != F(result["residual_trace"])
            or approximate_flux != F(result["approximate_flux"])
            or margin != F(result["certified_upper_bound"])
            or margin / bending[0][0]**2 != F(result["normalized_upper_bound"])
            or margin >= 0):
        raise ArithmeticError("The stored negative-flux certificate does not verify")
    return margin


def verify_certificate(result):
    """Recheck a saved Hermite witness using rational arithmetic only."""
    elements = result["elements"]
    if elements < 2:
        raise ValueError("Invalid element count")
    basis = [[F(value) for value in row] for row in result["basis_nodal_coefficients"]]
    if len(basis) != 3 or any(len(row) != 2 * (elements + 1) for row in basis):
        raise ValueError("The Hermite witness must have three complete nodal vectors")
    if any(row[0] or row[1] or row[-2] or row[-1] for row in basis):
        raise ValueError("The Hermite witness is not clamped")
    return verify_forms(*exact_forms(basis, elements), result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--elements", type=int, default=40)
    parser.add_argument("--digits", type=int, default=10)
    parser.add_argument("--output", type=Path, default=Path(__file__).with_name(
        "edp079_virial_rational_certificate_results.json"))
    parser.add_argument("--verify-only", action="store_true",
                        help="Verify the saved certificate using rational arithmetic")
    args = parser.parse_args()
    if args.verify_only:
        saved = json.loads(args.output.read_text(encoding="utf-8"))
        print(f"Verified exact upper bound: {verify_certificate(saved)}", flush=True)
        return
    if args.elements < 2 or args.digits < 1:
        parser.error("At least two elements and one decimal digit are required")
    source = Path(__file__).with_name("edp079_biharmonic_virial_search_results.json")
    row = next(item for item in json.loads(source.read_text(encoding="utf-8"))["results"]
               if item["modes"] == 40)
    basis = approximate_basis(row["rational_modal_coefficients"], args.elements, args.digits)
    result = certify(basis, args.elements)
    verify_certificate(result)
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({key: value for key, value in result.items()
                      if key.endswith("_float") or key == "residual_bound"}), flush=True)


if __name__ == "__main__":
    main()

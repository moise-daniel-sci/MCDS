"""Clamped tangent spectra: high-precision assembly and crossing refinement.

The second additive compound finds *all* candidate imaginary-axis crossings
of the finite-dimensional pencil, subject to floating-point QZ accuracy.
This is not an interval certificate or a proof for the infinite operator.
"""

import json
from pathlib import Path

import mpmath as mp
import numpy as np
from scipy.linalg import eig, eigvals
from scipy.optimize import brentq, curve_fit

MODES = (2, 3, 4, 5, 6, 8, 10, 12, 16)


def mode_fields(b, x):
    sigma = (mp.cosh(b) - mp.cos(b)) / (mp.sinh(b) - mp.sin(b))
    z = b * x
    value = mp.cosh(z) - mp.cos(z) - sigma * (mp.sinh(z) - mp.sin(z))
    slope = b * (mp.sinh(z) + mp.sin(z) - sigma * (mp.cosh(z) - mp.cos(z)))
    curve = b**2 * (mp.cosh(z) + mp.cos(z) - sigma * (mp.sinh(z) + mp.sin(z)))
    return value, slope, curve


def matrices(count, order, dps):
    """Assemble from the repository's normalized clamped biharmonic modes."""
    with mp.workdps(dps):
        nodes, weights = mp.gauss_quadrature(order, "legendre")
        x = [(z + 1) / 2 for z in nodes]
        weights = [w / 2 for w in weights]
        roots = [
            mp.findroot(lambda b: mp.cos(b) - 1 / mp.cosh(b), (j + mp.mpf("1.5")) * mp.pi)
            for j in range(count)
        ]
        fields = [[], [], []]
        scales = []
        for root in roots:
            samples = [mode_fields(root, z) for z in x]
            scale = mp.sqrt(mp.fsum(w * a[0] ** 2 for w, a in zip(weights, samples)))
            scales.append(scale)
            for derivative in range(3):
                fields[derivative].append([a[derivative] / scale for a in samples])
        p = [2 * z * (1 - z) * (1 - 2 * z) for z in x]
        w0 = [2 * (1 - 6 * z + 6 * z**2) for z in x]
        exact = [mp.matrix(count) for _ in range(3)]
        mass = np.empty((count, count))
        stiffness = np.empty_like(mass)
        transport = np.empty_like(mass)
        for i in range(count):
            for j in range(count):
                exact[0][i, j] = mp.fsum(weights[k] * fields[0][i][k] * fields[0][j][k]
                                           for k in range(order))
                exact[2][i, j] = mp.fsum(weights[k] * fields[0][i][k] * fields[1][j][k]
                                                for k in range(order))
                exact[1][i, j] = mp.fsum(
                    weights[k] * (
                        13 * fields[2][i][k] * fields[2][j][k]
                        + w0[k]**2 * fields[1][i][k] * fields[1][j][k]
                        + 2 * p[k] * w0[k] * (
                            fields[1][i][k] * fields[2][j][k]
                            + fields[2][i][k] * fields[1][j][k])
                        + p[k]**2 * fields[2][i][k] * fields[2][j][k])
                    for k in range(order))
                mass[i, j] = float(exact[0][i, j])
                stiffness[i, j] = float(exact[1][i, j])
                transport[i, j] = float(exact[2][i, j])
        return roots, scales, mass, stiffness, transport, exact


def additive_compound(a):
    """Matrix of A acting on the exterior square: eigenvalues λ_i+λ_j."""
    n = len(a)
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    out = np.zeros((len(pairs), len(pairs)))
    for r, (i, j) in enumerate(pairs):
        for c, (k, ell) in enumerate(pairs):
            out[r, c] = (
                a[i, k] * (j == ell) - a[i, ell] * (j == k)
                - a[j, k] * (i == ell) + a[j, ell] * (i == k)
            )
    return out


def generator(mass, stiffness, transport, kappa):
    n = len(mass)
    return np.block([
        [np.zeros((n, n)), np.eye(n)],
        [-np.linalg.solve(mass, stiffness + kappa * transport), -np.eye(n)],
    ])


def max_real(mass, stiffness, transport, kappa):
    return np.max(eigvals(generator(mass, stiffness, transport, kappa)).real)


def crossings(mass, stiffness, transport):
    n = len(mass)
    a0 = generator(mass, stiffness, transport, 0)
    a1 = np.block([
        [np.zeros((n, n)), np.zeros((n, n))],
        [-np.linalg.solve(mass, transport), np.zeros((n, n))],
    ])
    # A horizontal transition of a real conjugate pair makes λ + λ̄ = 0.
    # Other zero sums are rejected by checking the original pencil.
    roots = eigvals(additive_compound(a0), -additive_compound(a1))
    candidates = sorted(z.real for z in roots
                        if np.isfinite(z) and z.real > 0
                        and abs(z.imag) < 1e-5 * max(1, abs(z.real)))
    for kappa in candidates:
        rate = max_real(mass, stiffness, transport, kappa)
        if abs(rate) > 2e-5:
            continue
        step = max(0.01, kappa * 1e-5)
        lo, hi = kappa - step, kappa + step
        if max_real(mass, stiffness, transport, lo) < 0 < max_real(mass, stiffness, transport, hi):
            return brentq(lambda k: max_real(mass, stiffness, transport, k), lo, hi, xtol=1e-8), len(candidates)
    raise RuntimeError(f"No verified loss-of-stability crossing among {len(candidates)} candidates")


def refine_crossing(exact, n, kappa, omega, dps):
    """Solve the complex characteristic equation at λ=iω in multiprecision."""
    m, k, g = exact
    with mp.workdps(dps):
        scales = [mp.sqrt(k[i, i]) for i in range(n)]

        def determinant(a, b):
            matrix = mp.matrix([
                [(k[i, j] + a * g[i, j] + (-b**2 + mp.j * b) * m[i, j])
                 / (scales[i] * scales[j]) for j in range(n)]
                for i in range(n)
            ])
            det = mp.det(matrix)
            return det.real, det.imag

        root = mp.findroot(determinant, (mp.mpf(kappa), mp.mpf(omega)), tol=mp.mpf("1e-40"))
        residual = determinant(*root)
        if max(map(abs, residual)) > mp.mpf("1e-35"):
            raise ArithmeticError("High-precision crossing refinement did not converge")
        return tuple(root)


def run():
    coarse = matrices(16, 120, 60)
    roots, scales, mass, stiffness, transport, exact = matrices(16, 160, 80)
    errors = [float(np.max(np.abs(a - b))) for a, b in zip(coarse[2:5], (mass, stiffness, transport))]
    with mp.workdps(55):
        precise_errors = [
            float(max(abs(coarse[5][i][j, k] - exact[i][j, k])
                      for j in range(16) for k in range(16)))
            for i in range(3)
        ]
    assert np.allclose(coarse[2], mass, rtol=1e-12, atol=1e-12)
    assert np.allclose(coarse[3], stiffness, rtol=1e-12, atol=1e-8)
    assert np.allclose(coarse[4], transport, rtol=1e-12, atol=1e-12)
    assert np.linalg.norm(mass - np.eye(16), np.inf) < 1e-12
    assert np.linalg.norm(transport + transport.T, np.inf) < 1e-12
    assert np.linalg.norm(stiffness - stiffness.T, np.inf) < 1e-8
    print("Max high-precision assembly differences (M,K,G), 120/60 versus 160/80:",
          precise_errors, flush=True)
    results = []
    for n in MODES:
        m, k, g = (a[:n, :n] for a in (mass, stiffness, transport))
        assert np.linalg.eigvalsh(k)[0] > 0
        threshold, candidate_count = crossings(m, k, g)
        assert all(max_real(m, k, g, threshold * f) < 0
                   for f in np.linspace(0, 0.99, 65))
        a = generator(m, k, g, threshold)
        eigenvalues, left, vectors = eig(a, left=True, right=True)
        index = np.argmax(eigenvalues.real)
        lam = eigenvalues[index]
        if lam.imag < 0:
            index = np.argmin(np.abs(eigenvalues - lam.conjugate()))
            lam = eigenvalues[index]
        refined = refine_crossing(exact, n, threshold, abs(lam.imag), 70)
        with mp.workdps(70):
            refined_text = [mp.nstr(value, 30) for value in refined]
            coarse_refined = refine_crossing(coarse[5], n, threshold, abs(lam.imag), 55)
            refined_difference = abs(refined[0] - coarse_refined[0])
        assert abs(float(refined[0]) - threshold) < 1e-5
        q = vectors[:n, index]
        q /= np.linalg.norm(q)
        q *= np.exp(-1j * np.angle(q[np.argmax(np.abs(q))]))
        residual = np.linalg.norm((lam**2 * m + lam * m + k + threshold * g) @ q) / (
            (abs(lam)**2 * np.linalg.norm(m, 2) + abs(lam) * np.linalg.norm(m, 2)
             + np.linalg.norm(k, 2) + threshold * np.linalg.norm(g, 2)) * np.linalg.norm(q))
        assert residual < 1e-12
        with mp.workdps(80):
            profile = []
            for i in range(101):
                x = mp.mpf(i) / 100
                z = sum(complex(q[j]) * float(mode_fields(roots[j], x)[0] / scales[j])
                        for j in range(n))
                profile.append([i / 100, z.real, z.imag])
        item = {
            "N": n, "kappa": threshold, "frequency": float(lam.imag),
            "refined_kappa_70_digits_arithmetic": refined_text[0],
            "refined_frequency_70_digits_arithmetic": refined_text[1],
            "refined_crossing_quadrature_difference": float(refined_difference),
            "growth_rate": float(lam.real), "mass_condition": float(np.linalg.cond(m)),
            "stiffness_condition": float(np.linalg.cond(k)), "pencil_residual": float(residual),
            "eigenvalue_condition": float(1 / abs(np.vdot(left[:, index], vectors[:, index]))),
            "candidate_count": candidate_count,
            "modal_coefficients": [[float(z.real), float(z.imag)] for z in q],
            "profile": profile,
        }
        results.append(item)
        print(f"N={n:2d} kappa={threshold:.9f} omega={lam.imag:.9f} "
              f"cond(K)={item['stiffness_condition']:.4g} residual={residual:.2g} "
              f"candidates={candidate_count}", flush=True)
    xref = np.array(results[-1]["profile"])
    zref = xref[:, 1] + 1j * xref[:, 2]
    for item in results:
        p = np.array(item["profile"])
        z = p[:, 1] + 1j * p[:, 2]
        item["profile_overlap_N16"] = float(
            abs(np.trapezoid(zref.conj() * z, p[:, 0]))
            / np.sqrt(np.trapezoid(abs(zref)**2, p[:, 0])
                      * np.trapezoid(abs(z)**2, p[:, 0])))
    fits = []
    for start in (6, 8):
        samples = [v for v in results if v["N"] >= start]
        ns = np.array([v["N"] for v in samples])
        ks = np.array([v["kappa"] for v in samples])
        fit, _ = curve_fit(lambda n, limit, a, p: limit + a * n**(-p), ns, ks,
                           p0=(8288.31, -1e6, 6.7), maxfev=100000,
                           bounds=([8000, -1e9, 0.1], [8600, 0, 15]))
        fits.append({"N_min": start, "limit": fit[0], "amplitude": fit[1], "power": fit[2]})
        print(f"Tail fit N>={start}: limit={fit[0]:.6f}, power={fit[2]:.4f}", flush=True)
    output = {"assembly": {"orders": [120, 160], "digits": [60, 80],
                           "max_abs_float_differences_M_K_G": errors,
                           "max_abs_mpmath_differences_M_K_G": precise_errors},
              "description": "L=rho=gamma=c=1, epsilon=13, nu=0, fixed polynomial background; QZ and eigenvectors float64; determinant crossing refined at 70 digits",
              "tail_fits": fits, "results": results}
    path = Path(__file__).with_name("edp079_real_transport_spectrum_results.json")
    path.write_text(json.dumps(output, indent=2, allow_nan=False) + "\n", encoding="utf-8")
    print("Saved", path, flush=True)


if __name__ == "__main__":
    run()

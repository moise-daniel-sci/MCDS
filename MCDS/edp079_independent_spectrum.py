"""Independent C1 cubic-Hermite tangent spectrum; numerical, not certified."""

import json
from pathlib import Path

import matplotlib
import numpy as np
from scipy import sparse
from scipy.linalg import eigvals
from scipy.optimize import brentq, minimize_scalar
from scipy.sparse.linalg import eigs

matplotlib.use("Agg")
from matplotlib import pyplot as plt

VISCOSITIES = (0.0, 0.0001, 0.001, 0.005, 0.01, 0.02, 0.05, 0.1,
               0.2, 0.5, 1.0, 2.0, 5.0)


def assemble(elements):
    """Assemble on a uniform mesh, eliminating both endpoint degrees of freedom."""
    h = 1.0 / elements
    dofs = 2 * (elements + 1)
    matrices = [np.zeros((dofs, dofs)) for _ in range(4)]
    nodes, weights = np.polynomial.legendre.leggauss(6)
    for element in range(elements):
        indices = np.arange(2 * element, 2 * element + 4)
        local = [np.zeros((4, 4)) for _ in matrices]
        for node, weight in zip(nodes, weights):
            s = (node + 1) / 2
            x = (element + s) * h
            value = np.array([1 - 3*s**2 + 2*s**3, s - 2*s**2 + s**3,
                              3*s**2 - 2*s**3, -s**2 + s**3])
            slope = np.array([-6*s + 6*s**2, 1 - 4*s + 3*s**2,
                              6*s - 6*s**2, -2*s + 3*s**2]) / h
            curve = np.array([-6 + 12*s, -4 + 6*s,
                              6 - 12*s, -2 + 6*s]) / h**2
            p = 2*x*(1-x)*(1-2*x)
            w = 2*(1-6*x+6*x**2)
            terms = (np.outer(value, value),
                     13*np.outer(curve, curve) + w*w*np.outer(slope, slope)
                     + 2*p*w*(np.outer(slope, curve) + np.outer(curve, slope))
                     + p*p*np.outer(curve, curve),
                     np.outer(value, slope),
                     np.outer(slope, slope))
            for block, term in zip(local, terms):
                block += weight * h / 2 * term
        for matrix, block in zip(matrices, local):
            matrix[np.ix_(indices, indices)] += block
    return tuple(sparse.csc_matrix(a[2:-2, 2:-2]) for a in matrices)


def eigensystem(mass, stiffness, transport, gradient, nu, kappa, sigma=190j):
    """Modes nearest sigma in the generalized first-order pencil."""
    n = mass.shape[0]
    zero = sparse.csc_matrix((n, n))
    eye = sparse.eye(n, format="csc")
    a = sparse.bmat([[zero, eye],
                     [-stiffness - kappa*transport, -mass - nu*gradient]], format="csc")
    b = sparse.block_diag((eye, mass), format="csc")
    values, vectors = eigs(a, M=b, k=8, sigma=sigma, tol=1e-10)
    index = np.argmax(values.real)
    return values[index], vectors[:n, index]


def crossing(matrices, nu):
    """Locate first observed sign change in the low-frequency search window."""
    def rate(kappa):
        return eigensystem(*matrices, nu, kappa)[0].real

    previous_k = 0.0
    previous_rate = rate(previous_k)
    if previous_rate >= 0:
        raise ArithmeticError("Unstable at zero transport")
    for kappa in np.linspace(500, 30000, 60):
        current_rate = rate(kappa)
        if current_rate >= 0:
            root = brentq(rate, previous_k, kappa, xtol=1e-7)
            value, q = eigensystem(*matrices, nu, root)
            mass, stiffness, transport, gradient = matrices
            residual = (value**2 * mass + value * (mass + nu*gradient)
                        + stiffness + root*transport) @ q
            denominator = (np.linalg.norm(stiffness @ q)
                           + abs(root)*np.linalg.norm(transport @ q)
                           + abs(value)**2*np.linalg.norm(mass @ q)
                           + abs(value)*np.linalg.norm((mass + nu*gradient) @ q))
            return {"kappa": root, "omega": abs(value.imag),
                    "growth_rate": value.real,
                    "relative_residual": np.linalg.norm(residual) / denominator,
                    "search_max_kappa": 30000, "scan_step": 500}
        previous_k, previous_rate = kappa, current_rate
    raise RuntimeError(f"No crossing found up to 30000 for nu={nu}")


def full_spectrum_eigenvalue(matrices, nu, kappa):
    """Rightmost mode from the dense QZ pencil."""
    mass, stiffness, transport, gradient = (matrix.toarray() for matrix in matrices)
    n = len(mass)
    zero = np.zeros_like(mass)
    eye = np.eye(n)
    a = np.block([[zero, eye],
                  [-stiffness - kappa*transport, -mass - nu*gradient]])
    b = np.block([[eye, zero], [zero, mass]])
    values = eigvals(a, b)
    if not np.all(np.isfinite(values)):
        raise ArithmeticError("Non-finite eigenvalues in the dense QZ check")
    return values[np.argmax(values.real)]


def full_spectrum_rate(matrices, nu, kappa):
    """Dense QZ cross-check independent of the shift-invert search."""
    return float(full_spectrum_eigenvalue(matrices, nu, kappa).real)


def run():
    results = []
    for elements in (20, 40, 80, 120):
        matrices = assemble(elements)
        if elements == 120:
            viscosities = VISCOSITIES
        elif elements in (40, 80):
            viscosities = (0.0, 0.0001, 0.001, 0.01, 0.1, 0.2, 0.927, 2.0, 5.0)
        else:
            viscosities = (0.0, 0.0001, 0.001, 0.01)
        for nu in viscosities:
            result = {"elements": elements, "nu": nu, **crossing(matrices, nu)}
            if elements == 20:
                grid = np.arange(0, result["kappa"] - 1, 500)
                rates = [full_spectrum_rate(matrices, nu, k) for k in grid]
                if max(rates) >= 0:
                    raise ArithmeticError("Earlier instability found in the dense scan")
                result["dense_scan_max_real"] = max(rates)
                result["dense_scan_count"] = len(rates)
            if elements in (20, 120):
                samples = (0.0, result["kappa"]/2, result["kappa"]-1,
                           result["kappa"]+1)
                rates = [full_spectrum_rate(matrices, nu, k) for k in samples]
                if max(rates[:-1]) >= 0 or rates[-1] <= 0:
                    raise ArithmeticError("Dense full-spectrum cross-check failed")
                result["dense_qz_samples"] = [
                    {"kappa": k, "max_real": rate} for k, rate in zip(samples, rates)
                ]
            results.append(result)
            print(f"M={elements:3} nu={nu:g}: kappa={result['kappa']:.8f} "
                  f"omega={result['omega']:.8f} residual={result['relative_residual']:.2e}",
                  flush=True)
    optimum = minimize_scalar(lambda nu: crossing(matrices, nu)["kappa"],
                              bounds=(0.5, 2.0), method="bounded",
                              options={"xatol": 0.002})
    if not optimum.success:
        raise ArithmeticError(f"Bounded minimization failed: {optimum.message}")
    candidate = crossing(matrices, optimum.x)
    rates = [full_spectrum_rate(matrices, optimum.x, candidate["kappa"] + offset)
             for offset in (-1, 1)]
    if rates[0] >= 0 or rates[1] <= 0:
        raise ArithmeticError("Dense full-spectrum check failed at the candidate minimum")
    fixed_transport = []
    for nu in (0.1, 0.2, 0.5, 5.0):
        value = full_spectrum_eigenvalue(matrices, nu, 6500)
        fixed_transport.append({"nu": nu, "kappa": 6500, "growth_rate": float(value.real),
                                "omega": float(abs(value.imag)),
                                "amplitude_time": float(1 / abs(value.real))})
    path = Path(__file__).with_name("edp079_independent_spectrum_results.json")
    path.write_text(json.dumps({"method": "uniform C1 cubic Hermite; six-point Gauss",
                                "parameters": "L=rho=gamma=c=1, epsilon=13",
                                "bounded_minimum": {"nu": optimum.x, **candidate,
                                                    "interval": [0.5, 2.0],
                                                    "dense_qz_rates_pm1": rates},
                                "fixed_transport": fixed_transport,
                                "results": results}, indent=2, allow_nan=False) + "\n",
                    encoding="utf-8")
    print(f"Bounded minimum [0.5, 2]: nu={optimum.x:.6f}, "
          f"kappa={candidate['kappa']:.6f}, omega={candidate['omega']:.6f}", flush=True)
    curve = [item for item in results if item["elements"] == 120]
    fig, axes = plt.subplots(2, 1, sharex=True, figsize=(7, 7), constrained_layout=True)
    for ax, key, label in ((axes[0], "kappa", "Observed threshold kappa"),
                           (axes[1], "omega", "Critical frequency omega")):
        ax.plot([item["nu"] for item in curve], [item[key] for item in curve], "o-")
        ax.set_xscale("symlog", linthresh=1e-4)
        ax.set_ylabel(label)
        ax.grid(True, which="both", alpha=0.3)
    axes[1].set_xlabel("Kelvin-Voigt coefficient nu (dimensionless)")
    fig.savefig(Path(__file__).with_name("edp079_viscosity_threshold.png"), dpi=160)
    plt.close(fig)


if __name__ == "__main__":
    run()

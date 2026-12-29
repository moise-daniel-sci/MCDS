"""Numerical strong and dual residual diagnostics for critical Ritz modes."""

import argparse
import json
from pathlib import Path

import mpmath as mp
import numpy as np
from scipy.linalg import eig

import edp079_real_transport_spectrum as modes
import edp079_reentrant_limit_cycle as model


def mode_fields_four(count, order, dps):
    with mp.workdps(dps):
        nodes, weights = mp.gauss_quadrature(order, "legendre")
        x = [(node+1)/2 for node in nodes]
        weights = [weight/2 for weight in weights]
        fields = [[] for _ in range(5)]
        roots = []
        for j in range(count):
            root = mp.findroot(lambda b: mp.cos(b)-1/mp.cosh(b),
                               (j+mp.mpf("1.5"))*mp.pi)
            roots.append(root)
            sigma = (mp.cosh(root)-mp.cos(root))/(mp.sinh(root)-mp.sin(root))
            samples = [modes.mode_fields(root, value) for value in x]
            scale = mp.sqrt(mp.fsum(weight*value[0]**2
                                    for weight, value in zip(weights, samples)))
            for derivative in range(3):
                fields[derivative].append([float(value[derivative]/scale) for value in samples])
            fields[3].append([float(root**3*(mp.sinh(root*z)-mp.sin(root*z)
                                    - sigma*(mp.cosh(root*z)+mp.cos(root*z)))/scale)
                              for z in x])
            fields[4].append([float(root**4*value[0]/scale) for value in samples])
        return (np.array([float(v) for v in x]), np.array([float(v) for v in weights]),
                *(np.array(field) for field in fields),
                np.array([float(root**4) for root in roots]))


def strong_residual(x, fields, coefficients, eigenvalue, nu, kappa=model.KAPPA):
    u, ux, uxx, uxxx, uxxxx = (coefficients @ field for field in fields)
    p = 2*x*(1-x)*(1-2*x)
    w = 2*(1-6*x+6*x*x)
    r = -12+24*x
    s = 24
    return ((13+p*p)*uxxxx + 4*p*w*uxxx
            + (3*w*w+4*p*r-eigenvalue*nu)*uxx
            + (4*w*r+2*p*s+kappa)*ux + (eigenvalue**2+eigenvalue)*u)


def diagnostic(n, tail, order, dps, nu=0.2):
    x, weights, phi, slope, curve, third, fourth, eigenvalues = mode_fields_four(
        n+tail, order, dps)
    data = x, weights, phi[:n], slope[:n], curve[:n]
    mass, stiffness, transport, gradient, bending = model.matrices(*data)
    zero = np.zeros_like(mass)
    eye = np.eye(n)
    left = np.block([[zero, eye],
                     [-stiffness-model.KAPPA*transport, -mass-nu*gradient]])
    right = np.block([[eye, zero], [zero, mass]])
    values, vectors = eig(left, right)
    index = np.argmax(values.real)
    eigenvalue = values[index]
    coefficients = vectors[:n, index]
    curvature_norm = np.sqrt(np.real(np.vdot(coefficients, (bending/13) @ coefficients)))
    coefficients /= curvature_norm
    residual = strong_residual(x, [f[:n] for f in (phi, slope, curve, third, fourth)],
                               coefficients, eigenvalue, nu)
    moments = (phi*weights) @ residual
    partial = np.sqrt(np.sum(np.abs(moments[n:])**2/eigenvalues[n:]))
    low_dual = np.sqrt(np.sum(np.abs(moments[:n])**2/eigenvalues[:n]))
    strong_norm = np.sqrt(np.sum(weights*np.abs(residual)**2))
    graph_norm = np.sqrt(np.sum(weights*np.abs(coefficients @ fourth[:n])**2))
    constant = abs(eigenvalue)**2 + (1+nu)*abs(eigenvalue) + model.KAPPA + 156
    return {"N": n, "tail_count": tail, "quadrature_order": order, "precision": dps,
            "nu": nu, "lambda": [float(eigenvalue.real), float(eigenvalue.imag)],
            "normalized_curvature": 1.0,
            "numerical_graph_norm": float(graph_norm),
            "numerical_strong_residual_norm": float(strong_norm),
            "numerical_partial_dual_residual": float(partial),
            "numerical_low_dual_residual": float(low_dual),
            "numerical_dual_upper_proxy": float(np.sqrt(
                low_dual**2 + strong_norm**2/eigenvalues[n])),
            "max_low_mode_moment": float(np.max(np.abs(moments[:n]))),
            "conditional_graph_bound": float(4*constant/35),
            "conditional_dual_bound": float(52*constant/(35*(n+1)**2)),
            "note": "Numerical diagnostics; analytic bounds rely on stated hypotheses and are not interval certificates."}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--modes", type=int, nargs="+", default=[8, 12])
    parser.add_argument("--tail", type=int, default=16)
    parser.add_argument("--order", type=int, default=200)
    parser.add_argument("--precision", type=int, default=80)
    parser.add_argument("--output", type=Path,
                        default=Path(__file__).with_name("edp079_critical_residual_results.json"))
    args = parser.parse_args()
    if min(args.modes) < 1 or args.tail < 1 or args.order < 1 or args.precision < 30:
        parser.error("Positive modes, tail and quadrature, and precision >= 30 are required")
    results = [diagnostic(n, args.tail, args.order, args.precision) for n in args.modes]
    args.output.write_text(json.dumps(results, indent=2)+"\n", encoding="utf-8")
    print(json.dumps(results), flush=True)


if __name__ == "__main__":
    main()

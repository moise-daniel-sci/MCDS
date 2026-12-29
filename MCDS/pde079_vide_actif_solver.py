#!/usr/bin/env python3
"""
Gate E (Verrou E) — High-Precision Spectral Reference Solver for PDE 079 (k = 0 .. 19)
Matches exact formal definitions in:
  - MCDS/EDP079ConcreteBiharmonicP9.lean
  - MCDS/PDE079VideActif.lean
"""

import csv
import json
import mpmath as mp

mp.mp.dps = 50


def solve_dimless_root(k: int):
    """
    Solve cosh(y) * cos(y) = 1 in the alternating clamped-root interval.
    Reformulated as cos(y) - sech(y) = 0 for overflow-free high-mode accuracy.
    """
    m = k // 2
    center = 2 * mp.pi * (m + 1)
    if k % 2 == 0:
        a = center - mp.pi / 2
        b = center
    else:
        a = center
        b = center + mp.pi / 2
    f = lambda y: mp.cos(y) - mp.sech(y)
    mid = mp.findroot(f, (a, b), solver="bisect", tol=mp.mpf("1e-20"))
    return mp.findroot(f, mid, tol=mp.mpf("1e-45"))


def modal_sigma(y):
    """
    Modal aspect ratio sigma_k = (cosh(y) - cos(y)) / (sinh(y) - sin(y)),
    written in overflow-free decaying-exponential form.
    """
    em = mp.exp(-y)
    num = mp.mpf("1") + em * em - mp.mpf("2") * em * mp.cos(y)
    den = mp.mpf("1") - em * em - mp.mpf("2") * em * mp.sin(y)
    return num / den


def one_minus_modal_sigma(y):
    """
    Exact overflow-free expression for 1 - sigma_k:
    1 - (1 + e^{-2y} - 2 e^{-y} cos y) / (1 - e^{-2y} - 2 e^{-y} sin y)
      = 2 e^{-y} (-e^{-y} + cos y - sin y) / (1 - e^{-2y} - 2 e^{-y} sin y).
    """
    em = mp.exp(-y)
    num = mp.mpf("2") * em * (-em + mp.cos(y) - mp.sin(y))
    den = mp.mpf("1") - em * em - mp.mpf("2") * em * mp.sin(y)
    return num / den


def raw_phi(y, sigma, oms, xi):
    """psi_k(xi) = cosh(y*xi) - cos(y*xi) - sigma*(sinh(y*xi) - sin(y*xi)) for L = 1."""
    term_grow = mp.mpf("0.5") * oms * mp.exp(y * xi)
    term_decay = mp.mpf("0.5") * (mp.mpf("1") + sigma) * mp.exp(-y * xi)
    return term_grow + term_decay - mp.cos(y * xi) + sigma * mp.sin(y * xi)


def raw_phi_x(y, sigma, oms, xi):
    """First derivative d/d(xi) psi_k(xi) for L = 1."""
    term_grow = mp.mpf("0.5") * oms * mp.exp(y * xi)
    term_decay = -mp.mpf("0.5") * (mp.mpf("1") + sigma) * mp.exp(-y * xi)
    return y * (term_grow + term_decay + mp.sin(y * xi) + sigma * mp.cos(y * xi))


def raw_phi_xx(y, sigma, oms, xi):
    """Second derivative d^2/d(xi)^2 psi_k(xi) for L = 1."""
    term_grow = mp.mpf("0.5") * oms * mp.exp(y * xi)
    term_decay = mp.mpf("0.5") * (mp.mpf("1") + sigma) * mp.exp(-y * xi)
    return (y ** 2) * (term_grow + term_decay + mp.cos(y * xi) - sigma * mp.sin(y * xi))


def compute_spectral_table(n_modes: int = 20):
    rows = []
    y0 = None
    for k in range(n_modes):
        y = solve_dimless_root(k)
        if k == 0:
            y0 = y
        sigma = modal_sigma(y)
        oms = one_minus_modal_sigma(y)

        # Clamped boundary condition guards at xi = 1 (xi = 0 holds identically)
        assert abs(raw_phi(y, sigma, oms, mp.mpf("1"))) < mp.mpf("1e-40"), f"BC phi(1)=0 failed at k={k}"
        assert abs(raw_phi_x(y, sigma, oms, mp.mpf("1"))) < mp.mpf("1e-40"), f"BC phi'(1)=0 failed at k={k}"

        n_panels = max(4, k // 2 + 3)
        pts = [mp.mpf(i) / n_panels for i in range(n_panels + 1)]

        norm_sq = mp.quad(lambda xi: raw_phi(y, sigma, oms, xi) ** 2, pts)
        grad_raw_sq = mp.quad(lambda xi: raw_phi_x(y, sigma, oms, xi) ** 2, pts)
        curv_raw_sq = mp.quad(lambda xi: raw_phi_xx(y, sigma, oms, xi) ** 2, pts)
        indur_raw = mp.quad(
            lambda xi: (raw_phi_x(y, sigma, oms, xi) ** 2) * (raw_phi_xx(y, sigma, oms, xi) ** 2),
            pts,
        )

        # P9 Biharmonic stiffness guard: int_0^1 (phi_k'')^2 dxi = y_k^4
        curv_ratio = curv_raw_sq / norm_sq
        assert abs(curv_ratio - (y ** 4)) / (y ** 4) < mp.mpf("1e-40"), f"P9 stiffness guard failed at k={k}"

        # Normalized quantities for L = 1:
        # G_{kk}(L) = L^(-2) * g_k,   S_{kkkk}(L) = L^(-7) * s_k
        g_k = grad_raw_sq / norm_sq
        s_k = indur_raw / (norm_sq ** 2)

        freq_ratio = (y / y0) ** 2
        eig_ratio = (y / y0) ** 4

        # Verify formal Lean bounds from clampedFreqRatio_bounds for k >= 1
        if k >= 1:
            low_bound = ((mp.mpf(k) + 1) / 2) ** 2
            high_bound = ((mp.mpf(k) + 2) / mp.mpf("1.5")) ** 2
            assert low_bound < freq_ratio < high_bound, f"Bound check failed at k={k}"
        else:
            low_bound = mp.mpf("1")
            high_bound = mp.mpf("1")

        rows.append(
            {
                "k": k,
                "y_k": y,
                "sigma_k": sigma,
                "omega_k_over_omega_0": freq_ratio,
                "omega_ratio_low_bound": low_bound,
                "omega_ratio_high_bound": high_bound,
                "lambda_k_over_lambda_0": eig_ratio,
                "g_k_L1": g_k,
                "s_k_L1": s_k,
            }
        )
    return rows


def main():
    rows = compute_spectral_table(20)

    header = (
        f"{'k':>2} | {'y_k = beta_k*L':>22} | {'omega_k / omega_0':>20} | "
        f"{'lambda_k / lambda_0':>22} | {'g_k (G_kk * L^2)':>20} | {'s_k (S_kkkk * L^7)':>22}"
    )
    print(header)
    print("-" * len(header))
    for r in rows:
        print(
            f"{r['k']:>2d} | "
            f"{mp.nstr(r['y_k'], 18):>22} | "
            f"{mp.nstr(r['omega_k_over_omega_0'], 16):>20} | "
            f"{mp.nstr(r['lambda_k_over_lambda_0'], 18):>22} | "
            f"{mp.nstr(r['g_k_L1'], 16):>20} | "
            f"{mp.nstr(r['s_k_L1'], 18):>22}"
        )

    csv_path = "pde079_vide_actif_spectrum_k0_19.csv"
    with open(csv_path, "w", newline="", encoding="utf-8") as f:
        writer = csv.writer(f)
        writer.writerow(
            [
                "k",
                "y_k",
                "sigma_k",
                "omega_k_over_omega_0",
                "omega_ratio_low_bound",
                "omega_ratio_high_bound",
                "lambda_k_over_lambda_0",
                "g_k_L1",
                "s_k_L1",
            ]
        )
        for r in rows:
            writer.writerow(
                [
                    r["k"],
                    mp.nstr(r["y_k"], 45),
                    mp.nstr(r["sigma_k"], 45),
                    mp.nstr(r["omega_k_over_omega_0"], 45),
                    mp.nstr(r["omega_ratio_low_bound"], 45),
                    mp.nstr(r["omega_ratio_high_bound"], 45),
                    mp.nstr(r["lambda_k_over_lambda_0"], 45),
                    mp.nstr(r["g_k_L1"], 45),
                    mp.nstr(r["s_k_L1"], 45),
                ]
            )

    json_path = "pde079_vide_actif_spectrum_k0_19.json"
    with open(json_path, "w", encoding="utf-8") as f:
        json.dump(
            [
                {key: (val if key == "k" else mp.nstr(val, 45)) for key, val in r.items()}
                for r in rows
            ],
            f,
            indent=2,
        )

    print(
        "\nAll boundary, P9 stiffness, and Lean ratio guards passed.\n"
        f"Exported tables to:\n  - {csv_path}\n  - {json_path}"
    )


if __name__ == "__main__":
    main()

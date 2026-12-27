# Protocole Verrou E (Gate E) - Scripts Python Reproductibles (PDE 079)

Ce document contient les deux scripts accompagnant le module formel Lean 4 `PDE079VideActif.lean` :
1. **pde079_vide_actif_solver.py** : solveur spectral haute précision (50 chiffres significatifs).
2. **pde079_vide_actif_falsification.py** : moteur de confrontation aux pics expérimentaux.

---

## 1. Solveur spectral 50 chiffres (`pde079_vide_actif_solver.py`)

~~~python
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
~~~

---

## 2. Moteur de falsification (`pde079_vide_actif_falsification.py`)

~~~python
#!/usr/bin/env python3
"""
Gate E (Verrou E) — Experimental Peak Confrontation & Falsification Engine
Implements the exact mathematical predicates from MCDS/PDE079VideActif.lean:
  - PDE079ActiveVacuumConsistency
  - not_activeVacuumConsistency_of_spectrum_violation
"""

import csv
import json
import math
from pathlib import Path


def load_reference_spectrum(json_path: Path):
    """Load the 50-digit reference spectrum generated by pde079_vide_actif_solver.py."""
    with open(json_path, "r", encoding="utf-8") as f:
        raw = json.load(f)
    ref = {}
    for row in raw:
        k = int(row["k"])
        ref[k] = {
            "y_k": float(row["y_k"]),
            "r_th": float(row["omega_k_over_omega_0"]),
            "r_low": float(row["omega_ratio_low_bound"]),
            "r_high": float(row["omega_ratio_high_bound"]),
            "g_k": float(row["g_k_L1"]),
            "s_k": float(row["s_k_L1"]),
        }
    return ref


def write_sample_csv(csv_path: Path, ref: dict):
    """Create a realistic synthetic dataset (with small noise) to demonstrate the CSV schema."""
    omega_0 = 1000.0  # rad/s (arbitrary cavity scale)
    a0_true = 1.2     # gamma / (2 * rho)  [s^-1]
    a1_true = 0.035   # nu / (2 * rho * L^2)  [s^-1]
    rows = []
    for k in range(6):
        omega_k = omega_0 * ref[k]["r_th"] * (1.0 + 1.5e-4 * ((-1) ** k))
        omega_err = 5e-4 * omega_k
        gamma_k = a0_true + a1_true * ref[k]["g_k"] * (1.0 + 2e-3 * ((-1) ** (k + 1)))
        gamma_err = 0.01 * gamma_k + 0.05
        rows.append((k, omega_k, omega_err, gamma_k, gamma_err))

    with open(csv_path, "w", newline="", encoding="utf-8") as f:
        writer = csv.writer(f)
        writer.writerow(["k", "omega_exp", "omega_err", "gamma_exp", "gamma_err"])
        for row in rows:
            writer.writerow([row[0], f"{row[1]:.6f}", f"{row[2]:.6f}", f"{row[3]:.6f}", f"{row[4]:.6f}"])


def load_experimental_peaks(csv_path: Path):
    """
    Read experimental peaks from CSV with columns:
      k, omega_exp, omega_err, gamma_exp, gamma_err
    """
    peaks = []
    with open(csv_path, "r", encoding="utf-8") as f:
        reader = csv.DictReader(f)
        for row in reader:
            peaks.append(
                {
                    "k": int(row["k"]),
                    "omega_exp": float(row["omega_exp"]),
                    "omega_err": float(row["omega_err"]),
                    "gamma_exp": float(row["gamma_exp"]),
                    "gamma_err": float(row["gamma_err"]),
                }
            )
    peaks.sort(key=lambda item: item["k"])
    return peaks


def weighted_linear_fit_nonneg(x_vals, y_vals, sigma_vals):
    """
    Weighted least-squares fit y = a0 + a1 * x subject to physical constraints a0 >= 0, a1 >= 0.
    """
    weights = [1.0 / (s * s) for s in sigma_vals]
    S = sum(weights)
    Sx = sum(w * x for w, x in zip(weights, x_vals))
    Sy = sum(w * y for w, y in zip(weights, y_vals))
    Sxx = sum(w * x * x for w, x in zip(weights, x_vals))
    Sxy = sum(w * x * y for w, x, y in zip(weights, x_vals, y_vals))

    det = S * Sxx - Sx * Sx
    if det <= 0.0:
        a0 = max(0.0, Sy / S)
        a1 = 0.0
        return a0, a1

    a0 = (Sxx * Sy - Sx * Sxy) / det
    a1 = (S * Sxy - Sx * Sy) / det

    # Project onto physical cone a0 >= 0, a1 >= 0 if unconstrained optimum leaves it
    if a0 < 0.0 and a1 >= 0.0:
        a0 = 0.0
        a1 = max(0.0, Sxy / Sxx)
    elif a1 < 0.0 and a0 >= 0.0:
        a1 = 0.0
        a0 = max(0.0, Sy / S)
    elif a0 < 0.0 and a1 < 0.0:
        a0, a1 = 0.0, 0.0

    return a0, a1


def evaluate_gate_e(peaks: list, ref: dict):
    """Run the formal Gate E falsification and consistency checks."""
    by_k = {p["k"]: p for p in peaks}
    if 0 not in by_k:
        raise ValueError("Fundamental mode k = 0 is required in the experimental CSV.")

    w0 = by_k[0]["omega_exp"]
    dw0 = by_k[0]["omega_err"]
    if w0 <= 0.0:
        raise ValueError("Fundamental frequency omega_exp(0) must be strictly positive.")

    lean_bound_violations = []
    exact_freq_violations = []

    print("\n=== TEST 1: SCALE-FREE FREQUENCY RATIOS (omega_k / omega_0) ===")
    print(
        f"{'k':>2} | {'r_exp':>12} | {'dr_exp':>10} | {'r_th (exact)':>14} | "
        f"{'Lean [low, high]':>22} | {'Status':>14}"
    )
    print("-" * 86)

    for p in peaks:
        k = p["k"]
        if k not in ref:
            raise ValueError(f"Mode k = {k} exceeds precomputed reference table.")

        wk, dwk = p["omega_exp"], p["omega_err"]
        r_exp = wk / w0
        # Conservative ratio uncertainty: dw_k / w_0 + (w_k / w_0) * (dw_0 / w_0)
        dr_exp = (dwk / w0) + r_exp * (dw0 / w0) if k > 0 else (dw0 / w0)

        r_th = ref[k]["r_th"]
        r_low = ref[k]["r_low"]
        r_high = ref[k]["r_high"]

        if k >= 1 and (r_exp + dr_exp <= r_low or r_exp - dr_exp >= r_high):
            status = "LEAN REFUTED"
            lean_bound_violations.append(k)
        elif abs(r_exp - r_th) > dr_exp:
            status = "EXACT MISMATCH"
            exact_freq_violations.append(k)
        else:
            status = "PASS"

        bounds_str = "1.0000 (ref)" if k == 0 else f"[{r_low:.3f}, {r_high:.3f}]"
        print(
            f"{k:>2d} | {r_exp:>12.6f} | {dr_exp:>10.6f} | {r_th:>14.6f} | "
            f"{bounds_str:>22} | {status:>14}"
        )

    # Test 2: Viscoelastic modal damping law Gamma_k = a0 + a1 * g_k
    g_vals = [ref[p["k"]]["g_k"] for p in peaks]
    gamma_vals = [p["gamma_exp"] for p in peaks]
    gamma_errs = [max(p["gamma_err"], 1e-12) for p in peaks]

    a0, a1 = weighted_linear_fit_nonneg(g_vals, gamma_vals, gamma_errs)
    damping_violations = []
    chi2 = 0.0

    print("\n=== TEST 2: VISCOELASTIC MODAL DAMPING LAW (Gamma_k = a0 + a1 * g_k) ===")
    print(f"Fitted parameters: a0 = gamma/(2*rho) = {a0:.6g} s^-1,  a1 = nu/(2*rho*L^2) = {a1:.6g} s^-1")
    print(f"{'k':>2} | {'g_k':>14} | {'Gamma_exp':>12} | {'dGamma':>10} | {'Gamma_th':>12} | {'Status':>10}")
    print("-" * 74)

    for p in peaks:
        k = p["k"]
        gk = ref[k]["g_k"]
        g_exp = p["gamma_exp"]
        dg = p["gamma_err"]
        g_th = a0 + a1 * gk
        chi2 += ((g_exp - g_th) / max(dg, 1e-12)) ** 2

        if abs(g_exp - g_th) > dg:
            d_status = "MISMATCH"
            damping_violations.append(k)
        else:
            d_status = "PASS"

        print(f"{k:>2d} | {gk:>14.6f} | {g_exp:>12.6f} | {dg:>10.6f} | {g_th:>12.6f} | {d_status:>10}")

    dof = max(1, len(peaks) - 2)
    chi2_red = chi2 / dof

    print("\n=== GATE E (VERROU E) FINAL VERDICT ===")
    print(f"Reduced damping chi^2 / dof : {chi2_red:.4f} (chi^2 = {chi2:.4f}, dof = {dof})")

    if lean_bound_violations:
        print(
            f"VERDICT: FORMALLY REFUTED (Lean theorem `not_activeVacuumConsistency_of_spectrum_violation` "
            f"triggered at modes {lean_bound_violations})."
        )
    elif exact_freq_violations or damping_violations:
        print(
            f"VERDICT: REJECTED (Within coarse analytical bounds, but outside 50-digit spectral/damping "
            f"tolerance: freq mismatches={exact_freq_violations}, damping mismatches={damping_violations})."
        )
    else:
        print(
            "VERDICT: CONSISTENT CANDIDATE (All measured modes satisfy `PDE079ActiveVacuumConsistency` "
            "within experimental error bars)."
        )


def main():
    base_dir = Path(__file__).resolve().parent
    ref_json = base_dir / "pde079_vide_actif_spectrum_k0_19.json"
    if not ref_json.exists():
        raise FileNotFoundError(
            f"Missing {ref_json}. Run `pde079_vide_actif_solver.py` first to generate the reference table."
        )

    ref = load_reference_spectrum(ref_json)

    exp_csv = base_dir / "experimental_peaks.csv"
    if not exp_csv.exists():
        sample_csv = base_dir / "sample_experimental_peaks.csv"
        write_sample_csv(sample_csv, ref)
        print(f"No `experimental_peaks.csv` found; running demonstration on `{sample_csv.name}`.")
        peaks = load_experimental_peaks(sample_csv)
    else:
        print(f"Loading experimental peaks from `{exp_csv.name}`.")
        peaks = load_experimental_peaks(exp_csv)

    evaluate_gate_e(peaks, ref)


if __name__ == "__main__":
    main()
~~~

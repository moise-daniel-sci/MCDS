#!/usr/bin/env python3
"""
Gate E (Verrou E) — Bank 3b: Coupled Friedmann + Active Vacuum 079 Benchmark on Pantheon+
Tests:
  1. Flat LambdaCDM: E^2(z) = Omega_m (1+z)^3 + (1 - Omega_m)
  2. Coupled Friedmann + PDE 079 Critical (alpha * beta = 2.5 V_0):
       E^2(z) = Omega_m (1+z)^3 + (1 - Omega_m) * E_vac,079(z)
  3. Coupled Friedmann + PDE 079 Free (alpha/V_0, beta):
       E^2(z) = Omega_m (1+z)^3 + (1 - Omega_m) * E_vac,079(z)
using the full STAT+SYS covariance matrix from Pantheon+SH0ES.
"""

import math
from pathlib import Path
import numpy as np
from scipy.integrate import cumulative_trapezoid
from scipy.optimize import minimize


DOWNLOADS_DIR = Path(r"C:\Users\moise.DESKTOP-IUE4QDP\Downloads")
PANTHEON_DEFAULT = DOWNLOADS_DIR / "Pantheon+SH0ES.dat"


def find_covariance_file() -> Path | None:
    """Auto-locate Pantheon+SH0ES_STAT+SYS.cov inside Downloads."""
    for p in DOWNLOADS_DIR.rglob("Pantheon+SH0ES_STAT+SYS.cov"):
        return p
    return None


def load_pantheon_dat(dat_path: Path, z_min: float = 0.01):
    """Load redshift zHD, standardized apparent magnitude m_b_corr, and diagonal error."""
    with open(dat_path, "r", encoding="utf-8") as f:
        header = f.readline().strip().split()
        idx_z = header.index("zHD")
        idx_mb = header.index("m_b_corr")
        idx_err = header.index("m_b_corr_err_DIAG")

        z_list, mb_list, err_list, mask_list = [], [], [], []
        for line in f:
            parts = line.strip().split()
            if not parts:
                continue
            z_val = float(parts[idx_z])
            mb_val = float(parts[idx_mb])
            err_val = float(parts[idx_err])
            keep = z_val >= z_min
            mask_list.append(keep)
            if keep:
                z_list.append(z_val)
                mb_list.append(mb_val)
                err_list.append(err_val)

    return (
        np.array(z_list, dtype=np.float64),
        np.array(mb_list, dtype=np.float64),
        np.array(err_list, dtype=np.float64),
        np.array(mask_list, dtype=bool),
    )


def load_full_covariance(cov_path: Path, mask: np.ndarray):
    """Load the 1701x1701 STAT+SYS covariance matrix and invert the z >= z_min submatrix."""
    with open(cov_path, "r", encoding="utf-8") as f:
        n_tot = int(f.readline().strip())
        flat = np.fromfile(f, sep=" ", count=n_tot * n_tot)
    if flat.size != n_tot * n_tot:
        return None
    cov = flat.reshape((n_tot, n_tot))
    sub_cov = cov[np.ix_(mask, mask)]
    return np.linalg.inv(sub_cov)


def e_vac_079(z: np.ndarray, alpha_over_v0: float, beta: float) -> np.ndarray:
    """
    Normalized active-vacuum sector E_vac,079(z) = H_eff(1/(1+z)) / H_eff(1)
    from MCDS/loi_079.lean (Phases 67-72).
    """
    a = 1.0 / (1.0 + z)
    num = (1.0 + alpha_over_v0 * np.tanh(beta * a)) * (1.0 - np.exp(-5.0 * a))
    den = (1.0 + alpha_over_v0 * math.tanh(beta)) * (1.0 - math.exp(-5.0))
    return num / den


def e_coupled_079(z: np.ndarray, omega_m: float, alpha_over_v0: float, beta: float) -> np.ndarray:
    """Coupled Friedmann expansion rate E(z) = sqrt(Omega_m (1+z)^3 + (1 - Omega_m) E_vac,079(z))."""
    e2 = omega_m * ((1.0 + z) ** 3) + (1.0 - omega_m) * e_vac_079(z, alpha_over_v0, beta)
    if np.any(e2 <= 0.0):
        return np.full_like(z, np.nan)
    return np.sqrt(e2)


def e_model_lcdm(z: np.ndarray, omega_m: float) -> np.ndarray:
    """Standard flat LambdaCDM normalized expansion rate E(z)."""
    return np.sqrt(omega_m * ((1.0 + z) ** 3) + (1.0 - omega_m))


def dimensionless_luminosity_distance(z_sorted: np.ndarray, e_func) -> np.ndarray:
    """Compute d_L(z) * (H_0 / c) = (1 + z) * int_0^z dz' / E(z') on a fine grid."""
    z_max = float(z_sorted[-1])
    grid = np.linspace(0.0, z_max, 8000)
    e_grid = e_func(grid)
    if np.any(e_grid <= 0.0) or np.any(~np.isfinite(e_grid)):
        return np.full_like(z_sorted, np.nan)
    dc_grid = cumulative_trapezoid(1.0 / e_grid, grid, initial=0.0)
    dc_sn = np.interp(z_sorted, grid, dc_grid)
    return (1.0 + z_sorted) * dc_sn


def marginalized_chi2(mb: np.ndarray, dl_dimless: np.ndarray, inv_var: np.ndarray, inv_cov=None):
    """Exact analytical marginalization over the nuisance offset M_0 + 5*log10(c/H_0) + 25."""
    if np.any(dl_dimless <= 0.0) or np.any(~np.isfinite(dl_dimless)):
        return 1e30, 0.0
    mu_raw = 5.0 * np.log10(dl_dimless)
    resid = mb - mu_raw

    if inv_cov is None:
        s0 = float(np.sum(inv_var))
        s1 = float(np.sum(inv_var * resid))
        offset = s1 / s0
        chi2 = float(np.sum(inv_var * ((resid - offset) ** 2)))
    else:
        ones = np.ones_like(resid)
        c_inv_1 = inv_cov @ ones
        s0 = float(ones @ c_inv_1)
        offset = float(resid @ c_inv_1) / s0
        diff = resid - offset
        chi2 = float(diff @ (inv_cov @ diff))
    return chi2, offset


def run_benchmark(z_min: float = 0.01):
    if not PANTHEON_DEFAULT.exists():
        raise FileNotFoundError(f"Pantheon+ file not found at {PANTHEON_DEFAULT}")

    z, mb, err, mask = load_pantheon_dat(PANTHEON_DEFAULT, z_min=z_min)
    order = np.argsort(z)
    z = z[order]
    mb = mb[order]
    err = err[order]
    inv_var = 1.0 / (err ** 2)

    cov_path = find_covariance_file()
    inv_cov = None
    if cov_path is not None:
        print(f"Found covariance matrix: {cov_path}")
        print("Inverting 1590x1590 STAT+SYS submatrix (~3 seconds)...")
        inv_cov_raw = load_full_covariance(cov_path, mask)
        if inv_cov_raw is not None:
            inv_cov = inv_cov_raw[np.ix_(order, order)]

    metric_label = "FULL STAT+SYS COVARIANCE" if inv_cov is not None else "DIAGONAL ERRORS"
    n_sn = len(z)
    print(f"\n=== PANTHEON+ COUPLED FRIEDMANN BENCHMARK ({n_sn} SNe, z >= {z_min}, {metric_label}) ===")

    # 1. Flat LambdaCDM (2 params: Omega_m, M_0)
    res_lcdm = minimize(
        lambda p: marginalized_chi2(
            mb, dimensionless_luminosity_distance(z, lambda zg: e_model_lcdm(zg, p[0])), inv_var, inv_cov
        )[0],
        x0=[0.334],
        bounds=[(0.01, 0.99)],
        method="L-BFGS-B",
    )
    om_best = float(res_lcdm.x[0])
    chi2_lcdm, _ = marginalized_chi2(
        mb, dimensionless_luminosity_distance(z, lambda zg: e_model_lcdm(zg, om_best)), inv_var, inv_cov
    )

    # 2. Coupled Friedmann + Critical PDE 079 (alpha * beta = 2.5 V_0 -> 3 params: Omega_m, beta, M_0)
    best_crit = (1e30, om_best, 2.0)
    for b_init in [0.5, 1.5, 3.0, 6.0, 15.0]:
        res_c = minimize(
            lambda p: marginalized_chi2(
                mb,
                dimensionless_luminosity_distance(z, lambda zg: e_coupled_079(zg, p[0], 2.5 / p[1], p[1])),
                inv_var,
                inv_cov,
            )[0],
            x0=[om_best, b_init],
            bounds=[(0.01, 0.99), (0.05, 50.0)],
            method="L-BFGS-B",
        )
        if res_c.fun < best_crit[0]:
            best_crit = (float(res_c.fun), float(res_c.x[0]), float(res_c.x[1]))

    chi2_crit, om_crit, beta_crit = best_crit

    # 3. Coupled Friedmann + Free PDE 079 (4 params: Omega_m, alpha/V_0, beta, M_0)
    best_free = (chi2_crit, om_crit, 2.5 / beta_crit, beta_crit)
    for a_init in [-2.0, 0.0, 2.5 / beta_crit, 5.0]:
        res_f = minimize(
            lambda p: marginalized_chi2(
                mb,
                dimensionless_luminosity_distance(z, lambda zg: e_coupled_079(zg, p[0], p[1], p[2])),
                inv_var,
                inv_cov,
            )[0],
            x0=[om_crit, a_init, beta_crit],
            bounds=[(0.01, 0.99), (-20.0, 50.0), (0.05, 50.0)],
            method="L-BFGS-B",
        )
        if res_f.fun < best_free[0]:
            best_free = (float(res_f.fun), float(res_f.x[0]), float(res_f.x[1]), float(res_f.x[2]))

    chi2_free, om_free, a_v0_free, beta_free = best_free

    models = [
        ("Flat LambdaCDM (baseline)", 2, chi2_lcdm, f"Omega_m = {om_best:.5f}"),
        (
            "Coupled Friedmann + PDE 079 Critical",
            3,
            chi2_crit,
            f"Omega_m = {om_crit:.5f}, beta = {beta_crit:.5f}, alpha/V0 = {2.5/beta_crit:.5f}",
        ),
        (
            "Coupled Friedmann + PDE 079 Free",
            4,
            chi2_free,
            f"Omega_m = {om_free:.5f}, alpha/V0 = {a_v0_free:.5f}, beta = {beta_free:.5f}",
        ),
    ]

    print(f"\n{'Model':<40} | {'k_par':>5} | {'chi^2':>10} | {'chi^2/dof':>9} | {'Delta chi^2':>11} | {'Delta AIC':>9} | {'Delta BIC':>9}")
    print("-" * 108)
    aic_ref = chi2_lcdm + 2 * 2
    bic_ref = chi2_lcdm + 2 * math.log(n_sn)
    for name, k_par, c2, params_str in models:
        dof = n_sn - k_par
        aic = c2 + 2 * k_par
        bic = c2 + k_par * math.log(n_sn)
        print(
            f"{name:<40} | {k_par:>5d} | {c2:>10.2f} | {c2/dof:>9.4f} | "
            f"{c2 - chi2_lcdm:>+11.2f} | {aic - aic_ref:>+9.2f} | {bic - bic_ref:>+9.2f}"
        )
        print(f"   -> Best-fit parameters: {params_str}")


if __name__ == "__main__":
    run_benchmark(z_min=0.01)

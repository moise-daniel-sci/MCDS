#!/usr/bin/env python3
"""
Gate E (Verrou E) — Bank 4: Joint Multi-Probe Cosmological Fit
Combines:
  1. Pantheon+ SN Ia (1,590 SNe, z >= 0.01, full 1590x1590 STAT+SYS covariance)
  2. DESI BAO distance measurements (12 observables across 7 bins, z in [0.295, 2.330],
     including exact 2x2 bin correlation coefficients r_MH)
  3. Cosmic Chronometers (31 direct H(z) measurements from differential galaxy ages,
     z in [0.07, 1.965])
"""

import math
from pathlib import Path
import numpy as np
from scipy.integrate import cumulative_trapezoid
from scipy.optimize import minimize

C_KM_S = 299792.458
DOWNLOADS_DIR = Path(r"C:\Users\moise.DESKTOP-IUE4QDP\Downloads")
PANTHEON_DEFAULT = DOWNLOADS_DIR / "Pantheon+SH0ES.dat"

DESI_BAO_BINS = [
    {"z": 0.295, "type": "DV", "val": 7.93, "err": 0.15},
    {"z": 0.510, "type": "DM_DH", "dm": 13.62, "edm": 0.25, "dh": 20.98, "edh": 0.61, "r": -0.445},
    {"z": 0.706, "type": "DM_DH", "dm": 16.85, "edm": 0.32, "dh": 20.08, "edh": 0.60, "r": -0.420},
    {"z": 0.930, "type": "DM_DH", "dm": 21.71, "edm": 0.28, "dh": 17.88, "edh": 0.35, "r": -0.389},
    {"z": 1.317, "type": "DM_DH", "dm": 27.79, "edm": 0.69, "dh": 13.82, "edh": 0.42, "r": -0.444},
    {"z": 1.491, "type": "DV", "val": 26.07, "err": 0.67},
    {"z": 2.330, "type": "DM_DH", "dm": 39.71, "edm": 0.94, "dh": 8.52, "edh": 0.17, "r": -0.477},
]

CC_DATA = np.array(
    [
        [0.0700, 69.0, 19.6],
        [0.0900, 69.0, 12.0],
        [0.1200, 68.6, 26.2],
        [0.1700, 83.0, 8.0],
        [0.1790, 75.0, 4.0],
        [0.1990, 75.0, 5.0],
        [0.2000, 72.9, 29.6],
        [0.2700, 77.0, 14.0],
        [0.2800, 88.8, 36.6],
        [0.3520, 83.0, 14.0],
        [0.3802, 83.0, 13.5],
        [0.4000, 95.0, 17.0],
        [0.4004, 77.0, 10.2],
        [0.4247, 87.1, 11.2],
        [0.4497, 92.8, 12.9],
        [0.4700, 89.0, 49.6],
        [0.4783, 80.9, 9.0],
        [0.4800, 97.0, 62.0],
        [0.5930, 104.0, 13.0],
        [0.6800, 92.0, 8.0],
        [0.7810, 105.0, 12.0],
        [0.8750, 125.0, 17.0],
        [0.8800, 90.0, 40.0],
        [0.9000, 117.0, 23.0],
        [1.0370, 154.0, 20.0],
        [1.3000, 168.0, 17.0],
        [1.3630, 160.0, 33.6],
        [1.4300, 177.0, 18.0],
        [1.5300, 140.0, 14.0],
        [1.7500, 202.0, 40.0],
        [1.9650, 186.5, 50.4],
    ],
    dtype=np.float64,
)


def find_covariance_file():
    for p in DOWNLOADS_DIR.rglob("Pantheon+SH0ES_STAT+SYS.cov"):
        return p
    return None


def load_pantheon(z_min: float = 0.01):
    with open(PANTHEON_DEFAULT, "r", encoding="utf-8") as f:
        header = f.readline().strip().split()
        iz, imb, ierr = header.index("zHD"), header.index("m_b_corr"), header.index("m_b_corr_err_DIAG")
        z_l, mb_l, err_l, mask_l = [], [], [], []
        for line in f:
            parts = line.strip().split()
            if not parts:
                continue
            zv = float(parts[iz])
            keep = zv >= z_min
            mask_l.append(keep)
            if keep:
                z_l.append(zv)
                mb_l.append(float(parts[imb]))
                err_l.append(float(parts[ierr]))

    z = np.array(z_l)
    mb = np.array(mb_l)
    err = np.array(err_l)
    mask = np.array(mask_l, dtype=bool)
    order = np.argsort(z)
    z, mb, err = z[order], mb[order], err[order]
    inv_var = 1.0 / (err ** 2)

    cov_path = find_covariance_file()
    inv_cov = None
    if cov_path is not None:
        with open(cov_path, "r", encoding="utf-8") as f:
            n_tot = int(f.readline().strip())
            flat = np.fromfile(f, sep=" ", count=n_tot * n_tot)
        if flat.size == n_tot * n_tot:
            cov = flat.reshape((n_tot, n_tot))
            sub_cov = cov[np.ix_(mask, mask)]
            inv_cov = np.linalg.inv(sub_cov)[np.ix_(order, order)]

    return z, mb, inv_var, inv_cov


def e_vac_079(z: np.ndarray, alpha_over_v0: float, beta: float) -> np.ndarray:
    a = 1.0 / (1.0 + z)
    num = (1.0 + alpha_over_v0 * np.tanh(beta * a)) * (1.0 - np.exp(-5.0 * a))
    den = (1.0 + alpha_over_v0 * math.tanh(beta)) * (1.0 - math.exp(-5.0))
    return num / den


def e_coupled_079(z: np.ndarray, omega_m: float, alpha_over_v0: float, beta: float) -> np.ndarray:
    e2 = omega_m * ((1.0 + z) ** 3) + (1.0 - omega_m) * e_vac_079(z, alpha_over_v0, beta)
    if np.any(e2 <= 0.0):
        return np.full_like(z, np.nan)
    return np.sqrt(e2)


def e_lcdm(z: np.ndarray, omega_m: float) -> np.ndarray:
    return np.sqrt(omega_m * ((1.0 + z) ** 3) + (1.0 - omega_m))


def build_background_interpolator(e_func, z_max: float = 2.5):
    grid = np.linspace(0.0, z_max, 10000)
    e_grid = e_func(grid)
    if np.any(e_grid <= 0.0) or np.any(~np.isfinite(e_grid)):
        return None, None, None
    dc_grid = cumulative_trapezoid(1.0 / e_grid, grid, initial=0.0)
    return grid, e_grid, dc_grid


def chi2_sn_marginalized(z_sn, mb, inv_var, inv_cov, grid, dc_grid):
    dc_sn = np.interp(z_sn, grid, dc_grid)
    dl_dimless = (1.0 + z_sn) * dc_sn
    if np.any(dl_dimless <= 0.0) or np.any(~np.isfinite(dl_dimless)):
        return 1e30
    resid = mb - 5.0 * np.log10(dl_dimless)
    if inv_cov is None:
        s0 = float(np.sum(inv_var))
        offset = float(np.sum(inv_var * resid)) / s0
        return float(np.sum(inv_var * ((resid - offset) ** 2)))
    ones = np.ones_like(resid)
    c_inv_1 = inv_cov @ ones
    s0 = float(ones @ c_inv_1)
    offset = float(resid @ c_inv_1) / s0
    diff = resid - offset
    return float(diff @ (inv_cov @ diff))


def chi2_cc(h0: float, grid, e_grid):
    z_cc = CC_DATA[:, 0]
    h_obs = CC_DATA[:, 1]
    sig_h = CC_DATA[:, 2]
    h_th = h0 * np.interp(z_cc, grid, e_grid)
    return float(np.sum(((h_obs - h_th) / sig_h) ** 2))


def chi2_desi_bao(h0: float, rd: float, grid, e_grid, dc_grid):
    scale = C_KM_S / (h0 * rd)
    total = 0.0
    for b in DESI_BAO_BINS:
        zb = b["z"]
        ez = float(np.interp(zb, grid, e_grid))
        dcz = float(np.interp(zb, grid, dc_grid))
        dm_th = scale * dcz
        dh_th = scale / ez
        if b["type"] == "DV":
            dv_th = (zb * (dm_th ** 2) * dh_th) ** (1.0 / 3.0)
            total += ((b["val"] - dv_th) / b["err"]) ** 2
        else:
            dx = (b["dm"] - dm_th) / b["edm"]
            dy = (b["dh"] - dh_th) / b["edh"]
            r = b["r"]
            total += (dx * dx + dy * dy - 2.0 * r * dx * dy) / (1.0 - r * r)
    return float(total)


def joint_chi2_lcdm(params, sn_pack):
    h0, om, rd = params
    grid, e_grid, dc_grid = build_background_interpolator(lambda z: e_lcdm(z, om))
    if grid is None:
        return 1e30
    z_sn, mb, inv_var, inv_cov = sn_pack
    return (
        chi2_sn_marginalized(z_sn, mb, inv_var, inv_cov, grid, dc_grid)
        + chi2_cc(h0, grid, e_grid)
        + chi2_desi_bao(h0, rd, grid, e_grid, dc_grid)
    )


def joint_chi2_079_crit(params, sn_pack):
    h0, om, beta, rd = params
    a_v0 = 2.5 / beta
    grid, e_grid, dc_grid = build_background_interpolator(lambda z: e_coupled_079(z, om, a_v0, beta))
    if grid is None:
        return 1e30
    z_sn, mb, inv_var, inv_cov = sn_pack
    return (
        chi2_sn_marginalized(z_sn, mb, inv_var, inv_cov, grid, dc_grid)
        + chi2_cc(h0, grid, e_grid)
        + chi2_desi_bao(h0, rd, grid, e_grid, dc_grid)
    )


def joint_chi2_079_free(params, sn_pack):
    h0, om, a_v0, beta, rd = params
    grid, e_grid, dc_grid = build_background_interpolator(lambda z: e_coupled_079(z, om, a_v0, beta))
    if grid is None:
        return 1e30
    z_sn, mb, inv_var, inv_cov = sn_pack
    return (
        chi2_sn_marginalized(z_sn, mb, inv_var, inv_cov, grid, dc_grid)
        + chi2_cc(h0, grid, e_grid)
        + chi2_desi_bao(h0, rd, grid, e_grid, dc_grid)
    )


def main():
    print("Loading Pantheon+ (1,590 SNe Ia + full STAT+SYS covariance), DESI BAO (12 pts), and CC (31 H(z) pts)...")
    sn_pack = load_pantheon(z_min=0.01)
    n_tot = len(sn_pack[0]) + 12 + len(CC_DATA)

    res_l = minimize(
        joint_chi2_lcdm,
        x0=[68.5, 0.31, 147.0],
        args=(sn_pack,),
        bounds=[(55.0, 85.0), (0.05, 0.80), (130.0, 165.0)],
        method="L-BFGS-B",
    )
    h0_l, om_l, rd_l = [float(v) for v in res_l.x]
    c2_l = float(res_l.fun)

    best_c = (1e30, h0_l, om_l, 3.0, rd_l)
    for b0 in [0.8, 2.0, 3.8, 8.0]:
        res_c = minimize(
            joint_chi2_079_crit,
            x0=[h0_l, om_l, b0, rd_l],
            args=(sn_pack,),
            bounds=[(55.0, 85.0), (0.05, 0.80), (0.05, 50.0), (130.0, 165.0)],
            method="L-BFGS-B",
        )
        if res_c.fun < best_c[0]:
            best_c = (float(res_c.fun), *[float(v) for v in res_c.x])
    c2_c, h0_c, om_c, beta_c, rd_c = best_c

    best_f = (c2_c, h0_c, om_c, 2.5 / beta_c, beta_c, rd_c)
    for a0 in [-2.0, -0.5, 2.5 / beta_c, 3.0]:
        res_f = minimize(
            joint_chi2_079_free,
            x0=[h0_c, om_c, a0, beta_c, rd_c],
            args=(sn_pack,),
            bounds=[(55.0, 85.0), (0.05, 0.80), (-15.0, 30.0), (0.05, 50.0), (130.0, 165.0)],
            method="L-BFGS-B",
        )
        if res_f.fun < best_f[0]:
            best_f = (float(res_f.fun), *[float(v) for v in res_f.x])
    c2_f, h0_f, om_f, a_v0_f, beta_f, rd_f = best_f

    def breakdown(e_fn, h0, rd):
        g, eg, dcg = build_background_interpolator(e_fn)
        return (
            chi2_sn_marginalized(*sn_pack, g, dcg),
            chi2_desi_bao(h0, rd, g, eg, dcg),
            chi2_cc(h0, g, eg),
        )

    sn_l, bao_l, cc_l = breakdown(lambda z: e_lcdm(z, om_l), h0_l, rd_l)
    sn_c, bao_c, cc_c = breakdown(lambda z: e_coupled_079(z, om_c, 2.5 / beta_c, beta_c), h0_c, rd_c)
    sn_f, bao_f, cc_f = breakdown(lambda z: e_coupled_079(z, om_f, a_v0_f, beta_f), h0_f, rd_f)

    rows = [
        (
            "Flat LambdaCDM (baseline)",
            4,
            c2_l,
            (sn_l, bao_l, cc_l),
            f"H0={h0_l:.2f}, Omega_m={om_l:.4f}, rd={rd_l:.2f} Mpc",
        ),
        (
            "Coupled Friedmann + PDE 079 Critical",
            5,
            c2_c,
            (sn_c, bao_c, cc_c),
            f"H0={h0_c:.2f}, Omega_m={om_c:.4f}, beta={beta_c:.4f} (alpha/V0={2.5/beta_c:.4f}), rd={rd_c:.2f} Mpc",
        ),
        (
            "Coupled Friedmann + PDE 079 Free",
            6,
            c2_f,
            (sn_f, bao_f, cc_f),
            f"H0={h0_f:.2f}, Omega_m={om_f:.4f}, alpha/V0={a_v0_f:.4f}, beta={beta_f:.4f}, rd={rd_f:.2f} Mpc",
        ),
    ]

    print(f"\n=== JOINT MULTI-PROBE BENCHMARK: PANTHEON+ (1590) + DESI BAO (12) + CC H(z) (31) = {n_tot} PTS ===")
    print(f"{'Model':<38} | {'k':>2} | {'chi2_tot':>9} | {'SN+BAO+CC':>21} | {'Dchi2':>8} | {'DAIC':>7} | {'DBIC':>7}")
    print("-" * 108)
    aic0 = c2_l + 2 * 4
    bic0 = c2_l + 4 * math.log(n_tot)
    for name, k_par, c2, (csn, cbao, ccc), pstr in rows:
        aic = c2 + 2 * k_par
        bic = c2 + k_par * math.log(n_tot)
        split = f"{csn:.1f}+{cbao:.2f}+{ccc:.2f}"
        print(
            f"{name:<38} | {k_par:>2d} | {c2:>9.2f} | {split:>21} | "
            f"{c2 - c2_l:>+8.2f} | {aic - aic0:>+7.2f} | {bic - bic0:>+7.2f}"
        )
        print(f"   -> {pstr}")


if __name__ == "__main__":
    main()

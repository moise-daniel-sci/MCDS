#!/usr/bin/env python3
"""[PISTE EXPLORATOIRE — Python / Multi-Sondes Pilier LV]
Test conjoint simultané du modèle du Vide Actif (Pilier LV) sur 5 sondes :
  1. Pantheon+ SN Ia (1 590 SNe, covariance STAT+SYS complète)
  2. DESI BAO (12 observables sur 7 bins z ∈ [0.295, 2.330])
  3. Cosmic Chronometers (31 mesures directes H(z))
  4. JWST/ALMA (10 disques massifs z ∈ [1.53, 3.18], recalibrés en D_A_active(z))
  5. SPARC z = 0 (points RAR avec écrantage g_screen)

Compare :
  - ΛCDM standard (α₄ = 0, Ω_max = ∞)
  - Vide actif pur sans Λ (Ω_Λ = 0)
  - Vide actif général (Ω_m, Ω_Λ, α₄, Ω_max)
"""

from __future__ import annotations

import numpy as np
from scipy.optimize import minimize

import edp079_bayesian_evidence_jwst_sparc as bayes_base
import edp079_jwst_highz_discriminant as jwst_model
import edp079_screened_bayesian_jwst_sparc as screened_model
import pde079_joint_desi_cc_pantheon as cosmo_probes


def pillar_lv_e_normalized(
    z: np.ndarray | float,
    omega_m: float,
    omega_lambda: float,
    alpha4: float,
    omega_max: float,
) -> np.ndarray | float:
    """E_eff(z) normalisé tel que E_eff(0) = 1 à partir de l'action d'ordre 4."""
    z_arr = np.asarray(z, dtype=float)
    e_tot = omega_m * (1.0 + z_arr) ** 3 + omega_lambda + alpha4 * (1.0 + z_arr) ** 4
    e0_tot = omega_m + omega_lambda + alpha4
    reg = 1.0 - e_tot / omega_max
    reg0 = 1.0 - e0_tot / omega_max
    if np.any(e_tot <= 0.0) or np.any(reg <= 0.0) or e0_tot <= 0.0 or reg0 <= 0.0:
        return np.full_like(z_arr, np.nan, dtype=float)
    val = np.sqrt((e_tot * reg) / (e0_tot * reg0))
    if np.ndim(z) == 0:
        return float(val)
    return val


def evaluate_jwst_and_sparc(
    h0: float,
    omega_m: float,
    omega_lambda: float,
    alpha4: float,
    omega_max: float,
    g_screen: float,
    recalibrate_distances: bool = True,
    screening_power: float = 2.0,
) -> tuple[float, float]:
    """Retourne (chi2_jwst, sparc_rms_dex) pour un fond cosmologique donné."""
    galaxies = bayes_base.PUBLISHED_HIGHZ_GALAXIES
    h0_si = h0 * 1000.0 / jwst_model.MPC_IN_M

    def e_std(zg: np.ndarray) -> np.ndarray:
        return jwst_model.hubble_e(zg, omega_m=bayes_base.OMEGA_M_BLIND)

    def e_act(zg: np.ndarray) -> np.ndarray:
        return pillar_lv_e_normalized(zg, omega_m, omega_lambda, alpha4, omega_max)

    v_pred = np.empty(len(galaxies), dtype=float)
    for i, g in enumerate(galaxies):
        if recalibrate_distances:
            da_std = screened_model.angular_diameter_distance_mpc(
                g.z, bayes_base.H0_BLIND_KM_S_MPC, e_std, n_grid=250
            )
            da_act = screened_model.angular_diameter_distance_mpc(
                g.z, h0, e_act, n_grid=250
            )
            if not np.isfinite(da_act) or da_act <= 0.0:
                return 1e30, 1e30
            s = da_act / da_std
        else:
            s = 1.0
        r_obs = g.r_obs_kpc * s
        r_eff = g.r_eff_kpc * s
        m_b = g.m_baryon_msun * (s ** 2)
        ez = float(e_act(np.array([g.z]))[0])
        if not np.isfinite(ez) or ez <= 0.0:
            return 1e30, 1e30
        a0_z = (jwst_model.C_LIGHT_M_S * h0_si * ez) / (2.0 * np.pi)
        vbar_kms = float(jwst_model.exponential_disk_vbar_kms(r_obs, m_b, r_eff))
        r_m = r_obs * jwst_model.KPC_IN_M
        g_bar = (vbar_kms * 1000.0) ** 2 / r_m
        chi = 1.0 / np.sqrt(1.0 + (g_bar / g_screen) ** screening_power)
        g_eff = g_bar + np.sqrt(a0_z * g_bar) * chi
        v_pred[i] = float(np.sqrt(r_m * g_eff) / 1000.0)

    v_obs = np.array([g.v_obs_kms for g in galaxies], dtype=float)
    sig_v = np.array([g.sigma_v_kms for g in galaxies], dtype=float)
    chi2_jwst = float(np.sum(((v_obs - v_pred) / sig_v) ** 2))

    a0_z0 = (jwst_model.C_LIGHT_M_S * h0_si) / (2.0 * np.pi)
    sparc_rms = float(
        np.sqrt(
            np.mean(
                [
                    (
                        np.log10(
                            float(gb + np.sqrt(a0_z0 * gb) / np.sqrt(1.0 + (gb / g_screen) ** screening_power))
                            / go
                        )
                    )
                    ** 2
                    for gb, go, _ in bayes_base.SPARC_REFERENCE_POINTS
                ]
            )
        )
    )
    return chi2_jwst, sparc_rms


def evaluate_all_probes(
    h0: float,
    omega_m: float,
    omega_lambda: float,
    alpha4: float,
    omega_max: float,
    rd: float,
    g_screen: float,
    sn_pack,
    recalibrate_jwst: bool = True,
    screening_power: float = 2.0,
) -> dict[str, float]:
    """Évalue simultanément Pantheon+, DESI BAO, CC, JWST/ALMA et SPARC."""
    grid, e_grid, dc_grid = cosmo_probes.build_background_interpolator(
        lambda z: pillar_lv_e_normalized(z, omega_m, omega_lambda, alpha4, omega_max),
        z_max=3.3,
    )
    if grid is None:
        return {
            "chi2_sn": 1e30,
            "chi2_bao": 1e30,
            "chi2_cc": 1e30,
            "chi2_jwst": 1e30,
            "chi2_sparc": 1e30,
            "sparc_rms_dex": 1e30,
            "chi2_total": 1e30,
        }

    z_sn, mb, inv_var, inv_cov = sn_pack
    c_sn = cosmo_probes.chi2_sn_marginalized(z_sn, mb, inv_var, inv_cov, grid, dc_grid)
    c_cc = cosmo_probes.chi2_cc(h0, grid, e_grid)
    c_bao = cosmo_probes.chi2_desi_bao(h0, rd, grid, e_grid, dc_grid)
    c_jwst, rms_sparc = evaluate_jwst_and_sparc(
        h0, omega_m, omega_lambda, alpha4, omega_max, g_screen,
        recalibrate_distances=recalibrate_jwst, screening_power=screening_power,
    )
    if not np.isfinite(c_jwst):
        return {
            "chi2_sn": 1e30,
            "chi2_bao": 1e30,
            "chi2_cc": 1e30,
            "chi2_jwst": 1e30,
            "chi2_sparc": 1e30,
            "sparc_rms_dex": 1e30,
            "chi2_total": 1e30,
        }

    # Pénalité χ² SPARC sur les 4 points de référence RAR
    h0_si = h0 * 1000.0 / jwst_model.MPC_IN_M
    a0_z0 = (jwst_model.C_LIGHT_M_S * h0_si) / (2.0 * np.pi)
    c_sparc = float(
        sum(
            (
                (float(gb + np.sqrt(a0_z0 * gb) / np.sqrt(1.0 + (gb / g_screen) ** screening_power)) - go)
                / (rel_err * go)
            )
            ** 2
            for gb, go, rel_err in bayes_base.SPARC_REFERENCE_POINTS
        )
    )
    return {
        "chi2_sn": c_sn,
        "chi2_bao": c_bao,
        "chi2_cc": c_cc,
        "chi2_jwst": c_jwst,
        "chi2_sparc": c_sparc,
        "sparc_rms_dex": rms_sparc,
        "chi2_total": c_sn + c_bao + c_cc + c_jwst + c_sparc,
    }


def run_joint_probe_analysis() -> dict[str, dict[str, object]]:
    sn_pack = cosmo_probes.load_pantheon(z_min=0.01)

    # 1. Référence ΛCDM (α4 = 0, Ω_max = 1e12) + écrantage SPARC/JWST
    def obj_lcdm(x):
        h0, om, rd, log_gs = x
        if not (55.0 < h0 < 85.0 and 0.1 < om < 0.6 and 120.0 < rd < 170.0 and -12.0 < log_gs < -8.0):
            return 1e30
        return evaluate_all_probes(
            h0, om, 1.0 - om, 0.0, 1e12, rd, 10.0 ** log_gs, sn_pack, recalibrate_jwst=True
        )["chi2_total"]

    res_lcdm = minimize(obj_lcdm, [69.0, 0.31, 147.0, np.log10(1.13e-10)], method="Nelder-Mead", options={"maxiter": 600})
    h0_l, om_l, rd_l, lgs_l = res_lcdm.x
    stats_lcdm = evaluate_all_probes(
        h0_l, om_l, 1.0 - om_l, 0.0, 1e12, rd_l, 10.0 ** lgs_l, sn_pack, recalibrate_jwst=True
    )

    # 2. Vide actif pur sans Λ (Ω_Λ = 0, Ω_m + α4 = 1, Ω_max libre)
    def obj_pure_active(x):
        h0, om, rd, log_omax, log_gs = x
        if not (55.0 < h0 < 85.0 and 0.05 < om < 0.8 and 100.0 < rd < 220.0 and 1.2 < log_omax < 8.0 and -12.0 < log_gs < -8.0):
            return 1e30
        return evaluate_all_probes(
            h0, om, 0.0, 1.0 - om, 10.0 ** log_omax, rd, 10.0 ** log_gs, sn_pack, recalibrate_jwst=True
        )["chi2_total"]

    res_pure = minimize(obj_pure_active, [69.0, 0.31, 147.0, 4.0, np.log10(1.13e-10)], method="Nelder-Mead", options={"maxiter": 800})
    h0_p, om_p, rd_p, lom_p, lgs_p = res_pure.x
    stats_pure = evaluate_all_probes(
        h0_p, om_p, 0.0, 1.0 - om_p, 10.0 ** lom_p, rd_p, 10.0 ** lgs_p, sn_pack, recalibrate_jwst=True
    )

    # 3. Vide actif général (Ω_m, Ω_Λ, α4, Ω_max libres, normalisé à E(0)=1)
    def obj_general_active(x):
        h0, om, ol, a4, rd, log_omax, log_gs = x
        if not (
            55.0 < h0 < 85.0
            and 0.05 < om < 0.6
            and 0.0 <= ol < 1.0
            and 0.0 <= a4 < 0.8
            and 120.0 < rd < 180.0
            and 1.5 < log_omax < 8.0
            and -12.0 < log_gs < -8.0
        ):
            return 1e30
        return evaluate_all_probes(
            h0, om, ol, a4, 10.0 ** log_omax, rd, 10.0 ** log_gs, sn_pack, recalibrate_jwst=True
        )["chi2_total"]

    res_gen = minimize(
        obj_general_active,
        [69.0, 0.31, 0.69, 0.01, 147.0, 4.0, np.log10(1.13e-10)],
        method="Nelder-Mead",
        options={"maxiter": 1200},
    )
    h0_g, om_g, ol_g, a4_g, rd_g, lom_g, lgs_g = res_gen.x
    stats_gen = evaluate_all_probes(
        h0_g, om_g, ol_g, a4_g, 10.0 ** lom_g, rd_g, 10.0 ** lgs_g, sn_pack, recalibrate_jwst=True
    )

    return {
        "lcdm": {
            "params": {"H0": float(h0_l), "Omega_m": float(om_l), "Omega_Lambda": float(1.0 - om_l), "alpha4": 0.0, "Omega_max": 1e12, "rd": float(rd_l), "g_screen": float(10.0 ** lgs_l)},
            "stats": stats_lcdm,
        },
        "pure_active_no_lambda": {
            "params": {"H0": float(h0_p), "Omega_m": float(om_p), "Omega_Lambda": 0.0, "alpha4": float(1.0 - om_p), "Omega_max": float(10.0 ** lom_p), "rd": float(rd_p), "g_screen": float(10.0 ** lgs_p)},
            "stats": stats_pure,
        },
        "general_active": {
            "params": {"H0": float(h0_g), "Omega_m": float(om_g), "Omega_Lambda": float(ol_g), "alpha4": float(a4_g), "Omega_max": float(10.0 ** lom_g), "rd": float(rd_g), "g_screen": float(10.0 ** lgs_g)},
            "stats": stats_gen,
        },
        "general_active_steep_p6": run_steep_active_fit(sn_pack, screening_power=6.0),
    }


def run_steep_active_fit(sn_pack, screening_power: float = 6.0) -> dict[str, object]:
    """Optimise le modèle de vide actif général avec écrantage d'ordre `screening_power`."""
    def obj(x):
        h0, om, ol, a4, rd, log_omax, log_gs = x
        if not (
            55.0 < h0 < 85.0
            and 0.05 < om < 0.6
            and 0.0 <= ol < 1.2
            and 0.0 <= a4 < 0.8
            and 120.0 < rd < 180.0
            and 1.5 < log_omax < 8.0
            and -12.0 < log_gs < -8.0
        ):
            return 1e30
        return evaluate_all_probes(
            h0, om, ol, a4, 10.0 ** log_omax, rd, 10.0 ** log_gs, sn_pack,
            recalibrate_jwst=True, screening_power=screening_power,
        )["chi2_total"]

    res = minimize(
        obj,
        [72.0, 0.31, 0.69, 0.005, 138.5, 2.6, np.log10(8.35e-11)],
        method="Nelder-Mead",
        options={"maxiter": 1200},
    )
    h0, om, ol, a4, rd, lom, lgs = res.x
    stats = evaluate_all_probes(
        h0, om, ol, a4, 10.0 ** lom, rd, 10.0 ** lgs, sn_pack,
        recalibrate_jwst=True, screening_power=screening_power,
    )
    return {
        "params": {
            "H0": float(h0),
            "Omega_m": float(om),
            "Omega_Lambda": float(ol),
            "alpha4": float(a4),
            "Omega_max": float(10.0 ** lom),
            "rd": float(rd),
            "g_screen": float(10.0 ** lgs),
            "screening_power": float(screening_power),
        },
        "stats": stats,
    }


if __name__ == "__main__":
    out = run_joint_probe_analysis()
    for name, block in out.items():
        print(f"=== {name} ===")
        print("params:", block["params"])
        print("stats:", block["stats"])

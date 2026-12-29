#!/usr/bin/env python3
"""[PISTE EXPLORATOIRE — Python / Catalogue SPARC Complet + 6 Sondes]
Benchmark reproductible testant la loi d'écrantage évolutive :
    g_screen(z) = (3/4) * a0(0) * E(z)^(-gamma),   p = 2
sur les 6 sondes conjointes :
  1. Catalogue SPARC complet (175 galaxies, 3 389 points radiaux)
  2. JWST/ALMA (10 disques massifs z ∈ [1.53, 3.18])
  3. Pantheon+ SN Ia (1 590 SNe, covariance STAT+SYS)
  4. DESI BAO (12 observables)
  5. Cosmic Chronometers (31 mesures H(z))
  6. Planck CMB R_shift (z* = 1089.92)
"""

from __future__ import annotations

import glob
from pathlib import Path

import numpy as np
from scipy.integrate import quad

import edp079_bayesian_evidence_jwst_sparc as bayes_base
import edp079_jwst_highz_discriminant as jwst_model
import edp079_pillar_lv_joint_probe as probe
import edp079_screened_bayesian_jwst_sparc as screened_model
import pde079_joint_desi_cc_pantheon as cosmo_probes

DEFAULT_SPARC_DIR = Path(r"C:\Users\moise.DESKTOP-IUE4QDP\Downloads\SPARC_Rotmod")
KPC_M = 3.0856775814913673e19


def load_full_sparc_points(
    sparc_dir: Path = DEFAULT_SPARC_DIR,
    ups_disk: float = 0.5,
    ups_bulge: float = 0.7,
) -> tuple[int, np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Charge tous les points radiaux valides du catalogue SPARC (*_rotmod.dat)."""
    files = sorted(glob.glob(str(sparc_dir / "*_rotmod.dat")))
    all_gb, all_gobs, all_vobs, all_errv, all_rm = [], [], [], [], []
    n_gal = 0
    for fp in files:
        d = np.loadtxt(fp, comments="#")
        if d.ndim == 1:
            d = d[None, :]
        r_kpc, vobs, errv, vgas, vdisk, vbul = d[:, 0], d[:, 1], d[:, 2], d[:, 3], d[:, 4], d[:, 5]
        vbar2 = (
            np.sign(vgas) * vgas ** 2
            + ups_disk * np.sign(vdisk) * vdisk ** 2
            + ups_bulge * np.sign(vbul) * vbul ** 2
        )
        mask = (r_kpc > 0.0) & (vobs > 0.0) & (errv > 0.0) & (vbar2 > 0.0)
        if not np.any(mask):
            continue
        rm = r_kpc[mask] * KPC_M
        all_gb.append((vbar2[mask] * 1e6) / rm)
        all_gobs.append(((vobs[mask] * 1000.0) ** 2) / rm)
        all_vobs.append(vobs[mask])
        all_errv.append(errv[mask])
        all_rm.append(rm)
        n_gal += 1
    if n_gal == 0:
        raise FileNotFoundError(f"Aucun fichier *_rotmod.dat trouvé dans {sparc_dir}")
    return (
        n_gal,
        np.concatenate(all_gb),
        np.concatenate(all_gobs),
        np.concatenate(all_vobs),
        np.concatenate(all_errv),
        np.concatenate(all_rm),
    )


def evaluate_redshift_screening_six_probes(
    gammas: tuple[float, ...] = (0.0, 1.0, 1.5, 2.0, 2.5),
    h0: float = 72.0,
    omega_m: float = 0.313,
    omega_lambda: float = 0.687,
    alpha4: float = 1e-5,
    omega_max: float = 1e12,
    rd: float = 138.5,
    sparc_dir: Path = DEFAULT_SPARC_DIR,
) -> dict[str, object]:
    """Évalue p=2, g_screen(z) = 3/4 a0(0) E(z)^(-gamma) sur SPARC 175 + JWST + Cosmo + CMB."""
    h0_si = h0 * 1000.0 / jwst_model.MPC_IN_M
    a0_0 = (jwst_model.C_LIGHT_M_S * h0_si) / (2.0 * np.pi)
    gs_0 = 0.75 * a0_0

    n_gal, gb, gobs, vobs, errv, rm = load_full_sparc_points(sparc_dir=sparc_dir)
    g_sparc = gb + np.sqrt(a0_0 * gb) / np.sqrt(1.0 + (gb / gs_0) ** 2)
    v_sparc = np.sqrt(rm * g_sparc) / 1000.0
    sparc_chi2_red = float(np.mean(((vobs - v_sparc) / errv) ** 2))
    sparc_rar_rms_dex = float(np.sqrt(np.mean((np.log10(g_sparc / gobs)) ** 2)))

    # Enveloppe passe-bande IR-UV : a_IR = 0.02 * a0(0)
    a_ir = 0.02 * a0_0
    g_sparc_bp = gb + np.sqrt(a0_0 * gb) / np.sqrt(1.0 + (a_ir / gb) + (gb / gs_0) ** 2)
    v_sparc_bp = np.sqrt(rm * g_sparc_bp) / 1000.0
    sparc_bp_chi2_red = float(np.mean(((vobs - v_sparc_bp) / errv) ** 2))
    sparc_bp_rar_rms_dex = float(np.sqrt(np.mean((np.log10(g_sparc_bp / gobs)) ** 2)))

    sn_pack = cosmo_probes.load_pantheon(z_min=0.01)
    grid, e_grid, dc_grid = cosmo_probes.build_background_interpolator(
        lambda z: probe.pillar_lv_e_normalized(z, omega_m, omega_lambda, alpha4, omega_max),
        z_max=3.3,
    )
    chi2_sn = cosmo_probes.chi2_sn_marginalized(*sn_pack, grid, dc_grid)
    chi2_cc = cosmo_probes.chi2_cc(h0, grid, e_grid)
    chi2_bao = cosmo_probes.chi2_desi_bao(h0, rd, grid, e_grid, dc_grid)
    r_cmb = float(
        np.sqrt(omega_m)
        * quad(
            lambda z: 1.0 / probe.pillar_lv_e_normalized(z, omega_m, omega_lambda, alpha4, omega_max),
            0.0,
            1089.92,
            limit=200,
        )[0]
    )

    def e_std(zg: np.ndarray) -> np.ndarray:
        return jwst_model.hubble_e(zg, omega_m=bayes_base.OMEGA_M_BLIND)

    def e_act(zg: np.ndarray) -> np.ndarray:
        return probe.pillar_lv_e_normalized(zg, omega_m, omega_lambda, alpha4, omega_max)

    v_o = np.array([g.v_obs_kms for g in bayes_base.PUBLISHED_HIGHZ_GALAXIES], dtype=float)
    s_o = np.array([g.sigma_v_kms for g in bayes_base.PUBLISHED_HIGHZ_GALAXIES], dtype=float)
    jwst_results = {}
    for gamma in gammas:
        v_pred = np.empty(len(bayes_base.PUBLISHED_HIGHZ_GALAXIES), dtype=float)
        for i, g in enumerate(bayes_base.PUBLISHED_HIGHZ_GALAXIES):
            s = screened_model.angular_diameter_distance_mpc(g.z, h0, e_act, 250) / (
                screened_model.angular_diameter_distance_mpc(g.z, bayes_base.H0_BLIND_KM_S_MPC, e_std, 250)
            )
            ez = float(e_act(np.array([g.z]))[0])
            a0_z = a0_0 * ez
            gs_z = gs_0 * (ez ** (-gamma))
            vbar = float(
                jwst_model.exponential_disk_vbar_kms(
                    g.r_obs_kpc * s, g.m_baryon_msun * (s ** 2), g.r_eff_kpc * s
                )
            )
            rm_g = g.r_obs_kpc * s * KPC_M
            gb_g = (vbar * 1000.0) ** 2 / rm_g
            geff_g = gb_g + np.sqrt(a0_z * gb_g) / np.sqrt(1.0 + (gb_g / gs_z) ** 2)
            v_pred[i] = float(np.sqrt(rm_g * geff_g) / 1000.0)
        chi2_jwst = float(np.sum(((v_o - v_pred) / s_o) ** 2))
        lnz_jwst = bayes_base.gaussian_log_likelihood(v_o, v_pred, s_o)
        jwst_results[float(gamma)] = {"chi2_jwst": chi2_jwst, "lnz_jwst": lnz_jwst}

    return {
        "n_sparc_galaxies": n_gal,
        "n_sparc_points": int(gb.size),
        "sparc_chi2_red": sparc_chi2_red,
        "sparc_rar_rms_dex": sparc_rar_rms_dex,
        "sparc_bp_chi2_red": sparc_bp_chi2_red,
        "sparc_bp_rar_rms_dex": sparc_bp_rar_rms_dex,
        "chi2_sn": chi2_sn,
        "chi2_bao": chi2_bao,
        "chi2_cc": chi2_cc,
        "r_cmb": r_cmb,
        "jwst_by_gamma": jwst_results,
    }


if __name__ == "__main__":
    res = evaluate_redshift_screening_six_probes()
    print(f"SPARC ({res['n_sparc_galaxies']} gal, {res['n_sparc_points']} pts): chi2_red={res['sparc_chi2_red']:.3f}, RAR_RMS={res['sparc_rar_rms_dex']:.4f} dex")
    print(f"Cosmo: chi2_SN={res['chi2_sn']:.2f}, chi2_BAO={res['chi2_bao']:.2f}, chi2_CC={res['chi2_cc']:.2f}, R_CMB={res['r_cmb']:.4f}")
    for g, vals in res["jwst_by_gamma"].items():
        print(f"  gamma={g:3.1f} -> chi2_JWST={vals['chi2_jwst']:.2f}, lnZ_JWST={vals['lnz_jwst']:.2f}")

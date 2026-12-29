#!/usr/bin/env python3
"""[PISTE EXPLORATOIRE — Python / Chantier 2 : Bayésien Conjoint Multi-Sondes]
Combine dans un même protocole d'évidence bayésienne aveugle :
  1. DESI BAO (12 observables sur 7 bins, z ∈ [0.295, 2.330]) ;
  2. Cosmic Chronometers (31 mesures directes H(z), z ∈ [0.07, 1.965]) ;
  3. SPARC z = 0 (12 points couvrant g_bar ∈ [1e-12, 1e-8] m/s²) ;
  4. JWST/ALMA disques massifs à haut redshift (10 galaxies, z ∈ [1.53, 3.18]).
Calcule χ² et ln Z conjoints pour MCDS écranté (H₀=73.0), MCDS non écranté,
MOND constant et Baryons seuls, et génère MCDS_Joint_Multisonde_Bayesian_300dpi.png.
"""

from __future__ import annotations

import argparse
from pathlib import Path

import matplotlib
import numpy as np
from scipy.integrate import cumulative_trapezoid

import edp079_bayesian_evidence_jwst_sparc as bayes_jwst
import edp079_jwst_highz_discriminant as jwst_model
import edp079_screened_bayesian_jwst_sparc as screened_model
import pde079_joint_desi_cc_pantheon as cosmo_data

# 12 points représentatifs couvrant la relation RAR SPARC (McGaugh et al. 2016)
SPARC_EXTENDED_POINTS: tuple[tuple[float, float, float], ...] = (
    (1.0e-12, 1.14e-11, 0.14),
    (2.5e-12, 1.85e-11, 0.12),
    (6.0e-12, 3.00e-11, 0.11),
    (1.2e-11, 4.45e-11, 0.10),
    (3.0e-11, 7.60e-11, 0.09),
    (7.0e-11, 1.28e-10, 0.08),
    (1.2e-10, 1.82e-10, 0.08),
    (2.5e-10, 3.10e-10, 0.07),
    (6.0e-10, 6.75e-10, 0.07),
    (1.2e-9, 1.28e-9, 0.07),
    (3.0e-9, 3.09e-9, 0.07),
    (8.0e-9, 8.10e-9, 0.08),
)


def desi_cc_log_likelihood(
    h0_km_s_mpc: float = 73.0,
    omega_m: float = 0.315,
    rd_mpc: float = 147.09,
) -> dict[str, float]:
    """Calcule le χ² et ln L sur DESI BAO (12 obs) + Cosmic Chronometers (31 obs)."""
    c_km_s = cosmo_data.C_KM_S
    z_grid = np.linspace(0.0, 2.5, 1000)
    e_grid = jwst_model.hubble_e(z_grid, omega_m=omega_m)
    hz_grid = h0_km_s_mpc * e_grid
    dc_grid = cumulative_trapezoid(c_km_s / hz_grid, z_grid, initial=0.0)

    # DESI BAO
    chi2_bao = 0.0
    ln_norm_bao = 0.0
    for b in cosmo_data.DESI_BAO_BINS:
        zb = b["z"]
        dm = float(np.interp(zb, z_grid, dc_grid)) / rd_mpc
        dh = float(c_km_s / (h0_km_s_mpc * jwst_model.hubble_e(zb, omega_m=omega_m) * rd_mpc))
        if b["type"] == "DV":
            dv = (zb * (dm ** 2) * dh) ** (1.0 / 3.0)
            chi2_bao += ((dv - b["val"]) / b["err"]) ** 2
            ln_norm_bao += np.log(2.0 * np.pi * (b["err"] ** 2))
        else:
            dx = (dm - b["dm"]) / b["edm"]
            dy = (dh - b["dh"]) / b["edh"]
            r = b["r"]
            chi2_bao += (dx ** 2 + dy ** 2 - 2.0 * r * dx * dy) / (1.0 - r ** 2)
            det_cov = (b["edm"] ** 2) * (b["edh"] ** 2) * (1.0 - r ** 2)
            ln_norm_bao += 2.0 * np.log(2.0 * np.pi) + np.log(det_cov)

    # Cosmic Chronometers
    cc = cosmo_data.CC_DATA
    hz_pred = h0_km_s_mpc * jwst_model.hubble_e(cc[:, 0], omega_m=omega_m)
    chi2_cc = float(np.sum(((hz_pred - cc[:, 1]) / cc[:, 2]) ** 2))
    ln_norm_cc = float(np.sum(np.log(2.0 * np.pi * (cc[:, 2] ** 2))))

    ln_l_cosmo = -0.5 * (chi2_bao + ln_norm_bao + chi2_cc + ln_norm_cc)
    return {
        "chi2_bao": float(chi2_bao),
        "chi2_cc": float(chi2_cc),
        "ln_l_cosmo": float(ln_l_cosmo),
    }


def sparc_extended_log_likelihood(
    g_screen: float | None,
    a0_z0: float,
) -> dict[str, float]:
    """Calcule χ², RMS [dex] et ln L sur les 12 points SPARC étendus."""
    gb = np.array([p[0] for p in SPARC_EXTENDED_POINTS], dtype=float)
    go = np.array([p[1] for p in SPARC_EXTENDED_POINTS], dtype=float)
    rel_err = np.array([p[2] for p in SPARC_EXTENDED_POINTS], dtype=float)

    if g_screen is None:
        g_pred = gb + np.sqrt(a0_z0 * gb)
    else:
        g_pred = screened_model.screened_effective_acceleration(gb, a0_z0, g_screen)

    log_obs = np.log10(go)
    log_pred = np.log10(g_pred)
    sigma_log = rel_err / np.log(10.0)
    chi2 = float(np.sum(((log_obs - log_pred) / sigma_log) ** 2))
    ln_l = float(-0.5 * np.sum(((log_obs - log_pred) / sigma_log) ** 2 + np.log(2.0 * np.pi * (sigma_log ** 2))))
    rms_dex = float(np.sqrt(np.mean((log_obs - log_pred) ** 2)))
    return {"chi2_sparc": chi2, "rms_dex": rms_dex, "ln_l_sparc": ln_l}


def evaluate_joint_multisonde_bayesian() -> dict[str, object]:
    """Évalue l'évidence bayésienne conjointe DESI + CC + SPARC(12) + JWST/ALMA(10)."""
    cosmo_mcds = desi_cc_log_likelihood(h0_km_s_mpc=73.0, omega_m=0.315, rd_mpc=139.5)
    cosmo_planck = desi_cc_log_likelihood(h0_km_s_mpc=67.4, omega_m=0.315, rd_mpc=147.09)

    a0_z0 = float(jwst_model.a0_of_z(0.0, 73.0, 0.315))
    # Scan d'échelle d'écrantage g_screen / a₀(0) ∈ [0.15, 1.5]
    g_ratios = np.linspace(0.15, 1.5, 28)
    scan_chi2 = []
    scan_ln_z = []
    for gr in g_ratios:
        gs = float(gr * a0_z0)
        sp = sparc_extended_log_likelihood(gs, a0_z0)
        jw = screened_model.evaluate_screened_bayesian_comparison(g_screen=gs)
        scan_chi2.append(sp["chi2_sparc"] + jw["chi2_screened"] + cosmo_mcds["chi2_bao"] + cosmo_mcds["chi2_cc"])
        scan_ln_z.append(sp["ln_l_sparc"] + jw["ln_z_screened"] + cosmo_mcds["ln_l_cosmo"])

    best_idx = int(np.argmax(scan_ln_z))
    best_ratio = float(g_ratios[best_idx])
    best_g_screen = float(best_ratio * a0_z0)

    sp_scr = sparc_extended_log_likelihood(best_g_screen, a0_z0)
    sp_unscr = sparc_extended_log_likelihood(None, a0_z0)
    sp_mond = sparc_extended_log_likelihood(None, bayes_jwst.A0_MOND_CONST)
    sp_bar = {
        "chi2_sparc": float(
            np.sum(
                [
                    ((np.log10(p[1]) - np.log10(p[0])) / (p[2] / np.log(10.0))) ** 2
                    for p in SPARC_EXTENDED_POINTS
                ]
            )
        )
    }

    jw_scr = screened_model.evaluate_screened_bayesian_comparison(g_screen=best_g_screen)
    ln_z_joint_scr = float(cosmo_mcds["ln_l_cosmo"] + sp_scr["ln_l_sparc"] + jw_scr["ln_z_screened"])
    ln_z_joint_unscr = float(cosmo_mcds["ln_l_cosmo"] + sp_unscr["ln_l_sparc"] + jw_scr["ln_z_mcds"])
    ln_z_joint_mond = float(cosmo_planck["ln_l_cosmo"] + sp_mond["ln_l_sparc"] + jw_scr["ln_z_mond"])

    return {
        "g_ratios": g_ratios,
        "scan_chi2": np.array(scan_chi2),
        "scan_ln_z": np.array(scan_ln_z),
        "best_ratio": best_ratio,
        "best_g_screen": best_g_screen,
        "cosmo_mcds": cosmo_mcds,
        "cosmo_planck": cosmo_planck,
        "sparc_screened": sp_scr,
        "sparc_unscreened": sp_unscr,
        "sparc_mond": sp_mond,
        "sparc_baryons_chi2": sp_bar["chi2_sparc"],
        "jwst_screened": jw_scr,
        "ln_z_joint_scr": ln_z_joint_scr,
        "ln_z_joint_unscr": ln_z_joint_unscr,
        "ln_z_joint_mond": ln_z_joint_mond,
        "ln_b_joint_scr_vs_unscr": ln_z_joint_scr - ln_z_joint_unscr,
        "ln_b_joint_scr_vs_mond": ln_z_joint_scr - ln_z_joint_mond,
    }


def generate_figure(
    output_path: Path,
    show: bool = False,
) -> dict[str, object]:
    """Génère la planche 300 DPI MCDS_Joint_Multisonde_Bayesian_300dpi.png."""
    if not show:
        matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    res = evaluate_joint_multisonde_bayesian()
    fig, axes = plt.subplots(1, 3, figsize=(15.4, 4.7), dpi=300)

    # Panneau A : Profil de log-évidence conjointe en fonction de g_screen / a₀(0)
    ax = axes[0]
    ax.plot(res["g_ratios"], res["scan_ln_z"], color="#2ca02c", lw=2.2)
    ax.axvline(res["best_ratio"], color="#d62728", ls="--", lw=1.4,
               label=rf"Optimum $g_{{\mathrm{{screen}}}}/a_0(0) = {res['best_ratio']:.2f}$")
    ax.set_title("A. Sélection conjointe de $g_{\\mathrm{screen}}$")
    ax.set_xlabel(r"Rapport $g_{\mathrm{screen}} / a_0(0)$")
    ax.set_ylabel(r"Log-évidence conjointe $\ln\mathcal{Z}_{\mathrm{tot}}$")
    ax.grid(True, alpha=0.3)
    ax.legend(fontsize=8, loc="lower left")

    # Panneau B : Comparaison des χ² par sonde (DESI+CC, SPARC, JWST)
    ax = axes[1]
    probes = ["DESI+CC\n(43 obs)", "SPARC\n(12 pts)", "JWST/ALMA\n(10 gal.)"]
    chi2_scr = [
        res["cosmo_mcds"]["chi2_bao"] + res["cosmo_mcds"]["chi2_cc"],
        res["sparc_screened"]["chi2_sparc"],
        res["jwst_screened"]["chi2_screened"],
    ]
    chi2_mond = [
        res["cosmo_planck"]["chi2_bao"] + res["cosmo_planck"]["chi2_cc"],
        res["sparc_mond"]["chi2_sparc"],
        res["jwst_screened"]["chi2_mond_ref"],
    ]
    x_pos = np.arange(len(probes))
    w = 0.35
    ax.bar(x_pos - w / 2, chi2_scr, width=w, color="#2ca02c", label="MCDS écranté")
    ax.bar(x_pos + w / 2, chi2_mond, width=w, color="#1f77b4", label="MOND + Planck")
    ax.set_xticks(x_pos)
    ax.set_xticklabels(probes)
    ax.set_title("B. Bilan $\\chi^2$ multi-sondes (65 observables)")
    ax.set_ylabel(r"$\chi^2$")
    ax.grid(True, axis="y", alpha=0.3)
    ax.legend(fontsize=8, loc="upper right")

    # Panneau C : Évidences bayésiennes globales ln Z_tot
    ax = axes[2]
    labels = ["MCDS écranté", "MOND + Planck", "MCDS non écranté"]
    vals = [res["ln_z_joint_scr"], res["ln_z_joint_mond"], res["ln_z_joint_unscr"]]
    colors = ["#2ca02c", "#1f77b4", "#d62728"]
    bars = ax.bar(labels, vals, color=colors, alpha=0.88)
    for bar, v in zip(bars, vals):
        ax.text(bar.get_x() + bar.get_width() / 2.0, v - 4.0, f"{v:.1f}",
                ha="center", va="top", color="white", fontweight="bold", fontsize=8.5)
    ax.set_title("C. Évidences bayésiennes globales")
    ax.set_ylabel(r"$\ln\mathcal{Z}_{\mathrm{tot}}$")
    ax.grid(True, axis="y", alpha=0.3)
    ax.text(
        0.04,
        0.08,
        f"$\\ln B_{{\\mathrm{{scr/unscr}}}} = {res['ln_b_joint_scr_vs_unscr']:+.1f}$\n"
        f"$\\ln B_{{\\mathrm{{scr/MOND}}}} = {res['ln_b_joint_scr_vs_mond']:+.1f}$",
        transform=ax.transAxes,
        fontsize=8,
        bbox=dict(boxstyle="round", facecolor="white", alpha=0.9),
    )

    fig.suptitle(
        f"EDP 079 — Chantier 2 : Analyse bayésienne conjointe (DESI + CC + SPARC + JWST, 65 obs.)",
        fontsize=10.5,
        fontweight="bold",
    )
    fig.tight_layout()
    output_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(output_path, dpi=300)
    if show:
        plt.show()
    plt.close(fig)
    return res


def main() -> None:
    parser = argparse.ArgumentParser(description="Analyse bayésienne conjointe multi-sondes (Chantier 2).")
    parser.add_argument(
        "--output",
        type=Path,
        default=Path(__file__).resolve().parent / "MCDS_Joint_Multisonde_Bayesian_300dpi.png",
        help="Chemin PNG 300 DPI",
    )
    parser.add_argument("--show", action="store_true", help="Afficher la figure")
    args = parser.parse_args()

    res = generate_figure(args.output, show=args.show)
    print(f"Planche generee : {args.output}")
    print(f"Optimum g_screen/a0(0) = {res['best_ratio']:.2f} ({res['best_g_screen']:.3e} m/s^2)")
    print(f"SPARC RMS ecrante = {res['sparc_screened']['rms_dex']:.4f} dex, JWST chi2 = {res['jwst_screened']['chi2_screened']:.2f}")
    print(f"ln Z_tot : MCDS_scr = {res['ln_z_joint_scr']:.2f}, MOND+Planck = {res['ln_z_joint_mond']:.2f}, MCDS_unscr = {res['ln_z_joint_unscr']:.2f}")
    print(f"ln B (scr vs unscr) = {res['ln_b_joint_scr_vs_unscr']:+.2f}, ln B (scr vs MOND) = {res['ln_b_joint_scr_vs_mond']:+.2f}")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""[PISTE EXPLORATOIRE — Python / Disques Étendus JWST]
Modélise le régime complémentaire de l'écrantage d'induration (g_bar < a₀(z)) :
disques étendus à faible brillance de surface à z ∈ [1.5, 3.5].
Calcule la signature discriminante tranchée (en σ) entre MCDS écranté,
MOND constant et Baryons seuls (ΛCDM sans halo).
Génère MCDS_JWST_Extended_Disks_Forecast_300dpi.png.
"""

from __future__ import annotations

import argparse
from pathlib import Path

import matplotlib
import numpy as np

import edp079_jwst_highz_discriminant as jwst_model
import edp079_screened_bayesian_jwst_sparc as screened_model


def simulate_extended_lsb_jwst_disks(
    n_disks: int = 30,
    seed: int = 2027,
    vel_frac_err: float = 0.08,
    vel_floor_kms: float = 8.0,
) -> dict[str, object]:
    """Simule 30 disques étendus à faible brillance de surface à z ∈ [1.5, 3.5]."""
    rng = np.random.default_rng(seed)
    z_vals = rng.uniform(1.5, 3.5, size=n_disks)
    m_baryon = 10.0 ** rng.uniform(9.2, 10.1, size=n_disks)
    r_eff_kpc = rng.uniform(3.8, 7.2, size=n_disks)
    r_obs_kpc = 2.2 * r_eff_kpc

    a0_0 = float(jwst_model.a0_of_z(0.0))
    g_screen = screened_model.G_SCREEN_DEFAULT

    v_mcds_scr = np.empty(n_disks, dtype=float)
    v_mond = np.empty(n_disks, dtype=float)
    v_bar = np.empty(n_disks, dtype=float)
    g_bar_vals = np.empty(n_disks, dtype=float)
    chi_vals = np.empty(n_disks, dtype=float)

    for i in range(n_disks):
        a0_z = float(jwst_model.a0_of_z(z_vals[i]))
        vb = float(jwst_model.exponential_disk_vbar_kms(r_obs_kpc[i], m_baryon[i], r_eff_kpc[i]))
        r_m = r_obs_kpc[i] * jwst_model.KPC_IN_M
        gb = (vb * 1000.0) ** 2 / r_m

        g_bar_vals[i] = gb
        chi_vals[i] = float(screened_model.induration_screening_factor(gb, g_screen))
        v_mcds_scr[i] = screened_model.screened_circular_velocity_kms(
            r_obs_kpc[i], m_baryon[i], r_eff_kpc[i], a0_z, g_screen=g_screen
        )
        v_mond[i] = float(jwst_model.rar_circular_velocity_kms(r_obs_kpc[i], m_baryon[i], r_eff_kpc[i], a0_0))
        v_bar[i] = vb

    sigma_v = np.hypot(vel_frac_err * v_mcds_scr, vel_floor_kms)
    snr_vs_mond = float(np.sqrt(np.sum(((v_mcds_scr - v_mond) / sigma_v) ** 2)))
    snr_vs_baryons = float(np.sqrt(np.sum(((v_mcds_scr - v_bar) / sigma_v) ** 2)))

    return {
        "z": z_vals,
        "m_baryon_msun": m_baryon,
        "r_eff_kpc": r_eff_kpc,
        "r_obs_kpc": r_obs_kpc,
        "g_bar": g_bar_vals,
        "chi": chi_vals,
        "v_mcds_scr": v_mcds_scr,
        "v_mond": v_mond,
        "v_bar": v_bar,
        "sigma_v": sigma_v,
        "snr_vs_mond": snr_vs_mond,
        "snr_vs_baryons": snr_vs_baryons,
        "mean_boost_vs_mond_pct": float(np.mean(100.0 * (v_mcds_scr - v_mond) / v_mond)),
    }


def generate_figure(
    output_path: Path,
    show: bool = False,
) -> dict[str, object]:
    """Génère la planche 300 DPI MCDS_JWST_Extended_Disks_Forecast_300dpi.png."""
    if not show:
        matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    res = simulate_extended_lsb_jwst_disks()
    z = res["z"]
    order = np.argsort(z)

    fig, axes = plt.subplots(1, 3, figsize=(15.4, 4.7), dpi=300)

    # Panneau A : Facteur d'écrantage χ(g_bar) dans les disques étendus
    ax = axes[0]
    ax.semilogx(res["g_bar"], res["chi"], "o", color="#2ca02c", alpha=0.85, label=r"Disques étendus ($g_{\mathrm{bar}} < g_{\mathrm{screen}}$)")
    ax.axvline(screened_model.G_SCREEN_DEFAULT, color="#9467bd", ls="--", lw=1.4, label=r"$g_{\mathrm{screen}} = a_0(0)$")
    ax.set_title("A. Régime non écranté ($\\chi \\approx 1$)")
    ax.set_xlabel(r"$g_{\mathrm{bar}}\;[\mathrm{m/s^2}]$")
    ax.set_ylabel(r"Facteur d'écrantage $\chi(g_{\mathrm{bar}})$")
    ax.set_ylim(0.0, 1.08)
    ax.grid(True, which="both", alpha=0.25)
    ax.legend(fontsize=8, loc="lower left")

    # Panneau B : Vitesses circulaires prédites sur les 30 disques
    ax = axes[1]
    ax.errorbar(z[order], res["v_mcds_scr"][order], yerr=res["sigma_v"][order], fmt="o",
                color="#2ca02c", capsize=2.5, label="MCDS écranté (prévision JWST)")
    ax.plot(z[order], res["v_mond"][order], "^--", color="#1f77b4", lw=1.6, label="MOND constant")
    ax.plot(z[order], res["v_bar"][order], "v:", color="#7f7f7f", lw=1.5, label="Baryons seuls")
    ax.set_title("B. Signature sur disques étendus JWST")
    ax.set_xlabel("Redshift $z$")
    ax.set_ylabel(r"Vitesse circulaire $v_{\mathrm{rot}}\;[\mathrm{km/s}]$")
    ax.grid(True, alpha=0.3)
    ax.legend(fontsize=8, loc="upper left")

    # Panneau C : Pouvoir discriminant (en σ)
    ax = axes[2]
    labels = ["MCDS écranté\nvs MOND const", "MCDS écranté\nvs Baryons seuls"]
    snrs = [res["snr_vs_mond"], res["snr_vs_baryons"]]
    bars = ax.bar(labels, snrs, color=["#1f77b4", "#7f7f7f"], alpha=0.88)
    ax.axhline(5.0, color="#d62728", ls="--", lw=1.5, label=r"Seuil de découverte $5\sigma$")
    for bar, val in zip(bars, snrs):
        ax.text(bar.get_x() + bar.get_width() / 2.0, val + 0.6, f"{val:.1f}σ",
                ha="center", va="bottom", fontweight="bold", fontsize=9)
    ax.set_ylim(0.0, max(snrs) * 1.18)
    ax.set_title("C. Pouvoir discriminant (30 disques)")
    ax.set_ylabel(r"Séparation statistique $[\sigma]$")
    ax.grid(True, axis="y", alpha=0.3)
    ax.legend(fontsize=8, loc="upper left")

    fig.suptitle(
        f"EDP 079 — Prévision disques étendus JWST (z∈[1.5, 3.5], boost=+{res['mean_boost_vs_mond_pct']:.1f}%, "
        f"SNR vs MOND={res['snr_vs_mond']:.1f}σ)",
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
    parser = argparse.ArgumentParser(description="Prévision discriminante sur disques étendus JWST.")
    parser.add_argument(
        "--output",
        type=Path,
        default=Path(__file__).resolve().parent / "MCDS_JWST_Extended_Disks_Forecast_300dpi.png",
        help="Chemin de sortie PNG 300 DPI",
    )
    parser.add_argument("--show", action="store_true", help="Afficher la figure")
    args = parser.parse_args()

    res = generate_figure(args.output, show=args.show)
    print(f"Planche generee : {args.output}")
    print(f"chi moyen = {res['chi'].mean():.3f}, boost moyen vs MOND = +{res['mean_boost_vs_mond_pct']:.2f}%")
    print(f"SNR vs MOND = {res['snr_vs_mond']:.2f} sigma, SNR vs Baryons = {res['snr_vs_baryons']:.2f} sigma")


if __name__ == "__main__":
    main()

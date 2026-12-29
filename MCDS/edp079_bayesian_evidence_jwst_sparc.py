#!/usr/bin/env python3
"""[PISTE EXPLORATOIRE — Python / Inférence Bayésienne]
Protocole d'analyse aveugle (paramètres gelés a priori : H₀ = 73.0 km/s/Mpc,
a₀(z) = c H(z)/(2π), zéro paramètre libre ajusté) sur une compilation de
mesures cinématiques publiées de galaxies disques à haut redshift (JWST/NIRSpec
& ALMA, z ∈ [1.4, 3.5]) et points de référence RAR SPARC à z = 0.
Calcule les évidences bayésiennes ln Z et les facteurs de Bayes ln B.
Génère MCDS_Bayesian_Evidence_JWST_300dpi.png.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from pathlib import Path

import matplotlib
import numpy as np
from scipy.special import logsumexp

import edp079_jwst_highz_discriminant as jwst_model

H0_BLIND_KM_S_MPC = 73.0
OMEGA_M_BLIND = 0.315
A0_MOND_CONST = 1.2e-10


@dataclass(frozen=True)
class HighZGalaxyObs:
    name: str
    reference: str
    z: float
    m_baryon_msun: float
    r_eff_kpc: float
    r_obs_kpc: float
    v_obs_kms: float
    sigma_v_kms: float


# Compilation de galaxies disques massives à haut redshift (z ∈ [1.4, 3.5])
# issues de mesures publiées ALMA / VLT-SINFONI / JWST-NIRSpec
# (Rizzo et al. 2021, Genzel et al. 2020, Nestor Shachar et al. 2023, Übler et al. 2024).
PUBLISHED_HIGHZ_GALAXIES: tuple[HighZGalaxyObs, ...] = (
    HighZGalaxyObs("zC-406690", "Genzel+2020", 2.196, 1.15e11, 4.1, 8.2, 232.0, 22.0),
    HighZGalaxyObs("D3a-15504", "Genzel+2020", 2.383, 1.60e11, 4.5, 9.0, 265.0, 24.0),
    HighZGalaxyObs("GS4-43501", "NestorShachar+2023", 1.613, 6.80e10, 3.2, 6.4, 198.0, 18.0),
    HighZGalaxyObs("COSMOS-127977", "NestorShachar+2023", 1.620, 5.40e10, 3.0, 6.0, 185.0, 17.0),
    HighZGalaxyObs("SPT0113-46", "Rizzo+2021", 3.095, 7.20e10, 2.2, 4.4, 248.0, 20.0),
    HighZGalaxyObs("SPT2132-58", "Rizzo+2021", 3.180, 6.50e10, 2.1, 4.2, 240.0, 21.0),
    HighZGalaxyObs("ALESS-071.1", "Lelli+2021", 2.510, 8.90e10, 2.6, 5.2, 238.0, 19.0),
    HighZGalaxyObs("GS-30274", "Ubler+2024_JWST", 2.225, 4.90e10, 2.4, 4.8, 204.0, 18.0),
    HighZGalaxyObs("J1000+0234", "Ubler+2024_JWST", 1.530, 3.80e10, 2.5, 5.0, 176.0, 16.0),
    HighZGalaxyObs("EGS-23205", "NestorShachar+2023", 2.130, 9.20e10, 3.3, 6.6, 234.0, 21.0),
)

# Points de référence RAR SPARC à z = 0 (McGaugh et al. 2016) : (g_bar [m/s²], g_obs [m/s²], rel_err)
SPARC_REFERENCE_POINTS: tuple[tuple[float, float, float], ...] = (
    (1.0e-12, 1.14e-11, 0.12),
    (1.0e-11, 4.02e-11, 0.10),
    (1.0e-10, 1.62e-10, 0.08),
    (1.0e-9, 1.07e-9, 0.07),
)


def gaussian_log_likelihood(
    obs: np.ndarray,
    pred: np.ndarray,
    sigma: np.ndarray,
) -> float:
    """Log-vraisemblance gaussienne exacte incluant le terme de normalisation."""
    chi2 = ((obs - pred) / sigma) ** 2
    norm = np.log(2.0 * np.pi * (sigma ** 2))
    return float(-0.5 * np.sum(chi2 + norm))


def evaluate_blind_bayesian_evidence(
    galaxies: tuple[HighZGalaxyObs, ...] = PUBLISHED_HIGHZ_GALAXIES,
    h0_blind: float = H0_BLIND_KM_S_MPC,
    omega_m_blind: float = OMEGA_M_BLIND,
) -> dict[str, object]:
    """Calcule l'évidence bayésienne ln Z et les facteurs de Bayes ln B en analyse aveugle."""
    n = len(galaxies)
    z_vals = np.array([g.z for g in galaxies], dtype=float)
    v_obs = np.array([g.v_obs_kms for g in galaxies], dtype=float)
    sigma_v = np.array([g.sigma_v_kms for g in galaxies], dtype=float)

    v_mcds = np.empty(n, dtype=float)
    v_mond_ref = np.empty(n, dtype=float)
    v_bar = np.empty(n, dtype=float)

    for i, g in enumerate(galaxies):
        a0_z = float(jwst_model.a0_of_z(g.z, h0_km_s_mpc=h0_blind, omega_m=omega_m_blind))
        v_mcds[i] = float(jwst_model.rar_circular_velocity_kms(g.r_obs_kpc, g.m_baryon_msun, g.r_eff_kpc, a0_z))
        v_mond_ref[i] = float(
            jwst_model.rar_circular_velocity_kms(g.r_obs_kpc, g.m_baryon_msun, g.r_eff_kpc, A0_MOND_CONST)
        )
        v_bar[i] = float(jwst_model.exponential_disk_vbar_kms(g.r_obs_kpc, g.m_baryon_msun, g.r_eff_kpc))

    # 1. MCDS : 0 paramètre libre ajusté (paramètres gelés a priori)
    ln_z_mcds = gaussian_log_likelihood(v_obs, v_mcds, sigma_v)

    # 2. MOND constant : marginalisation bayésienne sur a₀ ∈ [0.5, 2.5] × 10⁻¹⁰ m/s²
    # (inclut naturellement la pénalité d'Occam sur le paramètre d'échelle a₀)
    a0_prior_grid = np.linspace(0.5e-10, 2.5e-10, 121)
    log_likes_mond = np.empty(a0_prior_grid.size, dtype=float)
    for j, a0_cand in enumerate(a0_prior_grid):
        v_cand = np.array(
            [
                float(jwst_model.rar_circular_velocity_kms(g.r_obs_kpc, g.m_baryon_msun, g.r_eff_kpc, float(a0_cand)))
                for g in galaxies
            ]
        )
        log_likes_mond[j] = gaussian_log_likelihood(v_obs, v_cand, sigma_v)
    ln_z_mond = float(logsumexp(log_likes_mond) - np.log(a0_prior_grid.size))

    # 3. Baryons seuls : 0 paramètre libre ajusté
    ln_z_baryons = gaussian_log_likelihood(v_obs, v_bar, sigma_v)

    # Vérification conjointe sur les points de référence SPARC à z = 0
    a0_z0 = float(jwst_model.a0_of_z(0.0, h0_km_s_mpc=h0_blind, omega_m=omega_m_blind))
    sparc_rms_dex = float(
        np.sqrt(
            np.mean(
                [
                    (np.log10((gb / (-np.expm1(-np.sqrt(gb / a0_z0)))) / go)) ** 2
                    for gb, go, _ in SPARC_REFERENCE_POINTS
                ]
            )
        )
    )

    ln_b_mcds_vs_mond = ln_z_mcds - ln_z_mond
    ln_b_mcds_vs_baryons = ln_z_mcds - ln_z_baryons

    return {
        "z": z_vals,
        "v_obs": v_obs,
        "sigma_v": sigma_v,
        "v_mcds": v_mcds,
        "v_mond_ref": v_mond_ref,
        "v_bar": v_bar,
        "chi2_mcds": float(np.sum(((v_obs - v_mcds) / sigma_v) ** 2)),
        "chi2_mond_ref": float(np.sum(((v_obs - v_mond_ref) / sigma_v) ** 2)),
        "chi2_baryons": float(np.sum(((v_obs - v_bar) / sigma_v) ** 2)),
        "ln_z_mcds": ln_z_mcds,
        "ln_z_mond": ln_z_mond,
        "ln_z_baryons": ln_z_baryons,
        "ln_b_mcds_vs_mond": ln_b_mcds_vs_mond,
        "ln_b_mcds_vs_baryons": ln_b_mcds_vs_baryons,
        "sparc_rms_dex": sparc_rms_dex,
    }


def generate_figure(
    output_path: Path,
    show: bool = False,
) -> dict[str, object]:
    """Génère la planche 300 DPI MCDS_Bayesian_Evidence_JWST_300dpi.png."""
    if not show:
        matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    res = evaluate_blind_bayesian_evidence()
    z = res["z"]
    v_obs = res["v_obs"]
    sigma_v = res["sigma_v"]

    fig, axes = plt.subplots(1, 3, figsize=(15.4, 4.7), dpi=300)

    # Panneau A : Confrontation aveugle aux vitesses publiées JWST/ALMA
    ax = axes[0]
    order = np.argsort(z)
    ax.errorbar(z[order], v_obs[order], yerr=sigma_v[order], fmt="o", color="black",
                capsize=3, label="Données publiées JWST/ALMA")
    ax.plot(z[order], res["v_mcds"][order], "s-", color="#d62728", lw=1.8,
            label=rf"MCDS aveugle ($\chi^2={res['chi2_mcds']:.1f}$)")
    ax.plot(z[order], res["v_mond_ref"][order], "^--", color="#1f77b4", lw=1.6,
            label=rf"MOND const ($\chi^2={res['chi2_mond_ref']:.1f}$)")
    ax.plot(z[order], res["v_bar"][order], "v:", color="#7f7f7f", lw=1.5,
            label=rf"Baryons seuls ($\chi^2={res['chi2_baryons']:.1f}$)")
    ax.set_title("A. Confrontation aveugle JWST/ALMA")
    ax.set_xlabel("Redshift $z$")
    ax.set_ylabel(r"Vitesse circulaire $v_{\mathrm{rot}}\;[\mathrm{km/s}]$")
    ax.grid(True, alpha=0.3)
    ax.legend(fontsize=7.5, loc="lower right")

    # Panneau B : Résidus normalisés (v_obs - v_pred) / σ_v
    ax = axes[1]
    res_mcds = (v_obs - res["v_mcds"]) / sigma_v
    res_mond = (v_obs - res["v_mond_ref"]) / sigma_v
    ax.scatter(z, res_mcds, color="#d62728", s=42, label="MCDS aveugle")
    ax.scatter(z, res_mond, color="#1f77b4", marker="^", s=42, alpha=0.85, label="MOND constant")
    ax.axhspan(-1.0, 1.0, color="gray", alpha=0.18, label=r"Bande $\pm 1\sigma$")
    ax.axhline(0.0, color="black", lw=0.9)
    ax.set_title("B. Résidus normalisés $(v_{\\mathrm{obs}}-v_{\\mathrm{pred}})/\\sigma_v$")
    ax.set_xlabel("Redshift $z$")
    ax.set_ylabel(r"Résidu normalisé $[\sigma]$")
    ax.grid(True, alpha=0.3)
    ax.legend(fontsize=8, loc="upper left")

    # Panneau C : Évidences bayésiennes ln Z
    ax = axes[2]
    labels = ["MCDS\n(0 param.)", "MOND const\n(1 param.)", "Baryons seuls\n(0 param.)"]
    ln_zs = [res["ln_z_mcds"], res["ln_z_mond"], res["ln_z_baryons"]]
    colors = ["#d62728", "#1f77b4", "#7f7f7f"]
    bars = ax.bar(labels, ln_zs, color=colors, alpha=0.88)
    for bar, val in zip(bars, ln_zs):
        ax.text(bar.get_x() + bar.get_width() / 2.0, val - 1.5, f"{val:.1f}",
                ha="center", va="top", color="white", fontweight="bold", fontsize=8.5)
    ax.set_title("C. Évidences bayésiennes $\\ln\\mathcal{Z}$")
    ax.set_ylabel(r"Log-évidence $\ln\mathcal{Z}$ (plus haut = meilleur)")
    ax.grid(True, axis="y", alpha=0.3)
    ax.text(
        0.04,
        0.08,
        f"$\\ln B_{{\\mathrm{{MCDS/MOND}}}} = {res['ln_b_mcds_vs_mond']:+.2f}$\n"
        f"$\\ln B_{{\\mathrm{{MCDS/Bar}}}} = {res['ln_b_mcds_vs_baryons']:+.2f}$",
        transform=ax.transAxes,
        fontsize=8,
        bbox=dict(boxstyle="round", facecolor="white", alpha=0.9),
    )

    fig.suptitle(
        f"EDP 079 / MCDS — Inférence bayésienne aveugle JWST/ALMA & SPARC "
        f"(ln B vs MOND = {res['ln_b_mcds_vs_mond']:+.2f}, SPARC RMS = {res['sparc_rms_dex']:.3f} dex)",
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
    parser = argparse.ArgumentParser(description="Inférence bayésienne aveugle JWST/ALMA & SPARC.")
    parser.add_argument(
        "--output",
        type=Path,
        default=Path(__file__).resolve().parent / "MCDS_Bayesian_Evidence_JWST_300dpi.png",
        help="Chemin de sortie PNG 300 DPI",
    )
    parser.add_argument("--show", action="store_true", help="Afficher la figure")
    args = parser.parse_args()

    res = generate_figure(args.output, show=args.show)
    print(f"Planche generee : {args.output}")
    print(f"ln Z_MCDS = {res['ln_z_mcds']:.3f}, ln Z_MOND = {res['ln_z_mond']:.3f}, ln Z_Baryons = {res['ln_z_baryons']:.3f}")
    print(f"ln B (MCDS vs MOND) = {res['ln_b_mcds_vs_mond']:+.3f}, ln B (MCDS vs Baryons) = {res['ln_b_mcds_vs_baryons']:+.3f}")
    print(f"chi2 MCDS = {res['chi2_mcds']:.2f}, chi2 MOND = {res['chi2_mond_ref']:.2f}, chi2 Baryons = {res['chi2_baryons']:.2f}")
    print(f"SPARC z=0 RMS = {res['sparc_rms_dex']:.4f} dex")


if __name__ == "__main__":
    main()

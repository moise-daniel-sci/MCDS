#!/usr/bin/env python3
"""[PISTE EXPLORATOIRE — Python / Bayésien Écranté]
Applique la loi d'écrantage par induration non linéaire :
  χ(g_bar) = 1 / √(1 + (g_bar / g_screen)²)
  g_eff(g_bar) = g_bar + √(a₀(z) * g_bar) * χ(g_bar)
simultanément aux points de référence SPARC (z = 0) et aux 10 disques compacts
massifs ALMA/SINFONI/JWST (z ∈ [1.53 ; 3.18]).
Compare χ² et Facteurs de Bayes ln B entre MCDS écranté, MCDS non écranté,
MOND constant et Baryons seuls, et génère MCDS_Screened_Bayesian_JWST_300dpi.png.
"""

from __future__ import annotations

import argparse
from pathlib import Path

import matplotlib
import numpy as np
from scipy.special import logsumexp

import edp079_bayesian_evidence_jwst_sparc as bayes_base
import edp079_jwst_highz_discriminant as jwst_model

G_SCREEN_DEFAULT = float(jwst_model.a0_of_z(0.0, bayes_base.H0_BLIND_KM_S_MPC, bayes_base.OMEGA_M_BLIND))


def induration_screening_factor(g_bar: np.ndarray | float, g_screen: float) -> np.ndarray | float:
    """Facteur d'écrantage χ(g_bar) = 1 / √(1 + (g_bar / g_screen)²)."""
    if g_screen <= 0.0 or not np.isfinite(g_screen):
        raise ValueError("g_screen doit être strictement positif et fini.")
    ratio = np.asarray(g_bar, dtype=float) / g_screen
    return 1.0 / np.sqrt(1.0 + ratio ** 2)


def screened_effective_acceleration(
    g_bar: np.ndarray | float,
    a0_z: float,
    g_screen: float = G_SCREEN_DEFAULT,
) -> np.ndarray | float:
    """Accélération effective écrantée g_eff = g_bar + √(a₀(z) * g_bar) * χ(g_bar)."""
    gb = np.asarray(g_bar, dtype=float)
    return gb + np.sqrt(a0_z * gb) * induration_screening_factor(gb, g_screen)


def screened_circular_velocity_kms(
    r_kpc: float,
    m_baryon_msun: float,
    r_eff_kpc: float,
    a0_z: float,
    g_screen: float = G_SCREEN_DEFAULT,
) -> float:
    vbar_kms = float(jwst_model.exponential_disk_vbar_kms(r_kpc, m_baryon_msun, r_eff_kpc))
    r_m = r_kpc * jwst_model.KPC_IN_M
    g_bar = (vbar_kms * 1000.0) ** 2 / r_m
    g_eff = float(screened_effective_acceleration(g_bar, a0_z, g_screen))
    return float(np.sqrt(r_m * g_eff) / 1000.0)


def evaluate_screened_bayesian_comparison(
    g_screen: float = G_SCREEN_DEFAULT,
) -> dict[str, object]:
    """Compare MCDS écranté, MCDS non écranté, MOND constant et Baryons seuls."""
    base = bayes_base.evaluate_blind_bayesian_evidence()
    galaxies = bayes_base.PUBLISHED_HIGHZ_GALAXIES
    n = len(galaxies)

    v_screened = np.empty(n, dtype=float)
    for i, g in enumerate(galaxies):
        a0_z = float(jwst_model.a0_of_z(g.z, bayes_base.H0_BLIND_KM_S_MPC, bayes_base.OMEGA_M_BLIND))
        v_screened[i] = screened_circular_velocity_kms(
            g.r_obs_kpc, g.m_baryon_msun, g.r_eff_kpc, a0_z, g_screen=g_screen
        )

    v_obs = base["v_obs"]
    sigma_v = base["sigma_v"]
    ln_z_screened = bayes_base.gaussian_log_likelihood(v_obs, v_screened, sigma_v)
    chi2_screened = float(np.sum(((v_obs - v_screened) / sigma_v) ** 2))

    # Évaluation conjointe sur SPARC z = 0
    a0_z0 = float(jwst_model.a0_of_z(0.0, bayes_base.H0_BLIND_KM_S_MPC, bayes_base.OMEGA_M_BLIND))
    sparc_screened_rms_dex = float(
        np.sqrt(
            np.mean(
                [
                    (np.log10(float(screened_effective_acceleration(gb, a0_z0, g_screen)) / go)) ** 2
                    for gb, go, _ in bayes_base.SPARC_REFERENCE_POINTS
                ]
            )
        )
    )

    return {
        **base,
        "g_screen": g_screen,
        "v_screened": v_screened,
        "chi2_screened": chi2_screened,
        "ln_z_screened": ln_z_screened,
        "ln_b_screened_vs_unscreened": ln_z_screened - base["ln_z_mcds"],
        "ln_b_screened_vs_mond": ln_z_screened - base["ln_z_mond"],
        "ln_b_screened_vs_baryons": ln_z_screened - base["ln_z_baryons"],
        "sparc_screened_rms_dex": sparc_screened_rms_dex,
    }


def active_vacuum_hubble_e(
    z: np.ndarray | float,
    omega_m: float = 0.315,
    omega_lambda: float = 0.0,
    alpha4: float = 0.685,
    omega_max: float = 1.0e6,
) -> np.ndarray | float:
    """Taux de Hubble normalise E_active(z) issu de CosmologicalScreeningVariationalP10 :
    E_tot(z) = Omega_m (1+z)^3 + Omega_Lambda + alpha4 (1+z)^4,
    E_active(z) = sqrt(E_tot(z) * (1 - E_tot(z) / Omega_max)).
    Par defaut (Omega_Lambda = 0, alpha4 = 1 - Omega_m), le vide actif remplace Lambda."""
    z_arr = np.asarray(z, dtype=float)
    e_tot = omega_m * (1.0 + z_arr) ** 3 + omega_lambda + alpha4 * (1.0 + z_arr) ** 4
    reg = np.maximum(1.0 - e_tot / omega_max, 1e-12)
    return np.sqrt(np.maximum(e_tot * reg, 1e-12))


def angular_diameter_distance_mpc(
    z: float,
    h0_km_s_mpc: float,
    e_func,
    n_grid: int = 400,
) -> float:
    """Distance angulaire D_A(z) [Mpc] en geometrie plate."""
    if z <= 0.0:
        return 0.0
    z_grid = np.linspace(0.0, z, n_grid)
    e_vals = e_func(z_grid)
    comoving_int = float(np.trapezoid(1.0 / e_vals, z_grid))
    d_h_mpc = (jwst_model.C_LIGHT_M_S / 1000.0) / h0_km_s_mpc
    return d_h_mpc * comoving_int / (1.0 + z)


def evaluate_active_vacuum_recalibrated_comparison(
    g_screen: float = G_SCREEN_DEFAULT,
    omega_m: float = 0.315,
    omega_lambda: float = 0.0,
    alpha4: float = 0.685,
    omega_max: float = 1.0e6,
    h0_active: float = bayes_base.H0_BLIND_KM_S_MPC,
) -> dict[str, object]:
    """Teste l'hypothese du biais 'vide passif' : recalibre r_eff, r_obs et M_baryon
    des galaxies JWST/ALMA depuis la distance angulaire D_A_std (LambdaCDM) vers
    D_A_active (fond du vide actif E_active(z)), puis evalue a0_active(z) = c H_active(z)/(2 pi)."""
    base = evaluate_screened_bayesian_comparison(g_screen=g_screen)
    galaxies = bayes_base.PUBLISHED_HIGHZ_GALAXIES
    n = len(galaxies)

    def e_std(zg: np.ndarray) -> np.ndarray:
        return jwst_model.hubble_e(zg, omega_m=bayes_base.OMEGA_M_BLIND)

    def e_act(zg: np.ndarray) -> np.ndarray:
        return active_vacuum_hubble_e(
            zg, omega_m=omega_m, omega_lambda=omega_lambda, alpha4=alpha4, omega_max=omega_max
        )

    v_recal = np.empty(n, dtype=float)
    v_baryons_recal = np.empty(n, dtype=float)
    da_ratios = np.empty(n, dtype=float)
    h0_si = h0_active * 1000.0 / jwst_model.MPC_IN_M

    for i, g in enumerate(galaxies):
        da_std = angular_diameter_distance_mpc(g.z, bayes_base.H0_BLIND_KM_S_MPC, e_std)
        da_act = angular_diameter_distance_mpc(g.z, h0_active, e_act)
        s = da_act / da_std
        da_ratios[i] = s
        r_obs_recal = g.r_obs_kpc * s
        r_eff_recal = g.r_eff_kpc * s
        m_b_recal = g.m_baryon_msun * (s ** 2)

        a0_act_z = float((jwst_model.C_LIGHT_M_S * h0_si * e_act(np.array([g.z]))[0]) / (2.0 * np.pi))
        v_recal[i] = screened_circular_velocity_kms(
            r_obs_recal, m_b_recal, r_eff_recal, a0_act_z, g_screen=g_screen
        )
        v_baryons_recal[i] = float(
            jwst_model.exponential_disk_vbar_kms(r_obs_recal, m_b_recal, r_eff_recal)
        )

    v_obs = base["v_obs"]
    sigma_v = base["sigma_v"]
    ln_z_recal = bayes_base.gaussian_log_likelihood(v_obs, v_recal, sigma_v)
    chi2_recal = float(np.sum(((v_obs - v_recal) / sigma_v) ** 2))
    ln_z_bar_recal = bayes_base.gaussian_log_likelihood(v_obs, v_baryons_recal, sigma_v)
    chi2_bar_recal = float(np.sum(((v_obs - v_baryons_recal) / sigma_v) ** 2))

    return {
        "mean_da_ratio": float(np.mean(da_ratios)),
        "chi2_active_recal": chi2_recal,
        "ln_z_active_recal": ln_z_recal,
        "chi2_baryons_recal": chi2_bar_recal,
        "ln_z_baryons_recal": ln_z_bar_recal,
        "ln_b_active_recal_vs_std_screened": ln_z_recal - base["ln_z_screened"],
        "ln_b_active_recal_vs_mond": ln_z_recal - base["ln_z_mond"],
        "ln_b_active_recal_vs_baryons_recal": ln_z_recal - ln_z_bar_recal,
    }


def generate_figure(
    output_path: Path,
    g_screen: float = G_SCREEN_DEFAULT,
    show: bool = False,
) -> dict[str, object]:
    """Génère la planche 300 DPI MCDS_Screened_Bayesian_JWST_300dpi.png."""
    if not show:
        matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    res = evaluate_screened_bayesian_comparison(g_screen=g_screen)
    z = res["z"]
    order = np.argsort(z)

    fig, axes = plt.subplots(1, 3, figsize=(15.4, 4.7), dpi=300)

    # Panneau A : Comparaison aux vitesses JWST/ALMA
    ax = axes[0]
    ax.errorbar(z[order], res["v_obs"][order], yerr=res["sigma_v"][order], fmt="o",
                color="black", capsize=3, label="JWST/ALMA publiés")
    ax.plot(z[order], res["v_screened"][order], "D-", color="#2ca02c", lw=2.1,
            label=rf"MCDS écranté ($\chi^2={res['chi2_screened']:.1f}$)")
    ax.plot(z[order], res["v_mcds"][order], "s--", color="#d62728", lw=1.4, alpha=0.75,
            label=rf"MCDS non écranté ($\chi^2={res['chi2_mcds']:.1f}$)")
    ax.plot(z[order], res["v_mond_ref"][order], "^:", color="#1f77b4", lw=1.5,
            label=rf"MOND const ($\chi^2={res['chi2_mond_ref']:.1f}$)")
    ax.set_title("A. Réconciliation JWST/ALMA par écrantage")
    ax.set_xlabel("Redshift $z$")
    ax.set_ylabel(r"Vitesse circulaire $v_{\mathrm{rot}}\;[\mathrm{km/s}]$")
    ax.grid(True, alpha=0.3)
    ax.legend(fontsize=7.5, loc="lower right")

    # Panneau B : Courbe d'écrantage χ(g_bar) et RAR z=0 SPARC
    ax = axes[1]
    gb_grid = np.geomspace(1e-13, 1e-8, 250)
    a0_z0 = float(jwst_model.a0_of_z(0.0, bayes_base.H0_BLIND_KM_S_MPC, bayes_base.OMEGA_M_BLIND))
    g_scr = screened_effective_acceleration(gb_grid, a0_z0, g_screen)
    g_unscr = gb_grid + np.sqrt(a0_z0 * gb_grid)
    ax.loglog(gb_grid, g_scr, color="#2ca02c", lw=2.2, label="MCDS écranté ($z=0$)")
    ax.loglog(gb_grid, g_unscr, color="#d62728", ls="--", lw=1.5, label="Non écranté ($z=0$)")
    ax.loglog(gb_grid, gb_grid, color="gray", ls=":", lw=1.2, label="Newton")
    sparc_gb = [p[0] for p in bayes_base.SPARC_REFERENCE_POINTS]
    sparc_go = [p[1] for p in bayes_base.SPARC_REFERENCE_POINTS]
    ax.scatter(sparc_gb, sparc_go, color="black", s=45, zorder=5, label="Références SPARC")
    ax.axvline(g_screen, color="#9467bd", ls="-.", lw=1.2, label=r"$g_{\mathrm{screen}}$")
    ax.set_title(f"B. Accord SPARC $z=0$ (RMS={res['sparc_screened_rms_dex']:.3f} dex)")
    ax.set_xlabel(r"$g_{\mathrm{bar}}\;[\mathrm{m/s^2}]$")
    ax.set_ylabel(r"$g_{\mathrm{eff}}\;[\mathrm{m/s^2}]$")
    ax.grid(True, which="both", alpha=0.25)
    ax.legend(fontsize=7.5, loc="upper left")

    # Panneau C : Évidences bayésiennes ln Z
    ax = axes[2]
    labels = ["MCDS\nécranté", "Baryons\nseuls", "MOND\nconst", "MCDS\nnon écranté"]
    ln_zs = [res["ln_z_screened"], res["ln_z_baryons"], res["ln_z_mond"], res["ln_z_mcds"]]
    colors = ["#2ca02c", "#7f7f7f", "#1f77b4", "#d62728"]
    bars = ax.bar(labels, ln_zs, color=colors, alpha=0.88)
    for bar, val in zip(bars, ln_zs):
        ax.text(bar.get_x() + bar.get_width() / 2.0, val - 2.5, f"{val:.1f}",
                ha="center", va="top", color="white", fontweight="bold", fontsize=8)
    ax.set_title("C. Évidences bayésiennes $\\ln\\mathcal{Z}$")
    ax.set_ylabel(r"Log-évidence $\ln\mathcal{Z}$")
    ax.grid(True, axis="y", alpha=0.3)
    ax.text(
        0.04,
        0.08,
        f"$\\ln B_{{\\mathrm{{scr/unscr}}}} = {res['ln_b_screened_vs_unscreened']:+.1f}$\n"
        f"$\\ln B_{{\\mathrm{{scr/MOND}}}} = {res['ln_b_screened_vs_mond']:+.1f}$",
        transform=ax.transAxes,
        fontsize=8,
        bbox=dict(boxstyle="round", facecolor="white", alpha=0.9),
    )

    fig.suptitle(
        f"EDP 079 — Écrantage par induration (g_screen={g_screen:.2e} m/s²) : "
        f"χ² JWST {res['chi2_mcds']:.1f} → {res['chi2_screened']:.1f}, ln B vs MOND = {res['ln_b_screened_vs_mond']:+.2f}",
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
    parser = argparse.ArgumentParser(description="Analyse bayésienne écrantée JWST/ALMA & SPARC.")
    parser.add_argument(
        "--output",
        type=Path,
        default=Path(__file__).resolve().parent / "MCDS_Screened_Bayesian_JWST_300dpi.png",
        help="Chemin de sortie PNG 300 DPI",
    )
    parser.add_argument("--show", action="store_true", help="Afficher la figure")
    args = parser.parse_args()

    res = generate_figure(args.output, show=args.show)
    print(f"Planche generee : {args.output}")
    print(f"chi2 MCDS ecrante = {res['chi2_screened']:.2f} vs non ecrante = {res['chi2_mcds']:.2f} vs MOND = {res['chi2_mond_ref']:.2f}")
    print(f"ln Z_screened = {res['ln_z_screened']:.3f}, ln B (scr vs unscr) = {res['ln_b_screened_vs_unscreened']:+.3f}, ln B (scr vs MOND) = {res['ln_b_screened_vs_mond']:+.3f}")
    print(f"SPARC z=0 RMS ecrante = {res['sparc_screened_rms_dex']:.4f} dex")


if __name__ == "__main__":
    main()

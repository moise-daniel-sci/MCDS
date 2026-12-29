#!/usr/bin/env python3
"""[PISTE EXPLORATOIRE — Python / Benchmark JWST]
Prédiction à haut redshift (z ∈ [0, 4]) de a₀(z) = c H(z)/(2π), décalage de la
relation de Tully-Fisher baryonique (BTFR), simulation d'un échantillon de 40 galaxies
disques JWST à z ∈ [1.5, 3.5] et calcul du pouvoir discriminant (en σ) face à MOND
constant et aux baryons seuls.
"""

from __future__ import annotations

import argparse
from pathlib import Path

import matplotlib
import numpy as np
from scipy.special import i0, i1, k0, k1

C_LIGHT_M_S = 299_792_458.0
MPC_IN_M = 3.0856775814913673e22
KPC_IN_M = 3.0856775814913673e19
G_SI = 6.67430e-11
M_SUN_KG = 1.98847e30
H0_DEFAULT_KM_S_MPC = 73.0
OMEGA_M_DEFAULT = 0.315


def hubble_e(z: np.ndarray | float, omega_m: float = OMEGA_M_DEFAULT) -> np.ndarray | float:
    """Paramètre de Hubble normalisé E(z) = H(z) / H₀."""
    z_arr = np.asarray(z, dtype=float)
    return np.sqrt(omega_m * (1.0 + z_arr) ** 3 + (1.0 - omega_m))


def a0_of_z(
    z: np.ndarray | float,
    h0_km_s_mpc: float = H0_DEFAULT_KM_S_MPC,
    omega_m: float = OMEGA_M_DEFAULT,
) -> np.ndarray | float:
    """Accélération critique dépendante du redshift : a₀(z) = c H₀ E(z) / (2π) [m/s²]."""
    h0_si = h0_km_s_mpc * 1000.0 / MPC_IN_M
    return (C_LIGHT_M_S * h0_si * hubble_e(z, omega_m=omega_m)) / (2.0 * np.pi)


def exponential_disk_vbar_kms(
    r_kpc: np.ndarray | float,
    m_baryon_msun: float,
    r_eff_kpc: float,
) -> np.ndarray:
    """Vitesse circulaire newtonienne d'un disque exponentiel mince (Freeman 1970)."""
    r_kpc = np.asarray(r_kpc, dtype=float)
    if np.any(r_kpc <= 0.0):
        raise ValueError("r_kpc doit être strictement positif.")
    r_d_kpc = r_eff_kpc / 1.678
    y = np.clip(r_kpc / r_d_kpc, 1e-6, 80.0)
    bessel_term = i0(0.5 * y) * k0(0.5 * y) - i1(0.5 * y) * k1(0.5 * y)
    r_d_m = r_d_kpc * KPC_IN_M
    v2_m2_s2 = (G_SI * m_baryon_msun * M_SUN_KG / (2.0 * r_d_m)) * (y ** 2) * bessel_term
    return np.sqrt(np.maximum(v2_m2_s2, 0.0)) / 1000.0


def rar_circular_velocity_kms(
    r_kpc: np.ndarray | float,
    m_baryon_msun: float,
    r_eff_kpc: float,
    a0_m_s2: float,
) -> np.ndarray:
    """Vitesse circulaire RAR à partir d'un disque baryonique et d'une échelle a₀."""
    vbar_kms = exponential_disk_vbar_kms(r_kpc, m_baryon_msun, r_eff_kpc)
    r_m = np.asarray(r_kpc, dtype=float) * KPC_IN_M
    g_bar = (vbar_kms * 1000.0) ** 2 / r_m
    ratio = np.sqrt(g_bar / a0_m_s2)
    g_obs = g_bar / (-np.expm1(-ratio))
    return np.sqrt(r_m * g_obs) / 1000.0


def btfr_asymptotic_velocity_kms(m_baryon_msun: np.ndarray | float, a0_m_s2: float) -> np.ndarray:
    """Vitesse asymptotique BTFR v = (G M_b a₀)^(1/4) en km/s."""
    m_kg = np.asarray(m_baryon_msun, dtype=float) * M_SUN_KG
    return ((G_SI * m_kg * a0_m_s2) ** 0.25) / 1000.0


def simulate_jwst_sample(
    n_galaxies: int = 40,
    seed: int = 2026,
    h0_km_s_mpc: float = H0_DEFAULT_KM_S_MPC,
    omega_m: float = OMEGA_M_DEFAULT,
    vel_frac_err: float = 0.08,
    vel_floor_kms: float = 10.0,
) -> dict[str, object]:
    """Simule 40 galaxies disques JWST à z ∈ [1.5, 3.5] et calcule le pouvoir discriminant."""
    rng = np.random.default_rng(seed)
    z_gal = rng.uniform(1.5, 3.5, size=n_galaxies)
    log_mstar = rng.uniform(9.5, 10.8, size=n_galaxies)
    m_baryon = 10.0 ** log_mstar
    r_eff_kpc = rng.uniform(1.5, 4.0, size=n_galaxies)
    r_obs_kpc = 2.0 * r_eff_kpc

    a0_0 = float(a0_of_z(0.0, h0_km_s_mpc=h0_km_s_mpc, omega_m=omega_m))
    v_mcds = np.empty(n_galaxies, dtype=float)
    v_mond = np.empty(n_galaxies, dtype=float)
    v_bar = np.empty(n_galaxies, dtype=float)

    for i in range(n_galaxies):
        a0_i = float(a0_of_z(z_gal[i], h0_km_s_mpc=h0_km_s_mpc, omega_m=omega_m))
        v_mcds[i] = float(rar_circular_velocity_kms(r_obs_kpc[i], m_baryon[i], r_eff_kpc[i], a0_i))
        v_mond[i] = float(rar_circular_velocity_kms(r_obs_kpc[i], m_baryon[i], r_eff_kpc[i], a0_0))
        v_bar[i] = float(exponential_disk_vbar_kms(r_obs_kpc[i], m_baryon[i], r_eff_kpc[i]))

    sigma_v = np.hypot(vel_frac_err * v_mcds, vel_floor_kms)
    chi2_vs_mond = float(np.sum(((v_mcds - v_mond) / sigma_v) ** 2))
    discriminant_sigma = float(np.sqrt(chi2_vs_mond))
    rel_v_boost_pct = 100.0 * (v_mcds - v_mond) / v_mond

    return {
        "z": z_gal,
        "m_baryon_msun": m_baryon,
        "r_eff_kpc": r_eff_kpc,
        "r_obs_kpc": r_obs_kpc,
        "v_mcds_kms": v_mcds,
        "v_mond_kms": v_mond,
        "v_bar_kms": v_bar,
        "sigma_v_kms": sigma_v,
        "rel_v_boost_pct": rel_v_boost_pct,
        "chi2_vs_mond": chi2_vs_mond,
        "discriminant_sigma": discriminant_sigma,
    }


def generate_figure(
    output_path: Path,
    h0_km_s_mpc: float = H0_DEFAULT_KM_S_MPC,
    omega_m: float = OMEGA_M_DEFAULT,
    show: bool = False,
) -> dict[str, object]:
    """Génère la planche 300 DPI du benchmark JWST discriminant."""
    if not show:
        matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    z_grid = np.linspace(0.0, 4.0, 200)
    a0_grid = a0_of_z(z_grid, h0_km_s_mpc=h0_km_s_mpc, omega_m=omega_m)
    a0_0 = float(a0_of_z(0.0, h0_km_s_mpc=h0_km_s_mpc, omega_m=omega_m))
    a0_25 = float(a0_of_z(2.5, h0_km_s_mpc=h0_km_s_mpc, omega_m=omega_m))

    jwst = simulate_jwst_sample(h0_km_s_mpc=h0_km_s_mpc, omega_m=omega_m)

    fig, axes = plt.subplots(1, 3, figsize=(15.4, 4.7), dpi=300)

    # Panneau A : Evolution de a₀(z)
    ax = axes[0]
    ax.plot(z_grid, a0_grid * 1e10, color="#d62728", lw=2.3, label=r"MCDS : $a_0(z) = c H(z)/(2\pi)$")
    ax.axhline(a0_0 * 1e10, color="#1f77b4", ls="--", lw=1.8, label=r"MOND constant : $a_0(0)$")
    ax.axvspan(1.5, 3.5, color="#ffbb78", alpha=0.25, label=r"Fenêtre JWST ($z\in[1.5, 3.5]$)")
    ax.set_title("A. Évolution cosmologique de $a_0(z)$")
    ax.set_xlabel("Redshift $z$")
    ax.set_ylabel(r"$a_0(z)\;[10^{-10}\,\mathrm{m/s^2}]$")
    ax.grid(True, alpha=0.3)
    ax.legend(fontsize=8, loc="upper left")

    # Panneau B : Décalage BTFR à z=2.5 vs z=0
    ax = axes[1]
    m_grid = np.geomspace(1e9, 1e11, 150)
    v_btfr_0 = btfr_asymptotic_velocity_kms(m_grid, a0_0)
    v_btfr_25 = btfr_asymptotic_velocity_kms(m_grid, a0_25)
    ax.loglog(m_grid, v_btfr_25, color="#d62728", lw=2.2, label=r"MCDS BTFR ($z=2.5$)")
    ax.loglog(m_grid, v_btfr_0, color="#1f77b4", ls="--", lw=1.8, label=r"MOND constant ($z=0$)")
    ax.scatter(
        jwst["m_baryon_msun"],
        jwst["v_mcds_kms"],
        c=jwst["z"],
        cmap="plasma",
        s=24,
        alpha=0.85,
        edgecolors="k",
        linewidths=0.4,
        label="40 galaxies JWST synthétiques",
    )
    ax.set_title("B. Décalage BTFR ($z=2.5$ vs $z=0$)")
    ax.set_xlabel(r"Masse baryonique $M_b\;[M_\odot]$")
    ax.set_ylabel(r"Vitesse circulaire $[\mathrm{km/s}]$")
    ax.grid(True, which="both", alpha=0.25)
    ax.legend(fontsize=7.5, loc="upper left")

    # Panneau C : Profils de vitesse circulaire à z=2.5
    ax = axes[2]
    r_prof = np.linspace(0.4, 15.0, 200)
    m_ref = 10 ** 10.2
    r_eff_ref = 2.5
    v_prof_mcds = rar_circular_velocity_kms(r_prof, m_ref, r_eff_ref, a0_25)
    v_prof_mond = rar_circular_velocity_kms(r_prof, m_ref, r_eff_ref, a0_0)
    v_prof_bar = exponential_disk_vbar_kms(r_prof, m_ref, r_eff_ref)
    ax.plot(r_prof, v_prof_mcds, color="#d62728", lw=2.3, label="MCDS ($z=2.5$)")
    ax.plot(r_prof, v_prof_mond, color="#1f77b4", ls="--", lw=1.9, label="MOND constant")
    ax.plot(r_prof, v_prof_bar, color="#7f7f7f", ls=":", lw=1.8, label="Baryons seuls")
    ax.set_title(r"C. Profil $v_{\mathrm{rot}}(r)$ à $z=2.5$ ($M_b=10^{10.2}M_\odot$)")
    ax.set_xlabel("Rayon $r$ [kpc]")
    ax.set_ylabel(r"$v_{\mathrm{rot}}\;[\mathrm{km/s}]$")
    ax.grid(True, alpha=0.3)
    ax.legend(fontsize=8, loc="lower right")
    ax.text(
        0.04,
        0.86,
        f"Pouvoir discriminant (40 gal.): {jwst['discriminant_sigma']:.1f}σ",
        transform=ax.transAxes,
        fontsize=8,
        bbox=dict(boxstyle="round", facecolor="white", alpha=0.85),
    )

    fig.suptitle(
        f"EDP 079 / MCDS — Benchmark JWST à haut redshift (H₀={h0_km_s_mpc} km/s/Mpc, "
        f"a₀(2.5)/a₀(0)={a0_25/a0_0:.2f}, SNR={jwst['discriminant_sigma']:.1f}σ)",
        fontsize=10.5,
        fontweight="bold",
    )
    fig.tight_layout()
    output_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(output_path, dpi=300)
    if show:
        plt.show()
    plt.close(fig)
    return {
        "a0_0": a0_0,
        "a0_25": a0_25,
        "btfr_ratio_25": a0_25 / a0_0,
        "jwst": jwst,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Benchmark JWST discriminant MCDS vs MOND et baryons.")
    parser.add_argument("--h0", type=float, default=H0_DEFAULT_KM_S_MPC, help="Constante de Hubble H₀ [km/s/Mpc]")
    parser.add_argument("--omega-m", type=float, default=OMEGA_M_DEFAULT, help="Densité de matière Ω_m")
    parser.add_argument(
        "--output",
        type=Path,
        default=Path(__file__).resolve().parent / "MCDS_JWST_HighZ_Discriminant_300dpi.png",
        help="Chemin de sortie PNG 300 DPI",
    )
    parser.add_argument("--show", action="store_true", help="Afficher la fenêtre Matplotlib")
    args = parser.parse_args()

    res = generate_figure(args.output, h0_km_s_mpc=args.h0, omega_m=args.omega_m, show=args.show)
    jwst = res["jwst"]
    print(f"Planche generee : {args.output}")
    print(f"a0(0) = {res['a0_0']:.4e} m/s^2, a0(2.5) = {res['a0_25']:.4e} m/s^2 (ratio = {res['btfr_ratio_25']:.3f})")
    print(f"Boost vitesse moyen JWST (z in [1.5, 3.5]) : +{np.mean(jwst['rel_v_boost_pct']):.2f}%")
    print(f"Pouvoir discriminant (40 galaxies) : {jwst['discriminant_sigma']:.2f} sigma")


if __name__ == "__main__":
    main()

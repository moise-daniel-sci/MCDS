#!/usr/bin/env python3
"""[PISTE EXPLORATOIRE — Python / Pont Kerr-MCDS -> Galactique]
Trace la courbe continue des 3 régimes de gravité sur 12 ordres de grandeur
en rayon (r / r_c de 10⁻² à 10¹⁰) :
  1. Cœur régulier Kerr-MCDS (m(0) = 0, m(r) = M (1 - exp(-(r/r_c)³))) ;
  2. Plateau newtonien écranté (r_c << r << r_MOND, g_eff ≈ G M / r²) ;
  3. Régime infrarouge galactique (g_bar << a₀(z)).
Génère MCDS_Kerr_To_Galactic_Bridge_300dpi.png.
"""

from __future__ import annotations

import argparse
from pathlib import Path

import matplotlib
import numpy as np

import edp079_jwst_highz_discriminant as jwst_model
import edp079_screened_bayesian_jwst_sparc as screened_model


def kerr_regularized_mass(
    m_total: float,
    r: np.ndarray | float,
    r_c: float,
) -> np.ndarray | float:
    """Profil de masse régularisé Kerr-MCDS : m(r) = M * (1 - exp(-(r/r_c)³))."""
    if m_total <= 0.0 or r_c <= 0.0:
        raise ValueError("m_total et r_c doivent être > 0.")
    x3 = (np.asarray(r, dtype=float) / r_c) ** 3
    return m_total * (-np.expm1(-x3))


def unified_multiscale_acceleration(
    r: np.ndarray | float,
    g_const: float,
    m_total: float,
    r_c: float,
    a0_z: float,
    g_screen: float,
) -> np.ndarray | float:
    """Accélération unifiée multi-échelles du cœur Kerr-MCDS au régime galactique."""
    r_arr = np.asarray(r, dtype=float)
    m_reg = kerr_regularized_mass(m_total, r_arr, r_c)
    g_reg_newton = g_const * m_reg / np.where(r_arr == 0.0, 1.0, r_arr ** 2)
    g_reg_newton = np.where(r_arr == 0.0, 0.0, g_reg_newton)
    return np.where(
        r_arr == 0.0,
        0.0,
        screened_model.screened_effective_acceleration(g_reg_newton, a0_z, g_screen),
    )


def compute_three_regime_profile(
    m_solar: float = 5e10,
    r_c_m: float = 1e14,
) -> dict[str, np.ndarray | float]:
    """Calcule le profil continu sur 12 décades r/r_c ∈ [10⁻², 10¹⁰]."""
    g_const = jwst_model.G_SI
    m_kg = m_solar * jwst_model.M_SUN_KG
    a0_0 = float(jwst_model.a0_of_z(0.0, 73.0, 0.315))
    g_screen = 0.30 * a0_0

    ratio = np.geomspace(1e-2, 1e10, 600)
    r_m = ratio * r_c_m
    m_reg = kerr_regularized_mass(m_kg, r_m, r_c_m)
    g_newton = g_const * m_kg / (r_m ** 2)
    g_reg = g_const * m_reg / (r_m ** 2)
    g_unified = unified_multiscale_acceleration(r_m, g_const, m_kg, r_c_m, a0_0, g_screen)
    g_ir = np.sqrt(a0_0 * g_newton)

    return {
        "r_over_rc": ratio,
        "r_m": r_m,
        "m_reg_over_M": m_reg / m_kg,
        "g_newton": g_newton,
        "g_reg": g_reg,
        "g_unified": g_unified,
        "g_ir": g_ir,
        "a0_0": a0_0,
        "g_screen": g_screen,
    }


def generate_figure(
    output_path: Path,
    show: bool = False,
) -> dict[str, np.ndarray | float]:
    """Génère la planche 300 DPI MCDS_Kerr_To_Galactic_Bridge_300dpi.png."""
    if not show:
        matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    res = compute_three_regime_profile()
    x = res["r_over_rc"]

    fig, axes = plt.subplots(1, 2, figsize=(13.8, 4.9), dpi=300)

    # Panneau A : Profil de masse régularisé Kerr-MCDS m(r)/M
    ax = axes[0]
    ax.semilogx(x, res["m_reg_over_M"], color="#9467bd", lw=2.3,
                label=r"$m(r)/M = 1 - \exp(-(r/r_c)^3)$")
    ax.axvline(1.0, color="gray", ls="--", lw=1.2, label=r"Cœur $r = r_c$")
    ax.set_title("A. Régularisation du cœur Kerr-MCDS ($m(0)=0$)")
    ax.set_xlabel(r"Rayon normalisé $r / r_c$")
    ax.set_ylabel(r"Masse effective $m(r) / M$")
    ax.set_ylim(-0.04, 1.08)
    ax.grid(True, which="both", alpha=0.25)
    ax.legend(fontsize=8.5, loc="lower right")

    # Panneau B : Unification des 3 régimes sur 12 décades
    ax = axes[1]
    ax.loglog(x, res["g_unified"], color="#d62728", lw=2.4,
              label=r"Accélération unifiée $g_{\mathrm{unified}}(r)$")
    ax.loglog(x, res["g_newton"], color="#1f77b4", ls="--", lw=1.5,
              label=r"Newton singulier $GM/r^2$")
    ax.loglog(x, res["g_ir"], color="#2ca02c", ls=":", lw=1.8,
              label=r"Asymptote galactique $\sqrt{a_0 g_{\mathrm{bar}}}$")
    ax.axvspan(1e-2, 1.0, color="#9467bd", alpha=0.10, label="1. Cœur régulier")
    ax.axvspan(1.0, 1e6, color="#1f77b4", alpha=0.07, label="2. Plateau écranté")
    ax.axvspan(1e6, 1e10, color="#2ca02c", alpha=0.08, label="3. Galactique IR")
    ax.set_title("B. Raccord continu des 3 régimes (12 décades)")
    ax.set_xlabel(r"Rayon normalisé $r / r_c$")
    ax.set_ylabel(r"Accélération $[\mathrm{m/s^2}]$")
    ax.grid(True, which="both", alpha=0.25)
    ax.legend(fontsize=7.2, loc="lower left")

    fig.suptitle(
        "EDP 079 ↔ Kerr-MCDS (DOI 10.5281/zenodo.23885787) — Unification sans singularité sur 12 décades",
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
    parser = argparse.ArgumentParser(description="Pont champ fort Kerr-MCDS -> galactique.")
    parser.add_argument(
        "--output",
        type=Path,
        default=Path(__file__).resolve().parent / "MCDS_Kerr_To_Galactic_Bridge_300dpi.png",
        help="Chemin PNG 300 DPI",
    )
    parser.add_argument("--show", action="store_true", help="Afficher la figure")
    args = parser.parse_args()

    res = generate_figure(args.output, show=args.show)
    print(f"Planche generee : {args.output}")
    print(f"m(0.01 r_c)/M = {res['m_reg_over_M'][0]:.3e}, g_unified(r_max)/g_ir(r_max) = {res['g_unified'][-1]/res['g_ir'][-1]:.4f}")


if __name__ == "__main__":
    main()

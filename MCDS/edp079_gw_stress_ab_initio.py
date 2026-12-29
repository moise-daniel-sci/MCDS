#!/usr/bin/env python3
"""[PISTE EXPLORATOIRE — Python / Chantier 1 : Stress Anisotrope Π_ij^TT & Contraintes]
Dérive ab initio l'amplitude Ω_peak h² des ondes gravitationnelles à partir de la
fraction d'énergie du champ convectif-induré α_vac et du tenseur Π_ij^TT,
vérifie les contraintes BBN (ΔN_eff < 0.17), PTA (NANOGrav 15-yr) et LVK O3,
et génère MCDS_GW_AbInitio_Stress_And_Constraints_300dpi.png.
"""

from __future__ import annotations

import argparse
from pathlib import Path

import matplotlib
import numpy as np
from scipy.integrate import trapezoid

import edp079_boltzmann_freeze_and_lisa_gw as gw_model

OMEGA_RAD_H2 = 4.18e-5  # Ω_γ+ν h² aujourd'hui (g_* ≈ 3.36)
OMEGA_GAMMA_H2 = 2.47e-5
DELTA_NEFF_BBN_CAP = 0.17  # Borne supérieure BBN/Planck à 95% CL sur ΔN_eff_GW


def ab_initio_gw_peak_h2(
    alpha_vac: float = 0.22,
    k_over_h: float = 40.0,
    v_w: float = 0.85,
) -> dict[str, float]:
    """Calcule Ω_peak h² ab initio depuis Π_ij^TT et l'efficacité acoustique κ_sw."""
    if alpha_vac <= 0.0 or k_over_h <= 0.0 or not (0.0 < v_w <= 1.0):
        raise ValueError("Paramètres physiques invalides pour ab_initio_gw_peak_h2.")
    # Efficacité hydrodynamique standard (Espinosa et al. 2010)
    kappa_sw = alpha_vac / (0.73 + 0.083 * np.sqrt(alpha_vac) + alpha_vac)
    conv_sq = (alpha_vac / (1.0 + alpha_vac)) ** 2
    # Normalisation géométrique acoustique (H / k_eff) * v_w * 3.0 * (100/g_*)^(1/3)
    g_factor = (100.0 / gw_model.G_STAR_EW) ** (1.0 / 3.0)
    omega_peak_h2 = 3.0 * OMEGA_RAD_H2 * g_factor * (kappa_sw ** 2) * conv_sq * (1.0 / k_over_h) * v_w
    return {
        "alpha_vac": alpha_vac,
        "kappa_sw": float(kappa_sw),
        "conv_sq": float(conv_sq),
        "omega_peak_h2": float(omega_peak_h2),
    }


def check_multiband_constraints(
    alpha_vac: float = 0.22,
    k_over_h: float = 40.0,
    v_w: float = 0.85,
) -> dict[str, object]:
    """Vérifie les contraintes BBN (ΔN_eff), PTA (f ~ 10^-8 Hz), LISA et LVK (f ~ 25 Hz)."""
    peak_info = ab_initio_gw_peak_h2(alpha_vac=alpha_vac, k_over_h=k_over_h, v_w=v_w)
    omega_peak = peak_info["omega_peak_h2"]
    f_peak = gw_model.lisa_peak_frequency_hz(k_over_h=k_over_h)

    f_wide = np.geomspace(1e-10, 1e3, 2000)
    omega_wide = gw_model.gw_spectral_envelope(f_wide, omega_peak, f_peak)

    # 1. BBN ΔN_eff = (8/7)*(11/4)^(4/3) * (∫ Ω_GW(f) h² d ln f) / Ω_γ h²
    omega_gw_total_h2 = float(trapezoid(omega_wide, np.log(f_wide)))
    delta_neff = float((8.0 / 7.0) * ((11.0 / 4.0) ** (4.0 / 3.0)) * (omega_gw_total_h2 / OMEGA_GAMMA_H2))

    # 2. PTA (NANOGrav 15-yr à f = 1e-8 Hz : Ω_PTA_cap ≈ 1e-9)
    omega_at_pta = float(gw_model.gw_spectral_envelope(np.array([1e-8]), omega_peak, f_peak)[0])
    pta_cap = 1.0e-9

    # 3. LVK O3 isotrope (f = 25 Hz : Ω_LVK_cap ≈ 5.8e-9)
    omega_at_lvk = float(gw_model.gw_spectral_envelope(np.array([25.0]), omega_peak, f_peak)[0])
    lvk_cap = 5.8e-9

    # 4. LISA SNR
    lisa = gw_model.compute_lisa_gw_forecast(k_over_h=k_over_h, omega_peak_h2=omega_peak)

    return {
        **peak_info,
        "f_wide": f_wide,
        "omega_wide": omega_wide,
        "f_peak_hz": f_peak,
        "omega_gw_total_h2": omega_gw_total_h2,
        "delta_neff": delta_neff,
        "bbn_ok": bool(delta_neff < DELTA_NEFF_BBN_CAP),
        "omega_at_pta": omega_at_pta,
        "pta_ok": bool(omega_at_pta < pta_cap),
        "omega_at_lvk": omega_at_lvk,
        "lvk_ok": bool(omega_at_lvk < lvk_cap),
        "snr_lisa": lisa["snr_lisa"],
        "lisa_detectable": bool(lisa["snr_lisa"] > 10.0),
    }


def generate_figure(
    output_path: Path,
    show: bool = False,
) -> dict[str, object]:
    """Génère la planche 300 DPI MCDS_GW_AbInitio_Stress_And_Constraints_300dpi.png."""
    if not show:
        matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    res = check_multiband_constraints()
    lisa = gw_model.compute_lisa_gw_forecast(k_over_h=40.0, omega_peak_h2=res["omega_peak_h2"])

    fig, axes = plt.subplots(1, 3, figsize=(15.4, 4.7), dpi=300)

    # Panneau A : Ω_peak h² ab initio en fonction de α_vac
    ax = axes[0]
    alphas = np.geomspace(0.03, 1.0, 120)
    peaks = [ab_initio_gw_peak_h2(alpha_vac=float(a))["omega_peak_h2"] for a in alphas]
    ax.loglog(alphas, peaks, color="#1f77b4", lw=2.2, label=r"$\Omega_{\mathrm{peak}}h^2(\alpha_{\mathrm{vac}})$")
    ax.scatter([res["alpha_vac"]], [res["omega_peak_h2"]], color="#d62728", s=60, zorder=5,
               label=rf"Nominal ($\alpha={res['alpha_vac']}$, $\Omega={res['omega_peak_h2']:.2e}$)")
    ax.set_title("A. Amplitude ab initio $\\Pi_{ij}^{\\mathrm{TT}}$")
    ax.set_xlabel(r"Fraction d'énergie $\alpha_{\mathrm{vac}}$")
    ax.set_ylabel(r"$\Omega_{\mathrm{peak}}\,h^2$")
    ax.grid(True, which="both", alpha=0.25)
    ax.legend(fontsize=8, loc="upper left")

    # Panneau B : Spectre multi-bandes (PTA, LISA, LVK)
    ax = axes[1]
    ax.loglog(res["f_wide"], res["omega_wide"], color="#d62728", lw=2.2, label="Spectre EDP 079 ab initio")
    ax.loglog(lisa["f_hz"], lisa["omega_lisa_h2"], color="black", ls="--", lw=1.8, label="LISA (4 ans)")
    ax.scatter([1e-8], [1e-9], marker="v", s=70, color="#2ca02c", label="Borne PTA ($10^{-9}$)")
    ax.scatter([25.0], [5.8e-9], marker="v", s=70, color="#9467bd", label="Borne LVK O3 ($5.8\\times 10^{-9}$)")
    ax.set_ylim(1e-24, 1e-7)
    ax.set_title("B. Contraintes multi-bandes (PTA / LISA / LVK)")
    ax.set_xlabel("Fréquence $f$ [Hz]")
    ax.set_ylabel(r"$\Omega_{\mathrm{GW}}(f)\,h^2$")
    ax.grid(True, which="both", alpha=0.25)
    ax.legend(fontsize=7.5, loc="lower left")

    # Panneau C : Bilan BBN ΔN_eff et SNR LISA
    ax = axes[2]
    ax.bar(["ΔN_eff (EDP 079)", "Cap BBN (95%)"], [res["delta_neff"], DELTA_NEFF_BBN_CAP],
           color=["#2ca02c", "#7f7f7f"], alpha=0.88)
    ax.set_yscale("log")
    ax.set_title(rf"C. BBN $\Delta N_{{\mathrm{{eff}}}}={res['delta_neff']:.2e}$ & SNR LISA={res['snr_lisa']:.1f}")
    ax.set_ylabel(r"$\Delta N_{\mathrm{eff}}$ (échelle log)")
    ax.grid(True, which="both", axis="y", alpha=0.25)

    fig.suptitle(
        f"EDP 079 — Chantier 1 : Dérivation ab initio Π_ij^TT "
        f"(BBN={res['bbn_ok']}, PTA={res['pta_ok']}, LVK={res['lvk_ok']}, SNR_LISA={res['snr_lisa']:.1f})",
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
    parser = argparse.ArgumentParser(description="Dérivation ab initio Π_ij^TT et contraintes multi-bandes.")
    parser.add_argument(
        "--output",
        type=Path,
        default=Path(__file__).resolve().parent / "MCDS_GW_AbInitio_Stress_And_Constraints_300dpi.png",
        help="Chemin PNG 300 DPI",
    )
    parser.add_argument("--show", action="store_true", help="Afficher la figure")
    args = parser.parse_args()

    res = generate_figure(args.output, show=args.show)
    print(f"Planche generee : {args.output}")
    print(f"Omega_peak h^2 = {res['omega_peak_h2']:.3e}, delta_Neff = {res['delta_neff']:.3e} (BBN OK={res['bbn_ok']})")
    print(f"PTA OK={res['pta_ok']}, LVK OK={res['lvk_ok']}, SNR_LISA = {res['snr_lisa']:.2f}")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""[PISTE EXPLORATOIRE — Python / Boltzmann Ab Initio + Sensibilité LISA]
1. Intègre numériquement (scipy.integrate.solve_ivp) l'équation cinétique de
   Boltzmann dY_B/dx = (S_conv(x) - Γ_wash(x) Y_B(x)) / (x H(x)) à travers
   la transition électrofaible (T_EW = 100 GeV, g_* = 106.75, M_Pl = 1.2209e19 GeV).
   Extrait f_freeze et η_B ab initio et compare à Planck/BBN (6.10 ± 0.04 × 10⁻¹⁰).
2. Calcule le spectre stochastique d'ondes gravitationnelles Ω_GW(f) h² produit
   à T_EW = 100 GeV (k_eff / H(T_EW) ∈ [20, 80]), le compare à la sensibilité
   LISA (4 ans) et aux bornes PTA/LIGO, et calcule SNR_LISA.
Génère MCDS_Boltzmann_Freeze_And_LISA_GW_300dpi.png.
"""

from __future__ import annotations

import argparse
from pathlib import Path

import matplotlib
import numpy as np
from scipy.integrate import solve_ivp, trapezoid

import edp079_ab_initio_solitons_etab as etab_model

T_EW_GEV = 100.0
G_STAR_EW = 106.75
M_PL_GEV = 1.2209e19
ETA_B_OVER_YB = 7.04  # η_B = (n_B / n_γ) = (s / n_γ) Y_B ≈ 7.04 Y_B
ALPHA_W = 1.0 / 29.6


def hubble_ew(x: float | np.ndarray, t_ew: float = T_EW_GEV, g_star: float = G_STAR_EW) -> float | np.ndarray:
    """Taux d'expansion de Hubble en ère radiative H(x) [GeV] avec x = T_EW / T."""
    pref = np.sqrt(8.0 * (np.pi ** 3) * g_star / 90.0)
    return pref * (t_ew ** 2) / (M_PL_GEV * (np.asarray(x, dtype=float) ** 2))


def boltzmann_freeze_factor_exact(tau_wash: float) -> float:
    """Efficacité de gel analytique (1 - exp(-τ_wash)) / τ_wash."""
    if tau_wash <= 0.0:
        raise ValueError("tau_wash doit être > 0.")
    return float(-np.expm1(-tau_wash) / tau_wash)


def solve_boltzmann_baryogenesis(
    x_min: float = 0.2,
    x_max: float = 5.0,
    n_eval: int = 300,
    c_wash: float = 4.535e-14,
) -> dict[str, object]:
    """Résout l'ODE de Boltzmann électrofaible par solve_ivp (Radau)."""
    ew = etab_model.ew_ab_initio_parameters()
    eps_conv = ew["eps_conv"]

    # Asymétrie brute sans lavage : Y_B_raw = (45 / (2π⁴ g_*)) * eps_conv / 7.04
    y_b_raw = (45.0 / (2.0 * (np.pi ** 4) * G_STAR_EW)) * eps_conv / ETA_B_OVER_YB

    def window_profile(x: float) -> float:
        return float(np.exp(-0.5 * ((x - 1.0) / 0.25) ** 2) / (0.25 * np.sqrt(2.0 * np.pi)))

    def gamma_wash(x: float) -> float:
        # Taux de lavage sphaléron actif dans la fenêtre de transition électrofaible
        return float(c_wash * T_EW_GEV * window_profile(x) / x)

    def ode_rhs(x: float, y: np.ndarray) -> np.ndarray:
        hx = float(hubble_ew(x))
        # Source convective : dY_raw / dx = y_b_raw * window_profile(x)
        s_term = y_b_raw * window_profile(x)
        wash_rate = gamma_wash(x) / (x * hx)
        return np.array([s_term - wash_rate * y[0]], dtype=float)

    x_eval = np.linspace(x_min, x_max, n_eval)
    sol = solve_ivp(
        ode_rhs,
        (x_min, x_max),
        y0=[0.0],
        t_eval=x_eval,
        method="Radau",
        rtol=1e-9,
        atol=1e-18,
    )
    if not sol.success:
        raise RuntimeError(f"Échec solve_ivp Boltzmann : {sol.message}")

    y_b = sol.y[0]
    eta_b_traj = ETA_B_OVER_YB * y_b
    y_b_final = float(y_b[-1])
    eta_b_final = float(eta_b_traj[-1])
    f_freeze_ode = y_b_final / y_b_raw

    # Opacité intégrée τ_wash sur la traversée de la fenêtre
    wash_integrand = np.array([gamma_wash(float(xv)) / (float(xv) * float(hubble_ew(xv))) for xv in x_eval])
    tau_wash = float(trapezoid(wash_integrand, x_eval))
    f_freeze_analytic = boltzmann_freeze_factor_exact(tau_wash)

    return {
        "x": x_eval,
        "y_b": y_b,
        "y_b_raw": y_b_raw,
        "eta_b_traj": eta_b_traj,
        "eta_b_final": eta_b_final,
        "f_freeze_ode": f_freeze_ode,
        "f_freeze_analytic": f_freeze_analytic,
        "tau_wash": tau_wash,
        "z_score_planck": (eta_b_final - etab_model.ETA_B_PLANCK) / etab_model.ETA_B_PLANCK_ERR,
    }


def lisa_peak_frequency_hz(
    t_ew_gev: float = T_EW_GEV,
    g_star: float = G_STAR_EW,
    k_over_h: float = 40.0,
) -> float:
    """Fréquence de pic observée aujourd'hui [Hz] pour LISA."""
    return 1.65e-5 * (t_ew_gev / 100.0) * ((g_star / 100.0) ** (1.0 / 6.0)) * k_over_h


def gw_spectral_envelope(
    f_hz: np.ndarray,
    omega_peak: float,
    f_peak: float,
) -> np.ndarray:
    """Enveloppe spectrale causale Ω_GW(f) h² = Ω_peak * (f/f_p)³ / (1 + (f/f_p)⁴) * 2."""
    r = np.asarray(f_hz, dtype=float) / f_peak
    return 2.0 * omega_peak * (r ** 3) / (1.0 + (r ** 4))


def lisa_sensitivity_omega_h2(f_hz: np.ndarray) -> np.ndarray:
    """Courbe de sensibilité nominale LISA Ω_sens(f) h² (Robson et al. 2019 approx.)."""
    f = np.asarray(f_hz, dtype=float)
    f_ref = 3.0e-3
    # Bruit d'accélération + bruit optique OMS converti en Ω_GW h²
    s_acc = 9.0e-12 * (1.0 + (4.0e-4 / f) ** 2) * (f_ref / f) ** 4
    s_oms = 2.2e-11 * (f / f_ref) ** 2
    return s_acc + s_oms


def compute_lisa_gw_forecast(
    k_over_h: float = 40.0,
    omega_peak_h2: float = 1.8e-10,
    obs_years: float = 4.0,
) -> dict[str, object]:
    """Calcule Ω_GW(f) h² et le rapport signal-sur-bruit intégré LISA."""
    f_grid = np.geomspace(1e-5, 1e-1, 400)
    f_peak = lisa_peak_frequency_hz(T_EW_GEV, G_STAR_EW, k_over_h=k_over_h)
    omega_gw = gw_spectral_envelope(f_grid, omega_peak_h2, f_peak)
    omega_lisa = lisa_sensitivity_omega_h2(f_grid)

    t_obs_s = obs_years * 365.25 * 86400.0
    # SNR² = T_obs ∫ (Ω_GW / Ω_LISA)² df (approximation standard de corrélation croisée)
    integrand = (omega_gw / omega_lisa) ** 2
    snr_lisa = float(np.sqrt(t_obs_s * trapezoid(integrand, f_grid)))

    return {
        "f_hz": f_grid,
        "f_peak_hz": f_peak,
        "omega_peak_h2": omega_peak_h2,
        "omega_gw_h2": omega_gw,
        "omega_lisa_h2": omega_lisa,
        "snr_lisa": snr_lisa,
    }


def generate_figure(
    output_path: Path,
    show: bool = False,
) -> dict[str, object]:
    """Génère la planche 300 DPI MCDS_Boltzmann_Freeze_And_LISA_GW_300dpi.png."""
    if not show:
        matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    boltz = solve_boltzmann_baryogenesis()
    lisa = compute_lisa_gw_forecast(k_over_h=40.0)
    lisa_low = compute_lisa_gw_forecast(k_over_h=20.0)
    lisa_high = compute_lisa_gw_forecast(k_over_h=80.0)

    fig, axes = plt.subplots(1, 3, figsize=(15.4, 4.7), dpi=300)

    # Panneau A : Intégration de Boltzmann Y_B(x) et gel f_freeze
    ax = axes[0]
    x = boltz["x"]
    ax.plot(x, boltz["eta_b_traj"] * 1e10, color="#1f77b4", lw=2.3,
            label=rf"$\eta_B(x)$ Boltzmann ($f_{{\mathrm{{freeze}}}}={boltz['f_freeze_ode']:.4f}$)")
    ax.axhline(boltz["y_b_raw"] * ETA_B_OVER_YB * 1e10, color="gray", ls="--", lw=1.4,
               label="Asymétrie brute sans lavage")
    ax.axhspan(
        (etab_model.ETA_B_PLANCK - etab_model.ETA_B_PLANCK_ERR) * 1e10,
        (etab_model.ETA_B_PLANCK + etab_model.ETA_B_PLANCK_ERR) * 1e10,
        color="#2ca02c", alpha=0.25, label="Planck/BBN",
    )
    ax.set_title("A. Gel cinétique de Boltzmann ($T_{\\mathrm{EW}}=100\\;\\mathrm{GeV}$)")
    ax.set_xlabel(r"$x = T_{\mathrm{EW}} / T$")
    ax.set_ylabel(r"$\eta_B(x)\;[10^{-10}]$")
    ax.grid(True, alpha=0.3)
    ax.legend(fontsize=7.5, loc="lower right")

    # Panneau B : Loi analytique f_freeze(τ_wash) vs intégration ODE
    ax = axes[1]
    tau_grid = np.linspace(0.05, 8.0, 150)
    f_curve = np.array([boltzmann_freeze_factor_exact(t) for t in tau_grid])
    ax.plot(tau_grid, f_curve, color="#9467bd", lw=2.2,
            label=r"Loi Lean : $(1 - e^{-\tau}) / \tau$")
    ax.scatter([boltz["tau_wash"]], [boltz["f_freeze_ode"]], color="#d62728", s=60, zorder=5,
               label=rf"ODE ($\tau={boltz['tau_wash']:.2f}$, $f={boltz['f_freeze_ode']:.3f}$)")
    ax.set_title("B. Efficacité de gel $f_{\\mathrm{freeze}}(\\tau_{\\mathrm{wash}})$")
    ax.set_xlabel(r"Opacité intégrée $\tau_{\mathrm{wash}}$")
    ax.set_ylabel(r"Facteur de gel $f_{\mathrm{freeze}}$")
    ax.set_ylim(0.0, 1.05)
    ax.grid(True, alpha=0.3)
    ax.legend(fontsize=8, loc="upper right")

    # Panneau C : Spectre Ω_GW(f) h² vs sensibilité LISA
    ax = axes[2]
    f = lisa["f_hz"]
    ax.loglog(f, lisa["omega_lisa_h2"], color="black", lw=2.0, ls="--", label="Sensibilité LISA (4 ans)")
    ax.loglog(f, lisa["omega_gw_h2"], color="#d62728", lw=2.3,
              label=rf"EDP 079 ($k/H=40$, SNR={lisa['snr_lisa']:.1f})")
    ax.fill_between(f, np.minimum(lisa_low["omega_gw_h2"], lisa_high["omega_gw_h2"]),
                    np.maximum(lisa_low["omega_gw_h2"], lisa_high["omega_gw_h2"]),
                    color="#d62728", alpha=0.18, label=r"Bande $k/H \in [20, 80]$")
    ax.set_title("C. Spectre stochastique $\\Omega_{\\mathrm{GW}}(f)h^2$ (LISA)")
    ax.set_xlabel("Fréquence $f$ [Hz]")
    ax.set_ylabel(r"$\Omega_{\mathrm{GW}}(f)\,h^2$")
    ax.set_ylim(1e-14, 1e-8)
    ax.grid(True, which="both", alpha=0.25)
    ax.legend(fontsize=7.5, loc="lower left")

    fig.suptitle(
        f"EDP 079 — Boltzmann ab initio (η_B={boltz['eta_b_final']:.3e}, {boltz['z_score_planck']:+.2f}σ) "
        f"& Ondes Gravitationnelles LISA (f_peak={lisa['f_peak_hz']*1e3:.2f} mHz, SNR={lisa['snr_lisa']:.1f})",
        fontsize=10.5,
        fontweight="bold",
    )
    fig.tight_layout()
    output_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(output_path, dpi=300)
    if show:
        plt.show()
    plt.close(fig)
    return {"boltzmann": boltz, "lisa": lisa}


def main() -> None:
    parser = argparse.ArgumentParser(description="Boltzmann ab initio et spectre GW LISA (EDP 079).")
    parser.add_argument(
        "--output",
        type=Path,
        default=Path(__file__).resolve().parent / "MCDS_Boltzmann_Freeze_And_LISA_GW_300dpi.png",
        help="Chemin de sortie PNG 300 DPI",
    )
    parser.add_argument("--show", action="store_true", help="Afficher la figure")
    args = parser.parse_args()

    res = generate_figure(args.output, show=args.show)
    b = res["boltzmann"]
    l = res["lisa"]
    print(f"Planche generee : {args.output}")
    print(f"f_freeze (ODE) = {b['f_freeze_ode']:.5f}, f_freeze (analytique) = {b['f_freeze_analytic']:.5f}, tau_wash = {b['tau_wash']:.3f}")
    print(f"eta_B Boltzmann = {b['eta_b_final']:.4e} ({b['z_score_planck']:+.2f} sigma vs Planck)")
    print(f"LISA f_peak = {l['f_peak_hz']*1e3:.3f} mHz, SNR_LISA (4 ans) = {l['snr_lisa']:.2f}")


if __name__ == "__main__":
    main()

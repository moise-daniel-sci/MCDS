#!/usr/bin/env python3
"""[PISTE EXPLORATOIRE — Python]
Dérivation analytique sans paramètre libre de a₀ = c H₀ / (2π) et comparaison RAR/SPARC,
résolution numérique du spectre réel couplé complet (Galerkin + transport convectif κ +
induration renormalisée c_tilde) vs proxy biharmonique libre ω_k ∝ y_k²,
et brisure de symétrie convective Δω(k) = 2 κ k.
"""

from __future__ import annotations

import argparse
from pathlib import Path

import matplotlib
import numpy as np
from scipy.linalg import eig
from scipy.optimize import brentq
from scipy.special import roots_legendre

C_LIGHT_M_S = 299_792_458.0
MPC_IN_M = 3.0856775814913673e22
A0_SPARC_M_S2 = 1.2e-10


def h0_to_si(h0_km_s_mpc: float | np.ndarray) -> float | np.ndarray:
    """Convertit H₀ de km/s/Mpc en s⁻¹."""
    return np.asarray(h0_km_s_mpc, dtype=float) * 1000.0 / MPC_IN_M


def derived_a0(h0_km_s_mpc: float | np.ndarray) -> float | np.ndarray:
    """Accélération critique dérivée analytiquement : a₀ = c H₀ / (2π) [m/s²]."""
    h0_si = h0_to_si(h0_km_s_mpc)
    return (C_LIGHT_M_S * h0_si) / (2.0 * np.pi)


def rar_acceleration(g_bar: np.ndarray, a0: float) -> np.ndarray:
    """Relation d'accélération radiale (RAR) : g_obs = g_bar / (1 - exp(-sqrt(g_bar / a₀)))."""
    g_bar = np.asarray(g_bar, dtype=float)
    if np.any(g_bar <= 0.0) or not np.all(np.isfinite(g_bar)):
        raise ValueError("g_bar doit être strictement positif et fini.")
    if a0 <= 0.0 or not np.isfinite(a0):
        raise ValueError("a0 doit être strictement positif et fini.")
    ratio = np.sqrt(g_bar / a0)
    return g_bar / (-np.expm1(-ratio))


def compare_derived_a0_to_sparc(
    h0_min: float = 67.4,
    h0_max: float = 73.0,
    num_h0: int = 25,
) -> dict[str, object]:
    """Compare a₀(H₀) et la courbe RAR résultante au standard SPARC sans paramètre libre."""
    h0_grid = np.linspace(h0_min, h0_max, num_h0)
    a0_grid = derived_a0(h0_grid)
    g_bar = np.geomspace(1e-13, 1e-8, 300)
    g_sparc = rar_acceleration(g_bar, A0_SPARC_M_S2)
    g_low = rar_acceleration(g_bar, float(a0_grid[0]))
    g_high = rar_acceleration(g_bar, float(a0_grid[-1]))

    rms_dex_low = float(np.sqrt(np.mean(np.log10(g_low / g_sparc) ** 2)))
    rms_dex_high = float(np.sqrt(np.mean(np.log10(g_high / g_sparc) ** 2)))

    return {
        "h0_grid": h0_grid,
        "a0_grid": a0_grid,
        "a0_low": float(a0_grid[0]),
        "a0_high": float(a0_grid[-1]),
        "g_bar": g_bar,
        "g_sparc": g_sparc,
        "g_low": g_low,
        "g_high": g_high,
        "rms_dex_low": rms_dex_low,
        "rms_dex_high": rms_dex_high,
    }


def clamped_biharmonic_roots(n_modes: int) -> np.ndarray:
    """Calcule les n_modes premières racines positives de cos(y) cosh(y) = 1."""
    if n_modes < 1:
        raise ValueError("n_modes doit être >= 1.")
    roots = np.empty(n_modes, dtype=float)
    f = lambda y: np.cos(y) - 1.0 / np.cosh(y)
    for j in range(n_modes):
        center = (j + 1.5) * np.pi
        roots[j] = brentq(f, center - 0.45 * np.pi, center + 0.45 * np.pi, xtol=1e-13)
    return roots


def clamped_galerkin_matrices(
    n_modes: int = 8,
    quad_order: int = 64,
) -> dict[str, np.ndarray]:
    """Assemble les matrices M, K_bend, G (gradient) et T (transport) sur (0, 1)."""
    nodes_ref, weights_ref = roots_legendre(quad_order)
    x = 0.5 * (nodes_ref + 1.0)
    w = 0.5 * weights_ref

    roots = clamped_biharmonic_roots(n_modes)
    phi = np.empty((n_modes, x.size), dtype=float)
    dphi = np.empty((n_modes, x.size), dtype=float)

    for j, b in enumerate(roots):
        sigma = (np.cosh(b) - np.cos(b)) / (np.sinh(b) - np.sin(b))
        z = b * x
        val = np.cosh(z) - np.cos(z) - sigma * (np.sinh(z) - np.sin(z))
        dval = b * (np.sinh(z) + np.sin(z) - sigma * (np.cosh(z) - np.cos(z)))
        norm = np.sqrt(np.sum(w * val * val))
        phi[j] = val / norm
        dphi[j] = dval / norm

    mass = np.einsum("k,ik,jk->ij", w, phi, phi)
    gradient = np.einsum("k,ik,jk->ij", w, dphi, dphi)
    transport = np.einsum("k,ik,jk->ij", w, dphi, phi)
    bending = np.diag(roots ** 4)
    return {
        "roots": roots,
        "mass": mass,
        "bending": bending,
        "gradient": gradient,
        "transport": transport,
    }


def solve_coupled_galerkin_spectrum(
    n_modes: int = 8,
    rho: float = 1.0,
    eps: float = 1.0,
    c_tilde: float = 15.0,
    kappa: float = 5.0,
    gamma: float = 0.0,
    nu: float = 0.0,
) -> dict[str, np.ndarray]:
    """Résout le problème aux valeurs propres du faisceau linéaire de Galerkin.

    Système : ρ q'' + (γ I + ν G) q' + (ε K_bend + c_tilde G + κ T) q = 0.
    Retourne les fréquences propres couplées ω_k = |Im(λ)| triées, le proxy libre
    ω_k^libre = √(ε/ρ) * y_k², et l'écart relatif en %.
    """
    mats = clamped_galerkin_matrices(n_modes=n_modes)
    mass = mats["mass"]
    bending = mats["bending"]
    gradient = mats["gradient"]
    transport = mats["transport"]
    roots = mats["roots"]

    stiff_coupled = eps * bending + c_tilde * gradient + kappa * transport
    damp = gamma * mass + nu * gradient

    zero = np.zeros((n_modes, n_modes), dtype=float)
    eye = np.eye(n_modes, dtype=float)
    # A Y = λ B Y avec Y = [q, q']
    a_mat = np.block([[zero, eye], [-stiff_coupled, -damp]])
    b_mat = np.block([[eye, zero], [zero, rho * mass]])

    evals = eig(a_mat, b_mat, right=False)
    # Paires conjuguées avec Im(λ) > 0
    pos_imag = np.sort(evals[evals.imag > 1e-9].imag)
    if pos_imag.size != n_modes:
        # En cas d'instabilité de flottement éventuelle, prendre les n_modes plus grands |Im|
        pos_imag = np.sort(np.abs(evals.imag))[::2][:n_modes]

    omega_free = np.sqrt(eps / rho) * (roots ** 2)
    rel_shift_pct = 100.0 * (pos_imag - omega_free) / omega_free

    return {
        "modes": np.arange(n_modes),
        "roots": roots,
        "omega_free": omega_free,
        "omega_coupled": pos_imag,
        "rel_shift_pct": rel_shift_pct,
        "eigenvalues": evals,
    }


def coupled_plane_wave_omega(
    k: np.ndarray,
    kappa: float,
    c_eff: float,
    ell_uv: float,
) -> np.ndarray:
    """Relation de dispersion plane couplée ω_coupled(k) = κ k + √((1 + c_eff) k² + ℓ_UV² k⁴)."""
    k = np.asarray(k, dtype=float)
    return kappa * k + np.sqrt((1.0 + c_eff) * k ** 2 + (ell_uv ** 2) * (k ** 4))


def generate_figure(
    output_path: Path,
    kappa: float = 5.0,
    c_tilde: float = 15.0,
    n_modes: int = 8,
    show: bool = False,
) -> dict[str, object]:
    """Génère la planche 300 DPI à 3 panneaux (a₀/RAR, spectre couplé vs libre, brisure Δω)."""
    if not show:
        matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    a0_res = compare_derived_a0_to_sparc()
    spec_res = solve_coupled_galerkin_spectrum(
        n_modes=n_modes, c_tilde=c_tilde, kappa=kappa
    )

    k_grid = np.linspace(0.0, 2.5, 250)
    omega_plus = coupled_plane_wave_omega(k_grid, kappa=0.6, c_eff=0.35, ell_uv=0.4)
    omega_minus = coupled_plane_wave_omega(-k_grid, kappa=0.6, c_eff=0.35, ell_uv=0.4)
    delta_omega = omega_plus - omega_minus

    fig, axes = plt.subplots(1, 3, figsize=(15.4, 4.7), dpi=300)

    # Panneau A : a₀ sans paramètre libre et courbe RAR
    ax = axes[0]
    g_bar = a0_res["g_bar"]
    ax.loglog(g_bar, a0_res["g_sparc"], color="black", lw=2.2, label=r"SPARC ($a_0 = 1.2\times 10^{-10}$)")
    ax.fill_between(
        g_bar,
        a0_res["g_low"],
        a0_res["g_high"],
        color="#1f77b4",
        alpha=0.28,
        label=r"Prédiction $a_0 = cH_0/(2\pi)$ ($H_0\in[67.4, 73.0]$)",
    )
    ax.loglog(g_bar, a0_res["g_low"], color="#1f77b4", lw=1.4, ls="--")
    ax.loglog(g_bar, a0_res["g_high"], color="#1f77b4", lw=1.4, ls=":")
    ax.loglog(g_bar, g_bar, color="gray", lw=1.0, ls="-.", label=r"Newton ($g_{\mathrm{obs}} = g_{\mathrm{bar}}$)")
    ax.set_title("A. Dérivation sans paramètre libre de $a_0$ (RAR)")
    ax.set_xlabel(r"$g_{\mathrm{bar}}\;[\mathrm{m/s^2}]$")
    ax.set_ylabel(r"$g_{\mathrm{obs}}\;[\mathrm{m/s^2}]$")
    ax.grid(True, which="both", alpha=0.25)
    ax.legend(fontsize=7.5, loc="upper left")

    # Panneau B : Spectre réel couplé vs proxy libre
    ax = axes[1]
    modes = spec_res["modes"]
    ax.plot(modes, spec_res["omega_coupled"] / spec_res["omega_coupled"][0], "o-",
            color="#d62728", lw=2.0, label=r"Spectre couplé $\omega_k^{\mathrm{couplé}}/\omega_0^{\mathrm{couplé}}$")
    ax.plot(modes, spec_res["omega_free"] / spec_res["omega_free"][0], "s--",
            color="#2ca02c", lw=1.8, label=r"Proxy libre $(y_k/y_0)^2$")
    ax.set_yscale("log")
    ax.set_title("B. Spectre réel couplé vs proxy libre")
    ax.set_xlabel("Indice modal $k$")
    ax.set_ylabel(r"Rapport fréquentiel $\omega_k / \omega_0$")
    ax.grid(True, which="both", alpha=0.25)
    ax.legend(fontsize=8, loc="upper left")
    shift_txt = (
        f"Écart $\\omega_0$: {spec_res['rel_shift_pct'][0]:+.1f}%\n"
        f"Écart $\\omega_{{{n_modes-1}}}$: {spec_res['rel_shift_pct'][-1]:+.2f}%"
    )
    ax.text(0.52, 0.14, shift_txt, transform=ax.transAxes, fontsize=8,
            bbox=dict(boxstyle="round", facecolor="white", alpha=0.85))

    # Panneau C : Brisure de symétrie convective Δω(k) = 2 κ k
    ax = axes[2]
    ax.plot(k_grid, delta_omega, color="#9467bd", lw=2.2,
            label=r"$\Delta\omega(k) = \omega(k) - \omega(-k) = 2\kappa k$ ($\kappa=0.6$)")
    ax.axhline(0.0, color="gray", ls="--", lw=1.2, label=r"Cas symétrique ($\kappa = 0$)")
    ax.set_title("C. Brisure de symétrie convective")
    ax.set_xlabel(r"Nombre d'onde $k$")
    ax.set_ylabel(r"$\Delta\omega(k)$")
    ax.grid(True, alpha=0.3)
    ax.legend(fontsize=8, loc="upper left")

    fig.suptitle(
        f"EDP 079 — Dérivation analytique de a₀ ({a0_res['a0_low']:.3e}–{a0_res['a0_high']:.3e} m/s²) "
        f"et spectre couplé (κ={kappa}, c̃={c_tilde})",
        fontsize=10.5,
        fontweight="bold",
    )
    fig.tight_layout()
    output_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(output_path, dpi=300)
    if show:
        plt.show()
    plt.close(fig)
    return {"a0": a0_res, "spectrum": spec_res}


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Dérivation de a0 et spectre réel couplé de l'EDP 079."
    )
    parser.add_argument("--kappa", type=float, default=5.0, help="Paramètre de transport convectif")
    parser.add_argument("--c-tilde", type=float, default=15.0, help="Induration effective renormalisée")
    parser.add_argument("--modes", type=int, default=8, help="Nombre de modes de Galerkin")
    parser.add_argument(
        "--output",
        type=Path,
        default=Path(__file__).resolve().parent / "MCDS_Analytical_A0_Coupled_Spectrum_300dpi.png",
        help="Chemin de sortie de la figure 300 DPI",
    )
    parser.add_argument("--show", action="store_true", help="Afficher la figure")
    args = parser.parse_args()

    res = generate_figure(
        args.output,
        kappa=args.kappa,
        c_tilde=args.c_tilde,
        n_modes=args.modes,
        show=args.show,
    )
    a0_res = res["a0"]
    spec = res["spectrum"]
    print(f"Planche generee : {args.output}")
    print(f"a0(H0=67.4) = {a0_res['a0_low']:.4e} m/s^2, a0(H0=73.0) = {a0_res['a0_high']:.4e} m/s^2")
    print(f"RAR RMS vs SPARC (sans parametre libre) : {a0_res['rms_dex_low']:.4f} - {a0_res['rms_dex_high']:.4f} dex")
    print(f"Ecart spectral mode 0 : {spec['rel_shift_pct'][0]:+.2f}%, mode {args.modes-1} : {spec['rel_shift_pct'][-1]:+.2f}%")


if __name__ == "__main__":
    main()

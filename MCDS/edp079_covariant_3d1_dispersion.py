#!/usr/bin/env python3
"""[PISTE EXPLORATOIRE — Python 3D+1]
Résolution de la relation de dispersion 3D+1 covariante de l'EDP 079,
vérification d'absence de fantômes instables sous la coupure ℓ_UV,
transparence radiative sur le cône de lumière, profil statique sphérique 3D
régularisé et génération de la planche 300 DPI.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from pathlib import Path

import matplotlib
import numpy as np


@dataclass(frozen=True)
class Covariant3D1Params:
    ell_uv: float = 1.0
    tau_rel: float = 0.25
    v_flow: float = 0.0

    def __post_init__(self) -> None:
        if not np.isfinite(self.ell_uv) or self.ell_uv <= 0.0:
            raise ValueError("ell_uv doit être strictement positif et fini.")
        if not np.isfinite(self.tau_rel) or self.tau_rel < 0.0:
            raise ValueError("tau_rel doit être positif ou nul et fini.")
        if not np.isfinite(self.v_flow) or abs(self.v_flow) >= 1.0:
            raise ValueError("|v_flow| doit être strictement inférieur à 1 (vitesse sous-luminique).")


def lorentz_dot(v: np.ndarray, w: np.ndarray) -> float:
    """Produit scalaire lorentzien η = diag(1, -1, -1, -1)."""
    return float(v[0] * w[0] - np.dot(v[1:], w[1:]))


def lorentz_boost_x(beta: float) -> np.ndarray:
    """Matrice de boost de Lorentz Λ le long de l'axe x."""
    if abs(beta) >= 1.0:
        raise ValueError("|beta| doit être < 1.")
    gamma = 1.0 / np.sqrt(1.0 - beta * beta)
    lam = np.eye(4, dtype=float)
    lam[0, 0] = gamma
    lam[0, 1] = -gamma * beta
    lam[1, 0] = -gamma * beta
    lam[1, 1] = gamma
    return lam


def principal_symbol(ell_uv: float, k4: np.ndarray) -> float:
    """Symbole principal hyperbolique-biharmonique P(k) = -⟨k, k⟩_η + ℓ_UV² ⟨k, k⟩_η²."""
    norm_sq = lorentz_dot(k4, k4)
    return -norm_sq + (ell_uv ** 2) * (norm_sq ** 2)


def dissipative_symbol(tau_rel: float, u_flow: np.ndarray, k4: np.ndarray) -> float:
    """Symbole dissipatif covariant D(k) = τ_rel ⟨u_flow, k⟩_η ⟨k, k⟩_η."""
    return tau_rel * lorentz_dot(u_flow, k4) * lorentz_dot(k4, k4)


def dispersion_polynomial_coeffs(
    k_vec: np.ndarray,
    params: Covariant3D1Params,
) -> np.ndarray:
    """Coefficients du polynôme en ω pour P(ω, k) + i τ_rel ⟨u_flow, k⟩_η ⟨k, k⟩_η = 0.

    Avec u_flow = γ (1, v_flow, 0, 0) et ⟨k, k⟩_η = ω² - |k|².
    """
    k_vec = np.asarray(k_vec, dtype=float)
    if k_vec.shape != (3,):
        raise ValueError("k_vec doit être un vecteur spatial 3D de forme (3,).")
    k_sq = float(np.dot(k_vec, k_vec))
    gamma = 1.0 / np.sqrt(1.0 - params.v_flow ** 2)
    u_dot_k_spatial = gamma * params.v_flow * k_vec[0]

    ell2 = params.ell_uv ** 2
    # Facteur 1 : s(ω) = ω² - k² = [1, 0, -k²]
    s_poly = np.array([1.0, 0.0, -k_sq], dtype=complex)
    # Facteur 2 : -1 + ℓ² (ω² - k²) + i τ_rel γ (ω - v_flow * k_x)
    # = ℓ² ω² + i τ_rel γ ω - (1 + ℓ² k² + i τ_rel u_dot_k_spatial)
    lw_poly = np.array(
        [
            ell2,
            1j * params.tau_rel * gamma,
            -(1.0 + ell2 * k_sq + 1j * params.tau_rel * u_dot_k_spatial),
        ],
        dtype=complex,
    )
    return np.convolve(s_poly, lw_poly)


def solve_dispersion_3d1(
    k_mag: np.ndarray,
    params: Covariant3D1Params,
    direction: np.ndarray | None = None,
) -> dict[str, np.ndarray]:
    """Résout la relation de dispersion 3D+1 pour un tableau de normes |k|."""
    k_mag = np.asarray(k_mag, dtype=float)
    if np.any(k_mag < 0.0) or not np.all(np.isfinite(k_mag)):
        raise ValueError("k_mag doit être fini et >= 0.")

    if direction is None:
        unit = np.array([1.0, 0.0, 0.0], dtype=float)
    else:
        direction = np.asarray(direction, dtype=float)
        norm = float(np.linalg.norm(direction))
        if norm == 0.0:
            raise ValueError("direction ne peut pas être nul.")
        unit = direction / norm

    n = k_mag.size
    all_roots = np.zeros((n, 4), dtype=complex)
    acoustic_pos = np.zeros(n, dtype=complex)
    lw_pos = np.zeros(n, dtype=complex)

    for idx, km in enumerate(k_mag):
        coeffs = dispersion_polynomial_coeffs(km * unit, params)
        roots = np.roots(coeffs)
        all_roots[idx] = roots

        # Branche du cône de lumière : minimisant |ω - |k||
        idx_ac = int(np.argmin(np.abs(roots - km)))
        acoustic_pos[idx] = roots[idx_ac]

        # Branche Lee-Wick positive : parmi les racines restantes, plus grand Re(ω)
        mask = np.ones(4, dtype=bool)
        mask[idx_ac] = False
        rem = roots[mask]
        idx_lw = int(np.argmax(rem.real))
        lw_pos[idx] = rem[idx_lw]

    return {
        "k_mag": k_mag,
        "all_roots": all_roots,
        "acoustic_pos": acoustic_pos,
        "lee_wick_pos": lw_pos,
        "max_imag": np.max(all_roots.imag, axis=1),
    }


def check_no_ghosts_under_cutoff(
    params: Covariant3D1Params,
    num_k: int = 200,
    tol: float = 1e-11,
) -> dict[str, float | bool]:
    """Vérifie l'absence de fantômes instables (Im(ω) > tol) pour |k| <= 1/ℓ_UV."""
    k_cutoff = 1.0 / params.ell_uv
    k_vals = np.linspace(0.0, k_cutoff, num_k)
    res = solve_dispersion_3d1(k_vals, params)
    max_im = float(np.max(res["all_roots"].imag))
    return {
        "k_cutoff": k_cutoff,
        "max_imag": max_im,
        "ghost_free": bool(max_im <= tol),
    }


def regularized_static_potential_3d(r: np.ndarray, ell_uv: float) -> np.ndarray:
    """Profil statique sphérique 3D régularisé Φ(r) = (1 - exp(-r/ℓ_UV)) / r (unités GM=1)."""
    if ell_uv <= 0.0 or not np.isfinite(ell_uv):
        raise ValueError("ell_uv doit être > 0 et fini.")
    r = np.asarray(r, dtype=float)
    if np.any(r < 0.0) or not np.all(np.isfinite(r)):
        raise ValueError("r doit être >= 0 et fini.")
    x = r / ell_uv
    # -expm1(-x) / r reste numériquement précis près de r = 0
    return np.where(r == 0.0, 1.0 / ell_uv, -np.expm1(-x) / np.where(r == 0.0, 1.0, r))


def generate_figure(
    output_path: Path,
    params: Covariant3D1Params | None = None,
    show: bool = False,
) -> dict[str, float | bool]:
    """Génère la planche 300 DPI de la dispersion 3D+1, transparence et profil 3D."""
    if not show:
        matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    if params is None:
        params = Covariant3D1Params()

    k_max = 3.0 / params.ell_uv
    k_vals = np.linspace(0.0, k_max, 300)
    disp = solve_dispersion_3d1(k_vals, params)
    ghost_info = check_no_ghosts_under_cutoff(params)

    r_vals = np.linspace(0.0, 6.0 * params.ell_uv, 400)
    phi_reg = regularized_static_potential_3d(r_vals, params.ell_uv)
    r_pos = r_vals[r_vals > 0.05 * params.ell_uv]
    phi_newton = 1.0 / r_pos

    # Résidu du symbole dissipatif sur le cône de lumière vs hors couche de masse
    u_flow = np.array([1.0, params.v_flow, 0.0, 0.0]) / np.sqrt(1.0 - params.v_flow ** 2)
    diss_light = np.array(
        [abs(dissipative_symbol(params.tau_rel, u_flow, np.array([km, km, 0.0, 0.0]))) for km in k_vals]
    )

    fig, axes = plt.subplots(1, 3, figsize=(15.0, 4.6), dpi=300)

    # Panneau A : Relation de dispersion ω(k)
    ax = axes[0]
    ax.plot(k_vals, disp["acoustic_pos"].real, lw=2.2, color="#1f77b4", label=r"Cône de lumière ($\omega = |\mathbf{k}|$)")
    ax.plot(k_vals, disp["lee_wick_pos"].real, lw=2.2, color="#d62728", label=r"Branche Lee–Wick ($\mathrm{Re}\,\omega_{\mathrm{LW}}$)")
    ax.axvline(1.0 / params.ell_uv, color="gray", ls="--", lw=1.2, label=r"Coupure $k = 1/\ell_{\mathrm{UV}}$")
    ax.set_title("A. Relation de dispersion 3D+1")
    ax.set_xlabel(r"Nombre d'onde $|\mathbf{k}|$ (unités $\ell_{\mathrm{UV}}^{-1}$)")
    ax.set_ylabel(r"Fréquence $\mathrm{Re}(\omega)$")
    ax.grid(True, alpha=0.3)
    ax.legend(fontsize=8, loc="upper left")

    # Panneau B : Transparence sur le cône de lumière & amortissement
    ax = axes[1]
    ax.plot(k_vals, -disp["acoustic_pos"].imag, lw=2.2, color="#1f77b4", label=r"Cône de lumière : $-\mathrm{Im}(\omega) \equiv 0$")
    ax.plot(k_vals, -disp["lee_wick_pos"].imag, lw=2.2, color="#d62728", label=r"Lee–Wick : $-\mathrm{Im}(\omega_{\mathrm{LW}}) > 0$")
    ax.plot(k_vals, diss_light, lw=1.4, ls=":", color="#2ca02c", label=r"$|D(\omega=|\mathbf{k}|, \mathbf{k})| \equiv 0$")
    ax.axhline(0.0, color="black", lw=0.8, alpha=0.5)
    ax.set_title("B. Transparence radiative & stabilité")
    ax.set_xlabel(r"Nombre d'onde $|\mathbf{k}|$")
    ax.set_ylabel(r"Taux d'amortissement $-\mathrm{Im}(\omega)$")
    ax.grid(True, alpha=0.3)
    ax.legend(fontsize=8, loc="center right")

    # Panneau C : Profil statique sphérique 3D régularisé
    ax = axes[2]
    ax.plot(r_vals, phi_reg, lw=2.2, color="#9467bd", label=r"EDP 079 3D : $(1 - e^{-r/\ell_{\mathrm{UV}}})/r$")
    ax.plot(r_pos, phi_newton, lw=1.6, ls="--", color="#7f7f7f", label=r"Newton : $1/r$")
    ax.scatter([0.0], [1.0 / params.ell_uv], color="#9467bd", zorder=5)
    ax.set_title("C. Profil statique sphérique 3D régularisé")
    ax.set_xlabel(r"Rayon $r$ (unités $\ell_{\mathrm{UV}}$)")
    ax.set_ylabel(r"Potentiel statique $\Phi(r)$")
    ax.set_ylim(0.0, 2.2 / params.ell_uv)
    ax.grid(True, alpha=0.3)
    ax.legend(fontsize=8, loc="upper right")

    fig.suptitle(
        f"EDP 079 — Extension 3D+1 covariante (ℓ_UV={params.ell_uv}, τ_rel={params.tau_rel}, "
        f"sans fantôme: {ghost_info['ghost_free']})",
        fontsize=11,
        fontweight="bold",
    )
    fig.tight_layout()
    output_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(output_path, dpi=300)
    if show:
        plt.show()
    plt.close(fig)
    return ghost_info


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Visualisation et vérification de la dispersion 3D+1 covariante (EDP 079)."
    )
    parser.add_argument("--ell-uv", type=float, default=1.0, help="Échelle ultraviolette ℓ_UV > 0")
    parser.add_argument("--tau-rel", type=float, default=0.25, help="Temps de relaxation τ_rel >= 0")
    parser.add_argument("--v-flow", type=float, default=0.0, help="Vitesse du flux |v_flow| < 1")
    parser.add_argument(
        "--output",
        type=Path,
        default=Path(__file__).resolve().parent / "MCDS_Covariant_3D1_Dispersion_300dpi.png",
        help="Chemin de sortie de la figure 300 DPI",
    )
    parser.add_argument("--show", action="store_true", help="Afficher la fenêtre interactive Matplotlib")
    args = parser.parse_args()

    params = Covariant3D1Params(ell_uv=args.ell_uv, tau_rel=args.tau_rel, v_flow=args.v_flow)
    info = generate_figure(args.output, params=params, show=args.show)
    print(f"Planche generee : {args.output}")
    print(f"Coupure k_UV = {info['k_cutoff']:.6f}, max Im(omega) = {info['max_imag']:.3e}, ghost_free = {info['ghost_free']}")


if __name__ == "__main__":
    main()

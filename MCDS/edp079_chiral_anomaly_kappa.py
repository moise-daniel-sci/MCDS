#!/usr/bin/env python3
"""[PISTE EXPLORATOIRE ? Python / Anomalie Chirale U(1)_A & Signe de kappa]
Derive le signe et l'amplitude du couplage convectif kappa depuis le secteur chiral
du Modele Standard (gradient de phase theta_dot -> mu_5, N_CS et J_CP = 3.08e-5).
Genere MCDS_Chiral_Anomaly_Kappa_300dpi.png.
"""

from __future__ import annotations

import argparse
from pathlib import Path

import matplotlib
import numpy as np

J_CP_PDG = 3.08e-5
ALPHA_W = 1.0 / 29.6


def derived_kappa(
    c_anom: float,
    alpha_w: float,
    j_cp: float,
    theta_dot: float,
) -> float:
    """Formule certifiee dans Lean : kappa = c_anom * alpha_W^2 * J_CP * theta_dot."""
    return float(c_anom * (alpha_w ** 2) * j_cp * theta_dot)


def evaluate_chiral_selection(
    theta_dot_norm: float = 1.0,
    k_mode: float = 1.0,
    gamma_eff: float = 1.5e-8,
    c_anom: float = 1.0,
) -> dict[str, object]:
    """Compare la selection matiere (J_CP > 0) vs antimatiere (J_CP < 0)."""
    kappa_pos = derived_kappa(c_anom, ALPHA_W, J_CP_PDG, theta_dot_norm)
    kappa_neg = derived_kappa(c_anom, ALPHA_W, -J_CP_PDG, theta_dot_norm)

    delta_pos = 2.0 * kappa_pos * k_mode
    delta_neg = 2.0 * kappa_neg * k_mode

    lambda_mat_std = delta_pos - gamma_eff
    lambda_anti_std = -delta_pos - gamma_eff

    return {
        "j_cp": J_CP_PDG,
        "alpha_w": ALPHA_W,
        "kappa_pos": kappa_pos,
        "kappa_neg": kappa_neg,
        "lambda_mat_std": lambda_mat_std,
        "lambda_anti_std": lambda_anti_std,
        "lambda_mat_inv": delta_neg - gamma_eff,
        "lambda_anti_inv": -delta_neg - gamma_eff,
        "matter_selected": bool(kappa_pos > 0.0 and lambda_mat_std > 0.0 and lambda_anti_std < -gamma_eff),
    }


def generate_figure(
    output_path: Path,
    show: bool = False,
) -> dict[str, object]:
    """Genere la planche 300 DPI MCDS_Chiral_Anomaly_Kappa_300dpi.png."""
    if not show:
        matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    res = evaluate_chiral_selection()
    j_grid = np.linspace(-5.0e-5, 5.0e-5, 200)
    k_grid = np.array([derived_kappa(1.0, ALPHA_W, float(j), 1.0) for j in j_grid])

    fig, axes = plt.subplots(1, 2, figsize=(13.6, 4.8), dpi=300)

    ax = axes[0]
    ax.plot(j_grid * 1e5, k_grid * 1e8, color="#1f77b4", lw=2.2,
            label=r"$\kappa(J_{\mathrm{CP}}) = c_{\mathrm{anom}} \alpha_W^2 J_{\mathrm{CP}} \dot{\theta}$")
    ax.axvline(J_CP_PDG * 1e5, color="#2ca02c", ls="--", lw=1.6,
               label=rf"PDG $J_{{\mathrm{{CP}}}} = +3.08 \times 10^{{-5}}$ ($\kappa > 0$)")
    ax.axhline(0.0, color="black", lw=0.9)
    ax.axvline(0.0, color="black", lw=0.9)
    ax.scatter([J_CP_PDG * 1e5], [res["kappa_pos"] * 1e8], color="#2ca02c", s=60, zorder=5)
    ax.set_title("A. Fixation du signe de $\\kappa$ par Jarlskog")
    ax.set_xlabel(r"Invariant de Jarlskog $J_{\mathrm{CP}}\;[10^{-5}]$")
    ax.set_ylabel(r"Couplage convectif $\kappa\;[10^{-8}]$")
    ax.grid(True, alpha=0.3)
    ax.legend(fontsize=8, loc="upper left")

    ax = axes[1]
    labels = ["Matiere\n($J_{\\mathrm{CP}} > 0$)", "Antimatiere\n($J_{\\mathrm{CP}} > 0$)"]
    rates = [res["lambda_mat_std"] * 1e8, res["lambda_anti_std"] * 1e8]
    colors = ["#2ca02c", "#d62728"]
    ax.bar(labels, rates, color=colors, alpha=0.88)
    ax.axhline(0.0, color="black", lw=1.0)
    ax.set_title("B. Selection dynamique par anomalie chirale $U(1)_A$")
    ax.set_ylabel(r"Taux effectif $\lambda_{\pm}\;[10^{-8}]$")
    ax.grid(True, axis="y", alpha=0.3)

    fig.suptitle(
        f"EDP 079 ? Derivation du signe de kappa depuis U(1)_A & J_CP "
        f"(kappa={res['kappa_pos']:.2e} > 0, matiere selectionnee={res['matter_selected']})",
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
    parser = argparse.ArgumentParser(description="Derivation de kappa depuis l'anomalie chirale U(1)_A.")
    parser.add_argument(
        "--output",
        type=Path,
        default=Path(__file__).resolve().parent / "MCDS_Chiral_Anomaly_Kappa_300dpi.png",
        help="Chemin PNG 300 DPI",
    )
    parser.add_argument("--show", action="store_true", help="Afficher la figure")
    args = parser.parse_args()

    res = generate_figure(args.output, show=args.show)
    print(f"Planche generee : {args.output}")
    print(f"kappa = {res['kappa_pos']:.4e} > 0, matter_selected = {res['matter_selected']}")


if __name__ == "__main__":
    main()

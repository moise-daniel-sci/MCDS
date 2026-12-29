#!/usr/bin/env python3
"""[PISTE EXPLORATOIRE — Python / Ordre Fonctionnel]
Simule les 24 permutations des 4 opérateurs de la baryogénèse MCDS et vérifie
que seule la séquence canonique 1 → 2 → 3 → 4 produit η_B ≈ 6.0923e-10
avec compression de la branche conjuguée, tandis que les 23 autres donnent η_B = 0.
Génère MCDS_Baryogenesis_Functional_Order_300dpi.png.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass, replace
import itertools
from pathlib import Path

import matplotlib
import numpy as np

import edp079_ab_initio_solitons_etab as etab_model


@dataclass(frozen=True)
class CosmicBaryoState:
    is_open: bool = False
    has_convective_bias: bool = False
    anti_extinct: bool = False
    is_frozen: bool = False
    eps_conv: float = 0.0
    q_top: int = 0
    final_eta_b: float = 0.0


def step1_open_window(state: CosmicBaryoState) -> CosmicBaryoState:
    return replace(state, is_open=True)


def step2_convective_bias(state: CosmicBaryoState, eps_conv: float) -> CosmicBaryoState:
    if state.is_open:
        return replace(state, has_convective_bias=True, eps_conv=eps_conv)
    return state


def step3_asymmetric_compression(state: CosmicBaryoState) -> CosmicBaryoState:
    if state.has_convective_bias:
        return replace(state, anti_extinct=True)
    return state


def step4_topological_freeze(
    state: CosmicBaryoState,
    q_top: int,
    f_freeze: float,
    g_star: float,
) -> CosmicBaryoState:
    if state.anti_extinct:
        eta_b = etab_model.ab_initio_eta_b(state.eps_conv, f_freeze, g_star)
        return replace(state, is_frozen=True, q_top=q_top, final_eta_b=eta_b)
    return state


def evaluate_all_24_permutations() -> list[dict[str, object]]:
    """Exécute les 24 permutations des 4 opérateurs et retourne les résultats."""
    ew = etab_model.ew_ab_initio_parameters()
    results = []
    for perm in itertools.permutations((1, 2, 3, 4)):
        state = CosmicBaryoState()
        for op in perm:
            if op == 1:
                state = step1_open_window(state)
            elif op == 2:
                state = step2_convective_bias(state, ew["eps_conv"])
            elif op == 3:
                state = step3_asymmetric_compression(state)
            elif op == 4:
                state = step4_topological_freeze(state, 1, ew["f_freeze"], ew["g_star"])
        results.append(
            {
                "perm": perm,
                "label": "->".join(str(x) for x in perm),
                "eta_b": state.final_eta_b,
                "anti_extinct": state.anti_extinct,
                "is_frozen": state.is_frozen,
                "q_top": state.q_top,
            }
        )
    return results


def generate_figure(
    output_path: Path,
    show: bool = False,
) -> dict[str, object]:
    """Génère la planche 300 DPI MCDS_Baryogenesis_Functional_Order_300dpi.png."""
    if not show:
        matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    perms = evaluate_all_24_permutations()
    labels = [r["label"] for r in perms]
    etas = np.array([r["eta_b"] for r in perms], dtype=float) * 1e10
    colors = ["#2ca02c" if r["perm"] == (1, 2, 3, 4) else "#d62728" for r in perms]

    fig, axes = plt.subplots(1, 2, figsize=(14.0, 5.2), dpi=300)

    # Panneau A : η_B sur les 24 permutations
    ax = axes[0]
    y_pos = np.arange(len(perms))
    ax.barh(y_pos, etas, color=colors, alpha=0.88)
    ax.set_yticks(y_pos)
    ax.set_yticklabels(labels, fontsize=7.5)
    ax.invert_yaxis()
    ax.set_xlabel(r"Rapport baryon-sur-photon $\eta_B\;[10^{-10}]$")
    ax.set_title("A. Non-commutativité stricte (24 permutations)")
    ax.grid(True, axis="x", alpha=0.3)

    # Panneau B : Verrouillage causal des 4 étapes pour 1->2->3->4 vs 1->3->2->4
    ax = axes[1]
    stage_x = np.arange(5)
    canon_flags = [0, 1, 2, 3, 4]
    inv_flags = [0, 1, 1, 2, 2]
    ax.step(stage_x, canon_flags, where="post", color="#2ca02c", lw=2.4,
            label=r"Canonique $1\to 2\to 3\to 4$ ($\eta_B = 6.09\times 10^{-10}$)")
    ax.step(stage_x, inv_flags, where="post", color="#d62728", ls="--", lw=2.0,
            label=r"Inversion $1\to 3\to 2\to 4$ ($\eta_B = 0$)")
    ax.set_xticks(stage_x)
    ax.set_xticklabels(["Init", "Op 1", "Op 2", "Op 3", "Op 4"])
    ax.set_yticks([0, 1, 2, 3, 4])
    ax.set_yticklabels(["Vide", "Ouvert", "Biais κ", "Extinct.", "Gel η_B"], fontsize=8.5)
    ax.set_title("B. Progression causale des drapeaux d'état")
    ax.grid(True, alpha=0.3)
    ax.legend(fontsize=8.5, loc="upper left")

    fig.suptitle(
        "EDP 079 ↔ BARM — Ordre fonctionnel strict non commutatif de la baryogénèse (1/24 actif)",
        fontsize=11,
        fontweight="bold",
    )
    fig.tight_layout()
    output_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(output_path, dpi=300)
    if show:
        plt.show()
    plt.close(fig)

    nonzero = [r for r in perms if r["eta_b"] > 0.0]
    return {"total": len(perms), "nonzero_count": len(nonzero), "canonical": nonzero[0]}


def main() -> None:
    parser = argparse.ArgumentParser(description="Test des 24 permutations de l'ordre fonctionnel BARM.")
    parser.add_argument(
        "--output",
        type=Path,
        default=Path(__file__).resolve().parent / "MCDS_Baryogenesis_Functional_Order_300dpi.png",
        help="Chemin de sortie PNG 300 DPI",
    )
    parser.add_argument("--show", action="store_true", help="Afficher la figure")
    args = parser.parse_args()

    res = generate_figure(args.output, show=args.show)
    print(f"Planche generee : {args.output}")
    print(f"Permutations actives : {res['nonzero_count']}/{res['total']} -> {res['canonical']['label']}, eta_B = {res['canonical']['eta_b']:.4e}")


if __name__ == "__main__":
    main()

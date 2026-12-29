#!/usr/bin/env python3
"""[PISTE EXPLORATOIRE — Python / Loi Inter-Régimes des Fermetures]
Démonstrateur de la loi inter-régimes des fermetures (doi:10.5281/zenodo.20591908)
reliant les transitions cosmologiques de l'EDP 079 (EW -> QCD -> BBN -> Galactique)
et la saturation des couches nucléaires (nombres magiques 2, 8, 20, 28, 50, 82, 126).
Génère MCDS_Inter_Regime_Closures_300dpi.png.
"""

from __future__ import annotations

import argparse
from pathlib import Path

import matplotlib
import numpy as np

import edp079_matter_assembly_cascade as cascade_model
import edp079_screened_bayesian_jwst_sparc as screened_model

NUCLEAR_SHELL_CAPACITIES = (2, 6, 12, 8, 22, 32, 44)
NUCLEAR_MAGIC_NUMBERS = (2, 8, 20, 28, 50, 82, 126)


def compute_nuclear_magic_closures() -> list[int]:
    """Calcule les nombres magiques nucléaires comme fermetures cumulées."""
    return list(np.cumsum(NUCLEAR_SHELL_CAPACITIES))


def compute_inter_regime_chain() -> dict[str, object]:
    """Chaîne les fermetures et invariants saturés du régime EW au régime galactique."""
    cas = cascade_model.run_full_matter_cascade()
    scr = screened_model.evaluate_screened_bayesian_comparison()
    magic = compute_nuclear_magic_closures()

    regimes = [
        {"name": "C1: Électrofaible", "scale_ev": 1e11, "invariant": "η_B", "val": cas["ew"]["eta_b"]},
        {"name": "C2: Confinement QCD", "scale_ev": 1.5e8, "invariant": "m_p [MeV]", "val": cas["e_proton_mev"]},
        {"name": "C3: Nucléaire / BBN", "scale_ev": 1e5, "invariant": "Y_p", "val": cas["bbn"]["y_p"]},
        {"name": "C4: Galactique écranté", "scale_ev": 1e-4, "invariant": "RMS_SPARC [dex]", "val": scr["sparc_screened_rms_dex"]},
    ]
    return {"regimes": regimes, "magic_numbers": magic, "cascade": cas, "screened": scr}


def generate_figure(
    output_path: Path,
    show: bool = False,
) -> dict[str, object]:
    """Génère la planche 300 DPI MCDS_Inter_Regime_Closures_300dpi.png."""
    if not show:
        matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    res = compute_inter_regime_chain()
    magic = res["magic_numbers"]

    fig, axes = plt.subplots(1, 2, figsize=(13.6, 4.8), dpi=300)

    # Panneau A : Fermetures nucléaires (nombres magiques)
    ax = axes[0]
    shells = np.arange(1, len(magic) + 1)
    ax.step(shells, magic, where="mid", color="#1f77b4", lw=2.2, label="Fermeture cumulée $I_{\\mathrm{cap}}(k)$")
    ax.scatter(shells, magic, color="#d62728", s=55, zorder=5, label="Nombres magiques (2, 8, 20, 28, 50, 82, 126)")
    for s, m in zip(shells, magic):
        ax.annotate(str(m), (s, m), textcoords="offset points", xytext=(0, 7), ha="center", fontsize=8.5, fontweight="bold")
    ax.set_title("A. Fermetures discrètes : nombres magiques nucléaires")
    ax.set_xlabel("Indice de couche $k$")
    ax.set_ylabel("Nombre cumulé de nucléons")
    ax.set_ylim(0, 145)
    ax.grid(True, alpha=0.3)
    ax.legend(fontsize=8, loc="upper left")

    # Panneau B : Chaîne de transitions inter-régimes (EW -> QCD -> BBN -> Galactique)
    ax = axes[1]
    regimes = res["regimes"]
    idx = np.arange(len(regimes))
    scales = [r["scale_ev"] for r in regimes]
    ax.semilogy(idx, scales, "s-", color="#2ca02c", lw=2.3, ms=7)
    for i, r in enumerate(regimes):
        ax.annotate(
            f"{r['name']}\n{r['invariant']} = {r['val']:.3g}",
            xy=(i, scales[i]),
            xytext=(6, 6 if i % 2 == 0 else -26),
            textcoords="offset points",
            fontsize=7.8,
            bbox=dict(boxstyle="round,pad=0.25", facecolor="white", alpha=0.88),
        )
    ax.set_xticks(idx)
    ax.set_xticklabels(["C1 (EW)", "C2 (QCD)", "C3 (BBN)", "C4 (Gal.)"], fontsize=8.5)
    ax.set_ylim(1e-6, 1e13)
    ax.set_title("B. Chaîne de transitions inter-régimes EDP 079")
    ax.set_ylabel("Échelle caractéristique [eV]")
    ax.grid(True, which="both", alpha=0.25)

    fig.suptitle(
        "MCDS — Loi Inter-Régimes des Fermetures (Zenodo 20591908) appliquée à l'EDP 079",
        fontsize=11,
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
    parser = argparse.ArgumentParser(description="Loi inter-régimes des fermetures appliquée à EDP 079.")
    parser.add_argument(
        "--output",
        type=Path,
        default=Path(__file__).resolve().parent / "MCDS_Inter_Regime_Closures_300dpi.png",
        help="Chemin de sortie PNG 300 DPI",
    )
    parser.add_argument("--show", action="store_true", help="Afficher la figure")
    args = parser.parse_args()

    res = generate_figure(args.output, show=args.show)
    print(f"Planche generee : {args.output}")
    print(f"Nombres magiques : {res['magic_numbers']}")


if __name__ == "__main__":
    main()

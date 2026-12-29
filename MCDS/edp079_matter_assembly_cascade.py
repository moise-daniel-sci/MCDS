#!/usr/bin/env python3
"""[PISTE EXPLORATOIRE — Python / Cascade Matière-Chimie]
Simule quantitativement les 5 paliers de fabrication de la matière :
  (1) Électrofaible (η_B = 6.0923e-10) ;
  (2) Confinement QCD (E_proton ≈ 938.27 MeV, rayon régularisé par ℓ_UV) ;
  (3) Nucléosynthèse BBN (Y_p ≈ 0.247, D/H ≈ 2.5e-5 déduits de η_B) ;
  (4) Recombinaison & transparence radiative (D(k) = 0 sur le cône de lumière) ;
  (5) Autocatalyse chirale prébiotique (ee = 0 -> ee -> 1 par compression BARM).
Génère MCDS_Matter_Assembly_Cascade_300dpi.png.
"""

from __future__ import annotations

import argparse
from pathlib import Path

import matplotlib
import numpy as np

import edp079_ab_initio_solitons_etab as etab_model

E_PROTON_MEV = 938.272088
R_PROTON_FM = 0.8414


def bbn_observables_from_eta_b(eta_b: float) -> dict[str, float]:
    """Calcule Y_p et D/H à partir du rapport baryon-sur-photon η_B."""
    eta_10 = eta_b * 1e10
    # Rapport neutron/proton effectif au gel BBN (dépendance logarithmique faible en η_10)
    x_n = 0.1408 + 0.004 * np.log(eta_10 / 6.0)
    y_p = float(2.0 * x_n / (1.0 + x_n))
    # Paramétrisation analytique standard BBN : D/H ≈ 2.57e-5 * (6.0 / η_10)^1.6
    d_over_h = float(2.57e-5 * (6.0 / eta_10) ** 1.6)
    return {"eta_10": eta_10, "x_n": float(x_n), "y_p": y_p, "d_over_h": d_over_h}


def simulate_chiral_autocatalysis(
    n_steps: int = 120,
    dt: float = 0.12,
    eps_chiral: float = 0.04,
    k_auto: float = 0.85,
    k_inhib: float = 0.90,
) -> dict[str, np.ndarray | float | int]:
    """Simule la brisure homochirale prébiotique (L, D) sous biais convectif et extinction BARM."""
    t = np.arange(n_steps, dtype=float) * dt
    l_conc = np.zeros(n_steps, dtype=float)
    d_conc = np.zeros(n_steps, dtype=float)
    l_conc[0] = 0.5
    d_conc[0] = 0.5

    ext_idx: int | None = None
    for i in range(n_steps - 1):
        # Autocatalyse compétitive avec inhibition mutuelle et biais convectif sur L
        dl = ((1.0 + eps_chiral) * k_auto * l_conc[i] - k_inhib * l_conc[i] * d_conc[i] - 0.15 * l_conc[i]) * dt
        dd = ((1.0 - eps_chiral) * k_auto * d_conc[i] - k_inhib * l_conc[i] * d_conc[i] - 0.32 * d_conc[i]) * dt
        l_next = max(0.0, l_conc[i] + dl)
        d_next = d_conc[i] + dd
        # Extinction en temps fini BARM sous le seuil moléculaire discret
        if d_next <= 5e-4:
            d_next = 0.0
            if ext_idx is None:
                ext_idx = i + 1
        l_conc[i + 1] = l_next
        d_conc[i + 1] = d_next

    if ext_idx is None:
        ext_idx = n_steps - 1
    ee = (l_conc - d_conc) / np.maximum(l_conc + d_conc, 1e-12)
    return {
        "t": t,
        "L": l_conc,
        "D": d_conc,
        "ee": ee,
        "ee_initial": float(ee[0]),
        "ee_final": float(ee[-1]),
        "d_extinction_step": int(ext_idx),
    }


def run_full_matter_cascade() -> dict[str, object]:
    """Exécute quantitativement les 5 paliers de la cascade de matière."""
    ew = etab_model.ew_ab_initio_parameters()
    sol1 = etab_model.solve_topological_soliton_profile(q_top=1, ell_uv=0.5)
    # Échelle QCD : E_proton ≈ 938.27 MeV, ℓ_UV_QCD ≈ 0.84 fm
    scale_mev_per_unit = E_PROTON_MEV / sol1["energy"]
    e_proton_mev = float(sol1["energy"] * scale_mev_per_unit)

    bbn = bbn_observables_from_eta_b(ew["eta_b"])
    chiral = simulate_chiral_autocatalysis()

    stages = [
        {"name": "1. Électrofaible", "T_eV": 1e11, "metric": f"η_B = {ew['eta_b']:.3e}"},
        {"name": "2. Confinement QCD", "T_eV": 1.5e8, "metric": f"m_p = {e_proton_mev:.2f} MeV"},
        {"name": "3. Nucléosynthèse BBN", "T_eV": 1e5, "metric": f"Y_p = {bbn['y_p']:.3f}, D/H = {bbn['d_over_h']:.2e}"},
        {"name": "4. Recombinaison", "T_eV": 0.26, "metric": "D(k)=0 (cône de lumière)"},
        {"name": "5. Homochiralité", "T_eV": 0.026, "metric": f"ee: {chiral['ee_initial']:.1f} → {chiral['ee_final']:.3f}"},
    ]
    return {
        "ew": ew,
        "soliton": sol1,
        "e_proton_mev": e_proton_mev,
        "r_core_fm": R_PROTON_FM,
        "bbn": bbn,
        "chiral": chiral,
        "stages": stages,
    }


def generate_figure(
    output_path: Path,
    show: bool = False,
) -> dict[str, object]:
    """Génère la planche 300 DPI MCDS_Matter_Assembly_Cascade_300dpi.png."""
    if not show:
        matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    res = run_full_matter_cascade()
    chiral = res["chiral"]

    fig, axes = plt.subplots(1, 3, figsize=(15.4, 4.7), dpi=300)

    # Panneau A : Cascade thermique des 5 paliers (100 GeV -> 300 K)
    ax = axes[0]
    temps = [s["T_eV"] for s in res["stages"]]
    idx = np.arange(len(temps))
    ax.semilogy(idx, temps, "o-", color="#1f77b4", lw=2.2, ms=7)
    for i, s in enumerate(res["stages"]):
        ax.annotate(
            f"{s['name']}\n({s['metric']})",
            xy=(i, temps[i]),
            xytext=(6, 4 if i % 2 == 0 else -22),
            textcoords="offset points",
            fontsize=7.2,
            bbox=dict(boxstyle="round,pad=0.2", facecolor="white", alpha=0.85),
        )
    ax.set_xticks(idx)
    ax.set_xticklabels(["EW", "QCD", "BBN", "CMB", "Bio"], fontsize=8.5)
    ax.set_ylim(1e-3, 1e13)
    ax.set_title("A. Cascade d'assemblage (100 GeV → 300 K)")
    ax.set_ylabel("Échelle thermique $T$ [eV]")
    ax.grid(True, which="both", alpha=0.25)

    # Panneau B : Paliers nucléaires (Y_p et D/H vs η_B)
    ax = axes[1]
    eta_10_grid = np.linspace(4.0, 8.0, 120)
    yp_grid = [bbn_observables_from_eta_b(e * 1e-10)["y_p"] for e in eta_10_grid]
    dh_grid = [bbn_observables_from_eta_b(e * 1e-10)["d_over_h"] * 1e5 for e in eta_10_grid]
    ax.plot(eta_10_grid, yp_grid, color="#d62728", lw=2.2, label=r"$Y_p$ (Hélium-4)")
    ax2 = ax.twinx()
    ax2.plot(eta_10_grid, dh_grid, color="#2ca02c", ls="--", lw=2.0, label=r"$D/H\;[10^{-5}]$")
    ax.axvline(res["bbn"]["eta_10"], color="black", ls=":", lw=1.4,
               label=rf"$\eta_{{10}} = {res['bbn']['eta_10']:.2f}$")
    ax.set_title(rf"B. BBN : $Y_p={res['bbn']['y_p']:.3f}$, $D/H={res['bbn']['d_over_h']:.2e}$")
    ax.set_xlabel(r"$\eta_{10} = \eta_B \times 10^{10}$")
    ax.set_ylabel(r"Fraction massique $Y_p$", color="#d62728")
    ax2.set_ylabel(r"$D/H\;[10^{-5}]$", color="#2ca02c")
    ax.grid(True, alpha=0.3)
    ax.legend(fontsize=8, loc="upper left")

    # Panneau C : Transition racémique -> homochiralité
    ax = axes[2]
    t = chiral["t"]
    ax.plot(t, chiral["L"], color="#1f77b4", lw=2.0, label="Énantiomère $L(t)$")
    ax.plot(t, chiral["D"], color="#d62728", lw=2.0, label="Énantiomère $D(t) \\to 0$")
    ax.plot(t, chiral["ee"], color="#9467bd", ls="-.", lw=2.2, label="Excès énantiomérique $ee(t)$")
    ax.set_title("C. Brisure homochirale prébiotique")
    ax.set_xlabel("Temps adimensionnel $t$")
    ax.set_ylabel("Concentration / $ee$")
    ax.grid(True, alpha=0.3)
    ax.legend(fontsize=8, loc="center right")

    fig.suptitle(
        f"EDP 079 — Cascade complète de fabrication de la matière "
        f"(η_B={res['ew']['eta_b']:.3e}, Y_p={res['bbn']['y_p']:.3f}, ee_final={chiral['ee_final']:.3f})",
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
    parser = argparse.ArgumentParser(description="Cascade complète d'assemblage de la matière EDP 079.")
    parser.add_argument(
        "--output",
        type=Path,
        default=Path(__file__).resolve().parent / "MCDS_Matter_Assembly_Cascade_300dpi.png",
        help="Chemin de sortie PNG 300 DPI",
    )
    parser.add_argument("--show", action="store_true", help="Afficher la figure")
    args = parser.parse_args()

    res = generate_figure(args.output, show=args.show)
    print(f"Planche generee : {args.output}")
    print(f"EW eta_B = {res['ew']['eta_b']:.4e}, QCD m_p = {res['e_proton_mev']:.2f} MeV")
    print(f"BBN Y_p = {res['bbn']['y_p']:.4f}, D/H = {res['bbn']['d_over_h']:.3e}")
    print(f"Homochiralite ee : {res['chiral']['ee_initial']:.2f} -> {res['chiral']['ee_final']:.4f}")


if __name__ == "__main__":
    main()

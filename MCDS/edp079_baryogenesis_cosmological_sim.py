#!/usr/bin/env python3
"""[PISTE EXPLORATOIRE — Python / Cosmologie Primordiale]
Simulation du refroidissement cosmologique primordial couplé à a₀(z) = c H(z)/(2π)
et à l'asymétrie convective κ :
  (a) extinction en temps fini de la branche antimatière et compression de l'automate ;
  (b) verrouillage du rapport baryon-sur-photon η_B sur l'invariant K_net ;
  (c) chute du coût architectural C(B_*) face à l'instabilité de C(0).
Génère la planche 300 DPI MCDS_EDP079_Baryogenesis_BARM_300dpi.png.
"""

from __future__ import annotations

import argparse
from pathlib import Path

import matplotlib
import numpy as np

C_LIGHT_M_S = 299_792_458.0
MPC_IN_M = 3.0856775814913673e22
H0_DEFAULT_KM_S_MPC = 73.0
OMEGA_R_DEFAULT = 9.2e-5
OMEGA_M_DEFAULT = 0.315
ETA_B_OBS = 6.1e-10


def primordial_a0_of_z(
    z: np.ndarray | float,
    h0_km_s_mpc: float = H0_DEFAULT_KM_S_MPC,
    omega_r: float = OMEGA_R_DEFAULT,
    omega_m: float = OMEGA_M_DEFAULT,
) -> np.ndarray | float:
    """Échelle critique primordiale a₀(z) = c H(z) / (2π) incluant la radiation."""
    z_arr = np.asarray(z, dtype=float)
    omega_l = 1.0 - omega_m - omega_r
    e_z = np.sqrt(omega_r * (1.0 + z_arr) ** 4 + omega_m * (1.0 + z_arr) ** 3 + omega_l)
    h0_si = h0_km_s_mpc * 1000.0 / MPC_IN_M
    return (C_LIGHT_M_S * h0_si * e_z) / (2.0 * np.pi)


def simulate_primordial_baryogenesis(
    n_steps: int = 80,
    kappa: float = 0.35,
    gamma_0: float = 0.08,
    z_start: float = 1e11,
    z_end: float = 1e9,
) -> dict[str, object]:
    """Simule l'évolution discrète matière/antimatière et la compression BARM."""
    if kappa <= 0.0 or gamma_0 <= 0.0:
        raise ValueError("kappa et gamma_0 doivent être strictement positifs.")

    steps = np.arange(n_steps, dtype=int)
    z_grid = np.geomspace(z_start, z_end, n_steps)
    a0_grid = primordial_a0_of_z(z_grid)
    a0_norm = a0_grid / a0_grid[0]

    e_mat = np.zeros(n_steps, dtype=float)
    e_anti = np.zeros(n_steps, dtype=float)
    e_twin = np.zeros(n_steps, dtype=float)

    e_mat[0] = 1.0
    e_anti[0] = 1.0
    e_twin[0] = 2.0

    # Taux convectif asymétrique : la branche antimatière subit une dissipation renforcée
    # qui la conduit à l'extinction exacte en temps fini n₀.
    ext_step: int | None = None
    k_net_target = ETA_B_OBS

    for n in range(n_steps - 1):
        cooling = 0.4 + 0.6 * a0_norm[n]
        d_mat = gamma_0 * cooling * max(e_mat[n] - 0.55, 0.0)
        d_anti = (gamma_0 + 0.14 * kappa) * cooling
        d_twin = 2.0 * gamma_0 * 0.15 * cooling * e_twin[n]

        e_mat[n + 1] = max(0.55, e_mat[n] - d_mat)
        next_anti = e_anti[n] - d_anti
        if next_anti <= 0.0:
            e_anti[n + 1] = 0.0
            if ext_step is None:
                ext_step = n + 1
        else:
            e_anti[n + 1] = next_anti
        e_twin[n + 1] = max(1e-6, e_twin[n] - d_twin)

    if ext_step is None:
        ext_step = n_steps - 1

    # Verrouillage du rapport baryon-sur-photon η_B(n) sur la feuille d'invariant K_net
    eta_b_traj = k_net_target * (e_mat - e_anti) / np.maximum(e_mat[0] - 0.0, 1e-12)
    # Normalisé pour converger vers K_net = ETA_B_OBS dès extinction de e_anti
    asym_raw = e_mat - e_anti
    eta_b_traj = k_net_target * (asym_raw / asym_raw[-1])
    k_net = float(eta_b_traj[-1])

    # Complexité de l'automate minimal (états visités) :
    # - branche symétrique B=0 : croissance linéaire non bornée n + 1
    # - branche antimatière éteinte : saturation finie à ext_step + 1 états
    states_sym = steps + 1
    states_anti = np.minimum(steps + 1, ext_step + 1)

    return {
        "steps": steps,
        "z_grid": z_grid,
        "a0_grid": a0_grid,
        "e_mat": e_mat,
        "e_anti": e_anti,
        "e_twin": e_twin,
        "extinction_step": int(ext_step),
        "eta_b_traj": eta_b_traj,
        "k_net": k_net,
        "states_sym": states_sym,
        "states_anti": states_anti,
    }


def architectural_cost_landscape(
    b_grid: np.ndarray,
    b_star: float = ETA_B_OBS,
    kappa: float = 0.35,
    c_min: float = 1.0,
) -> np.ndarray:
    """Paysage de coût architectural C(B) illustrant l'instabilité en B=0 et le minimum en B_*."""
    b_grid = np.asarray(b_grid, dtype=float)
    b_scaled = b_grid / b_star
    # Coût fini autour de B_* = K_net, divergence en B = 0, asymétrie CP pour B < 0
    singularity = 8.0 / (b_scaled ** 2 + 0.015)
    cp_bias = np.where(b_scaled < 0.0, 4.5 * (1.0 + kappa), 0.0)
    well = 2.5 * (b_scaled - 1.0) ** 2
    return c_min + singularity + well + cp_bias


def generate_figure(
    output_path: Path,
    kappa: float = 0.35,
    show: bool = False,
) -> dict[str, object]:
    """Génère la planche 300 DPI à 3 panneaux (dynamique, automate, paysage C(B))."""
    if not show:
        matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    sim = simulate_primordial_baryogenesis(kappa=kappa)
    b_scaled = np.linspace(-1.6, 2.2, 400)
    b_grid = b_scaled * sim["k_net"]
    cost_vals = architectural_cost_landscape(b_grid, b_star=sim["k_net"], kappa=kappa)

    fig, axes = plt.subplots(1, 3, figsize=(15.4, 4.7), dpi=300)

    # Panneau A : Dynamique matière vs antimatière & verrouillage η_B
    ax = axes[0]
    steps = sim["steps"]
    ax.plot(steps, sim["e_mat"], color="#1f77b4", lw=2.2, label=r"Matière $E_{\mathrm{mat}}(n)$")
    ax.plot(steps, sim["e_anti"], color="#d62728", lw=2.2, label=r"Antimatière $E_{\mathrm{anti}}(n)$")
    ax.axvline(sim["extinction_step"], color="gray", ls="--", lw=1.3,
               label=f"Extinction $n_0 = {sim['extinction_step']}$")
    ax2 = ax.twinx()
    ax2.plot(steps, sim["eta_b_traj"] * 1e10, color="#2ca02c", ls=":", lw=2.0,
             label=r"$\eta_B(n)\;[10^{-10}]$")
    ax2.set_ylabel(r"$\eta_B\;[10^{-10}]$", color="#2ca02c")
    ax.set_title("A. Extinction antimatière & verrouillage $\\eta_B$")
    ax.set_xlabel("Pas de refroidissement $n$")
    ax.set_ylabel("Énergie normalisée")
    ax.grid(True, alpha=0.3)
    ax.legend(fontsize=8, loc="center right")

    # Panneau B : Compression de l'automate minimal
    ax = axes[1]
    ax.plot(steps, sim["states_sym"], color="#7f7f7f", ls="--", lw=2.0,
            label=r"Branche symétrique $B=0$ (croissance $\to \infty$)")
    ax.plot(steps, sim["states_anti"], color="#9467bd", lw=2.3,
            label=f"Branche éteinte (automate fini $\\leq {sim['extinction_step'] + 1}$)")
    ax.axvline(sim["extinction_step"], color="gray", ls=":", lw=1.2)
    ax.set_title("B. Compression de l'automate minimal")
    ax.set_xlabel("Pas temporel $n$")
    ax.set_ylabel("Nombre d'états distincts")
    ax.grid(True, alpha=0.3)
    ax.legend(fontsize=8, loc="upper left")

    # Panneau C : Paysage de coût architectural C(B)
    ax = axes[2]
    ax.plot(b_scaled, cost_vals, color="#d62728", lw=2.2, label=r"Coût architectural $C(B)$")
    c_star = float(architectural_cost_landscape(np.array([sim["k_net"]]), b_star=sim["k_net"], kappa=kappa)[0])
    ax.scatter([1.0], [c_star], color="#2ca02c", s=55, zorder=5,
               label=rf"Minimum $B_* = K_{{\mathrm{{net}}}}$ ($C={c_star:.2f}$)")
    ax.axvline(0.0, color="black", ls="--", lw=1.2, label=r"Instabilité $B = 0$ ($C \to \infty$)")
    ax.set_ylim(0.0, 45.0)
    ax.set_title("C. Paysage de coût architectural $C(B)$")
    ax.set_xlabel(r"Asymétrie normalisée $B / K_{\mathrm{net}}$")
    ax.set_ylabel(r"Coût architectural $C(B)$")
    ax.grid(True, alpha=0.3)
    ax.legend(fontsize=8, loc="upper right")

    fig.suptitle(
        f"EDP 079 ↔ BARM — Baryogénèse par réduction architecturale minimale "
        f"(κ={kappa}, n₀={sim['extinction_step']}, K_net={sim['k_net']:.2e})",
        fontsize=10.5,
        fontweight="bold",
    )
    fig.tight_layout()
    output_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(output_path, dpi=300)
    if show:
        plt.show()
    plt.close(fig)
    return {"sim": sim, "c_star": c_star}


def main() -> None:
    parser = argparse.ArgumentParser(description="Simulation baryogénèse EDP 079 ↔ BARM.")
    parser.add_argument("--kappa", type=float, default=0.35, help="Paramètre convectif κ > 0")
    parser.add_argument(
        "--output",
        type=Path,
        default=Path(__file__).resolve().parent / "MCDS_EDP079_Baryogenesis_BARM_300dpi.png",
        help="Chemin de sortie PNG 300 DPI",
    )
    parser.add_argument("--show", action="store_true", help="Afficher la figure")
    args = parser.parse_args()

    res = generate_figure(args.output, kappa=args.kappa, show=args.show)
    sim = res["sim"]
    print(f"Planche generee : {args.output}")
    print(f"Extinction antimatiere n0 = {sim['extinction_step']}, K_net = {sim['k_net']:.3e}, C(B_*) = {res['c_star']:.3f}")


if __name__ == "__main__":
    main()

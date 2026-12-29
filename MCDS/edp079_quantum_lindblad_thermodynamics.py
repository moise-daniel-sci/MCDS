#!/usr/bin/env python3
"""[PISTE EXPLORATOIRE — Physique Quantique Ouverte / Lindblad Ab Initio]
Teste numériquement sur une équation maîtresse de Lindblad (GKSL) exacte
(sans injecter les formules MCDS) les 4 prédictions quantiques des Piliers XXXVIII–LIII :
  1. Saturation paramétrique sur un trimère couplé sous flux synthétique Φ (Axe 1)
  2. Protection de cohérence T2* vs fragmentation du graphe de couplage (Axe 2)
  3. Surplus dissipatif de Landauer Q(Φ) au-delà de T·ΔS sous obstruction Φ (Axe 3)
  4. Temps minimal d'évolution T_min vs courbure/connectivité du graphe (Axe 4)
"""

from __future__ import annotations

import numpy as np
from scipy.linalg import expm


def lindblad_rhs(rho: np.ndarray, h: np.ndarray, jump_ops: list[np.ndarray]) -> np.ndarray:
    """Équation maîtresse GKSL exacte : dρ/dt = -i[H, ρ] + Σ (L ρ L† - 1/2 {L† L, ρ})."""
    comm = -1j * (h @ rho - rho @ h)
    diss = np.zeros_like(rho, dtype=complex)
    for l_op in jump_ops:
        ld_l = l_op.conj().T @ l_op
        diss += l_op @ rho @ l_op.conj().T - 0.5 * (ld_l @ rho + rho @ ld_l)
    return comm + diss


def rk4_evolve_lindblad(
    rho0: np.ndarray,
    h: np.ndarray,
    jump_ops: list[np.ndarray],
    dt: float,
    n_steps: int,
) -> list[np.ndarray]:
    """Intégration RK4 préservant la trace de l'équation de Lindblad."""
    traj = [rho0.copy()]
    rho = rho0.copy()
    for _ in range(n_steps):
        k1 = lindblad_rhs(rho, h, jump_ops)
        k2 = lindblad_rhs(rho + 0.5 * dt * k1, h, jump_ops)
        k3 = lindblad_rhs(rho + 0.5 * dt * k2, h, jump_ops)
        k4 = lindblad_rhs(rho + dt * k3, h, jump_ops)
        rho = rho + (dt / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)
        rho = 0.5 * (rho + rho.conj().T)
        rho /= np.trace(rho).real
        traj.append(rho.copy())
    return traj


def von_neumann_entropy(rho: np.ndarray) -> float:
    vals = np.linalg.eigvalsh(0.5 * (rho + rho.conj().T)).real
    vals = vals[vals > 1e-14]
    return float(-np.sum(vals * np.log(vals)))


def trimer_hamiltonian(j_coup: float, phi: float, eps: tuple[float, float, float] = (0.0, 1.0, 2.0)) -> np.ndarray:
    """Hamiltonien d'un trimère à 3 sites (qutrit cyclique) avec flux synthétique Φ."""
    h = np.diag(np.array(eps, dtype=complex))
    h[0, 1] = h[1, 0] = -j_coup
    h[1, 2] = h[2, 1] = -j_coup
    h[0, 2] = -j_coup * np.exp(1j * phi)
    h[2, 0] = -j_coup * np.exp(-1j * phi)
    return h


def run_open_quantum_tests() -> dict[str, object]:
    # --- AXE 3 : Effacement de Landauer sur trimère sous flux synthétique Φ ---
    # État initial maximalement mélangé ρ0 = I/3 (S_init = ln 3)
    rho0 = np.eye(3, dtype=complex) / 3.0
    # Bain thermique froid (T_eff = 0.25) couplé à l'état fondamental |0⟩
    t_eff = 0.25
    gamma_down = 0.8
    gamma_up = gamma_down * np.exp(-1.0 / t_eff)
    jump_ops = []
    for src in (1, 2):
        l_down = np.zeros((3, 3), dtype=complex)
        l_down[0, src] = np.sqrt(gamma_down)
        l_up = np.zeros((3, 3), dtype=complex)
        l_up[src, 0] = np.sqrt(gamma_up)
        jump_ops.extend([l_down, l_up])

    landauer_by_phi = {}
    for phi in (0.0, np.pi / 2.0, np.pi):
        h = trimer_hamiltonian(j_coup=0.6, phi=phi, eps=(0.0, 1.0, 1.0))
        traj = rk4_evolve_lindblad(rho0, h, jump_ops, dt=0.02, n_steps=400)
        # Chaleur totale dissipée Q = Tr(H ρ(0)) - Tr(H ρ(T)) (sans travail externe)
        q_diss = float(np.trace(h @ traj[0]).real - np.trace(h @ traj[-1]).real)
        s_init = von_neumann_entropy(traj[0])
        s_final = von_neumann_entropy(traj[-1])
        q_landauer = t_eff * (s_init - s_final)
        sigma_irr = q_diss - q_landauer
        landauer_by_phi[float(phi)] = {
            "q_diss": q_diss,
            "q_landauer": q_landauer,
            "surplus_irr": sigma_irr,
            "delta_s": s_init - s_final,
        }

    # --- AXE 2 : Cohérence collective vs fragmentation sous désordre local ---
    # État initial cohérent symétrique |W⟩ = (|0⟩ + |1⟩ + |2⟩) / √3
    psi_w = np.ones((3, 1), dtype=complex) / np.sqrt(3.0)
    rho_w = psi_w @ psi_w.conj().T
    eps_disorder = (-0.4, 0.0, 0.4)
    # Déphasage local asymétrique sur les sites (0, 1, 2)
    deph_ops = [
        np.diag([0.25, 0.0, 0.0]).astype(complex),
        np.diag([0.0, 0.25, 0.0]).astype(complex),
        np.diag([0.0, 0.0, 0.25]).astype(complex),
    ]
    coherence_unified = []
    coherence_fragmented = []
    traj_u = rk4_evolve_lindblad(rho_w, trimer_hamiltonian(1.5, 0.0, eps_disorder), deph_ops, dt=0.05, n_steps=200)
    traj_f = rk4_evolve_lindblad(rho_w, trimer_hamiltonian(0.0, 0.0, eps_disorder), deph_ops, dt=0.05, n_steps=200)
    for r_u, r_f in zip(traj_u, traj_f):
        coherence_unified.append(float(np.real((psi_w.conj().T @ r_u @ psi_w)[0, 0])))
        coherence_fragmented.append(float(np.real((psi_w.conj().T @ r_f @ psi_w)[0, 0])))

    # --- AXE 4 : Vitesse limite géométrique (temps d'atteinte selon couplage J / κ_Ric) ---
    # État initial |0⟩, mesure du temps minimal pour atteindre fidélité >= 0.4 sur |1⟩+|2⟩
    rho_0 = np.diag([1.0, 0.0, 0.0]).astype(complex)
    qsl_times = {}
    for j_val in (0.4, 0.8, 1.6):
        h_j = trimer_hamiltonian(j_coup=j_val, phi=0.0, eps=(0.0, 0.0, 0.0))
        traj_j = rk4_evolve_lindblad(rho_0, h_j, deph_ops, dt=0.01, n_steps=400)
        d_hs = float(np.linalg.norm(traj_j[-1] - traj_j[0], "fro"))
        # Temps pour atteindre P(1)+P(2) >= 0.5
        t_reach = next(
            (idx * 0.01 for idx, r in enumerate(traj_j) if (r[1, 1].real + r[2, 2].real) >= 0.5),
            4.0,
        )
        qsl_times[j_val] = {"t_reach": t_reach, "d_hs": d_hs}

    # --- AXE 1 : Saturation stationnaire d'un oscillateur paramétrique de Kerr ---
    # Fock tronqué à N=14 niveaux : H = Δ a†a + g_p (a² + a†²) + U a†² a²
    n_fock = 14
    a = np.diag(np.sqrt(np.arange(1, n_fock)), k=1).astype(complex)
    ad = a.conj().T
    n_op = ad @ a
    rho_vac = np.zeros((n_fock, n_fock), dtype=complex)
    rho_vac[0, 0] = 1.0
    sat_by_loss = {}
    for gamma_loss in (0.2, 0.5, 1.0, 1.5):
        # La perte effective joue le rôle de la barrière dissipative d_phase * κ_mode
        h_kerr = 0.1 * n_op + 0.6 * (a @ a + ad @ ad) + 0.15 * (ad @ ad @ a @ a)
        traj_k = rk4_evolve_lindblad(rho_vac, h_kerr, [np.sqrt(gamma_loss) * a], dt=0.02, n_steps=1500)
        n_mean_final = float(np.trace(n_op @ traj_k[-1]).real)
        sat_by_loss[gamma_loss] = n_mean_final

    return {
        "landauer_by_phi": landauer_by_phi,
        "fidelity_w_unified_mean": float(np.mean(coherence_unified)),
        "fidelity_w_fragmented_mean": float(np.mean(coherence_fragmented)),
        "fidelity_w_unified_final": coherence_unified[-1],
        "fidelity_w_fragmented_final": coherence_fragmented[-1],
        "qsl_times": qsl_times,
        "parametric_sat_by_loss": sat_by_loss,
        "chiral_protection": _evaluate_chiral_protection(deph_ops),
    }


def _evaluate_chiral_protection(deph_ops: list[np.ndarray]) -> dict[str, float]:
    """Compare pureté et entropie finales à Φ = 0 vs Φ = π/2 (point chiral)."""
    rho_0 = np.diag([1.0, 0.0, 0.0]).astype(complex)
    out = {}
    for key, phi in (("phi_0", 0.0), ("phi_pi_half", np.pi / 2.0)):
        h = trimer_hamiltonian(j_coup=0.8, phi=phi, eps=(0.0, 0.0, 0.0))
        traj = rk4_evolve_lindblad(rho_0, h, deph_ops, dt=0.01, n_steps=400)
        out[f"{key}_purity"] = float(np.trace(traj[-1] @ traj[-1]).real)
        out[f"{key}_entropy"] = von_neumann_entropy(traj[-1])
    return out


if __name__ == "__main__":
    out = run_open_quantum_tests()
    print("=== AXE 3 : Landauer & Obstruction de phase Phi ===")
    for phi, vals in out["landauer_by_phi"].items():
        print(f"  Phi={phi:.3f}: Q_diss={vals['q_diss']:.4f}, T*dS={vals['q_landauer']:.4f}, Surplus_irr={vals['surplus_irr']:.4f}")
    print("=== AXE 2 : Protection de coherence |W> (unifie vs fragmente) ===")
    print(f"  Fidelite finale unifiee={out['fidelity_w_unified_final']:.4f} vs fragmentee={out['fidelity_w_fragmented_final']:.4f}")
    print("=== AXE 4 : Temps minimal vs couplage J ===")
    for j, vals in out["qsl_times"].items():
        print(f"  J={j:.1f}: t_reach={vals['t_reach']:.3f}, d_HS={vals['d_hs']:.4f}")
    print("=== AXE 1 : Saturation parametrique <n>_cap vs perte ===")
    for g, nm in out["parametric_sat_by_loss"].items():
        print(f"  gamma={g:.1f}: <n>_cap={nm:.4f}")

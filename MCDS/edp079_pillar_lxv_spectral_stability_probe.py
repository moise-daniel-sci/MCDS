#!/usr/bin/env python3
"""[PISTE EXPLORATOIRE — Python / Falsification & Validation Numérique Pilier LXV]
Tests reproductibles (graine fixe) explorant :
  1. Contractions uniformes, variables et générateur effectif Pilier XXXI (CoupledModalGenerator)
  2. Bornes P1 : ‖R_n - R_{n+1}‖_F² ≤ 2 E_n D_n - D_n², δ_n ‖Π_{n+1}-Π_n‖_F ≤ 2 η ‖M_n‖_F
  3. Gap endogène P2 : δ_n ≥ η min_{k∈S} |X_{n-1,k}|² > 0 et comparaison absolu vs normalisé
  4. Budget global P3 : ∑ δ_n² ‖Π_{n+1}-Π_n‖_F² ≤ 4 (√(η/(2-η))‖M_0‖_F + √(E_0²-E_T²))²
  5. Régimes P4 : mémoire renouvelée vs résiduelle + contre-exemple alterné (1/2, 1/8)
  6. Boucle fermée P5 : rétroaction Γ_fb(X_n, G_n) et décroissance de Lyapunov
"""

from __future__ import annotations

import numpy as np


def dominant_eig_and_gap(g_mat: np.ndarray) -> tuple[float, float, np.ndarray]:
    """Retourne (λ_max, δ = λ_max - λ_2, v_max unitaire) d'une matrice symétrique."""
    vals, vecs = np.linalg.eigh(0.5 * (g_mat + g_mat.T))
    lam_max = float(vals[-1])
    lam_2 = float(vals[-2]) if len(vals) >= 2 else 0.0
    v_max = vecs[:, -1]
    if v_max[np.argmax(np.abs(v_max))] < 0:
        v_max = -v_max
    return lam_max, max(0.0, lam_max - lam_2), v_max


def coupled_modal_rates(
    x: np.ndarray, gamma: float = 0.25, kappa: float = 0.5, omega: np.ndarray | None = None
) -> np.ndarray:
    n = len(x)
    if omega is None:
        omega = 1.0 + np.arange(n, dtype=float)
    idx = np.arange(n, dtype=float)
    kernel = 1.0 / (idx[:, None] + idx[None, :] + 2.0)
    return (2.0 * gamma) / omega + kappa * (kernel @ (x ** 2))


def simulate_coupled_hebbian(
    x0: np.ndarray,
    eta: float = 0.25,
    c0: float = 1.0,
    gamma: float = 0.25,
    kappa: float = 0.5,
    dt: float = 0.2,
    alpha_fb: float = 0.0,
    n_steps: int = 30,
) -> dict[str, object]:
    """Simule la trajectoire couplée (X_n, G_n) avec ou sans rétroaction α_fb."""
    dim = len(x0)
    g = c0 * np.eye(dim, dtype=float)
    x = x0.astype(float).copy()

    xs, gs, es, ds, mn_norms = [x.copy()], [g.copy()], [], [], []
    pis, deltas, gaps_norm, p1_ratios, gaps_p2_lb = [], [], [], [], []

    for n in range(n_steps):
        e_n = float(np.dot(x, x))
        rates = coupled_modal_rates(x, gamma=gamma, kappa=kappa) + alpha_fb * np.diag(g)
        phi = 1.0 / np.sqrt(1.0 + dt * rates)
        x_next = phi * x
        e_next = float(np.dot(x_next, x_next))
        d_n = e_n - e_next

        r_n = np.outer(x, x)
        r_next = np.outer(x_next, x_next)
        m_n = g - r_n
        u_norm_sq = float(np.sum((r_n - r_next) ** 2))
        p1_rhs = 2.0 * e_n * d_n - d_n ** 2
        p1_ratios.append(u_norm_sq / max(p1_rhs, 1e-30))

        _, delta_n, v_n = dominant_eig_and_gap(g)
        pi_n = np.outer(v_n, v_n)
        pis.append(pi_n)
        deltas.append(delta_n)
        b_n = g - ((1.0 - eta) ** n) * c0 * np.eye(dim)
        tr_bn = float(np.trace(b_n))
        gaps_norm.append(delta_n / tr_bn if tr_bn > 1e-30 else 0.0)

        if n >= 1:
            x_prev = xs[-2]
            supp = np.abs(x0) > 1e-15
            min_sq = float(np.min(x_prev[supp] ** 2)) if np.any(supp) else 0.0
            gaps_p2_lb.append(eta * min_sq)
        else:
            gaps_p2_lb.append(0.0)

        es.append(e_n)
        ds.append(d_n)
        mn_norms.append(float(np.linalg.norm(m_n, "fro")))

        g = (1.0 - eta) * g + eta * r_n
        x = x_next
        xs.append(x.copy())
        gs.append(g.copy())

    es.append(float(np.dot(x, x)))
    _, _, v_last = dominant_eig_and_gap(g)
    pis.append(np.outer(v_last, v_last))

    # Vérification P1 (courbure de Rayleigh) et P3 (budget global l2)
    rayleigh_ok = True
    lhs_p3 = 0.0
    for n in range(1, n_steps):
        dpi = float(np.linalg.norm(pis[n + 1] - pis[n], "fro"))
        if deltas[n] * dpi > 2.0 * eta * mn_norms[n] + 1e-10:
            rayleigh_ok = False
        lhs_p3 += (deltas[n] * dpi) ** 2

    rhs_p3 = 4.0 * (
        np.sqrt(eta / (2.0 - eta)) * mn_norms[0] + np.sqrt(max(0.0, es[0] ** 2 - es[n_steps] ** 2))
    ) ** 2

    return {
        "energies": es,
        "dissipations": ds,
        "mn_norms": mn_norms,
        "deltas": deltas,
        "gaps_norm": gaps_norm,
        "gaps_p2_lb": gaps_p2_lb,
        "max_p1_u_ratio": max(p1_ratios),
        "rayleigh_ok": rayleigh_ok,
        "p3_lhs": lhs_p3,
        "p3_rhs": rhs_p3,
    }


def simulate_projector_feedback(
    x0: np.ndarray,
    eta: float = 0.25,
    c0: float = 1.0,
    gamma: float = 0.25,
    kappa: float = 0.5,
    dt: float = 0.2,
    alpha_proj: float = 0.05,
    n_steps: int = 40,
) -> dict[str, object]:
    """[P7.3] Simule la trajectoire itérée complète sous rétroaction projective :
    Γ_proj(X_n, Π_n) = Γ_coup(X_n) + α_proj * diag(Π_n), avec repli Π₀ = P(X₀) à n=0
    et projecteur dominant unique Π_n = v_n v_nᵀ de G_n pour n ≥ 1."""
    dim = len(x0)
    g = c0 * np.eye(dim, dtype=float)
    x = x0.astype(float).copy()

    xs, es, mn_norms = [x.copy()], [], []
    pis, proj_xs, deltas, p1_ratios, gaps_p2_lb = [], [], [], [], []
    h_last = np.eye(dim, dtype=float) / dim

    for n in range(n_steps):
        e_n = float(np.dot(x, x))
        proj_x = np.outer(x, x) / max(e_n, 1e-30)
        proj_xs.append(proj_x)

        if n == 0:
            pi_n = proj_x.copy()
            delta_n = 0.0
        else:
            _, delta_n, v_n = dominant_eig_and_gap(g)
            pi_n = np.outer(v_n, v_n)
        pis.append(pi_n)
        deltas.append(delta_n)

        rates = coupled_modal_rates(x, gamma=gamma, kappa=kappa) + alpha_proj * np.diag(pi_n)
        phi = 1.0 / np.sqrt(1.0 + dt * rates)
        x_next = phi * x
        e_next = float(np.dot(x_next, x_next))
        d_n = e_n - e_next

        r_n = np.outer(x, x)
        r_next = np.outer(x_next, x_next)
        m_n = g - r_n
        u_norm_sq = float(np.sum((r_n - r_next) ** 2))
        p1_rhs = 2.0 * e_n * d_n - d_n ** 2
        p1_ratios.append(u_norm_sq / max(p1_rhs, 1e-30))

        b_n = g - ((1.0 - eta) ** n) * c0 * np.eye(dim)
        tr_bn = float(np.trace(b_n))
        if tr_bn > 1e-30:
            h_last = b_n / tr_bn

        if n >= 1:
            x_prev = xs[-2]
            supp = np.abs(x0) > 1e-15
            min_sq = float(np.min(x_prev[supp] ** 2)) if np.any(supp) else 0.0
            gaps_p2_lb.append(eta * min_sq)
        else:
            gaps_p2_lb.append(0.0)

        es.append(e_n)
        mn_norms.append(float(np.linalg.norm(m_n, "fro")))

        g = (1.0 - eta) * g + eta * r_n
        x = x_next
        xs.append(x.copy())

    es.append(float(np.dot(x, x)))
    _, _, v_last = dominant_eig_and_gap(g)
    pis.append(np.outer(v_last, v_last))
    e_last = float(np.dot(x, x))
    proj_xs.append(np.outer(x, x) / max(e_last, 1e-30))

    rayleigh_ok = True
    lhs_p3 = 0.0
    for n in range(1, n_steps):
        dpi = float(np.linalg.norm(pis[n + 1] - pis[n], "fro"))
        if deltas[n] * dpi > 2.0 * eta * mn_norms[n] + 1e-10:
            rayleigh_ok = False
        lhs_p3 += (deltas[n] * dpi) ** 2

    rhs_p3 = 4.0 * (
        np.sqrt(eta / (2.0 - eta)) * mn_norms[0] + np.sqrt(max(0.0, es[0] ** 2 - es[n_steps] ** 2))
    ) ** 2

    return {
        "energies": es,
        "deltas": deltas,
        "gaps_p2_lb": gaps_p2_lb,
        "max_p1_u_ratio": max(p1_ratios),
        "rayleigh_ok": rayleigh_ok,
        "p3_lhs": lhs_p3,
        "p3_rhs": rhs_p3,
        "proj_xs": proj_xs,
        "pis": pis,
        "final_norm_h": h_last,
    }


def simulate_normalized_2mode(
    g0: float = 0.5,
    g1: float = 0.25,
    alpha: float = 2.0,
    dt: float = 0.5,
    eta: float = 0.6,
    p0: float = 0.5,
    n_steps: int = 500,
) -> dict[str, object]:
    """[P9] Simule directement la dynamique normalisée (p_n, H_n, u_n) sans seuil 10^-30."""
    p = float(p0)
    h = np.array([[p, np.sqrt(p * (1.0 - p))], [np.sqrt(p * (1.0 - p)), 1.0 - p]], dtype=float)
    u = 1.0
    ps, pis, omegas = [p], [], []
    for _ in range(n_steps):
        _, vecs = np.linalg.eigh(h)
        pi0 = float(vecs[0, -1] ** 2)
        pis.append(pi0)
        phi0_sq = 1.0 / (1.0 + dt * (g0 + alpha * pi0))
        phi1_sq = 1.0 / (1.0 + dt * (g1 + alpha * (1.0 - pi0)))
        rho = p * phi0_sq + (1.0 - p) * phi1_sq
        p_next = (p * phi0_sq) / rho
        denom_u = (1.0 - eta) * u + eta
        omega = eta / denom_u
        omegas.append(omega)
        px = np.array([[p, np.sqrt(p * (1.0 - p))], [np.sqrt(p * (1.0 - p)), 1.0 - p]], dtype=float)
        h = (1.0 - omega) * h + omega * px
        u = denom_u / rho
        p = p_next
        ps.append(p)
    return {"ps": ps, "pis": pis, "omegas": omegas, "final_u": u}


def run_benchmark_suite(seed: int = 42) -> dict[str, object]:
    rng = np.random.default_rng(seed)
    x0 = rng.uniform(0.5, 1.5, size=4)
    res_std = simulate_coupled_hebbian(x0, eta=0.25, alpha_fb=0.0, n_steps=25)
    res_fb = simulate_coupled_hebbian(x0, eta=0.25, alpha_fb=0.4, n_steps=25)
    res_eta1 = simulate_coupled_hebbian(x0, eta=1.0, alpha_fb=0.0, n_steps=15)

    # Contre-exemple alterné P4
    x_alt = np.array([1.0, 1.0])
    alt_projs = []
    alt_energies = []
    for n in range(10):
        alt_energies.append(float(np.dot(x_alt, x_alt)))
        p_n = np.outer(x_alt, x_alt) / float(np.dot(x_alt, x_alt))
        alt_projs.append(p_n)
        fac = np.array([0.5, 0.125]) if n % 2 == 0 else np.array([0.125, 0.5])
        x_alt = fac * x_alt
    alt_dists = [float(np.sum((alt_projs[n + 1] - alt_projs[n]) ** 2)) for n in range(9)]

    return {
        "std": res_std,
        "fb": res_fb,
        "eta1": res_eta1,
        "alt_energies": alt_energies,
        "alt_dists": alt_dists,
    }


if __name__ == "__main__":
    out = run_benchmark_suite()
    s = out["std"]
    print(f"P1 max ||U_n||^2 / (2 E_n D_n - D_n^2) = {s['max_p1_u_ratio']:.4f} (<= 1.0)")
    print(f"P1 Rayleigh bound satisfied everywhere: {s['rayleigh_ok']}")
    print(f"P2 min (delta_n - eta*min|X|^2) for n>=1: {min(d - lb for d, lb in zip(s['deltas'][1:], s['gaps_p2_lb'][1:])):.4e} (>= 0)")
    print(f"P3 global budget: LHS={s['p3_lhs']:.6f} <= RHS={s['p3_rhs']:.6f}")
    print(f"P4 alt counterexample: E_0={out['alt_energies'][0]:.2f} -> E_9={out['alt_energies'][-1]:.2e}, min ||dP||^2={min(out['alt_dists']):.4f}")
    print(f"P5 feedback E_final(fb)={out['fb']['energies'][-1]:.4e} < E_final(std)={s['energies'][-1]:.4e}")

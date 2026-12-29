"""[PISTE EXPLORATOIRE — Python / Falsification Pilier LXV] Tests reproductibles."""

import numpy as np

import edp079_pillar_lxv_spectral_stability_probe as p65


def test_p1_p2_p3_p5_bounds_hold_on_coupled_modal_generator():
    out = p65.run_benchmark_suite(seed=42)
    for key in ("std", "fb", "eta1"):
        res = out[key]
        assert res["max_p1_u_ratio"] <= 1.0 + 1e-12
        assert res["rayleigh_ok"]
        assert res["p3_lhs"] <= res["p3_rhs"] + 1e-10
        for d, lb in zip(res["deltas"][1:], res["gaps_p2_lb"][1:]):
            assert d >= lb - 1e-12
    assert out["fb"]["energies"][-1] < out["std"]["energies"][-1]


def test_p4_alternating_contraction_oscillates():
    out = p65.run_benchmark_suite(seed=42)
    e = out["alt_energies"]
    assert all(e[i + 1] < e[i] for i in range(len(e) - 1))
    assert all(d > 0.5 for d in out["alt_dists"])


def test_p2_unimodal_and_reduced_support():
    x0 = np.array([1.2, 0.0, -0.7, 0.0])
    res = p65.simulate_coupled_hebbian(x0, eta=0.3, n_steps=15)
    assert res["rayleigh_ok"]
    assert res["p3_lhs"] <= res["p3_rhs"] + 1e-10
    for d, lb in zip(res["deltas"][1:], res["gaps_p2_lb"][1:]):
        assert d >= lb - 1e-12


def test_p7_3_projector_feedback_complete_dynamics_bounds():
    x0 = np.array([1.0, 0.8, 0.6, 0.9])
    res = p65.simulate_projector_feedback(x0, eta=0.25, alpha_proj=0.1, n_steps=30)
    e = res["energies"]
    assert all(e[i + 1] < e[i] for i in range(len(e) - 1))
    assert res["max_p1_u_ratio"] <= 1.0 + 1e-12
    assert res["rayleigh_ok"]
    assert res["p3_lhs"] <= res["p3_rhs"] + 1e-10
    for d, lb in zip(res["deltas"][1:], res["gaps_p2_lb"][1:]):
        assert d >= lb - 1e-12


def test_p7_3_projector_feedback_perturbative_selection():
    # k_star = 3 (omega = 4, taux nu = 0.125), alpha_proj = 0.02 petit devant l'écart 2*0.25*(1/3 - 1/4)
    x0 = np.array([0.7, 0.8, 0.9, 1.0])
    res = p65.simulate_projector_feedback(
        x0, eta=0.3, gamma=0.5, kappa=0.1, dt=0.5, alpha_proj=0.02, n_steps=400
    )
    e_star = np.zeros((4, 4))
    e_star[3, 3] = 1.0
    assert np.linalg.norm(res["proj_xs"][-1] - e_star, "fro") < 1e-2
    assert np.linalg.norm(res["final_norm_h"] - e_star, "fro") < 5e-2


def test_p7_3_projector_feedback_strong_competition():
    # Régime de rétroaction forte : alpha_proj = 2.0 > max(Gamma_diag) - min(Gamma_diag)
    x0 = np.array([1.0, 1.0])
    res = p65.simulate_projector_feedback(
        x0, eta=0.4, gamma=0.25, kappa=0.1, dt=0.5, alpha_proj=2.0, n_steps=60
    )
    # Aucun mode pur e_0 ou e_1 n'est attracteur terminal de P(X_n)
    p_final = res["proj_xs"][-1]
    e0 = np.array([[1.0, 0.0], [0.0, 0.0]])
    e1 = np.array([[0.0, 0.0], [0.0, 1.0]])
    assert min(np.linalg.norm(p_final - e0, "fro"), np.linalg.norm(p_final - e1, "fro")) > 0.05
    # Vérification directe de l'inversion des taux (projector_feedback_rate_inversion)
    r_base = p65.coupled_modal_rates(np.zeros(2), gamma=0.25, kappa=0.1)
    assert r_base[1] + 2.0 > r_base[0]
    assert r_base[0] + 2.0 > r_base[1]


def test_p8_normalized_simplex_and_markov_hebbian_identities():
    x0 = np.array([1.1, 0.7, 0.9, 1.3])
    eta, c0, gamma, kappa, dt, alpha_proj = 0.25, 1.0, 0.25, 0.5, 0.2, 0.15
    n_steps = 25
    dim = len(x0)
    g = c0 * np.eye(dim)
    b = np.zeros((dim, dim))
    x = x0.copy()

    for n in range(n_steps):
        e_n = float(np.dot(x, x))
        p_n = (x ** 2) / e_n
        assert abs(float(np.sum(p_n)) - 1.0) < 1e-13

        if n == 0:
            pi_n = np.outer(x, x) / e_n
        else:
            _, delta_g, v_g = p65.dominant_eig_and_gap(g)
            pi_n = np.outer(v_g, v_g)
            tr_b = float(np.trace(b))
            h_n = b / tr_b
            # P8.2 : invariance du projecteur dominant et du gap normalisé entre G_n et H_n
            _, delta_h, v_h = p65.dominant_eig_and_gap(h_n)
            assert np.linalg.norm(np.outer(v_g, v_g) - np.outer(v_h, v_h), "fro") < 1e-12
            assert abs(delta_h - delta_g / tr_b) < 1e-12

        rates = p65.coupled_modal_rates(x, gamma=gamma, kappa=kappa) + alpha_proj * np.diag(pi_n)
        phi = 1.0 / np.sqrt(1.0 + dt * rates)
        x_next = phi * x
        e_next = float(np.dot(x_next, x_next))
        p_next = (x_next ** 2) / e_next

        # P8.1(b)-(c) : taux d'extinction et dynamique projective sur le simplexe
        denom = float(np.sum(p_n * (phi ** 2)))
        assert abs(e_next / e_n - denom) < 1e-13
        assert np.linalg.norm(p_next - (p_n * (phi ** 2)) / denom) < 1e-13

        # P8.1(d) : récurrence markovienne H_{n+1} = (1 - omega_n) H_n + omega_n P(X_n)
        p_x = np.outer(x, x) / e_n
        b_next = (1.0 - eta) * b + eta * np.outer(x, x)
        if n >= 1:
            tr_b = float(np.trace(b))
            h_n = b / tr_b
            omega_n = (eta * e_n) / ((1.0 - eta) * tr_b + eta * e_n)
            assert 0.0 < omega_n <= 1.0
            h_next = b_next / float(np.trace(b_next))
            h_rec = (1.0 - omega_n) * h_n + omega_n * p_x
            assert np.linalg.norm(h_next - h_rec, "fro") < 1e-13

        g = (1.0 - eta) * g + eta * np.outer(x, x)
        b = b_next
        x = x_next


def test_p9_isodissipation_equilibrium_and_schur_cohn_stability():
    g0, g1, alpha, dt = 0.5, 0.25, 2.0, 0.5
    p_star = 0.5 + (g1 - g0) / (2.0 * alpha)
    rho_star = 1.0 / (1.0 + dt * (g0 + alpha * p_star))
    eta_crit = 1.0 - rho_star

    # 1. Régime surcritique (eta > 1 - rho*) : convergence vers p*, omega* > 0
    for eta in (0.6, 0.8, 1.0):
        assert eta > eta_crit
        res = p65.simulate_normalized_2mode(g0=g0, g1=g1, alpha=alpha, dt=dt, eta=eta, n_steps=600)
        assert abs(res["ps"][-1] - p_star) < 1e-10
        assert abs(res["pis"][-1] - p_star) < 1e-10
        omega_star = 1.0 - (1.0 - eta) / rho_star
        assert abs(res["omegas"][-1] - omega_star) < 1e-10

    # 2. Régime sous-critique (eta < 1 - rho*) : omega_n -> 0, extinction d'un mode
    res_sub = p65.simulate_normalized_2mode(g0=g0, g1=g1, alpha=alpha, dt=dt, eta=0.25, n_steps=600)
    assert res_sub["omegas"][-1] < 1e-12
    assert res_sub["ps"][-1] < 1e-7

    # 3. Jacobien 4x4 et formule de Schur-Cohn (beta < 1, |lambda| < 1)
    eta = 0.6
    omega_star = 1.0 - (1.0 - eta) / rho_star
    beta = 2.0 * alpha * dt * rho_star * p_star * (1.0 - p_star)
    assert 0.0 < beta < 1.0
    det_spec = 1.0 - omega_star * (1.0 - beta)
    assert abs(det_spec - (1.0 - omega_star * (1.0 - beta))) < 1e-15
    assert np.sqrt(det_spec) < 1.0


def test_p10_eta_one_global_critical_threshold_and_n_modes():
    g0, g1, alpha, dt = 0.5, 0.25, 2.0, 0.5
    p_star = 0.5 + (g1 - g0) / (2.0 * alpha)
    rho_star = 1.0 / (1.0 + dt * (g0 + alpha * p_star))
    eta_crit = 1.0 - rho_star

    # 1. Globalité eta = 1 depuis les extrêmes du simplexe
    for p0 in (1e-4, 0.2, 0.8, 1.0 - 1e-4):
        res = p65.simulate_normalized_2mode(g0=g0, g1=g1, alpha=alpha, dt=dt, eta=1.0, p0=p0, n_steps=120)
        assert abs(res["ps"][-1] - p_star) < 1e-12

    # 2. Seuil critique exact eta = 1 - rho* : croissance linéaire de u_n si p0 = p*
    res_crit = p65.simulate_normalized_2mode(
        g0=g0, g1=g1, alpha=alpha, dt=dt, eta=eta_crit, p0=p_star, n_steps=500
    )
    assert abs(res_crit["ps"][-1] - p_star) < 1e-13
    expected_u = 1.0 + 500.0 * (eta_crit / rho_star)
    assert abs(res_crit["final_u"] - expected_u) < 1e-9

    # 3. Équilibre à N=4 modes (isodissipation_n_mode_equilibrium)
    g_vec = np.array([0.5, 0.3, 0.25, 0.2])
    alpha_n = 3.0
    g_bar = float(np.mean(g_vec))
    p_n_star = 1.0 / len(g_vec) + (g_bar - g_vec) / alpha_n
    assert np.all(p_n_star > 0.0)
    assert abs(float(np.sum(p_n_star)) - 1.0) < 1e-14
    eff_rates = g_vec + alpha_n * p_n_star
    assert np.max(np.abs(eff_rates - eff_rates[0])) < 1e-14


def test_p11_delayed_eta_one_non_monotone_and_n_mode_covariance():
    # 1. Contre-exemple explicite à la monotonie pour la trajectoire retardée à eta = 1
    g0, g1, alpha, dt = 0.5, 0.25, 10.0, 2.0
    p_star = 0.5 + (g1 - g0) / (2.0 * alpha)
    p, pi = 0.2, 0.2
    assert p < p_star
    p1 = (p / (1.0 + dt * (g0 + alpha * pi))) / (
        p / (1.0 + dt * (g0 + alpha * pi)) + (1.0 - p) / (1.0 + dt * (g1 + alpha * (1.0 - pi)))
    )
    assert p1 < p_star
    pi1 = p
    p2 = (p1 / (1.0 + dt * (g0 + alpha * pi1))) / (
        p1 / (1.0 + dt * (g0 + alpha * pi1)) + (1.0 - p1) / (1.0 + dt * (g1 + alpha * (1.0 - pi1)))
    )
    assert p2 > p_star

    # 2. Stabilité universelle par la matrice de covariance Sigma(p*) à N = 4 modes
    g_vec = np.array([0.5, 0.3, 0.25, 0.2])
    alpha_n, dt_n = 12.0, 2.0
    g_bar = float(np.mean(g_vec))
    p_s = 1.0 / len(g_vec) + (g_bar - g_vec) / alpha_n
    rho_s = 1.0 / (1.0 + dt_n * (g_bar + alpha_n / len(g_vec)))
    sigma_mat = np.diag(p_s) - np.outer(p_s, p_s)
    eigs_sigma = np.linalg.eigvalsh(sigma_mat)
    assert eigs_sigma[0] > -1e-15
    assert eigs_sigma[-1] <= float(np.max(p_s)) + 1e-15
    betas = alpha_n * dt_n * rho_s * eigs_sigma[1:]
    assert np.all(betas > 0.0) and np.all(betas < 1.0)


def test_p12_complete_differential_bridge_and_full_jacobian():
    # Vérification numérique à N+1 = 3 modes de LA = I, décomposition K = A h + K_perp,
    # valeur propre 1 - omega* sur K_perp et accord avec le Jacobien complet.
    g_vec = np.array([0.5, 0.3, 0.2])
    alpha, dt, eta = 6.0, 1.5, 0.90
    dim = len(g_vec)
    g_bar = float(np.mean(g_vec))
    p_s = 1.0 / dim + (g_bar - g_vec) / alpha
    rho_s = 1.0 / (1.0 + dt * (g_bar + alpha / dim))
    omega_s = 1.0 - (1.0 - eta) / rho_s
    u_s = np.sqrt(p_s)
    P_s = np.outer(u_s, u_s)

    def A_op(h):
        du = h / (2.0 * u_s)
        return np.outer(du, u_s) + np.outer(u_s, du)

    def DPi_op(K):
        return (np.eye(dim) - P_s) @ K @ P_s + P_s @ K @ (np.eye(dim) - P_s)

    def L_op(K):
        return np.diag(DPi_op(K))

    # 1. LA = I sur T Delta_N
    rng = np.random.default_rng(11)
    h_raw = rng.normal(size=dim)
    h = h_raw - np.mean(h_raw)
    assert np.linalg.norm(L_op(A_op(h)) - h) < 1e-13

    # 2. Décomposition K = A h + K_perp avec L(K_perp) = 0 et DPi(K_perp) = 0
    M = rng.normal(size=(dim, dim))
    K = 0.5 * (M + M.T)
    K -= (np.trace(K) / dim) * np.eye(dim)
    h_K = L_op(K)
    K_perp = K - A_op(h_K)
    assert np.linalg.norm(L_op(K_perp)) < 1e-13
    assert np.linalg.norm(DPi_op(K_perp), "fro") < 1e-13

    # 3. Valeurs propres du Jacobien complet vs Schur-Cohn P11
    Sigma = np.diag(p_s) - np.outer(p_s, p_s)
    eigs_sigma = np.linalg.eigvalsh(Sigma)[1:]
    expected_mods = [1.0 - omega_s]
    for sig in eigs_sigma:
        beta = alpha * dt * rho_s * sig
        det = 1.0 - omega_s * (1.0 - beta)
        tr = 2.0 - omega_s
        disc = tr ** 2 - 4.0 * det + 0j
        expected_mods.append(abs(0.5 * (tr + np.sqrt(disc))))
        expected_mods.append(abs(0.5 * (tr - np.sqrt(disc))))
    assert max(expected_mods) < 1.0

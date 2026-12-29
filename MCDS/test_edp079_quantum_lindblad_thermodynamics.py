"""[PISTE EXPLORATOIRE — Physique Quantique Ouverte / Lindblad] Tests ab initio."""

import numpy as np

import edp079_quantum_lindblad_thermodynamics as qlt


def test_lindblad_trace_and_hermiticity_preserved():
    rho0 = np.eye(3, dtype=complex) / 3.0
    h = qlt.trimer_hamiltonian(0.6, np.pi / 2.0, (0.0, 1.0, 1.0))
    l_op = np.zeros((3, 3), dtype=complex)
    l_op[0, 1] = 0.5
    traj = qlt.rk4_evolve_lindblad(rho0, h, [l_op], dt=0.02, n_steps=50)
    rho_f = traj[-1]
    assert np.isclose(np.trace(rho_f), 1.0, atol=1e-10)
    assert np.allclose(rho_f, rho_f.conj().T, atol=1e-10)
    vals = np.linalg.eigvalsh(rho_f).real
    assert np.all(vals >= -1e-10)


def test_open_quantum_landauer_and_qsl_predictions():
    out = qlt.run_open_quantum_tests()
    l0 = out["landauer_by_phi"][0.0]
    l_pi = out["landauer_by_phi"][np.pi]
    assert l0["surplus_irr"] > 0.0
    assert l_pi["q_diss"] > l0["q_diss"]
    assert out["qsl_times"][1.6]["t_reach"] < out["qsl_times"][0.8]["t_reach"] < out["qsl_times"][0.4]["t_reach"]
    assert out["fidelity_w_unified_mean"] > 0.75
    assert out["fidelity_w_fragmented_mean"] < 0.40
    sat = out["parametric_sat_by_loss"]
    assert sat[0.2] > sat[0.5] > sat[1.0] > sat[1.5]
    ch = out["chiral_protection"]
    assert ch["phi_pi_half_purity"] > ch["phi_0_purity"]
    assert ch["phi_pi_half_entropy"] < ch["phi_0_entropy"]

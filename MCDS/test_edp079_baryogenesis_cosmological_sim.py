"""[PISTE EXPLORATOIRE — Python / Cosmologie Primordiale] Tests du pont EDP 079 ↔ BARM."""

import numpy as np
import pytest

import edp079_baryogenesis_cosmological_sim as model


def test_primordial_a0_monotonic_and_positive():
    z = np.array([1e9, 1e10, 1e11])
    a0 = model.primordial_a0_of_z(z)
    assert np.all(a0 > 0.0)
    assert np.all(np.diff(a0) > 0.0)


def test_antimatter_finite_time_extinction_and_compression():
    sim = model.simulate_primordial_baryogenesis(n_steps=80, kappa=0.35)
    n0 = sim["extinction_step"]
    assert 0 < n0 < 80
    assert sim["e_anti"][n0] == 0.0
    assert np.all(sim["e_anti"][n0:] == 0.0)
    assert sim["e_mat"][-1] > 0.0
    assert sim["k_net"] == pytest.approx(model.ETA_B_OBS, rel=1e-12)
    assert sim["states_anti"][-1] == n0 + 1
    assert sim["states_sym"][-1] > sim["states_anti"][-1]


def test_architectural_cost_landscape_breaks_symmetry():
    b_star = model.ETA_B_OBS
    c_zero = float(model.architectural_cost_landscape(np.array([0.0]), b_star=b_star)[0])
    c_pos = float(model.architectural_cost_landscape(np.array([b_star]), b_star=b_star)[0])
    c_neg = float(model.architectural_cost_landscape(np.array([-b_star]), b_star=b_star)[0])
    assert c_pos < c_zero
    assert c_pos < c_neg


def test_generate_figure_creates_300dpi_png(tmp_path):
    out = tmp_path / "MCDS_EDP079_Baryogenesis_BARM_300dpi.png"
    res = model.generate_figure(out)
    assert out.exists()
    assert out.stat().st_size > 10_000
    assert res["sim"]["k_net"] == pytest.approx(model.ETA_B_OBS)

"""[PISTE EXPLORATOIRE — Python / Algèbre Commune] Tests Particules <-> Chimie."""

import numpy as np
import pytest

import edp079_universal_brick_algebra as model


def test_multiplet_minimum_at_triplet_and_closed_shells():
    n = np.arange(1, 7)
    costs = model.multiplet_architectural_cost(n, p=3)
    assert costs[2] == 0.0  # n = 3
    assert np.all(costs[n != 3] > 0.0)

    h = model.shell_closure_hidden_dim(np.array([2, 10, 18, 36, 54, 86]))
    assert np.all(h == 0.0)


def test_mass_ratios_and_graph_isomorphism():
    m = model.parameter_free_mass_ratios()
    assert abs(m["mu_e"]["rel_err_pct"]) < 1.0
    assert abs(m["p_e"]["rel_err_pct"]) < 0.01
    assert abs(m["tau_e"]["rel_err_pct"]) < 1.0

    iso = model.particle_chemistry_graph_isomorphism()
    assert iso["isospectral_k3"] is True
    assert iso["isospectral_star"] is True


def test_generate_figure_creates_300dpi_png(tmp_path):
    out = tmp_path / "MCDS_Universal_Brick_Algebra_300dpi.png"
    res = model.generate_figure(out)
    assert out.exists()
    assert out.stat().st_size > 10_000
    assert res["iso"]["isospectral_k3"] is True

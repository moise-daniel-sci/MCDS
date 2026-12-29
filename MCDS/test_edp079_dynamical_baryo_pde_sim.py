"""[PISTE EXPLORATOIRE — Python / EDP Couplée] Tests de la dérivation dynamique."""

import numpy as np
import pytest

import edp079_dynamical_baryo_pde_sim as model


def test_coupled_pde_separates_matter_and_kills_antimatter():
    res = model.simulate_coupled_baryo_pde()
    assert res["lambda_mat_t"].max() > 0.0
    assert res["lambda_anti_t"].max() < 0.0
    assert res["norm_plus"][-1] > 0.1
    assert res["norm_minus"][-1] < 1e-4
    assert res["eta_b_final"] == pytest.approx(6.0923e-10, rel=1e-3)


def test_generate_figure_creates_300dpi_png(tmp_path):
    out = tmp_path / "MCDS_Dynamical_Baryo_Derivation_300dpi.png"
    res = model.generate_figure(out)
    assert out.exists()
    assert out.stat().st_size > 10_000
    assert res["norm_minus"][-1] < 1e-4

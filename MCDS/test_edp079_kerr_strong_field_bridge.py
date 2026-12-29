"""[PISTE EXPLORATOIRE — Python / Pont Kerr-MCDS] Tests des 3 régimes continus."""

import numpy as np
import pytest

import edp079_kerr_strong_field_bridge as model


def test_kerr_regularized_mass_and_three_regime_hierarchy():
    assert model.kerr_regularized_mass(1.0, 0.0, 1.0) == 0.0
    res = model.compute_three_regime_profile()
    assert np.all(res["m_reg_over_M"] > 0.0)
    assert np.all(res["m_reg_over_M"] <= 1.0)
    assert np.all(res["m_reg_over_M"][res["r_over_rc"] <= 3.0] < 1.0)
    assert np.all(res["g_unified"] >= res["g_reg"])
    assert np.all(res["g_unified"] <= res["g_newton"] + np.sqrt(res["a0_0"] * res["g_newton"]))


def test_generate_figure_creates_300dpi_png(tmp_path):
    out = tmp_path / "MCDS_Kerr_To_Galactic_Bridge_300dpi.png"
    res = model.generate_figure(out)
    assert out.exists()
    assert out.stat().st_size > 10_000
    assert res["g_unified"][-1] > res["g_newton"][-1]

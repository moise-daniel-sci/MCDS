"""[PISTE EXPLORATOIRE — Python / Bayésien Écranté] Tests de l'écrantage JWST/SPARC."""

import numpy as np
import pytest

import edp079_screened_bayesian_jwst_sparc as model


def test_induration_screening_bounds_and_limits():
    g_screen = 1.13e-10
    chi_low = model.induration_screening_factor(1e-13, g_screen)
    chi_high = model.induration_screening_factor(1e-8, g_screen)
    assert 0.999 < chi_low <= 1.0
    assert 0.0 < chi_high < 0.02

    a0 = 4.0e-10
    gb = 2.0e-10
    g_eff = model.screened_effective_acceleration(gb, a0, g_screen)
    assert gb < g_eff < gb + np.sqrt(a0 * gb)


def test_screened_bayesian_improves_dramatically_over_unscreened():
    res = model.evaluate_screened_bayesian_comparison()
    assert res["chi2_screened"] < res["chi2_mcds"]
    assert res["ln_b_screened_vs_unscreened"] > 50.0
    assert np.isfinite(res["ln_b_screened_vs_mond"])
    assert res["sparc_screened_rms_dex"] < 0.06


def test_generate_figure_creates_300dpi_png(tmp_path):
    out = tmp_path / "MCDS_Screened_Bayesian_JWST_300dpi.png"
    res = model.generate_figure(out)
    assert out.exists()
    assert out.stat().st_size > 10_000
    assert res["ln_b_screened_vs_unscreened"] > 50.0


def test_active_vacuum_recalibrated_comparison_runs():
    res = model.evaluate_active_vacuum_recalibrated_comparison()
    assert 0.0 < res["mean_da_ratio"] < 1.5
    assert np.isfinite(res["chi2_active_recal"])
    assert np.isfinite(res["ln_b_active_recal_vs_mond"])

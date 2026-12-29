"""[PISTE EXPLORATOIRE — Python / Boltzmann & LISA] Tests de gel cinétique et LISA."""

import numpy as np
import pytest

import edp079_boltzmann_freeze_and_lisa_gw as model


def test_boltzmann_freeze_bounds_and_eta_b():
    res = model.solve_boltzmann_baryogenesis()
    assert 0.0 < res["f_freeze_ode"] < 1.0
    assert 0.0 < res["f_freeze_analytic"] < 1.0
    assert 5.0e-10 < res["eta_b_final"] < 7.5e-10


def test_lisa_peak_in_band_and_detectable_snr():
    lisa = model.compute_lisa_gw_forecast(k_over_h=40.0)
    assert 1e-4 <= lisa["f_peak_hz"] <= 1e-1
    assert lisa["snr_lisa"] > 10.0


def test_generate_figure_creates_300dpi_png(tmp_path):
    out = tmp_path / "MCDS_Boltzmann_Freeze_And_LISA_GW_300dpi.png"
    res = model.generate_figure(out)
    assert out.exists()
    assert out.stat().st_size > 10_000
    assert res["lisa"]["snr_lisa"] > 10.0

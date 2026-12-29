"""[PISTE EXPLORATOIRE — Python / Disques Étendus JWST] Tests des disques étendus."""

import numpy as np
import pytest

import edp079_jwst_extended_disks_forecast as model


def test_extended_disks_stay_in_unscreened_regime_and_discriminate():
    res = model.simulate_extended_lsb_jwst_disks(n_disks=30, seed=2027)
    assert np.mean(res["chi"]) > 0.85
    assert np.all(res["v_mcds_scr"] > res["v_mond"])
    assert res["snr_vs_mond"] > 5.0
    assert res["snr_vs_baryons"] > 10.0


def test_generate_figure_creates_300dpi_png(tmp_path):
    out = tmp_path / "MCDS_JWST_Extended_Disks_Forecast_300dpi.png"
    res = model.generate_figure(out)
    assert out.exists()
    assert out.stat().st_size > 10_000
    assert res["snr_vs_mond"] > 5.0

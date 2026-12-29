"""[PISTE EXPLORATOIRE — Python / Inférence Bayésienne] Tests de l'évidence bayésienne JWST/SPARC."""

import numpy as np
import pytest

import edp079_bayesian_evidence_jwst_sparc as model


def test_blind_bayesian_evidence_consistency_and_sparc():
    res = model.evaluate_blind_bayesian_evidence()
    assert np.isfinite(res["ln_z_mcds"])
    assert np.isfinite(res["ln_z_mond"])
    assert np.isfinite(res["ln_z_baryons"])
    assert res["ln_b_mcds_vs_mond"] == pytest.approx(res["ln_z_mcds"] - res["ln_z_mond"], rel=1e-12)
    assert res["ln_b_mcds_vs_baryons"] == pytest.approx(res["ln_z_mcds"] - res["ln_z_baryons"], rel=1e-12)
    assert res["sparc_rms_dex"] < 0.05


def test_gaussian_log_likelihood_exactness():
    obs = np.array([100.0, 200.0])
    sigma = np.array([10.0, 20.0])
    ll_exact = model.gaussian_log_likelihood(obs, obs, sigma)
    expected = -0.5 * (np.log(2 * np.pi * 100.0) + np.log(2 * np.pi * 400.0))
    assert ll_exact == pytest.approx(expected, rel=1e-12)


def test_generate_figure_creates_300dpi_png(tmp_path):
    out = tmp_path / "MCDS_Bayesian_Evidence_JWST_300dpi.png"
    res = model.generate_figure(out)
    assert out.exists()
    assert out.stat().st_size > 10_000
    assert np.isfinite(res["ln_b_mcds_vs_mond"])

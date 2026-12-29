"""[PISTE EXPLORATOIRE — Python / Chantier 2] Tests du bayésien conjoint multi-sondes."""

import numpy as np
import pytest

import edp079_joint_multisonde_bayesian as model


def test_joint_multisonde_bayesian_prefers_screened_mcds():
    res = model.evaluate_joint_multisonde_bayesian()
    assert res["ln_b_joint_scr_vs_unscr"] > 50.0
    assert res["ln_b_joint_scr_vs_mond"] > 0.0
    assert res["sparc_screened"]["rms_dex"] < 0.08
    assert res["jwst_screened"]["chi2_screened"] < res["jwst_screened"]["chi2_mond_ref"]


def test_generate_figure_creates_300dpi_png(tmp_path):
    out = tmp_path / "MCDS_Joint_Multisonde_Bayesian_300dpi.png"
    res = model.generate_figure(out)
    assert out.exists()
    assert out.stat().st_size > 10_000
    assert np.isfinite(res["ln_z_joint_scr"])

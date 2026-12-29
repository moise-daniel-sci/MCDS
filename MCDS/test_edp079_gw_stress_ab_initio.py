"""[PISTE EXPLORATOIRE — Python / Chantier 1] Tests du tenseur Π_ij^TT ab initio."""

import edp079_gw_stress_ab_initio as model


def test_ab_initio_gw_stress_satisfies_all_bounds_and_lisa_snr():
    res = model.check_multiband_constraints(alpha_vac=0.22, k_over_h=40.0, v_w=0.85)
    assert 0.0 < res["omega_peak_h2"] < 1e-8
    assert res["bbn_ok"] is True
    assert res["pta_ok"] is True
    assert res["lvk_ok"] is True
    assert res["lisa_detectable"] is True
    assert res["snr_lisa"] > 10.0


def test_generate_figure_creates_300dpi_png(tmp_path):
    out = tmp_path / "MCDS_GW_AbInitio_Stress_And_Constraints_300dpi.png"
    res = model.generate_figure(out)
    assert out.exists()
    assert out.stat().st_size > 10_000
    assert res["bbn_ok"] is True

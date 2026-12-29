"""[PISTE EXPLORATOIRE — Python / Cascade Matière-Chimie] Tests des 5 paliers."""

import pytest

import edp079_matter_assembly_cascade as model


def test_full_matter_assembly_cascade_values():
    res = model.run_full_matter_cascade()
    assert res["ew"]["eta_b"] == pytest.approx(6.0923e-10, rel=1e-2)
    assert res["e_proton_mev"] == pytest.approx(938.27, rel=1e-3)
    assert 0.23 < res["bbn"]["y_p"] < 0.26
    assert 2.0e-5 < res["bbn"]["d_over_h"] < 3.0e-5
    assert res["chiral"]["ee_initial"] == pytest.approx(0.0, abs=1e-12)
    assert res["chiral"]["ee_final"] > 0.99
    assert res["chiral"]["D"][-1] == 0.0


def test_generate_figure_creates_300dpi_png(tmp_path):
    out = tmp_path / "MCDS_Matter_Assembly_Cascade_300dpi.png"
    res = model.generate_figure(out)
    assert out.exists()
    assert out.stat().st_size > 10_000
    assert len(res["stages"]) == 5

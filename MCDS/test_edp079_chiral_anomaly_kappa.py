"""[PISTE EXPLORATOIRE ? Python / Anomalie Chirale] Tests du signe de kappa."""

import edp079_chiral_anomaly_kappa as model


def test_jarlskog_fixes_positive_kappa_and_selects_matter():
    assert model.derived_kappa(1.0, model.ALPHA_W, 0.0, 1.0) == 0.0
    assert model.derived_kappa(1.0, model.ALPHA_W, model.J_CP_PDG, 0.0) == 0.0
    res = model.evaluate_chiral_selection()
    assert res["kappa_pos"] > 0.0
    assert res["kappa_neg"] < 0.0
    assert res["matter_selected"] is True


def test_generate_figure_creates_300dpi_png(tmp_path):
    out = tmp_path / "MCDS_Chiral_Anomaly_Kappa_300dpi.png"
    res = model.generate_figure(out)
    assert out.exists()
    assert out.stat().st_size > 10_000
    assert res["matter_selected"] is True

"""[PISTE EXPLORATOIRE — Python / Loi Inter-Régimes] Tests des fermetures."""

import edp079_inter_regime_closures as model


def test_nuclear_magic_numbers_and_regime_chain():
    res = model.compute_inter_regime_chain()
    assert res["magic_numbers"] == [2, 8, 20, 28, 50, 82, 126]
    assert len(res["regimes"]) == 4


def test_generate_figure_creates_300dpi_png(tmp_path):
    out = tmp_path / "MCDS_Inter_Regime_Closures_300dpi.png"
    res = model.generate_figure(out)
    assert out.exists()
    assert out.stat().st_size > 10_000
    assert res["magic_numbers"] == [2, 8, 20, 28, 50, 82, 126]

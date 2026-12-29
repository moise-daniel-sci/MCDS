"""[PISTE EXPLORATOIRE — Python / Ordre Fonctionnel] Tests des 24 permutations BARM."""

import pytest

import edp079_baryogenesis_functional_order as model


def test_only_canonical_permutation_produces_baryogenesis():
    perms = model.evaluate_all_24_permutations()
    assert len(perms) == 24
    nonzero = [r for r in perms if r["eta_b"] > 0.0]
    assert len(nonzero) == 1
    assert nonzero[0]["perm"] == (1, 2, 3, 4)
    assert nonzero[0]["eta_b"] == pytest.approx(6.0923e-10, rel=1e-3)
    assert nonzero[0]["anti_extinct"] is True
    assert nonzero[0]["is_frozen"] is True
    for r in perms:
        if r["perm"] != (1, 2, 3, 4):
            assert r["eta_b"] == 0.0


def test_generate_figure_creates_300dpi_png(tmp_path):
    out = tmp_path / "MCDS_Baryogenesis_Functional_Order_300dpi.png"
    res = model.generate_figure(out)
    assert out.exists()
    assert out.stat().st_size > 10_000
    assert res["nonzero_count"] == 1

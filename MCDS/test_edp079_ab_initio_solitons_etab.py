"""[PISTE EXPLORATOIRE — Python / Ab Initio] Tests des solitons topologiques et de η_B."""

import numpy as np
import pytest

import edp079_ab_initio_solitons_etab as model


def test_topological_soliton_energy_and_stability():
    sol0 = model.solve_topological_soliton_profile(q_top=0, ell_uv=0.5)
    sol1 = model.solve_topological_soliton_profile(q_top=1, ell_uv=0.5)
    assert sol0["energy"] == pytest.approx(0.0, abs=1e-12)
    assert sol1["energy"] > 10.0
    assert sol1["stable"] is True
    assert sol1["hessian_min_delta_e"] > 0.0


def test_ab_initio_eta_b_matches_planck_order_and_zero_limit():
    assert model.ab_initio_eta_b(0.0, 1e-3, 106.75) == 0.0
    ew = model.ew_ab_initio_parameters()
    assert 5.0e-10 < ew["eta_b"] < 7.5e-10


def test_generate_figure_creates_300dpi_png(tmp_path):
    out = tmp_path / "MCDS_AbInitio_Soliton_EtaB_300dpi.png"
    res = model.generate_figure(out)
    assert out.exists()
    assert out.stat().st_size > 10_000
    assert res["soliton_1"]["stable"] is True

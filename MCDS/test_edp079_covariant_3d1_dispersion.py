"""[PISTE EXPLORATOIRE — Python 3D+1] Tests de la relation de dispersion 3D+1 covariante."""

import numpy as np
import pytest

import edp079_covariant_3d1_dispersion as model


def test_lorentz_invariance_of_principal_symbol():
    rng = np.random.default_rng(42)
    lam = model.lorentz_boost_x(0.65)
    for _ in range(10):
        k4 = rng.normal(size=4)
        k4_boosted = lam @ k4
        assert model.lorentz_dot(k4_boosted, k4_boosted) == pytest.approx(
            model.lorentz_dot(k4, k4), rel=1e-12, abs=1e-12
        )
        assert model.principal_symbol(1.7, k4_boosted) == pytest.approx(
            model.principal_symbol(1.7, k4), rel=1e-12, abs=1e-12
        )


def test_radiative_transparency_on_light_cone():
    u_flow = np.array([1.25, 0.75, 0.0, 0.0])  # γ=1.25, β=0.6
    for k_vec in ([1.0, 0.0, 0.0], [0.3, 0.4, 0.5], [2.0, -1.0, 2.0]):
        km = float(np.linalg.norm(k_vec))
        k4 = np.array([km, *k_vec], dtype=float)
        assert model.principal_symbol(0.8, k4) == pytest.approx(0.0, abs=1e-13)
        assert model.dissipative_symbol(0.5, u_flow, k4) == pytest.approx(0.0, abs=1e-13)


def test_dispersion_branches_and_ghost_freedom():
    params = model.Covariant3D1Params(ell_uv=0.5, tau_rel=0.3, v_flow=0.0)
    k_vals = np.linspace(0.0, 2.0, 50)
    res = model.solve_dispersion_3d1(k_vals, params)

    # Branche du cône de lumière : ω = |k| sans partie imaginaire
    np.testing.assert_allclose(res["acoustic_pos"].real, k_vals, atol=1e-12)
    np.testing.assert_allclose(res["acoustic_pos"].imag, 0.0, atol=1e-12)

    # Branche Lee-Wick au repos du fluide : solution analytique exacte
    gamma_d = params.tau_rel / (2.0 * params.ell_uv ** 2)
    expected_re = np.sqrt(k_vals ** 2 + 1.0 / params.ell_uv ** 2 - gamma_d ** 2)
    np.testing.assert_allclose(res["lee_wick_pos"].real, expected_re, rtol=1e-11)
    np.testing.assert_allclose(res["lee_wick_pos"].imag, -gamma_d, rtol=1e-11)

    # Aucun fantôme instable sous la coupure, même avec un flux en mouvement
    for v_flow in (0.0, 0.4, -0.7):
        check = model.check_no_ghosts_under_cutoff(
            model.Covariant3D1Params(ell_uv=0.5, tau_rel=0.3, v_flow=v_flow)
        )
        assert check["ghost_free"] is True
        assert check["max_imag"] <= 1e-11


def test_regularized_static_potential_3d():
    ell_uv = 0.25
    r = np.array([0.0, 1e-9, 1.0, 50.0])
    phi = model.regularized_static_potential_3d(r, ell_uv)
    assert phi[0] == pytest.approx(1.0 / ell_uv)
    assert phi[1] == pytest.approx(1.0 / ell_uv, rel=1e-7)
    assert phi[-1] == pytest.approx(1.0 / r[-1], rel=1e-12)


def test_generate_figure_creates_300dpi_png(tmp_path):
    out = tmp_path / "MCDS_Covariant_3D1_Dispersion_300dpi.png"
    info = model.generate_figure(out, params=model.Covariant3D1Params())
    assert info["ghost_free"] is True
    assert out.exists()
    assert out.stat().st_size > 10_000

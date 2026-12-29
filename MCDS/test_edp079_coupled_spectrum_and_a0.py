"""[PISTE EXPLORATOIRE — Python] Tests de la dérivation de a₀ et du spectre couplé."""

import numpy as np
import pytest

import edp079_coupled_spectrum_and_a0 as model


def test_derived_a0_range_and_sparc_rar_agreement():
    res = model.compare_derived_a0_to_sparc(67.4, 73.0)
    assert 1.0e-10 < res["a0_low"] < res["a0_high"] < 1.2e-10
    assert res["rms_dex_low"] < 0.05
    assert res["rms_dex_high"] < 0.05


def test_coupled_galerkin_spectrum_deviates_from_free_proxy():
    free = model.solve_coupled_galerkin_spectrum(n_modes=6, c_tilde=0.0, kappa=0.0)
    np.testing.assert_allclose(free["omega_coupled"], free["omega_free"], rtol=1e-10)

    coupled = model.solve_coupled_galerkin_spectrum(n_modes=6, c_tilde=15.0, kappa=5.0)
    assert coupled["omega_coupled"][0] > coupled["omega_free"][0]
    assert np.all(np.diff(coupled["omega_coupled"]) > 0.0)
    # Le rapport couplé ω_k / ω_0 dévie du rapport libre (y_k / y_0)^2
    ratio_coupled = coupled["omega_coupled"][1:] / coupled["omega_coupled"][0]
    ratio_free = coupled["omega_free"][1:] / coupled["omega_free"][0]
    assert np.all(ratio_coupled < ratio_free)


def test_convective_symmetry_breaking_exact():
    k = np.linspace(0.1, 3.0, 20)
    kappa = 0.75
    diff = model.coupled_plane_wave_omega(k, kappa, 0.4, 0.3) - model.coupled_plane_wave_omega(
        -k, kappa, 0.4, 0.3
    )
    np.testing.assert_allclose(diff, 2.0 * kappa * k, rtol=1e-12, atol=1e-12)


def test_generate_figure_creates_300dpi_png(tmp_path):
    out = tmp_path / "MCDS_Analytical_A0_Coupled_Spectrum_300dpi.png"
    res = model.generate_figure(out)
    assert out.exists()
    assert out.stat().st_size > 10_000
    assert "a0" in res and "spectrum" in res

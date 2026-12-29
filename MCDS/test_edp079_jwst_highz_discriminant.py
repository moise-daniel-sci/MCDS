"""[PISTE EXPLORATOIRE — Python / Benchmark JWST] Tests du benchmark JWST discriminant."""

import numpy as np
import pytest

import edp079_jwst_highz_discriminant as model


def test_a0_of_z_monotonic_and_btfr_shift():
    z = np.array([0.0, 1.0, 2.5, 4.0])
    a0_vals = model.a0_of_z(z)
    assert np.all(np.diff(a0_vals) > 0.0)
    v_vals = model.btfr_asymptotic_velocity_kms(1e10, a0_vals)
    np.testing.assert_allclose((v_vals / v_vals[0]) ** 4, model.hubble_e(z), rtol=1e-12)


def test_circular_velocity_hierarchy_at_high_z():
    r = np.linspace(1.0, 15.0, 40)
    a0_0 = float(model.a0_of_z(0.0))
    a0_25 = float(model.a0_of_z(2.5))
    v_bar = model.exponential_disk_vbar_kms(r, 1e10, 2.5)
    v_mond = model.rar_circular_velocity_kms(r, 1e10, 2.5, a0_0)
    v_mcds = model.rar_circular_velocity_kms(r, 1e10, 2.5, a0_25)
    assert np.all(v_mcds > v_mond)
    assert np.all(v_mond > v_bar)


def test_jwst_40_galaxy_sample_discriminates_mcds_from_mond():
    jwst = model.simulate_jwst_sample(n_galaxies=40, seed=2026)
    assert jwst["z"].shape == (40,)
    assert np.all((jwst["z"] >= 1.5) & (jwst["z"] <= 3.5))
    assert np.all(jwst["v_mcds_kms"] > jwst["v_mond_kms"])
    assert jwst["discriminant_sigma"] > 5.0


def test_generate_figure_creates_300dpi_png(tmp_path):
    out = tmp_path / "MCDS_JWST_HighZ_Discriminant_300dpi.png"
    res = model.generate_figure(out)
    assert out.exists()
    assert out.stat().st_size > 10_000
    assert res["btfr_ratio_25"] > 3.0

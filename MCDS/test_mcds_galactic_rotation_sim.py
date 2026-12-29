"""[PISTE EXPLORATOIRE — MODÉLISATION COSMOLOGIQUE] tests of numerical invariants."""

import numpy as np
import pytest

import mcds_galactic_rotation_sim as model


def test_sparc_interpolation_limits_and_invalid_inputs():
    a0 = model.A0_M_S2
    gbar = a0 * np.array([1e-12, 1.0, 1e4])
    rar = model.sparc_rar_acceleration(gbar, a0)
    assert rar[0] / np.sqrt(a0 * gbar[0]) == pytest.approx(1.0, rel=1e-6)
    assert rar[1] == pytest.approx(a0 / (1 - np.exp(-1)))
    assert rar[-1] / gbar[-1] == pytest.approx(1.0)
    for bad in (0.0, -1.0, np.nan, np.inf):
        with pytest.raises(ValueError):
            model.sparc_rar_acceleration(bad)
    with pytest.raises(ValueError):
        model.sparc_rar_acceleration(a0, 0)


def test_rar_galaxy_sample_and_residual_metrics():
    study = model.rar_study()
    masses = study["mass_msun"]
    scales = study["disk_scale_kpc"]
    gbar = study["gbar_m_s2"]
    gobs = study["gobs_m_s2"]
    residual = study["residual_dex"]
    assert gbar.shape == gobs.shape == residual.shape == (20, 200)
    assert np.unique(masses).size == np.unique(scales).size == 20
    assert masses[[0, -1]] == pytest.approx([1e7, 1e11])
    assert [min(scales), max(scales)] == pytest.approx([0.5, 5.0])
    np.testing.assert_allclose(gobs, gbar + np.sqrt(model.A0_M_S2 * gbar),
                               rtol=2e-15)
    expected = np.log10(gobs / model.sparc_rar_acceleration(gbar))
    np.testing.assert_allclose(residual, expected)
    assert study["sigma_rar_dex"] == pytest.approx(np.std(expected))
    assert study["rms_residual_dex"] == pytest.approx(np.sqrt(np.mean(expected**2)))
    assert study["max_abs_sample_residual_dex"] == pytest.approx(np.max(np.abs(expected)))
    assert study["sigma_rar_dex"] < 0.1
    assert np.max(np.std(residual, axis=1)) < 0.1
    assert study["max_curve_difference_dex"] >= study["max_abs_sample_residual_dex"]
    dense = np.geomspace(np.min(gbar), np.max(gbar), 10000)
    curve_residual = np.log10(
        (dense + np.sqrt(model.A0_M_S2 * dense)) / model.sparc_rar_acceleration(dense)
    )
    assert study["max_curve_difference_dex"] == pytest.approx(
        np.max(np.abs(curve_residual)), abs=1e-7
    )


def test_zero_vacuum_coupling_is_exactly_newtonian():
    radius = np.linspace(0.0, 50.0, 200)
    parameters = model.RadialModel(kappa=0.0)
    profile = model.solve_radial_equilibrium(radius, 5e10, 1.0, parameters)
    expected = np.sqrt(model.exponential_disk_v2_kms2(radius, 5e10, 3.0))
    np.testing.assert_array_equal(profile["circular_velocity_kms"], expected)
    assert np.count_nonzero(profile["field_u"]) == 0
    assert profile["spectral_dimension"] is None


def test_center_is_regular_and_all_profiles_are_finite():
    radius = np.array([0.0, 1e-8, 0.1, 1.0, 50.0])
    profile = model.solve_radial_equilibrium(radius, 1e11, 1.0)
    for key in (
        "field_u",
        "energy_density_proxy",
        "newtonian_v2_kms2",
        "active_acceleration_kms2_per_kpc",
        "circular_velocity_kms",
    ):
        assert np.all(np.isfinite(profile[key]))
    assert profile["circular_velocity_kms"][0] == 0.0
    assert profile["field_u"][0] == 0.0
    assert profile["energy_density_proxy"][0] == 0.0


def test_critical_window_has_a_flat_outer_rotation_curve_and_finite_d_eff():
    radius = np.linspace(0.0, 50.0, 700)
    profile = model.solve_radial_equilibrium(radius, 5e10, 1.0)
    diagnostics = model.plateau_diagnostics(profile)
    outside = model.plateau_diagnostics(
        model.solve_radial_equilibrium(radius, 5e10, 100.0)
    )
    assert abs(diagnostics["log_slope_15_50"]) < 0.2
    assert abs(diagnostics["log_slope_15_50"]) < abs(outside["log_slope_15_50"])
    assert diagnostics["v_flat_kms"] > 0.0
    assert 1.0 <= profile["spectral_dimension"] <= radius.size


def test_finite_radius_fit_is_distinguished_from_the_asymptotic_balance():
    radius = np.linspace(0.0, 50.0, 400)
    masses = np.asarray(model.DEFAULT_BARYON_MASSES_MSUN)
    finite_speeds = []
    asymptotic_speeds = []
    for mass in masses:
        profile = model.solve_radial_equilibrium(radius, mass, 1.0)
        finite_speeds.append(model.plateau_diagnostics(profile)["v_flat_kms"])
        asymptotic_speeds.append(profile["asymptotic_v_flat_kms"])
    finite_fit = model.fit_tully_fisher(masses, np.asarray(finite_speeds))
    asymptotic_fit = model.fit_tully_fisher(masses, np.asarray(asymptotic_speeds))
    assert abs(finite_fit["log_slope"] - 0.25) > 0.01
    assert finite_fit["r_squared"] > 0.99
    assert asymptotic_fit["log_slope"] == pytest.approx(0.25, abs=1e-12)
    assert asymptotic_fit["r_squared"] == pytest.approx(1.0)


def test_quartic_balance_has_no_mass_fit_parameter():
    parameters = model.RadialModel()
    masses = np.asarray(model.DEFAULT_BARYON_MASSES_MSUN)
    speeds = np.asarray([
        model.quartic_balance_vflat_kms(mass, 1.0, parameters)
        for mass in masses
    ])
    fit = model.fit_tully_fisher(masses, speeds)
    profiles = [
        model.solve_radial_equilibrium(np.linspace(0.0, 3.0, 16), mass, 1.0, parameters)
        for mass in masses
    ]
    for mass, profile, speed in zip(masses, profiles, speeds):
        alpha = profile["quartic_balance_alpha"]
        beta = profile["quartic_balance_beta"]
        assert alpha * speed**4 == pytest.approx(beta * mass, rel=1e-12)
    assert fit["log_slope"] == pytest.approx(0.25, abs=1e-12)
    assert fit["r_squared"] == pytest.approx(1.0)


def test_finite_radius_mass_exponent_converges_toward_one_quarter():
    convergence = model.tully_fisher_convergence(samples=80)
    errors = [row["absolute_slope_error"] for row in convergence]
    assert all(later < earlier for earlier, later in zip(errors, errors[1:]))
    assert convergence[-1]["log_slope"] == pytest.approx(0.25, abs=0.002)


def test_window_thresholds_are_half_maxima():
    lower, upper = model.critical_viscosity_window()
    assert model.dispersive_window_gain(1.0) == 1.0
    assert model.dispersive_window_gain(lower) == pytest.approx(0.5)
    assert model.dispersive_window_gain(upper) == pytest.approx(0.5)


def test_normalized_amplitude_half_power_and_existing_gain():
    lower, upper = model.critical_viscosity_window()
    nu = np.array([0.0, lower, 1.0, upper, 1e4])
    amplitude = model.normalized_window_amplitude(nu)
    np.testing.assert_allclose(amplitude**2, model.dispersive_window_gain(nu))
    assert amplitude[1] == pytest.approx(1 / np.sqrt(2))
    assert amplitude[2] == pytest.approx(1)
    assert amplitude[3] == pytest.approx(1 / np.sqrt(2))
    assert amplitude[-1] < 2 / nu[-1]


def test_scale_selection_solar_and_infrared_limits():
    earth_g = model.SOLAR_GM_M3_S2 / model.AU_METERS**2
    oort_g = earth_g / 1e8
    nu, active, ratio = model.scale_selected_response(
        np.array([0.0, 1e-8 * model.A0_M_S2, oort_g, earth_g]), model.A0_M_S2
    )
    assert nu[-1] == pytest.approx(7.0e3, rel=0.01)
    assert ratio[-1] < 1e-4
    assert ratio[-1] > 0
    assert model.critical_viscosity_window()[0] < nu[-2] < model.critical_viscosity_window()[1]
    np.testing.assert_allclose(active, ratio * np.array(
        [0.0, 1e-8 * model.A0_M_S2, oort_g, earth_g]
    ))
    assert ratio[0] == pytest.approx(2)
    assert ratio[1] == pytest.approx(2, rel=1e-7)
    with pytest.raises(ValueError):
        model.scale_selected_response(-1.0, model.A0_M_S2)


def test_scale_selected_radial_mode_does_not_claim_asymptotic_plateau():
    radius = np.array([0.0, 5.0, 50.0, 1000.0, 10000.0])
    profile = model.solve_radial_equilibrium(radius, 5e10, None)
    gbar = profile["baryon_acceleration_kms2_per_kpc"]
    nu, active, _ = model.scale_selected_response(gbar, model.A0_KMS2_PER_KPC)
    np.testing.assert_allclose(profile["active_acceleration_kms2_per_kpc"], active)
    np.testing.assert_allclose(profile["window_gain"], model.normalized_window_amplitude(nu))
    assert profile["circular_velocity_kms"][-1] < profile["circular_velocity_kms"][-2]
    assert profile["asymptotic_v_flat_kms"] == 0
    assert active[-1] / gbar[-1] == pytest.approx(2.0, rel=1e-4)


def test_point_mass_threshold_and_upper_window_transition():
    radius = 1.0
    expected = ((np.sqrt(2) - 1)**2 * model.A0_KMS2_PER_KPC * radius**2
                / model.G_KPC_KMS2_PER_MSUN)
    mcrit = model.point_mass_threshold_study(np.array([1e6]), radius)["critical_mass_msun"]
    assert mcrit == pytest.approx(expected)
    masses = mcrit * np.array([0.99, 1.0, 1.01])
    study = model.point_mass_threshold_study(masses, radius)
    threshold = 1 / np.sqrt(2)
    assert study["window_amplitude"][0] < threshold
    assert study["window_amplitude"][1] == pytest.approx(threshold)
    assert study["window_amplitude"][2] > threshold
    upper = study["upper_mass_msun"]
    above = model.point_mass_threshold_study(np.array([upper * 1.01]), radius)
    assert above["window_amplitude"][0] < threshold
    assert model.point_mass_threshold_study(np.array([1e6]), 0.5)["critical_mass_msun"] == pytest.approx(mcrit / 4)


def test_point_mass_dwarfs_retain_relative_amplification():
    dwarf = model.point_mass_threshold_study(np.array([1e6]), 0.5)
    spiral = model.point_mass_threshold_study(np.array([1e11]), 10.0)
    assert dwarf["nu_eff"][0] < model.critical_viscosity_window()[0]
    assert dwarf["apparent_mass_ratio"][0] == pytest.approx(3.0, rel=0.005)
    assert dwarf["apparent_mass_ratio"][0] > spiral["apparent_mass_ratio"][0]
    with pytest.raises(ValueError):
        model.point_mass_threshold_study(np.array([0.0]), 1.0)
    with pytest.raises(ValueError):
        model.point_mass_threshold_study(np.array([1e6]), 0.0)


def test_local_acceleration_law_and_large_radius_quartic_limit():
    radius = np.array([0.0, 5.0, 12.0, 20.0, 1000.0])
    parameters = model.RadialModel(kappa=0.6, induration_coefficient=4.0)
    mass = 5e10
    profile = model.solve_radial_equilibrium(radius, mass, 1.0, parameters,
                                             ring_mass_msun=5e9)
    a0 = parameters.a0_m_s2 * model.KPC_METERS / 1e6
    gbar = profile["baryon_acceleration_kms2_per_kpc"]
    expected = 0.6 * np.sqrt(a0 * gbar)
    np.testing.assert_allclose(profile["active_acceleration_kms2_per_kpc"], expected)
    np.testing.assert_allclose(
        profile["circular_velocity_kms"]**2, radius * (gbar + expected),
        atol=1e-10,
    )
    asymptotic_fourth = 0.6**2 * model.G_KPC_KMS2_PER_MSUN * mass * a0
    assert profile["active_velocity_kms"][-1]**4 == pytest.approx(
        asymptotic_fourth, rel=1e-4
    )
    assert profile["asymptotic_v_flat_kms"]**4 == pytest.approx(
        asymptotic_fourth, rel=1e-12
    )
    with pytest.raises(ValueError):
        model.RadialModel(kappa=1.01)


def test_ring_mass_redistribution_has_local_response_and_window_extinction():
    inside = model.renzo_ring_study(1.0)
    outside = model.renzo_ring_study(100.0)
    zero = model.renzo_ring_study(0.0)
    for result in (inside, outside):
        assert np.min(result["delta_baryon_v2_kms2"]) < -100
        assert np.max(result["delta_baryon_v2_kms2"]) > 100
        assert result["total_peak_abs_velocity_kms"] > 1
    assert inside["acceleration_correlation"] > 0.98
    assert inside["active_velocity_at_12_kms"] < -2.0
    assert inside["active_peak_abs_velocity_kms"] > 10
    np.testing.assert_allclose(
        outside["delta_active_acceleration_kms2_per_kpc"],
        outside["window_gain"] * inside["delta_active_acceleration_kms2_per_kpc"],
        atol=1e-11,
    )
    np.testing.assert_allclose(
        outside["delta_active_velocity_kms"],
        np.sqrt(outside["window_gain"]) * inside["delta_active_velocity_kms"],
        atol=1e-11,
    )
    np.testing.assert_array_equal(zero["delta_active_velocity_kms"], 0.0)
    assert zero["acceleration_correlation"] is None


def test_ring_gravity_zero_mass_and_softened_centre():
    radius = np.array([0.0, 5.0, 12.0, 20.0])
    np.testing.assert_array_equal(model.gaussian_ring_v2_kms2(radius, 0), 0.0)
    result = model.gaussian_ring_v2_kms2(radius, 5e9)
    assert result[0] == 0
    assert np.all(np.isfinite(result))
    assert result[1] < 0 < result[-1]
    with pytest.raises(ValueError):
        model.solve_radial_equilibrium(np.linspace(0, 20, 20), 5e10, 1, ring_mass_msun=5e10)
    with pytest.raises(ValueError, match="outward"):
        model.solve_radial_equilibrium(np.linspace(1, 20, 40), 5e10, 1,
                                       ring_mass_msun=4.9e10)

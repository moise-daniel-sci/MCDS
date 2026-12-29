"""[PISTE EXPLORATOIRE — MODÉLISATION COSMOLOGIQUE] Early-growth tests."""

import numpy as np
import pytest

import mcds_jwst_early_growth_sim as model
from mcds_galactic_rotation_sim import dispersive_window_gain


def test_background_age_and_reference_never_reach_the_proxy_by_z6():
    z = np.array([1100.0, 15.0, 12.0, 8.0, 7.0, 6.0])
    age = model.cosmic_age_myr(z)
    assert np.all(np.diff(age) > 0)
    assert age[0] == pytest.approx(0.366, abs=0.003)
    assert age[1] == pytest.approx(267.5, abs=1.0)
    assert age[2] == pytest.approx(365.7, abs=1.0)
    reference = model.linear_reference(z)
    np.testing.assert_allclose(reference, 1e-4 * 1101 / (1 + z))
    assert reference[-1] == pytest.approx(0.01572857142857143)
    assert np.max(reference) < model.GrowthParameters().structure_threshold


def test_active_solution_starts_at_seed_and_saturates():
    study = model.growth_study(1.0)
    delta = study["active_delta"]
    assert delta[0] == pytest.approx(1e-4)
    assert np.all(np.diff(delta) >= 0)
    assert delta[-1] == pytest.approx(2.0, abs=1e-7)
    assert study["crossing_redshift"] == pytest.approx(13.3875, abs=0.001)
    assert study["crossing_age_myr"] == pytest.approx(313.901, abs=0.01)
    assert model.active_amplitude(study["crossing_redshift"], 1.0) == pytest.approx(1.0)
    assert study["reference_crossing_age_myr"] is None
    assert study["time_advantage_myr"] is None
    assert study["conditional_advantage_lower_bound_myr"] == pytest.approx(612.887, abs=0.01)


def test_analytic_solution_satisfies_the_specified_quartic_ode():
    parameters = model.GrowthParameters()
    nu, z, step = 0.7, 12.0, 0.0001
    t_before = model.cosmic_age_myr(z + step)
    t_after = model.cosmic_age_myr(z - step)
    numerical_rate = (
        model.active_amplitude(z - step, nu, parameters)
        - model.active_amplitude(z + step, nu, parameters)
    ) / (t_after - t_before)
    delta = model.active_amplitude(z, nu, parameters)
    hubble = model.H0_PER_MYR * np.sqrt(
        model.OMEGA_R * (1 + z)**4 + model.OMEGA_M * (1 + z)**3 + model.OMEGA_LAMBDA
    )
    expected = (hubble + parameters.transfer_rate_per_myr * dispersive_window_gain(nu))
    expected *= delta * (1 - (delta / parameters.saturation)**2)
    assert numerical_rate == pytest.approx(expected, rel=1e-8)


def test_censored_crossings_and_nonzero_window_tails():
    assert model.crossing_redshift(0.0) is None
    assert model.crossing_redshift(0.1) is None
    assert model.crossing_redshift(5.0) is None
    assert model.crossing_redshift(3.0) is not None
    zero_rate = model.GrowthParameters(transfer_rate_per_myr=0)
    assert model.active_amplitude(6.0, 0.0, zero_rate) == pytest.approx(
        model.active_amplitude(6.0, 1.0, zero_rate)
    )
    assert model.active_amplitude(6.0, 0.0, zero_rate) < model.linear_reference(6.0)


def test_actual_advantage_is_computed_when_both_cross_in_range():
    parameters = model.GrowthParameters(structure_threshold=0.01)
    study = model.growth_study(1.0, parameters=parameters)
    assert study["reference_crossing_age_myr"] is not None
    assert study["crossing_age_myr"] is not None
    assert study["time_advantage_myr"] == pytest.approx(
        study["reference_crossing_age_myr"] - study["crossing_age_myr"]
    )
    assert study["time_advantage_myr"] > 0
    assert study["conditional_advantage_lower_bound_myr"] is None


def test_invalid_inputs_are_rejected():
    for z in (-1.0, np.nan, np.inf):
        with pytest.raises(ValueError):
            model.cosmic_age_myr(z)
    with pytest.raises(ValueError):
        model.active_amplitude(5.0, 1.0)
    with pytest.raises(ValueError):
        model.active_amplitude(10.0, -1.0)
    with pytest.raises(ValueError):
        model.GrowthParameters(saturation=1.0)
    with pytest.raises(ValueError):
        model.GrowthParameters(transfer_rate_per_myr=-1.0)

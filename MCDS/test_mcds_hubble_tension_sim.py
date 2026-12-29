"""[PISTE EXPLORATOIRE — MODÉLISATION COSMOLOGIQUE] Hubble toy-model tests."""

import numpy as np
import pytest

import mcds_hubble_tension_sim as model


def test_local_calibration_and_cmb_residual_are_distinct():
    parameters = model.HubbleParameters()
    result = model.expansion_history(np.array([0.0, 1100.0]), parameters)
    assert parameters.eta == pytest.approx((73.0 / 67.4)**2 - 1)
    assert result["h0_like_km_s_mpc"][0] == pytest.approx(73.0)
    assert result["nu"][1] == pytest.approx(1101.0)
    assert result["window"][1] == pytest.approx(2 * 1101 / (1 + 1101**2))
    expected_cmb = 67.4 * np.sqrt(1 + parameters.eta * result["window"][1])
    assert result["h0_like_km_s_mpc"][1] == pytest.approx(expected_cmb)
    assert result["h0_like_km_s_mpc"][1] > 67.4
    assert result["h0_like_km_s_mpc"][1] - 67.4 < 0.02


def test_hubble_history_uses_the_physical_background():
    z = np.array([0.0, 1.0, 2.0, 1100.0])
    result = model.expansion_history(z)
    e = np.sqrt(model.OMEGA_R * (1 + z)**4 + model.OMEGA_M * (1 + z)**3
                + model.OMEGA_LAMBDA)
    np.testing.assert_allclose(result["background_e"], e)
    np.testing.assert_allclose(result["physical_h_km_s_mpc"],
                               result["h0_like_km_s_mpc"] * e)
    np.testing.assert_allclose(result["physical_h_over_1_plus_z"],
                               result["physical_h_km_s_mpc"] / (1 + z))
    assert result["physical_h_km_s_mpc"][-1] > 1e6
    assert result["physical_h_over_1_plus_z"][0] == pytest.approx(73.0)


def test_window_transition_and_asymptotic_suppression():
    parameters = model.HubbleParameters()
    assert parameters.window_exit_redshift == pytest.approx(np.sqrt(2))
    z = np.array([0.0, parameters.window_exit_redshift, 100.0, 1e8])
    result = model.expansion_history(z, parameters)
    assert result["window"][0] == pytest.approx(1.0)
    assert result["window"][1] == pytest.approx(1 / np.sqrt(2))
    assert np.all(np.diff(result["window"]) < 0)
    assert result["h0_like_km_s_mpc"][-1] == pytest.approx(67.4, rel=1e-8)
    assert np.all(result["h0_like_km_s_mpc"] >= parameters.h_cmb)
    assert np.all(result["h0_like_km_s_mpc"] <= parameters.h_local)


def test_noncentral_calibration_and_zero_coupling():
    parameters = model.HubbleParameters(nu0=0.8, beta=2.0)
    result = model.expansion_history(np.array([0.0, parameters.window_exit_redshift]),
                                     parameters)
    assert result["h0_like_km_s_mpc"][0] == pytest.approx(73.0)
    assert result["window"][-1] == pytest.approx(1 / np.sqrt(2))
    no_shift = model.HubbleParameters(h_local=67.4)
    assert no_shift.eta == 0
    np.testing.assert_array_equal(
        model.expansion_history(np.array([0.0, 10.0]), no_shift)["h0_like_km_s_mpc"],
        [67.4, 67.4],
    )


def test_invalid_inputs_are_rejected():
    for z in (-1.0, np.inf, np.nan):
        with pytest.raises(ValueError):
            model.expansion_history(z)
    with pytest.raises(ValueError):
        model.HubbleParameters(h_local=60)
    with pytest.raises(ValueError):
        model.HubbleParameters(beta=0)
    with pytest.raises(ValueError):
        model.HubbleParameters(nu0=3)

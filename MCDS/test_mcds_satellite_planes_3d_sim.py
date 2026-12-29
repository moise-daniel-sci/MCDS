"""[PISTE EXPLORATOIRE — MODÉLISATION COSMOLOGIQUE] Tests du modèle jouet."""

import math

import numpy as np
import pytest
from scipy.special import lpmv

import mcds_satellite_planes_3d_sim as model
from mcds_galactic_rotation_sim import critical_viscosity_window


def test_isotropic_initial_state_and_outside_window():
    ell, order = model.angular_modes()
    assert ell.size == 24
    for nu in (0.1, *critical_viscosity_window(), 5.0):
        result = model.simulate_angular_modes(nu, samples=21)
        assert result["selected_gain"] == pytest.approx(0.0, abs=1e-12)
        np.testing.assert_allclose(result["dimension"], 24.0, atol=1e-9)
        np.testing.assert_allclose(result["axis_ratio"], 1.0, atol=1e-9)
        np.testing.assert_allclose(result["planar_fraction"], 2 / 24, atol=5e-8)


def test_selected_mode_condensation_does_not_imply_a_thin_plane():
    result = model.simulate_angular_modes(1.0)
    assert result["dimension"][0] == pytest.approx(24.0)
    assert result["planar_fraction"][-1] > 0.95
    assert 2.0 <= result["dimension"][-1] < 2 / 0.95**2
    assert result["axis_ratio"][-1] > 0.25
    assert result["axis_ratio"][-1] == pytest.approx(0.45266, abs=0.001)
    assert np.all(result["energies"] >= 0)


def test_spectral_formula_and_pure_pair_geometry():
    ell, order = model.angular_modes()
    selected = (ell == 4) & (np.abs(order) == 4)
    for p in (0.0, 0.95, 1.0):
        energies = np.where(selected, p / 2, (1 - p) / 22)
        dimension, fraction, axis_ratio = model.modal_diagnostics(energies, ell, order)
        assert dimension[0] == pytest.approx(1 / (p**2 / 2 + (1 - p)**2 / 22))
        assert fraction[0] == pytest.approx(p)
        if p == 1.0:
            assert dimension[0] == pytest.approx(2)
            assert axis_ratio[0] == pytest.approx(1 / np.sqrt(5))


def test_bandlimited_angular_cloud_has_a_finite_thickness():
    z, weights = np.polynomial.legendre.leggauss(16)
    minima = []
    for m in range(5):
        degrees = range(max(1, m), 5)
        basis = np.array([
            np.sqrt((2 * ell + 1) / 2 * math.factorial(ell - m)
                    / math.factorial(ell + m)) * lpmv(m, ell, z)
            for ell in degrees
        ])
        np.testing.assert_allclose((basis * weights) @ basis.T,
                                   np.eye(len(basis)), atol=1e-13)
        polar_moment = (basis * (weights * z**2)) @ basis.T
        minima.append(np.linalg.eigvalsh(polar_moment)[0])

    lowest_moment = min(minima)
    assert lowest_moment == pytest.approx((9 - 4 * np.sqrt(3)) / 33, abs=1e-13)
    minimum_axis_ratio = np.sqrt(lowest_moment / (1 - 2 * lowest_moment))
    assert minimum_axis_ratio == pytest.approx(2 - np.sqrt(3), abs=1e-13)
    assert minimum_axis_ratio > 0.25


def test_sampled_cloud_reproduces_analytic_second_moment():
    ell, order = model.angular_modes()
    selected = (ell == 4) & (np.abs(order) == 4)
    energies = np.where(selected, 0.5, 0.0)
    cloud = model.sample_angular_cloud(energies, ell, order, count=30000, seed=3)
    np.testing.assert_allclose(np.sum(cloud**2, axis=1), 1.0, atol=1e-12)
    empirical_ratio = np.sqrt(np.mean(cloud[:, 2]**2) / np.mean(cloud[:, 0]**2))
    assert empirical_ratio == pytest.approx(1 / np.sqrt(5), abs=0.015)


def test_transport_rotates_modal_phases_not_axisymmetric_density():
    result = model.simulate_angular_modes(1.0, samples=3)
    ell, order = result["ell"], result["order"]
    expected = -(0.02 * (ell * (ell + 1))**2 + 0.5 * order) * result["time"][-1]
    np.testing.assert_allclose(result["phase"][:, -1], expected)
    with pytest.raises(ValueError):
        model.simulate_angular_modes(-1)

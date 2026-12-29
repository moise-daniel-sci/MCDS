import unittest

import numpy as np

import edp079_reentrant_limit_cycle as model


class ReentrantTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = model.modal_data(4, order=50, dps=35)

    def test_force_and_tangent_at_background(self):
        x, weights, _, slope, curve = self.data
        q = np.zeros(4)
        np.testing.assert_array_equal(model.nonlinear_force(q, x, weights, slope, curve), q)
        _, stiffness, _, _, bending = model.matrices(*self.data)
        np.testing.assert_allclose(
            model.nonlinear_jacobian(q, x, weights, slope, curve),
            stiffness - bending, atol=1e-10)

    def test_nonlinear_jacobian_finite_difference(self):
        x, weights, _, slope, curve = self.data
        q = np.array([0.002, -0.001, 0.0005, 0.0001])
        h = 1e-6
        numerical = np.column_stack([
            (model.nonlinear_force(q + h * direction, x, weights, slope, curve)
             - model.nonlinear_force(q - h * direction, x, weights, slope, curve))
            / (2 * h) for direction in np.eye(4)])
        np.testing.assert_allclose(
            model.nonlinear_jacobian(q, x, weights, slope, curve), numerical,
            rtol=2e-6, atol=1e-7)

    def test_hermite_projection_matches_low_mode_spectrum(self):
        modal = model.matrices(*self.data)[:4]
        hermite = model.matrices(*model.hermite_reduced_data(40, 4))[:4]
        for nu in (0.01, 0.2, 3.0):
            self.assertAlmostEqual(model.spectral_abscissa(*modal, nu),
                                   model.spectral_abscissa(*hermite, nu), delta=0.01)

    def test_full_hermite_change_of_basis_preserves_spectrum(self):
        elements = 6
        full = model.matrices(*model.hermite_reduced_data(elements, 2 * (elements - 1)))[:4]
        assembled = model.hermite.assemble(elements)
        for nu in (0.01, 0.2, 3.0):
            self.assertAlmostEqual(model.spectral_abscissa(*full, nu),
                                   model.hermite.full_spectrum_rate(assembled, nu, model.KAPPA),
                                   delta=1e-6)

    def test_scan_reports_initial_instability(self):
        result = model.windows(lambda nu: 1.12345 - nu)
        self.assertFalse(result["stable_at_zero"])
        self.assertAlmostEqual(result["transitions"][0]["nu"], 1.12345)

    def test_scan_detects_crossing_exactly_on_grid(self):
        result = model.windows(lambda nu: nu - 1.0)
        self.assertAlmostEqual(result["transitions"][0]["nu"], 1.0)
        self.assertIsNone(model.windows(lambda nu: nu)["stable_at_zero"])

    def test_peak_recurrence_distinguishes_drift(self):
        times = np.linspace(0, 5, 5001)
        frequency = 137.0
        probe = np.cos(frequency*times)
        velocity = -frequency*np.sin(frequency*times)
        peaks, _ = model.find_peaks(probe)
        metric = model.peak_state_recurrence(
            times, np.vstack((probe, velocity)), probe, peaks,
            np.eye(1), np.array([[frequency**2]]))
        growth = np.exp(0.2*times)
        growing_probe = growth*probe
        growing_velocity = growth*(velocity + 0.2*probe)
        growing_peaks, _ = model.find_peaks(growing_probe)
        growing_metric = model.peak_state_recurrence(
            times, np.vstack((growing_probe, growing_velocity)), growing_probe,
            growing_peaks, np.eye(1), np.array([[frequency**2]]))
        self.assertLess(metric, 0.001)
        self.assertGreater(growing_metric, 0.008)

    def test_simulation_accepts_non_grid_duration(self):
        result = model.simulate(self.data, 0.2, 0.0023, 0.005, 1e-5)
        self.assertTrue(np.isfinite(result["tail_amplitude"]))

    def test_polynomial_ritz_continuous_residual(self):
        coarse = model.polynomial_ritz_residual(30)
        fine = model.polynomial_ritz_residual(45)
        self.assertGreater(fine["lambda_real"], 0)
        self.assertGreater(fine["residual_Hminus2_curvature_dual"], 0)
        self.assertAlmostEqual(coarse["residual_Hminus2_curvature_dual"],
                               fine["residual_Hminus2_curvature_dual"], places=12)
        self.assertLess(max(fine["ritz_test_moments"]), 1e-35)
        self.assertLess(fine["riesz_weak_check_error"], 1e-35)
        self.assertLess(fine["tangent_weak_check_error"], 1e-35)

    def test_high_mode_tail_probe_refinement(self):
        coarse = model.high_mode_tail_probe(counts=(4, 8), tail_count=4, order=80, dps=50)
        fine = model.high_mode_tail_probe(counts=(4, 8), tail_count=4, order=100, dps=60)
        self.assertLess(fine["maximum_mass_orthogonality_error"], 1e-10)
        self.assertLess(fine["maximum_bending_orthogonality_error"], 1e-9)
        self.assertAlmostEqual(fine["background_fourier_coefficient_4pi"],
                               fine["background_fourier_closed_form"], places=12)
        self.assertLess(fine["background_fourier_closed_form"], 0)
        for first, second in zip(coarse["samples"], fine["samples"]):
            self.assertAlmostEqual(first["partial_residual_dual_norm"],
                                   second["partial_residual_dual_norm"], places=9)
            self.assertAlmostEqual(first["partial_pencil_residual_dual_norm"],
                                   second["partial_pencil_residual_dual_norm"], places=9)
            self.assertAlmostEqual(first["induration_four_mode_coupling"],
                                   second["induration_four_mode_coupling"], places=9)


if __name__ == "__main__":
    unittest.main()

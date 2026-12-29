import unittest

import numpy as np
from scipy.linalg import expm, solve

import edp079_hopf_branch as hopf
import edp079_reentrant_limit_cycle as model


class HopfBranchTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = model.modal_data(4, order=50, dps=35)

    def test_batch_force_matches_original(self):
        x, weights, _, slope, curve = self.data
        samples = np.array([[0.001, -0.002, 0.0005, 0.0001],
                            [-0.002, 0.0002, 0.0003, -0.0001]])
        expected = np.array([model.nonlinear_force(q, x, weights, slope, curve)
                             for q in samples])
        np.testing.assert_allclose(hopf.force_samples(samples, x, weights, slope, curve),
                                   expected, atol=1e-12)

    def test_zero_displacement_solves_balance(self):
        coefficients = np.zeros((7, 4))
        np.testing.assert_array_equal(
            hopf.balance_residual(coefficients, 100, 0.2, self.data, 25), coefficients)

    def test_cubic_dealiasing_guard(self):
        with self.assertRaises(ValueError):
            hopf.balance_residual(np.zeros((7, 4)), 100, 0.2, self.data, 12)

    def test_balance_matches_direct_phase_equation(self):
        x, weights, _, slope, curve = self.data
        mass, _, transport, gradient, bending = model.matrices(*self.data)
        harmonics, count = 3, 25
        coefficients = np.arange(28, dtype=float).reshape(7, 4)*1e-5
        omega, nu = 140.0, 0.2
        phase = 2*np.pi*np.arange(count)/count
        angles = np.outer(phase, np.arange(1, harmonics+1))
        q = hopf.reconstruct(coefficients, phase)
        j = np.arange(1, harmonics+1)[:, None]
        dq = (-np.sin(angles) @ (j*coefficients[1:4])
              + np.cos(angles) @ (j*coefficients[4:]))
        ddq = (-np.cos(angles) @ (j*j*coefficients[1:4])
               - np.sin(angles) @ (j*j*coefficients[4:]))
        pointwise = (omega**2*ddq @ mass.T + omega*dq @ (mass+nu*gradient).T
                     + q @ (bending+model.KAPPA*transport).T
                     + hopf.force_samples(q, x, weights, slope, curve))
        modes = np.fft.rfft(pointwise, axis=0)/count
        expected = np.r_[modes[:1].real, 2*modes[1:4].real, -2*modes[1:4].imag]
        np.testing.assert_allclose(hopf.balance_residual(
            coefficients, omega, nu, self.data, count), expected, atol=1e-9)

    def test_branch_has_small_defect_and_expected_direction(self):
        result = hopf.branch(self.data, 3, [0.01, 0.02])
        first, second = result["samples"]
        self.assertGreater(first["nu"], result["linear_threshold"])
        self.assertGreater(second["nu"], first["nu"])
        self.assertLess(first["scaled_retained_residual"], 1e-9)
        self.assertLess(second["scaled_omitted_rms_relative_to_amplitude"], 1e-4)

    def test_second_crossing_branch_is_computed_independently(self):
        result = hopf.branch(self.data, 3, [0.01, 0.02], crossing="upper")
        self.assertEqual(result["crossing"], "upper")
        self.assertGreater(result["linear_threshold"], 2.4)
        self.assertLess(result["samples"][0]["scaled_retained_residual"], 1e-9)

    def test_variational_integrator_at_equilibrium(self):
        mass, stiffness, transport, gradient, _ = model.matrices(*self.data)
        n = len(mass)
        omega, nu = 140.0, 0.2
        generator = np.block([
            [np.zeros_like(mass), np.eye(n)],
            [-solve(mass, stiffness + model.KAPPA*transport, assume_a="pos"),
             -solve(mass, mass + nu*gradient, assume_a="pos")]])
        expected = np.linalg.eigvals(expm(generator * (2*np.pi/omega)))
        phase = np.argmin(np.abs(expected-1))
        diagnostic = hopf.floquet_diagnostic(np.zeros((3, n)), omega, nu, self.data)
        self.assertAlmostEqual(diagnostic["phase_multiplier_error"], abs(expected[phase]-1),
                               delta=1e-7)
        self.assertAlmostEqual(diagnostic["max_transverse_multiplier"],
                               np.max(np.abs(np.delete(expected, phase))), delta=1e-7)


if __name__ == "__main__":
    unittest.main()

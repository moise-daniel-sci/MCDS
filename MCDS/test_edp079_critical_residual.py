import unittest

import numpy as np

import edp079_critical_residual as residual
import edp079_reentrant_limit_cycle as model


class CriticalResidualTests(unittest.TestCase):
    def test_strong_residual_matches_weak_galerkin_moments(self):
        x, weights, phi, slope, curve, third, fourth, _ = residual.mode_fields_four(4, 50, 40)
        q = np.array([0.01+0.02j, -0.003j, 0.002, 0.0001])
        lam = 0.2+138j
        nu = 0.2
        values = residual.strong_residual(x, (phi, slope, curve, third, fourth), q, lam, nu)
        mass, stiffness, transport, gradient, _ = model.matrices(
            x, weights, phi, slope, curve)
        expected = (lam**2*mass + lam*(mass+nu*gradient)
                    + stiffness + model.KAPPA*transport) @ q
        np.testing.assert_allclose((phi*weights) @ values, expected, rtol=2e-10, atol=1e-8)

    def test_refined_residual_diagnostic(self):
        result = residual.diagnostic(4, 4, 70, 50)
        self.assertGreater(result["numerical_strong_residual_norm"], 0)
        self.assertLess(result["max_low_mode_moment"], 1e-6)
        self.assertLess(result["numerical_graph_norm"], result["conditional_graph_bound"])


if __name__ == "__main__":
    unittest.main()

import unittest

import numpy as np
from scipy.linalg import eigvals

import edp079_real_transport_spectrum as spectrum


class RealTransportSpectrumTests(unittest.TestCase):
    def test_additive_compound_has_pairwise_sums(self):
        matrix = np.array([[1.0, 2.0, -1.0], [3.0, -2.0, 4.0], [0.5, 1.0, 0.0]])
        eigenvalues = eigvals(matrix)
        expected = np.sort_complex(np.array([
            eigenvalues[i] + eigenvalues[j] for i in range(3) for j in range(i + 1, 3)
        ]))
        actual = np.sort_complex(eigvals(spectrum.additive_compound(matrix)))
        np.testing.assert_allclose(actual, expected, rtol=1e-12, atol=1e-12)

    def test_two_mode_crossing_and_multiprecision_refinement(self):
        _, _, mass, stiffness, transport, exact = spectrum.matrices(3, 40, 50)
        mass, stiffness, transport = (a[:2, :2] for a in (mass, stiffness, transport))
        threshold, _ = spectrum.crossings(mass, stiffness, transport)
        self.assertAlmostEqual(threshold, 6433.803918499, places=5)
        self.assertLess(spectrum.max_real(mass, stiffness, transport, threshold - 1), 0)
        self.assertGreater(spectrum.max_real(mass, stiffness, transport, threshold + 1), 0)
        kappa, omega = spectrum.refine_crossing(exact, 2, threshold, 167.44, 50)
        self.assertAlmostEqual(float(kappa), threshold, places=5)
        self.assertAlmostEqual(float(omega), 167.436717379, places=6)


if __name__ == "__main__":
    unittest.main()

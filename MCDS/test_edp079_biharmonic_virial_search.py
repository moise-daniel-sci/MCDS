import unittest

import numpy as np

import edp079_biharmonic_virial_search as search
import edp079_reentrant_limit_cycle as model


class BiharmonicVirialSearchTests(unittest.TestCase):
    def test_flux_gradient_matches_finite_difference(self):
        _, weights, _, slope, curve = model.modal_data(4, order=60, dps=40)
        z = np.array([0.3, -0.4, 0.2, 0.6])
        direction = np.array([-0.2, 0.1, 0.5, 0.3])
        _, gradient = search.virial_and_gradient(z, weights, slope, curve)
        step = 1e-6
        upper, _ = search.virial_and_gradient(z + step * direction, weights, slope, curve)
        lower, _ = search.virial_and_gradient(z - step * direction, weights, slope, curve)
        self.assertAlmostEqual((upper - lower) / (2 * step), gradient @ direction, places=7)

    def test_zero_coefficients_are_rejected(self):
        with self.assertRaises(ValueError):
            search.virial_and_gradient(np.zeros(2), np.ones(3), np.ones((2, 3)),
                                       np.ones((2, 3)))

    def test_gram_represents_half_spectral_flux(self):
        _, weights, _, slope, curve = model.modal_data(4, order=60, dps=40)
        pairs, gram = search.half_spectral_gram(weights, slope, curve)
        z = np.array([0.3, -0.4, 0.2, 0.6])
        z /= np.linalg.norm(z)
        monomials = np.array([z[i] * z[j] for i, j in pairs])
        direct, _ = search.virial_and_gradient(z, weights, slope, curve)
        np.testing.assert_allclose(gram, gram.T, atol=1e-12)
        self.assertAlmostEqual(monomials @ gram @ monomials, direct, places=8)

    def test_full_krylov_ritz_space_matches_modal_flux(self):
        _, weights, _, slope, curve = model.modal_data(4, order=60, dps=40)
        z = np.array([0.3, -0.4, 0.2, 0.6])
        direct, _ = search.virial_and_gradient(z, weights, slope, curve)
        projected = search.krylov_ritz_flux(z, weights, slope, curve, dimension=4)
        self.assertAlmostEqual(projected, direct, places=8)

    def test_rank_deficient_krylov_space_is_reported(self):
        _, weights, _, slope, curve = model.modal_data(4, order=60, dps=40)
        with self.assertRaises(search.KrylovRankError):
            search.krylov_ritz_flux(np.array([1.0, 0.0, 0.0, 0.0]), weights,
                                    slope, curve, dimension=4)


if __name__ == "__main__":
    unittest.main()

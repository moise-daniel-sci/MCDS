import copy
from fractions import Fraction as F
import json
from pathlib import Path
import unittest

import numpy as np
from numpy.polynomial.legendre import Legendre
from scipy.linalg import eigh

import edp079_virial_polynomial_certificate as certificate


class PolynomialVirialCertificateTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = Path(__file__).with_name("edp079_virial_polynomial_certificate_results.json")
        cls.witness = json.loads(path.read_text(encoding="utf-8"))

    def test_exact_witness_has_negative_normalized_flux(self):
        self.assertLess(certificate.verify_certificate(self.witness), 0)
        self.assertLess(F(self.witness["normalized_upper_bound"]), F(-4, 25))

    def test_polynomials_are_exactly_clamped(self):
        coefficients = [[F(value) for value in row]
                        for row in self.witness["basis_coefficients"]]
        for polynomial in certificate.polynomial_basis(coefficients):
            slope = certificate.derivative(polynomial)
            self.assertEqual(polynomial[0], 0)
            self.assertEqual(sum(polynomial), 0)
            self.assertEqual(slope[0], 0)
            self.assertEqual(sum(slope), 0)

    def test_tampering_is_rejected(self):
        witness = copy.deepcopy(self.witness)
        witness["basis_coefficients"][0][0] = "0"
        with self.assertRaises(ArithmeticError):
            certificate.verify_certificate(witness)

    def test_exact_forms_match_shifted_legendre_quadrature(self):
        coefficients = np.asarray(self.witness["basis_coefficients"], dtype=float)
        mass, bending, flux = certificate.polynomial_forms(coefficients.tolist())
        nodes, weights = np.polynomial.legendre.leggauss(80)
        x, weights = (nodes + 1) / 2, weights / 2
        legendre = [Legendre.basis(i) for i in range(12)]
        values = np.asarray([p(nodes) for p in legendre])
        first = np.asarray([p.deriv()(nodes) for p in legendre])
        second = np.asarray([p.deriv(2)(nodes) for p in legendre])
        base = x**2 * (1 - x)**2
        slope = 2*x*(1-x)*(1-2*x)
        curve = 2 - 12*x + 12*x**2
        v = coefficients @ (values * base)
        p = coefficients @ (values * slope + 2 * first * base)
        q = coefficients @ (values * curve + 4 * first * slope + 4 * second * base)
        approximate_flux = p @ (weights * p[0] * q[0]**2)
        approximate_flux += q @ (weights * p[0]**2 * q[0])
        np.testing.assert_allclose((v*weights) @ v.T, np.asarray(mass, dtype=float),
                                   rtol=1e-10, atol=1e-12)
        np.testing.assert_allclose((q*weights) @ q.T, np.asarray(bending, dtype=float),
                                   rtol=1e-10, atol=1e-10)
        np.testing.assert_allclose(approximate_flux, np.asarray(flux, dtype=float),
                                   rtol=1e-10, atol=1e-10)

    def test_compact_square_root_certificate(self):
        coefficients = self.witness["basis_coefficients"]
        forms = certificate.polynomial_forms(coefficients)
        bound, _ = certificate.verify_compact_forms(*forms, certificate.COMPACT_TEST)
        self.assertLess(bound, -11)
        mass, bending, flux = (np.asarray(form, dtype=float) for form in forms)
        eigenvalues, eigenvectors = eigh(bending, mass)
        profile = np.array([1.0, 0.0, 0.0])
        square_root_profile = eigenvectors @ (
            np.sqrt(eigenvalues) * (eigenvectors.T @ mass @ profile))
        self.assertLess(float(flux @ square_root_profile), float(bound))
        with self.assertRaises(ArithmeticError):
            certificate.verify_compact_forms(*forms, (0, 0, 0))


if __name__ == "__main__":
    unittest.main()

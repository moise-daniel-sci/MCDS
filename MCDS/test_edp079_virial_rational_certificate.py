import copy
import json
from fractions import Fraction
from pathlib import Path
import unittest

import numpy as np

import edp079_virial_rational_certificate as certificate


class RationalVirialCertificateTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = Path(__file__).with_name("edp079_virial_rational_certificate_results.json")
        cls.witness = json.loads(path.read_text(encoding="utf-8"))

    def test_saved_witness_verifies(self):
        self.assertLess(certificate.verify_certificate(self.witness), -328325)
        self.assertLess(Fraction(self.witness["normalized_upper_bound"]), Fraction(-4, 25))

    def test_tampering_with_error_bound_is_rejected(self):
        witness = copy.deepcopy(self.witness)
        witness["residual_bound"] = "0"
        with self.assertRaises(ArithmeticError):
            certificate.verify_certificate(witness)

    def test_unclamped_witness_is_rejected(self):
        witness = copy.deepcopy(self.witness)
        witness["basis_nodal_coefficients"][0][0] = "1"
        with self.assertRaises(ValueError):
            certificate.verify_certificate(witness)

    def test_exact_forms_match_independent_quadrature(self):
        elements = self.witness["elements"]
        rational = [[Fraction(value) for value in row]
                    for row in self.witness["basis_nodal_coefficients"]]
        mass, bending, flux = certificate.exact_forms(rational, elements)
        basis = np.asarray(rational, dtype=float)
        nodes, weights = np.polynomial.legendre.leggauss(6)
        t = (nodes + 1) / 2
        h = 1 / elements
        weights = weights * h / 2
        values = np.array([1 - 3*t**2 + 2*t**3, h*(t - 2*t**2 + t**3),
                           3*t**2 - 2*t**3, h*(-t**2 + t**3)])
        slopes = np.array([(-6*t + 6*t**2)/h, 1 - 4*t + 3*t**2,
                           (6*t - 6*t**2)/h, -2*t + 3*t**2])
        curves = np.array([(-6 + 12*t)/h**2, (-4 + 6*t)/h,
                           (6 - 12*t)/h**2, (-2 + 6*t)/h])
        approximate_mass = np.zeros((3, 3))
        approximate_bending = np.zeros((3, 3))
        approximate_flux = np.zeros(3)
        for i in range(elements):
            local = basis[:, 2*i:2*i+4]
            v, p, q = local @ values, local @ slopes, local @ curves
            approximate_mass += (v * weights) @ v.T
            approximate_bending += (q * weights) @ q.T
            approximate_flux += p @ (weights * p[0] * q[0]**2)
            approximate_flux += q @ (weights * p[0]**2 * q[0])
        np.testing.assert_allclose(approximate_mass, np.asarray(mass, dtype=float), atol=1e-9)
        np.testing.assert_allclose(approximate_bending, np.asarray(bending, dtype=float),
                                   rtol=1e-10, atol=1e-6)
        np.testing.assert_allclose(approximate_flux, np.asarray(flux, dtype=float),
                                   rtol=1e-10, atol=1e-6)


if __name__ == "__main__":
    unittest.main()

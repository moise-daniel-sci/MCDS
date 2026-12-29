import unittest
from fractions import Fraction

import numpy as np

import edp079_virial_multimodal as virial


class VirialMultimodalTests(unittest.TestCase):
    def test_exact_mass_and_bending_matrices(self):
        mass, bending, _ = virial.exact_ritz_integrals(2)
        self.assertEqual(mass, [[Fraction(1, 630), 0], [0, Fraction(1, 6930)]])
        self.assertEqual(bending, [[Fraction(4, 5), 0], [0, Fraction(4, 7)]])

    def test_exact_two_mode_virial(self):
        _, _, tensor = virial.exact_ritz_integrals(2)
        a, b, h1, h2 = map(Fraction, (2, -3, 5, 7))
        q = [a, b]
        test = [h1*a, h2*b]
        flux = sum(value*q[i]*q[j]*q[k]*test[ell]
                   for (i, j, k, ell), value in tensor.items())
        expected = Fraction(16, 15015)*(13*a**4*h1+12*a*a*b*b*h1
                                       + 12*a*a*b*b*h2+3*b**4*h2)
        self.assertEqual(flux, expected)

    def test_numerical_search_reports_finite_candidate(self):
        result = virial.numerical_search(2, starts=3)
        self.assertTrue(np.isfinite(result["candidate_minimum"]))
        self.assertGreater(result["candidate_minimum"], 0)


if __name__ == "__main__":
    unittest.main()

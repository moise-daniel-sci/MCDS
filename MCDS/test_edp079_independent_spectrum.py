import unittest
from fractions import Fraction

import numpy as np

import edp079_independent_spectrum as spectrum


class IndependentSpectrumTests(unittest.TestCase):
    def test_exact_rational_polynomial_pencil(self):
        def add(*polynomials):
            return [sum((p[i] if i < len(p) else 0 for p in polynomials), Fraction(0))
                    for i in range(max(map(len, polynomials)))]

        def mul(*polynomials):
            result = [Fraction(1)]
            for p in polynomials:
                product = [Fraction(0)] * (len(result) + len(p) - 1)
                for i, a in enumerate(result):
                    for j, b in enumerate(p):
                        product[i+j] += a*b
                result = product
            return result

        def deriv(p):
            return [i*p[i] for i in range(1, len(p))]

        def integral(p):
            return sum((c / (i+1) for i, c in enumerate(p)), Fraction(0))

        f = list(map(Fraction, (0, 0, 1, -2, 1)))
        modes = (f, mul([Fraction(-1), Fraction(2)], f))
        p, w = deriv(f), deriv(deriv(f))
        mass, stiffness, transport = [], [], []
        for u in modes:
            for v in modes:
                ux, vx = deriv(u), deriv(v)
                uxx, vxx = deriv(ux), deriv(vx)
                mass.append(integral(mul(u, v)))
                stiffness.append(integral(add(
                    mul([Fraction(13)], uxx, vxx), mul(w, w, ux, vx),
                    mul([Fraction(2)], p, w, ux, vxx),
                    mul([Fraction(2)], p, w, uxx, vx), mul(p, p, uxx, vxx))))
                transport.append(integral(mul(u, vx)))
        self.assertEqual(mass, [Fraction(1, 630), 0, 0, Fraction(1, 6930)])
        self.assertEqual(stiffness, [Fraction(804, 77), 0, 0, Fraction(37244, 5005)])
        self.assertEqual(transport, [0, Fraction(1, 630), Fraction(-1, 630), 0])

    def test_exact_polynomial_ritz_forms(self):
        elements = 40
        h = 1 / elements
        x = np.arange(1, elements) * h
        f = x**2 * (1-x)**2
        fp = 2*x*(1-x)*(1-2*x)
        q = np.column_stack((f, h*fp)).ravel()
        r = np.column_stack(((2*x-1)*f, h*(2*f+(2*x-1)*fp))).ravel()
        mass, stiffness, transport, gradient = spectrum.assemble(elements)
        # f and (2x-1)f are not cubic on elements; use a refined mesh to
        # verify convergence toward their independently integrated forms.
        self.assertAlmostEqual(q @ mass @ q, 1/630, delta=1e-9)
        self.assertAlmostEqual(r @ mass @ r, 1/6930, delta=1e-9)
        self.assertAlmostEqual(q @ stiffness @ q, 804/77, delta=5e-6)
        self.assertAlmostEqual(r @ stiffness @ r, 37244/5005, delta=4e-5)
        self.assertAlmostEqual(q @ transport @ r, 1/630, delta=1e-8)
        self.assertLess(np.linalg.norm((transport + transport.T).toarray()), 1e-12)
        self.assertGreater(q @ gradient @ q, 0)

    def test_crossings_and_full_spectrum(self):
        matrices = spectrum.assemble(20)
        for nu, expected in ((0.0, 8288.31), (0.01, 8153.84)):
            result = spectrum.crossing(matrices, nu)
            self.assertAlmostEqual(result["kappa"], expected, delta=0.03)
            self.assertLess(result["relative_residual"], 1e-8)
            self.assertLess(spectrum.full_spectrum_rate(
                matrices, nu, result["kappa"]-1), 0)
            self.assertGreater(spectrum.full_spectrum_rate(
                matrices, nu, result["kappa"]+1), 0)

    def test_fixed_transport_stable_unstable_stable(self):
        matrices = spectrum.assemble(20)
        self.assertLess(spectrum.full_spectrum_rate(matrices, 0.1, 6500), 0)
        self.assertGreater(spectrum.full_spectrum_rate(matrices, 0.2, 6500), 0)
        self.assertLess(spectrum.full_spectrum_rate(matrices, 5.0, 6500), 0)


if __name__ == "__main__":
    unittest.main()

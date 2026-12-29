import math
import subprocess
import sys
import unittest
from pathlib import Path

from edp079_thz_observables import (
    bracketed_degeneracy,
    normalized_polynomial_stiffness,
    uniform_transit_time,
)


class AcousticObservableTests(unittest.TestCase):
    def test_uniform_patch_and_invalid_parameters(self):
        baseline = uniform_transit_time(2e-9, 1e-12, 4e-6)
        pumped = uniform_transit_time(2e-9, 1e-12, 4.4e-6)
        self.assertAlmostEqual(baseline / 1e-12, 1.0)
        self.assertAlmostEqual((pumped - baseline) / 1e-15, -46.53741075, places=6)
        for value in (0.0, -1.0, math.nan, math.inf):
            with self.subTest(value=value), self.assertRaises(ValueError):
                uniform_transit_time(1.0, 1.0, value)

    def test_bracketed_polynomial_degeneracies(self):
        roots = [
            bracketed_degeneracy(a, b)
            for a, b in ((0.0, 0.25), (0.25, 0.5), (0.5, 0.75), (0.75, 1.0))
        ]
        for root in roots:
            self.assertLess(abs(normalized_polynomial_stiffness(root)), 1e-12)
        self.assertAlmostEqual(roots[0] + roots[3], 1.0)
        self.assertAlmostEqual(roots[1] + roots[2], 1.0)
        with self.assertRaises(ValueError):
            bracketed_degeneracy(0.0, 0.01)

    def test_conditional_rejection_and_invalid_observation(self):
        script = str(Path(__file__).with_name("edp079_thz_observables.py"))
        result = subprocess.run(
            [sys.executable, script, "--observed-shift-fs", "0"],
            check=True,
            capture_output=True,
            text=True,
        )
        self.assertIn("exceeds threshold=True", result.stdout)
        result = subprocess.run(
            [sys.executable, script, "--observed-shift-fs", "nan"],
            capture_output=True,
            text=True,
        )
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("must be finite", result.stderr)


if __name__ == "__main__":
    unittest.main()

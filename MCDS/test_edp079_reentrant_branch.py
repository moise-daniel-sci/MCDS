from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

import edp079_reentrant_branch as continuation
import edp079_reentrant_limit_cycle as model


class ReentrantBranchTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = model.modal_data(4, order=50, dps=35)

    def test_nonzero_branch_tracks_requested_parameters(self):
        result = continuation.continue_branch(self.data, [0.2, 0.3], harmonics=3)
        first, second = result["samples"]
        self.assertAlmostEqual(result["probe_x"], 0.37)
        self.assertEqual([first["nu"], second["nu"]], [0.2, 0.3])
        self.assertGreater(first["peak_to_peak_half_amplitude"], 0.01)
        self.assertGreater(second["peak_to_peak_half_amplitude"],
                           first["peak_to_peak_half_amplitude"])
        self.assertLess(max(first["scaled_retained_residual"],
                            second["scaled_retained_residual"]), 1e-9)

    def test_invalid_grid_is_rejected(self):
        with self.assertRaises(ValueError):
            continuation.continue_branch(self.data, [0.3, 0.2])
        with self.assertRaises(ValueError):
            continuation.continue_branch(self.data, [0.01])

    def test_plot_writes_png_for_continuation(self):
        result = continuation.continue_branch(self.data, [0.2, 0.3], harmonics=3)
        with TemporaryDirectory(dir=Path(__file__).parent) as directory:
            output = Path(directory) / "branch.png"
            continuation.plot_branch(result, output)
            self.assertTrue(output.read_bytes().startswith(b"\x89PNG\r\n\x1a\n"))

if __name__ == "__main__":
    unittest.main()

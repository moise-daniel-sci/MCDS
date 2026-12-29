"""[PISTE EXPLORATOIRE — Python / Amas X-COP] Tests du Pilier LXIV sur X-COP."""

import edp079_xcop_clusters_probe as xcop


def test_xcop_clusters_3d_potential_resolves_deficit():
    res = xcop.evaluate_xcop_clusters()
    assert res["n_clusters"] == 12
    assert res["chi2_3d"] < res["chi2_1d"] * 0.25
    assert res["rms_dex_3d"] < 0.06
    assert 5.0 < res["mean_ratio_3d"] < 7.0

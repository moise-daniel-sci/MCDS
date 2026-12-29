"""[PISTE EXPLORATOIRE — Python / Multi-Sondes Pilier LV] Tests du test conjoint."""

import numpy as np

import edp079_pillar_lv_joint_probe as probe


def test_pillar_lv_e_normalized_at_zero_and_positivity():
    e0 = probe.pillar_lv_e_normalized(0.0, 0.31, 0.69, 0.01, 1e4)
    assert np.isclose(e0, 1.0, atol=1e-12)
    z = np.array([0.0, 0.5, 1.5, 3.0])
    ez = probe.pillar_lv_e_normalized(z, 0.31, 0.69, 0.01, 1e4)
    assert np.all(np.isfinite(ez))
    assert np.all(ez > 0.0)


def test_evaluate_jwst_and_sparc_finite():
    chi2_jwst, sparc_rms = probe.evaluate_jwst_and_sparc(
        h0=72.15,
        omega_m=0.31,
        omega_lambda=0.69,
        alpha4=0.005,
        omega_max=400.0,
        g_screen=1.13e-10,
        recalibrate_distances=True,
    )
    assert np.isfinite(chi2_jwst) and chi2_jwst > 0.0
    assert np.isfinite(sparc_rms) and sparc_rms < 0.05


def test_steep_p6_screening_improves_sparc_and_jwst():
    chi2_jwst, sparc_rms = probe.evaluate_jwst_and_sparc(
        h0=71.959,
        omega_m=0.32829,
        omega_lambda=0.68805,
        alpha4=1.15e-10,
        omega_max=280.48,
        g_screen=8.326e-11,
        recalibrate_distances=True,
        screening_power=6.0,
    )
    assert chi2_jwst < 33.0
    assert sparc_rms < 0.03


def test_cmb_safe_parameter_free_three_quarter_a0():
    # Vérifie que le jeu compatible CMB (Omega_max = 1e12, alpha4 = 1e-5)
    # avec g_screen = (3/4) a0(0) sans paramètre libre galactique tient SPARC + JWST.
    h0 = 72.0
    h0_si = h0 * 1000.0 / probe.jwst_model.MPC_IN_M
    a0_0 = probe.jwst_model.C_LIGHT_M_S * h0_si / (2.0 * np.pi)
    chi2_jwst, sparc_rms = probe.evaluate_jwst_and_sparc(
        h0=h0,
        omega_m=0.313,
        omega_lambda=0.687,
        alpha4=1e-5,
        omega_max=1e12,
        g_screen=0.75 * a0_0,
        recalibrate_distances=True,
        screening_power=6.0,
    )
    assert chi2_jwst < 33.0
    assert sparc_rms < 0.03


def test_high_z_diffuse_boost_vs_compact_screening():
    # À z=10, le modèle unifié amplifie la gravité diffuse (1e-11 m/s²) > 15x
    # tout en écrantant les cœurs compacts (5e-10 m/s²) à < 1.02x.
    h0 = 72.0
    h0_si = h0 * 1000.0 / probe.jwst_model.MPC_IN_M
    a0_0 = probe.jwst_model.C_LIGHT_M_S * h0_si / (2.0 * np.pi)
    g_screen = 0.75 * a0_0
    ez_10 = float(probe.pillar_lv_e_normalized(10.0, 0.313, 0.687, 1e-5, 1e12))
    a0_10 = a0_0 * ez_10

    g_diff = 1e-11
    boost_diff = 1.0 + np.sqrt(a0_10 / g_diff) / np.sqrt(1.0 + (g_diff / g_screen) ** 6)
    g_comp = 5e-10
    boost_comp = 1.0 + np.sqrt(a0_10 / g_comp) / np.sqrt(1.0 + (g_comp / g_screen) ** 6)

    assert boost_diff > 15.0
    assert 1.0 < boost_comp < 1.02

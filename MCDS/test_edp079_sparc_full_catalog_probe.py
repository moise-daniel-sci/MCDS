"""[PISTE EXPLORATOIRE — Python / SPARC Complet + 6 Sondes] Tests reproductibles."""

import numpy as np
import pytest

import edp079_sparc_full_catalog_probe as full_probe


def test_redshift_screening_law_monotonicity():
    a0_0 = 1.11e-10
    gs_0 = 0.75 * a0_0
    ez = 3.0
    for gamma in (1.0, 1.5, 2.0, 2.5):
        gs_z = gs_0 * (ez ** (-gamma))
        assert 0.0 < gs_z < gs_0
        gb = 1e-10
        gvac_0 = np.sqrt(a0_0 * gb) / np.sqrt(1.0 + (gb / gs_0) ** 2)
        gvac_z = np.sqrt(a0_0 * gb) / np.sqrt(1.0 + (gb / gs_z) ** 2)
        assert gvac_z < gvac_0


@pytest.mark.skipif(
    not full_probe.DEFAULT_SPARC_DIR.exists(),
    reason="Catalogue SPARC local non present",
)
def test_full_sparc_and_six_probes_gamma_scan():
    res = full_probe.evaluate_redshift_screening_six_probes(gammas=(0.0, 1.5, 2.5))
    assert res["n_sparc_galaxies"] == 175
    assert res["sparc_chi2_red"] < 55.0
    assert res["sparc_rar_rms_dex"] < 0.21
    assert res["sparc_bp_chi2_red"] < 47.0
    assert res["sparc_bp_rar_rms_dex"] < 0.20
    assert abs(res["r_cmb"] - 1.7502) < 0.01
    assert res["jwst_by_gamma"][2.5]["chi2_jwst"] < res["jwst_by_gamma"][1.5]["chi2_jwst"]
    assert res["jwst_by_gamma"][2.5]["chi2_jwst"] < 35.0


@pytest.mark.skipif(
    not full_probe.DEFAULT_SPARC_DIR.exists(),
    reason="Catalogue SPARC local non present",
)
def test_zero_parameter_sixteen_pi_ir_cutoff_on_full_sparc():
    # Loi 100% sans paramètre libre galactique : a_IR = a0 / (16*pi), g_screen = 3/4 a0
    _, gb, gobs, vobs, errv, rm = full_probe.load_full_sparc_points()
    a0_0 = (full_probe.jwst_model.C_LIGHT_M_S * (68.05 * 1000.0 / full_probe.jwst_model.MPC_IN_M)) / (2.0 * np.pi)
    a_ir = a0_0 / (16.0 * np.pi)
    gs_0 = 0.75 * a0_0
    g_pred = gb + np.sqrt(a0_0 * gb) / np.sqrt(1.0 + (a_ir / gb) + (gb / gs_0) ** 2)
    v_pred = np.sqrt(rm * g_pred) / 1000.0
    chi2_red = float(np.mean(((vobs - v_pred) / errv) ** 2))
    rar_rms = float(np.sqrt(np.mean((np.log10(g_pred / gobs)) ** 2)))
    assert chi2_red < 47.0
    assert rar_rms < 0.20


def test_cluster_3d_potential_amplification_coma_regime():
    # Amas type Coma : |Phi|/c^2 ~ 1.5e-5 > Phi_c/c^2 = 1e-5 => M_dyn/M_bar ~ 6x
    g_si = 6.67430e-11
    m_sun = 1.98847e30
    c_light = 299_792_458.0
    a0_0 = (c_light * (68.05 * 1000.0 / full_probe.jwst_model.MPC_IN_M)) / (2.0 * np.pi)
    a_ir = a0_0 / (16.0 * np.pi)
    gs_0 = 0.75 * a0_0
    phi_c = 1.0e-5 * (c_light ** 2)

    r_1mpc = 1000.0 * full_probe.KPC_M
    gb_cl = g_si * (1.5e14 * m_sun) / (r_1mpc ** 2)
    phi_cl = 1.46e-5 * (c_light ** 2)
    g_bp = np.sqrt(a0_0 * gb_cl) / np.sqrt(1.0 + (a_ir / gb_cl) + (gb_cl / gs_0) ** 2)
    ratio_3d = (gb_cl + g_bp * (1.0 + phi_cl / phi_c)) / gb_cl
    assert 5.0 < ratio_3d < 7.0

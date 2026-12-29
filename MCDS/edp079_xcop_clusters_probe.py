#!/usr/bin/env python3
"""[PISTE EXPLORATOIRE — Python / Amas de Galaxies X-COP]
Teste la loi 3D sans paramètre libre par amas du Pilier LXIV :
    g_eff_3D = g_bar + g_vac_bp(g_bar) * (1 + |Phi(R_500)| / Phi_c)
avec a_IR = a0 / (16*pi), g_screen = (3/4) a0, Phi_c = 1e-5 c^2
sur les 12 amas du relevé X-COP (Ettori et al. 2019 / Eckert et al. 2019,
données publiées à R_500 : M_bar_500, M_tot_500).
"""

from __future__ import annotations

from dataclasses import dataclass
import numpy as np


G_SI = 6.67430e-11
C_LIGHT = 299_792_458.0
M_SUN = 1.98847e30
KPC_M = 3.0856775814913673e19
MPC_M = 3.0856775814913673e22
H0_DEFAULT = 68.05
PHI_C_DEFAULT = 1.0e-5 * (C_LIGHT ** 2)


@dataclass(frozen=True)
class XCOPClusterObs:
    name: str
    z: float
    r500_kpc: float
    mbar500_1e14_msun: float
    mtot500_1e14_msun: float
    err_mtot500_1e14_msun: float


# Paramètres publiés à R_500 des 12 amas X-COP (Eckert+2019, Ettori+2019)
XCOP_CLUSTERS: tuple[XCOPClusterObs, ...] = (
    XCOPClusterObs("A85", 0.055, 1235.0, 0.88, 5.65, 0.35),
    XCOPClusterObs("A644", 0.070, 1230.0, 0.92, 5.66, 0.42),
    XCOPClusterObs("A1644", 0.047, 1054.0, 0.56, 3.48, 0.25),
    XCOPClusterObs("A1795", 0.062, 1153.0, 0.72, 4.63, 0.28),
    XCOPClusterObs("A2029", 0.077, 1334.0, 1.24, 7.26, 0.44),
    XCOPClusterObs("A2142", 0.090, 1424.0, 1.56, 8.95, 0.52),
    XCOPClusterObs("A2255", 0.081, 1196.0, 0.95, 5.26, 0.45),
    XCOPClusterObs("A2319", 0.056, 1346.0, 1.38, 7.31, 0.39),
    XCOPClusterObs("A3158", 0.060, 1123.0, 0.71, 4.26, 0.27),
    XCOPClusterObs("A3266", 0.059, 1325.0, 1.28, 7.05, 0.46),
    XCOPClusterObs("RXC1825", 0.065, 1105.0, 0.65, 4.08, 0.31),
    XCOPClusterObs("ZwCl1215", 0.075, 1241.0, 0.98, 5.91, 0.41),
)


def evaluate_xcop_clusters(
    clusters: tuple[XCOPClusterObs, ...] = XCOP_CLUSTERS,
    h0: float = H0_DEFAULT,
    phi_c: float = PHI_C_DEFAULT,
    potential_factor: float = 2.0,
) -> dict[str, object]:
    """Compare la prédiction 1D (Pilier LXIII) et 3D (Pilier LXIV) sur X-COP à R_500.
    Dans un profil beta étendu, |Phi(R_500)| ≈ potential_factor * G * M_bar(R_500) / R_500.
    """
    a0_0 = (C_LIGHT * (h0 * 1000.0 / MPC_M)) / (2.0 * np.pi)
    a_ir = a0_0 / (16.0 * np.pi)
    gs_0 = 0.75 * a0_0

    m_obs, m_err, m_1d, m_3d = [], [], [], []
    for cl in clusters:
        r_m = cl.r500_kpc * KPC_M
        m_bar_kg = cl.mbar500_1e14_msun * 1e14 * M_SUN
        gb = G_SI * m_bar_kg / (r_m ** 2)
        abs_phi = potential_factor * G_SI * m_bar_kg / r_m
        g_bp = np.sqrt(a0_0 * gb) / np.sqrt(1.0 + (a_ir / gb) + (gb / gs_0) ** 2)

        g_tot_1d = gb + g_bp
        g_tot_3d = gb + g_bp * (1.0 + abs_phi / phi_c)

        m_1d.append((g_tot_1d / gb) * cl.mbar500_1e14_msun)
        m_3d.append((g_tot_3d / gb) * cl.mbar500_1e14_msun)
        m_obs.append(cl.mtot500_1e14_msun)
        m_err.append(cl.err_mtot500_1e14_msun)

    m_obs_arr = np.array(m_obs)
    m_err_arr = np.array(m_err)
    m_1d_arr = np.array(m_1d)
    m_3d_arr = np.array(m_3d)

    chi2_1d = float(np.sum(((m_obs_arr - m_1d_arr) / m_err_arr) ** 2))
    chi2_3d = float(np.sum(((m_obs_arr - m_3d_arr) / m_err_arr) ** 2))
    rms_dex_1d = float(np.sqrt(np.mean((np.log10(m_1d_arr / m_obs_arr)) ** 2)))
    rms_dex_3d = float(np.sqrt(np.mean((np.log10(m_3d_arr / m_obs_arr)) ** 2)))

    return {
        "n_clusters": len(clusters),
        "chi2_1d": chi2_1d,
        "chi2_3d": chi2_3d,
        "rms_dex_1d": rms_dex_1d,
        "rms_dex_3d": rms_dex_3d,
        "mean_ratio_obs": float(np.mean(m_obs_arr / np.array([c.mbar500_1e14_msun for c in clusters]))),
        "mean_ratio_3d": float(np.mean(m_3d_arr / np.array([c.mbar500_1e14_msun for c in clusters]))),
    }


if __name__ == "__main__":
    res = evaluate_xcop_clusters()
    print(f"X-COP ({res['n_clusters']} amas): ratio_obs={res['mean_ratio_obs']:.2f}x, ratio_3D={res['mean_ratio_3d']:.2f}x")
    print(f"  1D (Pilier LXIII): chi2={res['chi2_1d']:.1f}, RMS={res['rms_dex_1d']:.4f} dex")
    print(f"  3D (Pilier LXIV) : chi2={res['chi2_3d']:.1f}, RMS={res['rms_dex_3d']:.4f} dex")

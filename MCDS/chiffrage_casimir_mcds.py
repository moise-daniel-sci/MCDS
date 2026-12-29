# -*- coding: utf-8 -*-
import os
import numpy as np
import matplotlib.pyplot as plt

plt.rcParams['font.sans-serif'] = 'DejaVu Sans'
plt.rcParams['axes.unicode_minus'] = False

HBAR = 1.054571817e-34
C    = 2.99792458e8
K_CAS = (np.pi**2 * HBAR * C) / 240.0

L0_LHC = 1.97e-20  # m
L0_GRB = 1.97e-27  # m
L0_EFF = 5.0e-9    # m (5 nm)

def f_std(d):
    return K_CAS / (d**4)

def f_mcds(d, l0):
    return f_std(d) / (1.0 + (l0 / d)**2)**2

def rel_deviation(d, l0):
    return 1.0 - 1.0 / (1.0 + (l0 / d)**2)**2

d_grid_nm = np.logspace(1, 3, 400)
d_grid_m  = d_grid_nm * 1e-9

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(13.5, 5.5), dpi=300, facecolor='#0b132b')
fig.subplots_adjust(left=0.08, right=0.96, top=0.80, bottom=0.15, wspace=0.26)

fig.suptitle("EFFET CASIMIR RÉGULARISÉ (CasimirRegularizationP10) : 10 nm → 1 µm",
             color='white', fontsize=13.5, fontweight='bold', y=0.94)
fig.text(0.5, 0.885, "Recouvrement de la loi en 1/d⁴ dans le vide (bornes LHC / GRB) et signature testable en cavité dispersive",
         color='#fbbf24', fontsize=10, fontweight='bold', ha='center')

for ax in (ax1, ax2):
    ax.set_facecolor('#111d3a')
    for sp in ['top', 'right']:
        ax.spines[sp].set_visible(False)
    for sp in ['bottom', 'left']:
        ax.spines[sp].set_edgecolor('#334155')
    ax.grid(True, which='both', color='#1e293b', ls='--', zorder=0)
    ax.tick_params(colors='#94a3b8', labelsize=9)

ax1.loglog(d_grid_nm, f_std(d_grid_m), color='#38bdf8', lw=2.5, label='Loi standard & Vide MCDS (LHC / GRB)')
ax1.loglog(d_grid_nm, f_mcds(d_grid_m, L0_EFF), color='#10b981', ls='--', lw=2.3, label='Cavité dispersive (ℓ₀,eff = 5 nm)')
ax1.set_title("1. Pression de Casimir |F(d)| (échelle log-log)", color='white', fontsize=10.8, fontweight='bold', pad=8)
ax1.set_xlabel("Distance entre plaques d (nm)", color='#cbd5e1', fontsize=9.5)
ax1.set_ylabel("Pression |F(d)| (Pa = N/m²)", color='#cbd5e1', fontsize=9.5)
ax1.legend(loc='upper right', facecolor='#0b132b', edgecolor='#334155', labelcolor='white', fontsize=8.8)

ax2.loglog(d_grid_nm, rel_deviation(d_grid_m, L0_EFF), color='#10b981', lw=2.4, label='Milieu dispersif (ℓ₀,eff = 5 nm) : testable AFM')
ax2.loglog(d_grid_nm, rel_deviation(d_grid_m, L0_LHC), color='#fbbf24', lw=2.2, label='Vide libre — Borne LHC (ℓ₀ = 1,97×10⁻²⁰ m)')
ax2.loglog(d_grid_nm, rel_deviation(d_grid_m, L0_GRB), color='#ef4444', lw=2.2, label='Vide libre — Borne GRB (ℓ₀ = 1,97×10⁻²⁷ m)')
ax2.axhline(1e-3, color='#94a3b8', ls=':', lw=1.2, label='Sensibilité AFM actuelle (~0,1 % = 10⁻³)')
ax2.set_title("2. Écart relatif |F_std − F_MCDS| / F_std", color='white', fontsize=10.8, fontweight='bold', pad=8)
ax2.set_xlabel("Distance entre plaques d (nm)", color='#cbd5e1', fontsize=9.5)
ax2.set_ylabel("Déviation relative (sans dimension)", color='#cbd5e1', fontsize=9.5)
ax2.set_ylim(1e-45, 10)
ax2.legend(loc='center left', facecolor='#0b132b', edgecolor='#334155', labelcolor='white', fontsize=8.2)

downloads_dir = os.path.join(os.path.expanduser("~"), "Downloads")
out_png = os.path.join(downloads_dir, "casimir_regularization_mcds_300dpi.png")
plt.savefig(out_png, dpi=300)
plt.close(fig)
print("Planche enregistrée dans Téléchargements :", out_png)

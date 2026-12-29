import MCDS.EDP079Covariant3D1P10
import MCDS.CosmologicalScreeningVariationalP10

/-! # EDP 3D+1 Unifiée du Vide Actif (Sans Fantôme + Induration Écrantée)

Ce module unifie les deux briques corrigées de l'EDP du vide actif :
1. **Secteur cinématique 3+1D sans fantôme (`EDP079.ghostFreePrincipalSymbol`)** :
   ordre 2 en temps (`ω²`), ordre 4 purement spatial (`|k_⊥|⁴`) orthogonalement au flux
   du vide `u_flow`, avec transparence radiative sur les états uniformes (`k = 0`)
   et les ondes libres à basse énergie.
2. **Secteur d'induration gravitationnelle écrantée (`screenedVacuumAcceleration`)** :
   dérivé variationnellement de `screenedVacuumActionDensity`, avec rigidité locale
   `K(g_bar) = √(1 + (g_bar / g_screen)²)` et échelle critique dynamique
   `a₀_active(z) = c_light · H_eff(z) / (2π)` issue du fond cosmologique du vide actif
   (sans constante cosmologique passive `Λ` imposée).
-/

namespace MCDS.ActiveVacuumPDE3D1

open Real EDP079 MCDS.CosmologicalScreeningVariationalP10

/-- Paramètres structurels complets de l'EDP 3+1D du vide actif. -/
structure ActiveVacuumPDEParams where
  c_light : ℝ
  ell_UV : ℝ
  tau_rel : ℝ
  g_screen : ℝ
  cosmo : CosmologicalFourthOrderParams
  c_light_pos : 0 < c_light
  tau_rel_pos : 0 < tau_rel
  g_screen_pos : 0 < g_screen

/-- Échelle d'accélération critique dynamique émergente du vide actif :
`a₀_active(z) = c · H_eff(z) / (2π)`. -/
noncomputable def activeVacuumA0 (p : ActiveVacuumPDEParams) (z : ℝ) : ℝ :=
  p.c_light * H_eff_cosmological p.cosmo z / (2 * Real.pi)

/-- Symbole spatio-temporel complet du vide actif dans le repère comobile :
réunit l'opérateur sans fantôme `P_GF(u_flow, k)` et l'amortissement de cisaillement
`D(u_flow, k)`. -/
def activeVacuumWaveOperatorSymbol
    (p : ActiveVacuumPDEParams) (u_flow k : Fin 4 → ℝ) : ℝ :=
  ghostFreePrincipalSymbol p.ell_UV u_flow k +
    covariantDissipativeSymbol p.tau_rel u_flow k

/-- Positivité stricte de `a₀_active(z)` tant que le taux de Hubble effectif
est strictement positif (régime sous-critique `E_tot(z) < Ω_max`, `z > -1`). -/
theorem activeVacuumA0_pos
    (p : ActiveVacuumPDEParams) {z : ℝ} (hz : -1 < z)
    (h_sub : normalizedEnergyDensityFourthOrder p.cosmo z < p.cosmo.Omega_max) :
    0 < activeVacuumA0 p z := by
  unfold activeVacuumA0
  have hE_pos : 0 < normalizedEnergyDensityFourthOrder p.cosmo z :=
    normalizedEnergyDensityFourthOrder_pos p.cosmo hz
  have hReg_pos : 0 < coherenceSaturationRegulator p.cosmo z := by
    unfold coherenceSaturationRegulator
    have hdiv : normalizedEnergyDensityFourthOrder p.cosmo z / p.cosmo.Omega_max < 1 :=
      (div_lt_one p.cosmo.Omega_max_pos).mpr h_sub
    linarith
  have hH_pos : 0 < H_eff_cosmological p.cosmo z := by
    unfold H_eff_cosmological effectiveHubbleSqNormalized
    exact mul_pos p.cosmo.H0_pos (Real.sqrt_pos.mpr (mul_pos hE_pos hReg_pos))
  exact div_pos (mul_pos p.c_light_pos hH_pos) (by positivity)

/-- Théorème unifié de l'EDP 3+1D du vide actif :
Sous les hypothèses structurelles `p` et en régime sous-critique (`z > -1`, `E_tot < Ω_max`),
l'EDP du vide actif satisfait simultanément :
1. **Absence de fantôme d'Ostrogradsky et covariance de Lorentz** :
   dans le repère du flux `u₀ = (1, 0, 0, 0)`, `P_GF = 0 ↔ ω² = |k_vec|² + ℓ_UV² |k_vec|⁴ ≥ 0`,
2. **Transparence de l'état de fond uniforme** (`k = 0` annule l'opérateur d'onde et la traînée),
3. **Dérivation variationnelle de l'accélération galactique écrantée** avec l'échelle
   dynamique `a₀_active(z)`, donnant à la fois :
   - la décroissance forte en `g_bar^(-3/2) ∝ r³` en champ fort (écrantage solaire),
   - le plateau asymptotique exact de Tully–Fisher `a₀_active(z) · GM` en champ faible. -/
theorem active_vacuum_pde_3d1_unified_theorem
    (p : ActiveVacuumPDEParams) (z : ℝ) (hz : -1 < z)
    (h_sub : normalizedEnergyDensityFourthOrder p.cosmo z < p.cosmo.Omega_max)
    (ω k1 k2 k3 GM r : ℝ) (hGM : 0 < GM) (hr : 0 < r)
    {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsLorentzTransform Λ)
    (u_flow k : Fin 4 → ℝ) :
    (ghostFreePrincipalSymbol p.ell_UV (Λ.mulVec u_flow) (Λ.mulVec k) =
      ghostFreePrincipalSymbol p.ell_UV u_flow k) ∧
    (ghostFreePrincipalSymbol p.ell_UV ![1, 0, 0, 0] ![ω, k1, k2, k3] = 0 ↔
      ω ^ 2 = (k1 ^ 2 + k2 ^ 2 + k3 ^ 2) + p.ell_UV ^ 2 * (k1 ^ 2 + k2 ^ 2 + k3 ^ 2) ^ 2) ∧
    activeVacuumWaveOperatorSymbol p u_flow 0 = 0 ∧
    (let g_bar := GM / r ^ 2
     screenedVacuumAcceleration (activeVacuumA0 p z) p.g_screen g_bar / g_bar ≤
       Real.sqrt (activeVacuumA0 p z / g_bar) * (p.g_screen / g_bar) ∧
     (r * screenedVacuumAcceleration (activeVacuumA0 p z) p.g_screen g_bar) ^ 2 =
       (activeVacuumA0 p z * GM) / (1 + (g_bar / p.g_screen) ^ 2)) := by
  have ha0 : 0 < activeVacuumA0 p z := activeVacuumA0_pos p hz h_sub
  have hg : 0 < GM / r ^ 2 := div_pos hGM (sq_pos_of_pos hr)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ghostFreePrincipalSymbol_lorentz_invariant p.ell_UV hΛ u_flow k
  · exact (ghostFreePrincipalSymbol_rest_dispersion p.ell_UV ω k1 k2 k3).2
  · unfold activeVacuumWaveOperatorSymbol
    have h0 := ghostFree_uniform_state_zero p.ell_UV p.tau_rel u_flow
    rw [h0.1, h0.2, add_zero]
  · dsimp only
    have hscr := screened_vacuum_acceleration_variational_derivation
      (activeVacuumA0 p z) p.g_screen (GM / r ^ 2) 0 ha0 p.g_screen_pos hg
    have htf := screened_vacuum_tully_fisher_identity
      (activeVacuumA0 p z) p.g_screen GM r ha0 p.g_screen_pos hGM hr
    exact ⟨hscr.2.2, htf⟩

#print axioms activeVacuumA0_pos
#print axioms active_vacuum_pde_3d1_unified_theorem

end MCDS.ActiveVacuumPDE3D1

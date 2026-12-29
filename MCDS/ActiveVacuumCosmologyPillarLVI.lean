import MCDS.ActiveVacuumCanonicalEquationPillarLV

/-!
# Pilier LVI : Condensation Accélérante du Vide Actif et Écrantage d'Induration d'Ordre `p`

Ce module formalise l'extension issue du test multi-sondes (Pantheon+ + DESI + CC + JWST + SPARC) :
1. **Émergence du terme accélérant (`Ω_Λ_eff`)** : la densité d'énergie du condensat
   homogène du vide actif `V_cond` (`0 < V_cond`) fixe la composante quasi-constante
   `Ω_Λ_eff = V_cond / H₀²`, tandis que les fluctuations UV n'apportent qu'une correction
   quartique `α₄ (1+z)⁴`.
2. **Rigidité d'induration d'ordre `p` (`p ≥ 2`)** :
   `K_p(g_bar) = √(1 + (g_bar / g_screen)^p)` dérive variationnellement `g_vac*`,
   garantissant :
   - un écrantage solaire ultra-rapide `(g_vac* / g_bar)² ≤ (a₀ / g_bar) · (g_screen / g_bar)^p`
     (décroissance en `r^(p+1)`, soit `r^7` pour `p = 6`),
   - la conservation exacte du plateau asymptotique de Tully–Fisher à grand rayon.
-/

namespace MCDS.ActiveVacuumCosmologyPillarLVI

open Real EDP079
open MCDS.CosmologicalScreeningVariationalP10
open MCDS.ActiveVacuumPDE3D1
open MCDS.ActiveVacuumCanonicalEquationPillarLV

/-- Paramètres du condensat homogène du vide actif : la densité de condensation `V_cond > 0`
induit le terme accélérant effectif `Ω_Λ_eff = V_cond / H₀²` sans constante cosmologique externe. -/
structure VacuumCondensateParams where
  H0 : ℝ
  Omega_m : ℝ
  V_cond : ℝ
  alpha4 : ℝ
  Omega_max : ℝ
  H0_pos : 0 < H0
  Omega_m_pos : 0 < Omega_m
  V_cond_pos : 0 < V_cond
  alpha4_nonneg : 0 ≤ alpha4
  Omega_max_pos : 0 < Omega_max

/-- Projection vers `CosmologicalFourthOrderParams` avec `Ω_Λ_eff = V_cond / H₀²`. -/
noncomputable def VacuumCondensateParams.toCosmoParams
    (vc : VacuumCondensateParams) : CosmologicalFourthOrderParams where
  H0 := vc.H0
  Omega_m := vc.Omega_m
  Omega_Lambda := vc.V_cond / vc.H0 ^ 2
  alpha4 := vc.alpha4
  Omega_max := vc.Omega_max
  H0_pos := vc.H0_pos
  Omega_m_pos := vc.Omega_m_pos
  Omega_Lambda_nonneg := div_nonneg vc.V_cond_pos.le (sq_nonneg vc.H0)
  alpha4_nonneg := vc.alpha4_nonneg
  Omega_max_pos := vc.Omega_max_pos

/-- Rigidité d'induration d'ordre `p` : `K_p(g_bar) = √(1 + (g_bar / g_screen)^p)`. -/
noncomputable def indurationStiffnessPower (p : ℕ) (g_screen g_bar : ℝ) : ℝ :=
  Real.sqrt (1 + (g_bar / g_screen) ^ p)

/-- Densité d'action d'induration d'ordre `p`. -/
noncomputable def steepScreenedActionDensity
    (p : ℕ) (a₀ g_screen g_bar g_vac : ℝ) : ℝ :=
  (1 / 2 : ℝ) * indurationStiffnessPower p g_screen g_bar * g_vac ^ 2 -
    Real.sqrt (a₀ * g_bar) * g_vac

/-- Dérivée d'Euler–Lagrange d'ordre `p`. -/
noncomputable def steepScreenedEulerLagrangeDeriv
    (p : ℕ) (a₀ g_screen g_bar g_vac : ℝ) : ℝ :=
  indurationStiffnessPower p g_screen g_bar * g_vac - Real.sqrt (a₀ * g_bar)

/-- Accélération du vide actif écrantée d'ordre `p`. -/
noncomputable def steepScreenedVacuumAcceleration
    (p : ℕ) (a₀ g_screen g_bar : ℝ) : ℝ :=
  Real.sqrt (a₀ * g_bar) / indurationStiffnessPower p g_screen g_bar

/-- **Théorème 1 (Dérivation variationnelle et écrantage d'ordre `p`)** :
Pour tout exposant d'induration `p : ℕ` (`1 ≤ p`), `a₀ > 0`, `g_screen > 0`, `g_bar > 0` :
1. `g_vac*` est l'unique point stationnaire et minimum global strict de l'action,
2. `(g_vac* / g_bar)² ≤ (a₀ / g_bar) · (g_screen / g_bar)^p` (suppression en `r^(p+1)` en champ fort). -/
theorem steep_screened_variational_and_suppression
    (p : ℕ) (a₀ g_screen g_bar g_vac : ℝ)
    (ha₀ : 0 < a₀) (hs : 0 < g_screen) (hg : 0 < g_bar) :
    let K := indurationStiffnessPower p g_screen g_bar
    let g_vac_star := steepScreenedVacuumAcceleration p a₀ g_screen g_bar
    (steepScreenedEulerLagrangeDeriv p a₀ g_screen g_bar g_vac = 0 ↔ g_vac = g_vac_star) ∧
    steepScreenedActionDensity p a₀ g_screen g_bar g_vac -
      steepScreenedActionDensity p a₀ g_screen g_bar g_vac_star =
      (1 / 2 : ℝ) * K * (g_vac - g_vac_star) ^ 2 ∧
    (g_vac_star / g_bar) ^ 2 ≤ (a₀ / g_bar) * (g_screen / g_bar) ^ p := by
  dsimp only
  set K := indurationStiffnessPower p g_screen g_bar
  set g_vac_star := steepScreenedVacuumAcceleration p a₀ g_screen g_bar
  have hgb_pos : 0 < g_bar / g_screen := div_pos hg hs
  have hK2 : K ^ 2 = 1 + (g_bar / g_screen) ^ p := by
    unfold K indurationStiffnessPower
    exact Real.sq_sqrt (by positivity)
  have hK_pos : 0 < K := by
    unfold K indurationStiffnessPower
    exact Real.sqrt_pos.mpr (by positivity)
  have hK_ne : K ≠ 0 := hK_pos.ne'
  refine ⟨?_, ?_, ?_⟩
  · unfold steepScreenedEulerLagrangeDeriv
    have h_def : g_vac_star = Real.sqrt (a₀ * g_bar) / K := rfl
    rw [h_def]
    constructor
    · intro h0
      have hmul : K * g_vac = Real.sqrt (a₀ * g_bar) := sub_eq_zero.mp h0
      rw [eq_div_iff hK_ne]
      linarith
    · intro heq
      rw [heq, mul_div_cancel₀ _ hK_ne, sub_self]
  · unfold steepScreenedActionDensity
    have h_def : g_vac_star = Real.sqrt (a₀ * g_bar) / K := rfl
    rw [h_def]
    field_simp [hK_ne]
    ring
  · have h_num : (Real.sqrt (a₀ * g_bar)) ^ 2 = a₀ * g_bar := Real.sq_sqrt (by positivity)
    have h_pow_pos : 0 < (g_bar / g_screen) ^ p := pow_pos hgb_pos p
    have h_K2_ge : (g_bar / g_screen) ^ p ≤ K ^ 2 := by linarith
    have h_inv : (K ^ 2)⁻¹ ≤ ((g_bar / g_screen) ^ p)⁻¹ := inv_anti₀ h_pow_pos h_K2_ge
    have h_inv_pow : ((g_bar / g_screen) ^ p)⁻¹ = (g_screen / g_bar) ^ p := by
      rw [← inv_pow, inv_div]
    have h_ratio_sq : (g_vac_star / g_bar) ^ 2 = (a₀ / g_bar) * (K ^ 2)⁻¹ := by
      have h_def : g_vac_star = Real.sqrt (a₀ * g_bar) / K := rfl
      rw [h_def, div_pow, div_pow, h_num]
      field_simp [hg.ne', hK_ne]
    rw [h_ratio_sq]
    calc (a₀ / g_bar) * (K ^ 2)⁻¹
        ≤ (a₀ / g_bar) * ((g_bar / g_screen) ^ p)⁻¹ :=
          mul_le_mul_of_nonneg_left h_inv (by positivity)
      _ = (a₀ / g_bar) * (g_screen / g_bar) ^ p := by rw [h_inv_pow]

/-- **Théorème 2 (Plateau de Tully–Fisher d'ordre `p`)** :
Pour `g_bar(r) = GM / r²`, `(r · g_vac*(GM/r²))² = (a₀ · GM) / (1 + (g_bar / g_screen)^p)`. -/
theorem steep_screened_tully_fisher_identity
    (p : ℕ) (a₀ g_screen GM r : ℝ)
    (ha₀ : 0 < a₀) (hs : 0 < g_screen) (hGM : 0 < GM) (hr : 0 < r) :
    let g_bar := GM / r ^ 2
    (r * steepScreenedVacuumAcceleration p a₀ g_screen g_bar) ^ 2 =
      (a₀ * GM) / (1 + (g_bar / g_screen) ^ p) := by
  dsimp only
  set g_bar := GM / r ^ 2
  unfold steepScreenedVacuumAcceleration indurationStiffnessPower
  have h1 : 0 ≤ a₀ * g_bar := by positivity
  have h2 : 0 < 1 + (g_bar / g_screen) ^ p := by positivity
  rw [mul_pow, div_pow, Real.sq_sqrt h1, Real.sq_sqrt h2.le]
  have hr_ne : r ≠ 0 := hr.ne'
  dsimp only [g_bar]
  field_simp [hr_ne]

/-- **Certificat du Pilier LVI** :
Réunit l'émergence du terme accélérant `V_cond / H₀²` dans l'équation de Friedmann
régularisée, la borne de courbure cosmologique, l'écrantage d'ordre `p` (ex. `p = 6`),
et l'identité asymptotique de Tully–Fisher. -/
theorem mcds_pillar_lvi_condensate_and_steep_screening_certificate
    (vc : VacuumCondensateParams) (p : ℕ) (g_screen c_light z GM r : ℝ)
    (hs : 0 < g_screen) (_hc : 0 < c_light) (hz : -1 < z)
    (h_sub : normalizedEnergyDensityFourthOrder vc.toCosmoParams z ≤ vc.Omega_max)
    (hGM : 0 < GM) (hr : 0 < r) :
    let cosmo := vc.toCosmoParams
    let a0 := c_light * H_eff_cosmological cosmo z / (2 * Real.pi)
    let g_bar := GM / r ^ 2
    let g_vac_star := steepScreenedVacuumAcceleration p a0 g_screen g_bar
    (0 < cosmo.Omega_Lambda) ∧
    (H_eff_cosmological cosmo z) ^ 2 ≤ cosmo.H0 ^ 2 * (cosmo.Omega_max / 4) ∧
    ((0 < a0) →
      (g_vac_star / g_bar) ^ 2 ≤ (a0 / g_bar) * (g_screen / g_bar) ^ p ∧
      (r * g_vac_star) ^ 2 = (a0 * GM) / (1 + (g_bar / g_screen) ^ p)) := by
  dsimp only
  have hOL : 0 < vc.toCosmoParams.Omega_Lambda :=
    div_pos vc.V_cond_pos (sq_pos_of_pos vc.H0_pos)
  have hcosmo := cosmological_H_eff_variational_unification vc.toCosmoParams z hz h_sub
  refine ⟨hOL, hcosmo.2.1, ?_⟩
  intro ha0
  have hg : 0 < GM / r ^ 2 := div_pos hGM (sq_pos_of_pos hr)
  have hscr := steep_screened_variational_and_suppression p
    (c_light * H_eff_cosmological vc.toCosmoParams z / (2 * Real.pi))
    g_screen (GM / r ^ 2) 0 ha0 hs hg
  have htf := steep_screened_tully_fisher_identity p
    (c_light * H_eff_cosmological vc.toCosmoParams z / (2 * Real.pi))
    g_screen GM r ha0 hs hGM hr
  exact ⟨hscr.2.2, htf⟩

#print axioms steep_screened_variational_and_suppression
#print axioms steep_screened_tully_fisher_identity
#print axioms mcds_pillar_lvi_condensate_and_steep_screening_certificate

end MCDS.ActiveVacuumCosmologyPillarLVI

import MCDS.EDP079IndurationScreeningP10
import MCDS.InterRegimeClosureLawP10

/-! # Pont champ fort `Kerr-MCDS` ↔ Régimes écrantés et galactiques de l'EDP 079

Référence croisée : **Kerr-MCDS** (Moïse DANIEL, Nov. 2026,
DOI: [10.5281/zenodo.23885787](https://doi.org/10.5281/zenodo.23885787)).

Ce module unifie les trois régimes de courbure sans singularité (de `r → 0` à `r → ∞`) :
1. Cœur régulier `Kerr-MCDS` : `m(r) = M * (1 - exp(-(r / r_c)³))`, avec `m(0) = 0`
   et `0 < m(r) < M` pour `r > 0`.
2. Régime intermédiaire écranté (`r_c ≪ r ≪ r_MOND`) : `m(r) → M` et l'induration
   écrante le secteur infrarouge (`g_eff ≈ G M / r²`).
3. Régime infrarouge galactique et cosmologique (`g_bar ≪ a₀(z)`).
-/

namespace EDP079

/-- Profil de masse régularisé `Kerr-MCDS` :
`m(r) = M * (1 - exp(-(r / r_c)³))`. -/
noncomputable def kerrRegularizedMass (M r r_c : ℝ) : ℝ :=
  M * (1 - Real.exp (-((r / r_c) ^ 3)))

/-- Accélération unifiée multi-échelles (du cœur `Kerr-MCDS` au régime galactique) :
`g_unified(r) = screenedEffectiveAcceleration (G * m(r) / r²) a₀(z) g_screen`. -/
noncomputable def unifiedMultiScaleAcceleration
    (G M r r_c a0_z g_screen : ℝ) : ℝ :=
  screenedEffectiveAcceleration (G * kerrRegularizedMass M r r_c / r ^ 2) a0_z g_screen

/-- Suppression exacte de la singularité centrale à l'origine : `m(0) = 0`. -/
theorem kerrRegularizedMass_zero (M r_c : ℝ) :
    kerrRegularizedMass M 0 r_c = 0 := by
  unfold kerrRegularizedMass
  simp

/-- Positivité stricte et saturation bornée par la masse totale `M` pour `r > 0`. -/
theorem kerrRegularizedMass_bounds
    {M r r_c : ℝ} (hM : 0 < M) (hr : 0 < r) (hrc : 0 < r_c) :
    0 < kerrRegularizedMass M r r_c ∧ kerrRegularizedMass M r r_c < M := by
  unfold kerrRegularizedMass
  have h_pos_ratio : 0 < (r / r_c) ^ 3 := pow_pos (div_pos hr hrc) 3
  have h_exp_lt : Real.exp (-((r / r_c) ^ 3)) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  have h_exp_pos : 0 < Real.exp (-((r / r_c) ^ 3)) := Real.exp_pos _
  have h_factor_pos : 0 < 1 - Real.exp (-((r / r_c) ^ 3)) := sub_pos.mpr h_exp_lt
  have h_factor_lt : 1 - Real.exp (-((r / r_c) ^ 3)) < 1 := by linarith
  refine ⟨mul_pos hM h_factor_pos, ?_⟩
  have h_mul := mul_lt_mul_of_pos_left h_factor_lt hM
  linarith

/-- Pour tout `r > 0`, l'accélération unifiée est strictement supérieure à
l'accélération newtonienne régularisée `G * m(r) / r²`. -/
theorem unifiedMultiScaleAcceleration_exceeds_regularized_newton
    {G M r r_c a0_z g_screen : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hr : 0 < r) (hrc : 0 < r_c)
    (ha0 : 0 < a0_z) (hgs : 0 < g_screen) :
    G * kerrRegularizedMass M r r_c / r ^ 2 <
      unifiedMultiScaleAcceleration G M r r_c a0_z g_screen := by
  unfold unifiedMultiScaleAcceleration
  have hm_pos := (kerrRegularizedMass_bounds hM hr hrc).1
  have hg_reg_pos : 0 < G * kerrRegularizedMass M r r_c / r ^ 2 := by positivity
  exact screened_acceleration_exceeds_baryonic hg_reg_pos ha0 hgs

/-- Hiérarchie complète en 3 régimes pour tout `r > 0` :
`0 < G * m(r) / r² < g_unified(r) < G * M / r² + √(a₀(z) * (G * M / r²))`. -/
theorem kerr_to_galactic_three_regime_hierarchy
    {G M r r_c a0_z g_screen : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hr : 0 < r) (hrc : 0 < r_c)
    (ha0 : 0 < a0_z) (hgs : 0 < g_screen) :
    0 < G * kerrRegularizedMass M r r_c / r ^ 2 ∧
      G * kerrRegularizedMass M r r_c / r ^ 2 <
        unifiedMultiScaleAcceleration G M r r_c a0_z g_screen ∧
      unifiedMultiScaleAcceleration G M r r_c a0_z g_screen <
        G * M / r ^ 2 + Real.sqrt (a0_z * (G * M / r ^ 2)) := by
  have hm := kerrRegularizedMass_bounds hM hr hrc
  have hg_reg_pos : 0 < G * kerrRegularizedMass M r r_c / r ^ 2 :=
    div_pos (mul_pos hG hm.1) (sq_pos_of_pos hr)
  have h_exceed :=
    unifiedMultiScaleAcceleration_exceeds_regularized_newton hG hM hr hrc ha0 hgs
  have h_lt_unscr :
      unifiedMultiScaleAcceleration G M r r_c a0_z g_screen <
        G * kerrRegularizedMass M r r_c / r ^ 2 +
          Real.sqrt (a0_z * (G * kerrRegularizedMass M r r_c / r ^ 2)) := by
    unfold unifiedMultiScaleAcceleration
    exact screened_acceleration_strictly_lt_unscreened hg_reg_pos ha0 hgs
  have hg_lt_N : G * kerrRegularizedMass M r r_c / r ^ 2 < G * M / r ^ 2 := by
    apply div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hm.2 hG) (sq_pos_of_pos hr)
  have h_sqrt_lt :
      Real.sqrt (a0_z * (G * kerrRegularizedMass M r r_c / r ^ 2)) <
        Real.sqrt (a0_z * (G * M / r ^ 2)) := by
    apply Real.sqrt_lt_sqrt (mul_nonneg ha0.le hg_reg_pos.le)
    exact mul_lt_mul_of_pos_left hg_lt_N ha0
  refine ⟨hg_reg_pos, h_exceed, ?_⟩
  linarith

#print axioms kerrRegularizedMass_zero
#print axioms kerrRegularizedMass_bounds
#print axioms unifiedMultiScaleAcceleration_exceeds_regularized_newton
#print axioms kerr_to_galactic_three_regime_hierarchy

end EDP079

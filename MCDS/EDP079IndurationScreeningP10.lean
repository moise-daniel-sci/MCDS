module

public import MCDS.EDP079HighRedshiftJWSTPredictionP10

@[expose] public section

namespace EDP079

/-! # Loi d'écrantage par induration non linéaire (EDP 079)

Ce module certifie l'écrantage de l'accélération active dans les disques
compacts à haute densité baryonique (`g_bar ≫ g_screen`) tout en préservant
le basculement infrarouge à faible accélération (`g_bar ≪ g_screen`).
-/

/-- Facteur d'écrantage issu de l'induration cubique :
`χ(g_bar) = 1 / √(1 + (g_bar / g_screen)²)`. -/
noncomputable def indurationScreeningFactor (g_bar g_screen : ℝ) : ℝ :=
  1 / Real.sqrt (1 + (g_bar / g_screen) ^ 2)

/-- Accélération effective écrantée :
`g_eff(g_bar) = g_bar + √(a₀(z) * g_bar) * χ(g_bar)`. -/
noncomputable def screenedEffectiveAcceleration (g_bar a0_z g_screen : ℝ) : ℝ :=
  g_bar + Real.sqrt (a0_z * g_bar) * indurationScreeningFactor g_bar g_screen

theorem indurationScreeningFactor_bounds
    (g_bar : ℝ) {g_screen : ℝ} (_hg_screen : 0 < g_screen) :
    0 < indurationScreeningFactor g_bar g_screen ∧
      indurationScreeningFactor g_bar g_screen ≤ 1 := by
  unfold indurationScreeningFactor
  have hsq : 0 ≤ (g_bar / g_screen) ^ 2 := sq_nonneg _
  have h1 : 1 ≤ 1 + (g_bar / g_screen) ^ 2 := by linarith
  have hsqrt_pos : 0 < Real.sqrt (1 + (g_bar / g_screen) ^ 2) := by positivity
  have hsqrt_ge : 1 ≤ Real.sqrt (1 + (g_bar / g_screen) ^ 2) := by
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + (g_bar / g_screen) ^ 2) := Real.sqrt_le_sqrt h1
  exact ⟨div_pos zero_lt_one hsqrt_pos, (div_le_one hsqrt_pos).mpr hsqrt_ge⟩

theorem screened_acceleration_exceeds_baryonic
    {g_bar a0_z g_screen : ℝ}
    (hg_bar : 0 < g_bar) (ha0 : 0 < a0_z) (hg_screen : 0 < g_screen) :
    g_bar < screenedEffectiveAcceleration g_bar a0_z g_screen := by
  unfold screenedEffectiveAcceleration
  have hχ := (indurationScreeningFactor_bounds g_bar hg_screen).1
  have hsqrt : 0 < Real.sqrt (a0_z * g_bar) := Real.sqrt_pos.mpr (mul_pos ha0 hg_bar)
  have hprod : 0 < Real.sqrt (a0_z * g_bar) * indurationScreeningFactor g_bar g_screen :=
    mul_pos hsqrt hχ
  linarith

theorem screened_acceleration_strictly_lt_unscreened
    {g_bar a0_z g_screen : ℝ}
    (hg_bar : 0 < g_bar) (ha0 : 0 < a0_z) (hg_screen : 0 < g_screen) :
    screenedEffectiveAcceleration g_bar a0_z g_screen <
      g_bar + Real.sqrt (a0_z * g_bar) := by
  unfold screenedEffectiveAcceleration indurationScreeningFactor
  have h_pos_ratio : 0 < (g_bar / g_screen) ^ 2 := sq_pos_of_pos (div_pos hg_bar hg_screen)
  have h_gt_one : 1 < 1 + (g_bar / g_screen) ^ 2 := by linarith
  have hsqrt_gt : 1 < Real.sqrt (1 + (g_bar / g_screen) ^ 2) := by
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + (g_bar / g_screen) ^ 2) := Real.sqrt_lt_sqrt zero_le_one h_gt_one
  have hχ_lt : 1 / Real.sqrt (1 + (g_bar / g_screen) ^ 2) < 1 :=
    (div_lt_one (lt_trans zero_lt_one hsqrt_gt)).mpr hsqrt_gt
  have hsqrt : 0 < Real.sqrt (a0_z * g_bar) := Real.sqrt_pos.mpr (mul_pos ha0 hg_bar)
  have hmul : Real.sqrt (a0_z * g_bar) * (1 / Real.sqrt (1 + (g_bar / g_screen) ^ 2)) <
      Real.sqrt (a0_z * g_bar) * 1 := mul_lt_mul_of_pos_left hχ_lt hsqrt
  linarith

theorem high_density_newtonian_recovery
    {g_bar a0_z g_screen : ℝ}
    (hg_bar : 0 < g_bar) (ha0 : 0 < a0_z) (hg_screen : 0 < g_screen) :
    (screenedEffectiveAcceleration g_bar a0_z g_screen - g_bar) / g_bar ≤
      (Real.sqrt (a0_z * g_bar) / g_bar) * (g_screen / g_bar) := by
  unfold screenedEffectiveAcceleration indurationScreeningFactor
  have h_ratio_pos : 0 < g_bar / g_screen := div_pos hg_bar hg_screen
  have h_sq_le : (g_bar / g_screen) ^ 2 ≤ 1 + (g_bar / g_screen) ^ 2 := by linarith
  have h_sqrt_le : g_bar / g_screen ≤ Real.sqrt (1 + (g_bar / g_screen) ^ 2) := by
    calc
      g_bar / g_screen = Real.sqrt ((g_bar / g_screen) ^ 2) :=
        (Real.sqrt_sq h_ratio_pos.le).symm
      _ ≤ Real.sqrt (1 + (g_bar / g_screen) ^ 2) := Real.sqrt_le_sqrt h_sq_le
  have h_inv_le : 1 / Real.sqrt (1 + (g_bar / g_screen) ^ 2) ≤ g_screen / g_bar := by
    have h1 : 1 / Real.sqrt (1 + (g_bar / g_screen) ^ 2) ≤ 1 / (g_bar / g_screen) :=
      one_div_le_one_div_of_le h_ratio_pos h_sqrt_le
    have h2 : 1 / (g_bar / g_screen) = g_screen / g_bar := by
      field_simp [ne_of_gt hg_bar, ne_of_gt hg_screen]
    linarith
  have h_coeff : 0 ≤ Real.sqrt (a0_z * g_bar) / g_bar := by positivity
  have h_eq :
      (g_bar + Real.sqrt (a0_z * g_bar) * (1 / Real.sqrt (1 + (g_bar / g_screen) ^ 2)) - g_bar) /
          g_bar =
        (Real.sqrt (a0_z * g_bar) / g_bar) * (1 / Real.sqrt (1 + (g_bar / g_screen) ^ 2)) := by
    ring
  rw [h_eq]
  exact mul_le_mul_of_nonneg_left h_inv_le h_coeff

#print axioms indurationScreeningFactor_bounds
#print axioms screened_acceleration_exceeds_baryonic
#print axioms screened_acceleration_strictly_lt_unscreened
#print axioms high_density_newtonian_recovery

end EDP079

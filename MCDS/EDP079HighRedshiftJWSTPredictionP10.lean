module

public import MCDS.EDP079AnalyticalA0AndCoupledSpectrumP10

@[expose] public section

namespace EDP079

/-! # Prédiction à haut redshift (JWST) : `a₀(z) = c H(z)/(2π)` et décalage BTFR

Ce module certifie le quatrième verrou :
1. Le paramètre de Hubble normalisé `E(z) = H(z)/H₀` (modèle plat de référence
   `flatHubbleE` avec `E(0) = 1` et `E(z) > 1` pour `z > 0`) et l'accélération
   critique dépendante du redshift `a0_z c H₀ Ez = derivedCriticalAcceleration c (H₀ * Ez)`.
2. Le théorème d'amplification à haut redshift (`high_redshift_a0_enhancement`) :
   `a0_z c H₀ Ez > derivedCriticalAcceleration c H₀` pour `Ez > 1`.
3. La loi de décalage de la vitesse asymptotique de Tully-Fisher baryonique
   (`btfr_velocity_fourth_power_shift`) : `(v_z / v_0)^4 = Ez` et `v_z > v_0`.
4. La positivité de l'écart discriminant minimal en régime infrarouge profond
   (`jwst_discriminant_gap_pos`).
-/

/-- Paramètre de Hubble normalisé `E(z) = √(Ω_m (1 + z)³ + (1 - Ω_m))`. -/
noncomputable def flatHubbleE (Ω_m z : ℝ) : ℝ :=
  Real.sqrt (Ω_m * (1 + z) ^ 3 + (1 - Ω_m))

theorem flatHubbleE_zero (Ω_m : ℝ) : flatHubbleE Ω_m 0 = 1 := by
  unfold flatHubbleE
  have h : Ω_m * (1 + (0 : ℝ)) ^ 3 + (1 - Ω_m) = 1 := by ring
  rw [h, Real.sqrt_one]

theorem flatHubbleE_gt_one {Ω_m z : ℝ} (hΩ : 0 < Ω_m) (hz : 0 < z) :
    1 < flatHubbleE Ω_m z := by
  unfold flatHubbleE
  have h_gt : 1 < Ω_m * (1 + z) ^ 3 + (1 - Ω_m) := by
    have h1z : 1 < 1 + z := by linarith
    have hz1 : 1 < (1 + z) ^ 3 := one_lt_pow₀ h1z (by decide : 3 ≠ 0)
    have hmul : Ω_m * 1 < Ω_m * (1 + z) ^ 3 := mul_lt_mul_of_pos_left hz1 hΩ
    linarith
  calc
    (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ < Real.sqrt (Ω_m * (1 + z) ^ 3 + (1 - Ω_m)) := Real.sqrt_lt_sqrt zero_le_one h_gt

/-- Accélération critique dépendante du redshift :
`a₀(z) = c * (H₀ * E(z)) / (2 * π)`. -/
noncomputable def a0_z (c H₀ Ez : ℝ) : ℝ :=
  derivedCriticalAcceleration c (H₀ * Ez)

theorem a0_z_at_one (c H₀ : ℝ) :
    a0_z c H₀ 1 = derivedCriticalAcceleration c H₀ := by
  unfold a0_z
  rw [mul_one]

/-- Théorème d'amplification à haut redshift :
pour `c > 0`, `H₀ > 0` et `Ez > 1`, l'accélération critique `a₀(z)` dépasse
strictement sa valeur locale `a₀(0)`. -/
theorem high_redshift_a0_enhancement
    {c H₀ Ez : ℝ} (hc : 0 < c) (hH0 : 0 < H₀) (hEz : 1 < Ez) :
    derivedCriticalAcceleration c H₀ < a0_z c H₀ Ez := by
  unfold a0_z derivedCriticalAcceleration
  have hmul : c * H₀ < c * (H₀ * Ez) := by
    have hH : H₀ < H₀ * Ez := lt_mul_of_one_lt_right hH0 hEz
    exact mul_lt_mul_of_pos_left hH hc
  exact div_lt_div_of_pos_right hmul (by positivity)

/-- Loi de décalage de la vitesse asymptotique de Tully-Fisher baryonique (BTFR) :
si `v_z⁴ = G * M_b * a₀(z)` et `v_0⁴ = G * M_b * a₀(0)`, alors `(v_z / v_0)⁴ = Ez`
et `v_z > v_0` dès que `Ez > 1`. -/
theorem btfr_velocity_fourth_power_shift
    {c H₀ Ez G M_b v_z v_0 : ℝ}
    (hc : 0 < c) (hH0 : 0 < H₀) (hEz : 1 < Ez)
    (hG : 0 < G) (hMb : 0 < M_b)
    (hvz_nonneg : 0 ≤ v_z) (hv0_pos : 0 < v_0)
    (hvz_eq : v_z ^ 4 = G * M_b * a0_z c H₀ Ez)
    (hv0_eq : v_0 ^ 4 = G * M_b * derivedCriticalAcceleration c H₀) :
    (v_z / v_0) ^ 4 = Ez ∧ v_0 < v_z := by
  have ha0_pos : 0 < derivedCriticalAcceleration c H₀ :=
    derivedCriticalAcceleration_pos hc hH0
  have h_scale : a0_z c H₀ Ez = Ez * derivedCriticalAcceleration c H₀ := by
    unfold a0_z derivedCriticalAcceleration
    ring
  have h_ratio : (v_z / v_0) ^ 4 = Ez := by
    rw [div_pow, hvz_eq, hv0_eq, h_scale]
    have hden_ne : G * M_b * derivedCriticalAcceleration c H₀ ≠ 0 := by positivity
    field_simp [hden_ne]
  have h_lt : v_0 < v_z := by
    by_contra h_le
    push Not at h_le
    have h_div_le : v_z / v_0 ≤ 1 := (div_le_one hv0_pos).mpr h_le
    have h_div_nonneg : 0 ≤ v_z / v_0 := div_nonneg hvz_nonneg hv0_pos.le
    have h_pow_le : (v_z / v_0) ^ 4 ≤ 1 := by
      have h1 : (v_z / v_0) ^ 4 ≤ 1 ^ 4 := pow_le_pow_left₀ h_div_nonneg h_div_le 4
      simpa using h1
    linarith
  exact ⟨h_ratio, h_lt⟩

/-- Borne de discriminabilité minimale en régime infrarouge profond :
`Δg = √(g_bar * a₀(z)) - √(g_bar * a₀(0)) > 0` pour `g_bar > 0` et `Ez > 1`. -/
theorem jwst_discriminant_gap_pos
    {c H₀ Ez g_bar : ℝ}
    (hc : 0 < c) (hH0 : 0 < H₀) (hEz : 1 < Ez) (hg : 0 < g_bar) :
    0 < Real.sqrt (g_bar * a0_z c H₀ Ez) -
      Real.sqrt (g_bar * derivedCriticalAcceleration c H₀) := by
  have ha0_pos : 0 < derivedCriticalAcceleration c H₀ :=
    derivedCriticalAcceleration_pos hc hH0
  have ha0_lt : derivedCriticalAcceleration c H₀ < a0_z c H₀ Ez :=
    high_redshift_a0_enhancement hc hH0 hEz
  have hprod_lt :
      g_bar * derivedCriticalAcceleration c H₀ < g_bar * a0_z c H₀ Ez :=
    mul_lt_mul_of_pos_left ha0_lt hg
  have hsqrt_lt :
      Real.sqrt (g_bar * derivedCriticalAcceleration c H₀) <
        Real.sqrt (g_bar * a0_z c H₀ Ez) :=
    Real.sqrt_lt_sqrt (by positivity) hprod_lt
  linarith

#print axioms flatHubbleE
#print axioms flatHubbleE_zero
#print axioms flatHubbleE_gt_one
#print axioms a0_z
#print axioms high_redshift_a0_enhancement
#print axioms btfr_velocity_fourth_power_shift
#print axioms jwst_discriminant_gap_pos

end EDP079

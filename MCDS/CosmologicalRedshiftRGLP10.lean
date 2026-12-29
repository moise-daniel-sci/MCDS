module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import MCDS.EDP079HighRedshiftJWSTPredictionP10
public import MCDS.DanielEquationAndRGLP10

@[expose] public section

/-!
# CosmologicalRedshiftRGLP10.lean
Formalisation Lean 4 du **Chantier 4 (Cosmologie à haut redshift JWST & Équation de Daniel)** :
Couplage entre l'expansion normalisée `flatHubbleE Ω_m z` (`MCDS.EDP079HighRedshiftJWSTPredictionP10`)
et la vitesse locale du vide actif `c_loc(z)` (`MCDS.DanielEquationAndRGLP10`).

Certifie :
1. À `z = 0`, `cosmoLocalSpeed c Ω_m 0 = c` et `m_eff(0) = E / c²`.
2. Pour tout `z > 0` (`Ω_m > 0`), `cosmoLocalSpeed c Ω_m z < c`, ce qui amplifie
   strictement la masse effective de Daniel : `m_eff(z) = flatHubbleE Ω_m z * (E / c²) > E / c²`.
3. Monotonie stricte en `z` (`0 ≤ z₁ < z₂ ⇒ m_eff(z₁) < m_eff(z₂)`).
4. Théorème couplé JWST : à haut redshift (`z > 0`), l'accélération critique `a₀(z)`
   et la masse inertielle effective `m_eff(z)` croissent conjointement.
-/

namespace DanielCosmoRGL

open EDP079 DanielRGL

/-- Vitesse de phase locale cosmologique du vide actif :
    `c_loc(z) = c / √(E(z))`, où `E(z) = flatHubbleE Ω_m z`. -/
noncomputable def cosmoLocalSpeed (c Ω_m z : ℝ) : ℝ :=
  c / Real.sqrt (flatHubbleE Ω_m z)

-- THÉORÈME 1 (Limite locale `z = 0` : `c_loc(0) = c` et `m_eff(0) = E / c²`) :
theorem cosmoLocalSpeed_zero (c Ω_m E : ℝ) :
    cosmoLocalSpeed c Ω_m 0 = c ∧
      danielEffectiveMass E (cosmoLocalSpeed c Ω_m 0) = E / c ^ 2 := by
  have hc0 : cosmoLocalSpeed c Ω_m 0 = c := by
    unfold cosmoLocalSpeed
    rw [flatHubbleE_zero, Real.sqrt_one, div_one]
  exact ⟨hc0, by rw [hc0]; exact correspondence_cold_vacuum_limit E c⟩

lemma flatHubbleE_pos {Ω_m z : ℝ} (hΩ : 0 < Ω_m) (hz : 0 ≤ z) :
    0 < flatHubbleE Ω_m z := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [flatHubbleE_zero]
    exact zero_lt_one
  · exact lt_trans zero_lt_one (flatHubbleE_gt_one hΩ (lt_of_le_of_ne hz (Ne.symm hz0)))

-- THÉORÈME 2 (Amplification de masse de Daniel à haut redshift `z > 0`) :
-- Pour `Ω_m > 0` et `z > 0`, `c_loc(z) < c` et `m_eff(z) = E(z) * (E / c²) > E / c²`.
theorem high_redshift_daniel_mass_amplification
    {E c Ω_m z : ℝ} (hE : 0 < E) (hc : 0 < c) (hΩ : 0 < Ω_m) (hz : 0 < z) :
    cosmoLocalSpeed c Ω_m z < c ∧
      danielEffectiveMass E (cosmoLocalSpeed c Ω_m z) = flatHubbleE Ω_m z * (E / c ^ 2) ∧
      E / c ^ 2 < danielEffectiveMass E (cosmoLocalSpeed c Ω_m z) := by
  have hE_gt : 1 < flatHubbleE Ω_m z := flatHubbleE_gt_one hΩ hz
  have hE_pos : 0 < flatHubbleE Ω_m z := lt_trans zero_lt_one hE_gt
  have h_sqrt_gt : 1 < Real.sqrt (flatHubbleE Ω_m z) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (flatHubbleE Ω_m z) := Real.sqrt_lt_sqrt zero_le_one hE_gt
  have h_sqrt_pos : 0 < Real.sqrt (flatHubbleE Ω_m z) := lt_trans zero_lt_one h_sqrt_gt
  have h_slow : cosmoLocalSpeed c Ω_m z < c := by
    unfold cosmoLocalSpeed
    exact div_lt_self hc h_sqrt_gt
  have h_cloc_pos : 0 < cosmoLocalSpeed c Ω_m z := div_pos hc h_sqrt_pos
  have h_eq : danielEffectiveMass E (cosmoLocalSpeed c Ω_m z) =
      flatHubbleE Ω_m z * (E / c ^ 2) := by
    unfold danielEffectiveMass cosmoLocalSpeed
    have hc_ne : c ≠ 0 := ne_of_gt hc
    have h_sq : Real.sqrt (flatHubbleE Ω_m z) ^ 2 = flatHubbleE Ω_m z :=
      Real.sq_sqrt hE_pos.le
    have hs_ne : Real.sqrt (flatHubbleE Ω_m z) ≠ 0 := ne_of_gt h_sqrt_pos
    field_simp [hc_ne, hs_ne]
    rw [h_sq]
  exact ⟨h_slow, h_eq, vacuum_slowdown_amplifies_mass hE h_cloc_pos h_slow⟩

-- THÉORÈME 3 (Croissance monotone en redshift : `0 ≤ z₁ < z₂ ⇒ m_eff(z₁) < m_eff(z₂)`) :
theorem cosmo_mass_strictMono_redshift
    {E c Ω_m z₁ z₂ : ℝ} (hE : 0 < E) (hc : 0 < c) (hΩ : 0 < Ω_m)
    (hz₁ : 0 ≤ z₁) (hz₁₂ : z₁ < z₂) :
    danielEffectiveMass E (cosmoLocalSpeed c Ω_m z₁) <
      danielEffectiveMass E (cosmoLocalSpeed c Ω_m z₂) := by
  have hE12 : flatHubbleE Ω_m z₁ < flatHubbleE Ω_m z₂ := by
    unfold flatHubbleE
    refine Real.sqrt_lt_sqrt ?_ ?_
    · have h1z : 1 ≤ (1 + z₁) ^ 3 := one_le_pow₀ (by linarith)
      nlinarith
    · have h_lt : 1 + z₁ < 1 + z₂ := by linarith
      have h_nonneg : 0 ≤ 1 + z₁ := by linarith
      have h_pow : (1 + z₁) ^ 3 < (1 + z₂) ^ 3 :=
        pow_lt_pow_left₀ h_lt h_nonneg (by decide : 3 ≠ 0)
      nlinarith
  have h_eq1 : danielEffectiveMass E (cosmoLocalSpeed c Ω_m z₁) =
      flatHubbleE Ω_m z₁ * (E / c ^ 2) := by
    by_cases h0 : z₁ = 0
    · subst h0
      rw [(cosmoLocalSpeed_zero c Ω_m E).2, flatHubbleE_zero, one_mul]
    · exact (high_redshift_daniel_mass_amplification hE hc hΩ
        (lt_of_le_of_ne hz₁ (Ne.symm h0))).2.1
  have h_eq2 : danielEffectiveMass E (cosmoLocalSpeed c Ω_m z₂) =
      flatHubbleE Ω_m z₂ * (E / c ^ 2) :=
    (high_redshift_daniel_mass_amplification hE hc hΩ (lt_of_le_of_lt hz₁ hz₁₂)).2.1
  rw [h_eq1, h_eq2]
  exact mul_lt_mul_of_pos_right hE12 (div_pos hE (sq_pos_of_pos hc))

-- THÉORÈME 4 (Prédiction conjointe JWST : `a₀(z)` ET `m_eff(z)` amplifiés pour `z > 0`) :
theorem jwst_joint_a0_and_daniel_mass_enhancement
    {E c H₀ Ω_m z : ℝ}
    (hE : 0 < E) (hc : 0 < c) (hH0 : 0 < H₀) (hΩ : 0 < Ω_m) (hz : 0 < z) :
    derivedCriticalAcceleration c H₀ < a0_z c H₀ (flatHubbleE Ω_m z) ∧
      danielEffectiveMass E (cosmoLocalSpeed c Ω_m 0) <
        danielEffectiveMass E (cosmoLocalSpeed c Ω_m z) := by
  have hEz : 1 < flatHubbleE Ω_m z := flatHubbleE_gt_one hΩ hz
  refine ⟨high_redshift_a0_enhancement hc hH0 hEz, ?_⟩
  rw [(cosmoLocalSpeed_zero c Ω_m E).2]
  exact (high_redshift_daniel_mass_amplification hE hc hΩ hz).2.2

#print axioms cosmoLocalSpeed_zero
#print axioms high_redshift_daniel_mass_amplification
#print axioms cosmo_mass_strictMono_redshift
#print axioms jwst_joint_a0_and_daniel_mass_enhancement

end DanielCosmoRGL

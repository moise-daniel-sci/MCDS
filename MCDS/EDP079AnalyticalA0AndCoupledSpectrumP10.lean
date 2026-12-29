module

public import Mathlib

@[expose] public section

namespace EDP079

/-! # Dérivation analytique de `a₀` et spectre réel couplé de l'EDP 079

Ce module formalise deux résultats certifiés levant les verrous 2 et 3 :
1. Dérivation analytique de l'échelle critique `a₀ = (c * H0) / (2 * π)` :
   positivité stricte, loi d'échelle linéaire en `H0` et équivalence exacte
   de basculement infrarouge/newtonien.
2. Spectre réel couplé complet intégrant la rigidité renormalisée `(1 + c_eff) k²`,
   la rigidité biharmonique `ℓ_UV² k⁴` et le décalage convectif `κ k` :
   - brisure exacte de symétrie gauche/droite `ω_coupled(k) - ω_coupled(-k) = 2 κ k` ;
   - déviation stricte du rapport de fréquences couplé par rapport à la loi
     biharmonique libre `(k / k₀)²`.
-/

/-- Accélération critique dérivée `a₀ = (c * H0) / (2 * π)`. -/
noncomputable def derivedCriticalAcceleration (c H0 : ℝ) : ℝ :=
  (c * H0) / (2 * Real.pi)

theorem derivedCriticalAcceleration_pos
    {c H0 : ℝ} (hc : 0 < c) (hH0 : 0 < H0) :
    0 < derivedCriticalAcceleration c H0 := by
  unfold derivedCriticalAcceleration
  positivity

theorem derivedCriticalAcceleration_scale_H0
    (c H0 α : ℝ) :
    derivedCriticalAcceleration c (α * H0) =
      α * derivedCriticalAcceleration c H0 := by
  unfold derivedCriticalAcceleration
  ring

/-- Identité de basculement infrarouge/newtonien :
pour `g_bar > 0` et `g_vac ≥ 0`, l'asymptote infrarouge `g_vac = √(a₀ * g_bar)`
équivaut à `g_vac² / g_bar = (c * H0) / (2 * π)`. -/
theorem infrared_newtonian_crossover_iff
    {c H0 g_bar g_vac : ℝ}
    (hc : 0 < c) (hH0 : 0 < H0) (hg_bar : 0 < g_bar) (hg_vac : 0 ≤ g_vac) :
    g_vac = Real.sqrt (derivedCriticalAcceleration c H0 * g_bar) ↔
      g_vac ^ 2 / g_bar = (c * H0) / (2 * Real.pi) := by
  have ha0 : 0 < derivedCriticalAcceleration c H0 :=
    derivedCriticalAcceleration_pos hc hH0
  have hprod : 0 ≤ derivedCriticalAcceleration c H0 * g_bar := by positivity
  have hg_ne : g_bar ≠ 0 := ne_of_gt hg_bar
  constructor
  · intro h
    rw [h, Real.sq_sqrt hprod]
    unfold derivedCriticalAcceleration
    field_simp [hg_ne]
  · intro h
    have hsq : g_vac ^ 2 = derivedCriticalAcceleration c H0 * g_bar := by
      unfold derivedCriticalAcceleration
      rw [← h]
      field_simp [hg_ne]
    rw [← Real.sqrt_sq hg_vac, hsq]

/-- Fréquence élastique-biharmonique couplée :
`√((1 + c_eff) * k² + ℓ_UV² * k⁴)`. -/
noncomputable def coupledElasticFreq (c_eff ell_UV k : ℝ) : ℝ :=
  Real.sqrt ((1 + c_eff) * k ^ 2 + ell_UV ^ 2 * k ^ 4)

/-- Relation de dispersion couplée complète de l'EDP 079 :
`ω_coupled(k) = κ * k + √((1 + c_eff) * k² + ℓ_UV² * k⁴)`. -/
noncomputable def coupledDispersionOmega (κ c_eff ell_UV k : ℝ) : ℝ :=
  κ * k + coupledElasticFreq c_eff ell_UV k

theorem coupledElasticFreq_neg (c_eff ell_UV k : ℝ) :
    coupledElasticFreq c_eff ell_UV (-k) = coupledElasticFreq c_eff ell_UV k := by
  unfold coupledElasticFreq
  ring_nf

/-- Écart exact de symétrie gauche/droite induit par le transport convectif :
`ω_coupled(k) - ω_coupled(-k) = 2 * κ * k`. -/
theorem coupledDispersionOmega_convective_asymmetry
    (κ c_eff ell_UV k : ℝ) :
    coupledDispersionOmega κ c_eff ell_UV k -
      coupledDispersionOmega κ c_eff ell_UV (-k) = 2 * κ * k := by
  unfold coupledDispersionOmega
  rw [coupledElasticFreq_neg]
  ring

/-- Brisure stricte de symétrie fréquentielle gauche/droite pour `κ ≠ 0` et `k ≠ 0`. -/
theorem coupledDispersionOmega_symmetry_broken
    {κ c_eff ell_UV k : ℝ} (hκ : κ ≠ 0) (hk : k ≠ 0) :
    coupledDispersionOmega κ c_eff ell_UV k ≠
      coupledDispersionOmega κ c_eff ell_UV (-k) := by
  intro h_eq
  have h_diff := coupledDispersionOmega_convective_asymmetry κ c_eff ell_UV k
  rw [h_eq, sub_self] at h_diff
  have hmul : 2 * κ * k = 0 := h_diff.symm
  have hκk : κ * k = 0 := by linarith
  rcases mul_eq_zero.mp hκk with h1 | h2
  · exact hκ h1
  · exact hk h2

/-- Signature spectrale discriminante (secteur sans décalage convectif `κ = 0`) :
pour `0 < c_eff`, `0 < ell_UV`, `0 < k₀ < k`, le rapport de fréquences couplé
`ω_coupled(k) / ω_coupled(k₀)` est strictement inférieur à la loi libre `(k / k₀)²`,
et donc dévie strictement de `(k / k₀)²`. -/
theorem coupled_freq_ratio_strict_lt_free_law
    {c_eff ell_UV k k₀ : ℝ}
    (hc : 0 < c_eff) (hell : 0 < ell_UV) (hk₀ : 0 < k₀) (hk : k₀ < k) :
    coupledDispersionOmega 0 c_eff ell_UV k /
        coupledDispersionOmega 0 c_eff ell_UV k₀ < (k / k₀) ^ 2 ∧
      coupledDispersionOmega 0 c_eff ell_UV k /
        coupledDispersionOmega 0 c_eff ell_UV k₀ ≠ (k / k₀) ^ 2 := by
  have hk_pos : 0 < k := lt_trans hk₀ hk
  have h1c : 0 < 1 + c_eff := by linarith
  have hnum_pos : 0 < (1 + c_eff) * k ^ 2 + ell_UV ^ 2 * k ^ 4 := by positivity
  have hden_pos : 0 < (1 + c_eff) * k₀ ^ 2 + ell_UV ^ 2 * k₀ ^ 4 := by positivity
  have hsq_lt : k₀ ^ 2 < k ^ 2 := by nlinarith
  have h_lhs_nonneg :
      0 ≤ coupledDispersionOmega 0 c_eff ell_UV k /
        coupledDispersionOmega 0 c_eff ell_UV k₀ := by
    unfold coupledDispersionOmega coupledElasticFreq
    positivity
  have h_rhs_pos : 0 < (k / k₀) ^ 2 := by positivity
  have h_sq_ratio_lt :
      (coupledDispersionOmega 0 c_eff ell_UV k /
          coupledDispersionOmega 0 c_eff ell_UV k₀) ^ 2 < ((k / k₀) ^ 2) ^ 2 := by
    unfold coupledDispersionOmega coupledElasticFreq
    simp only [zero_mul, zero_add]
    rw [div_pow, Real.sq_sqrt hnum_pos.le, Real.sq_sqrt hden_pos.le]
    have h_free_sq : ((k / k₀) ^ 2) ^ 2 = k ^ 4 / k₀ ^ 4 := by ring
    rw [h_free_sq, div_lt_div_iff₀ hden_pos (by positivity)]
    have h_diff :
        k ^ 4 * ((1 + c_eff) * k₀ ^ 2 + ell_UV ^ 2 * k₀ ^ 4) -
          ((1 + c_eff) * k ^ 2 + ell_UV ^ 2 * k ^ 4) * k₀ ^ 4 =
        (1 + c_eff) * k ^ 2 * k₀ ^ 2 * (k ^ 2 - k₀ ^ 2) := by ring
    have h_pos_diff : 0 < (1 + c_eff) * k ^ 2 * k₀ ^ 2 * (k ^ 2 - k₀ ^ 2) := by
      have hk2 : 0 < k ^ 2 - k₀ ^ 2 := sub_pos.mpr hsq_lt
      positivity
    linarith
  have h_lt :
      coupledDispersionOmega 0 c_eff ell_UV k /
        coupledDispersionOmega 0 c_eff ell_UV k₀ < (k / k₀) ^ 2 := by
    by_contra h_ge
    push Not at h_ge
    have h_pow : ((k / k₀) ^ 2) ^ 2 ≤
        (coupledDispersionOmega 0 c_eff ell_UV k /
          coupledDispersionOmega 0 c_eff ell_UV k₀) ^ 2 :=
      pow_le_pow_left₀ h_rhs_pos.le h_ge 2
    linarith
  exact ⟨h_lt, ne_of_lt h_lt⟩

#print axioms derivedCriticalAcceleration
#print axioms derivedCriticalAcceleration_pos
#print axioms derivedCriticalAcceleration_scale_H0
#print axioms infrared_newtonian_crossover_iff
#print axioms coupledDispersionOmega_convective_asymmetry
#print axioms coupledDispersionOmega_symmetry_broken
#print axioms coupled_freq_ratio_strict_lt_free_law

end EDP079

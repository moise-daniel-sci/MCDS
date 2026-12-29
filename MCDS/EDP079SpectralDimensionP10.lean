module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace EDP079

/-- Inverse participation ratio for finitely many modal energies.
The theorems below state the nonzero-energy domain explicitly. -/
noncomputable def edp079EffectiveSpectralDimension {N : ℕ} (E : Fin N → ℝ) : ℝ :=
  (∑ i, E i) ^ 2 / ∑ i, E i ^ 2

private theorem sum_sq_pos {N : ℕ} (E : Fin N → ℝ)
    (hE : 0 < ∑ i, E i) : 0 < ∑ i, E i ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ E (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hcs
  have hn : 0 ≤ ∑ i, E i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (E i)
  have hs : 0 < (∑ i, E i) ^ 2 := sq_pos_of_pos hE
  have hc : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  nlinarith

theorem edp079_effective_spectral_dimension_scale {N : ℕ}
    (E : Fin N → ℝ) (hE : 0 < ∑ i, E i) {r : ℝ} (hr : 0 < r) :
    edp079EffectiveSpectralDimension (fun i => r * E i) =
      edp079EffectiveSpectralDimension E := by
  have hden := ne_of_gt (sum_sq_pos E hE)
  have hr' := ne_of_gt hr
  simp only [edp079EffectiveSpectralDimension, ← Finset.mul_sum, mul_pow]
  field_simp

theorem edp079_effective_spectral_dimension_bounds {N : ℕ}
    (E : Fin N → ℝ) (hE : ∀ i, 0 ≤ E i) (hs : 0 < ∑ i, E i) :
    1 ≤ edp079EffectiveSpectralDimension E ∧
      edp079EffectiveSpectralDimension E ≤ N := by
  have hd := sum_sq_pos E hs
  have hlo : (∑ i, E i ^ 2) ≤ (∑ i, E i) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => hE i)
  have hhi := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ E (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at hhi
  unfold edp079EffectiveSpectralDimension
  exact ⟨(le_div_iff₀ hd).2 (by simpa using hlo),
    (div_le_iff₀ hd).2 (by simpa [mul_comm] using hhi)⟩

/-- A positive single-mode energy has effective dimension one. -/
theorem edp079_effective_spectral_dimension_single {N : ℕ}
    (i : Fin N) (e : ℝ) (he : 0 < e) :
    edp079EffectiveSpectralDimension (fun j => if j = i then e else 0) = 1 := by
  classical
  simp only [edp079EffectiveSpectralDimension, ite_pow, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact div_self (pow_ne_zero _ (ne_of_gt he))

/-- Two different modes with the same positive energy have dimension two. -/
theorem edp079_effective_spectral_dimension_two {N : ℕ}
    (i j : Fin N) (hij : i ≠ j) (e : ℝ) (he : 0 < e) :
    edp079EffectiveSpectralDimension
      (fun k => (if k = i then e else 0) + (if k = j then e else 0)) = 2 := by
  classical
  have hsq (k : Fin N) :
      ((if k = i then e else 0) + (if k = j then e else 0)) ^ 2 =
        (if k = i then e ^ 2 else 0) + (if k = j then e ^ 2 else 0) := by
    by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all
  simp only [edp079EffectiveSpectralDimension, Finset.sum_add_distrib, hsq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hne : e ≠ 0 := ne_of_gt he
  field_simp
  ring

#print axioms edp079EffectiveSpectralDimension
#print axioms edp079_effective_spectral_dimension_scale
#print axioms edp079_effective_spectral_dimension_bounds
#print axioms edp079_effective_spectral_dimension_single
#print axioms edp079_effective_spectral_dimension_two

end EDP079

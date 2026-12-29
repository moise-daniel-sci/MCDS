module

public import Mathlib

@[expose] public section

namespace EDP079

/-- Two different symmetric Gram representations of the same nonnegative
quartic. The monomial coordinates obey `z₀ z₂ = z₁²`. -/
theorem edp079_quartic_gram_nonunique (a b : ℝ) :
    (a ^ 2) ^ 2 + (b ^ 2) ^ 2 =
      (a ^ 2) ^ 2 + (b ^ 2) ^ 2 +
        2 * (a ^ 2) * (b ^ 2) - 2 * (a * b) ^ 2 := by
  ring

/-- The second representation has a strictly negative rational direction,
but that direction cannot be realized by quadratic monomials. -/
theorem edp079_negative_gram_direction_not_modal :
    (0 : ℝ) ^ 2 + 0 ^ 2 + 2 * 0 * 0 - 2 * 1 ^ 2 < 0 ∧
      ¬ ∃ a b : ℝ, a ^ 2 = 0 ∧ a * b = 1 ∧ b ^ 2 = 0 := by
  constructor
  · norm_num
  · rintro ⟨a, b, ha, hab, _⟩
    have ha0 : a = 0 := by nlinarith [sq_nonneg a]
    rw [ha0, zero_mul] at hab
    norm_num at hab

/-- In contrast, the represented quartic remains nonnegative for all modes. -/
theorem edp079_indefinite_gram_nonnegative_on_modes (a b : ℝ) :
    0 ≤ (a ^ 2) ^ 2 + (b ^ 2) ^ 2 +
      2 * (a ^ 2) * (b ^ 2) - 2 * (a * b) ^ 2 := by
  rw [← edp079_quartic_gram_nonunique]
  positivity

#print axioms edp079_quartic_gram_nonunique
#print axioms edp079_negative_gram_direction_not_modal
#print axioms edp079_indefinite_gram_nonnegative_on_modes

end EDP079

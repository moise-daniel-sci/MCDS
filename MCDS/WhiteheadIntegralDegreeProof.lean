import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace MCDS.WhiteheadIntegralDegreeProof

open Real MeasureTheory intervalIntegral

noncomputable def hopfRadialProfile (w : ℕ) (η : ℝ) : ℝ :=
  (Real.sin η) ^ (2 * w) / ((Real.cos η) ^ 2 + (Real.sin η) ^ (2 * w))

noncomputable def hopfRadialProfileDeriv (w : ℕ) (η : ℝ) : ℝ :=
  let D := (Real.cos η) ^ 2 + (Real.sin η) ^ (2 * w)
  let num' := ((2 * w : ℕ) : ℝ) * (Real.sin η) ^ (2 * w - 1) * Real.cos η
  let den' := -2 * Real.cos η * Real.sin η + num'
  (num' * D - (Real.sin η) ^ (2 * w) * den') / D ^ 2

lemma hopfRadialProfile_denom_pos (w : ℕ) (η : ℝ) :
    0 < (Real.cos η) ^ 2 + (Real.sin η) ^ (2 * w) := by
  have h1 : 0 ≤ (Real.cos η) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (Real.sin η) ^ (2 * w) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg _) w
  by_cases hc : Real.cos η = 0
  · have hsin_sq : Real.sin η ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq η
      rw [hc] at this
      linarith
    have hsin_pow : (Real.sin η) ^ (2 * w) = 1 := by
      rw [pow_mul, hsin_sq, one_pow]
    linarith
  · have hc_pos : 0 < (Real.cos η) ^ 2 := sq_pos_of_ne_zero hc
    linarith

lemma hopfRadialProfile_boundary_values (w : ℕ) (hw : 1 ≤ w) :
    hopfRadialProfile w 0 = 0 ∧ hopfRadialProfile w (Real.pi / 2) = 1 := by
  unfold hopfRadialProfile
  refine ⟨?_, ?_⟩
  · have h2w : 2 * w ≠ 0 := by omega
    simp [Real.sin_zero, Real.cos_zero, zero_pow h2w]
  · simp [Real.sin_pi_div_two, Real.cos_pi_div_two]

lemma hopfRadialProfile_hasDerivAt (w : ℕ) (η : ℝ) :
    HasDerivAt (hopfRadialProfile w) (hopfRadialProfileDeriv w η) η := by
  unfold hopfRadialProfile hopfRadialProfileDeriv
  have hsin : HasDerivAt (fun t => (Real.sin t) ^ (2 * w))
      (((2 * w : ℕ) : ℝ) * (Real.sin η) ^ (2 * w - 1) * Real.cos η) η :=
    (hasDerivAt_pow (2 * w) (Real.sin η)).comp η (Real.hasDerivAt_sin η)
  have hcos : HasDerivAt (fun t => (Real.cos t) ^ 2) (-2 * Real.cos η * Real.sin η) η := by
    have h1 := (hasDerivAt_pow 2 (Real.cos η)).comp η (Real.hasDerivAt_cos η)
    convert h1 using 1
    · rfl
    · simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
  have hden := hcos.add hsin
  exact hsin.div hden (hopfRadialProfile_denom_pos w η).ne'

lemma hopfRadialProfile_deriv_continuous (w : ℕ) :
    Continuous (hopfRadialProfileDeriv w) := by
  unfold hopfRadialProfileDeriv
  refine Continuous.div ?_ ?_ (fun η => pow_ne_zero 2 (hopfRadialProfile_denom_pos w η).ne')
  · fun_prop
  · fun_prop

theorem radial_profile_derivative_integral_eq_one (w : ℕ) (hw : 1 ≤ w) :
    (∫ η in (0 : ℝ)..(Real.pi / 2), hopfRadialProfileDeriv w η) = 1 := by
  have h_ftc := integral_eq_sub_of_hasDerivAt
    (fun η _ => hopfRadialProfile_hasDerivAt w η)
    ((hopfRadialProfile_deriv_continuous w).intervalIntegrable 0 (Real.pi / 2))
  rw [h_ftc, (hopfRadialProfile_boundary_values w hw).2,
    (hopfRadialProfile_boundary_values w hw).1, sub_zero]

theorem whitehead_and_geometric_degree_integral_equals_w (w : ℕ) (hw : 1 ≤ w) :
    let deg_integral : ℝ :=
      (1 / (2 * Real.pi ^ 2)) *
        (∫ _φ₁ in (0 : ℝ)..(2 * Real.pi),
          (∫ _φ₂ in (0 : ℝ)..(2 * Real.pi),
            (∫ η in (0 : ℝ)..(Real.pi / 2), (w : ℝ) * (1 / 2 : ℝ) * hopfRadialProfileDeriv w η)))
    let whitehead_integral : ℝ :=
      (1 / (4 * Real.pi ^ 2)) *
        (∫ _φ₁ in (0 : ℝ)..(2 * Real.pi),
          (∫ _φ₂ in (0 : ℝ)..(2 * Real.pi),
            (∫ η in (0 : ℝ)..(Real.pi / 2), (w : ℝ) * hopfRadialProfileDeriv w η)))
    deg_integral = (w : ℝ) ∧ whitehead_integral = (w : ℝ) := by
  dsimp only
  have h_rad := radial_profile_derivative_integral_eq_one w hw
  have h_pi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [intervalIntegral.integral_const_mul, h_rad, mul_one,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  refine ⟨?_, ?_⟩ <;>
  · field_simp [h_pi_ne]
    try norm_num

#print axioms radial_profile_derivative_integral_eq_one
#print axioms whitehead_and_geometric_degree_integral_equals_w

/-- Composantes de la 1-forme de connexion de Berry tirée en arrière
    `α_w = f_w* α = (1 - u_w(η)) dφ₁ + w u_w(η) dφ₂` en coordonnées de Hopf `(η, φ₁, φ₂)` -/
noncomputable def pullbackBerryForm (w : ℕ) (η : ℝ) : ℝ × ℝ × ℝ :=
  (0, 1 - hopfRadialProfile w η, (w : ℝ) * hopfRadialProfile w η)

/-- Composantes de la 2-forme de courbure `dα_w = -u'_w dη ∧ dφ₁ + w u'_w dη ∧ dφ₂`
    dans la base cyclique `(dφ₁ ∧ dφ₂, dφ₂ ∧ dη, dη ∧ dφ₁)` :
    `dα_w = 0 (dφ₁ ∧ dφ₂) - w u'_w (dφ₂ ∧ dη) - u'_w (dη ∧ dφ₁)` -/
noncomputable def pullbackCurvatureTwoForm (w : ℕ) (η : ℝ) : ℝ × ℝ × ℝ :=
  (0, -(w : ℝ) * hopfRadialProfileDeriv w η, -hopfRadialProfileDeriv w η)

/-- Produit extérieur `α ∧ β` évalué sur l'élément de volume canonique orienté de `S³`
    (`vol_{S³} = -dη ∧ dφ₁ ∧ dφ₂`, orientation induite par la normale extérieure sur `B⁴ ⊂ ℂ²`) -/
def wedgeOneTwoFormOrientedS3 (α β : ℝ × ℝ × ℝ) : ℝ :=
  -(α.1 * β.1 + α.2.1 * β.2.1 + α.2.2 * β.2.2)

/-- Théorème 3 (Identité exacte du tiré en arrière de Whitehead sur `S³` orientée) :
    Avec les composantes exactes de `α_w` et `dα_w = (0, -w u'_w, -u'_w)` et l'orientation
    canonique de `S³` (`vol_{S³} = -dη ∧ dφ₁ ∧ dφ₂`), le produit extérieur orienté vaut
    **identiquement** `+(w : ℝ) * hopfRadialProfileDeriv w η`. -/
theorem pullback_whitehead_three_form_eq_integrand (w : ℕ) (η : ℝ) :
    wedgeOneTwoFormOrientedS3 (pullbackBerryForm w η) (pullbackCurvatureTwoForm w η) =
      (w : ℝ) * hopfRadialProfileDeriv w η := by
  dsimp only [wedgeOneTwoFormOrientedS3, pullbackBerryForm, pullbackCurvatureTwoForm]
  ring

/-- Théorème 4 (Synthèse finale : Charge de Whitehead de `H ∘ f_w` égale à `+w`) :
    En combinant l'identité différentielle du tiré en arrière orienté sur `S³`
    (`pullback_whitehead_three_form_eq_integrand`) et le calcul intégral exact
    (`whitehead_and_geometric_degree_integral_equals_w`), l'intégrale de Whitehead
    `(1 / (4π²)) ∫_{S³} α_w ∧ dα_w` de l'application construite `H ∘ f_w` vaut **exactement `w`**. -/
theorem whitehead_charge_of_constructed_map_equals_w (w : ℕ) (hw : 1 ≤ w) :
    (1 / (4 * Real.pi ^ 2)) *
      (∫ _φ₁ in (0 : ℝ)..(2 * Real.pi),
        (∫ _φ₂ in (0 : ℝ)..(2 * Real.pi),
          (∫ η in (0 : ℝ)..(Real.pi / 2),
            wedgeOneTwoFormOrientedS3 (pullbackBerryForm w η) (pullbackCurvatureTwoForm w η)))) =
    (w : ℝ) := by
  simp_rw [pullback_whitehead_three_form_eq_integrand]
  exact (whitehead_and_geometric_degree_integral_equals_w w hw).2

#print axioms pullback_whitehead_three_form_eq_integrand
#print axioms whitehead_charge_of_constructed_map_equals_w

end MCDS.WhiteheadIntegralDegreeProof

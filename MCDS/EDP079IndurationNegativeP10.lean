module

public import MCDS.EDP079EffectiveLinearizationP10
public import MCDS.EDP079GalerkinRayleighP10

@[expose] public section

/-! A clamped tangent direction with negative induration stiffness. -/

open Polynomial MeasureTheory Filter Topology
open scoped Matrix

namespace EDP079

noncomputable def compactBackground : ℝ[X] :=
  (1 - X ^ 2) ^ 2 * (2 - X - 3 * X ^ 2 + 7 * X ^ 3 + 7 * X ^ 4)

noncomputable def compactDirection : ℝ[X] :=
  (1 - X ^ 2) ^ 2 * (-7 - 3 * X - 3 * X ^ 2 + 19 * X ^ 3 - 4 * X ^ 4)

noncomputable def compactPrimitive : ℝ[X] :=
  58506825003827200 * X ^ 27 - 370238501977344000 * X ^ 26 -
  108907838168665536 * X ^ 25 + 3423018202557653700 * X ^ 24 -
  374687382550080600 * X ^ 23 - 13367312361731764800 * X ^ 22 +
  1272262421988300600 * X ^ 21 + 29426738512903411680 * X ^ 20 -
  826287117407551800 * X ^ 19 - 40759516604497891200 * X ^ 18 -
  1634916548298033000 * X ^ 17 + 37343272483082065500 * X ^ 16 +
  3729340205082732240 * X ^ 15 - 23084014327897723200 * X ^ 14 -
  3471594363243190800 * X ^ 13 + 9625181954257069200 * X ^ 12 +
  1854889018701141150 * X ^ 11 - 2658508084374212070 * X ^ 10 -
  604940563853575950 * X ^ 9 + 467211169920795300 * X ^ 8 +
  118625911477316100 * X ^ 7 - 48284175021182100 * X ^ 6 -
  12915809559312660 * X ^ 5 + 2495271441663000 * X ^ 4 +
  626856385305150 * X ^ 3 - 43178509524150 * X ^ 2 - 2017875009150 * X

theorem compact_clamped :
    compactBackground.eval (-1) = 0 ∧ compactBackground.eval 1 = 0 ∧
    compactBackground.derivative.eval (-1) = 0 ∧
    compactBackground.derivative.eval 1 = 0 ∧
    compactDirection.eval (-1) = 0 ∧ compactDirection.eval 1 = 0 ∧
    compactDirection.derivative.eval (-1) = 0 ∧
    compactDirection.derivative.eval 1 = 0 := by
  norm_num [compactBackground, compactDirection, Polynomial.derivative_mul,
    Polynomial.derivative_sub, Polynomial.derivative_pow]

noncomputable def compactDensity (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (compactDirection.derivative.derivative.eval x) ^ 2 +
    EDP079.edp079IndurationTangentDensity 1
      compactBackground.derivative.eval compactBackground.derivative.derivative.eval
      compactDirection.derivative.eval compactDirection.derivative.derivative.eval
      compactDirection.derivative.eval compactDirection.derivative.derivative.eval x

theorem compact_background_first (x : ℝ) :
    compactBackground.derivative.eval x =
      56*x^7 + 49*x^6 - 102*x^5 - 75*x^4 + 60*x^3 + 27*x^2 - 14*x - 1 := by
  simp [compactBackground, Polynomial.derivative_mul, Polynomial.derivative_pow]
  ring

theorem compact_background_second (x : ℝ) :
    compactBackground.derivative.derivative.eval x =
      392*x^6 + 294*x^5 - 510*x^4 - 300*x^3 + 180*x^2 + 54*x - 14 := by
  simp [compactBackground, Polynomial.derivative_mul, Polynomial.derivative_pow]
  ring

theorem compact_direction_first (x : ℝ) :
    compactDirection.derivative.eval x =
      -32*x^7 + 133*x^6 + 30*x^5 - 205*x^4 - 20*x^3 + 75*x^2 + 22*x - 3 := by
  simp [compactDirection, Polynomial.derivative_mul, Polynomial.derivative_pow]
  ring

set_option maxRecDepth 8192 in
theorem compact_direction_second (x : ℝ) :
    compactDirection.derivative.derivative.eval x =
      -224*x^6 + 798*x^5 + 150*x^4 - 820*x^3 - 60*x^2 + 150*x + 22 := by
  simp [compactDirection, Polynomial.derivative_mul, Polynomial.derivative_pow]
  ring

set_option maxRecDepth 8192 in
theorem compact_primitive_identity (x : ℝ) :
    compactPrimitive.derivative.eval x = 1673196525 * compactDensity x := by
  simp only [compactDensity, EDP079.edp079IndurationTangentDensity,
    compact_background_first, compact_background_second,
    compact_direction_first, compact_direction_second]
  simp [compactPrimitive, Polynomial.derivative_mul, Polynomial.derivative_pow]
  ring

theorem compact_negative_stiffness :
    (∫ x in (-1 : ℝ)..1, compactDensity x) =
      -(804633594112 : ℝ) / 1673196525 := by
  have hc : Continuous compactDensity := by
    unfold compactDensity EDP079.edp079IndurationTangentDensity
    fun_prop
  have hd (x : ℝ) : HasDerivAt (fun y => compactPrimitive.eval y)
      (1673196525 * compactDensity x) x := by
    rw [← compact_primitive_identity]
    exact compactPrimitive.hasDerivAt x
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hd x) ((hc.const_mul _).intervalIntegrable (-1) 1)
  rw [intervalIntegral.integral_const_mul] at h
  norm_num [compactPrimitive] at h
  linarith

noncomputable def compactCurvatureDensity (x : ℝ) : ℝ :=
  (compactDirection.derivative.derivative.eval x) ^ 2

noncomputable def compactIndurationDensity (x : ℝ) : ℝ :=
  edp079IndurationTangentDensity 1
    compactBackground.derivative.eval compactBackground.derivative.derivative.eval
    compactDirection.derivative.eval compactDirection.derivative.derivative.eval
    compactDirection.derivative.eval compactDirection.derivative.derivative.eval x

theorem compact_induration_integral_negative :
    (∫ x in (-1 : ℝ)..1, compactIndurationDensity x) < 0 := by
  have ha : Continuous compactCurvatureDensity := by unfold compactCurvatureDensity; fun_prop
  have hb : Continuous compactIndurationDensity := by
    unfold compactIndurationDensity edp079IndurationTangentDensity
    fun_prop
  have hsplit : (∫ x in (-1 : ℝ)..1, compactDensity x) =
      (1 / 2 : ℝ) * (∫ x in (-1 : ℝ)..1, compactCurvatureDensity x) +
        (∫ x in (-1 : ℝ)..1, compactIndurationDensity x) := by
    change (∫ x in (-1 : ℝ)..1, (1 / 2 : ℝ) * compactCurvatureDensity x +
      compactIndurationDensity x) = _
    rw [intervalIntegral.integral_add ((ha.const_mul _).intervalIntegrable _ _)
      (hb.intervalIntegrable _ _), intervalIntegral.integral_const_mul]
  have hnonneg : 0 ≤ ∫ x in (-1 : ℝ)..1, compactCurvatureDensity x :=
    intervalIntegral.integral_nonneg (by norm_num) (fun x _ => sq_nonneg _)
  rw [compact_negative_stiffness] at hsplit
  linarith

theorem compact_negative_scaling (ε c A B : ℝ) (hε : 0 ≤ ε) (hc : 0 < c)
    (hA : 0 ≤ A) (hB : B < 0) :
    ∃ s : ℝ, 0 < s ∧ ε * A + c * s ^ 2 * B < 0 := by
  let d := -B
  have hd : 0 < d := by dsimp [d]; linarith
  let s := 1 + ε * A / (c * d)
  have hs : 1 ≤ s := by
    dsimp [s]
    have := div_nonneg (mul_nonneg hε hA) (mul_pos hc hd).le
    linarith
  have heq : c * d * s = c * d + ε * A := by
    dsimp [s]
    field_simp
  have hs2 : s ≤ s ^ 2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hs2 (mul_pos hc hd).le
  refine ⟨s, by linarith, ?_⟩
  dsimp [d] at heq hmul
  nlinarith

/-- Every positive induration coefficient admits a clamped polynomial
background with a negative tangent direction, regardless of bending strength. -/
theorem compact_scaled_negative_stiffness (ε c : ℝ) (hε : 0 ≤ ε) (hc : 0 < c) :
    ∃ s : ℝ, 0 < s ∧
      (C s * compactBackground).eval (-1) = 0 ∧
      (C s * compactBackground).eval 1 = 0 ∧
      (C s * compactBackground).derivative.eval (-1) = 0 ∧
      (C s * compactBackground).derivative.eval 1 = 0 ∧
      (∫ x in (-1 : ℝ)..1, ε * (compactDirection.derivative.derivative.eval x) ^ 2 +
        edp079IndurationTangentDensity c
          (C s * compactBackground).derivative.eval
          (C s * compactBackground).derivative.derivative.eval
          compactDirection.derivative.eval compactDirection.derivative.derivative.eval
          compactDirection.derivative.eval compactDirection.derivative.derivative.eval x) < 0 := by
  have ha : Continuous compactCurvatureDensity := by unfold compactCurvatureDensity; fun_prop
  have hb : Continuous compactIndurationDensity := by
    unfold compactIndurationDensity edp079IndurationTangentDensity
    fun_prop
  have hn : 0 ≤ ∫ x in (-1 : ℝ)..1, compactCurvatureDensity x :=
    intervalIntegral.integral_nonneg (by norm_num) (fun x _ => sq_nonneg _)
  obtain ⟨s, hs, hneg⟩ :=
    compact_negative_scaling ε c _ _ hε hc hn compact_induration_integral_negative
  refine ⟨s, hs, ?_, ?_, ?_, ?_, ?_⟩
  · simp [compact_clamped.1]
  · simp [compact_clamped.2.1]
  · simp [Polynomial.derivative_mul, compact_clamped.2.2.1]
  · simp [Polynomial.derivative_mul, compact_clamped.2.2.2.1]
  · have hpoint (x : ℝ) :
        ε * (compactDirection.derivative.derivative.eval x) ^ 2 +
          edp079IndurationTangentDensity c
            (C s * compactBackground).derivative.eval
            (C s * compactBackground).derivative.derivative.eval
            compactDirection.derivative.eval compactDirection.derivative.derivative.eval
            compactDirection.derivative.eval compactDirection.derivative.derivative.eval x =
        ε * compactCurvatureDensity x + (c * s ^ 2) * compactIndurationDensity x := by
      simp [compactCurvatureDensity, compactIndurationDensity, edp079IndurationTangentDensity,
        Polynomial.derivative_mul]
      ring
    simp_rw [hpoint]
    rw [intervalIntegral.integral_add ((ha.const_mul _).intervalIntegrable _ _)
      ((hb.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    exact hneg

noncomputable def compactShiftedTest : EDP079.EDP079RegularClampedTest 2 where
  phi := fun x => compactDirection.eval (x - 1)
  phix := fun x => compactDirection.derivative.eval (x - 1)
  phixx := fun x => compactDirection.derivative.derivative.eval (x - 1)
  phi_continuousOn := by fun_prop
  phix_continuousOn := by fun_prop
  phixx_continuousOn := by fun_prop
  hasDerivAt_phi := by
    intro x
    simpa [Function.comp_def] using (compactDirection.hasDerivAt (x - 1)).comp x
      ((hasDerivAt_id x).sub_const 1)
  hasDerivAt_phix := by
    intro x
    simpa [Function.comp_def] using (compactDirection.derivative.hasDerivAt (x - 1)).comp x
      ((hasDerivAt_id x).sub_const 1)
  phi_zero_left := by simpa using compact_clamped.2.2.2.2.1
  phi_zero_right := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using compact_clamped.2.2.2.2.2.1
  phix_zero_left := by simpa using compact_clamped.2.2.2.2.2.2.1
  phix_zero_right := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using compact_clamped.2.2.2.2.2.2.2

/-- On the P10 interval, positive bending and positive induration do not
guarantee nonnegative tangent stiffness for an arbitrary clamped background. -/
theorem compact_shifted_p10_negative_stiffness :
    compactShiftedTest.phi 1 ≠ 0 ∧
    (∫ x in (0 : ℝ)..2,
      (1 / 2 : ℝ) * (compactShiftedTest.phixx x) ^ 2 +
        EDP079.edp079IndurationTangentDensity 1
          (fun y => compactBackground.derivative.eval (y - 1))
          (fun y => compactBackground.derivative.derivative.eval (y - 1))
          compactShiftedTest.phix compactShiftedTest.phixx
          compactShiftedTest.phix compactShiftedTest.phixx x) < 0 := by
  constructor
  · norm_num [compactShiftedTest, compactDirection]
  · change (∫ x in (0 : ℝ)..2, compactDensity (x - 1)) < 0
    rw [intervalIntegral.integral_comp_sub_right]
    norm_num only [zero_sub, sub_self, show (2 : ℝ) - 1 = 1 by norm_num]
    rw [compact_negative_stiffness]
    norm_num

theorem negative_scalar_stiffness_has_positive_growth
    (m d k : ℝ) (hm : 0 < m) (hd : 0 ≤ d) (hk : k < 0) :
    ∃ r : ℝ, 0 < r ∧ m * r ^ 2 + d * r + k = 0 := by
  let Δ := d ^ 2 - 4 * m * k
  have hΔ : 0 < Δ := by
    dsimp [Δ]
    have hmk : m * k < 0 := mul_neg_of_pos_of_neg hm hk
    nlinarith [sq_nonneg d]
  have hsq : (Real.sqrt Δ) ^ 2 = Δ := Real.sq_sqrt hΔ.le
  have hroot : d < Real.sqrt Δ := by
    have hroot0 := Real.sqrt_nonneg Δ
    have hmk : m * k < 0 := mul_neg_of_pos_of_neg hm hk
    dsimp [Δ] at hsq
    nlinarith
  let r := (Real.sqrt Δ - d) / (2 * m)
  have hr : 0 < r := div_pos (sub_pos.mpr hroot) (by positivity)
  refine ⟨r, hr, ?_⟩
  dsimp [r]
  have hmne : m ≠ 0 := ne_of_gt hm
  field_simp
  dsimp [Δ] at hsq
  nlinarith [hsq]

/-- The one-dimensional Galerkin equation built from this actual clamped
direction has a growing exponential despite nonnegative damping. -/
theorem compact_p10_one_mode_growth
    (ρ ν γ : ℝ) (hρ : 0 < ρ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ) :
    ∃ r : ℝ, 0 < r ∧
      (∀ t : ℝ,
        (ρ * ∫ x in (0 : ℝ)..2, (compactShiftedTest.phi x) ^ 2) *
            (r ^ 2 * Real.exp (r * t)) +
          (ν * (∫ x in (0 : ℝ)..2, (compactShiftedTest.phix x) ^ 2) +
            γ * (∫ x in (0 : ℝ)..2, (compactShiftedTest.phi x) ^ 2)) *
              (r * Real.exp (r * t)) +
          (∫ x in (0 : ℝ)..2, compactDensity (x - 1)) * Real.exp (r * t) = 0) ∧
      Tendsto (fun t : ℝ => Real.exp (r * t)) atTop atTop := by
  have hm : 0 < ∫ x in (0 : ℝ)..2, (compactShiftedTest.phi x) ^ 2 := by
    have hc : ContinuousOn (fun x => (compactShiftedTest.phi x) ^ 2) (Set.Icc 0 2) := by
      rw [← Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
      exact compactShiftedTest.phi_continuousOn.pow 2
    apply intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 2)
      hc (fun x _ => sq_nonneg _) ?_
    exact ⟨1, by norm_num,
      sq_pos_of_ne_zero compact_shifted_p10_negative_stiffness.1⟩
  have hv : 0 ≤ ∫ x in (0 : ℝ)..2, (compactShiftedTest.phix x) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun x _ => sq_nonneg _)
  have hk : (∫ x in (0 : ℝ)..2, compactDensity (x - 1)) < 0 := by
    rw [intervalIntegral.integral_comp_sub_right]
    norm_num only [zero_sub, sub_self, show (2 : ℝ) - 1 = 1 by norm_num]
    rw [compact_negative_stiffness]
    norm_num
  obtain ⟨r, hr, hroot⟩ := negative_scalar_stiffness_has_positive_growth
    (ρ * ∫ x in (0 : ℝ)..2, (compactShiftedTest.phi x) ^ 2)
    (ν * (∫ x in (0 : ℝ)..2, (compactShiftedTest.phix x) ^ 2) +
      γ * (∫ x in (0 : ℝ)..2, (compactShiftedTest.phi x) ^ 2))
    (∫ x in (0 : ℝ)..2, compactDensity (x - 1))
    (mul_pos hρ hm) (add_nonneg (mul_nonneg hν hv) (mul_nonneg hγ hm.le)) hk
  refine ⟨r, hr, ?_, Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hr)⟩
  intro t
  have h := congrArg (fun z : ℝ => z * Real.exp (r * t)) hroot
  nlinarith

/-- The growing Galerkin coordinate has the stated first and second time
derivatives, so the scalar equation above is an actual ODE solution. -/
theorem compact_p10_exponential_mode
    (ρ ν γ : ℝ) (hρ : 0 < ρ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ) :
    ∃ r : ℝ, 0 < r ∧
      (∀ t : ℝ,
        HasDerivAt (fun s => Real.exp (r * s)) (r * Real.exp (r * t)) t ∧
        HasDerivAt (fun s => r * Real.exp (r * s))
          (r ^ 2 * Real.exp (r * t)) t) ∧
      (∀ t : ℝ,
        (ρ * ∫ x in (0 : ℝ)..2, (compactShiftedTest.phi x) ^ 2) *
            (r ^ 2 * Real.exp (r * t)) +
          (ν * (∫ x in (0 : ℝ)..2, (compactShiftedTest.phix x) ^ 2) +
            γ * (∫ x in (0 : ℝ)..2, (compactShiftedTest.phi x) ^ 2)) *
              (r * Real.exp (r * t)) +
          (∫ x in (0 : ℝ)..2, compactDensity (x - 1)) * Real.exp (r * t) = 0) ∧
      Tendsto (fun t : ℝ => Real.exp (r * t)) atTop atTop := by
  obtain ⟨r, hr, hode, hgrowth⟩ := compact_p10_one_mode_growth ρ ν γ hρ hν hγ
  refine ⟨r, hr, ?_, hode, hgrowth⟩
  intro t
  have hd : HasDerivAt (fun s => Real.exp (r * s))
      (r * Real.exp (r * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul r).exp
  exact ⟨hd, by convert hd.const_mul r using 1; ring⟩

noncomputable def compactMassMatrix (ρ : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.diagonal (fun _ => ρ * ∫ x in (0 : ℝ)..2, (compactShiftedTest.phi x) ^ 2)

noncomputable def compactDampingMatrix (ν γ : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.diagonal (fun _ =>
    ν * (∫ x in (0 : ℝ)..2, (compactShiftedTest.phix x) ^ 2) +
      γ * (∫ x in (0 : ℝ)..2, (compactShiftedTest.phi x) ^ 2))

noncomputable def compactStiffnessMatrix : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.diagonal (fun _ => ∫ x in (0 : ℝ)..2, compactDensity (x - 1))

/-- The exact induration certificate instantiates the general matrix theorem
with the actual mass, damping and tangent stiffness of the clamped direction. -/
theorem compact_p10_matrix_exponential_mode
    (ρ ν γ : ℝ) (hρ : 0 < ρ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ) :
    ∃ (r : ℝ) (w : Fin 1 → ℝ), 0 < r ∧ w ≠ 0 ∧
      (galerkinPencil (compactMassMatrix ρ) (compactDampingMatrix ν γ)
        compactStiffnessMatrix r).det = 0 ∧
      (∀ (t : ℝ) (i : Fin 1),
        HasDerivAt (fun s => Real.exp (r * s) * w i)
          (r * Real.exp (r * t) * w i) t ∧
        HasDerivAt (fun s => r * Real.exp (r * s) * w i)
          (r ^ 2 * Real.exp (r * t) * w i) t) ∧
      (∀ t : ℝ,
        compactMassMatrix ρ *ᵥ ((r ^ 2 * Real.exp (r * t)) • w) +
          compactDampingMatrix ν γ *ᵥ ((r * Real.exp (r * t)) • w) +
          compactStiffnessMatrix *ᵥ (Real.exp (r * t) • w) = 0) ∧
      Tendsto (fun t : ℝ => ‖Real.exp (r * t) • w‖) atTop atTop := by
  have hm : 0 < ∫ x in (0 : ℝ)..2, (compactShiftedTest.phi x) ^ 2 := by
    have hc : ContinuousOn (fun x => (compactShiftedTest.phi x) ^ 2) (Set.Icc 0 2) := by
      rw [← Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
      exact compactShiftedTest.phi_continuousOn.pow 2
    apply intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 2)
      hc (fun x _ => sq_nonneg _) ?_
    exact ⟨1, by norm_num,
      sq_pos_of_ne_zero compact_shifted_p10_negative_stiffness.1⟩
  have hv : 0 ≤ ∫ x in (0 : ℝ)..2, (compactShiftedTest.phix x) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun x _ => sq_nonneg _)
  have hk : (∫ x in (0 : ℝ)..2, compactDensity (x - 1)) < 0 := by
    rw [intervalIntegral.integral_comp_sub_right]
    norm_num only [zero_sub, sub_self, show (2 : ℝ) - 1 = 1 by norm_num]
    rw [compact_negative_stiffness]
    norm_num
  have hM : (compactMassMatrix ρ).PosDef := by
    apply Matrix.PosDef.diagonal
    intro i
    exact mul_pos hρ hm
  have hD : (compactDampingMatrix ν γ).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    exact add_nonneg (mul_nonneg hν hv) (mul_nonneg hγ hm.le)
  have hK : compactStiffnessMatrix.IsHermitian := Matrix.isHermitian_diagonal _
  have hvec : (fun _ : Fin 1 => (1 : ℝ)) ≠ 0 := by
    intro h
    have := congrFun h 0
    norm_num at this
  have hneg : galerkinQuadratic compactStiffnessMatrix (fun _ : Fin 1 => 1) < 0 := by
    simpa [galerkinQuadratic, compactStiffnessMatrix, dotProduct, Matrix.mulVec] using hk
  exact galerkin_negative_stiffness_exponential_mode
    (compactMassMatrix ρ) (compactDampingMatrix ν γ) compactStiffnessMatrix
    hM hD hK (fun _ => 1) hvec hneg

/-- Constant first-order transport vanishes on the diagonal of the actual
clamped polynomial direction. -/
theorem compact_p10_transport_diagonal_zero :
    (∫ x in (0 : ℝ)..2, compactShiftedTest.phix x * compactShiftedTest.phi x) = 0 := by
  have hL : (0 : ℝ) ≤ 2 := by norm_num
  apply edp079_blockA_integral_ux_u_eq_zero hL
  · simpa only [Set.uIcc_of_le hL] using compactShiftedTest.phi_continuousOn
  · simpa only [Set.uIcc_of_le hL] using compactShiftedTest.phix_continuousOn
  · intro x _
    exact compactShiftedTest.hasDerivAt_phi x
  · exact compactShiftedTest.phi_zero_left
  · exact compactShiftedTest.phi_zero_right

noncomputable def compactTransportMatrix (κ : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.diagonal (fun _ => κ *
    (∫ x in (0 : ℝ)..2, compactShiftedTest.phix x * compactShiftedTest.phi x))

theorem compact_p10_transport_matrix_zero (κ : ℝ) :
    compactTransportMatrix κ = 0 := by
  simp [compactTransportMatrix, compact_p10_transport_diagonal_zero]

/-- The projected polynomial instability persists for any constant transport
coefficient, because its one-mode Galerkin entry is exactly zero. -/
theorem compact_p10_matrix_exponential_mode_with_transport
    (ρ ν γ κ : ℝ) (hρ : 0 < ρ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ) :
    ∃ (r : ℝ) (w : Fin 1 → ℝ), 0 < r ∧ w ≠ 0 ∧
      (galerkinPencil (compactMassMatrix ρ) (compactDampingMatrix ν γ)
        (compactStiffnessMatrix + compactTransportMatrix κ) r).det = 0 ∧
      (∀ (t : ℝ) (i : Fin 1),
        HasDerivAt (fun s => Real.exp (r * s) * w i)
          (r * Real.exp (r * t) * w i) t ∧
        HasDerivAt (fun s => r * Real.exp (r * s) * w i)
          (r ^ 2 * Real.exp (r * t) * w i) t) ∧
      (∀ t : ℝ,
        compactMassMatrix ρ *ᵥ ((r ^ 2 * Real.exp (r * t)) • w) +
          compactDampingMatrix ν γ *ᵥ ((r * Real.exp (r * t)) • w) +
          (compactStiffnessMatrix + compactTransportMatrix κ) *ᵥ
            (Real.exp (r * t) • w) = 0) ∧
      Tendsto (fun t : ℝ => ‖Real.exp (r * t) • w‖) atTop atTop := by
  simpa only [compact_p10_transport_matrix_zero, add_zero] using
    compact_p10_matrix_exponential_mode ρ ν γ hρ hν hγ

noncomputable def compactScaledDensity (ε c s : ℝ) (x : ℝ) : ℝ :=
  ε * (compactDirection.derivative.derivative.eval x) ^ 2 +
    edp079IndurationTangentDensity c
      (C s * compactBackground).derivative.eval
      (C s * compactBackground).derivative.derivative.eval
      compactDirection.derivative.eval compactDirection.derivative.derivative.eval
      compactDirection.derivative.eval compactDirection.derivative.derivative.eval x

/-- The scaled counterexample gives a growing one-mode Galerkin solution for
all positive induration coefficients and arbitrary constant transport. -/
theorem compact_scaled_galerkin_exponential_mode (ε c ρ ν γ κ : ℝ)
    (hε : 0 ≤ ε) (hc : 0 < c) (hρ : 0 < ρ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ) :
    ∃ s r : ℝ, 0 < s ∧ 0 < r ∧
      (C s * compactBackground).eval (-1) = 0 ∧
      (C s * compactBackground).eval 1 = 0 ∧
      (C s * compactBackground).derivative.eval (-1) = 0 ∧
      (C s * compactBackground).derivative.eval 1 = 0 ∧
      (∫ x in (-1 : ℝ)..1, compactScaledDensity ε c s x) < 0 ∧
      (∀ t : ℝ,
        HasDerivAt (fun t => Real.exp (r * t)) (r * Real.exp (r * t)) t ∧
        HasDerivAt (fun t => r * Real.exp (r * t))
          (r ^ 2 * Real.exp (r * t)) t) ∧
      (∀ t : ℝ,
        (ρ * ∫ x in (-1 : ℝ)..1, (compactDirection.eval x) ^ 2) *
            (r ^ 2 * Real.exp (r * t)) +
          (ν * (∫ x in (-1 : ℝ)..1, (compactDirection.derivative.eval x) ^ 2) +
            γ * (∫ x in (-1 : ℝ)..1, (compactDirection.eval x) ^ 2)) *
              (r * Real.exp (r * t)) +
          ((∫ x in (-1 : ℝ)..1, compactScaledDensity ε c s x) +
            κ * (∫ x in (-1 : ℝ)..1,
              compactDirection.derivative.eval x * compactDirection.eval x)) *
                Real.exp (r * t) = 0) ∧
      Tendsto (fun t : ℝ => Real.exp (r * t)) atTop atTop := by
  have hm : 0 < ∫ x in (-1 : ℝ)..1, (compactDirection.eval x) ^ 2 := by
    have hcont : ContinuousOn (fun x : ℝ => (compactDirection.eval x) ^ 2)
        (Set.Icc (-1) 1) := by fun_prop
    apply intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1)
      hcont (fun x _ => sq_nonneg _) ?_
    exact ⟨0, by norm_num, by norm_num [compactDirection]⟩
  have hd : 0 ≤ ∫ x in (-1 : ℝ)..1, (compactDirection.derivative.eval x) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun x _ => sq_nonneg _)
  have htransport :
      (∫ x in (-1 : ℝ)..1,
        compactDirection.derivative.eval x * compactDirection.eval x) = 0 := by
    have h := compact_p10_transport_diagonal_zero
    change (∫ x in (0 : ℝ)..2,
      compactDirection.derivative.eval (x - 1) * compactDirection.eval (x - 1)) = 0 at h
    have hid := intervalIntegral.integral_comp_sub_right
      (f := fun x : ℝ => compactDirection.derivative.eval x * compactDirection.eval x)
      (a := 0) (b := 2) (1 : ℝ)
    norm_num only [zero_sub, sub_self, show (2 : ℝ) - 1 = 1 by norm_num] at hid
    rw [← hid]
    exact h
  obtain ⟨s, hs, hleft, hright, hderleft, hderright, hneg⟩ :=
    compact_scaled_negative_stiffness ε c hε hc
  change (∫ x in (-1 : ℝ)..1, compactScaledDensity ε c s x) < 0 at hneg
  obtain ⟨r, hr, hroot⟩ := negative_scalar_stiffness_has_positive_growth
    (ρ * ∫ x in (-1 : ℝ)..1, (compactDirection.eval x) ^ 2)
    (ν * (∫ x in (-1 : ℝ)..1, (compactDirection.derivative.eval x) ^ 2) +
      γ * (∫ x in (-1 : ℝ)..1, (compactDirection.eval x) ^ 2))
    (∫ x in (-1 : ℝ)..1, compactScaledDensity ε c s x)
    (mul_pos hρ hm) (add_nonneg (mul_nonneg hν hd) (mul_nonneg hγ hm.le)) hneg
  refine ⟨s, r, hs, hr, hleft, hright, hderleft, hderright, hneg, ?_, ?_, ?_⟩
  · intro t
    have hderiv : HasDerivAt (fun t => Real.exp (r * t))
        (r * Real.exp (r * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul r).exp
    exact ⟨hderiv, by convert hderiv.const_mul r using 1; ring⟩
  · intro t
    rw [htransport]
    simp only [mul_zero, add_zero]
    linear_combination Real.exp (r * t) * hroot
  · exact Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hr)

#print axioms compact_clamped
#print axioms compact_negative_stiffness
#print axioms compact_scaled_negative_stiffness
#print axioms compact_shifted_p10_negative_stiffness
#print axioms compact_p10_one_mode_growth
#print axioms compact_p10_exponential_mode
#print axioms compact_p10_matrix_exponential_mode
#print axioms compact_p10_matrix_exponential_mode_with_transport
#print axioms compact_scaled_galerkin_exponential_mode

end EDP079

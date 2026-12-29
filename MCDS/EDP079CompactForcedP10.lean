module

public import MCDS.EDP079IndurationNegativeP10

@[expose] public section

/-! The polynomial counterexample is an exactly forced stationary profile. -/

open Polynomial MeasureTheory Filter Topology

namespace EDP079

noncomputable def compactShiftEval (p : ℝ[X]) (x : ℝ) : ℝ :=
  p.eval (x - 1)

theorem compactShiftEval_hasDerivAt (p : ℝ[X]) (x : ℝ) :
    HasDerivAt (compactShiftEval p) (compactShiftEval p.derivative x) x := by
  change HasDerivAt (fun y => p.eval (y - 1)) (p.derivative.eval (x - 1)) x
  simpa [compactShiftEval, Function.comp_def] using
    (p.hasDerivAt (x - 1)).comp x ((hasDerivAt_id x).sub_const 1)

noncomputable def compactStaticFluxF : ℝ[X] :=
  compactBackground.derivative * compactBackground.derivative.derivative ^ 2

noncomputable def compactStaticFluxG : ℝ[X] :=
  C (1 / 2 : ℝ) * compactBackground.derivative.derivative +
    compactBackground.derivative ^ 2 * compactBackground.derivative.derivative

noncomputable def compactStaticSource (κ : ℝ) (x : ℝ) : ℝ :=
  -compactShiftEval compactStaticFluxF.derivative x +
    compactShiftEval compactStaticFluxG.derivative.derivative x +
    κ * compactShiftEval compactBackground.derivative x

theorem compact_static_source_continuous (κ : ℝ) :
    Continuous (compactStaticSource κ) := by
  unfold compactStaticSource compactShiftEval
  fun_prop

theorem compact_static_background_clamped :
    compactShiftEval compactBackground 0 = 0 ∧
    compactShiftEval compactBackground 2 = 0 ∧
    compactShiftEval compactBackground.derivative 0 = 0 ∧
    compactShiftEval compactBackground.derivative 2 = 0 ∧
    compactShiftEval compactBackground 1 ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [compactShiftEval] using compact_clamped.1
  · simpa only [compactShiftEval, show (2 : ℝ) - 1 = 1 by norm_num] using compact_clamped.2.1
  · simpa [compactShiftEval] using compact_clamped.2.2.1
  · simpa only [compactShiftEval, show (2 : ℝ) - 1 = 1 by norm_num] using compact_clamped.2.2.2.1
  · norm_num [compactShiftEval, compactBackground]

theorem compact_static_source_center (κ : ℝ) :
    compactStaticSource κ 1 = 820 - κ := by
  norm_num [compactStaticSource, compactShiftEval, compactStaticFluxF, compactStaticFluxG,
    compactBackground, Polynomial.derivative_add, Polynomial.derivative_sub,
    Polynomial.derivative_mul, Polynomial.derivative_pow]
  ring

/-- Every regular clamped test satisfies the forced stationary weak equation
for the same background used in the negative-stiffness certificate. -/
theorem compact_static_forced_weak_equation (κ ρ ν γ : ℝ)
    (ψ : EDP079RegularClampedTest 2) :
    (∫ x in (0 : ℝ)..2,
      edp079ContinuousWeakResidualDensity ρ ν γ (1 / 2) κ 1 (fun _ => 0)
        (compactShiftEval compactBackground) (fun _ => 0) (fun _ => 0)
        (compactShiftEval compactBackground.derivative)
        (compactShiftEval compactBackground.derivative.derivative) (fun _ => 0)
        ψ.phi ψ.phix ψ.phixx x) =
      ∫ x in (0 : ℝ)..2, compactStaticSource κ x * ψ.phi x := by
  have hc (p : ℝ[X]) : Continuous (compactShiftEval p) := by
    unfold compactShiftEval
    fun_prop
  have ibpF := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := compactShiftEval compactStaticFluxF)
    (u' := compactShiftEval compactStaticFluxF.derivative)
    (v := ψ.phi) (v' := ψ.phix)
    (fun x _ => compactShiftEval_hasDerivAt _ x)
    (fun x _ => ψ.hasDerivAt_phi x)
    ((hc _).intervalIntegrable 0 2) ψ.phix_continuousOn.intervalIntegrable
  have ibpG := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := compactShiftEval compactStaticFluxG)
    (u' := compactShiftEval compactStaticFluxG.derivative)
    (v := ψ.phix) (v' := ψ.phixx)
    (fun x _ => compactShiftEval_hasDerivAt _ x)
    (fun x _ => ψ.hasDerivAt_phix x)
    ((hc _).intervalIntegrable 0 2) ψ.phixx_continuousOn.intervalIntegrable
  have ibpG' := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := compactShiftEval compactStaticFluxG.derivative)
    (u' := compactShiftEval compactStaticFluxG.derivative.derivative)
    (v := ψ.phi) (v' := ψ.phix)
    (fun x _ => compactShiftEval_hasDerivAt _ x)
    (fun x _ => ψ.hasDerivAt_phi x)
    ((hc _).intervalIntegrable 0 2) ψ.phix_continuousOn.intervalIntegrable
  rw [ψ.phi_zero_right, ψ.phi_zero_left, mul_zero, mul_zero, sub_zero] at ibpF ibpG'
  rw [ψ.phix_zero_right, ψ.phix_zero_left, mul_zero, mul_zero, sub_zero] at ibpG
  have hF : IntervalIntegrable
      (fun x => compactShiftEval compactStaticFluxF x * ψ.phix x) volume 0 2 :=
    ((hc _).continuousOn.mul ψ.phix_continuousOn).intervalIntegrable
  have hG : IntervalIntegrable
      (fun x => compactShiftEval compactStaticFluxG x * ψ.phixx x) volume 0 2 :=
    ((hc _).continuousOn.mul ψ.phixx_continuousOn).intervalIntegrable
  have hFp : IntervalIntegrable
      (fun x => compactShiftEval compactStaticFluxF.derivative x * ψ.phi x) volume 0 2 :=
    ((hc _).continuousOn.mul ψ.phi_continuousOn).intervalIntegrable
  have hGpp : IntervalIntegrable
      (fun x => compactShiftEval compactStaticFluxG.derivative.derivative x * ψ.phi x)
      volume 0 2 := ((hc _).continuousOn.mul ψ.phi_continuousOn).intervalIntegrable
  have hP : IntervalIntegrable
      (fun x => κ * compactShiftEval compactBackground.derivative x * ψ.phi x) volume 0 2 :=
    (((hc _).continuousOn.const_mul κ).mul ψ.phi_continuousOn).intervalIntegrable
  calc
    _ = ∫ x in (0 : ℝ)..2,
        (compactShiftEval compactStaticFluxF x * ψ.phix x +
          compactShiftEval compactStaticFluxG x * ψ.phixx x) +
            κ * compactShiftEval compactBackground.derivative x * ψ.phi x := by
      apply intervalIntegral.integral_congr
      intro x _
      simp [edp079ContinuousWeakResidualDensity, edp079ContinuousIndurationFirstVariationDensity,
        compactStaticFluxF, compactStaticFluxG, compactShiftEval]
      ring
    _ = (∫ x in (0 : ℝ)..2, compactShiftEval compactStaticFluxF x * ψ.phix x) +
        (∫ x in (0 : ℝ)..2, compactShiftEval compactStaticFluxG x * ψ.phixx x) +
        ∫ x in (0 : ℝ)..2, κ * compactShiftEval compactBackground.derivative x * ψ.phi x := by
      rw [intervalIntegral.integral_add (hF.add hG) hP, intervalIntegral.integral_add hF hG]
    _ = -(∫ x in (0 : ℝ)..2,
          compactShiftEval compactStaticFluxF.derivative x * ψ.phi x) +
        (∫ x in (0 : ℝ)..2,
          compactShiftEval compactStaticFluxG.derivative.derivative x * ψ.phi x) +
        ∫ x in (0 : ℝ)..2, κ * compactShiftEval compactBackground.derivative x * ψ.phi x := by
      rw [ibpF, ibpG, ibpG']
      ring
    _ = ∫ x in (0 : ℝ)..2,
        (-compactShiftEval compactStaticFluxF.derivative x * ψ.phi x +
          compactShiftEval compactStaticFluxG.derivative.derivative x * ψ.phi x) +
            κ * compactShiftEval compactBackground.derivative x * ψ.phi x := by
      simp only [neg_mul]
      have hsum := intervalIntegral.integral_add (hFp.neg.add hGpp) hP
      simp only [Pi.neg_apply] at hsum
      rw [hsum]
      have hsum' := intervalIntegral.integral_add hFp.neg hGpp
      simp only [Pi.neg_apply] at hsum'
      rw [hsum']
      have hneg :
          (∫ x in (0 : ℝ)..2, -(compactShiftEval compactStaticFluxF.derivative x * ψ.phi x)) =
            -(∫ x in (0 : ℝ)..2, compactShiftEval compactStaticFluxF.derivative x * ψ.phi x) := by
        exact intervalIntegral.integral_neg
      rw [hneg]
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro x _
      dsimp [compactStaticSource]
      ring

/-- The forced background has growing one-mode perturbations with arbitrarily
small initial Galerkin displacement and velocity coefficients. -/
theorem compact_forced_small_initial_unstable_mode
    (ρ ν γ κ δ : ℝ) (hρ : 0 < ρ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (hδ : 0 < δ) :
    ∃ A r : ℝ, 0 < A ∧ 0 < r ∧ A < δ ∧ A * r < δ ∧
      (∀ t : ℝ,
        HasDerivAt (fun s => A * Real.exp (r * s))
          (A * r * Real.exp (r * t)) t ∧
        HasDerivAt (fun s => A * r * Real.exp (r * s))
          (A * r ^ 2 * Real.exp (r * t)) t) ∧
      (∀ t : ℝ,
        (ρ * ∫ x in (0 : ℝ)..2, (compactShiftedTest.phi x) ^ 2) *
            (A * r ^ 2 * Real.exp (r * t)) +
          (ν * (∫ x in (0 : ℝ)..2, (compactShiftedTest.phix x) ^ 2) +
            γ * (∫ x in (0 : ℝ)..2, (compactShiftedTest.phi x) ^ 2)) *
              (A * r * Real.exp (r * t)) +
          ((∫ x in (0 : ℝ)..2, compactDensity (x - 1)) +
            κ * (∫ x in (0 : ℝ)..2,
              compactShiftedTest.phix x * compactShiftedTest.phi x)) *
              (A * Real.exp (r * t)) = 0) ∧
      Tendsto (fun t : ℝ => A * Real.exp (r * t)) atTop atTop := by
  obtain ⟨r, hr, hode, _⟩ := compact_p10_one_mode_growth ρ ν γ hρ hν hγ
  let A := δ / (2 * (1 + r))
  have hA : 0 < A := by dsimp [A]; positivity
  have hprod : A * (1 + r) = δ / 2 := by
    dsimp [A]
    field_simp
  have hAr : 0 < A * r := mul_pos hA hr
  have hsmallA : A < δ := by nlinarith
  have hsmallV : A * r < δ := by nlinarith
  refine ⟨A, r, hA, hr, hsmallA, hsmallV, ?_, ?_, ?_⟩
  · intro t
    have hd : HasDerivAt (fun s => Real.exp (r * s))
        (r * Real.exp (r * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul r).exp
    constructor
    · convert hd.const_mul A using 1
      ring
    · convert hd.const_mul (A * r) using 1
      ring
  · intro t
    rw [compact_p10_transport_diagonal_zero, mul_zero, add_zero]
    linear_combination A * hode t
  · have h := (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hr)).const_mul_atTop hA
    simpa only [Function.comp_def, id_eq] using h

#print axioms compact_static_forced_weak_equation
#print axioms compact_forced_small_initial_unstable_mode

end EDP079

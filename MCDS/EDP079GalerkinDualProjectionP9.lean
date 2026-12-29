module

public import MCDS.EDP079GalerkinVirial
public import MCDS.EDP079GalerkinP4Nonlinear
public import MCDS.EDP079GalerkinP5Energy
public import MCDS.EDP079GalerkinP6Uniqueness
public import MCDS.EDP079SpectralRealizationP7
public import MCDS.EDP079H02CurvatureP9
public import MCDS.EDP079DistributionalSobolevP9
public import MCDS.EDP079GalerkinP4WeakCompactness
public import MCDS.EDP079IntrinsicEnergyBalanceP9
public import MCDS.EDP079IntrinsicIndurationRegularityP9
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Gradient-stable projection of regular tests

The finite modal projection can be tested against a regular H¹₀ function
without requiring its derivative to belong to the Galerkin space.
-/

@[expose] public section
open Filter MeasureTheory Topology TopologicalSpace
open scoped Real InnerProductSpace

namespace EDP079

/-- A functional bounded by a linear image's norm factors through that image
and extends to a continuous functional on the whole normed space. -/
theorem edp079_gradient_bound_factors_through_image
    {E H : Type*} [AddCommGroup E] [Module ℝ E]
    [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (S : E →ₗ[ℝ] H) (f : E →ₗ[ℝ] ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ x, ‖f x‖ ≤ M * ‖S x‖) :
    ∃ F : StrongDual ℝ H, ‖F‖ ≤ M ∧ ∀ x, F (S x) = f x := by
  let p := S.range
  obtain ⟨r, hr⟩ := S.rangeRestrict.exists_rightInverse_of_surjective S.range_rangeRestrict
  have hr' (y : p) : S (r y) = (y : H) := by
    exact congrArg Subtype.val (LinearMap.congr_fun hr y)
  let f₀ : p →ₗ[ℝ] ℝ := f.comp r
  have hf₀ (y : p) : ‖f₀ y‖ ≤ M * ‖y‖ := by
    change ‖f (r y)‖ ≤ M * ‖(y : H)‖
    simpa only [hr'] using hbound (r y)
  let fc : StrongDual ℝ p := f₀.mkContinuous M hf₀
  obtain ⟨F, hF, hnorm⟩ := exists_extension_norm_eq p fc
  refine ⟨F, ?_, ?_⟩
  · rw [hnorm]
    exact LinearMap.mkContinuous_norm_le f₀ hM hf₀
  · intro x
    let y : p := ⟨S x, LinearMap.mem_range_self S x⟩
    have hzero : f (x - r y) = 0 := by
      apply norm_eq_zero.mp
      apply le_antisymm ?_ (norm_nonneg _)
      have h := hbound (x - r y)
      simp only [map_sub, hr' y, show (y : H) = S x from rfl, sub_self,
        norm_zero, mul_zero] at h
      simpa only [map_sub] using h
    calc
      F (S x) = fc y := hF y
      _ = f (r y) := rfl
      _ = f x := by
        have h := hzero
        simp only [map_sub, sub_eq_zero] at h
        exact h.symm

#print axioms edp079_gradient_bound_factors_through_image

/-- The L² modal projection is uniformly bounded in the gradient seminorm
for every regular test with zero displacement at the endpoints. -/
theorem edp079Galerkin_projection_regular_gradient_bound {L : ℝ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L) (n : ℕ) (φ φ' : ℝ → ℝ)
    (hφ : ContinuousOn φ (Set.uIcc 0 L)) (hφ' : ContinuousOn φ' (Set.uIcc 0 L))
    (hd : ∀ x ∈ Set.Ioo 0 L, HasDerivAt φ (φ' x) x)
    (h0 : φ 0 = 0) (hL0 : φ L = 0) :
    (∫ x in (0 : ℝ)..L,
      (edp079GalerkinApproximationX (family.finite n).toGalerkinFamily
        (edp079GalerkinL2ProjectionCoefficients
          (family.finite n).toEDP079IntervalIndependentGalerkinFamily hL φ) x) ^ 2) ≤
      edp079VirialA2TestConstant * ∫ x in (0 : ℝ)..L, φ' x ^ 2 := by
  let ib := (family.finite n).toEDP079IntervalIndependentGalerkinFamily
  let d := edp079GalerkinL2ProjectionCoefficients ib hL φ
  have heq : d = edp079FractionH1ModeCoefficients family n φ := by
    funext i
    calc
      d i = edp079FractionH1ModeCoefficients family n
          (edp079GalerkinApproximation ib.toGalerkinFamily d) i :=
        (congrFun (edp079FractionH1ModeCoefficients_approximation family d) i).symm
      _ = edp079FractionH1ModeCoefficients family n φ i :=
        edp079GalerkinL2Projection_mode_integral ib hL φ i
  exact (edp079SpectralEigen_gradient_le_half_spectral hL family d).trans (by
    rw [heq]
    exact edp079VirialA2_test_coefficients hL family n φ φ' hφ hφ' hd h0 hL0)

#print axioms edp079Galerkin_projection_regular_gradient_bound

/-- Pairing a Galerkin function with a regular test is unchanged by the
finite L² projection of that test. -/
theorem edp079Galerkin_projection_pairing {L : ℝ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L) {n : ℕ}
    (φ : ℝ → ℝ) (hφ : ContinuousOn φ (Set.uIcc 0 L))
    (g : EDP079GalerkinCoefficients n) :
    (∫ x in (0 : ℝ)..L, edp079GalerkinApproximation
      (family.finite n).toGalerkinFamily g x * φ x) =
    ∫ x in (0 : ℝ)..L, edp079GalerkinApproximation
      (family.finite n).toGalerkinFamily g x *
        edp079GalerkinL2Projection
          (family.finite n).toEDP079IntervalIndependentGalerkinFamily hL φ x := by
  let ib := (family.finite n).toEDP079IntervalIndependentGalerkinFamily
  let ψ := edp079GalerkinApproximation ib.toGalerkinFamily g
  let p := edp079GalerkinL2Projection ib hL φ
  have hψ := edp079GalerkinApproximation_continuousOn ib g
  have hp : ContinuousOn p (Set.uIcc 0 L) :=
    edp079GalerkinApproximation_continuousOn ib _
  have hz := edp079GalerkinL2Projection_error_orthogonal_approximation ib hL φ hφ g
  change (∫ x in (0 : ℝ)..L, (φ x - p x) * ψ x) = 0 at hz
  have heq : (fun x => (φ x - p x) * ψ x) =
      (fun x => φ x * ψ x) - (fun x => p x * ψ x) := by
    funext x
    simp only [Pi.sub_apply]
    ring
  have hsub := intervalIntegral.integral_sub
    ((hφ.mul hψ).intervalIntegrable (μ := volume))
    ((hp.mul hψ).intervalIntegrable (μ := volume))
  simp only [Pi.mul_apply] at hsub
  rw [heq] at hz
  change (∫ x in (0 : ℝ)..L, φ x * ψ x - p x * ψ x) = 0 at hz
  rw [hsub] at hz
  change (∫ x in (0 : ℝ)..L, ψ x * φ x) =
    ∫ x in (0 : ℝ)..L, ψ x * p x
  simp_rw [mul_comm (ψ _)]
  linarith

#print axioms edp079Galerkin_projection_pairing

/-- Any gradient-dual estimate on Galerkin tests extends, with a universal
constant, to regular H¹₀ tests through their L² projection. -/
theorem edp079Galerkin_gradient_dual_bound_regular_test {L : ℝ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L) {n : ℕ}
    (g : EDP079GalerkinCoefficients n) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ d : EDP079GalerkinCoefficients n,
      |∫ x in (0 : ℝ)..L, edp079GalerkinApproximation
        (family.finite n).toGalerkinFamily g x *
        edp079GalerkinApproximation (family.finite n).toGalerkinFamily d x| ≤
        M * √(∫ x in (0 : ℝ)..L,
          (edp079GalerkinApproximationX (family.finite n).toGalerkinFamily d x) ^ 2))
    (φ φ' : ℝ → ℝ)
    (hφ : ContinuousOn φ (Set.uIcc 0 L)) (hφ' : ContinuousOn φ' (Set.uIcc 0 L))
    (hd : ∀ x ∈ Set.Ioo 0 L, HasDerivAt φ (φ' x) x)
    (h0 : φ 0 = 0) (hL0 : φ L = 0) :
    |∫ x in (0 : ℝ)..L, edp079GalerkinApproximation
      (family.finite n).toGalerkinFamily g x * φ x| ≤
      (M * √edp079VirialA2TestConstant) *
        √(∫ x in (0 : ℝ)..L, φ' x ^ 2) := by
  let d := edp079GalerkinL2ProjectionCoefficients
    (family.finite n).toEDP079IntervalIndependentGalerkinFamily hL φ
  have hproj := edp079Galerkin_projection_regular_gradient_bound hL family n φ φ'
    hφ hφ' hd h0 hL0
  have hsqrt := Real.sqrt_le_sqrt hproj
  rw [Real.sqrt_mul edp079VirialA2TestConstant_pos.le] at hsqrt
  rw [edp079Galerkin_projection_pairing hL family φ hφ g]
  change |∫ x in (0 : ℝ)..L, edp079GalerkinApproximation
      (family.finite n).toGalerkinFamily g x *
      edp079GalerkinApproximation (family.finite n).toGalerkinFamily d x| ≤ _
  exact (hbound d).trans (by
    calc
      _ ≤ M * (√edp079VirialA2TestConstant *
          √(∫ x in (0 : ℝ)..L, φ' x ^ 2)) :=
        mul_le_mul_of_nonneg_left hsqrt hM
      _ = _ := by ring)

#print axioms edp079Galerkin_gradient_dual_bound_regular_test

/-- The Galerkin acceleration estimate extends to every regular H¹₀ test. -/
theorem edp079Galerkin_acceleration_bound_regular_test {L : ℝ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (trajectory : EDP079GalerkinTrajectory n) (ρ t M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ d : EDP079GalerkinCoefficients n,
      |ρ * (∫ x in (0 : ℝ)..L,
        edp079GalerkinFieldTT (family.finite n).toGalerkinFamily trajectory t x *
        edp079GalerkinApproximation (family.finite n).toGalerkinFamily d x)| ≤
        M * √(∫ x in (0 : ℝ)..L,
          (edp079GalerkinApproximationX (family.finite n).toGalerkinFamily d x) ^ 2))
    (φ φ' : ℝ → ℝ)
    (hφ : ContinuousOn φ (Set.uIcc 0 L)) (hφ' : ContinuousOn φ' (Set.uIcc 0 L))
    (hd : ∀ x ∈ Set.Ioo 0 L, HasDerivAt φ (φ' x) x)
    (h0 : φ 0 = 0) (hL0 : φ L = 0) :
    |ρ * (∫ x in (0 : ℝ)..L,
      edp079GalerkinFieldTT (family.finite n).toGalerkinFamily trajectory t x * φ x)| ≤
      (M * √edp079VirialA2TestConstant) *
        √(∫ x in (0 : ℝ)..L, φ' x ^ 2) := by
  let g : EDP079GalerkinCoefficients n := fun i => ρ * trajectory.dAcceleration t i
  have hg (x : ℝ) :
      edp079GalerkinApproximation (family.finite n).toGalerkinFamily g x =
        ρ * edp079GalerkinFieldTT (family.finite n).toGalerkinFamily trajectory t x := by
    simp only [edp079GalerkinApproximation_apply, edp079GalerkinFieldTT_apply, g,
      Finset.mul_sum, mul_assoc]
  have hp (f : ℝ → ℝ) :
      (∫ x in (0 : ℝ)..L,
        edp079GalerkinApproximation (family.finite n).toGalerkinFamily g x * f x) =
        ρ * (∫ x in (0 : ℝ)..L,
          edp079GalerkinFieldTT (family.finite n).toGalerkinFamily trajectory t x * f x) := by
    simp_rw [hg, mul_assoc, intervalIntegral.integral_const_mul]
  have h := edp079Galerkin_gradient_dual_bound_regular_test hL family g M hM
    (fun d => by rw [hp]; exact hbound d) φ φ' hφ hφ' hd h0 hL0
  rw [hp] at h
  exact h

#print axioms edp079Galerkin_acceleration_bound_regular_test

/-- Poincaré's inequality extends from regular clamped tests to the
curvature completion, with the physical slope norm on the right. -/
theorem edp079H02_value_gradient_bound {L : ℝ} (hL : 0 < L)
    (z : edp079H02CurvatureCompletion hL) :
    ‖edp079H02CurvatureCompletionToValueLp hL z‖ ≤
      L * ‖edp079H02CurvatureCompletionToSlopeLp hL z‖ := by
  let J := edp079H02CurvatureCompletionToValueLp hL
  let S := edp079H02CurvatureCompletionToSlopeLp hL
  have hdense : DenseRange (edp079H02CurvatureCoreIntoCompletion hL) := by
    change DenseRange (Set.inclusion
      (show (edp079H02CurvatureCore hL : Set (Lp ℝ 2 (edp079P4SpaceMeasure L))) ⊆
        closure (edp079H02CurvatureCore hL : Set (Lp ℝ 2 (edp079P4SpaceMeasure L))) from
          subset_closure))
    rw [denseRange_inclusion_iff]
  have hclosed : IsClosed {z : edp079H02CurvatureCompletion hL |
      ‖J z‖ ≤ L * ‖S z‖} :=
    isClosed_le J.continuous.norm (continuous_const.mul S.continuous.norm)
  refine hdense.induction_on (p := fun z => ‖J z‖ ≤ L * ‖S z‖) z hclosed ?_
  intro v
  obtain ⟨φ, hφ⟩ := (edp079H02_curvatureCore_mem_iff hL (v : Lp ℝ 2 _)).1 v.property
  have hv : v = ⟨edp079H02CurvatureLp hL φ, Submodule.subset_span ⟨φ, rfl⟩⟩ :=
    Subtype.ext hφ.symm
  rw [hv]
  change ‖J (edp079H02CurvatureCoreIntoCompletion hL
    ⟨edp079H02CurvatureLp hL φ, Submodule.subset_span ⟨φ, rfl⟩⟩)‖ ≤
      L * ‖S (edp079H02CurvatureCoreIntoCompletion hL
        ⟨edp079H02CurvatureLp hL φ, Submodule.subset_span ⟨φ, rfl⟩⟩)‖
  rw [edp079H02_regular_curvatureCompletionToValueLp,
    edp079H02_regular_curvatureCompletionToSlopeLp]
  have hp := edp079_poincare_1d hL.le
    (by simpa only [Set.uIcc_of_le hL.le] using φ.phi_continuousOn)
    (by simpa only [Set.uIcc_of_le hL.le] using φ.phix_continuousOn)
    (fun x _ => φ.hasDerivAt_phi x) φ.phi_zero_left
  rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc] at hp
  change (∫ x, φ.phi x ^ 2 ∂edp079P4SpaceMeasure L) ≤
    L ^ 2 * ∫ x, φ.phix x ^ 2 ∂edp079P4SpaceMeasure L at hp
  rw [← edp079_memLp_norm_sq_integral (edp079H02ValueMemLp hL φ),
    ← edp079_memLp_norm_sq_integral (edp079H02SlopeMemLp hL φ)] at hp
  change ‖edp079H02ValueLp hL φ‖ ^ 2 ≤ L ^ 2 * ‖edp079H02SlopeLp hL φ‖ ^ 2 at hp
  have h := Real.sqrt_le_sqrt hp
  simpa only [Real.sqrt_sq (norm_nonneg _), ← mul_pow, Real.sqrt_sq (by positivity : 0 ≤ L * ‖edp079H02SlopeLp hL φ‖)] using h

#print axioms edp079H02_value_gradient_bound

/-- Closed space of physical gradients of clamped displacement tests. -/
noncomputable def edp079H1GradientCompletion {L : ℝ} (hL : 0 < L) :
    Submodule ℝ (Lp ℝ 2 (edp079P4SpaceMeasure L)) :=
  (edp079H02CurvatureCompletionToSlopeLp hL).toLinearMap.range.topologicalClosure

instance edp079H1GradientCompletion_complete {L : ℝ} (hL : 0 < L) :
    CompleteSpace (edp079H1GradientCompletion hL) :=
  ((edp079H02CurvatureCompletionToSlopeLp hL).toLinearMap.range.isClosed_topologicalClosure).completeSpace_coe

noncomputable def edp079H1GradientCoreLift {L : ℝ} (hL : 0 < L) :
    (edp079H02CurvatureCompletionToSlopeLp hL).toLinearMap.range →ₗ[ℝ]
      edp079H02CurvatureCompletion hL :=
  Classical.choose (LinearMap.exists_rightInverse_of_surjective
      ((edp079H02CurvatureCompletionToSlopeLp hL).toLinearMap.rangeRestrict)
      (edp079H02CurvatureCompletionToSlopeLp hL).toLinearMap.range_rangeRestrict)

private theorem gradientCoreLift_spec {L : ℝ} (hL : 0 < L)
    (y : (edp079H02CurvatureCompletionToSlopeLp hL).toLinearMap.range) :
    edp079H02CurvatureCompletionToSlopeLp hL (edp079H1GradientCoreLift hL y) =
      (y : Lp ℝ 2 (edp079P4SpaceMeasure L)) := by
  have h := Classical.choose_spec
    (LinearMap.exists_rightInverse_of_surjective
        ((edp079H02CurvatureCompletionToSlopeLp hL).toLinearMap.rangeRestrict)
        (edp079H02CurvatureCompletionToSlopeLp hL).toLinearMap.range_rangeRestrict)
  exact congrArg Subtype.val (LinearMap.congr_fun h y)

noncomputable def edp079H1GradientCoreToValue {L : ℝ} (hL : 0 < L) :
    (edp079H02CurvatureCompletionToSlopeLp hL).toLinearMap.range →ₗ[ℝ]
      Lp ℝ 2 (edp079P4SpaceMeasure L) :=
  (edp079H02CurvatureCompletionToValueLp hL).toLinearMap.comp (edp079H1GradientCoreLift hL)

set_option maxHeartbeats 600000 in
private theorem gradientCoreToValue_bound {L : ℝ} (hL : 0 < L)
    (y : (edp079H02CurvatureCompletionToSlopeLp hL).toLinearMap.range) :
    ‖edp079H1GradientCoreToValue hL y‖ ≤ L * ‖y‖ := by
  change ‖edp079H02CurvatureCompletionToValueLp hL (edp079H1GradientCoreLift hL y)‖ ≤
    L * ‖(y : Lp ℝ 2 (edp079P4SpaceMeasure L))‖
  simpa only [gradientCoreLift_spec] using edp079H02_value_gradient_bound hL (edp079H1GradientCoreLift hL y)

noncomputable def edp079H1GradientCoreInclusion {L : ℝ} (hL : 0 < L) :
    (edp079H02CurvatureCompletionToSlopeLp hL).toLinearMap.range →ₗ[ℝ]
      edp079H1GradientCompletion hL :=
  Submodule.inclusion (edp079H02CurvatureCompletionToSlopeLp hL).toLinearMap.range.le_topologicalClosure

private theorem gradientCoreInclusion_dense {L : ℝ} (hL : 0 < L) :
    DenseRange (edp079H1GradientCoreInclusion hL) := by
  change DenseRange (Set.inclusion
    (show ((edp079H02CurvatureCompletionToSlopeLp hL).toLinearMap.range :
      Set (Lp ℝ 2 (edp079P4SpaceMeasure L))) ⊆
        closure ((edp079H02CurvatureCompletionToSlopeLp hL).toLinearMap.range :
          Set (Lp ℝ 2 (edp079P4SpaceMeasure L))) from subset_closure))
  rw [denseRange_inclusion_iff]

/-- Canonical reconstruction of displacement from a completed clamped
gradient, continuous in the gradient norm. -/
noncomputable def edp079H1GradientToValue {L : ℝ} (hL : 0 < L) :
    edp079H1GradientCompletion hL →L[ℝ] Lp ℝ 2 (edp079P4SpaceMeasure L) :=
  (edp079H1GradientCoreToValue hL).extendOfNorm (edp079H1GradientCoreInclusion hL)

theorem edp079H1_gradientToValue_on_clamped {L : ℝ} (hL : 0 < L)
    (z : edp079H02CurvatureCompletion hL) :
    edp079H1GradientToValue hL
      ⟨edp079H02CurvatureCompletionToSlopeLp hL z,
        Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ z)⟩ =
      edp079H02CurvatureCompletionToValueLp hL z := by
  let y : (edp079H02CurvatureCompletionToSlopeLp hL).toLinearMap.range :=
    ⟨edp079H02CurvatureCompletionToSlopeLp hL z, LinearMap.mem_range_self _ z⟩
  have hext := LinearMap.extendOfNorm_eq (gradientCoreInclusion_dense hL)
    ⟨L, gradientCoreToValue_bound hL⟩ y
  change edp079H1GradientToValue hL (edp079H1GradientCoreInclusion hL y) =
    edp079H02CurvatureCompletionToValueLp hL z
  change ((edp079H1GradientCoreToValue hL).extendOfNorm
    (edp079H1GradientCoreInclusion hL)) (edp079H1GradientCoreInclusion hL y) = _
  rw [hext]
  change edp079H02CurvatureCompletionToValueLp hL (edp079H1GradientCoreLift hL y) = _
  have hs : edp079H02CurvatureCompletionToSlopeLp hL (edp079H1GradientCoreLift hL y - z) = 0 := by
    rw [map_sub, gradientCoreLift_spec]
    simp only [y, sub_self]
  have hn := edp079H02_value_gradient_bound hL (edp079H1GradientCoreLift hL y - z)
  rw [hs, norm_zero, mul_zero] at hn
  have hz : edp079H02CurvatureCompletionToValueLp hL (edp079H1GradientCoreLift hL y - z) = 0 :=
    norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
  simpa only [map_sub, sub_eq_zero] using hz

#print axioms edp079H1_gradientToValue_on_clamped

/-- The value and slope maps on the clamped completion satisfy the
distributional derivative identity against regular tests. -/
theorem edp079H02_value_slope_inner_weak_derivative {L : ℝ} (hL : 0 < L)
    (z : edp079H02CurvatureCompletion hL) (φ : EDP079RegularClampedTest L) :
    ⟪edp079H02CurvatureCompletionToSlopeLp hL z, edp079H02ValueLp hL φ⟫_ℝ =
      -⟪edp079H02CurvatureCompletionToValueLp hL z, edp079H02SlopeLp hL φ⟫_ℝ := by
  let p := edp079P9SobolevTripletMap hL z
  have hp : p ∈ EDP079SobolevH02 hL := ⟨z, rfl⟩
  have hd := ((edp079P9_sobolevH02_iff_distributional_clamped hL p).1 hp).choose
  have hi := edp079P9_distributional_derivative_regular_test hL hd φ
  have hleft :
      ⟪edp079H02CurvatureCompletionToValueLp hL z, edp079H02SlopeLp hL φ⟫_ℝ =
      ∫ x, edp079H02CurvatureCompletionToValueLp hL z x * φ.phix x
        ∂edp079P4SpaceMeasure L := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(edp079H02SlopeMemLp hL φ).coeFn_toLp] with x hx
    change edp079H02SlopeLp hL φ x = φ.phix x at hx
    simp only [Real.inner_apply, hx]
  have hright :
      ⟪edp079H02CurvatureCompletionToSlopeLp hL z, edp079H02ValueLp hL φ⟫_ℝ =
      ∫ x, edp079H02CurvatureCompletionToSlopeLp hL z x * φ.phi x
        ∂edp079P4SpaceMeasure L := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(edp079H02ValueMemLp hL φ).coeFn_toLp] with x hx
    change edp079H02ValueLp hL φ x = φ.phi x at hx
    simp only [Real.inner_apply, hx]
  rw [hleft, hright]
  change (∫ x, edp079H02CurvatureCompletionToValueLp hL z x * φ.phix x
      ∂edp079P4SpaceMeasure L) =
    -(∫ x, edp079H02CurvatureCompletionToSlopeLp hL z x * φ.phi x
      ∂edp079P4SpaceMeasure L) at hi
  linarith

#print axioms edp079H02_value_slope_inner_weak_derivative

/-- Weak spatial differentiation passes to the gradient completion. -/
theorem edp079H1_gradientToValue_weak_derivative {L : ℝ} (hL : 0 < L)
    (g : edp079H1GradientCompletion hL) (φ : EDP079RegularClampedTest L) :
    ⟪(g : Lp ℝ 2 (edp079P4SpaceMeasure L)), edp079H02ValueLp hL φ⟫_ℝ =
      -⟪edp079H1GradientToValue hL g, edp079H02SlopeLp hL φ⟫_ℝ := by
  have hclosed : IsClosed {g : edp079H1GradientCompletion hL |
      ⟪(g : Lp ℝ 2 (edp079P4SpaceMeasure L)), edp079H02ValueLp hL φ⟫_ℝ =
        -⟪edp079H1GradientToValue hL g, edp079H02SlopeLp hL φ⟫_ℝ} :=
    isClosed_eq (continuous_subtype_val.inner continuous_const)
      ((edp079H1GradientToValue hL).continuous.inner continuous_const).neg
  refine (gradientCoreInclusion_dense hL).induction_on
    (p := fun g => ⟪(g : Lp ℝ 2 (edp079P4SpaceMeasure L)), edp079H02ValueLp hL φ⟫_ℝ =
      -⟪edp079H1GradientToValue hL g, edp079H02SlopeLp hL φ⟫_ℝ) g hclosed ?_
  intro y
  obtain ⟨z, hz⟩ := y.property
  have hy : edp079H1GradientCoreInclusion hL y =
      (⟨edp079H02CurvatureCompletionToSlopeLp hL z,
        Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ z)⟩ :
          edp079H1GradientCompletion hL) := Subtype.ext hz.symm
  rw [hy, edp079H1_gradientToValue_on_clamped]
  exact edp079H02_value_slope_inner_weak_derivative hL z φ

#print axioms edp079H1_gradientToValue_weak_derivative

/-- The reconstructed value has the completed gradient as its
distributional derivative on the open spatial interval. -/
theorem edp079H1_gradientToValue_distributional_derivative {L : ℝ} (hL : 0 < L)
    (g : edp079H1GradientCompletion hL) :
    EDP079DistributionalDerivative (edp079H1GradientToValue hL g)
      (g : Lp ℝ 2 (edp079P4SpaceMeasure L)) := by
  intro f hf hs
  let φ := edp079P9_compactSmoothClampedTest f hf hs
  have hw := edp079H1_gradientToValue_weak_derivative hL g φ
  have hleft :
      ⟪edp079H1GradientToValue hL g, edp079H02SlopeLp hL φ⟫_ℝ =
      ∫ x, edp079H1GradientToValue hL g x * deriv f x ∂edp079P4SpaceMeasure L := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(edp079H02SlopeMemLp hL φ).coeFn_toLp] with x hx
    change edp079H02SlopeLp hL φ x = deriv f x at hx
    simp only [Real.inner_apply, hx]
  have hright :
      ⟪(g : Lp ℝ 2 (edp079P4SpaceMeasure L)), edp079H02ValueLp hL φ⟫_ℝ =
      ∫ x, (g : Lp ℝ 2 (edp079P4SpaceMeasure L)) x * f x ∂edp079P4SpaceMeasure L := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(edp079H02ValueMemLp hL φ).coeFn_toLp] with x hx
    change edp079H02ValueLp hL φ x = f x at hx
    simp only [Real.inner_apply, hx]
  rw [hleft, hright] at hw
  have hs0 : Function.support f ⊆ Set.Ioc (0 : ℝ) L :=
    (subset_closure : Function.support f ⊆ tsupport f).trans (hs.trans Set.Ioo_subset_Ioc_self)
  have hs1 : Function.support (deriv f) ⊆ Set.Ioc (0 : ℝ) L :=
    support_deriv_subset.trans (hs.trans Set.Ioo_subset_Ioc_self)
  have integral (a b : ℝ → ℝ) (hb : Function.support b ⊆ Set.Ioc (0 : ℝ) L) :
      (∫ x, a x * b x ∂edp079P4SpaceMeasure L) = ∫ x, a x * b x := by
    rw [edp079P4SpaceMeasure, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le]
    exact intervalIntegral.integral_eq_integral_of_support_subset
      ((Function.support_mul_subset_right a b).trans hb)
  rw [integral _ _ hs1, integral _ _ hs0] at hw
  linarith

#print axioms edp079H1_gradientToValue_distributional_derivative

/-- The spatial constant one in the pivot space. -/
noncomputable def edp079H1ConstantLp (L : ℝ) : Lp ℝ 2 (edp079P4SpaceMeasure L) :=
  (edp079P4_interval_memLp (L := L) continuousOn_const 2).toLp (fun _ => 1)

/-- Every completed clamped gradient has zero spatial mean. -/
theorem edp079H1_gradient_mean_zero {L : ℝ} (hL : 0 < L)
    (g : edp079H1GradientCompletion hL) :
    ⟪(g : Lp ℝ 2 (edp079P4SpaceMeasure L)), edp079H1ConstantLp L⟫_ℝ = 0 := by
  have hclosed : IsClosed {g : edp079H1GradientCompletion hL |
      ⟪(g : Lp ℝ 2 (edp079P4SpaceMeasure L)), edp079H1ConstantLp L⟫_ℝ = 0} :=
    isClosed_eq (continuous_subtype_val.inner continuous_const) continuous_const
  refine (gradientCoreInclusion_dense hL).induction_on (p := fun g =>
    ⟪(g : Lp ℝ 2 (edp079P4SpaceMeasure L)), edp079H1ConstantLp L⟫_ℝ = 0) g hclosed ?_
  intro y
  obtain ⟨z, hz⟩ := y.property
  have hclosed' : IsClosed {z : edp079H02CurvatureCompletion hL |
      ⟪edp079H02CurvatureCompletionToSlopeLp hL z, edp079H1ConstantLp L⟫_ℝ = 0} :=
    isClosed_eq ((edp079H02CurvatureCompletionToSlopeLp hL).continuous.inner continuous_const)
      continuous_const
  have hdense : DenseRange (edp079H02CurvatureCoreIntoCompletion hL) := by
    change DenseRange (Set.inclusion
      (show (edp079H02CurvatureCore hL : Set (Lp ℝ 2 (edp079P4SpaceMeasure L))) ⊆
        closure (edp079H02CurvatureCore hL : Set (Lp ℝ 2 (edp079P4SpaceMeasure L))) from
          subset_closure))
    rw [denseRange_inclusion_iff]
  have hmean (z : edp079H02CurvatureCompletion hL) :
      ⟪edp079H02CurvatureCompletionToSlopeLp hL z, edp079H1ConstantLp L⟫_ℝ = 0 := by
    refine hdense.induction_on (p := fun z =>
      ⟪edp079H02CurvatureCompletionToSlopeLp hL z, edp079H1ConstantLp L⟫_ℝ = 0)
      z hclosed' ?_
    intro u
    obtain ⟨φ, hφ⟩ := (edp079H02_curvatureCore_mem_iff hL (u : Lp ℝ 2 _)).1 u.property
    have hu : u = ⟨edp079H02CurvatureLp hL φ, Submodule.subset_span ⟨φ, rfl⟩⟩ :=
      Subtype.ext hφ.symm
    rw [hu, edp079H02_regular_curvatureCompletionToSlopeLp, L2.inner_def]
    have heq : (∫ x, ⟪edp079H02SlopeLp hL φ x, edp079H1ConstantLp L x⟫_ℝ
        ∂edp079P4SpaceMeasure L) = ∫ x in (0 : ℝ)..L, φ.phix x := by
      rw [intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc]
      apply integral_congr_ae
      filter_upwards [(edp079H02SlopeMemLp hL φ).coeFn_toLp,
        (edp079P4_interval_memLp (L := L) (b := fun _ => (1 : ℝ))
          continuousOn_const 2).coeFn_toLp] with x hx ho
      change edp079H02SlopeLp hL φ x = φ.phix x at hx
      change edp079H1ConstantLp L x = 1 at ho
      simp only [Real.inner_apply, hx, ho, mul_one]
    rw [heq]
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le
      (by simpa only [Set.uIcc_of_le hL.le] using φ.phi_continuousOn)
      (fun x _ => φ.hasDerivAt_phi x)
      φ.phix_continuousOn.intervalIntegrable
    simpa only [φ.phi_zero_left, φ.phi_zero_right, sub_self] using hFTC
  change ⟪(y : Lp ℝ 2 (edp079P4SpaceMeasure L)), edp079H1ConstantLp L⟫_ℝ = 0
  rw [← hz]
  exact hmean z

#print axioms edp079H1_gradient_mean_zero

/-- A spatial L² field orthogonal to every completed gradient is constant. -/
theorem edp079H1_regular_slope_orthogonal_is_constant {L : ℝ} (hL : 0 < L)
    (q : Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hq : ∀ φ : EDP079RegularClampedTest L, ⟪q, edp079H02SlopeLp hL φ⟫_ℝ = 0) :
    ∃ c : ℝ, q = c • edp079H1ConstantLp L := by
  have hzero : EDP079DistributionalDerivative q 0 := by
    intro f hf hs
    let φ := edp079P9_compactSmoothClampedTest f hf hs
    have hp := hq φ
    rw [L2.inner_def] at hp
    have hs0 : Function.support f ⊆ Set.Ioc (0 : ℝ) L :=
      (subset_closure : Function.support f ⊆ tsupport f).trans (hs.trans Set.Ioo_subset_Ioc_self)
    have hs1 : Function.support (deriv f) ⊆ Set.Ioc (0 : ℝ) L :=
      support_deriv_subset.trans (hs.trans Set.Ioo_subset_Ioc_self)
    have integral (a b : ℝ → ℝ) (hb : Function.support b ⊆ Set.Ioc (0 : ℝ) L) :
        (∫ x, a x * b x ∂edp079P4SpaceMeasure L) = ∫ x, a x * b x := by
      rw [edp079P4SpaceMeasure, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le]
      exact intervalIntegral.integral_eq_integral_of_support_subset
        ((Function.support_mul_subset_right a b).trans hb)
    have heq : (∫ x, ⟪q x, edp079H02SlopeLp hL φ x⟫_ℝ
        ∂edp079P4SpaceMeasure L) =
        ∫ x, q x * deriv f x := by
      rw [← integral _ _ hs1]
      apply integral_congr_ae
      filter_upwards [(edp079H02SlopeMemLp hL φ).coeFn_toLp] with x hx
      change edp079H02SlopeLp hL φ x = deriv f x at hx
      simp only [Real.inner_apply, hx]
    rw [heq] at hp
    have hright : (∫ x, (0 : Lp ℝ 2 (edp079P4SpaceMeasure L)) x * f x) = 0 := by
      rw [← integral _ _ hs0]
      apply integral_eq_zero_of_ae
      filter_upwards [Lp.coeFn_zero ℝ 2 (edp079P4SpaceMeasure L)] with x hx
      simp only [hx, Pi.zero_apply, zero_mul]
    rw [hp, hright, neg_zero]
  obtain ⟨F, hFc, hFac, hFeq, hFder⟩ :=
    edp079P9_Lp_distributional_derivative_representative hL q 0 hzero
  have hder : ∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L → deriv F x = 0 := by
    have hzero' := (ae_restrict_iff' measurableSet_Icc).1
      (Lp.coeFn_zero ℝ 2 (edp079P4SpaceMeasure L))
    filter_upwards [hFder, hzero'] with x hx hz hxI
    have hd := hx hxI
    rw [hz hxI, Pi.zero_apply] at hd
    exact hd.deriv
  have hconstant (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) L) : F x = F 0 := by
    have hsub : Set.uIcc (0 : ℝ) x ⊆ Set.uIcc (0 : ℝ) L := by
      rw [Set.uIcc_of_le hx.1, Set.uIcc_of_le hL.le]
      exact Set.Icc_subset_Icc_right hx.2
    have hFTC := (hFac.mono hsub).integral_deriv_eq_sub
    have hi : (∫ t in (0 : ℝ)..x, deriv F t) = 0 := by
      calc
        _ = ∫ _t in (0 : ℝ)..x, (0 : ℝ) := by
          apply intervalIntegral.integral_congr_ae
          filter_upwards [hder] with t ht htI
          apply ht
          have ht' : t ∈ Set.Icc (0 : ℝ) x := by
            simpa only [Set.uIcc_of_le hx.1] using Set.uIoc_subset_uIcc htI
          exact ⟨ht'.1, ht'.2.trans hx.2⟩
        _ = 0 := by simp
    linarith
  refine ⟨F 0, ?_⟩
  apply Lp.ext
  filter_upwards [hFeq, Lp.coeFn_smul (F 0) (edp079H1ConstantLp L),
    (edp079P4_interval_memLp (L := L) (b := fun _ => (1 : ℝ))
      continuousOn_const 2).coeFn_toLp, ae_restrict_mem measurableSet_Icc] with x hx hs hc hxI
  change edp079H1ConstantLp L x = 1 at hc
  rw [hs, Pi.smul_apply, hc, smul_eq_mul, mul_one]
  exact hx.symm.trans (hconstant x hxI)

#print axioms edp079H1_regular_slope_orthogonal_is_constant

theorem edp079H1_gradient_orthogonal_is_constant {L : ℝ} (hL : 0 < L)
    (q : Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hq : ∀ g : edp079H1GradientCompletion hL,
      ⟪q, (g : Lp ℝ 2 (edp079P4SpaceMeasure L))⟫_ℝ = 0) :
    ∃ c : ℝ, q = c • edp079H1ConstantLp L := by
  apply edp079H1_regular_slope_orthogonal_is_constant hL q
  intro φ
  let z := edp079H02CurvatureCoreIntoCompletion hL
    ⟨edp079H02CurvatureLp hL φ, Submodule.subset_span ⟨φ, rfl⟩⟩
  let g : edp079H1GradientCompletion hL :=
    ⟨edp079H02CurvatureCompletionToSlopeLp hL z,
      Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ z)⟩
  have hp := hq g
  change ⟪q, edp079H02CurvatureCompletionToSlopeLp hL z⟫_ℝ = 0 at hp
  dsimp [z] at hp
  rw [edp079H02_regular_curvatureCompletionToSlopeLp] at hp
  exact hp

#print axioms edp079H1_gradient_orthogonal_is_constant

/-- On an interval the completed clamped gradients are exactly the
mean-zero spatial L² fields. -/
theorem edp079H1_gradientCompletion_iff_mean_zero {L : ℝ} (hL : 0 < L)
    (q : Lp ℝ 2 (edp079P4SpaceMeasure L)) :
    q ∈ edp079H1GradientCompletion hL ↔ ⟪q, edp079H1ConstantLp L⟫_ℝ = 0 := by
  constructor
  · intro hq
    exact edp079H1_gradient_mean_zero hL ⟨q, hq⟩
  · intro hq
    let G := edp079H1GradientCompletion hL
    have hdouble : q ∈ Gᗮᗮ := by
      apply (Gᗮ.mem_orthogonal' q).2
      intro r hr
      have horth : ∀ g : G, ⟪r, (g : Lp ℝ 2 (edp079P4SpaceMeasure L))⟫_ℝ = 0 :=
        fun g => (G.mem_orthogonal' r).1 hr g g.property
      obtain ⟨c, rfl⟩ := edp079H1_gradient_orthogonal_is_constant hL r horth
      rw [real_inner_smul_right, hq, mul_zero]
    rw [Submodule.orthogonal_orthogonal] at hdouble
    exact hdouble

#print axioms edp079H1_gradientCompletion_iff_mean_zero

/-- The spatial coordinate in the pivot space. -/
noncomputable def edp079H1CoordinateLp (L : ℝ) : Lp ℝ 2 (edp079P4SpaceMeasure L) :=
  (edp079P4_interval_memLp (L := L) continuous_id.continuousOn 2).toLp id

/-- The reconstructed value and gradient satisfy the first-moment identity
corresponding to integration by parts against the spatial coordinate. -/
theorem edp079H1_gradient_first_moment {L : ℝ} (hL : 0 < L)
    (g : edp079H1GradientCompletion hL) :
    ⟪(g : Lp ℝ 2 (edp079P4SpaceMeasure L)), edp079H1CoordinateLp L⟫_ℝ =
      -⟪edp079H1GradientToValue hL g, edp079H1ConstantLp L⟫_ℝ := by
  have hclosed : IsClosed {g : edp079H1GradientCompletion hL |
      ⟪(g : Lp ℝ 2 (edp079P4SpaceMeasure L)), edp079H1CoordinateLp L⟫_ℝ =
        -⟪edp079H1GradientToValue hL g, edp079H1ConstantLp L⟫_ℝ} :=
    isClosed_eq (continuous_subtype_val.inner continuous_const)
      ((edp079H1GradientToValue hL).continuous.inner continuous_const).neg
  refine (gradientCoreInclusion_dense hL).induction_on (p := fun g =>
    ⟪(g : Lp ℝ 2 (edp079P4SpaceMeasure L)), edp079H1CoordinateLp L⟫_ℝ =
      -⟪edp079H1GradientToValue hL g, edp079H1ConstantLp L⟫_ℝ) g hclosed ?_
  intro y
  obtain ⟨z, hz⟩ := y.property
  have hclosed' : IsClosed {z : edp079H02CurvatureCompletion hL |
      ⟪edp079H02CurvatureCompletionToSlopeLp hL z, edp079H1CoordinateLp L⟫_ℝ =
        -⟪edp079H02CurvatureCompletionToValueLp hL z, edp079H1ConstantLp L⟫_ℝ} :=
    isClosed_eq ((edp079H02CurvatureCompletionToSlopeLp hL).continuous.inner continuous_const)
      ((edp079H02CurvatureCompletionToValueLp hL).continuous.inner continuous_const).neg
  have hdense : DenseRange (edp079H02CurvatureCoreIntoCompletion hL) := by
    change DenseRange (Set.inclusion
      (show (edp079H02CurvatureCore hL : Set (Lp ℝ 2 (edp079P4SpaceMeasure L))) ⊆
        closure (edp079H02CurvatureCore hL : Set (Lp ℝ 2 (edp079P4SpaceMeasure L))) from
          subset_closure))
    rw [denseRange_inclusion_iff]
  have hmoment (z : edp079H02CurvatureCompletion hL) :
      ⟪edp079H02CurvatureCompletionToSlopeLp hL z, edp079H1CoordinateLp L⟫_ℝ =
        -⟪edp079H02CurvatureCompletionToValueLp hL z, edp079H1ConstantLp L⟫_ℝ := by
    refine hdense.induction_on (p := fun z =>
      ⟪edp079H02CurvatureCompletionToSlopeLp hL z, edp079H1CoordinateLp L⟫_ℝ =
        -⟪edp079H02CurvatureCompletionToValueLp hL z, edp079H1ConstantLp L⟫_ℝ)
      z hclosed' ?_
    intro u
    obtain ⟨φ, hφ⟩ := (edp079H02_curvatureCore_mem_iff hL (u : Lp ℝ 2 _)).1 u.property
    have hu : u = ⟨edp079H02CurvatureLp hL φ, Submodule.subset_span ⟨φ, rfl⟩⟩ :=
      Subtype.ext hφ.symm
    rw [hu, edp079H02_regular_curvatureCompletionToSlopeLp,
      edp079H02_regular_curvatureCompletionToValueLp]
    have hp : (∫ x in (0 : ℝ)..L, x * φ.phix x) =
        -(∫ x in (0 : ℝ)..L, φ.phi x) := by
      have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        continuous_id.continuousOn φ.phi_continuousOn
        (fun x _ => hasDerivAt_id x) (fun x _ => φ.hasDerivAt_phi x)
        intervalIntegrable_const φ.phix_continuousOn.intervalIntegrable
      simpa only [id_eq, φ.phi_zero_left, φ.phi_zero_right, mul_zero, sub_self, zero_sub,
        one_mul] using h
    have hleft : ⟪edp079H02SlopeLp hL φ, edp079H1CoordinateLp L⟫_ℝ =
        ∫ x in (0 : ℝ)..L, x * φ.phix x := by
      rw [L2.inner_def, intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc]
      apply integral_congr_ae
      filter_upwards [(edp079H02SlopeMemLp hL φ).coeFn_toLp,
        (edp079P4_interval_memLp (L := L) (b := id) continuous_id.continuousOn 2).coeFn_toLp]
        with x hx hc
      change edp079H02SlopeLp hL φ x = φ.phix x at hx
      change edp079H1CoordinateLp L x = x at hc
      simp only [Real.inner_apply, hx, hc]
      ring
    have hright : ⟪edp079H02ValueLp hL φ, edp079H1ConstantLp L⟫_ℝ =
        ∫ x in (0 : ℝ)..L, φ.phi x := by
      rw [L2.inner_def, intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc]
      apply integral_congr_ae
      filter_upwards [(edp079H02ValueMemLp hL φ).coeFn_toLp,
        (edp079P4_interval_memLp (L := L) (b := fun _ => (1 : ℝ))
          continuousOn_const 2).coeFn_toLp] with x hx hc
      change edp079H02ValueLp hL φ x = φ.phi x at hx
      change edp079H1ConstantLp L x = 1 at hc
      simp only [Real.inner_apply, hx, hc, mul_one]
    rw [hleft, hright]
    exact hp
  have hy : edp079H1GradientCoreInclusion hL y =
      (⟨edp079H02CurvatureCompletionToSlopeLp hL z,
        Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ z)⟩ :
          edp079H1GradientCompletion hL) := Subtype.ext hz.symm
  rw [hy, edp079H1_gradientToValue_on_clamped]
  exact hmoment z

#print axioms edp079H1_gradient_first_moment

/-- The value reconstructed from a completed gradient has an absolutely
continuous representative whose traces vanish at both endpoints. -/
theorem edp079H1_gradientToValue_zero_traces {L : ℝ} (hL : 0 < L)
    (g : edp079H1GradientCompletion hL) :
    ∃ F : ℝ → ℝ, Continuous F ∧ AbsolutelyContinuousOnInterval F 0 L ∧
      F =ᵐ[edp079P4SpaceMeasure L] edp079H1GradientToValue hL g ∧
      (∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L →
        HasDerivAt F ((g : Lp ℝ 2 (edp079P4SpaceMeasure L)) x) x) ∧
      F 0 = 0 ∧ F L = 0 := by
  obtain ⟨F, hFc, hFac, hFeq, hFder⟩ :=
    edp079P9_Lp_distributional_derivative_representative hL
      (edp079H1GradientToValue hL g) g
      (edp079H1_gradientToValue_distributional_derivative hL g)
  have hmean : (∫ x in (0 : ℝ)..L, deriv F x) = 0 := by
    have heq : (∫ x in (0 : ℝ)..L, deriv F x) =
        ⟪(g : Lp ℝ 2 (edp079P4SpaceMeasure L)), edp079H1ConstantLp L⟫_ℝ := by
      rw [L2.inner_def, intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc]
      apply integral_congr_ae
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).2 hFder,
        (edp079P4_interval_memLp (L := L) (b := fun _ => (1 : ℝ))
          continuousOn_const 2).coeFn_toLp] with x hd hc
      change edp079H1ConstantLp L x = 1 at hc
      simp only [Real.inner_apply, hc, mul_one]
      exact hd.deriv
    rw [heq, edp079H1_gradient_mean_zero]
  have hmoment : (∫ x in (0 : ℝ)..L, x * deriv F x) =
      -(∫ x in (0 : ℝ)..L, F x) := by
    have hleft : (∫ x in (0 : ℝ)..L, x * deriv F x) =
        ⟪(g : Lp ℝ 2 (edp079P4SpaceMeasure L)), edp079H1CoordinateLp L⟫_ℝ := by
      rw [L2.inner_def, intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc]
      apply integral_congr_ae
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).2 hFder,
        (edp079P4_interval_memLp (L := L) (b := id) continuous_id.continuousOn 2).coeFn_toLp]
        with x hd hc
      change edp079H1CoordinateLp L x = x at hc
      simp only [Real.inner_apply, hc, hd.deriv]
      ring
    have hright : (∫ x in (0 : ℝ)..L, F x) =
        ⟪edp079H1GradientToValue hL g, edp079H1ConstantLp L⟫_ℝ := by
      rw [L2.inner_def, intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc]
      apply integral_congr_ae
      filter_upwards [hFeq,
        (edp079P4_interval_memLp (L := L) (b := fun _ => (1 : ℝ))
          continuousOn_const 2).coeFn_toLp] with x hf hc
      change edp079H1ConstantLp L x = 1 at hc
      simp only [Real.inner_apply, hc, mul_one]
      exact hf
    rw [hleft, hright]
    exact edp079H1_gradient_first_moment hL g
  have hIdAC : AbsolutelyContinuousOnInterval (id : ℝ → ℝ) 0 L :=
    LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
  have hibp := hIdAC.integral_mul_deriv_eq_deriv_mul hFac
  have hright : F L = 0 := by
    simp only [id_eq, deriv_id, one_mul, zero_mul, sub_zero] at hibp
    rw [hmoment] at hibp
    have : L * F L = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (ne_of_gt hL)
  have hleft : F 0 = 0 := by
    have hftc := hFac.integral_deriv_eq_sub
    rw [hmean, hright] at hftc
    linarith
  exact ⟨F, hFc, hFac, hFeq, hFder, hleft, hright⟩

#print axioms edp079H1_gradientToValue_zero_traces

/-- The image of the gradient reconstruction is precisely the set of
`L²` functions with an `L²` distributional derivative and an absolutely
continuous representative with zero boundary traces. -/
theorem edp079H1_gradientToValue_range_iff {L : ℝ} (hL : 0 < L)
    (w : Lp ℝ 2 (edp079P4SpaceMeasure L)) :
    w ∈ LinearMap.range (edp079H1GradientToValue hL).toLinearMap ↔
      ∃ q : Lp ℝ 2 (edp079P4SpaceMeasure L),
        EDP079DistributionalDerivative w q ∧
        ∃ F : ℝ → ℝ, Continuous F ∧ AbsolutelyContinuousOnInterval F 0 L ∧
          F =ᵐ[edp079P4SpaceMeasure L] w ∧
          (∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L → HasDerivAt F (q x) x) ∧
          F 0 = 0 ∧ F L = 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g, edp079H1_gradientToValue_distributional_derivative hL g,
      edp079H1_gradientToValue_zero_traces hL g⟩
  · rintro ⟨q, _, F, _, hFac, hFeq, hFder, hF0, hFL⟩
    have hmean : ⟪q, edp079H1ConstantLp L⟫_ℝ = 0 := by
      have heq : ⟪q, edp079H1ConstantLp L⟫_ℝ =
          ∫ x in (0 : ℝ)..L, deriv F x := by
        rw [L2.inner_def, intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc]
        apply integral_congr_ae
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).2 hFder,
          (edp079P4_interval_memLp (L := L) (b := fun _ => (1 : ℝ))
            continuousOn_const 2).coeFn_toLp] with x hd hc
        change edp079H1ConstantLp L x = 1 at hc
        simp only [Real.inner_apply, hc, mul_one]
        exact hd.deriv.symm
      rw [heq, hFac.integral_deriv_eq_sub, hF0, hFL, sub_self]
    let g : edp079H1GradientCompletion hL :=
      ⟨q, (edp079H1_gradientCompletion_iff_mean_zero hL q).2 hmean⟩
    obtain ⟨G, _, hGac, hGeq, hGder, hG0, _⟩ :=
      edp079H1_gradientToValue_zero_traces hL g
    have hder : ∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L → deriv F x = deriv G x := by
      filter_upwards [hFder, hGder] with x hf hg hx
      exact (hf hx).deriv.trans (hg hx).deriv.symm
    have hEqOn (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) L) : F x = G x := by
      have hsub : Set.uIcc (0 : ℝ) x ⊆ Set.uIcc (0 : ℝ) L := by
        rw [Set.uIcc_of_le hx.1, Set.uIcc_of_le hL.le]
        exact Set.Icc_subset_Icc_right hx.2
      have hF := (hFac.mono hsub).integral_deriv_eq_sub
      have hG := (hGac.mono hsub).integral_deriv_eq_sub
      have hi : (∫ t in (0 : ℝ)..x, deriv F t) =
          ∫ t in (0 : ℝ)..x, deriv G t := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hder] with t ht htI
        apply ht
        have ht' : t ∈ Set.Icc (0 : ℝ) x := by
          simpa only [Set.uIcc_of_le hx.1] using Set.uIoc_subset_uIcc htI
        exact ⟨ht'.1, ht'.2.trans hx.2⟩
      rw [hF0, sub_zero] at hF
      rw [hG0, sub_zero] at hG
      linarith
    refine ⟨g, ?_⟩
    apply Lp.ext
    filter_upwards [hFeq, hGeq, ae_restrict_mem measurableSet_Icc] with x hf hg hx
    exact hg.symm.trans ((hEqOn x hx).symm.trans hf)

#print axioms edp079H1_gradientToValue_range_iff

/-- A completed gradient is determined uniquely by its reconstructed value. -/
theorem edp079H1_gradientToValue_injective {L : ℝ} (hL : 0 < L) :
    Function.Injective (edp079H1GradientToValue hL) := by
  have hzero : ∀ g : edp079H1GradientCompletion hL,
      edp079H1GradientToValue hL g = 0 → g = 0 := by
    intro g hg
    have hregular (φ : EDP079RegularClampedTest L) :
        ⟪(g : Lp ℝ 2 (edp079P4SpaceMeasure L)), edp079H02ValueLp hL φ⟫_ℝ = 0 := by
      rw [edp079H1_gradientToValue_weak_derivative, hg]
      simp
    have hclosed : IsClosed {z : edp079H02CurvatureCompletion hL |
        ⟪(g : Lp ℝ 2 (edp079P4SpaceMeasure L)),
          edp079H02CurvatureCompletionToValueLp hL z⟫_ℝ = 0} :=
      isClosed_eq (continuous_const.inner (edp079H02CurvatureCompletionToValueLp hL).continuous)
        continuous_const
    have hdense : DenseRange (edp079H02CurvatureCoreIntoCompletion hL) := by
      change DenseRange (Set.inclusion
        (show (edp079H02CurvatureCore hL : Set (Lp ℝ 2 (edp079P4SpaceMeasure L))) ⊆
          closure (edp079H02CurvatureCore hL : Set (Lp ℝ 2 (edp079P4SpaceMeasure L))) from
            subset_closure))
      rw [denseRange_inclusion_iff]
    have hz (z : edp079H02CurvatureCompletion hL) :
        ⟪(g : Lp ℝ 2 (edp079P4SpaceMeasure L)),
          edp079H02CurvatureCompletionToValueLp hL z⟫_ℝ = 0 := by
      refine hdense.induction_on (p := fun z =>
        ⟪(g : Lp ℝ 2 (edp079P4SpaceMeasure L)),
          edp079H02CurvatureCompletionToValueLp hL z⟫_ℝ = 0) z hclosed ?_
      intro y
      obtain ⟨φ, hφ⟩ := (edp079H02_curvatureCore_mem_iff hL (y : Lp ℝ 2 _)).1 y.property
      have hy : y = ⟨edp079H02CurvatureLp hL φ, Submodule.subset_span ⟨φ, rfl⟩⟩ :=
        Subtype.ext hφ.symm
      rw [hy, edp079H02_regular_curvatureCompletionToValueLp]
      exact hregular φ
    have hclosed' : IsClosed {w : Lp ℝ 2 (edp079P4SpaceMeasure L) |
        ⟪(g : Lp ℝ 2 (edp079P4SpaceMeasure L)), w⟫_ℝ = 0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    have hall (w : Lp ℝ 2 (edp079P4SpaceMeasure L)) :
        ⟪(g : Lp ℝ 2 (edp079P4SpaceMeasure L)), w⟫_ℝ = 0 :=
      (edp079H02_curvatureCompletionToValueLp_denseRange hL).induction_on w hclosed' hz
    apply Subtype.ext
    exact inner_self_eq_zero.mp (hall g)
  intro x y hxy
  apply sub_eq_zero.mp
  apply hzero (x - y)
  simp only [map_sub, hxy, sub_self]

#print axioms edp079H1_gradientToValue_injective

/-- The reconstructed gradient space has dense image in spatial L². -/
theorem edp079H1_gradientToValue_denseRange {L : ℝ} (hL : 0 < L) :
    DenseRange (edp079H1GradientToValue hL) := by
  have hd := edp079H02_curvatureCompletionToValueLp_denseRange hL
  apply hd.mono
  rintro _ ⟨z, rfl⟩
  exact ⟨⟨edp079H02CurvatureCompletionToSlopeLp hL z,
      Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ z)⟩,
    edp079H1_gradientToValue_on_clamped hL z⟩

#print axioms edp079H1_gradientToValue_denseRange

/-- The adjoint reconstructs the canonical gradient-dual representative of
a spatial L² force; it depends continuously and linearly on that force. -/
noncomputable def edp079H1GradientForce {L : ℝ} (hL : 0 < L) :
    Lp ℝ 2 (edp079P4SpaceMeasure L) →L[ℝ] edp079H1GradientCompletion hL :=
  (edp079H1GradientToValue hL).adjoint

/-- The dense value range makes the embedding of spatial L² into the
canonical gradient dual injective. -/
theorem edp079H1_gradientForce_injective {L : ℝ} (hL : 0 < L) :
    Function.Injective (edp079H1GradientForce hL) := by
  intro x y hxy
  have hclosed : IsClosed {w : Lp ℝ 2 (edp079P4SpaceMeasure L) |
      ⟪x - y, w⟫_ℝ = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hrange (z : edp079H1GradientCompletion hL) :
      ⟪x - y, edp079H1GradientToValue hL z⟫_ℝ = 0 := by
    rw [← (edp079H1GradientToValue hL).adjoint_inner_left, map_sub]
    change ⟪edp079H1GradientForce hL x - edp079H1GradientForce hL y, z⟫_ℝ = 0
    simp only [hxy, sub_self, inner_zero_left]
  have hall (w : Lp ℝ 2 (edp079P4SpaceMeasure L)) : ⟪x - y, w⟫_ℝ = 0 :=
    (edp079H1_gradientToValue_denseRange hL).induction_on w hclosed hrange
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hall (x - y)))

#print axioms edp079H1_gradientForce_injective

/-- The pivot embeds densely in the Hilbert representative of the
gradient dual. -/
theorem edp079H1_gradientForce_denseRange {L : ℝ} (hL : 0 < L) :
    DenseRange (edp079H1GradientForce hL) := by
  have hker : (edp079H1GradientToValue hL).ker = ⊥ :=
    LinearMap.ker_eq_bot.mpr (edp079H1_gradientToValue_injective hL)
  have hclosure : (edp079H1GradientForce hL).range.topologicalClosure = ⊤ := by
    change (edp079H1GradientToValue hL).adjoint.range.topologicalClosure = ⊤
    rw [← (edp079H1GradientToValue hL).orthogonal_ker, hker, Submodule.bot_orthogonal_eq_top]
  rw [denseRange_iff_closure_range]
  change closure (↑((edp079H1GradientForce hL).range) :
    Set (edp079H1GradientCompletion hL)) = Set.univ
  rw [← Submodule.topologicalClosure_coe, hclosure]
  rfl

#print axioms edp079H1_gradientForce_denseRange

/-- The pivot-dual pairing agrees with the pivot inner product for every
completed gradient, not only for regular tests. -/
theorem edp079H1_gradientForce_full_pairing {L : ℝ} (hL : 0 < L)
    (a : Lp ℝ 2 (edp079P4SpaceMeasure L)) (g : edp079H1GradientCompletion hL) :
    ⟪edp079H1GradientForce hL a, g⟫_ℝ =
      ⟪a, edp079H1GradientToValue hL g⟫_ℝ :=
  (edp079H1GradientToValue hL).adjoint_inner_left g a

#print axioms edp079H1_gradientForce_full_pairing

/-- The positive Gram operator for the spatial Gelfand embedding. -/
noncomputable def edp079H1GradientGram {L : ℝ} (hL : 0 < L) :
    edp079H1GradientCompletion hL →L[ℝ] edp079H1GradientCompletion hL :=
  (edp079H1GradientForce hL).comp (edp079H1GradientToValue hL)

theorem edp079H1_gradientGram_pairing {L : ℝ} (hL : 0 < L)
    (x y : edp079H1GradientCompletion hL) :
    ⟪edp079H1GradientGram hL x, y⟫_ℝ =
      ⟪edp079H1GradientToValue hL x, edp079H1GradientToValue hL y⟫_ℝ :=
  edp079H1_gradientForce_full_pairing hL _ y

theorem edp079H1_gradientGram_injective {L : ℝ} (hL : 0 < L) :
    Function.Injective (edp079H1GradientGram hL) :=
  (edp079H1_gradientForce_injective hL).comp (edp079H1_gradientToValue_injective hL)

theorem edp079H1_gradientGram_adjoint {L : ℝ} (hL : 0 < L) :
    (edp079H1GradientGram hL).adjoint = edp079H1GradientGram hL := by
  change ((edp079H1GradientToValue hL).adjoint.comp
    (edp079H1GradientToValue hL)).adjoint =
    (edp079H1GradientToValue hL).adjoint.comp (edp079H1GradientToValue hL)
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

theorem edp079H1_gradientGram_denseRange {L : ℝ} (hL : 0 < L) :
    DenseRange (edp079H1GradientGram hL) := by
  have hker : (edp079H1GradientGram hL).ker = ⊥ :=
    LinearMap.ker_eq_bot.mpr (edp079H1_gradientGram_injective hL)
  have hclosure : (edp079H1GradientGram hL).range.topologicalClosure = ⊤ := by
    rw [← edp079H1_gradientGram_adjoint hL,
      ← (edp079H1GradientGram hL).orthogonal_ker, hker, Submodule.bot_orthogonal_eq_top]
  rw [denseRange_iff_closure_range]
  change closure (↑((edp079H1GradientGram hL).range) :
    Set (edp079H1GradientCompletion hL)) = Set.univ
  rw [← Submodule.topologicalClosure_coe, hclosure]
  rfl

#print axioms edp079H1_gradientGram_pairing
#print axioms edp079H1_gradientGram_injective
#print axioms edp079H1_gradientGram_adjoint
#print axioms edp079H1_gradientGram_denseRange

/-- Coercive regularization of the pivot Gram operator. -/
noncomputable def edp079H1GradientGramForm {L : ℝ} (hL : 0 < L) (ε : ℝ) :
    edp079H1GradientCompletion hL →L[ℝ] edp079H1GradientCompletion hL →L[ℝ] ℝ :=
  ε • (innerSL ℝ (E := edp079H1GradientCompletion hL)) +
    (((edp079H1GradientToValue hL).toSesqForm).comp (edp079H1GradientToValue hL))

theorem edp079H1_gradientGramForm_apply {L : ℝ} (hL : 0 < L) (ε : ℝ)
    (x y : edp079H1GradientCompletion hL) :
    edp079H1GradientGramForm hL ε x y =
      ε * ⟪x, y⟫_ℝ +
        ⟪edp079H1GradientToValue hL x, edp079H1GradientToValue hL y⟫_ℝ := by
  simp [edp079H1GradientGramForm, ContinuousLinearMap.toSesqForm_apply_coe,
    innerSL_apply_apply, smul_eq_mul]
  left
  rfl

theorem edp079H1_gradientGramForm_coercive {L : ℝ} (hL : 0 < L)
    {ε : ℝ} (hε : 0 < ε) : IsCoercive (edp079H1GradientGramForm hL ε) := by
  refine ⟨ε, hε, ?_⟩
  intro x
  rw [edp079H1_gradientGramForm_apply]
  simp only [real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖edp079H1GradientToValue hL x‖]

/-- Lax–Milgram inverse of `ε I + J*J`. -/
noncomputable def edp079H1GradientGramResolvent {L : ℝ} (hL : 0 < L)
    {ε : ℝ} (hε : 0 < ε) :
    edp079H1GradientCompletion hL →L[ℝ] edp079H1GradientCompletion hL :=
  (edp079H1_gradientGramForm_coercive hL hε).continuousLinearEquivOfBilin.symm.toContinuousLinearMap

theorem edp079H1_gradientGramResolvent_equation {L : ℝ} (hL : 0 < L)
    {ε : ℝ} (hε : 0 < ε) (x : edp079H1GradientCompletion hL) :
    ε • edp079H1GradientGramResolvent hL hε x +
      edp079H1GradientGram hL (edp079H1GradientGramResolvent hL hε x) = x := by
  let hc := edp079H1_gradientGramForm_coercive hL hε
  let E := hc.continuousLinearEquivOfBilin
  have hform (y : edp079H1GradientCompletion hL) :
      edp079H1GradientGramForm hL ε (edp079H1GradientGramResolvent hL hε x) y =
        ⟪x, y⟫_ℝ := by
    rw [← hc.continuousLinearEquivOfBilin_apply]
    change ⟪E (E.symm x), y⟫_ℝ = _
    simp
  apply ext_inner_right ℝ
  intro y
  rw [inner_add_left]
  have hs := real_inner_smul_left (edp079H1GradientGramResolvent hL hε x) y ε
  rw [hs, edp079H1_gradientGram_pairing]
  exact (edp079H1_gradientGramForm_apply hL ε _ _).symm.trans (hform y)

/-- The regularized Gram inverse is a contraction on gradient space. -/
theorem edp079H1_gradientGramResolvent_contraction {L : ℝ} (hL : 0 < L)
    {ε : ℝ} (hε : 0 < ε) (x : edp079H1GradientCompletion hL) :
    ‖edp079H1GradientGramResolvent hL hε (edp079H1GradientGram hL x)‖ ≤ ‖x‖ := by
  let y := edp079H1GradientGramResolvent hL hε (edp079H1GradientGram hL x)
  have hr : ε • y + edp079H1GradientGram hL y = edp079H1GradientGram hL x :=
    edp079H1_gradientGramResolvent_equation hL hε _
  have hk : edp079H1GradientGram hL (x - y) = ε • y := by
    rw [map_sub]
    rw [← hr]
    abel
  have hpos : 0 ≤ ⟪y, x - y⟫_ℝ := by
    have hp := edp079H1_gradientGram_pairing hL (x - y) (x - y)
    rw [hk] at hp
    have hs := real_inner_smul_left y (x - y) ε
    rw [hs, real_inner_self_eq_norm_sq] at hp
    nlinarith [sq_nonneg ‖edp079H1GradientToValue hL (x - y)‖]
  have hle : ‖y‖ ^ 2 ≤ ‖y‖ * ‖x‖ := by
    have hc := (le_abs_self ⟪y, x⟫_ℝ).trans (abs_real_inner_le_norm y x)
    rw [inner_sub_right, real_inner_self_eq_norm_sq] at hpos
    linarith
  change ‖y‖ ≤ ‖x‖
  by_cases hy : y = 0
  · rw [hy, norm_zero]
    exact norm_nonneg _
  · have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    nlinarith

theorem edp079H1_gradientGramResolvent_left_inverse {L : ℝ} (hL : 0 < L)
    {ε : ℝ} (hε : 0 < ε) (x : edp079H1GradientCompletion hL) :
    edp079H1GradientGramResolvent hL hε (ε • x + edp079H1GradientGram hL x) = x := by
  let hc := edp079H1_gradientGramForm_coercive hL hε
  let E := hc.continuousLinearEquivOfBilin
  have hE : E x = ε • x + edp079H1GradientGram hL x := by
    apply ext_inner_right ℝ
    intro y
    change ⟪hc.continuousLinearEquivOfBilin x, y⟫_ℝ = _
    rw [hc.continuousLinearEquivOfBilin_apply, edp079H1_gradientGramForm_apply,
      inner_add_left, real_inner_smul_left x y ε, edp079H1_gradientGram_pairing]
  change E.symm (ε • x + edp079H1GradientGram hL x) = x
  rw [← hE, E.symm_apply_apply]

theorem edp079H1_gradientGramResolvent_commutes {L : ℝ} (hL : 0 < L)
    {ε : ℝ} (hε : 0 < ε) (x : edp079H1GradientCompletion hL) :
    edp079H1GradientGramResolvent hL hε (edp079H1GradientGram hL x) =
      edp079H1GradientGram hL (edp079H1GradientGramResolvent hL hε x) := by
  have h := congrArg (edp079H1GradientGram hL)
    (edp079H1_gradientGramResolvent_equation hL hε x)
  rw [map_add, map_smul] at h
  rw [← h, edp079H1_gradientGramResolvent_left_inverse]

theorem edp079H1_gradientGramResolvent_pairing {L : ℝ} (hL : 0 < L)
    {ε : ℝ} (hε : 0 < ε) (x z : edp079H1GradientCompletion hL) :
    ⟪edp079H1GradientGramResolvent hL hε x, z⟫_ℝ =
      ⟪x, edp079H1GradientGramResolvent hL hε z⟫_ℝ := by
  let a := edp079H1GradientGramResolvent hL hε x
  let b := edp079H1GradientGramResolvent hL hε z
  have ha : ε • a + edp079H1GradientGram hL a = x :=
    edp079H1_gradientGramResolvent_equation hL hε x
  have hb : ε • b + edp079H1GradientGram hL b = z :=
    edp079H1_gradientGramResolvent_equation hL hε z
  have hk : ⟪a, edp079H1GradientGram hL b⟫_ℝ =
      ⟪edp079H1GradientGram hL a, b⟫_ℝ := by
    rw [real_inner_comm (edp079H1GradientGram hL b) a, edp079H1_gradientGram_pairing,
      edp079H1_gradientGram_pairing, real_inner_comm]
  change ⟪a, z⟫_ℝ = ⟪x, b⟫_ℝ
  rw [← hb, ← ha, inner_add_right, inner_add_left,
    real_inner_smul_right a b ε, real_inner_smul_left a b ε, hk]

/-- A Bochner primitive is absolutely continuous, controlled by the primitive
of the norm of its integrable derivative. -/
theorem edp079_vector_primitive_absolutelyContinuous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f V : ℝ → E) (hf : Integrable f volume)
    (hV : ∀ s t, V t - V s = ∫ r in s..t, f r) (a b : ℝ) :
    AbsolutelyContinuousOnInterval V a b := by
  have hrep : V = fun t => V a + ∫ r in a..t, f r := by
    funext t
    have h := (sub_eq_iff_eq_add).mp (hV a t)
    rw [h]
    abel
  rw [hrep]
  exact (contDiffOn_const (c := V a)).absolutelyContinuousOnInterval.add
    (edp079_absoluteContinuous_bochner_primitive (hf.intervalIntegrable (a := a) (b := b)))

theorem edp079_quadraticForm_absolutelyContinuous
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) (V : ℝ → E) {a b : ℝ}
    (hV : AbsolutelyContinuousOnInterval V a b) :
    AbsolutelyContinuousOnInterval (fun t => ⟪V t, A (V t)⟫_ℝ) a b := by
  have hc : ContDiff ℝ 1 (fun x : E => ⟪x, A x⟫_ℝ) :=
    (contDiff_id : ContDiff ℝ 1 (fun x : E => x)).inner ℝ A.contDiff
  exact edp079_absoluteContinuous_comp_locallyLipschitz hV hc.locallyLipschitz

/-- Pointwise chain rule for the coercively regularized dual energy. -/
theorem edp079H1_gradientGramResolvent_energy_deriv {L : ℝ} (hL : 0 < L)
    {ε : ℝ} (hε : 0 < ε) {V : ℝ → edp079H1GradientCompletion hL}
    {t : ℝ} {a : edp079H1GradientCompletion hL} (hV : HasDerivAt V a t) :
    HasDerivAt (fun s => ⟪V s, edp079H1GradientGramResolvent hL hε (V s)⟫_ℝ)
      (2 * ⟪a, edp079H1GradientGramResolvent hL hε (V t)⟫_ℝ) t := by
  have hR := (edp079H1GradientGramResolvent hL hε).hasFDerivAt.comp_hasDerivAt t hV
  have h := HasDerivAt.inner ℝ hV hR
  have hp := edp079H1_gradientGramResolvent_pairing hL hε a (V t)
  have hp' : ⟪V t, edp079H1GradientGramResolvent hL hε a⟫_ℝ =
      ⟪a, edp079H1GradientGramResolvent hL hε (V t)⟫_ℝ := by
    rw [real_inner_comm, hp]
  simpa only [Function.comp_apply, hp', ← two_mul] using h

/-- Integrated regularized energy identity for an absolutely continuous dual path. -/
theorem edp079H1_gradientGramResolvent_energy_balance {L : ℝ} (hL : 0 < L)
    {ε : ℝ} (hε : 0 < ε)
    (V f : ℝ → edp079H1GradientCompletion hL) (a b : ℝ)
    (hV : AbsolutelyContinuousOnInterval V a b)
    (hder : ∀ᵐ t, t ∈ Set.uIcc a b → HasDerivAt V (f t) t) :
    (∫ t in a..b, 2 * ⟪f t, edp079H1GradientGramResolvent hL hε (V t)⟫_ℝ) =
      ⟪V b, edp079H1GradientGramResolvent hL hε (V b)⟫_ℝ -
      ⟪V a, edp079H1GradientGramResolvent hL hε (V a)⟫_ℝ := by
  have hAC := edp079_quadraticForm_absolutelyContinuous
    (edp079H1GradientGramResolvent hL hε) V hV
  rw [← hAC.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hder] with t ht htI
  exact (edp079H1_gradientGramResolvent_energy_deriv hL hε
    (ht (Set.uIoc_subset_uIcc htI))).deriv.symm

/-- On the dense range of the Gram operator the approximation has an explicit rate. -/
theorem edp079H1_gradientGramResolvent_range_error {L : ℝ} (hL : 0 < L)
    {ε : ℝ} (hε : 0 < ε) (x : edp079H1GradientCompletion hL) :
    ‖edp079H1GradientGramResolvent hL hε
        (edp079H1GradientGram hL (edp079H1GradientGram hL x)) -
      edp079H1GradientGram hL x‖ ≤ ε * ‖x‖ := by
  rw [edp079H1_gradientGramResolvent_commutes]
  have h := edp079H1_gradientGramResolvent_equation hL hε
    (edp079H1GradientGram hL x)
  have heq : edp079H1GradientGram hL
      (edp079H1GradientGramResolvent hL hε (edp079H1GradientGram hL x)) -
        edp079H1GradientGram hL x =
      -(ε • edp079H1GradientGramResolvent hL hε (edp079H1GradientGram hL x)) := by
    nth_rewrite 2 [← h]
    abel
  rw [heq, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
  exact mul_le_mul_of_nonneg_left
    (edp079H1_gradientGramResolvent_contraction hL hε x) hε.le

/-- The regularized inverses converge strongly to the identity on gradient space. -/
theorem edp079H1_gradientGramResolvent_tendsto {L : ℝ} (hL : 0 < L)
    {ι : Type*} (F : Filter ι) (ε : ι → ℝ) (hε : ∀ i, 0 < ε i)
    (hε0 : Tendsto ε F (𝓝 0)) (x : edp079H1GradientCompletion hL) :
    Tendsto (fun i => edp079H1GradientGramResolvent hL (hε i)
      (edp079H1GradientGram hL x)) F (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨z, hz⟩ := (edp079H1_gradientGram_denseRange hL).exists_dist_lt x
    (by linarith : 0 < δ / 3)
  have hz' : ‖x - edp079H1GradientGram hL z‖ < δ / 3 := by
    simpa [dist_eq_norm] using hz
  have hsmall : ∀ᶠ i in F, ε i * ‖z‖ < δ / 3 := by
    have ht : Tendsto (fun i => ε i * ‖z‖) F (𝓝 0) := by
      simpa using hε0.mul_const ‖z‖
    filter_upwards [(Metric.tendsto_nhds.mp ht) (δ / 3) (by linarith)] with i hi
    have := le_abs_self (ε i * ‖z‖)
    simp only [dist_eq_norm, sub_zero, Real.norm_eq_abs] at hi
    linarith
  filter_upwards [hsmall] with i hi
  let A := (edp079H1GradientGramResolvent hL (hε i)).comp
    (edp079H1GradientGram hL)
  have hcontract : ‖A (x - edp079H1GradientGram hL z)‖ ≤
      ‖x - edp079H1GradientGram hL z‖ :=
    edp079H1_gradientGramResolvent_contraction hL (hε i) _
  have hrange : ‖A (edp079H1GradientGram hL z) - edp079H1GradientGram hL z‖ ≤
      ε i * ‖z‖ :=
    edp079H1_gradientGramResolvent_range_error hL (hε i) z
  have htriangle :
      ‖A x - x‖ ≤ ‖A (x - edp079H1GradientGram hL z)‖ +
        ‖A (edp079H1GradientGram hL z) - edp079H1GradientGram hL z‖ +
        ‖x - edp079H1GradientGram hL z‖ := by
    have heq : A x - x = (A (x - edp079H1GradientGram hL z) +
        (A (edp079H1GradientGram hL z) - edp079H1GradientGram hL z)) -
          (x - edp079H1GradientGram hL z) := by
      rw [map_sub]
      abel
    rw [heq]
    have h₁ := norm_sub_le (A (x - edp079H1GradientGram hL z) +
      (A (edp079H1GradientGram hL z) - edp079H1GradientGram hL z))
      (x - edp079H1GradientGram hL z)
    have h₂ := norm_add_le (A (x - edp079H1GradientGram hL z))
      (A (edp079H1GradientGram hL z) - edp079H1GradientGram hL z)
    linarith
  change dist (A x) x < δ
  rw [dist_eq_norm]
  linarith

/-- The same regularization, transported to the spatial pivot. -/
noncomputable def edp079H1PivotRegularizer {L : ℝ} (hL : 0 < L)
    {ε : ℝ} (hε : 0 < ε) :
    Lp ℝ 2 (edp079P4SpaceMeasure L) →L[ℝ] Lp ℝ 2 (edp079P4SpaceMeasure L) :=
  (edp079H1GradientToValue hL).comp
    ((edp079H1GradientGramResolvent hL hε).comp (edp079H1GradientForce hL))

theorem edp079H1_pivotRegularizer_contraction {L : ℝ} (hL : 0 < L)
    {ε : ℝ} (hε : 0 < ε) (u : Lp ℝ 2 (edp079P4SpaceMeasure L)) :
    ‖edp079H1PivotRegularizer hL hε u‖ ≤ ‖u‖ := by
  let y := edp079H1GradientGramResolvent hL hε (edp079H1GradientForce hL u)
  let v := edp079H1GradientToValue hL y
  have hr := congrArg (fun z => ⟪z, y⟫_ℝ)
    (edp079H1_gradientGramResolvent_equation hL hε (edp079H1GradientForce hL u))
  rw [inner_add_left, real_inner_smul_left y y ε,
    edp079H1_gradientGram_pairing, edp079H1_gradientForce_full_pairing] at hr
  change ε * ⟪y, y⟫_ℝ + ⟪v, v⟫_ℝ = ⟪u, v⟫_ℝ at hr
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hr
  have hc := (le_abs_self ⟪u, v⟫_ℝ).trans (abs_real_inner_le_norm u v)
  have hle : ‖v‖ ^ 2 ≤ ‖u‖ * ‖v‖ := by
    nlinarith [sq_nonneg ‖y‖]
  change ‖v‖ ≤ ‖u‖
  by_cases hv : v = 0
  · rw [hv, norm_zero]
    exact norm_nonneg _
  · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    nlinarith

theorem edp079H1_pivotRegularizer_tendsto {L : ℝ} (hL : 0 < L)
    {ι : Type*} (F : Filter ι) (ε : ι → ℝ) (hε : ∀ i, 0 < ε i)
    (hε0 : Tendsto ε F (𝓝 0)) (u : Lp ℝ 2 (edp079P4SpaceMeasure L)) :
    Tendsto (fun i => edp079H1PivotRegularizer hL (hε i) u) F (𝓝 u) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨z, hz⟩ := (edp079H1_gradientToValue_denseRange hL).exists_dist_lt u
    (by linarith : 0 < δ / 3)
  have hz' : ‖u - edp079H1GradientToValue hL z‖ < δ / 3 := by
    simpa [dist_eq_norm] using hz
  have ht : Tendsto (fun i => edp079H1PivotRegularizer hL (hε i)
      (edp079H1GradientToValue hL z)) F (𝓝 (edp079H1GradientToValue hL z)) := by
    have h := (edp079H1GradientToValue hL).continuous.tendsto z |>.comp
      (edp079H1_gradientGramResolvent_tendsto hL F ε hε hε0 z)
    exact h
  filter_upwards [(Metric.tendsto_nhds.mp ht) (δ / 3) (by linarith)] with i hi
  let A := edp079H1PivotRegularizer hL (hε i)
  have hcontract : ‖A (u - edp079H1GradientToValue hL z)‖ ≤
      ‖u - edp079H1GradientToValue hL z‖ :=
    edp079H1_pivotRegularizer_contraction hL (hε i) _
  have hrange : ‖A (edp079H1GradientToValue hL z) - edp079H1GradientToValue hL z‖ <
      δ / 3 := by
    simpa [dist_eq_norm] using hi
  have htriangle :
      ‖A u - u‖ ≤ ‖A (u - edp079H1GradientToValue hL z)‖ +
        ‖A (edp079H1GradientToValue hL z) - edp079H1GradientToValue hL z‖ +
        ‖u - edp079H1GradientToValue hL z‖ := by
    have heq : A u - u = (A (u - edp079H1GradientToValue hL z) +
        (A (edp079H1GradientToValue hL z) - edp079H1GradientToValue hL z)) -
          (u - edp079H1GradientToValue hL z) := by
      rw [map_sub]
      abel
    rw [heq]
    have h₁ := norm_sub_le (A (u - edp079H1GradientToValue hL z) +
      (A (edp079H1GradientToValue hL z) - edp079H1GradientToValue hL z))
      (u - edp079H1GradientToValue hL z)
    have h₂ := norm_add_le (A (u - edp079H1GradientToValue hL z))
      (A (edp079H1GradientToValue hL z) - edp079H1GradientToValue hL z)
    linarith
  change dist (A u) u < δ
  rw [dist_eq_norm]
  linarith

/-- The regularized dual energy converges to the pivot energy at each fixed trace. -/
theorem edp079H1_gradientGramResolvent_pivot_energy_tendsto {L : ℝ} (hL : 0 < L)
    {ι : Type*} (F : Filter ι) (ε : ι → ℝ) (hε : ∀ i, 0 < ε i)
    (hε0 : Tendsto ε F (𝓝 0)) (u : Lp ℝ 2 (edp079P4SpaceMeasure L)) :
    Tendsto (fun i => ⟪edp079H1GradientForce hL u,
      edp079H1GradientGramResolvent hL (hε i) (edp079H1GradientForce hL u)⟫_ℝ)
      F (𝓝 (‖u‖ ^ 2)) := by
  have h := (tendsto_const_nhds.inner (edp079H1_pivotRegularizer_tendsto hL F ε hε hε0 u) :
    Tendsto (fun i => ⟪u, edp079H1PivotRegularizer hL (hε i) u⟫_ℝ) F (𝓝 ⟪u, u⟫_ℝ))
  simp only [real_inner_self_eq_norm_sq] at h
  exact h.congr' (Filter.Eventually.of_forall fun i =>
    (edp079H1_gradientForce_full_pairing hL u _).symm)

/-- The regularized dual pairing converges under the time integral for L² data. -/
theorem edp079H1_gradientGramResolvent_integral_tendsto {L : ℝ} (hL : 0 < L)
    (μ : Measure ℝ) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (f g : ℝ → edp079H1GradientCompletion hL)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Tendsto (fun n => ∫ t, ⟪f t, edp079H1GradientGramResolvent hL (hε n)
      (edp079H1GradientGram hL (g t))⟫_ℝ ∂μ) atTop
      (𝓝 (∫ t, ⟪f t, g t⟫_ℝ ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun t => ‖f t‖ * ‖g t‖)
  · intro n
    exact hf.aestronglyMeasurable.inner
      (((edp079H1GradientGramResolvent hL (hε n)).comp (edp079H1GradientGram hL)).continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable)
  · exact hf.norm.integrable_mul hg.norm
  · intro n
    exact Filter.Eventually.of_forall fun t => (norm_inner_le_norm (f t) _).trans
      (mul_le_mul_of_nonneg_left (edp079H1_gradientGramResolvent_contraction hL (hε n) (g t))
        (norm_nonneg _))
  · exact Filter.Eventually.of_forall fun t =>
      tendsto_const_nhds.inner (edp079H1_gradientGramResolvent_tendsto hL atTop ε hε hε0 (g t))

/-- Lions–Magenes energy identity for the canonical gradient-dual representation. -/
theorem edp079H1_pivot_chain_rule {L : ℝ} (hL : 0 < L) (a b : ℝ) (hab : a ≤ b)
    (V f g : ℝ → edp079H1GradientCompletion hL)
    (ua ub : Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hV : AbsolutelyContinuousOnInterval V a b)
    (hder : ∀ᵐ t, t ∈ Set.uIcc a b → HasDerivAt V (f t) t)
    (hVa : V a = edp079H1GradientForce hL ua)
    (hVb : V b = edp079H1GradientForce hL ub)
    (hKG : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)),
      V t = edp079H1GradientGram hL (g t))
    (hf : MemLp f 2 (volume.restrict (Set.Icc a b)))
    (hg : MemLp g 2 (volume.restrict (Set.Icc a b))) :
    ‖ub‖ ^ 2 - ‖ua‖ ^ 2 = 2 * ∫ t in a..b, ⟪f t, g t⟫_ℝ := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n := by
    intro n
    dsimp [ε]
    positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp := edp079H1_gradientGramResolvent_integral_tendsto hL
    (volume.restrict (Set.Icc a b)) ε hε hε0 f g hf hg
  have ht := (edp079H1_gradientGramResolvent_pivot_energy_tendsto hL atTop ε hε hε0 ub).sub
    (edp079H1_gradientGramResolvent_pivot_energy_tendsto hL atTop ε hε hε0 ua)
  have heq (n : ℕ) :
      (∫ t, ⟪f t, edp079H1GradientGramResolvent hL (hε n)
        (edp079H1GradientGram hL (g t))⟫_ℝ ∂(volume.restrict (Set.Icc a b))) =
      ∫ t in a..b, ⟪f t, edp079H1GradientGramResolvent hL (hε n) (V t)⟫_ℝ := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    filter_upwards [hKG] with t ht
    rw [ht]
  have hb (n : ℕ) :
      2 * (∫ t, ⟪f t, edp079H1GradientGramResolvent hL (hε n)
        (edp079H1GradientGram hL (g t))⟫_ℝ ∂(volume.restrict (Set.Icc a b))) =
      ⟪edp079H1GradientForce hL ub, edp079H1GradientGramResolvent hL (hε n)
        (edp079H1GradientForce hL ub)⟫_ℝ -
      ⟪edp079H1GradientForce hL ua, edp079H1GradientGramResolvent hL (hε n)
        (edp079H1GradientForce hL ua)⟫_ℝ := by
    rw [heq n, ← intervalIntegral.integral_const_mul]
    simpa only [hVa, hVb] using
      edp079H1_gradientGramResolvent_energy_balance hL (hε n) V f a b hV hder
  have hp' := hp.const_mul 2
  have hlim := tendsto_nhds_unique_of_forall hp' ht hb
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  exact hlim.symm

/-- The chain rule applies on every subinterval to a single pivot trace and
its measurable gradient lift. -/
theorem edp079H1_pivot_chain_rule_subinterval {L T : ℝ}
    (hL : 0 < L) (hT : 0 ≤ T)
    (V f g : ℝ → edp079H1GradientCompletion hL)
    (U : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hV : AbsolutelyContinuousOnInterval V 0 T)
    (hder : ∀ᵐ t, t ∈ Set.Icc (0 : ℝ) T → HasDerivAt V (f t) t)
    (hU : ∀ t ∈ Set.Icc (0 : ℝ) T, edp079H1GradientForce hL (U t) = V t)
    (hG : ∀ᵐ t ∂(edp079P4SpaceMeasure T), edp079H1GradientToValue hL (g t) = U t)
    (hf : MemLp f 2 (edp079P4SpaceMeasure T))
    (hg : MemLp g 2 (edp079P4SpaceMeasure T))
    (s t : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) T) (ht : t ∈ Set.Icc (0 : ℝ) T) (hst : s ≤ t) :
    ‖U t‖ ^ 2 - ‖U s‖ ^ 2 = 2 * ∫ r in s..t, ⟪f r, g r⟫_ℝ := by
  have hsub : Set.Icc s t ⊆ Set.Icc (0 : ℝ) T := Set.Icc_subset_Icc hs.1 ht.2
  have hsub' : Set.uIcc s t ⊆ Set.uIcc (0 : ℝ) T := by
    simpa only [Set.uIcc_of_le hst, Set.uIcc_of_le hT] using hsub
  have hμ : volume.restrict (Set.Icc s t) ≤ edp079P4SpaceMeasure T :=
    Measure.restrict_mono_set volume hsub
  have hder' : ∀ᵐ r, r ∈ Set.uIcc s t → HasDerivAt V (f r) r := by
    filter_upwards [hder] with r hr hmem
    apply hr
    simpa only [Set.uIcc_of_le hT] using hsub' hmem
  have hKG : ∀ᵐ r ∂(volume.restrict (Set.Icc s t)),
      V r = edp079H1GradientGram hL (g r) := by
    filter_upwards [ae_mono hμ hG, ae_restrict_mem measurableSet_Icc] with r hr hrmem
    change V r = edp079H1GradientForce hL (edp079H1GradientToValue hL (g r))
    rw [hr, hU r (hsub hrmem)]
  exact edp079H1_pivot_chain_rule hL s t hst V f g (U s) (U t)
    (hV.mono hsub') hder' (hU s hs).symm (hU t ht).symm hKG
    (hf.mono_measure hμ) (hg.mono_measure hμ)

private theorem edp079_continuousOn_of_weak_and_norm_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : ℝ → E) (s : Set ℝ)
    (hweak : ∀ y, ContinuousOn (fun t => ⟪U t, y⟫_ℝ) s)
    (hnorm : ContinuousOn (fun t => ‖U t‖ ^ 2) s) : ContinuousOn U s := by
  intro t ht
  have hw := (hweak (U t) t ht).tendsto
  have hn := (hnorm t ht).tendsto
  have hsq : Tendsto (fun r => ‖U r - U t‖ ^ 2) (𝓝[s] t) (𝓝 0) := by
    have h := (hn.sub (hw.const_mul 2)).add (tendsto_const_nhds (x := ‖U t‖ ^ 2))
    convert h using 1
    · funext r
      rw [norm_sub_sq_real]
    · rw [real_inner_self_eq_norm_sq]
      ring
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  change Tendsto (fun r => Real.sqrt (‖U r - U t‖ ^ 2)) (𝓝[s] t) (𝓝 (Real.sqrt 0)) at h
  simp only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] at h
  exact tendsto_iff_norm_sub_tendsto_zero.mpr h

private theorem edp079_continuousOn_of_weak_energy
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : ℝ) (U : ℝ → E) (F : ℝ → ℝ)
    (hweak : ∀ y, ContinuousOn (fun t => ⟪U t, y⟫_ℝ) (Set.Icc 0 T))
    (hF : IntegrableOn F (Set.Icc 0 T) volume)
    (henergy : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖U t‖ ^ 2 - ‖U 0‖ ^ 2 = 2 * ∫ r in (0 : ℝ)..t, F r) :
    ContinuousOn U (Set.Icc 0 T) := by
  let H := (Set.Icc (0 : ℝ) T).indicator F
  have hH : Integrable H volume := hF.integrable_indicator measurableSet_Icc
  let P : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..t, H r
  have hP : Continuous P := hH.continuous_primitive 0
  have hnorm : ContinuousOn (fun t => ‖U t‖ ^ 2) (Set.Icc 0 T) := by
    have hc : ContinuousOn (fun t => ‖U 0‖ ^ 2 + 2 * P t) (Set.Icc 0 T) := by
      fun_prop
    apply hc.congr
    intro t ht
    have hI : (∫ r in (0 : ℝ)..t, H r) = ∫ r in (0 : ℝ)..t, F r := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [] with r hr
      have hr' : r ∈ Set.Icc (0 : ℝ) T := by
        have hr'' : r ∈ Set.Icc (0 : ℝ) t := by
          exact (Set.uIcc_of_le ht.1) ▸ Set.uIoc_subset_uIcc hr
        exact ⟨hr''.1, hr''.2.trans ht.2⟩
      simp [H, hr']
    have he := henergy t ht
    change ‖U t‖ ^ 2 = ‖U 0‖ ^ 2 + 2 * P t
    dsimp [P]
    rw [hI]
    linarith
  exact edp079_continuousOn_of_weak_and_norm_sq U _ hweak hnorm

/-- Weakly continuous pivot traces are strongly continuous once the dual
trajectory and its gradient lift satisfy the chain-rule hypotheses. -/
theorem edp079H1_pivot_trace_strong_continuity {L T : ℝ}
    (hL : 0 < L) (hT : 0 ≤ T)
    (V f g : ℝ → edp079H1GradientCompletion hL)
    (U : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hV : AbsolutelyContinuousOnInterval V 0 T)
    (hder : ∀ᵐ t, t ∈ Set.Icc (0 : ℝ) T → HasDerivAt V (f t) t)
    (hU : ∀ t ∈ Set.Icc (0 : ℝ) T, edp079H1GradientForce hL (U t) = V t)
    (hG : ∀ᵐ t ∂(edp079P4SpaceMeasure T), edp079H1GradientToValue hL (g t) = U t)
    (hf : MemLp f 2 (edp079P4SpaceMeasure T))
    (hg : MemLp g 2 (edp079P4SpaceMeasure T))
    (hweak : ∀ y, ContinuousOn (fun t => ⟪U t, y⟫_ℝ) (Set.Icc 0 T)) :
    ContinuousOn U (Set.Icc 0 T) := by
  have hint : IntegrableOn (fun t => ⟪f t, g t⟫_ℝ) (Set.Icc 0 T) volume :=
    (hf.norm.integrable_mul hg.norm).mono'
      (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => norm_inner_le_norm (f t) (g t))
  apply edp079_continuousOn_of_weak_energy T U (fun t => ⟪f t, g t⟫_ℝ) hweak hint
  intro t ht
  exact edp079H1_pivot_chain_rule_subinterval hL hT V f g U hV hder hU hG hf hg
    0 t ⟨le_rfl, hT⟩ ht ht.1

#print axioms edp079H1_gradientGramForm_coercive
#print axioms edp079H1_gradientGramResolvent_equation
#print axioms edp079H1_gradientGramResolvent_contraction
#print axioms edp079H1_gradientGramResolvent_left_inverse
#print axioms edp079H1_gradientGramResolvent_commutes
#print axioms edp079H1_gradientGramResolvent_pairing
#print axioms edp079_vector_primitive_absolutelyContinuous
#print axioms edp079_quadraticForm_absolutelyContinuous
#print axioms edp079H1_gradientGramResolvent_energy_deriv
#print axioms edp079H1_gradientGramResolvent_energy_balance
#print axioms edp079H1_gradientGramResolvent_range_error
#print axioms edp079H1_gradientGramResolvent_tendsto
#print axioms edp079H1_pivotRegularizer_contraction
#print axioms edp079H1_pivotRegularizer_tendsto
#print axioms edp079H1_gradientGramResolvent_pivot_energy_tendsto
#print axioms edp079H1_gradientGramResolvent_integral_tendsto
#print axioms edp079H1_pivot_chain_rule
#print axioms edp079H1_pivot_chain_rule_subinterval
#print axioms edp079H1_pivot_trace_strong_continuity

/-- A bounded pivot ball has closed image in the gradient-dual
representation, although the full pivot image need not be closed. -/
theorem edp079H1_gradientForce_image_ball_isClosed {L : ℝ} (hL : 0 < L)
    (R : ℝ) :
    IsClosed {g : edp079H1GradientCompletion hL |
      ∃ u : Lp ℝ 2 (edp079P4SpaceMeasure L), ‖u‖ ≤ R ∧ edp079H1GradientForce hL u = g} := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩
  rw [← isSeqClosed_iff_isClosed]
  intro p y hp hlim
  choose u hu hpu using hp
  obtain ⟨s, w, hs, hw⟩ := edp079P4_weak_subsequence u hu
  have hR : 0 ≤ R := (norm_nonneg (u 0)).trans (hu 0)
  have hbound : ‖w‖ ≤ R := by
    by_cases hw0 : w = 0
    · simpa [hw0] using hR
    · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hle : ‖w‖ ^ 2 ≤ R * ‖w‖ := by
        have ht : Tendsto (fun n => ⟪u (s n), w⟫_ℝ) atTop (𝓝 (‖w‖ ^ 2)) := by
          simpa only [real_inner_self_eq_norm_sq] using hw w
        apply le_of_tendsto ht
        filter_upwards [] with n
        exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hu (s n)) (norm_nonneg w)))
      nlinarith
  refine ⟨w, hbound, ?_⟩
  apply ext_inner_right ℝ
  intro z
  have hleft := hw (edp079H1GradientToValue hL z)
  have hright : Tendsto (fun n => ⟪p (s n), z⟫_ℝ) atTop (𝓝 ⟪y, z⟫_ℝ) :=
    ((continuous_id.inner continuous_const).tendsto y).comp (hlim.comp hs.tendsto_atTop)
  have heq : ∀ n, ⟪u (s n), edp079H1GradientToValue hL z⟫_ℝ = ⟪p (s n), z⟫_ℝ := by
    intro n
    rw [← edp079H1_gradientForce_full_pairing, hpu (s n)]
  have hl := tendsto_nhds_unique hleft (hright.congr fun n => (heq n).symm)
  rw [edp079H1_gradientForce_full_pairing]
  exact hl

#print axioms edp079H1_gradientForce_image_ball_isClosed

theorem edp079H1_gradientForce_pairing {L : ℝ} (hL : 0 < L)
    (a : Lp ℝ 2 (edp079P4SpaceMeasure L)) (z : edp079H02CurvatureCompletion hL) :
    ⟪edp079H1GradientForce hL a,
      (⟨edp079H02CurvatureCompletionToSlopeLp hL z,
        Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ z)⟩ :
          edp079H1GradientCompletion hL)⟫_ℝ =
      ⟪a, edp079H02CurvatureCompletionToValueLp hL z⟫_ℝ := by
  rw [edp079H1GradientForce, (edp079H1GradientToValue hL).adjoint_inner_left,
    edp079H1_gradientToValue_on_clamped]

/-- Every bounded extension controls the norm of the canonical
representative, independently of the extension chosen. -/
theorem edp079H1_gradientForce_norm_le_extension {L : ℝ} (hL : 0 < L)
    (a : Lp ℝ 2 (edp079P4SpaceMeasure L))
    (F : StrongDual ℝ (Lp ℝ 2 (edp079P4SpaceMeasure L)))
    (hF : ∀ z : edp079H02CurvatureCompletion hL,
      F (edp079H02CurvatureCompletionToSlopeLp hL z) =
        ⟪a, edp079H02CurvatureCompletionToValueLp hL z⟫_ℝ) :
    ‖edp079H1GradientForce hL a‖ ≤ ‖F‖ := by
  let w := edp079H1GradientForce hL a
  let G := edp079H1GradientCompletion hL
  have hclosed : IsClosed {y : G | ⟪w, y⟫_ℝ = F (y : Lp ℝ 2 (edp079P4SpaceMeasure L))} := by
    apply isClosed_eq
    · exact continuous_inner.comp (continuous_const.prodMk continuous_id)
    · exact F.continuous.comp continuous_subtype_val
  have hcore (y : (edp079H02CurvatureCompletionToSlopeLp hL).toLinearMap.range) :
      ⟪w, edp079H1GradientCoreInclusion hL y⟫_ℝ =
        F ((edp079H1GradientCoreInclusion hL y : G) : Lp ℝ 2 (edp079P4SpaceMeasure L)) := by
    obtain ⟨z, hz⟩ := y.property
    have hy : (edp079H1GradientCoreInclusion hL y : G) =
        ⟨edp079H02CurvatureCompletionToSlopeLp hL z,
          Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ z)⟩ :=
      Subtype.ext hz.symm
    rw [hy, edp079H1_gradientForce_pairing]
    exact (hF z).symm
  have hall (y : G) : ⟪w, y⟫_ℝ = F (y : Lp ℝ 2 (edp079P4SpaceMeasure L)) :=
    (gradientCoreInclusion_dense hL).induction_on y hclosed hcore
  have hn := F.le_opNorm (w : Lp ℝ 2 (edp079P4SpaceMeasure L))
  rw [← hall w, real_inner_self_eq_norm_sq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hn
  change ‖w‖ ^ 2 ≤ ‖F‖ * ‖w‖ at hn
  change ‖w‖ ≤ ‖F‖
  by_cases hw : ‖w‖ = 0
  · rw [hw]
    exact norm_nonneg _
  · have hwpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw)
    nlinarith only [hn, hwpos]

#print axioms edp079H1_gradientForce_norm_le_extension

/-- At a fixed time, a Galerkin acceleration with a gradient-dual estimate
extends continuously through the completed clamped test space. -/
theorem edp079Galerkin_acceleration_gradient_factorization {L : ℝ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (trajectory : EDP079GalerkinTrajectory n) (ρ t M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ d : EDP079GalerkinCoefficients n,
      |ρ * (∫ x in (0 : ℝ)..L,
        edp079GalerkinFieldTT (family.finite n).toGalerkinFamily trajectory t x *
        edp079GalerkinApproximation (family.finite n).toGalerkinFamily d x)| ≤
        M * √(∫ x in (0 : ℝ)..L,
          (edp079GalerkinApproximationX (family.finite n).toGalerkinFamily d x) ^ 2)) :
    let acc := edp079GalerkinFieldTT (family.finite n).toGalerkinFamily trajectory t
    ∃ (hacc : MemLp acc 2 (edp079P4SpaceMeasure L))
      (F : StrongDual ℝ (Lp ℝ 2 (edp079P4SpaceMeasure L))),
      ‖F‖ ≤ M * √edp079VirialA2TestConstant ∧
      ∀ z : edp079H02CurvatureCompletion hL,
        F (edp079H02CurvatureCompletionToSlopeLp hL z) =
          ρ * ⟪hacc.toLp acc, edp079H02CurvatureCompletionToValueLp hL z⟫_ℝ := by
  let ib := (family.finite n).toEDP079IntervalIndependentGalerkinFamily
  let acc := edp079GalerkinFieldTT ib.toGalerkinFamily trajectory t
  have hacccont : ContinuousOn acc (Set.uIcc 0 L) := by
    change ContinuousOn (fun x => edp079GalerkinFieldTT ib.toGalerkinFamily trajectory t x) _
    simp_rw [edp079GalerkinFieldTT_apply]
    exact edp079GalerkinApproximation_continuousOn ib (trajectory.dAcceleration t)
  let hacc : MemLp acc 2 (edp079P4SpaceMeasure L) :=
    edp079P4_interval_memLp (hacccont.mono Set.Icc_subset_uIcc) 2
  let J := edp079H02CurvatureCompletionToValueLp hL
  let S := edp079H02CurvatureCompletionToSlopeLp hL
  let f : edp079H02CurvatureCompletion hL →L[ℝ] ℝ :=
    ρ • (innerSL ℝ (hacc.toLp acc)).comp J
  have hdense : DenseRange (edp079H02CurvatureCoreIntoCompletion hL) := by
    change DenseRange (Set.inclusion
      (show (edp079H02CurvatureCore hL : Set (Lp ℝ 2 (edp079P4SpaceMeasure L))) ⊆
        closure (edp079H02CurvatureCore hL : Set (Lp ℝ 2 (edp079P4SpaceMeasure L))) from
          subset_closure))
    rw [denseRange_inclusion_iff]
  have hclosed : IsClosed {z : edp079H02CurvatureCompletion hL |
      ‖f z‖ ≤ (M * √edp079VirialA2TestConstant) * ‖S z‖} :=
    isClosed_le f.continuous.norm (continuous_const.mul S.continuous.norm)
  have hcore (z : edp079H02CurvatureCore hL) :
      ‖f (edp079H02CurvatureCoreIntoCompletion hL z)‖ ≤
        (M * √edp079VirialA2TestConstant) *
          ‖S (edp079H02CurvatureCoreIntoCompletion hL z)‖ := by
    obtain ⟨φ, hφ⟩ := (edp079H02_curvatureCore_mem_iff hL (z : Lp ℝ 2 _)).1 z.property
    have hz : z = ⟨edp079H02CurvatureLp hL φ, Submodule.subset_span ⟨φ, rfl⟩⟩ :=
      Subtype.ext hφ.symm
    rw [hz]
    have hv := edp079H02_regular_curvatureCompletionToValueLp hL φ
    have hs := edp079H02_regular_curvatureCompletionToSlopeLp hL φ
    have hpair : f (edp079H02CurvatureCoreIntoCompletion hL
        ⟨edp079H02CurvatureLp hL φ, Submodule.subset_span ⟨φ, rfl⟩⟩) =
        ρ * (∫ x in (0 : ℝ)..L, acc x * φ.phi x) := by
      change ρ * ⟪hacc.toLp acc, J _⟫_ℝ = _
      rw [hv, L2.inner_def, intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc]
      apply congrArg (fun y : ℝ => ρ * y)
      change (∫ x, ⟪hacc.toLp acc x, edp079H02ValueLp hL φ x⟫_ℝ
        ∂edp079P4SpaceMeasure L) = ∫ x, acc x * φ.phi x ∂edp079P4SpaceMeasure L
      apply integral_congr_ae
      filter_upwards [hacc.coeFn_toLp, (edp079H02ValueMemLp hL φ).coeFn_toLp] with x hx hy
      change edp079H02ValueLp hL φ x = φ.phi x at hy
      simp only [Real.inner_apply, hx, hy]
    have hsnorm : ‖S (edp079H02CurvatureCoreIntoCompletion hL
        ⟨edp079H02CurvatureLp hL φ, Submodule.subset_span ⟨φ, rfl⟩⟩)‖ =
        √(∫ x in (0 : ℝ)..L, φ.phix x ^ 2) := by
      rw [hs, edp079H02SlopeLp, intervalIntegral.integral_of_le hL.le,
        ← integral_Icc_eq_integral_Ioc]
      change ‖(edp079H02SlopeMemLp hL φ).toLp φ.phix‖ =
        √(∫ x, φ.phix x ^ 2 ∂edp079P4SpaceMeasure L)
      rw [← edp079_memLp_norm_sq_integral (edp079H02SlopeMemLp hL φ),
        Real.sqrt_sq (norm_nonneg _)]
    rw [hpair, hsnorm, Real.norm_eq_abs]
    exact edp079Galerkin_acceleration_bound_regular_test hL family trajectory ρ t M hM hbound
      φ.phi φ.phix φ.phi_continuousOn φ.phix_continuousOn
      (fun x _ => φ.hasDerivAt_phi x) φ.phi_zero_left φ.phi_zero_right
  have hglobal : ∀ z : edp079H02CurvatureCompletion hL,
      ‖f z‖ ≤ (M * √edp079VirialA2TestConstant) * ‖S z‖ := fun z =>
    hdense.induction_on z hclosed hcore
  obtain ⟨F, hF, hfactor⟩ := edp079_gradient_bound_factors_through_image
    S.toLinearMap f.toLinearMap (M * √edp079VirialA2TestConstant)
    (mul_nonneg hM (Real.sqrt_nonneg _)) hglobal
  exact ⟨hacc, F, hF, hfactor⟩

#print axioms edp079Galerkin_acceleration_gradient_factorization

/-- The spatial L² acceleration, synthesized from the finite modal coefficients. -/
noncomputable def edp079GalerkinAccelerationLp {L : ℝ} (hL : 0 < L)
    {n : ℕ} (basis : EDP079GalerkinFamily L n) (trajectory : EDP079GalerkinTrajectory n)
    (t : ℝ) : Lp ℝ 2 (edp079P4SpaceMeasure L) :=
  ∑ i : Fin n, trajectory.dAcceleration t i • edp079H02ValueLp hL (basis.mode i)

theorem edp079Galerkin_accelerationLp_ae {L : ℝ} (hL : 0 < L)
    {n : ℕ} (basis : EDP079GalerkinFamily L n) (trajectory : EDP079GalerkinTrajectory n)
    (t : ℝ) :
    ∀ᵐ x ∂edp079P4SpaceMeasure L,
      edp079GalerkinAccelerationLp hL basis trajectory t x =
        edp079GalerkinFieldTT basis trajectory t x := by
  have hsum := Lp.coeFn_finsetSum Finset.univ
    (fun i : Fin n => trajectory.dAcceleration t i • edp079H02ValueLp hL (basis.mode i))
  have hterm : ∀ i : Fin n, ∀ᵐ x ∂edp079P4SpaceMeasure L,
      (trajectory.dAcceleration t i • edp079H02ValueLp hL (basis.mode i)) x =
        trajectory.dAcceleration t i * (basis.mode i).phi x := by
    intro i
    filter_upwards [Lp.coeFn_smul (trajectory.dAcceleration t i)
      (edp079H02ValueLp hL (basis.mode i)),
      (edp079H02ValueMemLp hL (basis.mode i)).coeFn_toLp] with x hs hx
    change edp079H02ValueLp hL (basis.mode i) x = (basis.mode i).phi x at hx
    simp only [hs, Pi.smul_apply, smul_eq_mul, hx]
  filter_upwards [hsum, ae_all_iff.2 hterm] with x hs ht
  rw [edp079GalerkinAccelerationLp, hs, edp079GalerkinFieldTT_apply]
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => ht i

theorem edp079Galerkin_accelerationLp_continuous {L : ℝ} (hL : 0 < L)
    {n : ℕ} (basis : EDP079GalerkinFamily L n) (trajectory : EDP079GalerkinTrajectory n)
    (ha : Continuous trajectory.dAcceleration) :
    Continuous (edp079GalerkinAccelerationLp hL basis trajectory) := by
  unfold edp079GalerkinAccelerationLp
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i).comp ha).smul continuous_const

/-- The spatial L² velocity, synthesized using the same basis as acceleration. -/
noncomputable def edp079GalerkinVelocityLp {L : ℝ} (hL : 0 < L)
    {n : ℕ} (basis : EDP079GalerkinFamily L n) (trajectory : EDP079GalerkinTrajectory n)
    (t : ℝ) : Lp ℝ 2 (edp079P4SpaceMeasure L) :=
  ∑ i : Fin n, trajectory.dVelocity t i • edp079H02ValueLp hL (basis.mode i)

theorem edp079Galerkin_velocityLp_ae {L : ℝ} (hL : 0 < L)
    {n : ℕ} (basis : EDP079GalerkinFamily L n) (trajectory : EDP079GalerkinTrajectory n)
    (t : ℝ) :
    ∀ᵐ x ∂edp079P4SpaceMeasure L,
      edp079GalerkinVelocityLp hL basis trajectory t x =
        edp079GalerkinFieldT basis trajectory t x := by
  have hsum := Lp.coeFn_finsetSum Finset.univ
    (fun i : Fin n => trajectory.dVelocity t i • edp079H02ValueLp hL (basis.mode i))
  have hterm : ∀ i : Fin n, ∀ᵐ x ∂edp079P4SpaceMeasure L,
      (trajectory.dVelocity t i • edp079H02ValueLp hL (basis.mode i)) x =
        trajectory.dVelocity t i * (basis.mode i).phi x := by
    intro i
    filter_upwards [Lp.coeFn_smul (trajectory.dVelocity t i)
      (edp079H02ValueLp hL (basis.mode i)),
      (edp079H02ValueMemLp hL (basis.mode i)).coeFn_toLp] with x hs hx
    change edp079H02ValueLp hL (basis.mode i) x = (basis.mode i).phi x at hx
    simp only [hs, Pi.smul_apply, smul_eq_mul, hx]
  filter_upwards [hsum, ae_all_iff.2 hterm] with x hs ht
  rw [edp079GalerkinVelocityLp, hs, edp079GalerkinFieldT_apply]
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => ht i

theorem edp079Galerkin_velocityLp_hasDerivAt {L : ℝ} (hL : 0 < L)
    {n : ℕ} (basis : EDP079GalerkinFamily L n) (trajectory : EDP079GalerkinTrajectory n)
    (t : ℝ) :
    HasDerivAt (edp079GalerkinVelocityLp hL basis trajectory)
      (edp079GalerkinAccelerationLp hL basis trajectory t) t := by
  unfold edp079GalerkinVelocityLp edp079GalerkinAccelerationLp
  exact HasDerivAt.fun_sum fun i _ =>
    (trajectory.hasDerivAt_dVelocity t i).smul_const (edp079H02ValueLp hL (basis.mode i))

/-- Canonical gradient-dual acceleration in the closed gradient Hilbert space. -/
noncomputable def edp079GalerkinAccelerationGradientForce {L : ℝ} (hL : 0 < L)
    {n : ℕ} (basis : EDP079GalerkinFamily L n) (trajectory : EDP079GalerkinTrajectory n)
    (ρ t : ℝ) : edp079H1GradientCompletion hL :=
  ρ • edp079H1GradientForce hL (edp079GalerkinAccelerationLp hL basis trajectory t)

/-- The mass-weighted velocity embedded canonically in the gradient dual. -/
noncomputable def edp079GalerkinVelocityGradientForce {L : ℝ} (hL : 0 < L)
    {n : ℕ} (basis : EDP079GalerkinFamily L n) (trajectory : EDP079GalerkinTrajectory n)
    (ρ t : ℝ) : edp079H1GradientCompletion hL :=
  ρ • edp079H1GradientForce hL (edp079GalerkinVelocityLp hL basis trajectory t)

theorem edp079Galerkin_velocityGradientForce_hasDerivAt {L : ℝ} (hL : 0 < L)
    {n : ℕ} (basis : EDP079GalerkinFamily L n) (trajectory : EDP079GalerkinTrajectory n)
    (ρ t : ℝ) :
    HasDerivAt (edp079GalerkinVelocityGradientForce hL basis trajectory ρ)
      (edp079GalerkinAccelerationGradientForce hL basis trajectory ρ t) t := by
  exact ((edp079H1GradientForce hL).hasFDerivAt.comp_hasDerivAt t
    (edp079Galerkin_velocityLp_hasDerivAt hL basis trajectory t)).const_smul ρ

#print axioms edp079Galerkin_velocityGradientForce_hasDerivAt

theorem edp079Galerkin_accelerationGradientForce_continuous {L : ℝ} (hL : 0 < L)
    {n : ℕ} (basis : EDP079GalerkinFamily L n) (trajectory : EDP079GalerkinTrajectory n)
    (ρ : ℝ) (ha : Continuous trajectory.dAcceleration) :
    Continuous (edp079GalerkinAccelerationGradientForce hL basis trajectory ρ) := by
  exact ((edp079H1GradientForce hL).continuous.comp
    (edp079Galerkin_accelerationLp_continuous hL basis trajectory ha)).const_smul ρ

#print axioms edp079Galerkin_accelerationGradientForce_continuous

/-- Temporal integration by parts for finite Galerkin velocities against
every completed gradient test, retaining the initial trace. -/
theorem edp079Galerkin_velocityGradientForce_time_ibp {L T : ℝ}
    (hL : 0 < L) (hT : 0 ≤ T) {n : ℕ}
    (basis : EDP079GalerkinFamily L n) (trajectory : EDP079GalerkinTrajectory n)
    (ρ : ℝ) (ha : Continuous trajectory.dAcceleration)
    (η : EDP079P4TimeTest T) (z : edp079H1GradientCompletion hL) :
    (∫ t in (0 : ℝ)..T, η.eta t *
      ⟪edp079GalerkinAccelerationGradientForce hL basis trajectory ρ t, z⟫_ℝ) =
    -(η.eta 0 * ⟪edp079GalerkinVelocityGradientForce hL basis trajectory ρ 0, z⟫_ℝ) -
      ∫ t in (0 : ℝ)..T, η.eta' t *
        ⟪edp079GalerkinVelocityGradientForce hL basis trajectory ρ t, z⟫_ℝ := by
  have hv : Continuous (edp079GalerkinVelocityGradientForce hL basis trajectory ρ) :=
    continuous_iff_continuousAt.2 fun t =>
      (edp079Galerkin_velocityGradientForce_hasDerivAt hL basis trajectory ρ t).continuousAt
  have hacc := edp079Galerkin_accelerationGradientForce_continuous hL basis trajectory ρ ha
  apply edp079P4_time_ibp hT η (hv.inner continuous_const).continuousOn
  · intro t _
    simpa using HasDerivAt.inner ℝ
      (edp079Galerkin_velocityGradientForce_hasDerivAt hL basis trajectory ρ t)
      (hasDerivAt_const t z)
  · exact (hacc.inner continuous_const).continuousOn.intervalIntegrable

#print axioms edp079Galerkin_velocityGradientForce_time_ibp

/-- The canonical representative inherits the same gradient-dual estimate
as the finite Galerkin acceleration. -/
theorem edp079Galerkin_accelerationGradientForce_bound {L : ℝ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (trajectory : EDP079GalerkinTrajectory n) (ρ t M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ d : EDP079GalerkinCoefficients n,
      |ρ * (∫ x in (0 : ℝ)..L,
        edp079GalerkinFieldTT (family.finite n).toGalerkinFamily trajectory t x *
        edp079GalerkinApproximation (family.finite n).toGalerkinFamily d x)| ≤
        M * √(∫ x in (0 : ℝ)..L,
          (edp079GalerkinApproximationX (family.finite n).toGalerkinFamily d x) ^ 2)) :
    ‖edp079GalerkinAccelerationGradientForce hL
      (family.finite n).toGalerkinFamily trajectory ρ t‖ ≤
      M * √edp079VirialA2TestConstant := by
  obtain ⟨hacc, F, hF, hpair⟩ :=
    edp079Galerkin_acceleration_gradient_factorization hL family trajectory ρ t M hM hbound
  have heq : edp079GalerkinAccelerationLp hL (family.finite n).toGalerkinFamily trajectory t =
      hacc.toLp (edp079GalerkinFieldTT (family.finite n).toGalerkinFamily trajectory t) := by
    apply Lp.ext
    filter_upwards [edp079Galerkin_accelerationLp_ae hL
      (family.finite n).toGalerkinFamily trajectory t, hacc.coeFn_toLp] with x hx hy
    exact hx.trans hy.symm
  have hnorm := edp079H1_gradientForce_norm_le_extension hL
    (ρ • edp079GalerkinAccelerationLp hL (family.finite n).toGalerkinFamily trajectory t) F
    (fun z => by
      rw [real_inner_smul_left, heq]
      exact hpair z)
  change ‖ρ • edp079H1GradientForce hL
    (edp079GalerkinAccelerationLp hL (family.finite n).toGalerkinFamily trajectory t)‖ ≤ _
  rw [← map_smul]
  exact hnorm.trans hF

#print axioms edp079Galerkin_accelerationGradientForce_bound

/-- Explicit majorant for the mass-weighted Galerkin acceleration. -/
noncomputable def edp079GalerkinAccelerationMajorant {L : ℝ}
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (ν ε c U D : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  let K := (|ε| + 4 * |c| * L * U) * edp079VirialA2Constant
  √(3 * (ν ^ 2 * (∫ x in (0 : ℝ)..L,
      (edp079GalerkinFieldXT (family.finite n).toGalerkinFamily (a n) t x) ^ 2) +
    K ^ 2 * (edp079P3SpectralX family a n t) ^ 2 + D ^ 2))

private theorem acceleration_majorant_sq {L : ℝ} (hL : 0 ≤ L)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (ν ε c U D : ℝ) (n : ℕ) (t : ℝ) :
    (edp079GalerkinAccelerationMajorant family a ν ε c U D n t) ^ 2 =
      3 * (ν ^ 2 * (∫ x in (0 : ℝ)..L,
          (edp079GalerkinFieldXT (family.finite n).toGalerkinFamily (a n) t x) ^ 2) +
        ((|ε| + 4 * |c| * L * U) * edp079VirialA2Constant) ^ 2 *
          (edp079P3SpectralX family a n t) ^ 2 + D ^ 2) := by
  unfold edp079GalerkinAccelerationMajorant
  apply Real.sq_sqrt
  have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..L,
      (edp079GalerkinFieldXT (family.finite n).toGalerkinFamily (a n) t x) ^ 2 :=
    intervalIntegral.integral_nonneg hL (fun _ _ => sq_nonneg _)
  positivity

/-- In the physical virial regime, regular H¹₀ tests have a uniform
time-square-integrable majorant for the Galerkin acceleration. -/
theorem edp079Galerkin_acceleration_regular_tests_L2_majorant {L T : ℝ}
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c U V : ℝ} (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    (hs : ∀ j t, t ∈ Set.Icc (0 : ℝ) T → ∀ k : Fin j,
      edp079GalerkinTrajectoryModeResidual (family.finite j).toGalerkinFamily (a j)
        ρ ν γ ε κ c Vprime t k = 0)
    (ha : ∀ j, Continuous (a j).dAcceleration)
    (hU : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXX (family.finite j).toGalerkinFamily (a j) t x) ^ 2) ≤ U)
    (hV : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (family.finite j).toGalerkinFamily (a j) t x) ^ 2) ≤ V)
    (hsmall : 4 * |c| * L * U * edp079VirialA2Constant < ε) :
    ∃ D B : ℝ, 0 ≤ D ∧ 0 ≤ B ∧
      (∀ j t, t ∈ Set.Icc (0 : ℝ) T → ∀ φ φ' : ℝ → ℝ,
        ContinuousOn φ (Set.uIcc 0 L) → ContinuousOn φ' (Set.uIcc 0 L) →
        (∀ x ∈ Set.Ioo 0 L, HasDerivAt φ (φ' x) x) → φ 0 = 0 → φ L = 0 →
        |ρ * (∫ x in (0 : ℝ)..L,
          edp079GalerkinFieldTT (family.finite j).toGalerkinFamily (a j) t x * φ x)| ≤
          (edp079GalerkinAccelerationMajorant family a ν ε c U D j t *
            √edp079VirialA2TestConstant) *
          √(∫ x in (0 : ℝ)..L, φ' x ^ 2)) ∧
      ∀ j, (∫ t in (0 : ℝ)..T,
        (edp079GalerkinAccelerationMajorant family a ν ε c U D j t) ^ 2) ≤ B := by
  obtain ⟨D, B, hD, hB, htest, hint⟩ :=
    edp079Virial_acceleration_dual_L2_majorant family a hL hT hρ hν hγ hP hVp hs ha hU hV hsmall
  refine ⟨D, B, hD, hB, ?_, ?_⟩
  · intro j t ht φ φ' hφ hφ' hd h0 hL0
    apply edp079Galerkin_acceleration_bound_regular_test hL family (a j) ρ t
      (edp079GalerkinAccelerationMajorant family a ν ε c U D j t) (Real.sqrt_nonneg _)
    · exact htest j t ht
    · exact hφ
    · exact hφ'
    · exact hd
    · exact h0
    · exact hL0
  · intro j
    simp_rw [acceleration_majorant_sq hL.le]
    exact hint j

#print axioms edp079Galerkin_acceleration_regular_tests_L2_majorant

/-- The physical virial estimates provide a bounded gradient-dual extension
at every time. The bound has uniformly bounded time square; no measurable
selection of extensions is asserted here. -/
theorem edp079Galerkin_acceleration_pointwise_dual_majorant {L T : ℝ}
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c U V : ℝ} (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    (hs : ∀ j t, t ∈ Set.Icc (0 : ℝ) T → ∀ k : Fin j,
      edp079GalerkinTrajectoryModeResidual (family.finite j).toGalerkinFamily (a j)
        ρ ν γ ε κ c Vprime t k = 0)
    (ha : ∀ j, Continuous (a j).dAcceleration)
    (hU : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXX (family.finite j).toGalerkinFamily (a j) t x) ^ 2) ≤ U)
    (hV : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (family.finite j).toGalerkinFamily (a j) t x) ^ 2) ≤ V)
    (hsmall : 4 * |c| * L * U * edp079VirialA2Constant < ε) :
    ∃ D B : ℝ, 0 ≤ D ∧ 0 ≤ B ∧
      (∀ j t, t ∈ Set.Icc (0 : ℝ) T →
        let acc := edp079GalerkinFieldTT (family.finite j).toGalerkinFamily (a j) t
        ∃ (hacc : MemLp acc 2 (edp079P4SpaceMeasure L))
          (F : StrongDual ℝ (Lp ℝ 2 (edp079P4SpaceMeasure L))),
          ‖F‖ ≤ edp079GalerkinAccelerationMajorant family a ν ε c U D j t *
            √edp079VirialA2TestConstant ∧
          ∀ z : edp079H02CurvatureCompletion hL,
            F (edp079H02CurvatureCompletionToSlopeLp hL z) =
              ρ * ⟪hacc.toLp acc, edp079H02CurvatureCompletionToValueLp hL z⟫_ℝ) ∧
      ∀ j, (∫ t in (0 : ℝ)..T,
        (edp079GalerkinAccelerationMajorant family a ν ε c U D j t) ^ 2) ≤ B := by
  obtain ⟨D, B, hD, hB, htest, hint⟩ :=
    edp079Virial_acceleration_dual_L2_majorant family a hL hT hρ hν hγ hP hVp hs ha hU hV hsmall
  refine ⟨D, B, hD, hB, ?_, ?_⟩
  · intro j t ht
    exact edp079Galerkin_acceleration_gradient_factorization hL family (a j) ρ t
      (edp079GalerkinAccelerationMajorant family a ν ε c U D j t)
      (Real.sqrt_nonneg _) (htest j t ht)
  · intro j
    simp_rw [acceleration_majorant_sq hL.le]
    exact hint j

#print axioms edp079Galerkin_acceleration_pointwise_dual_majorant

/-- A continuous Hilbert-valued trajectory dominated by a square-integrable
scalar majorant defines a Bochner L² class with the corresponding bound. -/
theorem edp079_continuous_dual_trajectory_L2_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℝ} (hT : 0 ≤ T) (f : ℝ → H) (hf : Continuous f)
    (m : ℝ → ℝ) (hm : IntervalIntegrable (fun t => m t ^ 2) volume 0 T)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖f t‖ ≤ m t) :
    ∃ h : MemLp f 2 (edp079P4SpaceMeasure T),
      ‖h.toLp f‖ ^ 2 ≤ ∫ t in (0 : ℝ)..T, m t ^ 2 := by
  have hfn : MemLp (fun t => ‖f t‖) 2 (edp079P4SpaceMeasure T) :=
    edp079P4_interval_memLp hf.norm.continuousOn 2
  have h : MemLp f 2 (edp079P4SpaceMeasure T) :=
    (memLp_norm_iff hf.aestronglyMeasurable).1 hfn
  refine ⟨h, ?_⟩
  have heq : ‖h.toLp f‖ ^ 2 =
      ∫ t, ‖f t‖ ^ 2 ∂edp079P4SpaceMeasure T := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h.coeFn_toLp] with t ht
    rw [ht, real_inner_self_eq_norm_sq]
  rw [heq, edp079P4SpaceMeasure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hT]
  apply intervalIntegral.integral_mono_on hT
    ((hf.norm.pow 2).continuousOn.intervalIntegrable) hm
  intro t ht
  exact pow_le_pow_left₀ (norm_nonneg _) (hbound t ht) 2

#print axioms edp079_continuous_dual_trajectory_L2_bound

/-- A uniform kinetic bound also controls the canonical dual velocities in
Bochner L², without assuming any additional temporal regularity. -/
theorem edp079Galerkin_velocityGradientForce_uniform_L2 {L T : ℝ}
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (hL : 0 < L) (hT : 0 ≤ T)
    (ρ V : ℝ)
    (hV : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (family.finite j).toGalerkinFamily (a j) t x) ^ 2) ≤ V) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j,
      ∃ h : MemLp (edp079GalerkinVelocityGradientForce hL
        (family.finite j).toGalerkinFamily (a j) ρ) 2 (edp079P4SpaceMeasure T),
        ‖h.toLp _‖ ^ 2 ≤ B := by
  let C := |ρ| * ‖edp079H1GradientForce hL‖ * √V
  refine ⟨T * C ^ 2, mul_nonneg hT (sq_nonneg _), fun j => ?_⟩
  have hpoint : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖edp079GalerkinVelocityGradientForce hL
        (family.finite j).toGalerkinFamily (a j) ρ t‖ ≤ C := by
    intro t ht
    let w := edp079GalerkinVelocityLp hL (family.finite j).toGalerkinFamily (a j) t
    have hw : ‖w‖ ^ 2 = ∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (family.finite j).toGalerkinFamily (a j) t x) ^ 2 := by
      have he := edp079_memLp_norm_sq_integral (Lp.memLp w)
      rw [Lp.toLp_coeFn] at he
      rw [he, intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc]
      apply integral_congr_ae
      filter_upwards [edp079Galerkin_velocityLp_ae hL
        (family.finite j).toGalerkinFamily (a j) t] with x hx
      rw [hx]
    have hnorm : ‖w‖ ≤ √V := by
      have hs := Real.sqrt_le_sqrt (hw ▸ hV j t ht)
      simpa only [Real.sqrt_sq (norm_nonneg _)] using hs
    change ‖ρ • edp079H1GradientForce hL w‖ ≤ C
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ |ρ| * (‖edp079H1GradientForce hL‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left ((edp079H1GradientForce hL).le_opNorm w) (abs_nonneg ρ)
      _ ≤ C := by
        dsimp [C]
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hnorm (norm_nonneg (edp079H1GradientForce hL)))
          (abs_nonneg ρ)
  have hc : Continuous (edp079GalerkinVelocityGradientForce hL
      (family.finite j).toGalerkinFamily (a j) ρ) :=
    continuous_iff_continuousAt.2 fun t =>
      (edp079Galerkin_velocityGradientForce_hasDerivAt hL _ _ ρ t).continuousAt
  obtain ⟨h, hh⟩ := edp079_continuous_dual_trajectory_L2_bound hT _ hc
    (fun _ => C) intervalIntegrable_const hpoint
  refine ⟨h, ?_⟩
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hh

#print axioms edp079Galerkin_velocityGradientForce_uniform_L2

/-- The explicit virial majorant has an integrable square in time. -/
theorem edp079Galerkin_accelerationMajorant_sq_intervalIntegrable {L T : ℝ}
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (ν ε c U D : ℝ) (j : ℕ) :
    IntervalIntegrable (fun t =>
      (edp079GalerkinAccelerationMajorant family a ν ε c U D j t) ^ 2) volume 0 T := by
  have hc : Continuous (fun z : ℝ × ℝ =>
      edp079GalerkinFieldXT (family.finite j).toGalerkinFamily (a j) z.1 z.2) := by
    change Continuous (fun z : ℝ × ℝ => ∑ i : Fin j,
      (a j).dVelocity z.1 i * ((family.finite j).mode i).phix z.2)
    apply continuous_finsetSum
    intro i _
    have ht : Continuous (fun t => (a j).dVelocity t i) :=
      continuous_iff_continuousAt.2 fun t => ((a j).hasDerivAt_dVelocity t i).continuousAt
    have hx : Continuous ((family.finite j).mode i).phix :=
      continuous_iff_continuousAt.2 fun x =>
        (((family.finite j).mode i).hasDerivAt_phix x).continuousAt
    exact (ht.comp continuous_fst).mul (hx.comp continuous_snd)
  have hi := (edp079P3_memLp_of_continuousOn (T := T) (L := L) hc.continuousOn).integrable_sq
  rw [edp079P3SpacetimeMeasure] at hi
  have hd : IntervalIntegrable (fun t => ∫ x in (0 : ℝ)..L,
      (edp079GalerkinFieldXT (family.finite j).toGalerkinFamily (a j) t x) ^ 2) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
    simpa only [IntegrableOn, intervalIntegral.integral_of_le hL,
      ← integral_Icc_eq_integral_Ioc] using hi.integral_prod_left
  simp_rw [acceleration_majorant_sq hL]
  exact (((hd.const_mul (ν ^ 2)).add
    ((edp079P3SpectralX_sq_intervalIntegrable family a T j).const_mul
      (((|ε| + 4 * |c| * L * U) * edp079VirialA2Constant) ^ 2))).add
    intervalIntegrable_const).const_mul 3

#print axioms edp079Galerkin_accelerationMajorant_sq_intervalIntegrable

/-- In the virial regime the canonical acceleration representatives are
Bochner L² in time, uniformly in the Galerkin dimension. -/
theorem edp079Galerkin_accelerationGradientForce_uniform_L2 {L T : ℝ}
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c U V : ℝ} (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    (hs : ∀ j t, t ∈ Set.Icc (0 : ℝ) T → ∀ k : Fin j,
      edp079GalerkinTrajectoryModeResidual (family.finite j).toGalerkinFamily (a j)
        ρ ν γ ε κ c Vprime t k = 0)
    (ha : ∀ j, Continuous (a j).dAcceleration)
    (hU : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXX (family.finite j).toGalerkinFamily (a j) t x) ^ 2) ≤ U)
    (hV : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (family.finite j).toGalerkinFamily (a j) t x) ^ 2) ≤ V)
    (hsmall : 4 * |c| * L * U * edp079VirialA2Constant < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j,
      ∃ h : MemLp (edp079GalerkinAccelerationGradientForce hL
        (family.finite j).toGalerkinFamily (a j) ρ) 2 (edp079P4SpaceMeasure T),
        ‖h.toLp _‖ ^ 2 ≤ B := by
  obtain ⟨D, B, _, hB, htest, hint⟩ :=
    edp079Virial_acceleration_dual_L2_majorant family a hL hT hρ hν hγ hP hVp hs ha hU hV hsmall
  let C := √edp079VirialA2TestConstant
  refine ⟨B * C ^ 2, mul_nonneg hB (sq_nonneg _), fun j => ?_⟩
  have hm : IntervalIntegrable (fun t =>
      (edp079GalerkinAccelerationMajorant family a ν ε c U D j t * C) ^ 2) volume 0 T := by
    simp_rw [mul_pow]
    exact (edp079Galerkin_accelerationMajorant_sq_intervalIntegrable family a hL.le hT
      ν ε c U D j).mul_const (C ^ 2)
  obtain ⟨h, hh⟩ := edp079_continuous_dual_trajectory_L2_bound hT
    (edp079GalerkinAccelerationGradientForce hL (family.finite j).toGalerkinFamily (a j) ρ)
    (edp079Galerkin_accelerationGradientForce_continuous hL _ _ ρ (ha j))
    (fun t => edp079GalerkinAccelerationMajorant family a ν ε c U D j t * C) hm
    (fun t ht => edp079Galerkin_accelerationGradientForce_bound hL family (a j) ρ t _
      (Real.sqrt_nonneg _) (htest j t ht))
  refine ⟨h, hh.trans ?_⟩
  calc
    _ = (∫ t in (0 : ℝ)..T,
        (edp079GalerkinAccelerationMajorant family a ν ε c U D j t) ^ 2) * C ^ 2 := by
      simp_rw [mul_pow]
      rw [intervalIntegral.integral_mul_const]
    _ ≤ B * C ^ 2 := mul_le_mul_of_nonneg_right (by
      simp_rw [acceleration_majorant_sq hL.le]
      exact hint j) (sq_nonneg _)

#print axioms edp079Galerkin_accelerationGradientForce_uniform_L2

local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
local instance : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩

/-- Weak `L²` limits preserve almost-everywhere membership in a closed
convex set. -/
theorem edp079_weak_L2_limit_mem_closed_convex_ae
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (S : Set H) (hS : IsClosed S) (hconv : Convex ℝ S)
    (u : ℕ → Lp H 2 μ) (v : Lp H 2 μ)
    (hu : ∀ n, ∀ᵐ t ∂μ, u n t ∈ S)
    (hw : ∀ z, Tendsto (fun n => ⟪u n, z⟫_ℝ) atTop (𝓝 ⟪v, z⟫_ℝ)) :
    ∀ᵐ t ∂μ, v t ∈ S := by
  let C : Set (Lp H 2 μ) := {w | ∀ᵐ t ∂μ, w t ∈ S}
  have hclosed : IsClosed C := by
    rw [← isSeqClosed_iff_isClosed]
    intro a b ha hb
    obtain ⟨s, _, hs⟩ := (tendstoInMeasure_of_tendsto_Lp hb).exists_seq_tendsto_ae
    filter_upwards [hs, ae_all_iff.2 (fun n => ha (s n))] with t ht htS
    exact hS.mem_of_tendsto ht (Filter.Eventually.of_forall htS)
  have hcv : Convex ℝ C := by
    intro x hx y hy a b ha hb hab
    change ∀ᵐ t ∂μ, (a • x + b • y : Lp H 2 μ) t ∈ S
    filter_upwards [hx, hy, Lp.coeFn_smul a x, Lp.coeFn_smul b y,
      Lp.coeFn_add (a • x) (b • y)] with t hxt hyt hax hby hab'
    rw [hab', Pi.add_apply, hax, hby, Pi.smul_apply, Pi.smul_apply]
    exact hconv hxt hyt ha hb hab
  let K := Lp H 2 μ
  have hsep : Function.Injective (topDualPairing ℝ K).flip := by
    intro x y hxy
    apply ext_inner_right ℝ
    intro z
    have h := LinearMap.congr_fun hxy ((InnerProductSpace.toDual ℝ K) z)
    simpa [topDualPairing, real_inner_comm] using h
  have hweak : Tendsto (fun n => toWeakSpace ℝ K (u n)) atTop
      (𝓝 (toWeakSpace ℝ K v)) := by
    apply (WeakBilin.tendsto_iff_forall_eval_tendsto _ hsep).2
    intro F
    change Tendsto (fun n => F (u n)) atTop (𝓝 (F v))
    have hz := hw ((InnerProductSpace.toDual ℝ K).symm F)
    have hF (x : K) :
        F x = ⟪x, (InnerProductSpace.toDual ℝ K).symm F⟫_ℝ := by
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    simpa only [hF] using hz
  have hm : toWeakSpace ℝ K v ∈ closure (toWeakSpace ℝ K '' C) :=
    mem_closure_of_tendsto hweak (Filter.Eventually.of_forall fun n => ⟨u n, hu n, rfl⟩)
  rw [← hcv.toWeakSpace_closure ℝ, hclosed.closure_eq] at hm
  obtain ⟨w, hwC, hweq⟩ := hm
  have : w = v := (toWeakSpace ℝ K).injective hweq
  simpa only [this, C, Set.mem_ofPred_eq] using hwC

#print axioms edp079_weak_L2_limit_mem_closed_convex_ae

/-- The uniformly bounded canonical trajectories admit a weakly convergent
subsequence in the actual Bochner Hilbert space. -/
theorem edp079Galerkin_accelerationGradientForce_weak_subsequence {L T : ℝ}
    (hL : 0 < L) (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (ρ B : ℝ)
    (hf : ∀ j, MemLp (edp079GalerkinAccelerationGradientForce hL
      (family.finite j).toGalerkinFamily (a j) ρ) 2 (edp079P4SpaceMeasure T))
    (hb : ∀ j, ‖(hf j).toLp _‖ ^ 2 ≤ B) :
    ∃ (s : ℕ → ℕ) (g : Lp (edp079H1GradientCompletion hL) 2 (edp079P4SpaceMeasure T)),
      StrictMono s ∧ ∀ z : Lp (edp079H1GradientCompletion hL) 2 (edp079P4SpaceMeasure T),
        Tendsto (fun j => ⟪(hf (s j)).toLp _, z⟫_ℝ) atTop (𝓝 ⟪g, z⟫_ℝ) := by
  apply edp079P4_weak_subsequence (fun j => (hf j).toLp _) (R := √B)
  intro j
  have h := Real.sqrt_le_sqrt (hb j)
  simpa only [Real.sqrt_sq (norm_nonneg _)] using h

#print axioms edp079Galerkin_accelerationGradientForce_weak_subsequence

/-- A continuous scalar time test times a fixed gradient belongs to the
Bochner L² test space. -/
theorem edp079_gradient_time_test_memLp {L T : ℝ} (hL : 0 < L)
    (η : ℝ → ℝ) (hη : ContinuousOn η (Set.Icc 0 T))
    (z : edp079H1GradientCompletion hL) :
    MemLp (fun t => η t • z) 2 (edp079P4SpaceMeasure T) := by
  have hc : ContinuousOn (fun t => η t • z) (Set.Icc 0 T) := hη.smul continuousOn_const
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact MemLp.of_bound (hc.aestronglyMeasurable measurableSet_Icc) C
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht => hC t ht)

/-- A regular clamped test embedded in the completed gradient space. -/
noncomputable def edp079H1GradientOfRegular {L : ℝ} (hL : 0 < L)
    (φ : EDP079RegularClampedTest L) : edp079H1GradientCompletion hL :=
  let z := edp079H02CurvatureCoreIntoCompletion hL
    ⟨edp079H02CurvatureLp hL φ, Submodule.subset_span ⟨φ, rfl⟩⟩
  ⟨edp079H02CurvatureCompletionToSlopeLp hL z,
    Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ z)⟩

/-- Gradients of regular clamped tests are dense in the completed
`H¹₀` gradient space. -/
theorem edp079H1_regular_gradients_dense {L : ℝ} (hL : 0 < L) :
    DenseRange (edp079H1GradientOfRegular hL) := by
  let R : edp079H02CurvatureCompletion hL → edp079H1GradientCompletion hL := fun z =>
    ⟨edp079H02CurvatureCompletionToSlopeLp hL z,
      Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ z)⟩
  have hR : Continuous R :=
    (edp079H02CurvatureCompletionToSlopeLp hL).continuous.subtype_mk _
  have hcurv : DenseRange (edp079H02CurvatureCoreIntoCompletion hL) := by
    change DenseRange (Set.inclusion
      (show (edp079H02CurvatureCore hL : Set (Lp ℝ 2 (edp079P4SpaceMeasure L))) ⊆
        closure (edp079H02CurvatureCore hL : Set (Lp ℝ 2 (edp079P4SpaceMeasure L))) from
          subset_closure))
    rw [denseRange_inclusion_iff]
  have hRmem (z : edp079H02CurvatureCompletion hL) :
      R z ∈ closure (Set.range (edp079H1GradientOfRegular hL)) := by
    apply hcurv.induction_on
      (p := fun z => R z ∈ closure (Set.range (edp079H1GradientOfRegular hL)))
      z (isClosed_closure.preimage hR)
    intro y
    obtain ⟨φ, hφ⟩ := (edp079H02_curvatureCore_mem_iff hL (y : Lp ℝ 2 _)).1 y.property
    have hy : y = ⟨edp079H02CurvatureLp hL φ, Submodule.subset_span ⟨φ, rfl⟩⟩ :=
      Subtype.ext hφ.symm
    rw [hy]
    exact subset_closure ⟨φ, rfl⟩
  intro y
  apply (gradientCoreInclusion_dense hL).induction_on
    (p := fun y => y ∈ closure (Set.range (edp079H1GradientOfRegular hL)))
    y isClosed_closure
  intro z
  obtain ⟨u, hu⟩ := z.property
  have heq : edp079H1GradientCoreInclusion hL z = R u := Subtype.ext hu.symm
  rw [heq]
  exact hRmem u

#print axioms edp079H1_regular_gradients_dense

/-- A countable family of regular clamped tests is dense in the completed
gradient space. -/
theorem edp079H1_countable_regular_gradients_dense {L : ℝ} (hL : 0 < L) :
    ∃ φ : ℕ → EDP079RegularClampedTest L,
      DenseRange (fun n => edp079H1GradientOfRegular hL (φ n)) := by
  classical
  have hdense : Dense (Set.range (edp079H1GradientOfRegular hL)) :=
    edp079H1_regular_gradients_dense hL
  obtain ⟨S, hsub, hc, hS⟩ := hdense.exists_countable_dense_subset
  obtain ⟨f, hf⟩ := hc.exists_eq_range hS.nonempty
  rw [hf] at hsub hS
  have hmem (n : ℕ) : f n ∈ Set.range (edp079H1GradientOfRegular hL) :=
    hsub ⟨n, rfl⟩
  choose φ hφ using hmem
  refine ⟨φ, ?_⟩
  have heq : (fun n => edp079H1GradientOfRegular hL (φ n)) = f := by
    funext n
    exact hφ n
  rw [heq]
  exact hS

#print axioms edp079H1_countable_regular_gradients_dense

/-- A regular-test identity with a continuous gradient-space right side
extends on one common full-measure set to every gradient, including
time-dependent choices. -/
theorem edp079H1_regular_pairing_extends_ae {L T : ℝ} (hL : 0 < L)
    (F : ℝ → edp079H1GradientCompletion hL)
    (A B : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hregular : ∀ φ : EDP079RegularClampedTest L,
      ∀ᵐ t ∂edp079P4SpaceMeasure T,
        ⟪F t, edp079H1GradientOfRegular hL φ⟫_ℝ =
          ⟪A t, (edp079H1GradientOfRegular hL φ :
            Lp ℝ 2 (edp079P4SpaceMeasure L))⟫_ℝ +
            ⟪B t, edp079H1GradientToValue hL (edp079H1GradientOfRegular hL φ)⟫_ℝ) :
    ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ g : edp079H1GradientCompletion hL,
      ⟪F t, g⟫_ℝ =
        ⟪A t, (g : Lp ℝ 2 (edp079P4SpaceMeasure L))⟫_ℝ +
          ⟪B t, edp079H1GradientToValue hL g⟫_ℝ := by
  obtain ⟨φ, hdense⟩ := edp079H1_countable_regular_gradients_dense hL
  have hcommon : ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ n, _ := ae_all_iff.2 (fun n => hregular (φ n))
  filter_upwards [hcommon] with t ht
  intro g
  have hclosed : IsClosed {g : edp079H1GradientCompletion hL |
      ⟪F t, g⟫_ℝ =
        ⟪A t, (g : Lp ℝ 2 (edp079P4SpaceMeasure L))⟫_ℝ +
          ⟪B t, edp079H1GradientToValue hL g⟫_ℝ} := by
    apply isClosed_eq (continuous_const.inner continuous_id)
    exact (continuous_const.inner continuous_subtype_val).add
      (continuous_const.inner (edp079H1GradientToValue hL).continuous)
  exact hdense.induction_on g hclosed ht

#print axioms edp079H1_regular_pairing_extends_ae

theorem edp079H1_gradientToValue_regular {L : ℝ} (hL : 0 < L)
    (φ : EDP079RegularClampedTest L) :
    edp079H1GradientToValue hL (edp079H1GradientOfRegular hL φ) =
      edp079H02ValueLp hL φ := by
  unfold edp079H1GradientOfRegular
  rw [edp079H1_gradientToValue_on_clamped, edp079H02_regular_curvatureCompletionToValueLp]

/-- A countable family of regular clamped tests has dense values in the pivot. -/
theorem edp079H1_countable_regular_values_dense {L : ℝ} (hL : 0 < L) :
    ∃ φ : ℕ → EDP079RegularClampedTest L, DenseRange (fun n =>
      edp079H1GradientToValue hL (edp079H1GradientOfRegular hL (φ n))) := by
  classical
  have hdense : Dense (Set.range (edp079H02ValueLp hL)) :=
    edp079H02_regularValueLp_denseRange hL
  obtain ⟨S, hsub, hc, hS⟩ := hdense.exists_countable_dense_subset
  obtain ⟨f, hf⟩ := hc.exists_eq_range hS.nonempty
  rw [hf] at hsub hS
  have hmem (n : ℕ) : f n ∈ Set.range (edp079H02ValueLp hL) :=
    hsub ⟨n, rfl⟩
  choose φ hφ using hmem
  refine ⟨φ, ?_⟩
  have heq : (fun n => edp079H1GradientToValue hL
      (edp079H1GradientOfRegular hL (φ n))) = f := by
    funext n
    rw [edp079H1_gradientToValue_regular, hφ n]
  rw [heq]
  exact hS

#print axioms edp079H1_countable_regular_values_dense

/-- The canonical velocity pairs with a regular gradient test exactly as the
physical Galerkin velocity pairs with the test's value. -/
theorem edp079Galerkin_velocityGradientForce_regular_pair {L : ℝ} (hL : 0 < L)
    {n : ℕ} (basis : EDP079GalerkinFamily L n) (trajectory : EDP079GalerkinTrajectory n)
    (ρ t : ℝ) (φ : EDP079RegularClampedTest L) :
    ⟪edp079GalerkinVelocityGradientForce hL basis trajectory ρ t,
      edp079H1GradientOfRegular hL φ⟫_ℝ =
      ρ * ∫ x, edp079GalerkinFieldT basis trajectory t x * φ.phi x
        ∂edp079P4SpaceMeasure L := by
  let z := edp079H02CurvatureCoreIntoCompletion hL
    ⟨edp079H02CurvatureLp hL φ, Submodule.subset_span ⟨φ, rfl⟩⟩
  have hp := edp079H1_gradientForce_pairing hL
    (edp079GalerkinVelocityLp hL basis trajectory t) z
  change ⟪edp079H1GradientForce hL (edp079GalerkinVelocityLp hL basis trajectory t),
      edp079H1GradientOfRegular hL φ⟫_ℝ =
    ⟪edp079GalerkinVelocityLp hL basis trajectory t,
      edp079H02CurvatureCompletionToValueLp hL z⟫_ℝ at hp
  have hs := real_inner_smul_left
    (edp079H1GradientForce hL (edp079GalerkinVelocityLp hL basis trajectory t))
    (edp079H1GradientOfRegular hL φ) ρ
  change ⟪edp079GalerkinVelocityGradientForce hL basis trajectory ρ t,
    edp079H1GradientOfRegular hL φ⟫_ℝ = _ at hs
  rw [hs, hp, edp079H02_regular_curvatureCompletionToValueLp, L2.inner_def]
  apply congrArg (fun r : ℝ => ρ * r)
  apply integral_congr_ae
  filter_upwards [edp079Galerkin_velocityLp_ae hL basis trajectory t,
    (edp079H02ValueMemLp hL φ).coeFn_toLp] with x hx hy
  change edp079H02ValueLp hL φ x = φ.phi x at hy
  simp only [Real.inner_apply, hx, hy]

#print axioms edp079Galerkin_velocityGradientForce_regular_pair

/-- The Bochner pairing of a finite dual velocity with a separated test
coincides with the physical space-time velocity pairing. -/
theorem edp079Galerkin_velocityGradientForce_tensor_pair {L T : ℝ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (ρ : ℝ) (j : ℕ)
    (b : ℝ → ℝ) (hb : ContinuousOn b (Set.Icc 0 T))
    (φ : EDP079RegularClampedTest L)
    (hv : MemLp (edp079GalerkinVelocityGradientForce hL
      (family.finite j).toGalerkinFamily (a j) ρ) 2 (edp079P4SpaceMeasure T)) :
    ⟪hv.toLp _, (edp079_gradient_time_test_memLp hL b hb
      (edp079H1GradientOfRegular hL φ)).toLp _⟫_ℝ =
      ρ * ∫ p, edp079P4VelocityField family a j p * (b p.1 * φ.phi p.2)
        ∂edp079P3SpacetimeMeasure T L := by
  have hφ : ContinuousOn φ.phi (Set.Icc 0 L) := by
    simpa only [Set.uIcc_of_le hL.le] using φ.phi_continuousOn
  have hi := (edp079P4_velocity_mem family a T j).integrable_mul
    (edp079P4_tensor_memLp hb hφ 2)
  have hp : (∫ p, edp079P4VelocityField family a j p * (b p.1 * φ.phi p.2)
      ∂edp079P3SpacetimeMeasure T L) =
      ∫ t, ∫ x, edp079P4VelocityField family a j (t, x) * (b t * φ.phi x)
        ∂edp079P4SpaceMeasure L ∂edp079P4SpaceMeasure T := by
    rw [edp079P3SpacetimeMeasure] at hi ⊢
    exact integral_prod _ hi
  rw [L2.inner_def, hp, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hv.coeFn_toLp, (edp079_gradient_time_test_memLp hL b hb
    (edp079H1GradientOfRegular hL φ)).coeFn_toLp] with t ht hu
  rw [ht, hu]
  have hs := real_inner_smul_right
    (edp079GalerkinVelocityGradientForce hL (family.finite j).toGalerkinFamily (a j) ρ t)
    (edp079H1GradientOfRegular hL φ) (b t)
  rw [hs, edp079Galerkin_velocityGradientForce_regular_pair]
  have hin : (∫ x, edp079P4VelocityField family a j (t, x) * (b t * φ.phi x)
      ∂edp079P4SpaceMeasure L) =
      b t * ∫ x, edp079GalerkinFieldT (family.finite j).toGalerkinFamily (a j) t x * φ.phi x
        ∂edp079P4SpaceMeasure L := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    dsimp [edp079P4VelocityField]
    ring
  rw [hin]
  ring

#print axioms edp079Galerkin_velocityGradientForce_tensor_pair

/-- Any weak space-time velocity limit agrees with the canonical dual
velocity limit on separated regular tests along the same indices. -/
theorem edp079Galerkin_velocityGradientForce_limit_pair {L T : ℝ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (ρ : ℝ) (s : ℕ → ℕ)
    (hv : ∀ j, MemLp (edp079GalerkinVelocityGradientForce hL
      (family.finite (s j)).toGalerkinFamily (a (s j)) ρ) 2 (edp079P4SpaceMeasure T))
    (v : Lp (edp079H1GradientCompletion hL) 2 (edp079P4SpaceMeasure T))
    (w : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hdual : ∀ z, Tendsto (fun j => ⟪(hv j).toLp _, z⟫_ℝ) atTop (𝓝 ⟪v, z⟫_ℝ))
    (hphysical : EDP079P4WeakLimit (edp079P3SpacetimeMeasure T L)
      (fun j => edp079P4VelocityField family a (s j)) w)
    (b : ℝ → ℝ) (hb : ContinuousOn b (Set.Icc 0 T))
    (φ : EDP079RegularClampedTest L) :
    ⟪v, (edp079_gradient_time_test_memLp hL b hb
      (edp079H1GradientOfRegular hL φ)).toLp _⟫_ℝ =
      ρ * ∫ p, w p * (b p.1 * φ.phi p.2) ∂edp079P3SpacetimeMeasure T L := by
  have hφ : ContinuousOn φ.phi (Set.Icc 0 L) := by
    simpa only [Set.uIcc_of_le hL.le] using φ.phi_continuousOn
  have hp := (hphysical (fun p => b p.1 * φ.phi p.2)
    (edp079P4_tensor_memLp hb hφ 2)).const_mul ρ
  have heq : ∀ j, ⟪(hv j).toLp _, (edp079_gradient_time_test_memLp hL b hb
      (edp079H1GradientOfRegular hL φ)).toLp _⟫_ℝ =
      ρ * ∫ p, edp079P4VelocityField family a (s j) p * (b p.1 * φ.phi p.2)
        ∂edp079P3SpacetimeMeasure T L :=
    fun j => edp079Galerkin_velocityGradientForce_tensor_pair hL family a ρ (s j) b hb φ (hv j)
  exact tendsto_nhds_unique (hdual _) (hp.congr fun j => (heq j).symm)

#print axioms edp079Galerkin_velocityGradientForce_limit_pair

/-- The two weak limits agree on almost every time slice for each fixed
regular spatial test. -/
theorem edp079Galerkin_velocityGradientForce_physical_slice_ae {L T : ℝ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (ρ : ℝ) (s : ℕ → ℕ)
    (hv : ∀ j, MemLp (edp079GalerkinVelocityGradientForce hL
      (family.finite (s j)).toGalerkinFamily (a (s j)) ρ) 2 (edp079P4SpaceMeasure T))
    (v : Lp (edp079H1GradientCompletion hL) 2 (edp079P4SpaceMeasure T))
    (w : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hdual : ∀ z, Tendsto (fun j => ⟪(hv j).toLp _, z⟫_ℝ) atTop (𝓝 ⟪v, z⟫_ℝ))
    (hphysical : EDP079P4WeakLimit (edp079P3SpacetimeMeasure T L)
      (fun j => edp079P4VelocityField family a (s j)) w)
    (φ : EDP079RegularClampedTest L) :
    ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ⟪v t, edp079H1GradientOfRegular hL φ⟫_ℝ =
        ρ * ∫ x, w (t, x) * φ.phi x ∂edp079P4SpaceMeasure L := by
  let z := edp079H1GradientOfRegular hL φ
  have hvint : Integrable (fun t => ⟪v t, z⟫_ℝ) (edp079P4SpaceMeasure T) := by
    have hm := (innerSL ℝ z).comp_memLp v
    have hi := memLp_one_iff_integrable.mp (hm.mono_exponent (by norm_num))
    convert hi using 1
    funext t
    exact real_inner_comm _ _
  have hφ : ContinuousOn φ.phi (Set.Icc 0 L) := by
    simpa only [Set.uIcc_of_le hL.le] using φ.phi_continuousOn
  have hφmem : MemLp φ.phi 2 (edp079P4SpaceMeasure L) :=
    edp079P4_interval_memLp hφ 2
  have hwint : Integrable (fun p => w p * φ.phi p.2)
      (edp079P3SpacetimeMeasure T L) :=
    (Lp.memLp w).integrable_mul (hφmem.comp_snd (edp079P4SpaceMeasure T))
  apply ae_eq_of_integral_contDiff_smul_eq hvint.locallyIntegrable
    (hwint.integral_prod_left.const_mul ρ).locallyIntegrable
  intro b hb _
  have hpair := edp079Galerkin_velocityGradientForce_limit_pair hL family a ρ s hv v w
    hdual hphysical b hb.continuous.continuousOn φ
  have hleft : ⟪v, (edp079_gradient_time_test_memLp hL b
      hb.continuous.continuousOn z).toLp _⟫_ℝ =
      ∫ t, b t * ⟪v t, z⟫_ℝ ∂edp079P4SpaceMeasure T := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(edp079_gradient_time_test_memLp hL b
      hb.continuous.continuousOn z).coeFn_toLp] with t ht
    rw [ht]
    exact real_inner_smul_right (v t) z (b t)
  have htestint : Integrable (fun p => w p * (b p.1 * φ.phi p.2))
      (edp079P3SpacetimeMeasure T L) :=
    (Lp.memLp w).integrable_mul
      (edp079P4_tensor_memLp hb.continuous.continuousOn hφ 2)
  have hright : (∫ t, b t * (ρ * ∫ x, w (t, x) * φ.phi x
      ∂edp079P4SpaceMeasure L) ∂edp079P4SpaceMeasure T) =
      ρ * ∫ p, w p * (b p.1 * φ.phi p.2) ∂edp079P3SpacetimeMeasure T L := by
    change Integrable (fun p => w p * (b p.1 * φ.phi p.2))
      ((edp079P4SpaceMeasure T).prod (edp079P4SpaceMeasure L)) at htestint
    change (∫ t, b t * (ρ * ∫ x, w (t, x) * φ.phi x
      ∂edp079P4SpaceMeasure L) ∂edp079P4SpaceMeasure T) =
      ρ * ∫ p, w p * (b p.1 * φ.phi p.2)
        ∂(edp079P4SpaceMeasure T).prod (edp079P4SpaceMeasure L)
    rw [integral_prod _ htestint, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with t
    have hin : (∫ x, w (t, x) * (b t * φ.phi x) ∂edp079P4SpaceMeasure L) =
        b t * ∫ x, w (t, x) * φ.phi x ∂edp079P4SpaceMeasure L := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      ring
    rw [hin]
    ring
  rw [hleft] at hpair
  simpa only [smul_eq_mul] using hpair.trans hright.symm

#print axioms edp079Galerkin_velocityGradientForce_physical_slice_ae

/-- Weak convergence of both canonical Galerkin velocity and acceleration
passes their finite-dimensional temporal integration-by-parts identity to
the limit, for tests vanishing at both time endpoints. -/
theorem edp079Galerkin_gradientForce_weak_time_derivative {L T : ℝ}
    (hL : 0 < L) (hT : 0 ≤ T)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (ρ : ℝ)
    (ha : ∀ j, Continuous (a j).dAcceleration)
    (s : ℕ → ℕ)
    (hf : ∀ j, MemLp (edp079GalerkinAccelerationGradientForce hL
      (family.finite (s j)).toGalerkinFamily (a (s j)) ρ) 2 (edp079P4SpaceMeasure T))
    (hv : ∀ j, MemLp (edp079GalerkinVelocityGradientForce hL
      (family.finite (s j)).toGalerkinFamily (a (s j)) ρ) 2 (edp079P4SpaceMeasure T))
    (f v : Lp (edp079H1GradientCompletion hL) 2 (edp079P4SpaceMeasure T))
    (hflim : ∀ z, Tendsto (fun j => ⟪(hf j).toLp _, z⟫_ℝ) atTop (𝓝 ⟪f, z⟫_ℝ))
    (hvlim : ∀ z, Tendsto (fun j => ⟪(hv j).toLp _, z⟫_ℝ) atTop (𝓝 ⟪v, z⟫_ℝ))
    (η : EDP079P4TimeTest T) (hη0 : η.eta 0 = 0)
    (z : edp079H1GradientCompletion hL) :
    ⟪f, (edp079_gradient_time_test_memLp hL η.eta η.hc z).toLp _⟫_ℝ =
      -⟪v, (edp079_gradient_time_test_memLp hL η.eta' η.hdc z).toLp _⟫_ℝ := by
  let e := edp079_gradient_time_test_memLp hL η.eta η.hc z
  let e' := edp079_gradient_time_test_memLp hL η.eta' η.hdc z
  have pair {g : ℝ → edp079H1GradientCompletion hL}
      (hg : MemLp g 2 (edp079P4SpaceMeasure T))
      {b : ℝ → ℝ} (hb : ContinuousOn b (Set.Icc 0 T)) :
      ⟪hg.toLp g, (edp079_gradient_time_test_memLp hL b hb z).toLp _⟫_ℝ =
        ∫ t in (0 : ℝ)..T, b t * ⟪g t, z⟫_ℝ := by
    rw [L2.inner_def, intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp, (edp079_gradient_time_test_memLp hL b hb z).coeFn_toLp] with t ht hu
    rw [ht, hu]
    exact real_inner_smul_right (g t) z (b t)
  have heq : ∀ j, ⟪(hf j).toLp _, e.toLp _⟫_ℝ =
      -⟪(hv j).toLp _, e'.toLp _⟫_ℝ := by
    intro j
    rw [pair (hf j) η.hc, pair (hv j) η.hdc]
    have h := edp079Galerkin_velocityGradientForce_time_ibp hL hT
      (family.finite (s j)).toGalerkinFamily (a (s j)) ρ (ha (s j)) η z
    simpa only [hη0, zero_mul, neg_zero, zero_sub] using h
  exact tendsto_nhds_unique (hflim (e.toLp _))
    ((hvlim (e'.toLp _)).neg.congr fun j => (heq j).symm)

#print axioms edp079Galerkin_gradientForce_weak_time_derivative

/-- Every fixed gradient test has an absolutely continuous temporal moment.
This is a scalar trace statement, not yet a strong pivot-space trace. -/
theorem edp079_gradientForce_scalar_time_trace {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (f v : Lp (edp079H1GradientCompletion hL) 2 (edp079P4SpaceMeasure T))
    (hweak : ∀ (η : EDP079P4TimeTest T), η.eta 0 = 0 →
      ∀ z : edp079H1GradientCompletion hL,
        ⟪f, (edp079_gradient_time_test_memLp hL η.eta η.hc z).toLp _⟫_ℝ =
          -⟪v, (edp079_gradient_time_test_memLp hL η.eta' η.hdc z).toLp _⟫_ℝ)
    (z : edp079H1GradientCompletion hL) :
    ∃ F : ℝ → ℝ, Continuous F ∧ AbsolutelyContinuousOnInterval F 0 T ∧
      F =ᵐ[edp079P4SpaceMeasure T] (fun t => ⟪v t, z⟫_ℝ) ∧
      ∀ᵐ t, t ∈ Set.Icc (0 : ℝ) T → HasDerivAt F ⟪f t, z⟫_ℝ t := by
  let Hv := (innerSL ℝ z).comp_memLp v
  let Hf := (innerSL ℝ z).comp_memLp f
  let V := Hv.toLp _
  let A := Hf.toLp _
  have pair (r : Lp (edp079H1GradientCompletion hL) 2 (edp079P4SpaceMeasure T))
      (b : ℝ → ℝ) (hb : ContinuousOn b (Set.Icc 0 T)) :
      ⟪r, (edp079_gradient_time_test_memLp hL b hb z).toLp _⟫_ℝ =
        ∫ t, ⟪r t, z⟫_ℝ * b t ∂edp079P4SpaceMeasure T := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(edp079_gradient_time_test_memLp hL b hb z).coeFn_toLp] with t ht
    rw [ht]
    exact (real_inner_smul_right (r t) z (b t)).trans (mul_comm _ _)
  have hdist : EDP079DistributionalDerivative V A := by
    intro φ hφ hs
    let η : EDP079P4TimeTest T :=
      ⟨φ, deriv φ, hφ.continuous.continuousOn,
        (hφ.continuous_deriv (by simp)).continuousOn,
        fun t _ => hφ.differentiable (by simp) t |>.hasDerivAt,
        image_eq_zero_of_notMem_tsupport (by
          intro ht; exact (lt_irrefl T) (hs ht).2)⟩
    have hη0 : η.eta 0 = 0 := image_eq_zero_of_notMem_tsupport (by
      intro ht; exact (lt_irrefl (0 : ℝ)) (hs ht).1)
    have h := hweak η hη0 z
    rw [pair f φ η.hc, pair v (deriv φ) η.hdc] at h
    have hs0 : Function.support φ ⊆ Set.Ioc (0 : ℝ) T :=
      (subset_closure : Function.support φ ⊆ tsupport φ).trans (hs.trans Set.Ioo_subset_Ioc_self)
    have hs1 : Function.support (deriv φ) ⊆ Set.Ioc (0 : ℝ) T :=
      support_deriv_subset.trans (hs.trans Set.Ioo_subset_Ioc_self)
    have integral (a b : ℝ → ℝ) (hb : Function.support b ⊆ Set.Ioc (0 : ℝ) T) :
        (∫ t, a t * b t ∂edp079P4SpaceMeasure T) = ∫ t, a t * b t := by
      rw [edp079P4SpaceMeasure, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le]
      exact intervalIntegral.integral_eq_integral_of_support_subset
        ((Function.support_mul_subset_right a b).trans hb)
    have hvEq : (∫ t, V t * deriv φ t) =
        ∫ t, ⟪v t, z⟫_ℝ * deriv φ t := by
      rw [← integral _ _ hs1, ← integral _ _ hs1]
      apply integral_congr_ae
      filter_upwards [Hv.coeFn_toLp] with t ht
      change V t = ⟪z, v t⟫_ℝ at ht
      rw [ht, real_inner_comm]
    have hfEq : (∫ t, A t * φ t) = ∫ t, ⟪f t, z⟫_ℝ * φ t := by
      rw [← integral _ _ hs0, ← integral _ _ hs0]
      apply integral_congr_ae
      filter_upwards [Hf.coeFn_toLp] with t ht
      change A t = ⟪z, f t⟫_ℝ at ht
      rw [ht, real_inner_comm]
    rw [hvEq, hfEq, ← integral _ _ hs1, ← integral _ _ hs0]
    linarith
  obtain ⟨F, hFc, hFac, hFeq, hFder⟩ :=
    edp079P9_Lp_distributional_derivative_representative hT V A hdist
  refine ⟨F, hFc, hFac, ?_, ?_⟩
  · filter_upwards [hFeq, Hv.coeFn_toLp] with t ht hv
    change V t = ⟪z, v t⟫_ℝ at hv
    rw [ht, hv, real_inner_comm]
  · have hA := (ae_restrict_iff' measurableSet_Icc).1 Hf.coeFn_toLp
    filter_upwards [hFder, hA] with t ht ha hmem
    have heq : A t = ⟪f t, z⟫_ℝ := by
      have ha' := ha hmem
      change A t = ⟪z, f t⟫_ℝ at ha'
      rw [ha', real_inner_comm]
    simpa only [heq] using ht hmem

#print axioms edp079_gradientForce_scalar_time_trace

/-- Scalar dual moments satisfy the exact balance between any two times. -/
theorem edp079_gradientForce_scalar_time_balance {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (f v : Lp (edp079H1GradientCompletion hL) 2 (edp079P4SpaceMeasure T))
    (hweak : ∀ (η : EDP079P4TimeTest T), η.eta 0 = 0 →
      ∀ z : edp079H1GradientCompletion hL,
        ⟪f, (edp079_gradient_time_test_memLp hL η.eta η.hc z).toLp _⟫_ℝ =
          -⟪v, (edp079_gradient_time_test_memLp hL η.eta' η.hdc z).toLp _⟫_ℝ)
    (z : edp079H1GradientCompletion hL) :
    ∃ F : ℝ → ℝ, Continuous F ∧ AbsolutelyContinuousOnInterval F 0 T ∧
      F =ᵐ[edp079P4SpaceMeasure T] (fun t => ⟪v t, z⟫_ℝ) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T,
        F t - F s = ∫ r in s..t, ⟪f r, z⟫_ℝ := by
  obtain ⟨F, hFc, hFac, hFeq, hFder⟩ :=
    edp079_gradientForce_scalar_time_trace hL hT f v hweak z
  refine ⟨F, hFc, hFac, hFeq, ?_⟩
  intro s hs t ht
  have hsub : Set.uIcc s t ⊆ Set.uIcc (0 : ℝ) T := by
    rw [Set.uIcc_of_le hT.le]
    intro r hr
    have hr' : r ∈ Set.Icc (min s t) (max s t) := hr
    constructor
    · exact (le_min hs.1 ht.1).trans hr'.1
    · exact hr'.2.trans (max_le hs.2 ht.2)
  have h := (hFac.mono hsub).integral_deriv_eq_sub
  have heq : (∫ r in s..t, deriv F r) = ∫ r in s..t, ⟪f r, z⟫_ℝ := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hFder] with r hr hrI
    apply (hr ?_).deriv
    have := hsub (Set.uIoc_subset_uIcc hrI)
    simpa only [Set.uIcc_of_le hT.le] using this
  exact h.symm.trans heq

#print axioms edp079_gradientForce_scalar_time_balance

/-- The weak dual velocity has a single continuous representative obtained
as a Bochner primitive of the dual acceleration. -/
theorem edp079_gradientForce_continuous_dual_trace {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (f v : Lp (edp079H1GradientCompletion hL) 2 (edp079P4SpaceMeasure T))
    (hweak : ∀ (η : EDP079P4TimeTest T), η.eta 0 = 0 →
      ∀ z : edp079H1GradientCompletion hL,
        ⟪f, (edp079_gradient_time_test_memLp hL η.eta η.hc z).toLp _⟫_ℝ =
          -⟪v, (edp079_gradient_time_test_memLp hL η.eta' η.hdc z).toLp _⟫_ℝ) :
    ∃ V : ℝ → edp079H1GradientCompletion hL,
      Continuous V ∧ V =ᵐ[edp079P4SpaceMeasure T] v ∧
      (∀ s t, V t - V s = ∫ r in s..t, (Set.Icc (0 : ℝ) T).indicator f r) ∧
      ∀ᵐ t, t ∈ Set.Icc (0 : ℝ) T → HasDerivAt V (f t) t := by
  classical
  let G := edp079H1GradientCompletion hL
  let μ := edp079P4SpaceMeasure T
  let a : ℝ → G := (Set.Icc (0 : ℝ) T).indicator f
  have ha : Integrable a volume := by
    have hf : Integrable (fun t => f t) μ :=
      memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent (by norm_num))
    change IntegrableOn (fun t => f t) (Set.Icc (0 : ℝ) T) volume at hf
    exact hf.integrable_indicator measurableSet_Icc
  let P : ℝ → G := fun t => ∫ r in (0 : ℝ)..t, a r
  have hPc : Continuous P := ha.continuous_primitive 0
  have hPpair (s t : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) T)
      (ht : t ∈ Set.Icc (0 : ℝ) T) (z : G) :
      ⟪P t - P s, z⟫_ℝ = ∫ r in s..t, ⟪f r, z⟫_ℝ := by
    have hsub : Set.uIcc s t ⊆ Set.Icc (0 : ℝ) T := by
      intro r hr
      have hr' : r ∈ Set.Icc (min s t) (max s t) := hr
      exact ⟨(le_min hs.1 ht.1).trans hr'.1, hr'.2.trans (max_le hs.2 ht.2)⟩
    have hP : P t - P s = ∫ r in s..t, a r := by
      dsimp [P]
      have hi := intervalIntegral.integral_add_adjacent_intervals
        (ha.intervalIntegrable (a := 0) (b := s)) (ha.intervalIntegrable (a := s) (b := t))
      rw [← hi]
      abel
    rw [hP]
    have hlin := (innerSL ℝ z).intervalIntegral_comp_comm
      (ha.intervalIntegrable (a := s) (b := t))
    change (∫ r in s..t, ⟪z, a r⟫_ℝ) = ⟪z, ∫ r in s..t, a r⟫_ℝ at hlin
    rw [real_inner_comm, ← hlin]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [] with r hr
    have hr' : r ∈ Set.Icc (0 : ℝ) T := hsub (Set.uIoc_subset_uIcc hr)
    simp [a, hr', real_inner_comm]
  let d : ℕ → G := TopologicalSpace.denseSeq G
  let F (n : ℕ) : ℝ → ℝ :=
    Classical.choose (edp079_gradientForce_scalar_time_balance hL hT f v hweak (d n))
  have Fspec (n : ℕ) :
      Continuous (F n) ∧ AbsolutelyContinuousOnInterval (F n) 0 T ∧
      F n =ᵐ[μ] (fun t => ⟪v t, d n⟫_ℝ) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T,
        F n t - F n s = ∫ r in s..t, ⟪f r, d n⟫_ℝ :=
    Classical.choose_spec (edp079_gradientForce_scalar_time_balance hL hT f v hweak (d n))
  have hm : μ ≠ 0 := by
    intro hz
    have hp : 0 < μ (Set.Icc (0 : ℝ) T) := by
      simp [μ, edp079P4SpaceMeasure, Measure.restrict_apply, Real.volume_Icc, hT]
    have he : μ (Set.Icc (0 : ℝ) T) = 0 := by rw [hz]; simp
    exact (ne_of_gt hp) he
  have : (ae μ).NeBot := ae_neBot.2 hm
  have hgood : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) T ∧
      ∀ n, F n t = ⟪v t, d n⟫_ℝ :=
    (ae_restrict_mem measurableSet_Icc).and (ae_all_iff.2 fun n => (Fspec n).2.2.1)
  obtain ⟨t₀, ht₀, ht₀F⟩ := hgood.exists
  let V : ℝ → G := fun t => v t₀ + (P t - P t₀)
  have hV : V =ᵐ[μ] v := by
    filter_upwards [hgood] with t ht
    have hn (n : ℕ) : ⟪V t, d n⟫_ℝ = ⟪v t, d n⟫_ℝ := by
      have hb := (Fspec n).2.2.2 t₀ ht₀ t ht.1
      rw [← hPpair t₀ t ht₀ ht.1 (d n), ht₀F n, ht.2 n] at hb
      dsimp [V]
      rw [inner_add_left]
      change ⟪v t₀, d n⟫_ℝ + ⟪P t - P t₀, d n⟫_ℝ = ⟪v t, d n⟫_ℝ
      linarith
    apply ext_inner_right ℝ
    intro z
    have hcont₁ : Continuous (fun z : G => ⟪V t, z⟫_ℝ) := continuous_const.inner continuous_id
    have hcont₂ : Continuous (fun z : G => ⟪v t, z⟫_ℝ) := continuous_const.inner continuous_id
    have heq := (TopologicalSpace.denseRange_denseSeq G).equalizer hcont₁ hcont₂ (by
      funext n
      exact hn n)
    exact congrFun heq z
  refine ⟨V, continuous_const.add (hPc.sub continuous_const), hV, ?_, ?_⟩
  · intro s t
    change (v t₀ + (P t - P t₀)) - (v t₀ + (P s - P t₀)) =
      ∫ r in s..t, a r
    have hi := intervalIntegral.integral_add_adjacent_intervals
      (ha.intervalIntegrable (a := 0) (b := s)) (ha.intervalIntegrable (a := s) (b := t))
    change P s + (∫ r in s..t, a r) = P t at hi
    rw [← hi]
    abel
  · filter_upwards [ha.intervalIntegrable.ae_hasDerivAt_integral] with t ht htI
    have htU : t ∈ Set.uIcc (0 : ℝ) T := by
      simpa only [Set.uIcc_of_le hT.le] using htI
    have hd := (ht htU 0 (by simp [hT.le])).sub_const (P t₀) |>.const_add (v t₀)
    simpa [V, P, a, htI] using hd

#print axioms edp079_gradientForce_continuous_dual_trace

/-- A continuous dual trajectory which is almost everywhere represented by
a uniformly bounded pivot vector has a bounded pivot representative at
every time, including the endpoints. -/
theorem edp079_gradientForce_bounded_pivot_trace {L T : ℝ}
    (hL : 0 < L) (hT : 0 < T) (R : ℝ)
    (V : ℝ → edp079H1GradientCompletion hL) (hV : Continuous V)
    (hae : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ u : Lp ℝ 2 (edp079P4SpaceMeasure L),
        ‖u‖ ≤ R ∧ edp079H1GradientForce hL u = V t) :
    ∃ U : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L),
      (∀ t ∈ Set.Icc (0 : ℝ) T, ‖U t‖ ≤ R ∧ edp079H1GradientForce hL (U t) = V t) ∧
      ∀ z : edp079H1GradientCompletion hL,
        ContinuousOn (fun t => ⟪U t, edp079H1GradientToValue hL z⟫_ℝ) (Set.Icc 0 T) := by
  classical
  let S : Set (edp079H1GradientCompletion hL) :=
    {g | ∃ u : Lp ℝ 2 (edp079P4SpaceMeasure L),
      ‖u‖ ≤ R ∧ edp079H1GradientForce hL u = g}
  have hclosed : IsClosed (V ⁻¹' S) :=
    (edp079H1_gradientForce_image_ball_isClosed hL R).preimage hV
  have hsupp : (edp079P4SpaceMeasure T).support ⊆ V ⁻¹' S :=
    Measure.support_subset_of_isClosed hclosed hae
  have hinterior : Set.Ioo (0 : ℝ) T ⊆ V ⁻¹' S := by
    intro t ht
    apply hsupp
    apply (Measure.interior_inter_support (μ := (volume : Measure ℝ))
      (s := Set.Icc (0 : ℝ) T))
    constructor
    · simpa only [interior_Icc] using ht
    · rw [Measure.support_eq_univ]
      exact Set.mem_univ _
  have hall : ∀ t ∈ Set.Icc (0 : ℝ) T, ∃ u : Lp ℝ 2 (edp079P4SpaceMeasure L),
      ‖u‖ ≤ R ∧ edp079H1GradientForce hL u = V t := by
    have hsub : Set.Icc (0 : ℝ) T ⊆ V ⁻¹' S := by
      rw [← closure_Ioo (ne_of_lt hT)]
      exact closure_minimal hinterior hclosed
    exact fun t ht => hsub ht
  let U : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L) := fun t =>
    if ht : t ∈ Set.Icc (0 : ℝ) T then Classical.choose (hall t ht) else 0
  have hU (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
      ‖U t‖ ≤ R ∧ edp079H1GradientForce hL (U t) = V t := by
    dsimp only [U]
    rw [dite_eq_left ht]
    exact Classical.choose_spec (hall t ht)
  refine ⟨U, hU, ?_⟩
  intro z
  apply (hV.inner (continuous_const : Continuous (fun _ : ℝ => z))).continuousOn.congr
  intro t ht
  change ⟪U t, edp079H1GradientToValue hL z⟫_ℝ = ⟪V t, z⟫_ℝ
  rw [← (hU t ht).2, edp079H1_gradientForce_full_pairing]

#print axioms edp079_gradientForce_bounded_pivot_trace

/-- Continuity of all dense gradient tests and a uniform pivot bound imply
continuity of every pivot moment. -/
theorem edp079_gradientForce_pivot_weak_continuity {L T : ℝ} (hL : 0 < L)
    (hT : 0 ≤ T) (R : ℝ) (U : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hU : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖U t‖ ≤ R)
    (hcont : ∀ z : edp079H1GradientCompletion hL,
      ContinuousOn (fun t => ⟪U t, edp079H1GradientToValue hL z⟫_ℝ) (Set.Icc 0 T)) :
    ∀ y : Lp ℝ 2 (edp079P4SpaceMeasure L),
      ContinuousOn (fun t => ⟪U t, y⟫_ℝ) (Set.Icc 0 T) := by
  intro y
  have hR : 0 ≤ R := (norm_nonneg (U 0)).trans (hU 0 ⟨le_rfl, hT⟩)
  apply continuousOn_of_uniform_approx_of_continuousOn
  intro W hW
  obtain ⟨ε, hε, hWε⟩ := Metric.uniformity_basis_dist.mem_iff.mp hW
  have hpos : 0 < R + 1 := by linarith
  have hδ : 0 < ε / (R + 1) := div_pos hε hpos
  obtain ⟨y', ⟨z, rfl⟩, hz⟩ :=
    Metric.mem_closure_iff.mp (edp079H1_gradientToValue_denseRange hL y) _ hδ
  refine ⟨fun t => ⟪U t, edp079H1GradientToValue hL z⟫_ℝ, hcont z, ?_⟩
  intro t ht
  apply hWε
  change dist ⟪U t, y⟫_ℝ ⟪U t, edp079H1GradientToValue hL z⟫_ℝ < ε
  have hdist : ‖y - edp079H1GradientToValue hL z‖ < ε / (R + 1) := by
    simpa only [dist_eq_norm, norm_sub_rev] using hz
  have hnorm : 0 ≤ ‖y - edp079H1GradientToValue hL z‖ := norm_nonneg _
  rw [Real.dist_eq, ← inner_sub_right]
  calc
    _ ≤ ‖U t‖ * ‖y - edp079H1GradientToValue hL z‖ := abs_real_inner_le_norm _ _
    _ ≤ R * ‖y - edp079H1GradientToValue hL z‖ :=
      mul_le_mul_of_nonneg_right (hU t ht) hnorm
    _ ≤ (R + 1) * ‖y - edp079H1GradientToValue hL z‖ := by nlinarith
    _ < (R + 1) * (ε / (R + 1)) := mul_lt_mul_of_pos_left hdist hpos
    _ = ε := by field_simp

#print axioms edp079_gradientForce_pivot_weak_continuity

/-- A weak Bochner limit retains a pointwise bound in the pivot, even
though the pivot image in the dual is not closed without that bound. -/
theorem edp079_gradientForce_weak_limit_bounded_pivot_ae {L T : ℝ}
    (hL : 0 < L) (R : ℝ)
    (u : ℕ → Lp (edp079H1GradientCompletion hL) 2 (edp079P4SpaceMeasure T))
    (v : Lp (edp079H1GradientCompletion hL) 2 (edp079P4SpaceMeasure T))
    (hu : ∀ n, ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ w : Lp ℝ 2 (edp079P4SpaceMeasure L),
        ‖w‖ ≤ R ∧ edp079H1GradientForce hL w = u n t)
    (hw : ∀ z, Tendsto (fun n => ⟪u n, z⟫_ℝ) atTop (𝓝 ⟪v, z⟫_ℝ)) :
    ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ w : Lp ℝ 2 (edp079P4SpaceMeasure L),
        ‖w‖ ≤ R ∧ edp079H1GradientForce hL w = v t := by
  let S : Set (edp079H1GradientCompletion hL) :=
    {g | ∃ w : Lp ℝ 2 (edp079P4SpaceMeasure L),
      ‖w‖ ≤ R ∧ edp079H1GradientForce hL w = g}
  have hS : S = (edp079H1GradientForce hL).toLinearMap ''
      Metric.closedBall (0 : Lp ℝ 2 (edp079P4SpaceMeasure L)) R := by
    ext g
    simp only [S, Set.mem_ofPred_eq, Set.mem_image, Metric.mem_closedBall,
      dist_zero_right]
    constructor <;> rintro ⟨w, hw, he⟩ <;> exact ⟨w, hw, he⟩
  have hconv : Convex ℝ S := by
    rw [hS]
    exact (convex_closedBall _ _).linear_image (edp079H1GradientForce hL).toLinearMap
  exact edp079_weak_L2_limit_mem_closed_convex_ae _ S
    (edp079H1_gradientForce_image_ball_isClosed hL R) hconv u v hu hw

#print axioms edp079_gradientForce_weak_limit_bounded_pivot_ae

/-- Kinetic bounds on the Galerkin fields give the pivot bound needed by
the weak-limit and trace results. -/
theorem edp079Galerkin_velocityGradientForce_bounded_pivot_ae {L T : ℝ}
    (hL : 0 < L) (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (ρ B : ℝ)
    (hB : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (family.finite j).toGalerkinFamily (a j) t x) ^ 2) ≤ B)
    (hv : ∀ j, MemLp (edp079GalerkinVelocityGradientForce hL
      (family.finite j).toGalerkinFamily (a j) ρ) 2 (edp079P4SpaceMeasure T)) :
    ∀ j, ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ w : Lp ℝ 2 (edp079P4SpaceMeasure L),
        ‖w‖ ≤ |ρ| * √B ∧
          edp079H1GradientForce hL w = (hv j).toLp _ t := by
  intro j
  filter_upwards [ae_restrict_mem measurableSet_Icc, (hv j).coeFn_toLp] with t ht heq
  let w := edp079GalerkinVelocityLp hL (family.finite j).toGalerkinFamily (a j) t
  have hnorm : ‖w‖ ^ 2 = ∫ x in (0 : ℝ)..L,
      (edp079GalerkinFieldT (family.finite j).toGalerkinFamily (a j) t x) ^ 2 := by
    have he := edp079_memLp_norm_sq_integral (Lp.memLp w)
    rw [Lp.toLp_coeFn] at he
    rw [he, intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    filter_upwards [edp079Galerkin_velocityLp_ae hL
      (family.finite j).toGalerkinFamily (a j) t] with x hx
    rw [hx]
  have hw : ‖w‖ ≤ √B := by
    have hs := Real.sqrt_le_sqrt (hnorm ▸ hB j t ht)
    simpa only [Real.sqrt_sq (norm_nonneg _)] using hs
  refine ⟨ρ • w, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hw (abs_nonneg ρ)
  · rw [map_smul]
    change edp079GalerkinVelocityGradientForce hL
      (family.finite j).toGalerkinFamily (a j) ρ t = (hv j).toLp _ t
    exact heq.symm

#print axioms edp079Galerkin_velocityGradientForce_bounded_pivot_ae

/-- The Galerkin kinetic bound propagates to a weakly continuous pivot
trace of the same dual limit, including both endpoints. -/
theorem edp079Galerkin_gradientForce_kinetic_pivot_trace {L T : ℝ}
    (hL : 0 < L) (hT : 0 < T)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (ρ B : ℝ)
    (hB : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (family.finite j).toGalerkinFamily (a j) t x) ^ 2) ≤ B)
    (hv : ∀ j, MemLp (edp079GalerkinVelocityGradientForce hL
      (family.finite j).toGalerkinFamily (a j) ρ) 2 (edp079P4SpaceMeasure T))
    (s : ℕ → ℕ)
    (f v : Lp (edp079H1GradientCompletion hL) 2 (edp079P4SpaceMeasure T))
    (hvlim : ∀ z, Tendsto (fun j => ⟪(hv (s j)).toLp _, z⟫_ℝ) atTop (𝓝 ⟪v, z⟫_ℝ))
    (hweak : ∀ (η : EDP079P4TimeTest T), η.eta 0 = 0 →
      ∀ z : edp079H1GradientCompletion hL,
        ⟪f, (edp079_gradient_time_test_memLp hL η.eta η.hc z).toLp _⟫_ℝ =
          -⟪v, (edp079_gradient_time_test_memLp hL η.eta' η.hdc z).toLp _⟫_ℝ) :
    ∃ (V : ℝ → edp079H1GradientCompletion hL)
      (U : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L)),
      Continuous V ∧ V =ᵐ[edp079P4SpaceMeasure T] v ∧
      (∀ s t, V t - V s = ∫ r in s..t, (Set.Icc (0 : ℝ) T).indicator f r) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        ‖U t‖ ≤ |ρ| * √B ∧ edp079H1GradientForce hL (U t) = V t) ∧
      ∀ y, ContinuousOn (fun t => ⟪U t, y⟫_ℝ) (Set.Icc 0 T) := by
  obtain ⟨V, hVc, hVv, hbalance, _⟩ :=
    edp079_gradientForce_continuous_dual_trace hL hT f v hweak
  have hvbound := edp079_gradientForce_weak_limit_bounded_pivot_ae hL (|ρ| * √B)
    (fun j => (hv (s j)).toLp _) v
    (fun j => edp079Galerkin_velocityGradientForce_bounded_pivot_ae hL family a ρ B hB hv
      (s j)) hvlim
  have hVbound : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ w : Lp ℝ 2 (edp079P4SpaceMeasure L),
        ‖w‖ ≤ |ρ| * √B ∧ edp079H1GradientForce hL w = V t := by
    filter_upwards [hvbound, hVv] with t ht he
    simpa only [he] using ht
  obtain ⟨U, hU, hcont⟩ :=
    edp079_gradientForce_bounded_pivot_trace hL hT (|ρ| * √B) V hVc hVbound
  exact ⟨V, U, hVc, hVv, hbalance, hU,
    edp079_gradientForce_pivot_weak_continuity hL hT.le (|ρ| * √B) U
      (fun t ht => (hU t ht).1) hcont⟩

#print axioms edp079Galerkin_gradientForce_kinetic_pivot_trace

/-- A countable family of physical moments shares one full-measure set,
and those moments agree with the weak pivot trace. -/
theorem edp079Galerkin_pivot_trace_physical_moments_ae {L T : ℝ}
    (hL : 0 < L) (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (ρ : ℝ) (s : ℕ → ℕ)
    (hv : ∀ j, MemLp (edp079GalerkinVelocityGradientForce hL
      (family.finite (s j)).toGalerkinFamily (a (s j)) ρ) 2 (edp079P4SpaceMeasure T))
    (v : Lp (edp079H1GradientCompletion hL) 2 (edp079P4SpaceMeasure T))
    (w : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hdual : ∀ z, Tendsto (fun j => ⟪(hv j).toLp _, z⟫_ℝ) atTop (𝓝 ⟪v, z⟫_ℝ))
    (hphysical : EDP079P4WeakLimit (edp079P3SpacetimeMeasure T L)
      (fun j => edp079P4VelocityField family a (s j)) w)
    (V : ℝ → edp079H1GradientCompletion hL)
    (U : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hV : V =ᵐ[edp079P4SpaceMeasure T] v)
    (hU : ∀ t ∈ Set.Icc (0 : ℝ) T, edp079H1GradientForce hL (U t) = V t)
    (φ : ℕ → EDP079RegularClampedTest L) :
    ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ n,
      ⟪U t, edp079H1GradientToValue hL (edp079H1GradientOfRegular hL (φ n))⟫_ℝ =
        ρ * ∫ x, w (t, x) * (φ n).phi x ∂edp079P4SpaceMeasure L := by
  have hm := ae_all_iff.2 fun n =>
    edp079Galerkin_velocityGradientForce_physical_slice_ae hL family a ρ s hv v w
      hdual hphysical (φ n)
  filter_upwards [ae_restrict_mem measurableSet_Icc, hV, hm] with t ht htV htest
  intro n
  calc
    _ = ⟪edp079H1GradientForce hL (U t), edp079H1GradientOfRegular hL (φ n)⟫_ℝ :=
      (edp079H1_gradientForce_full_pairing hL (U t) _).symm
    _ = ⟪v t, edp079H1GradientOfRegular hL (φ n)⟫_ℝ := by rw [hU t ht, htV]
    _ = _ := htest n

#print axioms edp079Galerkin_pivot_trace_physical_moments_ae

/-- The pivot trace agrees with the physical velocity slice almost
everywhere. -/
theorem edp079Galerkin_pivot_trace_eq_physical_slice_ae {L T : ℝ}
    (hL : 0 < L) (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (ρ : ℝ) (s : ℕ → ℕ)
    (hv : ∀ j, MemLp (edp079GalerkinVelocityGradientForce hL
      (family.finite (s j)).toGalerkinFamily (a (s j)) ρ) 2 (edp079P4SpaceMeasure T))
    (v : Lp (edp079H1GradientCompletion hL) 2 (edp079P4SpaceMeasure T))
    (w : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hdual : ∀ z, Tendsto (fun j => ⟪(hv j).toLp _, z⟫_ℝ) atTop (𝓝 ⟪v, z⟫_ℝ))
    (hphysical : EDP079P4WeakLimit (edp079P3SpacetimeMeasure T L)
      (fun j => edp079P4VelocityField family a (s j)) w)
    (V : ℝ → edp079H1GradientCompletion hL)
    (U : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hV : V =ᵐ[edp079P4SpaceMeasure T] v)
    (hU : ∀ t ∈ Set.Icc (0 : ℝ) T, edp079H1GradientForce hL (U t) = V t) :
    ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => w (t, x)) 2 (edp079P4SpaceMeasure L),
        U t = ρ • ht.toLp (fun x => w (t, x)) := by
  obtain ⟨φ, hdense⟩ := edp079H1_countable_regular_values_dense hL
  have hm := edp079Galerkin_pivot_trace_physical_moments_ae hL family a ρ s hv v w
    hdual hphysical V U hV hU φ
  filter_upwards [hm, edp079P4_memLp_slices (Lp.memLp w)] with t ht hs
  refine ⟨hs, ?_⟩
  apply ext_inner_right ℝ
  intro y
  have hclosed : IsClosed {y : Lp ℝ 2 (edp079P4SpaceMeasure L) |
      ⟪U t, y⟫_ℝ = ⟪ρ • hs.toLp (fun x => w (t, x)), y⟫_ℝ} :=
    isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
  apply hdense.induction_on
    (p := fun y => ⟪U t, y⟫_ℝ = ⟪ρ • hs.toLp (fun x => w (t, x)), y⟫_ℝ)
    y hclosed
  intro n
  have hvalue : edp079H1GradientToValue hL (edp079H1GradientOfRegular hL (φ n)) =
      edp079H02ValueLp hL (φ n) := edp079H1_gradientToValue_regular hL (φ n)
  have hpair : ⟪ρ • hs.toLp (fun x => w (t, x)),
      edp079H1GradientToValue hL (edp079H1GradientOfRegular hL (φ n))⟫_ℝ =
      ρ * ∫ x, w (t, x) * (φ n).phi x ∂edp079P4SpaceMeasure L := by
    rw [real_inner_smul_left, hvalue, L2.inner_def]
    apply congrArg (fun r : ℝ => ρ * r)
    apply integral_congr_ae
    filter_upwards [hs.coeFn_toLp, (edp079H02ValueMemLp hL (φ n)).coeFn_toLp] with x hx hy
    change edp079H02ValueLp hL (φ n) x = (φ n).phi x at hy
    simp only [hx, hy, Real.inner_apply]
  exact (ht n).trans hpair.symm

#print axioms edp079Galerkin_pivot_trace_eq_physical_slice_ae

/-- One common full-measure set suffices for all regular spatial tests in
the weak velocity-gradient identity. -/
theorem edp079P4_weak_spatial_regular_slices_ae {L T : ℝ} (hL : 0 < L)
    (w q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hspace : EDP079P3WeakSpatialDerivative T L w q) :
    ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ (hw : MemLp (fun x => w (t, x)) 2 (edp079P4SpaceMeasure L))
        (hq : MemLp (fun x => q (t, x)) 2 (edp079P4SpaceMeasure L)),
        ∀ φ : EDP079RegularClampedTest L,
          ⟪hq.toLp (fun x => q (t, x)), edp079H02ValueLp hL φ⟫_ℝ =
            -⟪hw.toLp (fun x => w (t, x)), edp079H02SlopeLp hL φ⟫_ℝ := by
  classical
  let H := Lp ℝ 2 (edp079P4SpaceMeasure L)
  let R : EDP079RegularClampedTest L → H × H :=
    fun φ => (edp079H02ValueLp hL φ, edp079H02SlopeLp hL φ)
  obtain ⟨D, hcount, hsub, hclosure⟩ :=
    TopologicalSpace.exists_countable_dense_subset (Set.range R)
  let D' := D ∪ {R (clampedTestMode hL 0)}
  have hcount' : D'.Countable := hcount.union (Set.countable_singleton _)
  have hne : D'.Nonempty := ⟨R (clampedTestMode hL 0), Or.inr rfl⟩
  have hsub' : D' ⊆ Set.range R := by
    intro p hp
    rcases hp with hp | hp
    · exact hsub hp
    · simp only [Set.mem_singleton_iff] at hp
      exact ⟨clampedTestMode hL 0, hp.symm⟩
  obtain ⟨f, hf⟩ := hcount'.exists_eq_range hne
  have hmem (n : ℕ) : f n ∈ Set.range R := hsub' (hf ▸ Set.mem_range_self n)
  choose φ hφ using hmem
  have hpairs : ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ n,
      (∫ x, q (t, x) * (φ n).phi x ∂edp079P4SpaceMeasure L) =
        -(∫ x, w (t, x) * (φ n).phix x ∂edp079P4SpaceMeasure L) :=
    ae_all_iff.2 fun n =>
      edp079P4_weak_spatial_pair_ae hL hspace (φ n).phi (φ n).phix
        (φ n).phi_continuousOn (φ n).phix_continuousOn
        (fun x _ => (φ n).hasDerivAt_phi x)
  filter_upwards [hpairs, edp079P4_memLp_slices (Lp.memLp w),
    edp079P4_memLp_slices (Lp.memLp q)] with t ht hw hq
  refine ⟨hw, hq, ?_⟩
  let W := hw.toLp (fun x => w (t, x))
  let Q := hq.toLp (fun x => q (t, x))
  have hQ (ψ : EDP079RegularClampedTest L) :
      ⟪Q, edp079H02ValueLp hL ψ⟫_ℝ =
        ∫ x, q (t, x) * ψ.phi x ∂edp079P4SpaceMeasure L := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hq.coeFn_toLp, (edp079H02ValueMemLp hL ψ).coeFn_toLp] with x hx hy
    change Q x = q (t, x) at hx
    change edp079H02ValueLp hL ψ x = ψ.phi x at hy
    simp only [hx, hy, Real.inner_apply]
  have hW (ψ : EDP079RegularClampedTest L) :
      ⟪W, edp079H02SlopeLp hL ψ⟫_ℝ =
        ∫ x, w (t, x) * ψ.phix x ∂edp079P4SpaceMeasure L := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hw.coeFn_toLp, (edp079H02SlopeMemLp hL ψ).coeFn_toLp] with x hx hy
    change W x = w (t, x) at hx
    change edp079H02SlopeLp hL ψ x = ψ.phix x at hy
    simp only [hx, hy, Real.inner_apply]
  have hc : IsClosed {p : H × H | ⟪Q, p.1⟫_ℝ = -⟪W, p.2⟫_ℝ} :=
    isClosed_eq (continuous_const.inner continuous_fst)
      ((continuous_const.inner continuous_snd).neg)
  have hD : D' ⊆ {p : H × H | ⟪Q, p.1⟫_ℝ = -⟪W, p.2⟫_ℝ} := by
    intro p hp
    rw [hf] at hp
    obtain ⟨n, rfl⟩ := hp
    rw [← hφ n]
    change ⟪Q, edp079H02ValueLp hL (φ n)⟫_ℝ =
      -⟪W, edp079H02SlopeLp hL (φ n)⟫_ℝ
    rw [hQ, hW]
    exact ht n
  intro ψ
  have hψ : R ψ ∈ closure D' :=
    (closure_mono (Set.subset_union_left : D ⊆ D')) (hclosure ⟨ψ, rfl⟩)
  exact closure_minimal hD hc hψ

#print axioms edp079P4_weak_spatial_regular_slices_ae

/-- The weak spatial velocity-gradient pair has a canonical `H¹₀` slice
almost everywhere, without assuming strong convergence of Galerkin slices. -/
theorem edp079P4_weak_spatial_gradient_slices_ae {L T : ℝ} (hL : 0 < L)
    (w q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hspace : EDP079P3WeakSpatialDerivative T L w q) :
    ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ (hw : MemLp (fun x => w (t, x)) 2 (edp079P4SpaceMeasure L))
        (hq : MemLp (fun x => q (t, x)) 2 (edp079P4SpaceMeasure L))
        (g : edp079H1GradientCompletion hL),
        (g : Lp ℝ 2 (edp079P4SpaceMeasure L)) = hq.toLp (fun x => q (t, x)) ∧
        edp079H1GradientToValue hL g = hw.toLp (fun x => w (t, x)) := by
  have hmean := edp079P4_weak_spatial_pair_ae hL hspace
    (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ)) continuousOn_const continuousOn_const
    (fun x _ => hasDerivAt_const x 1)
  have hmoment := edp079P4_weak_spatial_pair_ae hL hspace
    id (fun _ => (1 : ℝ)) continuous_id.continuousOn continuousOn_const
    (fun x _ => hasDerivAt_id x)
  filter_upwards [edp079P4_weak_spatial_regular_slices_ae hL w q hspace,
    hmean, hmoment] with t hs hm hcoord
  obtain ⟨hw, hq, hregular⟩ := hs
  let W := hw.toLp (fun x => w (t, x))
  let Q := hq.toLp (fun x => q (t, x))
  have hQ0 : ⟪Q, edp079H1ConstantLp L⟫_ℝ = 0 := by
    rw [L2.inner_def]
    have he : (∫ x, ⟪Q x, edp079H1ConstantLp L x⟫_ℝ
        ∂edp079P4SpaceMeasure L) =
        ∫ x, q (t, x) * 1 ∂edp079P4SpaceMeasure L := by
      apply integral_congr_ae
      filter_upwards [hq.coeFn_toLp,
        (edp079P4_interval_memLp (L := L) (b := fun _ => (1 : ℝ))
          continuousOn_const 2).coeFn_toLp] with x hx hy
      change Q x = q (t, x) at hx
      change edp079H1ConstantLp L x = 1 at hy
      simp only [hx, hy, Real.inner_apply]
    rw [he]
    simpa only [mul_zero, integral_zero, neg_zero] using hm
  let g : edp079H1GradientCompletion hL :=
    ⟨Q, (edp079H1_gradientCompletion_iff_mean_zero hL Q).2 hQ0⟩
  have hQx : ⟪Q, edp079H1CoordinateLp L⟫_ℝ = -⟪W, edp079H1ConstantLp L⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def]
    have heq : (∫ x, ⟪Q x, edp079H1CoordinateLp L x⟫_ℝ
        ∂edp079P4SpaceMeasure L) =
        ∫ x, q (t, x) * id x ∂edp079P4SpaceMeasure L := by
      apply integral_congr_ae
      filter_upwards [hq.coeFn_toLp,
        (edp079P4_interval_memLp (L := L) continuous_id.continuousOn 2).coeFn_toLp]
        with x hx hy
      change Q x = q (t, x) at hx
      change edp079H1CoordinateLp L x = id x at hy
      simp only [hx, hy, Real.inner_apply]
    have hW0 : (∫ x, ⟪W x, edp079H1ConstantLp L x⟫_ℝ
        ∂edp079P4SpaceMeasure L) =
        ∫ x, w (t, x) * 1 ∂edp079P4SpaceMeasure L := by
      apply integral_congr_ae
      filter_upwards [hw.coeFn_toLp,
        (edp079P4_interval_memLp (L := L) (b := fun _ => (1 : ℝ))
          continuousOn_const 2).coeFn_toLp] with x hx hy
      change W x = w (t, x) at hx
      change edp079H1ConstantLp L x = 1 at hy
      simp only [hx, hy, Real.inner_apply]
    rw [heq, hW0]
    exact hcoord
  have hortho (φ : EDP079RegularClampedTest L) :
      ⟪W - edp079H1GradientToValue hL g, edp079H02SlopeLp hL φ⟫_ℝ = 0 := by
    rw [inner_sub_left]
    have h₁ := hregular φ
    have h₂ := edp079H1_gradientToValue_weak_derivative hL g φ
    change ⟪Q, edp079H02ValueLp hL φ⟫_ℝ =
      -⟪W, edp079H02SlopeLp hL φ⟫_ℝ at h₁
    change ⟪Q, edp079H02ValueLp hL φ⟫_ℝ =
      -⟪edp079H1GradientToValue hL g, edp079H02SlopeLp hL φ⟫_ℝ at h₂
    linarith
  obtain ⟨c, hc⟩ :=
    edp079H1_regular_slope_orthogonal_is_constant hL (W - edp079H1GradientToValue hL g) hortho
  have hzero : ⟪W - edp079H1GradientToValue hL g, edp079H1ConstantLp L⟫_ℝ = 0 := by
    rw [inner_sub_left]
    have hh := edp079H1_gradient_first_moment hL g
    change ⟪Q, edp079H1CoordinateLp L⟫_ℝ =
      -⟪edp079H1GradientToValue hL g, edp079H1ConstantLp L⟫_ℝ at hh
    linarith
  have heq : W - edp079H1GradientToValue hL g = 0 := by
    have hself : ⟪W - edp079H1GradientToValue hL g,
        W - edp079H1GradientToValue hL g⟫_ℝ = 0 := by
      calc
        _ = ⟪W - edp079H1GradientToValue hL g, c • edp079H1ConstantLp L⟫_ℝ :=
          congrArg (fun y => ⟪W - edp079H1GradientToValue hL g, y⟫_ℝ) hc
        _ = c * ⟪W - edp079H1GradientToValue hL g, edp079H1ConstantLp L⟫_ℝ :=
          real_inner_smul_right _ _ _
        _ = 0 := by rw [hzero, mul_zero]
    exact inner_self_eq_zero.mp hself
  exact ⟨hw, hq, g, rfl, (sub_eq_zero.mp heq).symm⟩

#print axioms edp079P4_weak_spatial_gradient_slices_ae

/-- The spatial gradient norm of the weak velocity slices is square
integrable in time, expressed without choosing a measurable slice map. -/
theorem edp079P4_weak_spatial_gradient_slice_energy {L T : ℝ} (hL : 0 < L)
    (w q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hspace : EDP079P3WeakSpatialDerivative T L w q) :
    Integrable (fun t => ∫ x, (q (t, x)) ^ 2 ∂edp079P4SpaceMeasure L)
      (edp079P4SpaceMeasure T) ∧
    ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ (hw : MemLp (fun x => w (t, x)) 2 (edp079P4SpaceMeasure L))
        (g : edp079H1GradientCompletion hL),
        edp079H1GradientToValue hL g = hw.toLp (fun x => w (t, x)) ∧
        ‖g‖ ^ 2 = ∫ x, (q (t, x)) ^ 2 ∂edp079P4SpaceMeasure L := by
  refine ⟨(Lp.memLp q).integrable_sq.integral_prod_left, ?_⟩
  filter_upwards [edp079P4_weak_spatial_gradient_slices_ae hL w q hspace] with t ht
  obtain ⟨hw, hq, g, hg, hvalue⟩ := ht
  refine ⟨hw, g, hvalue, ?_⟩
  have hnorm := edp079_memLp_norm_sq_integral hq
  change ‖(g : Lp ℝ 2 (edp079P4SpaceMeasure L))‖ ^ 2 = _
  rw [hg]
  exact hnorm

#print axioms edp079P4_weak_spatial_gradient_slice_energy

/-- The weak pivot trace belongs to `H¹₀` almost everywhere, with
gradient given by the same physical weak limit multiplied by the mass. -/
theorem edp079Galerkin_pivot_trace_gradient_slices_ae {L T : ℝ}
    (hL : 0 < L) (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (ρ : ℝ) (s : ℕ → ℕ)
    (hv : ∀ j, MemLp (edp079GalerkinVelocityGradientForce hL
      (family.finite (s j)).toGalerkinFamily (a (s j)) ρ) 2 (edp079P4SpaceMeasure T))
    (v : Lp (edp079H1GradientCompletion hL) 2 (edp079P4SpaceMeasure T))
    (w q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hdual : ∀ z, Tendsto (fun j => ⟪(hv j).toLp _, z⟫_ℝ) atTop (𝓝 ⟪v, z⟫_ℝ))
    (hphysical : EDP079P4WeakLimit (edp079P3SpacetimeMeasure T L)
      (fun j => edp079P4VelocityField family a (s j)) w)
    (hspace : EDP079P3WeakSpatialDerivative T L w q)
    (V : ℝ → edp079H1GradientCompletion hL)
    (U : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hV : V =ᵐ[edp079P4SpaceMeasure T] v)
    (hU : ∀ t ∈ Set.Icc (0 : ℝ) T, edp079H1GradientForce hL (U t) = V t) :
    ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ (hq : MemLp (fun x => q (t, x)) 2 (edp079P4SpaceMeasure L))
        (g : edp079H1GradientCompletion hL),
        (g : Lp ℝ 2 (edp079P4SpaceMeasure L)) = ρ • hq.toLp (fun x => q (t, x)) ∧
        edp079H1GradientToValue hL g = U t := by
  have hp := edp079Galerkin_pivot_trace_eq_physical_slice_ae hL family a ρ s hv v w
    hdual hphysical V U hV hU
  filter_upwards [hp, edp079P4_weak_spatial_gradient_slices_ae hL w q hspace] with t ht hs
  obtain ⟨hw', htrace⟩ := ht
  obtain ⟨hw, hq, g, hg, hvalue⟩ := hs
  have hw_eq : hw'.toLp (fun x => w (t, x)) = hw.toLp (fun x => w (t, x)) := rfl
  refine ⟨hq, ρ • g, ?_, ?_⟩
  · change ρ • (g : Lp ℝ 2 (edp079P4SpaceMeasure L)) =
      ρ • hq.toLp (fun x => q (t, x))
    rw [hg]
  · rw [map_smul, hvalue, ← hw_eq, ← htrace]

#print axioms edp079Galerkin_pivot_trace_gradient_slices_ae

/-- The spatial gradient slices admit a measurable Bochner `L²` lift.
The continuous dual trace selects the lift through an injective
continuous map, so no measurable choice of slices is assumed. -/
theorem edp079Galerkin_pivot_trace_gradient_memLp {L T : ℝ}
    (hL : 0 < L) (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (ρ : ℝ) (s : ℕ → ℕ)
    (hv : ∀ j, MemLp (edp079GalerkinVelocityGradientForce hL
      (family.finite (s j)).toGalerkinFamily (a (s j)) ρ) 2 (edp079P4SpaceMeasure T))
    (v : Lp (edp079H1GradientCompletion hL) 2 (edp079P4SpaceMeasure T))
    (w q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hdual : ∀ z, Tendsto (fun j => ⟪(hv j).toLp _, z⟫_ℝ) atTop (𝓝 ⟪v, z⟫_ℝ))
    (hphysical : EDP079P4WeakLimit (edp079P3SpacetimeMeasure T L)
      (fun j => edp079P4VelocityField family a (s j)) w)
    (hspace : EDP079P3WeakSpatialDerivative T L w q)
    (V : ℝ → edp079H1GradientCompletion hL) (hVc : Continuous V)
    (U : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hV : V =ᵐ[edp079P4SpaceMeasure T] v)
    (hU : ∀ t ∈ Set.Icc (0 : ℝ) T, edp079H1GradientForce hL (U t) = V t) :
    ∃ G : ℝ → edp079H1GradientCompletion hL,
      MemLp G 2 (edp079P4SpaceMeasure T) ∧
      (∀ᵐ t ∂edp079P4SpaceMeasure T, edp079H1GradientToValue hL (G t) = U t) ∧
      ∀ᵐ t ∂edp079P4SpaceMeasure T,
        ‖G t‖ ^ 2 = ρ ^ 2 * ∫ x, (q (t, x)) ^ 2 ∂edp079P4SpaceMeasure L := by
  classical
  let : MeasurableSpace (edp079H1GradientCompletion hL) :=
    borel (edp079H1GradientCompletion hL)
  let : BorelSpace (edp079H1GradientCompletion hL) := ⟨rfl⟩
  let K := (edp079H1GradientForce hL).comp (edp079H1GradientToValue hL)
  have hKinj : Function.Injective K :=
    (edp079H1_gradientForce_injective hL).comp (edp079H1_gradientToValue_injective hL)
  have hKemb : MeasurableEmbedding K := K.continuous.measurableEmbedding hKinj
  have hex : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ g : edp079H1GradientCompletion hL,
        K g = V t ∧ ‖g‖ ^ 2 =
          ρ ^ 2 * ∫ x, (q (t, x)) ^ 2 ∂edp079P4SpaceMeasure L := by
    filter_upwards [edp079Galerkin_pivot_trace_gradient_slices_ae hL family a ρ s hv v w q
      hdual hphysical hspace V U hV hU, ae_restrict_mem measurableSet_Icc] with t ht htI
    obtain ⟨hq, g, hg, hvalue⟩ := ht
    refine ⟨g, ?_, ?_⟩
    · change edp079H1GradientForce hL (edp079H1GradientToValue hL g) = V t
      rw [hvalue, hU t htI]
    · change ‖(g : Lp ℝ 2 (edp079P4SpaceMeasure L))‖ ^ 2 = _
      rw [hg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        edp079_memLp_norm_sq_integral hq]
  let G : ℝ → edp079H1GradientCompletion hL := fun t =>
    if h : ∃ g : edp079H1GradientCompletion hL,
        K g = V t ∧ ‖g‖ ^ 2 =
          ρ ^ 2 * ∫ x, (q (t, x)) ^ 2 ∂edp079P4SpaceMeasure L
    then Classical.choose h else 0
  have hG : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      K (G t) = V t ∧ ‖G t‖ ^ 2 =
        ρ ^ 2 * ∫ x, (q (t, x)) ^ 2 ∂edp079P4SpaceMeasure L := by
    filter_upwards [hex] with t ht
    dsimp only [G]
    rw [dite_eq_left ht]
    exact Classical.choose_spec ht
  have hmeas : AEStronglyMeasurable G (edp079P4SpaceMeasure T) := by
    apply aestronglyMeasurable_iff_aemeasurable.2
    apply hKemb.aemeasurable_comp_iff.1
    have hKV : (K ∘ G) =ᵐ[edp079P4SpaceMeasure T] V := hG.mono fun _ ht => ht.1
    exact hVc.measurable.aemeasurable.congr hKV.symm
  have hint : Integrable (fun t => ‖G t‖ ^ 2) (edp079P4SpaceMeasure T) := by
    apply ((Lp.memLp q).integrable_sq.integral_prod_left.const_mul (ρ ^ 2)).congr
    exact hG.mono fun _ ht => ht.2.symm
  refine ⟨G, (memLp_two_iff_integrable_sq_norm hmeas).2 hint, ?_, hG.mono fun _ ht => ht.2⟩
  filter_upwards [hG, ae_restrict_mem measurableSet_Icc] with t ht htI
  apply edp079H1_gradientForce_injective hL
  change K (G t) = edp079H1GradientForce hL (U t)
  rw [ht.1, hU t htI]

#print axioms edp079Galerkin_pivot_trace_gradient_memLp

/-- The dual primitive and its Galerkin gradient lift yield a strongly
continuous pivot trace and the Lions–Magenes identity on every subinterval. -/
theorem edp079Galerkin_pivot_trace_strong_and_chain {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (f : Lp (edp079H1GradientCompletion hL) 2 (edp079P4SpaceMeasure T))
    (V g : ℝ → edp079H1GradientCompletion hL)
    (U : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hprim : ∀ s t, V t - V s = ∫ r in s..t, (Set.Icc (0 : ℝ) T).indicator f r)
    (hU : ∀ t ∈ Set.Icc (0 : ℝ) T, edp079H1GradientForce hL (U t) = V t)
    (hG : ∀ᵐ t ∂(edp079P4SpaceMeasure T), edp079H1GradientToValue hL (g t) = U t)
    (hg : MemLp g 2 (edp079P4SpaceMeasure T))
    (hweak : ∀ y, ContinuousOn (fun t => ⟪U t, y⟫_ℝ) (Set.Icc 0 T)) :
    ContinuousOn U (Set.Icc 0 T) ∧
      ∀ s t, s ∈ Set.Icc (0 : ℝ) T → t ∈ Set.Icc (0 : ℝ) T → s ≤ t →
        ‖U t‖ ^ 2 - ‖U s‖ ^ 2 = 2 * ∫ r in s..t, ⟪f r, g r⟫_ℝ := by
  let A : ℝ → edp079H1GradientCompletion hL := (Set.Icc (0 : ℝ) T).indicator f
  have ha : Integrable A volume := by
    have hf : Integrable (fun t => f t) (edp079P4SpaceMeasure T) :=
      memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent (by norm_num))
    change IntegrableOn (fun t => f t) (Set.Icc (0 : ℝ) T) volume at hf
    exact hf.integrable_indicator measurableSet_Icc
  have hAC := edp079_vector_primitive_absolutelyContinuous A V ha hprim 0 T
  have hrep : V = fun t => V 0 + ∫ r in (0 : ℝ)..t, A r := by
    funext t
    have h := (sub_eq_iff_eq_add).mp (hprim 0 t)
    rw [h]
    abel
  have hder : ∀ᵐ t, t ∈ Set.Icc (0 : ℝ) T → HasDerivAt V (f t) t := by
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral ha.locallyIntegrable] with t ht htI
    rw [hrep]
    simpa only [A, Set.indicator_of_mem htI] using (ht 0).const_add (V 0)
  exact ⟨edp079H1_pivot_trace_strong_continuity hL hT.le V f g U hAC hder hU hG
    (Lp.memLp f) hg hweak, fun s t hs ht hst =>
      edp079H1_pivot_chain_rule_subinterval hL hT.le V f g U hAC hder hU hG
        (Lp.memLp f) hg s t hs ht hst⟩

#print axioms edp079Galerkin_pivot_trace_strong_and_chain

/-- The Galerkin weak limits carry one strongly continuous pivot trace,
its physical gradient lift, and the kinetic chain rule. -/
theorem edp079Galerkin_strong_pivot_trace_and_chain {L T : ℝ}
    (hL : 0 < L) (hT : 0 < T)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (ρ B : ℝ)
    (hB : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (family.finite j).toGalerkinFamily (a j) t x) ^ 2) ≤ B)
    (hv : ∀ j, MemLp (edp079GalerkinVelocityGradientForce hL
      (family.finite j).toGalerkinFamily (a j) ρ) 2 (edp079P4SpaceMeasure T))
    (s : ℕ → ℕ)
    (f v : Lp (edp079H1GradientCompletion hL) 2 (edp079P4SpaceMeasure T))
    (w q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hvlim : ∀ z, Tendsto (fun j => ⟪(hv (s j)).toLp _, z⟫_ℝ) atTop (𝓝 ⟪v, z⟫_ℝ))
    (hweak : ∀ (η : EDP079P4TimeTest T), η.eta 0 = 0 →
      ∀ z : edp079H1GradientCompletion hL,
        ⟪f, (edp079_gradient_time_test_memLp hL η.eta η.hc z).toLp _⟫_ℝ =
          -⟪v, (edp079_gradient_time_test_memLp hL η.eta' η.hdc z).toLp _⟫_ℝ)
    (hphysical : EDP079P4WeakLimit (edp079P3SpacetimeMeasure T L)
      (fun j => edp079P4VelocityField family a (s j)) w)
    (hspace : EDP079P3WeakSpatialDerivative T L w q) :
    ∃ (V g : ℝ → edp079H1GradientCompletion hL)
      (U : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L)),
      Continuous V ∧ V =ᵐ[edp079P4SpaceMeasure T] v ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        ‖U t‖ ≤ |ρ| * √B ∧ edp079H1GradientForce hL (U t) = V t) ∧
      MemLp g 2 (edp079P4SpaceMeasure T) ∧
      (∀ᵐ t ∂(edp079P4SpaceMeasure T), edp079H1GradientToValue hL (g t) = U t) ∧
      (∀ᵐ t ∂(edp079P4SpaceMeasure T),
        ‖g t‖ ^ 2 = ρ ^ 2 * ∫ x, (q (t, x)) ^ 2 ∂edp079P4SpaceMeasure L) ∧
      (∀ᵐ t ∂edp079P4SpaceMeasure T,
        ∃ ht : MemLp (fun x => w (t, x)) 2 (edp079P4SpaceMeasure L),
          U t = ρ • ht.toLp (fun x => w (t, x))) ∧
      ContinuousOn U (Set.Icc 0 T) ∧
      ∀ s t, s ∈ Set.Icc (0 : ℝ) T → t ∈ Set.Icc (0 : ℝ) T → s ≤ t →
        ‖U t‖ ^ 2 - ‖U s‖ ^ 2 = 2 * ∫ r in s..t, ⟪f r, g r⟫_ℝ := by
  obtain ⟨V, U, hVc, hVv, hprim, hU, hweakU⟩ :=
    edp079Galerkin_gradientForce_kinetic_pivot_trace hL hT family a ρ B hB hv s f v hvlim hweak
  have hU' : ∀ t ∈ Set.Icc (0 : ℝ) T, edp079H1GradientForce hL (U t) = V t :=
    fun t ht => (hU t ht).2
  obtain ⟨g, hg, hgU, hgq⟩ :=
    edp079Galerkin_pivot_trace_gradient_memLp hL family a ρ s (fun j => hv (s j))
      v w q hvlim hphysical hspace V hVc U hVv hU'
  have hphysicalU := edp079Galerkin_pivot_trace_eq_physical_slice_ae hL family a ρ s
    (fun j => hv (s j)) v w hvlim hphysical V U hVv hU'
  obtain ⟨hstrong, hchain⟩ :=
    edp079Galerkin_pivot_trace_strong_and_chain hL hT f V g U hprim hU' hgU hg hweakU
  exact ⟨V, g, U, hVc, hVv, hU, hg, hgU, hgq, hphysicalU, hstrong, hchain⟩

#print axioms edp079Galerkin_strong_pivot_trace_and_chain

/-- The pivot trace satisfies the weak modal balance at every time,
including the terminal time. -/
theorem edp079Galerkin_strong_pivot_trace_modal_balance {L T ρ ν γ ε κ c : ℝ}
    (hL : 0 < L) (hT : 0 < T) (hρ : 0 < ρ)
    {Vprime : ℝ → ℝ} {u₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (H : EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime u₀ u₁ u p w v q)
    (U : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hU : ContinuousOn U (Set.Icc 0 T))
    (hphysical : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => v (t, x)) 2 (edp079P4SpaceMeasure L),
        U t = ρ • ht.toLp (fun x => v (t, x)))
    (φ : EDP079RegularClampedTest L) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ⟪U t, edp079H02ValueLp hL φ⟫_ℝ =
      ρ * (∫ x, u₁ x * φ.phi x ∂edp079P4SpaceMeasure L) -
        ∫ r in (0 : ℝ)..t, edp079P4ModalForce ν γ ε κ c Vprime u p w v q φ r := by
  obtain ⟨_, m, hm, hmrepr, hmbal⟩ := H.velocityTrace_balance hT.le hL.le hρ φ
  have hpair : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ⟪U t, edp079H02ValueLp hL φ⟫_ℝ =
        ρ * ∫ x, v (t, x) * φ.phi x ∂edp079P4SpaceMeasure L := by
    filter_upwards [hphysical] with t ht
    obtain ⟨ht, htU⟩ := ht
    rw [htU, real_inner_smul_left, L2.inner_def]
    apply congrArg (fun r : ℝ => ρ * r)
    apply integral_congr_ae
    filter_upwards [ht.coeFn_toLp, (edp079H02ValueMemLp hL φ).coeFn_toLp] with x hx hy
    change edp079H02ValueLp hL φ x = φ.phi x at hy
    simp only [hx, hy, Real.inner_apply]
  have hae : (fun t => ⟪U t, edp079H02ValueLp hL φ⟫_ℝ) =ᵐ[edp079P4SpaceMeasure T]
      (fun t => ρ * m t) := by
    filter_upwards [hpair, hmrepr] with t hp hm'
    rw [hp, hm']
  have hmcont : ContinuousOn m (Set.Icc 0 T) := by
    simpa only [Set.uIcc_of_le hT.le] using hm.continuousOn
  have ht' := Measure.eqOn_Icc_of_ae_eq volume (ne_of_lt hT) hae
    (hU.inner continuousOn_const) (continuousOn_const.mul hmcont) ht
  dsimp only at ht'
  rw [hmbal t ht] at ht'
  calc
    _ = ρ * ((∫ x, u₁ x * φ.phi x ∂edp079P4SpaceMeasure L) -
      ρ⁻¹ * ∫ r in (0 : ℝ)..t, edp079P4ModalForce ν γ ε κ c Vprime u p w v q φ r) := ht'
    _ = _ := by field_simp

#print axioms edp079Galerkin_strong_pivot_trace_modal_balance

/-- The strongly continuous momentum trace starts at the prescribed
mass-weighted initial velocity of the physical weak solution. -/
theorem edp079Galerkin_strong_pivot_trace_initial {L T ρ ν γ ε κ c : ℝ}
    (hL : 0 < L) (hT : 0 < T) (hρ : 0 < ρ)
    {Vprime : ℝ → ℝ} {u₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (H : EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime u₀ u₁ u p w v q)
    (U : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hU : ContinuousOn U (Set.Icc 0 T))
    (hphysical : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => v (t, x)) 2 (edp079P4SpaceMeasure L),
        U t = ρ • ht.toLp (fun x => v (t, x))) :
    U 0 = ρ • u₁ := by
  apply ext_inner_right ℝ
  intro y
  have hclosed : IsClosed {z : Lp ℝ 2 (edp079P4SpaceMeasure L) |
      ⟪U 0, z⟫_ℝ = ⟪ρ • u₁, z⟫_ℝ} :=
    isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
  apply (edp079H02_regularValueLp_denseRange hL).induction_on
    (p := fun z => ⟪U 0, z⟫_ℝ = ⟪ρ • u₁, z⟫_ℝ) y hclosed
  intro φ
  have ht0 := edp079Galerkin_strong_pivot_trace_modal_balance hL hT hρ H U hU hphysical
    φ 0 ⟨le_rfl, hT.le⟩
  have hinit : ⟪u₁, edp079H02ValueLp hL φ⟫_ℝ =
      ∫ x, u₁ x * φ.phi x ∂edp079P4SpaceMeasure L := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(edp079H02ValueMemLp hL φ).coeFn_toLp] with x hx
    change edp079H02ValueLp hL φ x = φ.phi x at hx
    simp only [Real.inner_apply, hx]
  rw [real_inner_smul_left, hinit]
  simpa only [intervalIntegral.integral_same, sub_zero] using ht0

#print axioms edp079Galerkin_strong_pivot_trace_initial

/-- The kinetic chain rule with the prescribed initial velocity. -/
theorem edp079Galerkin_kinetic_chain_initial {L T ρ ν γ ε κ c : ℝ}
    (hL : 0 < L) (hT : 0 < T) (hρ : 0 < ρ)
    {Vprime : ℝ → ℝ} {u₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (H : EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime u₀ u₁ u p w v q)
    (U : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (f g : ℝ → edp079H1GradientCompletion hL)
    (hU : ContinuousOn U (Set.Icc 0 T))
    (hphysical : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => v (t, x)) 2 (edp079P4SpaceMeasure L),
        U t = ρ • ht.toLp (fun x => v (t, x)))
    (hchain : ∀ s t, s ∈ Set.Icc (0 : ℝ) T → t ∈ Set.Icc (0 : ℝ) T → s ≤ t →
      ‖U t‖ ^ 2 - ‖U s‖ ^ 2 = 2 * ∫ r in s..t, ⟪f r, g r⟫_ℝ)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ‖U t‖ ^ 2 - ρ ^ 2 * ‖u₁‖ ^ 2 = 2 * ∫ r in (0 : ℝ)..t, ⟪f r, g r⟫_ℝ := by
  have h := hchain 0 t ⟨le_rfl, hT.le⟩ ht ht.1
  rw [edp079Galerkin_strong_pivot_trace_initial hL hT hρ H U hU hphysical] at h
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hρ, mul_pow] using h

#print axioms edp079Galerkin_kinetic_chain_initial

/-- The integrated dual acceleration agrees with the negative physical
modal force on every regular clamped test. -/
theorem edp079Galerkin_dual_acceleration_modal_balance {L T ρ ν γ ε κ c : ℝ}
    (hL : 0 < L) (hT : 0 < T) (hρ : 0 < ρ)
    {Vprime : ℝ → ℝ} {u₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (H : EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime u₀ u₁ u p w v q)
    (f : Lp (edp079H1GradientCompletion hL) 2 (edp079P4SpaceMeasure T))
    (V : ℝ → edp079H1GradientCompletion hL)
    (U : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hprim : ∀ s t, V t - V s = ∫ r in s..t, (Set.Icc (0 : ℝ) T).indicator f r)
    (hVU : ∀ t ∈ Set.Icc (0 : ℝ) T, edp079H1GradientForce hL (U t) = V t)
    (hU : ContinuousOn U (Set.Icc 0 T))
    (hphysical : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => v (t, x)) 2 (edp079P4SpaceMeasure L),
        U t = ρ • ht.toLp (fun x => v (t, x)))
    (φ : EDP079RegularClampedTest L) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    (∫ r in (0 : ℝ)..t, ⟪f r, edp079H1GradientOfRegular hL φ⟫_ℝ) =
      -(∫ r in (0 : ℝ)..t, edp079P4ModalForce ν γ ε κ c Vprime u p w v q φ r) := by
  let z := edp079H1GradientOfRegular hL φ
  let a := (Set.Icc (0 : ℝ) T).indicator f
  have ha : Integrable a volume := by
    have hf : Integrable (fun r => f r) (edp079P4SpaceMeasure T) :=
      memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent (by norm_num))
    change IntegrableOn (fun r => f r) (Set.Icc (0 : ℝ) T) volume at hf
    exact hf.integrable_indicator measurableSet_Icc
  have hpair : ⟪V t - V 0, z⟫_ℝ = ∫ r in (0 : ℝ)..t, ⟪f r, z⟫_ℝ := by
    rw [hprim 0 t]
    have hlin := (innerSL ℝ z).intervalIntegral_comp_comm
      (ha.intervalIntegrable (a := 0) (b := t))
    change (∫ r in (0 : ℝ)..t, ⟪z, a r⟫_ℝ) = ⟪z, ∫ r in (0 : ℝ)..t, a r⟫_ℝ at hlin
    rw [real_inner_comm, ← hlin]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [] with r hr
    have hr' : r ∈ Set.Icc (0 : ℝ) T := by
      have hr'' : r ∈ Set.Icc (0 : ℝ) t := by
        simpa only [Set.uIcc_of_le ht.1] using Set.uIoc_subset_uIcc hr
      exact ⟨hr''.1, hr''.2.trans ht.2⟩
    simp [a, hr', real_inner_comm]
  have hm := edp079Galerkin_strong_pivot_trace_modal_balance hL hT hρ H U hU hphysical φ t ht
  have hm0 := edp079Galerkin_strong_pivot_trace_modal_balance hL hT hρ H U hU hphysical
    φ 0 ⟨le_rfl, hT.le⟩
  rw [← hpair, ← hVU t ht, ← hVU 0 ⟨le_rfl, hT.le⟩, inner_sub_left,
    edp079H1_gradientForce_full_pairing, edp079H1_gradientForce_full_pairing,
    edp079H1_gradientToValue_regular, hm]
  simp only [intervalIntegral.integral_same, sub_zero] at hm0
  rw [hm0]
  ring

#print axioms edp079Galerkin_dual_acceleration_modal_balance

/-- For each fixed regular spatial test, the dual acceleration equals the
negative physical modal force almost everywhere in time. -/
theorem edp079Galerkin_dual_acceleration_modal_force_ae {L T ρ ν γ ε κ c : ℝ}
    (hL : 0 < L) (hT : 0 < T) (hρ : 0 < ρ)
    {Vprime : ℝ → ℝ} {u₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (H : EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime u₀ u₁ u p w v q)
    (f : Lp (edp079H1GradientCompletion hL) 2 (edp079P4SpaceMeasure T))
    (V : ℝ → edp079H1GradientCompletion hL)
    (U : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hprim : ∀ s t, V t - V s = ∫ r in s..t, (Set.Icc (0 : ℝ) T).indicator f r)
    (hVU : ∀ t ∈ Set.Icc (0 : ℝ) T, edp079H1GradientForce hL (U t) = V t)
    (hU : ContinuousOn U (Set.Icc 0 T))
    (hphysical : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => v (t, x)) 2 (edp079P4SpaceMeasure L),
        U t = ρ • ht.toLp (fun x => v (t, x)))
    (φ : EDP079RegularClampedTest L) :
    ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ⟪f t, edp079H1GradientOfRegular hL φ⟫_ℝ =
        -edp079P4ModalForce ν γ ε κ c Vprime u p w v q φ t := by
  let z := edp079H1GradientOfRegular hL φ
  let a := (Set.Icc (0 : ℝ) T).indicator f
  have ha : Integrable a volume := by
    have hf : Integrable (fun r => f r) (edp079P4SpaceMeasure T) :=
      memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent (by norm_num))
    change IntegrableOn (fun r => f r) (Set.Icc (0 : ℝ) T) volume at hf
    exact hf.integrable_indicator measurableSet_Icc
  have hrep : V = fun t => V 0 + ∫ r in (0 : ℝ)..t, a r := by
    funext t
    have h := (sub_eq_iff_eq_add).mp (hprim 0 t)
    rw [h]
    abel
  have hder : ∀ᵐ t ∂edp079P4SpaceMeasure T, HasDerivAt V (f t) t := by
    change ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T), HasDerivAt V (f t) t
    filter_upwards [ae_restrict_of_ae (LocallyIntegrable.ae_hasDerivAt_integral ha.locallyIntegrable),
      ae_restrict_mem measurableSet_Icc] with t ht htI
    rw [hrep]
    simpa only [a, Set.indicator_of_mem htI] using (ht 0).const_add (V 0)
  obtain ⟨_, m, hm, _, hmrepr, hmder, _⟩ :=
    edp079P4_modal_velocity_rate hT.le hL.le hρ φ H.firstFlux H.secondFlux H.potential
      (fun η => sub_eq_zero.1 (H.residual η φ))
  have hpair : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ⟪U t, edp079H02ValueLp hL φ⟫_ℝ = ρ * m t := by
    filter_upwards [hphysical, hmrepr] with t ht hm'
    obtain ⟨ht, htU⟩ := ht
    rw [htU, real_inner_smul_left, L2.inner_def, ← hm']
    apply congrArg (fun r : ℝ => ρ * r)
    apply integral_congr_ae
    filter_upwards [ht.coeFn_toLp, (edp079H02ValueMemLp hL φ).coeFn_toLp] with x hx hy
    change edp079H02ValueLp hL φ x = φ.phi x at hy
    simp only [hx, hy, Real.inner_apply]
  have hmcont : ContinuousOn m (Set.Icc 0 T) := by
    simpa only [Set.uIcc_of_le hT.le] using hm.continuousOn
  have heq : ∀ t ∈ Set.Icc (0 : ℝ) T, ⟪V t, z⟫_ℝ = ρ * m t := by
    intro t ht
    rw [← hVU t ht, edp079H1_gradientForce_full_pairing, edp079H1_gradientToValue_regular]
    exact Measure.eqOn_Icc_of_ae_eq volume (ne_of_lt hT) hpair
      (hU.inner continuousOn_const) (continuousOn_const.mul hmcont) ht
  have hinterior : ∀ᵐ t ∂edp079P4SpaceMeasure T, t ∈ Set.Ioo (0 : ℝ) T := by
    change ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T), t ∈ Set.Ioo (0 : ℝ) T
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc : Set.Ioo (0 : ℝ) T =ᵐ[volume] _)]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hder, hmder, hinterior] with t hd hmd ht
  have hlocal : (fun r => ρ * m r) =ᶠ[𝓝 t] (fun r => ⟪V r, z⟫_ℝ) := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
    exact (heq r hr).symm
  have hd' : HasDerivAt (fun r => ⟪V r, z⟫_ℝ) ⟪f t, z⟫_ℝ t := by
    have hd0 := (innerSL ℝ z).hasFDerivAt.comp_hasDerivAt t hd
    change HasDerivAt (fun r => ⟪z, V r⟫_ℝ) ⟪z, f t⟫_ℝ t at hd0
    simpa only [real_inner_comm] using hd0
  have hmd' := (hmd.const_mul ρ).congr_of_eventuallyEq hlocal.symm
  have h := hd'.unique hmd'
  simpa only [z, real_inner_comm, smul_eq_mul, mul_neg, ← mul_assoc,
    mul_inv_cancel₀ hρ.ne', one_mul] using h

#print axioms edp079Galerkin_dual_acceleration_modal_force_ae

/-- On the same Galerkin subsequence, a physical weak solution has its
prescribed initial trace, kinetic chain rule, and dual modal force. -/
theorem edp079Galerkin_weak_solution_kinetic_chain_and_force {L T ρ ν γ ε κ c : ℝ}
    (hL : 0 < L) (hT : 0 < T) (hρ : 0 < ρ)
    {Vprime : ℝ → ℝ} {u₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (H : EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime u₀ u₁ u p w v q)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (B : ℝ)
    (hB : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (family.finite j).toGalerkinFamily (a j) t x) ^ 2) ≤ B)
    (hv : ∀ j, MemLp (edp079GalerkinVelocityGradientForce hL
      (family.finite j).toGalerkinFamily (a j) ρ) 2 (edp079P4SpaceMeasure T))
    (s : ℕ → ℕ)
    (f d : Lp (edp079H1GradientCompletion hL) 2 (edp079P4SpaceMeasure T))
    (hvlim : ∀ z, Tendsto (fun j => ⟪(hv (s j)).toLp _, z⟫_ℝ) atTop (𝓝 ⟪d, z⟫_ℝ))
    (hweak : ∀ (η : EDP079P4TimeTest T), η.eta 0 = 0 →
      ∀ z : edp079H1GradientCompletion hL,
        ⟪f, (edp079_gradient_time_test_memLp hL η.eta η.hc z).toLp _⟫_ℝ =
          -⟪d, (edp079_gradient_time_test_memLp hL η.eta' η.hdc z).toLp _⟫_ℝ)
    (hphysical : EDP079P4WeakLimit (edp079P3SpacetimeMeasure T L)
      (fun j => edp079P4VelocityField family a (s j)) v) :
    ∃ (V g : ℝ → edp079H1GradientCompletion hL)
      (U : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L)),
      Continuous V ∧ V =ᵐ[edp079P4SpaceMeasure T] d ∧
      MemLp g 2 (edp079P4SpaceMeasure T) ∧
      (∀ᵐ t ∂edp079P4SpaceMeasure T, edp079H1GradientToValue hL (g t) = U t) ∧
      (∀ᵐ t ∂edp079P4SpaceMeasure T,
        ∃ ht : MemLp (fun x => v (t, x)) 2 (edp079P4SpaceMeasure L),
          U t = ρ • ht.toLp (fun x => v (t, x))) ∧
      ContinuousOn U (Set.Icc 0 T) ∧ U 0 = ρ • u₁ ∧
      (∀ φ : EDP079RegularClampedTest L, ∀ᵐ t ∂edp079P4SpaceMeasure T,
        ⟪f t, edp079H1GradientOfRegular hL φ⟫_ℝ =
          -edp079P4ModalForce ν γ ε κ c Vprime u p w v q φ t) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        ‖U t‖ ^ 2 - ρ ^ 2 * ‖u₁‖ ^ 2 = 2 * ∫ r in (0 : ℝ)..t, ⟪f r, g r⟫_ℝ := by
  obtain ⟨V, U, hVc, hVd, hprim, hU, hweakU⟩ :=
    edp079Galerkin_gradientForce_kinetic_pivot_trace hL hT family a ρ B hB hv s f d hvlim hweak
  have hVU : ∀ t ∈ Set.Icc (0 : ℝ) T, edp079H1GradientForce hL (U t) = V t :=
    fun t ht => (hU t ht).2
  obtain ⟨g, hg, hgU, _⟩ :=
    edp079Galerkin_pivot_trace_gradient_memLp hL family a ρ s (fun j => hv (s j))
      d v q hvlim hphysical H.velocitySpace V hVc U hVd hVU
  have hphysicalU := edp079Galerkin_pivot_trace_eq_physical_slice_ae hL family a ρ s
    (fun j => hv (s j)) d v hvlim hphysical V U hVd hVU
  obtain ⟨hstrong, hchain⟩ :=
    edp079Galerkin_pivot_trace_strong_and_chain hL hT f V g U hprim hVU hgU hg hweakU
  refine ⟨V, g, U, hVc, hVd, hg, hgU, hphysicalU, hstrong,
    edp079Galerkin_strong_pivot_trace_initial hL hT hρ H U hstrong hphysicalU, ?_, ?_⟩
  · intro φ
    exact edp079Galerkin_dual_acceleration_modal_force_ae hL hT hρ H f V U hprim hVU
      hstrong hphysicalU φ
  · intro t ht
    exact edp079Galerkin_kinetic_chain_initial hL hT hρ H U f g hstrong hphysicalU hchain t ht

#print axioms edp079Galerkin_weak_solution_kinetic_chain_and_force

/-- The weak dual acceleration is the distributional time derivative of
the physical weak velocity on separated regular tests. -/
theorem edp079Galerkin_acceleration_limit_physical_time_derivative {L T : ℝ}
    (hL : 0 < L) (hT : 0 ≤ T)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (ρ : ℝ)
    (ha : ∀ j, Continuous (a j).dAcceleration) (s : ℕ → ℕ)
    (hf : ∀ j, MemLp (edp079GalerkinAccelerationGradientForce hL
      (family.finite (s j)).toGalerkinFamily (a (s j)) ρ) 2 (edp079P4SpaceMeasure T))
    (hv : ∀ j, MemLp (edp079GalerkinVelocityGradientForce hL
      (family.finite (s j)).toGalerkinFamily (a (s j)) ρ) 2 (edp079P4SpaceMeasure T))
    (f v : Lp (edp079H1GradientCompletion hL) 2 (edp079P4SpaceMeasure T))
    (w : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hflim : ∀ z, Tendsto (fun j => ⟪(hf j).toLp _, z⟫_ℝ) atTop (𝓝 ⟪f, z⟫_ℝ))
    (hvlim : ∀ z, Tendsto (fun j => ⟪(hv j).toLp _, z⟫_ℝ) atTop (𝓝 ⟪v, z⟫_ℝ))
    (hphysical : EDP079P4WeakLimit (edp079P3SpacetimeMeasure T L)
      (fun j => edp079P4VelocityField family a (s j)) w)
    (η : EDP079P4TimeTest T) (hη0 : η.eta 0 = 0)
    (φ : EDP079RegularClampedTest L) :
    ⟪f, (edp079_gradient_time_test_memLp hL η.eta η.hc
      (edp079H1GradientOfRegular hL φ)).toLp _⟫_ℝ =
      -(ρ * ∫ p, w p * (η.eta' p.1 * φ.phi p.2)
        ∂edp079P3SpacetimeMeasure T L) := by
  rw [edp079Galerkin_gradientForce_weak_time_derivative hL hT family a ρ ha s hf hv
    f v hflim hvlim η hη0 (edp079H1GradientOfRegular hL φ)]
  rw [edp079Galerkin_velocityGradientForce_limit_pair hL family a ρ s hv v w
    hvlim hphysical η.eta' η.hdc φ]

#print axioms edp079Galerkin_acceleration_limit_physical_time_derivative

/-- A single subsequence carries both limits and the distributional time
derivative identity in the canonical gradient-dual representation. -/
theorem edp079Galerkin_gradientForce_common_weak_limit {L T : ℝ}
    (hL : 0 < L) (hT : 0 ≤ T)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (ρ : ℝ)
    (ha : ∀ j, Continuous (a j).dAcceleration)
    (hf : ∀ j, MemLp (edp079GalerkinAccelerationGradientForce hL
      (family.finite j).toGalerkinFamily (a j) ρ) 2 (edp079P4SpaceMeasure T))
    (hv : ∀ j, MemLp (edp079GalerkinVelocityGradientForce hL
      (family.finite j).toGalerkinFamily (a j) ρ) 2 (edp079P4SpaceMeasure T))
    (Bf Bv : ℝ)
    (hfb : ∀ j, ‖(hf j).toLp _‖ ^ 2 ≤ Bf)
    (hvb : ∀ j, ‖(hv j).toLp _‖ ^ 2 ≤ Bv) :
    ∃ (s : ℕ → ℕ)
      (f v : Lp (edp079H1GradientCompletion hL) 2 (edp079P4SpaceMeasure T)),
      StrictMono s ∧
      (∀ z, Tendsto (fun j => ⟪(hf (s j)).toLp _, z⟫_ℝ) atTop (𝓝 ⟪f, z⟫_ℝ)) ∧
      (∀ z, Tendsto (fun j => ⟪(hv (s j)).toLp _, z⟫_ℝ) atTop (𝓝 ⟪v, z⟫_ℝ)) ∧
      ∀ (η : EDP079P4TimeTest T), η.eta 0 = 0 →
        ∀ z : edp079H1GradientCompletion hL,
          ⟪f, (edp079_gradient_time_test_memLp hL η.eta η.hc z).toLp _⟫_ℝ =
            -⟪v, (edp079_gradient_time_test_memLp hL η.eta' η.hdc z).toLp _⟫_ℝ := by
  obtain ⟨s₁, f, hs₁, hflim⟩ :=
    edp079Galerkin_accelerationGradientForce_weak_subsequence hL family a ρ Bf hf hfb
  obtain ⟨s₂, v, hs₂, hvlim⟩ := edp079P4_weak_subsequence
    (fun j => (hv (s₁ j)).toLp _) (R := √Bv) (fun j => by
      have h := Real.sqrt_le_sqrt (hvb (s₁ j))
      simpa only [Real.sqrt_sq (norm_nonneg _)] using h)
  let s := s₁ ∘ s₂
  have hf' : ∀ z, Tendsto (fun j => ⟪(hf (s j)).toLp _, z⟫_ℝ) atTop (𝓝 ⟪f, z⟫_ℝ) :=
    fun z => (hflim z).comp hs₂.tendsto_atTop
  have hv' : ∀ z, Tendsto (fun j => ⟪(hv (s j)).toLp _, z⟫_ℝ) atTop (𝓝 ⟪v, z⟫_ℝ) :=
    hvlim
  refine ⟨s, f, v, hs₁.comp hs₂, hf', hv', ?_⟩
  intro η hη z
  exact edp079Galerkin_gradientForce_weak_time_derivative hL hT family a ρ ha s
    (fun j => hf (s j)) (fun j => hv (s j)) f v hf' hv' η hη z

#print axioms edp079Galerkin_gradientForce_common_weak_limit

/-- The virial and kinetic bounds produce the common weak limit, without
assuming a measurable choice of pointwise dual extensions. -/
theorem edp079Galerkin_gradientForce_virial_weak_limit {L T : ℝ}
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c U V : ℝ} (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    (hs : ∀ j t, t ∈ Set.Icc (0 : ℝ) T → ∀ k : Fin j,
      edp079GalerkinTrajectoryModeResidual (family.finite j).toGalerkinFamily (a j)
        ρ ν γ ε κ c Vprime t k = 0)
    (ha : ∀ j, Continuous (a j).dAcceleration)
    (hU : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXX (family.finite j).toGalerkinFamily (a j) t x) ^ 2) ≤ U)
    (hV : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (family.finite j).toGalerkinFamily (a j) t x) ^ 2) ≤ V)
    (hsmall : 4 * |c| * L * U * edp079VirialA2Constant < ε) :
    ∃ (hf : ∀ j, MemLp (edp079GalerkinAccelerationGradientForce hL
        (family.finite j).toGalerkinFamily (a j) ρ) 2 (edp079P4SpaceMeasure T))
      (hv : ∀ j, MemLp (edp079GalerkinVelocityGradientForce hL
        (family.finite j).toGalerkinFamily (a j) ρ) 2 (edp079P4SpaceMeasure T))
      (s : ℕ → ℕ)
      (f v : Lp (edp079H1GradientCompletion hL) 2 (edp079P4SpaceMeasure T)),
      StrictMono s ∧
      (∀ z, Tendsto (fun j => ⟪(hf (s j)).toLp _, z⟫_ℝ) atTop (𝓝 ⟪f, z⟫_ℝ)) ∧
      (∀ z, Tendsto (fun j => ⟪(hv (s j)).toLp _, z⟫_ℝ) atTop (𝓝 ⟪v, z⟫_ℝ)) ∧
      ∀ (η : EDP079P4TimeTest T), η.eta 0 = 0 →
        ∀ z : edp079H1GradientCompletion hL,
          ⟪f, (edp079_gradient_time_test_memLp hL η.eta η.hc z).toLp _⟫_ℝ =
            -⟪v, (edp079_gradient_time_test_memLp hL η.eta' η.hdc z).toLp _⟫_ℝ := by
  obtain ⟨Bf, _, hf⟩ :=
    edp079Galerkin_accelerationGradientForce_uniform_L2 family a hL hT hρ hν hγ
      hP hVp hs ha hU hV hsmall
  obtain ⟨Bv, _, hv⟩ :=
    edp079Galerkin_velocityGradientForce_uniform_L2 family a hL hT ρ V hV
  choose f hfbound using hf
  choose v hvbound using hv
  obtain ⟨s, F, W, hs', hF, hW, hder⟩ :=
    edp079Galerkin_gradientForce_common_weak_limit hL hT family a ρ ha f v Bf Bv
      hfbound hvbound
  exact ⟨f, v, s, F, W, hs', hF, hW, hder⟩

#print axioms edp079Galerkin_gradientForce_virial_weak_limit

/-- Spatial integration by parts when the test, rather than the field,
vanishes at the endpoints. -/
theorem edp079_spatial_integration_by_parts_zero_test {T L : ℝ} (hL : 0 ≤ L)
    {f g φ φx : ℝ × ℝ → ℝ}
    (hf : MemLp f 2 (edp079P3SpacetimeMeasure T L))
    (hg : MemLp g 2 (edp079P3SpacetimeMeasure T L))
    (hgc : ∀ t, ContinuousOn (fun x => g (t, x)) (Set.uIcc 0 L))
    (hd : ∀ t x, HasDerivAt (fun y => f (t, y)) (g (t, x)) x)
    (hφ : EDP079P3SpatialTestPair T L φ φx)
    (h0 : ∀ t ∈ Set.Icc (0 : ℝ) T, φ (t, 0) = 0)
    (hL0 : ∀ t ∈ Set.Icc (0 : ℝ) T, φ (t, L) = 0) :
    (∫ z, g z * φ z ∂edp079P3SpacetimeMeasure T L) =
      -(∫ z, f z * φx z ∂edp079P3SpacetimeMeasure T L) := by
  rw [edp079P3SpacetimeMeasure, integral_prod (fun z => g z * φ z) (hg.integrable_mul hφ.memLp),
    integral_prod (fun z => f z * φx z) (hf.integrable_mul hφ.memLp_x), ← integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := T))]
    with t ht
  have hfc : ContinuousOn (fun x => f (t, x)) (Set.uIcc 0 L) :=
    fun x _ => (hd t x).continuousAt.continuousWithinAt
  have hφc := hφ.continuousOn t ht
  have hφxc := hφ.continuousOn_x t ht
  rw [← Set.uIcc_of_le hL] at hφc hφxc
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hfc hφc
    (fun x _ => hd t x)
    (fun x hx => hφ.derivative t ht x (by simpa only [min_eq_left hL, max_eq_right hL] using hx))
    (hgc t).intervalIntegrable hφxc.intervalIntegrable
  simp only [hL0 t ht, h0 t ht, mul_zero, sub_zero, zero_sub,
    intervalIntegral.integral_of_le hL, ← integral_Icc_eq_integral_Ioc] at h
  simpa only [neg_neg] using congrArg Neg.neg h.symm

#print axioms edp079_spatial_integration_by_parts_zero_test

/-- The physical third derivative of a Galerkin field. -/
def edp079GalerkinThirdDerivativeField {L : ℝ}
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (n : ℕ) (z : ℝ × ℝ) : ℝ :=
  edp079SpectralEigenApproximationXXX (family.finite n) ((a n).d z.1) z.2

theorem edp079Galerkin_thirdDerivativeField_memLp {L T : ℝ}
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (n : ℕ) :
    MemLp (edp079GalerkinThirdDerivativeField family a n) 2
      (edp079P3SpacetimeMeasure T L) := by
  have hc : Continuous (edp079GalerkinThirdDerivativeField family a n) := by
    change Continuous (fun z : ℝ × ℝ =>
      ∑ i : Fin n, (a n).d z.1 i * (family.finite n).mode_xxx i z.2)
    apply continuous_finsetSum
    intro i _
    have hd : Continuous (fun t => (a n).d t i) :=
      continuous_iff_continuousAt.2 fun t => ((a n).hasDerivAt_d t i).continuousAt
    have hx : Continuous ((family.finite n).mode_xxx i) :=
      continuous_iff_continuousAt.2 fun x =>
        ((family.finite n).hasDerivAt_phixxx i x).continuousAt
    exact (hd.comp continuous_fst).mul (hx.comp continuous_snd)
  exact edp079P3_memLp_of_continuousOn hc.continuousOn

theorem edp079Galerkin_thirdDerivativeField_norm_sq {L T : ℝ}
    (hL : 0 ≤ L) (hT : 0 ≤ T)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (n : ℕ) :
    ‖(edp079Galerkin_thirdDerivativeField_memLp (T := T) family a n).toLp
      (edp079GalerkinThirdDerivativeField family a n)‖ ^ 2 =
      ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        (edp079GalerkinThirdDerivativeField family a n (t, x)) ^ 2 := by
  rw [edp079_memLp_norm_sq_integral, edp079P3SpacetimeMeasure,
    integral_prod _ (edp079Galerkin_thirdDerivativeField_memLp (T := T) family a n).integrable_sq]
  simp only [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hL,
    ← integral_Icc_eq_integral_Ioc]

/-- A bound on the third derivative and the P3 curvature limit give a weak
spatial derivative of that curvature on a further common subsequence. -/
theorem edp079Galerkin_curvature_weak_gradient_of_third_bound {L T : ℝ}
    (hL : 0 < L) (hT : 0 ≤ T)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (s : ℕ → ℕ)
    (w : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hw : Tendsto (fun n => edp079P3CurvatureLp hL.le family a T (s n))
      atTop (𝓝 w))
    (B : ℝ)
    (hb : ∀ n, (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
      (edp079GalerkinThirdDerivativeField family a (s n) (t, x)) ^ 2) ≤ B) :
    ∃ (r : ℕ → ℕ) (k : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)),
      StrictMono r ∧
      EDP079P4WeakLimit (edp079P3SpacetimeMeasure T L)
        (fun n => edp079GalerkinThirdDerivativeField family a (s (r n))) k ∧
      ∀ φ φx, EDP079P3SpatialTestPair T L φ φx →
        (∀ t ∈ Set.Icc (0 : ℝ) T, φ (t, 0) = 0) →
        (∀ t ∈ Set.Icc (0 : ℝ) T, φ (t, L) = 0) →
        (∫ z, k z * φ z ∂edp079P3SpacetimeMeasure T L) =
          -(∫ z, w z * φx z ∂edp079P3SpacetimeMeasure T L) := by
  let μ := edp079P3SpacetimeMeasure T L
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have : TopologicalSpace.SeparableSpace (Lp ℝ 2 μ) := by
    change TopologicalSpace.SeparableSpace (Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    unfold edp079P3SpacetimeMeasure
    infer_instance
  let hthird (n : ℕ) := edp079Galerkin_thirdDerivativeField_memLp (T := T) family a (s n)
  obtain ⟨r, k, hr, hk⟩ := edp079P4_weak_subsequence
    (fun n => (hthird n).toLp _) (R := √B) (fun n => by
      have hnorm := edp079Galerkin_thirdDerivativeField_norm_sq hL.le hT family a (s n)
      have h := Real.sqrt_le_sqrt (hnorm.trans_le (hb n))
      simpa only [Real.sqrt_sq (norm_nonneg _)] using h)
  have hkweak : EDP079P4WeakLimit μ
      (fun n => edp079GalerkinThirdDerivativeField family a (s (r n))) k := by
    intro ψ hψ
    have hpair (b : Lp ℝ 2 μ) : ⟪b, hψ.toLp ψ⟫_ℝ = ∫ z, b z * ψ z ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hψ.coeFn_toLp] with z hz
      rw [Real.inner_apply, hz]
    have h := hk (hψ.toLp ψ)
    simp only [hpair] at h
    exact h.congr fun n => integral_congr_ae ((hthird (r n)).coeFn_toLp.mul EventuallyEq.rfl)
  have hcurv : EDP079P4WeakLimit μ
      (fun n => edp079P3CurvatureField family a (s n)) w :=
    EDP079P4WeakLimit.of_strong
      (fun n => edp079P3CurvatureField_memLp hL.le family a T (s n)) hw
  refine ⟨r, k, hr, hkweak, ?_⟩
  intro φ φx hφ h0 hL0
  apply tendsto_nhds_unique_of_eventuallyEq (hkweak φ hφ.memLp)
    ((hcurv φx hφ.memLp_x).comp hr.tendsto_atTop).neg
  apply Eventually.of_forall
  intro n
  apply edp079_spatial_integration_by_parts_zero_test hL.le
    (edp079P3CurvatureField_memLp hL.le family a T (s (r n))) (hthird (r n))
  · intro t
    exact edp079SpectralEigenApproximationXXX_continuousOn
      (family.finite (s (r n))) ((a (s (r n))).d t)
  · intro t x
    exact edp079SpectralEigenApproximationXX_hasDerivAt
      (family.finite (s (r n))) ((a (s (r n))).d t) x
  · exact hφ
  · exact h0
  · exact hL0

#print axioms edp079Galerkin_curvature_weak_gradient_of_third_bound

/-- Under the projected equations and virial smallness, the P3 curvature
limit has an `L²` spatial derivative without a boundary condition on
the curvature itself. -/
theorem edp079Galerkin_curvature_weak_gradient_of_virial {L T : ℝ}
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c U V : ℝ} (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    (hs : ∀ j t, t ∈ Set.Icc (0 : ℝ) T → ∀ k : Fin j,
      edp079GalerkinTrajectoryModeResidual (family.finite j).toGalerkinFamily (a j)
        ρ ν γ ε κ c Vprime t k = 0)
    (ha : ∀ j, Continuous (a j).dAcceleration)
    (hU : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXX (family.finite j).toGalerkinFamily (a j) t x) ^ 2) ≤ U)
    (hV : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (family.finite j).toGalerkinFamily (a j) t x) ^ 2) ≤ V)
    (hsmall : 4 * |c| * L * U * edp079VirialA2Constant < ε)
    (s : ℕ → ℕ) (w : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hw : Tendsto (fun n => edp079P3CurvatureLp hL.le family a T (s n))
      atTop (𝓝 w)) :
    ∃ (r : ℕ → ℕ) (k : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)),
      StrictMono r ∧
      EDP079P4WeakLimit (edp079P3SpacetimeMeasure T L)
        (fun n => edp079GalerkinThirdDerivativeField family a (s (r n))) k ∧
      ∀ φ φx, EDP079P3SpatialTestPair T L φ φx →
        (∀ t ∈ Set.Icc (0 : ℝ) T, φ (t, 0) = 0) →
        (∀ t ∈ Set.Icc (0 : ℝ) T, φ (t, L) = 0) →
        (∫ z, k z * φ z ∂edp079P3SpacetimeMeasure T L) =
          -(∫ z, w z * φx z ∂edp079P3SpacetimeMeasure T L) := by
  obtain ⟨B, _, hB⟩ :=
    edp079Virial_exists_third_derivative_bound_on_interval family a hL hT hρ hν hγ
      hP hVp hs ha hU hV hsmall
  exact edp079Galerkin_curvature_weak_gradient_of_third_bound hL hT family a s w hw B
    (fun n => hB (s n))

#print axioms edp079Galerkin_curvature_weak_gradient_of_virial

/-- An `L²` limit inherits square-integrability of its square from a
uniform `L²` bound on the squares of the approximants. -/
theorem edp079_square_memLp_of_strong_L2_and_bounded_squares
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : ℕ → Ω → ℝ) (hf : ∀ n, MemLp (f n) 2 μ)
    (hf2 : ∀ n, MemLp (fun x => f n x ^ 2) 2 μ)
    (w : Lp ℝ 2 μ) (hw : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 w))
    (C : ℝ) (hC : ∀ n, ‖(hf2 n).toLp (fun x => f n x ^ 2)‖ ≤ C) :
    MemLp (fun x => w x ^ 2) 2 μ := by
  have hmeasure : TendstoInMeasure μ f atTop w :=
    TendstoInMeasure.congr (fun n => (hf n).coeFn_toLp) EventuallyEq.rfl
      (tendstoInMeasure_of_tendsto_Lp hw)
  obtain ⟨r, _, hr⟩ := hmeasure.exists_seq_tendsto_ae
  have hmeas : AEStronglyMeasurable (fun x => w x ^ 2) μ :=
    (Lp.memLp w).aestronglyMeasurable.pow 2
  have hbound : ∀ᶠ n in atTop,
      eLpNorm (fun x => f (r n) x ^ 2) 2 μ ≤ ENNReal.ofReal C := by
    apply Eventually.of_forall
    intro n
    rw [← Lp.enorm_toLp (hf2 (r n)), ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC (r n))
  have hlimit : ∀ᵐ x ∂μ,
      Tendsto (fun n => f (r n) x ^ 2) atTop (𝓝 (w x ^ 2)) :=
    hr.mono fun _ hx => hx.pow 2
  have h := Lp.eLpNorm_le_of_ae_tendsto hbound
    (fun n => (hf2 (r n)).aestronglyMeasurable) hmeas hlimit
  exact h.trans_lt ENNReal.ofReal_lt_top

#print axioms edp079_square_memLp_of_strong_L2_and_bounded_squares

/-- The square of each finite Galerkin curvature is square-integrable. -/
theorem edp079Galerkin_curvatureSquareField_memLp {L T : ℝ}
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (n : ℕ) :
    MemLp (fun z => edp079P3CurvatureField family a n z ^ 2) 2
      (edp079P3SpacetimeMeasure T L) := by
  have hc : Continuous (edp079P3CurvatureField family a n) := by
    change Continuous (fun z : ℝ × ℝ =>
      ∑ i : Fin n, (a n).d z.1 i * ((family.finite n).toGalerkinFamily.mode i).phixx z.2)
    apply continuous_finsetSum
    intro i _
    have hd : Continuous (fun t => (a n).d t i) :=
      continuous_iff_continuousAt.2 fun t => ((a n).hasDerivAt_d t i).continuousAt
    have hx : Continuous ((family.finite n).toGalerkinFamily.mode i).phixx :=
      continuous_iff_continuousAt.2 fun x =>
        ((family.finite n).hasDerivAt_phixx i x).continuousAt
    exact (hd.comp continuous_fst).mul (hx.comp continuous_snd)
  exact edp079P3_memLp_of_continuousOn (hc.pow 2).continuousOn

/-- A P3 curvature limit inherits the fourth-power bound of its Galerkin
approximants. -/
theorem edp079Galerkin_curvature_square_memLp_of_fourth_bound {L T : ℝ}
    (hL : 0 < L) (hT : 0 ≤ T)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (s : ℕ → ℕ)
    (w : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hw : Tendsto (fun n => edp079P3CurvatureLp hL.le family a T (s n))
      atTop (𝓝 w))
    (B : ℝ)
    (hb : ∀ n, (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
      (edp079P3CurvatureField family a (s n) (t, x)) ^ 4) ≤ B) :
    MemLp (fun z => w z ^ 2) 2 (edp079P3SpacetimeMeasure T L) := by
  let f (n : ℕ) := edp079P3CurvatureField family a (s n)
  have hf2 (n : ℕ) : MemLp (fun z => f n z ^ 2) 2 (edp079P3SpacetimeMeasure T L) :=
    edp079Galerkin_curvatureSquareField_memLp family a (s n)
  apply edp079_square_memLp_of_strong_L2_and_bounded_squares f
    (fun n => edp079P3CurvatureField_memLp hL.le family a T (s n)) hf2 w hw (√B)
  intro n
  apply Real.le_sqrt_of_sq_le
  rw [edp079_memLp_norm_sq_integral, edp079P3SpacetimeMeasure,
    integral_prod _ (hf2 n).integrable_sq]
  simpa only [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hL.le,
    ← integral_Icc_eq_integral_Ioc, ← pow_mul] using hb n

#print axioms edp079Galerkin_curvature_square_memLp_of_fourth_bound

/-- In the virial regime the limiting curvature has a square in `L²`,
without assuming this stronger integrability of the limit. -/
theorem edp079Galerkin_curvature_square_memLp_of_virial {L T : ℝ}
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c U V : ℝ} (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    (hs : ∀ j t, t ∈ Set.Icc (0 : ℝ) T → ∀ k : Fin j,
      edp079GalerkinTrajectoryModeResidual (family.finite j).toGalerkinFamily (a j)
        ρ ν γ ε κ c Vprime t k = 0)
    (ha : ∀ j, Continuous (a j).dAcceleration)
    (hU : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXX (family.finite j).toGalerkinFamily (a j) t x) ^ 2) ≤ U)
    (hV : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (family.finite j).toGalerkinFamily (a j) t x) ^ 2) ≤ V)
    (hsmall : 4 * |c| * L * U * edp079VirialA2Constant < ε)
    (s : ℕ → ℕ) (w : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hw : Tendsto (fun n => edp079P3CurvatureLp hL.le family a T (s n))
      atTop (𝓝 w)) :
    MemLp (fun z => w z ^ 2) 2 (edp079P3SpacetimeMeasure T L) := by
  obtain ⟨B, _, hB⟩ :=
    edp079Virial_exists_curvature_fourth_power_bound_on_interval
      family a hL hT hρ hν hγ hP hVp hs ha hU hV hsmall
  exact edp079Galerkin_curvature_square_memLp_of_fourth_bound hL hT family a s w hw B
    (fun n => hB (s n))

#print axioms edp079Galerkin_curvature_square_memLp_of_virial

/-- The Galerkin slopes are uniformly bounded on the spacetime rectangle. -/
theorem edp079Galerkin_slope_bound_ae {L T : ℝ}
    (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (s : ℕ → ℕ)
    (U : ℝ)
    (hU : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXX (family.finite j).toGalerkinFamily (a j) t x) ^ 2) ≤ U)
    (n : ℕ) :
    ∀ᵐ z ∂edp079P3SpacetimeMeasure T L,
      |edp079P3SlopeField family a (s n) z| ≤ √(L * U) := by
  rw [edp079P3SpacetimeMeasure, Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with z hz
  let F := (family.finite (s n)).toGalerkinFamily
  let v := (a (s n)).d z.1
  let b := edp079GalerkinApproximationX F v
  let d := edp079GalerkinApproximationXX F v
  have hb : ContinuousOn b (Set.Icc (0 : ℝ) L) := by
    simpa only [Set.uIcc_of_le hL.le] using
      edp079GalerkinApproximationX_continuousOn
        (family.finite (s n)).toEDP079IntervalIndependentGalerkinFamily v
  have hd : ContinuousOn d (Set.Icc (0 : ℝ) L) := by
    simpa only [Set.uIcc_of_le hL.le] using
      edp079GalerkinApproximationXX_continuousOn
        (family.finite (s n)).toEDP079IntervalIndependentGalerkinFamily v
  exact edp079_clamped_poincare_pointwise_L2 b d U hL.le hb hd
    (fun x _ => edp079GalerkinApproximationX_hasDerivAt F v x)
    (hU (s n) z.1 hz.1) (edp079GalerkinApproximationX_zero_left F v) z.2 hz.2

/-- The uniform curvature bound gives an essentially bounded P3 slope
limit on the same sequence of Galerkin indices. -/
theorem edp079Galerkin_slope_memLp_top_of_curvature_bound {L T : ℝ}
    (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (s : ℕ → ℕ)
    (U : ℝ)
    (hU : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXX (family.finite j).toGalerkinFamily (a j) t x) ^ 2) ≤ U)
    (p : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hp : Tendsto (fun n => edp079P3SlopeLp family a T (s n)) atTop (𝓝 p)) :
    MemLp (fun z => p z) ⊤ (edp079P3SpacetimeMeasure T L) := by
  let f (n : ℕ) := edp079P3SlopeField family a (s n)
  let hf (n : ℕ) := edp079P3SlopeField_memLp family a T (s n)
  have hmeasure : TendstoInMeasure (edp079P3SpacetimeMeasure T L) f atTop p :=
    TendstoInMeasure.congr (fun n => (hf n).coeFn_toLp) EventuallyEq.rfl
      (tendstoInMeasure_of_tendsto_Lp hp)
  exact edp079P4_bounded_multiplier_limit_memLp_top
    (fun n => (hf n).aestronglyMeasurable) hmeasure
    (edp079Galerkin_slope_bound_ae hL family a s U hU)

#print axioms edp079Galerkin_slope_memLp_top_of_curvature_bound

/-- Virial regularity upgrades the first cubic flux from `L¹` to `L²`
for the physical P3 limits. -/
theorem edp079Galerkin_first_cubic_flux_memLp_two_of_virial {L T : ℝ}
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c U V : ℝ} (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    (hs : ∀ j t, t ∈ Set.Icc (0 : ℝ) T → ∀ k : Fin j,
      edp079GalerkinTrajectoryModeResidual (family.finite j).toGalerkinFamily (a j)
        ρ ν γ ε κ c Vprime t k = 0)
    (ha : ∀ j, Continuous (a j).dAcceleration)
    (hU : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXX (family.finite j).toGalerkinFamily (a j) t x) ^ 2) ≤ U)
    (hV : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (family.finite j).toGalerkinFamily (a j) t x) ^ 2) ≤ V)
    (hsmall : 4 * |c| * L * U * edp079VirialA2Constant < ε)
    (s : ℕ → ℕ) (p w : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hp : Tendsto (fun n => edp079P3SlopeLp family a T (s n)) atTop (𝓝 p))
    (hw : Tendsto (fun n => edp079P3CurvatureLp hL.le family a T (s n))
      atTop (𝓝 w)) :
    MemLp (fun z => p z * w z ^ 2) 2 (edp079P3SpacetimeMeasure T L) := by
  have hptop := edp079Galerkin_slope_memLp_top_of_curvature_bound hL family a s U hU p hp
  have hw2 := edp079Galerkin_curvature_square_memLp_of_virial family a hL hT hρ hν hγ
    hP hVp hs ha hU hV hsmall s w hw
  exact hptop.mul hw2

#print axioms edp079Galerkin_first_cubic_flux_memLp_two_of_virial

/-- The spatial derivative of the second cubic flux is represented by
the first cubic flux and the third derivative of the finite field. -/
theorem edp079Galerkin_cubic_flux_spatial_ibp {L T : ℝ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (U : ℝ)
    (hU : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXX (family.finite j).toGalerkinFamily (a j) t x) ^ 2) ≤ U)
    (n : ℕ) {φ φx : ℝ × ℝ → ℝ} (hφ : EDP079P3SpatialTestPair T L φ φx)
    (h0 : ∀ t ∈ Set.Icc (0 : ℝ) T, φ (t, 0) = 0)
    (hL0 : ∀ t ∈ Set.Icc (0 : ℝ) T, φ (t, L) = 0) :
    (∫ z, (2 * edp079P3SlopeField family a n z *
        edp079P3CurvatureField family a n z ^ 2 +
        edp079P3SlopeField family a n z ^ 2 *
          edp079GalerkinThirdDerivativeField family a n z) * φ z
        ∂edp079P3SpacetimeMeasure T L) =
      -(∫ z, (edp079P3SlopeField family a n z ^ 2 *
        edp079P3CurvatureField family a n z) * φx z
        ∂edp079P3SpacetimeMeasure T L) := by
  let p := edp079P3SlopeField family a n
  let w := edp079P3CurvatureField family a n
  let k := edp079GalerkinThirdDerivativeField family a n
  have hp : MemLp p ⊤ (edp079P3SpacetimeMeasure T L) :=
    memLp_top_of_bound (edp079P3SlopeField_memLp family a T n).aestronglyMeasurable
      (√(L * U)) (edp079Galerkin_slope_bound_ae hL family a id U hU n)
  have hw : MemLp w 2 (edp079P3SpacetimeMeasure T L) :=
    edp079P3CurvatureField_memLp hL.le family a T n
  have hw2 : MemLp (fun z => w z ^ 2) 2 (edp079P3SpacetimeMeasure T L) :=
    edp079Galerkin_curvatureSquareField_memLp family a n
  have hk : MemLp k 2 (edp079P3SpacetimeMeasure T L) :=
    edp079Galerkin_thirdDerivativeField_memLp family a n
  have hp2 : MemLp (fun z => p z ^ 2) ⊤ (edp079P3SpacetimeMeasure T L) := by
    have hpp : MemLp (p * p) ⊤ (edp079P3SpacetimeMeasure T L) := hp.mul hp
    convert hpp using 1
    funext z
    simp only [Pi.mul_apply, pow_two]
  have hf : MemLp (fun z => p z ^ 2 * w z) 2 (edp079P3SpacetimeMeasure T L) :=
    hp2.mul hw
  have hg : MemLp (fun z => 2 * p z * w z ^ 2 + p z ^ 2 * k z) 2
      (edp079P3SpacetimeMeasure T L) := by
    have h1 : MemLp (fun z => p z * w z ^ 2) 2 (edp079P3SpacetimeMeasure T L) :=
      hp.mul hw2
    have h2 : MemLp (fun z => p z ^ 2 * k z) 2 (edp079P3SpacetimeMeasure T L) :=
      hp2.mul hk
    have h := (h1.const_mul 2).add h2
    convert h using 1
    funext z
    simp only [Pi.add_apply]
    ring
  apply edp079_spatial_integration_by_parts_zero_test hL.le hf hg
  · intro t
    have hpcont : ContinuousOn (fun x => p (t, x)) (Set.uIcc 0 L) :=
      edp079GalerkinApproximationX_continuousOn
        (family.finite n).toEDP079IntervalIndependentGalerkinFamily ((a n).d t)
    have hwcont : ContinuousOn (fun x => w (t, x)) (Set.uIcc 0 L) :=
      edp079GalerkinApproximationXX_continuousOn
        (family.finite n).toEDP079IntervalIndependentGalerkinFamily ((a n).d t)
    have hkcont : ContinuousOn (fun x => k (t, x)) (Set.uIcc 0 L) :=
      edp079SpectralEigenApproximationXXX_continuousOn (family.finite n) ((a n).d t)
    have h := ((hpcont.mul (hwcont.pow 2)).const_mul 2).add ((hpcont.pow 2).mul hkcont)
    convert h using 1
    funext x
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
    ring
  · intro t x
    have hpder := edp079GalerkinApproximationX_hasDerivAt
      (family.finite n).toGalerkinFamily ((a n).d t) x
    have hwder := edp079SpectralEigenApproximationXX_hasDerivAt
      (family.finite n) ((a n).d t) x
    change HasDerivAt (fun y => p (t, y)) (w (t, x)) x at hpder
    change HasDerivAt (fun y => w (t, y)) (k (t, x)) x at hwder
    convert (hpder.pow 2).mul hwder using 1
    simp only [Pi.pow_apply]
    ring
  · exact hφ
  · exact h0
  · exact hL0

#print axioms edp079Galerkin_cubic_flux_spatial_ibp

/-- Weak `L²` limits are stable under multiplication by the square of a
uniformly bounded multiplier converging in measure. -/
theorem edp079_weak_square_multiplier_pair
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {pN kN : ℕ → Ω → ℝ} {p : Ω → ℝ} {k : Lp ℝ 2 μ} {M C : ℝ}
    (hm : ∀ n, AEStronglyMeasurable (pN n) μ)
    (hp : TendstoInMeasure μ pN atTop p)
    (hM : ∀ n, ∀ᵐ z ∂μ, |pN n z| ≤ M)
    (hk : EDP079P4WeakLimit μ kN k) (hkm : ∀ n, MemLp (kN n) 2 μ)
    (hC : ∀ n, ‖(hkm n).toLp (kN n)‖ ≤ C)
    (φ : Ω → ℝ) (hφ : MemLp φ 2 μ) :
    Tendsto (fun n => ∫ z, kN n z * (pN n z ^ 2 * φ z) ∂μ) atTop
      (𝓝 (∫ z, k z * (p z ^ 2 * φ z) ∂μ)) := by
  have hconst : EDP079P4StrongLimit μ 2 (fun _ => φ) φ := by
    refine ⟨fun _ => hφ, hφ, ?_⟩
    simpa only [sub_self, eLpNorm_zero] using tendsto_const_nhds
  have hfirst := edp079P4_bounded_multiplier_strong_limit
    (by norm_num : 1 ≤ (2 : ENNReal)) (by norm_num) hm hp hM hconst
  have hsecond := edp079P4_bounded_multiplier_strong_limit
    (by norm_num : 1 ≤ (2 : ENNReal)) (by norm_num) hm hp hM hfirst
  have h := hk.weighted_work hkm hC hsecond (memLp_const (1 : ℝ))
  simpa only [one_mul, pow_two, mul_assoc] using h

#print axioms edp079_weak_square_multiplier_pair

/-- A spatial cubic-flux identity passes to the limit under strong flux
convergence and weak convergence of the third derivative. -/
theorem edp079_cubic_flux_identity_weak_limit
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {pN wN kN : ℕ → Ω → ℝ} {p w : Ω → ℝ} {k : Lp ℝ 2 μ} {M C : ℝ}
    (hm : ∀ n, AEStronglyMeasurable (pN n) μ)
    (hp : TendstoInMeasure μ pN atTop p)
    (hM : ∀ n, ∀ᵐ z ∂μ, |pN n z| ≤ M)
    (hk : EDP079P4WeakLimit μ kN k) (hkm : ∀ n, MemLp (kN n) 2 μ)
    (hC : ∀ n, ‖(hkm n).toLp (kN n)‖ ≤ C)
    (hfirst : EDP079P4StrongLimit μ 1
      (fun n z => pN n z * wN n z ^ 2) (fun z => p z * w z ^ 2))
    (hsecond : EDP079P4StrongLimit μ 2
      (fun n z => pN n z ^ 2 * wN n z) (fun z => p z ^ 2 * w z))
    (φ φx : Ω → ℝ) (hφ : MemLp φ 2 μ) (hφtop : MemLp φ ⊤ μ)
    (hφx : MemLp φx 2 μ)
    (hidentity : ∀ n,
      2 * (∫ z, (pN n z * wN n z ^ 2) * φ z ∂μ) +
        (∫ z, kN n z * (pN n z ^ 2 * φ z) ∂μ) =
          -(∫ z, (pN n z ^ 2 * wN n z) * φx z ∂μ)) :
    2 * (∫ z, (p z * w z ^ 2) * φ z ∂μ) +
      (∫ z, k z * (p z ^ 2 * φ z) ∂μ) =
        -(∫ z, (p z ^ 2 * w z) * φx z ∂μ) := by
  have hleft := ((hfirst.tested hφtop).const_mul 2).add
    (edp079_weak_square_multiplier_pair hm hp hM hk hkm hC φ hφ)
  have hright := (hsecond.tested hφx).neg
  exact tendsto_nhds_unique_of_eventuallyEq hleft hright (.of_forall hidentity)

#print axioms edp079_cubic_flux_identity_weak_limit

/-- The derivative of the limiting second cubic flux is
`2 p w² + p² k` against bounded spatial tests with zero traces, where
`k` is a weak limit of the Galerkin third derivatives. -/
theorem edp079Galerkin_cubic_flux_identity_of_virial {L T : ℝ}
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c U V : ℝ} (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    (hs : ∀ j t, t ∈ Set.Icc (0 : ℝ) T → ∀ i : Fin j,
      edp079GalerkinTrajectoryModeResidual (family.finite j).toGalerkinFamily (a j)
        ρ ν γ ε κ c Vprime t i = 0)
    (ha : ∀ j, Continuous (a j).dAcceleration)
    (hU : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXX (family.finite j).toGalerkinFamily (a j) t x) ^ 2) ≤ U)
    (hV : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (family.finite j).toGalerkinFamily (a j) t x) ^ 2) ≤ V)
    (hsmall : 4 * |c| * L * U * edp079VirialA2Constant < ε)
    (s : ℕ → ℕ) (p w k : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hp : Tendsto (fun n => edp079P3SlopeLp family a T (s n)) atTop (𝓝 p))
    (hw : Tendsto (fun n => edp079P3CurvatureLp hL.le family a T (s n)) atTop (𝓝 w))
    (hk : EDP079P4WeakLimit (edp079P3SpacetimeMeasure T L)
      (fun n => edp079GalerkinThirdDerivativeField family a (s n)) k)
    {φ φx : ℝ × ℝ → ℝ} (hφ : EDP079P3SpatialTestPair T L φ φx)
    (hφtop : MemLp φ ⊤ (edp079P3SpacetimeMeasure T L))
    (h0 : ∀ t ∈ Set.Icc (0 : ℝ) T, φ (t, 0) = 0)
    (hL0 : ∀ t ∈ Set.Icc (0 : ℝ) T, φ (t, L) = 0) :
    2 * (∫ z, (p z * w z ^ 2) * φ z ∂edp079P3SpacetimeMeasure T L) +
      (∫ z, k z * (p z ^ 2 * φ z) ∂edp079P3SpacetimeMeasure T L) =
        -(∫ z, (p z ^ 2 * w z) * φx z ∂edp079P3SpacetimeMeasure T L) := by
  let μ := edp079P3SpacetimeMeasure T L
  have : IsFiniteMeasure μ := by
    change IsFiniteMeasure (edp079P3SpacetimeMeasure T L)
    unfold edp079P3SpacetimeMeasure
    infer_instance
  let pN (n : ℕ) := edp079P3SlopeField family a (s n)
  let wN (n : ℕ) := edp079P3CurvatureField family a (s n)
  let kN (n : ℕ) := edp079GalerkinThirdDerivativeField family a (s n)
  have hpm (n : ℕ) : MemLp (pN n) 2 μ := edp079P3SlopeField_memLp family a T (s n)
  have hwm (n : ℕ) : MemLp (wN n) 2 μ :=
    edp079P3CurvatureField_memLp hL.le family a T (s n)
  have hkm (n : ℕ) : MemLp (kN n) 2 μ :=
    edp079Galerkin_thirdDerivativeField_memLp family a (s n)
  have hmeasure : TendstoInMeasure μ pN atTop p :=
    TendstoInMeasure.congr (fun n => (hpm n).coeFn_toLp) EventuallyEq.rfl
      (tendstoInMeasure_of_tendsto_Lp hp)
  have hbound : ∀ n, ∀ᵐ z ∂μ, |pN n z| ≤ √(L * U) :=
    edp079Galerkin_slope_bound_ae hL family a s U hU
  have hwstrong : EDP079P4StrongLimit μ 2 wN w :=
    EDP079P4StrongLimit.of_Lp hw (fun n => (hwm n).coeFn_toLp) EventuallyEq.rfl
  obtain ⟨hfirst, hsecond⟩ :=
    edp079P4_cubic_fluxes_tendsto (fun n => (hpm n).aestronglyMeasurable)
      hmeasure hbound hwstrong
  obtain ⟨B, _, hB⟩ :=
    edp079Virial_exists_third_derivative_bound_on_interval
      family a hL hT hρ hν hγ hP hVp hs ha hU hV hsmall
  have hnorm (n : ℕ) : ‖(hkm n).toLp (kN n)‖ ≤ √B := by
    apply Real.le_sqrt_of_sq_le
    rw [edp079Galerkin_thirdDerivativeField_norm_sq hL.le hT]
    exact hB (s n)
  apply edp079_cubic_flux_identity_weak_limit
    (fun n => (hpm n).aestronglyMeasurable) hmeasure hbound hk hkm hnorm
    hfirst hsecond φ φx hφ.memLp hφtop hφ.memLp_x
  intro n
  have hpntop : MemLp (pN n) ⊤ μ :=
    memLp_top_of_bound (hpm n).aestronglyMeasurable (√(L * U)) (hbound n)
  have hp2top : MemLp (fun z => pN n z ^ 2) ⊤ μ := by
    have h : MemLp (pN n * pN n) ⊤ μ := hpntop.mul hpntop
    convert h using 1
    funext z
    simp only [Pi.mul_apply, pow_two]
  have hi1 : Integrable (fun z => (pN n z * wN n z ^ 2) * φ z) μ :=
    (hfirst.memSeq n).integrable_mul hφtop
  have hmult : MemLp (fun z => pN n z ^ 2 * φ z) 2 μ :=
    hp2top.mul hφ.memLp
  have hi2 : Integrable (fun z => kN n z * (pN n z ^ 2 * φ z)) μ :=
    (hkm n).integrable_mul hmult
  have heq :
      (∫ z, (2 * pN n z * wN n z ^ 2 + pN n z ^ 2 * kN n z) * φ z ∂μ) =
        2 * (∫ z, (pN n z * wN n z ^ 2) * φ z ∂μ) +
          ∫ z, kN n z * (pN n z ^ 2 * φ z) ∂μ := by
    rw [← integral_const_mul, ← integral_add (hi1.const_mul 2) hi2]
    apply integral_congr_ae
    filter_upwards [] with z
    ring
  have hfinite := edp079Galerkin_cubic_flux_spatial_ibp hL family a U hU (s n) hφ h0 hL0
  change (∫ z, (2 * pN n z * wN n z ^ 2 + pN n z ^ 2 * kN n z) * φ z ∂μ) =
    -(∫ z, (pN n z ^ 2 * wN n z) * φx z ∂μ) at hfinite
  rw [heq] at hfinite
  exact hfinite

#print axioms edp079Galerkin_cubic_flux_identity_of_virial

/-- The virial bounds on the slope, curvature square and third derivative
put both the second cubic flux and its weak derivative in `L²`. -/
theorem edp079_cubic_flux_and_gradient_memLp_two
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p w k : Ω → ℝ} (hp : MemLp p ⊤ μ) (hw : MemLp w 2 μ)
    (hw2 : MemLp (fun z => w z ^ 2) 2 μ) (hk : MemLp k 2 μ) :
    MemLp (fun z => p z ^ 2 * w z) 2 μ ∧
      MemLp (fun z => 2 * (p z * w z ^ 2) + p z ^ 2 * k z) 2 μ := by
  have hp2 : MemLp (fun z => p z ^ 2) ⊤ μ := by
    have h : MemLp (p * p) ⊤ μ := hp.mul hp
    convert h using 1
    funext z
    simp only [Pi.mul_apply, pow_two]
  exact ⟨hp2.mul hw, ((hp.mul hw2).const_mul 2).add (hp2.mul hk)⟩

#print axioms edp079_cubic_flux_and_gradient_memLp_two

/-- A weak `L²` limit agrees with a strong `L¹` limit on a finite
measure space, provided the latter also belongs to `L²`. -/
theorem edp079_weak_L2_limit_eq_strong_L1_limit
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {v : Lp ℝ 2 μ}
    (hstrong : EDP079P4StrongLimit μ 1 f g) (hg : MemLp g 2 μ)
    (hweak : EDP079P4WeakLimit μ f v) :
    v = hg.toLp g := by
  have hvint : Integrable v μ :=
    memLp_one_iff_integrable.mp ((Lp.memLp v).mono_exponent (by norm_num))
  have hgint : Integrable g μ := memLp_one_iff_integrable.mp hstrong.memLimit
  apply Lp.ext
  have heq : (v : Ω → ℝ) =ᵐ[μ] g := by
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hvint hgint
    intro s hs _
    let b : Ω → ℝ := s.indicator (fun _ => 1)
    have hb2 : MemLp b 2 μ :=
      memLp_indicator_const 2 hs.nullMeasurableSet (1 : ℝ) (Or.inr (measure_ne_top μ s))
    have hbtop : MemLp b ⊤ μ :=
      (memLp_top_const (μ := μ) (1 : ℝ)).indicator hs.nullMeasurableSet
    have hlim1 := hstrong.tested hbtop
    have hlim2 := hweak b hb2
    have hpair := tendsto_nhds_unique hlim2 hlim1
    have hmul (h : Ω → ℝ) : (fun x => h x * b x) = s.indicator h := by
      funext x
      by_cases hx : x ∈ s <;> simp [b, Set.indicator, hx]
    simpa only [hmul, integral_indicator hs] using hpair
  exact heq.trans hg.coeFn_toLp.symm

#print axioms edp079_weak_L2_limit_eq_strong_L1_limit

/-- An `L²`-bounded sequence with a strong `L¹` limit has an `L²`-weakly
convergent subsequence with the same limit. -/
theorem edp079_strong_L1_bounded_L2_weak_subsequence
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hstrong : EDP079P4StrongLimit μ 1 f g) (hg : MemLp g 2 μ)
    (hf : ∀ n, MemLp (f n) 2 μ) (C : ℝ)
    (hC : ∀ n, ‖(hf n).toLp (f n)‖ ≤ C) :
    ∃ r : ℕ → ℕ, StrictMono r ∧
      EDP079P4WeakLimit μ (fun n => f (r n)) (hg.toLp g) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨r, v, hr, hv⟩ := edp079P4_weak_subsequence
    (fun n => (hf n).toLp (f n)) (R := C) hC
  have hweak : EDP079P4WeakLimit μ (fun n => f (r n)) v := by
    intro ψ hψ
    have hpair (b : Lp ℝ 2 μ) : ⟪b, hψ.toLp ψ⟫_ℝ = ∫ z, b z * ψ z ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hψ.coeFn_toLp] with z hz
      rw [Real.inner_apply, hz]
    have h := hv (hψ.toLp ψ)
    simp only [hpair] at h
    exact h.congr fun n => integral_congr_ae ((hf (r n)).coeFn_toLp.mul EventuallyEq.rfl)
  have hsub : EDP079P4StrongLimit μ 1 (fun n => f (r n)) g :=
    ⟨fun n => hstrong.memSeq (r n), hstrong.memLimit, hstrong.tends.comp hr.tendsto_atTop⟩
  have hv_eq := edp079_weak_L2_limit_eq_strong_L1_limit hsub hg hweak
  exact ⟨r, hr, hv_eq ▸ hweak⟩

#print axioms edp079_strong_L1_bounded_L2_weak_subsequence

/-- A bounded multiplier converging in measure preserves weak `L²`
convergence when the weakly convergent sequence is uniformly bounded. -/
theorem edp079_weak_multiplier_pair
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {pN kN : ℕ → Ω → ℝ} {p : Ω → ℝ} {k : Lp ℝ 2 μ} {M C : ℝ}
    (hm : ∀ n, AEStronglyMeasurable (pN n) μ)
    (hp : TendstoInMeasure μ pN atTop p)
    (hM : ∀ n, ∀ᵐ z ∂μ, |pN n z| ≤ M)
    (hk : EDP079P4WeakLimit μ kN k) (hkm : ∀ n, MemLp (kN n) 2 μ)
    (hC : ∀ n, ‖(hkm n).toLp (kN n)‖ ≤ C)
    (φ : Ω → ℝ) (hφ : MemLp φ 2 μ) :
    Tendsto (fun n => ∫ z, (pN n z * kN n z) * φ z ∂μ) atTop
      (𝓝 (∫ z, (p z * k z) * φ z ∂μ)) := by
  have hconst : EDP079P4StrongLimit μ 2 (fun _ => φ) φ := by
    refine ⟨fun _ => hφ, hφ, ?_⟩
    simpa only [sub_self, eLpNorm_zero] using tendsto_const_nhds
  have htest := edp079P4_bounded_multiplier_strong_limit
    (by norm_num : 1 ≤ (2 : ENNReal)) (by norm_num) hm hp hM hconst
  have h := hk.weighted_work hkm hC htest (memLp_const (1 : ℝ))
  simpa only [one_mul, mul_left_comm, mul_assoc] using h

#print axioms edp079_weak_multiplier_pair

/-- The virial fourth-power bound yields weak `L²` convergence of the
curvature squares on a further subsequence. -/
theorem edp079Galerkin_curvature_square_weak_subsequence_of_virial {L T : ℝ}
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c U V : ℝ} (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    (hs : ∀ j t, t ∈ Set.Icc (0 : ℝ) T → ∀ i : Fin j,
      edp079GalerkinTrajectoryModeResidual (family.finite j).toGalerkinFamily (a j)
        ρ ν γ ε κ c Vprime t i = 0)
    (ha : ∀ j, Continuous (a j).dAcceleration)
    (hU : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXX (family.finite j).toGalerkinFamily (a j) t x) ^ 2) ≤ U)
    (hV : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (family.finite j).toGalerkinFamily (a j) t x) ^ 2) ≤ V)
    (hsmall : 4 * |c| * L * U * edp079VirialA2Constant < ε)
    (s : ℕ → ℕ) (w : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hw : Tendsto (fun n => edp079P3CurvatureLp hL.le family a T (s n))
      atTop (𝓝 w)) :
    ∃ (r : ℕ → ℕ) (C : ℝ)
      (hlimit : MemLp (fun z => w z ^ 2) 2 (edp079P3SpacetimeMeasure T L)),
      StrictMono r ∧
      EDP079P4WeakLimit (edp079P3SpacetimeMeasure T L)
        (fun n z => edp079P3CurvatureField family a (s (r n)) z ^ 2)
        (hlimit.toLp (fun z => w z ^ 2)) ∧
      ∀ n, ‖(edp079Galerkin_curvatureSquareField_memLp (T := T) family a (s (r n))).toLp
        (fun z => edp079P3CurvatureField family a (s (r n)) z ^ 2)‖ ≤ C := by
  let μ := edp079P3SpacetimeMeasure T L
  have : IsFiniteMeasure μ := by
    change IsFiniteMeasure (edp079P3SpacetimeMeasure T L)
    unfold edp079P3SpacetimeMeasure
    infer_instance
  have : TopologicalSpace.SeparableSpace (Lp ℝ 2 μ) := by
    change TopologicalSpace.SeparableSpace (Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    unfold edp079P3SpacetimeMeasure
    infer_instance
  let f (n : ℕ) := edp079P3CurvatureField family a (s n)
  let hf (n : ℕ) := edp079P3CurvatureField_memLp hL.le family a T (s n)
  let hf2 (n : ℕ) := edp079Galerkin_curvatureSquareField_memLp (T := T) family a (s n)
  have hlimit := edp079Galerkin_curvature_square_memLp_of_virial
    family a hL hT hρ hν hγ hP hVp hs ha hU hV hsmall s w hw
  have hsq : EDP079P4StrongLimit μ 1 (fun n z => f n z ^ 2) (fun z => w z ^ 2) := by
    apply EDP079P4StrongLimit.of_Lp (edp079LpSquareL2_tendsto μ _ _ hw)
    · intro n
      exact (edp079LpSquareL2_ae μ _).trans ((hf n).coeFn_toLp.fun_comp (· ^ 2))
    · exact edp079LpSquareL2_ae μ w
  obtain ⟨B, _, hB⟩ :=
    edp079Virial_exists_curvature_fourth_power_bound_on_interval
      family a hL hT hρ hν hγ hP hVp hs ha hU hV hsmall
  have hnorm (n : ℕ) : ‖(hf2 n).toLp (fun z => f n z ^ 2)‖ ≤ √B := by
    apply Real.le_sqrt_of_sq_le
    rw [edp079_memLp_norm_sq_integral, edp079P3SpacetimeMeasure,
      integral_prod _ (hf2 n).integrable_sq]
    simpa only [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hL.le,
      ← integral_Icc_eq_integral_Ioc, ← pow_mul, Nat.reduceMul,
      edp079P3CurvatureField] using hB (s n)
  obtain ⟨r, hr, hweak⟩ :=
    edp079_strong_L1_bounded_L2_weak_subsequence hsq hlimit hf2 (√B) hnorm
  exact ⟨r, √B, hlimit, hr, hweak, fun n => hnorm (r n)⟩

#print axioms edp079Galerkin_curvature_square_weak_subsequence_of_virial

/-- The cubic spatial identity passes to arbitrary `L²` tests if the
curvature squares converge weakly in `L²`. -/
theorem edp079_cubic_flux_identity_weak_L2_limit
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {pN wN kN : ℕ → Ω → ℝ} {p w : Ω → ℝ} {k q : Lp ℝ 2 μ} {M C D : ℝ}
    (hm : ∀ n, AEStronglyMeasurable (pN n) μ)
    (hp : TendstoInMeasure μ pN atTop p)
    (hM : ∀ n, ∀ᵐ z ∂μ, |pN n z| ≤ M)
    (hk : EDP079P4WeakLimit μ kN k) (hkm : ∀ n, MemLp (kN n) 2 μ)
    (hC : ∀ n, ‖(hkm n).toLp (kN n)‖ ≤ C)
    (hq : EDP079P4WeakLimit μ (fun n z => wN n z ^ 2) q)
    (hqm : ∀ n, MemLp (fun z => wN n z ^ 2) 2 μ)
    (hD : ∀ n, ‖(hqm n).toLp (fun z => wN n z ^ 2)‖ ≤ D)
    (hqrep : (q : Ω → ℝ) =ᵐ[μ] fun z => w z ^ 2)
    (hsecond : EDP079P4StrongLimit μ 2
      (fun n z => pN n z ^ 2 * wN n z) (fun z => p z ^ 2 * w z))
    (φ φx : Ω → ℝ) (hφ : MemLp φ 2 μ) (hφx : MemLp φx 2 μ)
    (hidentity : ∀ n,
      2 * (∫ z, (pN n z * wN n z ^ 2) * φ z ∂μ) +
        (∫ z, kN n z * (pN n z ^ 2 * φ z) ∂μ) =
          -(∫ z, (pN n z ^ 2 * wN n z) * φx z ∂μ)) :
    2 * (∫ z, (p z * w z ^ 2) * φ z ∂μ) +
      (∫ z, k z * (p z ^ 2 * φ z) ∂μ) =
        -(∫ z, (p z ^ 2 * w z) * φx z ∂μ) := by
  have hfirst := edp079_weak_multiplier_pair hm hp hM hq hqm hD φ hφ
  have hlimit : (∫ z, (p z * q z) * φ z ∂μ) =
      ∫ z, (p z * w z ^ 2) * φ z ∂μ := by
    apply integral_congr_ae
    filter_upwards [hqrep] with z hz
    rw [hz]
  rw [hlimit] at hfirst
  have hleft := (hfirst.const_mul 2).add
    (edp079_weak_square_multiplier_pair hm hp hM hk hkm hC φ hφ)
  have hright := (hsecond.tested hφx).neg
  exact tendsto_nhds_unique_of_eventuallyEq hleft hright (.of_forall hidentity)

#print axioms edp079_cubic_flux_identity_weak_L2_limit

/-- The weak cubic-flux identity holds on almost every time slice for
the slope of each fixed regular clamped test. -/
theorem edp079_cubic_flux_regular_slice_ae {L T : ℝ} (hL : 0 < L)
    (p w k : ℝ × ℝ → ℝ)
    (hp : MemLp p ⊤ (edp079P3SpacetimeMeasure T L))
    (hw2 : MemLp (fun z => w z ^ 2) 2 (edp079P3SpacetimeMeasure T L))
    (hk : MemLp k 2 (edp079P3SpacetimeMeasure T L))
    (hflux : MemLp (fun z => p z ^ 2 * w z) 2 (edp079P3SpacetimeMeasure T L))
    (hidentity : ∀ φ φx, EDP079P3SpatialTestPair T L φ φx →
      (∀ t ∈ Set.Icc (0 : ℝ) T, φ (t, 0) = 0) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, φ (t, L) = 0) →
      2 * (∫ z, (p z * w z ^ 2) * φ z ∂edp079P3SpacetimeMeasure T L) +
        (∫ z, k z * (p z ^ 2 * φ z) ∂edp079P3SpacetimeMeasure T L) =
          -(∫ z, (p z ^ 2 * w z) * φx z ∂edp079P3SpacetimeMeasure T L))
    (ψ : EDP079RegularClampedTest L) :
    ∀ᵐ t ∂edp079P4SpaceMeasure T,
      (∫ x, (2 * (p (t,x) * w (t,x) ^ 2) + p (t,x) ^ 2 * k (t,x)) * ψ.phix x
        ∂edp079P4SpaceMeasure L) =
        -(∫ x, (p (t,x) ^ 2 * w (t,x)) * ψ.phixx x
          ∂edp079P4SpaceMeasure L) := by
  let μ := edp079P3SpacetimeMeasure T L
  have hp2 : MemLp (fun z => p z ^ 2) ⊤ μ := by
    have h : MemLp (p * p) ⊤ μ := hp.mul hp
    convert h using 1
    funext z
    simp only [Pi.mul_apply, pow_two]
  have hfirst : MemLp (fun z => p z * w z ^ 2) 2 μ := hp.mul hw2
  have hlast : MemLp (fun z => p z ^ 2 * k z) 2 μ := hp2.mul hk
  have hgrad : MemLp (fun z => 2 * (p z * w z ^ 2) + p z ^ 2 * k z) 2 μ :=
    (hfirst.const_mul 2).add hlast
  let F := hflux.toLp (fun z => p z ^ 2 * w z)
  let G := hgrad.toLp (fun z => 2 * (p z * w z ^ 2) + p z ^ 2 * k z)
  have hspace : ∀ φ φx, EDP079P3SpatialTestPair T L φ φx →
      (∀ t ∈ Set.Icc (0 : ℝ) T, φ (t, 0) = 0) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, φ (t, L) = 0) →
      (∫ z, G z * φ z ∂μ) = -(∫ z, F z * φx z ∂μ) := by
    intro φ φx hφ h0 hL0
    have hi1 : Integrable (fun z => (p z * w z ^ 2) * φ z) μ :=
      hfirst.integrable_mul hφ.memLp
    have hi2 : Integrable (fun z => k z * (p z ^ 2 * φ z)) μ := by
      convert hlast.integrable_mul hφ.memLp using 1
      funext z
      simp only [Pi.mul_apply]
      ring
    have hleft : (∫ z, G z * φ z ∂μ) =
        2 * (∫ z, (p z * w z ^ 2) * φ z ∂μ) +
          ∫ z, k z * (p z ^ 2 * φ z) ∂μ := by
      rw [← integral_const_mul, ← integral_add (hi1.const_mul 2) hi2]
      apply integral_congr_ae
      filter_upwards [hgrad.coeFn_toLp] with z hz
      change G z = _ at hz
      rw [hz]
      ring
    have hright : (∫ z, F z * φx z ∂μ) =
        ∫ z, (p z ^ 2 * w z) * φx z ∂μ :=
      integral_congr_ae (hflux.coeFn_toLp.mul EventuallyEq.rfl)
    rw [hleft, hright]
    exact hidentity φ φx hφ h0 hL0
  have hslices := edp079P4_weak_spatial_zero_test_pair_ae hL hspace
    ψ.phix ψ.phixx ψ.phix_continuousOn ψ.phixx_continuousOn
    (fun x _ => ψ.hasDerivAt_phix x) ψ.phix_zero_left ψ.phix_zero_right
  have hF := Measure.ae_ae_of_ae_prod (μ := edp079P4SpaceMeasure T)
    (ν := edp079P4SpaceMeasure L) hflux.coeFn_toLp
  have hG := Measure.ae_ae_of_ae_prod (μ := edp079P4SpaceMeasure T)
    (ν := edp079P4SpaceMeasure L) hgrad.coeFn_toLp
  filter_upwards [hslices, hF, hG] with t ht htF htG
  have heqF : (∫ x, F (t,x) * ψ.phixx x ∂edp079P4SpaceMeasure L) =
      ∫ x, (p (t,x) ^ 2 * w (t,x)) * ψ.phixx x ∂edp079P4SpaceMeasure L := by
    apply integral_congr_ae
    filter_upwards [htF] with x hx
    rw [hx]
  have heqG : (∫ x, G (t,x) * ψ.phix x ∂edp079P4SpaceMeasure L) =
      ∫ x, (2 * (p (t,x) * w (t,x) ^ 2) + p (t,x) ^ 2 * k (t,x)) * ψ.phix x
        ∂edp079P4SpaceMeasure L := by
    apply integral_congr_ae
    filter_upwards [htG] with x hx
    rw [hx]
  simpa only [heqF, heqG] using ht

#print axioms edp079_cubic_flux_regular_slice_ae

/-- On each regular clamped test, the cubic force is a first-order
pairing with `-(p w² + p² k)` on almost every time slice. -/
theorem edp079_cubic_force_regular_slice_ae {L T : ℝ} (hL : 0 < L)
    (p w k : ℝ × ℝ → ℝ)
    (hp : MemLp p ⊤ (edp079P3SpacetimeMeasure T L))
    (hw2 : MemLp (fun z => w z ^ 2) 2 (edp079P3SpacetimeMeasure T L))
    (hk : MemLp k 2 (edp079P3SpacetimeMeasure T L))
    (hflux : MemLp (fun z => p z ^ 2 * w z) 2 (edp079P3SpacetimeMeasure T L))
    (hidentity : ∀ φ φx, EDP079P3SpatialTestPair T L φ φx →
      (∀ t ∈ Set.Icc (0 : ℝ) T, φ (t, 0) = 0) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, φ (t, L) = 0) →
      2 * (∫ z, (p z * w z ^ 2) * φ z ∂edp079P3SpacetimeMeasure T L) +
        (∫ z, k z * (p z ^ 2 * φ z) ∂edp079P3SpacetimeMeasure T L) =
          -(∫ z, (p z ^ 2 * w z) * φx z ∂edp079P3SpacetimeMeasure T L))
    (ψ : EDP079RegularClampedTest L) :
    ∀ᵐ t ∂edp079P4SpaceMeasure T,
      (∫ x, (p (t,x) * w (t,x) ^ 2) * ψ.phix x ∂edp079P4SpaceMeasure L) +
        (∫ x, (p (t,x) ^ 2 * w (t,x)) * ψ.phixx x ∂edp079P4SpaceMeasure L) =
          -(∫ x, (p (t,x) * w (t,x) ^ 2 + p (t,x) ^ 2 * k (t,x)) *
            ψ.phix x ∂edp079P4SpaceMeasure L) := by
  let μ := edp079P3SpacetimeMeasure T L
  have hp2 : MemLp (fun z => p z ^ 2) ⊤ μ := by
    have h : MemLp (p * p) ⊤ μ := hp.mul hp
    convert h using 1
    funext z
    simp only [Pi.mul_apply, pow_two]
  have hfirst : MemLp (fun z => p z * w z ^ 2) 2 μ := hp.mul hw2
  have hlast : MemLp (fun z => p z ^ 2 * k z) 2 μ := hp2.mul hk
  have hψx : MemLp ψ.phix 2 (edp079P4SpaceMeasure L) :=
    edp079P4_interval_memLp (ψ.phix_continuousOn.mono Set.Icc_subset_uIcc) 2
  have hs := edp079_cubic_flux_regular_slice_ae hL p w k hp hw2 hk hflux hidentity ψ
  filter_upwards [hs, edp079P4_memLp_slices hfirst, edp079P4_memLp_slices hlast] with t ht hf hl
  have hfi : Integrable (fun x => (p (t,x) * w (t,x) ^ 2) * ψ.phix x)
      (edp079P4SpaceMeasure L) := hf.integrable_mul hψx
  have hli : Integrable (fun x => (p (t,x) ^ 2 * k (t,x)) * ψ.phix x)
      (edp079P4SpaceMeasure L) := hl.integrable_mul hψx
  have hgrad :
      (∫ x, (2 * (p (t,x) * w (t,x) ^ 2) + p (t,x) ^ 2 * k (t,x)) * ψ.phix x
        ∂edp079P4SpaceMeasure L) =
        2 * (∫ x, (p (t,x) * w (t,x) ^ 2) * ψ.phix x ∂edp079P4SpaceMeasure L) +
          ∫ x, (p (t,x) ^ 2 * k (t,x)) * ψ.phix x ∂edp079P4SpaceMeasure L := by
    rw [← integral_const_mul, ← integral_add (hfi.const_mul 2) hli]
    apply integral_congr_ae
    filter_upwards [] with x
    ring
  have hsum :
      (∫ x, (p (t,x) * w (t,x) ^ 2 + p (t,x) ^ 2 * k (t,x)) * ψ.phix x
        ∂edp079P4SpaceMeasure L) =
        (∫ x, (p (t,x) * w (t,x) ^ 2) * ψ.phix x ∂edp079P4SpaceMeasure L) +
          ∫ x, (p (t,x) ^ 2 * k (t,x)) * ψ.phix x ∂edp079P4SpaceMeasure L := by
    rw [← integral_add hfi hli]
    apply integral_congr_ae
    filter_upwards [] with x
    ring
  rw [hgrad] at ht
  rw [hsum]
  linarith

#print axioms edp079_cubic_force_regular_slice_ae

/-- Under virial spatial regularity, the physical modal force contains
only value and first-derivative pairings on almost every time slice. -/
theorem edp079P4_modal_force_gradient_reduction_ae
    {L T ρ ν γ ε κ c : ℝ} (hL : 0 < L)
    {Vprime : ℝ → ℝ} {u₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {u p w v q k : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (H : EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime u₀ u₁ u p w v q)
    (hp : MemLp (fun z => p z) ⊤ (edp079P3SpacetimeMeasure T L))
    (hw2 : MemLp (fun z => w z ^ 2) 2 (edp079P3SpacetimeMeasure T L))
    (hgradient : ∀ φ φx, EDP079P3SpatialTestPair T L φ φx →
      (∀ t ∈ Set.Icc (0 : ℝ) T, φ (t, 0) = 0) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, φ (t, L) = 0) →
      (∫ z, k z * φ z ∂edp079P3SpacetimeMeasure T L) =
        -(∫ z, w z * φx z ∂edp079P3SpacetimeMeasure T L))
    (hidentity : ∀ φ φx, EDP079P3SpatialTestPair T L φ φx →
      (∀ t ∈ Set.Icc (0 : ℝ) T, φ (t, 0) = 0) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, φ (t, L) = 0) →
      2 * (∫ z, (p z * w z ^ 2) * φ z ∂edp079P3SpacetimeMeasure T L) +
        (∫ z, k z * (p z ^ 2 * φ z) ∂edp079P3SpacetimeMeasure T L) =
          -(∫ z, (p z ^ 2 * w z) * φx z ∂edp079P3SpacetimeMeasure T L))
    (φ : EDP079RegularClampedTest L) :
    ∀ᵐ t ∂edp079P4SpaceMeasure T,
      edp079P4ModalForce ν γ ε κ c Vprime u p w v q φ t =
        ν * (∫ x, q (t,x) * φ.phix x ∂edp079P4SpaceMeasure L) +
        γ * (∫ x, v (t,x) * φ.phi x ∂edp079P4SpaceMeasure L) -
        ε * (∫ x, k (t,x) * φ.phix x ∂edp079P4SpaceMeasure L) +
        κ * (∫ x, p (t,x) * φ.phi x ∂edp079P4SpaceMeasure L) -
        c * (∫ x, (p (t,x) * w (t,x) ^ 2 + p (t,x) ^ 2 * k (t,x)) *
          φ.phix x ∂edp079P4SpaceMeasure L) -
        (∫ x, Vprime (u (t,x)) * φ.phi x ∂edp079P4SpaceMeasure L) := by
  have hfirst : MemLp (fun z => p z * w z ^ 2) 2 (edp079P3SpacetimeMeasure T L) :=
    hp.mul hw2
  have hcurv := edp079P4_weak_spatial_zero_test_pair_ae hL hgradient
    φ.phix φ.phixx φ.phix_continuousOn φ.phixx_continuousOn
    (fun x _ => φ.hasDerivAt_phix x) φ.phix_zero_left φ.phix_zero_right
  have hcubic := edp079_cubic_force_regular_slice_ae hL p w k hp hw2 (Lp.memLp k)
    H.secondFlux hidentity φ
  have md {b : ℝ → ℝ} (hb : ContinuousOn b (Set.uIcc 0 L)) :
      MemLp b 2 (edp079P4SpaceMeasure L) :=
    edp079P4_interval_memLp (hb.mono Set.Icc_subset_uIcc) 2
  filter_upwards [hcurv, hcubic, edp079P4_memLp_slices (Lp.memLp q),
    edp079P4_memLp_slices (Lp.memLp v), edp079P4_memLp_slices (Lp.memLp w),
    edp079P4_memLp_slices (Lp.memLp p), edp079P4_memLp_slices hfirst,
    edp079P4_memLp_slices H.secondFlux, edp079P4_memLp_slices H.potential] with
    t htcurv htcubic sq sv sw sp sf sg sh
  have hsplit : edp079P4ModalForce ν γ ε κ c Vprime u p w v q φ t =
      ν * (∫ x, q (t,x) * φ.phix x ∂edp079P4SpaceMeasure L) +
      γ * (∫ x, v (t,x) * φ.phi x ∂edp079P4SpaceMeasure L) +
      ε * (∫ x, w (t,x) * φ.phixx x ∂edp079P4SpaceMeasure L) +
      κ * (∫ x, p (t,x) * φ.phi x ∂edp079P4SpaceMeasure L) +
      (c * (∫ x, p (t,x) * w (t,x) ^ 2 * φ.phix x ∂edp079P4SpaceMeasure L) +
        c * (∫ x, p (t,x) ^ 2 * w (t,x) * φ.phixx x ∂edp079P4SpaceMeasure L) -
        ∫ x, Vprime (u (t,x)) * φ.phi x ∂edp079P4SpaceMeasure L) := by
    unfold edp079P4ModalForce
    exact edp079P4_integral_rest ν γ ε κ c
      (sq.integrable_mul (md φ.phix_continuousOn))
      (sv.integrable_mul (md φ.phi_continuousOn))
      (sw.integrable_mul (md φ.phixx_continuousOn))
      (sp.integrable_mul (md φ.phi_continuousOn))
      (sf.integrable_mul (md φ.phix_continuousOn))
      (sg.integrable_mul (md φ.phixx_continuousOn))
      (sh.integrable_mul (md φ.phi_continuousOn))
  rw [hsplit, htcurv]
  have hc := congrArg (fun x : ℝ => c * x) htcubic
  linarith

#print axioms edp079P4_modal_force_gradient_reduction_ae

/-- The physical modal force extends to every completed `H¹₀` gradient
on one common full-measure set, including the velocity gradient. -/
theorem edp079P4_dual_force_variable_test_ae
    {L T ρ ν γ ε κ c : ℝ} (hL : 0 < L)
    {Vprime : ℝ → ℝ} {u₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {u p w v q k : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (H : EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime u₀ u₁ u p w v q)
    (F : ℝ → edp079H1GradientCompletion hL)
    (hmodal : ∀ φ : EDP079RegularClampedTest L,
      ∀ᵐ t ∂edp079P4SpaceMeasure T,
        ⟪F t, edp079H1GradientOfRegular hL φ⟫_ℝ =
          -edp079P4ModalForce ν γ ε κ c Vprime u p w v q φ t)
    (hp : MemLp (fun z => p z) ⊤ (edp079P3SpacetimeMeasure T L))
    (hw2 : MemLp (fun z => w z ^ 2) 2 (edp079P3SpacetimeMeasure T L))
    (hgradient : ∀ φ φx, EDP079P3SpatialTestPair T L φ φx →
      (∀ t ∈ Set.Icc (0 : ℝ) T, φ (t, 0) = 0) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, φ (t, L) = 0) →
      (∫ z, k z * φ z ∂edp079P3SpacetimeMeasure T L) =
        -(∫ z, w z * φx z ∂edp079P3SpacetimeMeasure T L))
    (hidentity : ∀ φ φx, EDP079P3SpatialTestPair T L φ φx →
      (∀ t ∈ Set.Icc (0 : ℝ) T, φ (t, 0) = 0) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, φ (t, L) = 0) →
      2 * (∫ z, (p z * w z ^ 2) * φ z ∂edp079P3SpacetimeMeasure T L) +
        (∫ z, k z * (p z ^ 2 * φ z) ∂edp079P3SpacetimeMeasure T L) =
          -(∫ z, (p z ^ 2 * w z) * φx z ∂edp079P3SpacetimeMeasure T L)) :
    ∃ (A B : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L)),
      (∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ g : edp079H1GradientCompletion hL,
        ⟪F t, g⟫_ℝ =
          ⟪A t, (g : Lp ℝ 2 (edp079P4SpaceMeasure L))⟫_ℝ +
            ⟪B t, edp079H1GradientToValue hL g⟫_ℝ) ∧
      ∀ᵐ t ∂edp079P4SpaceMeasure T,
        ∃ (hA : MemLp (fun x => -(ν * q (t,x) - ε * k (t,x) -
            c * (p (t,x) * w (t,x) ^ 2 + p (t,x) ^ 2 * k (t,x))))
              2 (edp079P4SpaceMeasure L))
          (hB : MemLp (fun x => -(γ * v (t,x) + κ * p (t,x) - Vprime (u (t,x))))
              2 (edp079P4SpaceMeasure L)),
          A t = hA.toLp _ ∧ B t = hB.toLp _ := by
  classical
  let μ := edp079P3SpacetimeMeasure T L
  let Afield : ℝ × ℝ → ℝ := fun z =>
    -(ν * q z - ε * k z - c * (p z * w z ^ 2 + p z ^ 2 * k z))
  let Bfield : ℝ × ℝ → ℝ := fun z => -(γ * v z + κ * p z - Vprime (u z))
  have hp2 : MemLp (fun z => p z ^ 2) ⊤ μ := by
    have h : MemLp ((p : ℝ × ℝ → ℝ) * (p : ℝ × ℝ → ℝ)) ⊤ μ := hp.mul hp
    convert h using 1
    funext z
    simp only [Pi.mul_apply, pow_two]
  have hfirst : MemLp (fun z => p z * w z ^ 2) 2 μ := hp.mul hw2
  have hlast : MemLp (fun z => p z ^ 2 * k z) 2 μ := hp2.mul (Lp.memLp k)
  have hnonlin : MemLp (fun z => p z * w z ^ 2 + p z ^ 2 * k z) 2 μ :=
    hfirst.add hlast
  have hA : MemLp Afield 2 μ :=
    (((Lp.memLp q).const_mul ν).sub ((Lp.memLp k).const_mul ε) |>.sub
      (hnonlin.const_mul c)).neg
  have hB : MemLp Bfield 2 μ :=
    (((Lp.memLp v).const_mul γ).add ((Lp.memLp p).const_mul κ) |>.sub H.potential).neg
  let A : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L) := fun t =>
    if h : MemLp (fun x => Afield (t,x)) 2 (edp079P4SpaceMeasure L) then h.toLp _ else 0
  let B : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L) := fun t =>
    if h : MemLp (fun x => Bfield (t,x)) 2 (edp079P4SpaceMeasure L) then h.toLp _ else 0
  have hslices : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ (hAt : MemLp (fun x => Afield (t,x)) 2 (edp079P4SpaceMeasure L))
        (hBt : MemLp (fun x => Bfield (t,x)) 2 (edp079P4SpaceMeasure L)),
        A t = hAt.toLp _ ∧ B t = hBt.toLp _ := by
    filter_upwards [edp079P4_memLp_slices hA, edp079P4_memLp_slices hB] with t hAt hBt
    exact ⟨hAt, hBt, by simp [A, hAt], by simp [B, hBt]⟩
  refine ⟨A, B, ?_, ?_⟩
  · apply edp079H1_regular_pairing_extends_ae hL F A B
    intro φ
    have hred := edp079P4_modal_force_gradient_reduction_ae hL H hp hw2 hgradient hidentity φ
    have md {b : ℝ → ℝ} (hb : ContinuousOn b (Set.uIcc 0 L)) :
        MemLp b 2 (edp079P4SpaceMeasure L) :=
      edp079P4_interval_memLp (hb.mono Set.Icc_subset_uIcc) 2
    filter_upwards [hmodal φ, hred, hslices, edp079P4_memLp_slices (Lp.memLp q),
      edp079P4_memLp_slices (Lp.memLp k), edp079P4_memLp_slices hnonlin,
      edp079P4_memLp_slices (Lp.memLp v), edp079P4_memLp_slices (Lp.memLp p),
      edp079P4_memLp_slices H.potential] with t ht hr hAB hq hk hn hv hp' hpot
    obtain ⟨hAt, hBt, hAt_eq, hBt_eq⟩ := hAB
    have hgrad : ((edp079H1GradientOfRegular hL φ :
        edp079H1GradientCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) =
          edp079H02SlopeLp hL φ := by
      unfold edp079H1GradientOfRegular
      exact edp079H02_regular_curvatureCompletionToSlopeLp hL φ
    have hpairA : ⟪A t, (edp079H1GradientOfRegular hL φ :
        Lp ℝ 2 (edp079P4SpaceMeasure L))⟫_ℝ =
          ∫ x, Afield (t,x) * φ.phix x ∂edp079P4SpaceMeasure L := by
      rw [hAt_eq, hgrad, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hAt.coeFn_toLp, (edp079H02SlopeMemLp hL φ).coeFn_toLp] with x hx hy
      change edp079H02SlopeLp hL φ x = φ.phix x at hy
      simp only [hx, hy, Real.inner_apply]
    have hpairB : ⟪B t, edp079H1GradientToValue hL
        (edp079H1GradientOfRegular hL φ)⟫_ℝ =
          ∫ x, Bfield (t,x) * φ.phi x ∂edp079P4SpaceMeasure L := by
      rw [hBt_eq, edp079H1_gradientToValue_regular, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hBt.coeFn_toLp, (edp079H02ValueMemLp hL φ).coeFn_toLp] with x hx hy
      change edp079H02ValueLp hL φ x = φ.phi x at hy
      simp only [hx, hy, Real.inner_apply]
    have hqi : Integrable (fun x => q (t,x) * φ.phix x) (edp079P4SpaceMeasure L) :=
      hq.integrable_mul (md φ.phix_continuousOn)
    have hki : Integrable (fun x => k (t,x) * φ.phix x) (edp079P4SpaceMeasure L) :=
      hk.integrable_mul (md φ.phix_continuousOn)
    have hni : Integrable (fun x =>
        (p (t,x) * w (t,x) ^ 2 + p (t,x) ^ 2 * k (t,x)) * φ.phix x)
        (edp079P4SpaceMeasure L) := hn.integrable_mul (md φ.phix_continuousOn)
    have hvi : Integrable (fun x => v (t,x) * φ.phi x) (edp079P4SpaceMeasure L) :=
      hv.integrable_mul (md φ.phi_continuousOn)
    have hpi : Integrable (fun x => p (t,x) * φ.phi x) (edp079P4SpaceMeasure L) :=
      hp'.integrable_mul (md φ.phi_continuousOn)
    have hpot_i : Integrable (fun x => Vprime (u (t,x)) * φ.phi x)
        (edp079P4SpaceMeasure L) := hpot.integrable_mul (md φ.phi_continuousOn)
    have hAeq : (∫ x, Afield (t,x) * φ.phix x ∂edp079P4SpaceMeasure L) =
        -(ν * (∫ x, q (t,x) * φ.phix x ∂edp079P4SpaceMeasure L) -
          ε * (∫ x, k (t,x) * φ.phix x ∂edp079P4SpaceMeasure L) -
          c * (∫ x, (p (t,x) * w (t,x) ^ 2 + p (t,x) ^ 2 * k (t,x)) * φ.phix x
            ∂edp079P4SpaceMeasure L)) := by
      have heq : (fun x => Afield (t,x) * φ.phix x) =
          fun x => -((ν * (q (t,x) * φ.phix x) - ε * (k (t,x) * φ.phix x)) -
            c * ((p (t,x) * w (t,x) ^ 2 + p (t,x) ^ 2 * k (t,x)) * φ.phix x)) := by
        funext x
        dsimp [Afield]
        ring
      have hsub1 := integral_sub ((hqi.const_mul ν).sub (hki.const_mul ε)) (hni.const_mul c)
      have hsub2 := integral_sub (hqi.const_mul ν) (hki.const_mul ε)
      simp only [Pi.sub_apply, integral_const_mul] at hsub1 hsub2
      rw [heq, integral_neg, hsub1, hsub2]
    have hBeq : (∫ x, Bfield (t,x) * φ.phi x ∂edp079P4SpaceMeasure L) =
        -(γ * (∫ x, v (t,x) * φ.phi x ∂edp079P4SpaceMeasure L) +
          κ * (∫ x, p (t,x) * φ.phi x ∂edp079P4SpaceMeasure L) -
          ∫ x, Vprime (u (t,x)) * φ.phi x ∂edp079P4SpaceMeasure L) := by
      have heq : (fun x => Bfield (t,x) * φ.phi x) =
          fun x => -((γ * (v (t,x) * φ.phi x) + κ * (p (t,x) * φ.phi x)) -
            Vprime (u (t,x)) * φ.phi x) := by
        funext x
        dsimp [Bfield]
        ring
      have hsub := integral_sub ((hvi.const_mul γ).add (hpi.const_mul κ)) hpot_i
      have hadd := integral_add (hvi.const_mul γ) (hpi.const_mul κ)
      simp only [Pi.add_apply, integral_const_mul] at hsub hadd
      rw [heq, integral_neg, hsub, hadd]
    rw [ht, hr, hpairA, hpairB, hAeq, hBeq]
    ring
  · exact hslices

#print axioms edp079P4_dual_force_variable_test_ae

/-- A lift of the physical velocity has the physical weak gradient, with
the same mass scaling as its value. -/
theorem edp079P4_velocity_lift_gradient_ae {L T ρ : ℝ} (hL : 0 < L)
    (v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hspace : EDP079P3WeakSpatialDerivative T L v q)
    (g : ℝ → edp079H1GradientCompletion hL)
    (U : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hg : ∀ᵐ t ∂edp079P4SpaceMeasure T, edp079H1GradientToValue hL (g t) = U t)
    (hU : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ hv : MemLp (fun x => v (t,x)) 2 (edp079P4SpaceMeasure L),
        U t = ρ • hv.toLp _) :
    ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ (hq : MemLp (fun x => q (t,x)) 2 (edp079P4SpaceMeasure L))
        (hv : MemLp (fun x => v (t,x)) 2 (edp079P4SpaceMeasure L)),
        (g t : Lp ℝ 2 (edp079P4SpaceMeasure L)) = ρ • hq.toLp _ ∧
        edp079H1GradientToValue hL (g t) = ρ • hv.toLp _ := by
  filter_upwards [hg, hU, edp079P4_weak_spatial_gradient_slices_ae hL v q hspace] with
    t hgt hUt hslice
  obtain ⟨hv', hUt⟩ := hUt
  obtain ⟨hv, hq, z, hz, hzvalue⟩ := hslice
  have hgz : g t = ρ • z := by
    apply edp079H1_gradientToValue_injective hL
    rw [hgt, hUt, map_smul, hzvalue]
  refine ⟨hq, hv', ?_, hgt.trans hUt⟩
  rw [hgz]
  change ρ • (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) = _
  rw [hz]

#print axioms edp079P4_velocity_lift_gradient_ae

/-- The measurable kinetic lift yields a measurable physical velocity
gradient in the spatial `L²` pivot when the mass is nonzero. -/
theorem edp079P4_velocity_gradient_measurable_lift {L T ρ : ℝ} (hL : 0 < L)
    (hρ : ρ ≠ 0) (v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hspace : EDP079P3WeakSpatialDerivative T L v q)
    (g : ℝ → edp079H1GradientCompletion hL)
    (hg : MemLp g 2 (edp079P4SpaceMeasure T))
    (U : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hgU : ∀ᵐ t ∂edp079P4SpaceMeasure T, edp079H1GradientToValue hL (g t) = U t)
    (hU : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ hv : MemLp (fun x => v (t,x)) 2 (edp079P4SpaceMeasure L),
        U t = ρ • hv.toLp _) :
    ∃ Q : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L),
      MemLp Q 2 (edp079P4SpaceMeasure T) ∧
      ∀ᵐ t ∂edp079P4SpaceMeasure T,
        ∃ hqt : MemLp (fun x => q (t,x)) 2 (edp079P4SpaceMeasure L),
          Q t = hqt.toLp _ := by
  let Q : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L) := fun t =>
    ρ⁻¹ • (g t : Lp ℝ 2 (edp079P4SpaceMeasure L))
  have hg' : MemLp (fun t => (g t : Lp ℝ 2 (edp079P4SpaceMeasure L)))
      2 (edp079P4SpaceMeasure T) := by
    have h := (edp079H1GradientCompletion hL).subtypeL.comp_memLp (hg.toLp g)
    apply (memLp_congr_ae ?_).mp h
    filter_upwards [hg.coeFn_toLp] with t ht
    change (↑((hg.toLp g) t) : Lp ℝ 2 (edp079P4SpaceMeasure L)) = _
    rw [ht]
  refine ⟨Q, hg'.const_smul ρ⁻¹, ?_⟩
  filter_upwards [edp079P4_velocity_lift_gradient_ae hL v q hspace g U hgU hU] with t ht
  obtain ⟨hqt, _, hgrad, _⟩ := ht
  refine ⟨hqt, ?_⟩
  change ρ⁻¹ • (g t : Lp ℝ 2 (edp079P4SpaceMeasure L)) = _
  rw [hgrad, smul_smul, inv_mul_cancel₀ hρ, one_smul]

#print axioms edp079P4_velocity_gradient_measurable_lift

/-- The extended dual-force identity evaluates on a lifted physical
velocity and its gradient, with the mass scaling kept explicit. -/
theorem edp079P4_dual_force_velocity_work_ae
    {L T ρ ν γ ε κ c : ℝ} (hL : 0 < L)
    {Vprime : ℝ → ℝ} {u p w v q k : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (F g : ℝ → edp079H1GradientCompletion hL)
    (A B : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hpair : ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ z : edp079H1GradientCompletion hL,
      ⟪F t, z⟫_ℝ = ⟪A t, (z : Lp ℝ 2 (edp079P4SpaceMeasure L))⟫_ℝ +
        ⟪B t, edp079H1GradientToValue hL z⟫_ℝ)
    (hrep : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ (hA : MemLp (fun x => -(ν * q (t,x) - ε * k (t,x) -
          c * (p (t,x) * w (t,x) ^ 2 + p (t,x) ^ 2 * k (t,x))))
            2 (edp079P4SpaceMeasure L))
        (hB : MemLp (fun x => -(γ * v (t,x) + κ * p (t,x) - Vprime (u (t,x))))
            2 (edp079P4SpaceMeasure L)),
        A t = hA.toLp _ ∧ B t = hB.toLp _)
    (hspace : EDP079P3WeakSpatialDerivative T L v q)
    (U : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hgU : ∀ᵐ t ∂edp079P4SpaceMeasure T, edp079H1GradientToValue hL (g t) = U t)
    (hU : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ hv : MemLp (fun x => v (t,x)) 2 (edp079P4SpaceMeasure L),
        U t = ρ • hv.toLp _) :
    ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ⟪F t, g t⟫_ℝ =
        ρ * ((∫ x, (-(ν * q (t,x) - ε * k (t,x) -
          c * (p (t,x) * w (t,x) ^ 2 + p (t,x) ^ 2 * k (t,x)))) * q (t,x)
          ∂edp079P4SpaceMeasure L) +
          ∫ x, (-(γ * v (t,x) + κ * p (t,x) - Vprime (u (t,x)))) * v (t,x)
            ∂edp079P4SpaceMeasure L) := by
  filter_upwards [hpair, hrep,
    edp079P4_velocity_lift_gradient_ae hL v q hspace g U hgU hU] with t hp ht hg
  obtain ⟨hA, hB, hAt, hBt⟩ := ht
  obtain ⟨hq, hv, hqg, hvg⟩ := hg
  have hpA : ⟪A t, (g t : Lp ℝ 2 (edp079P4SpaceMeasure L))⟫_ℝ =
      ρ * (∫ x, (-(ν * q (t,x) - ε * k (t,x) -
        c * (p (t,x) * w (t,x) ^ 2 + p (t,x) ^ 2 * k (t,x)))) * q (t,x)
        ∂edp079P4SpaceMeasure L) := by
    rw [hAt, hqg, real_inner_smul_right, L2.inner_def]
    congr 1
    apply integral_congr_ae
    filter_upwards [hA.coeFn_toLp, hq.coeFn_toLp] with x hx hy
    simp only [hx, hy, Real.inner_apply]
  have hpB : ⟪B t, edp079H1GradientToValue hL (g t)⟫_ℝ =
      ρ * (∫ x, (-(γ * v (t,x) + κ * p (t,x) - Vprime (u (t,x)))) * v (t,x)
        ∂edp079P4SpaceMeasure L) := by
    rw [hBt, hvg, real_inner_smul_right, L2.inner_def]
    congr 1
    apply integral_congr_ae
    filter_upwards [hB.coeFn_toLp, hv.coeFn_toLp] with x hx hy
    simp only [hx, hy, Real.inner_apply]
  rw [hp (g t), hpA, hpB]
  ring

#print axioms edp079P4_dual_force_velocity_work_ae

/-- An almost-everywhere expression for the dual work can be inserted in
the kinetic balance at every time, including the endpoints. -/
theorem edp079P4_kinetic_balance_of_velocity_work {L T ρ : ℝ} (hL : 0 < L)
    (F g : ℝ → edp079H1GradientCompletion hL)
    (U : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)) (W : ℝ → ℝ)
    (hwork : ∀ᵐ t ∂edp079P4SpaceMeasure T, ⟪F t, g t⟫_ℝ = ρ * W t)
    (hchain : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖U t‖ ^ 2 - ρ ^ 2 * ‖u₁‖ ^ 2 = 2 * ∫ r in (0 : ℝ)..t, ⟪F r, g r⟫_ℝ)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ‖U t‖ ^ 2 - ρ ^ 2 * ‖u₁‖ ^ 2 = 2 * ∫ r in (0 : ℝ)..t, ρ * W r := by
  have hsub : Set.Ioc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T := by
    intro r hr
    exact ⟨hr.1.le, hr.2.trans ht.2⟩
  have hμ : volume.restrict (Set.Ioc (0 : ℝ) t) ≤ edp079P4SpaceMeasure T :=
    Measure.restrict_mono_set volume hsub
  have heq : (∫ r in (0 : ℝ)..t, ⟪F r, g r⟫_ℝ) =
      ∫ r in (0 : ℝ)..t, ρ * W r := by
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    exact integral_congr_ae (ae_mono hμ hwork)
  rw [← heq]
  exact hchain t ht

#print axioms edp079P4_kinetic_balance_of_velocity_work

/-- Every fixed spatial `L²` moment of the weak slope has an absolutely
continuous representative whose derivative is the corresponding velocity
gradient moment. No strong phase regularity is assumed. -/
theorem edp079P4_slope_moment_time_trace {L T : ℝ} (hT : 0 < T)
    (p q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (htime : EDP079P4TimeDerivative T L p q)
    (b : ℝ → ℝ) (hb : MemLp b 2 (edp079P4SpaceMeasure L)) :
    ∃ M : ℝ → ℝ, Continuous M ∧ AbsolutelyContinuousOnInterval M 0 T ∧
      M =ᵐ[edp079P4SpaceMeasure T]
        (fun t => ∫ x, p (t,x) * b x ∂edp079P4SpaceMeasure L) ∧
      ∀ᵐ t, t ∈ Set.Icc (0 : ℝ) T →
        HasDerivAt M (∫ x, q (t,x) * b x ∂edp079P4SpaceMeasure L) t := by
  let μ := edp079P4SpaceMeasure T
  let mp : ℝ → ℝ := fun t => ∫ x, p (t,x) * b x ∂edp079P4SpaceMeasure L
  let mq : ℝ → ℝ := fun t => ∫ x, q (t,x) * b x ∂edp079P4SpaceMeasure L
  have hp := edp079P7_moment_memLp (Lp.memLp p) hb
  have hq := edp079P7_moment_memLp (Lp.memLp q) hb
  let P := hp.toLp mp
  let Q := hq.toLp mq
  have pair (f : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
      (g : ℝ → ℝ) (hg : MemLp g 2 μ) :
      (∫ z, f z * (g z.1 * b z.2) ∂edp079P3SpacetimeMeasure T L) =
        ∫ t, (∫ x, f (t,x) * b x ∂edp079P4SpaceMeasure L) * g t ∂μ := by
    change (∫ z, f z * (g z.1 * b z.2)
        ∂(edp079P4SpaceMeasure T).prod (edp079P4SpaceMeasure L)) = _
    rw [integral_prod (fun z => f z * (g z.1 * b z.2))
      ((Lp.memLp f).integrable_mul (edp079P7_tensor_memLp hb hg))]
    congr 1
    funext t
    simp only [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [] with x
    ring
  have hdist : EDP079DistributionalDerivative P Q := by
    intro φ hφ hs
    have hφ0 : φ 0 = 0 := image_eq_zero_of_notMem_tsupport (by
      intro ht
      exact (lt_irrefl (0 : ℝ)) (hs ht).1)
    have hφT : φ T = 0 := image_eq_zero_of_notMem_tsupport (by
      intro ht
      exact (lt_irrefl T) (hs ht).2)
    have hmφ : MemLp φ 2 μ :=
      edp079P4_interval_memLp hφ.continuous.continuousOn 2
    have hmφ' : MemLp (deriv φ) 2 μ :=
      edp079P4_interval_memLp (hφ.continuous_deriv (by simp)).continuousOn 2
    let ζ : ℝ × ℝ → ℝ := fun z => φ z.1 * b z.2
    let ζt : ℝ × ℝ → ℝ := fun z => deriv φ z.1 * b z.2
    have hζ : EDP079P4TimeTestPair T L ζ ζt := by
      refine ⟨edp079P7_tensor_memLp hb hmφ, edp079P7_tensor_memLp hb hmφ',
        ?_, ?_, ?_, ?_, ?_⟩
      · simp [ζ, hφ0]
      · intro x hx
        change ContinuousOn (fun t => φ t * b x) (Set.Icc 0 T)
        exact hφ.continuous.continuousOn.mul continuousOn_const
      · intro x hx
        change ContinuousOn (fun t => deriv φ t * b x) (Set.Icc 0 T)
        exact (hφ.continuous_deriv (by simp)).continuousOn.mul continuousOn_const
      · intro x hx t ht
        exact (hφ.differentiable (by simp) t).hasDerivAt.mul_const (b x)
      · intro x hx
        simp [ζ, hφT]
    have h := htime ζ ζt hζ (by intro x hx; simp [ζ, hφ0])
    rw [pair q φ hmφ, pair p (deriv φ) hmφ'] at h
    have hs0 : Function.support φ ⊆ Set.Ioc (0 : ℝ) T :=
      (subset_closure : Function.support φ ⊆ tsupport φ).trans (hs.trans Set.Ioo_subset_Ioc_self)
    have hs1 : Function.support (deriv φ) ⊆ Set.Ioc (0 : ℝ) T :=
      support_deriv_subset.trans (hs.trans Set.Ioo_subset_Ioc_self)
    have integral (a d : ℝ → ℝ) (hd : Function.support d ⊆ Set.Ioc (0 : ℝ) T) :
        (∫ t, a t * d t ∂μ) = ∫ t, a t * d t := by
      change (∫ t, a t * d t ∂volume.restrict (Set.Icc (0 : ℝ) T)) = _
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le]
      exact intervalIntegral.integral_eq_integral_of_support_subset
        ((Function.support_mul_subset_right a d).trans hd)
    have hP : (∫ t, P t * deriv φ t) = ∫ t, mp t * deriv φ t := by
      rw [← integral _ _ hs1, ← integral _ _ hs1]
      exact integral_congr_ae (hp.coeFn_toLp.mul EventuallyEq.rfl)
    have hQ : (∫ t, Q t * φ t) = ∫ t, mq t * φ t := by
      rw [← integral _ _ hs0, ← integral _ _ hs0]
      exact integral_congr_ae (hq.coeFn_toLp.mul EventuallyEq.rfl)
    rw [hP, hQ, ← integral _ _ hs1, ← integral _ _ hs0]
    change (∫ t, mq t * φ t ∂μ) + (∫ t, mp t * deriv φ t ∂μ) = 0 at h
    linarith
  obtain ⟨M, hMc, hMac, hMeq, hMder⟩ :=
    edp079P9_Lp_distributional_derivative_representative hT P Q hdist
  refine ⟨M, hMc, hMac, hMeq.trans hp.coeFn_toLp, ?_⟩
  have hQ := (ae_restrict_iff' measurableSet_Icc).1 hq.coeFn_toLp
  filter_upwards [hMder, hQ] with t ht htQ hmem
  have heq : Q t = mq t := htQ hmem
  change HasDerivAt M (mq t) t
  rw [← heq]
  exact ht hmem

#print axioms edp079P4_slope_moment_time_trace

/-- The weak slope moment satisfies the exact integral balance between
arbitrary times of the closed interval. -/
theorem edp079P4_slope_moment_time_balance {L T : ℝ} (hT : 0 < T)
    (p q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (htime : EDP079P4TimeDerivative T L p q)
    (b : ℝ → ℝ) (hb : MemLp b 2 (edp079P4SpaceMeasure L)) :
    ∃ M : ℝ → ℝ, Continuous M ∧ AbsolutelyContinuousOnInterval M 0 T ∧
      M =ᵐ[edp079P4SpaceMeasure T]
        (fun t => ∫ x, p (t,x) * b x ∂edp079P4SpaceMeasure L) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T,
        M t - M s =
          ∫ r in s..t, ∫ x, q (r,x) * b x ∂edp079P4SpaceMeasure L := by
  obtain ⟨M, hMc, hMac, hMeq, hMder⟩ :=
    edp079P4_slope_moment_time_trace hT p q htime b hb
  refine ⟨M, hMc, hMac, hMeq, ?_⟩
  intro s hs t ht
  have hsub : Set.uIcc s t ⊆ Set.uIcc (0 : ℝ) T := by
    rw [Set.uIcc_of_le hT.le]
    intro r hr
    have hr' : r ∈ Set.Icc (min s t) (max s t) := hr
    exact ⟨(le_min hs.1 ht.1).trans hr'.1, hr'.2.trans (max_le hs.2 ht.2)⟩
  have h := (hMac.mono hsub).integral_deriv_eq_sub
  have heq : (∫ r in s..t, deriv M r) =
      ∫ r in s..t, ∫ x, q (r,x) * b x ∂edp079P4SpaceMeasure L := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hMder] with r hr hrI
    apply (hr ?_).deriv
    have := hsub (Set.uIoc_subset_uIcc hrI)
    simpa only [Set.uIcc_of_le hT.le] using this
  exact h.symm.trans heq

#print axioms edp079P4_slope_moment_time_balance

/-- A measurable `L²` lift of the velocity gradient turns the weak slope
identity into a continuous `L²`-valued time primitive. -/
theorem edp079P4_slope_L2_time_trace {L T : ℝ} (hT : 0 < T)
    (p q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (htime : EDP079P4TimeDerivative T L p q)
    (Q : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hQ : MemLp Q 2 (edp079P4SpaceMeasure T))
    (hQslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ hqt : MemLp (fun x => q (t,x)) 2 (edp079P4SpaceMeasure L),
        Q t = hqt.toLp _) :
    ∃ P : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L),
      Continuous P ∧ AbsolutelyContinuousOnInterval P 0 T ∧
      (∀ᵐ t ∂edp079P4SpaceMeasure T,
        ∃ hpt : MemLp (fun x => p (t,x)) 2 (edp079P4SpaceMeasure L),
          P t = hpt.toLp _) ∧
      (∀ s t, P t - P s =
        ∫ r in s..t, (Set.Icc (0 : ℝ) T).indicator Q r) ∧
      ∀ᵐ t, t ∈ Set.Icc (0 : ℝ) T → HasDerivAt P (Q t) t := by
  classical
  let H := Lp ℝ 2 (edp079P4SpaceMeasure L)
  let μ := edp079P4SpaceMeasure T
  let A : ℝ → H := (Set.Icc (0 : ℝ) T).indicator Q
  have hA : Integrable A volume := by
    have h : Integrable Q μ := memLp_one_iff_integrable.mp (hQ.mono_exponent (by norm_num))
    change IntegrableOn Q (Set.Icc (0 : ℝ) T) volume at h
    exact h.integrable_indicator measurableSet_Icc
  let I : ℝ → H := fun t => ∫ r in (0 : ℝ)..t, A r
  have hIc : Continuous I := hA.continuous_primitive 0
  have hqpair (z : H) :
      ∀ᵐ t ∂μ, ⟪Q t, z⟫_ℝ =
        ∫ x, q (t,x) * z x ∂edp079P4SpaceMeasure L := by
    filter_upwards [hQslice] with t ht
    obtain ⟨hq, hqt⟩ := ht
    rw [hqt, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hq.coeFn_toLp] with x hx
    simp only [hx, Real.inner_apply]
  have hIpair (s t : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) T)
      (ht : t ∈ Set.Icc (0 : ℝ) T) (z : H) :
      ⟪I t - I s, z⟫_ℝ =
        ∫ r in s..t, ∫ x, q (r,x) * z x ∂edp079P4SpaceMeasure L := by
    have hsub : Set.uIcc s t ⊆ Set.Icc (0 : ℝ) T := by
      intro r hr
      have hr' : r ∈ Set.Icc (min s t) (max s t) := hr
      exact ⟨(le_min hs.1 ht.1).trans hr'.1, hr'.2.trans (max_le hs.2 ht.2)⟩
    have hI : I t - I s = ∫ r in s..t, A r := by
      dsimp [I]
      have hi := intervalIntegral.integral_add_adjacent_intervals
        (hA.intervalIntegrable (a := 0) (b := s)) (hA.intervalIntegrable (a := s) (b := t))
      rw [← hi]
      abel
    rw [hI]
    have hlin := (innerSL ℝ z).intervalIntegral_comp_comm
      (hA.intervalIntegrable (a := s) (b := t))
    change (∫ r in s..t, ⟪z, A r⟫_ℝ) = ⟪z, ∫ r in s..t, A r⟫_ℝ at hlin
    rw [real_inner_comm, ← hlin]
    apply intervalIntegral.integral_congr_ae
    have hp := (ae_restrict_iff' measurableSet_Icc).1 (hqpair z)
    filter_upwards [hp] with r hr hrI
    have hr' := hsub (Set.uIoc_subset_uIcc hrI)
    simpa [A, hr', real_inner_comm] using hr hr'
  let d : ℕ → H := TopologicalSpace.denseSeq H
  let M (n : ℕ) : ℝ → ℝ :=
    Classical.choose (edp079P4_slope_moment_time_balance hT p q htime (d n) (Lp.memLp (d n)))
  have Mspec (n : ℕ) :
      Continuous (M n) ∧ AbsolutelyContinuousOnInterval (M n) 0 T ∧
      M n =ᵐ[μ] (fun t => ∫ x, p (t,x) * d n x ∂edp079P4SpaceMeasure L) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T,
        M n t - M n s =
          ∫ r in s..t, ∫ x, q (r,x) * d n x ∂edp079P4SpaceMeasure L :=
    Classical.choose_spec
      (edp079P4_slope_moment_time_balance hT p q htime (d n) (Lp.memLp (d n)))
  have hm : μ ≠ 0 := by
    intro hz
    have hp : 0 < μ (Set.Icc (0 : ℝ) T) := by
      simp [μ, edp079P4SpaceMeasure, Measure.restrict_apply, Real.volume_Icc, hT]
    have he : μ (Set.Icc (0 : ℝ) T) = 0 := by rw [hz]; simp
    exact (ne_of_gt hp) he
  have : (ae μ).NeBot := ae_neBot.2 hm
  have hgood : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) T ∧
      MemLp (fun x => p (t,x)) 2 (edp079P4SpaceMeasure L) ∧
      ∀ n, M n t = ∫ x, p (t,x) * d n x ∂edp079P4SpaceMeasure L :=
    (ae_restrict_mem measurableSet_Icc).and
      ((edp079P4_memLp_slices (Lp.memLp p)).and
        (ae_all_iff.2 fun n => (Mspec n).2.2.1))
  obtain ⟨t₀, ht₀, hp₀, ht₀M⟩ := hgood.exists
  let P₀ : H := hp₀.toLp (fun x => p (t₀,x))
  let P : ℝ → H := fun t => P₀ + (I t - I t₀)
  have hP : ∀ᵐ t ∂μ,
      ∃ hpt : MemLp (fun x => p (t,x)) 2 (edp079P4SpaceMeasure L),
        P t = hpt.toLp _ := by
    filter_upwards [hgood] with t ht
    obtain ⟨htI, hpt, htM⟩ := ht
    refine ⟨hpt, ?_⟩
    have pair (r : ℝ) (hr : MemLp (fun x => p (r,x)) 2 (edp079P4SpaceMeasure L))
        (z : H) : ⟪hr.toLp (fun x => p (r,x)), z⟫_ℝ =
          ∫ x, p (r,x) * z x ∂edp079P4SpaceMeasure L := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hr.coeFn_toLp] with x hx
      simp only [hx, Real.inner_apply]
    apply ext_inner_right ℝ
    intro z
    have hn (n : ℕ) : ⟪P t, d n⟫_ℝ =
        ⟪hpt.toLp (fun x => p (t,x)), d n⟫_ℝ := by
      have hb := (Mspec n).2.2.2 t₀ ht₀ t htI
      rw [← hIpair t₀ t ht₀ htI (d n), ht₀M n, htM n,
        ← pair t₀ hp₀ (d n), ← pair t hpt (d n)] at hb
      dsimp [P, P₀]
      rw [inner_add_left]
      linarith
    have hcont₁ : Continuous (fun z : H => ⟪P t, z⟫_ℝ) := continuous_const.inner continuous_id
    have hcont₂ : Continuous (fun z : H => ⟪hpt.toLp (fun x => p (t,x)), z⟫_ℝ) :=
      continuous_const.inner continuous_id
    have heq := (TopologicalSpace.denseRange_denseSeq H).equalizer hcont₁ hcont₂ (by
      funext n
      exact hn n)
    exact congrFun heq z
  refine ⟨P, continuous_const.add (hIc.sub continuous_const), ?_, hP, ?_, ?_⟩
  · have hIac := edp079_absoluteContinuous_bochner_primitive
      (hA.intervalIntegrable (a := 0) (b := T))
    exact ((LipschitzWith.const P₀).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hIac.sub ((LipschitzWith.const (I t₀)).lipschitzOnWith.absolutelyContinuousOnInterval))
  · intro s t
    change (P₀ + (I t - I t₀)) - (P₀ + (I s - I t₀)) = ∫ r in s..t, A r
    have hi := intervalIntegral.integral_add_adjacent_intervals
      (hA.intervalIntegrable (a := 0) (b := s)) (hA.intervalIntegrable (a := s) (b := t))
    change I s + (∫ r in s..t, A r) = I t at hi
    rw [← hi]
    abel
  · filter_upwards [hA.intervalIntegrable.ae_hasDerivAt_integral] with t ht htI
    have htU : t ∈ Set.uIcc (0 : ℝ) T := by
      simpa only [Set.uIcc_of_le hT.le] using htI
    have hd := (ht htU 0 (by simp [hT.le])).sub_const (I t₀) |>.const_add P₀
    simpa [P, I, A, htI] using hd

#print axioms edp079P4_slope_L2_time_trace

/-- The weak solution and its kinetic lift provide the strong `L²` time
trace of the slope, with derivative given by the weak velocity gradient. -/
theorem edp079P4_weak_solution_slope_time_trace
    {L T ρ ν γ ε κ c : ℝ} (hL : 0 < L) (hT : 0 < T) (hρ : ρ ≠ 0)
    {Vprime : ℝ → ℝ} {u₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (H : EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime u₀ u₁ u p w v q)
    (g : ℝ → edp079H1GradientCompletion hL)
    (hg : MemLp g 2 (edp079P4SpaceMeasure T))
    (U : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hgU : ∀ᵐ t ∂edp079P4SpaceMeasure T, edp079H1GradientToValue hL (g t) = U t)
    (hU : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ hv : MemLp (fun x => v (t,x)) 2 (edp079P4SpaceMeasure L),
        U t = ρ • hv.toLp _) :
    ∃ (P Q : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L)),
      MemLp Q 2 (edp079P4SpaceMeasure T) ∧ Continuous P ∧
      AbsolutelyContinuousOnInterval P 0 T ∧
      (∀ᵐ t ∂edp079P4SpaceMeasure T,
        ∃ hpt : MemLp (fun x => p (t,x)) 2 (edp079P4SpaceMeasure L),
          P t = hpt.toLp _) ∧
      (∀ᵐ t ∂edp079P4SpaceMeasure T,
        ∃ hqt : MemLp (fun x => q (t,x)) 2 (edp079P4SpaceMeasure L),
          Q t = hqt.toLp _) ∧
      (∀ s t, P t - P s =
        ∫ r in s..t, (Set.Icc (0 : ℝ) T).indicator Q r) ∧
      ∀ᵐ t, t ∈ Set.Icc (0 : ℝ) T → HasDerivAt P (Q t) t := by
  obtain ⟨Q, hQ, hQslice⟩ :=
    edp079P4_velocity_gradient_measurable_lift hL hρ v q H.velocitySpace g hg U hgU hU
  obtain ⟨P, hPc, hPac, hPslice, hprim, hder⟩ :=
    edp079P4_slope_L2_time_trace hT p q H.slopeTime Q hQ hQslice
  exact ⟨P, Q, hQ, hPc, hPac, hPslice, hQslice, hprim, hder⟩

#print axioms edp079P4_weak_solution_slope_time_trace

/-- A bounded set of completed spatial gradients has closed image under
the reconstruction into the spatial `L²` pivot. -/
theorem edp079H1_gradientToValue_image_ball_isClosed {L : ℝ} (hL : 0 < L)
    (R : ℝ) :
    IsClosed {u : Lp ℝ 2 (edp079P4SpaceMeasure L) |
      ∃ g : edp079H1GradientCompletion hL, ‖g‖ ≤ R ∧ edp079H1GradientToValue hL g = u} := by
  rw [← isSeqClosed_iff_isClosed]
  intro p y hp hlim
  choose g hg hpg using hp
  obtain ⟨s, w, hs, hw⟩ := edp079P4_weak_subsequence g hg
  have hR : 0 ≤ R := (norm_nonneg (g 0)).trans (hg 0)
  have hbound : ‖w‖ ≤ R := by
    by_cases hw0 : w = 0
    · simpa [hw0] using hR
    · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hle : ‖w‖ ^ 2 ≤ R * ‖w‖ := by
        have ht : Tendsto (fun n => ⟪g (s n), w⟫_ℝ) atTop (𝓝 (‖w‖ ^ 2)) := by
          simpa only [real_inner_self_eq_norm_sq] using hw w
        apply le_of_tendsto ht
        filter_upwards [] with n
        exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hg (s n)) (norm_nonneg w)))
      nlinarith
  refine ⟨w, hbound, ?_⟩
  apply ext_inner_right ℝ
  intro z
  have hleft := hw ((edp079H1GradientToValue hL).adjoint z)
  have hright : Tendsto (fun n => ⟪p (s n), z⟫_ℝ) atTop (𝓝 ⟪y, z⟫_ℝ) :=
    ((continuous_id.inner continuous_const).tendsto y).comp (hlim.comp hs.tendsto_atTop)
  have heq : ∀ n, ⟪g (s n), (edp079H1GradientToValue hL).adjoint z⟫_ℝ =
      ⟪p (s n), z⟫_ℝ := by
    intro n
    rw [ContinuousLinearMap.adjoint_inner_right, hpg (s n)]
  have h := tendsto_nhds_unique hleft (hright.congr fun n => (heq n).symm)
  rw [← ContinuousLinearMap.adjoint_inner_right]
  exact h

#print axioms edp079H1_gradientToValue_image_ball_isClosed

/-- Uniform curvature bounds extend the `H¹₀` slope representation to
every time, including both endpoints. -/
theorem edp079P4_slope_curvature_trace_all_times {L T : ℝ}
    (hL : 0 < L) (hT : 0 < T) (R : ℝ)
    (p w : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hspace : EDP079P3WeakSpatialDerivative T L p w)
    (P : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L)) (hP : Continuous P)
    (hPslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ hpt : MemLp (fun x => p (t,x)) 2 (edp079P4SpaceMeasure L),
        P t = hpt.toLp _)
    (hbound : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ hwt : MemLp (fun x => w (t,x)) 2 (edp079P4SpaceMeasure L),
        ‖hwt.toLp _‖ ≤ R) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∃ g : edp079H1GradientCompletion hL,
      ‖g‖ ≤ R ∧ edp079H1GradientToValue hL g = P t := by
  let S : Set (Lp ℝ 2 (edp079P4SpaceMeasure L)) :=
    {u | ∃ g : edp079H1GradientCompletion hL, ‖g‖ ≤ R ∧
      edp079H1GradientToValue hL g = u}
  have hclosed : IsClosed (P ⁻¹' S) :=
    (edp079H1_gradientToValue_image_ball_isClosed hL R).preimage hP
  have hae : ∀ᵐ t ∂edp079P4SpaceMeasure T, t ∈ P ⁻¹' S := by
    filter_upwards [hPslice, hbound,
      edp079P4_weak_spatial_gradient_slices_ae hL p w hspace] with t hp hw hs
    obtain ⟨hpt, hptP⟩ := hp
    obtain ⟨hwt, hwtR⟩ := hw
    obtain ⟨_, hw', g, hg, hvalue⟩ := hs
    refine ⟨g, ?_, ?_⟩
    · change ‖(g : Lp ℝ 2 (edp079P4SpaceMeasure L))‖ ≤ R
      rw [hg]
      exact hwtR
    · rw [hvalue, hptP]
  have hsupp : (edp079P4SpaceMeasure T).support ⊆ P ⁻¹' S :=
    Measure.support_subset_of_isClosed hclosed hae
  have hinterior : Set.Ioo (0 : ℝ) T ⊆ P ⁻¹' S := by
    intro t ht
    apply hsupp
    apply (Measure.interior_inter_support (μ := (volume : Measure ℝ))
      (s := Set.Icc (0 : ℝ) T))
    constructor
    · simpa only [interior_Icc] using ht
    · rw [Measure.support_eq_univ]
      exact Set.mem_univ _
  have hsub : Set.Icc (0 : ℝ) T ⊆ P ⁻¹' S := by
    rw [← closure_Ioo (ne_of_lt hT)]
    exact closure_minimal hinterior hclosed
  exact fun t ht => hsub ht

#print axioms edp079P4_slope_curvature_trace_all_times

/-- The uniformly bounded curvature trace is weakly continuous at every
time and agrees with the physical curvature almost everywhere. -/
theorem edp079P4_slope_curvature_weak_trace {L T : ℝ}
    (hL : 0 < L) (hT : 0 < T) (R : ℝ)
    (p w : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hspace : EDP079P3WeakSpatialDerivative T L p w)
    (P : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L)) (hP : Continuous P)
    (hPslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ hpt : MemLp (fun x => p (t,x)) 2 (edp079P4SpaceMeasure L),
        P t = hpt.toLp _)
    (hbound : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ hwt : MemLp (fun x => w (t,x)) 2 (edp079P4SpaceMeasure L),
        ‖hwt.toLp _‖ ≤ R) :
    ∃ W : ℝ → edp079H1GradientCompletion hL,
      (∀ t ∈ Set.Icc (0 : ℝ) T, ‖W t‖ ≤ R ∧ edp079H1GradientToValue hL (W t) = P t) ∧
      (∀ z : edp079H1GradientCompletion hL,
        ContinuousOn (fun t => ⟪W t, z⟫_ℝ) (Set.Icc 0 T)) ∧
      ∀ᵐ t ∂edp079P4SpaceMeasure T,
        ∃ hwt : MemLp (fun x => w (t,x)) 2 (edp079P4SpaceMeasure L),
          (W t : Lp ℝ 2 (edp079P4SpaceMeasure L)) = hwt.toLp _ := by
  classical
  have hall := edp079P4_slope_curvature_trace_all_times hL hT R p w hspace P hP hPslice hbound
  let W : ℝ → edp079H1GradientCompletion hL := fun t =>
    if ht : t ∈ Set.Icc (0 : ℝ) T then Classical.choose (hall t ht) else 0
  have hW (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
      ‖W t‖ ≤ R ∧ edp079H1GradientToValue hL (W t) = P t := by
    dsimp only [W]
    rw [dite_eq_left ht]
    exact Classical.choose_spec (hall t ht)
  have hR : 0 ≤ R := (norm_nonneg (W 0)).trans (hW 0 ⟨le_rfl, hT.le⟩).1
  have hcont (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) :
      ContinuousOn (fun t => ⟪W t, edp079H1GradientForce hL z⟫_ℝ) (Set.Icc 0 T) := by
    apply (hP.inner (continuous_const : Continuous (fun _ : ℝ => z))).continuousOn.congr
    intro t ht
    change ⟪W t, (edp079H1GradientToValue hL).adjoint z⟫_ℝ = ⟪P t, z⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_right, (hW t ht).2]
  refine ⟨W, hW, ?_, ?_⟩
  · intro y
    apply continuousOn_of_uniform_approx_of_continuousOn
    intro V hV
    obtain ⟨ε, hε, hVε⟩ := Metric.uniformity_basis_dist.mem_iff.mp hV
    have hpos : 0 < R + 1 := by linarith
    have hδ : 0 < ε / (R + 1) := div_pos hε hpos
    obtain ⟨y', ⟨z, rfl⟩, hz⟩ :=
      Metric.mem_closure_iff.mp (edp079H1_gradientForce_denseRange hL y) _ hδ
    refine ⟨fun t => ⟪W t, edp079H1GradientForce hL z⟫_ℝ, hcont z, ?_⟩
    intro t ht
    apply hVε
    change dist ⟪W t, y⟫_ℝ ⟪W t, edp079H1GradientForce hL z⟫_ℝ < ε
    have hdist : ‖y - edp079H1GradientForce hL z‖ < ε / (R + 1) := by
      simpa only [dist_eq_norm, norm_sub_rev] using hz
    have hnorm : 0 ≤ ‖y - edp079H1GradientForce hL z‖ := norm_nonneg _
    rw [Real.dist_eq, ← inner_sub_right]
    calc
      _ ≤ ‖W t‖ * ‖y - edp079H1GradientForce hL z‖ := abs_real_inner_le_norm _ _
      _ ≤ R * ‖y - edp079H1GradientForce hL z‖ :=
        mul_le_mul_of_nonneg_right (hW t ht).1 hnorm
      _ ≤ (R + 1) * ‖y - edp079H1GradientForce hL z‖ := by nlinarith
      _ < (R + 1) * (ε / (R + 1)) := mul_lt_mul_of_pos_left hdist hpos
      _ = ε := by field_simp
  · filter_upwards [hPslice, edp079P4_weak_spatial_gradient_slices_ae hL p w hspace,
      ae_restrict_mem measurableSet_Icc] with t hp hs ht
    obtain ⟨hpt, hptP⟩ := hp
    obtain ⟨_, hwt, g, hg, hvalue⟩ := hs
    have heq : W t = g := by
      apply edp079H1_gradientToValue_injective hL
      rw [(hW t ht).2, hptP, hvalue]
    exact ⟨hwt, by rw [heq, hg]⟩

#print axioms edp079P4_slope_curvature_weak_trace

/-- The Galerkin curvature bound supplies the hypothesis of the weak
curvature-trace theorem on the same convergent subsequence. -/
theorem edp079Galerkin_slope_curvature_weak_trace {L T B : ℝ}
    (hL : 0 < L) (hT : 0 < T) (hB : 0 ≤ B)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (s : ℕ → ℕ)
    (p w : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hw : Tendsto (fun n => edp079P3CurvatureLp hL.le family a T (s n))
      atTop (𝓝 w))
    (hU : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXX (family.finite n).toGalerkinFamily (a n) t x) ^ 2) ≤ B)
    (hspace : EDP079P3WeakSpatialDerivative T L p w)
    (P : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L)) (hP : Continuous P)
    (hPslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ hpt : MemLp (fun x => p (t,x)) 2 (edp079P4SpaceMeasure L),
        P t = hpt.toLp _) :
    ∃ W : ℝ → edp079H1GradientCompletion hL,
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        ‖W t‖ ≤ √B ∧ edp079H1GradientToValue hL (W t) = P t) ∧
      (∀ z : edp079H1GradientCompletion hL,
        ContinuousOn (fun t => ⟪W t, z⟫_ℝ) (Set.Icc 0 T)) ∧
      ∀ᵐ t ∂edp079P4SpaceMeasure T,
        ∃ hwt : MemLp (fun x => w (t,x)) 2 (edp079P4SpaceMeasure L),
          (W t : Lp ℝ 2 (edp079P4SpaceMeasure L)) = hwt.toLp _ := by
  have hm (n : ℕ) : MemLp (edp079P3CurvatureField family a (s n))
      2 (edp079P3SpacetimeMeasure T L) :=
    edp079P3CurvatureField_memLp hL.le family a T (s n)
  have hw' : EDP079P4WeakLimit (edp079P3SpacetimeMeasure T L)
      (fun n => edp079P3CurvatureField family a (s n)) w :=
    EDP079P4WeakLimit.of_strong hm hw
  have hslice := hw'.slice_square_bound hm (B := B) (fun n => by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simpa only [edp079P3CurvatureField, edp079P4SpaceMeasure,
      intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc] using hU (s n) t ht)
  apply edp079P4_slope_curvature_weak_trace hL hT (√B) p w hspace P hP hPslice
  filter_upwards [hslice, edp079P4_memLp_slices (Lp.memLp w)] with t ht hwt
  refine ⟨hwt, ?_⟩
  have hn := edp079_memLp_norm_sq_integral hwt
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [hn, Real.sq_sqrt hB]
  exact ht

#print axioms edp079Galerkin_slope_curvature_weak_trace

/-- On one additional subsequence, the curvature gradient and the gradient
of the second cubic flux are identified simultaneously. -/
theorem edp079Galerkin_curvature_and_cubic_flux_gradients_of_virial {L T : ℝ}
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c U V : ℝ} (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    (hs : ∀ j t, t ∈ Set.Icc (0 : ℝ) T → ∀ i : Fin j,
      edp079GalerkinTrajectoryModeResidual (family.finite j).toGalerkinFamily (a j)
        ρ ν γ ε κ c Vprime t i = 0)
    (ha : ∀ j, Continuous (a j).dAcceleration)
    (hU : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXX (family.finite j).toGalerkinFamily (a j) t x) ^ 2) ≤ U)
    (hV : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (family.finite j).toGalerkinFamily (a j) t x) ^ 2) ≤ V)
    (hsmall : 4 * |c| * L * U * edp079VirialA2Constant < ε)
    (s : ℕ → ℕ) (p w : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hp : Tendsto (fun n => edp079P3SlopeLp family a T (s n)) atTop (𝓝 p))
    (hw : Tendsto (fun n => edp079P3CurvatureLp hL.le family a T (s n))
      atTop (𝓝 w)) :
    ∃ (r : ℕ → ℕ) (k : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)),
      StrictMono r ∧
      EDP079P4WeakLimit (edp079P3SpacetimeMeasure T L)
        (fun n => edp079GalerkinThirdDerivativeField family a (s (r n))) k ∧
      MemLp (fun z => p z ^ 2 * w z) 2 (edp079P3SpacetimeMeasure T L) ∧
      MemLp (fun z => 2 * (p z * w z ^ 2) + p z ^ 2 * k z) 2
        (edp079P3SpacetimeMeasure T L) ∧
      (∀ φ φx, EDP079P3SpatialTestPair T L φ φx →
        (∀ t ∈ Set.Icc (0 : ℝ) T, φ (t, 0) = 0) →
        (∀ t ∈ Set.Icc (0 : ℝ) T, φ (t, L) = 0) →
        (∫ z, k z * φ z ∂edp079P3SpacetimeMeasure T L) =
          -(∫ z, w z * φx z ∂edp079P3SpacetimeMeasure T L)) ∧
      (∀ φ φx, EDP079P3SpatialTestPair T L φ φx →
        (∀ t ∈ Set.Icc (0 : ℝ) T, φ (t, 0) = 0) →
        (∀ t ∈ Set.Icc (0 : ℝ) T, φ (t, L) = 0) →
        2 * (∫ z, (p z * w z ^ 2) * φ z ∂edp079P3SpacetimeMeasure T L) +
          (∫ z, k z * (p z ^ 2 * φ z) ∂edp079P3SpacetimeMeasure T L) =
            -(∫ z, (p z ^ 2 * w z) * φx z ∂edp079P3SpacetimeMeasure T L)) := by
  obtain ⟨r₀, k, hr₀, hk₀, hgradient⟩ :=
    edp079Galerkin_curvature_weak_gradient_of_virial family a hL hT hρ hν hγ
      hP hVp hs ha hU hV hsmall s w hw
  obtain ⟨r₁, D, hlimit, hr₁, hq, hD⟩ :=
    edp079Galerkin_curvature_square_weak_subsequence_of_virial family a hL hT hρ hν hγ
      hP hVp hs ha hU hV hsmall (s ∘ r₀) w (hw.comp hr₀.tendsto_atTop)
  let r := r₀ ∘ r₁
  have hr : StrictMono r := hr₀.comp hr₁
  let μ := edp079P3SpacetimeMeasure T L
  have : IsFiniteMeasure μ := by
    change IsFiniteMeasure (edp079P3SpacetimeMeasure T L)
    unfold edp079P3SpacetimeMeasure
    infer_instance
  let pN (n : ℕ) := edp079P3SlopeField family a (s (r n))
  let wN (n : ℕ) := edp079P3CurvatureField family a (s (r n))
  let kN (n : ℕ) := edp079GalerkinThirdDerivativeField family a (s (r n))
  have hpm (n : ℕ) : MemLp (pN n) 2 μ := edp079P3SlopeField_memLp family a T (s (r n))
  have hwm (n : ℕ) : MemLp (wN n) 2 μ :=
    edp079P3CurvatureField_memLp hL.le family a T (s (r n))
  have hkm (n : ℕ) : MemLp (kN n) 2 μ :=
    edp079Galerkin_thirdDerivativeField_memLp family a (s (r n))
  have hqm (n : ℕ) : MemLp (fun z => wN n z ^ 2) 2 μ :=
    edp079Galerkin_curvatureSquareField_memLp family a (s (r n))
  have hk : EDP079P4WeakLimit μ kN k := by
    intro ψ hψ
    exact (hk₀ ψ hψ).comp hr₁.tendsto_atTop
  have hmeasure : TendstoInMeasure μ pN atTop p :=
    TendstoInMeasure.congr (fun n => (hpm n).coeFn_toLp) EventuallyEq.rfl
      (tendstoInMeasure_of_tendsto_Lp (hp.comp hr.tendsto_atTop))
  have hbound : ∀ n, ∀ᵐ z ∂μ, |pN n z| ≤ √(L * U) :=
    edp079Galerkin_slope_bound_ae hL family a (s ∘ r) U hU
  have hwstrong : EDP079P4StrongLimit μ 2 wN w :=
    EDP079P4StrongLimit.of_Lp (hw.comp hr.tendsto_atTop)
      (fun n => (hwm n).coeFn_toLp) EventuallyEq.rfl
  obtain ⟨_, hsecond⟩ :=
    edp079P4_cubic_fluxes_tendsto (fun n => (hpm n).aestronglyMeasurable)
      hmeasure hbound hwstrong
  obtain ⟨B, _, hB⟩ :=
    edp079Virial_exists_third_derivative_bound_on_interval
      family a hL hT hρ hν hγ hP hVp hs ha hU hV hsmall
  have hnorm (n : ℕ) : ‖(hkm n).toLp (kN n)‖ ≤ √B := by
    apply Real.le_sqrt_of_sq_le
    rw [edp079Galerkin_thirdDerivativeField_norm_sq hL.le hT]
    exact hB (s (r n))
  have hptop := edp079Galerkin_slope_memLp_top_of_curvature_bound hL family a s U hU p hp
  have hw2 := edp079Galerkin_curvature_square_memLp_of_virial family a hL hT hρ hν hγ
    hP hVp hs ha hU hV hsmall s w hw
  obtain ⟨hflux, hfluxx⟩ :=
    edp079_cubic_flux_and_gradient_memLp_two hptop (Lp.memLp w) hw2 (Lp.memLp k)
  refine ⟨r, k, hr, hk, hflux, hfluxx, hgradient, ?_⟩
  intro φ φx hφ h0 hL0
  apply edp079_cubic_flux_identity_weak_L2_limit
    (fun n => (hpm n).aestronglyMeasurable) hmeasure hbound hk hkm hnorm
    hq hqm hD hlimit.coeFn_toLp hsecond φ φx hφ.memLp hφ.memLp_x
  intro n
  have hpntop : MemLp (pN n) ⊤ μ :=
    memLp_top_of_bound (hpm n).aestronglyMeasurable (√(L * U)) (hbound n)
  have hp2top : MemLp (fun z => pN n z ^ 2) ⊤ μ := by
    have h : MemLp (pN n * pN n) ⊤ μ := hpntop.mul hpntop
    convert h using 1
    funext z
    simp only [Pi.mul_apply, pow_two]
  have hfirstmem : MemLp (fun z => pN n z * wN n z ^ 2) 2 μ :=
    hpntop.mul (hqm n)
  have hi1 : Integrable (fun z => (pN n z * wN n z ^ 2) * φ z) μ :=
    hfirstmem.integrable_mul hφ.memLp
  have hmult : MemLp (fun z => pN n z ^ 2 * φ z) 2 μ := hp2top.mul hφ.memLp
  have hi2 : Integrable (fun z => kN n z * (pN n z ^ 2 * φ z)) μ :=
    (hkm n).integrable_mul hmult
  have heq :
      (∫ z, (2 * pN n z * wN n z ^ 2 + pN n z ^ 2 * kN n z) * φ z ∂μ) =
        2 * (∫ z, (pN n z * wN n z ^ 2) * φ z ∂μ) +
          ∫ z, kN n z * (pN n z ^ 2 * φ z) ∂μ := by
    rw [← integral_const_mul, ← integral_add (hi1.const_mul 2) hi2]
    apply integral_congr_ae
    filter_upwards [] with z
    ring
  have hfinite := edp079Galerkin_cubic_flux_spatial_ibp
    hL family a U hU (s (r n)) hφ h0 hL0
  change (∫ z, (2 * pN n z * wN n z ^ 2 + pN n z ^ 2 * kN n z) * φ z ∂μ) =
    -(∫ z, (pN n z ^ 2 * wN n z) * φx z ∂μ) at hfinite
  rw [heq] at hfinite
  exact hfinite

#print axioms edp079Galerkin_curvature_and_cubic_flux_gradients_of_virial

/-- The virial subsequence and the full physical dual-force identity
are compatible with arbitrary completed velocity-gradient tests. -/
theorem edp079Galerkin_virial_dual_force_variable_test {L T : ℝ}
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c U V : ℝ} (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    (hs : ∀ j t, t ∈ Set.Icc (0 : ℝ) T → ∀ i : Fin j,
      edp079GalerkinTrajectoryModeResidual (family.finite j).toGalerkinFamily (a j)
        ρ ν γ ε κ c Vprime t i = 0)
    (ha : ∀ j, Continuous (a j).dAcceleration)
    (hU : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXX (family.finite j).toGalerkinFamily (a j) t x) ^ 2) ≤ U)
    (hV : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (family.finite j).toGalerkinFamily (a j) t x) ^ 2) ≤ V)
    (hsmall : 4 * |c| * L * U * edp079VirialA2Constant < ε)
    {u₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (H : EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime u₀ u₁ u p w v q)
    (F : ℝ → edp079H1GradientCompletion hL)
    (hmodal : ∀ φ : EDP079RegularClampedTest L,
      ∀ᵐ t ∂edp079P4SpaceMeasure T,
        ⟪F t, edp079H1GradientOfRegular hL φ⟫_ℝ =
          -edp079P4ModalForce ν γ ε κ c Vprime u p w v q φ t)
    (s : ℕ → ℕ)
    (hp : Tendsto (fun n => edp079P3SlopeLp family a T (s n)) atTop (𝓝 p))
    (hw : Tendsto (fun n => edp079P3CurvatureLp hL.le family a T (s n))
      atTop (𝓝 w)) :
    ∃ (r : ℕ → ℕ) (k : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
      (A B : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L)),
      StrictMono r ∧
      EDP079P4WeakLimit (edp079P3SpacetimeMeasure T L)
        (fun n => edp079GalerkinThirdDerivativeField family a (s (r n))) k ∧
      (∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ g : edp079H1GradientCompletion hL,
        ⟪F t, g⟫_ℝ =
          ⟪A t, (g : Lp ℝ 2 (edp079P4SpaceMeasure L))⟫_ℝ +
            ⟪B t, edp079H1GradientToValue hL g⟫_ℝ) ∧
      ∀ᵐ t ∂edp079P4SpaceMeasure T,
        ∃ (hA : MemLp (fun x => -(ν * q (t,x) - ε * k (t,x) -
            c * (p (t,x) * w (t,x) ^ 2 + p (t,x) ^ 2 * k (t,x))))
              2 (edp079P4SpaceMeasure L))
          (hB : MemLp (fun x => -(γ * v (t,x) + κ * p (t,x) - Vprime (u (t,x))))
              2 (edp079P4SpaceMeasure L)),
          A t = hA.toLp _ ∧ B t = hB.toLp _ := by
  obtain ⟨r, k, hr, hk, _, _, hgradient, hidentity⟩ :=
    edp079Galerkin_curvature_and_cubic_flux_gradients_of_virial family a hL hT hρ hν hγ
      hP hVp hs ha hU hV hsmall s p w hp hw
  have hptop := edp079Galerkin_slope_memLp_top_of_curvature_bound hL family a s U hU p hp
  have hw2 := edp079Galerkin_curvature_square_memLp_of_virial family a hL hT hρ hν hγ
    hP hVp hs ha hU hV hsmall s w hw
  obtain ⟨A, B, hpair, hrep⟩ :=
    edp079P4_dual_force_variable_test_ae hL H F hmodal hptop hw2 hgradient hidentity
  exact ⟨r, k, A, B, hr, hk, hpair, hrep⟩

#print axioms edp079Galerkin_virial_dual_force_variable_test

end EDP079

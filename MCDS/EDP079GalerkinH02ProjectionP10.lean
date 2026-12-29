module

public import MCDS.EDP079GalerkinPhaseBridgeP9

@[expose] public section

open MeasureTheory Topology
open scoped InnerProductSpace

namespace EDP079

/-- The physical mass projection, synthesized in completed curvature
coordinates from the displacement moments of the input. -/
noncomputable def edp079GalerkinH02Projection {L : ℝ} (hL : 0 < L)
    (F : EDP079SpectralEigenGalerkinFamily L) (N : ℕ) :
    edp079H02CurvatureCompletion hL →L[ℝ] edp079H02CurvatureCompletion hL :=
  ∑ i : Fin N,
    (((innerSL ℝ (edp079H02ValueLp hL ((F.finite N).toGalerkinFamily.mode i))).comp
      (edp079H02CurvatureCompletionToValueLp hL)).smulRight
      (edp079GalerkinModeCurvature hL ((F.finite N).toGalerkinFamily.mode i)))

theorem edp079_galerkin_h02_projection_apply {L : ℝ} (hL : 0 < L)
    (F : EDP079SpectralEigenGalerkinFamily L) (N : ℕ)
    (z : edp079H02CurvatureCompletion hL) :
    edp079GalerkinH02Projection hL F N z =
      edp079GalerkinPhaseCurvature hL (F.finite N).toGalerkinFamily
        (fun i => ⟪edp079H02CurvatureCompletionToValueLp hL z,
          edp079H02ValueLp hL ((F.finite N).toGalerkinFamily.mode i)⟫_ℝ) := by
  simp only [edp079GalerkinH02Projection, edp079GalerkinPhaseCurvature,
    sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, real_inner_comm]

theorem edp079_galerkin_h02_projection_regular {L : ℝ} (hL : 0 < L)
    (F : EDP079SpectralEigenGalerkinFamily L) (N : ℕ)
    (φ : EDP079RegularClampedTest L) :
    edp079GalerkinH02Projection hL F N (edp079GalerkinModeCurvature hL φ) =
      edp079GalerkinPhaseCurvature hL (F.finite N).toGalerkinFamily
        (edp079GalerkinL2ProjectionCoefficients
          (F.finite N).toEDP079IntervalIndependentGalerkinFamily hL φ.phi) := by
  rw [edp079_galerkin_h02_projection_apply]
  congr 1
  funext i
  rw [edp079GalerkinModeCurvature, edp079H02_regular_curvatureCompletionToValueLp]
  let ib := (F.finite N).toEDP079IntervalIndependentGalerkinFamily
  let d := edp079GalerkinL2ProjectionCoefficients ib hL φ.phi
  have h₁ := edp079GalerkinL2Projection_mode_integral ib hL φ.phi i
  have h₂ := edp079GalerkinInertialModeTerm_integral ib 1 d i
  simp only [ib, one_mul, (F.finite N).mass_orthonormal, Matrix.one_mulVec] at h₂
  have hcoeff : d i = ∫ x in (0 : ℝ)..L,
      φ.phi x * (ib.toGalerkinFamily.mode i).phi x := h₂.symm.trans h₁
  change ⟪edp079H02ValueLp hL φ,
    edp079H02ValueLp hL (ib.toGalerkinFamily.mode i)⟫_ℝ = d i
  rw [hcoeff, L2.inner_def, intervalIntegral.integral_of_le hL.le,
    ← integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards [(edp079H02ValueMemLp hL φ).coeFn_toLp,
    (edp079H02ValueMemLp hL (ib.toGalerkinFamily.mode i)).coeFn_toLp] with x hx hy
  simp only [edp079H02ValueLp, Real.inner_apply, hx, hy]

private theorem phase_curvature_norm_sq {L : ℝ} (hL : 0 < L) {N : ℕ}
    (basis : EDP079GalerkinFamily L N) (d : EDP079GalerkinCoefficients N) :
    ‖edp079GalerkinPhaseCurvature hL basis d‖ ^ 2 =
      ∫ x in (0 : ℝ)..L, (edp079GalerkinApproximationXX basis d x) ^ 2 := by
  change ‖(edp079GalerkinPhaseCurvature hL basis d : edp079P9SpatialLp L)‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def,
    intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards [edp079_galerkin_phase_curvature_ae hL basis d] with x hx
  simp only [Real.inner_apply, hx, pow_two]

private theorem regular_curvature_norm_sq {L : ℝ} (hL : 0 < L)
    (φ : EDP079RegularClampedTest L) :
    ‖edp079GalerkinModeCurvature hL φ‖ ^ 2 =
      ∫ x in (0 : ℝ)..L, φ.phixx x ^ 2 := by
  change ‖(edp079H02CurvatureMemLp hL φ).toLp φ.phixx‖ ^ 2 = _
  rw [edp079_memLp_norm_sq_integral, intervalIntegral.integral_of_le hL.le,
    ← integral_Icc_eq_integral_Ioc]

theorem edp079_galerkin_h02_projection_regular_norm_le {L : ℝ} (hL : 0 < L)
    (F : EDP079SpectralEigenGalerkinFamily L) (N : ℕ)
    (φ : EDP079RegularClampedTest L) :
    ‖edp079GalerkinH02Projection hL F N (edp079GalerkinModeCurvature hL φ)‖ ≤
      ‖edp079GalerkinModeCurvature hL φ‖ := by
  have h := edp079_fractionH1_projection_bending_le (N := N) hL F
    φ.phi φ.phix φ.phixx φ.phi_continuousOn φ.phix_continuousOn φ.phixx_continuousOn
    (fun x _ => φ.hasDerivAt_phi x) (fun x _ => φ.hasDerivAt_phix x)
    φ.phi_zero_left φ.phi_zero_right φ.phix_zero_left φ.phix_zero_right
  have hs : ‖edp079GalerkinH02Projection hL F N
      (edp079GalerkinModeCurvature hL φ)‖ ^ 2 ≤
      ‖edp079GalerkinModeCurvature hL φ‖ ^ 2 := by
    rw [edp079_galerkin_h02_projection_regular, phase_curvature_norm_sq hL,
      regular_curvature_norm_sq hL]
    exact h
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs

/-- Dimension-independent contraction on the full completed `H₀²` space. -/
theorem edp079_galerkin_h02_projection_norm_le {L : ℝ} (hL : 0 < L)
    (F : EDP079SpectralEigenGalerkinFamily L) (N : ℕ)
    (z : edp079H02CurvatureCompletion hL) :
    ‖edp079GalerkinH02Projection hL F N z‖ ≤ ‖z‖ := by
  have hclosed : IsClosed {z : edp079H02CurvatureCompletion hL |
      ‖edp079GalerkinH02Projection hL F N z‖ ≤ ‖z‖} :=
    isClosed_le (edp079GalerkinH02Projection hL F N).continuous.norm continuous_norm
  refine (edp079H02CurvatureCoreIntoCompletion_denseRange hL).induction_on
    (p := fun y => ‖edp079GalerkinH02Projection hL F N y‖ ≤ ‖y‖) z hclosed ?_
  intro u
  obtain ⟨φ, hφ⟩ := (edp079H02_curvatureCore_mem_iff hL u).1 u.property
  have hu : u = ⟨edp079H02CurvatureLp hL φ, Submodule.subset_span ⟨φ, rfl⟩⟩ :=
    Subtype.ext hφ.symm
  rw [hu]
  exact edp079_galerkin_h02_projection_regular_norm_le hL F N φ

theorem edp079_galerkin_h02_projection_opNorm_le {L : ℝ} (hL : 0 < L)
    (F : EDP079SpectralEigenGalerkinFamily L) (N : ℕ) :
    ‖edp079GalerkinH02Projection hL F N‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  simpa only [one_mul] using edp079_galerkin_h02_projection_norm_le hL F N z

#print axioms edp079GalerkinH02Projection
#print axioms edp079_galerkin_h02_projection_apply
#print axioms edp079_galerkin_h02_projection_regular
#print axioms edp079_galerkin_h02_projection_regular_norm_le
#print axioms edp079_galerkin_h02_projection_norm_le
#print axioms edp079_galerkin_h02_projection_opNorm_le
#print axioms edp079H02CurvatureCoreIntoCompletion_denseRange

end EDP079

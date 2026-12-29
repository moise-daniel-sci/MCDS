module

public import MCDS.EDP079GalerkinH02ProjectionP10

@[expose] public section

open MeasureTheory Topology
open scoped InnerProductSpace

namespace EDP079

local instance {L : ℝ} (hL : 0 < L) :
    CompleteSpace (edp079H02CurvatureCompletion hL) :=
  edp079H02_curvatureCompletion_complete hL

private theorem regular_curvature_inner {L : ℝ} (hL : 0 < L)
    (φ ψ : EDP079RegularClampedTest L) :
    ⟪edp079GalerkinModeCurvature hL φ, edp079GalerkinModeCurvature hL ψ⟫_ℝ =
      ∫ x in (0 : ℝ)..L, φ.phixx x * ψ.phixx x := by
  change ⟪edp079H02CurvatureLp hL φ, edp079H02CurvatureLp hL ψ⟫_ℝ = _
  rw [L2.inner_def, intervalIntegral.integral_of_le hL.le,
    ← integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards [(edp079H02CurvatureMemLp hL φ).coeFn_toLp,
    (edp079H02CurvatureMemLp hL ψ).coeFn_toLp] with x hx hy
  simp only [edp079H02CurvatureLp, Real.inner_apply, hx, hy]

private theorem regular_value_inner {L : ℝ} (hL : 0 < L)
    (φ ψ : EDP079RegularClampedTest L) :
    ⟪edp079H02ValueLp hL φ, edp079H02ValueLp hL ψ⟫_ℝ =
      ∫ x in (0 : ℝ)..L, φ.phi x * ψ.phi x := by
  rw [L2.inner_def, intervalIntegral.integral_of_le hL.le,
    ← integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards [(edp079H02ValueMemLp hL φ).coeFn_toLp,
    (edp079H02ValueMemLp hL ψ).coeFn_toLp] with x hx hy
  simp only [edp079H02ValueLp, Real.inner_apply, hx, hy]

private theorem mode_curvature_inner_regular {L : ℝ} (hL : 0 < L)
    (F : EDP079SpectralEigenGalerkinFamily L) (N : ℕ) (i : Fin N)
    (φ : EDP079RegularClampedTest L) :
    ⟪edp079GalerkinModeCurvature hL ((F.finite N).toGalerkinFamily.mode i),
      edp079GalerkinModeCurvature hL φ⟫_ℝ =
      (F.finite N).eigenvalue i *
        ⟪edp079H02ValueLp hL ((F.finite N).toGalerkinFamily.mode i),
          edp079H02CurvatureCompletionToValueLp hL
            (edp079GalerkinModeCurvature hL φ)⟫_ℝ := by
  rw [real_inner_comm (edp079GalerkinModeCurvature hL φ)
    (edp079GalerkinModeCurvature hL ((F.finite N).toGalerkinFamily.mode i)),
    regular_curvature_inner]
  simp only [edp079GalerkinModeCurvature,
    edp079H02_regular_curvatureCompletionToValueLp]
  rw [real_inner_comm (edp079H02ValueLp hL φ)
    (edp079H02ValueLp hL ((F.finite N).toGalerkinFamily.mode i)),
    regular_value_inner]
  exact edp079_fractionH1_weak_eigenmode hL (F.finite N)
    φ.phi φ.phix φ.phixx φ.phi_continuousOn φ.phix_continuousOn φ.phixx_continuousOn
    (fun x _ => φ.hasDerivAt_phi x) (fun x _ => φ.hasDerivAt_phix x)
    φ.phi_zero_left φ.phi_zero_right φ.phix_zero_left φ.phix_zero_right i

/-- The weak biharmonic eigen-identity extends to every completed
curvature test, without a density assumption on the spectral family. -/
theorem edp079_galerkin_mode_curvature_inner {L : ℝ} (hL : 0 < L)
    (F : EDP079SpectralEigenGalerkinFamily L) (N : ℕ) (i : Fin N)
    (z : edp079H02CurvatureCompletion hL) :
    ⟪edp079GalerkinModeCurvature hL ((F.finite N).toGalerkinFamily.mode i), z⟫_ℝ =
      (F.finite N).eigenvalue i *
        ⟪edp079H02ValueLp hL ((F.finite N).toGalerkinFamily.mode i),
          edp079H02CurvatureCompletionToValueLp hL z⟫_ℝ := by
  let e := edp079GalerkinModeCurvature hL ((F.finite N).toGalerkinFamily.mode i)
  let v := edp079H02ValueLp hL ((F.finite N).toGalerkinFamily.mode i)
  let J := edp079H02CurvatureCompletionToValueLp hL
  let m := (F.finite N).eigenvalue i
  have hc : IsClosed {y : edp079H02CurvatureCompletion hL |
      ⟪e, y⟫_ℝ = m * ⟪v, J y⟫_ℝ} :=
    isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.mul (continuous_const.inner J.continuous))
  refine (edp079H02CurvatureCoreIntoCompletion_denseRange hL).induction_on
    (p := fun y => ⟪e, y⟫_ℝ = m * ⟪v, J y⟫_ℝ) z hc ?_
  intro u
  obtain ⟨φ, hφ⟩ := (edp079H02_curvatureCore_mem_iff hL u).1 u.property
  have hu : u = ⟨edp079H02CurvatureLp hL φ, Submodule.subset_span ⟨φ, rfl⟩⟩ :=
    Subtype.ext hφ.symm
  rw [hu]
  exact mode_curvature_inner_regular hL F N i φ

/-- The physical mass projection is symmetric for the curvature
inner product on the full completed space. -/
theorem edp079_galerkin_h02_projection_isSymmetric {L : ℝ} (hL : 0 < L)
    (F : EDP079SpectralEigenGalerkinFamily L) (N : ℕ) :
    (edp079GalerkinH02Projection hL F N).IsSymmetric := by
  intro z w
  change ⟪edp079GalerkinH02Projection hL F N z, w⟫_ℝ =
    ⟪z, edp079GalerkinH02Projection hL F N w⟫_ℝ
  rw [edp079_galerkin_h02_projection_apply, edp079_galerkin_h02_projection_apply]
  simp only [edp079GalerkinPhaseCurvature, sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_smul_left
      (F := edp079H02CurvatureCompletion hL)
      (edp079GalerkinModeCurvature hL ((F.finite N).toGalerkinFamily.mode i)) w,
    real_inner_smul_right
      (F := edp079H02CurvatureCompletion hL)
      z (edp079GalerkinModeCurvature hL ((F.finite N).toGalerkinFamily.mode i))]
  change
    ⟪edp079H02CurvatureCompletionToValueLp hL z,
      edp079H02ValueLp hL ((F.finite N).toGalerkinFamily.mode i)⟫_ℝ *
        ⟪edp079GalerkinModeCurvature hL ((F.finite N).toGalerkinFamily.mode i), w⟫_ℝ =
    ⟪edp079H02CurvatureCompletionToValueLp hL w,
      edp079H02ValueLp hL ((F.finite N).toGalerkinFamily.mode i)⟫_ℝ *
        ⟪z, edp079GalerkinModeCurvature hL ((F.finite N).toGalerkinFamily.mode i)⟫_ℝ
  rw [real_inner_comm (edp079GalerkinModeCurvature hL
      ((F.finite N).toGalerkinFamily.mode i)) z,
    edp079_galerkin_mode_curvature_inner hL F N i w,
    edp079_galerkin_mode_curvature_inner hL F N i z,
    real_inner_comm (edp079H02CurvatureCompletionToValueLp hL w)
      (edp079H02ValueLp hL ((F.finite N).toGalerkinFamily.mode i)),
    real_inner_comm (edp079H02CurvatureCompletionToValueLp hL z)
      (edp079H02ValueLp hL ((F.finite N).toGalerkinFamily.mode i))]
  ring

theorem edp079_galerkin_h02_projection_adjoint_eq {L : ℝ} (hL : 0 < L)
    (F : EDP079SpectralEigenGalerkinFamily L) (N : ℕ) :
    (edp079GalerkinH02Projection hL F N).adjoint =
      edp079GalerkinH02Projection hL F N :=
  (edp079_galerkin_h02_projection_isSymmetric hL F N).clm_adjoint_eq

/-- The same projection is symmetric for the physical mass pairing.
This is distinct from its curvature adjoint identity. -/
theorem edp079_galerkin_h02_projection_mass_symmetric {L : ℝ} (hL : 0 < L)
    (F : EDP079SpectralEigenGalerkinFamily L) (N : ℕ)
    (z w : edp079H02CurvatureCompletion hL) :
    let J := edp079H02CurvatureCompletionToValueLp hL
    ⟪J (edp079GalerkinH02Projection hL F N z), J w⟫_ℝ =
      ⟪J z, J (edp079GalerkinH02Projection hL F N w)⟫_ℝ := by
  dsimp only
  rw [edp079_galerkin_h02_projection_apply, edp079_galerkin_h02_projection_apply]
  simp only [edp079GalerkinPhaseCurvature, map_sum, map_smul,
    edp079GalerkinModeCurvature, edp079H02_regular_curvatureCompletionToValueLp,
    sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm (edp079H02ValueLp hL ((F.finite N).toGalerkinFamily.mode i))
    (edp079H02CurvatureCompletionToValueLp hL w)]
  ring

#print axioms edp079_galerkin_mode_curvature_inner
#print axioms edp079_galerkin_h02_projection_isSymmetric
#print axioms edp079_galerkin_h02_projection_adjoint_eq
#print axioms edp079_galerkin_h02_projection_mass_symmetric

end EDP079

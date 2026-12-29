module

public import MCDS.EDP079GalerkinH02AdjointP10
public import MCDS.EDP079GalerkinDualProjectionP9

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace EDP079

private theorem modal_value_inner {L : ℝ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L) (N : ℕ) (i j : Fin N) :
    ⟪edp079H02ValueLp hL ((family.finite N).toGalerkinFamily.mode i),
      edp079H02ValueLp hL ((family.finite N).toGalerkinFamily.mode j)⟫_ℝ =
      if i = j then 1 else 0 := by
  have hm := congrFun (congrFun (family.finite N).mass_orthonormal i) j
  have hh :
      ⟪edp079H02ValueLp hL ((family.finite N).toGalerkinFamily.mode i),
        edp079H02ValueLp hL ((family.finite N).toGalerkinFamily.mode j)⟫_ℝ =
      ∫ x, ((family.finite N).toGalerkinFamily.mode i).phi x *
        ((family.finite N).toGalerkinFamily.mode j).phi x ∂edp079P4SpaceMeasure L := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(edp079H02ValueMemLp hL ((family.finite N).toGalerkinFamily.mode i)).coeFn_toLp,
      (edp079H02ValueMemLp hL ((family.finite N).toGalerkinFamily.mode j)).coeFn_toLp]
      with x hi hj
    simp only [edp079H02ValueLp, Real.inner_apply, hi, hj]
  rw [hh]
  simpa only [edp079GalerkinMassMatrix_apply, edp079GalerkinMassCoefficient, Matrix.one_apply,
    intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc,
    edp079P4SpaceMeasure] using hm

/-- Modal acceleration coordinates reconstruct the physical mass pairing
against every test in the curvature completion. -/
theorem edp079_galerkin_acceleration_coordinates_pairing {L : ℝ} (hL : 0 < L)
    {N : ℕ} (basis : EDP079GalerkinFamily L N)
    (a : EDP079GalerkinTrajectory N) (t : ℝ)
    (φ : edp079H02CurvatureCompletion hL) :
    ⟪edp079GalerkinAccelerationLp hL basis a t,
      edp079H02CurvatureCompletionToValueLp hL φ⟫_ℝ =
      ∑ i : Fin N, a.dAcceleration t i *
        ⟪edp079H02CurvatureCompletionToValueLp hL φ,
          edp079H02ValueLp hL (basis.mode i)⟫_ℝ := by
  simp only [edp079GalerkinAccelerationLp, sum_inner, real_inner_smul_left]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm]

/-- The projected mass pairing has exactly the same modal coefficients
as the unprojected pairing. -/
theorem edp079_galerkin_acceleration_projected_pairing {L : ℝ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L) {N : ℕ}
    (a : EDP079GalerkinTrajectory N) (t : ℝ)
    (φ : edp079H02CurvatureCompletion hL) :
    ⟪edp079GalerkinAccelerationLp hL (family.finite N).toGalerkinFamily a t,
      edp079H02CurvatureCompletionToValueLp hL φ⟫_ℝ =
    ⟪edp079GalerkinAccelerationLp hL (family.finite N).toGalerkinFamily a t,
      edp079H02CurvatureCompletionToValueLp hL
        (edp079GalerkinH02Projection hL family N φ)⟫_ℝ := by
  let z := edp079GalerkinPhaseCurvature hL (family.finite N).toGalerkinFamily
    (a.dAcceleration t)
  have hz : edp079H02CurvatureCompletionToValueLp hL z =
      edp079GalerkinAccelerationLp hL (family.finite N).toGalerkinFamily a t := by
    simp [z, edp079GalerkinPhaseCurvature, edp079GalerkinAccelerationLp,
      edp079GalerkinModeCurvature, edp079H02_regular_curvatureCompletionToValueLp]
  have hp : edp079GalerkinH02Projection hL family N z = z := by
    rw [edp079_galerkin_h02_projection_apply]
    congr 1
    funext i
    rw [hz]
    simp only [edp079GalerkinAccelerationLp, sum_inner, real_inner_smul_left,
      modal_value_inner hL family N, mul_ite, mul_one, mul_zero]
    simp
  rw [← hz]
  simpa only [hp] using
    (edp079_galerkin_h02_projection_mass_symmetric hL family N z φ)

/-- The modal ODE residual is the mass-weighted acceleration coordinate
plus the physical weak pairings without inertia. -/
theorem edp079_galerkin_mode_residual_coordinates {L : ℝ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L) {N : ℕ}
    (a : EDP079GalerkinTrajectory N) (ρ ν γ ε κ c : ℝ)
    (Vprime : ℝ → ℝ) (hVp : Continuous Vprime) (t : ℝ) (i : Fin N) :
    edp079GalerkinTrajectoryModeResidual (family.finite N).toGalerkinFamily
        a ρ ν γ ε κ c Vprime t i =
      ρ * a.dAcceleration t i +
        edp079GalerkinWeakPairings 0 ν γ ε κ c
          (family.finite N).toGalerkinFamily a Vprime t
          ((family.finite N).toGalerkinFamily.mode i) := by
  let basis := (family.finite N).toGalerkinFamily
  have heq := edp079_galerkin_weak_pairings_eq_residual hL ρ ν γ ε κ c basis a
    Vprime hVp t (basis.mode i)
  have hin := edp079GalerkinInertialModeTerm_integral
    (family.finite N).toEDP079IntervalIndependentGalerkinFamily 1
    (a.dAcceleration t) i
  have hi : (∫ x, edp079GalerkinFieldTT basis a t x * (basis.mode i).phi x
      ∂edp079P4SpaceMeasure L) = a.dAcceleration t i := by
    unfold edp079P4SpaceMeasure
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le]
    simpa [basis, edp079GalerkinFieldTT, (family.finite N).mass_orthonormal] using hin
  change edp079ContinuousWeakResidual L ρ ν γ ε κ c Vprime
      (edp079GalerkinField basis a t) (edp079GalerkinFieldT basis a t)
      (edp079GalerkinFieldTT basis a t) (edp079GalerkinFieldX basis a t)
      (edp079GalerkinFieldXX basis a t) (edp079GalerkinFieldXT basis a t)
      (basis.mode i).phi (basis.mode i).phix (basis.mode i).phixx = _
  rw [← heq]
  simp only [edp079GalerkinWeakPairings, zero_mul, zero_add, hi]
  dsimp only [basis]
  ring

/-- For a solution of the finite modal ODE, the reconstructed acceleration
pairing is the weighted sum of the actual non-inertial weak pairings. -/
theorem edp079_galerkin_ode_acceleration_coordinates {L : ℝ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L) {N : ℕ}
    (a : EDP079GalerkinTrajectory N) (ρ ν γ ε κ c : ℝ)
    (Vprime : ℝ → ℝ) (hVp : Continuous Vprime) (t : ℝ)
    (hs : ∀ i : Fin N, edp079GalerkinTrajectoryModeResidual
      (family.finite N).toGalerkinFamily a ρ ν γ ε κ c Vprime t i = 0)
    (φ : edp079H02CurvatureCompletion hL) :
    ρ * ⟪edp079GalerkinAccelerationLp hL (family.finite N).toGalerkinFamily a t,
      edp079H02CurvatureCompletionToValueLp hL φ⟫_ℝ =
      - ∑ i : Fin N,
        ⟪edp079H02CurvatureCompletionToValueLp hL φ,
          edp079H02ValueLp hL ((family.finite N).toGalerkinFamily.mode i)⟫_ℝ *
        edp079GalerkinWeakPairings 0 ν γ ε κ c
          (family.finite N).toGalerkinFamily a Vprime t
          ((family.finite N).toGalerkinFamily.mode i) := by
  rw [edp079_galerkin_acceleration_coordinates_pairing, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h := edp079_galerkin_mode_residual_coordinates hL family a
    ρ ν γ ε κ c Vprime hVp t i
  rw [hs i] at h
  have hm := congrArg (fun x : ℝ =>
    ⟪edp079H02CurvatureCompletionToValueLp hL φ,
      edp079H02ValueLp hL ((family.finite N).toGalerkinFamily.mode i)⟫_ℝ * x) h
  nlinarith

#print axioms edp079_galerkin_acceleration_coordinates_pairing
#print axioms edp079_galerkin_acceleration_projected_pairing
#print axioms edp079_galerkin_mode_residual_coordinates
#print axioms edp079_galerkin_ode_acceleration_coordinates

end EDP079

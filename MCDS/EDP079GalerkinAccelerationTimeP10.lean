module

public import MCDS.EDP079GalerkinForceDualP10

@[expose] public section

open MeasureTheory InnerProductSpace
open scoped InnerProductSpace

namespace EDP079

/-- The canonical mass-weighted acceleration dual is continuous in time;
its squared dual norm is integrable on every finite interval. This does
not assert a bound uniform in the Galerkin dimension. -/
theorem edp079_galerkin_acceleration_curvature_dual_time_integrable
    {L T : ℝ} (hL : 0 < L) {N : ℕ}
    (basis : EDP079GalerkinFamily L N) (a : EDP079GalerkinTrajectory N)
    (ρ : ℝ) (ha : Continuous a.dAcceleration) :
    Continuous (fun t =>
      ρ • ((innerSL ℝ (edp079GalerkinAccelerationLp hL basis a t)).comp
        (edp079H02CurvatureCompletionToValueLp hL))) ∧
    IntervalIntegrable (fun t =>
      ‖ρ • ((innerSL ℝ (edp079GalerkinAccelerationLp hL basis a t)).comp
        (edp079H02CurvatureCompletionToValueLp hL))‖ ^ 2) volume 0 T := by
  have hc : Continuous (fun t =>
      ρ • ((innerSL ℝ (edp079GalerkinAccelerationLp hL basis a t)).comp
        (edp079H02CurvatureCompletionToValueLp hL))) := by
    have hacc := edp079Galerkin_accelerationLp_continuous hL basis a ha
    exact (((innerSL ℝ).continuous.comp hacc).clm_comp_const
      (edp079H02CurvatureCompletionToValueLp hL)).const_smul ρ
  have hn : Continuous (fun t =>
      ‖ρ • ((innerSL ℝ (edp079GalerkinAccelerationLp hL basis a t)).comp
        (edp079H02CurvatureCompletionToValueLp hL))‖ ^ 2) := by
    have hn' := @Continuous.norm ℝ (edp079H02CurvatureCompletion hL →L[ℝ] ℝ)
      inferInstance inferInstance _ hc
    exact hn'.pow 2
  exact ⟨hc, hn.continuousOn.intervalIntegrable⟩

set_option maxHeartbeats 1000000 in
/-- The existing virial gradient-dual estimate controls the canonical
curvature-dual acceleration in time, under the same explicit hypotheses. -/
theorem edp079_galerkin_acceleration_curvature_dual_uniform_L2_virial
    {L T : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c U V : ℝ} (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hVp : Continuous Vprime)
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
      (∫ t in (0 : ℝ)..T,
        ‖ρ • ((innerSL ℝ (edp079GalerkinAccelerationLp hL
          (family.finite j).toGalerkinFamily (a j) t)).comp
          (edp079H02CurvatureCompletionToValueLp hL))‖ ^ 2) ≤ B := by
  obtain ⟨D, B, _, hB, hpoint, hint⟩ :=
    edp079Galerkin_acceleration_pointwise_dual_majorant family a hL hT
      hρ hν hγ hP hVp hs ha hU hV hsmall
  let C := √edp079VirialA2TestConstant *
    ‖edp079H02CurvatureCompletionToSlopeLp hL‖
  refine ⟨B * C ^ 2, mul_nonneg hB (sq_nonneg _), fun j => ?_⟩
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖ρ • ((innerSL ℝ (edp079GalerkinAccelerationLp hL
        (family.finite j).toGalerkinFamily (a j) t)).comp
        (edp079H02CurvatureCompletionToValueLp hL))‖ ≤
      edp079GalerkinAccelerationMajorant family a ν ε c U D j t * C := by
    intro t ht
    obtain ⟨hacc, F, hF, hpair⟩ := hpoint j t ht
    have heq : edp079GalerkinAccelerationLp hL (family.finite j).toGalerkinFamily (a j) t =
        hacc.toLp (edp079GalerkinFieldTT (family.finite j).toGalerkinFamily (a j) t) := by
      apply Lp.ext
      filter_upwards [edp079Galerkin_accelerationLp_ae hL
        (family.finite j).toGalerkinFamily (a j) t, hacc.coeFn_toLp] with x hx hy
      exact hx.trans hy.symm
    have hm : 0 ≤ edp079GalerkinAccelerationMajorant family a ν ε c U D j t := by
      unfold edp079GalerkinAccelerationMajorant
      exact Real.sqrt_nonneg _
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hm (by dsimp [C]; positivity))
    intro φ
    change ‖ρ * ⟪edp079GalerkinAccelerationLp hL
      (family.finite j).toGalerkinFamily (a j) t,
      edp079H02CurvatureCompletionToValueLp hL φ⟫_ℝ‖ ≤ _
    rw [heq, ← hpair φ]
    calc
      ‖F (edp079H02CurvatureCompletionToSlopeLp hL φ)‖ ≤
          ‖F‖ * ‖edp079H02CurvatureCompletionToSlopeLp hL φ‖ := F.le_opNorm _
      _ ≤ (edp079GalerkinAccelerationMajorant family a ν ε c U D j t *
          √edp079VirialA2TestConstant) *
          (‖edp079H02CurvatureCompletionToSlopeLp hL‖ * ‖φ‖) :=
        mul_le_mul hF ((edp079H02CurvatureCompletionToSlopeLp hL).le_opNorm φ)
          (norm_nonneg _) (mul_nonneg hm (Real.sqrt_nonneg _))
      _ = _ := by dsimp [C]; ring
  have hi := (edp079_galerkin_acceleration_curvature_dual_time_integrable (T := T) hL
    (family.finite j).toGalerkinFamily (a j) ρ (ha j)).2
  have hm : IntervalIntegrable (fun t =>
      (edp079GalerkinAccelerationMajorant family a ν ε c U D j t * C) ^ 2)
      volume 0 T := by
    simp_rw [mul_pow]
    exact (edp079Galerkin_accelerationMajorant_sq_intervalIntegrable family a hL.le hT
      ν ε c U D j).mul_const (C ^ 2)
  calc
    _ ≤ ∫ t in (0 : ℝ)..T,
        (edp079GalerkinAccelerationMajorant family a ν ε c U D j t * C) ^ 2 :=
      intervalIntegral.integral_mono_on hT hi hm (fun t ht =>
        pow_le_pow_left₀ (norm_nonneg (ρ • ((innerSL ℝ
          (edp079GalerkinAccelerationLp hL (family.finite j).toGalerkinFamily (a j) t)).comp
          (edp079H02CurvatureCompletionToValueLp hL)))) (hbound t ht) 2)
    _ = (∫ t in (0 : ℝ)..T,
        (edp079GalerkinAccelerationMajorant family a ν ε c U D j t) ^ 2) * C ^ 2 := by
      simp_rw [mul_pow]
      rw [intervalIntegral.integral_mul_const]
    _ ≤ B * C ^ 2 := mul_le_mul_of_nonneg_right (hint j) (sq_nonneg _)

#print axioms edp079_galerkin_acceleration_curvature_dual_time_integrable
#print axioms edp079_galerkin_acceleration_curvature_dual_uniform_L2_virial

end EDP079

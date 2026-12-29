module

public import MCDS.EDP079GalerkinModalBridgeP10
public import MCDS.EDP079WeakDualEstimateP10

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace EDP079

theorem edp079_galerkin_potential_memLp {L : ℝ} (hL : 0 < L)
    {N : ℕ} (basis : EDP079GalerkinFamily L N)
    (a : EDP079GalerkinTrajectory N) (Vprime : ℝ → ℝ)
    (hVp : Continuous Vprime) (t : ℝ) :
    MemLp (fun x => Vprime (edp079GalerkinField basis a t x)) 2
      (edp079P4SpaceMeasure L) := by
  have hu : ContinuousOn (edp079GalerkinField basis a t) (Set.uIcc 0 L) := by
    change ContinuousOn (fun x => ∑ i : Fin N, a.d t i * (basis.mode i).phi x) _
    exact continuousOn_finsetSum _ (fun i _ => ((basis.mode i).phi_continuousOn).const_mul _)
  have hu' : ContinuousOn (edp079GalerkinField basis a t) (Set.Icc 0 L) := by
    simpa only [Set.uIcc_of_le hL.le] using hu
  exact edp079P4_interval_memLp
    (hVp.continuousOn.comp hu' (fun _ _ => Set.mem_univ _)) 2

/-- Potential load in the finite physical weak equation. -/
noncomputable def edp079GalerkinPotentialLp {L : ℝ} (hL : 0 < L)
    {N : ℕ} (basis : EDP079GalerkinFamily L N)
    (a : EDP079GalerkinTrajectory N) (Vprime : ℝ → ℝ)
    (hVp : Continuous Vprime) (t : ℝ) : edp079P9SpatialLp L :=
  (edp079_galerkin_potential_memLp hL basis a Vprime hVp t).toLp
    (fun x => Vprime (edp079GalerkinField basis a t x))

private theorem spatial_pair {L : ℝ} (u v : edp079P9SpatialLp L)
    (f g : ℝ → ℝ)
    (hu : ∀ᵐ x ∂edp079P4SpaceMeasure L, u x = f x)
    (hv : ∀ᵐ x ∂edp079P4SpaceMeasure L, v x = g x) :
    ⟪u, v⟫_ℝ = ∫ x, f x * g x ∂edp079P4SpaceMeasure L := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu, hv] with x hx hy
  rw [Real.inner_apply, hx, hy]

/-- The intrinsic continuous force agrees with all physical weak
pairings on every regular clamped test. -/
theorem edp079_galerkin_weak_force_regular {L : ℝ} (hL : 0 < L)
    {N : ℕ} (basis : EDP079GalerkinFamily L N)
    (a : EDP079GalerkinTrajectory N) (ε ν γ κ c : ℝ)
    (Vprime : ℝ → ℝ) (hVp : Continuous Vprime) (t : ℝ)
    (φ : EDP079RegularClampedTest L) :
    edp079CurvatureWeakForceDual hL ε ν γ κ c
      (edp079GalerkinPhaseCurvature hL basis (a.d t))
      (edp079H02CurvatureCompletionToValueLp hL
        (edp079GalerkinPhaseCurvature hL basis (a.dVelocity t)))
      (edp079H02CurvatureCompletionToSlopeLp hL
        (edp079GalerkinPhaseCurvature hL basis (a.dVelocity t)))
      (edp079GalerkinPotentialLp hL basis a Vprime hVp t)
      (edp079GalerkinModeCurvature hL φ) =
    edp079GalerkinWeakPairings 0 ν γ ε κ c basis a Vprime t φ := by
  let u := edp079GalerkinPhaseCurvature hL basis (a.d t)
  let v := edp079GalerkinPhaseCurvature hL basis (a.dVelocity t)
  let w := edp079GalerkinModeCurvature hL φ
  let J := edp079H02CurvatureCompletionToValueLp hL
  let S := edp079H02CurvatureCompletionToSlopeLp hL
  have hwJ : J w = edp079H02ValueLp hL φ :=
    edp079H02_regular_curvatureCompletionToValueLp hL φ
  have hwS : S w = edp079H02SlopeLp hL φ :=
    edp079H02_regular_curvatureCompletionToSlopeLp hL φ
  have hu : ∀ᵐ x ∂edp079P4SpaceMeasure L,
      (u : edp079P9SpatialLp L) x = edp079GalerkinFieldXX basis a t x :=
    edp079_galerkin_phase_curvature_ae hL basis (a.d t)
  have hp : ∀ᵐ x ∂edp079P4SpaceMeasure L,
      S u x = edp079GalerkinFieldX basis a t x :=
    edp079_galerkin_phase_slope_ae hL basis (a.d t)
  have hv : ∀ᵐ x ∂edp079P4SpaceMeasure L,
      J v x = edp079GalerkinFieldT basis a t x :=
    edp079_galerkin_phase_value_ae hL basis (a.dVelocity t)
  have hvx : ∀ᵐ x ∂edp079P4SpaceMeasure L,
      S v x = edp079GalerkinFieldXT basis a t x :=
    edp079_galerkin_phase_slope_ae hL basis (a.dVelocity t)
  have hc : ⟪u, w⟫_ℝ = ∫ x, edp079GalerkinFieldXX basis a t x * φ.phixx x
      ∂edp079P4SpaceMeasure L :=
    spatial_pair _ _ _ _ hu (edp079H02CurvatureMemLp hL φ).coeFn_toLp
  have hs : ⟪S v, S w⟫_ℝ = ∫ x, edp079GalerkinFieldXT basis a t x * φ.phix x
      ∂edp079P4SpaceMeasure L := by
    rw [hwS]
    exact spatial_pair _ _ _ _ hvx (edp079H02SlopeMemLp hL φ).coeFn_toLp
  have hd : ⟪J v, J w⟫_ℝ = ∫ x, edp079GalerkinFieldT basis a t x * φ.phi x
      ∂edp079P4SpaceMeasure L := by
    rw [hwJ]
    exact spatial_pair _ _ _ _ hv (edp079H02ValueMemLp hL φ).coeFn_toLp
  have ht : ⟪S u, J w⟫_ℝ = ∫ x, edp079GalerkinFieldX basis a t x * φ.phi x
      ∂edp079P4SpaceMeasure L := by
    rw [hwJ]
    exact spatial_pair _ _ _ _ hp (edp079H02ValueMemLp hL φ).coeFn_toLp
  have hf : ⟪edp079GalerkinPotentialLp hL basis a Vprime hVp t, J w⟫_ℝ =
      ∫ x, Vprime (edp079GalerkinField basis a t x) * φ.phi x
        ∂edp079P4SpaceMeasure L := by
    rw [hwJ]
    exact spatial_pair _ _ _ _ (edp079_galerkin_potential_memLp hL basis a Vprime hVp t).coeFn_toLp
      (edp079H02ValueMemLp hL φ).coeFn_toLp
  have hn : edp079CurvatureIndurationPairing hL c u w =
      c * ((∫ x, (edp079GalerkinFieldX basis a t x * φ.phix x) *
        (edp079GalerkinFieldXX basis a t x) ^ 2 ∂edp079P4SpaceMeasure L) +
        ∫ x, (edp079GalerkinFieldX basis a t x) ^ 2 *
          (edp079GalerkinFieldXX basis a t x * φ.phixx x) ∂edp079P4SpaceMeasure L) := by
    unfold edp079CurvatureIndurationPairing
    rw [edp079_spectral_induration_pairing_eq_projections]
    simp only [edp079SpectralCurvature, edp079KelvinVoigtIndurationTest,
      (edp079SpectralSynthesis hL).apply_symm_apply, WithLp.toLp_fst,
      Real.sqrt_one, inv_one, one_smul]
    rw [hwS]
    congr 1
    congr 1
    · apply integral_congr_ae
      filter_upwards [hp, hu, (edp079H02SlopeMemLp hL φ).coeFn_toLp] with x hx hy hz
      change edp079H02SlopeLp hL φ x = φ.phix x at hz
      rw [hx, hy, hz]
    · apply integral_congr_ae
      filter_upwards [hp, hu, (edp079H02CurvatureMemLp hL φ).coeFn_toLp] with x hx hy hz
      change (w : edp079P9SpatialLp L) x = φ.phixx x at hz
      rw [hx, hy, hz]
  have hpot := (edp079_galerkin_potential_memLp hL basis a Vprime hVp t)
  have hφ := edp079H02ValueMemLp hL φ
  have hsu := Lp.memLp (edp079H02CurvatureCompletionToSlopeLp hL u)
  have hi₁ : Integrable (fun x => Vprime (edp079GalerkinField basis a t x) * φ.phi x)
      (edp079P4SpaceMeasure L) := hpot.integrable_mul hφ
  have hi₂ : Integrable (fun x => edp079GalerkinFieldX basis a t x * φ.phi x)
      (edp079P4SpaceMeasure L) := by
    exact ((hsu.ae_eq hp).integrable_mul hφ)
  rw [edp079_curvature_weak_force_dual_apply]
  change edp079CurvatureWeakForce hL ε ν γ κ c u (J v) (S v)
      (edp079GalerkinPotentialLp hL basis a Vprime hVp t) w = _
  rw [edp079CurvatureWeakForce, hc, hs, hd, ht, hf, hn]
  unfold edp079GalerkinWeakPairings
  simp only [zero_mul, zero_add]
  have heq : (fun x => (Vprime (edp079GalerkinField basis a t x) -
      κ * edp079GalerkinFieldX basis a t x) * φ.phi x) =
      (fun x => Vprime (edp079GalerkinField basis a t x) * φ.phi x) -
        (fun x => κ * (edp079GalerkinFieldX basis a t x * φ.phi x)) := by
    funext x
    simp only [Pi.sub_apply]
    ring
  rw [heq]
  have hint := integral_sub hi₁ (hi₂.const_mul κ)
  change (∫ x, ((fun x => Vprime (edp079GalerkinField basis a t x) * φ.phi x) -
      (fun x => κ * (edp079GalerkinFieldX basis a t x * φ.phi x))) x
      ∂edp079P4SpaceMeasure L) = _ at hint
  rw [hint, integral_const_mul]
  ring

/-- The projected intrinsic force is the weighted sum of the physical
modal forces, including the potential load. -/
theorem edp079_galerkin_projected_weak_force {L : ℝ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L) {N : ℕ}
    (a : EDP079GalerkinTrajectory N) (ε ν γ κ c : ℝ)
    (Vprime : ℝ → ℝ) (hVp : Continuous Vprime) (t : ℝ)
    (φ : edp079H02CurvatureCompletion hL) :
    let basis := (family.finite N).toGalerkinFamily
    let J := edp079H02CurvatureCompletionToValueLp hL
    let S := edp079H02CurvatureCompletionToSlopeLp hL
    let u := edp079GalerkinPhaseCurvature hL basis (a.d t)
    let v := edp079GalerkinPhaseCurvature hL basis (a.dVelocity t)
    edp079CurvatureWeakForceDual hL ε ν γ κ c u (J v) (S v)
      (edp079GalerkinPotentialLp hL basis a Vprime hVp t)
      (edp079GalerkinH02Projection hL family N φ) =
    ∑ i : Fin N, ⟪J φ, edp079H02ValueLp hL (basis.mode i)⟫_ℝ *
      edp079GalerkinWeakPairings 0 ν γ ε κ c basis a Vprime t (basis.mode i) := by
  dsimp only
  rw [edp079_galerkin_h02_projection_apply]
  simp only [edp079GalerkinPhaseCurvature, map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  have h := edp079_galerkin_weak_force_regular hL (family.finite N).toGalerkinFamily
    a ε ν γ κ c Vprime hVp t ((family.finite N).toGalerkinFamily.mode i)
  simp only [edp079GalerkinPhaseCurvature, map_sum, map_smul] at h
  rw [h]

/-- The modal ODE identifies mass-weighted acceleration with the negative
intrinsic force evaluated at the projected test. -/
theorem edp079_galerkin_acceleration_weak_force {L : ℝ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L) {N : ℕ}
    (a : EDP079GalerkinTrajectory N) (ρ ν γ ε κ c : ℝ)
    (Vprime : ℝ → ℝ) (hVp : Continuous Vprime) (t : ℝ)
    (hs : ∀ i : Fin N, edp079GalerkinTrajectoryModeResidual
      (family.finite N).toGalerkinFamily a ρ ν γ ε κ c Vprime t i = 0)
    (φ : edp079H02CurvatureCompletion hL) :
    let basis := (family.finite N).toGalerkinFamily
    let J := edp079H02CurvatureCompletionToValueLp hL
    let S := edp079H02CurvatureCompletionToSlopeLp hL
    let u := edp079GalerkinPhaseCurvature hL basis (a.d t)
    let v := edp079GalerkinPhaseCurvature hL basis (a.dVelocity t)
    ρ * ⟪edp079GalerkinAccelerationLp hL basis a t, J φ⟫_ℝ =
      - edp079CurvatureWeakForceDual hL ε ν γ κ c u (J v) (S v)
        (edp079GalerkinPotentialLp hL basis a Vprime hVp t)
        (edp079GalerkinH02Projection hL family N φ) := by
  dsimp only
  rw [edp079_galerkin_projected_weak_force]
  exact edp079_galerkin_ode_acceleration_coordinates hL family a
    ρ ν γ ε κ c Vprime hVp t hs φ

/-- Pointwise dual bound for mass-weighted acceleration, with no
dimension-dependent projection constant or fourth-order norm. -/
theorem edp079_galerkin_acceleration_dual_bound {L : ℝ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L) {N : ℕ}
    (a : EDP079GalerkinTrajectory N) (ρ ν γ ε κ c : ℝ)
    (Vprime : ℝ → ℝ) (hVp : Continuous Vprime) (t : ℝ)
    (hs : ∀ i : Fin N, edp079GalerkinTrajectoryModeResidual
      (family.finite N).toGalerkinFamily a ρ ν γ ε κ c Vprime t i = 0)
    (φ : edp079H02CurvatureCompletion hL) :
    let basis := (family.finite N).toGalerkinFamily
    let J := edp079H02CurvatureCompletionToValueLp hL
    let S := edp079H02CurvatureCompletionToSlopeLp hL
    let u := edp079GalerkinPhaseCurvature hL basis (a.d t)
    let v := edp079GalerkinPhaseCurvature hL basis (a.dVelocity t)
    let f := edp079GalerkinPotentialLp hL basis a Vprime hVp t
    |ρ * ⟪edp079GalerkinAccelerationLp hL basis a t, J φ⟫_ℝ| ≤
      (|ε| * ‖u‖ + |ν| * ‖S‖ * ‖S v‖ + |γ| * ‖J‖ * ‖J v‖ +
        |κ| * ‖S‖ * ‖J‖ * ‖u‖ + ‖J‖ * ‖f‖ +
        2 * |c| * L * ‖u‖ ^ 3) * ‖φ‖ := by
  dsimp only
  rw [edp079_galerkin_acceleration_weak_force hL family a ρ ν γ ε κ c Vprime hVp t hs,
    abs_neg, edp079_curvature_weak_force_dual_apply]
  calc
    _ ≤ _ := edp079_curvature_weak_force_bound hL ε ν γ κ c _ _ _ _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (edp079_galerkin_h02_projection_norm_le hL family N φ)
      positivity

#print axioms edp079_galerkin_weak_force_regular
#print axioms edp079_galerkin_potential_memLp
#print axioms edp079GalerkinPotentialLp
#print axioms edp079_galerkin_projected_weak_force
#print axioms edp079_galerkin_acceleration_weak_force
#print axioms edp079_galerkin_acceleration_dual_bound

end EDP079

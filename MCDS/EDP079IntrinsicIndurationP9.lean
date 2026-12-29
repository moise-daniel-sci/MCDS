module

public import MCDS.EDP079IntrinsicSpectralP9

@[expose] public section

open MeasureTheory
open scoped BoundedContinuousFunction InnerProductSpace

namespace EDP079

/-- The continuous slope representative reconstructed from a primary
spectral state. It is the primitive of its energy-space curvature. -/
noncomputable def edp079SpectralSlopeOnInterval {L ε : ℝ} (hL : 0 < L)
    (X : SpectralPhaseSpace) : ContinuousMap (Set.Icc (0 : ℝ) L) ℝ :=
  Classical.choose (Classical.choose_spec
    (edp079H02_curvatureCompletionToSlopeLp_has_representative hL
      (edp079SpectralCurvature (ε := ε) hL X)))

theorem edp079_spectral_slope_primitive {L ε : ℝ} (hL : 0 < L)
    (X : SpectralPhaseSpace) (x : Set.Icc (0 : ℝ) L) :
    edp079SpectralSlopeOnInterval (ε := ε) hL X x =
      ∫ y in (0 : ℝ)..x.1,
        ((edp079SpectralCurvature (ε := ε) hL X :
          edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) y := by
  exact (Classical.choose_spec (Classical.choose_spec
    (edp079H02_curvatureCompletionToSlopeLp_has_representative hL
      (edp079SpectralCurvature (ε := ε) hL X)))).2.2.1 x

/-- The selected slope is canonical, not dependent on the representative
chosen by the existence theorem. -/
theorem edp079_spectral_slope_eq_of_primitive {L ε : ℝ} (hL : 0 < L)
    (X : SpectralPhaseSpace) (v : ContinuousMap (Set.Icc (0 : ℝ) L) ℝ)
    (hv : ∀ x : Set.Icc (0 : ℝ) L,
      v x = ∫ y in (0 : ℝ)..x.1,
        ((edp079SpectralCurvature (ε := ε) hL X :
          edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) y) :
    v = edp079SpectralSlopeOnInterval (ε := ε) hL X := by
  ext x
  exact (hv x).trans (edp079_spectral_slope_primitive hL X x).symm

/-- The reconstructed slope is controlled by the curvature energy. -/
theorem edp079_spectral_slope_norm_le_curvature {L ε : ℝ} (hL : 0 < L)
    (X : SpectralPhaseSpace) :
    ‖edp079SpectralSlopeOnInterval (ε := ε) hL X‖ ≤
      Real.sqrt L * ‖(edp079SpectralCurvature (ε := ε) hL X :
        edp079H02CurvatureCompletion hL)‖ := by
  let z := edp079SpectralCurvature (ε := ε) hL X
  obtain ⟨φ, u, v, hcurv, hu, hv, hu₀, huL, hv₀, hvL, hderiv, hprimitive,
    hvalue⟩ := edp079H02_curvatureCompletion_has_clamped_representatives hL z
  have hzeroCurv : edp079H02CurvatureLp hL (edp079ZeroRegularClampedTest L) = 0 := by
    apply Lp.ext
    filter_upwards [(edp079H02CurvatureMemLp hL
      (edp079ZeroRegularClampedTest L)).coeFn_toLp,
      Lp.coeFn_zero ℝ 2 (edp079P4SpaceMeasure L)] with x hx hz
    change (edp079H02CurvatureMemLp hL
      (edp079ZeroRegularClampedTest L)).toLp
        (edp079ZeroRegularClampedTest L).phixx x = _
    rw [hx, hz]
    simp [edp079ZeroRegularClampedTest]
  have hzeroSlope :
      edp079H02SlopeContinuousMap hL (edp079ZeroRegularClampedTest L) = 0 := by
    ext x
    simp [edp079H02SlopeContinuousMap, edp079ZeroRegularClampedTest]
  have hbound (n : ℕ) :
      ‖edp079H02SlopeContinuousMap hL (φ n)‖ ≤
        Real.sqrt L * ‖edp079H02CurvatureLp hL (φ n)‖ := by
    have h := edp079H02_slope_continuousMap_dist_bound hL (φ n)
      (edp079ZeroRegularClampedTest L)
    simpa [hzeroSlope, hzeroCurv, dist_zero_right] using h
  have hlimit : ‖v‖ ≤ Real.sqrt L *
      ‖(z : Lp ℝ 2 (edp079P4SpaceMeasure L))‖ :=
    le_of_tendsto_of_tendsto' hv.norm (hcurv.norm.const_mul (Real.sqrt L)) hbound
  rw [edp079_spectral_slope_eq_of_primitive hL X v hprimitive] at hlimit
  exact hlimit

/-- The canonical continuous slope agrees with the existing completed
curvature-to-slope map in `L²`. -/
theorem edp079_spectral_slope_Lp {L ε : ℝ} (hL : 0 < L)
    (X : SpectralPhaseSpace) :
    edp079H02CurvatureCompletionToSlopeLp hL (edp079SpectralCurvature (ε := ε) hL X) =
      edp079H02ContinuousMapToValueLp hL (edp079SpectralSlopeOnInterval (ε := ε) hL X) := by
  exact (Classical.choose_spec (Classical.choose_spec
    (edp079H02_curvatureCompletionToSlopeLp_has_representative hL
      (edp079SpectralCurvature (ε := ε) hL X)))).2.1

/-- Globally bounded extension used only to integrate over the restricted
space measure. -/
noncomputable def edp079SpectralSlopeBounded {L ε : ℝ} (hL : 0 < L)
    (X : SpectralPhaseSpace) : ℝ →ᵇ ℝ :=
  (BoundedContinuousFunction.mkOfCompact
    (edp079SpectralSlopeOnInterval (ε := ε) hL X)).compContinuous
      ⟨Set.projIcc 0 L hL.le, continuous_projIcc⟩

theorem edp079_spectral_slope_bounded_norm_le_curvature {L ε : ℝ}
    (hL : 0 < L) (X : SpectralPhaseSpace) :
    ‖edp079SpectralSlopeBounded (ε := ε) hL X‖ ≤
      Real.sqrt L * ‖(edp079SpectralCurvature (ε := ε) hL X :
        edp079H02CurvatureCompletion hL)‖ := by
  apply (BoundedContinuousFunction.norm_le
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).2
  intro x
  exact (ContinuousMap.norm_coe_le_norm
    (edp079SpectralSlopeOnInterval (ε := ε) hL X)
      (Set.projIcc 0 L hL.le x)).trans
        (edp079_spectral_slope_norm_le_curvature hL X)

theorem edp079_spectral_curvature_norm_le_phase {L ε : ℝ}
    (hL : 0 < L) (X : SpectralPhaseSpace) :
    ‖edp079SpectralCurvature (ε := ε) hL X‖ ≤
      (Real.sqrt ε)⁻¹ * ‖X‖ := by
  rw [edp079SpectralCurvature, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  exact mul_le_mul_of_nonneg_left
    ((WithLp.norm_fst_le _ (edp079SpectralSynthesis hL X)).trans_eq
      ((edp079SpectralSynthesis hL).norm_map X))
    (inv_nonneg.mpr (Real.sqrt_nonneg _))

/-- Modal coefficients of the reconstructed displacement are the
curvature-basis coefficients divided by the square root eigenvalue. -/
theorem edp079_spectral_displacement_coefficient_of_curvature {L : ℝ}
    (hL : 0 < L) (z : edp079H02CurvatureCompletion hL) (k : ℕ) :
    ⟪edp079H02ValueLp hL (clampedTestMode hL k),
      edp079H02CurvatureCompletionToValueLp hL z⟫_ℝ =
      (Real.sqrt (clampedEigenvalue L k))⁻¹ *
        (edp079SpectralCurvatureBasis hL).repr z k := by
  let inst : CompleteSpace (edp079H02CurvatureCompletion hL) :=
    edp079H02_curvatureCompletion_complete hL
  let J := edp079H02CurvatureCompletionToValueLp hL
  let v := edp079H02ValueLp hL (clampedTestMode hL k)
  let w := edp079H02ClampedModeCurvatureCompletion hL k
  let lam := clampedEigenvalue L k
  have hlam : 0 < lam := clampedEigenvalue_pos hL k
  have hs : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.2 hlam).ne'
  have hs2 : (Real.sqrt lam) ^ 2 = lam := Real.sq_sqrt hlam.le
  have hcoeff : (edp079SpectralCurvatureBasis hL).repr z k =
      (Real.sqrt lam)⁻¹ * ⟪w, z⟫_ℝ := by
    rw [HilbertBasis.repr_apply_apply, edp079_spectralCurvatureBasis_apply]
    change ⟪(Real.sqrt lam)⁻¹ • w, z⟫_ℝ = _
    exact real_inner_smul_left w z (Real.sqrt lam)⁻¹
  have hadj : J.adjoint v = lam⁻¹ • w := by
    exact edp079H02_spatialGreenOperator_adjoint_clampedMode hL k
  change ⟪v, J z⟫_ℝ = (Real.sqrt lam)⁻¹ * _
  rw [← J.adjoint_inner_left z v, hadj,
    real_inner_smul_left w z lam⁻¹, hcoeff]
  field_simp
  rw [hs2]
  ring

/-- The displacement projection has exactly the primary spectral amplitudes. -/
theorem edp079_spectral_displacement_coefficient {L ε : ℝ} (hL : 0 < L)
    (X : SpectralPhaseSpace) (k : ℕ) :
    ⟪edp079SpectralValueBasis hL k, edp079SpectralDisplacement (ε := ε) hL X⟫_ℝ =
      edp079SpectralAmplitude (L := L) (ε := ε) X k := by
  let inst : CompleteSpace (edp079H02CurvatureCompletion hL) :=
    edp079H02_curvatureCompletion_complete hL
  rw [edp079_spectralValueBasis_apply, edp079SpectralDisplacement,
    edp079_spectral_displacement_coefficient_of_curvature]
  have hrepr : (edp079SpectralCurvatureBasis hL).repr
      (edp079SpectralCurvature (ε := ε) hL X) k =
      (Real.sqrt ε)⁻¹ * X.fst k := by
    simp [edp079SpectralCurvature, edp079SpectralSynthesis,
      LinearIsometryEquiv.withLpProdCongr]
  rw [hrepr]
  simp [edp079SpectralAmplitude, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm]

/-- The velocity projection has exactly the primary velocity amplitudes. -/
theorem edp079_spectral_velocity_coefficient {L ρ : ℝ} (hL : 0 < L)
    (X : SpectralPhaseSpace) (k : ℕ) :
    ⟪edp079SpectralValueBasis hL k, edp079SpectralVelocity (ρ := ρ) hL X⟫_ℝ =
      edp079SpectralVelocityAmplitude (ρ := ρ) X k := by
  let inst : CompleteSpace (edp079H02CurvatureCompletion hL) :=
    edp079H02_curvatureCompletion_complete hL
  rw [← HilbertBasis.repr_apply_apply]
  simp [edp079SpectralVelocity, edp079SpectralVelocityAmplitude,
    edp079SpectralSynthesis, LinearIsometryEquiv.withLpProdCongr]

/-- Modal displacement coefficients determine every component of a spatial
Sobolev triplet, provided that triplet belongs to the completed energy space. -/
theorem edp079_spectral_sobolev_triplet_of_modal_coefficients
    {L ε : ℝ} (hL : 0 < L) (X : SpectralPhaseSpace)
    (u p w : edp079P9SpatialLp L)
    (htriplet : (u, p, w) ∈ (edp079P9SobolevTripletMap hL).range)
    (hcoeff : ∀ k, ⟪edp079SpectralValueBasis hL k, u⟫_ℝ =
      edp079SpectralAmplitude (L := L) (ε := ε) X k) :
    u = edp079SpectralDisplacement (ε := ε) hL X ∧
    p = edp079H02CurvatureCompletionToSlopeLp hL
      (edp079SpectralCurvature (ε := ε) hL X) ∧
    w = (edp079SpectralCurvature (ε := ε) hL X : edp079P9SpatialLp L) := by
  have hu : u = edp079SpectralDisplacement (ε := ε) hL X := by
    apply (edp079SpectralValueBasis hL).repr.injective
    ext k
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
      hcoeff, edp079_spectral_displacement_coefficient]
  obtain ⟨z, hz⟩ := htriplet
  have hzvalue : edp079H02CurvatureCompletionToValueLp hL z = u := by
    exact congrArg Prod.fst hz
  have hzident : z = edp079SpectralCurvature (ε := ε) hL X := by
    apply edp079H02_curvatureCompletionToValueLp_injective hL
    exact hzvalue.trans hu
  subst z
  have hpw := congrArg Prod.snd hz
  exact ⟨hu, (congrArg Prod.fst hpw).symm, (congrArg Prod.snd hpw).symm⟩

theorem edp079_spectral_slope_bounded_ae {L ε : ℝ} (hL : 0 < L)
    (X : SpectralPhaseSpace) :
    ∀ᵐ x ∂edp079P4SpaceMeasure L,
      (edp079H02CurvatureCompletionToSlopeLp hL
        (edp079SpectralCurvature (ε := ε) hL X)) x =
      edp079SpectralSlopeBounded (ε := ε) hL X x := by
  rw [edp079_spectral_slope_Lp]
  exact BoundedContinuousFunction.coeFn_toLp (E := ℝ) (2 : ENNReal)
    (edp079P4SpaceMeasure L) ℝ (edp079SpectralSlopeBounded (ε := ε) hL X)

/-- The phase-space test corresponding to a regular clamped spatial test,
with zero velocity component. -/
noncomputable def edp079SpectralRegularTestState {L ε : ℝ} (hL : 0 < L)
    (φ : EDP079RegularClampedTest L) : SpectralPhaseSpace :=
  (edp079SpectralSynthesis hL).symm (WithLp.toLp 2
    (Real.sqrt ε • edp079H02CurvatureCoreIntoCompletion hL
      ⟨edp079H02CurvatureLp hL φ, Submodule.subset_span ⟨φ, rfl⟩⟩,
      (0 : edp079P9SpatialLp L)))

theorem edp079_spectral_regular_test_curvature {L ε : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (φ : EDP079RegularClampedTest L) :
    edp079SpectralCurvature (ε := ε) hL
        (edp079SpectralRegularTestState (ε := ε) hL φ) =
      edp079H02CurvatureCoreIntoCompletion hL
        ⟨edp079H02CurvatureLp hL φ, Submodule.subset_span ⟨φ, rfl⟩⟩ := by
  unfold edp079SpectralCurvature edp079SpectralRegularTestState
  rw [(edp079SpectralSynthesis hL).apply_symm_apply]
  change (Real.sqrt ε)⁻¹ • (Real.sqrt ε •
    edp079H02CurvatureCoreIntoCompletion hL
      ⟨edp079H02CurvatureLp hL φ, Submodule.subset_span ⟨φ, rfl⟩⟩) = _
  rw [smul_smul, inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.2 hε)), one_smul]

theorem edp079_spectral_regular_test_projections_ae {L ε : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (φ : EDP079RegularClampedTest L) :
    ∀ᵐ x ∂edp079P4SpaceMeasure L,
      φ.phix x = edp079SpectralSlopeBounded (ε := ε) hL
        (edp079SpectralRegularTestState (ε := ε) hL φ) x ∧
      φ.phixx x = (((edp079SpectralCurvature (ε := ε) hL
        (edp079SpectralRegularTestState (ε := ε) hL φ) :
        edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x) := by
  have hs := edp079_spectral_slope_bounded_ae (ε := ε) hL
    (edp079SpectralRegularTestState (ε := ε) hL φ)
  rw [edp079_spectral_regular_test_curvature hL hε φ,
    edp079H02_regular_curvatureCompletionToSlopeLp hL φ] at hs
  have hw : ((edp079SpectralCurvature (ε := ε) hL
      (edp079SpectralRegularTestState (ε := ε) hL φ) :
      edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) =
      edp079H02CurvatureLp hL φ := by
    rw [edp079_spectral_regular_test_curvature hL hε φ]
    rfl
  filter_upwards [hs, (edp079H02SlopeMemLp hL φ).coeFn_toLp,
    (edp079H02CurvatureMemLp hL φ).coeFn_toLp] with x hsx hpx hwx
  constructor
  · exact hpx.symm.trans hsx
  · rw [hw]
    exact hwx.symm

theorem edp079_spectral_curvature_add {L ε : ℝ} (hL : 0 < L)
    (X Y : SpectralPhaseSpace) :
    edp079SpectralCurvature (ε := ε) hL (X + Y) =
      edp079SpectralCurvature (ε := ε) hL X +
        edp079SpectralCurvature (ε := ε) hL Y := by
  simp only [edp079SpectralCurvature, map_add]
  change (Real.sqrt ε)⁻¹ • ((edp079SpectralSynthesis hL X).fst +
    (edp079SpectralSynthesis hL Y).fst) = _
  exact smul_add _ _ _

theorem edp079_spectral_slope_add_ae {L ε : ℝ} (hL : 0 < L)
    (X Y : SpectralPhaseSpace) :
    ∀ᵐ x ∂edp079P4SpaceMeasure L,
      edp079SpectralSlopeBounded (ε := ε) hL (X + Y) x =
        edp079SpectralSlopeBounded (ε := ε) hL X x +
          edp079SpectralSlopeBounded (ε := ε) hL Y x := by
  let S := edp079H02CurvatureCompletionToSlopeLp hL
  let zX := edp079SpectralCurvature (ε := ε) hL X
  let zY := edp079SpectralCurvature (ε := ε) hL Y
  have hs : S (edp079SpectralCurvature (ε := ε) hL (X + Y)) = S zX + S zY := by
    rw [edp079_spectral_curvature_add, map_add]
  filter_upwards [edp079_spectral_slope_bounded_ae hL (X + Y),
    edp079_spectral_slope_bounded_ae hL X, edp079_spectral_slope_bounded_ae hL Y,
    Lp.coeFn_add (S zX) (S zY)] with x hXY hX hY hadd
  rw [hs] at hXY
  rw [hadd] at hXY
  change (S zX) x + (S zY) x = _ at hXY
  change (S zX) x = _ at hX
  change (S zY) x = _ at hY
  rw [hX, hY] at hXY
  exact hXY.symm

theorem edp079_spectral_curvature_smul {L ε : ℝ} (hL : 0 < L)
    (a : ℝ) (X : SpectralPhaseSpace) :
    edp079SpectralCurvature (ε := ε) hL (a • X) =
      a • edp079SpectralCurvature (ε := ε) hL X := by
  simp only [edp079SpectralCurvature, map_smul]
  change (Real.sqrt ε)⁻¹ • (a • (edp079SpectralSynthesis hL X).fst) = _
  exact smul_comm _ _ _

/-- The slope evaluation is the `L²` pairing of curvature with an
interval indicator. -/
theorem edp079_spectral_slope_eval_inner {L ε : ℝ} (hL : 0 < L)
    (X : SpectralPhaseSpace) (x : Set.Icc (0 : ℝ) L) :
    edp079SpectralSlopeOnInterval (ε := ε) hL X x =
      ⟪((edp079SpectralCurvature (ε := ε) hL X :
        edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)),
        edp079H02IntervalIndicatorLp hL 0 x.1⟫_ℝ := by
  let w : Lp ℝ 2 (edp079P4SpaceMeasure L) :=
    (edp079SpectralCurvature (ε := ε) hL X : edp079H02CurvatureCompletion hL)
  have h := edp079H02_inner_eq_intervalIntegral hL (a := 0) (b := x.1)
    le_rfl x.2.1 x.2.2 (Lp.memLp w)
  rw [Lp.toLp_coeFn] at h
  exact (edp079_spectral_slope_primitive hL X x).trans h.symm

/-- The canonical continuous slope is linear, not merely linear almost
everywhere. -/
theorem edp079_spectral_slope_on_interval_add {L ε : ℝ} (hL : 0 < L)
    (X Y : SpectralPhaseSpace) :
    edp079SpectralSlopeOnInterval (ε := ε) hL (X + Y) =
      edp079SpectralSlopeOnInterval (ε := ε) hL X +
        edp079SpectralSlopeOnInterval (ε := ε) hL Y := by
  ext x
  simp only [ContinuousMap.add_apply, edp079_spectral_slope_eval_inner]
  rw [edp079_spectral_curvature_add]
  change ⟪((edp079SpectralCurvature (ε := ε) hL X :
      edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) +
    ((edp079SpectralCurvature (ε := ε) hL Y :
      edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)),
    edp079H02IntervalIndicatorLp hL 0 x.1⟫_ℝ = _
  rw [inner_add_left]

theorem edp079_spectral_slope_on_interval_smul {L ε : ℝ} (hL : 0 < L)
    (a : ℝ) (X : SpectralPhaseSpace) :
    edp079SpectralSlopeOnInterval (ε := ε) hL (a • X) =
      a • edp079SpectralSlopeOnInterval (ε := ε) hL X := by
  ext x
  simp only [ContinuousMap.smul_apply, smul_eq_mul, edp079_spectral_slope_eval_inner]
  rw [edp079_spectral_curvature_smul]
  change ⟪a • ((edp079SpectralCurvature (ε := ε) hL X :
      edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)),
    edp079H02IntervalIndicatorLp hL 0 x.1⟫_ℝ = _
  rw [real_inner_smul_left]

theorem edp079_spectral_slope_bounded_add {L ε : ℝ} (hL : 0 < L)
    (X Y : SpectralPhaseSpace) :
    edp079SpectralSlopeBounded (ε := ε) hL (X + Y) =
      edp079SpectralSlopeBounded (ε := ε) hL X +
        edp079SpectralSlopeBounded (ε := ε) hL Y := by
  ext x
  change edp079SpectralSlopeOnInterval (ε := ε) hL (X + Y) (Set.projIcc 0 L hL.le x) =
    edp079SpectralSlopeOnInterval (ε := ε) hL X (Set.projIcc 0 L hL.le x) +
      edp079SpectralSlopeOnInterval (ε := ε) hL Y (Set.projIcc 0 L hL.le x)
  rw [edp079_spectral_slope_on_interval_add]
  rfl

theorem edp079_spectral_slope_bounded_smul {L ε : ℝ} (hL : 0 < L)
    (a : ℝ) (X : SpectralPhaseSpace) :
    edp079SpectralSlopeBounded (ε := ε) hL (a • X) =
      a • edp079SpectralSlopeBounded (ε := ε) hL X := by
  ext x
  change edp079SpectralSlopeOnInterval (ε := ε) hL (a • X) (Set.projIcc 0 L hL.le x) =
    a * edp079SpectralSlopeOnInterval (ε := ε) hL X (Set.projIcc 0 L hL.le x)
  rw [edp079_spectral_slope_on_interval_smul]
  rfl

/-- The slope reconstruction is globally Lipschitz from the spectral
energy phase to bounded continuous functions. -/
theorem edp079_spectral_slope_bounded_difference_le {L ε : ℝ} (hL : 0 < L)
    (X Y : SpectralPhaseSpace) :
    ‖edp079SpectralSlopeBounded (ε := ε) hL X -
      edp079SpectralSlopeBounded (ε := ε) hL Y‖ ≤
      Real.sqrt L * (Real.sqrt ε)⁻¹ * ‖X - Y‖ := by
  have hneg : edp079SpectralSlopeBounded (ε := ε) hL (-Y) =
      -edp079SpectralSlopeBounded (ε := ε) hL Y := by
    ext x
    have h := congrArg (fun f : ℝ →ᵇ ℝ => f x)
      (edp079_spectral_slope_bounded_smul (ε := ε) hL (-1) Y)
    simpa using h
  have hsub : edp079SpectralSlopeBounded (ε := ε) hL (X - Y) =
      edp079SpectralSlopeBounded (ε := ε) hL X -
        edp079SpectralSlopeBounded (ε := ε) hL Y := by
    rw [sub_eq_add_neg, edp079_spectral_slope_bounded_add, hneg, sub_eq_add_neg]
  rw [← hsub]
  exact (edp079_spectral_slope_bounded_norm_le_curvature hL (X - Y)).trans
    (by
      have h := edp079_spectral_curvature_norm_le_phase (ε := ε) hL (X - Y)
      nlinarith [Real.sqrt_nonneg L])

theorem edp079_spectral_slope_smul_ae {L ε : ℝ} (hL : 0 < L)
    (a : ℝ) (X : SpectralPhaseSpace) :
    ∀ᵐ x ∂edp079P4SpaceMeasure L,
      edp079SpectralSlopeBounded (ε := ε) hL (a • X) x =
        a * edp079SpectralSlopeBounded (ε := ε) hL X x := by
  let S := edp079H02CurvatureCompletionToSlopeLp hL
  let z := edp079SpectralCurvature (ε := ε) hL X
  have hs : S (edp079SpectralCurvature (ε := ε) hL (a • X)) = a • S z := by
    rw [edp079_spectral_curvature_smul, map_smul]
  filter_upwards [edp079_spectral_slope_bounded_ae hL (a • X),
    edp079_spectral_slope_bounded_ae hL X, Lp.coeFn_smul a (S z)] with x ha hx hsmul
  rw [hs, hsmul] at ha
  change a * (S z) x = _ at ha
  change (S z) x = _ at hx
  rw [hx] at ha
  exact ha.symm

/-- The nonlinear stored-energy density is integrable for every primary
finite-energy state, without requiring fourth derivatives. -/
theorem edp079_spectral_induration_density_integrable {L ε : ℝ}
    (hL : 0 < L) (X : SpectralPhaseSpace) :
    Integrable (fun x => (edp079SpectralSlopeBounded (ε := ε) hL X x) ^ 2 *
      (((edp079SpectralCurvature (ε := ε) hL X :
        edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x) ^ 2)
      (edp079P4SpaceMeasure L) := by
  let w : Lp ℝ 2 (edp079P4SpaceMeasure L) :=
    (edp079SpectralCurvature (ε := ε) hL X : edp079H02CurvatureCompletion hL)
  let p := edp079SpectralSlopeBounded (ε := ε) hL X
  have hw : Integrable (fun x => (w x) ^ 2) (edp079P4SpaceMeasure L) :=
    (Lp.memLp w).integrable_sq
  have hp : AEStronglyMeasurable (fun x => (p x) ^ 2) (edp079P4SpaceMeasure L) :=
    (p.continuous.pow 2).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂edp079P4SpaceMeasure L, ‖(p x) ^ 2‖ ≤ ‖p‖ ^ 2 := by
    filter_upwards with x
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (BoundedContinuousFunction.norm_coe_le_norm p x) 2
  exact hw.bdd_mul hp hbound

/-- Nonlinear bending energy as a scalar function of the primary phase. -/
noncomputable def edp079SpectralIndurationEnergy {L ε : ℝ} (hL : 0 < L)
    (c : ℝ) (X : SpectralPhaseSpace) : ℝ :=
  c / 2 * ∫ x, (edp079SpectralSlopeBounded (ε := ε) hL X x) ^ 2 *
    (((edp079SpectralCurvature (ε := ε) hL X :
      edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x) ^ 2
    ∂edp079P4SpaceMeasure L

/-- If spatial slope and curvature are the projections of a phase, their
usual induration energy is exactly the intrinsic spectral functional. -/
theorem edp079_spectral_induration_energy_eq_of_projections {L ε : ℝ} (hL : 0 < L)
    (c : ℝ) (X : SpectralPhaseSpace)
    (p w : Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hp : p = edp079H02CurvatureCompletionToSlopeLp hL
      (edp079SpectralCurvature (ε := ε) hL X))
    (hw : w = (edp079SpectralCurvature (ε := ε) hL X :
      edp079H02CurvatureCompletion hL)) :
    edp079SpectralIndurationEnergy (ε := ε) hL c X =
      c / 2 * ∫ x, (p x) ^ 2 * (w x) ^ 2 ∂edp079P4SpaceMeasure L := by
  have hpae : ∀ᵐ x ∂edp079P4SpaceMeasure L,
      p x = edp079SpectralSlopeBounded (ε := ε) hL X x := by
    rw [hp]
    exact edp079_spectral_slope_bounded_ae hL X
  unfold edp079SpectralIndurationEnergy
  congr 1
  apply integral_congr_ae
  filter_upwards [hpae] with x hx
  rw [hx, hw]

theorem edp079_spectral_induration_energy_nonneg {L ε : ℝ} (hL : 0 < L)
    (c : ℝ) (hc : 0 ≤ c) (X : SpectralPhaseSpace) :
    0 ≤ edp079SpectralIndurationEnergy (ε := ε) hL c X := by
  apply mul_nonneg (by positivity)
  apply integral_nonneg
  intro x
  exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The nonlinear energy is bounded by the squared slope and curvature norms. -/
theorem edp079_spectral_induration_energy_bound {L ε : ℝ} (hL : 0 < L)
    (c : ℝ) (X : SpectralPhaseSpace) :
    |edp079SpectralIndurationEnergy (ε := ε) hL c X| ≤
      (|c| / 2) * ‖edp079SpectralSlopeBounded (ε := ε) hL X‖ ^ 2 *
        ‖(edp079SpectralCurvature (ε := ε) hL X :
          edp079H02CurvatureCompletion hL)‖ ^ 2 := by
  let w : Lp ℝ 2 (edp079P4SpaceMeasure L) :=
    (edp079SpectralCurvature (ε := ε) hL X : edp079H02CurvatureCompletion hL)
  let p := edp079SpectralSlopeBounded (ε := ε) hL X
  have hw : Integrable (fun x => (w x) ^ 2) (edp079P4SpaceMeasure L) :=
    (Lp.memLp w).integrable_sq
  have hI : (∫ x, (p x) ^ 2 * (w x) ^ 2 ∂edp079P4SpaceMeasure L) ≤
      ‖p‖ ^ 2 * ‖w‖ ^ 2 := by
    calc
      _ ≤ ∫ x, ‖p‖ ^ 2 * (w x) ^ 2 ∂edp079P4SpaceMeasure L := by
        apply integral_mono_ae (edp079_spectral_induration_density_integrable hL X)
          (hw.const_mul _)
        filter_upwards with x
        exact mul_le_mul_of_nonneg_right
          (by
            simpa only [Real.norm_eq_abs, sq_abs] using
              pow_le_pow_left₀ (norm_nonneg (p x))
                (BoundedContinuousFunction.norm_coe_le_norm p x) 2)
          (sq_nonneg _)
      _ = ‖p‖ ^ 2 * ‖w‖ ^ 2 := by
        rw [integral_const_mul, ← edp079_memLp_norm_sq_integral (Lp.memLp w),
          Lp.toLp_coeFn]
  have hnonneg : 0 ≤ ∫ x, (p x) ^ 2 * (w x) ^ 2 ∂edp079P4SpaceMeasure L :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  change |c / 2 * (∫ x, (p x) ^ 2 * (w x) ^ 2
    ∂edp079P4SpaceMeasure L)| ≤ _
  rw [abs_mul, abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num),
    abs_of_nonneg hnonneg]
  calc
    _ ≤ (|c| / 2) * (‖p‖ ^ 2 * ‖w‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hI (by positivity)
    _ = _ := by
      dsimp [p, w]
      ring

/-- The intrinsic nonlinear energy has quartic growth in the phase norm. -/
theorem edp079_spectral_induration_energy_phase_bound {L ε : ℝ} (hL : 0 < L)
    (c : ℝ) (X : SpectralPhaseSpace) :
    |edp079SpectralIndurationEnergy (ε := ε) hL c X| ≤
      (|c| / 2) * L * ((Real.sqrt ε)⁻¹) ^ 4 * ‖X‖ ^ 4 := by
  let p := edp079SpectralSlopeBounded (ε := ε) hL X
  let z := edp079SpectralCurvature (ε := ε) hL X
  have hp : ‖p‖ ^ 2 ≤ L * ‖z‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg p)
      (edp079_spectral_slope_bounded_norm_le_curvature hL X) 2
    simpa [p, z, mul_pow, Real.sq_sqrt hL.le] using h
  have hz : ‖z‖ ^ 4 ≤ ((Real.sqrt ε)⁻¹) ^ 4 * ‖X‖ ^ 4 := by
    have h := pow_le_pow_left₀ (norm_nonneg z)
      (edp079_spectral_curvature_norm_le_phase hL X) 4
    simpa [z, mul_pow] using h
  calc
    _ ≤ (|c| / 2) * ‖p‖ ^ 2 * ‖z‖ ^ 2 :=
      edp079_spectral_induration_energy_bound hL c X
    _ ≤ (|c| / 2) * (L * ‖z‖ ^ 2) * ‖z‖ ^ 2 := by
      gcongr
    _ = (|c| / 2) * L * ‖z‖ ^ 4 := by ring
    _ ≤ (|c| / 2) * L *
        (((Real.sqrt ε)⁻¹) ^ 4 * ‖X‖ ^ 4) :=
      mul_le_mul_of_nonneg_left hz (mul_nonneg (by positivity) hL.le)
    _ = _ := by ring

/-- Cauchy--Schwarz for the integral of the absolute product of two `L²` fields. -/
theorem edp079_integral_abs_mul_le_L2_norm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (w v : Lp ℝ 2 μ) :
    (∫ x, ‖w x‖ * ‖v x‖ ∂μ) ≤ ‖w‖ * ‖v‖ := by
  let hw : MemLp (fun x => ‖w x‖) 2 μ := (Lp.memLp w).norm
  let hv : MemLp (fun x => ‖v x‖) 2 μ := (Lp.memLp v).norm
  let aw : Lp ℝ 2 μ := hw.toLp _
  let av : Lp ℝ 2 μ := hv.toLp _
  have hnw : ‖aw‖ = ‖w‖ := by
    have hsq : ‖aw‖ ^ 2 = ‖w‖ ^ 2 := by
      have h := edp079_memLp_norm_sq_integral (Lp.memLp w)
      rw [Lp.toLp_coeFn] at h
      rw [edp079_memLp_norm_sq_integral hw, h]
      apply integral_congr_ae
      filter_upwards with x
      simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg aw, norm_nonneg w]
  have hnv : ‖av‖ = ‖v‖ := by
    have hsq : ‖av‖ ^ 2 = ‖v‖ ^ 2 := by
      have h := edp079_memLp_norm_sq_integral (Lp.memLp v)
      rw [Lp.toLp_coeFn] at h
      rw [edp079_memLp_norm_sq_integral hv, h]
      apply integral_congr_ae
      filter_upwards with x
      simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg av, norm_nonneg v]
  have hinner : ⟪aw, av⟫_ℝ = ∫ x, ‖w x‖ * ‖v x‖ ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hw.coeFn_toLp, hv.coeFn_toLp] with x hx hy
    change (hv.toLp (fun x => ‖v x‖)) x * (hw.toLp (fun x => ‖w x‖)) x = _
    rw [hx, hy, mul_comm]
  rw [← hinner, ← hnw, ← hnv]
  exact real_inner_le_norm aw av

/-- An `L∞` coefficient acts boundedly on products of two `L²` fields. -/
theorem edp079_integral_bounded_mul_L2_le {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [OpensMeasurableSpace α] {μ : Measure α}
    (p : α →ᵇ ℝ) (w v : Lp ℝ 2 μ) :
    |∫ x, p x * (w x * v x) ∂μ| ≤ ‖p‖ * ‖w‖ * ‖v‖ := by
  have hwv : Integrable (fun x => w x * v x) μ :=
    (Lp.memLp w).integrable_mul (Lp.memLp v)
  have hnorm : Integrable (fun x => ‖w x‖ * ‖v x‖) μ := by
    simpa only [norm_mul] using hwv.norm
  have hpoint : ∀ᵐ x ∂μ, ‖p x * (w x * v x)‖ ≤
      ‖p‖ * (‖w x‖ * ‖v x‖) := by
    filter_upwards with x
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right
      (BoundedContinuousFunction.norm_coe_le_norm p x) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  calc
    _ = ‖∫ x, p x * (w x * v x) ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖p x * (w x * v x)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖p‖ * (‖w x‖ * ‖v x‖) ∂μ := by
      apply integral_mono_ae
      · exact (hwv.bdd_mul p.continuous.aestronglyMeasurable
          (Filter.Eventually.of_forall fun x =>
            BoundedContinuousFunction.norm_coe_le_norm p x)).norm
      · exact hnorm.const_mul _
      · exact hpoint
    _ = ‖p‖ * (∫ x, ‖w x‖ * ‖v x‖ ∂μ) := integral_const_mul _ _
    _ ≤ ‖p‖ * (‖w‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (edp079_integral_abs_mul_le_L2_norm w v) (norm_nonneg _)
    _ = _ := by ring

/-- Products of two bounded coefficients and two `L²` fields are integrable. -/
theorem edp079_integrable_bounded_mul_L2_mul {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [OpensMeasurableSpace α] {μ : Measure α}
    (p q : α →ᵇ ℝ) (w v : Lp ℝ 2 μ) :
    Integrable (fun x => (p x * q x) * (w x * v x)) μ := by
  have h := ((Lp.memLp w).integrable_mul (Lp.memLp v)).bdd_mul
    (p * q).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x =>
      BoundedContinuousFunction.norm_coe_le_norm (p * q) x)
  simpa only [FunLike.coe_mul, Pi.mul_apply] using h

/-- Directional variation of the quartic bending density for bounded slopes
and square-integrable curvatures. -/
theorem edp079_induration_integral_hasDerivAt {L : ℝ}
    (p q : ℝ →ᵇ ℝ) (w v : Lp ℝ 2 (edp079P4SpaceMeasure L)) :
    HasDerivAt
      (fun t : ℝ => ∫ x, (p x + t * q x) ^ 2 * (w x + t * v x) ^ 2
        ∂edp079P4SpaceMeasure L)
      (2 * (∫ x, (p x * q x) * (w x) ^ 2 ∂edp079P4SpaceMeasure L) +
        2 * (∫ x, (p x) ^ 2 * (w x * v x) ∂edp079P4SpaceMeasure L)) 0 := by
  let A : ℝ → ℝ := fun x => (p x) ^ 2 * (w x) ^ 2
  let B : ℝ → ℝ := fun x => (p x * q x) * (w x) ^ 2
  let C : ℝ → ℝ := fun x => (p x) ^ 2 * (w x * v x)
  let D : ℝ → ℝ := fun x => (q x) ^ 2 * (w x) ^ 2
  let E : ℝ → ℝ := fun x => (p x * q x) * (w x * v x)
  let F : ℝ → ℝ := fun x => (p x) ^ 2 * (v x) ^ 2
  let G : ℝ → ℝ := fun x => (p x * q x) * (v x) ^ 2
  let H : ℝ → ℝ := fun x => (q x) ^ 2 * (w x * v x)
  let J : ℝ → ℝ := fun x => (q x) ^ 2 * (v x) ^ 2
  have hA : Integrable A (edp079P4SpaceMeasure L) := by
    simpa only [A, pow_two] using edp079_integrable_bounded_mul_L2_mul p p w w
  have hB : Integrable B (edp079P4SpaceMeasure L) := by
    simpa only [B, pow_two] using edp079_integrable_bounded_mul_L2_mul p q w w
  have hC : Integrable C (edp079P4SpaceMeasure L) := by
    simpa only [C, pow_two] using edp079_integrable_bounded_mul_L2_mul p p w v
  have hD : Integrable D (edp079P4SpaceMeasure L) := by
    simpa only [D, pow_two] using edp079_integrable_bounded_mul_L2_mul q q w w
  have hE : Integrable E (edp079P4SpaceMeasure L) :=
    edp079_integrable_bounded_mul_L2_mul p q w v
  have hF : Integrable F (edp079P4SpaceMeasure L) := by
    simpa only [F, pow_two] using edp079_integrable_bounded_mul_L2_mul p p v v
  have hG : Integrable G (edp079P4SpaceMeasure L) := by
    simpa only [G, pow_two] using edp079_integrable_bounded_mul_L2_mul p q v v
  have hH : Integrable H (edp079P4SpaceMeasure L) := by
    simpa only [H, pow_two] using edp079_integrable_bounded_mul_L2_mul q q w v
  have hJ : Integrable J (edp079P4SpaceMeasure L) := by
    simpa only [J, pow_two] using edp079_integrable_bounded_mul_L2_mul q q v v
  let P : ℝ → ℝ := fun x => 2 * B x + 2 * C x
  let Q : ℝ → ℝ := fun x => D x + 4 * E x + F x
  let R : ℝ → ℝ := fun x => 2 * G x + 2 * H x
  have hP : Integrable P (edp079P4SpaceMeasure L) := (hB.const_mul 2).add (hC.const_mul 2)
  have hQ : Integrable Q (edp079P4SpaceMeasure L) := (hD.add (hE.const_mul 4)).add hF
  have hR : Integrable R (edp079P4SpaceMeasure L) := (hG.const_mul 2).add (hH.const_mul 2)
  have hpoly (t : ℝ) :
      (∫ x, (p x + t * q x) ^ 2 * (w x + t * v x) ^ 2
        ∂edp079P4SpaceMeasure L) =
      (∫ x, A x ∂edp079P4SpaceMeasure L) +
        t * (∫ x, P x ∂edp079P4SpaceMeasure L) +
        t ^ 2 * (∫ x, Q x ∂edp079P4SpaceMeasure L) +
        t ^ 3 * (∫ x, R x ∂edp079P4SpaceMeasure L) +
        t ^ 4 * (∫ x, J x ∂edp079P4SpaceMeasure L) := by
    calc
      _ = ∫ x, (((A x + t * P x) + t ^ 2 * Q x) + t ^ 3 * R x) +
          t ^ 4 * J x ∂edp079P4SpaceMeasure L := by
        apply integral_congr_ae
        filter_upwards with x
        dsimp [A, B, C, D, E, F, G, H, J, P, Q, R]
        ring
      _ = _ := by
        have h4 := integral_add (((hA.add (hP.const_mul t)).add
          (hQ.const_mul (t ^ 2))).add (hR.const_mul (t ^ 3)))
          (hJ.const_mul (t ^ 4))
        have h3 := integral_add ((hA.add (hP.const_mul t)).add
          (hQ.const_mul (t ^ 2))) (hR.const_mul (t ^ 3))
        have h2 := integral_add (hA.add (hP.const_mul t)) (hQ.const_mul (t ^ 2))
        have h1 := integral_add hA (hP.const_mul t)
        simp only [Pi.add_apply] at h4 h3 h2
        rw [h4, h3, h2, h1]
        simp only [integral_const_mul]
  have hPint : (∫ x, P x ∂edp079P4SpaceMeasure L) =
      2 * (∫ x, B x ∂edp079P4SpaceMeasure L) +
        2 * (∫ x, C x ∂edp079P4SpaceMeasure L) := by
    rw [show P = (fun x => 2 * B x + 2 * C x) from rfl,
      integral_add (hB.const_mul 2) (hC.const_mul 2)]
    simp only [integral_const_mul]
  let a := ∫ x, A x ∂edp079P4SpaceMeasure L
  let b := ∫ x, P x ∂edp079P4SpaceMeasure L
  let d := ∫ x, Q x ∂edp079P4SpaceMeasure L
  let e := ∫ x, R x ∂edp079P4SpaceMeasure L
  let f := ∫ x, J x ∂edp079P4SpaceMeasure L
  have hd := (((((hasDerivAt_const 0 a).add ((hasDerivAt_id 0).mul_const b)).add
    (((hasDerivAt_id 0).pow 2).mul_const d)).add
    (((hasDerivAt_id 0).pow 3).mul_const e)).add
    (((hasDerivAt_id 0).pow 4).mul_const f))
  have heq : (fun t : ℝ => ∫ x, (p x + t * q x) ^ 2 * (w x + t * v x) ^ 2
      ∂edp079P4SpaceMeasure L) =
      (fun t : ℝ => a + t * b + t ^ 2 * d + t ^ 3 * e + t ^ 4 * f) := by
    funext t
    exact hpoly t
  rw [heq]
  convert hd using 1
  · funext t
    rfl
  · simp [b, hPint, B, C]

/-- The two formal induration-variation pairings are finite on every
pair of finite-energy spectral states. -/
theorem edp079_spectral_induration_pairings_integrable {L ε : ℝ}
    (hL : 0 < L) (X Y : SpectralPhaseSpace) :
    Integrable (fun x =>
      (edp079SpectralSlopeBounded (ε := ε) hL X x *
        edp079SpectralSlopeBounded (ε := ε) hL Y x) *
      (((edp079SpectralCurvature (ε := ε) hL X :
        edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x) ^ 2)
      (edp079P4SpaceMeasure L) ∧
    Integrable (fun x =>
      (edp079SpectralSlopeBounded (ε := ε) hL X x) ^ 2 *
      ((((edp079SpectralCurvature (ε := ε) hL X :
        edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x) *
       (((edp079SpectralCurvature (ε := ε) hL Y :
        edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x)))
      (edp079P4SpaceMeasure L) := by
  let w : Lp ℝ 2 (edp079P4SpaceMeasure L) :=
    (edp079SpectralCurvature (ε := ε) hL X : edp079H02CurvatureCompletion hL)
  let v : Lp ℝ 2 (edp079P4SpaceMeasure L) :=
    (edp079SpectralCurvature (ε := ε) hL Y : edp079H02CurvatureCompletion hL)
  let p := edp079SpectralSlopeBounded (ε := ε) hL X
  let q := edp079SpectralSlopeBounded (ε := ε) hL Y
  let f : ℝ →ᵇ ℝ := p * q
  let g : ℝ →ᵇ ℝ := p * p
  have hf : Integrable (fun x => f x * (w x) ^ 2) (edp079P4SpaceMeasure L) :=
    (Lp.memLp w).integrable_sq.bdd_mul f.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => BoundedContinuousFunction.norm_coe_le_norm f x)
  have hg : Integrable (fun x => g x * (w x * v x)) (edp079P4SpaceMeasure L) :=
    ((Lp.memLp w).integrable_mul (Lp.memLp v)).bdd_mul g.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => BoundedContinuousFunction.norm_coe_le_norm g x)
  constructor
  · simpa only [f, FunLike.coe_mul, Pi.mul_apply] using hf
  · simpa only [g, FunLike.coe_mul, Pi.mul_apply, sq] using hg

/-- Candidate induration force pairing, constructed solely from two
finite-energy spectral states. Its continuity and dynamical identification
require separate proofs. -/
noncomputable def edp079SpectralIndurationPairing {L ε : ℝ} (hL : 0 < L)
    (c : ℝ) (X Y : SpectralPhaseSpace) : ℝ :=
  c * ((∫ x, (edp079SpectralSlopeBounded (ε := ε) hL X x *
      edp079SpectralSlopeBounded (ε := ε) hL Y x) *
      (((edp079SpectralCurvature (ε := ε) hL X :
        edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x) ^ 2
      ∂edp079P4SpaceMeasure L) +
    ∫ x, (edp079SpectralSlopeBounded (ε := ε) hL X x) ^ 2 *
      ((((edp079SpectralCurvature (ε := ε) hL X :
        edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x) *
       (((edp079SpectralCurvature (ε := ε) hL Y :
        edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x))
      ∂edp079P4SpaceMeasure L)

/-- The candidate induration force grows cubically in the state and
is bounded linearly in the test in the phase norm. -/
theorem edp079_spectral_induration_pairing_phase_bound {L ε : ℝ} (hL : 0 < L)
    (c : ℝ) (X Y : SpectralPhaseSpace) :
    |edp079SpectralIndurationPairing (ε := ε) hL c X Y| ≤
      (2 * |c| * L * ((Real.sqrt ε)⁻¹) ^ 4 * ‖X‖ ^ 3) * ‖Y‖ := by
  let w : Lp ℝ 2 (edp079P4SpaceMeasure L) :=
    (edp079SpectralCurvature (ε := ε) hL X : edp079H02CurvatureCompletion hL)
  let v : Lp ℝ 2 (edp079P4SpaceMeasure L) :=
    (edp079SpectralCurvature (ε := ε) hL Y : edp079H02CurvatureCompletion hL)
  let p := edp079SpectralSlopeBounded (ε := ε) hL X
  let q := edp079SpectralSlopeBounded (ε := ε) hL Y
  let a := (Real.sqrt ε)⁻¹
  let b := Real.sqrt L
  have ha : 0 ≤ a := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hw : ‖w‖ ≤ a * ‖X‖ := edp079_spectral_curvature_norm_le_phase hL X
  have hv : ‖v‖ ≤ a * ‖Y‖ := edp079_spectral_curvature_norm_le_phase hL Y
  have hp : ‖p‖ ≤ b * (a * ‖X‖) :=
    (edp079_spectral_slope_bounded_norm_le_curvature hL X).trans
      (mul_le_mul_of_nonneg_left hw hb)
  have hq : ‖q‖ ≤ b * (a * ‖Y‖) :=
    (edp079_spectral_slope_bounded_norm_le_curvature hL Y).trans
      (mul_le_mul_of_nonneg_left hv hb)
  have hI₁ : |∫ x, (p x * q x) * (w x) ^ 2 ∂edp079P4SpaceMeasure L| ≤
      (b * (a * ‖X‖)) * (b * (a * ‖Y‖)) *
        (a * ‖X‖) * (a * ‖X‖) := by
    have h := edp079_integral_bounded_mul_L2_le (p * q) w w
    simp only [FunLike.coe_mul, Pi.mul_apply, ← pow_two] at h
    calc
      _ ≤ ‖p * q‖ * ‖w‖ * ‖w‖ := h
      _ ≤ (‖p‖ * ‖q‖) * ‖w‖ * ‖w‖ := by
        gcongr
        exact norm_mul_le p q
      _ ≤ _ := by gcongr
  have hI₂ : |∫ x, (p x) ^ 2 * (w x * v x) ∂edp079P4SpaceMeasure L| ≤
      (b * (a * ‖X‖)) * (b * (a * ‖X‖)) *
        (a * ‖X‖) * (a * ‖Y‖) := by
    have h := edp079_integral_bounded_mul_L2_le (p * p) w v
    calc
      _ ≤ ‖p * p‖ * ‖w‖ * ‖v‖ := by
        simpa only [FunLike.coe_mul, Pi.mul_apply, pow_two] using h
      _ ≤ (‖p‖ * ‖p‖) * ‖w‖ * ‖v‖ := by
        gcongr
        exact norm_mul_le p p
      _ ≤ _ := by gcongr
  have hb2 : b ^ 2 = L := Real.sq_sqrt hL.le
  change |c * ((∫ x, (p x * q x) * (w x) ^ 2 ∂edp079P4SpaceMeasure L) +
    ∫ x, (p x) ^ 2 * (w x * v x) ∂edp079P4SpaceMeasure L)| ≤ _
  rw [abs_mul]
  calc
    _ ≤ |c| * (|∫ x, (p x * q x) * (w x) ^ 2 ∂edp079P4SpaceMeasure L| +
        |∫ x, (p x) ^ 2 * (w x * v x) ∂edp079P4SpaceMeasure L|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
    _ ≤ |c| * ((b * (a * ‖X‖)) * (b * (a * ‖Y‖)) *
        (a * ‖X‖) * (a * ‖X‖) +
      (b * (a * ‖X‖)) * (b * (a * ‖X‖)) *
        (a * ‖X‖) * (a * ‖Y‖)) :=
      mul_le_mul_of_nonneg_left (add_le_add hI₁ hI₂) (abs_nonneg _)
    _ = (2 * |c| * b ^ 2 * a ^ 4 * ‖X‖ ^ 3) * ‖Y‖ := by ring
    _ = _ := by rw [hb2]

/-- The spectral pairing is the usual weak induration pairing of the
reconstructed slopes and curvatures, at each fixed pair of states. -/
theorem edp079_spectral_induration_pairing_eq_projections {L ε : ℝ}
    (hL : 0 < L) (c : ℝ) (X Y : SpectralPhaseSpace) :
    edp079SpectralIndurationPairing (ε := ε) hL c X Y =
      c * ((∫ x,
        ((edp079H02CurvatureCompletionToSlopeLp hL
          (edp079SpectralCurvature (ε := ε) hL X)) x *
         (edp079H02CurvatureCompletionToSlopeLp hL
          (edp079SpectralCurvature (ε := ε) hL Y)) x) *
        (((edp079SpectralCurvature (ε := ε) hL X :
          edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x) ^ 2
        ∂edp079P4SpaceMeasure L) +
      ∫ x, ((edp079H02CurvatureCompletionToSlopeLp hL
          (edp079SpectralCurvature (ε := ε) hL X)) x) ^ 2 *
        ((((edp079SpectralCurvature (ε := ε) hL X :
          edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x) *
         (((edp079SpectralCurvature (ε := ε) hL Y :
          edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x))
        ∂edp079P4SpaceMeasure L) := by
  unfold edp079SpectralIndurationPairing
  congr 1
  congr 1
  · apply integral_congr_ae
    filter_upwards [edp079_spectral_slope_bounded_ae hL X,
      edp079_spectral_slope_bounded_ae hL Y] with x hx hy
    rw [hx, hy]
  · apply integral_congr_ae
    filter_upwards [edp079_spectral_slope_bounded_ae hL X] with x hx
    rw [hx]

/-- Additivity in the test state; the nonlinear background is kept fixed. -/
theorem edp079_spectral_induration_pairing_add_test {L ε : ℝ}
    (hL : 0 < L) (c : ℝ) (X Y Z : SpectralPhaseSpace) :
    edp079SpectralIndurationPairing (ε := ε) hL c X (Y + Z) =
      edp079SpectralIndurationPairing (ε := ε) hL c X Y +
        edp079SpectralIndurationPairing (ε := ε) hL c X Z := by
  let A : SpectralPhaseSpace → ℝ → ℝ := fun T x =>
    (edp079SpectralSlopeBounded (ε := ε) hL X x *
      edp079SpectralSlopeBounded (ε := ε) hL T x) *
    (((edp079SpectralCurvature (ε := ε) hL X :
      edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x) ^ 2
  let B : SpectralPhaseSpace → ℝ → ℝ := fun T x =>
    (edp079SpectralSlopeBounded (ε := ε) hL X x) ^ 2 *
    ((((edp079SpectralCurvature (ε := ε) hL X :
      edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x) *
     (((edp079SpectralCurvature (ε := ε) hL T :
      edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x))
  have hAi (T : SpectralPhaseSpace) : Integrable (A T) (edp079P4SpaceMeasure L) :=
    (edp079_spectral_induration_pairings_integrable hL X T).1
  have hBi (T : SpectralPhaseSpace) : Integrable (B T) (edp079P4SpaceMeasure L) :=
    (edp079_spectral_induration_pairings_integrable hL X T).2
  have hW : ∀ᵐ x ∂edp079P4SpaceMeasure L,
      (((edp079SpectralCurvature (ε := ε) hL (Y + Z) :
        edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x) =
      (((edp079SpectralCurvature (ε := ε) hL Y :
        edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x) +
      (((edp079SpectralCurvature (ε := ε) hL Z :
        edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x) := by
    have heq : ((edp079SpectralCurvature (ε := ε) hL (Y + Z) :
        edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) =
      ((edp079SpectralCurvature (ε := ε) hL Y :
        edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) +
      ((edp079SpectralCurvature (ε := ε) hL Z :
        edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) := by
      rw [edp079_spectral_curvature_add]
      rfl
    rw [heq]
    filter_upwards [Lp.coeFn_add
      ((edp079SpectralCurvature (ε := ε) hL Y :
        edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L))
      ((edp079SpectralCurvature (ε := ε) hL Z :
        edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L))] with x hx
    exact hx
  have hA : (∫ x, A (Y + Z) x ∂edp079P4SpaceMeasure L) =
      (∫ x, A Y x ∂edp079P4SpaceMeasure L) +
        ∫ x, A Z x ∂edp079P4SpaceMeasure L := by
    rw [← integral_add (hAi Y) (hAi Z)]
    apply integral_congr_ae
    filter_upwards [edp079_spectral_slope_add_ae hL Y Z] with x hx
    dsimp [A]
    rw [hx]
    ring
  have hB : (∫ x, B (Y + Z) x ∂edp079P4SpaceMeasure L) =
      (∫ x, B Y x ∂edp079P4SpaceMeasure L) +
        ∫ x, B Z x ∂edp079P4SpaceMeasure L := by
    rw [← integral_add (hBi Y) (hBi Z)]
    apply integral_congr_ae
    filter_upwards [hW] with x hx
    dsimp [B]
    rw [hx]
    ring
  change c * ((∫ x, A (Y + Z) x ∂edp079P4SpaceMeasure L) +
      ∫ x, B (Y + Z) x ∂edp079P4SpaceMeasure L) =
    c * ((∫ x, A Y x ∂edp079P4SpaceMeasure L) +
      ∫ x, B Y x ∂edp079P4SpaceMeasure L) +
    c * ((∫ x, A Z x ∂edp079P4SpaceMeasure L) +
      ∫ x, B Z x ∂edp079P4SpaceMeasure L)
  rw [hA, hB]
  ring

/-- Homogeneity in the test state; the nonlinear background is kept fixed. -/
theorem edp079_spectral_induration_pairing_smul_test {L ε : ℝ}
    (hL : 0 < L) (c a : ℝ) (X Y : SpectralPhaseSpace) :
    edp079SpectralIndurationPairing (ε := ε) hL c X (a • Y) =
      a * edp079SpectralIndurationPairing (ε := ε) hL c X Y := by
  let A : SpectralPhaseSpace → ℝ → ℝ := fun T x =>
    (edp079SpectralSlopeBounded (ε := ε) hL X x *
      edp079SpectralSlopeBounded (ε := ε) hL T x) *
    (((edp079SpectralCurvature (ε := ε) hL X :
      edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x) ^ 2
  let B : SpectralPhaseSpace → ℝ → ℝ := fun T x =>
    (edp079SpectralSlopeBounded (ε := ε) hL X x) ^ 2 *
    ((((edp079SpectralCurvature (ε := ε) hL X :
      edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x) *
     (((edp079SpectralCurvature (ε := ε) hL T :
      edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x))
  have hW : ∀ᵐ x ∂edp079P4SpaceMeasure L,
      (((edp079SpectralCurvature (ε := ε) hL (a • Y) :
        edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x) =
      a * (((edp079SpectralCurvature (ε := ε) hL Y :
        edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x) := by
    have heq : ((edp079SpectralCurvature (ε := ε) hL (a • Y) :
        edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) =
      a • ((edp079SpectralCurvature (ε := ε) hL Y :
        edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) := by
      rw [edp079_spectral_curvature_smul]
      rfl
    rw [heq]
    filter_upwards [Lp.coeFn_smul a
      ((edp079SpectralCurvature (ε := ε) hL Y :
        edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L))] with x hx
    exact hx
  have hA : (∫ x, A (a • Y) x ∂edp079P4SpaceMeasure L) =
      a * ∫ x, A Y x ∂edp079P4SpaceMeasure L := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [edp079_spectral_slope_smul_ae hL a Y] with x hx
    dsimp [A]
    rw [hx]
    ring
  have hB : (∫ x, B (a • Y) x ∂edp079P4SpaceMeasure L) =
      a * ∫ x, B Y x ∂edp079P4SpaceMeasure L := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hW] with x hx
    dsimp [B]
    rw [hx]
    ring
  change c * ((∫ x, A (a • Y) x ∂edp079P4SpaceMeasure L) +
      ∫ x, B (a • Y) x ∂edp079P4SpaceMeasure L) =
    a * (c * ((∫ x, A Y x ∂edp079P4SpaceMeasure L) +
      ∫ x, B Y x ∂edp079P4SpaceMeasure L))
  rw [hA, hB]
  ring

/-- Algebraic linearity of the induration pairing in the test state. -/
noncomputable def edp079SpectralIndurationTestLinearMap {L ε : ℝ}
    (hL : 0 < L) (c : ℝ) (X : SpectralPhaseSpace) :
    SpectralPhaseSpace →ₗ[ℝ] ℝ where
  toFun := edp079SpectralIndurationPairing (ε := ε) hL c X
  map_add' := edp079_spectral_induration_pairing_add_test hL c X
  map_smul' := fun a Y => edp079_spectral_induration_pairing_smul_test hL c a X Y

/-- The intrinsic induration force is a continuous functional on the
finite-energy phase space. -/
noncomputable def edp079SpectralIndurationTestForce {L ε : ℝ}
    (hL : 0 < L) (c : ℝ) (X : SpectralPhaseSpace) :
    SpectralPhaseSpace →L[ℝ] ℝ :=
  (edp079SpectralIndurationTestLinearMap (ε := ε) hL c X).mkContinuous
    (2 * |c| * L * ((Real.sqrt ε)⁻¹) ^ 4 * ‖X‖ ^ 3)
    (fun Y => by
      change |edp079SpectralIndurationPairing (ε := ε) hL c X Y| ≤ _
      exact edp079_spectral_induration_pairing_phase_bound hL c X Y)

theorem edp079_spectral_induration_test_force_apply {L ε : ℝ}
    (hL : 0 < L) (c : ℝ) (X Y : SpectralPhaseSpace) :
    edp079SpectralIndurationTestForce (ε := ε) hL c X Y =
      edp079SpectralIndurationPairing (ε := ε) hL c X Y := rfl

theorem edp079_spectral_induration_test_force_norm_le {L ε : ℝ}
    (hL : 0 < L) (c : ℝ) (X : SpectralPhaseSpace) :
    ‖edp079SpectralIndurationTestForce (ε := ε) hL c X‖ ≤
      2 * |c| * L * ((Real.sqrt ε)⁻¹) ^ 4 * ‖X‖ ^ 3 := by
  unfold edp079SpectralIndurationTestForce
  apply LinearMap.mkContinuous_norm_le
  positivity

/-- Riesz representative of the intrinsic induration differential. -/
noncomputable def edp079SpectralIndurationGradient {L ε : ℝ}
    (hL : 0 < L) (c : ℝ) (X : SpectralPhaseSpace) : SpectralPhaseSpace :=
  (InnerProductSpace.toDual ℝ SpectralPhaseSpace).symm
    (edp079SpectralIndurationTestForce (ε := ε) hL c X)

theorem edp079_spectral_induration_gradient_pairing {L ε : ℝ}
    (hL : 0 < L) (c : ℝ) (X Y : SpectralPhaseSpace) :
    ⟪edp079SpectralIndurationGradient (ε := ε) hL c X, Y⟫_ℝ =
      edp079SpectralIndurationPairing (ε := ε) hL c X Y := by
  rw [edp079SpectralIndurationGradient, InnerProductSpace.toDual_symm_apply]
  exact edp079_spectral_induration_test_force_apply hL c X Y

theorem edp079_spectral_induration_gradient_norm_le {L ε : ℝ}
    (hL : 0 < L) (c : ℝ) (X : SpectralPhaseSpace) :
    ‖edp079SpectralIndurationGradient (ε := ε) hL c X‖ ≤
      2 * |c| * L * ((Real.sqrt ε)⁻¹) ^ 4 * ‖X‖ ^ 3 := by
  rw [edp079SpectralIndurationGradient, LinearIsometryEquiv.norm_map]
  exact edp079_spectral_induration_test_force_norm_le hL c X

/-- Induration does no work against a phase perturbation with zero
displacement curvature, irrespective of its velocity component. -/
theorem edp079_spectral_induration_pairing_eq_zero_of_curvature_zero {L ε : ℝ}
    (hL : 0 < L) (c : ℝ) (X Y : SpectralPhaseSpace)
    (hY : edp079SpectralCurvature (ε := ε) hL Y = 0) :
    edp079SpectralIndurationPairing (ε := ε) hL c X Y = 0 := by
  let w : Lp ℝ 2 (edp079P4SpaceMeasure L) :=
    (edp079SpectralCurvature (ε := ε) hL X : edp079H02CurvatureCompletion hL)
  let v : Lp ℝ 2 (edp079P4SpaceMeasure L) :=
    (edp079SpectralCurvature (ε := ε) hL Y : edp079H02CurvatureCompletion hL)
  let p := edp079SpectralSlopeBounded (ε := ε) hL X
  let q := edp079SpectralSlopeBounded (ε := ε) hL Y
  have hq : q = 0 := by
    apply norm_eq_zero.mp
    have h : ‖q‖ ≤ 0 := by
      simpa [q, hY] using
        edp079_spectral_slope_bounded_norm_le_curvature (ε := ε) hL Y
    exact le_antisymm h (norm_nonneg _)
  have hv : v = 0 := by
    change ((edp079SpectralCurvature (ε := ε) hL Y :
      edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) = 0
    rw [hY]
    rfl
  have hI₁ : (∫ x, (p x * q x) * (w x) ^ 2 ∂edp079P4SpaceMeasure L) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards with x
    simp [hq]
  have hI₂ : (∫ x, (p x) ^ 2 * (w x * v x) ∂edp079P4SpaceMeasure L) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℝ 2 (edp079P4SpaceMeasure L)] with x hx
    have hx' : (0 : Lp ℝ 2 (edp079P4SpaceMeasure L)) x = 0 := by
      simpa using hx
    rw [hv, hx']
    simp
  change c * ((∫ x, (p x * q x) * (w x) ^ 2 ∂edp079P4SpaceMeasure L) +
    ∫ x, (p x) ^ 2 * (w x * v x) ∂edp079P4SpaceMeasure L) = 0
  rw [hI₁, hI₂]
  ring

/-- The intrinsic force is the directional derivative of the quartic
energy along every finite-energy phase perturbation. -/
theorem edp079_spectral_induration_energy_has_directional_derivative {L ε : ℝ}
    (hL : 0 < L) (c : ℝ) (X Y : SpectralPhaseSpace) :
    HasDerivAt (fun t : ℝ =>
      edp079SpectralIndurationEnergy (ε := ε) hL c (X + t • Y))
      (edp079SpectralIndurationTestForce (ε := ε) hL c X Y) 0 := by
  let w : Lp ℝ 2 (edp079P4SpaceMeasure L) :=
    (edp079SpectralCurvature (ε := ε) hL X : edp079H02CurvatureCompletion hL)
  let v : Lp ℝ 2 (edp079P4SpaceMeasure L) :=
    (edp079SpectralCurvature (ε := ε) hL Y : edp079H02CurvatureCompletion hL)
  let p := edp079SpectralSlopeBounded (ε := ε) hL X
  let q := edp079SpectralSlopeBounded (ε := ε) hL Y
  have hline (t : ℝ) : edp079SpectralIndurationEnergy (ε := ε) hL c (X + t • Y) =
      c / 2 * ∫ x, (p x + t * q x) ^ 2 * (w x + t * v x) ^ 2
        ∂edp079P4SpaceMeasure L := by
    have hcurv : ((edp079SpectralCurvature (ε := ε) hL (X + t • Y) :
        edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) =
        w + t • v := by
      rw [edp079_spectral_curvature_add, edp079_spectral_curvature_smul]
      rfl
    unfold edp079SpectralIndurationEnergy
    congr 1
    apply integral_congr_ae
    filter_upwards [edp079_spectral_slope_add_ae hL X (t • Y),
      edp079_spectral_slope_smul_ae hL t Y, Lp.coeFn_add w (t • v),
      Lp.coeFn_smul t v] with x hs ht hw hv
    rw [hcurv]
    change (w + t • v) x = w x + (t • v) x at hw
    change (t • v) x = t * v x at hv
    rw [hs, ht, hw, hv]
  have heq : (fun t : ℝ => edp079SpectralIndurationEnergy (ε := ε) hL c (X + t • Y)) =
      (fun t : ℝ => c / 2 * ∫ x, (p x + t * q x) ^ 2 * (w x + t * v x) ^ 2
        ∂edp079P4SpaceMeasure L) := funext hline
  rw [heq, edp079_spectral_induration_test_force_apply]
  have hd := (edp079_induration_integral_hasDerivAt p q w v).const_mul (c / 2)
  convert hd using 1
  dsimp [edp079SpectralIndurationPairing, p, q, w, v]
  ring

/-- The same variational identity holds at every point of an affine
finite-energy spectral trajectory. -/
theorem edp079_spectral_induration_energy_derivative_on_line {L ε : ℝ}
    (hL : 0 < L) (c : ℝ) (X Y : SpectralPhaseSpace) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ =>
      edp079SpectralIndurationEnergy (ε := ε) hL c (X + t • Y))
      (edp079SpectralIndurationTestForce (ε := ε) hL c (X + t₀ • Y) Y) t₀ := by
  have hd := edp079_spectral_induration_energy_has_directional_derivative (ε := ε) hL c
    (X + t₀ • Y) Y
  have hshift : HasDerivAt (fun t : ℝ => t - t₀) 1 t₀ := by
    simpa using (hasDerivAt_id t₀).sub_const t₀
  have hcomp := (show HasDerivAt
      (fun s : ℝ => edp079SpectralIndurationEnergy (ε := ε) hL c
        ((X + t₀ • Y) + s • Y))
      (edp079SpectralIndurationTestForce (ε := ε) hL c (X + t₀ • Y) Y)
      ((fun t : ℝ => t - t₀) t₀) by simpa using hd).comp
        (h := fun t : ℝ => t - t₀) t₀ hshift
  convert hcomp using 1
  · funext t
    congr 1
    rw [sub_smul]
    abel
  · simp

/-- The diagonal pairing has the quartic-energy Euler factor. -/
theorem edp079_spectral_induration_pairing_diagonal {L ε : ℝ} (hL : 0 < L)
    (c : ℝ) (X : SpectralPhaseSpace) :
    edp079SpectralIndurationPairing (ε := ε) hL c X X =
      4 * edp079SpectralIndurationEnergy (ε := ε) hL c X := by
  have heq : (∫ x, (edp079SpectralSlopeBounded (ε := ε) hL X x *
      edp079SpectralSlopeBounded (ε := ε) hL X x) *
      (((edp079SpectralCurvature (ε := ε) hL X :
        edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x) ^ 2
      ∂edp079P4SpaceMeasure L) =
    ∫ x, (edp079SpectralSlopeBounded (ε := ε) hL X x) ^ 2 *
      ((((edp079SpectralCurvature (ε := ε) hL X :
        edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x) *
       (((edp079SpectralCurvature (ε := ε) hL X :
        edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x))
      ∂edp079P4SpaceMeasure L := by
    apply integral_congr_ae
    filter_upwards with x
    ring
  unfold edp079SpectralIndurationPairing edp079SpectralIndurationEnergy
  rw [← heq]
  simp only [sq]
  ring

#print axioms edp079_spectral_slope_primitive
#print axioms edp079_spectral_slope_norm_le_curvature
#print axioms edp079_spectral_slope_bounded_norm_le_curvature
#print axioms edp079_spectral_curvature_norm_le_phase
#print axioms edp079_spectral_displacement_coefficient_of_curvature
#print axioms edp079_spectral_displacement_coefficient
#print axioms edp079_spectral_velocity_coefficient
#print axioms edp079_spectral_sobolev_triplet_of_modal_coefficients
#print axioms edp079_spectral_slope_eq_of_primitive
#print axioms edp079_spectral_slope_Lp
#print axioms edp079_spectral_slope_bounded_ae
#print axioms edp079_spectral_regular_test_curvature
#print axioms edp079_spectral_regular_test_projections_ae
#print axioms edp079_spectral_curvature_add
#print axioms edp079_spectral_slope_add_ae
#print axioms edp079_spectral_curvature_smul
#print axioms edp079_spectral_slope_eval_inner
#print axioms edp079_spectral_slope_on_interval_add
#print axioms edp079_spectral_slope_on_interval_smul
#print axioms edp079_spectral_slope_bounded_add
#print axioms edp079_spectral_slope_bounded_smul
#print axioms edp079_spectral_slope_bounded_difference_le
#print axioms edp079_spectral_slope_smul_ae
#print axioms edp079_spectral_induration_density_integrable
#print axioms edp079_spectral_induration_energy_eq_of_projections
#print axioms edp079_spectral_induration_energy_nonneg
#print axioms edp079_spectral_induration_energy_bound
#print axioms edp079_spectral_induration_energy_phase_bound
#print axioms edp079_integral_abs_mul_le_L2_norm
#print axioms edp079_integral_bounded_mul_L2_le
#print axioms edp079_integrable_bounded_mul_L2_mul
#print axioms edp079_induration_integral_hasDerivAt
#print axioms edp079_spectral_induration_pairings_integrable
#print axioms edp079_spectral_induration_pairing_phase_bound
#print axioms edp079_spectral_induration_pairing_eq_projections
#print axioms edp079_spectral_induration_pairing_add_test
#print axioms edp079_spectral_induration_pairing_smul_test
#print axioms edp079SpectralIndurationTestLinearMap
#print axioms edp079SpectralIndurationTestForce
#print axioms edp079_spectral_induration_test_force_norm_le
#print axioms edp079_spectral_induration_gradient_pairing
#print axioms edp079_spectral_induration_gradient_norm_le
#print axioms edp079_spectral_induration_pairing_eq_zero_of_curvature_zero
#print axioms edp079_spectral_induration_energy_has_directional_derivative
#print axioms edp079_spectral_induration_energy_derivative_on_line
#print axioms edp079_spectral_induration_pairing_diagonal

end EDP079

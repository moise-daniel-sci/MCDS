module

public import MCDS.EDP079KelvinVoigtIndurationClosedP9

@[expose] public section

open Filter InnerProductSpace MeasureTheory
open scoped InnerProductSpace

namespace EDP079

/-- A regular clamped mode viewed in the completed curvature space. -/
noncomputable def edp079GalerkinModeCurvature {L : ℝ} (hL : 0 < L)
    (φ : EDP079RegularClampedTest L) : edp079H02CurvatureCompletion hL :=
  edp079H02CurvatureCoreIntoCompletion hL
    ⟨edp079H02CurvatureLp hL φ, Submodule.subset_span ⟨φ, rfl⟩⟩

/-- The actual finite Galerkin curvature in the completed energy space. -/
noncomputable def edp079GalerkinPhaseCurvature {L : ℝ} (hL : 0 < L) {n : ℕ}
    (basis : EDP079GalerkinFamily L n) (d : EDP079GalerkinCoefficients n) :
    edp079H02CurvatureCompletion hL :=
  ∑ i, d i • edp079GalerkinModeCurvature hL (basis.mode i)

private theorem finite_lp_sum_ae {L : ℝ} {n : ℕ}
    (f : Fin n → edp079P9SpatialLp L) (g : Fin n → ℝ → ℝ)
    (d : EDP079GalerkinCoefficients n)
    (h : ∀ i, ∀ᵐ x ∂edp079P4SpaceMeasure L, f i x = g i x) :
    ∀ᵐ x ∂edp079P4SpaceMeasure L, (∑ i, d i • f i) x = ∑ i, d i * g i x := by
  have hsum := Lp.coeFn_finsetSum Finset.univ (fun i : Fin n => d i • f i)
  have hterm : ∀ i, ∀ᵐ x ∂edp079P4SpaceMeasure L, (d i • f i) x = d i * g i x := by
    intro i
    filter_upwards [Lp.coeFn_smul (d i) (f i), h i] with x hs hx
    simp only [hs, Pi.smul_apply, smul_eq_mul, hx]
  filter_upwards [hsum, ae_all_iff.2 hterm] with x hs ht
  rw [hs]
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => ht i

private theorem spatial_inner_of_ae {L : ℝ}
    (u v : edp079P9SpatialLp L) (f g : ℝ → ℝ)
    (hu : ∀ᵐ x ∂edp079P4SpaceMeasure L, u x = f x)
    (hv : ∀ᵐ x ∂edp079P4SpaceMeasure L, v x = g x) :
    ⟪u, v⟫_ℝ = ∫ x, f x * g x ∂edp079P4SpaceMeasure L := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu, hv] with x hx hy
  rw [Real.inner_apply, hx, hy]

/-- The completed curvature has the original finite field as representative. -/
theorem edp079_galerkin_phase_curvature_ae {L : ℝ} (hL : 0 < L) {n : ℕ}
    (basis : EDP079GalerkinFamily L n) (d : EDP079GalerkinCoefficients n) :
    ∀ᵐ x ∂edp079P4SpaceMeasure L,
      (edp079GalerkinPhaseCurvature hL basis d : edp079P9SpatialLp L) x =
        edp079GalerkinApproximationXX basis d x := by
  have hterm : ∀ i : Fin n, ∀ᵐ x ∂edp079P4SpaceMeasure L,
      (edp079GalerkinModeCurvature hL (basis.mode i) : edp079P9SpatialLp L) x =
        (basis.mode i).phixx x := by
    intro i
    exact (edp079H02CurvatureMemLp hL (basis.mode i)).coeFn_toLp
  have hsum := finite_lp_sum_ae
    (fun i => (edp079GalerkinModeCurvature hL (basis.mode i) : edp079P9SpatialLp L))
    (fun i => (basis.mode i).phixx) d hterm
  filter_upwards [hsum] with x hs
  change ((∑ i, d i • edp079GalerkinModeCurvature hL (basis.mode i) :
    edp079H02CurvatureCompletion hL) : edp079P9SpatialLp L) x = _
  rw [Submodule.coe_sum]
  simp_rw [Submodule.coe_smul]
  exact hs

/-- Reconstructing the value from finite curvature yields the original
Galerkin displacement. -/
theorem edp079_galerkin_phase_value_ae {L : ℝ} (hL : 0 < L) {n : ℕ}
    (basis : EDP079GalerkinFamily L n) (d : EDP079GalerkinCoefficients n) :
    ∀ᵐ x ∂edp079P4SpaceMeasure L,
      edp079H02CurvatureCompletionToValueLp hL
        (edp079GalerkinPhaseCurvature hL basis d) x =
          edp079GalerkinApproximation basis d x := by
  have hterm : ∀ i : Fin n, ∀ᵐ x ∂edp079P4SpaceMeasure L,
      edp079H02ValueLp hL (basis.mode i) x = (basis.mode i).phi x := by
    intro i
    exact (edp079H02ValueMemLp hL (basis.mode i)).coeFn_toLp
  have hsum := finite_lp_sum_ae (fun i => edp079H02ValueLp hL (basis.mode i))
    (fun i => (basis.mode i).phi) d hterm
  filter_upwards [hsum] with x hs
  change edp079H02CurvatureCompletionToValueLp hL
    (∑ i, d i • edp079GalerkinModeCurvature hL (basis.mode i)) x = _
  rw [map_sum]
  simp_rw [map_smul]
  simp_rw [edp079GalerkinModeCurvature, edp079H02_regular_curvatureCompletionToValueLp]
  exact hs

/-- The completed slope agrees with the physical finite Galerkin slope. -/
theorem edp079_galerkin_phase_slope_ae {L : ℝ} (hL : 0 < L) {n : ℕ}
    (basis : EDP079GalerkinFamily L n) (d : EDP079GalerkinCoefficients n) :
    ∀ᵐ x ∂edp079P4SpaceMeasure L,
      edp079H02CurvatureCompletionToSlopeLp hL
        (edp079GalerkinPhaseCurvature hL basis d) x =
          edp079GalerkinApproximationX basis d x := by
  have hterm : ∀ i : Fin n, ∀ᵐ x ∂edp079P4SpaceMeasure L,
      edp079H02SlopeLp hL (basis.mode i) x = (basis.mode i).phix x := by
    intro i
    exact (edp079H02SlopeMemLp hL (basis.mode i)).coeFn_toLp
  have hsum := finite_lp_sum_ae (fun i => edp079H02SlopeLp hL (basis.mode i))
    (fun i => (basis.mode i).phix) d hterm
  filter_upwards [hsum] with x hs
  change edp079H02CurvatureCompletionToSlopeLp hL
    (∑ i, d i • edp079GalerkinModeCurvature hL (basis.mode i)) x = _
  rw [map_sum]
  simp_rw [map_smul]
  simp_rw [edp079GalerkinModeCurvature, edp079H02_regular_curvatureCompletionToSlopeLp]
  exact hs

/-- Finite curvature trajectories are continuous in the energy norm. -/
theorem edp079_galerkin_phase_curvature_continuous {L : ℝ} (hL : 0 < L) {n : ℕ}
    (basis : EDP079GalerkinFamily L n) (a : EDP079GalerkinTrajectory n) :
    Continuous (fun t => edp079GalerkinPhaseCurvature hL basis (a.d t)) := by
  unfold edp079GalerkinPhaseCurvature
  apply continuous_finsetSum
  intro i _
  exact (continuous_iff_continuousAt.2 fun t =>
    (a.hasDerivAt_d t i).continuousAt).smul continuous_const

/-- Differentiation commutes with the finite curvature synthesis. -/
theorem edp079_galerkin_phase_curvature_hasDerivAt {L : ℝ} (hL : 0 < L) {n : ℕ}
    (basis : EDP079GalerkinFamily L n) (d : ℝ → EDP079GalerkinCoefficients n)
    (d' : EDP079GalerkinCoefficients n) (t : ℝ)
    (hd : ∀ i, HasDerivAt (fun s => d s i) (d' i) t) :
    HasDerivAt (fun s => edp079GalerkinPhaseCurvature hL basis (d s))
      (edp079GalerkinPhaseCurvature hL basis d') t := by
  unfold edp079GalerkinPhaseCurvature
  exact HasDerivAt.fun_sum fun i _ =>
    (hd i).smul_const (edp079GalerkinModeCurvature hL (basis.mode i))

/-- Physical phase, with the energy scalings for curvature and velocity. -/
noncomputable def edp079GalerkinNormalizedPhase {L : ℝ} (hL : 0 < L)
    (ε ρ : ℝ) {n : ℕ} (basis : EDP079GalerkinFamily L n)
    (a : EDP079GalerkinTrajectory n) (t : ℝ) : EDP079ScaledPhysicalPhase hL :=
  WithLp.toLp 2
    (Real.sqrt ε • edp079GalerkinPhaseCurvature hL basis (a.d t),
      Real.sqrt ρ • edp079H02CurvatureCompletionToValueLp hL
        (edp079GalerkinPhaseCurvature hL basis (a.dVelocity t)))

/-- Exact phase derivative of the finite Galerkin trajectory. -/
noncomputable def edp079GalerkinNormalizedPhaseRate {L : ℝ} (hL : 0 < L)
    (ε ρ : ℝ) {n : ℕ} (basis : EDP079GalerkinFamily L n)
    (a : EDP079GalerkinTrajectory n) (t : ℝ) : EDP079ScaledPhysicalPhase hL :=
  WithLp.toLp 2
    (Real.sqrt ε • edp079GalerkinPhaseCurvature hL basis (a.dVelocity t),
      Real.sqrt ρ • edp079H02CurvatureCompletionToValueLp hL
        (edp079GalerkinPhaseCurvature hL basis (a.dAcceleration t)))

theorem edp079_galerkin_normalized_phase_hasDerivAt {L : ℝ} (hL : 0 < L)
    (ε ρ : ℝ) {n : ℕ} (basis : EDP079GalerkinFamily L n)
    (a : EDP079GalerkinTrajectory n) (t : ℝ) :
    HasDerivAt (edp079GalerkinNormalizedPhase hL ε ρ basis a)
      (edp079GalerkinNormalizedPhaseRate hL ε ρ basis a t) t := by
  have hu := (edp079_galerkin_phase_curvature_hasDerivAt hL basis a.d
    (a.dVelocity t) t (a.hasDerivAt_d t)).const_smul (Real.sqrt ε)
  have hv := edp079_galerkin_phase_curvature_hasDerivAt hL basis a.dVelocity
    (a.dAcceleration t) t (a.hasDerivAt_dVelocity t)
  have hv' := ((edp079H02CurvatureCompletionToValueLp hL).hasFDerivAt.comp_hasDerivAt
    t hv).const_smul (Real.sqrt ρ)
  have h := (WithLp.prodContinuousLinearEquiv 2 ℝ (edp079H02CurvatureCompletion hL)
    (edp079P9SpatialLp L)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      t (hu.prodMk hv')
  exact h

/-- The finite normalized phase satisfies the Kelvin--Voigt kinematic
constraint with `k = sqrt ε / sqrt ρ`. -/
theorem edp079_galerkin_normalized_phase_kinematic {L ε ρ : ℝ}
    (hL : 0 < L) (hρ : 0 < ρ) {n : ℕ}
    (basis : EDP079GalerkinFamily L n) (a : EDP079GalerkinTrajectory n) (t : ℝ) :
    ∃ z : edp079H02CurvatureCompletion hL,
      (edp079GalerkinNormalizedPhase hL ε ρ basis a t).snd =
        edp079H02CurvatureCompletionToValueLp hL z ∧
      (edp079GalerkinNormalizedPhaseRate hL ε ρ basis a t).fst =
        (Real.sqrt ε / Real.sqrt ρ) • z := by
  refine ⟨Real.sqrt ρ • edp079GalerkinPhaseCurvature hL basis (a.dVelocity t), ?_, ?_⟩
  · simp [edp079GalerkinNormalizedPhase]
  · change Real.sqrt ε • edp079GalerkinPhaseCurvature hL basis (a.dVelocity t) =
      (Real.sqrt ε / Real.sqrt ρ) •
        (Real.sqrt ρ • edp079GalerkinPhaseCurvature hL basis (a.dVelocity t))
    rw [smul_smul, div_mul_cancel₀ _ (Real.sqrt_pos.2 hρ).ne']

/-- The inverse-normalized form is the kinematic constraint used by the
weak residual. -/
theorem edp079_galerkin_normalized_phase_residual_kinematic {L ε ρ : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hρ : 0 < ρ) {n : ℕ}
    (basis : EDP079GalerkinFamily L n) (a : EDP079GalerkinTrajectory n) (t : ℝ) :
    (edp079GalerkinNormalizedPhase hL ε ρ basis a t).snd =
      edp079H02CurvatureCompletionToValueLp hL
        ((Real.sqrt ε / Real.sqrt ρ)⁻¹ •
          (edp079GalerkinNormalizedPhaseRate hL ε ρ basis a t).fst) := by
  obtain ⟨z, hv, hq⟩ := edp079_galerkin_normalized_phase_kinematic hL hρ basis a t
  have hk : Real.sqrt ε / Real.sqrt ρ ≠ 0 :=
    div_ne_zero (Real.sqrt_pos.2 hε).ne' (Real.sqrt_pos.2 hρ).ne'
  rw [hq, smul_smul, inv_mul_cancel₀ hk, one_smul]
  exact hv

/-- The first coordinate is exactly the normalized physical curvature. -/
theorem edp079_galerkin_normalized_phase_curvature_ae {L : ℝ} (hL : 0 < L)
    (ε ρ : ℝ) {n : ℕ} (basis : EDP079GalerkinFamily L n)
    (a : EDP079GalerkinTrajectory n) (t : ℝ) :
    ∀ᵐ x ∂edp079P4SpaceMeasure L,
      ((edp079GalerkinNormalizedPhase hL ε ρ basis a t).fst : edp079P9SpatialLp L) x =
        Real.sqrt ε * edp079GalerkinFieldXX basis a t x := by
  have h := edp079_galerkin_phase_curvature_ae hL basis (a.d t)
  have hs := Lp.coeFn_smul (Real.sqrt ε)
    (edp079GalerkinPhaseCurvature hL basis (a.d t) : edp079P9SpatialLp L)
  filter_upwards [h, hs] with x hx hsx
  change ((Real.sqrt ε • edp079GalerkinPhaseCurvature hL basis (a.d t) :
    edp079H02CurvatureCompletion hL) : edp079P9SpatialLp L) x = _
  rw [Submodule.coe_smul, hsx]
  change Real.sqrt ε * _ = _
  rw [hx]
  rfl

/-- The velocity coordinate is the normalized physical Galerkin velocity. -/
theorem edp079_galerkin_normalized_phase_velocity_ae {L : ℝ} (hL : 0 < L)
    (ε ρ : ℝ) {n : ℕ} (basis : EDP079GalerkinFamily L n)
    (a : EDP079GalerkinTrajectory n) (t : ℝ) :
    ∀ᵐ x ∂edp079P4SpaceMeasure L,
      (edp079GalerkinNormalizedPhase hL ε ρ basis a t).snd x =
        Real.sqrt ρ * edp079GalerkinFieldT basis a t x := by
  have h := edp079_galerkin_phase_value_ae hL basis (a.dVelocity t)
  have hs := Lp.coeFn_smul (Real.sqrt ρ)
    (edp079H02CurvatureCompletionToValueLp hL
      (edp079GalerkinPhaseCurvature hL basis (a.dVelocity t)))
  filter_upwards [h, hs] with x hx hsx
  change (Real.sqrt ρ • edp079H02CurvatureCompletionToValueLp hL
    (edp079GalerkinPhaseCurvature hL basis (a.dVelocity t))) x = _
  rw [hsx]
  change Real.sqrt ρ * _ = _
  rw [hx]
  rfl

/-- The second coordinate of the phase derivative is the normalized
physical Galerkin acceleration. -/
theorem edp079_galerkin_normalized_rate_acceleration_ae {L : ℝ} (hL : 0 < L)
    (ε ρ : ℝ) {n : ℕ} (basis : EDP079GalerkinFamily L n)
    (a : EDP079GalerkinTrajectory n) (t : ℝ) :
    ∀ᵐ x ∂edp079P4SpaceMeasure L,
      (edp079GalerkinNormalizedPhaseRate hL ε ρ basis a t).snd x =
        Real.sqrt ρ * edp079GalerkinFieldTT basis a t x := by
  have h := edp079_galerkin_phase_value_ae hL basis (a.dAcceleration t)
  have hs := Lp.coeFn_smul (Real.sqrt ρ)
    (edp079H02CurvatureCompletionToValueLp hL
      (edp079GalerkinPhaseCurvature hL basis (a.dAcceleration t)))
  filter_upwards [h, hs] with x hx hsx
  change (Real.sqrt ρ • edp079H02CurvatureCompletionToValueLp hL
    (edp079GalerkinPhaseCurvature hL basis (a.dAcceleration t))) x = _
  rw [hsx]
  change Real.sqrt ρ * _ = _
  rw [hx]
  rfl

/-- At every finite Galerkin time the transport and potential contribution
has an admissible spatial `L²` representative in normalized coordinates. -/
theorem edp079_galerkin_normalized_source_exists {L : ℝ}
    (ρ κ : ℝ) (Vprime : ℝ → ℝ) (hVp : Continuous Vprime) {n : ℕ}
    (basis : EDP079GalerkinFamily L n) (a : EDP079GalerkinTrajectory n) (t : ℝ) :
    ∃ f : edp079P9SpatialLp L, ∀ᵐ x ∂edp079P4SpaceMeasure L,
      f x = (Real.sqrt ρ)⁻¹ *
        (Vprime (edp079GalerkinField basis a t x) - κ * edp079GalerkinFieldX basis a t x) := by
  have hu : Continuous (edp079GalerkinField basis a t) := by
    change Continuous (fun x => ∑ i, a.d t i * (basis.mode i).phi x)
    apply continuous_finsetSum
    intro i _
    exact (continuous_iff_continuousAt.2 fun x =>
      ((basis.mode i).hasDerivAt_phi x).continuousAt).const_mul _
  have hx : Continuous (edp079GalerkinFieldX basis a t) := by
    change Continuous (fun x => ∑ i, a.d t i * (basis.mode i).phix x)
    apply continuous_finsetSum
    intro i _
    exact (continuous_iff_continuousAt.2 fun x =>
      ((basis.mode i).hasDerivAt_phix x).continuousAt).const_mul _
  let g : ℝ → ℝ := fun x => (Real.sqrt ρ)⁻¹ *
    (Vprime (edp079GalerkinField basis a t x) - κ * edp079GalerkinFieldX basis a t x)
  have hg : Continuous g := ((hVp.comp hu).sub (hx.const_mul κ)).const_mul _
  have hm := edp079P4_interval_memLp (L := L) hg.continuousOn 2
  exact ⟨hm.toLp g, hm.coeFn_toLp⟩

/-- The finite normalized source can be chosen continuously in time in
spatial `L²`, without imposing a Lipschitz condition on `Vprime`. -/
theorem edp079_galerkin_normalized_source_continuous {L : ℝ} (hL : 0 < L)
    (ρ κ : ℝ) (Vprime : ℝ → ℝ) (hVp : Continuous Vprime) {n : ℕ}
    (basis : EDP079GalerkinFamily L n) (a : EDP079GalerkinTrajectory n) :
    ∃ f : ℝ → edp079P9SpatialLp L, Continuous f ∧
      ∀ t, ∀ᵐ x ∂edp079P4SpaceMeasure L,
        f t x = (Real.sqrt ρ)⁻¹ *
          (Vprime (edp079GalerkinField basis a t x) -
            κ * edp079GalerkinFieldX basis a t x) := by
  let : CompactSpace (Set.Icc (0 : ℝ) L) := isCompact_iff_compactSpace.1 isCompact_Icc
  have hd (i : Fin n) : Continuous (fun t => a.d t i) :=
    continuous_iff_continuousAt.2 fun t => (a.hasDerivAt_d t i).continuousAt
  have hfield (b : Fin n → ℝ → ℝ) (hb : ∀ i, Continuous (b i)) :
      Continuous (fun z : ℝ × ℝ => ∑ i, a.d z.1 i * b i z.2) := by
    apply continuous_finsetSum
    intro i _
    exact ((hd i).comp continuous_fst).mul ((hb i).comp continuous_snd)
  have hu : Continuous (fun z : ℝ × ℝ => edp079GalerkinField basis a z.1 z.2) :=
    hfield (fun i => (basis.mode i).phi) (fun i =>
      continuous_iff_continuousAt.2 fun x => ((basis.mode i).hasDerivAt_phi x).continuousAt)
  have hx : Continuous (fun z : ℝ × ℝ => edp079GalerkinFieldX basis a z.1 z.2) :=
    hfield (fun i => (basis.mode i).phix) (fun i =>
      continuous_iff_continuousAt.2 fun x => ((basis.mode i).hasDerivAt_phix x).continuousAt)
  let g : ℝ × ℝ → ℝ := fun z => (Real.sqrt ρ)⁻¹ *
    (Vprime (edp079GalerkinField basis a z.1 z.2) -
      κ * edp079GalerkinFieldX basis a z.1 z.2)
  have hg : Continuous g := ((hVp.comp hu).sub (hx.const_mul κ)).const_mul _
  let G : ContinuousMap (ℝ × Set.Icc (0 : ℝ) L) ℝ :=
    ⟨fun z => g (z.1, z.2), hg.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  let projection : ContinuousMap ℝ (Set.Icc (0 : ℝ) L) :=
    ⟨Set.projIcc 0 L hL.le, continuous_projIcc⟩
  have hmap : Continuous (fun u : ContinuousMap (Set.Icc (0 : ℝ) L) ℝ =>
      edp079H02ContinuousMapToValueLp hL u) := by
    change Continuous (fun u : ContinuousMap (Set.Icc (0 : ℝ) L) ℝ =>
      (BoundedContinuousFunction.toLp (E := ℝ) (2 : ENNReal)
        (edp079P4SpaceMeasure L) ℝ)
        ((BoundedContinuousFunction.mkOfCompact u).compContinuous projection))
    exact (BoundedContinuousFunction.toLp (E := ℝ) (2 : ENNReal)
      (edp079P4SpaceMeasure L) ℝ).continuous.comp
        ((BoundedContinuousFunction.lipschitz_compContinuous projection).continuous.comp
          (ContinuousMap.isometryEquivBoundedOfCompact (Set.Icc (0 : ℝ) L) ℝ).continuous)
  refine ⟨fun t => edp079H02ContinuousMapToValueLp hL (G.curry t),
    hmap.comp G.curry.continuous, ?_⟩
  intro t
  filter_upwards [edp079P9_continuousMapToValueLp_ae hL (G.curry t),
    show ∀ᵐ x ∂edp079P4SpaceMeasure L, x ∈ Set.Icc (0 : ℝ) L from
      ae_restrict_mem measurableSet_Icc] with x hx' hxmem
  rw [hx']
  change g (t, Set.projIcc 0 L hL.le x) = g (t, x)
  rw [Set.projIcc_of_mem hL.le hxmem]

/-- Removing the energy scaling recovers the finite physical curvature. -/
theorem edp079_galerkin_spectral_curvature {L ε ρ : ℝ}
    (hL : 0 < L) (hε : 0 < ε) {n : ℕ}
    (basis : EDP079GalerkinFamily L n) (a : EDP079GalerkinTrajectory n) (t : ℝ) :
    edp079SpectralCurvature (ε := ε) hL
      ((edp079SpectralSynthesis hL).symm
        (edp079GalerkinNormalizedPhase hL ε ρ basis a t)) =
      edp079GalerkinPhaseCurvature hL basis (a.d t) := by
  unfold edp079SpectralCurvature
  rw [(edp079SpectralSynthesis hL).apply_symm_apply]
  change (Real.sqrt ε)⁻¹ • (Real.sqrt ε •
    edp079GalerkinPhaseCurvature hL basis (a.d t)) = _
  rw [smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.2 hε).ne', one_smul]

/-- The Kelvin--Voigt displacement test is the regular spectral test scaled
by the inverse square root of the mass density. -/
theorem edp079_galerkin_kelvin_test_eq_regular {L ε ρ : ℝ}
    (hL : 0 < L) (φ : EDP079RegularClampedTest L) :
    edp079KelvinVoigtIndurationTest hL (Real.sqrt ε / Real.sqrt ρ)
        (edp079GalerkinModeCurvature hL φ) =
      (Real.sqrt ρ)⁻¹ • edp079SpectralRegularTestState (ε := ε) hL φ := by
  unfold edp079KelvinVoigtIndurationTest edp079SpectralRegularTestState
  rw [← map_smul]
  apply congrArg
  apply WithLp.ofLp_injective 2
  simp [edp079GalerkinModeCurvature, smul_smul, div_eq_mul_inv, mul_comm]

/-- The intrinsic cubic force on a regular spatial test is exactly the
finite Galerkin induration variation. -/
theorem edp079_galerkin_induration_pairing {L ε ρ : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (c : ℝ) {n : ℕ}
    (basis : EDP079GalerkinFamily L n) (a : EDP079GalerkinTrajectory n)
    (t : ℝ) (φ : EDP079RegularClampedTest L) :
    edp079SpectralIndurationTestForce (ε := ε) hL c
      ((edp079SpectralSynthesis hL).symm
        (edp079GalerkinNormalizedPhase hL ε ρ basis a t))
      (edp079SpectralRegularTestState (ε := ε) hL φ) =
      c * ((∫ x, (edp079GalerkinFieldX basis a t x * φ.phix x) *
        (edp079GalerkinFieldXX basis a t x) ^ 2 ∂edp079P4SpaceMeasure L) +
        ∫ x, (edp079GalerkinFieldX basis a t x) ^ 2 *
          (edp079GalerkinFieldXX basis a t x * φ.phixx x) ∂edp079P4SpaceMeasure L) := by
  let X := (edp079SpectralSynthesis hL).symm
    (edp079GalerkinNormalizedPhase hL ε ρ basis a t)
  let Y := edp079SpectralRegularTestState (ε := ε) hL φ
  have hcurv : edp079SpectralCurvature (ε := ε) hL X =
      edp079GalerkinPhaseCurvature hL basis (a.d t) :=
    edp079_galerkin_spectral_curvature hL hε basis a t
  have hslope := edp079_spectral_slope_bounded_ae (ε := ε) hL X
  rw [hcurv] at hslope
  have hw := edp079_galerkin_phase_curvature_ae hL basis (a.d t)
  have hx := edp079_galerkin_phase_slope_ae hL basis (a.d t)
  have htest := edp079_spectral_regular_test_projections_ae hL hε φ
  change edp079SpectralIndurationTestForce hL c X Y = _
  rw [edp079_spectral_induration_test_force_apply, edp079SpectralIndurationPairing]
  congr 1
  congr 1
  · apply integral_congr_ae
    filter_upwards [hslope, hw, hx, htest] with x hs hc hp ht
    rw [← hs, hp, ← ht.1, hcurv, hc]
    rfl
  · apply integral_congr_ae
    filter_upwards [hslope, hw, hx, htest] with x hs hc hp ht
    rw [← hs, hp, hcurv, hc, ← ht.2]
    rfl

/-- The nonlinear term in the Kelvin residual is the physical Galerkin
variation divided by `sqrt ρ`. -/
theorem edp079_galerkin_kelvin_induration_pairing {L ε ρ : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (c : ℝ) {n : ℕ}
    (basis : EDP079GalerkinFamily L n) (a : EDP079GalerkinTrajectory n)
    (t : ℝ) (φ : EDP079RegularClampedTest L) :
    edp079SpectralIndurationTestForce (ε := ε) hL c
      ((edp079SpectralSynthesis hL).symm
        (edp079GalerkinNormalizedPhase hL ε ρ basis a t))
      (edp079KelvinVoigtIndurationTest hL (Real.sqrt ε / Real.sqrt ρ)
        (edp079GalerkinModeCurvature hL φ)) =
      (Real.sqrt ρ)⁻¹ * (c *
        ((∫ x, (edp079GalerkinFieldX basis a t x * φ.phix x) *
          (edp079GalerkinFieldXX basis a t x) ^ 2 ∂edp079P4SpaceMeasure L) +
        ∫ x, (edp079GalerkinFieldX basis a t x) ^ 2 *
          (edp079GalerkinFieldXX basis a t x * φ.phixx x) ∂edp079P4SpaceMeasure L)) := by
  rw [edp079_galerkin_kelvin_test_eq_regular, map_smul, smul_eq_mul,
    edp079_galerkin_induration_pairing hL hε]

/-- The inertial term in the normalized residual is the physical
acceleration pairing multiplied by `sqrt ρ`. -/
theorem edp079_galerkin_acceleration_pairing {L ε ρ : ℝ} (hL : 0 < L)
    {n : ℕ} (basis : EDP079GalerkinFamily L n) (a : EDP079GalerkinTrajectory n)
    (t : ℝ) (φ : EDP079RegularClampedTest L) :
    ⟪(edp079GalerkinNormalizedPhaseRate hL ε ρ basis a t).snd,
      edp079H02CurvatureCompletionToValueLp hL (edp079GalerkinModeCurvature hL φ)⟫_ℝ =
      Real.sqrt ρ * ∫ x, edp079GalerkinFieldTT basis a t x * φ.phi x
        ∂edp079P4SpaceMeasure L := by
  have hv : edp079H02CurvatureCompletionToValueLp hL (edp079GalerkinModeCurvature hL φ) =
      edp079H02ValueLp hL φ := edp079H02_regular_curvatureCompletionToValueLp hL φ
  rw [hv, spatial_inner_of_ae (edp079GalerkinNormalizedPhaseRate hL ε ρ basis a t).snd
    (edp079H02ValueLp hL φ)
    (fun x => Real.sqrt ρ * edp079GalerkinFieldTT basis a t x) φ.phi
    (edp079_galerkin_normalized_rate_acceleration_ae hL ε ρ basis a t)
    (edp079H02ValueMemLp hL φ).coeFn_toLp, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  ring

/-- The bending pairing uses the normalized finite curvature and a regular
clamped test without changing representatives. -/
theorem edp079_galerkin_bending_pairing {L ε ρ : ℝ} (hL : 0 < L)
    {n : ℕ} (basis : EDP079GalerkinFamily L n) (a : EDP079GalerkinTrajectory n)
    (t : ℝ) (φ : EDP079RegularClampedTest L) :
    ⟪(edp079GalerkinNormalizedPhase hL ε ρ basis a t).fst,
      edp079GalerkinModeCurvature hL φ⟫_ℝ =
      Real.sqrt ε * ∫ x, edp079GalerkinFieldXX basis a t x * φ.phixx x
        ∂edp079P4SpaceMeasure L := by
  change ⟪((edp079GalerkinNormalizedPhase hL ε ρ basis a t).fst : edp079P9SpatialLp L),
    (edp079GalerkinModeCurvature hL φ : edp079P9SpatialLp L)⟫_ℝ = _
  rw [spatial_inner_of_ae
    ((edp079GalerkinNormalizedPhase hL ε ρ basis a t).fst : edp079P9SpatialLp L)
    (edp079GalerkinModeCurvature hL φ : edp079P9SpatialLp L)
    (fun x => Real.sqrt ε * edp079GalerkinFieldXX basis a t x) φ.phixx
    (edp079_galerkin_normalized_phase_curvature_ae hL ε ρ basis a t)
    (edp079H02CurvatureMemLp hL φ).coeFn_toLp, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  ring

/-- The velocity curvature recovered from the phase derivative is exactly
the physical finite velocity curvature multiplied by `sqrt ρ`. -/
theorem edp079_galerkin_recovered_velocity_curvature {L ε ρ : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hρ : 0 < ρ) {n : ℕ}
    (basis : EDP079GalerkinFamily L n) (a : EDP079GalerkinTrajectory n) (t : ℝ) :
    (Real.sqrt ε / Real.sqrt ρ)⁻¹ •
        (edp079GalerkinNormalizedPhaseRate hL ε ρ basis a t).fst =
      Real.sqrt ρ • edp079GalerkinPhaseCurvature hL basis (a.dVelocity t) := by
  change (Real.sqrt ε / Real.sqrt ρ)⁻¹ •
      (Real.sqrt ε • edp079GalerkinPhaseCurvature hL basis (a.dVelocity t)) = _
  rw [smul_smul]
  have he : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.2 hε).ne'
  have hr : Real.sqrt ρ ≠ 0 := (Real.sqrt_pos.2 hρ).ne'
  congr 1
  field_simp

/-- Viscous and drag pairings agree with the physical finite velocity
and its slope, with their common `sqrt ρ` factor. -/
theorem edp079_galerkin_velocity_pairings {L ε ρ : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hρ : 0 < ρ) {n : ℕ}
    (basis : EDP079GalerkinFamily L n) (a : EDP079GalerkinTrajectory n)
    (t : ℝ) (φ : EDP079RegularClampedTest L) :
    let z := (Real.sqrt ε / Real.sqrt ρ)⁻¹ •
      (edp079GalerkinNormalizedPhaseRate hL ε ρ basis a t).fst
    let w := edp079GalerkinModeCurvature hL φ
    ⟪edp079H02CurvatureCompletionToSlopeLp hL z,
      edp079H02CurvatureCompletionToSlopeLp hL w⟫_ℝ =
      Real.sqrt ρ * ∫ x, edp079GalerkinFieldXT basis a t x * φ.phix x
        ∂edp079P4SpaceMeasure L ∧
    ⟪edp079H02CurvatureCompletionToValueLp hL z,
      edp079H02CurvatureCompletionToValueLp hL w⟫_ℝ =
      Real.sqrt ρ * ∫ x, edp079GalerkinFieldT basis a t x * φ.phi x
        ∂edp079P4SpaceMeasure L := by
  have hs : edp079H02CurvatureCompletionToSlopeLp hL (edp079GalerkinModeCurvature hL φ) =
      edp079H02SlopeLp hL φ := edp079H02_regular_curvatureCompletionToSlopeLp hL φ
  have hv : edp079H02CurvatureCompletionToValueLp hL (edp079GalerkinModeCurvature hL φ) =
      edp079H02ValueLp hL φ := edp079H02_regular_curvatureCompletionToValueLp hL φ
  have hsp := spatial_inner_of_ae
    (edp079H02CurvatureCompletionToSlopeLp hL
      (edp079GalerkinPhaseCurvature hL basis (a.dVelocity t)))
    (edp079H02SlopeLp hL φ) (edp079GalerkinFieldXT basis a t) φ.phix
    (edp079_galerkin_phase_slope_ae hL basis (a.dVelocity t))
    (edp079H02SlopeMemLp hL φ).coeFn_toLp
  have hvp := spatial_inner_of_ae
    (edp079H02CurvatureCompletionToValueLp hL
      (edp079GalerkinPhaseCurvature hL basis (a.dVelocity t)))
    (edp079H02ValueLp hL φ) (edp079GalerkinFieldT basis a t) φ.phi
    (edp079_galerkin_phase_value_ae hL basis (a.dVelocity t))
    (edp079H02ValueMemLp hL φ).coeFn_toLp
  dsimp only
  rw [edp079_galerkin_recovered_velocity_curvature hL hε hρ,
    map_smul, map_smul, hs, hv, real_inner_smul_left, real_inner_smul_left, hsp, hvp]
  exact ⟨rfl, rfl⟩

/-- A normalized transport–potential source has the corresponding physical
weak pairing against each regular clamped test. -/
theorem edp079_galerkin_source_pairing {L ρ κ : ℝ} (hL : 0 < L)
    {n : ℕ} (basis : EDP079GalerkinFamily L n) (a : EDP079GalerkinTrajectory n)
    (Vprime : ℝ → ℝ) (t : ℝ) (φ : EDP079RegularClampedTest L)
    (f : edp079P9SpatialLp L)
    (hf : ∀ᵐ x ∂edp079P4SpaceMeasure L,
      f x = (Real.sqrt ρ)⁻¹ *
        (Vprime (edp079GalerkinField basis a t x) - κ * edp079GalerkinFieldX basis a t x)) :
    ⟪f, edp079H02CurvatureCompletionToValueLp hL (edp079GalerkinModeCurvature hL φ)⟫_ℝ =
      (Real.sqrt ρ)⁻¹ * ∫ x, (Vprime (edp079GalerkinField basis a t x) -
        κ * edp079GalerkinFieldX basis a t x) * φ.phi x ∂edp079P4SpaceMeasure L := by
  have hv : edp079H02CurvatureCompletionToValueLp hL (edp079GalerkinModeCurvature hL φ) =
      edp079H02ValueLp hL φ := edp079H02_regular_curvatureCompletionToValueLp hL φ
  rw [hv, spatial_inner_of_ae f (edp079H02ValueLp hL φ)
    (fun x => (Real.sqrt ρ)⁻¹ *
      (Vprime (edp079GalerkinField basis a t x) - κ * edp079GalerkinFieldX basis a t x))
    φ.phi hf (edp079H02ValueMemLp hL φ).coeFn_toLp, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  ring

/-- The finite physical weak residual, split into its integrable pairings. -/
noncomputable def edp079GalerkinWeakPairings {L : ℝ} {n : ℕ}
    (ρ ν γ ε κ c : ℝ) (basis : EDP079GalerkinFamily L n)
    (a : EDP079GalerkinTrajectory n) (Vprime : ℝ → ℝ)
    (t : ℝ) (φ : EDP079RegularClampedTest L) : ℝ :=
  ρ * (∫ x, edp079GalerkinFieldTT basis a t x * φ.phi x ∂edp079P4SpaceMeasure L) +
  ν * (∫ x, edp079GalerkinFieldXT basis a t x * φ.phix x ∂edp079P4SpaceMeasure L) +
  γ * (∫ x, edp079GalerkinFieldT basis a t x * φ.phi x ∂edp079P4SpaceMeasure L) +
  ε * (∫ x, edp079GalerkinFieldXX basis a t x * φ.phixx x ∂edp079P4SpaceMeasure L) -
  (∫ x, (Vprime (edp079GalerkinField basis a t x) -
    κ * edp079GalerkinFieldX basis a t x) * φ.phi x ∂edp079P4SpaceMeasure L) +
  c * ((∫ x, (edp079GalerkinFieldX basis a t x * φ.phix x) *
    (edp079GalerkinFieldXX basis a t x) ^ 2 ∂edp079P4SpaceMeasure L) +
    ∫ x, (edp079GalerkinFieldX basis a t x) ^ 2 *
      (edp079GalerkinFieldXX basis a t x * φ.phixx x) ∂edp079P4SpaceMeasure L)

/-- The complete Kelvin residual on a regular spatial test is the
mass-normalized sum of the physical finite weak pairings. -/
theorem edp079_galerkin_kelvin_residual_eq_weak_pairings {L ε ρ : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hρ : 0 < ρ) (ν γ κ c : ℝ)
    {n : ℕ} (basis : EDP079GalerkinFamily L n) (a : EDP079GalerkinTrajectory n)
    (Vprime : ℝ → ℝ) (t : ℝ) (φ : EDP079RegularClampedTest L)
    (f : edp079P9SpatialLp L)
    (hf : ∀ᵐ x ∂edp079P4SpaceMeasure L,
      f x = (Real.sqrt ρ)⁻¹ *
        (Vprime (edp079GalerkinField basis a t x) - κ * edp079GalerkinFieldX basis a t x)) :
    edp079KelvinVoigtIndurationResidual (ε := ε) hL
      (Real.sqrt ε / Real.sqrt ρ) (ν / ρ) (γ / ρ) c
      (edp079GalerkinNormalizedPhase hL ε ρ basis a t)
      (edp079GalerkinNormalizedPhaseRate hL ε ρ basis a t) f
      (edp079GalerkinModeCurvature hL φ) =
    (Real.sqrt ρ)⁻¹ * edp079GalerkinWeakPairings ρ ν γ ε κ c basis a Vprime t φ := by
  unfold edp079GalerkinWeakPairings
  have hr : Real.sqrt ρ ≠ 0 := (Real.sqrt_pos.2 hρ).ne'
  have hρsq : ρ = Real.sqrt ρ * Real.sqrt ρ := by
    nlinarith [Real.sq_sqrt hρ.le]
  have hA : Real.sqrt ρ = (Real.sqrt ρ)⁻¹ * ρ := by
    field_simp
    nlinarith [Real.sq_sqrt hρ.le]
  have hB : (Real.sqrt ε / Real.sqrt ρ) * Real.sqrt ε =
      (Real.sqrt ρ)⁻¹ * ε := by
    field_simp
    nlinarith [Real.sq_sqrt hε.le]
  have hD (r : ℝ) : (r / ρ) * Real.sqrt ρ = (Real.sqrt ρ)⁻¹ * r := by
    field_simp
    linear_combination -r * hρsq
  have hAA (a : ℝ) : Real.sqrt ρ * a = (Real.sqrt ρ)⁻¹ * (ρ * a) := by
    calc
      _ = ((Real.sqrt ρ)⁻¹ * ρ) * a := congrArg (fun z => z * a) hA
      _ = _ := by ring
  have hBB (a : ℝ) : (Real.sqrt ε / Real.sqrt ρ) * (Real.sqrt ε * a) =
      (Real.sqrt ρ)⁻¹ * (ε * a) := by
    rw [← mul_assoc, hB]
    ring
  have hDD (r a : ℝ) : (r / ρ) * (Real.sqrt ρ * a) =
      (Real.sqrt ρ)⁻¹ * (r * a) := by
    rw [← mul_assoc, hD]
    ring
  obtain ⟨hs, hv⟩ := edp079_galerkin_velocity_pairings hL hε hρ basis a t φ
  rw [edp079_kelvin_voigt_induration_residual_apply,
    edp079_galerkin_acceleration_pairing hL basis a t φ,
    edp079_galerkin_source_pairing hL basis a Vprime t φ f hf,
    edp079_galerkin_bending_pairing hL basis a t φ,
    hs, hv, edp079_galerkin_kelvin_induration_pairing hL hε]
  rw [hAA, hBB, hDD ν, hDD γ]
  ring

/-- The split pairings equal the original finite weak residual when the
potential derivative is continuous. -/
theorem edp079_galerkin_weak_pairings_eq_residual {L : ℝ} (hL : 0 < L)
    (ρ ν γ ε κ c : ℝ) {n : ℕ} (basis : EDP079GalerkinFamily L n)
    (a : EDP079GalerkinTrajectory n) (Vprime : ℝ → ℝ) (hVp : Continuous Vprime)
    (t : ℝ) (φ : EDP079RegularClampedTest L) :
    edp079GalerkinWeakPairings ρ ν γ ε κ c basis a Vprime t φ =
      edp079ContinuousWeakResidual L ρ ν γ ε κ c Vprime
        (edp079GalerkinField basis a t) (edp079GalerkinFieldT basis a t)
        (edp079GalerkinFieldTT basis a t) (edp079GalerkinFieldX basis a t)
        (edp079GalerkinFieldXX basis a t) (edp079GalerkinFieldXT basis a t)
        φ.phi φ.phix φ.phixx := by
  let S := Set.Icc (0 : ℝ) L
  have hφ : ContinuousOn φ.phi S := by
    simpa only [S, Set.uIcc_of_le hL.le] using φ.phi_continuousOn
  have hφx : ContinuousOn φ.phix S := by
    simpa only [S, Set.uIcc_of_le hL.le] using φ.phix_continuousOn
  have hφxx : ContinuousOn φ.phixx S := by
    simpa only [S, Set.uIcc_of_le hL.le] using φ.phixx_continuousOn
  have hfield (d : EDP079GalerkinCoefficients n) (b : Fin n → ℝ → ℝ)
      (hb : ∀ i, ContinuousOn (b i) S) :
      ContinuousOn (fun x => ∑ i, d i * b i x) S := by
    apply continuousOn_finsetSum
    intro i _
    exact (hb i).const_mul (d i)
  have hc (i : Fin n) : ContinuousOn (basis.mode i).phi S := by
    simpa only [S, Set.uIcc_of_le hL.le] using (basis.mode i).phi_continuousOn
  have hcx (i : Fin n) : ContinuousOn (basis.mode i).phix S := by
    simpa only [S, Set.uIcc_of_le hL.le] using (basis.mode i).phix_continuousOn
  have hcxx (i : Fin n) : ContinuousOn (basis.mode i).phixx S := by
    simpa only [S, Set.uIcc_of_le hL.le] using (basis.mode i).phixx_continuousOn
  have hU : ContinuousOn (edp079GalerkinField basis a t) S :=
    hfield (a.d t) (fun i => (basis.mode i).phi) hc
  have hV : ContinuousOn (edp079GalerkinFieldT basis a t) S :=
    hfield (a.dVelocity t) (fun i => (basis.mode i).phi) hc
  have hA : ContinuousOn (edp079GalerkinFieldTT basis a t) S :=
    hfield (a.dAcceleration t) (fun i => (basis.mode i).phi) hc
  have hP : ContinuousOn (edp079GalerkinFieldX basis a t) S :=
    hfield (a.d t) (fun i => (basis.mode i).phix) hcx
  have hW : ContinuousOn (edp079GalerkinFieldXX basis a t) S :=
    hfield (a.d t) (fun i => (basis.mode i).phixx) hcxx
  have hD : ContinuousOn (edp079GalerkinFieldXT basis a t) S :=
    hfield (a.dVelocity t) (fun i => (basis.mode i).phix) hcx
  have hint {g : ℝ → ℝ} (hg : ContinuousOn g S) :
      Integrable g (edp079P4SpaceMeasure L) := by
    simpa only [edp079P4SpaceMeasure, S, IntegrableOn] using hg.integrableOn_compact isCompact_Icc
  have iA : Integrable (fun x => edp079GalerkinFieldTT basis a t x * φ.phi x)
      (edp079P4SpaceMeasure L) := hint (hA.mul hφ)
  have iD : Integrable (fun x => edp079GalerkinFieldXT basis a t x * φ.phix x)
      (edp079P4SpaceMeasure L) := hint (hD.mul hφx)
  have iV : Integrable (fun x => edp079GalerkinFieldT basis a t x * φ.phi x)
      (edp079P4SpaceMeasure L) := hint (hV.mul hφ)
  have iW : Integrable (fun x => edp079GalerkinFieldXX basis a t x * φ.phixx x)
      (edp079P4SpaceMeasure L) := hint (hW.mul hφxx)
  have iF : Integrable (fun x => (Vprime (edp079GalerkinField basis a t x) -
      κ * edp079GalerkinFieldX basis a t x) * φ.phi x) (edp079P4SpaceMeasure L) :=
    hint (((hVp.continuousOn.comp hU (fun _ _ => Set.mem_univ _)).sub
    (hP.const_mul κ)).mul hφ)
  have iN₁ : Integrable (fun x => (edp079GalerkinFieldX basis a t x * φ.phix x) *
      (edp079GalerkinFieldXX basis a t x) ^ 2) (edp079P4SpaceMeasure L) :=
    hint ((hP.mul hφx).mul (hW.pow 2))
  have iN₂ : Integrable (fun x => (edp079GalerkinFieldX basis a t x) ^ 2 *
      (edp079GalerkinFieldXX basis a t x * φ.phixx x)) (edp079P4SpaceMeasure L) :=
    hint ((hP.pow 2).mul (hW.mul hφxx))
  unfold edp079GalerkinWeakPairings edp079ContinuousWeakResidual
  rw [intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc]
  change _ = ∫ x, edp079ContinuousWeakResidualDensity ρ ν γ ε κ c Vprime
    (edp079GalerkinField basis a t) (edp079GalerkinFieldT basis a t)
    (edp079GalerkinFieldTT basis a t) (edp079GalerkinFieldX basis a t)
    (edp079GalerkinFieldXX basis a t) (edp079GalerkinFieldXT basis a t)
    φ.phi φ.phix φ.phixx x ∂edp079P4SpaceMeasure L
  have hsplit :
      (∫ x, edp079ContinuousWeakResidualDensity ρ ν γ ε κ c Vprime
        (edp079GalerkinField basis a t) (edp079GalerkinFieldT basis a t)
        (edp079GalerkinFieldTT basis a t) (edp079GalerkinFieldX basis a t)
        (edp079GalerkinFieldXX basis a t) (edp079GalerkinFieldXT basis a t)
        φ.phi φ.phix φ.phixx x ∂edp079P4SpaceMeasure L) =
      ∫ x, ρ * (edp079GalerkinFieldTT basis a t x * φ.phi x) +
        ν * (edp079GalerkinFieldXT basis a t x * φ.phix x) +
        γ * (edp079GalerkinFieldT basis a t x * φ.phi x) +
        ε * (edp079GalerkinFieldXX basis a t x * φ.phixx x) -
        ((Vprime (edp079GalerkinField basis a t x) -
          κ * edp079GalerkinFieldX basis a t x) * φ.phi x) +
        c * ((edp079GalerkinFieldX basis a t x * φ.phix x) *
          (edp079GalerkinFieldXX basis a t x) ^ 2) +
        c * ((edp079GalerkinFieldX basis a t x) ^ 2 *
          (edp079GalerkinFieldXX basis a t x * φ.phixx x)) ∂edp079P4SpaceMeasure L := by
    apply integral_congr_ae
    filter_upwards with x
    simp only [edp079ContinuousWeakResidualDensity, edp079ContinuousIndurationFirstVariationDensity]
    ring
  rw [hsplit]
  have i₁ := iA.const_mul ρ
  have i₂ := iD.const_mul ν
  have i₃ := iV.const_mul γ
  have i₄ := iW.const_mul ε
  have i₆ := iN₁.const_mul c
  have i₇ := iN₂.const_mul c
  have e₇ := integral_add (((((i₁.add i₂).add i₃).add i₄).sub iF).add i₆) i₇
  have e₆ := integral_add ((((i₁.add i₂).add i₃).add i₄).sub iF) i₆
  have e₅ := integral_sub (((i₁.add i₂).add i₃).add i₄) iF
  have e₄ := integral_add ((i₁.add i₂).add i₃) i₄
  have e₃ := integral_add (i₁.add i₂) i₃
  have e₂ := integral_add i₁ i₂
  simp only [Pi.add_apply, Pi.sub_apply] at e₇ e₆ e₅ e₄ e₃
  rw [e₇, e₆, e₅, e₄, e₃, e₂]
  simp only [integral_const_mul]
  ring

/-- The Kelvin residual on a Galerkin mode is its physical modal residual,
normalized by the square root of the mass density. -/
theorem edp079_galerkin_kelvin_residual_eq_mode_residual {L ε ρ : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hρ : 0 < ρ) (ν γ κ c : ℝ)
    {n : ℕ} (basis : EDP079GalerkinFamily L n) (a : EDP079GalerkinTrajectory n)
    (Vprime : ℝ → ℝ) (hVp : Continuous Vprime) (t : ℝ) (i : Fin n)
    (f : edp079P9SpatialLp L)
    (hf : ∀ᵐ x ∂edp079P4SpaceMeasure L,
      f x = (Real.sqrt ρ)⁻¹ *
        (Vprime (edp079GalerkinField basis a t x) - κ * edp079GalerkinFieldX basis a t x)) :
    edp079KelvinVoigtIndurationResidual (ε := ε) hL
      (Real.sqrt ε / Real.sqrt ρ) (ν / ρ) (γ / ρ) c
      (edp079GalerkinNormalizedPhase hL ε ρ basis a t)
      (edp079GalerkinNormalizedPhaseRate hL ε ρ basis a t) f
      (edp079GalerkinModeCurvature hL (basis.mode i)) =
    (Real.sqrt ρ)⁻¹ *
      edp079GalerkinTrajectoryModeResidual basis a ρ ν γ ε κ c Vprime t i := by
  rw [edp079_galerkin_kelvin_residual_eq_weak_pairings hL hε hρ ν γ κ c basis a
    Vprime t (basis.mode i) f hf,
    edp079_galerkin_weak_pairings_eq_residual hL ρ ν γ ε κ c basis a Vprime hVp
      t (basis.mode i)]
  rfl

/-- Every projected Galerkin equation annihilates the corresponding
Kelvin--Voigt residual. -/
theorem edp079_galerkin_kelvin_residual_mode_zero {L ε ρ : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hρ : 0 < ρ) (ν γ κ c : ℝ)
    {n : ℕ} (basis : EDP079GalerkinFamily L n) (a : EDP079GalerkinTrajectory n)
    (Vprime : ℝ → ℝ) (hVp : Continuous Vprime)
    (hsystem : EDP079GalerkinTrajectorySystem basis a ρ ν γ ε κ c Vprime)
    (t : ℝ) (i : Fin n) (f : edp079P9SpatialLp L)
    (hf : ∀ᵐ x ∂edp079P4SpaceMeasure L,
      f x = (Real.sqrt ρ)⁻¹ *
        (Vprime (edp079GalerkinField basis a t x) - κ * edp079GalerkinFieldX basis a t x)) :
    edp079KelvinVoigtIndurationResidual (ε := ε) hL
      (Real.sqrt ε / Real.sqrt ρ) (ν / ρ) (γ / ρ) c
      (edp079GalerkinNormalizedPhase hL ε ρ basis a t)
      (edp079GalerkinNormalizedPhaseRate hL ε ρ basis a t) f
      (edp079GalerkinModeCurvature hL (basis.mode i)) = 0 := by
  rw [edp079_galerkin_kelvin_residual_eq_mode_residual hL hε hρ ν γ κ c basis a
    Vprime hVp t i f hf, hsystem t i, mul_zero]

/-- For the concrete clamped family, modal cancellation also holds on
the normalized curvature Hilbert basis. -/
theorem edp079_clamped_galerkin_kelvin_spectral_mode_zero {L ε ρ : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hρ : 0 < ρ) (ν γ κ c : ℝ)
    {n : ℕ} (a : EDP079GalerkinTrajectory n)
    (Vprime : ℝ → ℝ) (hVp : Continuous Vprime)
    (hsystem : EDP079GalerkinTrajectorySystem
      (clampedBiharmonicFiniteFamily hL n).toGalerkinFamily a ρ ν γ ε κ c Vprime)
    (t : ℝ) (i : ℕ) (hi : i < n) (f : edp079P9SpatialLp L)
    (hf : ∀ᵐ x ∂edp079P4SpaceMeasure L,
      f x = (Real.sqrt ρ)⁻¹ *
        (Vprime (edp079GalerkinField (clampedBiharmonicFiniteFamily hL n).toGalerkinFamily a t x) -
          κ * edp079GalerkinFieldX (clampedBiharmonicFiniteFamily hL n).toGalerkinFamily a t x)) :
    edp079KelvinVoigtIndurationResidual (ε := ε) hL
      (Real.sqrt ε / Real.sqrt ρ) (ν / ρ) (γ / ρ) c
      (edp079GalerkinNormalizedPhase hL ε ρ
        (clampedBiharmonicFiniteFamily hL n).toGalerkinFamily a t)
      (edp079GalerkinNormalizedPhaseRate hL ε ρ
        (clampedBiharmonicFiniteFamily hL n).toGalerkinFamily a t) f
      (edp079SpectralCurvatureBasis hL i) = 0 := by
  have hz := edp079_galerkin_kelvin_residual_mode_zero hL hε hρ ν γ κ c
    (clampedBiharmonicFiniteFamily hL n).toGalerkinFamily a Vprime hVp hsystem t
    ⟨i, hi⟩ f hf
  rw [edp079_spectralCurvatureBasis_apply]
  change edp079KelvinVoigtIndurationResidual (ε := ε) hL
    (Real.sqrt ε / Real.sqrt ρ) (ν / ρ) (γ / ρ) c
    (edp079GalerkinNormalizedPhase hL ε ρ
      (clampedBiharmonicFiniteFamily hL n).toGalerkinFamily a t)
    (edp079GalerkinNormalizedPhaseRate hL ε ρ
      (clampedBiharmonicFiniteFamily hL n).toGalerkinFamily a t) f
    ((Real.sqrt (clampedEigenvalue L i))⁻¹ •
      edp079GalerkinModeCurvature hL (clampedTestMode hL i)) = 0
  rw [map_smul]
  have hz' : edp079KelvinVoigtIndurationResidual (ε := ε) hL
      (Real.sqrt ε / Real.sqrt ρ) (ν / ρ) (γ / ρ) c
      (edp079GalerkinNormalizedPhase hL ε ρ
        (clampedBiharmonicFiniteFamily hL n).toGalerkinFamily a t)
      (edp079GalerkinNormalizedPhaseRate hL ε ρ
        (clampedBiharmonicFiniteFamily hL n).toGalerkinFamily a t) f
      (edp079GalerkinModeCurvature hL (clampedTestMode hL i)) = 0 := by
    exact hz
  rw [hz', smul_zero]

/-- A fixed-time limit of concrete Galerkin phases lies in the nonlinear
weak graph, provided the indicated strong and weak limits exist. -/
theorem edp079_clamped_galerkin_limit_mem_kelvin_graph {L ε ρ : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hρ : 0 < ρ) (ν γ κ c : ℝ)
    (a : ∀ n, EDP079GalerkinTrajectory n)
    (s : ℕ → ℕ) (hs : StrictMono s)
    (Vprime : ℝ → ℝ) (hVp : Continuous Vprime) (t : ℝ)
    (hsystem : ∀ n, EDP079GalerkinTrajectorySystem
      (clampedBiharmonicFiniteFamily hL n).toGalerkinFamily (a n) ρ ν γ ε κ c Vprime)
    (f : ℕ → edp079P9SpatialLp L)
    (hf : ∀ n, ∀ᵐ x ∂edp079P4SpaceMeasure L,
      f n x = (Real.sqrt ρ)⁻¹ *
        (Vprime (edp079GalerkinField (clampedBiharmonicFiniteFamily hL (s n)).toGalerkinFamily
          (a (s n)) t x) - κ * edp079GalerkinFieldX
          (clampedBiharmonicFiniteFamily hL (s n)).toGalerkinFamily (a (s n)) t x))
    (p₀ q₀ : EDP079ScaledPhysicalPhase hL) (f₀ : edp079P9SpatialLp L)
    (hp : Filter.Tendsto (fun n => (edp079GalerkinNormalizedPhase hL ε ρ
      (clampedBiharmonicFiniteFamily hL (s n)).toGalerkinFamily (a (s n)) t).fst)
      Filter.atTop (nhds p₀.fst))
    (hpvel : ∀ y : edp079P9SpatialLp L, Filter.Tendsto
      (fun n => ⟪(edp079GalerkinNormalizedPhase hL ε ρ
        (clampedBiharmonicFiniteFamily hL (s n)).toGalerkinFamily (a (s n)) t).snd, y⟫_ℝ)
      Filter.atTop (nhds ⟪p₀.snd, y⟫_ℝ))
    (hqfst : ∀ w : edp079H02CurvatureCompletion hL, Filter.Tendsto
      (fun n => ⟪(edp079GalerkinNormalizedPhaseRate hL ε ρ
        (clampedBiharmonicFiniteFamily hL (s n)).toGalerkinFamily (a (s n)) t).fst, w⟫_ℝ)
      Filter.atTop (nhds ⟪q₀.fst, w⟫_ℝ))
    (hqsnd : ∀ y : edp079P9SpatialLp L, Filter.Tendsto
      (fun n => ⟪(edp079GalerkinNormalizedPhaseRate hL ε ρ
        (clampedBiharmonicFiniteFamily hL (s n)).toGalerkinFamily (a (s n)) t).snd, y⟫_ℝ)
      Filter.atTop (nhds ⟪q₀.snd, y⟫_ℝ))
    (hfweak : ∀ y : edp079P9SpatialLp L,
      Filter.Tendsto (fun n => ⟪f n, y⟫_ℝ) Filter.atTop (nhds ⟪f₀, y⟫_ℝ)) :
    (p₀, q₀) ∈ edp079KelvinVoigtIndurationGraph (ε := ε) hL
      (Real.sqrt ε / Real.sqrt ρ) (ν / ρ) (γ / ρ) c f₀ := by
  have hk : Real.sqrt ε / Real.sqrt ρ ≠ 0 :=
    div_ne_zero (Real.sqrt_pos.2 hε).ne' (Real.sqrt_pos.2 hρ).ne'
  apply edp079_kelvin_voigt_induration_graph_of_modal_projection hL hk (ν / ρ) (γ / ρ) c
    (fun n => edp079GalerkinNormalizedPhase hL ε ρ
      (clampedBiharmonicFiniteFamily hL (s n)).toGalerkinFamily (a (s n)) t)
    (fun n => edp079GalerkinNormalizedPhaseRate hL ε ρ
      (clampedBiharmonicFiniteFamily hL (s n)).toGalerkinFamily (a (s n)) t)
    f p₀ q₀ f₀ hp hpvel hqfst hqsnd hfweak
  · intro n
    exact edp079_galerkin_normalized_phase_residual_kinematic hL hε hρ
      (clampedBiharmonicFiniteFamily hL (s n)).toGalerkinFamily (a (s n)) t
  · intro n i hi
    exact edp079_clamped_galerkin_kelvin_spectral_mode_zero hL hε hρ ν γ κ c
      (a (s n)) Vprime hVp (hsystem (s n)) t i (lt_of_lt_of_le hi (hs.id_le n)) (f n) (hf n)

/-- The normalized curvature energy is exactly ε times the finite
Galerkin curvature energy. -/
theorem edp079_galerkin_normalized_curvature_energy {L ε ρ : ℝ}
    (hL : 0 < L) (hε : 0 ≤ ε) {n : ℕ}
    (basis : EDP079GalerkinFamily L n) (a : EDP079GalerkinTrajectory n) (t : ℝ) :
    ‖(edp079GalerkinNormalizedPhase hL ε ρ basis a t).fst‖ ^ 2 =
      ε * ∫ x in Set.Icc (0 : ℝ) L, (edp079GalerkinFieldXX basis a t x) ^ 2 := by
  have hzero : ∀ᵐ x ∂edp079P4SpaceMeasure L,
      ((0 : edp079H02CurvatureCompletion hL) : edp079P9SpatialLp L) x =
        Real.sqrt ε * (0 : ℝ) := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (edp079P4SpaceMeasure L)] with x hx
    simpa using hx
  have h := edp079_kelvin_voigt_normalized_curvature_slice hL hε
    (edp079GalerkinNormalizedPhase hL ε ρ basis a t).fst 0
    (edp079GalerkinFieldXX basis a t) (fun _ => 0)
    (edp079_galerkin_normalized_phase_curvature_ae hL ε ρ basis a t) hzero
  simpa only [sub_zero] using h

/-- Space-time convergence of the physical curvatures constructs a
time-`L²` limit in the completed curvature space. A further subsequence
converges strongly for almost every time, and the limit represents the
normalized physical curvature on almost every spatial slice. -/
theorem edp079_galerkin_curvature_phase_limit_of_P3
    {L ε ρ T : ℝ} (hL : 0 < L) (hε : 0 ≤ ε)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (trajectory : ∀ n, EDP079GalerkinTrajectory n) (s : ℕ → ℕ)
    (w : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hw : Tendsto (fun n => edp079P3CurvatureLp hL.le family trajectory T (s n))
      atTop (nhds w)) :
    ∃ (q : Lp (edp079H02CurvatureCompletion hL) 2
        (volume.restrict (Set.Icc (0 : ℝ) T))) (r : ℕ → ℕ),
      StrictMono r ∧
      Tendsto (fun n => ∫ t, ‖(edp079GalerkinNormalizedPhase hL ε ρ
        (family.finite (s n)).toGalerkinFamily (trajectory (s n)) t).fst - q t‖ ^ 2
          ∂(volume.restrict (Set.Icc (0 : ℝ) T))) atTop (nhds 0) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
        Tendsto (fun n => (edp079GalerkinNormalizedPhase hL ε ρ
          (family.finite (s (r n))).toGalerkinFamily (trajectory (s (r n))) t).fst)
          atTop (nhds (q t))) ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
        ∀ᵐ x ∂edp079P4SpaceMeasure L,
          ((q t : edp079H02CurvatureCompletion hL) : edp079P9SpatialLp L) x =
            Real.sqrt ε * w (t, x) := by
  let : CompleteSpace (edp079H02CurvatureCompletion hL) :=
    edp079H02_curvatureCompletion_complete hL
  let μ := volume.restrict (Set.Icc (0 : ℝ) T)
  let p : ℕ → ℝ → edp079H02CurvatureCompletion hL := fun n t =>
    (edp079GalerkinNormalizedPhase hL ε ρ
      (family.finite (s n)).toGalerkinFamily (trajectory (s n)) t).fst
  let W : ℕ → Lp ℝ 2 (edp079P3SpacetimeMeasure T L) := fun n =>
    edp079P3CurvatureLp hL.le family trajectory T (s n)
  have hpcont (n : ℕ) : Continuous (p n) := by
    have hphase : Continuous (edp079GalerkinNormalizedPhase hL ε ρ
        (family.finite (s n)).toGalerkinFamily (trajectory (s n))) :=
      continuous_iff_continuousAt.2 fun t =>
        (edp079_galerkin_normalized_phase_hasDerivAt hL ε ρ _ _ t).continuousAt
    exact (WithLp.fstL (p := 2) (𝕜 := ℝ)
      (α := edp079H02CurvatureCompletion hL) (β := edp079P9SpatialLp L)).continuous.comp hphase
  have hpLp (n : ℕ) : MemLp (p n) 2 μ := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hpcont n).continuousOn
    exact MemLp.of_bound ((hpcont n).continuousOn.aestronglyMeasurable measurableSet_Icc) C
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht => hC t ht)
  let P : ℕ → Lp (edp079H02CurvatureCompletion hL) 2 μ := fun n =>
    (hpLp n).toLp (p n)
  have hnorm (n m : ℕ) :
      ‖P n - P m‖ ^ 2 = ∫ t, ‖p n t - p m t‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (P n) (P m), (hpLp n).coeFn_toLp,
      (hpLp m).coeFn_toLp] with t hs hn hm
    change ⟪(P n - P m) t, (P n - P m) t⟫_ℝ = _
    rw [hs]
    change ⟪P n t - P m t, P n t - P m t⟫_ℝ = _
    change P n t = p n t at hn
    change P m t = p m t at hm
    rw [hn, hm, real_inner_self_eq_norm_sq]
  have hdist (n m : ℕ) : ‖P n - P m‖ ^ 2 = ε * ‖W n - W m‖ ^ 2 := by
    let g : ℝ × ℝ → ℝ := fun z =>
      edp079P3CurvatureField family trajectory (s n) z -
        edp079P3CurvatureField family trajectory (s m) z
    have hg : MemLp g 2 (edp079P3SpacetimeMeasure T L) :=
      (edp079P3CurvatureField_memLp hL.le family trajectory T (s n)).sub
        (edp079P3CurvatureField_memLp hL.le family trajectory T (s m))
    have hwNorm : ‖hg.toLp g‖ ^ 2 = ‖W n - W m‖ ^ 2 := by
      change ‖((edp079P3CurvatureField_memLp hL.le family trajectory T (s n)).sub
        (edp079P3CurvatureField_memLp hL.le family trajectory T (s m))).toLp
          (edp079P3CurvatureField family trajectory (s n) -
            edp079P3CurvatureField family trajectory (s m))‖ ^ 2 = _
      rw [MemLp.toLp_sub]
      rfl
    rw [hnorm, ← hwNorm, edp079_memLp_norm_sq_integral hg, edp079P3SpacetimeMeasure,
      integral_prod _ hg.integrable_sq, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    apply edp079_kelvin_voigt_normalized_curvature_slice hL hε
    · exact edp079_galerkin_normalized_phase_curvature_ae hL ε ρ _ _ t
    · exact edp079_galerkin_normalized_phase_curvature_ae hL ε ρ _ _ t
  have hdist' (n m : ℕ) : dist (P n) (P m) = Real.sqrt ε * dist (W n) (W m) := by
    rw [dist_eq_norm, dist_eq_norm]
    have hnon : 0 ≤ Real.sqrt ε * ‖W n - W m‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    apply (sq_eq_sq₀ (norm_nonneg _) hnon).mp
    rw [mul_pow, Real.sq_sqrt hε]
    exact hdist n m
  have hc : CauchySeq P := by
    have hcW : CauchySeq W := hw.cauchySeq
    rw [cauchySeq_iff_tendsto_dist_atTop_0] at hcW ⊢
    simpa only [hdist', mul_zero] using hcW.const_mul (Real.sqrt ε)
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hc
  obtain ⟨r, hr, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hq).exists_seq_tendsto_ae
  have hP3measure : TendstoInMeasure (edp079P3SpacetimeMeasure T L)
      (fun n => edp079P3CurvatureField family trajectory (s (r n))) atTop w :=
    TendstoInMeasure.congr
      (fun n => (edp079P3CurvatureField_memLp hL.le family trajectory T (s (r n))).coeFn_toLp)
      EventuallyEq.rfl (tendstoInMeasure_of_tendsto_Lp (hw.comp hr.tendsto_atTop))
  obtain ⟨j, hj, hjlim⟩ := hP3measure.exists_seq_tendsto_ae
  have hslices : ∀ᵐ t ∂μ, ∀ᵐ x ∂edp079P4SpaceMeasure L,
      Tendsto (fun n => edp079P3CurvatureField family trajectory (s (r (j n))) (t, x))
        atTop (nhds (w (t, x))) :=
    Measure.ae_ae_of_ae_prod (μ := μ) (ν := edp079P4SpaceMeasure L) hjlim
  have heq : ∀ᵐ t ∂μ, ∀ n, P n t = p n t := by
    exact ae_all_iff.2 fun n => (hpLp n).coeFn_toLp
  have hnormLimit (n : ℕ) :
      ‖P n - q‖ ^ 2 = ∫ t, ‖p n t - q t‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (P n) q, (hpLp n).coeFn_toLp] with t hs hn
    change ⟪(P n - q) t, (P n - q) t⟫_ℝ = _
    rw [hs]
    change ⟪P n t - q t, P n t - q t⟫_ℝ = _
    change P n t = p n t at hn
    rw [hn, real_inner_self_eq_norm_sq]
  have htime : Tendsto (fun n => ∫ t, ‖p n t - q t‖ ^ 2 ∂μ) atTop (nhds 0) := by
    simp_rw [← hnormLimit]
    simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
      (hq.sub (tendsto_const_nhds (x := q))).norm.pow 2
  refine ⟨q, r ∘ j, hr.comp hj, htime, ?_, ?_⟩
  · filter_upwards [hlim, heq] with t ht htEq
    simpa only [Function.comp_def, htEq] using ht.comp hj.tendsto_atTop
  · have hphase : ∀ᵐ t ∂μ, Tendsto (fun n => p (r (j n)) t) atTop (nhds (q t)) := by
      filter_upwards [hlim, heq] with t ht htEq
      simpa only [Function.comp_def, htEq] using ht.comp hj.tendsto_atTop
    filter_upwards [hphase, hslices] with t ht hxt
    let b : ℕ → edp079P9SpatialLp L := fun n => (p (r (j n)) t : edp079P9SpatialLp L)
    have hb : Tendsto b atTop (nhds ((q t : edp079H02CurvatureCompletion hL) :
        edp079P9SpatialLp L)) :=
      continuous_subtype_val.continuousAt.tendsto.comp ht
    obtain ⟨k, hk, hklim⟩ := (tendstoInMeasure_of_tendsto_Lp hb).exists_seq_tendsto_ae
    have hreps : ∀ᵐ x ∂edp079P4SpaceMeasure L, ∀ n,
        b n x = Real.sqrt ε *
          edp079P3CurvatureField family trajectory (s (r (j n))) (t, x) := by
      apply ae_all_iff.2
      intro n
      exact edp079_galerkin_normalized_phase_curvature_ae hL ε ρ _ _ t
    filter_upwards [hxt, hklim, hreps] with x hx hbx hrep
    have hphysical : Tendsto (fun n => Real.sqrt ε *
        edp079P3CurvatureField family trajectory (s (r (j (k n)))) (t, x))
        atTop (nhds (Real.sqrt ε * w (t, x))) :=
      (hx.comp hk.tendsto_atTop).const_mul (Real.sqrt ε)
    have hbx' : Tendsto (fun n => Real.sqrt ε *
        edp079P3CurvatureField family trajectory (s (r (j (k n)))) (t, x))
        atTop (nhds (((q t : edp079H02CurvatureCompletion hL) :
          edp079P9SpatialLp L) x)) := by
      simpa only [hrep] using hbx
    exact tendsto_nhds_unique hbx' hphysical

/-- The same P3 subsequence also converges almost everywhere in time in
the dual norm of the intrinsic cubic force. -/
theorem edp079_galerkin_force_ae_tendsto_of_P3
    {L ε ρ T : ℝ} (hL : 0 < L) (hε : 0 ≤ ε) (c : ℝ)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (trajectory : ∀ n, EDP079GalerkinTrajectory n) (s : ℕ → ℕ)
    (w : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hw : Tendsto (fun n => edp079P3CurvatureLp hL.le family trajectory T (s n))
      atTop (nhds w)) :
    ∃ (q : Lp (edp079H02CurvatureCompletion hL) 2
        (volume.restrict (Set.Icc (0 : ℝ) T))) (r : ℕ → ℕ),
      StrictMono r ∧
      (∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
        Tendsto (fun n => edp079SpectralIndurationTestForce (ε := ε) hL c
          ((edp079SpectralSynthesis hL).symm
            (edp079GalerkinNormalizedPhase hL ε ρ
              (family.finite (s (r n))).toGalerkinFamily (trajectory (s (r n))) t)))
          atTop (nhds (edp079SpectralIndurationTestForce (ε := ε) hL c
            ((edp079SpectralSynthesis hL).symm
              (WithLp.toLp 2 (q t, (0 : edp079P9SpatialLp L))))))) ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
        ∀ᵐ x ∂edp079P4SpaceMeasure L,
          ((q t : edp079H02CurvatureCompletion hL) : edp079P9SpatialLp L) x =
            Real.sqrt ε * w (t, x) := by
  obtain ⟨q, r, hr, _, hphase, hprojection⟩ :=
    edp079_galerkin_curvature_phase_limit_of_P3 hL hε family trajectory s w hw
  refine ⟨q, r, hr, ?_, hprojection⟩
  filter_upwards [hphase] with t ht
  apply edp079_kelvin_voigt_induration_force_tendsto_of_curvature hL c
  exact ht

/-- P2 curvature and velocity bounds together with the integrated spectral
estimate construct a common subsequence for the physical curvature, its
completed phase coordinate, and the cubic dual force. -/
theorem edp079_galerkin_curvature_force_subsequence_of_P2
    {L ε ρ T U V B : ℝ} (hL : 0 < L) (hε : 0 ≤ ε) (hT : 0 ≤ T) (c : ℝ)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (trajectory : ∀ n, EDP079GalerkinTrajectory n)
    (hU : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXX (family.finite n).toGalerkinFamily (trajectory n) t x) ^ 2) ≤ U)
    (hV : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (family.finite n).toGalerkinFamily (trajectory n) t x) ^ 2) ≤ V)
    (hB : ∀ n, (∫ t in (0 : ℝ)..T, (edp079P3SpectralX family trajectory n t) ^ 2) ≤ B) :
    ∃ (w : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
      (q : Lp (edp079H02CurvatureCompletion hL) 2
        (volume.restrict (Set.Icc (0 : ℝ) T))) (s : ℕ → ℕ),
      StrictMono s ∧
      Tendsto (fun n => edp079P3CurvatureLp hL.le family trajectory T (s n))
        atTop (nhds w) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
        Tendsto (fun n => (edp079GalerkinNormalizedPhase hL ε ρ
          (family.finite (s n)).toGalerkinFamily (trajectory (s n)) t).fst)
          atTop (nhds (q t)) ∧
        Tendsto (fun n => edp079SpectralIndurationTestForce (ε := ε) hL c
          ((edp079SpectralSynthesis hL).symm
            (edp079GalerkinNormalizedPhase hL ε ρ
              (family.finite (s n)).toGalerkinFamily (trajectory (s n)) t)))
          atTop (nhds (edp079SpectralIndurationTestForce (ε := ε) hL c
            ((edp079SpectralSynthesis hL).symm
              (WithLp.toLp 2 (q t, (0 : edp079P9SpatialLp L))))))) ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
        ∀ᵐ x ∂edp079P4SpaceMeasure L,
          ((q t : edp079H02CurvatureCompletion hL) : edp079P9SpatialLp L) x =
            Real.sqrt ε * w (t, x) := by
  obtain ⟨w, s, hs, hw⟩ :=
    edp079P3_curvature_subsequence_of_P2_and_integrated_bound hL.le hT
      family trajectory hU hV hB
  obtain ⟨q, r, hr, _, hphase, hprojection⟩ :=
    edp079_galerkin_curvature_phase_limit_of_P3 hL hε family trajectory s w hw
  refine ⟨w, q, s ∘ r, hs.comp hr, ?_, ?_, hprojection⟩
  · exact hw.comp hr.tendsto_atTop
  · filter_upwards [hphase] with t ht
    refine ⟨ht, ?_⟩
    apply edp079_kelvin_voigt_induration_force_tendsto_of_curvature hL c
    exact ht

/-- A P2 curvature bound upgrades P3 convergence to time-integrated
dual-force convergence on the original indices, without assuming that
the limiting curvature representative is continuous. -/
theorem edp079_galerkin_force_integral_of_P3
    {L ε ρ T B : ℝ} (hL : 0 < L) (hε : 0 ≤ ε) (hT : 0 ≤ T) (c : ℝ)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (trajectory : ∀ n, EDP079GalerkinTrajectory n) (s : ℕ → ℕ)
    (w : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hw : Tendsto (fun n => edp079P3CurvatureLp hL.le family trajectory T (s n))
      atTop (nhds w))
    (hB : ∀ n t, t ∈ Set.Icc 0 T →
      (∫ x in (0 : ℝ)..L, (edp079P3CurvatureField family trajectory n (t, x)) ^ 2) ≤ B) :
    ∃ (q : Lp (edp079H02CurvatureCompletion hL) 2
        (volume.restrict (Set.Icc (0 : ℝ) T))),
      Tendsto (fun n => ∫ t,
        ‖edp079SpectralIndurationTestForce (ε := ε) hL c
            ((edp079SpectralSynthesis hL).symm
              (edp079GalerkinNormalizedPhase hL ε ρ
                (family.finite (s n)).toGalerkinFamily (trajectory (s n)) t)) -
          edp079SpectralIndurationTestForce (ε := ε) hL c
            ((edp079SpectralSynthesis hL).symm
              (WithLp.toLp 2 (q t, (0 : edp079P9SpatialLp L))))‖
          ∂(volume.restrict (Set.Icc (0 : ℝ) T))) atTop (nhds 0) ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
        ∀ᵐ x ∂edp079P4SpaceMeasure L,
          ((q t : edp079H02CurvatureCompletion hL) : edp079P9SpatialLp L) x =
            Real.sqrt ε * w (t, x) := by
  obtain ⟨q, r, _, htime, hphase, hprojection⟩ :=
    edp079_galerkin_curvature_phase_limit_of_P3 hL hε family trajectory s w hw
  let μ := volume.restrict (Set.Icc (0 : ℝ) T)
  let R := Real.sqrt (ε * B)
  let K := 6 * |c| * L * ((Real.sqrt ε)⁻¹) ^ 4 * R ^ 2
  let p : ℕ → ℝ → EDP079ScaledPhysicalPhase hL := fun n =>
    edp079GalerkinNormalizedPhase hL ε ρ
      (family.finite (s n)).toGalerkinFamily (trajectory (s n))
  let F : EDP079ScaledPhysicalPhase hL → SpectralPhaseSpace →L[ℝ] ℝ := fun z =>
    edp079SpectralIndurationTestForce (ε := ε) hL c ((edp079SpectralSynthesis hL).symm z)
  let proj : edp079H02CurvatureCompletion hL → EDP079ScaledPhysicalPhase hL :=
    fun z => WithLp.toLp 2 (z, 0)
  have hB0 : 0 ≤ B :=
    (intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)).trans
      (hB 0 0 ⟨le_rfl, hT⟩)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hpR (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) : ‖(p n t).fst‖ ≤ R := by
    apply (Real.le_sqrt (norm_nonneg _) (mul_nonneg hε hB0)).2
    rw [edp079_galerkin_normalized_curvature_energy hL hε,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le]
    exact mul_le_mul_of_nonneg_left (hB (s n) t ht) hε
  have hqR : ∀ᵐ t ∂μ, ‖q t‖ ≤ R := by
    filter_upwards [hphase, ae_restrict_mem measurableSet_Icc] with t ht htm
    exact le_of_tendsto' ht.norm (fun n => hpR (r n) t htm)
  have hFc : Continuous F :=
    (edp079_spectral_induration_force_locallyLipschitz (ε := ε) hL c).continuous.comp
      (edp079SpectralSynthesis hL).symm.continuous
  have hproj : Continuous proj :=
    (WithLp.prod_continuous_toLp 2 _ _).comp (continuous_id.prodMk continuous_const)
  have hqmeas : AEStronglyMeasurable (fun t => F (proj (q t))) μ :=
    (hFc.comp hproj).comp_aestronglyMeasurable (Lp.memLp q).aestronglyMeasurable
  have hpcont (n : ℕ) : Continuous (p n) :=
    continuous_iff_continuousAt.2 fun t =>
      (edp079_galerkin_normalized_phase_hasDerivAt hL ε ρ _ _ t).continuousAt
  have hbound (n : ℕ) : ∀ᵐ t ∂μ, ‖‖F (p n t) - F (proj (q t))‖‖ ≤ K * (2 * R) := by
    filter_upwards [hqR, ae_restrict_mem measurableSet_Icc] with t hqt ht
    have h := edp079_kelvin_voigt_induration_force_curvature_bound (ε := ε) hL c
      (p n t) (proj (q t)) (hpR n t ht) hqt
    have hd : ‖(p n t).fst - q t‖ ≤ 2 * R := by
      calc
        _ ≤ ‖(p n t).fst‖ + ‖q t‖ := norm_sub_le _ _
        _ ≤ R + R := add_le_add (hpR n t ht) hqt
        _ = 2 * R := by ring
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact h.trans (mul_le_mul_of_nonneg_left hd hK)
  have hpfirst (n : ℕ) : Continuous (fun t => (p n t).fst) :=
    (WithLp.fstL (p := 2) (𝕜 := ℝ)
      (α := edp079H02CurvatureCompletion hL) (β := edp079P9SpatialLp L)).continuous.comp
        (hpcont n)
  let e : ℕ → ℝ → ℝ := fun n t => ‖(p n t).fst - q t‖
  have heLp (n : ℕ) : MemLp (e n) 2 μ := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hpfirst n).continuousOn
    have hp : MemLp (fun t => (p n t).fst) 2 μ :=
      MemLp.of_bound ((hpfirst n).continuousOn.aestronglyMeasurable measurableSet_Icc) C
        ((ae_restrict_mem measurableSet_Icc).mono fun t ht => hC t ht)
    exact (hp.sub (Lp.memLp q)).norm
  have heNorm : Tendsto (fun n => ‖(heLp n).toLp (e n)‖) atTop (nhds 0) := by
    change Tendsto (fun n => ∫ t, (e n t) ^ 2 ∂μ) atTop (nhds 0) at htime
    simp_rw [← edp079_memLp_norm_sq_integral (heLp _)] at htime
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp htime
    simp only [Function.comp_def, Real.sqrt_zero] at h
    simpa only [Real.sqrt_sq (norm_nonneg _)] using h
  have heTend : Tendsto (fun n => (heLp n).toLp (e n)) atTop (nhds 0) :=
    tendsto_iff_norm_sub_tendsto_zero.2 (by simpa only [sub_zero] using heNorm)
  refine ⟨q, ?_, hprojection⟩
  apply tendsto_of_subseq_tendsto
  intro u hu
  obtain ⟨j, _, hj⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (heTend.comp hu)).exists_seq_tendsto_ae
  have heq : ∀ᵐ t ∂μ, ∀ n, ((heLp n).toLp (e n)) t = e n t :=
    ae_all_iff.2 fun n => (heLp n).coeFn_toLp
  have htend : ∀ᵐ t ∂μ, Tendsto (fun n => ‖F (p (u (j n)) t) - F (proj (q t))‖)
      atTop (nhds 0) := by
    filter_upwards [hj, heq, Lp.coeFn_zero ℝ 2 μ, hqR,
      ae_restrict_mem measurableSet_Icc] with t ht he ht0 hqt htm
    have herr : Tendsto (fun n => e (u (j n)) t) atTop (nhds 0) := by
      change ((0 : Lp ℝ 2 μ) : ℝ → ℝ) t = 0 at ht0
      simpa only [Function.comp_def, he, ht0] using ht
    have hbnd (n : ℕ) : ‖F (p (u (j n)) t) - F (proj (q t))‖ ≤ K * e (u (j n)) t :=
      edp079_kelvin_voigt_induration_force_curvature_bound (ε := ε) hL c
        (p (u (j n)) t) (proj (q t)) (hpR (u (j n)) t htm) hqt
    exact squeeze_zero (fun _ => norm_nonneg _) hbnd
      (by simpa only [mul_zero] using herr.const_mul K)
  refine ⟨j, ?_⟩
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (f := fun _ => (0 : ℝ)) (F := fun n t => ‖F (p (u (j n)) t) - F (proj (q t))‖)
    (fun _ => K * (2 * R))
    (fun n => (((hFc.comp (hpcont (u (j n)))).aestronglyMeasurable).sub hqmeas).norm)
    (integrable_const _) (fun n => hbound (u (j n))) htend
  simpa only [integral_zero] using h

/-- P3 supplies the strong-curvature part of the pointwise graph passage.
The weak limits of velocity, phase derivative and source remain explicit. -/
theorem edp079_clamped_galerkin_P3_graph_of_weak_limits
    {L ε ρ T : ℝ} (hL : 0 < L) (hε : 0 < ε) (hρ : 0 < ρ) (ν γ κ c : ℝ)
    (a : ∀ n, EDP079GalerkinTrajectory n) (s : ℕ → ℕ) (hs : StrictMono s)
    (Vprime : ℝ → ℝ) (hVp : Continuous Vprime)
    (hsystem : ∀ n, EDP079GalerkinTrajectorySystem
      (clampedBiharmonicFiniteFamily hL n).toGalerkinFamily (a n) ρ ν γ ε κ c Vprime)
    (w : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hw : Tendsto (fun n => edp079P3CurvatureLp hL.le
      (edp079ConcreteBiharmonicSpectralFamily hL) a T (s n)) atTop (nhds w))
    (f : ℕ → ℝ → edp079P9SpatialLp L)
    (hf : ∀ n t, ∀ᵐ x ∂edp079P4SpaceMeasure L,
      f n t x = (Real.sqrt ρ)⁻¹ *
        (Vprime (edp079GalerkinField (clampedBiharmonicFiniteFamily hL n).toGalerkinFamily
          (a n) t x) - κ * edp079GalerkinFieldX
          (clampedBiharmonicFiniteFamily hL n).toGalerkinFamily (a n) t x)) :
    ∃ (q : Lp (edp079H02CurvatureCompletion hL) 2
        (volume.restrict (Set.Icc (0 : ℝ) T))) (r : ℕ → ℕ),
      StrictMono r ∧
      (∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
        ∀ᵐ x ∂edp079P4SpaceMeasure L,
          ((q t : edp079H02CurvatureCompletion hL) : edp079P9SpatialLp L) x =
            Real.sqrt ε * w (t, x)) ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
        ∀ (v : edp079P9SpatialLp L) (q₀ : EDP079ScaledPhysicalPhase hL)
          (f₀ : edp079P9SpatialLp L),
          (∀ y : edp079P9SpatialLp L, Tendsto (fun n =>
            ⟪(edp079GalerkinNormalizedPhase hL ε ρ
              (clampedBiharmonicFiniteFamily hL (s (r n))).toGalerkinFamily
              (a (s (r n))) t).snd, y⟫_ℝ) atTop (nhds ⟪v, y⟫_ℝ)) →
          (∀ z : edp079H02CurvatureCompletion hL, Tendsto (fun n =>
            ⟪(edp079GalerkinNormalizedPhaseRate hL ε ρ
              (clampedBiharmonicFiniteFamily hL (s (r n))).toGalerkinFamily
              (a (s (r n))) t).fst, z⟫_ℝ) atTop (nhds ⟪q₀.fst, z⟫_ℝ)) →
          (∀ y : edp079P9SpatialLp L, Tendsto (fun n =>
            ⟪(edp079GalerkinNormalizedPhaseRate hL ε ρ
              (clampedBiharmonicFiniteFamily hL (s (r n))).toGalerkinFamily
              (a (s (r n))) t).snd, y⟫_ℝ) atTop (nhds ⟪q₀.snd, y⟫_ℝ)) →
          (∀ y : edp079P9SpatialLp L, Tendsto (fun n =>
            ⟪f (s (r n)) t, y⟫_ℝ) atTop (nhds ⟪f₀, y⟫_ℝ)) →
          (WithLp.toLp 2 (q t, v), q₀) ∈ edp079KelvinVoigtIndurationGraph (ε := ε) hL
            (Real.sqrt ε / Real.sqrt ρ) (ν / ρ) (γ / ρ) c f₀ := by
  obtain ⟨q, r, hr, _, hphase, hprojection⟩ :=
    edp079_galerkin_curvature_phase_limit_of_P3 hL hε.le
      (edp079ConcreteBiharmonicSpectralFamily hL) a s w hw
  refine ⟨q, r, hr, hprojection, ?_⟩
  filter_upwards [hphase] with t ht
  intro v q₀ f₀ hvel hfst hsnd hsource
  apply edp079_clamped_galerkin_limit_mem_kelvin_graph hL hε hρ ν γ κ c a
    (s ∘ r) (hs.comp hr) Vprime hVp t hsystem (fun n => f (s (r n)) t)
    (fun n => hf (s (r n)) t) (WithLp.toLp 2 (q t, v)) q₀ f₀
  · exact ht
  · exact hvel
  · exact hfst
  · exact hsnd
  · exact hsource

/-- P2 bounds and P3 convergence control the intrinsic dual force of the
actual finite phases. Only the continuous limiting phase and its curvature
projection remain assumed. -/
theorem edp079_galerkin_force_integral_tendsto_of_P3
    {L ε ρ B T : ℝ} (hL : 0 < L) (hε : 0 ≤ ε) (c : ℝ) (hT : 0 ≤ T)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (trajectory : ∀ n, EDP079GalerkinTrajectory n) (s : ℕ → ℕ)
    (w : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hw : Tendsto (fun n => edp079P3CurvatureLp hL.le family trajectory T (s n))
      atTop (nhds w))
    (hB : ∀ n t, t ∈ Set.Icc 0 T →
      (∫ x in (0 : ℝ)..L, (edp079P3CurvatureField family trajectory n (t, x)) ^ 2) ≤ B)
    (q : ℝ → EDP079ScaledPhysicalPhase hL) (hq : Continuous q)
    (hqR : ∀ t ∈ Set.Icc 0 T, ‖(q t).fst‖ ≤ Real.sqrt (ε * B))
    (hlimit : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      ∀ᵐ x ∂edp079P4SpaceMeasure L,
        ((q t).fst : edp079P9SpatialLp L) x = Real.sqrt ε * w (t, x)) :
    Tendsto (fun n => ∫ t in (0 : ℝ)..T,
      ‖edp079SpectralIndurationTestForce (ε := ε) hL c
          ((edp079SpectralSynthesis hL).symm
            (edp079GalerkinNormalizedPhase hL ε ρ
              (family.finite (s n)).toGalerkinFamily (trajectory (s n)) t)) -
        edp079SpectralIndurationTestForce (ε := ε) hL c
          ((edp079SpectralSynthesis hL).symm (q t))‖) atTop (nhds 0) := by
  have hB0 : 0 ≤ B :=
    (intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)).trans
      (hB 0 0 ⟨le_rfl, hT⟩)
  let p : ℕ → ℝ → EDP079ScaledPhysicalPhase hL := fun n =>
    edp079GalerkinNormalizedPhase hL ε ρ
      (family.finite (s n)).toGalerkinFamily (trajectory (s n))
  apply edp079_kelvin_voigt_induration_force_integral_tendsto_of_P3
    (R := Real.sqrt (ε * B)) hL hε c hT family trajectory s w hw p q
  · intro n
    exact continuous_iff_continuousAt.2 fun t =>
      (edp079_galerkin_normalized_phase_hasDerivAt hL ε ρ _ _ t).continuousAt
  · exact hq
  · intro n t ht
    apply (Real.le_sqrt (norm_nonneg _) (mul_nonneg hε hB0)).2
    rw [edp079_galerkin_normalized_curvature_energy hL hε,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le]
    exact mul_le_mul_of_nonneg_left (hB (s n) t ht) hε
  · exact hqR
  · intro n
    exact Filter.Eventually.of_forall fun t =>
      edp079_galerkin_normalized_phase_curvature_ae hL ε ρ
        (family.finite (s n)).toGalerkinFamily (trajectory (s n)) t
  · exact hlimit

#print axioms edp079_galerkin_phase_curvature_ae
#print axioms edp079_galerkin_phase_value_ae
#print axioms edp079_galerkin_phase_slope_ae
#print axioms edp079_galerkin_phase_curvature_continuous
#print axioms edp079_galerkin_phase_curvature_hasDerivAt
#print axioms edp079_galerkin_normalized_phase_hasDerivAt
#print axioms edp079_galerkin_normalized_phase_kinematic
#print axioms edp079_galerkin_normalized_phase_residual_kinematic
#print axioms edp079_galerkin_normalized_phase_curvature_ae
#print axioms edp079_galerkin_normalized_phase_velocity_ae
#print axioms edp079_galerkin_normalized_rate_acceleration_ae
#print axioms edp079_galerkin_normalized_source_exists
#print axioms edp079_galerkin_normalized_source_continuous
#print axioms edp079_galerkin_spectral_curvature
#print axioms edp079_galerkin_kelvin_test_eq_regular
#print axioms edp079_galerkin_induration_pairing
#print axioms edp079_galerkin_kelvin_induration_pairing
#print axioms edp079_galerkin_acceleration_pairing
#print axioms edp079_galerkin_bending_pairing
#print axioms edp079_galerkin_recovered_velocity_curvature
#print axioms edp079_galerkin_velocity_pairings
#print axioms edp079_galerkin_source_pairing
#print axioms edp079_galerkin_kelvin_residual_eq_weak_pairings
#print axioms edp079_galerkin_weak_pairings_eq_residual
#print axioms edp079_galerkin_kelvin_residual_eq_mode_residual
#print axioms edp079_galerkin_kelvin_residual_mode_zero
#print axioms edp079_clamped_galerkin_kelvin_spectral_mode_zero
#print axioms edp079_clamped_galerkin_limit_mem_kelvin_graph
#print axioms edp079_galerkin_normalized_curvature_energy
#print axioms edp079_galerkin_curvature_phase_limit_of_P3
#print axioms edp079_galerkin_force_ae_tendsto_of_P3
#print axioms edp079_galerkin_curvature_force_subsequence_of_P2
#print axioms edp079_galerkin_force_integral_of_P3
#print axioms edp079_clamped_galerkin_P3_graph_of_weak_limits
#print axioms edp079_galerkin_force_integral_tendsto_of_P3

end EDP079

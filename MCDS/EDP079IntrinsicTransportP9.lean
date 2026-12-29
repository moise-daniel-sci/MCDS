module

public import MCDS.EDP079IntrinsicIndurationP9
public import MCDS.EDP079IntrinsicIndurationRegularityP9
public import Mathlib.Analysis.ODE.Gronwall

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace lp

namespace EDP079

/-- Bounded reconstruction of the displacement slope from the
energy-normalized spectral phase. -/
noncomputable def edp079SpectralSlopeOperator {L ε : ℝ} (hL : 0 < L) :
    SpectralPhaseSpace →L[ℝ] edp079P9SpatialLp L :=
  (edp079H02CurvatureCompletionToSlopeLp hL).comp
    ((Real.sqrt ε)⁻¹ •
      ((WithLp.fstL (p := 2) (𝕜 := ℝ)
          (α := edp079H02CurvatureCompletion hL) (β := edp079P9SpatialLp L)).comp
        (edp079SpectralSynthesis hL).toLinearIsometry.toContinuousLinearMap))

theorem edp079_spectral_slope_operator_apply {L ε : ℝ} (hL : 0 < L)
    (X : SpectralPhaseSpace) :
    edp079SpectralSlopeOperator (ε := ε) hL X =
      edp079H02CurvatureCompletionToSlopeLp hL
        (edp079SpectralCurvature (ε := ε) hL X) := by
  simp [edp079SpectralSlopeOperator, edp079SpectralCurvature]

/-- Energy-normalized velocity-coordinate contribution of the first-order
transport `κ u_x`. It is a bounded operator on the entire phase. -/
noncomputable def edp079SpectralTransportOperator {L ε ρ : ℝ} (hL : 0 < L)
    (κ : ℝ) : SpectralPhaseSpace →L[ℝ] ℓ²(ℕ, ℝ) :=
  (-κ * (Real.sqrt ρ)⁻¹) •
    ((edp079SpectralValueBasis hL).repr.toLinearIsometry.toContinuousLinearMap.comp
      (edp079SpectralSlopeOperator (ε := ε) hL))

/-- Every transport coordinate is exactly the projected `κ u_x` term.
The coefficient is the normalized acceleration, not the physical
acceleration itself. -/
theorem edp079_spectral_transport_operator_coordinate
    {L ε ρ : ℝ} (hL : 0 < L) (κ : ℝ) (X : SpectralPhaseSpace) (k : ℕ) :
    edp079SpectralTransportOperator (ε := ε) (ρ := ρ) hL κ X k =
      (-κ * (Real.sqrt ρ)⁻¹) *
        (∫ x, edp079SpectralSlopeBounded (ε := ε) hL X x *
          (clampedTestMode hL k).phi x ∂edp079P4SpaceMeasure L) := by
  have hinner :
      ⟪edp079SpectralValueBasis hL k,
          edp079SpectralSlopeOperator (ε := ε) hL X⟫_ℝ =
        ∫ x, edp079SpectralSlopeBounded (ε := ε) hL X x *
          (clampedTestMode hL k).phi x ∂edp079P4SpaceMeasure L := by
    rw [edp079_spectralValueBasis_apply, edp079_spectral_slope_operator_apply, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [edp079_spectral_slope_bounded_ae (ε := ε) hL X,
      (edp079H02ValueMemLp hL (clampedTestMode hL k)).coeFn_toLp] with x hs hm
    change (edp079H02ValueLp hL (clampedTestMode hL k)) x =
      (clampedTestMode hL k).phi x at hm
    rw [Real.inner_apply, hm, hs]
    ring
  change ((-κ * (Real.sqrt ρ)⁻¹) •
    (edp079SpectralValueBasis hL).repr
      (edp079SpectralSlopeOperator (ε := ε) hL X)) k = _
  rw [lp.coeFn_smul]
  simp only [Pi.smul_apply, smul_eq_mul, HilbertBasis.repr_apply_apply, hinner]

/-- Uniform bound for the complete, coupled transport contribution. -/
theorem edp079_spectral_transport_operator_norm_le
    {L ε ρ : ℝ} (hL : 0 < L) (κ : ℝ) (X : SpectralPhaseSpace) :
    ‖edp079SpectralTransportOperator (ε := ε) (ρ := ρ) hL κ X‖ ≤
      |κ| * (Real.sqrt ρ)⁻¹ * L * (Real.sqrt ε)⁻¹ * ‖X‖ := by
  have hs := edp079H02_curvatureCompletionToSlopeLp_norm_bound hL
    (edp079SpectralCurvature (ε := ε) hL X)
  have hc := edp079_spectral_curvature_norm_le_phase (ε := ε) hL X
  have hr : 0 ≤ (Real.sqrt ρ)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hL0 : 0 ≤ L := hL.le
  calc
    _ = |κ| * (Real.sqrt ρ)⁻¹ *
        ‖edp079SpectralSlopeOperator (ε := ε) hL X‖ := by
      simp [edp079SpectralTransportOperator, norm_smul]
    _ ≤ |κ| * (Real.sqrt ρ)⁻¹ *
        (L * ‖edp079SpectralCurvature (ε := ε) hL X‖) := by
      rw [edp079_spectral_slope_operator_apply]
      gcongr
    _ ≤ |κ| * (Real.sqrt ρ)⁻¹ *
        (L * ((Real.sqrt ε)⁻¹ * ‖X‖)) := by gcongr
    _ = _ := by ring

/-- The first-order transport contribution embedded in the autonomous
phase vector field: it changes velocity coordinates only. -/
noncomputable def edp079SpectralTransportPhaseOperator {L ε ρ : ℝ} (hL : 0 < L)
    (κ : ℝ) : SpectralPhaseSpace →L[ℝ] SpectralPhaseSpace :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (ℓ²(ℕ, ℝ)) (ℓ²(ℕ, ℝ))).symm.toContinuousLinearMap.comp
    ((0 : SpectralPhaseSpace →L[ℝ] ℓ²(ℕ, ℝ)).prod
      (edp079SpectralTransportOperator (ε := ε) (ρ := ρ) hL κ))

theorem edp079_spectral_transport_phase_components
    {L ε ρ : ℝ} (hL : 0 < L) (κ : ℝ) (X : SpectralPhaseSpace) :
    (edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ X).fst = 0 ∧
      (edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ X).snd =
        edp079SpectralTransportOperator (ε := ε) (ρ := ρ) hL κ X := by
  simp [edp079SpectralTransportPhaseOperator]

/-- The phase embedding preserves the norm of the transport contribution,
so the bound is independent of any modal cutoff. -/
theorem edp079_spectral_transport_phase_norm_le
    {L ε ρ : ℝ} (hL : 0 < L) (κ : ℝ) (X : SpectralPhaseSpace) :
    ‖edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ X‖ ≤
      |κ| * (Real.sqrt ρ)⁻¹ * L * (Real.sqrt ε)⁻¹ * ‖X‖ := by
  change ‖WithLp.toLp 2
    ((0 : ℓ²(ℕ, ℝ)), edp079SpectralTransportOperator (ε := ε) (ρ := ρ) hL κ X)‖ ≤ _
  rw [WithLp.norm_toLp_snd]
  exact edp079_spectral_transport_operator_norm_le hL κ X

/-- The normalized modal transport terms are square-summable, with their
sum equal to the exact squared operator norm at the state. -/
theorem edp079_spectral_transport_modal_hasSum
    {L ε ρ : ℝ} (hL : 0 < L) (κ : ℝ) (X : SpectralPhaseSpace) :
    HasSum (fun k : ℕ =>
      ((-κ * (Real.sqrt ρ)⁻¹) *
        (∫ x, edp079SpectralSlopeBounded (ε := ε) hL X x *
          (clampedTestMode hL k).phi x ∂edp079P4SpaceMeasure L)) ^ 2)
      (‖edp079SpectralTransportOperator (ε := ε) (ρ := ρ) hL κ X‖ ^ 2) := by
  let Z := edp079SpectralTransportOperator (ε := ε) (ρ := ρ) hL κ X
  have h := lp.hasSum_inner (𝕜 := ℝ) Z Z
  convert h using 1
  · funext k
    rw [edp079_spectral_transport_operator_coordinate]
    simp only [Real.inner_apply, sq]
  · exact (real_inner_self_eq_norm_sq Z).symm

/-- The phase-space transport power is exactly the spatial work
`-κ ∫ u_x u_t`; it is not generally zero. -/
theorem edp079_spectral_transport_phase_power
    {L ε ρ : ℝ} (hL : 0 < L) (κ : ℝ) (X : SpectralPhaseSpace) :
    ⟪X, edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ X⟫_ℝ =
      -κ * ∫ x, edp079SpectralSlopeBounded (ε := ε) hL X x *
        edp079SpectralVelocity (ρ := ρ) hL X x ∂edp079P4SpaceMeasure L := by
  let B := edp079SpectralValueBasis hL
  let S := edp079SpectralSlopeOperator (ε := ε) hL X
  let V := edp079SpectralVelocity (ρ := ρ) hL X
  have hv : B.repr V = (Real.sqrt ρ)⁻¹ • X.snd := by
    simp [B, V, edp079SpectralVelocity, edp079SpectralSynthesis,
      LinearIsometryEquiv.withLpProdCongr]
  have hi : (Real.sqrt ρ)⁻¹ * ⟪X.snd, B.repr S⟫_ℝ = ⟪V, S⟫_ℝ := by
    rw [← real_inner_smul_left, ← hv, B.repr.inner_map_map]
  have hspatial : ⟪V, S⟫_ℝ =
      ∫ x, edp079SpectralSlopeBounded (ε := ε) hL X x * V x
        ∂edp079P4SpaceMeasure L := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [edp079_spectral_slope_bounded_ae (ε := ε) hL X] with x hs
    change (edp079H02CurvatureCompletionToSlopeLp hL
      (edp079SpectralCurvature (ε := ε) hL X)) x =
      edp079SpectralSlopeBounded (ε := ε) hL X x at hs
    change (edp079SpectralSlopeOperator (ε := ε) hL X) x =
      edp079SpectralSlopeBounded (ε := ε) hL X x at hs
    rw [Real.inner_apply, hs]
    ring
  rw [WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd,
    (edp079_spectral_transport_phase_components (ε := ε) (ρ := ρ) hL κ X).1,
    (edp079_spectral_transport_phase_components (ε := ε) (ρ := ρ) hL κ X).2,
    inner_zero_right, zero_add]
  change ⟪X.snd, (-κ * (Real.sqrt ρ)⁻¹) • B.repr S⟫_ℝ = _
  rw [real_inner_smul_right, ← hspatial, ← hi]
  ring

/-- Transport work is controlled by the phase energy, independently
of any modal truncation. No sign is asserted for the work. -/
theorem edp079_spectral_transport_power_abs_le
    {L ε ρ : ℝ} (hL : 0 < L) (κ : ℝ) (X : SpectralPhaseSpace) :
    |⟪X, edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ X⟫_ℝ| ≤
      (|κ| * (Real.sqrt ρ)⁻¹ * L * (Real.sqrt ε)⁻¹) * ‖X‖ ^ 2 := by
  have h := edp079_spectral_transport_phase_norm_le (ε := ε) (ρ := ρ) hL κ X
  calc
    _ ≤ ‖X‖ * ‖edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ X‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ ‖X‖ * (|κ| * (Real.sqrt ρ)⁻¹ * L * (Real.sqrt ε)⁻¹ * ‖X‖) :=
      mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = _ := by ring

/-- Conditional stability of a strongly differentiable phase trajectory:
if the residual has nonpositive quadratic-energy work, transport alone
can amplify the squared phase norm at most exponentially. This theorem
does not identify the residual with the EDP or establish existence. -/
theorem edp079_spectral_transport_dissipative_residual_bound
    {L ε ρ : ℝ} (hL : 0 < L) (κ : ℝ)
    (X R : ℝ → SpectralPhaseSpace) (a b t : ℝ)
    (hX : ∀ s ∈ Set.Icc a b, HasDerivAt X
      (edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ (X s) + R s) s)
    (hR : ∀ s ∈ Set.Ico a b, ⟪X s, R s⟫_ℝ ≤ 0)
    (ht : t ∈ Set.Icc a b) :
    ‖X t‖ ^ 2 ≤ ‖X a‖ ^ 2 *
      Real.exp (2 * (|κ| * (Real.sqrt ρ)⁻¹ * L * (Real.sqrt ε)⁻¹) * (t - a)) := by
  let K := |κ| * (Real.sqrt ρ)⁻¹ * L * (Real.sqrt ε)⁻¹
  let E : ℝ → ℝ := fun s => ‖X s‖ ^ 2
  let E' : ℝ → ℝ := fun s =>
    2 * ⟪X s, edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ (X s) + R s⟫_ℝ
  have hd (s : ℝ) (hs : s ∈ Set.Icc a b) : HasDerivAt E (E' s) s := by
    simpa [E, E'] using (hX s hs).norm_sq
  have hb : ∀ s ∈ Set.Ico a b, E' s ≤ 2 * K * E s + 0 := by
    intro s hs
    have hp := edp079_spectral_transport_power_abs_le (ε := ε) (ρ := ρ) hL κ (X s)
    have hr := hR s hs
    have ha := le_abs_self
      ⟪X s, edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ (X s)⟫_ℝ
    change 2 * ⟪X s,
      edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ (X s) + R s⟫_ℝ ≤
      2 * K * ‖X s‖ ^ 2 + 0
    change |⟪X s, edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ (X s)⟫_ℝ| ≤
      K * ‖X s‖ ^ 2 at hp
    rw [inner_add_right]
    linarith
  have hg := le_gronwallBound_of_liminf_deriv_right_le
    (f := E) (f' := E') (δ := E a) (K := 2 * K) (ε := 0) (a := a) (b := b)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs r hr => (hd s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt.liminf_right_slope_le hr)
    (le_refl _) hb t ht
  simpa [E, K, gronwallBound_ε0] using hg

/-- Two strong trajectories remain continuously dependent on their
initial data when the difference of the residuals is dissipative.
The hypothesis must be proved separately for any concrete EDP terms. -/
theorem edp079_spectral_transport_trajectory_distance_bound
    {L ε ρ : ℝ} (hL : 0 < L) (κ : ℝ)
    (X Y R S : ℝ → SpectralPhaseSpace) (a b t : ℝ)
    (hX : ∀ s ∈ Set.Icc a b, HasDerivAt X
      (edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ (X s) + R s) s)
    (hY : ∀ s ∈ Set.Icc a b, HasDerivAt Y
      (edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ (Y s) + S s) s)
    (hR : ∀ s ∈ Set.Ico a b, ⟪X s - Y s, R s - S s⟫_ℝ ≤ 0)
    (ht : t ∈ Set.Icc a b) :
    ‖X t - Y t‖ ^ 2 ≤ ‖X a - Y a‖ ^ 2 *
      Real.exp (2 * (|κ| * (Real.sqrt ρ)⁻¹ * L * (Real.sqrt ε)⁻¹) * (t - a)) := by
  have hd : ∀ s ∈ Set.Icc a b, HasDerivAt (fun r => X r - Y r)
      (edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ (X s - Y s) +
        (R s - S s)) s := by
    intro s hs
    convert (hX s hs).sub (hY s hs) using 1
    simp only [map_sub]
    abel
  exact edp079_spectral_transport_dissipative_residual_bound hL κ
    (fun s => X s - Y s) (fun s => R s - S s) a b t hd hR ht

/-- In the same dissipative class, equal initial states give equal
strong trajectories on the interval. -/
theorem edp079_spectral_transport_trajectory_unique
    {L ε ρ : ℝ} (hL : 0 < L) (κ : ℝ)
    (X Y R S : ℝ → SpectralPhaseSpace) (a b t : ℝ)
    (hX : ∀ s ∈ Set.Icc a b, HasDerivAt X
      (edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ (X s) + R s) s)
    (hY : ∀ s ∈ Set.Icc a b, HasDerivAt Y
      (edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ (Y s) + S s) s)
    (hR : ∀ s ∈ Set.Ico a b, ⟪X s - Y s, R s - S s⟫_ℝ ≤ 0)
    (hinit : X a = Y a) (ht : t ∈ Set.Icc a b) :
    X t = Y t := by
  have h := edp079_spectral_transport_trajectory_distance_bound hL κ X Y R S a b t
    hX hY hR ht
  rw [hinit, sub_self, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul] at h
  have hz : ‖X t - Y t‖ = 0 := by nlinarith [norm_nonneg (X t - Y t)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

/-- Stability for the free generator perturbed by bounded transport,
with a common external forcing. This applies only to strong trajectories
already known to take values in the generator domain. -/
theorem edp079_free_transport_strong_distance_bound
    {L ε ρ : ℝ} (hL : 0 < L) (κ : ℝ) (freq : ℕ → ℝ)
    (X Y : ℝ → edp079FreeSpectralGeneratorDomain freq)
    (F : ℝ → SpectralPhaseSpace) (a b t : ℝ)
    (hX : ∀ s ∈ Set.Icc a b, HasDerivAt (fun r => (X r).val)
      (edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ (X s).val +
        (edp079FreeSpectralGenerator freq (X s) + F s)) s)
    (hY : ∀ s ∈ Set.Icc a b, HasDerivAt (fun r => (Y r).val)
      (edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ (Y s).val +
        (edp079FreeSpectralGenerator freq (Y s) + F s)) s)
    (ht : t ∈ Set.Icc a b) :
    ‖(X t).val - (Y t).val‖ ^ 2 ≤ ‖(X a).val - (Y a).val‖ ^ 2 *
      Real.exp (2 * (|κ| * (Real.sqrt ρ)⁻¹ * L * (Real.sqrt ε)⁻¹) * (t - a)) := by
  have hr (s : ℝ) (_hs : s ∈ Set.Ico a b) :
      ⟪(X s).val - (Y s).val,
        (edp079FreeSpectralGenerator freq (X s) + F s) -
          (edp079FreeSpectralGenerator freq (Y s) + F s)⟫_ℝ ≤ 0 := by
    have hsub :
        (edp079FreeSpectralGenerator freq (X s) + F s) -
          (edp079FreeSpectralGenerator freq (Y s) + F s) =
        edp079FreeSpectralGenerator freq (X s - Y s) := by
      rw [add_sub_add_right_eq_sub, edp079_free_spectral_generator_sub]
    rw [hsub]
    exact le_of_eq (edp079_free_spectral_generator_energy_zero freq (X s - Y s))
  exact edp079_spectral_transport_trajectory_distance_bound hL κ
    (fun s => (X s).val) (fun s => (Y s).val)
    (fun s => edp079FreeSpectralGenerator freq (X s) + F s)
    (fun s => edp079FreeSpectralGenerator freq (Y s) + F s) a b t hX hY hr ht

/-- Uniqueness for the strongly differentiable free-plus-transport
equation with identical forcing and initial phase. -/
theorem edp079_free_transport_strong_unique
    {L ε ρ : ℝ} (hL : 0 < L) (κ : ℝ) (freq : ℕ → ℝ)
    (X Y : ℝ → edp079FreeSpectralGeneratorDomain freq)
    (F : ℝ → SpectralPhaseSpace) (a b t : ℝ)
    (hX : ∀ s ∈ Set.Icc a b, HasDerivAt (fun r => (X r).val)
      (edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ (X s).val +
        (edp079FreeSpectralGenerator freq (X s) + F s)) s)
    (hY : ∀ s ∈ Set.Icc a b, HasDerivAt (fun r => (Y r).val)
      (edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ (Y s).val +
        (edp079FreeSpectralGenerator freq (Y s) + F s)) s)
    (hinit : (X a).val = (Y a).val) (ht : t ∈ Set.Icc a b) :
    (X t).val = (Y t).val := by
  have h := edp079_free_transport_strong_distance_bound hL κ freq X Y F a b t hX hY ht
  rw [hinit, sub_self, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul] at h
  have hz : ‖(X t).val - (Y t).val‖ = 0 := by nlinarith [norm_nonneg ((X t).val - (Y t).val)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

/-- Transport has no displacement-curvature component. -/
theorem edp079_spectral_transport_curvature_zero
    {L ε ρ : ℝ} (hL : 0 < L) (κ : ℝ) (X : SpectralPhaseSpace) :
    edp079SpectralCurvature (ε := ε) hL
      (edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ X) = 0 := by
  simp [edp079SpectralCurvature, edp079SpectralSynthesis,
    LinearIsometryEquiv.withLpProdCongr,
    (edp079_spectral_transport_phase_components (ε := ε) (ρ := ρ) hL κ X).1]

/-- Transport changes only velocity, so the displacement-dependent
induration energy has zero differential in that direction. -/
theorem edp079_spectral_induration_force_transport_zero
    {L ε ρ : ℝ} (hL : 0 < L) (κ c : ℝ) (X : SpectralPhaseSpace) :
    edp079SpectralIndurationTestForce (ε := ε) hL c X
      (edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ X) = 0 := by
  rw [edp079_spectral_induration_test_force_apply]
  exact edp079_spectral_induration_pairing_eq_zero_of_curvature_zero hL c X _
    (edp079_spectral_transport_curvature_zero hL κ X)

/-- The isolated transport phase operator is nilpotent: its output has
zero displacement, so applying transport twice vanishes. This is not a
statement about the full coupled EDP generator. -/
theorem edp079_spectral_transport_phase_square_zero
    {L ε ρ : ℝ} (hL : 0 < L) (κ : ℝ) (X : SpectralPhaseSpace) :
    edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ
      (edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ X) = 0 := by
  have hs : edp079SpectralSlopeOperator (ε := ε) hL
      (edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ X) = 0 := by
    rw [edp079_spectral_slope_operator_apply, edp079_spectral_transport_curvature_zero]
    exact map_zero _
  have hz : edp079SpectralTransportOperator (ε := ε) (ρ := ρ) hL κ
      (edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ X) = 0 := by
    simp [edp079SpectralTransportOperator, hs]
  change WithLp.toLp 2
    ((0 : ℓ²(ℕ, ℝ)), edp079SpectralTransportOperator (ε := ε) (ρ := ρ) hL κ
      (edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ X)) = 0
  rw [hz]
  rfl

/-- Explicit flow of the isolated transport contribution. It does not
include the kinematic, bending, damping or nonlinear EDP terms. -/
noncomputable def edp079SpectralTransportFlow {L ε ρ : ℝ} (hL : 0 < L)
    (κ t : ℝ) : SpectralPhaseSpace →L[ℝ] SpectralPhaseSpace :=
  ContinuousLinearMap.id ℝ SpectralPhaseSpace +
    t • edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ

theorem edp079_spectral_transport_flow_apply
    {L ε ρ : ℝ} (hL : 0 < L) (κ t : ℝ) (X : SpectralPhaseSpace) :
    edp079SpectralTransportFlow (ε := ε) (ρ := ρ) hL κ t X =
      X + t • edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ X := by
  simp [edp079SpectralTransportFlow]

/-- Nilpotence makes the isolated transport flow an exact one-parameter
group, including negative times. -/
theorem edp079_spectral_transport_flow_add
    {L ε ρ : ℝ} (hL : 0 < L) (κ s t : ℝ) (X : SpectralPhaseSpace) :
    edp079SpectralTransportFlow (ε := ε) (ρ := ρ) hL κ t
        (edp079SpectralTransportFlow (ε := ε) (ρ := ρ) hL κ s X) =
      edp079SpectralTransportFlow (ε := ε) (ρ := ρ) hL κ (s + t) X := by
  simp only [edp079_spectral_transport_flow_apply, map_add, map_smul,
    edp079_spectral_transport_phase_square_zero, smul_zero, add_zero, add_smul]
  abel

/-- The explicit transport flow satisfies its autonomous phase equation
for every finite-energy initial state. -/
theorem edp079_spectral_transport_flow_hasDerivAt
    {L ε ρ : ℝ} (hL : 0 < L) (κ t : ℝ) (X : SpectralPhaseSpace) :
    HasDerivAt (fun s =>
      edp079SpectralTransportFlow (ε := ε) (ρ := ρ) hL κ s X)
      (edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ
        (edp079SpectralTransportFlow (ε := ε) (ρ := ρ) hL κ t X)) t := by
  have hd := (hasDerivAt_const t X).add ((hasDerivAt_id t).smul_const
    (edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ X))
  convert hd using 1
  · ext s
    simp [edp079_spectral_transport_flow_apply]
  · simp [edp079_spectral_transport_flow_apply, edp079_spectral_transport_phase_square_zero]

/-- The isolated transport equation has no other differentiable phase
trajectory with the same initial value. -/
theorem edp079_spectral_transport_flow_unique
    {L ε ρ : ℝ} (hL : 0 < L) (κ : ℝ) (Z : ℝ → SpectralPhaseSpace)
    (hZ : ∀ t, HasDerivAt Z
      (edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ (Z t)) t)
    (t : ℝ) :
    Z t = edp079SpectralTransportFlow (ε := ε) (ρ := ρ) hL κ t (Z 0) := by
  let B := edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ
  have hb (s : ℝ) : HasDerivAt (fun r => B (Z r)) 0 s := by
    have hd := B.hasFDerivAt.comp_hasDerivAt s (hZ s)
    convert hd using 1
    · rfl
    · simp [B, edp079_spectral_transport_phase_square_zero]
  have hbconst (s : ℝ) : B (Z s) = B (Z 0) :=
    is_const_of_deriv_eq_zero
      (fun r => (hb r).differentiableAt) (fun r => (hb r).deriv) s 0
  let W : ℝ → SpectralPhaseSpace := fun s => Z s - s • B (Z 0)
  have hw (s : ℝ) : HasDerivAt W 0 s := by
    have hd := (hZ s).sub ((hasDerivAt_id s).smul_const (B (Z 0)))
    convert hd using 1
    · ext r
      rfl
    · simp [← hbconst s, B]
  have hconst := is_const_of_deriv_eq_zero
    (fun s => (hw s).differentiableAt) (fun s => (hw s).deriv) t 0
  change Z t - t • B (Z 0) = Z 0 - (0 : ℝ) • B (Z 0) at hconst
  rw [zero_smul, sub_zero] at hconst
  rw [edp079_spectral_transport_flow_apply]
  exact sub_eq_iff_eq_add.mp hconst

/-- Along the isolated transport flow the induration energy is constant,
and the total quadratic-plus-induration energy is exactly a quadratic
polynomial in time. This does not describe the coupled EDP evolution. -/
theorem edp079_spectral_transport_flow_energy
    {L ε ρ : ℝ} (hL : 0 < L) (κ c t : ℝ) (X : SpectralPhaseSpace) :
    edp079SpectralMechanicalEnergy (ε := ε) hL c
        (edp079SpectralTransportFlow (ε := ε) (ρ := ρ) hL κ t X) =
      edp079SpectralMechanicalEnergy (ε := ε) hL c X +
        t * ⟪X, edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ X⟫_ℝ +
        t ^ 2 / 2 * ‖edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ X‖ ^ 2 := by
  let Y := edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ X
  let E := edp079SpectralIndurationEnergy (ε := ε) hL c
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ => E (X + r • Y)) 0 s := by
    have hf : edp079SpectralIndurationTestForce (ε := ε) hL c (X + s • Y) Y = 0 := by
      rw [edp079_spectral_induration_test_force_apply]
      exact edp079_spectral_induration_pairing_eq_zero_of_curvature_zero hL c _ Y
        (edp079_spectral_transport_curvature_zero hL κ X)
    have h := edp079_spectral_induration_energy_derivative_on_line (ε := ε) hL c X Y s
    rw [hf] at h
    exact h
  have he := is_const_of_deriv_eq_zero
    (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  have he' : E (X + t • Y) = E X := by simpa using he
  rw [edp079_spectral_transport_flow_apply]
  change ‖X + t • Y‖ ^ 2 / 2 + E (X + t • Y) =
    ‖X‖ ^ 2 / 2 + E X + t * ⟪X, Y⟫_ℝ + t ^ 2 / 2 * ‖Y‖ ^ 2
  rw [he', norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Exact decomposition of regular-phase energy power into physical
transport work and the remaining phase-vector contribution. -/
theorem edp079_spectral_energy_transport_power_split
    {L ε ρ : ℝ} (hL : 0 < L) (κ c : ℝ) (X R : SpectralPhaseSpace) :
    ⟪X, edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ X + R⟫_ℝ +
      edp079SpectralIndurationTestForce (ε := ε) hL c X
        (edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ X + R) =
      -κ * (∫ x, edp079SpectralSlopeBounded (ε := ε) hL X x *
        edp079SpectralVelocity (ρ := ρ) hL X x ∂edp079P4SpaceMeasure L) +
        ⟪X, R⟫_ℝ + edp079SpectralIndurationTestForce (ε := ε) hL c X R := by
  rw [inner_add_right, map_add, edp079_spectral_induration_force_transport_zero,
    edp079_spectral_transport_phase_power]
  ring

/-- A strong phase trajectory whose derivative splits into the transport
operator and a residual has this exact mechanical-energy derivative.
The residual is not assumed to be the remaining EDP dynamics. -/
theorem edp079_spectral_energy_transport_hasDerivAt
    {L ε ρ : ℝ} (hL : 0 < L) (κ c : ℝ)
    (X : ℝ → SpectralPhaseSpace) (t : ℝ) (R : SpectralPhaseSpace)
    (hX : HasDerivAt X
      (edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ (X t) + R) t) :
    HasDerivAt (fun s => edp079SpectralMechanicalEnergy (ε := ε) hL c (X s))
      (-κ * (∫ x, edp079SpectralSlopeBounded (ε := ε) hL (X t) x *
        edp079SpectralVelocity (ρ := ρ) hL (X t) x ∂edp079P4SpaceMeasure L) +
        ⟪X t, R⟫_ℝ + edp079SpectralIndurationTestForce (ε := ε) hL c (X t) R) t := by
  have h := edp079_spectral_mechanical_energy_hasDerivAt (ε := ε) hL c X t _ hX
  rw [edp079_spectral_energy_transport_power_split] at h
  exact h

/-- Integrated regular-phase balance with transport retained explicitly.
The continuous residual may contain forcing, dissipation and other
terms, but their identification with the EDP is a separate hypothesis. -/
theorem edp079_spectral_energy_transport_integrated
    {L ε ρ : ℝ} (hL : 0 < L) (κ c : ℝ)
    (X R : ℝ → SpectralPhaseSpace) (a b : ℝ)
    (hX : ∀ t, HasDerivAt X
      (edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ (X t) + R t) t)
    (hR : Continuous R) :
    edp079SpectralMechanicalEnergy (ε := ε) hL c (X b) -
        edp079SpectralMechanicalEnergy (ε := ε) hL c (X a) =
      ∫ t in a..b,
        -κ * (∫ x, edp079SpectralSlopeBounded (ε := ε) hL (X t) x *
          edp079SpectralVelocity (ρ := ρ) hL (X t) x ∂edp079P4SpaceMeasure L) +
        ⟪X t, R t⟫_ℝ + edp079SpectralIndurationTestForce (ε := ε) hL c (X t) (R t) := by
  have hXc : Continuous X := continuous_iff_continuousAt.2 fun t => (hX t).continuousAt
  have hVc : Continuous (fun t =>
      edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ (X t) + R t) :=
    ((edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ).continuous.comp hXc).add hR
  have h := edp079_spectral_mechanical_energy_C1_balance (ε := ε) hL c X
    (fun t => edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ (X t) + R t)
    a b hX hVc
  simp_rw [edp079_spectral_energy_transport_power_split] at h
  exact h

/-- In the physical modal acceleration law, multiplication by `sqrt ρ`
gives precisely the normalized transport component above. -/
theorem edp079_spectral_transport_operator_physical_coordinate
    {L ε ρ : ℝ} (hL : 0 < L) (hρ : 0 < ρ)
    (κ : ℝ) (X : SpectralPhaseSpace) (k : ℕ) :
    edp079SpectralTransportOperator (ε := ε) (ρ := ρ) hL κ X k =
      Real.sqrt ρ *
        (-(ρ⁻¹ * (κ *
          (∫ x, edp079SpectralSlopeBounded (ε := ε) hL X x *
            (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k).phi x
              ∂edp079P4SpaceMeasure L)))) := by
  have hs : Real.sqrt ρ ≠ 0 := (Real.sqrt_pos.2 hρ).ne'
  have hsq : (Real.sqrt ρ) ^ 2 = ρ := Real.sq_sqrt hρ.le
  rw [edp079_spectral_transport_operator_coordinate]
  have hmode : (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k).phi =
      (clampedTestMode hL k).phi := by
    rfl
  have hfactor : -κ * (Real.sqrt ρ)⁻¹ = Real.sqrt ρ * (-(ρ⁻¹ * κ)) := by
    field_simp [hs, hρ.ne']
    rw [hsq]
  rw [hmode]
  rw [hfactor]
  ring

#print axioms edp079_spectral_slope_operator_apply
#print axioms edp079_spectral_transport_operator_coordinate
#print axioms edp079_spectral_transport_operator_norm_le
#print axioms edp079_spectral_transport_phase_components
#print axioms edp079_spectral_transport_phase_norm_le
#print axioms edp079_spectral_transport_modal_hasSum
#print axioms edp079_spectral_transport_phase_power
#print axioms edp079_spectral_transport_power_abs_le
#print axioms edp079_spectral_transport_dissipative_residual_bound
#print axioms edp079_spectral_transport_trajectory_distance_bound
#print axioms edp079_spectral_transport_trajectory_unique
#print axioms edp079_free_transport_strong_distance_bound
#print axioms edp079_free_transport_strong_unique
#print axioms edp079_spectral_transport_curvature_zero
#print axioms edp079_spectral_induration_force_transport_zero
#print axioms edp079_spectral_transport_phase_square_zero
#print axioms edp079_spectral_transport_flow_apply
#print axioms edp079_spectral_transport_flow_add
#print axioms edp079_spectral_transport_flow_hasDerivAt
#print axioms edp079_spectral_transport_flow_unique
#print axioms edp079_spectral_transport_flow_energy
#print axioms edp079_spectral_energy_transport_power_split
#print axioms edp079_spectral_energy_transport_hasDerivAt
#print axioms edp079_spectral_energy_transport_integrated
#print axioms edp079_spectral_transport_operator_physical_coordinate

end EDP079

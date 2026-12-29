module

public import MCDS.EDP079KelvinVoigtEulerP9
public import MCDS.EDP079KelvinVoigtIndurationP9

@[expose] public section

open Filter InnerProductSpace MeasureTheory Set
open scoped Topology InnerProductSpace

namespace EDP079

local instance {L : ℝ} (hL : 0 < L) :
    CompleteSpace (edp079H02CurvatureCompletion hL) :=
  edp079H02_curvatureCompletion_complete hL

/-- The one-sided generator limit is a right derivative in the usual
`HasDerivWithinAt` sense. -/
theorem edp079_kelvin_voigt_euler_hasDerivWithinAt_right
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    {t : ℝ} (ht : 0 ≤ t) (p : edp079KelvinVoigtDomain hL k d e) :
    HasDerivWithinAt (fun s => edp079KelvinVoigtEulerLimit hL hk hd he s p.val)
      (edp079KelvinVoigtEulerLimit hL hk hd he t
        (edp079KelvinVoigtOperator hL k d e p)) (Ioi t) t := by
  apply (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).2
  have hsub : Tendsto (fun s : ℝ => s - t) (𝓝[Set.Ioi t] t)
      (𝓝[Set.Ioi 0] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hcont : Continuous (fun s : ℝ => s - t) :=
        continuous_id.sub continuous_const
      simpa using (hcont.tendsto t).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_pos.mpr hs
  have h := (edp079_kelvin_voigt_euler_limit_right_derivative hL hk hd he ht p).comp hsub
  convert h using 1
  funext s
  simp only [Function.comp_apply, slope_def_module, add_comm t (s - t), sub_add_cancel]

/-- Generator-domain trajectories satisfy the integral evolution equation on
any forward interval, including intervals starting at zero. -/
theorem edp079_kelvin_voigt_euler_generator_integral
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (p : edp079KelvinVoigtDomain hL k d e) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ s in a..b, edp079KelvinVoigtEulerLimit hL hk hd he s
        (edp079KelvinVoigtOperator hL k d e p) =
      edp079KelvinVoigtEulerLimit hL hk hd he b p.val -
        edp079KelvinVoigtEulerLimit hL hk hd he a p.val := by
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (edp079_kelvin_voigt_euler_limit_continuous hL hk hd he p.val).continuousOn
  · intro s hs
    apply edp079_kelvin_voigt_euler_hasDerivWithinAt_right hL hk hd he
    exact le_trans (le_min ha hb) hs.1.le
  · exact (edp079_kelvin_voigt_euler_limit_continuous hL hk hd he
      (edp079KelvinVoigtOperator hL k d e p)).intervalIntegrable _ _

/-- At strictly positive times, domain trajectories are strongly
differentiable on both sides; the identity extension to negative time
does not in general have a two-sided derivative at zero. -/
theorem edp079_kelvin_voigt_euler_hasDerivAt
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    {t : ℝ} (ht : 0 < t) (p : edp079KelvinVoigtDomain hL k d e) :
    HasDerivAt (fun s => edp079KelvinVoigtEulerLimit hL hk hd he s p.val)
      (edp079KelvinVoigtEulerLimit hL hk hd he t
        (edp079KelvinVoigtOperator hL k d e p)) t := by
  let V := fun s => edp079KelvinVoigtEulerLimit hL hk hd he s
    (edp079KelvinVoigtOperator hL k d e p)
  let X := fun s => edp079KelvinVoigtEulerLimit hL hk hd he s p.val
  have hV : Continuous V := edp079_kelvin_voigt_euler_limit_continuous hL hk hd he _
  let : SecondCountableTopologyEither ℝ (EDP079ScaledPhysicalPhase hL) :=
    secondCountableTopologyEither_of_left ℝ _
  have hderiv : HasDerivAt (fun s => X 0 + ∫ r in (0 : ℝ)..s, V r) (V t) t := by
    exact (intervalIntegral.integral_hasDerivAt_right (hV.intervalIntegrable _ _)
      hV.aestronglyMeasurable.stronglyMeasurableAtFilter hV.continuousAt).const_add (X 0)
  apply hderiv.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  have h := edp079_kelvin_voigt_euler_generator_integral hL hk hd he p
    (show (0 : ℝ) ≤ 0 by rfl) hs.le
  change (∫ r in (0 : ℝ)..s, V r) = X s - X 0 at h
  change X s = X 0 + (∫ r in (0 : ℝ)..s, V r)
  rw [h, add_sub_cancel]

/-- At any nonnegative time, an admissible source equal to an `L²`
representative of the induration force balances that force exactly along
the Kelvin--Voigt semigroup trajectory. The source and representation
are hypotheses, not existence claims. -/
theorem edp079_kelvin_voigt_euler_induration_balanced
    {L ε : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (c : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (p : edp079KelvinVoigtDomain hL k d e) (g : edp079P9SpatialLp L)
    (hrep : ∀ w : edp079H02CurvatureCompletion hL,
      edp079SpectralIndurationTestForce (ε := ε) hL c
          ((edp079SpectralSynthesis hL).symm
            (edp079KelvinVoigtEulerLimit hL hk hd he t p.val))
          (edp079KelvinVoigtIndurationTest hL k w) =
        ⟪g, edp079H02CurvatureCompletionToValueLp hL w⟫_ℝ) :
    Tendsto (fun h : ℝ => h⁻¹ •
        (edp079KelvinVoigtEulerLimit hL hk hd he (t + h) p.val -
          edp079KelvinVoigtEulerLimit hL hk hd he t p.val))
      (𝓝[Set.Ioi 0] 0) (𝓝 (edp079KelvinVoigtEulerLimit hL hk hd he t
        (edp079KelvinVoigtOperator hL k d e p))) ∧
    (edp079KelvinVoigtEulerLimit hL hk hd he t p.val,
      edp079KelvinVoigtEulerLimit hL hk hd he t
        (edp079KelvinVoigtOperator hL k d e p)) ∈
        edp079KelvinVoigtIndurationGraph (ε := ε) hL k d e c g := by
  refine ⟨edp079_kelvin_voigt_euler_limit_right_derivative hL hk hd he ht p, ?_⟩
  have hg := edp079_kelvin_voigt_induration_graph_of_representative
    (ε := ε) hL k d e c g g
    (edp079_kelvin_voigt_euler_limit_graph hL hk hd he t p) hrep
  have hzero : WithLp.toLp 2 (0, (0 : edp079P9SpatialLp L)) =
      (0 : EDP079ScaledPhysicalPhase hL) := rfl
  simpa only [sub_self, hzero, add_zero] using hg

/-- A time-dependent balancing source gives a global forward trajectory of
the nonlinear graph, with right derivative, if it represents the cubic force
at every time. No time-integrability of the source is assumed. -/
theorem edp079_kelvin_voigt_euler_induration_balanced_global
    {L ε : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (c : ℝ) (p : edp079KelvinVoigtDomain hL k d e)
    (g : ℝ → edp079P9SpatialLp L)
    (hrep : ∀ t : ℝ, 0 ≤ t → ∀ w : edp079H02CurvatureCompletion hL,
      edp079SpectralIndurationTestForce (ε := ε) hL c
          ((edp079SpectralSynthesis hL).symm
            (edp079KelvinVoigtEulerLimit hL hk hd he t p.val))
          (edp079KelvinVoigtIndurationTest hL k w) =
        ⟪g t, edp079H02CurvatureCompletionToValueLp hL w⟫_ℝ) :
    ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun h : ℝ => h⁻¹ •
          (edp079KelvinVoigtEulerLimit hL hk hd he (t + h) p.val -
            edp079KelvinVoigtEulerLimit hL hk hd he t p.val))
        (𝓝[Set.Ioi 0] 0) (𝓝 (edp079KelvinVoigtEulerLimit hL hk hd he t
          (edp079KelvinVoigtOperator hL k d e p))) ∧
      (edp079KelvinVoigtEulerLimit hL hk hd he t p.val,
        edp079KelvinVoigtEulerLimit hL hk hd he t
          (edp079KelvinVoigtOperator hL k d e p)) ∈
          edp079KelvinVoigtIndurationGraph (ε := ε) hL k d e c (g t) := by
  intro t ht
  exact edp079_kelvin_voigt_euler_induration_balanced hL hk hd he c ht p (g t) (hrep t ht)

/-- The graph kinematics determine the velocity test representative
directly from the transported generator. -/
noncomputable def edp079KelvinVoigtEulerVelocityTest
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (p : edp079KelvinVoigtDomain hL k d e) (t : ℝ) :
    edp079H02CurvatureCompletion hL :=
  k⁻¹ • (edp079KelvinVoigtEulerLimit hL hk hd he t
    (edp079KelvinVoigtOperator hL k d e p)).fst

theorem edp079_kelvin_voigt_euler_velocity_test_kinematic
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (p : edp079KelvinVoigtDomain hL k d e) (t : ℝ) :
    (edp079KelvinVoigtEulerLimit hL hk hd he t p.val).snd =
      edp079H02CurvatureCompletionToValueLp hL
        (edp079KelvinVoigtEulerVelocityTest hL hk hd he p t) := by
  obtain ⟨z, hv, hq, _⟩ := edp079_kelvin_voigt_euler_limit_graph hL hk hd he t p
  have hz : edp079KelvinVoigtEulerVelocityTest hL hk hd he p t = z := by
    simp [edp079KelvinVoigtEulerVelocityTest, hq, smul_smul, ne_of_gt hk]
  simpa only [hz] using hv

theorem edp079_kelvin_voigt_euler_velocity_test_continuous
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (p : edp079KelvinVoigtDomain hL k d e) :
    Continuous (edp079KelvinVoigtEulerVelocityTest hL hk hd he p) := by
  unfold edp079KelvinVoigtEulerVelocityTest
  exact ((WithLp.fstL (p := 2) (𝕜 := ℝ)
    (α := edp079H02CurvatureCompletion hL) (β := edp079P9SpatialLp L)).continuous.comp
      (edp079_kelvin_voigt_euler_limit_continuous hL hk hd he
        (edp079KelvinVoigtOperator hL k d e p))).const_smul k⁻¹

/-- On a nonnegative time interval, the compensated Euler trajectory satisfies
the nonlinear mechanical energy identity without assuming its
differentiability separately. The representative and power integrability
remain explicit hypotheses. -/
theorem edp079_kelvin_voigt_euler_induration_balanced_energy_integrated
    {L ε : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (c : ℝ) (p : edp079KelvinVoigtDomain hL k d e)
    (g : ℝ → edp079P9SpatialLp L) (Z : ℝ → edp079H02CurvatureCompletion hL)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hrep : ∀ t ∈ Set.uIcc a b, ∀ w : edp079H02CurvatureCompletion hL,
      edp079SpectralIndurationTestForce (ε := ε) hL c
          ((edp079SpectralSynthesis hL).symm
            (edp079KelvinVoigtEulerLimit hL hk hd he t p.val))
          (edp079KelvinVoigtIndurationTest hL k w) =
        ⟪g t, edp079H02CurvatureCompletionToValueLp hL w⟫_ℝ)
    (hv : ∀ t ∈ Set.uIcc a b, (edp079KelvinVoigtEulerLimit hL hk hd he t p.val).snd =
      edp079H02CurvatureCompletionToValueLp hL (Z t))
    (hint : IntervalIntegrable (fun t =>
      ⟪g t, (edp079KelvinVoigtEulerLimit hL hk hd he t p.val).snd⟫_ℝ -
        (d * ‖edp079H02CurvatureCompletionToSlopeLp hL (Z t)‖ ^ 2 +
          e * ‖(edp079KelvinVoigtEulerLimit hL hk hd he t p.val).snd‖ ^ 2))
      volume a b) :
    edp079SpectralMechanicalEnergy (ε := ε) hL c
        ((edp079SpectralSynthesis hL).symm
          (edp079KelvinVoigtEulerLimit hL hk hd he b p.val)) -
      edp079SpectralMechanicalEnergy (ε := ε) hL c
        ((edp079SpectralSynthesis hL).symm
          (edp079KelvinVoigtEulerLimit hL hk hd he a p.val)) =
    ∫ t in a..b, ⟪g t, (edp079KelvinVoigtEulerLimit hL hk hd he t p.val).snd⟫_ℝ -
        (d * ‖edp079H02CurvatureCompletionToSlopeLp hL (Z t)‖ ^ 2 +
          e * ‖(edp079KelvinVoigtEulerLimit hL hk hd he t p.val).snd‖ ^ 2) := by
  let X := fun t => (edp079SpectralSynthesis hL).symm
    (edp079KelvinVoigtEulerLimit hL hk hd he t p.val)
  let V := fun t => (edp079SpectralSynthesis hL).symm
    (edp079KelvinVoigtEulerLimit hL hk hd he t
      (edp079KelvinVoigtOperator hL k d e p))
  suffices h : edp079SpectralMechanicalEnergy (ε := ε) hL c (X b) -
        edp079SpectralMechanicalEnergy (ε := ε) hL c (X a) =
      ∫ t in a..b, ⟪g t, (edp079SpectralSynthesis hL (X t)).snd⟫_ℝ -
        (d * ‖edp079H02CurvatureCompletionToSlopeLp hL (Z t)‖ ^ 2 +
          e * ‖(edp079SpectralSynthesis hL (X t)).snd‖ ^ 2) by
    simpa [X] using h
  have hXc : Continuous X :=
    (edp079SpectralSynthesis hL).symm.continuous.comp
      (edp079_kelvin_voigt_euler_limit_continuous hL hk hd he p.val)
  have hEc : Continuous (edp079SpectralMechanicalEnergy (ε := ε) hL c) := by
    have hIc : Continuous (edp079SpectralIndurationEnergy (ε := ε) hL c) :=
      continuous_iff_continuousAt.mpr fun x =>
        (edp079_spectral_induration_energy_hasFDerivAt (ε := ε) hL c x).continuousAt
    exact ((continuous_norm.pow 2).div_const 2).add hIc
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right (hEc.comp hXc).continuousOn
  · intro t ht
    have htpos : 0 < t := lt_of_le_of_lt (le_min ha hb) ht.1
    have htu : t ∈ Set.uIcc a b := ⟨ht.1.le, ht.2.le⟩
    have hXt : HasDerivAt X (V t) t :=
      (edp079SpectralSynthesis hL).symm.toContinuousLinearEquiv.toContinuousLinearMap
        |>.hasFDerivAt.comp_hasDerivAt t
          (edp079_kelvin_voigt_euler_hasDerivAt hL hk hd he htpos p)
    have hgraph : (edp079SpectralSynthesis hL (X t), edp079SpectralSynthesis hL (V t)) ∈
        edp079KelvinVoigtIndurationGraph (ε := ε) hL k d e c (g t) := by
      simpa [X, V] using
        (edp079_kelvin_voigt_euler_induration_balanced (ε := ε)
          hL hk hd he c htpos.le p (g t) (hrep t htu)).2
    exact (edp079_kelvin_voigt_induration_energy_hasDerivAt (ε := ε)
      hL k d e c X t (V t) (g t) (Z t) hXt (by simpa [X] using hv t htu)
      hgraph).hasDerivWithinAt
  · simpa [X] using hint

/-- A continuous balancing source makes the power integrable automatically;
the velocity representative is supplied by the semigroup graph itself.
Existence of a continuous `L²` representative of the cubic force is still
an explicit hypothesis. -/
theorem edp079_kelvin_voigt_euler_induration_balanced_energy_continuous_source
    {L ε : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (c : ℝ) (p : edp079KelvinVoigtDomain hL k d e)
    (g : ℝ → edp079P9SpatialLp L) (hg : Continuous g)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hrep : ∀ t ∈ Set.uIcc a b, ∀ w : edp079H02CurvatureCompletion hL,
      edp079SpectralIndurationTestForce (ε := ε) hL c
          ((edp079SpectralSynthesis hL).symm
            (edp079KelvinVoigtEulerLimit hL hk hd he t p.val))
          (edp079KelvinVoigtIndurationTest hL k w) =
        ⟪g t, edp079H02CurvatureCompletionToValueLp hL w⟫_ℝ) :
    edp079SpectralMechanicalEnergy (ε := ε) hL c
        ((edp079SpectralSynthesis hL).symm
          (edp079KelvinVoigtEulerLimit hL hk hd he b p.val)) -
      edp079SpectralMechanicalEnergy (ε := ε) hL c
        ((edp079SpectralSynthesis hL).symm
          (edp079KelvinVoigtEulerLimit hL hk hd he a p.val)) =
    ∫ t in a..b, ⟪g t, (edp079KelvinVoigtEulerLimit hL hk hd he t p.val).snd⟫_ℝ -
      (d * ‖edp079H02CurvatureCompletionToSlopeLp hL
          (edp079KelvinVoigtEulerVelocityTest hL hk hd he p t)‖ ^ 2 +
        e * ‖(edp079KelvinVoigtEulerLimit hL hk hd he t p.val).snd‖ ^ 2) := by
  let Z := edp079KelvinVoigtEulerVelocityTest hL hk hd he p
  have hZ : Continuous Z :=
    edp079_kelvin_voigt_euler_velocity_test_continuous hL hk hd he p
  have hv : Continuous (fun t => (edp079KelvinVoigtEulerLimit hL hk hd he t p.val).snd) :=
    (WithLp.sndL (p := 2) (𝕜 := ℝ)
      (α := edp079H02CurvatureCompletion hL) (β := edp079P9SpatialLp L)).continuous.comp
        (edp079_kelvin_voigt_euler_limit_continuous hL hk hd he p.val)
  have hs : Continuous (fun t => edp079H02CurvatureCompletionToSlopeLp hL (Z t)) :=
    (edp079H02CurvatureCompletionToSlopeLp hL).continuous.comp hZ
  have hp : Continuous (fun t =>
      ⟪g t, (edp079KelvinVoigtEulerLimit hL hk hd he t p.val).snd⟫_ℝ -
        (d * ‖edp079H02CurvatureCompletionToSlopeLp hL (Z t)‖ ^ 2 +
          e * ‖(edp079KelvinVoigtEulerLimit hL hk hd he t p.val).snd‖ ^ 2)) :=
    (continuous_inner.comp (hg.prodMk hv)).sub
      ((continuous_const.mul (hs.norm.pow 2)).add (continuous_const.mul (hv.norm.pow 2)))
  exact edp079_kelvin_voigt_euler_induration_balanced_energy_integrated (ε := ε)
    hL hk hd he c p g Z ha hb hrep
    (fun t _ => edp079_kelvin_voigt_euler_velocity_test_kinematic hL hk hd he p t)
    (hp.intervalIntegrable a b)

/-- Exact energy-dissipation identity for the unforced Kelvin--Voigt
semigroup, including the initial time. No nonlinear representative or
additional temporal regularity is assumed. -/
theorem edp079_kelvin_voigt_euler_linear_energy_integrated
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (p : edp079KelvinVoigtDomain hL k d e)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖edp079KelvinVoigtEulerLimit hL hk hd he b p.val‖ ^ 2 / 2 -
      ‖edp079KelvinVoigtEulerLimit hL hk hd he a p.val‖ ^ 2 / 2 =
    ∫ t in a..b, -(d * ‖edp079H02CurvatureCompletionToSlopeLp hL
        (edp079KelvinVoigtEulerVelocityTest hL hk hd he p t)‖ ^ 2 +
      e * ‖(edp079KelvinVoigtEulerLimit hL hk hd he t p.val).snd‖ ^ 2) := by
  have hrep : ∀ t ∈ Set.uIcc a b, ∀ w : edp079H02CurvatureCompletion hL,
      edp079SpectralIndurationTestForce (ε := 0) hL 0
          ((edp079SpectralSynthesis hL).symm
            (edp079KelvinVoigtEulerLimit hL hk hd he t p.val))
          (edp079KelvinVoigtIndurationTest hL k w) =
        ⟪(0 : edp079P9SpatialLp L), edp079H02CurvatureCompletionToValueLp hL w⟫_ℝ := by
    intro t _ w
    simp [edp079_kelvin_voigt_induration_force_zero_coefficient]
  have h := edp079_kelvin_voigt_euler_induration_balanced_energy_continuous_source
    (ε := 0) hL hk hd he 0 p (fun _ => 0) continuous_const ha hb hrep
  simpa [edp079SpectralMechanicalEnergy, edp079SpectralIndurationEnergy] using h

#print axioms edp079_kelvin_voigt_euler_induration_balanced
#print axioms edp079_kelvin_voigt_euler_induration_balanced_global
#print axioms edp079_kelvin_voigt_euler_hasDerivWithinAt_right
#print axioms edp079_kelvin_voigt_euler_generator_integral
#print axioms edp079_kelvin_voigt_euler_hasDerivAt
#print axioms edp079_kelvin_voigt_euler_induration_balanced_energy_integrated
#print axioms edp079KelvinVoigtEulerVelocityTest
#print axioms edp079_kelvin_voigt_euler_velocity_test_kinematic
#print axioms edp079_kelvin_voigt_euler_velocity_test_continuous
#print axioms edp079_kelvin_voigt_euler_induration_balanced_energy_continuous_source
#print axioms edp079_kelvin_voigt_euler_linear_energy_integrated

end EDP079

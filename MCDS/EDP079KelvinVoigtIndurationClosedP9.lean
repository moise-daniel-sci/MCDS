module

public import MCDS.EDP079KelvinVoigtIndurationP9
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

@[expose] public section

open InnerProductSpace MeasureTheory
open scoped InnerProductSpace

namespace EDP079

local instance {L : ℝ} (hL : 0 < L) :
    CompleteSpace (edp079H02CurvatureCompletion hL) :=
  edp079H02_curvatureCompletion_complete hL

/-- The spectral displacement test as a continuous linear map. -/
noncomputable def edp079KelvinVoigtIndurationTestLinear {L : ℝ} (hL : 0 < L)
    (k : ℝ) : edp079H02CurvatureCompletion hL →L[ℝ] SpectralPhaseSpace :=
  (edp079SpectralSynthesis hL).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (edp079H02CurvatureCompletion hL)
      (edp079P9SpatialLp L)).symm.toContinuousLinearMap.comp
        ((k • ContinuousLinearMap.id ℝ (edp079H02CurvatureCompletion hL)).prod 0))

theorem edp079_kelvin_voigt_induration_test_linear_apply
    {L : ℝ} (hL : 0 < L) (k : ℝ) (w : edp079H02CurvatureCompletion hL) :
    edp079KelvinVoigtIndurationTestLinear hL k w =
      edp079KelvinVoigtIndurationTest hL k w := by
  rfl

/-- Weak residual, as a functional of the clamped velocity test. -/
noncomputable def edp079KelvinVoigtIndurationResidual
    {L ε : ℝ} (hL : 0 < L) (k d e c : ℝ)
    (p q : EDP079ScaledPhysicalPhase hL) (f : edp079P9SpatialLp L) :
    edp079H02CurvatureCompletion hL →L[ℝ] ℝ :=
  let J := edp079H02CurvatureCompletionToValueLp hL
  let S := edp079H02CurvatureCompletionToSlopeLp hL
  let z := k⁻¹ • q.fst
  (innerSL ℝ q.snd).comp J -
    ((innerSL ℝ f).comp J -
      (k • innerSL ℝ p.fst + d • (innerSL ℝ (S z)).comp S +
        e • (innerSL ℝ (J z)).comp J +
        (edp079SpectralIndurationTestForce (ε := ε) hL c
          ((edp079SpectralSynthesis hL).symm p)).comp
          (edp079KelvinVoigtIndurationTestLinear hL k)))

theorem edp079_kelvin_voigt_induration_residual_apply
    {L ε : ℝ} (hL : 0 < L) (k d e c : ℝ)
    (p q : EDP079ScaledPhysicalPhase hL) (f : edp079P9SpatialLp L)
    (w : edp079H02CurvatureCompletion hL) :
    edp079KelvinVoigtIndurationResidual (ε := ε) hL k d e c p q f w =
      ⟪q.snd, edp079H02CurvatureCompletionToValueLp hL w⟫_ℝ -
        (⟪f, edp079H02CurvatureCompletionToValueLp hL w⟫_ℝ -
          (k * ⟪p.fst, w⟫_ℝ +
            d * ⟪edp079H02CurvatureCompletionToSlopeLp hL (k⁻¹ • q.fst),
              edp079H02CurvatureCompletionToSlopeLp hL w⟫_ℝ +
            e * ⟪edp079H02CurvatureCompletionToValueLp hL (k⁻¹ • q.fst),
              edp079H02CurvatureCompletionToValueLp hL w⟫_ℝ +
            edp079SpectralIndurationTestForce (ε := ε) hL c
              ((edp079SpectralSynthesis hL).symm p)
              (edp079KelvinVoigtIndurationTest hL k w))) := by
  simp only [edp079KelvinVoigtIndurationResidual, sub_apply,
    add_apply, ContinuousLinearMap.comp_apply, smul_apply,
    innerSL_apply_apply, edp079_kelvin_voigt_induration_test_linear_apply, smul_eq_mul]

/-- The weak graph is exactly the kinematic constraint together with
vanishing of the weak residual as a continuous functional. -/
theorem edp079_kelvin_voigt_induration_graph_iff_residual_zero
    {L ε : ℝ} (hL : 0 < L) {k : ℝ} (hk : k ≠ 0) (d e c : ℝ)
    (p q : EDP079ScaledPhysicalPhase hL) (f : edp079P9SpatialLp L) :
    (p, q) ∈ edp079KelvinVoigtIndurationGraph (ε := ε) hL k d e c f ↔
      p.snd = edp079H02CurvatureCompletionToValueLp hL (k⁻¹ • q.fst) ∧
      edp079KelvinVoigtIndurationResidual (ε := ε) hL k d e c p q f = 0 := by
  constructor
  · rintro ⟨z, hv, hq, hh⟩
    have hz : k⁻¹ • q.fst = z := by
      rw [hq, smul_smul, inv_mul_cancel₀ hk, one_smul]
    refine ⟨by simpa only [hz] using hv, ?_⟩
    ext w
    rw [edp079_kelvin_voigt_induration_residual_apply, hz, ← hh w, sub_self]
    rfl
  · rintro ⟨hkin, hres⟩
    refine ⟨k⁻¹ • q.fst, hkin, ?_, ?_⟩
    · rw [smul_smul, mul_inv_cancel₀ hk, one_smul]
    · intro w
      have h := congrArg (fun R : edp079H02CurvatureCompletion hL →L[ℝ] ℝ => R w) hres
      rw [edp079_kelvin_voigt_induration_residual_apply] at h
      exact sub_eq_zero.mp h

/-- The intrinsic force is unchanged by replacing the velocity coordinate
of a physical phase, while keeping its curvature coordinate fixed. -/
theorem edp079_kelvin_voigt_induration_force_eq_of_curvature_eq
    {L ε : ℝ} (hL : 0 < L) (c : ℝ) (p q : EDP079ScaledPhysicalPhase hL)
    (hcurv : p.fst = q.fst) :
    edp079SpectralIndurationTestForce (ε := ε) hL c ((edp079SpectralSynthesis hL).symm p) =
      edp079SpectralIndurationTestForce (ε := ε) hL c
        ((edp079SpectralSynthesis hL).symm q) := by
  have hcurv' : edp079SpectralCurvature (ε := ε) hL ((edp079SpectralSynthesis hL).symm p) =
      edp079SpectralCurvature (ε := ε) hL ((edp079SpectralSynthesis hL).symm q) := by
    simp only [edp079SpectralCurvature, LinearIsometryEquiv.apply_symm_apply, hcurv]
  ext Y
  simp only [edp079_spectral_induration_test_force_apply,
    edp079_spectral_induration_pairing_eq_projections, hcurv']

/-- On a bounded curvature ball, the intrinsic dual force has an explicit
Lipschitz bound that does not involve the velocity coordinate. -/
theorem edp079_kelvin_voigt_induration_force_curvature_bound
    {L ε R : ℝ} (hL : 0 < L) (c : ℝ)
    (p q : EDP079ScaledPhysicalPhase hL) (hp : ‖p.fst‖ ≤ R) (hq : ‖q.fst‖ ≤ R) :
    ‖edp079SpectralIndurationTestForce (ε := ε) hL c ((edp079SpectralSynthesis hL).symm p) -
        edp079SpectralIndurationTestForce (ε := ε) hL c
          ((edp079SpectralSynthesis hL).symm q)‖ ≤
      (6 * |c| * L * ((Real.sqrt ε)⁻¹) ^ 4 * R ^ 2) * ‖p.fst - q.fst‖ := by
  let project : edp079H02CurvatureCompletion hL → EDP079ScaledPhysicalPhase hL :=
    fun v => WithLp.toLp 2 (v, 0)
  let X := (edp079SpectralSynthesis hL).symm (project p.fst)
  let Y := (edp079SpectralSynthesis hL).symm (project q.fst)
  have hX : ‖X‖ ≤ R := by
    simpa only [X, LinearIsometryEquiv.norm_map, project, WithLp.norm_toLp_fst] using hp
  have hY : ‖Y‖ ≤ R := by
    simpa only [Y, LinearIsometryEquiv.norm_map, project, WithLp.norm_toLp_fst] using hq
  have hdist : ‖X - Y‖ = ‖p.fst - q.fst‖ := by
    dsimp [X, Y, project]
    rw [← map_sub, LinearIsometryEquiv.norm_map, ← WithLp.toLp_sub]
    simp only [Prod.mk_sub_mk, sub_zero, WithLp.norm_toLp_fst]
    rw [← Submodule.coe_sub]
    rfl
  have hF := edp079_spectral_induration_force_lipschitz_on_ball
    (ε := ε) hL c X Y hX hY
  rw [hdist] at hF
  rw [edp079_kelvin_voigt_induration_force_eq_of_curvature_eq (ε := ε)
      hL c p (project p.fst) rfl,
    edp079_kelvin_voigt_induration_force_eq_of_curvature_eq (ε := ε)
      hL c q (project q.fst) rfl]
  exact hF

/-- Integrated control of the dual-force error by the accumulated curvature
error, for continuous trajectories confined to a bounded curvature ball. -/
theorem edp079_kelvin_voigt_induration_force_integral_bound
    {L ε R T : ℝ} (hL : 0 < L) (c : ℝ) (hT : 0 ≤ T)
    (p q : ℝ → EDP079ScaledPhysicalPhase hL) (hp : Continuous p) (hq : Continuous q)
    (hpR : ∀ t ∈ Set.Icc 0 T, ‖(p t).fst‖ ≤ R)
    (hqR : ∀ t ∈ Set.Icc 0 T, ‖(q t).fst‖ ≤ R) :
    (∫ t in (0 : ℝ)..T,
      ‖edp079SpectralIndurationTestForce (ε := ε) hL c
          ((edp079SpectralSynthesis hL).symm (p t)) -
        edp079SpectralIndurationTestForce (ε := ε) hL c
          ((edp079SpectralSynthesis hL).symm (q t))‖) ≤
      (6 * |c| * L * ((Real.sqrt ε)⁻¹) ^ 4 * R ^ 2) *
        ∫ t in (0 : ℝ)..T, ‖(p t).fst - (q t).fst‖ := by
  let F : EDP079ScaledPhysicalPhase hL → SpectralPhaseSpace →L[ℝ] ℝ := fun x =>
    edp079SpectralIndurationTestForce (ε := ε) hL c ((edp079SpectralSynthesis hL).symm x)
  have hF : Continuous F :=
    (edp079_spectral_induration_force_locallyLipschitz (ε := ε) hL c).continuous.comp
      (edp079SpectralSynthesis hL).symm.continuous
  have hdiff : Continuous (fun t => ‖F (p t) - F (q t)‖) :=
    ((hF.comp hp).sub (hF.comp hq)).norm
  have hcurv : Continuous (fun t => ‖(p t).fst - (q t).fst‖) := by
    have hc := (WithLp.fstL (p := 2) (𝕜 := ℝ)
      (α := edp079H02CurvatureCompletion hL) (β := edp079P9SpatialLp L)).continuous
    exact ((hc.comp hp).sub (hc.comp hq)).norm
  have hmono : (∫ t in (0 : ℝ)..T, ‖F (p t) - F (q t)‖) ≤
      ∫ t in (0 : ℝ)..T,
        (6 * |c| * L * ((Real.sqrt ε)⁻¹) ^ 4 * R ^ 2) *
          ‖(p t).fst - (q t).fst‖ :=
    intervalIntegral.integral_mono_on hT (hdiff.intervalIntegrable _ _)
      ((hcurv.const_mul _).intervalIntegrable _ _)
      (fun t ht => edp079_kelvin_voigt_induration_force_curvature_bound hL c
        (p t) (q t) (hpR t ht) (hqR t ht))
  simpa only [intervalIntegral.integral_const_mul] using hmono

/-- Under a common curvature bound, `L¹` convergence of the curvature
implies `L¹` convergence of the intrinsic dual force. -/
theorem edp079_kelvin_voigt_induration_force_integral_tendsto
    {L ε R T : ℝ} (hL : 0 < L) (c : ℝ) (hT : 0 ≤ T)
    (p : ℕ → ℝ → EDP079ScaledPhysicalPhase hL) (q : ℝ → EDP079ScaledPhysicalPhase hL)
    (hp : ∀ n, Continuous (p n)) (hq : Continuous q)
    (hpR : ∀ n t, t ∈ Set.Icc 0 T → ‖(p n t).fst‖ ≤ R)
    (hqR : ∀ t ∈ Set.Icc 0 T, ‖(q t).fst‖ ≤ R)
    (hcurv : Filter.Tendsto (fun n => ∫ t in (0 : ℝ)..T,
      ‖(p n t).fst - (q t).fst‖) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => ∫ t in (0 : ℝ)..T,
      ‖edp079SpectralIndurationTestForce (ε := ε) hL c
          ((edp079SpectralSynthesis hL).symm (p n t)) -
        edp079SpectralIndurationTestForce (ε := ε) hL c
          ((edp079SpectralSynthesis hL).symm (q t))‖) Filter.atTop (nhds 0) := by
  apply squeeze_zero
    (fun n => intervalIntegral.integral_nonneg hT (fun _ _ => norm_nonneg _))
    (fun n => edp079_kelvin_voigt_induration_force_integral_bound hL c hT
      (p n) q (hp n) hq (hpR n) hqR)
  simpa only [mul_zero] using
    hcurv.const_mul (6 * |c| * L * ((Real.sqrt ε)⁻¹) ^ 4 * R ^ 2)

/-- On a finite time interval, squared curvature-error convergence is enough
for convergence of the intrinsic dual force in time-integrated norm. -/
theorem edp079_kelvin_voigt_induration_force_integral_tendsto_of_sq
    {L ε R T : ℝ} (hL : 0 < L) (c : ℝ) (hT : 0 ≤ T)
    (p : ℕ → ℝ → EDP079ScaledPhysicalPhase hL) (q : ℝ → EDP079ScaledPhysicalPhase hL)
    (hp : ∀ n, Continuous (p n)) (hq : Continuous q)
    (hpR : ∀ n t, t ∈ Set.Icc 0 T → ‖(p n t).fst‖ ≤ R)
    (hqR : ∀ t ∈ Set.Icc 0 T, ‖(q t).fst‖ ≤ R)
    (hcurv : Filter.Tendsto (fun n => ∫ t in (0 : ℝ)..T,
      ‖(p n t).fst - (q t).fst‖ ^ 2) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => ∫ t in (0 : ℝ)..T,
      ‖edp079SpectralIndurationTestForce (ε := ε) hL c
          ((edp079SpectralSynthesis hL).symm (p n t)) -
        edp079SpectralIndurationTestForce (ε := ε) hL c
          ((edp079SpectralSynthesis hL).symm (q t))‖) Filter.atTop (nhds 0) := by
  apply edp079_kelvin_voigt_induration_force_integral_tendsto hL c hT p q hp hq hpR hqR
  have hc : ∀ n, Continuous (fun t => ‖(p n t).fst - (q t).fst‖) := by
    intro n
    have hf := (WithLp.fstL (p := 2) (𝕜 := ℝ)
      (α := edp079H02CurvatureCompletion hL) (β := edp079P9SpatialLp L)).continuous
    exact ((hf.comp (hp n)).sub (hf.comp hq)).norm
  have hsqrt : Filter.Tendsto (fun n => Real.sqrt (T *
      ∫ t in (0 : ℝ)..T, ‖(p n t).fst - (q t).fst‖ ^ 2))
      Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp (hcurv.const_mul T)
  apply squeeze_zero
    (fun n => intervalIntegral.integral_nonneg hT (fun _ _ => norm_nonneg _))
    (fun n => ?_) hsqrt
  have h := edp079_intervalIntegral_abs_le_sqrt_integral_sq
    (fun t => ‖(p n t).fst - (q t).fst‖) hT (hc n).continuousOn
  exact (le_abs_self _).trans (by simpa only [sub_zero] using h)

/-- The normalized slice norm follows from identifying the two curvature
representatives almost everywhere; no pointwise representative is canonical. -/
theorem edp079_kelvin_voigt_normalized_curvature_slice
    {L ε : ℝ} (hL : 0 < L) (hε : 0 ≤ ε)
    (a b : edp079H02CurvatureCompletion hL) (u v : ℝ → ℝ)
    (ha : ∀ᵐ x ∂edp079P4SpaceMeasure L,
      (a : edp079P9SpatialLp L) x = Real.sqrt ε * u x)
    (hb : ∀ᵐ x ∂edp079P4SpaceMeasure L,
      (b : edp079P9SpatialLp L) x = Real.sqrt ε * v x) :
    ‖a - b‖ ^ 2 = ε * ∫ x in Set.Icc (0 : ℝ) L, (u x - v x) ^ 2 := by
  let z : edp079P9SpatialLp L := (a - b : edp079H02CurvatureCompletion hL)
  have hn : ‖a - b‖ ^ 2 = ∫ x, z x ^ 2 ∂edp079P4SpaceMeasure L := by
    have h := edp079_memLp_norm_sq_integral (Lp.memLp z)
    rw [Lp.toLp_coeFn z (Lp.memLp z)] at h
    exact h
  rw [hn, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ha, hb, Lp.coeFn_sub (a : edp079P9SpatialLp L)
    (b : edp079P9SpatialLp L)] with x hax hbx hsub
  change ((a - b : edp079H02CurvatureCompletion hL) : edp079P9SpatialLp L) x ^ 2 = _
  rw [Submodule.coe_sub]
  change ((a : edp079P9SpatialLp L) - (b : edp079P9SpatialLp L)) x ^ 2 = _
  rw [hsub]
  change ((a : edp079P9SpatialLp L) x - (b : edp079P9SpatialLp L) x) ^ 2 = _
  rw [hax, hbx]
  nlinarith [Real.sq_sqrt hε]

/-- P3 space-time curvature convergence transfers to the dual force when
continuous phase representatives have the stated normalized curvature slices.
The existence of these representatives is not asserted here. -/
theorem edp079_kelvin_voigt_induration_force_integral_tendsto_of_P3
    {L ε R T : ℝ} (hL : 0 < L) (hε : 0 ≤ ε) (c : ℝ) (hT : 0 ≤ T)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (trajectory : ∀ n, EDP079GalerkinTrajectory n) (s : ℕ → ℕ)
    (w : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hw : Filter.Tendsto (fun n => edp079P3CurvatureLp hL.le family trajectory T (s n))
      Filter.atTop (nhds w))
    (p : ℕ → ℝ → EDP079ScaledPhysicalPhase hL) (q : ℝ → EDP079ScaledPhysicalPhase hL)
    (hp : ∀ n, Continuous (p n)) (hq : Continuous q)
    (hpR : ∀ n t, t ∈ Set.Icc 0 T → ‖(p n t).fst‖ ≤ R)
    (hqR : ∀ t ∈ Set.Icc 0 T, ‖(q t).fst‖ ≤ R)
    (hproj : ∀ n, ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      ∀ᵐ x ∂edp079P4SpaceMeasure L,
        ((p n t).fst : edp079P9SpatialLp L) x =
          Real.sqrt ε * edp079P3CurvatureField family trajectory (s n) (t, x))
    (hlimit : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      ∀ᵐ x ∂edp079P4SpaceMeasure L,
        ((q t).fst : edp079P9SpatialLp L) x = Real.sqrt ε * w (t, x)) :
    Filter.Tendsto (fun n => ∫ t in (0 : ℝ)..T,
      ‖edp079SpectralIndurationTestForce (ε := ε) hL c
          ((edp079SpectralSynthesis hL).symm (p n t)) -
        edp079SpectralIndurationTestForce (ε := ε) hL c
          ((edp079SpectralSynthesis hL).symm (q t))‖) Filter.atTop (nhds 0) := by
  apply edp079_kelvin_voigt_induration_force_integral_tendsto_of_sq hL c hT
    p q hp hq hpR hqR
  have hslice (n : ℕ) : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      ‖(p n t).fst - (q t).fst‖ ^ 2 =
        ε * ∫ x in Set.Icc (0 : ℝ) L,
          (edp079P3CurvatureField family trajectory (s n) (t, x) - w (t, x)) ^ 2 := by
    filter_upwards [hproj n, hlimit] with t ht htlimit
    exact edp079_kelvin_voigt_normalized_curvature_slice hL hε _ _ _ _ ht htlimit
  have heq (n : ℕ) :
      (∫ t in (0 : ℝ)..T, ‖(p n t).fst - (q t).fst‖ ^ 2) =
        ε * ‖edp079P3CurvatureLp hL.le family trajectory T (s n) - w‖ ^ 2 := by
    let g : ℝ × ℝ → ℝ := fun z =>
      edp079P3CurvatureField family trajectory (s n) z - w z
    have hg : MemLp g 2 (edp079P3SpacetimeMeasure T L) :=
      (edp079P3CurvatureField_memLp hL.le family trajectory T (s n)).sub (Lp.memLp w)
    have hnorm : ‖hg.toLp g‖ ^ 2 =
        ‖edp079P3CurvatureLp hL.le family trajectory T (s n) - w‖ ^ 2 := by
      change ‖((edp079P3CurvatureField_memLp hL.le family trajectory T (s n)).sub
        (Lp.memLp w)).toLp (edp079P3CurvatureField family trajectory (s n) - ⇑w)‖ ^ 2 = _
      rw [MemLp.toLp_sub, Lp.toLp_coeFn w (Lp.memLp w)]
      rfl
      exact Lp.memLp w
    rw [← hnorm, edp079_memLp_norm_sq_integral hg, edp079P3SpacetimeMeasure,
      integral_prod _ hg.integrable_sq, intervalIntegral.integral_of_le hT,
      ← integral_Icc_eq_integral_Ioc, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hslice n] with t ht
    exact ht
  simp_rw [heq]
  simpa using
    ((hw.sub (tendsto_const_nhds (x := w))).norm.pow 2).const_mul ε

/-- Strong curvature convergence suffices for strong convergence of the
intrinsic cubic force in the phase dual; velocity convergence is not needed. -/
theorem edp079_kelvin_voigt_induration_force_tendsto_of_curvature
    {L ε : ℝ} (hL : 0 < L) (c : ℝ)
    (p : ℕ → EDP079ScaledPhysicalPhase hL) (p₀ : EDP079ScaledPhysicalPhase hL)
    (hp : Filter.Tendsto (fun n => (p n).fst) Filter.atTop (nhds p₀.fst)) :
    Filter.Tendsto (fun n => edp079SpectralIndurationTestForce (ε := ε) hL c
      ((edp079SpectralSynthesis hL).symm (p n))) Filter.atTop
        (nhds (edp079SpectralIndurationTestForce (ε := ε) hL c
          ((edp079SpectralSynthesis hL).symm p₀))) := by
  let project : edp079H02CurvatureCompletion hL → EDP079ScaledPhysicalPhase hL :=
    fun v => WithLp.toLp 2 (v, 0)
  have hproject : Continuous project :=
    (WithLp.prod_continuous_toLp 2 _ _).comp (continuous_id.prodMk continuous_const)
  have hforce : Continuous (fun x : EDP079ScaledPhysicalPhase hL =>
      edp079SpectralIndurationTestForce (ε := ε) hL c
        ((edp079SpectralSynthesis hL).symm x)) :=
    (edp079_spectral_induration_force_locallyLipschitz (ε := ε) hL c).continuous.comp
      (edp079SpectralSynthesis hL).symm.continuous
  have h := hforce.continuousAt.tendsto.comp (hproject.continuousAt.tendsto.comp hp)
  convert h using 1
  · funext n
    exact edp079_kelvin_voigt_induration_force_eq_of_curvature_eq (ε := ε)
      hL c (p n) (project (p n).fst) rfl
  · congr 1

set_option maxHeartbeats 800000 in
/-- The weak residual converges on each fixed test under strong curvature
convergence and weak convergence of phase derivatives and forcing. -/
theorem edp079_kelvin_voigt_induration_residual_tendsto
    {L ε : ℝ} (hL : 0 < L) (k d e c : ℝ)
    (p q : ℕ → EDP079ScaledPhysicalPhase hL) (f : ℕ → edp079P9SpatialLp L)
    (p₀ q₀ : EDP079ScaledPhysicalPhase hL) (f₀ : edp079P9SpatialLp L)
    (hp : Filter.Tendsto (fun n => (p n).fst) Filter.atTop (nhds p₀.fst))
    (hqfst : ∀ w : edp079H02CurvatureCompletion hL,
      Filter.Tendsto (fun n => ⟪(q n).fst, w⟫_ℝ) Filter.atTop (nhds ⟪q₀.fst, w⟫_ℝ))
    (hqsnd : ∀ y : edp079P9SpatialLp L,
      Filter.Tendsto (fun n => ⟪(q n).snd, y⟫_ℝ) Filter.atTop (nhds ⟪q₀.snd, y⟫_ℝ))
    (hf : ∀ y : edp079P9SpatialLp L,
      Filter.Tendsto (fun n => ⟪f n, y⟫_ℝ) Filter.atTop (nhds ⟪f₀, y⟫_ℝ))
    (w : edp079H02CurvatureCompletion hL) :
    Filter.Tendsto (fun n => edp079KelvinVoigtIndurationResidual (ε := ε)
      hL k d e c (p n) (q n) (f n) w) Filter.atTop
        (nhds (edp079KelvinVoigtIndurationResidual (ε := ε) hL k d e c p₀ q₀ f₀ w)) := by
  let : InnerProductSpace ℝ (edp079H02CurvatureCompletion hL) :=
    (edp079H02CurvatureCompletion hL).innerProductSpace
  let J := edp079H02CurvatureCompletionToValueLp hL
  let S := edp079H02CurvatureCompletionToSlopeLp hL
  let z : ℕ → edp079H02CurvatureCompletion hL := fun n => k⁻¹ • (q n).fst
  let z₀ : edp079H02CurvatureCompletion hL := k⁻¹ • q₀.fst
  have hzw (v : edp079H02CurvatureCompletion hL) :
      Filter.Tendsto (fun n => ⟪z n, v⟫_ℝ) Filter.atTop (nhds ⟪z₀, v⟫_ℝ) := by
    change Filter.Tendsto (fun n => ⟪k⁻¹ • (q n).fst, v⟫_ℝ) Filter.atTop
      (nhds ⟪k⁻¹ • q₀.fst, v⟫_ℝ)
    have h := (hqfst v).const_mul k⁻¹
    convert h using 1
    · funext n
      exact real_inner_smul_left (q n).fst v k⁻¹
    · congr 1
      exact real_inner_smul_left q₀.fst v k⁻¹
  have hpfirst : Filter.Tendsto (fun n => ⟪(p n).fst, w⟫_ℝ) Filter.atTop
      (nhds ⟪p₀.fst, w⟫_ℝ) :=
    (continuous_inner.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hp
  have hslope : Filter.Tendsto (fun n => ⟪S (z n), S w⟫_ℝ) Filter.atTop
      (nhds ⟪S z₀, S w⟫_ℝ) := by
    simpa only [S.adjoint_inner_right] using hzw (S.adjoint (S w))
  have hvalue : Filter.Tendsto (fun n => ⟪J (z n), J w⟫_ℝ) Filter.atTop
      (nhds ⟪J z₀, J w⟫_ℝ) := by
    simpa only [J.adjoint_inner_right] using hzw (J.adjoint (J w))
  have hforce := ((ContinuousLinearMap.apply ℝ ℝ)
      (edp079KelvinVoigtIndurationTest hL k w)).continuous.continuousAt.tendsto.comp
    (edp079_kelvin_voigt_induration_force_tendsto_of_curvature (ε := ε) hL c p p₀ hp)
  have hrhs := (hf (J w)).sub
    ((((hpfirst.const_mul k).add (hslope.const_mul d)).add
      (hvalue.const_mul e)).add hforce)
  have h := (hqsnd (J w)).sub hrhs
  simpa only [edp079_kelvin_voigt_induration_residual_apply, Function.comp_apply,
    ContinuousLinearMap.apply_apply, J, S, z, z₀]
    using h

/-- Weak convergence of the derivative and forcing, together with strong
curvature convergence, automatically bounds the weak residuals uniformly. -/
theorem edp079_kelvin_voigt_induration_residual_uniformly_bounded
    {L ε : ℝ} (hL : 0 < L) (k d e c : ℝ)
    (p q : ℕ → EDP079ScaledPhysicalPhase hL) (f : ℕ → edp079P9SpatialLp L)
    (p₀ q₀ : EDP079ScaledPhysicalPhase hL) (f₀ : edp079P9SpatialLp L)
    (hp : Filter.Tendsto (fun n => (p n).fst) Filter.atTop (nhds p₀.fst))
    (hqfst : ∀ w : edp079H02CurvatureCompletion hL,
      Filter.Tendsto (fun n => ⟪(q n).fst, w⟫_ℝ) Filter.atTop (nhds ⟪q₀.fst, w⟫_ℝ))
    (hqsnd : ∀ y : edp079P9SpatialLp L,
      Filter.Tendsto (fun n => ⟪(q n).snd, y⟫_ℝ) Filter.atTop (nhds ⟪q₀.snd, y⟫_ℝ))
    (hf : ∀ y : edp079P9SpatialLp L,
      Filter.Tendsto (fun n => ⟪f n, y⟫_ℝ) Filter.atTop (nhds ⟪f₀, y⟫_ℝ)) :
    ∃ B : ℝ, ∀ n, ‖edp079KelvinVoigtIndurationResidual (ε := ε) hL k d e c
      (p n) (q n) (f n)‖ ≤ B := by
  apply banach_steinhaus
  intro w
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp
    (Metric.isBounded_range_of_tendsto _ (edp079_kelvin_voigt_induration_residual_tendsto
      (ε := ε) hL k d e c p q f p₀ q₀ f₀ hp hqfst hqsnd hf w))
  exact ⟨B, Set.forall_mem_range.mp hB⟩

/-- The weak nonlinear graph is jointly closed in state, acceleration and
forcing for strong convergence. No separate spatial representative of the
induration force is required. -/
theorem edp079_kelvin_voigt_induration_graph_joint_closed
    {L ε : ℝ} (hL : 0 < L) {k : ℝ} (hk : k ≠ 0) (d e c : ℝ) :
    IsClosed {r : (EDP079ScaledPhysicalPhase hL × EDP079ScaledPhysicalPhase hL) ×
        edp079P9SpatialLp L |
      (r.1.1, r.1.2) ∈ edp079KelvinVoigtIndurationGraph (ε := ε) hL k d e c r.2} := by
  let P := EDP079ScaledPhysicalPhase hL
  let Q := (P × P) × edp079P9SpatialLp L
  let J := edp079H02CurvatureCompletionToValueLp hL
  let S := edp079H02CurvatureCompletionToSlopeLp hL
  let z : Q → edp079H02CurvatureCompletion hL := fun r => k⁻¹ • r.1.2.fst
  let C : Set Q := {r | r.1.1.snd = J (z r)} ∩
    ⋂ w : edp079H02CurvatureCompletion hL, {r |
      ⟪r.1.2.snd, J w⟫_ℝ =
        ⟪r.2, J w⟫_ℝ -
          (k * ⟪r.1.1.fst, w⟫_ℝ + d * ⟪S (z r), S w⟫_ℝ +
            e * ⟪J (z r), J w⟫_ℝ +
            edp079SpectralIndurationTestForce (ε := ε) hL c
              ((edp079SpectralSynthesis hL).symm r.1.1)
              (edp079KelvinVoigtIndurationTest hL k w))}
  have hfst : Continuous (fun r : Q => r.1.1.fst) :=
    (WithLp.fstL (p := 2) (𝕜 := ℝ)
      (α := edp079H02CurvatureCompletion hL) (β := edp079P9SpatialLp L)).continuous.comp
        (continuous_fst.comp continuous_fst)
  have hsnd : Continuous (fun r : Q => r.1.1.snd) :=
    (WithLp.sndL (p := 2) (𝕜 := ℝ)
      (α := edp079H02CurvatureCompletion hL) (β := edp079P9SpatialLp L)).continuous.comp
        (continuous_fst.comp continuous_fst)
  have hqfst : Continuous (fun r : Q => r.1.2.fst) :=
    (WithLp.fstL (p := 2) (𝕜 := ℝ)
      (α := edp079H02CurvatureCompletion hL) (β := edp079P9SpatialLp L)).continuous.comp
        (continuous_snd.comp continuous_fst)
  have hqsnd : Continuous (fun r : Q => r.1.2.snd) :=
    (WithLp.sndL (p := 2) (𝕜 := ℝ)
      (α := edp079H02CurvatureCompletion hL) (β := edp079P9SpatialLp L)).continuous.comp
        (continuous_snd.comp continuous_fst)
  have hz : Continuous z := by
    change Continuous (fun r : Q => k⁻¹ • r.1.2.fst)
    exact hqfst.const_smul k⁻¹
  have hc : IsClosed C := by
    apply IsClosed.inter (isClosed_eq hsnd (J.continuous.comp hz))
    apply isClosed_iInter
    intro w
    have hforce : Continuous (fun r : Q =>
        edp079SpectralIndurationTestForce (ε := ε) hL c
          ((edp079SpectralSynthesis hL).symm r.1.1)
          (edp079KelvinVoigtIndurationTest hL k w)) :=
      ((ContinuousLinearMap.apply ℝ ℝ) (edp079KelvinVoigtIndurationTest hL k w)).continuous.comp
        ((edp079_spectral_induration_force_locallyLipschitz (ε := ε) hL c).continuous.comp
          ((edp079SpectralSynthesis hL).symm.continuous.comp
            (continuous_fst.comp continuous_fst)))
    apply isClosed_eq (continuous_inner.comp (hqsnd.prodMk continuous_const))
    have hsum : Continuous (fun r : Q =>
        k * ⟪r.1.1.fst, w⟫_ℝ + d * ⟪S (z r), S w⟫_ℝ +
          e * ⟪J (z r), J w⟫_ℝ) :=
      (((continuous_inner.comp (hfst.prodMk continuous_const)).const_mul k).add
        ((continuous_inner.comp ((S.continuous.comp hz).prodMk continuous_const)).const_mul d)).add
        ((continuous_inner.comp ((J.continuous.comp hz).prodMk continuous_const)).const_mul e)
    exact (continuous_inner.comp (continuous_snd.prodMk continuous_const)).sub (hsum.add hforce)
  have heq : {r : Q |
      (r.1.1, r.1.2) ∈ edp079KelvinVoigtIndurationGraph (ε := ε) hL k d e c r.2} = C := by
    ext r
    constructor
    · rintro ⟨v, hv, hq, hf⟩
      have hvz : z r = v := by
        dsimp [z]
        rw [hq, smul_smul, inv_mul_cancel₀ hk, one_smul]
      refine ⟨?_, ?_⟩
      · change r.1.1.snd = J (z r)
        simpa only [hvz] using hv
      · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        intro w
        simpa only [hvz] using hf w
    · rintro ⟨hv, hf⟩
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hf
      refine ⟨z r, hv, ?_, hf⟩
      dsimp [z]
      rw [smul_smul, mul_inv_cancel₀ hk, one_smul]
  rw [heq]
  exact hc

/-- Strongly convergent graph approximations pass to the weak nonlinear
equation, including strongly convergent forcing. -/
theorem edp079_kelvin_voigt_induration_graph_of_strong_limits
    {L ε : ℝ} (hL : 0 < L) {k : ℝ} (hk : k ≠ 0) (d e c : ℝ)
    (p q : ℕ → EDP079ScaledPhysicalPhase hL) (f : ℕ → edp079P9SpatialLp L)
    (p₀ q₀ : EDP079ScaledPhysicalPhase hL) (f₀ : edp079P9SpatialLp L)
    (hp : Filter.Tendsto p Filter.atTop (nhds p₀))
    (hq : Filter.Tendsto q Filter.atTop (nhds q₀))
    (hf : Filter.Tendsto f Filter.atTop (nhds f₀))
    (hgraph : ∀ n, (p n, q n) ∈
      edp079KelvinVoigtIndurationGraph (ε := ε) hL k d e c (f n)) :
    (p₀, q₀) ∈ edp079KelvinVoigtIndurationGraph (ε := ε) hL k d e c f₀ := by
  have ht : Filter.Tendsto (fun n => ((p n, q n), f n)) Filter.atTop
      (nhds ((p₀, q₀), f₀)) := (hp.prodMk_nhds hq).prodMk_nhds hf
  have he : ∀ᶠ n in Filter.atTop, ((p n, q n), f n) ∈
      {r : (EDP079ScaledPhysicalPhase hL × EDP079ScaledPhysicalPhase hL) ×
          edp079P9SpatialLp L |
        (r.1.1, r.1.2) ∈ edp079KelvinVoigtIndurationGraph (ε := ε) hL k d e c r.2} :=
    Filter.Eventually.of_forall hgraph
  exact (edp079_kelvin_voigt_induration_graph_joint_closed (ε := ε) hL hk d e c).mem_of_tendsto
    ht he

set_option maxHeartbeats 800000 in
/-- The weak nonlinear graph is stable under vanishing tested residuals,
strong curvature convergence, and weak convergence of velocity, phase
derivatives and forcing. No separate `L²` nonlinear force is assumed. -/
theorem edp079_kelvin_voigt_induration_graph_of_vanishing_residual
    {L ε : ℝ} (hL : 0 < L) {k : ℝ} (hk : k ≠ 0) (d e c : ℝ)
    (p q : ℕ → EDP079ScaledPhysicalPhase hL) (f : ℕ → edp079P9SpatialLp L)
    (p₀ q₀ : EDP079ScaledPhysicalPhase hL) (f₀ : edp079P9SpatialLp L)
    (hp : Filter.Tendsto (fun n => (p n).fst) Filter.atTop (nhds p₀.fst))
    (hpvel : ∀ y : edp079P9SpatialLp L,
      Filter.Tendsto (fun n => ⟪(p n).snd, y⟫_ℝ) Filter.atTop (nhds ⟪p₀.snd, y⟫_ℝ))
    (hqfst : ∀ w : edp079H02CurvatureCompletion hL,
      Filter.Tendsto (fun n => ⟪(q n).fst, w⟫_ℝ) Filter.atTop (nhds ⟪q₀.fst, w⟫_ℝ))
    (hqsnd : ∀ y : edp079P9SpatialLp L,
      Filter.Tendsto (fun n => ⟪(q n).snd, y⟫_ℝ) Filter.atTop (nhds ⟪q₀.snd, y⟫_ℝ))
    (hf : ∀ y : edp079P9SpatialLp L,
      Filter.Tendsto (fun n => ⟪f n, y⟫_ℝ) Filter.atTop (nhds ⟪f₀, y⟫_ℝ))
    (hkin : ∀ n, (p n).snd = edp079H02CurvatureCompletionToValueLp hL
      (k⁻¹ • (q n).fst))
    (hres : ∀ w : edp079H02CurvatureCompletion hL,
      Filter.Tendsto (fun n =>
        ⟪(q n).snd, edp079H02CurvatureCompletionToValueLp hL w⟫_ℝ -
          (⟪f n, edp079H02CurvatureCompletionToValueLp hL w⟫_ℝ -
            (k * ⟪(p n).fst, w⟫_ℝ +
              d * ⟪edp079H02CurvatureCompletionToSlopeLp hL (k⁻¹ • (q n).fst),
                edp079H02CurvatureCompletionToSlopeLp hL w⟫_ℝ +
              e * ⟪edp079H02CurvatureCompletionToValueLp hL (k⁻¹ • (q n).fst),
                edp079H02CurvatureCompletionToValueLp hL w⟫_ℝ +
              edp079SpectralIndurationTestForce (ε := ε) hL c
                ((edp079SpectralSynthesis hL).symm (p n))
                (edp079KelvinVoigtIndurationTest hL k w))))
        Filter.atTop (nhds 0)) :
    (p₀, q₀) ∈ edp079KelvinVoigtIndurationGraph (ε := ε) hL k d e c f₀ := by
  let : InnerProductSpace ℝ (edp079H02CurvatureCompletion hL) :=
    (edp079H02CurvatureCompletion hL).innerProductSpace
  let J := edp079H02CurvatureCompletionToValueLp hL
  let z : ℕ → edp079H02CurvatureCompletion hL := fun n => k⁻¹ • (q n).fst
  let z₀ : edp079H02CurvatureCompletion hL := k⁻¹ • q₀.fst
  have hzw (w : edp079H02CurvatureCompletion hL) :
      Filter.Tendsto (fun n => ⟪z n, w⟫_ℝ) Filter.atTop (nhds ⟪z₀, w⟫_ℝ) := by
    change Filter.Tendsto (fun n => ⟪k⁻¹ • (q n).fst, w⟫_ℝ) Filter.atTop
      (nhds ⟪k⁻¹ • q₀.fst, w⟫_ℝ)
    have h := (hqfst w).const_mul k⁻¹
    convert h using 1
    · funext n
      exact real_inner_smul_left (q n).fst w k⁻¹
    · congr 1
      exact real_inner_smul_left q₀.fst w k⁻¹
  have hkin₀ : p₀.snd = J z₀ := by
    apply ext_inner_right ℝ
    intro y
    have hpval := hpvel y
    have hzval : Filter.Tendsto (fun n => ⟪J (z n), y⟫_ℝ) Filter.atTop
        (nhds ⟪J z₀, y⟫_ℝ) := by
      simpa only [J.adjoint_inner_right] using hzw (J.adjoint y)
    have heq : (fun n => ⟪(p n).snd, y⟫_ℝ) = (fun n => ⟪J (z n), y⟫_ℝ) := by
      funext n
      rw [hkin n]
    rw [heq] at hpval
    exact tendsto_nhds_unique hpval hzval
  refine ⟨z₀, hkin₀, ?_, ?_⟩
  · dsimp [z₀]
    rw [smul_smul, mul_inv_cancel₀ hk, one_smul]
  · intro w
    have hlim := edp079_kelvin_voigt_induration_residual_tendsto (ε := ε)
      hL k d e c p q f p₀ q₀ f₀ hp hqfst hqsnd hf w
    have hvanish : Filter.Tendsto (fun n => edp079KelvinVoigtIndurationResidual
        (ε := ε) hL k d e c (p n) (q n) (f n) w) Filter.atTop (nhds 0) := by
      simpa only [edp079_kelvin_voigt_induration_residual_apply] using hres w
    have hzero := tendsto_nhds_unique hlim hvanish
    rw [edp079_kelvin_voigt_induration_residual_apply] at hzero
    exact sub_eq_zero.mp hzero

/-- Exact graph elements are a special case of the vanishing-residual
passage under strong convergence of the state and weak convergence of
phase derivatives and forcing. -/
theorem edp079_kelvin_voigt_induration_graph_of_strong_weak_limits
    {L ε : ℝ} (hL : 0 < L) {k : ℝ} (hk : k ≠ 0) (d e c : ℝ)
    (p q : ℕ → EDP079ScaledPhysicalPhase hL) (f : ℕ → edp079P9SpatialLp L)
    (p₀ q₀ : EDP079ScaledPhysicalPhase hL) (f₀ : edp079P9SpatialLp L)
    (hp : Filter.Tendsto p Filter.atTop (nhds p₀))
    (hqfst : ∀ w : edp079H02CurvatureCompletion hL,
      Filter.Tendsto (fun n => ⟪(q n).fst, w⟫_ℝ) Filter.atTop (nhds ⟪q₀.fst, w⟫_ℝ))
    (hqsnd : ∀ y : edp079P9SpatialLp L,
      Filter.Tendsto (fun n => ⟪(q n).snd, y⟫_ℝ) Filter.atTop (nhds ⟪q₀.snd, y⟫_ℝ))
    (hf : ∀ y : edp079P9SpatialLp L,
      Filter.Tendsto (fun n => ⟪f n, y⟫_ℝ) Filter.atTop (nhds ⟪f₀, y⟫_ℝ))
    (hgraph : ∀ n, (p n, q n) ∈
      edp079KelvinVoigtIndurationGraph (ε := ε) hL k d e c (f n)) :
    (p₀, q₀) ∈ edp079KelvinVoigtIndurationGraph (ε := ε) hL k d e c f₀ := by
  have hpfst : Filter.Tendsto (fun n => (p n).fst) Filter.atTop (nhds p₀.fst) :=
    (WithLp.fstL (p := 2) (𝕜 := ℝ)
      (α := edp079H02CurvatureCompletion hL) (β := edp079P9SpatialLp L)).continuous.continuousAt.tendsto.comp hp
  have hpvel (y : edp079P9SpatialLp L) :
      Filter.Tendsto (fun n => ⟪(p n).snd, y⟫_ℝ) Filter.atTop (nhds ⟪p₀.snd, y⟫_ℝ) :=
    (continuous_inner.comp
      (((WithLp.sndL (p := 2) (𝕜 := ℝ)
        (α := edp079H02CurvatureCompletion hL) (β := edp079P9SpatialLp L)).continuous).prodMk
          continuous_const)).continuousAt.tendsto.comp hp
  apply edp079_kelvin_voigt_induration_graph_of_vanishing_residual
    hL hk d e c p q f p₀ q₀ f₀ hpfst hpvel hqfst hqsnd hf
  · intro n
    obtain ⟨v, hv, hq, _⟩ := hgraph n
    have hvz : k⁻¹ • (q n).fst = v := by
      rw [hq, smul_smul, inv_mul_cancel₀ hk, one_smul]
    simpa only [hvz] using hv
  · intro w
    have hzero (n : ℕ) :
        ⟪(q n).snd, edp079H02CurvatureCompletionToValueLp hL w⟫_ℝ -
          (⟪f n, edp079H02CurvatureCompletionToValueLp hL w⟫_ℝ -
            (k * ⟪(p n).fst, w⟫_ℝ +
              d * ⟪edp079H02CurvatureCompletionToSlopeLp hL (k⁻¹ • (q n).fst),
                edp079H02CurvatureCompletionToSlopeLp hL w⟫_ℝ +
              e * ⟪edp079H02CurvatureCompletionToValueLp hL (k⁻¹ • (q n).fst),
                edp079H02CurvatureCompletionToValueLp hL w⟫_ℝ +
              edp079SpectralIndurationTestForce (ε := ε) hL c
                ((edp079SpectralSynthesis hL).symm (p n))
                (edp079KelvinVoigtIndurationTest hL k w))) = 0 := by
      obtain ⟨v, _, hq, hh⟩ := hgraph n
      have hvz : k⁻¹ • (q n).fst = v := by
        rw [hq, smul_smul, inv_mul_cancel₀ hk, one_smul]
      rw [hvz, ← hh w, sub_self]
    simp_rw [hzero]
    exact tendsto_const_nhds

/-- Uniformly bounded residual functionals converge to zero on a fixed
test if they converge to zero on a strongly convergent sequence of tests. -/
theorem edp079_projected_residual_vanishes
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℕ → E →L[ℝ] ℝ) (B : ℝ) (hB : ∀ n, ‖R n‖ ≤ B)
    (w : E) (wApprox : ℕ → E)
    (hw : Filter.Tendsto wApprox Filter.atTop (nhds w))
    (hres : Filter.Tendsto (fun n => R n (wApprox n)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => R n w) Filter.atTop (nhds 0) := by
  have hdiff : Filter.Tendsto (fun n => w - wApprox n) Filter.atTop (nhds 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := w)).sub hw
  have hnorm : Filter.Tendsto (fun n => ‖w - wApprox n‖) Filter.atTop (nhds 0) := by
    simpa only [norm_zero] using hdiff.norm
  have hsmall : Filter.Tendsto (fun n => R n (w - wApprox n)) Filter.atTop (nhds 0) := by
    apply squeeze_zero_norm (fun n => ?_) (by simpa only [mul_zero] using hnorm.const_mul B)
    exact ((R n).le_opNorm (w - wApprox n)).trans
      (mul_le_mul_of_nonneg_right (hB n) (norm_nonneg _))
  have hsum := hsmall.add hres
  simpa only [map_sub, sub_add_cancel, zero_add] using hsum

/-- Projected weak equations pass to the full weak graph when their residuals
vanish asymptotically on tests approximating every clamped test. Uniform
boundedness of the residuals follows from the convergence hypotheses. -/
theorem edp079_kelvin_voigt_induration_graph_of_projected_residual
    {L ε : ℝ} (hL : 0 < L) {k : ℝ} (hk : k ≠ 0) (d e c : ℝ)
    (p q : ℕ → EDP079ScaledPhysicalPhase hL) (f : ℕ → edp079P9SpatialLp L)
    (p₀ q₀ : EDP079ScaledPhysicalPhase hL) (f₀ : edp079P9SpatialLp L)
    (hp : Filter.Tendsto (fun n => (p n).fst) Filter.atTop (nhds p₀.fst))
    (hpvel : ∀ y : edp079P9SpatialLp L,
      Filter.Tendsto (fun n => ⟪(p n).snd, y⟫_ℝ) Filter.atTop (nhds ⟪p₀.snd, y⟫_ℝ))
    (hqfst : ∀ w : edp079H02CurvatureCompletion hL,
      Filter.Tendsto (fun n => ⟪(q n).fst, w⟫_ℝ) Filter.atTop (nhds ⟪q₀.fst, w⟫_ℝ))
    (hqsnd : ∀ y : edp079P9SpatialLp L,
      Filter.Tendsto (fun n => ⟪(q n).snd, y⟫_ℝ) Filter.atTop (nhds ⟪q₀.snd, y⟫_ℝ))
    (hf : ∀ y : edp079P9SpatialLp L,
      Filter.Tendsto (fun n => ⟪f n, y⟫_ℝ) Filter.atTop (nhds ⟪f₀, y⟫_ℝ))
    (hkin : ∀ n, (p n).snd = edp079H02CurvatureCompletionToValueLp hL
      (k⁻¹ • (q n).fst))
    (hproj : ∀ w : edp079H02CurvatureCompletion hL,
      ∃ wApprox : ℕ → edp079H02CurvatureCompletion hL,
        Filter.Tendsto wApprox Filter.atTop (nhds w) ∧
        Filter.Tendsto (fun n => edp079KelvinVoigtIndurationResidual
          (ε := ε) hL k d e c (p n) (q n) (f n) (wApprox n))
          Filter.atTop (nhds 0)) :
    (p₀, q₀) ∈ edp079KelvinVoigtIndurationGraph (ε := ε) hL k d e c f₀ := by
  apply edp079_kelvin_voigt_induration_graph_of_vanishing_residual
    hL hk d e c p q f p₀ q₀ f₀ hp hpvel hqfst hqsnd hf hkin
  intro w
  obtain ⟨B, hB⟩ := edp079_kelvin_voigt_induration_residual_uniformly_bounded
    (ε := ε) hL k d e c p q f p₀ q₀ f₀ hp hqfst hqsnd hf
  obtain ⟨wApprox, hw, hr⟩ := hproj w
  have h := edp079_projected_residual_vanishes
    (fun n => edp079KelvinVoigtIndurationResidual (ε := ε) hL k d e c
      (p n) (q n) (f n)) B hB w wApprox hw hr
  simpa only [edp079_kelvin_voigt_induration_residual_apply] using h

/-- An exact modal projection passes to the full weak graph under strong
curvature convergence and the displayed weak convergences. The test
approximants are partial sums of the certified curvature Hilbert basis. -/
theorem edp079_kelvin_voigt_induration_graph_of_modal_projection
    {L ε : ℝ} (hL : 0 < L) {k : ℝ} (hk : k ≠ 0) (d e c : ℝ)
    (p q : ℕ → EDP079ScaledPhysicalPhase hL) (f : ℕ → edp079P9SpatialLp L)
    (p₀ q₀ : EDP079ScaledPhysicalPhase hL) (f₀ : edp079P9SpatialLp L)
    (hp : Filter.Tendsto (fun n => (p n).fst) Filter.atTop (nhds p₀.fst))
    (hpvel : ∀ y : edp079P9SpatialLp L,
      Filter.Tendsto (fun n => ⟪(p n).snd, y⟫_ℝ) Filter.atTop (nhds ⟪p₀.snd, y⟫_ℝ))
    (hqfst : ∀ w : edp079H02CurvatureCompletion hL,
      Filter.Tendsto (fun n => ⟪(q n).fst, w⟫_ℝ) Filter.atTop (nhds ⟪q₀.fst, w⟫_ℝ))
    (hqsnd : ∀ y : edp079P9SpatialLp L,
      Filter.Tendsto (fun n => ⟪(q n).snd, y⟫_ℝ) Filter.atTop (nhds ⟪q₀.snd, y⟫_ℝ))
    (hf : ∀ y : edp079P9SpatialLp L,
      Filter.Tendsto (fun n => ⟪f n, y⟫_ℝ) Filter.atTop (nhds ⟪f₀, y⟫_ℝ))
    (hkin : ∀ n, (p n).snd = edp079H02CurvatureCompletionToValueLp hL
      (k⁻¹ • (q n).fst))
    (hmodal : ∀ n i, i < n →
      edp079KelvinVoigtIndurationResidual (ε := ε) hL k d e c
        (p n) (q n) (f n) (edp079SpectralCurvatureBasis hL i) = 0) :
    (p₀, q₀) ∈ edp079KelvinVoigtIndurationGraph (ε := ε) hL k d e c f₀ := by
  apply edp079_kelvin_voigt_induration_graph_of_projected_residual
    hL hk d e c p q f p₀ q₀ f₀ hp hpvel hqfst hqsnd hf hkin
  intro w
  let b := edp079SpectralCurvatureBasis hL
  let wApprox : ℕ → edp079H02CurvatureCompletion hL := fun n =>
    ∑ i ∈ Finset.range n, b.repr w i • b i
  refine ⟨wApprox, (b.hasSum_repr w).tendsto_sum_nat, ?_⟩
  have hzero (n : ℕ) :
      edp079KelvinVoigtIndurationResidual (ε := ε) hL k d e c
        (p n) (q n) (f n) (wApprox n) = 0 := by
    dsimp [wApprox]
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    rw [map_smul, hmodal n i (Finset.mem_range.mp hi), smul_zero]
  simp_rw [hzero]
  exact tendsto_const_nhds

#print axioms edp079_kelvin_voigt_induration_graph_joint_closed
#print axioms edp079_kelvin_voigt_induration_graph_of_strong_limits
#print axioms edp079_kelvin_voigt_induration_graph_of_vanishing_residual
#print axioms edp079_kelvin_voigt_induration_graph_of_strong_weak_limits
#print axioms edp079_projected_residual_vanishes
#print axioms edp079_kelvin_voigt_induration_test_linear_apply
#print axioms edp079_kelvin_voigt_induration_residual_apply
#print axioms edp079_kelvin_voigt_induration_graph_iff_residual_zero
#print axioms edp079_kelvin_voigt_induration_force_eq_of_curvature_eq
#print axioms edp079_kelvin_voigt_induration_force_curvature_bound
#print axioms edp079_kelvin_voigt_induration_force_integral_bound
#print axioms edp079_kelvin_voigt_induration_force_integral_tendsto
#print axioms edp079_kelvin_voigt_induration_force_integral_tendsto_of_sq
#print axioms edp079_kelvin_voigt_normalized_curvature_slice
#print axioms edp079_kelvin_voigt_induration_force_integral_tendsto_of_P3
#print axioms edp079_kelvin_voigt_induration_force_tendsto_of_curvature
#print axioms edp079_kelvin_voigt_induration_residual_tendsto
#print axioms edp079_kelvin_voigt_induration_residual_uniformly_bounded
#print axioms edp079_kelvin_voigt_induration_graph_of_projected_residual
#print axioms edp079_kelvin_voigt_induration_graph_of_modal_projection

end EDP079

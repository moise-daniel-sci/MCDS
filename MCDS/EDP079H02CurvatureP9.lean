module

public import MCDS.EDP079ConcreteBiharmonicP9
public import MCDS.EDP079GalerkinCompactness
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

@[expose] public section

open Filter MeasureTheory Topology
open scoped BoundedContinuousFunction ContDiff InnerProductSpace Real

namespace EDP079

variable {L : ℝ}

local instance : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩

/-- Curvature of a regular clamped test, represented in the spatial `L²` space. -/
theorem edp079H02CurvatureMemLp (hL : 0 < L)
    (φ : EDP079RegularClampedTest L) :
    MemLp φ.phixx 2 (edp079P4SpaceMeasure L) :=
  edp079P4_interval_memLp
    (by simpa only [Set.uIcc_of_le hL.le] using φ.phixx_continuousOn) 2

/-- The curvature-coordinate image used to complete regular clamped tests. -/
noncomputable def edp079H02CurvatureLp (hL : 0 < L)
    (φ : EDP079RegularClampedTest L) :
    Lp ℝ 2 (edp079P4SpaceMeasure L) :=
  (edp079H02CurvatureMemLp hL φ).toLp φ.phixx

/-- The curvature core of the clamped test space, embedded in spatial `L²`. -/
noncomputable def edp079H02CurvatureCore (hL : 0 < L) :
    Submodule ℝ (Lp ℝ 2 (edp079P4SpaceMeasure L)) :=
  Submodule.span ℝ (Set.range (edp079H02CurvatureLp hL))

/-- Curvature-norm completion of regular clamped tests. This is the closed
    curvature image; identifying it with the usual trace-defined `H²₀` remains
    a separate functional-analytic theorem. -/
noncomputable def edp079H02CurvatureCompletion (hL : 0 < L) :=
  (edp079H02CurvatureCore hL).topologicalClosure

/-- The curvature completion is complete as a closed subspace of spatial `L²`. -/
theorem edp079H02_curvatureCompletion_complete (hL : 0 < L) :
    CompleteSpace (edp079H02CurvatureCompletion hL) := by
  have hclosed :
      IsClosed ((edp079H02CurvatureCore hL).topologicalClosure :
        Set (Lp ℝ 2 (edp079P4SpaceMeasure L))) :=
    (edp079H02CurvatureCore hL).isClosed_topologicalClosure
  exact hclosed.completeSpace_coe

local instance edp079H02CurvatureCompletion_completeSpace (hL : 0 < L) :
    CompleteSpace (edp079H02CurvatureCompletion hL) :=
  edp079H02_curvatureCompletion_complete hL

/-- The clamped Poincaré estimate in squared-integral form. -/
private theorem edp079H02_poincare_integral_sq
    {L : ℝ} (hL : 0 ≤ L) {f f' : ℝ → ℝ} {E : ℝ}
    (hcont : ContinuousOn f (Set.Icc 0 L))
    (hderivCont : ContinuousOn f' (Set.Icc 0 L))
    (hderiv : ∀ x ∈ Set.Ioo 0 L, HasDerivAt f (f' x) x)
    (hEnergy : (∫ y : ℝ in 0..L, (f' y) ^ 2) ≤ E)
    (htrace : f 0 = 0) :
    (∫ x : ℝ in 0..L, (f x) ^ 2) ≤ L ^ 2 * E := by
  have hE_nonneg : 0 ≤ E :=
    le_trans (intervalIntegral.integral_nonneg hL (fun y _ => sq_nonneg (f' y))) hEnergy
  have hcontu : ContinuousOn f (Set.uIcc 0 L) := by
    simpa only [Set.uIcc_of_le hL] using hcont
  have hfInt :
      IntervalIntegrable (fun x : ℝ => (f x) ^ 2) MeasureTheory.volume 0 L :=
    (hcontu.pow 2).intervalIntegrable
  have hconstInt :
      IntervalIntegrable (fun _ : ℝ => (Real.sqrt (L * E)) ^ 2)
        MeasureTheory.volume 0 L :=
    intervalIntegrable_const
  have hpoint : ∀ x ∈ Set.Icc 0 L,
      (f x) ^ 2 ≤ (Real.sqrt (L * E)) ^ 2 := by
    intro x hx
    have hfx := edp079_clamped_poincare_pointwise_L2
      f f' E hL hcont hderivCont hderiv hEnergy htrace x hx
    have hprod := mul_le_mul hfx hfx (abs_nonneg _) (Real.sqrt_nonneg _)
    nlinarith [sq_abs (f x), hprod]
  calc
    (∫ x : ℝ in 0..L, (f x) ^ 2) ≤
        ∫ x : ℝ in 0..L, (Real.sqrt (L * E)) ^ 2 :=
      intervalIntegral.integral_mono_on hL hfInt hconstInt hpoint
    _ = L * (Real.sqrt (L * E)) ^ 2 := by
      simp [intervalIntegral.integral_const]
    _ = L ^ 2 * E := by
      rw [Real.sq_sqrt (mul_nonneg hL hE_nonneg)]
      ring

/-- Curvature controls both lower-order Sobolev terms on the clamped interval.
    In particular, the curvature seminorm is coercive on regular clamped tests. -/
theorem edp079H02_regular_test_curvature_controls_lower_orders
    (hL : 0 < L) (φ : EDP079RegularClampedTest L) :
    (∫ x : ℝ in 0..L, (φ.phix x) ^ 2) ≤
        L ^ 2 * (∫ x : ℝ in 0..L, (φ.phixx x) ^ 2) ∧
      (∫ x : ℝ in 0..L, (φ.phi x) ^ 2) ≤
        L ^ 4 * (∫ x : ℝ in 0..L, (φ.phixx x) ^ 2) := by
  have hφ_cont : ContinuousOn φ.phi (Set.Icc 0 L) := by
    simpa only [Set.uIcc_of_le hL.le] using φ.phi_continuousOn
  have hφx_cont : ContinuousOn φ.phix (Set.Icc 0 L) := by
    simpa only [Set.uIcc_of_le hL.le] using φ.phix_continuousOn
  have hφxx_cont : ContinuousOn φ.phixx (Set.Icc 0 L) := by
    simpa only [Set.uIcc_of_le hL.le] using φ.phixx_continuousOn
  have hslope := edp079H02_poincare_integral_sq hL.le hφx_cont hφxx_cont
    (fun x hx => φ.hasDerivAt_phix x) le_rfl φ.phix_zero_left
  have hvalue := edp079H02_poincare_integral_sq hL.le hφ_cont hφx_cont
    (fun x hx => φ.hasDerivAt_phi x) hslope φ.phi_zero_left
  constructor
  · exact hslope
  · calc
      (∫ x : ℝ in 0..L, (φ.phi x) ^ 2) ≤
          L ^ 2 * (L ^ 2 * (∫ x : ℝ in 0..L, (φ.phixx x) ^ 2)) := hvalue
      _ = L ^ 4 * (∫ x : ℝ in 0..L, (φ.phixx x) ^ 2) := by ring

/-- A curvature error controls the displacement and slope uniformly on the
    interval, including both clamped traces. -/
theorem edp079H02_curvature_error_controls_uniform_C1
    (hL : 0 < L) (φ ψ : EDP079RegularClampedTest L)
    (x : ℝ) (hx : x ∈ Set.Icc 0 L) :
    |φ.phix x - ψ.phix x| ≤
        Real.sqrt (L * (∫ y : ℝ in 0..L, (φ.phixx y - ψ.phixx y) ^ 2)) ∧
      |φ.phi x - ψ.phi x| ≤
        Real.sqrt (L ^ 3 * (∫ y : ℝ in 0..L, (φ.phixx y - ψ.phixx y) ^ 2)) := by
  have hφx_cont : ContinuousOn φ.phix (Set.Icc 0 L) := by
    simpa only [Set.uIcc_of_le hL.le] using φ.phix_continuousOn
  have hψx_cont : ContinuousOn ψ.phix (Set.Icc 0 L) := by
    simpa only [Set.uIcc_of_le hL.le] using ψ.phix_continuousOn
  have hφxx_cont : ContinuousOn φ.phixx (Set.Icc 0 L) := by
    simpa only [Set.uIcc_of_le hL.le] using φ.phixx_continuousOn
  have hψxx_cont : ContinuousOn ψ.phixx (Set.Icc 0 L) := by
    simpa only [Set.uIcc_of_le hL.le] using ψ.phixx_continuousOn
  have hcurv_cont :
      ContinuousOn (fun y : ℝ => φ.phixx y - ψ.phixx y) (Set.Icc 0 L) :=
    hφxx_cont.sub hψxx_cont
  have hslope_cont :
      ContinuousOn (fun y : ℝ => φ.phix y - ψ.phix y) (Set.Icc 0 L) :=
    hφx_cont.sub hψx_cont
  have hcurv_energy :
      (∫ y : ℝ in 0..L, ((φ.phixx y - ψ.phixx y)) ^ 2) ≤
        ∫ y : ℝ in 0..L, ((φ.phixx y - ψ.phixx y)) ^ 2 := le_rfl
  have hslope_energy := edp079H02_poincare_integral_sq hL.le hslope_cont
    hcurv_cont
    (fun y hy => (φ.hasDerivAt_phix y).sub (ψ.hasDerivAt_phix y))
    hcurv_energy (by simp [EDP079RegularClampedTest.phix_zero_left])
  have hcurv_bound := edp079_clamped_poincare_pointwise_L2
    (fun y : ℝ => φ.phix y - ψ.phix y)
    (fun y : ℝ => φ.phixx y - ψ.phixx y)
    (∫ y : ℝ in 0..L, (φ.phixx y - ψ.phixx y) ^ 2)
    hL.le hslope_cont hcurv_cont
    (fun y hy => (φ.hasDerivAt_phix y).sub (ψ.hasDerivAt_phix y))
    hcurv_energy (by simp [EDP079RegularClampedTest.phix_zero_left]) x hx
  have hφ_cont : ContinuousOn φ.phi (Set.Icc 0 L) := by
    simpa only [Set.uIcc_of_le hL.le] using φ.phi_continuousOn
  have hψ_cont : ContinuousOn ψ.phi (Set.Icc 0 L) := by
    simpa only [Set.uIcc_of_le hL.le] using ψ.phi_continuousOn
  have hvalue_cont :
      ContinuousOn (fun y : ℝ => φ.phi y - ψ.phi y) (Set.Icc 0 L) :=
    hφ_cont.sub hψ_cont
  have hvalue_bound := edp079_clamped_poincare_pointwise_L2
    (fun y : ℝ => φ.phi y - ψ.phi y)
    (fun y : ℝ => φ.phix y - ψ.phix y)
    (L ^ 2 * (∫ y : ℝ in 0..L, (φ.phixx y - ψ.phixx y) ^ 2))
    hL.le hvalue_cont hslope_cont
    (fun y hy => (φ.hasDerivAt_phi y).sub (ψ.hasDerivAt_phi y))
    hslope_energy (by simp [EDP079RegularClampedTest.phi_zero_left]) x hx
  constructor
  · exact hcurv_bound
  · have hrad :
        L * (L ^ 2 * (∫ y : ℝ in 0..L,
          (φ.phixx y - ψ.phixx y) ^ 2)) =
          L ^ 3 * (∫ y : ℝ in 0..L,
            (φ.phixx y - ψ.phixx y) ^ 2) := by ring
    simpa only [hrad] using hvalue_bound

/-- The spatial `L²` distance of curvature coordinates is the curvature
    error integral on the interval. -/
theorem edp079H02_curvature_distance_sq_eq
    (hL : 0 < L) (φ ψ : EDP079RegularClampedTest L) :
    dist (edp079H02CurvatureLp hL φ) (edp079H02CurvatureLp hL ψ) ^ 2 =
      ∫ y : ℝ in 0..L, (φ.phixx y - ψ.phixx y) ^ 2 := by
  have hφ := edp079H02CurvatureMemLp hL φ
  have hψ := edp079H02CurvatureMemLp hL ψ
  rw [dist_eq_norm]
  change ‖hφ.toLp φ.phixx - hψ.toLp ψ.phixx‖ ^ 2 = _
  rw [← MemLp.toLp_sub hφ hψ, edp079_memLp_norm_sq_integral]
  simp only [edp079P4SpaceMeasure, intervalIntegral.integral_of_le hL.le,
    ← integral_Icc_eq_integral_Ioc, Pi.sub_apply]

private def edp079H02AddRegularTests {L : ℝ}
    (φ ψ : EDP079RegularClampedTest L) : EDP079RegularClampedTest L where
  phi x := φ.phi x + ψ.phi x
  phix x := φ.phix x + ψ.phix x
  phixx x := φ.phixx x + ψ.phixx x
  phi_continuousOn := φ.phi_continuousOn.add ψ.phi_continuousOn
  phix_continuousOn := φ.phix_continuousOn.add ψ.phix_continuousOn
  phixx_continuousOn := φ.phixx_continuousOn.add ψ.phixx_continuousOn
  hasDerivAt_phi x := (φ.hasDerivAt_phi x).add (ψ.hasDerivAt_phi x)
  hasDerivAt_phix x := (φ.hasDerivAt_phix x).add (ψ.hasDerivAt_phix x)
  phi_zero_left := by simp [EDP079RegularClampedTest.phi_zero_left]
  phi_zero_right := by simp [EDP079RegularClampedTest.phi_zero_right]
  phix_zero_left := by simp [EDP079RegularClampedTest.phix_zero_left]
  phix_zero_right := by simp [EDP079RegularClampedTest.phix_zero_right]

private def edp079H02SmulRegularTest {L : ℝ}
    (c : ℝ) (φ : EDP079RegularClampedTest L) : EDP079RegularClampedTest L where
  phi x := c * φ.phi x
  phix x := c * φ.phix x
  phixx x := c * φ.phixx x
  phi_continuousOn := φ.phi_continuousOn.const_mul c
  phix_continuousOn := φ.phix_continuousOn.const_mul c
  phixx_continuousOn := φ.phixx_continuousOn.const_mul c
  hasDerivAt_phi x := (φ.hasDerivAt_phi x).const_mul c
  hasDerivAt_phix x := (φ.hasDerivAt_phix x).const_mul c
  phi_zero_left := by simp [EDP079RegularClampedTest.phi_zero_left]
  phi_zero_right := by simp [EDP079RegularClampedTest.phi_zero_right]
  phix_zero_left := by simp [EDP079RegularClampedTest.phix_zero_left]
  phix_zero_right := by simp [EDP079RegularClampedTest.phix_zero_right]

private theorem edp079H02_curvatureLp_add (hL : 0 < L)
    (φ ψ : EDP079RegularClampedTest L) :
    edp079H02CurvatureLp hL (edp079H02AddRegularTests φ ψ) =
      edp079H02CurvatureLp hL φ + edp079H02CurvatureLp hL ψ := by
  apply Lp.ext
  filter_upwards [(edp079H02CurvatureMemLp hL (edp079H02AddRegularTests φ ψ)).coeFn_toLp,
    (edp079H02CurvatureMemLp hL φ).coeFn_toLp,
    (edp079H02CurvatureMemLp hL ψ).coeFn_toLp,
  Lp.coeFn_add ((edp079H02CurvatureMemLp hL φ).toLp φ.phixx)
    ((edp079H02CurvatureMemLp hL ψ).toLp ψ.phixx)] with x hx hφ hψ hadd
  change ((edp079H02CurvatureMemLp hL (edp079H02AddRegularTests φ ψ)).toLp
      (edp079H02AddRegularTests φ ψ).phixx) x =
    ((edp079H02CurvatureMemLp hL φ).toLp φ.phixx +
      (edp079H02CurvatureMemLp hL ψ).toLp ψ.phixx) x
  rw [hx, hadd]
  simp only [Pi.add_apply, hφ, hψ, edp079H02AddRegularTests]

private theorem edp079H02_curvatureLp_smul (hL : 0 < L)
    (c : ℝ) (φ : EDP079RegularClampedTest L) :
    edp079H02CurvatureLp hL (edp079H02SmulRegularTest c φ) =
      c • edp079H02CurvatureLp hL φ := by
  apply Lp.ext
  filter_upwards [(edp079H02CurvatureMemLp hL (edp079H02SmulRegularTest c φ)).coeFn_toLp,
    (edp079H02CurvatureMemLp hL φ).coeFn_toLp,
  Lp.coeFn_smul c ((edp079H02CurvatureMemLp hL φ).toLp φ.phixx)] with x hx hφ hsmul
  change ((edp079H02CurvatureMemLp hL (edp079H02SmulRegularTest c φ)).toLp
      (edp079H02SmulRegularTest c φ).phixx) x =
    (c • (edp079H02CurvatureMemLp hL φ).toLp φ.phixx) x
  rw [hx, hsmul]
  simp only [Pi.smul_apply, smul_eq_mul, hφ, edp079H02SmulRegularTest]

/-- Every element of the curvature core is the curvature of one regular test;
    finite linear combinations do not enlarge the core. -/
theorem edp079H02_curvatureCore_mem_iff
    (hL : 0 < L) (v : Lp ℝ 2 (edp079P4SpaceMeasure L)) :
    v ∈ edp079H02CurvatureCore hL ↔
      ∃ φ : EDP079RegularClampedTest L, edp079H02CurvatureLp hL φ = v := by
  constructor
  · intro hv
    refine Submodule.span_induction
      (p := fun v _ => ∃ φ : EDP079RegularClampedTest L,
        edp079H02CurvatureLp hL φ = v)
      ?_ ?_ ?_ ?_ hv
    · rintro w ⟨φ, rfl⟩
      exact ⟨φ, rfl⟩
    · refine ⟨edp079ZeroRegularClampedTest L, ?_⟩
      apply Lp.ext
      filter_upwards [(edp079H02CurvatureMemLp hL
        (edp079ZeroRegularClampedTest L)).coeFn_toLp,
        Lp.coeFn_zero ℝ 2 (edp079P4SpaceMeasure L)] with x hx hz
      change (edp079H02CurvatureMemLp hL
        (edp079ZeroRegularClampedTest L)).toLp
          (edp079ZeroRegularClampedTest L).phixx x =
        (0 : Lp ℝ 2 (edp079P4SpaceMeasure L)) x
      rw [hx, hz]
      simp [edp079ZeroRegularClampedTest]
    · intro x y hx hy ⟨φ, hφ⟩ ⟨ψ, hψ⟩
      refine ⟨edp079H02AddRegularTests φ ψ, ?_⟩
      rw [edp079H02_curvatureLp_add, hφ, hψ]
    · intro c x hx ⟨φ, hφ⟩
      refine ⟨edp079H02SmulRegularTest c φ, ?_⟩
      rw [edp079H02_curvatureLp_smul, hφ]
  · rintro ⟨φ, rfl⟩
    exact Submodule.subset_span ⟨φ, rfl⟩

/-- The continuous displacement representative of a regular clamped test. -/
noncomputable def edp079H02ValueContinuousMap (hL : 0 < L)
    (φ : EDP079RegularClampedTest L) :
    ContinuousMap (Set.Icc (0 : ℝ) L) ℝ :=
  ⟨fun x => φ.phi x,
    (show ContinuousOn φ.phi (Set.Icc 0 L) from by
      simpa only [Set.uIcc_of_le hL.le] using φ.phi_continuousOn).domRestrict⟩

/-- The continuous slope representative of a regular clamped test. -/
noncomputable def edp079H02SlopeContinuousMap (hL : 0 < L)
    (φ : EDP079RegularClampedTest L) :
    ContinuousMap (Set.Icc (0 : ℝ) L) ℝ :=
  ⟨fun x => φ.phix x,
    (show ContinuousOn φ.phix (Set.Icc 0 L) from by
      simpa only [Set.uIcc_of_le hL.le] using φ.phix_continuousOn).domRestrict⟩

/-- Extend a continuous representative on the physical interval by clamping
    its argument to the interval. -/
noncomputable def edp079H02ExtendContinuousMap (hL : 0 < L)
    (f : ContinuousMap (Set.Icc (0 : ℝ) L) ℝ) : ContinuousMap ℝ ℝ :=
  f.comp ⟨Set.projIcc 0 L hL.le, continuous_projIcc⟩

noncomputable def edp079H02IntervalIndicatorLp
    (_hL : 0 < L) (a b : ℝ) : Lp ℝ 2 (edp079P4SpaceMeasure L) := by
  let χ : ℝ → ℝ := (Set.Icc a b).indicator (fun _ => 1)
  have hχ : MemLp χ 2 (edp079P4SpaceMeasure L) := by
    exact MemLp.indicator measurableSet_Icc.nullMeasurableSet
      (memLp_const (μ := edp079P4SpaceMeasure L) (p := (2 : ENNReal)) (1 : ℝ))
  exact hχ.toLp χ

theorem edp079H02_inner_eq_intervalIntegral
    (hL : 0 < L) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L)
    {f : ℝ → ℝ} (hf : MemLp f 2 (edp079P4SpaceMeasure L)) :
    ⟪hf.toLp f, (edp079H02IntervalIndicatorLp hL a b)⟫_ℝ =
      ∫ y in a..b, f y := by
  let χ : ℝ → ℝ := (Set.Icc a b).indicator (fun _ => 1)
  have hχ : MemLp χ 2 (edp079P4SpaceMeasure L) := by
    exact MemLp.indicator measurableSet_Icc.nullMeasurableSet
      (memLp_const (μ := edp079P4SpaceMeasure L) (p := (2 : ENNReal)) (1 : ℝ))
  have hpair :
      ⟪hf.toLp f, hχ.toLp χ⟫_ℝ =
        ∫ y, f y * χ y ∂(edp079P4SpaceMeasure L) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hχ.coeFn_toLp] with y hy hχy
    rw [Real.inner_apply, hy, hχy]
  have hmul :
      (fun y : ℝ => f y * χ y) = (Set.Icc a b).indicator f := by
    funext y
    by_cases hy : y ∈ Set.Icc a b <;> simp [χ, hy]
  rw [show edp079H02IntervalIndicatorLp hL a b = hχ.toLp χ by rfl, hpair, hmul,
    integral_indicator measurableSet_Icc, edp079P4SpaceMeasure,
    Measure.restrict_restrict_of_subset (Set.Icc_subset_Icc ha hb),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]

theorem edp079H02_Lp_inner_eq_intervalIntegral
    (hL : 0 < L) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (edp079P4SpaceMeasure L))
    (hg : MemLp g 2 (edp079P4SpaceMeasure L)) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ =
      ∫ x in (0 : ℝ)..L, f x * g x := by
  have hpair :
      ⟪hf.toLp f, hg.toLp g⟫_ℝ =
        ∫ x, f x * g x ∂(edp079P4SpaceMeasure L) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    rw [Real.inner_apply, hfx, hgx]
  rw [hpair, edp079P4SpaceMeasure, intervalIntegral.integral_of_le hL.le,
    ← integral_Icc_eq_integral_Ioc]

private theorem edp079H02_intervalIndicator_norm_sq
    (hL : 0 < L) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) :
    ‖edp079H02IntervalIndicatorLp hL a b‖ ^ 2 = b - a := by
  let χ : ℝ → ℝ := (Set.Icc a b).indicator (fun _ => 1)
  have hχ : MemLp χ 2 (edp079P4SpaceMeasure L) := by
    exact MemLp.indicator measurableSet_Icc.nullMeasurableSet
      (memLp_const (μ := edp079P4SpaceMeasure L) (p := (2 : ENNReal)) (1 : ℝ))
  have hsquare : (fun x : ℝ => χ x ^ 2) = (Set.Icc a b).indicator (fun _ => 1) := by
    funext x
    by_cases hx : x ∈ Set.Icc a b <;> simp [χ, hx]
  rw [show edp079H02IntervalIndicatorLp hL a b = hχ.toLp χ by rfl,
    edp079_memLp_norm_sq_integral hχ, hsquare, integral_indicator measurableSet_Icc,
    edp079P4SpaceMeasure,
    Measure.restrict_restrict_of_subset (Set.Icc_subset_Icc ha hb),
    setIntegral_const]
  simp [Real.volume_real_Icc_of_le hab]

/-- Uniform displacement distance is bounded by the curvature distance. -/
private theorem edp079H02_value_continuousMap_dist_bound
    (hL : 0 < L) (φ ψ : EDP079RegularClampedTest L) :
    ‖edp079H02ValueContinuousMap hL φ -
      edp079H02ValueContinuousMap hL ψ‖ ≤
      Real.sqrt (L ^ 3) * dist
        (edp079H02CurvatureLp hL φ) (edp079H02CurvatureLp hL ψ) := by
  apply (edp079H02ValueContinuousMap hL φ -
    edp079H02ValueContinuousMap hL ψ).norm_le
      (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg) |>.mpr
  intro x
  rw [Real.norm_eq_abs]
  have hbound := (edp079H02_curvature_error_controls_uniform_C1
    hL φ ψ x.1 x.2).2
  have hrad :
      Real.sqrt (L ^ 3 *
        (∫ y : ℝ in 0..L, (φ.phixx y - ψ.phixx y) ^ 2)) =
        Real.sqrt (L ^ 3) * dist
          (edp079H02CurvatureLp hL φ) (edp079H02CurvatureLp hL ψ) := by
    rw [Real.sqrt_mul (pow_nonneg hL.le 3),
      ← edp079H02_curvature_distance_sq_eq hL φ ψ,
      Real.sqrt_sq (show 0 ≤ dist
        (edp079H02CurvatureLp hL φ) (edp079H02CurvatureLp hL ψ) from dist_nonneg)]
  change |φ.phi x - ψ.phi x| ≤ _
  rw [← hrad]
  exact hbound

/-- Uniform slope distance is bounded by the curvature distance. -/
theorem edp079H02_slope_continuousMap_dist_bound
    (hL : 0 < L) (φ ψ : EDP079RegularClampedTest L) :
    ‖edp079H02SlopeContinuousMap hL φ -
      edp079H02SlopeContinuousMap hL ψ‖ ≤
      Real.sqrt L * dist
        (edp079H02CurvatureLp hL φ) (edp079H02CurvatureLp hL ψ) := by
  apply (edp079H02SlopeContinuousMap hL φ -
    edp079H02SlopeContinuousMap hL ψ).norm_le
      (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg) |>.mpr
  intro x
  rw [Real.norm_eq_abs]
  have hbound := (edp079H02_curvature_error_controls_uniform_C1
    hL φ ψ x.1 x.2).1
  have hrad :
      Real.sqrt (L *
        (∫ y : ℝ in 0..L, (φ.phixx y - ψ.phixx y) ^ 2)) =
        Real.sqrt L * dist
          (edp079H02CurvatureLp hL φ) (edp079H02CurvatureLp hL ψ) := by
    rw [Real.sqrt_mul hL.le,
      ← edp079H02_curvature_distance_sq_eq hL φ ψ,
      Real.sqrt_sq (show 0 ≤ dist
        (edp079H02CurvatureLp hL φ) (edp079H02CurvatureLp hL ψ) from dist_nonneg)]
  change |φ.phix x - ψ.phix x| ≤ _
  rw [← hrad]
  exact hbound

/-- A curvature-Cauchy sequence of regular tests converges uniformly together
    with its slopes, and the four clamped traces pass to the limits. -/
theorem edp079H02_regular_cauchy_has_uniform_C1_limits
    (hL : 0 < L) {φ : ℕ → EDP079RegularClampedTest L}
    (hcurv : CauchySeq (fun n => edp079H02CurvatureLp hL (φ n))) :
    ∃ u v : ContinuousMap (Set.Icc (0 : ℝ) L) ℝ,
      Tendsto (fun n => edp079H02ValueContinuousMap hL (φ n))
          atTop (𝓝 u) ∧
        Tendsto (fun n => edp079H02SlopeContinuousMap hL (φ n))
          atTop (𝓝 v) ∧
        u ⟨0, le_rfl, hL.le⟩ = 0 ∧ u ⟨L, hL.le, le_rfl⟩ = 0 ∧
        v ⟨0, le_rfl, hL.le⟩ = 0 ∧ v ⟨L, hL.le, le_rfl⟩ = 0 := by
  let _ : CompactSpace (Set.Icc (0 : ℝ) L) :=
    isCompact_iff_compactSpace.1 isCompact_Icc
  have hrootValue : 0 < Real.sqrt (L ^ 3) :=
    Real.sqrt_pos.2 (pow_pos hL 3)
  have hrootSlope : 0 < Real.sqrt L := Real.sqrt_pos.2 hL
  have hvalue_cauchy :
      CauchySeq (fun n => edp079H02ValueContinuousMap hL (φ n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hcurv)
      (ε / Real.sqrt (L ^ 3)) (div_pos hε hrootValue)
    refine ⟨N, ?_⟩
    intro n hn m hm
    rw [dist_eq_norm]
    calc
      ‖edp079H02ValueContinuousMap hL (φ n) -
        edp079H02ValueContinuousMap hL (φ m)‖ ≤
          Real.sqrt (L ^ 3) * dist
            (edp079H02CurvatureLp hL (φ n))
            (edp079H02CurvatureLp hL (φ m)) :=
        edp079H02_value_continuousMap_dist_bound hL (φ n) (φ m)
      _ < Real.sqrt (L ^ 3) * (ε / Real.sqrt (L ^ 3)) :=
        mul_lt_mul_of_pos_left (hN n hn m hm) hrootValue
      _ = ε := by field_simp
  have hslope_cauchy :
      CauchySeq (fun n => edp079H02SlopeContinuousMap hL (φ n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hcurv)
      (ε / Real.sqrt L) (div_pos hε hrootSlope)
    refine ⟨N, ?_⟩
    intro n hn m hm
    rw [dist_eq_norm]
    calc
      ‖edp079H02SlopeContinuousMap hL (φ n) -
        edp079H02SlopeContinuousMap hL (φ m)‖ ≤
          Real.sqrt L * dist
            (edp079H02CurvatureLp hL (φ n))
            (edp079H02CurvatureLp hL (φ m)) :=
        edp079H02_slope_continuousMap_dist_bound hL (φ n) (φ m)
      _ < Real.sqrt L * (ε / Real.sqrt L) :=
        mul_lt_mul_of_pos_left (hN n hn m hm) hrootSlope
      _ = ε := by field_simp
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hvalue_cauchy
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hslope_cauchy
  let x₀ : Set.Icc (0 : ℝ) L := ⟨0, le_rfl, hL.le⟩
  let xL : Set.Icc (0 : ℝ) L := ⟨L, hL.le, le_rfl⟩
  have hu₀_eval :
      Tendsto (fun n => edp079H02ValueContinuousMap hL (φ n) x₀)
        atTop (𝓝 (u x₀)) :=
    (continuous_eval_const x₀).tendsto u |>.comp hu
  have huL_eval :
      Tendsto (fun n => edp079H02ValueContinuousMap hL (φ n) xL)
        atTop (𝓝 (u xL)) :=
    (continuous_eval_const xL).tendsto u |>.comp hu
  have hv₀_eval :
      Tendsto (fun n => edp079H02SlopeContinuousMap hL (φ n) x₀)
        atTop (𝓝 (v x₀)) :=
    (continuous_eval_const x₀).tendsto v |>.comp hv
  have hvL_eval :
      Tendsto (fun n => edp079H02SlopeContinuousMap hL (φ n) xL)
        atTop (𝓝 (v xL)) :=
    (continuous_eval_const xL).tendsto v |>.comp hv
  have hu₀_const :
      Tendsto (fun n => edp079H02ValueContinuousMap hL (φ n) x₀)
        atTop (𝓝 0) := by
    have heq : (fun n => edp079H02ValueContinuousMap hL (φ n) x₀) =
        fun _ => (0 : ℝ) := by
      funext n
      change (φ n).phi 0 = 0
      exact (φ n).phi_zero_left
    rw [heq]
    exact tendsto_const_nhds
  have huL_const :
      Tendsto (fun n => edp079H02ValueContinuousMap hL (φ n) xL)
        atTop (𝓝 0) := by
    have heq : (fun n => edp079H02ValueContinuousMap hL (φ n) xL) =
        fun _ => (0 : ℝ) := by
      funext n
      change (φ n).phi L = 0
      exact (φ n).phi_zero_right
    rw [heq]
    exact tendsto_const_nhds
  have hv₀_const :
      Tendsto (fun n => edp079H02SlopeContinuousMap hL (φ n) x₀)
        atTop (𝓝 0) := by
    have heq : (fun n => edp079H02SlopeContinuousMap hL (φ n) x₀) =
        fun _ => (0 : ℝ) := by
      funext n
      change (φ n).phix 0 = 0
      exact (φ n).phix_zero_left
    rw [heq]
    exact tendsto_const_nhds
  have hvL_const :
      Tendsto (fun n => edp079H02SlopeContinuousMap hL (φ n) xL)
        atTop (𝓝 0) := by
    have heq : (fun n => edp079H02SlopeContinuousMap hL (φ n) xL) =
        fun _ => (0 : ℝ) := by
      funext n
      change (φ n).phix L = 0
      exact (φ n).phix_zero_right
    rw [heq]
    exact tendsto_const_nhds
  have hu₀ : u x₀ = 0 := by
    exact (tendsto_nhds_unique hu₀_const hu₀_eval).symm
  have huL : u xL = 0 := by
    exact (tendsto_nhds_unique huL_const huL_eval).symm
  have hv₀ : v x₀ = 0 := by
    exact (tendsto_nhds_unique hv₀_const hv₀_eval).symm
  have hvL : v xL = 0 := by
    exact (tendsto_nhds_unique hvL_const hvL_eval).symm
  exact ⟨u, v, hu, hv, hu₀, huL, hv₀, hvL⟩

/-- The uniform limits of displacements and slopes are related by
    differentiation on the open physical interval. The extension to the real
    line is only used to state uniform convergence on the closed interval. -/
theorem edp079H02_regular_cauchy_limits_are_C1
    (hL : 0 < L) {φ : ℕ → EDP079RegularClampedTest L}
    (hcurv : CauchySeq (fun n => edp079H02CurvatureLp hL (φ n))) :
    ∃ u v : ContinuousMap (Set.Icc (0 : ℝ) L) ℝ,
      Tendsto (fun n => edp079H02ValueContinuousMap hL (φ n))
          atTop (𝓝 u) ∧
        Tendsto (fun n => edp079H02SlopeContinuousMap hL (φ n))
          atTop (𝓝 v) ∧
        u ⟨0, le_rfl, hL.le⟩ = 0 ∧ u ⟨L, hL.le, le_rfl⟩ = 0 ∧
        v ⟨0, le_rfl, hL.le⟩ = 0 ∧ v ⟨L, hL.le, le_rfl⟩ = 0 ∧
        ∀ x ∈ Set.Ioo 0 L,
          HasDerivAt (edp079H02ExtendContinuousMap hL u)
            (edp079H02ExtendContinuousMap hL v x) x := by
  obtain ⟨u, v, hu, hv, hu₀, huL, hv₀, hvL⟩ :=
    edp079H02_regular_cauchy_has_uniform_C1_limits hL hcurv
  let uExt := edp079H02ExtendContinuousMap hL u
  let vExt := edp079H02ExtendContinuousMap hL v
  have huExtCont : ContinuousOn (uExt : ℝ → ℝ) (Set.Icc 0 L) :=
    uExt.continuous.continuousOn
  have hvExtCont : ContinuousOn (vExt : ℝ → ℝ) (Set.Icc 0 L) :=
    vExt.continuous.continuousOn
  have huRestrict :
      (⟨(Set.Icc 0 L).domRestrict (uExt : ℝ → ℝ),
        huExtCont.domRestrict⟩ : ContinuousMap (Set.Icc 0 L) ℝ) = u := by
    ext x
    change u (Set.projIcc 0 L hL.le x.1) = u x
    rw [Set.projIcc_of_mem hL.le
      (show x.1 ∈ Set.Icc 0 L from ⟨x.2.1, x.2.2⟩)]
  have hvRestrict :
      (⟨(Set.Icc 0 L).domRestrict (vExt : ℝ → ℝ),
        hvExtCont.domRestrict⟩ : ContinuousMap (Set.Icc 0 L) ℝ) = v := by
    ext x
    change v (Set.projIcc 0 L hL.le x.1) = v x
    rw [Set.projIcc_of_mem hL.le
      (show x.1 ∈ Set.Icc 0 L from ⟨x.2.1, x.2.2⟩)]
  have hvalueCont (n : ℕ) :
      ContinuousOn (fun x : ℝ => (φ n).phi x) (Set.Icc 0 L) := by
    simpa only [Set.uIcc_of_le hL.le] using (φ n).phi_continuousOn
  have hslopeCont (n : ℕ) :
      ContinuousOn (fun x : ℝ => (φ n).phix x) (Set.Icc 0 L) := by
    simpa only [Set.uIcc_of_le hL.le] using (φ n).phix_continuousOn
  have hvalueUniform :
      TendstoUniformlyOn (fun n x => (φ n).phi x) (uExt : ℝ → ℝ)
        atTop (Set.Icc 0 L) := by
    apply (ContinuousOn.tendsto_domRestrict_iff_tendstoUniformlyOn
      huExtCont (fun n => hvalueCont n)).mp
    have hmap (n : ℕ) :
        (⟨(Set.Icc 0 L).domRestrict
          (fun x : ℝ => (φ n).phi x), (hvalueCont n).domRestrict⟩ :
            ContinuousMap (Set.Icc 0 L) ℝ) =
          edp079H02ValueContinuousMap hL (φ n) := by
      ext x
      rfl
    rw [huRestrict]
    simpa only [hmap] using hu
  have hslopeUniform :
      TendstoUniformlyOn (fun n x => (φ n).phix x) (vExt : ℝ → ℝ)
        atTop (Set.Icc 0 L) := by
    apply (ContinuousOn.tendsto_domRestrict_iff_tendstoUniformlyOn
      hvExtCont (fun n => hslopeCont n)).mp
    have hmap (n : ℕ) :
        (⟨(Set.Icc 0 L).domRestrict
          (fun x : ℝ => (φ n).phix x), (hslopeCont n).domRestrict⟩ :
            ContinuousMap (Set.Icc 0 L) ℝ) =
          edp079H02SlopeContinuousMap hL (φ n) := by
      ext x
      rfl
    rw [hvRestrict]
    simpa only [hmap] using hv
  have hslopeUniformInterior :
      TendstoUniformlyOn (fun n x => (φ n).phix x) (vExt : ℝ → ℝ)
        atTop (Set.Ioo 0 L) :=
    hslopeUniform.mono Set.Ioo_subset_Icc_self
  refine ⟨u, v, hu, hv, hu₀, huL, hv₀, hvL, ?_⟩
  intro x hx
  apply hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo
    hslopeUniformInterior
  · exact Filter.Eventually.of_forall fun n y hy => (φ n).hasDerivAt_phi y
  · intro y hy
    exact hvalueUniform.tendsto_at (Set.Ioo_subset_Icc_self hy)
  · exact hx

/-- Every element of the curvature completion admits continuous displacement
    and slope representatives with all four clamped traces. The slope is the
    derivative of the displacement inside the interval and is the primitive
    of the curvature coordinate. -/
theorem edp079H02_curvatureCompletion_has_clamped_representatives
    (hL : 0 < L) (z : edp079H02CurvatureCompletion hL) :
    ∃ φ : ℕ → EDP079RegularClampedTest L,
      ∃ u v : ContinuousMap (Set.Icc (0 : ℝ) L) ℝ,
        Tendsto (fun n => edp079H02CurvatureLp hL (φ n))
            atTop (𝓝 (z : Lp ℝ 2 (edp079P4SpaceMeasure L))) ∧
          Tendsto (fun n => edp079H02ValueContinuousMap hL (φ n))
            atTop (𝓝 u) ∧
          Tendsto (fun n => edp079H02SlopeContinuousMap hL (φ n))
            atTop (𝓝 v) ∧
          u ⟨0, le_rfl, hL.le⟩ = 0 ∧ u ⟨L, hL.le, le_rfl⟩ = 0 ∧
          v ⟨0, le_rfl, hL.le⟩ = 0 ∧ v ⟨L, hL.le, le_rfl⟩ = 0 ∧
          (∀ x ∈ Set.Ioo 0 L,
            HasDerivAt (edp079H02ExtendContinuousMap hL u)
              (edp079H02ExtendContinuousMap hL v x) x) ∧
          (∀ x : Set.Icc (0 : ℝ) L,
            v x = ∫ y in (0 : ℝ)..x.1, (z : Lp ℝ 2
              (edp079P4SpaceMeasure L)) y) ∧
          (∀ x : Set.Icc (0 : ℝ) L,
            u x = ∫ y in (0 : ℝ)..x.1,
              (edp079H02ExtendContinuousMap hL v) y) := by
  have hz : (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) ∈
      (edp079H02CurvatureCore hL).topologicalClosure := z.2
  obtain ⟨c, hc, hctend⟩ := mem_closure_iff_seq_limit.mp hz
  let φ : ℕ → EDP079RegularClampedTest L :=
    fun n => Classical.choose
      ((edp079H02_curvatureCore_mem_iff hL (c n)).mp (hc n))
  have hφ (n : ℕ) : edp079H02CurvatureLp hL (φ n) = c n :=
    Classical.choose_spec
      ((edp079H02_curvatureCore_mem_iff hL (c n)).mp (hc n))
  have hcurv_tend :
      Tendsto (fun n => edp079H02CurvatureLp hL (φ n)) atTop
        (𝓝 (z : Lp ℝ 2 (edp079P4SpaceMeasure L))) := by
    have heq : (fun n => edp079H02CurvatureLp hL (φ n)) = c :=
      funext hφ
    rw [heq]
    exact hctend
  obtain ⟨u, v, hu, hv, hu₀, huL, hv₀, hvL, hderiv⟩ :=
    edp079H02_regular_cauchy_limits_are_C1 hL hcurv_tend.cauchySeq
  have hprimitive : ∀ x : Set.Icc (0 : ℝ) L,
      v x = ∫ y in (0 : ℝ)..x.1,
        (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) y := by
    intro x
    let χ := edp079H02IntervalIndicatorLp hL 0 x.1
    have hinnerTend :
        Tendsto (fun n => ⟪edp079H02CurvatureLp hL (φ n), χ⟫_ℝ) atTop
          (𝓝 ⟪(z : Lp ℝ 2 (edp079P4SpaceMeasure L)), χ⟫_ℝ) :=
      hcurv_tend.inner (𝕜 := ℝ) (tendsto_const_nhds (x := χ))
    have hsequenceIntegral (n : ℕ) :
        ⟪edp079H02CurvatureLp hL (φ n), χ⟫_ℝ =
          ∫ y in (0 : ℝ)..x.1, (φ n).phixx y := by
      simpa [χ, edp079H02CurvatureLp] using
        edp079H02_inner_eq_intervalIntegral hL le_rfl x.2.1 x.2.2
          (edp079H02CurvatureMemLp hL (φ n))
    have hlimitIntegral :
        ⟪(z : Lp ℝ 2 (edp079P4SpaceMeasure L)), χ⟫_ℝ =
          ∫ y in (0 : ℝ)..x.1,
            (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) y := by
      let hz : MemLp (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) 2
          (edp079P4SpaceMeasure L) := Lp.memLp _
      have htoLp :
          hz.toLp (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) =
            (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) :=
        Lp.toLp_coeFn _ hz
      have hinnerEq :
          ⟪(z : Lp ℝ 2 (edp079P4SpaceMeasure L)), χ⟫_ℝ =
            ⟪hz.toLp (z : Lp ℝ 2 (edp079P4SpaceMeasure L)), χ⟫_ℝ :=
        congrArg (fun w : Lp ℝ 2 (edp079P4SpaceMeasure L) => ⟪w, χ⟫_ℝ)
          htoLp.symm
      calc
        _ = ⟪hz.toLp (z : Lp ℝ 2 (edp079P4SpaceMeasure L)), χ⟫_ℝ :=
          hinnerEq
        _ = ∫ y in (0 : ℝ)..x.1,
              (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) y :=
          edp079H02_inner_eq_intervalIntegral hL le_rfl x.2.1 x.2.2 hz
    have hintegralTend :
        Tendsto (fun n => ∫ y in (0 : ℝ)..x.1, (φ n).phixx y) atTop
          (𝓝 (∫ y in (0 : ℝ)..x.1,
            (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) y)) := by
      rw [← hlimitIntegral]
      exact hinnerTend.congr' (Filter.Eventually.of_forall hsequenceIntegral)
    have hslopeTend :
        Tendsto (fun n => (φ n).phix x.1) atTop (𝓝 (v x)) := by
      have heval :=
        (continuous_eval_const x).tendsto v |>.comp hv
      exact heval.congr fun n => rfl
    have hFTC (n : ℕ) :
        (φ n).phix x.1 = ∫ y in (0 : ℝ)..x.1, (φ n).phixx y := by
      have hphixContAll : ContinuousOn (φ n).phix (Set.Icc 0 L) := by
        simpa only [Set.uIcc_of_le hL.le] using (φ n).phix_continuousOn
      have hphixCont :=
        hphixContAll.mono (Set.Icc_subset_Icc_right x.2.2)
      have hphixxContAll : ContinuousOn (φ n).phixx (Set.Icc 0 L) := by
        simpa only [Set.uIcc_of_le hL.le] using (φ n).phixx_continuousOn
      have hphixxCont :=
        hphixxContAll.mono (Set.Icc_subset_Icc_right x.2.2)
      have hint : IntervalIntegrable (φ n).phixx volume 0 x.1 := by
        have hcont : ContinuousOn (φ n).phixx (Set.uIcc 0 x.1) := by
          simpa only [Set.uIcc_of_le x.2.1] using hphixxCont
        exact hcont.intervalIntegrable
      have hfundamental :=
        intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le x.2.1
          hphixCont
          (fun y hy => (φ n).hasDerivAt_phix y |>.hasDerivWithinAt)
          hint
      rw [hfundamental, (φ n).phix_zero_left, sub_zero]
    have hslopeIntegralTend :
        Tendsto (fun n => ∫ y in (0 : ℝ)..x.1, (φ n).phixx y) atTop
          (𝓝 (v x)) :=
      hslopeTend.congr' (Filter.Eventually.of_forall hFTC)
    exact tendsto_nhds_unique hslopeIntegralTend hintegralTend
  have hvaluePrimitive : ∀ x : Set.Icc (0 : ℝ) L,
      u x = ∫ y in (0 : ℝ)..x.1,
        (edp079H02ExtendContinuousMap hL v) y := by
    intro x
    let uExt := edp079H02ExtendContinuousMap hL u
    let vExt := edp079H02ExtendContinuousMap hL v
    have hcontu : ContinuousOn (uExt : ℝ → ℝ) (Set.Icc 0 x.1) :=
      uExt.continuous.continuousOn.mono
        (Set.Icc_subset_Icc le_rfl x.2.2)
    have hint : IntervalIntegrable (vExt : ℝ → ℝ) volume 0 x.1 := by
      have hcontv : ContinuousOn (vExt : ℝ → ℝ) (Set.Icc 0 x.1) :=
        vExt.continuous.continuousOn.mono
          (Set.Icc_subset_Icc le_rfl x.2.2)
      have hcontv' : ContinuousOn (vExt : ℝ → ℝ) (Set.uIcc 0 x.1) := by
        simpa only [Set.uIcc_of_le x.2.1] using hcontv
      exact hcontv'.intervalIntegrable
    have hderivOn : ∀ y ∈ Set.Ioo 0 x.1,
        HasDerivWithinAt (uExt : ℝ → ℝ) (vExt y) (Set.Ioi y) y := by
      intro y hy
      apply (hderiv y ⟨hy.1, lt_of_lt_of_le hy.2 x.2.2⟩).hasDerivWithinAt
    have hfundamental :=
      intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le x.2.1
        hcontu hderivOn hint
    have huX : uExt x.1 = u x := by
      change u (Set.projIcc 0 L hL.le x.1) = u x
      rw [Set.projIcc_of_mem hL.le
        (show x.1 ∈ Set.Icc 0 L from ⟨x.2.1, x.2.2⟩)]
    have huZero : uExt 0 = 0 := by
      change u (Set.projIcc 0 L hL.le 0) = 0
      rw [Set.projIcc_of_mem hL.le
        (show (0 : ℝ) ∈ Set.Icc 0 L from ⟨le_rfl, hL.le⟩)]
      exact hu₀
    calc
      u x = uExt x.1 := huX.symm
      _ = uExt x.1 - uExt 0 := by rw [huZero]; ring
      _ = ∫ y in (0 : ℝ)..x.1, vExt y := hfundamental.symm
  exact ⟨φ, u, v, hcurv_tend, hu, hv, hu₀, huL, hv₀, hvL,
    hderiv, hprimitive, hvaluePrimitive⟩

/-- Curvature-bounded representatives are uniformly bounded and equicontinuous:
    the slope is one-half Hölder and the displacement is Lipschitz. -/
theorem edp079H02_curvatureCompletion_representatives_have_moduli
    (hL : 0 < L) (z : edp079H02CurvatureCompletion hL) :
    ∃ u v : ContinuousMap (Set.Icc (0 : ℝ) L) ℝ,
      u ⟨0, le_rfl, hL.le⟩ = 0 ∧
      v ⟨0, le_rfl, hL.le⟩ = 0 ∧
      (∀ x, |v x| ≤
        ‖(z : Lp ℝ 2 (edp079P4SpaceMeasure L))‖ * Real.sqrt L) ∧
      (∀ x y : Set.Icc (0 : ℝ) L, x.1 ≤ y.1 →
        |v y - v x| ≤
          ‖(z : Lp ℝ 2 (edp079P4SpaceMeasure L))‖ * Real.sqrt (y.1 - x.1)) ∧
      (∀ x y : Set.Icc (0 : ℝ) L, x.1 ≤ y.1 →
        |u y - u x| ≤
          ‖(z : Lp ℝ 2 (edp079P4SpaceMeasure L))‖ *
            Real.sqrt L * (y.1 - x.1)) ∧
      (∀ x : Set.Icc (0 : ℝ) L,
        v x = ∫ y in (0 : ℝ)..x.1,
          (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) y) ∧
      (∀ x : Set.Icc (0 : ℝ) L,
        u x = ∫ y in (0 : ℝ)..x.1,
          (edp079H02ExtendContinuousMap hL v) y) := by
  obtain ⟨φ, u, v, hcurv, hu, hv, hu₀, huL, hv₀, hvL, hderiv,
      hprimitive, hvaluePrimitive⟩ :=
    edp079H02_curvatureCompletion_has_clamped_representatives hL z
  have hslopeModulus :
      ∀ x y : Set.Icc (0 : ℝ) L, x.1 ≤ y.1 →
        |v y - v x| ≤
          ‖(z : Lp ℝ 2 (edp079P4SpaceMeasure L))‖ * Real.sqrt (y.1 - x.1) := by
    intro x y hxy
    let zLp : Lp ℝ 2 (edp079P4SpaceMeasure L) := z
    have hzMemLp : MemLp (zLp : ℝ → ℝ) 2 (edp079P4SpaceMeasure L) :=
      Lp.memLp zLp
    have hzIntegrable : IntegrableOn (zLp : ℝ → ℝ) (Set.Icc 0 L) volume := by
      change Integrable (zLp : ℝ → ℝ) (edp079P4SpaceMeasure L)
      exact hzMemLp.integrable (by norm_num)
    have hzIntervalIntegrable (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
        (hb : b ≤ L) : IntervalIntegrable (zLp : ℝ → ℝ) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
      exact IntegrableOn.mono_set hzIntegrable
        (Set.Icc_subset_Icc ha hb)
    have hzeroToX := hzIntervalIntegrable 0 x.1 le_rfl x.2.1 x.2.2
    have hXToY := hzIntervalIntegrable x.1 y.1 x.2.1 hxy y.2.2
    have hzeroToY := hzIntervalIntegrable 0 y.1 le_rfl y.2.1 y.2.2
    have hadd := intervalIntegral.integral_add_adjacent_intervals hzeroToX hXToY
    have hinterval :
        (∫ t in x.1..y.1, zLp t) = v y - v x := by
      calc
        (∫ t in x.1..y.1, zLp t) =
            (∫ t in (0 : ℝ)..y.1, zLp t) -
              (∫ t in (0 : ℝ)..x.1, zLp t) := by linarith
        _ = v y - v x := by
          rw [← hprimitive y, ← hprimitive x]
    let χ := edp079H02IntervalIndicatorLp hL x.1 y.1
    have hinner := edp079H02_inner_eq_intervalIntegral hL x.2.1 hxy y.2.2
      hzMemLp
    have htoLp : hzMemLp.toLp (zLp : ℝ → ℝ) = zLp :=
      Lp.toLp_coeFn zLp hzMemLp
    have hnormSq :=
      edp079H02_intervalIndicator_norm_sq hL x.2.1 hxy y.2.2
    have hnorm :
        ‖χ‖ = Real.sqrt (y.1 - x.1) := by
      calc
        ‖χ‖ = Real.sqrt (‖χ‖ ^ 2) := by
          symm
          exact Real.sqrt_sq (norm_nonneg χ)
        _ = Real.sqrt (y.1 - x.1) := by rw [hnormSq]
    calc
      |v y - v x| = |∫ t in x.1..y.1, zLp t| := by rw [hinterval]
      _ = |⟪zLp, χ⟫_ℝ| := by rw [← hinner]; simp [χ, htoLp]
      _ ≤ ‖zLp‖ * ‖χ‖ := abs_real_inner_le_norm zLp χ
      _ = ‖zLp‖ * Real.sqrt (y.1 - x.1) := by rw [hnorm]
  have hvBound :
      ∀ x : Set.Icc (0 : ℝ) L,
        |v x| ≤ ‖(z : Lp ℝ 2 (edp079P4SpaceMeasure L))‖ * Real.sqrt L := by
    intro x
    let x₀ : Set.Icc (0 : ℝ) L := ⟨0, le_rfl, hL.le⟩
    calc
      |v x| = |v x - v x₀| := by rw [hv₀]; simp
      _ ≤ ‖(z : Lp ℝ 2 (edp079P4SpaceMeasure L))‖ *
          Real.sqrt (x.1 - x₀.1) :=
        hslopeModulus x₀ x x.2.1
      _ ≤ ‖(z : Lp ℝ 2 (edp079P4SpaceMeasure L))‖ * Real.sqrt L := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        simpa [x₀] using Real.sqrt_le_sqrt x.2.2
  have huModulus :
      ∀ x y : Set.Icc (0 : ℝ) L, x.1 ≤ y.1 →
        |u y - u x| ≤
          ‖(z : Lp ℝ 2 (edp079P4SpaceMeasure L))‖ *
            Real.sqrt L * (y.1 - x.1) := by
    intro x y hxy
    let vExt := edp079H02ExtendContinuousMap hL v
    have h0x : IntervalIntegrable (vExt : ℝ → ℝ) volume 0 x.1 :=
      vExt.continuous.intervalIntegrable 0 x.1
    have hxyInt : IntervalIntegrable (vExt : ℝ → ℝ) volume x.1 y.1 :=
      vExt.continuous.intervalIntegrable x.1 y.1
    have h0y : IntervalIntegrable (vExt : ℝ → ℝ) volume 0 y.1 :=
      vExt.continuous.intervalIntegrable 0 y.1
    have hadd := intervalIntegral.integral_add_adjacent_intervals h0x hxyInt
    have hvalueInterval :
        (∫ t in x.1..y.1, vExt t) = u y - u x := by
      calc
        (∫ t in x.1..y.1, vExt t) =
            (∫ t in (0 : ℝ)..y.1, vExt t) -
              (∫ t in (0 : ℝ)..x.1, vExt t) := by linarith
        _ = u y - u x := by rw [← hvaluePrimitive y, ← hvaluePrimitive x]
    have hvExtBoundIoc : ∀ t ∈ Set.Ioc x.1 y.1,
        ‖vExt t‖ ≤ ‖(z : Lp ℝ 2 (edp079P4SpaceMeasure L))‖ *
          Real.sqrt L := by
      intro t ht
      have htIcc : t ∈ Set.Icc 0 L :=
        ⟨le_trans x.2.1 (le_of_lt ht.1), le_trans ht.2 y.2.2⟩
      have hext :
          vExt t = v ⟨t, htIcc.1, htIcc.2⟩ := by
        change v (Set.projIcc 0 L hL.le t) = v ⟨t, htIcc.1, htIcc.2⟩
        rw [Set.projIcc_of_mem hL.le htIcc]
      rw [hext, Real.norm_eq_abs]
      exact hvBound ⟨t, htIcc.1, htIcc.2⟩
    have hvExtBound : ∀ t ∈ Set.uIoc x.1 y.1,
        ‖vExt t‖ ≤ ‖(z : Lp ℝ 2 (edp079P4SpaceMeasure L))‖ *
          Real.sqrt L := by
      simpa only [Set.uIoc_of_le hxy] using hvExtBoundIoc
    calc
      |u y - u x| = ‖∫ t in x.1..y.1, vExt t‖ := by
        rw [Real.norm_eq_abs, hvalueInterval]
      _ ≤ (‖(z : Lp ℝ 2 (edp079P4SpaceMeasure L))‖ *
          Real.sqrt L) * |y.1 - x.1| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hvExtBound
      _ = ‖(z : Lp ℝ 2 (edp079P4SpaceMeasure L))‖ *
          Real.sqrt L * (y.1 - x.1) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
  exact ⟨u, v, hu₀, hv₀, hvBound, hslopeModulus, huModulus,
    hprimitive, hvaluePrimitive⟩

/-- A sequence bounded in curvature norm has a subsequence of displacement
    representatives converging uniformly and strongly in the spatial `L²`
    space. The clamped extension identifies the compact-interval and restricted
    ambient-measure realizations. -/
theorem edp079H02_curvatureBounded_sequence_has_uniform_subsequence
    (hL : 0 < L)
    (z : ℕ → edp079H02CurvatureCompletion hL) (R : ℝ)
    (hR : 0 ≤ R)
    (hbound : ∀ n, ‖(z n : Lp ℝ 2 (edp079P4SpaceMeasure L))‖ ≤ R) :
    ∃ approximation : ℕ → (Set.Icc (0 : ℝ) L →ᵇ ℝ),
      (∀ n x, |approximation n x| ≤ R * Real.sqrt L * L) ∧
      (∀ n, ∃ u : ContinuousMap (Set.Icc (0 : ℝ) L) ℝ,
        approximation n = BoundedContinuousFunction.mkOfCompact
          ⟨(u : Set.Icc (0 : ℝ) L → ℝ), u.continuous⟩) ∧
      (∀ n, ∃ u v : ContinuousMap (Set.Icc (0 : ℝ) L) ℝ,
        approximation n = BoundedContinuousFunction.mkOfCompact
          ⟨(u : Set.Icc (0 : ℝ) L → ℝ), u.continuous⟩ ∧
        (∀ x : Set.Icc (0 : ℝ) L,
          v x = ∫ y in (0 : ℝ)..x.1,
            (z n : Lp ℝ 2 (edp079P4SpaceMeasure L)) y) ∧
        (∀ x : Set.Icc (0 : ℝ) L,
          u x = ∫ y in (0 : ℝ)..x.1,
            (edp079H02ExtendContinuousMap hL v) y)) ∧
      ∃ limit : (Set.Icc (0 : ℝ) L →ᵇ ℝ),
        limit ∈ closure (Set.range approximation) ∧
        ∃ subsequence : ℕ → ℕ,
          StrictMono subsequence ∧
          Tendsto (approximation ∘ subsequence) atTop (𝓝 limit) ∧
          Tendsto
            ((BoundedContinuousFunction.toLp (E := ℝ) (2 : ENNReal)
                (edp079P4SpaceMeasure L) ℝ) ∘
              (fun f : Set.Icc (0 : ℝ) L →ᵇ ℝ =>
                f.compContinuous
                  ⟨Set.projIcc 0 L hL.le, continuous_projIcc⟩) ∘
              approximation ∘ subsequence)
            atTop
            (𝓝 (BoundedContinuousFunction.toLp (E := ℝ) (2 : ENNReal)
              (edp079P4SpaceMeasure L) ℝ
                (limit.compContinuous
                  ⟨Set.projIcc 0 L hL.le, continuous_projIcc⟩))) := by
  let hX : CompactSpace (Set.Icc (0 : ℝ) L) :=
    isCompact_iff_compactSpace.1 isCompact_Icc
  let representatives : ∀ n, ∃ u v : ContinuousMap (Set.Icc (0 : ℝ) L) ℝ,
      u ⟨0, le_rfl, hL.le⟩ = 0 ∧
      v ⟨0, le_rfl, hL.le⟩ = 0 ∧
      (∀ x, |v x| ≤ ‖(z n : Lp ℝ 2 (edp079P4SpaceMeasure L))‖ *
        Real.sqrt L) ∧
      (∀ x y : Set.Icc (0 : ℝ) L, x.1 ≤ y.1 →
        |v y - v x| ≤
          ‖(z n : Lp ℝ 2 (edp079P4SpaceMeasure L))‖ *
            Real.sqrt (y.1 - x.1)) ∧
      (∀ x y : Set.Icc (0 : ℝ) L, x.1 ≤ y.1 →
        |u y - u x| ≤
          ‖(z n : Lp ℝ 2 (edp079P4SpaceMeasure L))‖ *
            Real.sqrt L * (y.1 - x.1)) ∧
      (∀ x : Set.Icc (0 : ℝ) L,
        v x = ∫ y in (0 : ℝ)..x.1,
          (z n : Lp ℝ 2 (edp079P4SpaceMeasure L)) y) ∧
      (∀ x : Set.Icc (0 : ℝ) L,
        u x = ∫ y in (0 : ℝ)..x.1,
          (edp079H02ExtendContinuousMap hL v) y) :=
    fun n => edp079H02_curvatureCompletion_representatives_have_moduli hL (z n)
  choose u v hu₀ hv₀ hvBound hvMod huMod hprimitive hvaluePrimitive using
    representatives
  let approximation : ℕ → (Set.Icc (0 : ℝ) L →ᵇ ℝ) :=
    fun n => BoundedContinuousFunction.mkOfCompact
      ⟨(u n : Set.Icc (0 : ℝ) L → ℝ), (u n).continuous⟩
  let M : ℝ := R * Real.sqrt L * L
  have hM_nonneg : 0 ≤ M := by
    dsimp [M]
    positivity
  have hRange : ∀ n x, approximation n x ∈ Set.Icc (-M) M := by
    intro n x
    have hpoint : |u n x| ≤ M := by
      let x₀ : Set.Icc (0 : ℝ) L := ⟨0, le_rfl, hL.le⟩
      have hzero := hu₀ n
      have hmod := huMod n x₀ x x.2.1
      have hscaled :
          ‖(z n : Lp ℝ 2 (edp079P4SpaceMeasure L))‖ *
              Real.sqrt L * (x.1 - x₀.1) ≤ M := by
        dsimp [M, x₀]
        calc
          ‖(z n : Lp ℝ 2 (edp079P4SpaceMeasure L))‖ *
              Real.sqrt L * (x.1 - 0) ≤ R * Real.sqrt L * x.1 := by
            rw [sub_zero]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hbound n) (Real.sqrt_nonneg _))
              x.2.1
          _ ≤ R * Real.sqrt L * L :=
            mul_le_mul_of_nonneg_left x.2.2
              (mul_nonneg hR (Real.sqrt_nonneg _))
      calc
        |u n x| = |u n x - u n x₀| := by rw [hzero]; simp
        _ ≤ ‖(z n : Lp ℝ 2 (edp079P4SpaceMeasure L))‖ *
            Real.sqrt L * (x.1 - x₀.1) := by
          simpa [x₀] using hmod
        _ ≤ M := by simpa [x₀] using hscaled
    exact abs_le.mp hpoint
  have hEquicontinuous :
      Equicontinuous ((↑) : Set.range approximation →
        Set.Icc (0 : ℝ) L → ℝ) := by
    intro x₀
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    let C := R * Real.sqrt L
    let δ := ε / (C + 1)
    have hδ : 0 < δ := by
      dsimp [δ, C]
      positivity
    refine ⟨δ, hδ, ?_⟩
    intro x hx f
    rcases f.property with ⟨n, hf⟩
    have hdist : dist x x₀ < δ := by
      simpa [δ] using hx
    have hmod :
        |u n x - u n x₀| ≤ C * dist x x₀ := by
      rcases le_total x.1 x₀.1 with hxx₀ | hx₀x
      · have h := huMod n x x₀ hxx₀
        have h' :
            |u n x - u n x₀| ≤
              ‖(z n : Lp ℝ 2 (edp079P4SpaceMeasure L))‖ *
                Real.sqrt L * (x₀.1 - x.1) := by
          simpa [abs_sub_comm] using h
        have hdistval : dist x x₀ = x₀.1 - x.1 := by
          change dist (x : ℝ) (x₀ : ℝ) = x₀.1 - x.1
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxx₀)]
          ring
        calc
          |u n x - u n x₀| ≤
              ‖(z n : Lp ℝ 2 (edp079P4SpaceMeasure L))‖ *
                Real.sqrt L * (x₀.1 - x.1) := h'
          _ ≤ C * dist x x₀ := by
            calc
              _ ≤ R * Real.sqrt L * (x₀.1 - x.1) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (hbound n)
                    (Real.sqrt_nonneg _))
                  (sub_nonneg.mpr hxx₀)
              _ = C * dist x x₀ := by rw [hdistval]
      · have h := huMod n x₀ x hx₀x
        have hdistval : dist x₀ x = x.1 - x₀.1 := by
          change dist (x₀ : ℝ) (x : ℝ) = x.1 - x₀.1
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx₀x)]
          ring
        have h' :
            |u n x₀ - u n x| ≤ C * dist x₀ x := by
          calc
            |u n x₀ - u n x| ≤
                ‖(z n : Lp ℝ 2 (edp079P4SpaceMeasure L))‖ *
                  Real.sqrt L * (x.1 - x₀.1) := by
                    simpa [abs_sub_comm] using h
            _ ≤ C * dist x₀ x := by
              calc
                _ ≤ R * Real.sqrt L * (x.1 - x₀.1) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (hbound n)
                      (Real.sqrt_nonneg _))
                    (sub_nonneg.mpr hx₀x)
                _ = C * dist x₀ x := by rw [hdistval]
        simpa [abs_sub_comm, dist_comm] using h'
    have hsmall : C * dist x x₀ < ε := by
      have hC : 0 ≤ C := by dsimp [C]; positivity
      have hscale : C * dist x x₀ ≤ (C + 1) * dist x x₀ :=
        mul_le_mul_of_nonneg_right (by linarith)
          (dist_nonneg)
      calc
        C * dist x x₀ ≤ (C + 1) * dist x x₀ := hscale
        _ < (C + 1) * δ := by
          apply mul_lt_mul_of_pos_left hdist
          positivity
        _ = ε := by
          dsimp [δ]
          have hden : C + 1 ≠ 0 := by positivity
          field_simp
    have hfinal : |u n x - u n x₀| < ε :=
      lt_of_le_of_lt hmod hsmall
    rw [← hf]
    change |u n x₀ - u n x| < ε
    simpa [abs_sub_comm] using hfinal
  have hcompact :
      IsCompact (closure (Set.range approximation)) :=
    @BoundedContinuousFunction.arzela_ascoli
      (Set.Icc (0 : ℝ) L) ℝ inferInstance hX inferInstance inferInstance
      (Set.Icc (-M) M) isCompact_Icc (Set.range approximation)
      (by
        intro f x hf
        rcases hf with ⟨n, rfl⟩
        exact hRange n x)
      hEquicontinuous
  obtain ⟨limit, hlimit, subsequence, hsubsequence, hconverges⟩ :=
    hcompact.tendsto_subseq (fun n => subset_closure ⟨n, rfl⟩)
  refine ⟨approximation, ?_, ?_, ?_, limit, hlimit, subsequence, hsubsequence,
    hconverges, ?_⟩
  · intro n x
    have hx := hRange n x
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro n
    exact ⟨u n, rfl⟩
  · intro n
    exact ⟨u n, v n, rfl, hprimitive n, hvaluePrimitive n⟩
  · let projection : ContinuousMap ℝ (Set.Icc (0 : ℝ) L) :=
      ⟨Set.projIcc 0 L hL.le, continuous_projIcc⟩
    let extend (f : Set.Icc (0 : ℝ) L →ᵇ ℝ) : ℝ →ᵇ ℝ :=
      f.compContinuous projection
    have hExtendContinuous : Continuous extend :=
      (BoundedContinuousFunction.lipschitz_compContinuous projection).continuous
    have hextend : Tendsto (extend ∘ approximation ∘ subsequence) atTop
        (𝓝 (extend limit)) :=
      hExtendContinuous.continuousAt.tendsto.comp hconverges
    let toLpMap : (ℝ →ᵇ ℝ) →L[ℝ]
        MeasureTheory.Lp ℝ (2 : ENNReal) (edp079P4SpaceMeasure L) :=
      BoundedContinuousFunction.toLp (E := ℝ) (2 : ENNReal)
        (edp079P4SpaceMeasure L) ℝ
    exact toLpMap.continuous.continuousAt.tendsto.comp hextend

/-- Equal curvature coordinates determine equal displacement and slope on the
    physical interval, so the curvature realization has no ambiguity there. -/
theorem edp079H02_curvatureLp_eq_implies_eq_on_interval
    (hL : 0 < L) {φ ψ : EDP079RegularClampedTest L}
    (h : edp079H02CurvatureLp hL φ = edp079H02CurvatureLp hL ψ) :
    ∀ x ∈ Set.Icc 0 L, φ.phi x = ψ.phi x ∧ φ.phix x = ψ.phix x := by
  have hdist : dist (edp079H02CurvatureLp hL φ)
      (edp079H02CurvatureLp hL ψ) = 0 := dist_eq_zero.mpr h
  have henergy := edp079H02_curvature_distance_sq_eq hL φ ψ
  have hcurvature_zero :
      (∫ y : ℝ in 0..L, (φ.phixx y - ψ.phixx y) ^ 2) = 0 := by
    rw [← henergy, hdist]
    norm_num
  intro x hx
  have hbound := edp079H02_curvature_error_controls_uniform_C1 hL φ ψ x hx
  constructor
  · have hzero : |φ.phi x - ψ.phi x| ≤ 0 := by
      simpa [hcurvature_zero] using hbound.2
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _)))
  · have hzero : |φ.phix x - ψ.phix x| ≤ 0 := by
      simpa [hcurvature_zero] using hbound.1
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _)))

/-- Regular displacements as elements of the spatial `L²` space. -/
theorem edp079H02ValueMemLp (hL : 0 < L)
  (φ : EDP079RegularClampedTest L) :
  MemLp φ.phi 2 (edp079P4SpaceMeasure L) :=
  edp079P4_interval_memLp
  (by simpa only [Set.uIcc_of_le hL.le] using φ.phi_continuousOn) 2

noncomputable def edp079H02ValueLp (hL : 0 < L)
  (φ : EDP079RegularClampedTest L) :
  Lp ℝ 2 (edp079P4SpaceMeasure L) :=
  (edp079H02ValueMemLp hL φ).toLp φ.phi

theorem edp079H02SlopeMemLp (hL : 0 < L)
    (φ : EDP079RegularClampedTest L) :
    MemLp φ.phix 2 (edp079P4SpaceMeasure L) :=
  edp079P4_interval_memLp
    (by simpa only [Set.uIcc_of_le hL.le] using φ.phix_continuousOn) 2

noncomputable def edp079H02SlopeLp (hL : 0 < L)
    (φ : EDP079RegularClampedTest L) :
    Lp ℝ 2 (edp079P4SpaceMeasure L) :=
  (edp079H02SlopeMemLp hL φ).toLp φ.phix

private theorem edp079H02ValueLp_eq_of_curvatureLp_eq (hL : 0 < L)
  {φ ψ : EDP079RegularClampedTest L}
  (h : edp079H02CurvatureLp hL φ = edp079H02CurvatureLp hL ψ) :
  edp079H02ValueLp hL φ = edp079H02ValueLp hL ψ := by
  have hpoint := edp079H02_curvatureLp_eq_implies_eq_on_interval hL h
  apply Lp.ext
  filter_upwards [(edp079H02ValueMemLp hL φ).coeFn_toLp,
  (edp079H02ValueMemLp hL ψ).coeFn_toLp,
  ae_restrict_mem measurableSet_Icc] with x hφ hψ hx
  change ((edp079H02ValueMemLp hL φ).toLp φ.phi) x =
  ((edp079H02ValueMemLp hL ψ).toLp ψ.phi) x
  rw [hφ, hψ]
  exact (hpoint x hx).1

private theorem edp079H02SlopeLp_eq_of_curvatureLp_eq (hL : 0 < L)
    {φ ψ : EDP079RegularClampedTest L}
    (h : edp079H02CurvatureLp hL φ = edp079H02CurvatureLp hL ψ) :
    edp079H02SlopeLp hL φ = edp079H02SlopeLp hL ψ := by
  have hpoint := edp079H02_curvatureLp_eq_implies_eq_on_interval hL h
  apply Lp.ext
  filter_upwards [(edp079H02SlopeMemLp hL φ).coeFn_toLp,
    (edp079H02SlopeMemLp hL ψ).coeFn_toLp,
    ae_restrict_mem measurableSet_Icc] with x hφ hψ hx
  change ((edp079H02SlopeMemLp hL φ).toLp φ.phix) x =
    ((edp079H02SlopeMemLp hL ψ).toLp ψ.phix) x
  rw [hφ, hψ]
  exact (hpoint x hx).2

private theorem edp079H02ValueLp_add (hL : 0 < L)
  (φ ψ : EDP079RegularClampedTest L) :
  edp079H02ValueLp hL (edp079H02AddRegularTests φ ψ) =
    edp079H02ValueLp hL φ + edp079H02ValueLp hL ψ := by
  apply Lp.ext
  filter_upwards [(edp079H02ValueMemLp hL (edp079H02AddRegularTests φ ψ)).coeFn_toLp,
  (edp079H02ValueMemLp hL φ).coeFn_toLp,
  (edp079H02ValueMemLp hL ψ).coeFn_toLp,
  Lp.coeFn_add ((edp079H02ValueMemLp hL φ).toLp φ.phi)
    ((edp079H02ValueMemLp hL ψ).toLp ψ.phi)] with x hx hφ hψ hadd
  change ((edp079H02ValueMemLp hL (edp079H02AddRegularTests φ ψ)).toLp
    (edp079H02AddRegularTests φ ψ).phi) x =
  ((edp079H02ValueMemLp hL φ).toLp φ.phi +
    (edp079H02ValueMemLp hL ψ).toLp ψ.phi) x
  rw [hx, hadd]
  simp [edp079H02AddRegularTests, hφ, hψ]

private theorem edp079H02ValueLp_smul (hL : 0 < L)
  (c : ℝ) (φ : EDP079RegularClampedTest L) :
  edp079H02ValueLp hL (edp079H02SmulRegularTest c φ) =
    c • edp079H02ValueLp hL φ := by
  apply Lp.ext
  filter_upwards [(edp079H02ValueMemLp hL (edp079H02SmulRegularTest c φ)).coeFn_toLp,
  (edp079H02ValueMemLp hL φ).coeFn_toLp,
  Lp.coeFn_smul c ((edp079H02ValueMemLp hL φ).toLp φ.phi)] with x hx hφ hsmul
  change ((edp079H02ValueMemLp hL (edp079H02SmulRegularTest c φ)).toLp
    (edp079H02SmulRegularTest c φ).phi) x =
  (c • (edp079H02ValueMemLp hL φ).toLp φ.phi) x
  rw [hx, hsmul]
  simp [edp079H02SmulRegularTest, hφ]

private theorem edp079H02SlopeLp_add (hL : 0 < L)
    (φ ψ : EDP079RegularClampedTest L) :
    edp079H02SlopeLp hL (edp079H02AddRegularTests φ ψ) =
      edp079H02SlopeLp hL φ + edp079H02SlopeLp hL ψ := by
  apply Lp.ext
  filter_upwards [(edp079H02SlopeMemLp hL
      (edp079H02AddRegularTests φ ψ)).coeFn_toLp,
    (edp079H02SlopeMemLp hL φ).coeFn_toLp,
    (edp079H02SlopeMemLp hL ψ).coeFn_toLp,
    Lp.coeFn_add ((edp079H02SlopeMemLp hL φ).toLp φ.phix)
      ((edp079H02SlopeMemLp hL ψ).toLp ψ.phix)] with x hx hφ hψ hadd
  change ((edp079H02SlopeMemLp hL
      (edp079H02AddRegularTests φ ψ)).toLp
        (edp079H02AddRegularTests φ ψ).phix) x =
    ((edp079H02SlopeMemLp hL φ).toLp φ.phix +
      (edp079H02SlopeMemLp hL ψ).toLp ψ.phix) x
  rw [hx, hadd]
  simp [edp079H02AddRegularTests, hφ, hψ]

private theorem edp079H02SlopeLp_smul (hL : 0 < L)
    (c : ℝ) (φ : EDP079RegularClampedTest L) :
    edp079H02SlopeLp hL (edp079H02SmulRegularTest c φ) =
      c • edp079H02SlopeLp hL φ := by
  apply Lp.ext
  filter_upwards [(edp079H02SlopeMemLp hL
      (edp079H02SmulRegularTest c φ)).coeFn_toLp,
    (edp079H02SlopeMemLp hL φ).coeFn_toLp,
    Lp.coeFn_smul c ((edp079H02SlopeMemLp hL φ).toLp φ.phix)] with x hx hφ hsmul
  change ((edp079H02SlopeMemLp hL
      (edp079H02SmulRegularTest c φ)).toLp
        (edp079H02SmulRegularTest c φ).phix) x =
    (c • (edp079H02SlopeMemLp hL φ).toLp φ.phix) x
  rw [hx, hsmul]
  simp [edp079H02SmulRegularTest, hφ]

private theorem edp079H02ValueLp_norm_sq (hL : 0 < L)
  (φ : EDP079RegularClampedTest L) :
  ‖edp079H02ValueLp hL φ‖ ^ 2 =
    ∫ x : ℝ in 0..L, (φ.phi x) ^ 2 := by
  rw [edp079H02ValueLp, edp079_memLp_norm_sq_integral
  (edp079H02ValueMemLp hL φ)]
  simp only [edp079P4SpaceMeasure, intervalIntegral.integral_of_le hL.le,
  ← integral_Icc_eq_integral_Ioc]

private theorem edp079H02CurvatureLp_norm_sq (hL : 0 < L)
  (φ : EDP079RegularClampedTest L) :
  ‖edp079H02CurvatureLp hL φ‖ ^ 2 =
    ∫ x : ℝ in 0..L, (φ.phixx x) ^ 2 := by
  rw [edp079H02CurvatureLp, edp079_memLp_norm_sq_integral
  (edp079H02CurvatureMemLp hL φ)]
  simp only [edp079P4SpaceMeasure, intervalIntegral.integral_of_le hL.le,
  ← integral_Icc_eq_integral_Ioc]

private theorem edp079H02SlopeLp_norm_sq (hL : 0 < L)
    (φ : EDP079RegularClampedTest L) :
    ‖edp079H02SlopeLp hL φ‖ ^ 2 =
      ∫ x : ℝ in 0..L, (φ.phix x) ^ 2 := by
  rw [edp079H02SlopeLp, edp079_memLp_norm_sq_integral
    (edp079H02SlopeMemLp hL φ)]
  simp only [edp079P4SpaceMeasure, intervalIntegral.integral_of_le hL.le,
    ← integral_Icc_eq_integral_Ioc]

/-- On regular clamped tests, the curvature norm and the full `H²` graph
    norm are quantitatively equivalent by the one-dimensional Poincaré bounds. -/
theorem edp079H02_regular_test_graph_norm_equiv
    (hL : 0 < L) (φ : EDP079RegularClampedTest L) :
    ‖edp079H02CurvatureLp hL φ‖ ^ 2 ≤
      ‖edp079H02ValueLp hL φ‖ ^ 2 +
        ‖edp079H02SlopeLp hL φ‖ ^ 2 +
        ‖edp079H02CurvatureLp hL φ‖ ^ 2 ∧
    ‖edp079H02ValueLp hL φ‖ ^ 2 +
        ‖edp079H02SlopeLp hL φ‖ ^ 2 +
        ‖edp079H02CurvatureLp hL φ‖ ^ 2 ≤
      (L ^ 4 + L ^ 2 + 1) * ‖edp079H02CurvatureLp hL φ‖ ^ 2 := by
  have horders := edp079H02_regular_test_curvature_controls_lower_orders hL φ
  rw [edp079H02ValueLp_norm_sq hL φ, edp079H02SlopeLp_norm_sq hL φ,
    edp079H02CurvatureLp_norm_sq hL φ]
  constructor
  · have hcurv_nonneg :
        0 ≤ ∫ x : ℝ in 0..L, (φ.phixx x) ^ 2 :=
      intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)
    have hvalue_nonneg :
        0 ≤ ∫ x : ℝ in 0..L, (φ.phi x) ^ 2 :=
      intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)
    have hslope_nonneg :
        0 ≤ ∫ x : ℝ in 0..L, (φ.phix x) ^ 2 :=
      intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)
    linarith
  · calc
      (∫ x : ℝ in 0..L, (φ.phi x) ^ 2) +
          (∫ x : ℝ in 0..L, (φ.phix x) ^ 2) +
          (∫ x : ℝ in 0..L, (φ.phixx x) ^ 2) ≤
        L ^ 4 * (∫ x : ℝ in 0..L, (φ.phixx x) ^ 2) +
          L ^ 2 * (∫ x : ℝ in 0..L, (φ.phixx x) ^ 2) +
          (∫ x : ℝ in 0..L, (φ.phixx x) ^ 2) := by
            exact add_le_add (add_le_add horders.2 horders.1) le_rfl
      _ = (L ^ 4 + L ^ 2 + 1) *
          (∫ x : ℝ in 0..L, (φ.phixx x) ^ 2) := by ring

noncomputable def edp079H02CoreChooseTest (hL : 0 < L)
  (z : edp079H02CurvatureCore hL) : EDP079RegularClampedTest L :=
  Classical.choose
  ((edp079H02_curvatureCore_mem_iff hL (z : Lp ℝ 2
    (edp079P4SpaceMeasure L))).mp z.2)

private theorem edp079H02CoreChooseTest_curvature_eq (hL : 0 < L)
  (z : edp079H02CurvatureCore hL) :
  edp079H02CurvatureLp hL (edp079H02CoreChooseTest hL z) =
    (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) :=
  Classical.choose_spec
  ((edp079H02_curvatureCore_mem_iff hL (z : Lp ℝ 2
    (edp079P4SpaceMeasure L))).mp z.2)

/-- The displacement map on the regular curvature core is well-defined and linear. -/
noncomputable def edp079H02CurvatureCoreToValueLp (hL : 0 < L) :
  edp079H02CurvatureCore hL →ₗ[ℝ] Lp ℝ 2
    (edp079P4SpaceMeasure L) where
  toFun z := edp079H02ValueLp hL (edp079H02CoreChooseTest hL z)
  map_add' x y := by
    let φ := edp079H02CoreChooseTest hL x
    let ψ := edp079H02CoreChooseTest hL y
    let φψ := edp079H02AddRegularTests φ ψ
    have hφ : edp079H02CurvatureLp hL φ = (x : Lp ℝ 2
      (edp079P4SpaceMeasure L)) := edp079H02CoreChooseTest_curvature_eq hL x
    have hψ : edp079H02CurvatureLp hL ψ = (y : Lp ℝ 2
      (edp079P4SpaceMeasure L)) := edp079H02CoreChooseTest_curvature_eq hL y
    have hφψ : edp079H02CurvatureLp hL φψ =
      ((x + y : edp079H02CurvatureCore hL) : Lp ℝ 2
        (edp079P4SpaceMeasure L)) := by
      rw [edp079H02_curvatureLp_add, hφ, hψ]
      rfl
    have hchosen : edp079H02CurvatureLp hL
      (edp079H02CoreChooseTest hL (x + y)) =
        ((x + y : edp079H02CurvatureCore hL) : Lp ℝ 2
          (edp079P4SpaceMeasure L)) :=
      edp079H02CoreChooseTest_curvature_eq hL (x + y)
    calc
      edp079H02ValueLp hL (edp079H02CoreChooseTest hL (x + y)) =
          edp079H02ValueLp hL φψ :=
        edp079H02ValueLp_eq_of_curvatureLp_eq hL (hchosen.trans hφψ.symm)
      _ = edp079H02ValueLp hL φ + edp079H02ValueLp hL ψ :=
        edp079H02ValueLp_add hL φ ψ
      _ = edp079H02ValueLp hL (edp079H02CoreChooseTest hL x) +
        edp079H02ValueLp hL (edp079H02CoreChooseTest hL y) := rfl
  map_smul' c x := by
    let φ := edp079H02CoreChooseTest hL x
    let cφ := edp079H02SmulRegularTest c φ
    have hφ : edp079H02CurvatureLp hL φ = (x : Lp ℝ 2
      (edp079P4SpaceMeasure L)) := edp079H02CoreChooseTest_curvature_eq hL x
    have hcφ : edp079H02CurvatureLp hL cφ =
      (c • x : edp079H02CurvatureCore hL) := by
      rw [edp079H02_curvatureLp_smul, hφ]
      rfl
    have hchosen : edp079H02CurvatureLp hL
      (edp079H02CoreChooseTest hL (c • x)) =
        (c • x : edp079H02CurvatureCore hL) :=
      edp079H02CoreChooseTest_curvature_eq hL (c • x)
    calc
      edp079H02ValueLp hL (edp079H02CoreChooseTest hL (c • x)) =
          edp079H02ValueLp hL cφ :=
        edp079H02ValueLp_eq_of_curvatureLp_eq hL (hchosen.trans hcφ.symm)
      _ = c • edp079H02ValueLp hL φ := edp079H02ValueLp_smul hL c φ
      _ = c • edp079H02ValueLp hL (edp079H02CoreChooseTest hL x) := rfl

noncomputable def edp079H02CurvatureCoreToSlopeLp (hL : 0 < L) :
    edp079H02CurvatureCore hL →ₗ[ℝ] Lp ℝ 2
      (edp079P4SpaceMeasure L) where
  toFun z := edp079H02SlopeLp hL (edp079H02CoreChooseTest hL z)
  map_add' x y := by
    let φ := edp079H02CoreChooseTest hL x
    let ψ := edp079H02CoreChooseTest hL y
    let φψ := edp079H02AddRegularTests φ ψ
    have hφ : edp079H02CurvatureLp hL φ =
        (x : Lp ℝ 2 (edp079P4SpaceMeasure L)) :=
      edp079H02CoreChooseTest_curvature_eq hL x
    have hψ : edp079H02CurvatureLp hL ψ =
        (y : Lp ℝ 2 (edp079P4SpaceMeasure L)) :=
      edp079H02CoreChooseTest_curvature_eq hL y
    have hφψ : edp079H02CurvatureLp hL φψ =
        ((x + y : edp079H02CurvatureCore hL) : Lp ℝ 2
          (edp079P4SpaceMeasure L)) := by
      rw [edp079H02_curvatureLp_add, hφ, hψ]
      rfl
    have hchosen : edp079H02CurvatureLp hL
        (edp079H02CoreChooseTest hL (x + y)) =
          ((x + y : edp079H02CurvatureCore hL) : Lp ℝ 2
            (edp079P4SpaceMeasure L)) :=
      edp079H02CoreChooseTest_curvature_eq hL (x + y)
    calc
      edp079H02SlopeLp hL (edp079H02CoreChooseTest hL (x + y)) =
          edp079H02SlopeLp hL φψ :=
        edp079H02SlopeLp_eq_of_curvatureLp_eq hL (hchosen.trans hφψ.symm)
      _ = edp079H02SlopeLp hL φ + edp079H02SlopeLp hL ψ :=
        edp079H02SlopeLp_add hL φ ψ
      _ = edp079H02SlopeLp hL (edp079H02CoreChooseTest hL x) +
          edp079H02SlopeLp hL (edp079H02CoreChooseTest hL y) := rfl
  map_smul' c x := by
    let φ := edp079H02CoreChooseTest hL x
    let cφ := edp079H02SmulRegularTest c φ
    have hφ : edp079H02CurvatureLp hL φ =
        (x : Lp ℝ 2 (edp079P4SpaceMeasure L)) :=
      edp079H02CoreChooseTest_curvature_eq hL x
    have hcφ : edp079H02CurvatureLp hL cφ =
        (c • x : edp079H02CurvatureCore hL) := by
      rw [edp079H02_curvatureLp_smul, hφ]
      rfl
    have hchosen : edp079H02CurvatureLp hL
        (edp079H02CoreChooseTest hL (c • x)) =
          (c • x : edp079H02CurvatureCore hL) :=
      edp079H02CoreChooseTest_curvature_eq hL (c • x)
    calc
      edp079H02SlopeLp hL (edp079H02CoreChooseTest hL (c • x)) =
          edp079H02SlopeLp hL cφ :=
        edp079H02SlopeLp_eq_of_curvatureLp_eq hL (hchosen.trans hcφ.symm)
      _ = c • edp079H02SlopeLp hL φ := edp079H02SlopeLp_smul hL c φ
      _ = c • edp079H02SlopeLp hL (edp079H02CoreChooseTest hL x) := rfl

theorem edp079H02CoreToValueLp_norm_bound (hL : 0 < L)
  (z : edp079H02CurvatureCore hL) :
  ‖edp079H02CurvatureCoreToValueLp hL z‖ ≤
    L ^ 2 * ‖(z : Lp ℝ 2 (edp079P4SpaceMeasure L))‖ := by
    let φ := edp079H02CoreChooseTest hL z
    have hφ : edp079H02CurvatureLp hL φ =
      (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) :=
      edp079H02CoreChooseTest_curvature_eq hL z
    have hpoint := edp079H02_regular_test_curvature_controls_lower_orders hL φ
    have hsq :
        ‖edp079H02ValueLp hL φ‖ ^ 2 ≤
          (L ^ 2 * ‖edp079H02CurvatureLp hL φ‖) ^ 2 := by
      rw [edp079H02ValueLp_norm_sq hL φ]
      calc
        (∫ x : ℝ in 0..L, (φ.phi x) ^ 2) ≤
            L ^ 4 * (∫ x : ℝ in 0..L, (φ.phixx x) ^ 2) := hpoint.2
        _ = L ^ 4 * ‖edp079H02CurvatureLp hL φ‖ ^ 2 := by
          rw [edp079H02CurvatureLp_norm_sq hL φ]
        _ = (L ^ 2 * ‖edp079H02CurvatureLp hL φ‖) ^ 2 := by ring
    have hnonneg : 0 ≤ L ^ 2 * ‖edp079H02CurvatureLp hL φ‖ :=
      mul_nonneg (sq_nonneg L) (norm_nonneg _)
    have hnorm := le_of_sq_le_sq hsq hnonneg
    calc
      ‖edp079H02CurvatureCoreToValueLp hL z‖ =
          ‖edp079H02ValueLp hL φ‖ := rfl
      _ ≤ L ^ 2 * ‖edp079H02CurvatureLp hL φ‖ := hnorm
      _ = L ^ 2 * ‖(z : Lp ℝ 2 (edp079P4SpaceMeasure L))‖ := by rw [hφ]

theorem edp079H02CoreToSlopeLp_norm_bound (hL : 0 < L)
    (z : edp079H02CurvatureCore hL) :
    ‖edp079H02CurvatureCoreToSlopeLp hL z‖ ≤
      L * ‖(z : Lp ℝ 2 (edp079P4SpaceMeasure L))‖ := by
  let φ := edp079H02CoreChooseTest hL z
  have hφ : edp079H02CurvatureLp hL φ =
      (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) :=
    edp079H02CoreChooseTest_curvature_eq hL z
  have hpoint := edp079H02_regular_test_curvature_controls_lower_orders hL φ
  have hsq :
      ‖edp079H02SlopeLp hL φ‖ ^ 2 ≤
        (L * ‖edp079H02CurvatureLp hL φ‖) ^ 2 := by
    rw [edp079H02SlopeLp_norm_sq hL φ]
    calc
      (∫ x : ℝ in 0..L, (φ.phix x) ^ 2) ≤
          L ^ 2 * (∫ x : ℝ in 0..L, (φ.phixx x) ^ 2) := hpoint.1
      _ = L ^ 2 * ‖edp079H02CurvatureLp hL φ‖ ^ 2 := by
        rw [edp079H02CurvatureLp_norm_sq hL φ]
      _ = (L * ‖edp079H02CurvatureLp hL φ‖) ^ 2 := by ring
  have hnonneg : 0 ≤ L * ‖edp079H02CurvatureLp hL φ‖ :=
    mul_nonneg hL.le (norm_nonneg _)
  have hnorm := le_of_sq_le_sq hsq hnonneg
  calc
    ‖edp079H02CurvatureCoreToSlopeLp hL z‖ =
        ‖edp079H02SlopeLp hL φ‖ := rfl
    _ ≤ L * ‖edp079H02CurvatureLp hL φ‖ := hnorm
    _ = L * ‖(z : Lp ℝ 2 (edp079P4SpaceMeasure L))‖ := by rw [hφ]

/-- The curvature core embeds continuously into spatial `L²` by displacement. -/
noncomputable def edp079H02CurvatureCoreToValueLpCLM (hL : 0 < L) :
  edp079H02CurvatureCore hL →L[ℝ] Lp ℝ 2
    (edp079P4SpaceMeasure L) :=
  (edp079H02CurvatureCoreToValueLp hL).mkContinuous (L ^ 2)
    (edp079H02CoreToValueLp_norm_bound hL)

noncomputable def edp079H02CurvatureCoreToSlopeLpCLM (hL : 0 < L) :
    edp079H02CurvatureCore hL →L[ℝ] Lp ℝ 2
      (edp079P4SpaceMeasure L) :=
  (edp079H02CurvatureCoreToSlopeLp hL).mkContinuous L
    (edp079H02CoreToSlopeLp_norm_bound hL)

noncomputable def edp079H02CurvatureCoreIntoCompletion (hL : 0 < L) :
  edp079H02CurvatureCore hL →ₗ[ℝ] edp079H02CurvatureCompletion hL :=
  Submodule.inclusion (edp079H02CurvatureCore hL).le_topologicalClosure

theorem edp079H02CurvatureCoreIntoCompletion_denseRange (hL : 0 < L) :
  DenseRange (edp079H02CurvatureCoreIntoCompletion hL) := by
  change DenseRange (Set.inclusion
    (show (edp079H02CurvatureCore hL : Set (Lp ℝ 2
      (edp079P4SpaceMeasure L))) ⊆
        closure (edp079H02CurvatureCore hL : Set (Lp ℝ 2
          (edp079P4SpaceMeasure L))) from subset_closure))
  rw [denseRange_inclusion_iff]

/-- The displacement map extends linearly and continuously from the curvature
  core to its Hilbert completion. -/
noncomputable def edp079H02CurvatureCompletionToValueLp (hL : 0 < L) :
  edp079H02CurvatureCompletion hL →L[ℝ]
    Lp ℝ 2 (edp079P4SpaceMeasure L) :=
  (edp079H02CurvatureCoreToValueLp hL).extendOfNorm
    (edp079H02CurvatureCoreIntoCompletion hL)

theorem edp079H02_curvatureCompletionToValueLp_norm_bound (hL : 0 < L)
  (z : edp079H02CurvatureCompletion hL) :
  ‖edp079H02CurvatureCompletionToValueLp hL z‖ ≤
    L ^ 2 * ‖z‖ := by
  have hbound := LinearMap.norm_extendOfNorm_apply_le
    (edp079H02CurvatureCoreIntoCompletion_denseRange hL) (L ^ 2)
    (edp079H02CoreToValueLp_norm_bound hL) z
  simpa only [edp079H02CurvatureCompletionToValueLp] using hbound

/-- The slope map extends continuously from the curvature core to its
    Hilbert completion. -/
noncomputable def edp079H02CurvatureCompletionToSlopeLp (hL : 0 < L) :
    edp079H02CurvatureCompletion hL →L[ℝ]
      Lp ℝ 2 (edp079P4SpaceMeasure L) :=
  (edp079H02CurvatureCoreToSlopeLp hL).extendOfNorm
    (edp079H02CurvatureCoreIntoCompletion hL)

theorem edp079H02_curvatureCompletionToSlopeLp_norm_bound (hL : 0 < L)
    (z : edp079H02CurvatureCompletion hL) :
    ‖edp079H02CurvatureCompletionToSlopeLp hL z‖ ≤ L * ‖z‖ := by
  have hbound := LinearMap.norm_extendOfNorm_apply_le
    (edp079H02CurvatureCoreIntoCompletion_denseRange hL) L
    (edp079H02CoreToSlopeLp_norm_bound hL) z
  simpa only [edp079H02CurvatureCompletionToSlopeLp] using hbound

/-- The curvature norm and the full displacement/slope/curvature graph norm
    are quantitatively equivalent on the completion. -/
theorem edp079H02_curvatureCompletion_graph_norm_equiv (hL : 0 < L)
    (z : edp079H02CurvatureCompletion hL) :
    ‖z‖ ^ 2 ≤
        ‖edp079H02CurvatureCompletionToValueLp hL z‖ ^ 2 +
          ‖edp079H02CurvatureCompletionToSlopeLp hL z‖ ^ 2 + ‖z‖ ^ 2 ∧
      ‖edp079H02CurvatureCompletionToValueLp hL z‖ ^ 2 +
          ‖edp079H02CurvatureCompletionToSlopeLp hL z‖ ^ 2 + ‖z‖ ^ 2 ≤
        (L ^ 4 + L ^ 2 + 1) * ‖z‖ ^ 2 := by
  have hvalue := edp079H02_curvatureCompletionToValueLp_norm_bound hL z
  have hslope := edp079H02_curvatureCompletionToSlopeLp_norm_bound hL z
  have hvalueSq :
      ‖edp079H02CurvatureCompletionToValueLp hL z‖ ^ 2 ≤
        (L ^ 2 * ‖z‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hvalue
  have hslopeSq :
      ‖edp079H02CurvatureCompletionToSlopeLp hL z‖ ^ 2 ≤
        (L * ‖z‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hslope
  constructor
  · nlinarith [sq_nonneg (‖edp079H02CurvatureCompletionToValueLp hL z‖),
      sq_nonneg (‖edp079H02CurvatureCompletionToSlopeLp hL z‖)]
  · calc
      ‖edp079H02CurvatureCompletionToValueLp hL z‖ ^ 2 +
          ‖edp079H02CurvatureCompletionToSlopeLp hL z‖ ^ 2 + ‖z‖ ^ 2
          ≤ (L ^ 2 * ‖z‖) ^ 2 + (L * ‖z‖) ^ 2 + ‖z‖ ^ 2 :=
        add_le_add (add_le_add hvalueSq hslopeSq) (le_refl _)
      _ = (L ^ 4 + L ^ 2 + 1) * ‖z‖ ^ 2 := by ring

local instance edp079H02CompactPhysicalInterval (L : ℝ) :
    CompactSpace (Set.Icc (0 : ℝ) L) :=
  isCompact_iff_compactSpace.1 isCompact_Icc

noncomputable def edp079H02ContinuousMapToValueLp (hL : 0 < L)
    (u : ContinuousMap (Set.Icc (0 : ℝ) L) ℝ) :
    Lp ℝ 2 (edp079P4SpaceMeasure L) := by
  let projection : ContinuousMap ℝ (Set.Icc (0 : ℝ) L) :=
    ⟨Set.projIcc 0 L hL.le, continuous_projIcc⟩
  exact (BoundedContinuousFunction.toLp (E := ℝ) (2 : ENNReal)
    (edp079P4SpaceMeasure L) ℝ)
    ((BoundedContinuousFunction.mkOfCompact u).compContinuous projection)

private theorem edp079H02ContinuousMapToValueLp_tendsto
    (hL : 0 < L) {u : ℕ → ContinuousMap (Set.Icc (0 : ℝ) L) ℝ}
    {uLimit : ContinuousMap (Set.Icc (0 : ℝ) L) ℝ}
    (hu : Tendsto u atTop (𝓝 uLimit)) :
    Tendsto (fun n => edp079H02ContinuousMapToValueLp hL (u n))
      atTop (𝓝 (edp079H02ContinuousMapToValueLp hL uLimit)) := by
  let projection : ContinuousMap ℝ (Set.Icc (0 : ℝ) L) :=
    ⟨Set.projIcc 0 L hL.le, continuous_projIcc⟩
  let toLpMap : (ℝ →ᵇ ℝ) →L[ℝ]
      Lp ℝ (2 : ENNReal) (edp079P4SpaceMeasure L) :=
    BoundedContinuousFunction.toLp (E := ℝ) (2 : ENNReal)
      (edp079P4SpaceMeasure L) ℝ
  have hmk : Continuous
      (BoundedContinuousFunction.mkOfCompact :
        ContinuousMap (Set.Icc (0 : ℝ) L) ℝ → (Set.Icc (0 : ℝ) L →ᵇ ℝ)) :=
    (ContinuousMap.isometryEquivBoundedOfCompact
      (Set.Icc (0 : ℝ) L) ℝ).continuous
  have hcomp : Continuous
      (fun f : Set.Icc (0 : ℝ) L →ᵇ ℝ => f.compContinuous projection) :=
    (BoundedContinuousFunction.lipschitz_compContinuous projection).continuous
  have hmap : Continuous
      (fun f : ContinuousMap (Set.Icc (0 : ℝ) L) ℝ =>
        toLpMap ((BoundedContinuousFunction.mkOfCompact f).compContinuous projection)) :=
    toLpMap.continuous.comp (hcomp.comp hmk)
  change Tendsto (fun n => toLpMap
    ((BoundedContinuousFunction.mkOfCompact (u n)).compContinuous projection))
      atTop (𝓝 (toLpMap
        ((BoundedContinuousFunction.mkOfCompact uLimit).compContinuous projection)))
  exact hmap.continuousAt.tendsto.comp hu

private theorem edp079H02ContinuousMapToValueLp_regular_eq
    (hL : 0 < L) (φ : EDP079RegularClampedTest L) :
    edp079H02ContinuousMapToValueLp hL
      (edp079H02ValueContinuousMap hL φ) = edp079H02ValueLp hL φ := by
  let projection : ContinuousMap ℝ (Set.Icc (0 : ℝ) L) :=
    ⟨Set.projIcc 0 L hL.le, continuous_projIcc⟩
  let extended : ℝ →ᵇ ℝ :=
    (BoundedContinuousFunction.mkOfCompact
      (edp079H02ValueContinuousMap hL φ)).compContinuous projection
  change BoundedContinuousFunction.toLp (E := ℝ) (2 : ENNReal)
    (edp079P4SpaceMeasure L) ℝ extended =
    (edp079H02ValueMemLp hL φ).toLp φ.phi
  apply Lp.ext
  filter_upwards [BoundedContinuousFunction.coeFn_toLp
      (E := ℝ) (2 : ENNReal) (edp079P4SpaceMeasure L) ℝ extended,
    (edp079H02ValueMemLp hL φ).coeFn_toLp,
    ae_restrict_mem measurableSet_Icc] with x hext hvalue hx
  rw [hext, hvalue]
  change φ.phi (Set.projIcc 0 L hL.le x) = φ.phi x
  rw [Set.projIcc_of_mem hL.le hx]

/-- The extended `L²` displacement map is exactly the class of the continuous
    representative supplied by the curvature completion construction. -/
theorem edp079H02_curvatureCompletionToValueLp_has_representative
    (hL : 0 < L) (z : edp079H02CurvatureCompletion hL) :
    ∃ u v : ContinuousMap (Set.Icc (0 : ℝ) L) ℝ,
      edp079H02CurvatureCompletionToValueLp hL z =
        edp079H02ContinuousMapToValueLp hL u ∧
      (∀ x : Set.Icc (0 : ℝ) L,
        v x = ∫ y in (0 : ℝ)..x.1,
          (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) y) ∧
      (∀ x : Set.Icc (0 : ℝ) L,
        u x = ∫ y in (0 : ℝ)..x.1,
          (edp079H02ExtendContinuousMap hL v) y) := by
  obtain ⟨φ, u, v, hcurv, hu, hv, hu₀, huL, hv₀, hvL, hderiv,
      hprimitive, hvaluePrimitive⟩ :=
    edp079H02_curvatureCompletion_has_clamped_representatives hL z
  let coreSeq : ℕ → edp079H02CurvatureCore hL :=
    fun n => ⟨edp079H02CurvatureLp hL (φ n),
      (edp079H02_curvatureCore_mem_iff hL
        (edp079H02CurvatureLp hL (φ n))).2 ⟨φ n, rfl⟩⟩
  have hcoreSeq :
      Tendsto (fun n => edp079H02CurvatureCoreIntoCompletion hL (coreSeq n))
        atTop (𝓝 z) := by
    apply tendsto_subtype_rng.2
    change Tendsto (fun n => (coreSeq n : Lp ℝ 2
      (edp079P4SpaceMeasure L))) atTop (𝓝 (z : Lp ℝ 2
        (edp079P4SpaceMeasure L)))
    simpa [coreSeq] using hcurv
  have hJseq :
      Tendsto
        (fun n => edp079H02CurvatureCompletionToValueLp hL
          (edp079H02CurvatureCoreIntoCompletion hL (coreSeq n)))
        atTop (𝓝 (edp079H02CurvatureCompletionToValueLp hL z)) :=
    (edp079H02CurvatureCompletionToValueLp hL).continuous.continuousAt.tendsto
      |>.comp hcoreSeq
  have hJseq' :
      Tendsto (fun n => edp079H02ValueLp hL (φ n))
        atTop (𝓝 (edp079H02CurvatureCompletionToValueLp hL z)) :=
    hJseq.congr' (Filter.Eventually.of_forall fun n => by
      calc
        edp079H02CurvatureCompletionToValueLp hL
            (edp079H02CurvatureCoreIntoCompletion hL (coreSeq n)) =
          edp079H02CurvatureCoreToValueLp hL (coreSeq n) := by
            change (edp079H02CurvatureCoreToValueLp hL).extendOfNorm
              (edp079H02CurvatureCoreIntoCompletion hL)
              (edp079H02CurvatureCoreIntoCompletion hL (coreSeq n)) = _
            exact LinearMap.extendOfNorm_eq
              (edp079H02CurvatureCoreIntoCompletion_denseRange hL)
              ⟨L ^ 2, edp079H02CoreToValueLp_norm_bound hL⟩ (coreSeq n)
        _ = edp079H02ValueLp hL (φ n) := by
            apply edp079H02ValueLp_eq_of_curvatureLp_eq hL
            exact (edp079H02CoreChooseTest_curvature_eq hL (coreSeq n)).trans
              (by rfl))
  have hvalueLp :
      Tendsto (fun n => edp079H02ValueLp hL (φ n))
        atTop (𝓝 (edp079H02ContinuousMapToValueLp hL u)) := by
    exact (edp079H02ContinuousMapToValueLp_tendsto hL hu).congr'
      (Filter.Eventually.of_forall fun n =>
        edp079H02ContinuousMapToValueLp_regular_eq hL (φ n))
  refine ⟨u, v, tendsto_nhds_unique hJseq' hvalueLp,
    hprimitive, hvaluePrimitive⟩

theorem edp079H02_curvatureCompletionToValueLp_eq_of_primitives
    (hL : 0 < L) (z : edp079H02CurvatureCompletion hL)
    (u v : ContinuousMap (Set.Icc (0 : ℝ) L) ℝ)
    (hprimitive : ∀ x : Set.Icc (0 : ℝ) L,
      v x = ∫ y in (0 : ℝ)..x.1,
        (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) y)
    (hvaluePrimitive : ∀ x : Set.Icc (0 : ℝ) L,
      u x = ∫ y in (0 : ℝ)..x.1,
        (edp079H02ExtendContinuousMap hL v) y) :
    edp079H02CurvatureCompletionToValueLp hL z =
      edp079H02ContinuousMapToValueLp hL u := by
  obtain ⟨u₀, v₀, hJ, hprimitive₀, hvaluePrimitive₀⟩ :=
    edp079H02_curvatureCompletionToValueLp_has_representative hL z
  have hv : v = v₀ := by
    ext x
    exact (hprimitive x).trans (hprimitive₀ x).symm
  have hu : u = u₀ := by
    ext x
    rw [hvaluePrimitive x, hvaluePrimitive₀ x, hv]
  rw [hu]
  exact hJ

private theorem edp079H02ContinuousMapToSlopeLp_regular_eq
    (hL : 0 < L) (φ : EDP079RegularClampedTest L) :
    edp079H02ContinuousMapToValueLp hL
      (edp079H02SlopeContinuousMap hL φ) = edp079H02SlopeLp hL φ := by
  let projection : ContinuousMap ℝ (Set.Icc (0 : ℝ) L) :=
    ⟨Set.projIcc 0 L hL.le, continuous_projIcc⟩
  let extended : ℝ →ᵇ ℝ :=
    (BoundedContinuousFunction.mkOfCompact
      (edp079H02SlopeContinuousMap hL φ)).compContinuous projection
  change BoundedContinuousFunction.toLp (E := ℝ) (2 : ENNReal)
    (edp079P4SpaceMeasure L) ℝ extended =
    (edp079H02SlopeMemLp hL φ).toLp φ.phix
  apply Lp.ext
  filter_upwards [BoundedContinuousFunction.coeFn_toLp
      (E := ℝ) (2 : ENNReal) (edp079P4SpaceMeasure L) ℝ extended,
    (edp079H02SlopeMemLp hL φ).coeFn_toLp,
    ae_restrict_mem measurableSet_Icc] with x hext hslope hx
  rw [hext, hslope]
  change φ.phix (Set.projIcc 0 L hL.le x) = φ.phix x
  rw [Set.projIcc_of_mem hL.le hx]

/-- The extended slope map has the same continuous primitive representative
as the completed curvature. -/
theorem edp079H02_curvatureCompletionToSlopeLp_has_representative
    (hL : 0 < L) (z : edp079H02CurvatureCompletion hL) :
    ∃ u v : ContinuousMap (Set.Icc (0 : ℝ) L) ℝ,
      edp079H02CurvatureCompletionToValueLp hL z =
        edp079H02ContinuousMapToValueLp hL u ∧
      edp079H02CurvatureCompletionToSlopeLp hL z =
        edp079H02ContinuousMapToValueLp hL v ∧
      (∀ x : Set.Icc (0 : ℝ) L,
        v x = ∫ y in (0 : ℝ)..x.1,
          (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) y) ∧
      (∀ x : Set.Icc (0 : ℝ) L,
        u x = ∫ y in (0 : ℝ)..x.1,
          (edp079H02ExtendContinuousMap hL v) y) := by
  obtain ⟨φ, u, v, hcurv, hu, hv, hu₀, huL, hv₀, hvL, hderiv,
      hprimitive, hvaluePrimitive⟩ :=
    edp079H02_curvatureCompletion_has_clamped_representatives hL z
  let coreSeq : ℕ → edp079H02CurvatureCore hL :=
    fun n => ⟨edp079H02CurvatureLp hL (φ n),
      (edp079H02_curvatureCore_mem_iff hL
        (edp079H02CurvatureLp hL (φ n))).2 ⟨φ n, rfl⟩⟩
  have hcoreSeq :
      Tendsto (fun n => edp079H02CurvatureCoreIntoCompletion hL (coreSeq n))
        atTop (𝓝 z) := by
    apply tendsto_subtype_rng.2
    change Tendsto (fun n => (coreSeq n : Lp ℝ 2
      (edp079P4SpaceMeasure L))) atTop (𝓝 (z : Lp ℝ 2
        (edp079P4SpaceMeasure L)))
    simpa [coreSeq] using hcurv
  have hSseq :
      Tendsto
        (fun n => edp079H02CurvatureCompletionToSlopeLp hL
          (edp079H02CurvatureCoreIntoCompletion hL (coreSeq n)))
        atTop (𝓝 (edp079H02CurvatureCompletionToSlopeLp hL z)) :=
    (edp079H02CurvatureCompletionToSlopeLp hL).continuous.continuousAt.tendsto
      |>.comp hcoreSeq
  have hSseq' :
      Tendsto (fun n => edp079H02SlopeLp hL (φ n))
        atTop (𝓝 (edp079H02CurvatureCompletionToSlopeLp hL z)) :=
    hSseq.congr' (Filter.Eventually.of_forall fun n => by
      calc
        edp079H02CurvatureCompletionToSlopeLp hL
            (edp079H02CurvatureCoreIntoCompletion hL (coreSeq n)) =
          edp079H02CurvatureCoreToSlopeLp hL (coreSeq n) := by
            change (edp079H02CurvatureCoreToSlopeLp hL).extendOfNorm
              (edp079H02CurvatureCoreIntoCompletion hL)
              (edp079H02CurvatureCoreIntoCompletion hL (coreSeq n)) = _
            exact LinearMap.extendOfNorm_eq
              (edp079H02CurvatureCoreIntoCompletion_denseRange hL)
              ⟨L, edp079H02CoreToSlopeLp_norm_bound hL⟩ (coreSeq n)
        _ = edp079H02SlopeLp hL (φ n) := by
            apply edp079H02SlopeLp_eq_of_curvatureLp_eq hL
            exact (edp079H02CoreChooseTest_curvature_eq hL (coreSeq n)).trans
              (by rfl))
  have hslopeLp :
      Tendsto (fun n => edp079H02SlopeLp hL (φ n))
        atTop (𝓝 (edp079H02ContinuousMapToValueLp hL v)) := by
    exact (edp079H02ContinuousMapToValueLp_tendsto hL hv).congr'
      (Filter.Eventually.of_forall fun n =>
        edp079H02ContinuousMapToSlopeLp_regular_eq hL (φ n))
  exact ⟨u, v, edp079H02_curvatureCompletionToValueLp_eq_of_primitives
    hL z u v hprimitive hvaluePrimitive, tendsto_nhds_unique hSseq' hslopeLp,
    hprimitive, hvaluePrimitive⟩

/-- The displacement and slope representatives satisfy the first weak
    derivative identity against every regular clamped test. -/
theorem edp079H02_curvatureCompletion_value_weak_derivative
    (hL : 0 < L) (z : edp079H02CurvatureCompletion hL)
    (ψ : EDP079RegularClampedTest L) :
    ∃ u v : ContinuousMap (Set.Icc (0 : ℝ) L) ℝ,
      edp079H02CurvatureCompletionToValueLp hL z =
        edp079H02ContinuousMapToValueLp hL u ∧
      (∀ x : Set.Icc (0 : ℝ) L,
        v x = ∫ y in (0 : ℝ)..x.1,
          (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) y) ∧
      (∀ x : Set.Icc (0 : ℝ) L,
        u x = ∫ y in (0 : ℝ)..x.1,
          (edp079H02ExtendContinuousMap hL v) y) ∧
      (∫ x : ℝ in 0..L,
          (edp079H02ExtendContinuousMap hL u x) * ψ.phix x =
        -∫ x : ℝ in 0..L,
          (edp079H02ExtendContinuousMap hL v x) * ψ.phi x) := by
  obtain ⟨φseq, u, v, hcurv, hu, hv, hu₀, huL, hv₀, hvL,
      hderiv, hprimitive, hvaluePrimitive⟩ :=
    edp079H02_curvatureCompletion_has_clamped_representatives hL z
  have hJ := edp079H02_curvatureCompletionToValueLp_eq_of_primitives
    hL z u v hprimitive hvaluePrimitive
  let uExt := edp079H02ExtendContinuousMap hL u
  let vExt := edp079H02ExtendContinuousMap hL v
  have huExt_zero : uExt 0 = 0 := by
    change u (Set.projIcc 0 L hL.le 0) = 0
    rw [Set.projIcc_of_mem hL.le (show (0 : ℝ) ∈ Set.Icc 0 L from
      ⟨le_rfl, hL.le⟩)]
    exact hu₀
  have huExt_end : uExt L = 0 := by
    change u (Set.projIcc 0 L hL.le L) = 0
    rw [Set.projIcc_of_mem hL.le (show L ∈ Set.Icc 0 L from
      ⟨hL.le, le_rfl⟩)]
    exact huL
  have huExt_cont : ContinuousOn uExt (Set.uIcc (0 : ℝ) L) :=
    uExt.continuous.continuousOn.mono (Set.subset_univ _)
  have hvExt_cont : ContinuousOn vExt (Set.uIcc (0 : ℝ) L) :=
    vExt.continuous.continuousOn.mono (Set.subset_univ _)
  have hψ_cont : ContinuousOn ψ.phi (Set.uIcc (0 : ℝ) L) := by
    simpa only [Set.uIcc_of_le hL.le] using ψ.phi_continuousOn
  have hψx_cont : ContinuousOn ψ.phix (Set.uIcc (0 : ℝ) L) := by
    simpa only [Set.uIcc_of_le hL.le] using ψ.phix_continuousOn
  have hvExt_int : IntervalIntegrable vExt volume 0 L :=
    hvExt_cont.intervalIntegrable
  have hψx_int : IntervalIntegrable ψ.phix volume 0 L :=
    hψx_cont.intervalIntegrable
  have hparts :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
      huExt_cont hψ_cont
      (fun x hx => (hderiv x (by
        simpa [min_eq_left hL.le, max_eq_right hL.le] using hx)).hasDerivWithinAt)
      (fun x hx => (ψ.hasDerivAt_phi x).hasDerivWithinAt)
      hvExt_int hψx_int
  refine ⟨u, v, hJ, hprimitive, hvaluePrimitive, ?_⟩
  simpa [uExt, vExt, huExt_zero, huExt_end, ψ.phi_zero_left,
    ψ.phi_zero_right] using hparts

/-- The slope representative has the completed curvature as its weak
    derivative against regular clamped tests. -/
theorem edp079H02_curvatureCompletion_slope_weak_derivative
    (hL : 0 < L) (z : edp079H02CurvatureCompletion hL)
    (ψ : EDP079RegularClampedTest L) :
    ∃ u v : ContinuousMap (Set.Icc (0 : ℝ) L) ℝ,
      edp079H02CurvatureCompletionToValueLp hL z =
        edp079H02ContinuousMapToValueLp hL u ∧
      (∀ x : Set.Icc (0 : ℝ) L,
        v x = ∫ y in (0 : ℝ)..x.1,
          (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) y) ∧
      (∀ x : Set.Icc (0 : ℝ) L,
        u x = ∫ y in (0 : ℝ)..x.1,
          (edp079H02ExtendContinuousMap hL v) y) ∧
      (∫ x : ℝ in 0..L,
          (edp079H02ExtendContinuousMap hL v x) * ψ.phix x =
        -∫ x : ℝ in 0..L,
          (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) x * ψ.phi x) := by
  obtain ⟨φseq, u, v, hcurv, hu, hv, hu₀, huL, hv₀, hvL,
      hderiv, hprimitive, hvaluePrimitive⟩ :=
    edp079H02_curvatureCompletion_has_clamped_representatives hL z
  have hJ := edp079H02_curvatureCompletionToValueLp_eq_of_primitives
    hL z u v hprimitive hvaluePrimitive
  let zfun : ℝ → ℝ :=
    fun x => (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) x
  have hzMem : MemLp zfun 2 (edp079P4SpaceMeasure L) := by
    change MemLp (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) 2
      (edp079P4SpaceMeasure L)
    exact Lp.memLp _
  have hzIntegrable :
      Integrable zfun (edp079P4SpaceMeasure L) := by
    rw [← memLp_one_iff_integrable]
    exact hzMem.mono_exponent (by norm_num)
  have hzInterval : IntervalIntegrable zfun volume 0 L := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).2
    change Integrable zfun (edp079P4SpaceMeasure L)
    exact hzIntegrable
  let vExt := edp079H02ExtendContinuousMap hL v
  let primitive : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, zfun y
  have hprimitiveAC :
      AbsolutelyContinuousOnInterval primitive 0 L := by
    simpa [primitive] using
      hzInterval.absolutelyContinuousOnInterval_intervalIntegral
        (c := 0) (by simp [Set.uIcc_of_le hL.le]; exact hL.le)
  have hprimitive_eq_v :
      Set.EqOn primitive vExt (Set.uIcc (0 : ℝ) L) := by
    intro x hx
    have hxIcc : x ∈ Set.Icc (0 : ℝ) L := by
      simpa only [Set.uIcc_of_le hL.le] using hx
    have hvalue := hprimitive ⟨x, hxIcc.1, hxIcc.2⟩
    change (∫ y in (0 : ℝ)..x, zfun y) =
      v (Set.projIcc 0 L hL.le x)
    rw [Set.projIcc_of_mem hL.le hxIcc]
    exact hvalue.symm
  have hvAC : AbsolutelyContinuousOnInterval vExt 0 L :=
    hprimitiveAC.congr hprimitive_eq_v
  have hψC1 : ContDiffOn ℝ 1 ψ.phi (Set.Icc (0 : ℝ) L) := by
    apply (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hL)).2
    constructor
    · intro x hx
      exact (ψ.hasDerivAt_phi x).differentiableAt.differentiableWithinAt
    · have hderivWithin :
          Set.EqOn (derivWithin ψ.phi (Set.Icc (0 : ℝ) L)) ψ.phix
            (Set.Icc (0 : ℝ) L) := by
        intro x hx
        exact (ψ.hasDerivAt_phi x).hasDerivWithinAt.derivWithin
          ((uniqueDiffOn_Icc hL).uniqueDiffWithinAt hx)
      have hψxCont : ContinuousOn ψ.phix (Set.Icc (0 : ℝ) L) := by
        simpa only [Set.uIcc_of_le hL.le] using ψ.phix_continuousOn
      exact hψxCont.congr hderivWithin
  have hψC1' : ContDiffOn ℝ 1 ψ.phi (Set.uIcc (0 : ℝ) L) := by
    simpa only [Set.uIcc_of_le hL.le] using hψC1
  have hψAC : AbsolutelyContinuousOnInterval ψ.phi 0 L :=
    hψC1'.absolutelyContinuousOnInterval
  have hvExt_zero : vExt 0 = 0 := by
    change v (Set.projIcc 0 L hL.le 0) = 0
    rw [Set.projIcc_of_mem hL.le (show (0 : ℝ) ∈ Set.Icc 0 L from
      ⟨le_rfl, hL.le⟩)]
    exact hv₀
  have hvExt_end : vExt L = 0 := by
    change v (Set.projIcc 0 L hL.le L) = 0
    rw [Set.projIcc_of_mem hL.le (show L ∈ Set.Icc 0 L from
      ⟨hL.le, le_rfl⟩)]
    exact hvL
  have hderivAE : ∀ᵐ x ∂volume,
      x ∈ Set.Icc (0 : ℝ) L → deriv vExt x = zfun x := by
    filter_upwards [hzInterval.ae_hasDerivAt_integral,
      volume.ae_ne (0 : ℝ), volume.ae_ne L] with x hdiff hx0 hxL hxIcc
    have hxInterior : x ∈ Set.Ioo (0 : ℝ) L :=
      ⟨lt_of_le_of_ne hxIcc.1 (Ne.symm hx0),
        lt_of_le_of_ne hxIcc.2 hxL⟩
    have hxU : x ∈ Set.uIcc (0 : ℝ) L := by
      simpa only [Set.uIcc_of_le hL.le] using hxIcc
    have hbase : HasDerivAt primitive (zfun x) x := by
      simpa [primitive] using
        hdiff hxU 0 (by simp [hL.le])
    have heq : vExt =ᶠ[𝓝 x] primitive := by
      filter_upwards [Ioo_mem_nhds hxInterior.1 hxInterior.2] with y hy
      have hyIcc : y ∈ Set.Icc (0 : ℝ) L :=
        ⟨le_of_lt hy.1, le_of_lt hy.2⟩
      have hvalue := hprimitive ⟨y, hyIcc.1, hyIcc.2⟩
      change v (Set.projIcc 0 L hL.le y) = ∫ t in (0 : ℝ)..y, zfun t
      rw [Set.projIcc_of_mem hL.le hyIcc]
      exact hvalue
    exact (hbase.congr_of_eventuallyEq heq).deriv
  have hderivIntegral :
      ∫ x : ℝ in 0..L, deriv vExt x * ψ.phi x =
        ∫ x : ℝ in 0..L, zfun x * ψ.phi x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hderivAE] with x hx hxin
    have hxin' : x ∈ Set.Ioc (0 : ℝ) L := by
      simpa [Set.uIoc_of_le hL.le] using hxin
    exact congrArg (fun q : ℝ => q * ψ.phi x) (hx
      ⟨le_of_lt hxin'.1, hxin'.2⟩)
  have hparts := hvAC.integral_mul_deriv_eq_deriv_mul hψAC
  have hψderiv : deriv ψ.phi = ψ.phix := by
    funext x
    exact (ψ.hasDerivAt_phi x).deriv
  rw [hψderiv] at hparts
  have hparts' :
      ∫ x : ℝ in 0..L, vExt x * ψ.phix x =
        vExt L * ψ.phi L - vExt 0 * ψ.phi 0 -
          ∫ x : ℝ in 0..L, deriv vExt x * ψ.phi x := hparts
  rw [hderivIntegral, hvExt_end, hvExt_zero,
    ψ.phi_zero_right, ψ.phi_zero_left] at hparts'
  refine ⟨u, v, hJ, hprimitive, hvaluePrimitive, ?_⟩
  simpa using hparts'

/-- A zero displacement representative forces its curvature coordinate to vanish. -/
theorem edp079H02_curvatureCompletionToValueLp_eq_zero
    (hL : 0 < L) (z : edp079H02CurvatureCompletion hL)
    (hzero : edp079H02CurvatureCompletionToValueLp hL z = 0) : z = 0 := by
  obtain ⟨φseq, u, v, hcurv, hu, hv, hu₀, huL, hv₀, hvL,
      hderiv, hprimitive, hvaluePrimitive⟩ :=
    edp079H02_curvatureCompletion_has_clamped_representatives hL z
  have hJ := edp079H02_curvatureCompletionToValueLp_eq_of_primitives
    hL z u v hprimitive hvaluePrimitive
  have hrepresentative :
      edp079H02ContinuousMapToValueLp hL u = 0 := by
    rw [← hJ, hzero]
  let projection : ContinuousMap ℝ (Set.Icc (0 : ℝ) L) :=
    ⟨Set.projIcc 0 L hL.le, continuous_projIcc⟩
  let bcf : ℝ →ᵇ ℝ :=
    (BoundedContinuousFunction.mkOfCompact u).compContinuous projection
  have htoLp :
      BoundedContinuousFunction.toLp (E := ℝ) (2 : ENNReal)
        (edp079P4SpaceMeasure L) ℝ bcf = 0 := by
    simpa [edp079H02ContinuousMapToValueLp, projection, bcf] using
      hrepresentative
  have htoLp_ae :
      (BoundedContinuousFunction.toLp (E := ℝ) (2 : ENNReal)
        (edp079P4SpaceMeasure L) ℝ bcf : ℝ → ℝ) =ᵐ[
          edp079P4SpaceMeasure L] 0 := by
    rw [htoLp]
    exact Lp.coeFn_zero ℝ (2 : ENNReal) (edp079P4SpaceMeasure L)
  have hbcf_ae :
      (bcf : ℝ → ℝ) =ᵐ[edp079P4SpaceMeasure L] 0 :=
    (BoundedContinuousFunction.coeFn_toLp
      (E := ℝ) (2 : ENNReal) (edp079P4SpaceMeasure L) ℝ bcf).symm.trans
      htoLp_ae
  have hbcf_zero :
      Set.EqOn (bcf : ℝ → ℝ) 0 (Set.Icc (0 : ℝ) L) :=
    MeasureTheory.Measure.eqOn_Icc_of_ae_eq (μ := volume)
      (Ne.symm (ne_of_gt hL)) hbcf_ae
      (bcf.continuous.continuousOn.mono (Set.subset_univ _))
      continuousOn_const
  let uExt := edp079H02ExtendContinuousMap hL u
  let vExt := edp079H02ExtendContinuousMap hL v
  have hbcf_eq_uExt (x : ℝ) : bcf x = uExt x := rfl
  have huExt_zero : ∀ x ∈ Set.Icc (0 : ℝ) L, uExt x = 0 := by
    intro x hx
    rw [← hbcf_eq_uExt x]
    exact hbcf_zero hx
  have hvExt_zero_interior : ∀ x ∈ Set.Ioo (0 : ℝ) L, vExt x = 0 := by
    intro x hx
    have hzeroEventually : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 x] uExt := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      have hyIcc : y ∈ Set.Icc (0 : ℝ) L :=
        ⟨le_of_lt hy.1, le_of_lt hy.2⟩
      simp [huExt_zero y hyIcc]
    have hzeroDeriv :
        HasDerivAt (fun _ : ℝ => (0 : ℝ)) (vExt x) x :=
      (hderiv x hx).congr_of_eventuallyEq hzeroEventually
    exact ((hasDerivAt_const x (0 : ℝ)).unique hzeroDeriv).symm
  have hvExt_zero : ∀ x ∈ Set.Icc (0 : ℝ) L, vExt x = 0 := by
    intro x hx
    by_cases h0 : x = 0
    · subst x
      change v (Set.projIcc 0 L hL.le 0) = 0
      rw [Set.projIcc_of_mem hL.le (show (0 : ℝ) ∈ Set.Icc 0 L from
        ⟨le_rfl, hL.le⟩)]
      exact hv₀
    by_cases hLx : x = L
    · subst x
      change v (Set.projIcc 0 L hL.le L) = 0
      rw [Set.projIcc_of_mem hL.le (show L ∈ Set.Icc 0 L from
        ⟨hL.le, le_rfl⟩)]
      exact hvL
    exact hvExt_zero_interior x
      ⟨lt_of_le_of_ne hx.1 (Ne.symm h0), lt_of_le_of_ne hx.2 hLx⟩
  have hprimitive_zero :
      ∀ x : Set.Icc (0 : ℝ) L,
        ∫ y in (0 : ℝ)..x.1,
          (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) y = 0 := by
    intro x
    have hvx : v x = 0 := by
      have h := hvExt_zero x.1 x.2
      change v (Set.projIcc 0 L hL.le x.1) = 0 at h
      simpa only [Set.projIcc_of_mem hL.le x.2] using h
    rw [← hprimitive x, hvx]
  let zfun : ℝ → ℝ :=
    fun x => (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) x
  have hzMem : MemLp zfun 2 (edp079P4SpaceMeasure L) := by
    change MemLp (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) 2
      (edp079P4SpaceMeasure L)
    exact Lp.memLp _
  have hzIntegrable :
      Integrable zfun (edp079P4SpaceMeasure L) := by
    rw [← memLp_one_iff_integrable]
    exact hzMem.mono_exponent (by norm_num)
  have hzInterval : IntervalIntegrable zfun volume 0 L := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).2
    change Integrable zfun (edp079P4SpaceMeasure L)
    exact hzIntegrable
  let primitive : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, zfun y
  have hprimitive_ae :
      ∀ᵐ x ∂volume,
        x ∈ Set.Icc (0 : ℝ) L → zfun x = 0 := by
    filter_upwards [hzInterval.ae_hasDerivAt_integral,
      volume.ae_ne (0 : ℝ), volume.ae_ne L] with x hdiff hx0 hxL hxIcc
    have hxInterior : x ∈ Set.Ioo (0 : ℝ) L :=
      ⟨lt_of_le_of_ne hxIcc.1 (Ne.symm hx0),
        lt_of_le_of_ne hxIcc.2 hxL⟩
    have hxU : x ∈ Set.uIcc (0 : ℝ) L := by
      simpa only [Set.uIcc_of_le hL.le] using hxIcc
    have hbase : HasDerivAt primitive (zfun x) x := by
      simpa [primitive] using
        hdiff hxU 0 (by simp [hL.le])
    have hzeroEventually : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 x] primitive := by
      filter_upwards [Ioo_mem_nhds hxInterior.1 hxInterior.2] with y hy
      have hyIcc : y ∈ Set.Icc (0 : ℝ) L :=
        ⟨le_of_lt hy.1, le_of_lt hy.2⟩
      have hzero := hprimitive_zero ⟨y, hyIcc.1, hyIcc.2⟩
      simpa [primitive] using hzero.symm
    have hzeroDeriv : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (zfun x) x :=
      hbase.congr_of_eventuallyEq hzeroEventually
    exact ((hasDerivAt_const x (0 : ℝ)).unique hzeroDeriv).symm
  have hz_zero_ae :
      (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) =ᵐ[
        edp079P4SpaceMeasure L] 0 := by
    apply (ae_restrict_iff' measurableSet_Icc).2
    filter_upwards [hprimitive_ae] with x hx hxIcc
    exact hx hxIcc
  have hzZero : z = 0 := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hz_zero_ae,
      Lp.coeFn_zero ℝ (2 : ENNReal) (edp079P4SpaceMeasure L)] with x hx hzero
    change (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) x =
      (0 : Lp ℝ 2 (edp079P4SpaceMeasure L)) x
    rw [hx, hzero]
  exact hzZero

/-- The displacement map from the curvature completion is injective. -/
theorem edp079H02_curvatureCompletionToValueLp_injective (hL : 0 < L) :
    Function.Injective (edp079H02CurvatureCompletionToValueLp hL) := by
  intro z₁ z₂ hvalue
  have hzero :
      edp079H02CurvatureCompletionToValueLp hL (z₁ - z₂) = 0 := by
    rw [map_sub, hvalue, sub_self]
  have hz := edp079H02_curvatureCompletionToValueLp_eq_zero hL
    (z₁ - z₂) hzero
  exact sub_eq_zero.mp hz

/-- Every regular clamped displacement lies in the range of the completed map. -/
theorem edp079H02_regular_displacement_mem_curvatureCompletion_range
    (hL : 0 < L) (φ : EDP079RegularClampedTest L) :
    ∃ z : edp079H02CurvatureCompletion hL,
      edp079H02CurvatureCompletionToValueLp hL z =
        edp079H02ValueLp hL φ := by
  let c : edp079H02CurvatureCore hL :=
    ⟨edp079H02CurvatureLp hL φ,
      (edp079H02_curvatureCore_mem_iff hL
        (edp079H02CurvatureLp hL φ)).2 ⟨φ, rfl⟩⟩
  refine ⟨edp079H02CurvatureCoreIntoCompletion hL c, ?_⟩
  have hrestrict :
      edp079H02CurvatureCompletionToValueLp hL
          (edp079H02CurvatureCoreIntoCompletion hL c) =
        edp079H02CurvatureCoreToValueLp hL c := by
    change (edp079H02CurvatureCoreToValueLp hL).extendOfNorm
      (edp079H02CurvatureCoreIntoCompletion hL)
      (edp079H02CurvatureCoreIntoCompletion hL c) = _
    exact LinearMap.extendOfNorm_eq
      (edp079H02CurvatureCoreIntoCompletion_denseRange hL)
      ⟨L ^ 2, edp079H02CoreToValueLp_norm_bound hL⟩ c
  rw [hrestrict]
  change edp079H02ValueLp hL
    (edp079H02CoreChooseTest hL c) = edp079H02ValueLp hL φ
  apply edp079H02ValueLp_eq_of_curvatureLp_eq hL
  rw [edp079H02CoreChooseTest_curvature_eq]

/-- The completed inclusion maps the curvature of a regular test to its value. -/
theorem edp079H02_regular_curvatureCompletionToValueLp
    (hL : 0 < L) (φ : EDP079RegularClampedTest L) :
    edp079H02CurvatureCompletionToValueLp hL
      (edp079H02CurvatureCoreIntoCompletion hL
        ⟨edp079H02CurvatureLp hL φ, Submodule.subset_span ⟨φ, rfl⟩⟩) =
      edp079H02ValueLp hL φ := by
  let c : edp079H02CurvatureCore hL :=
    ⟨edp079H02CurvatureLp hL φ, Submodule.subset_span ⟨φ, rfl⟩⟩
  have hrestrict :
      edp079H02CurvatureCompletionToValueLp hL
          (edp079H02CurvatureCoreIntoCompletion hL c) =
        edp079H02CurvatureCoreToValueLp hL c := by
    change (edp079H02CurvatureCoreToValueLp hL).extendOfNorm
      (edp079H02CurvatureCoreIntoCompletion hL)
      (edp079H02CurvatureCoreIntoCompletion hL c) = _
    exact LinearMap.extendOfNorm_eq
      (edp079H02CurvatureCoreIntoCompletion_denseRange hL)
      ⟨L ^ 2, edp079H02CoreToValueLp_norm_bound hL⟩ c
  rw [hrestrict]
  change edp079H02ValueLp hL (edp079H02CoreChooseTest hL c) = edp079H02ValueLp hL φ
  apply edp079H02ValueLp_eq_of_curvatureLp_eq hL
  rw [edp079H02CoreChooseTest_curvature_eq]

/-- The completed slope map extends the slope of each regular test. -/
theorem edp079H02_regular_curvatureCompletionToSlopeLp
    (hL : 0 < L) (φ : EDP079RegularClampedTest L) :
    edp079H02CurvatureCompletionToSlopeLp hL
      (edp079H02CurvatureCoreIntoCompletion hL
        ⟨edp079H02CurvatureLp hL φ, Submodule.subset_span ⟨φ, rfl⟩⟩) =
      edp079H02SlopeLp hL φ := by
  let c : edp079H02CurvatureCore hL :=
    ⟨edp079H02CurvatureLp hL φ, Submodule.subset_span ⟨φ, rfl⟩⟩
  have hrestrict :
      edp079H02CurvatureCompletionToSlopeLp hL
          (edp079H02CurvatureCoreIntoCompletion hL c) =
        edp079H02CurvatureCoreToSlopeLp hL c := by
    change (edp079H02CurvatureCoreToSlopeLp hL).extendOfNorm
      (edp079H02CurvatureCoreIntoCompletion hL)
      (edp079H02CurvatureCoreIntoCompletion hL c) = _
    exact LinearMap.extendOfNorm_eq
      (edp079H02CurvatureCoreIntoCompletion_denseRange hL)
      ⟨L, edp079H02CoreToSlopeLp_norm_bound hL⟩ c
  rw [hrestrict]
  change edp079H02SlopeLp hL (edp079H02CoreChooseTest hL c) = edp079H02SlopeLp hL φ
  apply edp079H02SlopeLp_eq_of_curvatureLp_eq hL
  rw [edp079H02CoreChooseTest_curvature_eq]

private noncomputable def edp079H02BoundaryCutoffBase
    (L : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  1 - (1 - x / L) ^ (n + 2) - (x / L) ^ (n + 2)

private noncomputable def edp079H02BoundaryCutoff (L : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (edp079H02BoundaryCutoffBase L n x) ^ 2

private theorem edp079H02BoundaryCutoffBase_contDiff (L : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (edp079H02BoundaryCutoffBase L n) := by
  unfold edp079H02BoundaryCutoffBase
  fun_prop

private theorem edp079H02BoundaryCutoff_contDiff (L : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (edp079H02BoundaryCutoff L n) := by
  unfold edp079H02BoundaryCutoff
  exact (edp079H02BoundaryCutoffBase_contDiff L n).pow 2

private theorem edp079H02BoundaryCutoff_zero (_hL : 0 < L) (n : ℕ) :
    edp079H02BoundaryCutoff L n 0 = 0 ∧
      deriv (edp079H02BoundaryCutoff L n) 0 = 0 := by
  have hbaseCont : ContDiff ℝ 1 (edp079H02BoundaryCutoffBase L n) :=
    (edp079H02BoundaryCutoffBase_contDiff L n).of_le (by norm_num)
  have hbase : HasDerivAt (edp079H02BoundaryCutoffBase L n)
      (deriv (edp079H02BoundaryCutoffBase L n) 0) 0 :=
    (hbaseCont.differentiable (by norm_num) 0).hasDerivAt
  have hval : edp079H02BoundaryCutoffBase L n 0 = 0 := by
    simp [edp079H02BoundaryCutoffBase]
  have hpow := hbase.pow 2
  have hderiv : deriv (edp079H02BoundaryCutoff L n) 0 = 0 := by
    have h := hpow.deriv
    change deriv (edp079H02BoundaryCutoffBase L n ^ 2) 0 = 0
    simpa [hval] using h
  exact ⟨by simp [edp079H02BoundaryCutoff, hval], hderiv⟩

private theorem edp079H02BoundaryCutoff_right (hL : 0 < L) (n : ℕ) :
    edp079H02BoundaryCutoff L n L = 0 ∧
      deriv (edp079H02BoundaryCutoff L n) L = 0 := by
  have hbaseCont : ContDiff ℝ 1 (edp079H02BoundaryCutoffBase L n) :=
    (edp079H02BoundaryCutoffBase_contDiff L n).of_le (by norm_num)
  have hbase : HasDerivAt (edp079H02BoundaryCutoffBase L n)
      (deriv (edp079H02BoundaryCutoffBase L n) L) L :=
    (hbaseCont.differentiable (by norm_num) L).hasDerivAt
  have hval : edp079H02BoundaryCutoffBase L n L = 0 := by
    have hLne : L ≠ 0 := ne_of_gt hL
    simp [edp079H02BoundaryCutoffBase, hLne]
  have hpow := hbase.pow 2
  have hderiv : deriv (edp079H02BoundaryCutoff L n) L = 0 := by
    have h := hpow.deriv
    change deriv (edp079H02BoundaryCutoffBase L n ^ 2) L = 0
    simpa [hval] using h
  exact ⟨by simp [edp079H02BoundaryCutoff, hval], hderiv⟩

private theorem edp079H02BoundaryCutoff_bounds
    (hL : 0 < L) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) L) :
    0 ≤ edp079H02BoundaryCutoff L n x ∧
      edp079H02BoundaryCutoff L n x ≤ 1 := by
  let t := x / L
  have ht0 : 0 ≤ t := div_nonneg hx.1 hL.le
  have ht1 : t ≤ 1 := (div_le_one hL).2 hx.2
  have hpow_le_self (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
      a ^ (n + 2) ≤ a := by
    have hne : n + 2 ≠ 0 := by omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
    rw [hk, pow_succ]
    calc
      a ^ k * a ≤ 1 * a :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ ha0 ha1) ha0
      _ = a := one_mul a
  have hpowa := hpow_le_self t ht0 ht1
  have hpowb := hpow_le_self (1 - t) (by linarith) (by linarith)
  have hbase_nonneg :
      0 ≤ 1 - (1 - t) ^ (n + 2) - t ^ (n + 2) := by
    linarith
  have hbase_le_one :
      1 - (1 - t) ^ (n + 2) - t ^ (n + 2) ≤ 1 := by
    have ha_nonneg : 0 ≤ (1 - t) ^ (n + 2) := pow_nonneg (by linarith) _
    have hb_nonneg : 0 ≤ t ^ (n + 2) := pow_nonneg ht0 _
    linarith
  rw [edp079H02BoundaryCutoff]
  change 0 ≤ (1 - (1 - t) ^ (n + 2) - t ^ (n + 2)) ^ 2 ∧
    (1 - (1 - t) ^ (n + 2) - t ^ (n + 2)) ^ 2 ≤ 1
  constructor
  · positivity
  · exact pow_le_one₀ hbase_nonneg hbase_le_one

private noncomputable def edp079H02CutoffRegularTest
    (hL : 0 < L) (n : ℕ) (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) :
    EDP079RegularClampedTest L := by
  let f := edp079H02BoundaryCutoff L n * g
  have hf : ContDiff ℝ ∞ f := (edp079H02BoundaryCutoff_contDiff L n).mul hg
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hcut1 : ContDiff ℝ 1 (edp079H02BoundaryCutoff L n) :=
    (edp079H02BoundaryCutoff_contDiff L n).of_le (by norm_num)
  have hleft := edp079H02BoundaryCutoff_zero hL n
  have hright := edp079H02BoundaryCutoff_right hL n
  have hderiv_left : deriv f 0 = 0 := by
    have h := ((hcut1.differentiable (by norm_num) 0).hasDerivAt).mul
      ((hg1.differentiable (by norm_num) 0).hasDerivAt)
    have h' := h.deriv
    simpa [f, hleft.1, hleft.2] using h'
  have hderiv_right : deriv f L = 0 := by
    have h := ((hcut1.differentiable (by norm_num) L).hasDerivAt).mul
      ((hg1.differentiable (by norm_num) L).hasDerivAt)
    have h' := h.deriv
    simpa [f, hright.1, hright.2] using h'
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hf3 : ContDiff ℝ 3 f := hf.of_le (by norm_num)
  have hf2' : ContDiff ℝ 1 (deriv f) := hf2.deriv'
  have hf2'' : ContDiff ℝ 2 (deriv f) := hf3.deriv'
  have hf1'' : ContDiff ℝ 1 (deriv (deriv f)) := hf2''.deriv'
  have hf1_diff : Differentiable ℝ f := hf1.differentiable (by norm_num)
  have hf2_diff : Differentiable ℝ (deriv f) := hf2'.differentiable (by norm_num)
  exact
    { phi := f
      phix := deriv f
      phixx := deriv (deriv f)
      phi_continuousOn := by
        simpa only [Set.uIcc_of_le hL.le] using hf.continuous.continuousOn
      phix_continuousOn := by
        simpa only [Set.uIcc_of_le hL.le] using hf2'.continuous.continuousOn
      phixx_continuousOn := by
        simpa only [Set.uIcc_of_le hL.le] using hf1''.continuous.continuousOn
      hasDerivAt_phi := fun x => (hf1_diff x).hasDerivAt
      hasDerivAt_phix := fun x => (hf2_diff x).hasDerivAt
      phi_zero_left := by simp [f, hleft.1]
      phi_zero_right := by simp [f, hright.1]
      phix_zero_left := hderiv_left
      phix_zero_right := hderiv_right }

/-- Smooth compactly supported functions on the interval can be cut off
    quadratically at the endpoints without changing their `L²` limit. -/
private theorem edp079H02_smoothValueLp_mem_closure_range
    (hL : 0 < L) (g : ℝ → ℝ) (_hg : HasCompactSupport g)
    (hgsmooth : ContDiff ℝ ∞ g) :
    ((edp079P4_interval_memLp
      (by simpa only [Set.uIcc_of_le hL.le] using hgsmooth.continuous.continuousOn)
      (2 : ENNReal)).toLp g) ∈
        closure (Set.range (edp079H02ValueLp hL)) := by
  let μ := edp079P4SpaceMeasure L
  let hgMem : MemLp g 2 μ :=
    edp079P4_interval_memLp
      (by simpa only [Set.uIcc_of_le hL.le] using hgsmooth.continuous.continuousOn)
      (2 : ENNReal)
  let ψ : ℕ → EDP079RegularClampedTest L :=
    fun n => edp079H02CutoffRegularTest hL n g hgsmooth
  let F : ℕ → ℝ → ℝ := fun n x => (ψ n).phi x - g x
  let Fsq : ℕ → ℝ → ℝ := fun n x => (F n x) ^ 2
  have hinterior : ∀ᵐ x ∂μ, x ∈ Set.Ioo (0 : ℝ) L := by
    change ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) L)), _
    apply (ae_restrict_iff' measurableSet_Icc).2
    filter_upwards [volume.ae_ne (0 : ℝ), volume.ae_ne L] with x hx0 hxL hxIcc
    exact ⟨lt_of_le_of_ne hxIcc.1 (Ne.symm hx0),
      lt_of_le_of_ne hxIcc.2 hxL⟩
  have hpointwise (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) L) :
      Tendsto (fun n => Fsq n x) atTop (𝓝 0) := by
    let t := x / L
    have ht0 : 0 < t := div_pos hx.1 hL
    have ht1 : t < 1 := (div_lt_one hL).2 hx.2
    have hpow (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
        Tendsto (fun n : ℕ => r ^ (n + 2)) atTop (𝓝 0) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (r ^ 2)
      simpa only [pow_add, zero_mul] using h
    have hpowt := hpow t ht0.le ht1
    have hpowone := hpow (1 - t) (by linarith) (by linarith)
    have hbase :
        Tendsto (fun n : ℕ => edp079H02BoundaryCutoffBase L n x)
          atTop (𝓝 1) := by
      simpa [edp079H02BoundaryCutoffBase, t] using
        (tendsto_const_nhds.sub hpowone).sub hpowt
    have hcut :
        Tendsto (fun n : ℕ => edp079H02BoundaryCutoff L n x)
          atTop (𝓝 1) := by
      simpa [edp079H02BoundaryCutoff] using hbase.pow 2
    have hdiff :
        Tendsto (fun n : ℕ => edp079H02BoundaryCutoff L n x * g x - g x)
          atTop (𝓝 0) := by
      have hconst : Tendsto (fun _ : ℕ => g x) atTop (𝓝 (g x)) :=
        tendsto_const_nhds
      simpa [sub_self] using (hcut.mul_const (g x)).sub hconst
    simpa [Fsq, F, ψ, edp079H02CutoffRegularTest] using hdiff.pow 2
  have hFsq_meas : ∀ n, AEStronglyMeasurable (Fsq n) μ := by
    intro n
    have hcont : Continuous (Fsq n) := by
      change Continuous
        (fun x => ((edp079H02BoundaryCutoff L n x * g x - g x) ^ 2))
      exact
        (((edp079H02BoundaryCutoff_contDiff L n).continuous.mul
          hgsmooth.continuous).sub hgsmooth.continuous).pow 2
    exact hcont.aestronglyMeasurable
  have hFsq_bound : ∀ n, ∀ᵐ x ∂μ, ‖Fsq n x‖ ≤ g x ^ 2 := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have hcut := edp079H02BoundaryCutoff_bounds hL n hx
    have hdiff_abs : |F n x| ≤ |g x| := by
      have heq : F n x =
          (edp079H02BoundaryCutoff L n x - 1) * g x := by
        simp [F, ψ, edp079H02CutoffRegularTest]
        ring
      rw [heq, abs_mul]
      have hfactor :
          |edp079H02BoundaryCutoff L n x - 1| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hcut.1, hcut.2]
      calc
        |edp079H02BoundaryCutoff L n x - 1| * |g x| ≤ 1 * |g x| :=
          mul_le_mul_of_nonneg_right hfactor (abs_nonneg _)
        _ = |g x| := one_mul _
    have hsqAbs : |F n x| ^ 2 ≤ |g x| ^ 2 :=
      (sq_le_sq₀ (abs_nonneg (F n x)) (abs_nonneg (g x))).2 hdiff_abs
    have hsq : (F n x) ^ 2 ≤ (g x) ^ 2 := by
      simpa only [sq_abs] using hsqAbs
    dsimp [Fsq]
    simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (F n x))] using hsq
  have hF_limit : ∀ᵐ x ∂μ, Tendsto (fun n => Fsq n x) atTop (𝓝 0) :=
    hinterior.mono fun x hx => hpointwise x hx
  have hIntegral :
      Tendsto (fun n => ∫ x, Fsq n x ∂μ) atTop (𝓝 0) := by
    simpa [Fsq] using
      (tendsto_integral_of_dominated_convergence
        (fun x => g x ^ 2) hFsq_meas hgMem.integrable_sq hFsq_bound
        hF_limit)
  have hvalueMem (n : ℕ) : MemLp (ψ n).phi 2 μ :=
    edp079H02ValueMemLp hL (ψ n)
  have hnorm_sq (n : ℕ) :
      ‖edp079H02ValueLp hL (ψ n) - hgMem.toLp g‖ ^ 2 =
        ∫ x, Fsq n x ∂μ := by
    rw [edp079H02ValueLp, ← MemLp.toLp_sub (hvalueMem n) hgMem,
      edp079_memLp_norm_sq_integral]
    rfl
  have hnorm (n : ℕ) :
      ‖edp079H02ValueLp hL (ψ n) - hgMem.toLp g‖ =
        Real.sqrt (∫ x, Fsq n x ∂μ) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq]
  have hsqrt :
      Tendsto (fun n => Real.sqrt (∫ x, Fsq n x ∂μ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hIntegral)
  have hnorm_tendsto :
      Tendsto (fun n => ‖edp079H02ValueLp hL (ψ n) - hgMem.toLp g‖)
        atTop (𝓝 0) :=
    hsqrt.congr' (Filter.Eventually.of_forall fun n => (hnorm n).symm)
  have hconverges :
      Tendsto (fun n => edp079H02ValueLp hL (ψ n)) atTop
        (𝓝 (hgMem.toLp g)) := by
    exact (tendsto_iff_norm_sub_tendsto_zero).2 (by
      simpa only [sub_eq_add_neg, add_comm, add_left_comm, add_assoc,
        neg_add_cancel_left] using hnorm_tendsto)
  have hrange (n : ℕ) :
      edp079H02ValueLp hL (ψ n) ∈
        Set.range (edp079H02ValueLp hL) := ⟨ψ n, rfl⟩
  exact mem_closure_of_tendsto hconverges
    (Filter.Eventually.of_forall hrange)

/-- Regular clamped test values are dense in spatial `L²`. -/
theorem edp079H02_regularValueLp_denseRange (hL : 0 < L) :
    DenseRange (edp079H02ValueLp hL) := by
  let smoothValues : Set (Lp ℝ 2 (edp079P4SpaceMeasure L)) :=
    {f | ∃ g : ℝ → ℝ,
      f =ᵐ[edp079P4SpaceMeasure L] g ∧
        HasCompactSupport g ∧ ContDiff ℝ ∞ g}
  have hsmooth_dense : Dense smoothValues := by
    exact Lp.dense_hasCompactSupport_contDiff ENNReal.ofNat_ne_top
  have hsubset :
      smoothValues ⊆ closure
        (Set.range (edp079H02ValueLp hL)) := by
    intro f hf
    obtain ⟨g, hfg, hgcompact, hgsmooth⟩ := hf
    have hgMem : MemLp g 2 (edp079P4SpaceMeasure L) :=
      edp079P4_interval_memLp
        (by simpa only [Set.uIcc_of_le hL.le] using hgsmooth.continuous.continuousOn)
        (2 : ENNReal)
    have hclosure := edp079H02_smoothValueLp_mem_closure_range
      hL g hgcompact hgsmooth
    have hfeq : f = hgMem.toLp g := by
      apply Lp.ext
      filter_upwards [hfg, hgMem.coeFn_toLp] with x hfgx hgx
      exact hfgx.trans hgx.symm
    rw [hfeq]
    exact hclosure
  have hclosure :
      closure smoothValues ⊆
        closure (Set.range (edp079H02ValueLp hL)) :=
    (closure_mono hsubset).trans_eq (by simp)
  intro f
  exact hclosure (hsmooth_dense f)

#print axioms edp079H02_regularValueLp_denseRange

/-- The displacement map from the curvature completion has dense range in spatial `L²`. -/
theorem edp079H02_curvatureCompletionToValueLp_denseRange (hL : 0 < L) :
    DenseRange (edp079H02CurvatureCompletionToValueLp hL).toLinearMap := by
  intro f
  apply closure_mono (s := Set.range (edp079H02ValueLp hL)) ?_
    (edp079H02_regularValueLp_denseRange hL f)
  rintro _ ⟨φ, rfl⟩
  exact edp079H02_regular_displacement_mem_curvatureCompletion_range hL φ

private theorem edp079H02_curvatureCompletionToValueLp_sequence_precompact
    (hL : 0 < L) (z : ℕ → edp079H02CurvatureCompletion hL)
    (hbound : ∀ n, ‖z n‖ ≤ 1) :
    ∃ subsequence : ℕ → ℕ, StrictMono subsequence ∧
      ∃ w : Lp ℝ 2 (edp079P4SpaceMeasure L),
        Tendsto
          (fun n => edp079H02CurvatureCompletionToValueLp hL
            (z (subsequence n))) atTop (𝓝 w) := by
  obtain ⟨approximation, _, _, happroximation, limit, _, subsequence,
      hsubsequence, _, hLpConverges⟩ :=
    edp079H02_curvatureBounded_sequence_has_uniform_subsequence
      hL z 1 (by norm_num) hbound
  let projection : ContinuousMap ℝ (Set.Icc (0 : ℝ) L) :=
    ⟨Set.projIcc 0 L hL.le, continuous_projIcc⟩
  have hJapproximation (n : ℕ) :
      edp079H02CurvatureCompletionToValueLp hL (z n) =
        BoundedContinuousFunction.toLp (E := ℝ) (2 : ENNReal)
          (edp079P4SpaceMeasure L) ℝ
          ((approximation n).compContinuous projection) := by
    obtain ⟨u, v, happrox, hprimitive, hvaluePrimitive⟩ :=
      happroximation n
    calc
      edp079H02CurvatureCompletionToValueLp hL (z n) =
          edp079H02ContinuousMapToValueLp hL u :=
        edp079H02_curvatureCompletionToValueLp_eq_of_primitives
          hL (z n) u v hprimitive hvaluePrimitive
      _ = BoundedContinuousFunction.toLp (E := ℝ) (2 : ENNReal)
          (edp079P4SpaceMeasure L) ℝ
          ((approximation n).compContinuous projection) := by
        change BoundedContinuousFunction.toLp (E := ℝ) (2 : ENNReal)
          (edp079P4SpaceMeasure L) ℝ
          ((BoundedContinuousFunction.mkOfCompact u).compContinuous projection) = _
        rw [happrox]
        rfl
  refine ⟨subsequence, hsubsequence, ?_⟩
  refine ⟨BoundedContinuousFunction.toLp (E := ℝ) (2 : ENNReal)
      (edp079P4SpaceMeasure L) ℝ
      (limit.compContinuous projection), ?_⟩
  exact hLpConverges.congr' (Filter.Eventually.of_forall fun n =>
    (hJapproximation (subsequence n)).symm)

/-- The displacement map from the curvature completion into spatial `L²` is a
    compact operator, certified by Arzelà–Ascoli on bounded curvature sequences. -/
theorem edp079H02_curvatureCompletionToValueLp_compact (hL : 0 < L) :
    IsCompactOperator
      (edp079H02CurvatureCompletionToValueLp hL).toLinearMap := by
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall
    (edp079H02CurvatureCompletionToValueLp hL).toLinearMap zero_lt_one]
  apply (isCompact_iff_isSeqCompact).2
  intro f hf
  have hapx (n : ℕ) :
      ∃ z : edp079H02CurvatureCompletion hL,
        ‖z‖ ≤ 1 ∧
          dist (edp079H02CurvatureCompletionToValueLp hL z) (f n) <
            1 / ((n : ℝ) + 1) := by
    obtain ⟨y, hy, hdist⟩ :=
      (Metric.mem_closure_iff.1 (hf n))
        (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨z, hz, rfl⟩ := hy
    refine ⟨z, ?_, ?_⟩
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    simpa [dist_comm] using hdist
  let zseq : ℕ → edp079H02CurvatureCompletion hL :=
    fun n => Classical.choose (hapx n)
  have hzseq_bound (n : ℕ) : ‖zseq n‖ ≤ 1 :=
    (Classical.choose_spec (hapx n)).1
  have hnear (n : ℕ) :
      dist (edp079H02CurvatureCompletionToValueLp hL (zseq n)) (f n) <
        1 / ((n : ℝ) + 1) :=
    (Classical.choose_spec (hapx n)).2
  obtain ⟨subsequence, hsubsequence, w, hw⟩ :=
    edp079H02_curvatureCompletionToValueLp_sequence_precompact
      hL zseq hzseq_bound
  have hnearZero :
      Tendsto
        (fun n => dist
          (edp079H02CurvatureCompletionToValueLp hL (zseq (subsequence n)))
          (f (subsequence n))) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => dist_nonneg) ?_
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        hsubsequence.tendsto_atTop)
    exact fun n => (hnear (subsequence n)).le
  have hlimit :
      Tendsto (fun n => f (subsequence n)) atTop (𝓝 w) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards
      [Metric.tendsto_nhds.mp hw (ε / 2) (by linarith),
        Metric.tendsto_nhds.mp hnearZero (ε / 2) (by linarith)]
      with n hJ hdist
    calc
      dist (f (subsequence n)) w ≤
          dist (f (subsequence n))
              (edp079H02CurvatureCompletionToValueLp hL
                (zseq (subsequence n))) +
            dist (edp079H02CurvatureCompletionToValueLp hL
              (zseq (subsequence n))) w :=
        dist_triangle _ _ _
      _ < ε / 2 + ε / 2 :=
        add_lt_add (by simpa [dist_comm] using hdist) hJ
      _ = ε := by ring
  have hw_mem :
      w ∈ closure
        (edp079H02CurvatureCompletionToValueLp hL ''
          Metric.closedBall (0 : edp079H02CurvatureCompletion hL) 1) :=
    mem_closure_of_tendsto hw (Filter.Eventually.of_forall fun n =>
      ⟨zseq (subsequence n), by
        simpa [Metric.mem_closedBall, dist_eq_norm] using
          hzseq_bound (subsequence n), rfl⟩)
  exact ⟨w, hw_mem, subsequence, hsubsequence, hlimit⟩

/-- The compact positive-form candidate on spatial `L²`, obtained by composing
    the compact displacement embedding with its Hilbert adjoint. -/
noncomputable def edp079H02SpatialGreenOperator (hL : 0 < L) :
    Lp ℝ 2 (edp079P4SpaceMeasure L) →L[ℝ]
      Lp ℝ 2 (edp079P4SpaceMeasure L) :=
  (edp079H02CurvatureCompletionToValueLp hL).comp
    (edp079H02CurvatureCompletionToValueLp hL).adjoint

theorem edp079H02_spatialGreenOperator_compact (hL : 0 < L) :
    IsCompactOperator (edp079H02SpatialGreenOperator hL).toLinearMap := by
  exact (edp079H02_curvatureCompletionToValueLp_compact hL).comp_clm
    (edp079H02CurvatureCompletionToValueLp hL).adjoint

theorem edp079H02_spatialGreenOperator_selfAdjoint (hL : 0 < L) :
    IsSelfAdjoint (edp079H02SpatialGreenOperator hL) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  simp [edp079H02SpatialGreenOperator, ContinuousLinearMap.adjoint_comp]

theorem edp079H02_spatialGreenOperator_nonneg (hL : 0 < L)
    (f : Lp ℝ 2 (edp079P4SpaceMeasure L)) :
    0 ≤ ⟪f, edp079H02SpatialGreenOperator hL f⟫_ℝ := by
  change 0 ≤
    ⟪f, (edp079H02CurvatureCompletionToValueLp hL)
      ((edp079H02CurvatureCompletionToValueLp hL).adjoint f)⟫_ℝ
  rw [← (edp079H02CurvatureCompletionToValueLp hL).adjoint_inner_left
    ((edp079H02CurvatureCompletionToValueLp hL).adjoint f) f]
  simp

private theorem edp079H02_curvatureCompletionToValueLp_adjoint_injective
    (hL : 0 < L) :
    Function.Injective (edp079H02CurvatureCompletionToValueLp hL).adjoint := by
  let J := edp079H02CurvatureCompletionToValueLp hL
  intro f g hfg
  have hzero : J.adjoint (f - g) = 0 := by
    rw [map_sub, hfg, sub_self]
  have h_on_range (z : edp079H02CurvatureCompletion hL) :
      ⟪f - g, J z⟫_ℝ = 0 := by
    rw [← J.adjoint_inner_left z (f - g), hzero]
    simp
  have hcont : Continuous (fun y : Lp ℝ 2 (edp079P4SpaceMeasure L) =>
      ⟪f - g, y⟫_ℝ) := by
    exact continuous_inner.comp (continuous_const.prodMk continuous_id)
  have hclosed :
      IsClosed {y : Lp ℝ 2 (edp079P4SpaceMeasure L) | ⟪f - g, y⟫_ℝ = 0} :=
    isClosed_eq hcont continuous_const
  have hforall (y : Lp ℝ 2 (edp079P4SpaceMeasure L)) :
      ⟪f - g, y⟫_ℝ = 0 :=
    (edp079H02_curvatureCompletionToValueLp_denseRange hL).induction_on
      y hclosed h_on_range
  have hself : ⟪f - g, f - g⟫_ℝ = 0 := hforall (f - g)
  have hfg' : f - g = 0 := inner_self_eq_zero.mp hself
  exact sub_eq_zero.mp hfg'

theorem edp079H02_spatialGreenOperator_injective (hL : 0 < L) :
    Function.Injective (edp079H02SpatialGreenOperator hL) := by
  let J := edp079H02CurvatureCompletionToValueLp hL
  change Function.Injective (J ∘ J.adjoint)
  exact J.self_comp_adjoint_injective_iff.mpr
    (edp079H02_curvatureCompletionToValueLp_adjoint_injective hL)

theorem edp079H02_spatialGreenOperator_pos (hL : 0 < L)
    {f : Lp ℝ 2 (edp079P4SpaceMeasure L)} (hf : f ≠ 0) :
    0 < ⟪f, edp079H02SpatialGreenOperator hL f⟫_ℝ := by
  let J := edp079H02CurvatureCompletionToValueLp hL
  change 0 < ⟪f, J (J.adjoint f)⟫_ℝ
  rw [← J.adjoint_inner_left (J.adjoint f) f]
  apply real_inner_self_pos.mpr
  intro hzero
  apply hf
  apply (edp079H02_spatialGreenOperator_injective hL)
  change J (J.adjoint f) = J (J.adjoint 0)
  rw [hzero]
  simp

theorem edp079H02_spatialGreenOperator_eigenvalue_pos (hL : 0 < L)
    {μ : ℝ}
    (hμ : Module.End.HasEigenvalue
      ((edp079H02SpatialGreenOperator hL).toLinearMap) μ) :
    0 < μ := by
  apply eigenvalue_pos_of_pos hμ
  intro f hf
  simpa using edp079H02_spatialGreenOperator_pos hL hf

theorem edp079H02_spatialGreenOperator_denseRange (hL : 0 < L) :
    DenseRange (edp079H02SpatialGreenOperator hL).toLinearMap := by
  let T := edp079H02SpatialGreenOperator hL
  have horth : T.toLinearMap.rangeᗮ = ⊥ := by
    rw [T.orthogonal_range,
      (edp079H02_spatialGreenOperator_selfAdjoint hL).adjoint_eq]
    exact LinearMap.ker_eq_bot.mpr
      (edp079H02_spatialGreenOperator_injective hL)
  have hclosure : T.toLinearMap.range.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, horth]
    simp
  rw [denseRange_iff_closure_range]
  change closure
    ((T.toLinearMap.range :
      Submodule ℝ (Lp ℝ 2 (edp079P4SpaceMeasure L))) :
      Set (Lp ℝ 2 (edp079P4SpaceMeasure L))) = Set.univ
  rw [← Submodule.topologicalClosure_coe]
  exact congrArg (fun S : Submodule ℝ (Lp ℝ 2 (edp079P4SpaceMeasure L)) =>
    (S : Set (Lp ℝ 2 (edp079P4SpaceMeasure L)))) hclosure

/-- Each explicit clamped mode is an eigenvector of the compact Green
    candidate, with eigenvalue the reciprocal biharmonic eigenvalue. -/
theorem edp079H02_spatialGreenOperator_clampedMode_eigenvector
    (hL : 0 < L) (k : ℕ) :
    edp079H02SpatialGreenOperator hL
        (edp079H02ValueLp hL (clampedTestMode hL k)) =
      (clampedEigenvalue L k)⁻¹ •
        edp079H02ValueLp hL (clampedTestMode hL k) := by
  let J := edp079H02CurvatureCompletionToValueLp hL
  let mode := clampedTestMode hL k
  let uMode := edp079H02ValueLp hL mode
  let cMode : edp079H02CurvatureCore hL :=
    ⟨edp079H02CurvatureLp hL mode,
      Submodule.subset_span ⟨mode, rfl⟩⟩
  let zMode : edp079H02CurvatureCompletion hL :=
    edp079H02CurvatureCoreIntoCompletion hL cMode
  have hcurvMode :
      edp079H02CurvatureLp hL mode = (cMode : Lp ℝ 2
        (edp079P4SpaceMeasure L)) := rfl
  have hJmode : J zMode = uMode := by
    change (edp079H02CurvatureCoreToValueLp hL).extendOfNorm
      (edp079H02CurvatureCoreIntoCompletion hL) zMode = _
    calc
      _ = edp079H02CurvatureCoreToValueLp hL cMode := by
        exact LinearMap.extendOfNorm_eq
          (edp079H02CurvatureCoreIntoCompletion_denseRange hL)
          ⟨L ^ 2, edp079H02CoreToValueLp_norm_bound hL⟩ cMode
      _ = uMode := by
        change edp079H02ValueLp hL (edp079H02CoreChooseTest hL cMode) =
          edp079H02ValueLp hL mode
        apply edp079H02ValueLp_eq_of_curvatureLp_eq hL
        rw [edp079H02CoreChooseTest_curvature_eq, hcurvMode]
  have hcore (c : edp079H02CurvatureCore hL) :
      ⟪(zMode : Lp ℝ 2 (edp079P4SpaceMeasure L)),
          (edp079H02CurvatureCoreIntoCompletion hL c :
            Lp ℝ 2 (edp079P4SpaceMeasure L))⟫_ℝ =
        clampedEigenvalue L k *
          ⟪uMode, edp079H02CurvatureCoreToValueLp hL c⟫_ℝ := by
    let ψ := edp079H02CoreChooseTest hL c
    have hcurvψ :
        edp079H02CurvatureLp hL ψ = (c : Lp ℝ 2
          (edp079P4SpaceMeasure L)) :=
      edp079H02CoreChooseTest_curvature_eq hL c
    have hcurvPair :
        ⟪edp079H02CurvatureLp hL mode,
            edp079H02CurvatureLp hL ψ⟫_ℝ =
          ∫ x in (0 : ℝ)..L, mode.phixx x * ψ.phixx x := by
      simpa only [edp079H02CurvatureLp] using
        edp079H02_Lp_inner_eq_intervalIntegral hL
          (edp079H02CurvatureMemLp hL mode)
          (edp079H02CurvatureMemLp hL ψ)
    have hvaluePair :
        ⟪edp079H02ValueLp hL mode, edp079H02ValueLp hL ψ⟫_ℝ =
          ∫ x in (0 : ℝ)..L, mode.phi x * ψ.phi x := by
      simpa only [edp079H02ValueLp] using
        edp079H02_Lp_inner_eq_intervalIntegral hL
          (edp079H02ValueMemLp hL mode) (edp079H02ValueMemLp hL ψ)
    have hvaluePair' :
        ⟪uMode, edp079H02CurvatureCoreToValueLp hL c⟫_ℝ =
          ∫ x in (0 : ℝ)..L, mode.phi x * ψ.phi x := by
      simpa [uMode, edp079H02CurvatureCoreToValueLp, ψ] using hvaluePair
    have hstiff :
        (∫ x in (0 : ℝ)..L, mode.phixx x * ψ.phixx x) =
          clampedEigenvalue L k *
            (∫ x in (0 : ℝ)..L, mode.phi x * ψ.phi x) := by
      simpa [mode, clampedTestMode] using
        clampedPhi_stiffness_eq_eigenvalue_regular_test hL k ψ
    change ⟪(cMode : Lp ℝ 2 (edp079P4SpaceMeasure L)),
        (c : Lp ℝ 2 (edp079P4SpaceMeasure L))⟫_ℝ = _
    calc
      _ = ⟪edp079H02CurvatureLp hL mode,
            edp079H02CurvatureLp hL ψ⟫_ℝ := by
        rw [hcurvMode, hcurvψ]
      _ = ∫ x in (0 : ℝ)..L, mode.phixx x * ψ.phixx x := hcurvPair
      _ = clampedEigenvalue L k *
            (∫ x in (0 : ℝ)..L, mode.phi x * ψ.phi x) := hstiff
      _ = clampedEigenvalue L k *
            ⟪uMode, edp079H02CurvatureCoreToValueLp hL c⟫_ℝ := by
        rw [← hvaluePair']
  have hweak (z : edp079H02CurvatureCompletion hL) :
      ⟪zMode, z⟫_ℝ =
        clampedEigenvalue L k * ⟪uMode, J z⟫_ℝ := by
    have hleft : Continuous (fun z : edp079H02CurvatureCompletion hL =>
        ⟪zMode, z⟫_ℝ) :=
      continuous_inner.comp (continuous_const.prodMk continuous_id)
    have hright : Continuous (fun z : edp079H02CurvatureCompletion hL =>
        clampedEigenvalue L k * ⟪uMode, J z⟫_ℝ) :=
      continuous_const.mul
        (continuous_inner.comp (continuous_const.prodMk J.continuous))
    have hclosed : IsClosed {z : edp079H02CurvatureCompletion hL |
        ⟪zMode, z⟫_ℝ =
          clampedEigenvalue L k * ⟪uMode, J z⟫_ℝ} :=
      isClosed_eq hleft hright
    have honRange (c : edp079H02CurvatureCore hL) :
        ⟪zMode, edp079H02CurvatureCoreIntoCompletion hL c⟫_ℝ =
          clampedEigenvalue L k *
            ⟪uMode, J (edp079H02CurvatureCoreIntoCompletion hL c)⟫_ℝ := by
      rw [show J (edp079H02CurvatureCoreIntoCompletion hL c) =
          edp079H02CurvatureCoreToValueLp hL c by
        change (edp079H02CurvatureCoreToValueLp hL).extendOfNorm
          (edp079H02CurvatureCoreIntoCompletion hL)
          (edp079H02CurvatureCoreIntoCompletion hL c) = _
        exact LinearMap.extendOfNorm_eq
          (edp079H02CurvatureCoreIntoCompletion_denseRange hL)
          ⟨L ^ 2, edp079H02CoreToValueLp_norm_bound hL⟩ c]
      exact hcore c
    exact (edp079H02CurvatureCoreIntoCompletion_denseRange hL).induction_on
      z hclosed honRange
  have heigNonzero : clampedEigenvalue L k ≠ 0 :=
    (clampedEigenvalue_pos hL k).ne'
  have hadj (z : edp079H02CurvatureCompletion hL) :
      ⟪J.adjoint uMode, z⟫_ℝ =
        ⟪(clampedEigenvalue L k)⁻¹ • zMode, z⟫_ℝ := by
    calc
      ⟪J.adjoint uMode, z⟫_ℝ = ⟪uMode, J z⟫_ℝ :=
        J.adjoint_inner_left z uMode
      _ = (clampedEigenvalue L k)⁻¹ * ⟪zMode, z⟫_ℝ := by
        calc
          _ = (clampedEigenvalue L k)⁻¹ *
              (clampedEigenvalue L k * ⟪uMode, J z⟫_ℝ) := by
            field_simp [heigNonzero]
          _ = (clampedEigenvalue L k)⁻¹ * ⟪zMode, z⟫_ℝ := by
            rw [(hweak z).symm]
      _ = ⟪(clampedEigenvalue L k)⁻¹ • zMode, z⟫_ℝ := by
            exact (real_inner_smul_left zMode z
              ((clampedEigenvalue L k)⁻¹)).symm
  have hadj_eq :
      J.adjoint uMode = (clampedEigenvalue L k)⁻¹ • zMode := by
    have hzero (z : edp079H02CurvatureCompletion hL) :
        ⟪J.adjoint uMode - (clampedEigenvalue L k)⁻¹ • zMode, z⟫_ℝ = 0 := by
      rw [inner_sub_left, hadj z, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (hzero
      (J.adjoint uMode - (clampedEigenvalue L k)⁻¹ • zMode)))
  change J (J.adjoint uMode) = (clampedEigenvalue L k)⁻¹ • uMode
  rw [hadj_eq, map_smul, hJmode]

/-- The adjoint of the displacement mode is its curvature-coordinate
    representative, scaled by the reciprocal biharmonic eigenvalue. -/
theorem edp079H02_spatialGreenOperator_adjoint_clampedMode
    (hL : 0 < L) (k : ℕ) :
    (edp079H02CurvatureCompletionToValueLp hL).adjoint
        (edp079H02ValueLp hL (clampedTestMode hL k)) =
      (clampedEigenvalue L k)⁻¹ •
        edp079H02CurvatureCoreIntoCompletion hL
          ⟨edp079H02CurvatureLp hL (clampedTestMode hL k),
            Submodule.subset_span ⟨clampedTestMode hL k, rfl⟩⟩ := by
  let J := edp079H02CurvatureCompletionToValueLp hL
  let mode := clampedTestMode hL k
  let uMode := edp079H02ValueLp hL mode
  let cMode : edp079H02CurvatureCore hL :=
    ⟨edp079H02CurvatureLp hL mode,
      Submodule.subset_span ⟨mode, rfl⟩⟩
  let zMode : edp079H02CurvatureCompletion hL :=
    edp079H02CurvatureCoreIntoCompletion hL cMode
  have hcurvMode :
      edp079H02CurvatureLp hL mode = (cMode : Lp ℝ 2
        (edp079P4SpaceMeasure L)) := rfl
  have hJmode : J zMode = uMode := by
    change (edp079H02CurvatureCoreToValueLp hL).extendOfNorm
      (edp079H02CurvatureCoreIntoCompletion hL) zMode = _
    calc
      _ = edp079H02CurvatureCoreToValueLp hL cMode := by
        exact LinearMap.extendOfNorm_eq
          (edp079H02CurvatureCoreIntoCompletion_denseRange hL)
          ⟨L ^ 2, edp079H02CoreToValueLp_norm_bound hL⟩ cMode
      _ = uMode := by
        change edp079H02ValueLp hL
          (edp079H02CoreChooseTest hL cMode) =
            edp079H02ValueLp hL mode
        apply edp079H02ValueLp_eq_of_curvatureLp_eq hL
        rw [edp079H02CoreChooseTest_curvature_eq, hcurvMode]
  apply (edp079H02_curvatureCompletionToValueLp_injective hL)
  calc
    J (J.adjoint uMode) =
        edp079H02SpatialGreenOperator hL uMode := rfl
    _ = (clampedEigenvalue L k)⁻¹ • uMode :=
      edp079H02_spatialGreenOperator_clampedMode_eigenvector hL k
    _ = J ((clampedEigenvalue L k)⁻¹ • zMode) := by
      rw [map_smul, hJmode]

noncomputable def edp079H02ClampedModeValueSpan (hL : 0 < L) :
    Submodule ℝ (Lp ℝ 2 (edp079P4SpaceMeasure L)) :=
  Submodule.span ℝ (Set.range fun k : ℕ =>
    edp079H02ValueLp hL (clampedTestMode hL k))

noncomputable def edp079H02ClampedModeCurvatureCompletion
    (hL : 0 < L) (k : ℕ) : edp079H02CurvatureCompletion hL :=
  edp079H02CurvatureCoreIntoCompletion hL
    ⟨edp079H02CurvatureLp hL (clampedTestMode hL k),
      Submodule.subset_span ⟨clampedTestMode hL k, rfl⟩⟩

noncomputable def edp079H02ClampedModeCurvatureCompletionSpan
    (hL : 0 < L) :
    Submodule ℝ (edp079H02CurvatureCompletion hL) :=
  Submodule.span ℝ (Set.range (edp079H02ClampedModeCurvatureCompletion hL))

/-- The completed curvature coordinate of a clamped mode maps back to its
    displacement under the compact inclusion. -/
theorem edp079H02_clampedModeCurvature_maps_to_value
    (hL : 0 < L) (k : ℕ) :
    edp079H02CurvatureCompletionToValueLp hL
        (edp079H02ClampedModeCurvatureCompletion hL k) =
      edp079H02ValueLp hL (clampedTestMode hL k) := by
  let cMode : edp079H02CurvatureCore hL :=
    ⟨edp079H02CurvatureLp hL (clampedTestMode hL k),
      Submodule.subset_span ⟨clampedTestMode hL k, rfl⟩⟩
  change (edp079H02CurvatureCoreToValueLp hL).extendOfNorm
      (edp079H02CurvatureCoreIntoCompletion hL)
      (edp079H02CurvatureCoreIntoCompletion hL cMode) = _
  calc
    _ = edp079H02CurvatureCoreToValueLp hL cMode := by
      exact LinearMap.extendOfNorm_eq
        (edp079H02CurvatureCoreIntoCompletion_denseRange hL)
        ⟨L ^ 2, edp079H02CoreToValueLp_norm_bound hL⟩ cMode
    _ = edp079H02ValueLp hL (clampedTestMode hL k) := by
      change edp079H02ValueLp hL
        (edp079H02CoreChooseTest hL cMode) = _
      apply edp079H02ValueLp_eq_of_curvatureLp_eq hL
      rw [edp079H02CoreChooseTest_curvature_eq]

/-- Curvature modes are orthogonal with squared norm equal to their
    biharmonic eigenvalue. -/
theorem edp079H02_clampedModeCurvature_inner
    (hL : 0 < L) (i j : ℕ) :
    ⟪edp079H02ClampedModeCurvatureCompletion hL i,
      edp079H02ClampedModeCurvatureCompletion hL j⟫_ℝ =
      clampedEigenvalue L j * if i = j then 1 else 0 := by
  let J := edp079H02CurvatureCompletionToValueLp hL
  let zi := edp079H02ClampedModeCurvatureCompletion hL i
  let zj := edp079H02ClampedModeCurvatureCompletion hL j
  let ui := edp079H02ValueLp hL (clampedTestMode hL i)
  let uj := edp079H02ValueLp hL (clampedTestMode hL j)
  have hscale : zj = clampedEigenvalue L j • J.adjoint uj := by
    have hadj := edp079H02_spatialGreenOperator_adjoint_clampedMode hL j
    calc
      zj = clampedEigenvalue L j •
          ((clampedEigenvalue L j)⁻¹ • zj) := by
        rw [smul_smul, mul_inv_cancel₀
          (clampedEigenvalue_pos hL j).ne', one_smul]
      _ = clampedEigenvalue L j • J.adjoint uj := by
        dsimp [zj, uj, J]
        exact congrArg (fun x => clampedEigenvalue L j • x) hadj.symm
  have hvalue : ⟪J zi, uj⟫_ℝ = if i = j then 1 else 0 := by
    calc
      _ = ⟪edp079H02ValueLp hL (clampedTestMode hL i),
          edp079H02ValueLp hL (clampedTestMode hL j)⟫_ℝ := by
        rw [edp079H02_clampedModeCurvature_maps_to_value hL i]
      _ = if i = j then 1 else 0 := by
        simpa [edp079H02ValueLp, clampedTestMode] using
          edp079H02_Lp_inner_eq_intervalIntegral hL
            (edp079H02ValueMemLp hL (clampedTestMode hL i))
            (edp079H02ValueMemLp hL (clampedTestMode hL j)) |>.trans
          (clampedPhi_orthonormal hL i j)
  calc
    _ = ⟪zi, clampedEigenvalue L j • J.adjoint uj⟫_ℝ := by
      change ⟪zi, zj⟫_ℝ = _
      rw [hscale]
    _ = clampedEigenvalue L j * ⟪zi, J.adjoint uj⟫_ℝ :=
      real_inner_smul_right zi (J.adjoint uj) (clampedEigenvalue L j)
    _ = clampedEigenvalue L j * ⟪J zi, uj⟫_ℝ := by
      congr 1
      calc
        ⟪zi, J.adjoint uj⟫_ℝ = ⟪J.adjoint uj, zi⟫_ℝ := by
          rw [real_inner_comm]
        _ = ⟪uj, J zi⟫_ℝ := J.adjoint_inner_left zi uj
        _ = ⟪J zi, uj⟫_ℝ := by rw [real_inner_comm]
    _ = clampedEigenvalue L j * if i = j then 1 else 0 := by
      rw [hvalue]

/-- Completeness of the explicit modes in displacement `L²` transfers to
    completeness of their curvature coordinates in the completed energy norm. -/
theorem edp079H02_clampedCurvatureCompletionSpan_dense_of_valueSpan_dense
    (hL : 0 < L)
    (hvalueDense :
      (edp079H02ClampedModeValueSpan hL).topologicalClosure = ⊤) :
    (edp079H02ClampedModeCurvatureCompletionSpan hL).topologicalClosure =
      ⊤ := by
  let J := edp079H02CurvatureCompletionToValueLp hL
  let valueSpan := edp079H02ClampedModeValueSpan hL
  let curvatureSpan := edp079H02ClampedModeCurvatureCompletionSpan hL
  have hmodePair (z : edp079H02CurvatureCompletion hL) (k : ℕ) :
      ⟪z, edp079H02ClampedModeCurvatureCompletion hL k⟫_ℝ =
        clampedEigenvalue L k *
          ⟪J z, edp079H02ValueLp hL (clampedTestMode hL k)⟫_ℝ := by
    let uMode := edp079H02ValueLp hL (clampedTestMode hL k)
    let zMode := edp079H02ClampedModeCurvatureCompletion hL k
    have heigNonzero : clampedEigenvalue L k ≠ 0 :=
      (clampedEigenvalue_pos hL k).ne'
    have hadj :=
      edp079H02_spatialGreenOperator_adjoint_clampedMode hL k
    have hscale :
        zMode = clampedEigenvalue L k • J.adjoint uMode := by
      calc
        zMode = clampedEigenvalue L k •
            ((clampedEigenvalue L k)⁻¹ • zMode) := by
              rw [smul_smul, mul_inv_cancel₀ heigNonzero, one_smul]
        _ = clampedEigenvalue L k • J.adjoint uMode := by
          dsimp [zMode]
          exact congrArg (fun x => clampedEigenvalue L k • x) hadj.symm
    calc
      ⟪z, edp079H02ClampedModeCurvatureCompletion hL k⟫_ℝ =
          ⟪z, clampedEigenvalue L k • J.adjoint uMode⟫_ℝ := by
        change ⟪z, zMode⟫_ℝ = _
        rw [hscale]
      _ = clampedEigenvalue L k * ⟪z, J.adjoint uMode⟫_ℝ :=
        real_inner_smul_right z (J.adjoint uMode) (clampedEigenvalue L k)
      _ = clampedEigenvalue L k *
          ⟪J z, edp079H02ValueLp hL (clampedTestMode hL k)⟫_ℝ := by
        congr 1
        calc
          ⟪z, J.adjoint uMode⟫_ℝ =
              ⟪J.adjoint uMode, z⟫_ℝ := by
                rw [real_inner_comm]
          _ = ⟪uMode, J z⟫_ℝ := J.adjoint_inner_left z uMode
          _ = ⟪J z, uMode⟫_ℝ := by rw [real_inner_comm]
  have hvalueOrth : valueSpanᗮ = ⊥ := by
    rw [← Submodule.orthogonal_closure valueSpan, hvalueDense]
    simp
  have hcurvatureOrth : curvatureSpanᗮ = ⊥ := by
    apply le_antisymm
    · intro z hz
      have hmodeOrth (k : ℕ) :
          ⟪z, edp079H02ClampedModeCurvatureCompletion hL k⟫_ℝ = 0 :=
        (curvatureSpan.mem_orthogonal' z).mp hz
          (edp079H02ClampedModeCurvatureCompletion hL k)
          (Submodule.subset_span ⟨k, rfl⟩)
      have hvalueOrthogonal : J z ∈ valueSpanᗮ := by
        rw [Submodule.mem_orthogonal']
        intro y hy
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
        · rintro v ⟨k, rfl⟩
          have hpair := hmodePair z k
          rw [hmodeOrth k] at hpair
          exact (mul_eq_zero.mp hpair.symm).resolve_left
            ((clampedEigenvalue_pos hL k).ne')
        · simp
        · intro a b _ _ hpa hpb
          rw [inner_add_right, hpa, hpb]
          simp
        · intro c a _ hpa
          rw [inner_smul_right, hpa]
          simp
      have hJzero : J z = 0 := by
        have hz' : J z ∈ (⊥ : Submodule ℝ
            (Lp ℝ 2 (edp079P4SpaceMeasure L))) := by
          rw [← hvalueOrth]
          exact hvalueOrthogonal
        simpa using hz'
      have hzzero : z = 0 :=
        (edp079H02_curvatureCompletionToValueLp_injective hL)
          (by simpa using hJzero)
      simp [hzzero]
    · exact bot_le
  rw [← Submodule.orthogonal_orthogonal_eq_closure, hcurvatureOrth]
  simp

/-- Every eigenvector of the abstract Green operator satisfies the
    biharmonic weak eigen-identity against each regular clamped test. -/
theorem edp079H02_spatialGreenOperator_eigenvector_weak_form
    (hL : 0 < L) {μ : ℝ} {f : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    (heig : edp079H02SpatialGreenOperator hL f = μ • f)
    (φ : EDP079RegularClampedTest L) :
    μ * ⟪(edp079H02CurvatureCompletionToValueLp hL).adjoint f,
        edp079H02CurvatureCoreIntoCompletion hL
          ⟨edp079H02CurvatureLp hL φ,
            Submodule.subset_span ⟨φ, rfl⟩⟩⟫_ℝ =
      ⟪edp079H02SpatialGreenOperator hL f,
        edp079H02ValueLp hL φ⟫_ℝ := by
  let J := edp079H02CurvatureCompletionToValueLp hL
  let cφ : edp079H02CurvatureCore hL :=
    ⟨edp079H02CurvatureLp hL φ,
      Submodule.subset_span ⟨φ, rfl⟩⟩
  have hJcφ :
      J (edp079H02CurvatureCoreIntoCompletion hL cφ) =
        edp079H02ValueLp hL φ := by
    change (edp079H02CurvatureCoreToValueLp hL).extendOfNorm
      (edp079H02CurvatureCoreIntoCompletion hL)
      (edp079H02CurvatureCoreIntoCompletion hL cφ) = _
    calc
      _ = edp079H02CurvatureCoreToValueLp hL cφ := by
        exact LinearMap.extendOfNorm_eq
          (edp079H02CurvatureCoreIntoCompletion_denseRange hL)
          ⟨L ^ 2, edp079H02CoreToValueLp_norm_bound hL⟩ cφ
      _ = edp079H02ValueLp hL φ := by
        change edp079H02ValueLp hL
          (edp079H02CoreChooseTest hL cφ) =
            edp079H02ValueLp hL φ
        apply edp079H02ValueLp_eq_of_curvatureLp_eq hL
        rw [edp079H02CoreChooseTest_curvature_eq]
  have hadj :
      ⟪J.adjoint f,
          edp079H02CurvatureCoreIntoCompletion hL cφ⟫_ℝ =
        ⟪f, edp079H02ValueLp hL φ⟫_ℝ := by
    calc
      _ = ⟪f, J (edp079H02CurvatureCoreIntoCompletion hL cφ)⟫_ℝ :=
        J.adjoint_inner_left _ _
      _ = ⟪f, edp079H02ValueLp hL φ⟫_ℝ := by rw [hJcφ]
  calc
    _ = μ * ⟪f, edp079H02ValueLp hL φ⟫_ℝ := by rw [hadj]
    _ = ⟪μ • f, edp079H02ValueLp hL φ⟫_ℝ := by
      rw [real_inner_smul_left]
    _ = ⟪edp079H02SpatialGreenOperator hL f,
          edp079H02ValueLp hL φ⟫_ℝ :=
      congrArg (fun x : Lp ℝ 2 (edp079P4SpaceMeasure L) =>
        ⟪x, edp079H02ValueLp hL φ⟫_ℝ) heig.symm

/-- Integral form of the weak eigen-identity: the adjoint curvature
    coordinate is a weak second derivative of the displacement eigenvector. -/
theorem edp079H02_spatialGreenOperator_eigenvector_weak_integral
    (hL : 0 < L) {μ : ℝ} {f : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    (heig : edp079H02SpatialGreenOperator hL f = μ • f)
    (φ : EDP079RegularClampedTest L) :
    μ * (∫ x in (0 : ℝ)..L,
        ((edp079H02CurvatureCompletionToValueLp hL).adjoint f :
          Lp ℝ 2 (edp079P4SpaceMeasure L)) x * φ.phixx x) =
      ∫ x in (0 : ℝ)..L,
        (edp079H02SpatialGreenOperator hL f) x * φ.phi x := by
  have hweak :=
    edp079H02_spatialGreenOperator_eigenvector_weak_form hL heig φ
  let cφ : edp079H02CurvatureCore hL :=
    ⟨edp079H02CurvatureLp hL φ,
      Submodule.subset_span ⟨φ, rfl⟩⟩
  have hweakLp :
      μ * ⟪(edp079H02CurvatureCompletionToValueLp hL).adjoint f,
          edp079H02CurvatureCoreIntoCompletion hL cφ⟫_ℝ =
        ⟪edp079H02SpatialGreenOperator hL f,
          edp079H02ValueLp hL φ⟫_ℝ := by
    simpa [cφ] using hweak
  have hcurvMem := edp079H02CurvatureMemLp hL φ
  have hcurvatureToLp :
      hcurvMem.toLp φ.phixx =
        edp079H02CurvatureLp hL φ := rfl
  have hadjMem :
      MemLp (((edp079H02CurvatureCompletionToValueLp hL).adjoint f :
        Lp ℝ 2 (edp079P4SpaceMeasure L)) : ℝ → ℝ) 2
        (edp079P4SpaceMeasure L) :=
    Lp.memLp _
  have hadjToLp :
      hadjMem.toLp
          (((edp079H02CurvatureCompletionToValueLp hL).adjoint f :
            Lp ℝ 2 (edp079P4SpaceMeasure L)) : ℝ → ℝ) =
        (edp079H02CurvatureCompletionToValueLp hL).adjoint f :=
    Lp.toLp_coeFn _ hadjMem
  have hcurvaturePair :
      ⟪((edp079H02CurvatureCompletionToValueLp hL).adjoint f :
          Lp ℝ 2 (edp079P4SpaceMeasure L)),
        edp079H02CurvatureLp hL φ⟫_ℝ =
        ∫ x in (0 : ℝ)..L,
          ((edp079H02CurvatureCompletionToValueLp hL).adjoint f :
            Lp ℝ 2 (edp079P4SpaceMeasure L)) x * φ.phixx x := by
    calc
      _ = ⟪hadjMem.toLp
            (((edp079H02CurvatureCompletionToValueLp hL).adjoint f :
              Lp ℝ 2 (edp079P4SpaceMeasure L)) : ℝ → ℝ),
            hcurvMem.toLp φ.phixx⟫_ℝ := by
          rw [hadjToLp, hcurvatureToLp]
      _ = ∫ x in (0 : ℝ)..L,
            ((edp079H02CurvatureCompletionToValueLp hL).adjoint f :
              Lp ℝ 2 (edp079P4SpaceMeasure L)) x * φ.phixx x :=
        edp079H02_Lp_inner_eq_intervalIntegral hL hadjMem hcurvMem
  have hvalueMem := edp079H02ValueMemLp hL φ
  have hgreenMem :
      MemLp ((edp079H02SpatialGreenOperator hL f :
        Lp ℝ 2 (edp079P4SpaceMeasure L)) : ℝ → ℝ) 2
        (edp079P4SpaceMeasure L) :=
    Lp.memLp _
  have hgreenToLp :
      hgreenMem.toLp
          ((edp079H02SpatialGreenOperator hL f :
            Lp ℝ 2 (edp079P4SpaceMeasure L)) : ℝ → ℝ) =
        edp079H02SpatialGreenOperator hL f :=
    Lp.toLp_coeFn _ hgreenMem
  have hvalueToLp :
      hvalueMem.toLp φ.phi = edp079H02ValueLp hL φ := rfl
  have hvaluePair :
      ⟪edp079H02SpatialGreenOperator hL f,
          edp079H02ValueLp hL φ⟫_ℝ =
        ∫ x in (0 : ℝ)..L,
          (edp079H02SpatialGreenOperator hL f) x * φ.phi x := by
    calc
      _ = ⟪hgreenMem.toLp
            ((edp079H02SpatialGreenOperator hL f :
              Lp ℝ 2 (edp079P4SpaceMeasure L)) : ℝ → ℝ),
            hvalueMem.toLp φ.phi⟫_ℝ := by
          rw [hgreenToLp, hvalueToLp]
      _ = ∫ x in (0 : ℝ)..L,
            (edp079H02SpatialGreenOperator hL f) x * φ.phi x :=
        edp079H02_Lp_inner_eq_intervalIntegral hL hgreenMem hvalueMem
  calc
    _ = μ * ⟪((edp079H02CurvatureCompletionToValueLp hL).adjoint f :
          Lp ℝ 2 (edp079P4SpaceMeasure L)),
        edp079H02CurvatureLp hL φ⟫_ℝ := by rw [← hcurvaturePair]
    _ = ⟪edp079H02SpatialGreenOperator hL f,
          edp079H02ValueLp hL φ⟫_ℝ := hweakLp
    _ = _ := hvaluePair

/-- An abstract Green eigenvector induces a clamped continuous displacement
    and slope representative satisfying the fourth-order weak equation. -/
theorem edp079H02_spatialGreenOperator_eigenvector_has_weak_representative
    (hL : 0 < L) {μ : ℝ} {f : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    (heig : edp079H02SpatialGreenOperator hL f = μ • f) :
    ∃ u v : ContinuousMap (Set.Icc (0 : ℝ) L) ℝ,
      edp079H02SpatialGreenOperator hL f =
          edp079H02ContinuousMapToValueLp hL u ∧
        (u ⟨0, le_rfl, hL.le⟩ = 0 ∧
          u ⟨L, hL.le, le_rfl⟩ = 0 ∧
          v ⟨0, le_rfl, hL.le⟩ = 0 ∧
          v ⟨L, hL.le, le_rfl⟩ = 0) ∧
        (∀ x ∈ Set.Ioo 0 L,
          HasDerivAt (edp079H02ExtendContinuousMap hL u)
            (edp079H02ExtendContinuousMap hL v x) x) ∧
        (∀ x : Set.Icc (0 : ℝ) L,
          v x = ∫ y in (0 : ℝ)..x.1,
            ((edp079H02CurvatureCompletionToValueLp hL).adjoint f :
              Lp ℝ 2 (edp079P4SpaceMeasure L)) y) ∧
        (∀ x : Set.Icc (0 : ℝ) L,
          u x = ∫ y in (0 : ℝ)..x.1,
            (edp079H02ExtendContinuousMap hL v) y) ∧
        (∀ φ : EDP079RegularClampedTest L,
          μ * (∫ x in (0 : ℝ)..L,
              ((edp079H02CurvatureCompletionToValueLp hL).adjoint f :
                Lp ℝ 2 (edp079P4SpaceMeasure L)) x * φ.phixx x) =
            ∫ x in (0 : ℝ)..L,
              (edp079H02SpatialGreenOperator hL f) x * φ.phi x) := by
  let z := (edp079H02CurvatureCompletionToValueLp hL).adjoint f
  obtain ⟨_, u, v, _, _, _, hu0, huL, hv0, hvL, hderiv,
      hprimitive, hvaluePrimitive⟩ :=
    edp079H02_curvatureCompletion_has_clamped_representatives hL z
  have hmap := edp079H02_curvatureCompletionToValueLp_eq_of_primitives
    hL z u v hprimitive hvaluePrimitive
  refine ⟨u, v, ?_, ⟨hu0, huL, hv0, hvL⟩, hderiv, hprimitive,
    hvaluePrimitive, ?_⟩
  · change edp079H02CurvatureCompletionToValueLp hL z =
      edp079H02ContinuousMapToValueLp hL u
    exact hmap
  · intro φ
    exact edp079H02_spatialGreenOperator_eigenvector_weak_integral hL heig φ

theorem edp079H02_spatialGreenOperator_clampedMode_hasEigenvalue
    (hL : 0 < L) (k : ℕ) :
    Module.End.HasEigenvalue
      (edp079H02SpatialGreenOperator hL : Module.End ℝ
        (Lp ℝ 2 (edp079P4SpaceMeasure L)))
      ((clampedEigenvalue L k)⁻¹) := by
  let uMode := edp079H02ValueLp hL (clampedTestMode hL k)
  have hnorm :
      ⟪uMode, uMode⟫_ℝ = 1 := by
    calc
      ⟪uMode, uMode⟫_ℝ =
          ∫ x in (0 : ℝ)..L, clampedPhi L k x * clampedPhi L k x := by
        simpa [uMode, edp079H02ValueLp, clampedTestMode] using
          edp079H02_Lp_inner_eq_intervalIntegral hL
            (edp079H02ValueMemLp hL (clampedTestMode hL k))
            (edp079H02ValueMemLp hL (clampedTestMode hL k))
      _ = 1 := by
        simpa using clampedPhi_orthonormal hL k k
  have huModeNe : uMode ≠ 0 := by
    intro hu
    rw [hu] at hnorm
    simp at hnorm
  apply Module.End.hasEigenvalue_of_hasEigenvector
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  constructor
  · simpa [edp079H02SpatialGreenOperator] using
      edp079H02_spatialGreenOperator_clampedMode_eigenvector hL k
  · exact huModeNe

/-- The eigenspaces of the compact Green candidate span a dense subspace of
    spatial `L²`; identifying them with the clamped beam modes remains separate. -/
theorem edp079H02_spatialGreenOperator_spectralCompleteness (hL : 0 < L) :
    (⨆ μ, Module.End.eigenspace
      (edp079H02SpatialGreenOperator hL : Module.End ℝ
        (Lp ℝ 2 (edp079P4SpaceMeasure L))) μ)ᗮ = ⊥ := by
  exact ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
    (edp079H02_spatialGreenOperator_compact hL)
    ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mp
      (edp079H02_spatialGreenOperator_selfAdjoint hL))

/-- If every Green eigenvector lies in the closed span of the explicit modes,
    the compact spectral theorem gives density of that span. -/
theorem edp079H02_clampedValueSpan_dense_of_eigenvector_classification
    (hL : 0 < L)
    (hclass : ∀ (μ : ℝ) (f : Lp ℝ 2 (edp079P4SpaceMeasure L)),
      edp079H02SpatialGreenOperator hL f = μ • f →
      f ∈ (edp079H02ClampedModeValueSpan hL).topologicalClosure) :
    (edp079H02ClampedModeValueSpan hL).topologicalClosure = ⊤ := by
  let S := (edp079H02ClampedModeValueSpan hL).topologicalClosure
  have hle :
      (⨆ μ, Module.End.eigenspace
        (edp079H02SpatialGreenOperator hL : Module.End ℝ
          (Lp ℝ 2 (edp079P4SpaceMeasure L))) μ) ≤ S := by
    refine iSup_le fun μ f hf => ?_
    exact hclass μ f ((Module.End.mem_eigenspace_iff).mp hf)
  have horth : Sᗮ = ⊥ := by
    apply le_antisymm
    · calc
        Sᗮ ≤ (⨆ μ, Module.End.eigenspace
          (edp079H02SpatialGreenOperator hL : Module.End ℝ
            (Lp ℝ 2 (edp079P4SpaceMeasure L))) μ)ᗮ :=
              Submodule.orthogonal_le hle
        _ = ⊥ := edp079H02_spatialGreenOperator_spectralCompleteness hL
    · exact bot_le
  have hclosed : Sᗮᗮ = S := by
    rw [Submodule.orthogonal_orthogonal_eq_closure]
    exact (edp079H02ClampedModeValueSpan hL).isClosed_topologicalClosure.submodule_topologicalClosure_eq
  change S = ⊤
  rw [← hclosed, horth]
  simp

/-- Finite physical modal sums, viewed in the curvature `L²` coordinates. -/
def edp079H02ModalCurvatureGenerators (hL : 0 < L)
    (F : EDP079SpectralEigenGalerkinFamily L) :
    Set (Lp ℝ 2 (edp079P4SpaceMeasure L)) :=
    {v | ∃ K : ℕ, ∃ d : Fin K → ℝ,
    v = edp079H02CurvatureLp hL (edp079P4ModalSum F d)}

/-- Linear span of finite modal curvatures in the curvature `L²` space. -/
noncomputable def edp079H02ModalCurvatureSpan (hL : 0 < L)
    (F : EDP079SpectralEigenGalerkinFamily L) :
    Submodule ℝ (Lp ℝ 2 (edp079P4SpaceMeasure L)) :=
  Submodule.span ℝ (edp079H02ModalCurvatureGenerators hL F)

private theorem edp079H02_strong_of_sq_error
    (hL : 0 < L) {ψ : ℕ → EDP079RegularClampedTest L}
    {φ : EDP079RegularClampedTest L}
    (h : Tendsto
      (fun n => edp079P4TestSqError L (ψ n).phixx φ.phixx) atTop (𝓝 0)) :
    EDP079P4StrongLimit (edp079P4SpaceMeasure L) 2
      (fun n => (ψ n).phixx) φ.phixx := by
  let hf : ∀ n, MemLp (ψ n).phixx 2 (edp079P4SpaceMeasure L) :=
    fun n => edp079H02CurvatureMemLp hL (ψ n)
  let hg : MemLp φ.phixx 2 (edp079P4SpaceMeasure L) :=
    edp079H02CurvatureMemLp hL φ
  refine ⟨hf, hg, ?_⟩
  have hsq : Tendsto
      (fun n => ∫ x, ((ψ n).phixx x - φ.phixx x) ^ 2
        ∂edp079P4SpaceMeasure L) atTop (𝓝 0) := by
    simpa only [edp079P4TestSqError, intervalIntegral.integral_of_le hL.le,
      ← integral_Icc_eq_integral_Ioc] using h
  have eqn (n : ℕ) :
      ENNReal.ofReal
          (Real.sqrt (∫ x, ((ψ n).phixx x - φ.phixx x) ^ 2
            ∂edp079P4SpaceMeasure L)) =
        eLpNorm ((ψ n).phixx - φ.phixx) 2 (edp079P4SpaceMeasure L) := by
    change ENNReal.ofReal
        (Real.sqrt (∫ x, (((ψ n).phixx - φ.phixx) x) ^ 2
          ∂edp079P4SpaceMeasure L)) = _
    rw [← edp079_memLp_norm_sq_integral ((hf n).sub hg),
      Real.sqrt_sq (norm_nonneg _), Lp.norm_toLp,
      ENNReal.ofReal_toReal ((hf n).sub hg).eLpNorm_ne_top]
  simpa only [eqn, Real.sqrt_zero, ENNReal.ofReal_zero] using
    ENNReal.tendsto_ofReal hsq.sqrt

/-- P4 spatial density says precisely that every regular test curvature is
    approximable by finite physical modal curvatures in the `L²` topology. -/
theorem edp079H02_regular_curvature_mem_modalClosure
    (hL : 0 < L) (F : EDP079SpectralEigenGalerkinFamily L)
    (hd : EDP079P4SpatialDensity F) (φ : EDP079RegularClampedTest L) :
    edp079H02CurvatureLp hL φ ∈
      (edp079H02ModalCurvatureSpan hL F).topologicalClosure := by
  obtain ⟨d, hd⟩ := hd φ
  let ψ : ℕ → EDP079RegularClampedTest L :=
    fun K => edp079P4ModalSum F (d K)
  have hstrong := edp079H02_strong_of_sq_error hL (ψ := ψ) (φ := φ) (by
    simpa [ψ] using hd)
  apply mem_closure_iff_seq_limit.mpr
  refine ⟨fun K => edp079H02CurvatureLp hL (ψ K), ?_, ?_⟩
  · intro K
    exact Submodule.subset_span ⟨K, d K, rfl⟩
  · simpa only [ψ, edp079H02CurvatureLp, edp079H02CurvatureMemLp] using
      hstrong.tendsto_toLp

/-- Under the P4 density premise, the completed modal curvature space equals
    the curvature completion of all regular clamped tests. -/
theorem edp079H02_modalClosure_eq_curvatureCompletion
    (hL : 0 < L) (F : EDP079SpectralEigenGalerkinFamily L)
    (hd : EDP079P4SpatialDensity F) :
    (edp079H02ModalCurvatureSpan hL F).topologicalClosure =
      edp079H02CurvatureCompletion hL := by
  let modal := edp079H02ModalCurvatureSpan hL F
  let core := edp079H02CurvatureCore hL
  have hmodal_le_core : modal ≤ core := by
    apply Submodule.span_le.2
    rintro v ⟨K, d, rfl⟩
    exact Submodule.subset_span ⟨edp079P4ModalSum F d, rfl⟩
  have hcore_le_modalClosure : core ≤ modal.topologicalClosure := by
    apply Submodule.span_le.2
    rintro v ⟨φ, rfl⟩
    exact edp079H02_regular_curvature_mem_modalClosure hL F hd φ
  have hmodal_le_coreClosure : modal ≤ core.topologicalClosure :=
    hmodal_le_core.trans core.le_topologicalClosure
  have hmodalClosure_le_coreClosure :
      modal.topologicalClosure ≤ core.topologicalClosure :=
    modal.topologicalClosure_minimal hmodal_le_coreClosure core.isClosed_topologicalClosure
  have hcoreClosure_le_modalClosure :
      core.topologicalClosure ≤ modal.topologicalClosure :=
    core.topologicalClosure_minimal hcore_le_modalClosure modal.isClosed_topologicalClosure
  change modal.topologicalClosure = core.topologicalClosure
  exact le_antisymm hmodalClosure_le_coreClosure hcoreClosure_le_modalClosure

#print axioms edp079H02_curvatureCompletion_complete
#print axioms edp079H02_regular_test_curvature_controls_lower_orders
#print axioms edp079H02_curvature_error_controls_uniform_C1
#print axioms edp079H02_curvatureLp_eq_implies_eq_on_interval
#print axioms edp079H02_regular_cauchy_limits_are_C1
#print axioms edp079H02_curvatureCompletion_has_clamped_representatives
#print axioms edp079H02_curvatureCompletion_representatives_have_moduli
#print axioms edp079H02_curvatureBounded_sequence_has_uniform_subsequence
#print axioms edp079H02_regular_test_graph_norm_equiv
#print axioms edp079H02CurvatureCoreToValueLp
#print axioms edp079H02CurvatureCoreToSlopeLp
#print axioms edp079H02CoreToValueLp_norm_bound
#print axioms edp079H02CoreToSlopeLp_norm_bound
#print axioms edp079H02CurvatureCompletionToValueLp
#print axioms edp079H02_curvatureCompletionToValueLp_norm_bound
#print axioms edp079H02CurvatureCompletionToSlopeLp
#print axioms edp079H02_curvatureCompletionToSlopeLp_norm_bound
#print axioms edp079H02_curvatureCompletion_graph_norm_equiv
#print axioms edp079H02_curvatureCompletionToValueLp_has_representative
#print axioms edp079H02_curvatureCompletionToValueLp_eq_of_primitives
#print axioms edp079H02_curvatureCompletionToSlopeLp_has_representative
#print axioms edp079H02_curvatureCompletion_value_weak_derivative
#print axioms edp079H02_curvatureCompletion_slope_weak_derivative
#print axioms edp079H02_curvatureCompletionToValueLp_compact
#print axioms edp079H02_curvatureCompletionToValueLp_denseRange
#print axioms edp079H02_spatialGreenOperator_compact
#print axioms edp079H02_spatialGreenOperator_selfAdjoint
#print axioms edp079H02_spatialGreenOperator_nonneg
#print axioms edp079H02_spatialGreenOperator_injective
#print axioms edp079H02_spatialGreenOperator_pos
#print axioms edp079H02_spatialGreenOperator_eigenvalue_pos
#print axioms edp079H02_spatialGreenOperator_denseRange
#print axioms edp079H02_spatialGreenOperator_clampedMode_eigenvector
#print axioms edp079H02_spatialGreenOperator_adjoint_clampedMode
#print axioms edp079H02_spatialGreenOperator_eigenvector_weak_form
#print axioms edp079H02_spatialGreenOperator_eigenvector_weak_integral
#print axioms edp079H02_spatialGreenOperator_eigenvector_has_weak_representative
#print axioms edp079H02_spatialGreenOperator_clampedMode_hasEigenvalue
#print axioms edp079H02_spatialGreenOperator_spectralCompleteness
#print axioms edp079H02_clampedValueSpan_dense_of_eigenvector_classification
#print axioms edp079H02_clampedModeCurvature_maps_to_value
#print axioms edp079H02_clampedModeCurvature_inner
#print axioms edp079H02_clampedCurvatureCompletionSpan_dense_of_valueSpan_dense
#print axioms edp079H02_regular_curvature_mem_modalClosure
#print axioms edp079H02_modalClosure_eq_curvatureCompletion

end EDP079

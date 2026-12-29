module

public import MCDS.EDP079GalerkinP3Physical

/-! # Identification of the strong Galerkin curvature limit

Two spatial Poincaré estimates on differences transfer convergence down to the
slope and displacement without changing the indices. Fubini, integration by
parts on each spatial slice, and continuity of `L²` pairings identify both
weak derivatives on the same space-time rectangle.
-/

@[expose] public section

open Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace EDP079

section Fields

variable {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
  (trajectory : ∀ N, EDP079GalerkinTrajectory N)

/-- Physical displacement, before taking its almost-everywhere class. -/
def edp079P3DisplacementField (n : ℕ) (z : ℝ × ℝ) : ℝ :=
  edp079GalerkinField (family.finite n).toGalerkinFamily (trajectory n) z.1 z.2

/-- The spatial derivative of the finite displacement. -/
def edp079P3SlopeField (n : ℕ) (z : ℝ × ℝ) : ℝ :=
  edp079GalerkinFieldX (family.finite n).toGalerkinFamily (trajectory n) z.1 z.2

/-- Joint continuity on the closed rectangle suffices for the test integrability
conditions below; no time derivatives of a test are needed. -/
theorem edp079P3_memLp_of_continuousOn {T L : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) L)) :
    MemLp f 2 (edp079P3SpacetimeMeasure T L) := by
  rw [edp079P3SpacetimeMeasure, Measure.prod_restrict]
  apply (memLp_two_iff_integrable_sq
    (hf.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc))).2
  exact (hf.pow 2).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

private theorem modal_sum_continuous {n : ℕ} (a : EDP079GalerkinTrajectory n)
    {v : Fin n → ℝ → ℝ} (hv : ∀ i, Continuous (v i)) :
    Continuous (fun z : ℝ × ℝ => ∑ i, a.d z.1 i * v i z.2) := by
  apply continuous_finsetSum
  intro i _
  have ha : Continuous (fun t => a.d t i) :=
    continuous_iff_continuousAt.2 fun t => (a.hasDerivAt_d t i).continuousAt
  exact (ha.comp continuous_fst).mul ((hv i).comp continuous_snd)

theorem edp079P3DisplacementField_memLp (T : ℝ) (n : ℕ) :
    MemLp (edp079P3DisplacementField family trajectory n) 2 (edp079P3SpacetimeMeasure T L) := by
  apply edp079P3_memLp_of_continuousOn
  exact (modal_sum_continuous (trajectory n) (v := fun i =>
    ((family.finite n).toGalerkinFamily.mode i).phi) (fun i =>
      continuous_iff_continuousAt.2 fun x =>
        (((family.finite n).toGalerkinFamily.mode i).hasDerivAt_phi x).continuousAt)).continuousOn

theorem edp079P3SlopeField_memLp (T : ℝ) (n : ℕ) :
    MemLp (edp079P3SlopeField family trajectory n) 2 (edp079P3SpacetimeMeasure T L) := by
  apply edp079P3_memLp_of_continuousOn
  exact (modal_sum_continuous (trajectory n) (v := fun i =>
    ((family.finite n).toGalerkinFamily.mode i).phix) (fun i =>
      continuous_iff_continuousAt.2 fun x =>
        (((family.finite n).toGalerkinFamily.mode i).hasDerivAt_phix x).continuousAt)).continuousOn

noncomputable def edp079P3DisplacementLp (T : ℝ) (n : ℕ) :
    Lp ℝ 2 (edp079P3SpacetimeMeasure T L) :=
  (edp079P3DisplacementField_memLp family trajectory T n).toLp _

noncomputable def edp079P3SlopeLp (T : ℝ) (n : ℕ) :
    Lp ℝ 2 (edp079P3SpacetimeMeasure T L) :=
  (edp079P3SlopeField_memLp family trajectory T n).toLp _

/-- Bundle the *actual* finite fields with their spatial derivatives and traces. -/
private def galerkinSlice (n : ℕ) (t : ℝ) : EDP079RegularClampedTest L where
  phi x := edp079P3DisplacementField family trajectory n (t, x)
  phix x := edp079P3SlopeField family trajectory n (t, x)
  phixx x := edp079P3CurvatureField family trajectory n (t, x)
  phi_continuousOn := edp079GalerkinApproximation_continuousOn
    (family.finite n).toEDP079IntervalIndependentGalerkinFamily ((trajectory n).d t)
  phix_continuousOn := edp079GalerkinApproximationX_continuousOn
    (family.finite n).toEDP079IntervalIndependentGalerkinFamily ((trajectory n).d t)
  phixx_continuousOn := edp079GalerkinApproximationXX_continuousOn
    (family.finite n).toEDP079IntervalIndependentGalerkinFamily ((trajectory n).d t)
  hasDerivAt_phi := edp079GalerkinField_spatial_hasDerivAt
    (family.finite n).toGalerkinFamily (trajectory n) t
  hasDerivAt_phix := edp079GalerkinApproximationX_hasDerivAt
    (family.finite n).toGalerkinFamily ((trajectory n).d t)
  phi_zero_left := edp079GalerkinField_zero_left _ _ t
  phi_zero_right := edp079GalerkinField_zero_right _ _ t
  phix_zero_left := edp079GalerkinFieldX_zero_left _ _ t
  phix_zero_right := edp079GalerkinFieldX_zero_right _ _ t

end Fields

private theorem poincare_product {T L : ℝ} (hL : 0 ≤ L)
    {f g : ℝ × ℝ → ℝ} (hf : MemLp f 2 (edp079P3SpacetimeMeasure T L))
    (hg : MemLp g 2 (edp079P3SpacetimeMeasure T L))
    (hgcont : ∀ t, ContinuousOn (fun x => g (t, x)) (Set.uIcc 0 L))
    (hd : ∀ t x, HasDerivAt (fun y => f (t, y)) (g (t, x)) x)
    (h0 : ∀ t, f (t, 0) = 0) :
    ‖hf.toLp f‖ ≤ L * ‖hg.toLp g‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg hL (norm_nonneg _))
  rw [mul_pow, edp079_memLp_norm_sq_integral, edp079_memLp_norm_sq_integral,
    edp079P3SpacetimeMeasure, integral_prod _ hf.integrable_sq, integral_prod _ hg.integrable_sq,
    ← integral_const_mul]
  apply integral_mono hf.integrable_sq.integral_prod_left
    (hg.integrable_sq.integral_prod_left.const_mul _)
  intro t
  have hc : ContinuousOn (fun x => f (t, x)) (Set.Icc 0 L) :=
    fun x _ => (hd t x).continuousAt.continuousWithinAt
  have hp := edp079_poincare_1d hL hc (by simpa only [Set.uIcc_of_le hL] using hgcont t)
    (fun x _ => hd t x) (h0 t)
  simpa only [intervalIntegral.integral_of_le hL, ← integral_Icc_eq_integral_Ioc] using hp

/-- A spatial Poincaré estimate for differences of fields on the cylinder. -/
theorem edp079P3_poincare_difference {T L : ℝ} (hL : 0 ≤ L)
    {f g : ℕ → ℝ × ℝ → ℝ} (hf : ∀ n, MemLp (f n) 2 (edp079P3SpacetimeMeasure T L))
    (hg : ∀ n, MemLp (g n) 2 (edp079P3SpacetimeMeasure T L))
    (hgcont : ∀ n t, ContinuousOn (fun x => g n (t, x)) (Set.uIcc 0 L))
    (hd : ∀ n t x, HasDerivAt (fun y => f n (t, y)) (g n (t, x)) x)
    (h0 : ∀ n t, f n (t, 0) = 0) (n m : ℕ) :
    dist ((hf n).toLp _) ((hf m).toLp _) ≤ L * dist ((hg n).toLp _) ((hg m).toLp _) := by
  simp only [dist_eq_norm, ← MemLp.toLp_sub]
  exact poincare_product hL ((hf n).sub (hf m)) ((hg n).sub (hg m))
    (fun t => (hgcont n t).sub (hgcont m t)) (fun t x => (hd n t x).sub (hd m t x))
    (fun t => by simp [h0])

#print axioms edp079P3_poincare_difference

section Estimates

variable {L : ℝ} (hL : 0 ≤ L) (family : EDP079SpectralEigenGalerkinFamily L)
  (trajectory : ∀ N, EDP079GalerkinTrajectory N) (T : ℝ)

include hL

/-- Poincaré for differences at arbitrary, possibly different, Galerkin dimensions. -/
theorem edp079P3_displacement_dist_le (n m : ℕ) :
    dist (edp079P3DisplacementLp family trajectory T n)
      (edp079P3DisplacementLp family trajectory T m) ≤
      L * dist (edp079P3SlopeLp family trajectory T n) (edp079P3SlopeLp family trajectory T m) :=
  edp079P3_poincare_difference hL (edp079P3DisplacementField_memLp family trajectory T)
    (edp079P3SlopeField_memLp family trajectory T)
    (fun n t => (galerkinSlice family trajectory n t).phix_continuousOn)
    (fun n t => (galerkinSlice family trajectory n t).hasDerivAt_phi)
    (fun n t => (galerkinSlice family trajectory n t).phi_zero_left) n m

/-- The slope differences are controlled by the curvature differences in product `L²`. -/
theorem edp079P3_slope_dist_le (n m : ℕ) :
    dist (edp079P3SlopeLp family trajectory T n) (edp079P3SlopeLp family trajectory T m) ≤
      L * dist (edp079P3CurvatureLp hL family trajectory T n)
        (edp079P3CurvatureLp hL family trajectory T m) :=
  edp079P3_poincare_difference hL (edp079P3SlopeField_memLp family trajectory T)
    (edp079P3CurvatureField_memLp hL family trajectory T)
    (fun n t => (galerkinSlice family trajectory n t).phixx_continuousOn)
    (fun n t => (galerkinSlice family trajectory n t).hasDerivAt_phix)
    (fun n t => (galerkinSlice family trajectory n t).phix_zero_left) n m

end Estimates

/-- An `L²` test and its `L²` spatial derivative. Time dependence need not be
continuous. Spatial regularity is only required on the physical intervals. -/
structure EDP079P3SpatialTestPair (T L : ℝ) (φ φx : ℝ × ℝ → ℝ) : Prop where
  memLp : MemLp φ 2 (edp079P3SpacetimeMeasure T L)
  memLp_x : MemLp φx 2 (edp079P3SpacetimeMeasure T L)
  continuousOn : ∀ t ∈ Set.Icc (0 : ℝ) T, ContinuousOn (fun x => φ (t, x)) (Set.Icc 0 L)
  continuousOn_x : ∀ t ∈ Set.Icc (0 : ℝ) T, ContinuousOn (fun x => φx (t, x)) (Set.Icc 0 L)
  derivative : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Set.Ioo (0 : ℝ) L,
    HasDerivAt (fun y => φ (t, y)) (φx (t, x)) x

/-- Weak spatial derivative for product-measure `L²` representatives. Since the
finite fields have zero traces, the tests themselves need no boundary condition. -/
def EDP079P3WeakSpatialDerivative (T L : ℝ) (u p : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)) :
    Prop :=
  ∀ (φ φx : ℝ × ℝ → ℝ), EDP079P3SpatialTestPair T L φ φx →
    (∫ z, p z * φ z ∂edp079P3SpacetimeMeasure T L) =
      -(∫ z, u z * φx z ∂edp079P3SpacetimeMeasure T L)

/-- Identification of the two consecutive weak spatial derivatives. -/
structure EDP079P3WeakSpatialIdentification (T L : ℝ)
    (u p w : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)) : Prop where
  slope : EDP079P3WeakSpatialDerivative T L u p
  curvature : EDP079P3WeakSpatialDerivative T L p w

/-- Twice integrating by parts identifies `w` against any spatial `C²` test
with square-integrable jets (in particular, any such clamped test). -/
theorem EDP079P3WeakSpatialIdentification.second {T L : ℝ}
    {u p w : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (h : EDP079P3WeakSpatialIdentification T L u p w)
    {φ φx φxx : ℝ × ℝ → ℝ} (hφ : EDP079P3SpatialTestPair T L φ φx)
    (hφx : EDP079P3SpatialTestPair T L φx φxx) :
    (∫ z, w z * φ z ∂edp079P3SpacetimeMeasure T L) =
      ∫ z, u z * φxx z ∂edp079P3SpacetimeMeasure T L := by
  rw [h.curvature φ φx hφ, h.slope φx φxx hφx, neg_neg]

/-- Direct formulation for time-dependent members of the existing clamped
test space. The three integrability premises involve only the test itself. -/
theorem EDP079P3WeakSpatialIdentification.clamped {T L : ℝ} (hL : 0 ≤ L)
    {u p w : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (h : EDP079P3WeakSpatialIdentification T L u p w)
    (φ : ℝ → EDP079RegularClampedTest L)
    (hφ : MemLp (fun z : ℝ × ℝ => (φ z.1).phi z.2) 2 (edp079P3SpacetimeMeasure T L))
    (hφx : MemLp (fun z : ℝ × ℝ => (φ z.1).phix z.2) 2 (edp079P3SpacetimeMeasure T L))
    (hφxx : MemLp (fun z : ℝ × ℝ => (φ z.1).phixx z.2) 2 (edp079P3SpacetimeMeasure T L)) :
    (∫ z, w z * (φ z.1).phi z.2 ∂edp079P3SpacetimeMeasure T L) =
      ∫ z, u z * (φ z.1).phixx z.2 ∂edp079P3SpacetimeMeasure T L := by
  apply h.second (φx := fun z => (φ z.1).phix z.2)
  · exact ⟨hφ, hφx,
      fun t _ => by simpa only [Set.uIcc_of_le hL] using (φ t).phi_continuousOn,
      fun t _ => by simpa only [Set.uIcc_of_le hL] using (φ t).phix_continuousOn,
      fun t _ x _ => (φ t).hasDerivAt_phi x⟩
  · exact ⟨hφx, hφxx,
      fun t _ => by simpa only [Set.uIcc_of_le hL] using (φ t).phix_continuousOn,
      fun t _ => by simpa only [Set.uIcc_of_le hL] using (φ t).phixx_continuousOn,
      fun t _ x _ => (φ t).hasDerivAt_phix x⟩

theorem edp079_spatial_integration_by_parts {T L : ℝ} (hL : 0 ≤ L)
    {f g : ℝ × ℝ → ℝ} (hf : MemLp f 2 (edp079P3SpacetimeMeasure T L))
    (hg : MemLp g 2 (edp079P3SpacetimeMeasure T L))
    (hgc : ∀ t, ContinuousOn (fun x => g (t, x)) (Set.uIcc 0 L))
    (hd : ∀ t x, HasDerivAt (fun y => f (t, y)) (g (t, x)) x)
    (h0 : ∀ t, f (t, 0) = 0) (hR : ∀ t, f (t, L) = 0)
    {φ φx : ℝ × ℝ → ℝ} (hφ : EDP079P3SpatialTestPair T L φ φx) :
    (∫ z, g z * φ z ∂edp079P3SpacetimeMeasure T L) =
      -(∫ z, f z * φx z ∂edp079P3SpacetimeMeasure T L) := by
  rw [edp079P3SpacetimeMeasure, integral_prod (fun z => g z * φ z) (hg.integrable_mul hφ.memLp),
    integral_prod (fun z => f z * φx z) (hf.integrable_mul hφ.memLp_x), ← integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := T))]
    with t ht
  have hfc : ContinuousOn (fun x => f (t, x)) (Set.uIcc 0 L) :=
    fun x _ => (hd t x).continuousAt.continuousWithinAt
  have hφc := hφ.continuousOn t ht
  have hφxc := hφ.continuousOn_x t ht
  rw [← Set.uIcc_of_le hL] at hφc hφxc
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hfc hφc
    (fun x _ => hd t x)
    (fun x hx => hφ.derivative t ht x (by simpa only [min_eq_left hL, max_eq_right hL] using hx))
    (hgc t).intervalIntegrable hφxc.intervalIntegrable
  simp only [hR, h0, zero_mul, sub_zero, zero_sub, intervalIntegral.integral_of_le hL,
    ← integral_Icc_eq_integral_Ioc] at h
  simpa only [neg_neg] using congrArg Neg.neg h.symm

private theorem tendsto_pairings {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} (hf : ∀ n, MemLp (f n) 2 μ) {u : Lp ℝ 2 μ}
    (hu : Tendsto (fun n => (hf n).toLp _) atTop (𝓝 u)) {φ : α → ℝ} (hφ : MemLp φ 2 μ) :
    Tendsto (fun n => ∫ z, f n z * φ z ∂μ) atTop (𝓝 (∫ z, u z * φ z ∂μ)) := by
  have pairing (v : Lp ℝ 2 μ) :
      ⟪v, hφ.toLp φ⟫_ℝ = ∫ z, v z * φ z ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hφ.coeFn_toLp] with z hz
    rw [Real.inner_apply, hz]
  have h := hu.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hφ.toLp φ))
  simp only [pairing] at h
  apply h.congr
  intro n
  apply integral_congr_ae
  filter_upwards [(hf n).coeFn_toLp] with z hz
  rw [hz]

private theorem derivative_of_convergence {T L : ℝ} (hL : 0 ≤ L)
    {f g : ℕ → ℝ × ℝ → ℝ} (hf : ∀ n, MemLp (f n) 2 (edp079P3SpacetimeMeasure T L))
    (hg : ∀ n, MemLp (g n) 2 (edp079P3SpacetimeMeasure T L))
    (hgc : ∀ n t, ContinuousOn (fun x => g n (t, x)) (Set.uIcc 0 L))
    (hd : ∀ n t x, HasDerivAt (fun y => f n (t, y)) (g n (t, x)) x)
    (h0 : ∀ n t, f n (t, 0) = 0) (hR : ∀ n t, f n (t, L) = 0)
    {u p : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (hu : Tendsto (fun n => (hf n).toLp _) atTop (𝓝 u))
    (hp : Tendsto (fun n => (hg n).toLp _) atTop (𝓝 p)) :
    EDP079P3WeakSpatialDerivative T L u p := by
  intro φ φx hφ
  exact tendsto_nhds_unique_of_eventuallyEq (tendsto_pairings hg hp hφ.memLp)
    (tendsto_pairings hf hu hφ.memLp_x).neg (Eventually.of_forall fun n =>
      edp079_spatial_integration_by_parts hL (hf n) (hg n) (hgc n) (hd n) (h0 n) (hR n) hφ)

private theorem cauchy_of_distance_bound {E : Type*} [PseudoMetricSpace E] {f g : ℕ → E}
    {K : ℝ} (hg : CauchySeq g) (h : ∀ n m, dist (f n) (f m) ≤ K * dist (g n) (g m)) :
    CauchySeq f := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0] at hg ⊢
  exact squeeze_zero (fun _ => dist_nonneg) (fun i => h i.1 i.2)
    (by simpa only [mul_zero] using hg.const_mul K)

/-- Strong curvature convergence yields strong displacement and slope convergence
along the **given** sequence of indices. No further extraction, compactness of
the lower fields, or assumption about the limit's derivatives is needed. -/
theorem edp079P3_identification_of_curvature_tendsto
    {L : ℝ} (hL : 0 ≤ L) (family : EDP079SpectralEigenGalerkinFamily L)
    (trajectory : ∀ N, EDP079GalerkinTrajectory N) (T : ℝ) (s : ℕ → ℕ)
    (w : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hw : Tendsto (fun n => edp079P3CurvatureLp hL family trajectory T (s n)) atTop (𝓝 w)) :
    ∃ u p : Lp ℝ 2 (edp079P3SpacetimeMeasure T L),
      Tendsto (fun n => edp079P3DisplacementLp family trajectory T (s n)) atTop (𝓝 u) ∧
      Tendsto (fun n => edp079P3SlopeLp family trajectory T (s n)) atTop (𝓝 p) ∧
      EDP079P3WeakSpatialIdentification T L u p w := by
  have hpc := cauchy_of_distance_bound hw.cauchySeq (fun n m =>
    edp079P3_slope_dist_le hL family trajectory T (s n) (s m))
  have huc := cauchy_of_distance_bound hpc (fun n m =>
    edp079P3_displacement_dist_le hL family trajectory T (s n) (s m))
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hpc
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete huc
  let a := fun n => galerkinSlice family trajectory (s n)
  refine ⟨u, p, hu, hp, ⟨?_, ?_⟩⟩
  · exact derivative_of_convergence hL
      (fun n => edp079P3DisplacementField_memLp family trajectory T (s n))
      (fun n => edp079P3SlopeField_memLp family trajectory T (s n))
      (fun n t => (a n t).phix_continuousOn) (fun n t => (a n t).hasDerivAt_phi)
      (fun n t => (a n t).phi_zero_left) (fun n t => (a n t).phi_zero_right) hu hp
  · exact derivative_of_convergence hL
      (fun n => edp079P3SlopeField_memLp family trajectory T (s n))
      (fun n => edp079P3CurvatureField_memLp hL family trajectory T (s n))
      (fun n t => (a n t).phixx_continuousOn) (fun n t => (a n t).hasDerivAt_phix)
      (fun n t => (a n t).phix_zero_left) (fun n t => (a n t).phix_zero_right) hp hw

/-- The two physical P2 bounds and the integrated spectral bound suffice for
one strongly convergent subsequence of all three fields, with identified limits. -/
theorem edp079P3_identified_subsequence_of_P2_and_integrated_bound
    {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (family : EDP079SpectralEigenGalerkinFamily L)
    (trajectory : ∀ n, EDP079GalerkinTrajectory n) {U V B : ℝ}
    (hU : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXX (family.finite n).toGalerkinFamily (trajectory n) t x) ^ 2) ≤ U)
    (hV : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (family.finite n).toGalerkinFamily (trajectory n) t x) ^ 2) ≤ V)
    (hB : ∀ n, (∫ t in (0 : ℝ)..T, (edp079P3SpectralX family trajectory n t) ^ 2) ≤ B) :
    ∃ (s : ℕ → ℕ) (u p w : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)), StrictMono s ∧
      Tendsto (fun n => edp079P3DisplacementLp family trajectory T (s n)) atTop (𝓝 u) ∧
      Tendsto (fun n => edp079P3SlopeLp family trajectory T (s n)) atTop (𝓝 p) ∧
      Tendsto (fun n => edp079P3CurvatureLp hL family trajectory T (s n)) atTop (𝓝 w) ∧
      EDP079P3WeakSpatialIdentification T L u p w := by
  obtain ⟨w, s, hs, hw⟩ :=
    edp079P3_curvature_subsequence_of_P2_and_integrated_bound hL hT family trajectory hU hV hB
  obtain ⟨u, p, hu, hp, hid⟩ := edp079P3_identification_of_curvature_tendsto
    hL family trajectory T s w hw
  exact ⟨s, u, p, w, hs, hu, hp, hw, hid⟩

end EDP079

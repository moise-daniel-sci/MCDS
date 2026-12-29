module

public import MCDS.EDP079WeakSobolevP9

@[expose] public section

open Filter MeasureTheory Topology
open scoped BoundedContinuousFunction ContDiff InnerProductSpace Real

namespace EDP079

/-- Triples with distributional derivatives in `L²` and zero endpoint traces.
The continuous representatives used for the traces are constructed from the
distributional identities and are unique on the closed interval. -/
def EDP079DistributionalClampedTriples {L : ℝ} (hL : 0 < L) :
    Set (edp079P9SpatialLp L × edp079P9SpatialLp L × edp079P9SpatialLp L) :=
  {p | ∃ (huv : EDP079DistributionalDerivative p.1 p.2.1)
      (hvz : EDP079DistributionalDerivative p.2.1 p.2.2),
    let u := edp079P9DistributionalRepresentative hL p.1 p.2.1 huv
    let v := edp079P9DistributionalRepresentative hL p.2.1 p.2.2 hvz
    u 0 = 0 ∧ u L = 0 ∧ v 0 = 0 ∧ v L = 0}

private theorem continuous_to_Lp_eq {L : ℝ} (hL : 0 < L)
    {F : ℝ → ℝ} (hF : Continuous F) (v : edp079P9SpatialLp L)
    (hv : F =ᵐ[edp079P4SpaceMeasure L] v) :
    edp079H02ContinuousMapToValueLp hL ⟨fun x => F x, hF.continuousOn.domRestrict⟩ = v := by
  apply Lp.ext
  filter_upwards [edp079P9_continuousMapToValueLp_ae hL ⟨fun x => F x, hF.continuousOn.domRestrict⟩,
    hv, ae_restrict_mem measurableSet_Icc] with x hmap hv hx
  change _ = _ at hmap
  rw [hmap]
  change F (Set.projIcc 0 L hL.le x) = v x
  rw [Set.projIcc_of_mem hL.le hx]
  exact hv

private theorem weak_from_ac {L : ℝ} (hL : 0 < L) {F G : ℝ → ℝ}
    (hF : AbsolutelyContinuousOnInterval F 0 L)
    (hder : ∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L → HasDerivAt F (G x) x)
    (φ : EDP079RegularClampedTest L) :
    (∫ x in (0 : ℝ)..L, F x * φ.phix x) =
      -(∫ x in (0 : ℝ)..L, G x * φ.phi x) := by
  have hleft : (∫ x in (0 : ℝ)..L, F x * φ.phix x) =
      ∫ x in (0 : ℝ)..L, F x * deriv φ.phi x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [] with x _
    rw [(φ.hasDerivAt_phi x).deriv]
  have hright : (∫ x in (0 : ℝ)..L, deriv F x * φ.phi x) =
      ∫ x in (0 : ℝ)..L, G x * φ.phi x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hder] with x hx hxmem
    have hxIcc : x ∈ Set.Icc (0 : ℝ) L := by
      simpa [Set.uIcc_of_le hL.le] using Set.uIoc_subset_uIcc hxmem
    rw [(hx hxIcc).deriv]
  rw [hleft, hF.integral_mul_deriv_eq_deriv_mul
    (edp079P9_regular_test_absolutelyContinuous hL φ), hright]
  simp [φ.phi_zero_left, φ.phi_zero_right]

/-- An `L²` distributional derivative also satisfies integration by parts
against regular clamped tests, without imposing traces on the differentiated
function. -/
theorem edp079P9_distributional_derivative_regular_test {L : ℝ} (hL : 0 < L)
    {f g : edp079P9SpatialLp L} (hfg : EDP079DistributionalDerivative f g)
    (φ : EDP079RegularClampedTest L) :
    (∫ x, f x * φ.phix x ∂edp079P4SpaceMeasure L) =
      -(∫ x, g x * φ.phi x ∂edp079P4SpaceMeasure L) := by
  let F := edp079P9DistributionalRepresentative hL f g hfg
  have hF := edp079P9_distributionalRepresentative_spec hL f g hfg
  have hw := weak_from_ac hL hF.2.1 hF.2.2.2 φ
  have hleft : (∫ x in (0 : ℝ)..L, F x * φ.phix x) =
      ∫ x, f x * φ.phix x ∂edp079P4SpaceMeasure L := by
    rw [intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc]
    change (∫ x, F x * φ.phix x ∂edp079P4SpaceMeasure L) = _
    apply integral_congr_ae
    filter_upwards [hF.2.2.1] with x hx
    change F x = f x at hx
    rw [hx]
  have hright : (∫ x in (0 : ℝ)..L, g x * φ.phi x) =
      ∫ x, g x * φ.phi x ∂edp079P4SpaceMeasure L := by
    rw [intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc]
  rwa [hleft, hright] at hw

/-- The curvature completion is exactly the independently defined
distributional space with zero traces, in both directions. -/
theorem edp079P9_sobolevH02_iff_distributional_clamped {L : ℝ} (hL : 0 < L)
    (p : edp079P9SpatialLp L × edp079P9SpatialLp L × edp079P9SpatialLp L) :
    p ∈ EDP079SobolevH02 hL ↔ p ∈ EDP079DistributionalClampedTriples hL := by
  constructor
  · intro hp
    have huv : EDP079DistributionalDerivative p.1 p.2.1 := fun φ hφ hs =>
      (edp079P9_sobolevH02_Lp_smooth_weak_derivatives hL hp φ hφ hs).1
    have hvz : EDP079DistributionalDerivative p.2.1 p.2.2 := fun φ hφ hs =>
      (edp079P9_sobolevH02_Lp_smooth_weak_derivatives hL hp φ hφ hs).2
    obtain ⟨u, v, hu, hv, hu0, huL, hv0, hvL, _⟩ :=
      edp079P9_sobolevH02_has_smooth_weak_derivatives hL hp
    have huAE : edp079H02ExtendContinuousMap hL u =ᵐ[edp079P4SpaceMeasure L] p.1 := by
      rw [hu]
      exact (edp079P9_continuousMapToValueLp_ae hL u).symm
    have hvAE : edp079H02ExtendContinuousMap hL v =ᵐ[edp079P4SpaceMeasure L] p.2.1 := by
      rw [hv]
      exact (edp079P9_continuousMapToValueLp_ae hL v).symm
    have huEq := edp079P9_distributionalRepresentative_eqOn hL p.1 p.2.1 huv
      (edp079H02ExtendContinuousMap hL u).continuous huAE
    have hvEq := edp079P9_distributionalRepresentative_eqOn hL p.2.1 p.2.2 hvz
      (edp079H02ExtendContinuousMap hL v).continuous hvAE
    refine ⟨huv, hvz, ?_, ?_, ?_, ?_⟩
    · simpa [edp079H02ExtendContinuousMap, Set.projIcc_of_mem hL.le
        (show (0 : ℝ) ∈ Set.Icc 0 L from ⟨le_rfl, hL.le⟩), hu0] using
        huEq (show (0 : ℝ) ∈ Set.Icc 0 L from ⟨le_rfl, hL.le⟩)
    · simpa [edp079H02ExtendContinuousMap, Set.projIcc_of_mem hL.le
        (show L ∈ Set.Icc 0 L from ⟨hL.le, le_rfl⟩), huL] using
        huEq (show L ∈ Set.Icc 0 L from ⟨hL.le, le_rfl⟩)
    · simpa [edp079H02ExtendContinuousMap, Set.projIcc_of_mem hL.le
        (show (0 : ℝ) ∈ Set.Icc 0 L from ⟨le_rfl, hL.le⟩), hv0] using
        hvEq (show (0 : ℝ) ∈ Set.Icc 0 L from ⟨le_rfl, hL.le⟩)
    · simpa [edp079H02ExtendContinuousMap, Set.projIcc_of_mem hL.le
        (show L ∈ Set.Icc 0 L from ⟨hL.le, le_rfl⟩), hvL] using
        hvEq (show L ∈ Set.Icc 0 L from ⟨hL.le, le_rfl⟩)
  · rintro ⟨huv, hvz, hu0, huL, hv0, hvL⟩
    let U := edp079P9DistributionalRepresentative hL p.1 p.2.1 huv
    let V := edp079P9DistributionalRepresentative hL p.2.1 p.2.2 hvz
    have hu := edp079P9_distributionalRepresentative_spec hL p.1 p.2.1 huv
    have hv := edp079P9_distributionalRepresentative_spec hL p.2.1 p.2.2 hvz
    have hvAE : ∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L → V x = p.2.1 x :=
      (ae_restrict_iff' measurableSet_Icc).1 hv.2.2.1
    have huvDer : ∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L → HasDerivAt U (V x) x := by
      filter_upwards [hu.2.2.2, hvAE] with x hux hvx hx
      rw [hvx hx]
      exact hux hx
    obtain ⟨w, hw, hU, hV⟩ :=
      edp079P9_weak_clamped_triplet_in_completion hL hu.1 hv.1 p.2.2
        (fun φ => weak_from_ac hL hu.2.1 huvDer φ)
        (fun φ => weak_from_ac hL hv.2.1 hv.2.2.2 φ) hu0 huL hv0 hvL
    have hUlp := continuous_to_Lp_eq hL hu.1 p.1 hu.2.2.1
    have hVlp := continuous_to_Lp_eq hL hv.1 p.2.1 hv.2.2.1
    change p ∈ (edp079P9SobolevTripletMap hL).range
    refine ⟨w, ?_⟩
    change (edp079H02CurvatureCompletionToValueLp hL w,
      edp079H02CurvatureCompletionToSlopeLp hL w, (w : edp079P9SpatialLp L)) = p
    exact Prod.ext (hU.trans hUlp) (Prod.ext (hV.trans hVlp) hw)

/-- An absolutely continuous representative with an `L²` derivative satisfies
the distributional identity, independently of the chosen `L²` representatives. -/
theorem edp079P9_ac_representative_distributional_derivative {L : ℝ} (hL : 0 < L)
    {f g : edp079P9SpatialLp L} {F : ℝ → ℝ}
    (hFac : AbsolutelyContinuousOnInterval F 0 L)
    (hF : F =ᵐ[edp079P4SpaceMeasure L] f)
    (hder : ∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L → HasDerivAt F (g x) x) :
    EDP079DistributionalDerivative f g := by
  intro φ hφ hs
  let ψ := edp079P9_compactSmoothClampedTest φ hφ hs
  have hw := weak_from_ac hL hFac hder ψ
  change (∫ x in (0 : ℝ)..L, F x * deriv φ x) =
    -(∫ x in (0 : ℝ)..L, g x * φ x) at hw
  have hs0 : Function.support φ ⊆ Set.Ioc (0 : ℝ) L :=
    (subset_closure : Function.support φ ⊆ tsupport φ).trans
      (hs.trans Set.Ioo_subset_Ioc_self)
  have hs1 : Function.support (deriv φ) ⊆ Set.Ioc (0 : ℝ) L :=
    support_deriv_subset.trans (hs.trans Set.Ioo_subset_Ioc_self)
  have integral (a b : ℝ → ℝ) (hb : Function.support b ⊆ Set.Ioc (0 : ℝ) L) :
      (∫ x in (0 : ℝ)..L, a x * b x) = ∫ x, a x * b x :=
    intervalIntegral.integral_eq_integral_of_support_subset
      ((Function.support_mul_subset_right a b).trans hb)
  rw [integral _ _ hs1, integral _ _ hs0] at hw
  have hleft : (∫ x, F x * deriv φ x) = ∫ x, f x * deriv φ x := by
    apply integral_congr_ae
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hF] with x hx
    by_cases h : x ∈ Set.Icc (0 : ℝ) L
    · rw [hx h]
    · have hz : deriv φ x = 0 := Function.notMem_support.mp (fun h' =>
        h (Set.Ioc_subset_Icc_self (hs1 h')))
      simp [hz]
  rwa [hleft] at hw

/-- The clamped distributional `H⁴` domain, with the fourth derivative in
`L²`; traces are defined by the first two derivative identities. -/
def EDP079DistributionalBiharmonicDomain {L : ℝ} (hL : 0 < L) :
    Set (edp079P9SpatialLp L) :=
  {u | ∃ v z r f : edp079P9SpatialLp L,
    (u, v, z) ∈ EDP079DistributionalClampedTriples hL ∧
      EDP079DistributionalDerivative z r ∧ EDP079DistributionalDerivative r f}

private theorem distributional_second_derivative_regular_test {L : ℝ} (hL : 0 < L)
    {z r f : edp079P9SpatialLp L}
    (hzr : EDP079DistributionalDerivative z r)
    (hrf : EDP079DistributionalDerivative r f)
    (φ : EDP079RegularClampedTest L) :
    ⟪z, edp079H02CurvatureLp hL φ⟫_ℝ = ⟪f, edp079H02ValueLp hL φ⟫_ℝ := by
  let Z := edp079P9DistributionalRepresentative hL z r hzr
  let R := edp079P9DistributionalRepresentative hL r f hrf
  have hZ := edp079P9_distributionalRepresentative_spec hL z r hzr
  have hR := edp079P9_distributionalRepresentative_spec hL r f hrf
  have hφxAC : AbsolutelyContinuousOnInterval φ.phix 0 L := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    rw [Set.uIcc_of_le hL.le]
    apply (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hL)).2
    refine ⟨fun x _ => (φ.hasDerivAt_phix x).differentiableAt.differentiableWithinAt, ?_⟩
    have hφxx : ContinuousOn φ.phixx (Set.Icc (0 : ℝ) L) := by
      simpa only [Set.uIcc_of_le hL.le] using φ.phixx_continuousOn
    apply hφxx.congr
    intro x hx
    exact (φ.hasDerivAt_phix x).hasDerivWithinAt.derivWithin
      ((uniqueDiffOn_Icc hL).uniqueDiffWithinAt hx)
  have hleft : (∫ x in (0 : ℝ)..L, Z x * φ.phixx x) =
      ∫ x in (0 : ℝ)..L, Z x * deriv φ.phix x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [] with x _
    rw [(φ.hasDerivAt_phix x).deriv]
  have hright : (∫ x in (0 : ℝ)..L, deriv Z x * φ.phix x) =
      ∫ x in (0 : ℝ)..L, r x * φ.phix x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hZ.2.2.2] with x hx hxmem
    have hxI : x ∈ Set.Icc (0 : ℝ) L := by
      simpa [Set.uIcc_of_le hL.le] using Set.uIoc_subset_uIcc hxmem
    rw [(hx hxI).deriv]
  have hzint : (∫ x in (0 : ℝ)..L, z x * φ.phixx x) =
      ∫ x in (0 : ℝ)..L, Z x * φ.phixx x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hZ.2.2.1] with x hx hxmem
    have hxI : x ∈ Set.Icc (0 : ℝ) L := by
      simpa [Set.uIcc_of_le hL.le] using Set.uIoc_subset_uIcc hxmem
    rw [← hx hxI]
  have hrint : (∫ x in (0 : ℝ)..L, r x * φ.phix x) =
      ∫ x in (0 : ℝ)..L, R x * φ.phix x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hR.2.2.1] with x hx hxmem
    have hxI : x ∈ Set.Icc (0 : ℝ) L := by
      simpa [Set.uIcc_of_le hL.le] using Set.uIoc_subset_uIcc hxmem
    rw [← hx hxI]
  have hweakR := weak_from_ac hL hR.2.1 hR.2.2.2 φ
  have hparts : (∫ x in (0 : ℝ)..L, Z x * φ.phixx x) =
      -(∫ x in (0 : ℝ)..L, r x * φ.phix x) := by
    rw [hleft, hZ.2.1.integral_mul_deriv_eq_deriv_mul hφxAC, hright]
    simp [φ.phix_zero_left, φ.phix_zero_right]
  have hlp := edp079H02_Lp_inner_eq_intervalIntegral hL
    (Lp.memLp z) (edp079H02CurvatureMemLp hL φ)
  have hrp := edp079H02_Lp_inner_eq_intervalIntegral hL
    (Lp.memLp f) (edp079H02ValueMemLp hL φ)
  rw [Lp.toLp_coeFn] at hlp hrp
  change ⟪z, edp079H02CurvatureLp hL φ⟫_ℝ =
    ∫ x in (0 : ℝ)..L, z x * φ.phixx x at hlp
  change ⟪f, edp079H02ValueLp hL φ⟫_ℝ =
    ∫ x in (0 : ℝ)..L, f x * φ.phi x at hrp
  rw [hlp, hrp, hzint, hparts, hrint, hweakR, neg_neg]

/-- Every element of the Green-operator domain has four distributional
derivatives in `L²` and satisfies the clamped trace conditions. -/
theorem edp079P9_biharmonicDomain_subset_distributional {L : ℝ} (hL : 0 < L)
    {u : edp079P9SpatialLp L} (hu : u ∈ EDP079BiharmonicDomain hL) :
    u ∈ EDP079DistributionalBiharmonicDomain hL := by
  let : CompleteSpace (edp079H02CurvatureCompletion hL) :=
    edp079H02_curvatureCompletion_complete hL
  obtain ⟨f, hf⟩ := hu
  change edp079H02SpatialGreenOperator hL f = u at hf
  let q := edp079P9SobolevGreenSolution hL f
  have hqu : q.val.1 = u := by
    rw [← edp079P9_sobolevValueInclusion_apply hL,
      edp079P9_sobolevGreenSolution_displacement, hf]
  have hqz : q.val.2.2 =
      ((edp079H02CurvatureCompletionToValueLp hL).adjoint f :
        edp079P9SpatialLp L) := by
    rw [← edp079P9_sobolevH02_inverse_curvature hL q]
    change (edp079P9SobolevCurvatureMap hL q : edp079P9SpatialLp L) = _
    rw [edp079P9_sobolevGreenSolution_curvature]
  obtain ⟨w, w₁, hwc, hw₁c, hw₁ac, hw, hw₁, hz⟩ :=
    edp079P9_green_curvature_C1 hL f
  let hw₁lp : MemLp w₁ 2 (edp079P4SpaceMeasure L) :=
    edp079P4_interval_memLp hw₁c.continuousOn 2
  let r := hw₁lp.toLp w₁
  have hwac : AbsolutelyContinuousOnInterval w 0 L := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    rw [Set.uIcc_of_le hL.le]
    apply (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hL)).2
    refine ⟨fun x _ => (hw x).differentiableAt.differentiableWithinAt, ?_⟩
    apply hw₁c.continuousOn.congr
    intro x hx
    exact (hw x).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hL).uniqueDiffWithinAt hx)
  have hwrep : w =ᵐ[edp079P4SpaceMeasure L] q.val.2.2 := by
    rw [hqz]
    filter_upwards [hz] with x hx
    exact hx.symm
  have hwr : ∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L → HasDerivAt w (r x) x := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hw₁lp.coeFn_toLp] with x hx hxI
    rw [hx hxI]
    exact hw x
  have hw₁rep : w₁ =ᵐ[edp079P4SpaceMeasure L] r := hw₁lp.coeFn_toLp.symm
  have hw₁der : ∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L → HasDerivAt w₁ (f x) x :=
    (ae_restrict_iff' measurableSet_Icc).1 hw₁
  have hclamped := (edp079P9_sobolevH02_iff_distributional_clamped hL q.val).1 q.property
  change (q.val.1, q.val.2.1, q.val.2.2) ∈ EDP079DistributionalClampedTriples hL at hclamped
  rw [hqu] at hclamped
  exact ⟨q.val.2.1, q.val.2.2, r, f, hclamped,
    edp079P9_ac_representative_distributional_derivative hL hwac hwrep hwr,
    edp079P9_ac_representative_distributional_derivative hL hw₁ac hw₁rep hw₁der⟩

/-- A clamped distributional fourth derivative is inverted by the Green operator. -/
theorem edp079P9_green_eq_of_distributional {L : ℝ} (hL : 0 < L)
    {u v z r f : edp079P9SpatialLp L}
    (hclamped : (u, v, z) ∈ EDP079DistributionalClampedTriples hL)
    (hzr : EDP079DistributionalDerivative z r)
    (hrf : EDP079DistributionalDerivative r f) :
    edp079H02SpatialGreenOperator hL f = u := by
    let : CompleteSpace (edp079H02CurvatureCompletion hL) :=
      edp079H02_curvatureCompletion_complete hL
    let p : EDP079SobolevH02 hL :=
      ⟨(u, v, z), (edp079P9_sobolevH02_iff_distributional_clamped hL _).2 hclamped⟩
    let w := (edp079P9_curvatureCompletionEquivSobolevH02 hL).symm p
    have hwz : (w : edp079P9SpatialLp L) = z :=
      edp079P9_sobolevH02_inverse_curvature hL p
    have hwJ : edp079H02CurvatureCompletionToValueLp hL w = u := by
      change edp079P9SobolevValueInclusion hL p = u
      exact edp079P9_sobolevValueInclusion_apply hL p
    let d := w - (edp079H02CurvatureCompletionToValueLp hL).adjoint f
    have horth := (edp079P9_curvatureCompletion_iff_affine_orthogonal hL
      (d : edp079P9SpatialLp L)).mp d.property
    have hd : (d : edp079P9SpatialLp L) = 0 := by
      apply edp079P9_curvature_affine_orthogonal_eq_zero hL
      · intro φ
        change ⟪(w : edp079P9SpatialLp L) -
          ((edp079H02CurvatureCompletionToValueLp hL).adjoint f : edp079P9SpatialLp L),
          edp079H02CurvatureLp hL φ⟫_ℝ = 0
        rw [hwz, inner_sub_left,
          distributional_second_derivative_regular_test hL hzr hrf,
          edp079P9_adjoint_regular_test, sub_self]
      · exact horth.1
      · exact horth.2
    have hwEq : w = (edp079H02CurvatureCompletionToValueLp hL).adjoint f := by
      have : d = 0 := Subtype.ext (by simpa using hd)
      exact sub_eq_zero.mp this
    change edp079H02CurvatureCompletionToValueLp hL
      ((edp079H02CurvatureCompletionToValueLp hL).adjoint f) = u
    rw [← hwEq, hwJ]

/-- The Green-operator domain is exactly the independently defined
distributional clamped `H⁴` domain. -/
theorem edp079P9_biharmonicDomain_iff_distributional {L : ℝ} (hL : 0 < L)
    (u : edp079P9SpatialLp L) :
    u ∈ EDP079BiharmonicDomain hL ↔
      u ∈ EDP079DistributionalBiharmonicDomain hL := by
  constructor
  · exact edp079P9_biharmonicDomain_subset_distributional hL
  · rintro ⟨v, z, r, f, hclamped, hzr, hrf⟩
    exact ⟨f, edp079P9_green_eq_of_distributional hL hclamped hzr hrf⟩

/-- On this domain, the abstract operator is the fourth distributional derivative. -/
theorem edp079P9_biharmonicOperator_eq_distributional {L : ℝ} (hL : 0 < L)
    (u : EDP079BiharmonicDomain hL) {v z r f : edp079P9SpatialLp L}
    (hclamped : (u.val, v, z) ∈ EDP079DistributionalClampedTriples hL)
    (hzr : EDP079DistributionalDerivative z r)
    (hrf : EDP079DistributionalDerivative r f) :
    edp079P9BiharmonicOperator hL u = f := by
  have hgreen := edp079P9_green_eq_of_distributional hL hclamped hzr hrf
  apply edp079H02_spatialGreenOperator_injective hL
  rw [edp079P9_green_biharmonicOperator, hgreen]

#print axioms edp079P9_distributional_derivative_regular_test
#print axioms edp079P9_sobolevH02_iff_distributional_clamped
#print axioms edp079P9_ac_representative_distributional_derivative
#print axioms edp079P9_biharmonicDomain_subset_distributional
#print axioms edp079P9_green_eq_of_distributional
#print axioms edp079P9_biharmonicDomain_iff_distributional
#print axioms edp079P9_biharmonicOperator_eq_distributional

end EDP079

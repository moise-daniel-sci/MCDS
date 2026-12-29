module

public import MCDS.EDP079DistributionalPrimitiveP9

@[expose] public section

open Filter MeasureTheory Topology
open scoped BoundedContinuousFunction ContDiff InnerProductSpace Real

namespace EDP079

theorem edp079P9_regular_test_absolutelyContinuous {L : ℝ} (hL : 0 < L)
    (φ : EDP079RegularClampedTest L) : AbsolutelyContinuousOnInterval φ.phi 0 L := by
  have hφC1 : ContDiffOn ℝ 1 φ.phi (Set.Icc (0 : ℝ) L) := by
    apply (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hL)).2
    constructor
    · intro x hx
      exact (φ.hasDerivAt_phi x).differentiableAt.differentiableWithinAt
    · have hderivWithin :
          Set.EqOn (derivWithin φ.phi (Set.Icc (0 : ℝ) L)) φ.phix
            (Set.Icc (0 : ℝ) L) := by
        intro x hx
        exact (φ.hasDerivAt_phi x).hasDerivWithinAt.derivWithin
          ((uniqueDiffOn_Icc hL).uniqueDiffWithinAt hx)
      have hφxCont : ContinuousOn φ.phix (Set.Icc (0 : ℝ) L) := by
        simpa only [Set.uIcc_of_le hL.le] using φ.phix_continuousOn
      exact hφxCont.congr hderivWithin
  apply ContDiffOn.absolutelyContinuousOnInterval
  simpa only [Set.uIcc_of_le hL.le] using hφC1

private theorem weak_integrable_primitive {L : ℝ} (hL : 0 < L)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Integrable g volume)
    (hweak : ∀ φ : EDP079RegularClampedTest L,
      (∫ x in (0 : ℝ)..L, f x * φ.phix x) =
        -(∫ x in (0 : ℝ)..L, g x * φ.phi x)) :
    ∀ x ∈ Set.Icc (0 : ℝ) L, f x = f 0 + ∫ y in (0 : ℝ)..x, g y := by
  let G : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, g y
  have hgInt : IntervalIntegrable g volume 0 L := hg.intervalIntegrable
  have hGc : Continuous G := intervalIntegral.continuous_primitive
    (fun _ _ => hg.intervalIntegrable) 0
  have hGAC : AbsolutelyContinuousOnInterval G 0 L :=
    hgInt.absolutelyContinuousOnInterval_intervalIntegral
      (c := 0) (by simp [Set.uIcc_of_le hL.le]; exact hL.le)
  have hGderiv : ∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L → deriv G x = g x := by
    filter_upwards [hgInt.ae_hasDerivAt_integral] with x hx hxIcc
    have hxU : x ∈ Set.uIcc (0 : ℝ) L := by
      simpa only [Set.uIcc_of_le hL.le] using hxIcc
    exact (hx hxU 0 (by simp [hL.le])).deriv
  let R : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, (f y - G y)
  have hR (x : ℝ) : HasDerivAt R (f x - G x) x :=
    intervalIntegral.integral_hasDerivAt_right ((hf.sub hGc).intervalIntegrable _ _)
      (hf.sub hGc).aestronglyMeasurable.stronglyMeasurableAtFilter (hf.sub hGc).continuousAt
  have hRc : Continuous R :=
    (show Differentiable ℝ R from fun x => (hR x).differentiableAt).continuous
  let hmem : MemLp R 2 (edp079P4SpaceMeasure L) :=
    edp079P4_interval_memLp hRc.continuousOn 2
  have horth (φ : EDP079RegularClampedTest L) :
      ⟪hmem.toLp R, edp079H02CurvatureLp hL φ⟫_ℝ = 0 := by
    have hφAC := edp079P9_regular_test_absolutelyContinuous hL φ
    have hpG := hGAC.integral_mul_deriv_eq_deriv_mul hφAC
    have hleft : (∫ x in (0 : ℝ)..L, G x * φ.phix x) =
        ∫ x in (0 : ℝ)..L, G x * deriv φ.phi x := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [] with x _
      rw [(φ.hasDerivAt_phi x).deriv]
    have hright : (∫ x in (0 : ℝ)..L, deriv G x * φ.phi x) =
        ∫ x in (0 : ℝ)..L, g x * φ.phi x := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hGderiv] with x hx hxmem
      have hxIcc : x ∈ Set.Icc (0 : ℝ) L := by
        simpa [Set.uIcc_of_le hL.le] using Set.uIoc_subset_uIcc hxmem
      rw [hx hxIcc]
    have hpR := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hRc.continuousOn φ.phix_continuousOn
      (fun x _ => hR x) (fun x _ => φ.hasDerivAt_phix x)
      ((hf.sub hGc).intervalIntegrable _ _) φ.phixx_continuousOn.intervalIntegrable
    have hpG' : (∫ x in (0 : ℝ)..L, G x * φ.phix x) =
        -(∫ x in (0 : ℝ)..L, g x * φ.phi x) := by
      rw [hleft, hpG, hright]
      simp [φ.phi_zero_left, φ.phi_zero_right]
    have hpR' : (∫ x in (0 : ℝ)..L, R x * φ.phixx x) =
        -(∫ x in (0 : ℝ)..L, (f x - G x) * φ.phix x) := by
      simpa [φ.phix_zero_left, φ.phix_zero_right] using hpR
    have hdiff : (∫ x in (0 : ℝ)..L, (f x - G x) * φ.phix x) =
        (∫ x in (0 : ℝ)..L, f x * φ.phix x) -
        (∫ x in (0 : ℝ)..L, G x * φ.phix x) := by
      simp_rw [sub_mul]
      exact intervalIntegral.integral_sub
        (hf.continuousOn.mul φ.phix_continuousOn).intervalIntegrable
        (hGc.continuousOn.mul φ.phix_continuousOn).intervalIntegrable
    rw [show edp079H02CurvatureLp hL φ =
      (edp079H02CurvatureMemLp hL φ).toLp φ.phixx from rfl,
      edp079H02_Lp_inner_eq_intervalIntegral hL hmem (edp079H02CurvatureMemLp hL φ),
      hpR', hdiff, hweak φ, hpG']
    ring
  obtain ⟨a, b, hab⟩ := edp079P9_orthogonal_curvatures_are_affine hL horth
  let hone := edp079P4_interval_memLp
    (continuous_const.continuousOn : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc 0 L)) 2
  let hid : MemLp (fun x : ℝ => x) 2 (edp079P4SpaceMeasure L) := edp079P4_interval_memLp
    (continuous_id.continuousOn : ContinuousOn (fun x : ℝ => x) (Set.Icc 0 L)) 2
  have hae : R =ᵐ[edp079P4SpaceMeasure L] fun x => a + b * x := by
    filter_upwards [hmem.coeFn_toLp, hone.coeFn_toLp, hid.coeFn_toLp,
      Lp.coeFn_smul a (edp079P9AffineOneLp hL),
      Lp.coeFn_smul b (edp079P9AffineIdLp hL),
      Lp.coeFn_add (a • edp079P9AffineOneLp hL) (b • edp079P9AffineIdLp hL)] with x hr h1 hi hs1 hs2 hadd
    have he := congrFun (congrArg (fun q : Lp ℝ 2 (edp079P4SpaceMeasure L) => (q : ℝ → ℝ)) hab) x
    rw [hr, hadd] at he
    simp only [Pi.add_apply, hs1, hs2, Pi.smul_apply, smul_eq_mul] at he
    change R x = a * (hone.toLp (fun _ : ℝ => (1 : ℝ))) x +
      b * (hid.toLp (fun x : ℝ => x)) x at he
    rw [h1, hi] at he
    simpa using he
  have hpoint : Set.EqOn R (fun x => a + b * x) (Set.Icc (0 : ℝ) L) :=
    Measure.eqOn_Icc_of_ae_eq (μ := volume) (ne_of_lt hL) hae hRc.continuousOn
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  have hdiff (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) L) : f x - G x = b := by
    have hp : HasDerivAt (fun y : ℝ => a + b * y) b x := by
      convert (hasDerivAt_const x a).add ((hasDerivAt_id x).const_mul b) using 1
      · funext y
        rfl
      · simp
    have hp' := hp.hasDerivWithinAt.congr
      (fun y hy => hpoint hy) (hpoint hx)
    have hd := (hR x).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hL).uniqueDiffWithinAt hx)
    have hd' := hp'.derivWithin ((uniqueDiffOn_Icc hL).uniqueDiffWithinAt hx)
    exact hd.symm.trans hd'
  have hb : b = f 0 := by
    have h := hdiff 0 ⟨le_rfl, hL.le⟩
    simpa [G] using h.symm
  intro x hx
  have h := hdiff x hx
  rw [hb] at h
  change f x = f 0 + G x
  linarith

/-- A continuous function with an `L²` weak derivative against the regular
clamped tests has an absolutely continuous representative with that derivative. -/
theorem edp079P9_weak_spatial_derivative_is_AC {L : ℝ} (hL : 0 < L)
    {f : ℝ → ℝ} (hf : Continuous f)
    (g : Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hweak : ∀ φ : EDP079RegularClampedTest L,
      (∫ x in (0 : ℝ)..L, f x * φ.phix x) =
        -(∫ x in (0 : ℝ)..L, g x * φ.phi x)) :
    AbsolutelyContinuousOnInterval f 0 L ∧
      (∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L → HasDerivAt f (g x) x) := by
  let g' : ℝ → ℝ := (Set.Icc (0 : ℝ) L).indicator g
  have hgOn : IntegrableOn g (Set.Icc (0 : ℝ) L) volume := by
    change Integrable g (edp079P4SpaceMeasure L)
    rw [← memLp_one_iff_integrable]
    exact (Lp.memLp g).mono_exponent (by norm_num)
  have hg' : Integrable g' volume := hgOn.integrable_indicator measurableSet_Icc
  have hweak' (φ : EDP079RegularClampedTest L) :
      (∫ x in (0 : ℝ)..L, f x * φ.phix x) =
        -(∫ x in (0 : ℝ)..L, g' x * φ.phi x) := by
    rw [hweak φ]
    congr 1
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : x ∈ Set.Icc (0 : ℝ) L := by
      simpa only [Set.uIcc_of_le hL.le] using hx
    simp [g', hx']
  have hprim := weak_integrable_primitive hL hf hg' hweak'
  let F : ℝ → ℝ := fun x => f 0 + ∫ y in (0 : ℝ)..x, g' y
  have hF : AbsolutelyContinuousOnInterval F 0 L := by
    have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => f 0) 0 L :=
      (LipschitzWith.const (f 0)).lipschitzOnWith.absolutelyContinuousOnInterval
    exact hc.add (hg'.intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral
      (c := 0) (by simp [Set.uIcc_of_le hL.le]; exact hL.le))
  have hFeq : Set.EqOn F f (Set.uIcc (0 : ℝ) L) := by
    intro x hx
    have hx' : x ∈ Set.Icc (0 : ℝ) L := by
      simpa only [Set.uIcc_of_le hL.le] using hx
    exact (hprim x hx').symm
  refine ⟨hF.congr hFeq, ?_⟩
  filter_upwards [hg'.intervalIntegrable.ae_hasDerivAt_integral,
    volume.ae_ne (0 : ℝ), volume.ae_ne L] with x hdiff hx0 hxL hxIcc
  have hxInterior : x ∈ Set.Ioo (0 : ℝ) L :=
    ⟨lt_of_le_of_ne hxIcc.1 (Ne.symm hx0), lt_of_le_of_ne hxIcc.2 hxL⟩
  have hxU : x ∈ Set.uIcc (0 : ℝ) L := by
    simpa only [Set.uIcc_of_le hL.le] using hxIcc
  have hbase : HasDerivAt F (g' x) x := by
    simpa [F] using (hdiff hxU 0 (by simp [hL.le])).const_add (f 0)
  have heq : f =ᶠ[𝓝 x] F := by
    filter_upwards [Ioo_mem_nhds hxInterior.1 hxInterior.2] with y hy
    exact (hFeq (by simpa [Set.uIcc_of_le hL.le] using
      (show y ∈ Set.Icc (0 : ℝ) L from ⟨hy.1.le, hy.2.le⟩))).symm
  simpa [g', hxIcc] using hbase.congr_of_eventuallyEq heq

/-- Weak clamped displacement, slope and curvature are represented by the
curvature completion, without assuming absolute continuity in advance. -/
theorem edp079P9_weak_clamped_triplet_in_completion {L : ℝ} (hL : 0 < L)
    {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    (z : Lp ℝ 2 (edp079P4SpaceMeasure L))
    (huv : ∀ φ : EDP079RegularClampedTest L,
      (∫ x in (0 : ℝ)..L, u x * φ.phix x) =
        -(∫ x in (0 : ℝ)..L, v x * φ.phi x))
    (hvz : ∀ φ : EDP079RegularClampedTest L,
      (∫ x in (0 : ℝ)..L, v x * φ.phix x) =
        -(∫ x in (0 : ℝ)..L, z x * φ.phi x))
    (hu0 : u 0 = 0) (huL : u L = 0) (hv0 : v 0 = 0) (hvL : v L = 0) :
    ∃ (w : edp079H02CurvatureCompletion hL),
      (w : Lp ℝ 2 (edp079P4SpaceMeasure L)) = z ∧
      edp079H02CurvatureCompletionToValueLp hL w =
        edp079H02ContinuousMapToValueLp hL
          ⟨fun x => u x, hu.continuousOn.domRestrict⟩ ∧
      edp079H02CurvatureCompletionToSlopeLp hL w =
        edp079H02ContinuousMapToValueLp hL
          ⟨fun x => v x, hv.continuousOn.domRestrict⟩ := by
  let hvMem : MemLp v 2 (edp079P4SpaceMeasure L) :=
    edp079P4_interval_memLp hv.continuousOn 2
  let vlp : Lp ℝ 2 (edp079P4SpaceMeasure L) := hvMem.toLp v
  have hvLpAE : ∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L → vlp x = v x :=
    (ae_restrict_iff' measurableSet_Icc).1 hvMem.coeFn_toLp
  have huv' (φ : EDP079RegularClampedTest L) :
      (∫ x in (0 : ℝ)..L, u x * φ.phix x) =
        -(∫ x in (0 : ℝ)..L, vlp x * φ.phi x) := by
    rw [huv φ]
    congr 1
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hvLpAE] with x hx hmem
    have hxIcc : x ∈ Set.Icc (0 : ℝ) L := by
      simpa [Set.uIcc_of_le hL.le] using Set.uIoc_subset_uIcc hmem
    rw [hx hxIcc]
  obtain ⟨huAC, huDeriv⟩ := edp079P9_weak_spatial_derivative_is_AC hL hu vlp huv'
  obtain ⟨hvAC, hvDeriv⟩ := edp079P9_weak_spatial_derivative_is_AC hL hv z hvz
  have huDeriv' : ∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L → HasDerivAt u (v x) x := by
    filter_upwards [huDeriv, hvLpAE] with x hx hy hxIcc
    simpa [hy hxIcc] using hx hxIcc
  obtain ⟨w, hw, hvalue⟩ := edp079P9_clamped_AC_primitives_in_completion
    hL z huAC hvAC huDeriv' hvDeriv hu0 huL hv0 hvL
  obtain ⟨u₁, v₁, _, hslope, hprimitive, _⟩ :=
    edp079H02_curvatureCompletionToSlopeLp_has_representative hL w
  have hvEq : v₁ = ⟨fun x => v x, hv.continuousOn.domRestrict⟩ := by
    ext x
    have hsub : Set.uIcc (0 : ℝ) x.1 ⊆ Set.uIcc (0 : ℝ) L := by
      simp only [Set.uIcc_of_le x.2.1, Set.uIcc_of_le hL.le]
      exact Set.Icc_subset_Icc le_rfl x.2.2
    have hFTC := (hvAC.mono hsub).integral_deriv_eq_sub
    have heq : (∫ y in (0 : ℝ)..x.1, z y) =
        ∫ y in (0 : ℝ)..x.1, deriv v y := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hvDeriv] with y hy hyx
      have hmem : y ∈ Set.Icc (0 : ℝ) L := by
        have := hsub (Set.uIoc_subset_uIcc hyx)
        simpa [Set.uIcc_of_le hL.le] using this
      exact (hy hmem).deriv.symm
    rw [hprimitive, hw, heq, hFTC, hv0, sub_zero]
    rfl
  exact ⟨w, hw, hvalue, by rw [← hvEq]; exact hslope⟩

/-- The spatial `L²` space used for each component of a Sobolev triplet. -/
noncomputable abbrev edp079P9SpatialLp (L : ℝ) :=
  Lp ℝ 2 (edp079P4SpaceMeasure L)

/-- The displacement, slope and curvature coordinates of the completion. -/
noncomputable def edp079P9SobolevTripletMap {L : ℝ} (hL : 0 < L) :
    edp079H02CurvatureCompletion hL →ₗ[ℝ]
      (edp079P9SpatialLp L × edp079P9SpatialLp L × edp079P9SpatialLp L) :=
  (edp079H02CurvatureCompletionToValueLp hL).toLinearMap.prod
    ((edp079H02CurvatureCompletionToSlopeLp hL).toLinearMap.prod
      (edp079H02CurvatureCompletion hL).subtype)

/-- Triplets with continuous clamped representatives and both weak derivative
identities against the regular clamped tests. -/
def edp079P9WeakClampedTriples {L : ℝ} (hL : 0 < L) :
    Set (edp079P9SpatialLp L × edp079P9SpatialLp L × edp079P9SpatialLp L) :=
  {p | ∃ u v : ContinuousMap (Set.Icc (0 : ℝ) L) ℝ,
      p.1 = edp079H02ContinuousMapToValueLp hL u ∧
      p.2.1 = edp079H02ContinuousMapToValueLp hL v ∧
      u ⟨0, le_rfl, hL.le⟩ = 0 ∧ u ⟨L, hL.le, le_rfl⟩ = 0 ∧
      v ⟨0, le_rfl, hL.le⟩ = 0 ∧ v ⟨L, hL.le, le_rfl⟩ = 0 ∧
      (∀ φ : EDP079RegularClampedTest L,
        (∫ x in (0 : ℝ)..L, (edp079H02ExtendContinuousMap hL u x) * φ.phix x) =
          -(∫ x in (0 : ℝ)..L, (edp079H02ExtendContinuousMap hL v x) * φ.phi x)) ∧
      (∀ φ : EDP079RegularClampedTest L,
        (∫ x in (0 : ℝ)..L, (edp079H02ExtendContinuousMap hL v x) * φ.phix x) =
          -(∫ x in (0 : ℝ)..L, p.2.2 x * φ.phi x))}

private theorem weakTriples_subset_range {L : ℝ} (hL : 0 < L)
    {p : edp079P9SpatialLp L × edp079P9SpatialLp L × edp079P9SpatialLp L}
    (hp : p ∈ edp079P9WeakClampedTriples hL) :
    p ∈ (edp079P9SobolevTripletMap hL).range := by
  obtain ⟨u, v, huLp, hvLp, hu0, huL, hv0, hvL, huv, hvz⟩ := hp
  let U := edp079H02ExtendContinuousMap hL u
  let V := edp079H02ExtendContinuousMap hL v
  have hU0 : U 0 = 0 := by
    change u (Set.projIcc 0 L hL.le 0) = 0
    rw [Set.projIcc_of_mem hL.le (show (0 : ℝ) ∈ Set.Icc 0 L from ⟨le_rfl, hL.le⟩)]
    exact hu0
  have hUL : U L = 0 := by
    change u (Set.projIcc 0 L hL.le L) = 0
    rw [Set.projIcc_of_mem hL.le (show L ∈ Set.Icc 0 L from ⟨hL.le, le_rfl⟩)]
    exact huL
  have hV0 : V 0 = 0 := by
    change v (Set.projIcc 0 L hL.le 0) = 0
    rw [Set.projIcc_of_mem hL.le (show (0 : ℝ) ∈ Set.Icc 0 L from ⟨le_rfl, hL.le⟩)]
    exact hv0
  have hVL : V L = 0 := by
    change v (Set.projIcc 0 L hL.le L) = 0
    rw [Set.projIcc_of_mem hL.le (show L ∈ Set.Icc 0 L from ⟨hL.le, le_rfl⟩)]
    exact hvL
  obtain ⟨w, hw, hU, hV⟩ :=
    edp079P9_weak_clamped_triplet_in_completion hL U.continuous V.continuous
      p.2.2 huv hvz hU0 hUL hV0 hVL
  have hUmap : (⟨fun x => U x, U.continuous.continuousOn.domRestrict⟩ :
      ContinuousMap (Set.Icc (0 : ℝ) L) ℝ) = u := by
    ext x
    change u (Set.projIcc 0 L hL.le x) = u x
    rw [Set.projIcc_of_mem hL.le x.2]
  have hVmap : (⟨fun x => V x, V.continuous.continuousOn.domRestrict⟩ :
      ContinuousMap (Set.Icc (0 : ℝ) L) ℝ) = v := by
    ext x
    change v (Set.projIcc 0 L hL.le x) = v x
    rw [Set.projIcc_of_mem hL.le x.2]
  rw [hUmap] at hU
  rw [hVmap] at hV
  refine ⟨w, ?_⟩
  change (edp079H02CurvatureCompletionToValueLp hL w,
    edp079H02CurvatureCompletionToSlopeLp hL w,
      (w : edp079P9SpatialLp L)) = p
  exact Prod.ext (hU.trans huLp.symm) (Prod.ext (hV.trans hvLp.symm) hw)

private theorem range_subset_weakTriples {L : ℝ} (hL : 0 < L)
    {p : edp079P9SpatialLp L × edp079P9SpatialLp L × edp079P9SpatialLp L}
    (hp : p ∈ (edp079P9SobolevTripletMap hL).range) :
    p ∈ edp079P9WeakClampedTriples hL := by
  obtain ⟨w, rfl⟩ := hp
  obtain ⟨φs, u, v, hcurv, hu, hv, hu0, huL, hv0, hvL, hderiv, hprim, hvalue⟩ :=
    edp079H02_curvatureCompletion_has_clamped_representatives hL w
  have unique (u' v' : ContinuousMap (Set.Icc (0 : ℝ) L) ℝ)
      (hp : ∀ x : Set.Icc (0 : ℝ) L,
        v' x = ∫ y in (0 : ℝ)..x.1, (w : edp079P9SpatialLp L) y)
      (hu' : ∀ x : Set.Icc (0 : ℝ) L,
        u' x = ∫ y in (0 : ℝ)..x.1, (edp079H02ExtendContinuousMap hL v') y) :
      u' = u ∧ v' = v := by
    have hvEq : v' = v := by
      ext x
      exact (hp x).trans (hprim x).symm
    have huEq : u' = u := by
      ext x
      rw [hu' x, hvalue x, hvEq]
    exact ⟨huEq, hvEq⟩
  have hJ := edp079H02_curvatureCompletionToValueLp_eq_of_primitives hL w u v hprim hvalue
  obtain ⟨us, vs, _, hS, hsp, hsv⟩ :=
    edp079H02_curvatureCompletionToSlopeLp_has_representative hL w
  obtain ⟨_, hvs⟩ := unique us vs hsp hsv
  rw [hvs] at hS
  refine ⟨u, v, hJ, hS, hu0, huL, hv0, hvL, ?_, ?_⟩
  · intro φ
    obtain ⟨u', v', _, hp, hv', hweak⟩ :=
      edp079H02_curvatureCompletion_value_weak_derivative hL w φ
    obtain ⟨huEq, hvEq⟩ := unique u' v' hp hv'
    simpa [huEq, hvEq] using hweak
  · intro φ
    obtain ⟨u', v', _, hp, hv', hweak⟩ :=
      edp079H02_curvatureCompletion_slope_weak_derivative hL w φ
    obtain ⟨_, hvEq⟩ := unique u' v' hp hv'
    simpa [hvEq, edp079P9SobolevTripletMap] using hweak

/-- The concrete Sobolev space of clamped displacement, slope and curvature
triplets. Its weak characterization is proved below. -/
noncomputable def EDP079SobolevH02 {L : ℝ} (hL : 0 < L) :
    Submodule ℝ (edp079P9SpatialLp L × edp079P9SpatialLp L × edp079P9SpatialLp L) :=
  (edp079P9SobolevTripletMap hL).range

/-- The linear range is exactly the trace-defined space of weak triplets. -/
theorem edp079P9_sobolevH02_iff_weak_clamped {L : ℝ} (hL : 0 < L)
    (p : edp079P9SpatialLp L × edp079P9SpatialLp L × edp079P9SpatialLp L) :
    p ∈ EDP079SobolevH02 hL ↔ p ∈ edp079P9WeakClampedTriples hL :=
  ⟨range_subset_weakTriples hL, weakTriples_subset_range hL⟩

/-- A smooth function supported in the open interval is a regular clamped test. -/
noncomputable def edp079P9_compactSmoothClampedTest {L : ℝ} (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Set.Ioo 0 L) :
    EDP079RegularClampedTest L where
  phi := f
  phix := deriv f
  phixx := deriv (deriv f)
  phi_continuousOn := hf.continuous.continuousOn
  phix_continuousOn := hf.continuous_deriv (by simp) |>.continuousOn
  phixx_continuousOn := (contDiff_infty_iff_deriv.mp hf).2.continuous_deriv (by simp) |>.continuousOn
  hasDerivAt_phi x := (hf.differentiable (by simp) x).hasDerivAt
  hasDerivAt_phix x := ((contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp) x).hasDerivAt
  phi_zero_left := image_eq_zero_of_notMem_tsupport (by
    intro h
    have := hs h
    exact (lt_irrefl (0 : ℝ)) this.1)
  phi_zero_right := image_eq_zero_of_notMem_tsupport (by
    intro h
    have := hs h
    exact (lt_irrefl L) this.2)
  phix_zero_left := deriv_of_notMem_tsupport (by
    intro h
    have := hs h
    exact (lt_irrefl (0 : ℝ)) this.1)
  phix_zero_right := deriv_of_notMem_tsupport (by
    intro h
    have := hs h
    exact (lt_irrefl L) this.2)

/-- Completed clamped triplets have the usual distributional derivatives
against all smooth tests supported in the open interval. -/
theorem edp079P9_sobolevH02_has_smooth_weak_derivatives {L : ℝ} (hL : 0 < L)
    {p : edp079P9SpatialLp L × edp079P9SpatialLp L × edp079P9SpatialLp L}
    (hp : p ∈ EDP079SobolevH02 hL) :
    ∃ u v : ContinuousMap (Set.Icc (0 : ℝ) L) ℝ,
      p.1 = edp079H02ContinuousMapToValueLp hL u ∧
      p.2.1 = edp079H02ContinuousMapToValueLp hL v ∧
      u ⟨0, le_rfl, hL.le⟩ = 0 ∧ u ⟨L, hL.le, le_rfl⟩ = 0 ∧
      v ⟨0, le_rfl, hL.le⟩ = 0 ∧ v ⟨L, hL.le, le_rfl⟩ = 0 ∧
      ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → tsupport f ⊆ Set.Ioo 0 L →
        (∫ x, edp079H02ExtendContinuousMap hL u x * deriv f x) =
          -(∫ x, edp079H02ExtendContinuousMap hL v x * f x) ∧
        (∫ x, edp079H02ExtendContinuousMap hL v x * deriv f x) =
          -(∫ x, p.2.2 x * f x) := by
  obtain ⟨u, v, hu, hv, hu0, huL, hv0, hvL, huv, hvz⟩ :=
    (edp079P9_sobolevH02_iff_weak_clamped hL p).1 hp
  refine ⟨u, v, hu, hv, hu0, huL, hv0, hvL, ?_⟩
  intro f hf hs
  have hs0 : Function.support f ⊆ Set.Ioc (0 : ℝ) L :=
    (subset_closure : Function.support f ⊆ tsupport f).trans (hs.trans Set.Ioo_subset_Ioc_self)
  have hs1 : Function.support (deriv f) ⊆ Set.Ioc (0 : ℝ) L :=
    support_deriv_subset.trans (hs.trans Set.Ioo_subset_Ioc_self)
  have integral (g h : ℝ → ℝ) (hh : Function.support h ⊆ Set.Ioc (0 : ℝ) L) :
      (∫ x in (0 : ℝ)..L, g x * h x) = ∫ x, g x * h x :=
    intervalIntegral.integral_eq_integral_of_support_subset
      ((Function.support_mul_subset_right g h).trans hh)
  have h1 := huv (edp079P9_compactSmoothClampedTest f hf hs)
  have h2 := hvz (edp079P9_compactSmoothClampedTest f hf hs)
  change (∫ x in (0 : ℝ)..L, edp079H02ExtendContinuousMap hL u x * deriv f x) =
    -(∫ x in (0 : ℝ)..L, edp079H02ExtendContinuousMap hL v x * f x) at h1
  change (∫ x in (0 : ℝ)..L, edp079H02ExtendContinuousMap hL v x * deriv f x) =
    -(∫ x in (0 : ℝ)..L, p.2.2 x * f x) at h2
  rw [integral _ _ hs1, integral _ _ hs0] at h1
  rw [integral _ _ hs1, integral _ _ hs0] at h2
  exact ⟨h1, h2⟩

theorem edp079P9_continuousMapToValueLp_ae {L : ℝ} (hL : 0 < L)
    (w : ContinuousMap (Set.Icc (0 : ℝ) L) ℝ) :
    edp079H02ContinuousMapToValueLp hL w =ᵐ[edp079P4SpaceMeasure L]
      edp079H02ExtendContinuousMap hL w := by
  let projection : ContinuousMap ℝ (Set.Icc (0 : ℝ) L) :=
    ⟨Set.projIcc 0 L hL.le, continuous_projIcc⟩
  let extended : ℝ →ᵇ ℝ := (BoundedContinuousFunction.mkOfCompact w).compContinuous projection
  exact BoundedContinuousFunction.coeFn_toLp
    (E := ℝ) (2 : ENNReal) (edp079P4SpaceMeasure L) ℝ extended

/-- The weak derivatives can be stated directly using the three `L²` classes. -/
theorem edp079P9_sobolevH02_Lp_smooth_weak_derivatives {L : ℝ} (hL : 0 < L)
    {p : edp079P9SpatialLp L × edp079P9SpatialLp L × edp079P9SpatialLp L}
    (hp : p ∈ EDP079SobolevH02 hL)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Set.Ioo 0 L) :
    (∫ x, p.1 x * deriv f x) = -(∫ x, p.2.1 x * f x) ∧
      (∫ x, p.2.1 x * deriv f x) = -(∫ x, p.2.2 x * f x) := by
  obtain ⟨u, v, hu, hv, _, _, _, _, hweak⟩ :=
    edp079P9_sobolevH02_has_smooth_weak_derivatives hL hp
  have heq (w : ContinuousMap (Set.Icc (0 : ℝ) L) ℝ) :
      ∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L →
        edp079H02ContinuousMapToValueLp hL w x = edp079H02ExtendContinuousMap hL w x := by
    exact (ae_restrict_iff' measurableSet_Icc).1 (edp079P9_continuousMapToValueLp_ae hL w)
  have integral_eq (w : ContinuousMap (Set.Icc (0 : ℝ) L) ℝ)
      (g : ℝ → ℝ) (hg : Function.support g ⊆ Set.Icc (0 : ℝ) L) :
      (∫ x, edp079H02ContinuousMapToValueLp hL w x * g x) =
        ∫ x, edp079H02ExtendContinuousMap hL w x * g x := by
    apply integral_congr_ae
    filter_upwards [heq w] with x hx
    by_cases h : x ∈ Set.Icc (0 : ℝ) L
    · rw [hx h]
    · have hz : g x = 0 := Function.notMem_support.mp (fun h' => h (hg h'))
      simp [hz]
  have hfSupport : Function.support f ⊆ Set.Icc (0 : ℝ) L :=
    (subset_closure : Function.support f ⊆ tsupport f).trans (hs.trans Set.Ioo_subset_Icc_self)
  have hdSupport : Function.support (deriv f) ⊆ Set.Icc (0 : ℝ) L :=
    support_deriv_subset.trans (hs.trans Set.Ioo_subset_Icc_self)
  obtain ⟨h1, h2⟩ := hweak f hf hs
  rw [hu, hv, integral_eq u _ hdSupport, integral_eq v _ hfSupport,
    integral_eq v _ hdSupport]
  exact ⟨h1, h2⟩

/-- The energy completion is linearly equivalent to the concrete weak space. -/
noncomputable def edp079P9_curvatureCompletionEquivSobolevH02
    {L : ℝ} (hL : 0 < L) :
    edp079H02CurvatureCompletion hL ≃ₗ[ℝ] EDP079SobolevH02 hL :=
  LinearEquiv.ofInjective (edp079P9SobolevTripletMap hL) (by
    intro x y heq
    apply Subtype.ext
    exact congrArg (fun p : edp079P9SpatialLp L × edp079P9SpatialLp L ×
      edp079P9SpatialLp L => p.2.2) heq)

/-- Quantitative equivalence of the curvature norm and the standard graph norm. -/
theorem edp079P9_sobolevH02_graph_norm_equiv {L : ℝ} (hL : 0 < L)
    (p : EDP079SobolevH02 hL) :
    ‖(p : edp079P9SpatialLp L × edp079P9SpatialLp L × edp079P9SpatialLp L).2.2‖ ^ 2 ≤
      ‖(p : edp079P9SpatialLp L × edp079P9SpatialLp L × edp079P9SpatialLp L).1‖ ^ 2 +
      ‖(p : edp079P9SpatialLp L × edp079P9SpatialLp L × edp079P9SpatialLp L).2.1‖ ^ 2 +
      ‖(p : edp079P9SpatialLp L × edp079P9SpatialLp L × edp079P9SpatialLp L).2.2‖ ^ 2 ∧
    ‖(p : edp079P9SpatialLp L × edp079P9SpatialLp L × edp079P9SpatialLp L).1‖ ^ 2 +
      ‖(p : edp079P9SpatialLp L × edp079P9SpatialLp L × edp079P9SpatialLp L).2.1‖ ^ 2 +
      ‖(p : edp079P9SpatialLp L × edp079P9SpatialLp L × edp079P9SpatialLp L).2.2‖ ^ 2 ≤
      (L ^ 4 + L ^ 2 + 1) *
        ‖(p : edp079P9SpatialLp L × edp079P9SpatialLp L × edp079P9SpatialLp L).2.2‖ ^ 2 := by
  obtain ⟨w, hw⟩ := p.property
  rw [← hw]
  exact edp079H02_curvatureCompletion_graph_norm_equiv hL w

local instance (L : ℝ) (hL : 0 < L) :
    CompleteSpace (edp079H02CurvatureCompletion hL) :=
  edp079H02_curvatureCompletion_complete hL

theorem edp079P9_adjoint_regular_test {L : ℝ} (hL : 0 < L)
    (f : edp079P9SpatialLp L) (φ : EDP079RegularClampedTest L) :
    ⟪((edp079H02CurvatureCompletionToValueLp hL).adjoint f :
      edp079P9SpatialLp L), edp079H02CurvatureLp hL φ⟫_ℝ =
      ⟪f, edp079H02ValueLp hL φ⟫_ℝ := by
  let c : edp079H02CurvatureCore hL :=
    ⟨edp079H02CurvatureLp hL φ, Submodule.subset_span ⟨φ, rfl⟩⟩
  have h := (edp079H02CurvatureCompletionToValueLp hL).adjoint_inner_left
    (edp079H02CurvatureCoreIntoCompletion hL c) f
  change ⟪((edp079H02CurvatureCompletionToValueLp hL).adjoint f :
    edp079P9SpatialLp L), edp079H02CurvatureLp hL φ⟫_ℝ =
      ⟪f, edp079H02CurvatureCompletionToValueLp hL
        (edp079H02CurvatureCoreIntoCompletion hL c)⟫_ℝ at h
  rw [edp079H02_regular_curvatureCompletionToValueLp] at h
  exact h

theorem edp079P9_sobolevH02_inverse_curvature {L : ℝ} (hL : 0 < L)
    (p : EDP079SobolevH02 hL) :
    ((edp079P9_curvatureCompletionEquivSobolevH02 hL).symm p :
      edp079P9SpatialLp L) = p.val.2.2 := by
  have h := (edp079P9_curvatureCompletionEquivSobolevH02 hL).apply_symm_apply p
  exact congrArg (fun q : EDP079SobolevH02 hL => q.val.2.2) h

theorem edp079P9_sobolev_inverse_norm {L : ℝ} (hL : 0 < L) (p : EDP079SobolevH02 hL) :
    ‖(edp079P9_curvatureCompletionEquivSobolevH02 hL).symm p‖ ≤ 1 * ‖p‖ := by
  have hn : ‖(edp079P9_curvatureCompletionEquivSobolevH02 hL).symm p‖ =
      ‖p.val.2.2‖ := by
    change ‖((edp079P9_curvatureCompletionEquivSobolevH02 hL).symm p :
      edp079P9SpatialLp L)‖ = _
    rw [edp079P9_sobolevH02_inverse_curvature]
  rw [hn, one_mul]
  exact (norm_snd_le p.val.2).trans (norm_snd_le p.val)

/-- Curvature map from weak clamped triplets to the energy completion. -/
noncomputable def edp079P9SobolevCurvatureMap {L : ℝ} (hL : 0 < L) :
    EDP079SobolevH02 hL →L[ℝ] edp079H02CurvatureCompletion hL :=
  ((edp079P9_curvatureCompletionEquivSobolevH02 hL).symm.toLinearMap).mkContinuous 1
    (edp079P9_sobolev_inverse_norm hL)

/-- The displacement inclusion of the concrete weak space into spatial `L²`. -/
noncomputable def edp079P9SobolevValueInclusion {L : ℝ} (hL : 0 < L) :
    EDP079SobolevH02 hL →L[ℝ] edp079P9SpatialLp L :=
  (edp079H02CurvatureCompletionToValueLp hL).comp (edp079P9SobolevCurvatureMap hL)

theorem edp079P9_sobolevValueInclusion_apply {L : ℝ} (hL : 0 < L)
    (p : EDP079SobolevH02 hL) :
    edp079P9SobolevValueInclusion hL p = p.val.1 := by
  have h := (edp079P9_curvatureCompletionEquivSobolevH02 hL).apply_symm_apply p
  exact congrArg (fun q : EDP079SobolevH02 hL => q.val.1) h

theorem edp079P9_sobolevValueInclusion_compact {L : ℝ} (hL : 0 < L) :
    IsCompactOperator (edp079P9SobolevValueInclusion hL).toLinearMap :=
  (edp079H02_curvatureCompletionToValueLp_compact hL).comp_clm
    (edp079P9SobolevCurvatureMap hL)

theorem edp079P9_sobolev_forward_norm {L : ℝ} (hL : 0 < L)
    (w : edp079H02CurvatureCompletion hL) :
    ‖(edp079P9_curvatureCompletionEquivSobolevH02 hL) w‖ ≤
      (L ^ 2 + L + 1) * ‖w‖ := by
  have hJ := edp079H02_curvatureCompletionToValueLp_norm_bound hL w
  have hS := edp079H02_curvatureCompletionToSlopeLp_norm_bound hL w
  have hnorm : 0 ≤ ‖w‖ := norm_nonneg _
  change ‖edp079P9SobolevTripletMap hL w‖ ≤ _
  rw [norm_prod_le_iff]
  constructor
  · change ‖edp079H02CurvatureCompletionToValueLp hL w‖ ≤ _
    nlinarith [sq_nonneg L]
  · rw [norm_prod_le_iff]
    constructor
    · change ‖edp079H02CurvatureCompletionToSlopeLp hL w‖ ≤ _
      nlinarith [sq_nonneg L]
    · change ‖w‖ ≤ _
      nlinarith [sq_nonneg L, mul_nonneg (sq_nonneg L) hnorm, mul_nonneg hL.le hnorm]

/-- The continuous realization of the energy completion as weak triplets. -/
noncomputable def edp079P9SobolevForwardMap {L : ℝ} (hL : 0 < L) :
    edp079H02CurvatureCompletion hL →L[ℝ] EDP079SobolevH02 hL :=
  ((edp079P9_curvatureCompletionEquivSobolevH02 hL).toLinearMap).mkContinuous
    (L ^ 2 + L + 1) (edp079P9_sobolev_forward_norm hL)

/-- Riesz solution in the concrete space, for an `L²` right-hand side. -/
noncomputable def edp079P9SobolevGreenSolution {L : ℝ} (hL : 0 < L) :
    edp079P9SpatialLp L →L[ℝ] EDP079SobolevH02 hL :=
  (edp079P9SobolevForwardMap hL).comp (edp079H02CurvatureCompletionToValueLp hL).adjoint

theorem edp079P9_sobolevGreenSolution_curvature {L : ℝ} (hL : 0 < L)
    (f : edp079P9SpatialLp L) :
    edp079P9SobolevCurvatureMap hL (edp079P9SobolevGreenSolution hL f) =
      (edp079H02CurvatureCompletionToValueLp hL).adjoint f := by
  change (edp079P9_curvatureCompletionEquivSobolevH02 hL).symm
    ((edp079P9_curvatureCompletionEquivSobolevH02 hL)
      ((edp079H02CurvatureCompletionToValueLp hL).adjoint f)) = _
  exact (edp079P9_curvatureCompletionEquivSobolevH02 hL).symm_apply_apply _

theorem edp079P9_sobolevGreenSolution_displacement {L : ℝ} (hL : 0 < L)
    (f : edp079P9SpatialLp L) :
    edp079P9SobolevValueInclusion hL (edp079P9SobolevGreenSolution hL f) =
      edp079H02SpatialGreenOperator hL f := by
  change (edp079H02CurvatureCompletionToValueLp hL)
    (edp079P9SobolevCurvatureMap hL (edp079P9SobolevGreenSolution hL f)) = _
  rw [edp079P9_sobolevGreenSolution_curvature]
  rfl

theorem edp079P9_sobolevGreenSolution_weak {L : ℝ} (hL : 0 < L)
    (f : edp079P9SpatialLp L) (p : EDP079SobolevH02 hL) :
    ⟪(edp079P9SobolevGreenSolution hL f).val.2.2, p.val.2.2⟫_ℝ = ⟪f, p.val.1⟫_ℝ := by
  rw [← edp079P9_sobolevValueInclusion_apply hL p]
  rw [← edp079P9_sobolevH02_inverse_curvature hL (edp079P9SobolevGreenSolution hL f),
    ← edp079P9_sobolevH02_inverse_curvature hL p]
  change ⟪edp079P9SobolevCurvatureMap hL (edp079P9SobolevGreenSolution hL f),
    edp079P9SobolevCurvatureMap hL p⟫_ℝ = ⟪f, edp079P9SobolevValueInclusion hL p⟫_ℝ
  rw [edp079P9_sobolevGreenSolution_curvature]
  exact (edp079H02CurvatureCompletionToValueLp hL).adjoint_inner_left
    (edp079P9SobolevCurvatureMap hL p) f

/-- The Riesz solution is the unique weak triplet with the prescribed load. -/
theorem edp079P9_sobolevGreenSolution_unique {L : ℝ} (hL : 0 < L)
    (f : edp079P9SpatialLp L) (q : EDP079SobolevH02 hL)
    (hq : ∀ p : EDP079SobolevH02 hL,
      ⟪q.val.2.2, p.val.2.2⟫_ℝ = ⟪f, p.val.1⟫_ℝ) :
    q = edp079P9SobolevGreenSolution hL f := by
  let s := edp079P9SobolevGreenSolution hL f
  have hinner := (hq (q - s)).trans (edp079P9_sobolevGreenSolution_weak hL f (q - s)).symm
  have hcurv : q.val.2.2 = s.val.2.2 := by
    have hzero : ⟪q.val.2.2 - s.val.2.2, q.val.2.2 - s.val.2.2⟫_ℝ = 0 := by
      change ⟪q.val.2.2, q.val.2.2 - s.val.2.2⟫_ℝ =
        ⟪s.val.2.2, q.val.2.2 - s.val.2.2⟫_ℝ at hinner
      rw [inner_sub_left, hinner, sub_self]
    exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp hzero)
  apply (edp079P9_curvatureCompletionEquivSobolevH02 hL).symm.injective
  apply Subtype.ext
  rw [edp079P9_sobolevH02_inverse_curvature, edp079P9_sobolevH02_inverse_curvature]
  exact hcurv

/-- Abstract domain of the biharmonic operator, as the range of its Green operator. -/
noncomputable def EDP079BiharmonicDomain {L : ℝ} (hL : 0 < L) :
    Submodule ℝ (edp079P9SpatialLp L) :=
  (edp079H02SpatialGreenOperator hL).toLinearMap.range

/-- Inverse of the Green operator on its range; no `H⁴` identification is assumed. -/
noncomputable def edp079P9BiharmonicOperator {L : ℝ} (hL : 0 < L) :
    EDP079BiharmonicDomain hL →ₗ[ℝ] edp079P9SpatialLp L :=
  (LinearEquiv.ofInjective (edp079H02SpatialGreenOperator hL).toLinearMap
    (edp079H02_spatialGreenOperator_injective hL)).symm.toLinearMap

theorem edp079P9_biharmonicOperator_green {L : ℝ} (hL : 0 < L)
    (f : edp079P9SpatialLp L) :
    edp079P9BiharmonicOperator hL
      ⟨edp079H02SpatialGreenOperator hL f, ⟨f, rfl⟩⟩ = f :=
  (LinearEquiv.ofInjective (edp079H02SpatialGreenOperator hL).toLinearMap
    (edp079H02_spatialGreenOperator_injective hL)).symm_apply_apply f

theorem edp079P9_green_biharmonicOperator {L : ℝ} (hL : 0 < L)
    (u : EDP079BiharmonicDomain hL) :
    edp079H02SpatialGreenOperator hL (edp079P9BiharmonicOperator hL u) = u.val := by
  have h := (LinearEquiv.ofInjective (edp079H02SpatialGreenOperator hL).toLinearMap
    (edp079H02_spatialGreenOperator_injective hL)).apply_symm_apply u
  exact congrArg Subtype.val h

/-- Elements of the abstract operator domain satisfy the curvature variational equation. -/
theorem edp079P9_biharmonicOperator_variational {L : ℝ} (hL : 0 < L)
    (u : EDP079BiharmonicDomain hL) :
    ∃ q : EDP079SobolevH02 hL, q.val.1 = u.val ∧
      ∀ p : EDP079SobolevH02 hL,
        ⟪q.val.2.2, p.val.2.2⟫_ℝ = ⟪edp079P9BiharmonicOperator hL u, p.val.1⟫_ℝ := by
  refine ⟨edp079P9SobolevGreenSolution hL (edp079P9BiharmonicOperator hL u), ?_, ?_⟩
  · rw [← edp079P9_sobolevValueInclusion_apply,
      edp079P9_sobolevGreenSolution_displacement, edp079P9_green_biharmonicOperator]
  · exact edp079P9_sobolevGreenSolution_weak hL _

/-- The Green equation is equivalent to the weak curvature formulation. -/
theorem edp079P9_green_eq_iff_variational {L : ℝ} (hL : 0 < L)
    (f u : edp079P9SpatialLp L) :
    edp079H02SpatialGreenOperator hL f = u ↔
      ∃ q : EDP079SobolevH02 hL, q.val.1 = u ∧
        ∀ p : EDP079SobolevH02 hL,
          ⟪q.val.2.2, p.val.2.2⟫_ℝ = ⟪f, p.val.1⟫_ℝ := by
  constructor
  · intro hu
    refine ⟨edp079P9SobolevGreenSolution hL f, ?_,
      edp079P9_sobolevGreenSolution_weak hL f⟩
    rw [← edp079P9_sobolevValueInclusion_apply,
      edp079P9_sobolevGreenSolution_displacement, hu]
  · rintro ⟨q, hu, hq⟩
    have hqeq := edp079P9_sobolevGreenSolution_unique hL f q hq
    rw [hqeq] at hu
    rw [← edp079P9_sobolevGreenSolution_displacement hL f,
      edp079P9_sobolevValueInclusion_apply, hu]

theorem edp079P9_biharmonicDomain_dense {L : ℝ} (hL : 0 < L) :
    Dense (EDP079BiharmonicDomain hL : Set (edp079P9SpatialLp L)) := by
  apply dense_iff_closure_eq.mpr
  simpa only [EDP079BiharmonicDomain, LinearMap.coe_range] using
    (denseRange_iff_closure_range.mp (edp079H02_spatialGreenOperator_denseRange hL))

/-- The operator domain consists exactly of weak triplets whose curvature form
is represented by an `L²` load. -/
theorem edp079P9_biharmonicDomain_iff_variational {L : ℝ} (hL : 0 < L)
    (u : edp079P9SpatialLp L) :
    u ∈ EDP079BiharmonicDomain hL ↔
      ∃ (f : edp079P9SpatialLp L) (q : EDP079SobolevH02 hL), q.val.1 = u ∧
        ∀ p : EDP079SobolevH02 hL,
          ⟪q.val.2.2, p.val.2.2⟫_ℝ = ⟪f, p.val.1⟫_ℝ := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨q, hqu, hq⟩ := (edp079P9_green_eq_iff_variational hL f u).mp hf
    exact ⟨f, q, hqu, hq⟩
  · rintro ⟨f, q, hqu, hq⟩
    exact ⟨f, (edp079P9_green_eq_iff_variational hL f u).mpr ⟨q, hqu, hq⟩⟩

/-- A weak second derivative with integrable load has a continuous double
primitive, up to an affine function. -/
theorem edp079P9_weak_second_derivative_integrable_primitive {L : ℝ} (hL : 0 < L)
    {z : edp079P9SpatialLp L} {g : ℝ → ℝ} (hg : Integrable g volume)
    (hweak : ∀ φ : EDP079RegularClampedTest L,
      ⟪z, edp079H02CurvatureLp hL φ⟫_ℝ =
        ∫ x in (0 : ℝ)..L, g x * φ.phi x) :
    ∃ a b : ℝ, ∀ᵐ x ∂edp079P4SpaceMeasure L,
      z x = (∫ t in (0 : ℝ)..x, ∫ s in (0 : ℝ)..t, g s) + a + b * x := by
  let g₁ : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, g t
  have hg₁c : Continuous g₁ :=
    intervalIntegral.continuous_primitive (fun _ _ => hg.intervalIntegrable) 0
  have hg₁AC : AbsolutelyContinuousOnInterval g₁ 0 L :=
    hg.intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral
      (c := 0) (by simp [Set.uIcc_of_le hL.le]; exact hL.le)
  have hg₁deriv : ∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L → deriv g₁ x = g x := by
    filter_upwards [hg.intervalIntegrable.ae_hasDerivAt_integral] with x hx hxIcc
    have hxU : x ∈ Set.uIcc (0 : ℝ) L := by
      simpa only [Set.uIcc_of_le hL.le] using hxIcc
    exact (hx hxU 0 (by simp [hL.le])).deriv
  let g₂ : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, g₁ t
  have hg₂ (x : ℝ) : HasDerivAt g₂ (g₁ x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (hg₁c.intervalIntegrable _ _) hg₁c.aestronglyMeasurable.stronglyMeasurableAtFilter
      hg₁c.continuousAt
  have hg₂c : Continuous g₂ :=
    (show Differentiable ℝ g₂ from fun x => (hg₂ x).differentiableAt).continuous
  let hmem : MemLp g₂ 2 (edp079P4SpaceMeasure L) :=
    edp079P4_interval_memLp hg₂c.continuousOn 2
  have hprim (φ : EDP079RegularClampedTest L) :
      ⟪hmem.toLp g₂, edp079H02CurvatureLp hL φ⟫_ℝ =
        ∫ x in (0 : ℝ)..L, g x * φ.phi x := by
    have hφAC := edp079P9_regular_test_absolutelyContinuous hL φ
    have hp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hg₂c.continuousOn φ.phix_continuousOn
      (fun x _ => hg₂ x) (fun x _ => φ.hasDerivAt_phix x)
      (hg₁c.intervalIntegrable _ _) φ.phixx_continuousOn.intervalIntegrable
    have hp2 := hg₁AC.integral_mul_deriv_eq_deriv_mul hφAC
    have hl : (∫ x in (0 : ℝ)..L, g₁ x * φ.phix x) =
        ∫ x in (0 : ℝ)..L, g₁ x * deriv φ.phi x := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [] with x _
      rw [(φ.hasDerivAt_phi x).deriv]
    have hr : (∫ x in (0 : ℝ)..L, deriv g₁ x * φ.phi x) =
        ∫ x in (0 : ℝ)..L, g x * φ.phi x := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hg₁deriv] with x hx hxmem
      have hxIcc : x ∈ Set.Icc (0 : ℝ) L := by
        simpa [Set.uIcc_of_le hL.le] using Set.uIoc_subset_uIcc hxmem
      rw [hx hxIcc]
    have hp2' : (∫ x in (0 : ℝ)..L, g₁ x * φ.phix x) =
        -(∫ x in (0 : ℝ)..L, g x * φ.phi x) := by
      rw [hl, hp2, hr]
      simp [φ.phi_zero_left, φ.phi_zero_right]
    have hpair := edp079H02_Lp_inner_eq_intervalIntegral hL
      hmem (edp079H02CurvatureMemLp hL φ)
    change ⟪hmem.toLp g₂, (edp079H02CurvatureMemLp hL φ).toLp φ.phixx⟫_ℝ =
      ∫ x in (0 : ℝ)..L, g x * φ.phi x
    rw [hpair, hp1, φ.phix_zero_right, φ.phix_zero_left, hp2']
    ring
  have horth (φ : EDP079RegularClampedTest L) :
      ⟪z - hmem.toLp g₂, edp079H02CurvatureLp hL φ⟫_ℝ = 0 := by
    rw [inner_sub_left, hweak φ, hprim φ, sub_self]
  obtain ⟨a, b, hab⟩ := edp079P9_orthogonal_curvatures_are_affine hL horth
  have heq : z = hmem.toLp g₂ + a • edp079P9AffineOneLp hL +
      b • edp079P9AffineIdLp hL := by
    calc
      z = (z - hmem.toLp g₂) + hmem.toLp g₂ := by abel
      _ = (a • edp079P9AffineOneLp hL + b • edp079P9AffineIdLp hL) +
          hmem.toLp g₂ := by rw [hab]
      _ = _ := by abel
  refine ⟨a, b, ?_⟩
  have hone := (edp079P4_interval_memLp
    (continuous_const.continuousOn : ContinuousOn (fun _ : ℝ => (1 : ℝ))
      (Set.Icc 0 L)) 2)
  have hid := (edp079P4_interval_memLp
    (continuous_id.continuousOn : ContinuousOn (fun x : ℝ => x)
      (Set.Icc 0 L)) 2)
  filter_upwards [hmem.coeFn_toLp, hone.coeFn_toLp, hid.coeFn_toLp,
    Lp.coeFn_smul a (edp079P9AffineOneLp hL),
    Lp.coeFn_smul b (edp079P9AffineIdLp hL),
    Lp.coeFn_add (hmem.toLp g₂) (a • edp079P9AffineOneLp hL),
    Lp.coeFn_add (hmem.toLp g₂ + a • edp079P9AffineOneLp hL)
      (b • edp079P9AffineIdLp hL)] with x hgx h1x hidx hs1 hs2 hadd1 hadd2
  rw [heq, hadd2]
  simp only [Pi.add_apply]
  rw [hadd1]
  simp only [Pi.add_apply]
  rw [hs1, hs2]
  simp only [Pi.smul_apply, smul_eq_mul]
  change (hmem.toLp g₂ : edp079P9SpatialLp L) x +
    a * (hone.toLp (fun _ : ℝ => (1 : ℝ)) : edp079P9SpatialLp L) x +
    b * (hid.toLp (fun x : ℝ => x) : edp079P9SpatialLp L) x = _
  change (hid.toLp (fun x : ℝ => x) : edp079P9SpatialLp L) x = x at hidx
  rw [hgx, h1x, hidx]
  simp [g₂, g₁]

/-- The Riesz curvature for any spatial `L²` load is a double primitive
of its zero extension, up to an affine function. -/
theorem edp079P9_green_curvature_L2_primitive {L : ℝ} (hL : 0 < L)
    (f : edp079P9SpatialLp L) :
    ∃ a b : ℝ, ∀ᵐ x ∂edp079P4SpaceMeasure L,
      ((edp079H02CurvatureCompletionToValueLp hL).adjoint f :
        edp079P9SpatialLp L) x =
      (∫ t in (0 : ℝ)..x, ∫ s in (0 : ℝ)..t,
        (Set.Icc (0 : ℝ) L).indicator f s) + a + b * x := by
  let g : ℝ → ℝ := (Set.Icc (0 : ℝ) L).indicator f
  have hgOn : IntegrableOn f (Set.Icc (0 : ℝ) L) volume := by
    change Integrable f (edp079P4SpaceMeasure L)
    rw [← memLp_one_iff_integrable]
    exact (Lp.memLp f).mono_exponent (by norm_num)
  have hg : Integrable g volume := hgOn.integrable_indicator measurableSet_Icc
  apply edp079P9_weak_second_derivative_integrable_primitive hL hg
  intro φ
  have hpair := edp079H02_Lp_inner_eq_intervalIntegral hL
    (Lp.memLp f) (edp079H02ValueMemLp hL φ)
  rw [Lp.toLp_coeFn] at hpair
  change ⟪f, edp079H02ValueLp hL φ⟫_ℝ =
    ∫ x in (0 : ℝ)..L, f x * φ.phi x at hpair
  rw [edp079P9_adjoint_regular_test hL f φ, hpair]
  apply intervalIntegral.integral_congr
  intro x hx
  have hxIcc : x ∈ Set.Icc (0 : ℝ) L := by
    simpa only [Set.uIcc_of_le hL.le] using hx
  simp [g, hxIcc]

/-- Every Green curvature has a continuously differentiable representative
whose first derivative is absolutely continuous with derivative `f` almost everywhere. -/
theorem edp079P9_green_curvature_C1 {L : ℝ} (hL : 0 < L) (f : edp079P9SpatialLp L) :
    ∃ (w w₁ : ℝ → ℝ),
      Continuous w ∧ Continuous w₁ ∧ AbsolutelyContinuousOnInterval w₁ 0 L ∧
      (∀ x, HasDerivAt w (w₁ x) x) ∧
      (∀ᵐ x ∂edp079P4SpaceMeasure L, HasDerivAt w₁ (f x) x) ∧
      (∀ᵐ x ∂edp079P4SpaceMeasure L,
        ((edp079H02CurvatureCompletionToValueLp hL).adjoint f :
          edp079P9SpatialLp L) x = w x) := by
  let g : ℝ → ℝ := (Set.Icc (0 : ℝ) L).indicator f
  have hgOn : IntegrableOn f (Set.Icc (0 : ℝ) L) volume := by
    change Integrable f (edp079P4SpaceMeasure L)
    rw [← memLp_one_iff_integrable]
    exact (Lp.memLp f).mono_exponent (by norm_num)
  have hg : Integrable g volume := hgOn.integrable_indicator measurableSet_Icc
  obtain ⟨a, b, hab⟩ := edp079P9_green_curvature_L2_primitive hL f
  let g₁ : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, g t
  have hg₁c : Continuous g₁ :=
    intervalIntegral.continuous_primitive (fun _ _ => hg.intervalIntegrable) 0
  have hg₁AC : AbsolutelyContinuousOnInterval g₁ 0 L :=
    hg.intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral
      (c := 0) (by simp [Set.uIcc_of_le hL.le]; exact hL.le)
  let w : ℝ → ℝ := fun x => (∫ t in (0 : ℝ)..x, g₁ t) + a + b * x
  let w₁ : ℝ → ℝ := fun x => g₁ x + b
  have hw (x : ℝ) : HasDerivAt w (w₁ x) x := by
    have h := (intervalIntegral.integral_hasDerivAt_right
      (hg₁c.intervalIntegrable 0 x) hg₁c.aestronglyMeasurable.stronglyMeasurableAtFilter
      hg₁c.continuousAt).add_const a
    convert h.add ((hasDerivAt_id x).const_mul b) using 1
    · funext y
      rfl
    · simp [w₁]
  have hw₁AC : AbsolutelyContinuousOnInterval w₁ 0 L := by
    exact hg₁AC.add ((LipschitzWith.const b).lipschitzOnWith.absolutelyContinuousOnInterval)
  have hw₁ae : ∀ᵐ x ∂edp079P4SpaceMeasure L, HasDerivAt w₁ (f x) x := by
    change ∀ᵐ x ∂volume.restrict (Set.Icc (0 : ℝ) L), HasDerivAt w₁ (f x) x
    apply (ae_restrict_iff' measurableSet_Icc).2
    filter_upwards [hg.intervalIntegrable.ae_hasDerivAt_integral] with x hx hxIcc
    have hxU : x ∈ Set.uIcc (0 : ℝ) L := by
      simpa only [Set.uIcc_of_le hL.le] using hxIcc
    have hh := (hx hxU 0 (by simp [hL.le])).add_const b
    simpa [w₁, g₁, g, hxIcc] using hh
  refine ⟨w, w₁, (show Differentiable ℝ w from fun x => (hw x).differentiableAt).continuous,
    hg₁c.add continuous_const, hw₁AC, hw, hw₁ae, ?_⟩
  simpa [w, g₁, g] using hab

/-- A Green displacement for arbitrary `L²` data has three classical
derivatives and a fourth derivative equal to the load almost everywhere. -/
theorem edp079P9_green_displacement_C3 {L : ℝ} (hL : 0 < L) (f : edp079P9SpatialLp L) :
    ∃ (U U₁ U₂ U₃ : ℝ → ℝ) (hUlp : MemLp U 2 (edp079P4SpaceMeasure L)),
      hUlp.toLp U = edp079H02SpatialGreenOperator hL f ∧
      (∀ x, HasDerivAt U (U₁ x) x) ∧
      (∀ x, HasDerivAt U₁ (U₂ x) x) ∧
      (∀ x, HasDerivAt U₂ (U₃ x) x) ∧
      AbsolutelyContinuousOnInterval U₃ 0 L ∧
      (∀ᵐ x ∂edp079P4SpaceMeasure L, HasDerivAt U₃ (f x) x) ∧
      U 0 = 0 ∧ U L = 0 ∧ U₁ 0 = 0 ∧ U₁ L = 0 := by
  let z := (edp079H02CurvatureCompletionToValueLp hL).adjoint f
  obtain ⟨_, u, v, _, _, _, hu0, huL, hv0, hvL, _, hv, hu⟩ :=
    edp079H02_curvatureCompletion_has_clamped_representatives hL z
  have hgreen : edp079H02SpatialGreenOperator hL f =
      edp079H02ContinuousMapToValueLp hL u := by
    change edp079H02CurvatureCompletionToValueLp hL z = _
    exact edp079H02_curvatureCompletionToValueLp_eq_of_primitives hL z u v hv hu
  obtain ⟨U₂, U₃, hU₂c, _, hU₃ac, hU₂, hU₃, hz⟩ :=
    edp079P9_green_curvature_C1 hL f
  let U₁ : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, U₂ t
  have hU₁ (x : ℝ) : HasDerivAt U₁ (U₂ x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (hU₂c.intervalIntegrable _ _) hU₂c.aestronglyMeasurable.stronglyMeasurableAtFilter
      hU₂c.continuousAt
  have hU₁c : Continuous U₁ :=
    (show Differentiable ℝ U₁ from fun x => (hU₁ x).differentiableAt).continuous
  let U : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, U₁ t
  have hU (x : ℝ) : HasDerivAt U (U₁ x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (hU₁c.intervalIntegrable _ _) hU₁c.aestronglyMeasurable.stronglyMeasurableAtFilter
      hU₁c.continuousAt
  have hU₁eq (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) L) : U₁ x = v ⟨x, hx⟩ := by
    rw [hv ⟨x, hx⟩]
    dsimp [U₁]
    rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1]
    apply integral_congr_ae
    change ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) L)), (z : edp079P9SpatialLp L) t = U₂ t at hz
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl hx.2)) hz] with t ht
    exact ht.symm
  have hUeq (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) L) : U x = u ⟨x, hx⟩ := by
    rw [hu ⟨x, hx⟩]
    dsimp [U]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) x := by simpa [Set.uIcc_of_le hx.1] using ht
    have htL : t ∈ Set.Icc (0 : ℝ) L := ⟨ht'.1, ht'.2.trans hx.2⟩
    rw [hU₁eq t htL]
    change v ⟨t, htL⟩ = v (Set.projIcc 0 L hL.le t)
    rw [Set.projIcc_of_mem hL.le htL]
  have hUc : Continuous U :=
    (show Differentiable ℝ U from fun x => (hU x).differentiableAt).continuous
  have hUlp : MemLp U 2 (edp079P4SpaceMeasure L) :=
    edp079P4_interval_memLp hUc.continuousOn 2
  have hUgreen : hUlp.toLp U = edp079H02SpatialGreenOperator hL f := by
    rw [hgreen]
    let projection : ContinuousMap ℝ (Set.Icc (0 : ℝ) L) :=
      ⟨Set.projIcc 0 L hL.le, continuous_projIcc⟩
    let bcf : ℝ →ᵇ ℝ := (BoundedContinuousFunction.mkOfCompact u).compContinuous projection
    change hUlp.toLp U =
      BoundedContinuousFunction.toLp (E := ℝ) (2 : ENNReal)
        (edp079P4SpaceMeasure L) ℝ bcf
    apply Lp.ext
    filter_upwards [hUlp.coeFn_toLp,
      BoundedContinuousFunction.coeFn_toLp (E := ℝ) (2 : ENNReal)
        (edp079P4SpaceMeasure L) ℝ bcf,
      ae_restrict_mem measurableSet_Icc] with x hx hy hxIcc
    rw [hx, hy, hUeq x hxIcc]
    change u ⟨x, hxIcc⟩ = u (Set.projIcc 0 L hL.le x)
    rw [Set.projIcc_of_mem hL.le hxIcc]
  refine ⟨U, U₁, U₂, U₃, hUlp, hUgreen, hU, hU₁, hU₂, hU₃ac, hU₃, ?_, ?_, ?_, ?_⟩
  · rw [hUeq 0 ⟨le_rfl, hL.le⟩]; exact hu0
  · rw [hUeq L ⟨hL.le, le_rfl⟩]; exact huL
  · rw [hU₁eq 0 ⟨le_rfl, hL.le⟩]; exact hv0
  · rw [hU₁eq L ⟨hL.le, le_rfl⟩]; exact hvL

/-- A clamped classical derivative chain with `L²` fourth derivative is the
Green solution for that derivative. -/
theorem edp079P9_classical_chain_to_green {L : ℝ} (hL : 0 < L)
    (f : edp079P9SpatialLp L) {U U₁ U₂ U₃ : ℝ → ℝ}
    (hU : ∀ x, HasDerivAt U (U₁ x) x)
    (hU₁ : ∀ x, HasDerivAt U₁ (U₂ x) x)
    (hU₂ : ∀ x, HasDerivAt U₂ (U₃ x) x)
    (hU₃ac : AbsolutelyContinuousOnInterval U₃ 0 L)
    (hU₃ : ∀ᵐ x ∂edp079P4SpaceMeasure L, HasDerivAt U₃ (f x) x)
    (hu0 : U 0 = 0) (huL : U L = 0) (hv0 : U₁ 0 = 0) (hvL : U₁ L = 0) :
    ∃ hUlp : MemLp U 2 (edp079P4SpaceMeasure L),
      hUlp.toLp U = edp079H02SpatialGreenOperator hL f := by
  have hU₂c : Continuous U₂ :=
    (show Differentiable ℝ U₂ from fun x => (hU₂ x).differentiableAt).continuous
  have hU₁c : Continuous U₁ :=
    (show Differentiable ℝ U₁ from fun x => (hU₁ x).differentiableAt).continuous
  have hUc : Continuous U :=
    (show Differentiable ℝ U from fun x => (hU x).differentiableAt).continuous
  have hac {A B : ℝ → ℝ} (hA : ∀ x, HasDerivAt A (B x) x) (hBc : Continuous B) :
      AbsolutelyContinuousOnInterval A 0 L := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    rw [Set.uIcc_of_le hL.le]
    apply (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hL)).2
    refine ⟨fun x _ => (hA x).differentiableAt.differentiableWithinAt, ?_⟩
    apply hBc.continuousOn.congr
    intro x hx
    exact (hA x).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hL).uniqueDiffWithinAt hx)
  let hU₂mem : MemLp U₂ 2 (edp079P4SpaceMeasure L) :=
    edp079P4_interval_memLp hU₂c.continuousOn 2
  let z₂ := hU₂mem.toLp U₂
  have hz₂ae : ∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L → z₂ x = U₂ x :=
    (ae_restrict_iff' measurableSet_Icc).1 hU₂mem.coeFn_toLp
  have huv : ∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L → HasDerivAt U (U₁ x) x :=
    Filter.Eventually.of_forall (fun x _ => hU x)
  have hvz : ∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L → HasDerivAt U₁ (z₂ x) x := by
    filter_upwards [hz₂ae] with x hx hxIcc
    rw [hx hxIcc]
    exact hU₁ x
  obtain ⟨w, hw, hwJ⟩ := edp079P9_clamped_AC_primitives_in_completion hL z₂
    (hac hU hU₁c) (hac hU₁ hU₂c) huv hvz hu0 huL hv0 hvL
  have htest (φ : EDP079RegularClampedTest L) :
      ⟪z₂, edp079H02CurvatureLp hL φ⟫_ℝ = ⟪f, edp079H02ValueLp hL φ⟫_ℝ := by
    have hφAC := edp079P9_regular_test_absolutelyContinuous hL φ
    have hp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hU₂c.continuousOn φ.phix_continuousOn
      (fun x _ => hU₂ x) (fun x _ => φ.hasDerivAt_phix x)
      hU₃ac.continuousOn.intervalIntegrable φ.phixx_continuousOn.intervalIntegrable
    have hp2 := hU₃ac.integral_mul_deriv_eq_deriv_mul hφAC
    have hl : (∫ x in (0 : ℝ)..L, U₃ x * φ.phix x) =
        ∫ x in (0 : ℝ)..L, U₃ x * deriv φ.phi x := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [] with x _
      rw [(φ.hasDerivAt_phi x).deriv]
    have hfderiv : ∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L → HasDerivAt U₃ (f x) x :=
      (ae_restrict_iff' measurableSet_Icc).1 hU₃
    have hr : (∫ x in (0 : ℝ)..L, deriv U₃ x * φ.phi x) =
        ∫ x in (0 : ℝ)..L, f x * φ.phi x := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hfderiv] with x hx hxmem
      have hxIcc : x ∈ Set.Icc (0 : ℝ) L := by
        simpa [Set.uIcc_of_le hL.le] using Set.uIoc_subset_uIcc hxmem
      rw [(hx hxIcc).deriv]
    have hp2' : (∫ x in (0 : ℝ)..L, U₃ x * φ.phix x) =
        -(∫ x in (0 : ℝ)..L, f x * φ.phi x) := by
      rw [hl, hp2, hr]
      simp [φ.phi_zero_left, φ.phi_zero_right]
    have hleft := edp079H02_Lp_inner_eq_intervalIntegral hL
      hU₂mem (edp079H02CurvatureMemLp hL φ)
    have hright := edp079H02_Lp_inner_eq_intervalIntegral hL
      (Lp.memLp f) (edp079H02ValueMemLp hL φ)
    rw [Lp.toLp_coeFn] at hright
    change ⟪z₂, edp079H02CurvatureLp hL φ⟫_ℝ =
      ∫ x in (0 : ℝ)..L, U₂ x * φ.phixx x at hleft
    change ⟪f, edp079H02ValueLp hL φ⟫_ℝ =
      ∫ x in (0 : ℝ)..L, f x * φ.phi x at hright
    rw [hleft, hright, hp1, φ.phix_zero_right, φ.phix_zero_left, hp2']
    ring
  let r := w - (edp079H02CurvatureCompletionToValueLp hL).adjoint f
  have horth := (edp079P9_curvatureCompletion_iff_affine_orthogonal hL
    (r : edp079P9SpatialLp L)).mp r.property
  have hr : (r : edp079P9SpatialLp L) = 0 := by
    apply edp079P9_curvature_affine_orthogonal_eq_zero hL
    · intro φ
      change ⟪(w : edp079P9SpatialLp L) - ((edp079H02CurvatureCompletionToValueLp hL).adjoint f :
        edp079P9SpatialLp L), edp079H02CurvatureLp hL φ⟫_ℝ = 0
      rw [hw, inner_sub_left, htest, edp079P9_adjoint_regular_test, sub_self]
    · exact horth.1
    · exact horth.2
  have hwEq : w = (edp079H02CurvatureCompletionToValueLp hL).adjoint f := by
    have : r = 0 := Subtype.ext (by simpa using hr)
    exact sub_eq_zero.mp this
  have hUlp : MemLp U 2 (edp079P4SpaceMeasure L) :=
    edp079P4_interval_memLp hUc.continuousOn 2
  refine ⟨hUlp, ?_⟩
  change hUlp.toLp U = edp079H02CurvatureCompletionToValueLp hL
    ((edp079H02CurvatureCompletionToValueLp hL).adjoint f)
  rw [← hwEq, hwJ]
  let projection : ContinuousMap ℝ (Set.Icc (0 : ℝ) L) :=
    ⟨Set.projIcc 0 L hL.le, continuous_projIcc⟩
  let um : ContinuousMap (Set.Icc (0 : ℝ) L) ℝ :=
    ⟨fun x => U x, hUc.continuousOn.domRestrict⟩
  let bcf : ℝ →ᵇ ℝ := (BoundedContinuousFunction.mkOfCompact um).compContinuous projection
  change hUlp.toLp U =
    BoundedContinuousFunction.toLp (E := ℝ) (2 : ENNReal)
      (edp079P4SpaceMeasure L) ℝ bcf
  apply Lp.ext
  filter_upwards [hUlp.coeFn_toLp,
    BoundedContinuousFunction.coeFn_toLp (E := ℝ) (2 : ENNReal)
      (edp079P4SpaceMeasure L) ℝ bcf, ae_restrict_mem measurableSet_Icc] with x hx hy hxIcc
  rw [hx, hy]
  change U x = U (Set.projIcc 0 L hL.le x)
  rw [Set.projIcc_of_mem hL.le hxIcc]

/-- The Green range is exactly the clamped `C³` representatives whose third
derivative is absolutely continuous with an `L²` derivative. -/
theorem edp079P9_biharmonicDomain_iff_classical_chain {L : ℝ} (hL : 0 < L)
    (u : edp079P9SpatialLp L) :
    u ∈ EDP079BiharmonicDomain hL ↔
      ∃ (f : edp079P9SpatialLp L) (U U₁ U₂ U₃ : ℝ → ℝ)
        (hUlp : MemLp U 2 (edp079P4SpaceMeasure L)),
        hUlp.toLp U = u ∧
        (∀ x, HasDerivAt U (U₁ x) x) ∧
        (∀ x, HasDerivAt U₁ (U₂ x) x) ∧
        (∀ x, HasDerivAt U₂ (U₃ x) x) ∧
        AbsolutelyContinuousOnInterval U₃ 0 L ∧
        (∀ᵐ x ∂edp079P4SpaceMeasure L, HasDerivAt U₃ (f x) x) ∧
        U 0 = 0 ∧ U L = 0 ∧ U₁ 0 = 0 ∧ U₁ L = 0 := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨U, U₁, U₂, U₃, hUlp, hgreen, hU, hU₁, hU₂, hU₃ac, hU₃,
      hu0, huL, hv0, hvL⟩ := edp079P9_green_displacement_C3 hL f
    exact ⟨f, U, U₁, U₂, U₃, hUlp, hgreen.trans hf, hU, hU₁, hU₂, hU₃ac,
      hU₃, hu0, huL, hv0, hvL⟩
  · rintro ⟨f, U, U₁, U₂, U₃, hUlp, hrep, hU, hU₁, hU₂, hU₃ac, hU₃,
      hu0, huL, hv0, hvL⟩
    obtain ⟨_, hgreen⟩ := edp079P9_classical_chain_to_green hL f hU hU₁ hU₂
      hU₃ac hU₃ hu0 huL hv0 hvL
    exact ⟨f, hgreen.symm.trans hrep⟩

/-- On its domain, the abstract biharmonic operator is the almost-everywhere
fourth derivative of a clamped representative. -/
theorem edp079P9_biharmonicOperator_fourth_derivative {L : ℝ} (hL : 0 < L)
    (u : EDP079BiharmonicDomain hL) :
    ∃ (U U₁ U₂ U₃ : ℝ → ℝ) (hUlp : MemLp U 2 (edp079P4SpaceMeasure L)),
      hUlp.toLp U = u.val ∧
      (∀ x, HasDerivAt U (U₁ x) x) ∧
      (∀ x, HasDerivAt U₁ (U₂ x) x) ∧
      (∀ x, HasDerivAt U₂ (U₃ x) x) ∧
      AbsolutelyContinuousOnInterval U₃ 0 L ∧
      (∀ᵐ x ∂edp079P4SpaceMeasure L,
        HasDerivAt U₃ (edp079P9BiharmonicOperator hL u x) x) ∧
      U 0 = 0 ∧ U L = 0 ∧ U₁ 0 = 0 ∧ U₁ L = 0 := by
  obtain ⟨U, U₁, U₂, U₃, hUlp, hrep, hU, hU₁, hU₂, hU₃ac, hU₃,
    hu0, huL, hv0, hvL⟩ :=
    edp079P9_green_displacement_C3 hL (edp079P9BiharmonicOperator hL u)
  rw [edp079P9_green_biharmonicOperator] at hrep
  exact ⟨U, U₁, U₂, U₃, hUlp, hrep, hU, hU₁, hU₂, hU₃ac, hU₃,
    hu0, huL, hv0, hvL⟩

/-- The densely defined biharmonic operator is symmetric in spatial `L²`. -/
theorem edp079P9_biharmonicOperator_symmetric {L : ℝ} (hL : 0 < L)
    (u v : EDP079BiharmonicDomain hL) :
    ⟪edp079P9BiharmonicOperator hL u, v.val⟫_ℝ =
      ⟪u.val, edp079P9BiharmonicOperator hL v⟫_ℝ := by
  have hsym := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (edp079H02_spatialGreenOperator_selfAdjoint hL))
  calc
    _ = ⟪edp079P9BiharmonicOperator hL u,
        edp079H02SpatialGreenOperator hL (edp079P9BiharmonicOperator hL v)⟫_ℝ := by
      rw [edp079P9_green_biharmonicOperator]
    _ = ⟪edp079H02SpatialGreenOperator hL (edp079P9BiharmonicOperator hL u),
        edp079P9BiharmonicOperator hL v⟫_ℝ := (hsym _ _).symm
    _ = _ := by rw [edp079P9_green_biharmonicOperator]

/-- The graph of the unbounded biharmonic operator is closed in `L² × L²`. -/
theorem edp079P9_biharmonicOperator_graph_closed {L : ℝ} (hL : 0 < L) :
    IsClosed {p : edp079P9SpatialLp L × edp079P9SpatialLp L |
      ∃ h : p.1 ∈ EDP079BiharmonicDomain hL,
        edp079P9BiharmonicOperator hL ⟨p.1, h⟩ = p.2} := by
  have hset :
      {p : edp079P9SpatialLp L × edp079P9SpatialLp L |
        ∃ h : p.1 ∈ EDP079BiharmonicDomain hL,
          edp079P9BiharmonicOperator hL ⟨p.1, h⟩ = p.2} =
      {p | edp079H02SpatialGreenOperator hL p.2 = p.1} := by
    ext p
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h, hf⟩
      rw [← hf, edp079P9_green_biharmonicOperator]
    · intro hp
      let h : p.1 ∈ EDP079BiharmonicDomain hL := ⟨p.2, hp⟩
      refine ⟨h, ?_⟩
      apply (edp079H02_spatialGreenOperator_injective hL)
      rw [edp079P9_green_biharmonicOperator, hp]
  rw [hset]
  exact isClosed_eq ((edp079H02SpatialGreenOperator hL).continuous.comp continuous_snd)
    continuous_fst

/-- The adjoint graph equals the graph of the densely defined biharmonic
operator, expressing self-adjointness without an unbounded-operator wrapper. -/
theorem edp079P9_biharmonicOperator_adjoint_graph {L : ℝ} (hL : 0 < L)
    (g h : edp079P9SpatialLp L) :
    (∀ u : EDP079BiharmonicDomain hL,
      ⟪edp079P9BiharmonicOperator hL u, g⟫_ℝ = ⟪u.val, h⟫_ℝ) ↔
      ∃ hg : g ∈ EDP079BiharmonicDomain hL,
        edp079P9BiharmonicOperator hL ⟨g, hg⟩ = h := by
  constructor
  · intro hform
    have hsym := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (edp079H02_spatialGreenOperator_selfAdjoint hL))
    have hg : g = edp079H02SpatialGreenOperator hL h := by
      apply ext_inner_left ℝ
      intro f
      have hf := hform ⟨edp079H02SpatialGreenOperator hL f, ⟨f, rfl⟩⟩
      rw [edp079P9_biharmonicOperator_green] at hf
      exact hf.trans (hsym f h)
    let hm : g ∈ EDP079BiharmonicDomain hL := ⟨h, hg.symm⟩
    refine ⟨hm, ?_⟩
    apply (edp079H02_spatialGreenOperator_injective hL)
    rw [edp079P9_green_biharmonicOperator]
    exact hg
  · rintro ⟨hg, rfl⟩ u
    exact edp079P9_biharmonicOperator_symmetric hL u ⟨g, hg⟩

#print axioms edp079P9_weak_spatial_derivative_is_AC
#print axioms edp079P9_weak_clamped_triplet_in_completion
#print axioms edp079P9_sobolevH02_iff_weak_clamped
#print axioms edp079P9_curvatureCompletionEquivSobolevH02
#print axioms edp079P9_sobolevH02_has_smooth_weak_derivatives
#print axioms edp079P9_sobolevH02_Lp_smooth_weak_derivatives
#print axioms edp079P9_sobolevH02_graph_norm_equiv
#print axioms edp079P9_sobolevValueInclusion_compact
#print axioms edp079P9_sobolevGreenSolution_displacement
#print axioms edp079P9_sobolevGreenSolution_weak
#print axioms edp079P9_sobolevGreenSolution_unique
#print axioms edp079P9_biharmonicOperator_green
#print axioms edp079P9_green_biharmonicOperator
#print axioms edp079P9_biharmonicOperator_variational
#print axioms edp079P9_green_eq_iff_variational
#print axioms edp079P9_biharmonicDomain_dense
#print axioms edp079P9_biharmonicDomain_iff_variational
#print axioms edp079P9_weak_second_derivative_integrable_primitive
#print axioms edp079P9_green_curvature_L2_primitive
#print axioms edp079P9_green_curvature_C1
#print axioms edp079P9_green_displacement_C3
#print axioms edp079P9_classical_chain_to_green
#print axioms edp079P9_biharmonicDomain_iff_classical_chain
#print axioms edp079P9_biharmonicOperator_fourth_derivative
#print axioms edp079P9_biharmonicOperator_symmetric
#print axioms edp079P9_biharmonicOperator_graph_closed
#print axioms edp079P9_biharmonicOperator_adjoint_graph

end EDP079

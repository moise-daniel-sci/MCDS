module

public import MCDS.EDP079H02CurvatureP9
public import MCDS.EDP079BiharmonicODEP9

@[expose] public section

open Filter MeasureTheory Topology SpectralEvolutionSystem
open scoped BoundedContinuousFunction ContDiff InnerProductSpace Real

namespace EDP079

local instance (L : ℝ) (hL : 0 < L) :
    CompleteSpace (edp079H02CurvatureCompletion hL) :=
  edp079H02_curvatureCompletion_complete hL

/-- Every continuous curvature is the curvature of a clamped regular test
up to an affine function. The correction is the cubic Hermite interpolant
of the primitive's right-end value and slope. -/
theorem edp079P9_continuous_curvature_decomposition {L : ℝ} (hL : 0 < L)
    {q : ℝ → ℝ} (hq : Continuous q) :
    ∃ (φ : EDP079RegularClampedTest L) (a b : ℝ),
      ∀ x : ℝ, q x = φ.phixx x + a + b * x := by
  let s : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, q t
  have hs (x : ℝ) : HasDerivAt s (q x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (hq.intervalIntegrable _ _) hq.aestronglyMeasurable.stronglyMeasurableAtFilter
      hq.continuousAt
  have hsc : Continuous s :=
    (show Differentiable ℝ s from fun x => (hs x).differentiableAt).continuous
  let p : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, s t
  have hp (x : ℝ) : HasDerivAt p (s x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (hsc.intervalIntegrable _ _) hsc.aestronglyMeasurable.stronglyMeasurableAtFilter
      hsc.continuousAt
  let a : ℝ := 3 * p L / L ^ 2 - s L / L
  let b : ℝ := s L / L ^ 2 - 2 * p L / L ^ 3
  let f : ℝ → ℝ := fun x => p x - a * x ^ 2 - b * x ^ 3
  let f₁ : ℝ → ℝ := fun x => s x - 2 * a * x - 3 * b * x ^ 2
  let f₂ : ℝ → ℝ := fun x => q x - 2 * a - 6 * b * x
  have hf (x : ℝ) : HasDerivAt f (f₁ x) x := by
    have h := (hp x).sub (((hasDerivAt_id x).pow 2).const_mul a) |>.sub
      (((hasDerivAt_id x).pow 3).const_mul b)
    convert h using 1
    · funext t
      rfl
    · dsimp [f₁]
      ring
  have hf₁ (x : ℝ) : HasDerivAt f₁ (f₂ x) x := by
    have h := (hs x).sub ((hasDerivAt_id x).const_mul (2 * a)) |>.sub
      (((hasDerivAt_id x).pow 2).const_mul (3 * b))
    convert h using 1
    · funext t
      rfl
    · dsimp [f₂]
      ring
  have hfcont : Continuous f :=
    (show Differentiable ℝ f from fun x => (hf x).differentiableAt).continuous
  have hf₁cont : Continuous f₁ :=
    (show Differentiable ℝ f₁ from fun x => (hf₁ x).differentiableAt).continuous
  have hf₂cont : Continuous f₂ := by
    dsimp [f₂]
    fun_prop
  have hfL : f L = 0 := by
    dsimp [f, a, b]
    field_simp [hL.ne']
    ring
  have hf₁L : f₁ L = 0 := by
    dsimp [f₁, a, b]
    field_simp [hL.ne']
    ring
  let φ : EDP079RegularClampedTest L :=
    ⟨f, f₁, f₂, hfcont.continuousOn, hf₁cont.continuousOn,
      hf₂cont.continuousOn, hf, hf₁, by simp [f, p, s], hfL,
      by simp [f₁, s], hf₁L⟩
  refine ⟨φ, 2 * a, 6 * b, fun x => ?_⟩
  dsimp [φ, f₂]
  ring

/-- The two affine functions, represented in spatial `L²`. -/
noncomputable def edp079P9AffineOneLp {L : ℝ} (_hL : 0 < L) :
    Lp ℝ 2 (edp079P4SpaceMeasure L) :=
  (edp079P4_interval_memLp
    (continuous_const.continuousOn : ContinuousOn (fun _ : ℝ => (1 : ℝ))
      (Set.Icc 0 L)) 2).toLp (fun _ : ℝ => (1 : ℝ))

noncomputable def edp079P9AffineIdLp {L : ℝ} (_hL : 0 < L) :
    Lp ℝ 2 (edp079P4SpaceMeasure L) :=
  (edp079P4_interval_memLp
    (continuous_id.continuousOn : ContinuousOn (fun x : ℝ => x)
      (Set.Icc 0 L)) 2).toLp (fun x : ℝ => x)

/-- A spatial `L²` function orthogonal to all clamped test curvatures and
to both affine functions is zero. -/
theorem edp079P9_curvature_affine_orthogonal_eq_zero {L : ℝ} (hL : 0 < L)
    {r : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    (hcurv : ∀ φ : EDP079RegularClampedTest L,
      ⟪r, edp079H02CurvatureLp hL φ⟫_ℝ = 0)
    (hconst : ⟪r, edp079P9AffineOneLp hL⟫_ℝ = 0)
    (hlinear : ⟪r, edp079P9AffineIdLp hL⟫_ℝ = 0) : r = 0 := by
  let one : ℝ → ℝ := fun _ => 1
  let idfun : ℝ → ℝ := fun x => x
  let hone : MemLp one 2 (edp079P4SpaceMeasure L) :=
    edp079P4_interval_memLp continuous_const.continuousOn 2
  let hid : MemLp idfun 2 (edp079P4SpaceMeasure L) :=
    edp079P4_interval_memLp continuous_id.continuousOn 2
  change ⟪r, hone.toLp one⟫_ℝ = 0 at hconst
  change ⟪r, hid.toLp idfun⟫_ℝ = 0 at hlinear
  let smoothValues : Set (Lp ℝ 2 (edp079P4SpaceMeasure L)) :=
    {f | ∃ g : ℝ → ℝ,
      f =ᵐ[edp079P4SpaceMeasure L] g ∧
        HasCompactSupport g ∧ ContDiff ℝ ∞ g}
  have hdense : Dense smoothValues :=
    Lp.dense_hasCompactSupport_contDiff ENNReal.ofNat_ne_top
  have hclosed :
      IsClosed {v : Lp ℝ 2 (edp079P4SpaceMeasure L) | ⟪r, v⟫_ℝ = 0} :=
    isClosed_eq (continuous_inner.comp (continuous_const.prodMk continuous_id))
      continuous_const
  have hsmooth (v : Lp ℝ 2 (edp079P4SpaceMeasure L)) (hv : v ∈ smoothValues) :
      ⟪r, v⟫_ℝ = 0 := by
    obtain ⟨q, hqv, _, hq⟩ := hv
    obtain ⟨φ, a, b, hqeq⟩ := edp079P9_continuous_curvature_decomposition hL hq.continuous
    have hvEq : v = edp079H02CurvatureLp hL φ + a • hone.toLp one +
        b • hid.toLp idfun := by
      apply Lp.ext
      filter_upwards [hqv, (edp079H02CurvatureMemLp hL φ).coeFn_toLp,
        hone.coeFn_toLp, hid.coeFn_toLp,
        Lp.coeFn_smul a (hone.toLp one), Lp.coeFn_smul b (hid.toLp idfun),
        Lp.coeFn_add (edp079H02CurvatureLp hL φ) (a • hone.toLp one),
        Lp.coeFn_add (edp079H02CurvatureLp hL φ + a • hone.toLp one)
          (b • hid.toLp idfun)] with x hvx hφx h1x hidx hs1 hs2 hadd1 hadd2
      rw [hvx, hadd2]
      simp only [Pi.add_apply]
      rw [hadd1]
      simp only [Pi.add_apply]
      rw [hs1, hs2]
      simp only [Pi.smul_apply, smul_eq_mul]
      change q x = ((edp079H02CurvatureMemLp hL φ).toLp φ.phixx :
        Lp ℝ 2 (edp079P4SpaceMeasure L)) x +
          a * (hone.toLp one : Lp ℝ 2 (edp079P4SpaceMeasure L)) x +
          b * (hid.toLp idfun : Lp ℝ 2 (edp079P4SpaceMeasure L)) x
      rw [hφx, h1x, hidx]
      simpa [one, idfun] using hqeq x
    rw [hvEq, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, hcurv]
    change 0 + a * ⟪r, hone.toLp one⟫_ℝ + b * ⟪r, hid.toLp idfun⟫_ℝ = 0
    rw [hconst, hlinear]
    ring
  have hall (v : Lp ℝ 2 (edp079P4SpaceMeasure L)) : ⟪r, v⟫_ℝ = 0 := by
    have hsubset : smoothValues ⊆
        {w : Lp ℝ 2 (edp079P4SpaceMeasure L) | ⟪r, w⟫_ℝ = 0} :=
      fun w hw => hsmooth w hw
    exact closure_minimal hsubset hclosed (hdense v)
  exact inner_self_eq_zero.mp (hall r)

/-- Affine functions are orthogonal to the curvature of every clamped test. -/
theorem edp079P9_affine_orthogonal_curvature {L : ℝ} (hL : 0 < L)
    (φ : EDP079RegularClampedTest L) :
    ⟪edp079P9AffineOneLp hL, edp079H02CurvatureLp hL φ⟫_ℝ = 0 ∧
      ⟪edp079P9AffineIdLp hL, edp079H02CurvatureLp hL φ⟫_ℝ = 0 := by
  have hφx : IntervalIntegrable φ.phix volume 0 L :=
    φ.phix_continuousOn.intervalIntegrable
  have hφxx : IntervalIntegrable φ.phixx volume 0 L :=
    φ.phixx_continuousOn.intervalIntegrable
  have h0 : (∫ x in (0 : ℝ)..L, φ.phixx x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => φ.hasDerivAt_phix x) hφxx, φ.phix_zero_right, φ.phix_zero_left]
    ring
  have h1 : (∫ x in (0 : ℝ)..L, φ.phix x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => φ.hasDerivAt_phi x) hφx, φ.phi_zero_right, φ.phi_zero_left]
    ring
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (continuous_id.continuousOn : ContinuousOn (fun x : ℝ => x) (Set.uIcc 0 L))
    φ.phix_continuousOn
    (fun x _ => hasDerivAt_id x)
    (fun x _ => φ.hasDerivAt_phix x)
    intervalIntegrable_const hφxx
  have hlinear : (∫ x in (0 : ℝ)..L, x * φ.phixx x) = 0 := by
    simpa [φ.phix_zero_right, φ.phix_zero_left, h1] using hparts
  constructor
  · have hpair := edp079H02_Lp_inner_eq_intervalIntegral hL
      (edp079P4_interval_memLp
        (continuous_const.continuousOn : ContinuousOn (fun _ : ℝ => (1 : ℝ))
          (Set.Icc 0 L)) 2) (edp079H02CurvatureMemLp hL φ)
    simpa [edp079P9AffineOneLp, edp079H02CurvatureLp, h0] using hpair
  · have hpair := edp079H02_Lp_inner_eq_intervalIntegral hL
      (edp079P4_interval_memLp
        (continuous_id.continuousOn : ContinuousOn (fun x : ℝ => x)
          (Set.Icc 0 L)) 2) (edp079H02CurvatureMemLp hL φ)
    change ⟪(edp079P4_interval_memLp
      (continuous_id.continuousOn : ContinuousOn (fun x : ℝ => x)
        (Set.Icc 0 L)) 2).toLp (fun x : ℝ => x),
      (edp079H02CurvatureMemLp hL φ).toLp φ.phixx⟫_ℝ = 0
    exact hpair.trans hlinear

/-- The only spatial `L²` functions orthogonal to all clamped test
curvatures are affine. -/
theorem edp079P9_orthogonal_curvatures_are_affine {L : ℝ} (hL : 0 < L)
    {r : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    (hcurv : ∀ φ : EDP079RegularClampedTest L,
      ⟪r, edp079H02CurvatureLp hL φ⟫_ℝ = 0) :
    ∃ a b : ℝ, r = a • edp079P9AffineOneLp hL + b • edp079P9AffineIdLp hL := by
  let A : Submodule ℝ (Lp ℝ 2 (edp079P4SpaceMeasure L)) :=
    Submodule.span ℝ ({edp079P9AffineOneLp hL, edp079P9AffineIdLp hL} : Set _)
  let _ : FiniteDimensional ℝ A := FiniteDimensional.span_of_finite ℝ (by simp)
  let _ : CompleteSpace A := FiniteDimensional.complete ℝ A
  let p : A := A.orthogonalProjectionOnto r
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp p.property
  have hpcurv (φ : EDP079RegularClampedTest L) :
      ⟪(p : Lp ℝ 2 (edp079P4SpaceMeasure L)),
        edp079H02CurvatureLp hL φ⟫_ℝ = 0 := by
    rw [← hab, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      (edp079P9_affine_orthogonal_curvature hL φ).1,
      (edp079P9_affine_orthogonal_curvature hL φ).2]
    ring
  have horth : r - (p : Lp ℝ 2 (edp079P4SpaceMeasure L)) ∈ Aᗮ := by
    change r - A.starProjection r ∈ Aᗮ
    exact A.sub_starProjection_mem_orthogonal r
  have hone : edp079P9AffineOneLp hL ∈ A :=
    Submodule.subset_span (by simp)
  have hid : edp079P9AffineIdLp hL ∈ A :=
    Submodule.subset_span (by simp)
  have hzero : r - (p : Lp ℝ 2 (edp079P4SpaceMeasure L)) = 0 := by
    apply edp079P9_curvature_affine_orthogonal_eq_zero hL
    · intro φ
      rw [inner_sub_left, hcurv φ, hpcurv φ, sub_self]
    · exact (A.mem_orthogonal' _).mp horth _ hone
    · exact (A.mem_orthogonal' _).mp horth _ hid
  exact ⟨a, b, (sub_eq_zero.mp hzero).trans hab.symm⟩

/-- The completed curvature space consists exactly of the `L²` functions
whose zeroth and first moments vanish. -/
theorem edp079P9_curvatureCompletion_iff_affine_orthogonal
    {L : ℝ} (hL : 0 < L) (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) :
    z ∈ edp079H02CurvatureCompletion hL ↔
      ⟪z, edp079P9AffineOneLp hL⟫_ℝ = 0 ∧
      ⟪z, edp079P9AffineIdLp hL⟫_ℝ = 0 := by
  let C := edp079H02CurvatureCore hL
  have hone : edp079P9AffineOneLp hL ∈ Cᗮ := by
    rw [Submodule.mem_orthogonal']
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨φ, rfl⟩ := hy
      exact (edp079P9_affine_orthogonal_curvature hL φ).1
    | zero => simp
    | add a b _ _ ha hb => simp [inner_add_right, ha, hb]
    | smul a b _ hb => simp [inner_smul_right, hb]
  have hid : edp079P9AffineIdLp hL ∈ Cᗮ := by
    rw [Submodule.mem_orthogonal']
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨φ, rfl⟩ := hy
      exact (edp079P9_affine_orthogonal_curvature hL φ).2
    | zero => simp
    | add a b _ _ ha hb => simp [inner_add_right, ha, hb]
    | smul a b _ hb => simp [inner_smul_right, hb]
  change z ∈ C.topologicalClosure ↔ _
  rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
  constructor
  · intro hz
    constructor
    · simpa [real_inner_comm] using hz _ hone
    · simpa [real_inner_comm] using hz _ hid
  · rintro ⟨h0, h1⟩ y hy
    obtain ⟨a, b, hab⟩ := edp079P9_orthogonal_curvatures_are_affine hL
      (r := y) (fun φ => (C.mem_orthogonal' y).mp hy _
        (Submodule.subset_span ⟨φ, rfl⟩))
    rw [hab, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have h0' : ⟪edp079P9AffineOneLp hL, z⟫_ℝ = 0 := by
      simpa [real_inner_comm] using h0
    have h1' : ⟪edp079P9AffineIdLp hL, z⟫_ℝ = 0 := by
      simpa [real_inner_comm] using h1
    simp [h0', h1']

/-- Explicit moment criterion for membership in the curvature completion. -/
theorem edp079P9_curvatureCompletion_iff_zero_moments
    {L : ℝ} (hL : 0 < L) (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) :
    z ∈ edp079H02CurvatureCompletion hL ↔
      (∫ x in (0 : ℝ)..L, z x) = 0 ∧
      (∫ x in (0 : ℝ)..L, x * z x) = 0 := by
  have hconst := edp079H02_Lp_inner_eq_intervalIntegral hL
    (Lp.memLp z) (edp079P4_interval_memLp
      (continuous_const.continuousOn : ContinuousOn (fun _ : ℝ => (1 : ℝ))
        (Set.Icc 0 L)) 2)
  have hlinear := edp079H02_Lp_inner_eq_intervalIntegral hL (g := fun x : ℝ => x)
    (Lp.memLp z) (edp079P4_interval_memLp
      (continuous_id.continuousOn : ContinuousOn (fun x : ℝ => x)
        (Set.Icc 0 L)) 2)
  rw [Lp.toLp_coeFn] at hconst hlinear
  have hconst' : ⟪z, edp079P9AffineOneLp hL⟫_ℝ = ∫ x in (0 : ℝ)..L, z x := by
    simpa [edp079P9AffineOneLp] using hconst
  have hlinear' : ⟪z, edp079P9AffineIdLp hL⟫_ℝ = ∫ x in (0 : ℝ)..L, x * z x := by
    change ⟪z, (edp079P4_interval_memLp
      (continuous_id.continuousOn : ContinuousOn (fun x : ℝ => x)
        (Set.Icc 0 L)) 2).toLp (fun x : ℝ => x)⟫_ℝ = _
    rw [hlinear]
    congr 1
    funext x
    exact mul_comm _ _
  rw [edp079P9_curvatureCompletion_iff_affine_orthogonal hL z, hconst', hlinear']

/-- Clamped absolutely continuous primitives with the prescribed almost-everywhere
derivatives have curvature in the completed clamped test space. -/
theorem edp079P9_clamped_AC_curvature_mem_completion
    {L : ℝ} (hL : 0 < L) (z : Lp ℝ 2 (edp079P4SpaceMeasure L))
    {u v : ℝ → ℝ} (hu : AbsolutelyContinuousOnInterval u 0 L)
    (hv : AbsolutelyContinuousOnInterval v 0 L)
    (huv : ∀ᵐ x, x ∈ Set.Icc 0 L → HasDerivAt u (v x) x)
    (hvz : ∀ᵐ x, x ∈ Set.Icc 0 L → HasDerivAt v (z x) x)
    (hu0 : u 0 = 0) (huL : u L = 0) (hv0 : v 0 = 0) (hvL : v L = 0) :
    z ∈ edp079H02CurvatureCompletion hL := by
  have heqv : (∫ x in (0 : ℝ)..L, z x) = ∫ x in (0 : ℝ)..L, deriv v x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hvz] with x hx hmem
    have hx' : x ∈ Set.Icc (0 : ℝ) L := by
      simpa only [Set.uIcc_of_le hL.le] using Set.uIoc_subset_uIcc hmem
    exact (hx hx').deriv.symm
  have hequ : (∫ x in (0 : ℝ)..L, v x) = ∫ x in (0 : ℝ)..L, deriv u x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [huv] with x hx hmem
    have hx' : x ∈ Set.Icc (0 : ℝ) L := by
      simpa only [Set.uIcc_of_le hL.le] using Set.uIoc_subset_uIcc hmem
    exact (hx hx').deriv.symm
  have heqx : (∫ x in (0 : ℝ)..L, x * z x) =
      ∫ x in (0 : ℝ)..L, x * deriv v x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hvz] with x hx hmem
    have hx' : x ∈ Set.Icc (0 : ℝ) L := by
      simpa only [Set.uIcc_of_le hL.le] using Set.uIoc_subset_uIcc hmem
    rw [(hx hx').deriv]
  have hid : AbsolutelyContinuousOnInterval (fun x : ℝ => x) 0 L :=
    LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
  have hibp := hid.integral_mul_deriv_eq_deriv_mul hv
  rw [edp079P9_curvatureCompletion_iff_zero_moments hL z]
  constructor
  · rw [heqv, hv.integral_deriv_eq_sub, hvL, hv0, sub_self]
  · rw [heqx, hibp]
    simp only [deriv_id'', one_mul, hvL, hv0, mul_zero, sub_zero]
    rw [hequ, hu.integral_deriv_eq_sub, huL, hu0]
    ring

/-- A clamped pair of absolutely continuous primitives with `L²` curvature
is represented by the completed curvature space and its displacement map. -/
theorem edp079P9_clamped_AC_primitives_in_completion
    {L : ℝ} (hL : 0 < L) (z : Lp ℝ 2 (edp079P4SpaceMeasure L))
    {u v : ℝ → ℝ} (hu : AbsolutelyContinuousOnInterval u 0 L)
    (hv : AbsolutelyContinuousOnInterval v 0 L)
    (huv : ∀ᵐ x, x ∈ Set.Icc 0 L → HasDerivAt u (v x) x)
    (hvz : ∀ᵐ x, x ∈ Set.Icc 0 L → HasDerivAt v (z x) x)
    (hu0 : u 0 = 0) (huL : u L = 0) (hv0 : v 0 = 0) (hvL : v L = 0) :
    ∃ (w : edp079H02CurvatureCompletion hL),
      (w : Lp ℝ 2 (edp079P4SpaceMeasure L)) = z ∧
      edp079H02CurvatureCompletionToValueLp hL w =
        edp079H02ContinuousMapToValueLp hL
          ⟨fun x => u x, (by
            have hc : ContinuousOn u (Set.Icc 0 L) := by
              simpa [Set.uIcc_of_le hL.le] using hu.continuousOn
            exact hc.domRestrict)⟩ := by
  let w : edp079H02CurvatureCompletion hL :=
    ⟨z, edp079P9_clamped_AC_curvature_mem_completion hL z hu hv huv hvz hu0 huL hv0 hvL⟩
  have huc : ContinuousOn u (Set.Icc 0 L) := by
    simpa [Set.uIcc_of_le hL.le] using hu.continuousOn
  have hvc : ContinuousOn v (Set.Icc 0 L) := by
    simpa [Set.uIcc_of_le hL.le] using hv.continuousOn
  let um : ContinuousMap (Set.Icc (0 : ℝ) L) ℝ := ⟨fun x => u x, huc.domRestrict⟩
  let vm : ContinuousMap (Set.Icc (0 : ℝ) L) ℝ := ⟨fun x => v x, hvc.domRestrict⟩
  have hpv (x : Set.Icc (0 : ℝ) L) : vm x = ∫ y in (0 : ℝ)..x.1, z y := by
    have hsub : Set.uIcc (0 : ℝ) x.1 ⊆ Set.uIcc (0 : ℝ) L := by
      simp only [Set.uIcc_of_le x.2.1, Set.uIcc_of_le hL.le]
      exact Set.Icc_subset_Icc le_rfl x.2.2
    have hFTC := (hv.mono hsub).integral_deriv_eq_sub
    have heq : (∫ y in (0 : ℝ)..x.1, z y) =
        ∫ y in (0 : ℝ)..x.1, deriv v y := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hvz] with y hy hyx
      have hmem : y ∈ Set.Icc (0 : ℝ) L := by
        have := hsub (Set.uIoc_subset_uIcc hyx)
        simpa [Set.uIcc_of_le hL.le] using this
      exact (hy hmem).deriv.symm
    change v x = _
    rw [heq, hFTC, hv0, sub_zero]
  have hpu (x : Set.Icc (0 : ℝ) L) :
      um x = ∫ y in (0 : ℝ)..x.1, (edp079H02ExtendContinuousMap hL vm) y := by
    have hsub : Set.uIcc (0 : ℝ) x.1 ⊆ Set.uIcc (0 : ℝ) L := by
      simp only [Set.uIcc_of_le x.2.1, Set.uIcc_of_le hL.le]
      exact Set.Icc_subset_Icc le_rfl x.2.2
    have hFTC := (hu.mono hsub).integral_deriv_eq_sub
    have heq : (∫ y in (0 : ℝ)..x.1, (edp079H02ExtendContinuousMap hL vm) y) =
        ∫ y in (0 : ℝ)..x.1, deriv u y := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [huv] with y hy hyx
      have hmem : y ∈ Set.Icc (0 : ℝ) L := by
        have := hsub (Set.uIoc_subset_uIcc hyx)
        simpa [Set.uIcc_of_le hL.le] using this
      change v (Set.projIcc 0 L hL.le y) = _
      rw [Set.projIcc_of_mem hL.le hmem]
      exact (hy hmem).deriv.symm
    change u x = _
    rw [heq, hFTC, hu0, sub_zero]
  refine ⟨w, rfl, ?_⟩
  exact edp079H02_curvatureCompletionToValueLp_eq_of_primitives hL w um vm hpv hpu

/-- Every completed curvature has clamped absolutely continuous displacement
and slope representatives with the prescribed derivatives almost everywhere. -/
theorem edp079P9_completion_has_clamped_AC_primitives
    {L : ℝ} (hL : 0 < L) (z : edp079H02CurvatureCompletion hL) :
    ∃ u v : ContinuousMap (Set.Icc (0 : ℝ) L) ℝ,
      edp079H02CurvatureCompletionToValueLp hL z =
        edp079H02ContinuousMapToValueLp hL u ∧
      AbsolutelyContinuousOnInterval (edp079H02ExtendContinuousMap hL u) 0 L ∧
      AbsolutelyContinuousOnInterval (edp079H02ExtendContinuousMap hL v) 0 L ∧
      u ⟨0, le_rfl, hL.le⟩ = 0 ∧ u ⟨L, hL.le, le_rfl⟩ = 0 ∧
      v ⟨0, le_rfl, hL.le⟩ = 0 ∧ v ⟨L, hL.le, le_rfl⟩ = 0 ∧
      (∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L →
        HasDerivAt (edp079H02ExtendContinuousMap hL u)
          (edp079H02ExtendContinuousMap hL v x) x) ∧
      (∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L →
        HasDerivAt (edp079H02ExtendContinuousMap hL v)
          ((z : Lp ℝ 2 (edp079P4SpaceMeasure L)) x) x) := by
  obtain ⟨φseq, u, v, hcurv, hu, hv, hu₀, huL, hv₀, hvL,
      hderiv, hprimitive, hvaluePrimitive⟩ :=
    edp079H02_curvatureCompletion_has_clamped_representatives hL z
  have hJ := edp079H02_curvatureCompletionToValueLp_eq_of_primitives
    hL z u v hprimitive hvaluePrimitive
  let zfun : ℝ → ℝ := fun x => (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) x
  have hzMem : MemLp zfun 2 (edp079P4SpaceMeasure L) := Lp.memLp _
  have hzIntegrable : Integrable zfun (edp079P4SpaceMeasure L) := by
    rw [← memLp_one_iff_integrable]
    exact hzMem.mono_exponent (by norm_num)
  have hzInterval : IntervalIntegrable zfun volume 0 L := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).2
    exact hzIntegrable
  let uExt := edp079H02ExtendContinuousMap hL u
  let vExt := edp079H02ExtendContinuousMap hL v
  let primv : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, zfun y
  let primu : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, vExt y
  have hpv : AbsolutelyContinuousOnInterval primv 0 L :=
    hzInterval.absolutelyContinuousOnInterval_intervalIntegral
      (c := 0) (by simp [Set.uIcc_of_le hL.le]; exact hL.le)
  have hpu : AbsolutelyContinuousOnInterval primu 0 L :=
    vExt.continuous.intervalIntegrable 0 L |>.absolutelyContinuousOnInterval_intervalIntegral
      (c := 0) (by simp [Set.uIcc_of_le hL.le]; exact hL.le)
  have hpvEq : Set.EqOn primv vExt (Set.uIcc (0 : ℝ) L) := by
    intro x hx
    have hx' : x ∈ Set.Icc (0 : ℝ) L := by simpa [Set.uIcc_of_le hL.le] using hx
    change (∫ y in (0 : ℝ)..x, zfun y) = v (Set.projIcc 0 L hL.le x)
    rw [Set.projIcc_of_mem hL.le hx']
    exact (hprimitive ⟨x, hx'⟩).symm
  have hpuEq : Set.EqOn primu uExt (Set.uIcc (0 : ℝ) L) := by
    intro x hx
    have hx' : x ∈ Set.Icc (0 : ℝ) L := by simpa [Set.uIcc_of_le hL.le] using hx
    change (∫ y in (0 : ℝ)..x, vExt y) = u (Set.projIcc 0 L hL.le x)
    rw [Set.projIcc_of_mem hL.le hx']
    exact (hvaluePrimitive ⟨x, hx'⟩).symm
  refine ⟨u, v, hJ, hpu.congr hpuEq, hpv.congr hpvEq, hu₀, huL, hv₀, hvL, ?_, ?_⟩
  · filter_upwards [volume.ae_ne (0 : ℝ), volume.ae_ne L] with x hx0 hxL hxIcc
    exact hderiv x ⟨lt_of_le_of_ne hxIcc.1 (Ne.symm hx0), lt_of_le_of_ne hxIcc.2 hxL⟩
  · filter_upwards [hzInterval.ae_hasDerivAt_integral, volume.ae_ne (0 : ℝ),
      volume.ae_ne L] with x hdiff hx0 hxL hxIcc
    have hi : x ∈ Set.Ioo (0 : ℝ) L :=
      ⟨lt_of_le_of_ne hxIcc.1 (Ne.symm hx0), lt_of_le_of_ne hxIcc.2 hxL⟩
    have hxU : x ∈ Set.uIcc (0 : ℝ) L := by
      simpa only [Set.uIcc_of_le hL.le] using hxIcc
    have hbase : HasDerivAt primv (zfun x) x := by
      simpa [primv] using hdiff hxU 0 (by simp [hL.le])
    have heq : vExt =ᶠ[𝓝 x] primv := by
      filter_upwards [Ioo_mem_nhds hi.1 hi.2] with y hy
      exact (hpvEq (by simpa [Set.uIcc_of_le hL.le] using
        (show y ∈ Set.Icc (0 : ℝ) L from ⟨hy.1.le, hy.2.le⟩))).symm
    exact hbase.congr_of_eventuallyEq heq

/-- A weak second derivative with continuous forcing is the double
primitive of that forcing plus an affine function, almost everywhere. -/
theorem edp079P9_weak_second_derivative_is_primitive {L : ℝ} (hL : 0 < L)
    {z : Lp ℝ 2 (edp079P4SpaceMeasure L)} {g : ℝ → ℝ}
    (hg : Continuous g)
    (hweak : ∀ φ : EDP079RegularClampedTest L,
      ⟪z, edp079H02CurvatureLp hL φ⟫_ℝ =
        ∫ x in (0 : ℝ)..L, g x * φ.phi x) :
    ∃ a b : ℝ, ∀ᵐ x ∂edp079P4SpaceMeasure L,
      z x = (∫ t in (0 : ℝ)..x, ∫ s in (0 : ℝ)..t, g s) + a + b * x := by
  let g₁ : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, g t
  have hg₁ (x : ℝ) : HasDerivAt g₁ (g x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (hg.intervalIntegrable _ _) hg.aestronglyMeasurable.stronglyMeasurableAtFilter
      hg.continuousAt
  have hg₁c : Continuous g₁ :=
    (show Differentiable ℝ g₁ from fun x => (hg₁ x).differentiableAt).continuous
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
    have hp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hg₂c.continuousOn φ.phix_continuousOn
      (fun x _ => hg₂ x) (fun x _ => φ.hasDerivAt_phix x)
      (hg₁c.intervalIntegrable _ _) φ.phixx_continuousOn.intervalIntegrable
    have hp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hg₁c.continuousOn φ.phi_continuousOn
      (fun x _ => hg₁ x) (fun x _ => φ.hasDerivAt_phi x)
      (hg.intervalIntegrable _ _) φ.phix_continuousOn.intervalIntegrable
    have hpair := edp079H02_Lp_inner_eq_intervalIntegral hL
      hmem (edp079H02CurvatureMemLp hL φ)
    change ⟪hmem.toLp g₂, (edp079H02CurvatureMemLp hL φ).toLp φ.phixx⟫_ℝ =
      ∫ x in (0 : ℝ)..L, g x * φ.phi x
    rw [hpair, hp1, hp2, φ.phix_zero_right, φ.phix_zero_left,
      φ.phi_zero_right, φ.phi_zero_left]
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
  change (hmem.toLp g₂ : Lp ℝ 2 (edp079P4SpaceMeasure L)) x +
    a * (hone.toLp (fun _ : ℝ => (1 : ℝ)) :
      Lp ℝ 2 (edp079P4SpaceMeasure L)) x +
    b * (hid.toLp (fun x : ℝ => x) :
      Lp ℝ 2 (edp079P4SpaceMeasure L)) x = _
  change (hid.toLp (fun x : ℝ => x) :
    Lp ℝ 2 (edp079P4SpaceMeasure L)) x = x at hidx
  rw [hgx, h1x, hidx]
  simp [g₂, g₁]

/-- Integrating the regular curvature twice upgrades the two weak
primitives to a classical fourth-order chain on the closed interval. -/
theorem edp079P9_bootstrap_clamped_primitives {L : ℝ} (_hL : 0 < L)
    {u v g : ℝ → ℝ} {z : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    (hg : Continuous g)
    (hv : ∀ x ∈ Set.Icc (0 : ℝ) L, v x = ∫ y in (0 : ℝ)..x, z y)
    (hu : ∀ x ∈ Set.Icc (0 : ℝ) L, u x = ∫ y in (0 : ℝ)..x, v y)
    (a b : ℝ)
    (hz : ∀ᵐ x ∂edp079P4SpaceMeasure L,
      z x = (∫ t in (0 : ℝ)..x, ∫ s in (0 : ℝ)..t, g s) + a + b * x) :
    ∃ U U₁ U₂ U₃ : ℝ → ℝ,
      (∀ x ∈ Set.Icc 0 L, U x = u x ∧ U₁ x = v x) ∧
      (∀ x : ℝ, HasDerivAt U (U₁ x) x) ∧
      (∀ x : ℝ, HasDerivAt U₁ (U₂ x) x) ∧
      (∀ x : ℝ, HasDerivAt U₂ (U₃ x) x) ∧
      (∀ x : ℝ, HasDerivAt U₃ (g x) x) := by
  let g₁ : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, g t
  have hg₁ (x : ℝ) : HasDerivAt g₁ (g x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (hg.intervalIntegrable _ _) hg.aestronglyMeasurable.stronglyMeasurableAtFilter
      hg.continuousAt
  have hg₁c : Continuous g₁ :=
    (show Differentiable ℝ g₁ from fun x => (hg₁ x).differentiableAt).continuous
  let U₃ : ℝ → ℝ := fun x => g₁ x + b
  let U₂ : ℝ → ℝ := fun x => (∫ t in (0 : ℝ)..x, g₁ t) + a + b * x
  have hU₃ (x : ℝ) : HasDerivAt U₃ (g x) x := by
    simpa [U₃] using (hg₁ x).add_const b
  have hU₂ (x : ℝ) : HasDerivAt U₂ (U₃ x) x := by
    have h := (intervalIntegral.integral_hasDerivAt_right
      (hg₁c.intervalIntegrable 0 x) hg₁c.aestronglyMeasurable.stronglyMeasurableAtFilter
      hg₁c.continuousAt).add_const a |>.add ((hasDerivAt_id x).const_mul b)
    convert h using 1
    · funext t
      rfl
    · dsimp [U₃]
      ring
  have hU₂c : Continuous U₂ :=
    (show Differentiable ℝ U₂ from fun x => (hU₂ x).differentiableAt).continuous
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
  have hU₁eq (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) L) : U₁ x = v x := by
    rw [hv x hx]
    dsimp [U₁]
    rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1]
    apply integral_congr_ae
    change ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) L)), z t = U₂ t at hz
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl hx.2)) hz] with t ht
    exact ht.symm
  have hUeq (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) L) : U x = u x := by
    rw [hu x hx]
    dsimp [U]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) x := by simpa [Set.uIcc_of_le hx.1] using ht
    exact hU₁eq t ⟨ht'.1, ht'.2.trans hx.2⟩
  exact ⟨U, U₁, U₂, U₃, fun x hx => ⟨hUeq x hx, hU₁eq x hx⟩,
    hU, hU₁, hU₂, hU₃⟩

/-- Curvature modes normalized in the energy norm. -/
noncomputable def edp079P9NormalizedCurvatureMode {L : ℝ} (hL : 0 < L)
    (k : ℕ) : edp079H02CurvatureCompletion hL :=
  (Real.sqrt (clampedEigenvalue L k))⁻¹ •
    edp079H02ClampedModeCurvatureCompletion hL k

theorem edp079P9_normalizedCurvatureMode_orthonormal {L : ℝ} (hL : 0 < L) :
    Orthonormal ℝ (edp079P9NormalizedCurvatureMode hL) := by
  rw [orthonormal_iff_ite]
  intro i j
  have hinner :
      ⟪(edp079H02ClampedModeCurvatureCompletion hL i :
          Lp ℝ 2 (edp079P4SpaceMeasure L)),
        (edp079H02ClampedModeCurvatureCompletion hL j :
          Lp ℝ 2 (edp079P4SpaceMeasure L))⟫_ℝ =
        clampedEigenvalue L j * if i = j then 1 else 0 :=
    edp079H02_clampedModeCurvature_inner hL i j
  change ⟪(edp079P9NormalizedCurvatureMode hL i :
      Lp ℝ 2 (edp079P4SpaceMeasure L)),
    (edp079P9NormalizedCurvatureMode hL j :
      Lp ℝ 2 (edp079P4SpaceMeasure L))⟫_ℝ = _
  simp only [edp079P9NormalizedCurvatureMode, Submodule.coe_smul,
    real_inner_smul_left, real_inner_smul_right, hinner]
  by_cases h : i = j
  · subst j
    simp only [ite_true, mul_one]
    have hp := Real.sqrt_pos.2 (clampedEigenvalue_pos hL i)
    field_simp
    nlinarith [Real.sq_sqrt (clampedEigenvalue_pos hL i).le]
  · simp [h]

theorem edp079P9_normalizedCurvatureMode_span {L : ℝ} (hL : 0 < L) :
    Submodule.span ℝ (Set.range (edp079P9NormalizedCurvatureMode hL)) =
      edp079H02ClampedModeCurvatureCompletionSpan hL := by
  apply le_antisymm
  · apply Submodule.span_le.2
    rintro _ ⟨k, rfl⟩
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨k, rfl⟩)
  · apply Submodule.span_le.2
    rintro _ ⟨k, rfl⟩
    have hp : Real.sqrt (clampedEigenvalue L k) ≠ 0 :=
      (Real.sqrt_pos.2 (clampedEigenvalue_pos hL k)).ne'
    have hm := Submodule.smul_mem
      (Submodule.span ℝ (Set.range (edp079P9NormalizedCurvatureMode hL)))
      (Real.sqrt (clampedEigenvalue L k)) (Submodule.subset_span ⟨k, rfl⟩)
    simpa [edp079P9NormalizedCurvatureMode, smul_smul, hp] using hm

/-- A physical truncated modal sum has the same curvature coordinate as
the corresponding finite sum in the completed energy space. -/
theorem edp079P9_modalSum_curvature_coordinate {L : ℝ} (hL : 0 < L)
    {K : ℕ} (d : Fin K → ℝ) :
    edp079H02CurvatureLp hL
        (edp079P4ModalSum (edp079ConcreteBiharmonicSpectralFamily hL) d) =
      ((∑ i : Fin K, d i •
        edp079H02ClampedModeCurvatureCompletion hL i.val :
          edp079H02CurvatureCompletion hL) :
        Lp ℝ 2 (edp079P4SpaceMeasure L)) := by
  let ψ := edp079P4ModalSum (edp079ConcreteBiharmonicSpectralFamily hL) d
  have hterms : ∀ i : Fin K,
      (d i • (edp079H02ClampedModeCurvatureCompletion hL i.val :
        Lp ℝ 2 (edp079P4SpaceMeasure L)) : Lp ℝ 2 (edp079P4SpaceMeasure L)) =
        d i • edp079H02CurvatureLp hL (clampedTestMode hL i.val) := by
    intro i
    rfl
  simp only [Submodule.coe_sum, Submodule.coe_smul]
  change edp079H02CurvatureLp hL ψ =
    ∑ i : Fin K, d i • (edp079H02ClampedModeCurvatureCompletion hL i.val :
      Lp ℝ 2 (edp079P4SpaceMeasure L))
  simp_rw [hterms]
  apply Lp.ext
  have hpoint : ∀ i : Fin K, ∀ᵐ x ∂edp079P4SpaceMeasure L,
      (d i • edp079H02CurvatureLp hL (clampedTestMode hL i.val) :
        Lp ℝ 2 (edp079P4SpaceMeasure L)) x =
      d i * (clampedTestMode hL i.val).phixx x := by
    intro i
    filter_upwards [Lp.coeFn_smul (d i)
      (edp079H02CurvatureLp hL (clampedTestMode hL i.val)),
      (edp079H02CurvatureMemLp hL (clampedTestMode hL i.val)).coeFn_toLp] with x hs hc
    rw [hs]
    simpa [edp079H02CurvatureLp] using congrArg (fun y : ℝ => d i * y) hc
  filter_upwards [(edp079H02CurvatureMemLp hL ψ).coeFn_toLp,
    Lp.coeFn_finsetSum Finset.univ
      (fun i : Fin K => d i • edp079H02CurvatureLp hL (clampedTestMode hL i.val)),
    Filter.eventually_all.mpr hpoint] with x hψ hsum hpoint'
  change ((edp079H02CurvatureMemLp hL ψ).toLp ψ.phixx :
    Lp ℝ 2 (edp079P4SpaceMeasure L)) x = _
  rw [hψ, hsum]
  simp only [Finset.sum_apply, hpoint']
  rfl

/-- Density of the curvature modes supplies coefficients at every initial
cutoff, as required by the P4 spatial density definition. -/
theorem edp079P9_spatialDensity_of_curvatureSpan_dense {L : ℝ} (hL : 0 < L)
    (hdense :
      (edp079H02ClampedModeCurvatureCompletionSpan hL).topologicalClosure = ⊤) :
    EDP079P4SpatialDensity (edp079ConcreteBiharmonicSpectralFamily hL) := by
  let e := edp079P9NormalizedCurvatureMode hL
  let b : HilbertBasis ℕ ℝ (edp079H02CurvatureCompletion hL) :=
    HilbertBasis.mk (edp079P9_normalizedCurvatureMode_orthonormal hL) (by
      rw [edp079P9_normalizedCurvatureMode_span, hdense])
  have hb (k : ℕ) : b k = e k := by
    exact congrFun (HilbertBasis.coe_mk
      (edp079P9_normalizedCurvatureMode_orthonormal hL) _) k
  intro φ
  let z : edp079H02CurvatureCompletion hL :=
    edp079H02CurvatureCoreIntoCompletion hL
      ⟨edp079H02CurvatureLp hL φ, Submodule.subset_span ⟨φ, rfl⟩⟩
  let c : ℕ → ℝ := fun k =>
    b.repr z k * (Real.sqrt (clampedEigenvalue L k))⁻¹
  let d : (K : ℕ) → Fin K → ℝ := fun _ i => c i.val
  refine ⟨d, ?_⟩
  have hfinite (K : ℕ) :
      (∑ i : Fin K, d K i • edp079H02ClampedModeCurvatureCompletion hL i.val) =
        ∑ k ∈ Finset.range K, b.repr z k • b k := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [hb]
    simp [d, c, e, edp079P9NormalizedCurvatureMode, smul_smul]
  have henergy :
      Tendsto (fun K : ℕ =>
        ∑ i : Fin K, d K i • edp079H02ClampedModeCurvatureCompletion hL i.val)
        atTop (𝓝 z) := by
    simpa only [hfinite] using (b.hasSum_repr z).tendsto_sum_nat
  have hlp : Tendsto (fun K : ℕ =>
      ((∑ i : Fin K, d K i •
        edp079H02ClampedModeCurvatureCompletion hL i.val :
          edp079H02CurvatureCompletion hL) :
            Lp ℝ 2 (edp079P4SpaceMeasure L))) atTop
      (𝓝 (edp079H02CurvatureLp hL φ)) := by
    have h := continuous_subtype_val.continuousAt.tendsto.comp henergy
    change Tendsto (fun K : ℕ =>
      ((∑ i : Fin K, d K i •
        edp079H02ClampedModeCurvatureCompletion hL i.val :
          edp079H02CurvatureCompletion hL) :
            Lp ℝ 2 (edp079P4SpaceMeasure L))) atTop
      (𝓝 (edp079H02CurvatureLp hL φ)) at h
    exact h
  have hdist := (tendsto_iff_dist_tendsto_zero.mp hlp).pow 2
  simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0),
    ← edp079P9_modalSum_curvature_coordinate hL,
    edp079H02_curvature_distance_sq_eq hL, edp079P4TestSqError] using hdist

/-- Every nonzero Green eigenvector already has a continuous, clamped
representative whose classical interior derivative is continuous. -/
theorem edp079P9_green_eigenvector_has_C1_representative {L μ : ℝ}
    (hL : 0 < L) {f : Lp ℝ 2 (edp079P4SpaceMeasure L)} (hf : f ≠ 0)
    (heig : edp079H02SpatialGreenOperator hL f = μ • f) :
    0 < μ ∧ ∃ (u v : ℝ → ℝ) (huLp : MemLp u 2 (edp079P4SpaceMeasure L)),
      Continuous u ∧ Continuous v ∧ huLp.toLp u = f ∧
      u 0 = 0 ∧ u L = 0 ∧ v 0 = 0 ∧ v L = 0 ∧
      ∀ x ∈ Set.Ioo 0 L, HasDerivAt u (v x) x := by
  have hμeig : Module.End.HasEigenvalue
      (edp079H02SpatialGreenOperator hL : Module.End ℝ
        (Lp ℝ 2 (edp079P4SpaceMeasure L))) μ := by
    apply Module.End.hasEigenvalue_of_hasEigenvector
    exact Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr heig, hf⟩
  have hμ := edp079H02_spatialGreenOperator_eigenvalue_pos hL hμeig
  refine ⟨hμ, ?_⟩
  obtain ⟨u, v, hgreen, ⟨hu0, huL, hv0, hvL⟩, hderiv, _, _, _⟩ :=
    edp079H02_spatialGreenOperator_eigenvector_has_weak_representative hL heig
  let U := edp079H02ExtendContinuousMap hL u
  let V := edp079H02ExtendContinuousMap hL v
  have hU : MemLp U 2 (edp079P4SpaceMeasure L) :=
    edp079P4_interval_memLp U.continuous.continuousOn 2
  let projection : ContinuousMap ℝ (Set.Icc (0 : ℝ) L) :=
    ⟨Set.projIcc 0 L hL.le, continuous_projIcc⟩
  let bcf : ℝ →ᵇ ℝ := (BoundedContinuousFunction.mkOfCompact u).compContinuous projection
  have hmap : hU.toLp U = edp079H02ContinuousMapToValueLp hL u := by
    change hU.toLp U =
      BoundedContinuousFunction.toLp (E := ℝ) (2 : ENNReal)
        (edp079P4SpaceMeasure L) ℝ bcf
    apply Lp.ext
    filter_upwards [hU.coeFn_toLp,
      BoundedContinuousFunction.coeFn_toLp (E := ℝ) (2 : ENNReal)
        (edp079P4SpaceMeasure L) ℝ bcf] with x hx hy
    rw [hx, hy]
    rfl
  refine ⟨μ⁻¹ • (U : ℝ → ℝ), μ⁻¹ • (V : ℝ → ℝ), hU.const_smul μ⁻¹,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact U.continuous.const_smul μ⁻¹
  · exact V.continuous.const_smul μ⁻¹
  · rw [MemLp.toLp_const_smul μ⁻¹ hU, hmap, ← hgreen, heig, smul_smul,
      inv_mul_cancel₀ hμ.ne', one_smul]
  · change μ⁻¹ * u (Set.projIcc 0 L hL.le 0) = 0
    rw [Set.projIcc_of_mem hL.le ⟨le_rfl, hL.le⟩, hu0, mul_zero]
  · change μ⁻¹ * u (Set.projIcc 0 L hL.le L) = 0
    rw [Set.projIcc_of_mem hL.le ⟨hL.le, le_rfl⟩, huL, mul_zero]
  · change μ⁻¹ * v (Set.projIcc 0 L hL.le 0) = 0
    rw [Set.projIcc_of_mem hL.le ⟨le_rfl, hL.le⟩, hv0, mul_zero]
  · change μ⁻¹ * v (Set.projIcc 0 L hL.le L) = 0
    rw [Set.projIcc_of_mem hL.le ⟨hL.le, le_rfl⟩, hvL, mul_zero]
  · intro x hx
    exact (hderiv x hx).const_mul μ⁻¹

/-- A nonzero spatial `L²` class with a classical clamped biharmonic
representative is a scalar multiple of an explicitly enumerated mode. -/
theorem edp079P9_classical_representative_eq_mode {L β : ℝ}
    (hL : 0 < L) (hβ : 0 < β)
    {f : Lp ℝ 2 (edp079P4SpaceMeasure L)} (hf : f ≠ 0)
    {u u₁ u₂ u₃ : ℝ → ℝ}
    (huLp : MemLp u 2 (edp079P4SpaceMeasure L))
    (hrep : huLp.toLp u = f)
    (h₀ : ∀ x ∈ Set.Icc 0 L, HasDerivAt u (u₁ x) x)
    (h₁ : ∀ x ∈ Set.Icc 0 L, HasDerivAt u₁ (u₂ x) x)
    (h₂ : ∀ x ∈ Set.Icc 0 L, HasDerivAt u₂ (u₃ x) x)
    (h₃ : ∀ x ∈ Set.Icc 0 L, HasDerivAt u₃ (β ^ 4 * u x) x)
    (hu0 : u 0 = 0) (hu₁0 : u₁ 0 = 0) (huL : u L = 0) (hu₁L : u₁ L = 0) :
    ∃ k : ℕ, ∃ c : ℝ, β = clampedBeta L k ∧
      f = c • edp079H02ValueLp hL (clampedTestMode hL k) := by
  have hnonzero : ∃ x ∈ Set.Icc (0 : ℝ) L, u x ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hf
    rw [← hrep]
    apply Lp.ext
    filter_upwards [huLp.coeFn_toLp, Lp.coeFn_zero ℝ (2 : ENNReal)
      (edp079P4SpaceMeasure L), ae_restrict_mem measurableSet_Icc] with x hx hz hxIcc
    rw [hx, hz]
    exact hn x hxIcc
  obtain ⟨k, A, hβk, hu⟩ :=
    edp079P9_classical_clamped_classification hL hβ h₀ h₁ h₂ h₃
      hu0 hu₁0 huL hu₁L hnonzero
  have hscale : clampedNormScale L k ≠ 0 := by
    simp [clampedNormScale, (Real.sqrt_pos.2 (clampedRawNormSq_pos hL k)).ne']
  refine ⟨k, A / clampedNormScale L k, hβk, ?_⟩
  rw [← hrep]
  apply Lp.ext
  filter_upwards [huLp.coeFn_toLp,
    (edp079H02ValueMemLp hL (clampedTestMode hL k)).coeFn_toLp,
    Lp.coeFn_smul (A / clampedNormScale L k)
      (edp079H02ValueLp hL (clampedTestMode hL k)),
    ae_restrict_mem measurableSet_Icc] with x hx hmode hsmul hxIcc
  rw [hx, hsmul]
  simp only [Pi.smul_apply, smul_eq_mul]
  change u x = (A / clampedNormScale L k) *
    ((edp079H02ValueMemLp hL (clampedTestMode hL k)).toLp
      (clampedTestMode hL k).phi : ℝ → ℝ) x
  rw [hmode, hu x hxIcc]
  change A * clampedRawPhi L k x =
    (A / clampedNormScale L k) * (clampedNormScale L k * clampedRawPhi L k x)
  field_simp

/-- Once a Green eigenvector has a classical clamped representative, both
its eigenfunction and its eigenvalue belong to the explicit enumeration. -/
theorem edp079P9_classical_green_eigenvector_classification {L β μ : ℝ}
    (hL : 0 < L) (hβ : 0 < β)
    {f : Lp ℝ 2 (edp079P4SpaceMeasure L)} (hf : f ≠ 0)
    (heig : edp079H02SpatialGreenOperator hL f = μ • f)
    {u u₁ u₂ u₃ : ℝ → ℝ}
    (huLp : MemLp u 2 (edp079P4SpaceMeasure L))
    (hrep : huLp.toLp u = f)
    (h₀ : ∀ x ∈ Set.Icc 0 L, HasDerivAt u (u₁ x) x)
    (h₁ : ∀ x ∈ Set.Icc 0 L, HasDerivAt u₁ (u₂ x) x)
    (h₂ : ∀ x ∈ Set.Icc 0 L, HasDerivAt u₂ (u₃ x) x)
    (h₃ : ∀ x ∈ Set.Icc 0 L, HasDerivAt u₃ (β ^ 4 * u x) x)
    (hu0 : u 0 = 0) (hu₁0 : u₁ 0 = 0) (huL : u L = 0) (hu₁L : u₁ L = 0) :
    ∃ k : ℕ, ∃ c : ℝ, β = clampedBeta L k ∧
      f = c • edp079H02ValueLp hL (clampedTestMode hL k) ∧
      μ = (clampedEigenvalue L k)⁻¹ := by
  obtain ⟨k, c, hβk, hmode⟩ :=
    edp079P9_classical_representative_eq_mode hL hβ hf huLp hrep
      h₀ h₁ h₂ h₃ hu0 hu₁0 huL hu₁L
  refine ⟨k, c, hβk, hmode, ?_⟩
  apply smul_left_injective ℝ hf
  calc
    μ • f = edp079H02SpatialGreenOperator hL f := heig.symm
    _ = (clampedEigenvalue L k)⁻¹ • f := by
      rw [hmode, map_smul,
        edp079H02_spatialGreenOperator_clampedMode_eigenvector]
      rw [smul_smul, smul_smul, mul_comm]

/-- The remaining weak-to-classical regularity obligation for Green
eigenvectors. It is not assumed to follow from the weak formulation. -/
def EDP079P9GreenEigenvectorClassicalRegularity {L : ℝ} (hL : 0 < L) : Prop :=
  ∀ (μ : ℝ) (f : Lp ℝ 2 (edp079P4SpaceMeasure L)),
    f ≠ 0 → edp079H02SpatialGreenOperator hL f = μ • f →
      ∃ (β : ℝ) (u u₁ u₂ u₃ : ℝ → ℝ)
        (huLp : MemLp u 2 (edp079P4SpaceMeasure L)),
        0 < β ∧ huLp.toLp u = f ∧
        (∀ x ∈ Set.Icc 0 L, HasDerivAt u (u₁ x) x) ∧
        (∀ x ∈ Set.Icc 0 L, HasDerivAt u₁ (u₂ x) x) ∧
        (∀ x ∈ Set.Icc 0 L, HasDerivAt u₂ (u₃ x) x) ∧
        (∀ x ∈ Set.Icc 0 L, HasDerivAt u₃ (β ^ 4 * u x) x) ∧
        u 0 = 0 ∧ u₁ 0 = 0 ∧ u L = 0 ∧ u₁ L = 0

/-- The weak curvature of a Green eigenvector has a continuous forcing
equal to the scaled continuous Green representative. -/
theorem edp079P9_green_eigenvector_curvature_primitive {L μ : ℝ} (hL : 0 < L)
    {f : Lp ℝ 2 (edp079P4SpaceMeasure L)} (hf : f ≠ 0)
    (heig : edp079H02SpatialGreenOperator hL f = μ • f) :
    0 < μ ∧ ∃ u v : ContinuousMap (Set.Icc (0 : ℝ) L) ℝ,
      edp079H02SpatialGreenOperator hL f = edp079H02ContinuousMapToValueLp hL u ∧
      u ⟨0, le_rfl, hL.le⟩ = 0 ∧ u ⟨L, hL.le, le_rfl⟩ = 0 ∧
      v ⟨0, le_rfl, hL.le⟩ = 0 ∧ v ⟨L, hL.le, le_rfl⟩ = 0 ∧
      (∀ x : Set.Icc (0 : ℝ) L,
        v x = ∫ y in (0 : ℝ)..x.1,
          ((edp079H02CurvatureCompletionToValueLp hL).adjoint f :
            Lp ℝ 2 (edp079P4SpaceMeasure L)) y) ∧
      (∀ x : Set.Icc (0 : ℝ) L,
        u x = ∫ y in (0 : ℝ)..x.1, edp079H02ExtendContinuousMap hL v y) ∧
      ∃ a b : ℝ, ∀ᵐ x ∂edp079P4SpaceMeasure L,
        ((edp079H02CurvatureCompletionToValueLp hL).adjoint f :
            Lp ℝ 2 (edp079P4SpaceMeasure L)) x =
          (∫ t in (0 : ℝ)..x, ∫ s in (0 : ℝ)..t,
            μ⁻¹ * edp079H02ExtendContinuousMap hL u s) + a + b * x := by
  have hμeig : Module.End.HasEigenvalue
      (edp079H02SpatialGreenOperator hL : Module.End ℝ
        (Lp ℝ 2 (edp079P4SpaceMeasure L))) μ := by
    apply Module.End.hasEigenvalue_of_hasEigenvector
    exact Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr heig, hf⟩
  have hμ := edp079H02_spatialGreenOperator_eigenvalue_pos hL hμeig
  obtain ⟨u, v, hgreen, ⟨hu0, huL, hv0, hvL⟩, _, hv, hu, _⟩ :=
    edp079H02_spatialGreenOperator_eigenvector_has_weak_representative hL heig
  let U := edp079H02ExtendContinuousMap hL u
  have hU : MemLp U 2 (edp079P4SpaceMeasure L) :=
    edp079P4_interval_memLp U.continuous.continuousOn 2
  let projection : ContinuousMap ℝ (Set.Icc (0 : ℝ) L) :=
    ⟨Set.projIcc 0 L hL.le, continuous_projIcc⟩
  let bcf : ℝ →ᵇ ℝ := (BoundedContinuousFunction.mkOfCompact u).compContinuous projection
  have hmap : hU.toLp U = edp079H02ContinuousMapToValueLp hL u := by
    change hU.toLp U =
      BoundedContinuousFunction.toLp (E := ℝ) (2 : ENNReal)
        (edp079P4SpaceMeasure L) ℝ bcf
    apply Lp.ext
    filter_upwards [hU.coeFn_toLp,
      BoundedContinuousFunction.coeFn_toLp (E := ℝ) (2 : ENNReal)
        (edp079P4SpaceMeasure L) ℝ bcf] with x hx hy
    rw [hx, hy]
    rfl
  let g : ℝ → ℝ := fun x => μ⁻¹ * U x
  have hg : Continuous g := U.continuous.const_mul μ⁻¹
  have hweak (φ : EDP079RegularClampedTest L) :
      ⟪((edp079H02CurvatureCompletionToValueLp hL).adjoint f :
          Lp ℝ 2 (edp079P4SpaceMeasure L)), edp079H02CurvatureLp hL φ⟫_ℝ =
        ∫ x in (0 : ℝ)..L, g x * φ.phi x := by
    have hw := edp079H02_spatialGreenOperator_eigenvector_weak_form hL heig φ
    change μ * ⟪((edp079H02CurvatureCompletionToValueLp hL).adjoint f :
        Lp ℝ 2 (edp079P4SpaceMeasure L)), edp079H02CurvatureLp hL φ⟫_ℝ =
      ⟪edp079H02SpatialGreenOperator hL f, edp079H02ValueLp hL φ⟫_ℝ at hw
    have hpair := edp079H02_Lp_inner_eq_intervalIntegral hL hU
      (edp079H02ValueMemLp hL φ)
    change ⟪hU.toLp U, edp079H02ValueLp hL φ⟫_ℝ =
      ∫ x in (0 : ℝ)..L, U x * φ.phi x at hpair
    rw [hgreen, ← hmap, hpair] at hw
    calc
      _ = μ⁻¹ * (μ * ⟪((edp079H02CurvatureCompletionToValueLp hL).adjoint f :
            Lp ℝ 2 (edp079P4SpaceMeasure L)), edp079H02CurvatureLp hL φ⟫_ℝ) := by
        rw [← mul_assoc, inv_mul_cancel₀ hμ.ne', one_mul]
      _ = μ⁻¹ * (∫ x in (0 : ℝ)..L, U x * φ.phi x) := by rw [hw]
      _ = _ := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro x _
        dsimp [g]
        ring
  obtain ⟨a, b, hab⟩ := edp079P9_weak_second_derivative_is_primitive hL hg hweak
  exact ⟨hμ, u, v, hgreen, hu0, huL, hv0, hvL, hv, hu, a, b, hab⟩

/-- Every nonzero Green eigenvector has a classical clamped biharmonic
representative, without a separate regularity assumption. -/
theorem edp079P9_greenEigenvectorClassicalRegularity {L : ℝ} (hL : 0 < L) :
    EDP079P9GreenEigenvectorClassicalRegularity hL := by
  intro μ f hf heig
  obtain ⟨hμ, u, v, hgreen, hu0, huL, hv0, hvL, hv, hu, a, b, hab⟩ :=
    edp079P9_green_eigenvector_curvature_primitive hL hf heig
  let U := edp079H02ExtendContinuousMap hL u
  let V := edp079H02ExtendContinuousMap hL v
  let g : ℝ → ℝ := fun x => μ⁻¹ * U x
  have hg : Continuous g := U.continuous.const_mul μ⁻¹
  have hv' (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) L) :
      V x = ∫ y in (0 : ℝ)..x,
        ((edp079H02CurvatureCompletionToValueLp hL).adjoint f :
          Lp ℝ 2 (edp079P4SpaceMeasure L)) y := by
    change v (Set.projIcc 0 L hL.le x) = _
    rw [Set.projIcc_of_mem hL.le hx]
    exact hv ⟨x, hx⟩
  have hu' (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) L) :
      U x = ∫ y in (0 : ℝ)..x, V y := by
    change u (Set.projIcc 0 L hL.le x) = _
    rw [Set.projIcc_of_mem hL.le hx]
    exact hu ⟨x, hx⟩
  obtain ⟨U₀, U₁, U₂, U₃, hcompare, h₀, h₁, h₂, h₃⟩ :=
    edp079P9_bootstrap_clamped_primitives hL hg hv' hu' a b hab
  have hU₀c : Continuous U₀ :=
    (show Differentiable ℝ U₀ from fun x => (h₀ x).differentiableAt).continuous
  have hU₀mem : MemLp U₀ 2 (edp079P4SpaceMeasure L) :=
    edp079P4_interval_memLp hU₀c.continuousOn 2
  let projection : ContinuousMap ℝ (Set.Icc (0 : ℝ) L) :=
    ⟨Set.projIcc 0 L hL.le, continuous_projIcc⟩
  let bcf : ℝ →ᵇ ℝ := (BoundedContinuousFunction.mkOfCompact u).compContinuous projection
  have hU₀green : hU₀mem.toLp U₀ = edp079H02SpatialGreenOperator hL f := by
    rw [hgreen]
    change hU₀mem.toLp U₀ =
      BoundedContinuousFunction.toLp (E := ℝ) (2 : ENNReal)
        (edp079P4SpaceMeasure L) ℝ bcf
    apply Lp.ext
    filter_upwards [hU₀mem.coeFn_toLp,
      BoundedContinuousFunction.coeFn_toLp (E := ℝ) (2 : ENNReal)
        (edp079P4SpaceMeasure L) ℝ bcf,
      ae_restrict_mem measurableSet_Icc] with x hx hy hxIcc
    rw [hx, hy, (hcompare x hxIcc).1]
    change U x = u (Set.projIcc 0 L hL.le x)
    rfl
  let β := Real.sqrt (Real.sqrt μ⁻¹)
  have hβ : 0 < β := Real.sqrt_pos.2 (Real.sqrt_pos.2 (inv_pos.mpr hμ))
  have hβpow : β ^ 4 = μ⁻¹ := by
    calc
      β ^ 4 = (β ^ 2) ^ 2 := by ring
      _ = (Real.sqrt μ⁻¹) ^ 2 := by
        rw [show β ^ 2 = Real.sqrt μ⁻¹ from
          Real.sq_sqrt (Real.sqrt_nonneg _)]
      _ = μ⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hμ.le)
  have hU₀0 : U₀ 0 = 0 := by
    rw [(hcompare 0 ⟨le_rfl, hL.le⟩).1]
    change u (Set.projIcc 0 L hL.le 0) = 0
    rw [Set.projIcc_of_mem hL.le ⟨le_rfl, hL.le⟩, hu0]
  have hU₀L : U₀ L = 0 := by
    rw [(hcompare L ⟨hL.le, le_rfl⟩).1]
    change u (Set.projIcc 0 L hL.le L) = 0
    rw [Set.projIcc_of_mem hL.le ⟨hL.le, le_rfl⟩, huL]
  have hU₁0 : U₁ 0 = 0 := by
    rw [(hcompare 0 ⟨le_rfl, hL.le⟩).2]
    change v (Set.projIcc 0 L hL.le 0) = 0
    rw [Set.projIcc_of_mem hL.le ⟨le_rfl, hL.le⟩, hv0]
  have hU₁L : U₁ L = 0 := by
    rw [(hcompare L ⟨hL.le, le_rfl⟩).2]
    change v (Set.projIcc 0 L hL.le L) = 0
    rw [Set.projIcc_of_mem hL.le ⟨hL.le, le_rfl⟩, hvL]
  refine ⟨β, μ⁻¹ • U₀, μ⁻¹ • U₁, μ⁻¹ • U₂, μ⁻¹ • U₃,
    hU₀mem.const_smul μ⁻¹, hβ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [MemLp.toLp_const_smul μ⁻¹ hU₀mem, hU₀green, heig, smul_smul,
      inv_mul_cancel₀ hμ.ne', one_smul]
  · intro x _
    exact (h₀ x).const_mul μ⁻¹
  · intro x _
    exact (h₁ x).const_mul μ⁻¹
  · intro x _
    exact (h₂ x).const_mul μ⁻¹
  · intro x hx
    have h := (h₃ x).const_mul μ⁻¹
    convert h using 1
    dsimp [g]
    rw [hβpow, (hcompare x hx).1]
  · simp [hU₀0]
  · simp [hU₁0]
  · simp [hU₀L]
  · simp [hU₁L]

/-- Conditional exhaustion of the Green operator's eigenvalues. -/
theorem edp079P9_green_eigenvalues_of_classical_regularity {L : ℝ} (hL : 0 < L)
    (hreg : EDP079P9GreenEigenvectorClassicalRegularity hL) (μ : ℝ) :
    Module.End.HasEigenvalue
        (edp079H02SpatialGreenOperator hL : Module.End ℝ
          (Lp ℝ 2 (edp079P4SpaceMeasure L))) μ ↔
      ∃ k : ℕ, μ = (clampedEigenvalue L k)⁻¹ := by
  constructor
  · intro hμ
    obtain ⟨f, hf⟩ := hμ.exists_hasEigenvector
    obtain ⟨hmem, hfne⟩ := Module.End.hasEigenvector_iff.mp hf
    have heig := Module.End.mem_eigenspace_iff.mp hmem
    obtain ⟨β, u, u₁, u₂, u₃, huLp, hβ, hrep, h₀, h₁, h₂, h₃,
      hu0, hu₁0, huL, hu₁L⟩ := hreg μ f hfne heig
    obtain ⟨k, _, _, _, hvalue⟩ :=
      edp079P9_classical_green_eigenvector_classification hL hβ hfne heig
        huLp hrep h₀ h₁ h₂ h₃ hu0 hu₁0 huL hu₁L
    exact ⟨k, hvalue⟩
  · rintro ⟨k, rfl⟩
    exact edp079H02_spatialGreenOperator_clampedMode_hasEigenvalue hL k

/-- Classical regularity of Green eigenvectors implies completeness of the
explicit displacement modes and of their energy coordinates. -/
theorem edp079P9_modal_density_of_classical_regularity {L : ℝ} (hL : 0 < L)
    (hreg : EDP079P9GreenEigenvectorClassicalRegularity hL) :
    (edp079H02ClampedModeValueSpan hL).topologicalClosure = ⊤ ∧
    (edp079H02ClampedModeCurvatureCompletionSpan hL).topologicalClosure = ⊤ := by
  have hvalue : (edp079H02ClampedModeValueSpan hL).topologicalClosure = ⊤ := by
    apply edp079H02_clampedValueSpan_dense_of_eigenvector_classification hL
    intro μ f heig
    by_cases hf : f = 0
    · rw [hf]
      exact Submodule.zero_mem _
    · obtain ⟨β, u, u₁, u₂, u₃, huLp, hβ, hrep, h₀, h₁, h₂, h₃,
        hu0, hu₁0, huL, hu₁L⟩ := hreg μ f hf heig
      obtain ⟨k, c, _, hmode⟩ :=
        edp079P9_classical_representative_eq_mode hL hβ hf huLp hrep
          h₀ h₁ h₂ h₃ hu0 hu₁0 huL hu₁L
      rw [hmode]
      apply Submodule.smul_mem
      apply (edp079H02ClampedModeValueSpan hL).le_topologicalClosure
      exact Submodule.subset_span ⟨k, rfl⟩
  exact ⟨hvalue, edp079H02_clampedCurvatureCompletionSpan_dense_of_valueSpan_dense
    hL hvalue⟩

/-- Weak-to-classical regularity is sufficient to discharge the concrete
P4 spatial-density premise. -/
theorem edp079P9_spatialDensity_of_classical_regularity {L : ℝ} (hL : 0 < L)
    (hreg : EDP079P9GreenEigenvectorClassicalRegularity hL) :
    EDP079P4SpatialDensity (edp079ConcreteBiharmonicSpectralFamily hL) :=
  edp079P9_spatialDensity_of_curvatureSpan_dense hL
    (edp079P9_modal_density_of_classical_regularity hL hreg).2

/-- Every nonzero Green eigenvector is a multiple of an explicit clamped
mode, and its eigenvalue is the corresponding reciprocal biharmonic value. -/
theorem edp079P9_green_eigenvector_classification {L μ : ℝ} (hL : 0 < L)
    {f : Lp ℝ 2 (edp079P4SpaceMeasure L)} (hf : f ≠ 0)
    (heig : edp079H02SpatialGreenOperator hL f = μ • f) :
    ∃ k : ℕ, ∃ c : ℝ,
      f = c • edp079H02ValueLp hL (clampedTestMode hL k) ∧
      μ = (clampedEigenvalue L k)⁻¹ := by
  obtain ⟨β, u, u₁, u₂, u₃, huLp, hβ, hrep, h₀, h₁, h₂, h₃,
    hu0, hu₁0, huL, hu₁L⟩ :=
    edp079P9_greenEigenvectorClassicalRegularity hL μ f hf heig
  obtain ⟨k, c, _, hmode, hμ⟩ :=
    edp079P9_classical_green_eigenvector_classification hL hβ hf heig
      huLp hrep h₀ h₁ h₂ h₃ hu0 hu₁0 huL hu₁L
  exact ⟨k, c, hmode, hμ⟩

/-- The classical representative satisfies the biharmonic equation with
coefficient equal to the inverse Green eigenvalue. -/
theorem edp079P9_green_eigenvector_classical_ode {L μ : ℝ} (hL : 0 < L)
    {f : Lp ℝ 2 (edp079P4SpaceMeasure L)} (hf : f ≠ 0)
    (heig : edp079H02SpatialGreenOperator hL f = μ • f) :
    ∃ (u u₁ u₂ u₃ : ℝ → ℝ) (huLp : MemLp u 2 (edp079P4SpaceMeasure L)),
      huLp.toLp u = f ∧
      (∀ x ∈ Set.Icc 0 L, HasDerivAt u (u₁ x) x) ∧
      (∀ x ∈ Set.Icc 0 L, HasDerivAt u₁ (u₂ x) x) ∧
      (∀ x ∈ Set.Icc 0 L, HasDerivAt u₂ (u₃ x) x) ∧
      (∀ x ∈ Set.Icc 0 L, HasDerivAt u₃ (μ⁻¹ * u x) x) ∧
      u 0 = 0 ∧ u₁ 0 = 0 ∧ u L = 0 ∧ u₁ L = 0 := by
  obtain ⟨β, u, u₁, u₂, u₃, huLp, hβ, hrep, h₀, h₁, h₂, h₃,
    hu0, hu₁0, huL, hu₁L⟩ :=
    edp079P9_greenEigenvectorClassicalRegularity hL μ f hf heig
  obtain ⟨k, _, hβk, _, hμ⟩ :=
    edp079P9_classical_green_eigenvector_classification hL hβ hf heig
      huLp hrep h₀ h₁ h₂ h₃ hu0 hu₁0 huL hu₁L
  have hpow : β ^ 4 = μ⁻¹ := by
    rw [hβk, hμ]
    simp [clampedEigenvalue]
  refine ⟨u, u₁, u₂, u₃, huLp, hrep, h₀, h₁, h₂, ?_, hu0, hu₁0, huL, hu₁L⟩
  simpa only [hpow] using h₃

/-- The explicit reciprocals exhaust the eigenvalues of the Green operator. -/
theorem edp079P9_green_eigenvalues_exhaustive {L : ℝ} (hL : 0 < L) (μ : ℝ) :
    Module.End.HasEigenvalue
        (edp079H02SpatialGreenOperator hL : Module.End ℝ
          (Lp ℝ 2 (edp079P4SpaceMeasure L))) μ ↔
      ∃ k : ℕ, μ = (clampedEigenvalue L k)⁻¹ :=
  edp079P9_green_eigenvalues_of_classical_regularity hL
    (edp079P9_greenEigenvectorClassicalRegularity hL) μ

/-- The concrete clamped modes satisfy P4 spatial density unconditionally. -/
theorem edp079P9_spatialDensity {L : ℝ} (hL : 0 < L) :
    EDP079P4SpatialDensity (edp079ConcreteBiharmonicSpectralFamily hL) :=
  edp079P9_spatialDensity_of_classical_regularity hL
    (edp079P9_greenEigenvectorClassicalRegularity hL)

theorem edp079P9_biharmonicCompleteness {L : ℝ} (hL : 0 < L) :
    EDP079BiharmonicCompletenessHypothesis hL :=
  edp079P9_spatialDensity hL

/-- P9 certification with the spatial completeness premise discharged.
The P7 realization remains an explicit input. -/
theorem edp079P9_end_to_end_without_completeness_assumption
    {T L : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ε γ ν κ c E₀ : ℝ}
    {P Vprime : ℝ → ℝ} {u₀ v₀ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (hP7 : EDP079P7SpectralRealization
      (edp079ConcreteBiharmonicSpectralFamily hL) T ρ ν γ ε κ c Vprime P
      u₀ v₀ E₀ u p w v q) :
    Nonempty (EDP079SpectralEigenGalerkinFamily L) ∧
      WeakIntegralPDEMasterTheorem ∧
      EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
        T ρ ν γ ε κ c Vprime P u₀ v₀ E₀ u p w v q :=
  edp079_p9_end_to_end_certification hL hT (edp079P9_biharmonicCompleteness hL) hP7

/-- Concrete P7 realization and weak solution from a prepared, uniformly bounded
Galerkin sequence. Spatial density is supplied by the clamped spectral theorem. -/
theorem edp079P9_spectral_realization_of_virial_smallness
    {T L : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c B K : ℝ} (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hVp : Continuous Vprime) (a : ∀ n, EDP079GalerkinTrajectory n)
    (hs : ∀ n, EDP079GalerkinTrajectorySystem
      ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily
      (a n) ρ ν γ ε κ c Vprime)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        edp079P3CurvatureField (edp079ConcreteBiharmonicSpectralFamily hL) a n (t, x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        edp079P4VelocityField (edp079ConcreteBiharmonicSpectralFamily hL) a n (t, x) ^ 2) ≤ K)
    (hsmall : 4 * |c| * L * B * edp079VirialA2Constant < ε)
    {u₀ p₀ w₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    (I : EDP079P5PreparedData (edp079ConcreteBiharmonicSpectralFamily hL)
      a u₀ p₀ w₀ u₁) :
    ∃ (s : ℕ → ℕ) (u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)),
      EDP079P4ModalLimit (edp079ConcreteBiharmonicSpectralFamily hL) a hL
        ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q ∧
      EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime u₀ u₁ u p w v q ∧
      EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
        T ρ ν γ ε κ c Vprime P u₀ u₁
        (edp079ExactTotalEnergy L ρ ε c P u₀ p₀ w₀ u₁) u p w v q ∧
      WeakIntegralPDEMasterTheorem := by
  obtain ⟨s, u, p, w, v, q, hlimit, hweak, hP7⟩ :=
    edp079_spectral_realization_of_virial_smallness
      (edp079ConcreteBiharmonicSpectralFamily hL) a hL hT hρ hν hγ hP hVp
      hs hB hK hsmall I (edp079P9_spatialDensity hL)
  exact ⟨s, u, p, w, v, q, hlimit, hweak, hP7, (edp079_master_ses_instance hP7).1⟩

/-- A single coercive Galerkin energy bound supplies both field bounds required
for P9. The Galerkin trajectories and their energy bound remain hypotheses. -/
theorem edp079P9_spectral_realization_of_energy_bound
    {T L : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c Ebound : ℝ} (hρ : 0 < ρ) (hν : 0 < ν)
    (hγ : 0 ≤ γ) (hε : 0 < ε) (hc : 0 ≤ c)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hPnonneg : ∀ y, 0 ≤ P y) (hVp : Continuous Vprime)
    (a : ∀ n, EDP079GalerkinTrajectory n)
    (hs : ∀ n, EDP079GalerkinTrajectorySystem
      ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily
      (a n) ρ ν γ ε κ c Vprime)
    (hE : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      edp079GalerkinEnergy ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily
        (a n) ρ ε c P t ≤ Ebound)
    (hsmall : 4 * |c| * L * (2 * Ebound / ε) * edp079VirialA2Constant < ε)
    {u₀ p₀ w₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    (I : EDP079P5PreparedData (edp079ConcreteBiharmonicSpectralFamily hL)
      a u₀ p₀ w₀ u₁) :
    ∃ (s : ℕ → ℕ) (u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)),
      EDP079P4ModalLimit (edp079ConcreteBiharmonicSpectralFamily hL) a hL
        ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q ∧
      EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime u₀ u₁ u p w v q ∧
      EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
        T ρ ν γ ε κ c Vprime P u₀ u₁
        (edp079ExactTotalEnergy L ρ ε c P u₀ p₀ w₀ u₁) u p w v q ∧
      WeakIntegralPDEMasterTheorem := by
  have hPc : Continuous P :=
    (show Differentiable ℝ P from fun y => (hP y).differentiableAt).continuous
  have hbounds (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :=
    edp079GalerkinEnergy_coercive_fields hL.le
      ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toEDP079IntervalIndependentGalerkinFamily
      (a n) ρ ε c Ebound P hρ hε hc hPc hPnonneg t (hE n t ht)
  have hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        edp079P3CurvatureField (edp079ConcreteBiharmonicSpectralFamily hL) a n (t, x) ^ 2)
        ≤ 2 * Ebound / ε :=
    fun n t ht => (hbounds n t ht).2
  have hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        edp079P4VelocityField (edp079ConcreteBiharmonicSpectralFamily hL) a n (t, x) ^ 2)
        ≤ 2 * Ebound / ρ :=
    fun n t ht => (hbounds n t ht).1
  exact edp079P9_spectral_realization_of_virial_smallness
    hL hT hρ hν hγ hP hVp a hs hB hK hsmall I

private theorem edp079P9_initialEnergyBound_nonneg
    {L : ℝ} (hL : 0 < L) {ρ ε c E₀ : ℝ}
    (hρ : 0 < ρ) (hε : 0 < ε) (hc : 0 ≤ c)
    {P : ℝ → ℝ} (hPc : Continuous P) (hPnonneg : ∀ y, 0 ≤ P y)
    (a : EDP079GalerkinTrajectory 0)
    (hInitial :
      edp079GalerkinEnergy ((edp079ConcreteBiharmonicSpectralFamily hL).finite 0).toGalerkinFamily
        a ρ ε c P 0 ≤ E₀) : 0 ≤ E₀ := by
  have hcoercive := (edp079GalerkinEnergy_coercive_fields hL.le
    ((edp079ConcreteBiharmonicSpectralFamily hL).finite 0).toEDP079IntervalIndependentGalerkinFamily
    a ρ ε c E₀ P hρ hε hc hPc hPnonneg 0 hInitial).1
  have hnonneg : 0 ≤ (∫ x in (0 : ℝ)..L,
      (edp079GalerkinFieldT
        ((edp079ConcreteBiharmonicSpectralFamily hL).finite 0).toGalerkinFamily
        a 0 x) ^ 2) :=
    intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)
  have hbound : 0 ≤ 2 * E₀ / ρ := hnonneg.trans hcoercive
  have hmul : 0 ≤ (2 * E₀ / ρ) * ρ := mul_nonneg hbound hρ.le
  rw [div_mul_cancel₀ _ (ne_of_gt hρ)] at hmul
  linarith

/-- Lyapunov decay turns a uniform initial-energy bound into a uniform
energy bound throughout the time interval. -/
theorem edp079P9_energy_bound_of_lyapunov
    {T L : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c α μP E₀ : ℝ} (hρ : 0 < ρ) (hν : 0 < ν)
    (hγ : 0 ≤ γ) (hε : 0 < ε) (hc : 0 ≤ c)
    (hα : 0 < α) (hμP : 0 < μP)
    (hsmall : α * max 1 (((ρ + γ) * L ^ 4 + ν * L ^ 2) / ε) < 1)
    (hsub : α * ρ + (κ ^ 2 * L ^ 2) / (2 * α * ε) < γ)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hPnonneg : ∀ y, 0 ≤ P y) (hPvirial : ∀ y, μP * P y ≤ (-Vprime y) * y)
    (hVp : Continuous Vprime) (a : ∀ n, EDP079GalerkinTrajectory n)
    (hs : ∀ n, EDP079GalerkinTrajectorySystem
      ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily
      (a n) ρ ν γ ε κ c Vprime)
    (hInitial : ∀ n,
      edp079GalerkinEnergy ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily
        (a n) ρ ε c P 0 ≤ E₀) :
    ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      edp079GalerkinEnergy ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily
        (a n) ρ ε c P t ≤
      ((1 + α * max 1 (((ρ + γ) * L ^ 4 + ν * L ^ 2) / ε)) /
        (1 - α * max 1 (((ρ + γ) * L ^ 4 + ν * L ^ 2) / ε))) * E₀ := by
  let M := max 1 (((ρ + γ) * L ^ 4 + ν * L ^ 2) / ε)
  let c₁ := 1 - α * M
  let c₂ := 1 + α * M
  let cd := min ((2 / ρ) * (γ - α * ρ - (κ ^ 2 * L ^ 2) / (2 * α * ε)))
    (min α (α * μP))
  have hPc : Continuous P :=
    (show Differentiable ℝ P from fun y => (hP y).differentiableAt).continuous
  have hE₀ : 0 ≤ E₀ :=
    edp079P9_initialEnergyBound_nonneg hL hρ hε hc hPc hPnonneg (a 0) (hInitial 0)
  have hM : 0 ≤ M := le_trans (by norm_num) (le_max_left _ _)
  have hc₁ : 0 < c₁ := by dsimp [c₁, M]; linarith
  have hc₂ : 0 < c₂ := by dsimp [c₂]; nlinarith [mul_nonneg hα.le hM]
  have hcd : 0 ≤ cd := by
    dsimp [cd]
    apply le_min
    · apply mul_nonneg (div_nonneg (by norm_num) hρ.le)
      linarith
    · exact le_min hα.le (mul_nonneg hα.le hμP.le)
  have hAcceleration : ∀ n t, t ∈ Set.Icc (0 : ℝ) T → ∀ j : Fin n,
      ContinuousOn (fun s => (a n).dAcceleration s j) (Set.Icc (t - 1) (t + 1)) := by
    intro n t _ j
    have hacc := edp079GalerkinTrajectory_acceleration_continuous_of_system
      ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toEDP079IntervalIndependentGalerkinFamily
      hL ρ ν γ ε κ c Vprime (ne_of_gt hρ) hVp (a n) (hs n)
    exact ((continuous_apply j).comp hacc).continuousOn
  have hdecay := edp079GalerkinLyapunov_uniform_energy_decay
    hL.le hT id (fun n => ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily)
    a ρ ν γ ε κ c α μP E₀ P Vprime hρ hε hγ hν.le hc hα hμP hsmall hsub hP
    hPnonneg hPvirial hVp hs hAcceleration hInitial
  change ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      edp079GalerkinEnergy ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily
        (a n) ρ ε c P t ≤ (c₂ / c₁) * E₀ * Real.exp (-(cd / c₂) * t) at hdecay
  intro n t ht
  have hexp : Real.exp (-(cd / c₂) * t) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hcd hc₂.le)) ht.1
  have hr : 0 ≤ c₂ / c₁ * E₀ := mul_nonneg (div_nonneg hc₂.le hc₁.le) hE₀
  calc
    _ ≤ (c₂ / c₁) * E₀ * Real.exp (-(cd / c₂) * t) := hdecay n t ht
    _ ≤ (c₂ / c₁) * E₀ := by nlinarith [mul_le_mul_of_nonneg_left hexp hr]

/-- P9 follows from a uniform initial-energy bound and Lyapunov's hypotheses.
The prepared Galerkin trajectories and virial smallness remain explicit. -/
theorem edp079P9_spectral_realization_of_initial_energy
    {T L : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c α μP E₀ : ℝ} (hρ : 0 < ρ) (hν : 0 < ν)
    (hγ : 0 ≤ γ) (hε : 0 < ε) (hc : 0 ≤ c)
    (hα : 0 < α) (hμP : 0 < μP)
    (hsmall : α * max 1 (((ρ + γ) * L ^ 4 + ν * L ^ 2) / ε) < 1)
    (hsub : α * ρ + (κ ^ 2 * L ^ 2) / (2 * α * ε) < γ)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hPnonneg : ∀ y, 0 ≤ P y) (hPvirial : ∀ y, μP * P y ≤ (-Vprime y) * y)
    (hVp : Continuous Vprime) (a : ∀ n, EDP079GalerkinTrajectory n)
    (hs : ∀ n, EDP079GalerkinTrajectorySystem
      ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily
      (a n) ρ ν γ ε κ c Vprime)
    (hInitial : ∀ n,
      edp079GalerkinEnergy ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily
        (a n) ρ ε c P 0 ≤ E₀)
    (hVirial : 4 * |c| * L *
      (2 * (((1 + α * max 1 (((ρ + γ) * L ^ 4 + ν * L ^ 2) / ε)) /
        (1 - α * max 1 (((ρ + γ) * L ^ 4 + ν * L ^ 2) / ε))) * E₀) / ε) *
          edp079VirialA2Constant < ε)
    {u₀ p₀ w₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    (I : EDP079P5PreparedData (edp079ConcreteBiharmonicSpectralFamily hL)
      a u₀ p₀ w₀ u₁) :
    ∃ (s : ℕ → ℕ) (u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)),
      EDP079P4ModalLimit (edp079ConcreteBiharmonicSpectralFamily hL) a hL
        ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q ∧
      EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime u₀ u₁ u p w v q ∧
      EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
        T ρ ν γ ε κ c Vprime P u₀ u₁
        (edp079ExactTotalEnergy L ρ ε c P u₀ p₀ w₀ u₁) u p w v q ∧
      WeakIntegralPDEMasterTheorem := by
  exact edp079P9_spectral_realization_of_energy_bound hL hT hρ hν hγ hε hc hP
    hPnonneg hVp a hs (edp079P9_energy_bound_of_lyapunov hL hT hρ hν hγ hε hc hα hμP
      hsmall hsub hP hPnonneg hPvirial hVp a hs hInitial) hVirial I

/-- A finite-time energy bound from the physical Gronwall estimate, without
the additional Lyapunov virial and transport-absorption assumptions. -/
theorem edp079P9_energy_bound_of_gronwall
    {T L : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c E₀ : ℝ} (hρ : 0 < ρ) (hν : 0 < ν)
    (hγ : 0 ≤ γ) (hε : 0 < ε) (hc : 0 ≤ c)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hPnonneg : ∀ y, 0 ≤ P y) (hVp : Continuous Vprime)
    (a : ∀ n, EDP079GalerkinTrajectory n)
    (hs : ∀ n, EDP079GalerkinTrajectorySystem
      ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily
      (a n) ρ ν γ ε κ c Vprime)
    (hInitial : ∀ n,
      edp079GalerkinEnergy ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily
        (a n) ρ ε c P 0 ≤ E₀) :
    ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      edp079GalerkinEnergy ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily
        (a n) ρ ε c P t ≤ E₀ * Real.exp ((|κ| * L / Real.sqrt (ρ * ε)) * T) := by
  have hPc : Continuous P :=
    (show Differentiable ℝ P from fun y => (hP y).differentiableAt).continuous
  have hE₀ : 0 ≤ E₀ :=
    edp079P9_initialEnergyBound_nonneg hL hρ hε hc hPc hPnonneg (a 0) (hInitial 0)
  intro n t ht
  have hg := edp079GalerkinEnergyIntegralPath_groenwall_of_independent_system
    ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toEDP079IntervalIndependentGalerkinFamily
    hL hT (a n) ρ ν γ ε κ c P Vprime hP hVp (hs n) hρ hε hc hν.le hγ
    (fun t x hx => hPnonneg _)
  have henergy : edp079GalerkinEnergy
      ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily
      (a n) ρ ε c P t ≤
      edp079GalerkinEnergy
        ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily
        (a n) ρ ε c P 0 *
        Real.exp ((|κ| * L / Real.sqrt (ρ * ε)) * t) := by
    simpa [edp079GalerkinEnergy, edp079ExactEnergyDensity,
      edp079EnergyDensityPath, edp079ContinuousTotalEnergyDensity,
      edp079ContinuousIndurationDensity] using hg t ht
  have hrate : 0 ≤ |κ| * L / Real.sqrt (ρ * ε) := by positivity
  calc
    _ ≤ _ := henergy
    _ ≤ E₀ * Real.exp ((|κ| * L / Real.sqrt (ρ * ε)) * t) :=
      mul_le_mul_of_nonneg_right (hInitial n) (Real.exp_pos _).le
    _ ≤ E₀ * Real.exp ((|κ| * L / Real.sqrt (ρ * ε)) * T) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ht.2 hrate)) hE₀

/-- P9 from initial energy and finite-time Gronwall control. The trajectory
family, prepared data and the displayed virial smallness are still required. -/
theorem edp079P9_spectral_realization_of_initial_energy_gronwall
    {T L : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c E₀ : ℝ} (hρ : 0 < ρ) (hν : 0 < ν)
    (hγ : 0 ≤ γ) (hε : 0 < ε) (hc : 0 ≤ c)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hPnonneg : ∀ y, 0 ≤ P y) (hVp : Continuous Vprime)
    (a : ∀ n, EDP079GalerkinTrajectory n)
    (hs : ∀ n, EDP079GalerkinTrajectorySystem
      ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily
      (a n) ρ ν γ ε κ c Vprime)
    (hInitial : ∀ n,
      edp079GalerkinEnergy ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily
        (a n) ρ ε c P 0 ≤ E₀)
    (hVirial : 4 * |c| * L *
      (2 * (E₀ * Real.exp ((|κ| * L / Real.sqrt (ρ * ε)) * T)) / ε) *
        edp079VirialA2Constant < ε)
    {u₀ p₀ w₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    (I : EDP079P5PreparedData (edp079ConcreteBiharmonicSpectralFamily hL)
      a u₀ p₀ w₀ u₁) :
    ∃ (s : ℕ → ℕ) (u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)),
      EDP079P4ModalLimit (edp079ConcreteBiharmonicSpectralFamily hL) a hL
        ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q ∧
      EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime u₀ u₁ u p w v q ∧
      EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
        T ρ ν γ ε κ c Vprime P u₀ u₁
        (edp079ExactTotalEnergy L ρ ε c P u₀ p₀ w₀ u₁) u p w v q ∧
      WeakIntegralPDEMasterTheorem := by
  exact edp079P9_spectral_realization_of_energy_bound hL hT hρ hν hγ hε hc hP
    hPnonneg hVp a hs (edp079P9_energy_bound_of_gronwall hL hT hρ hν hγ hε hc hP
      hPnonneg hVp a hs hInitial) hVirial I

/-- With linear bending, the virial smallness condition is automatic; the
potential and transport term may still be nonzero. -/
theorem edp079P9_spectral_realization_linear_bending
    {T L : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ E₀ : ℝ} (hρ : 0 < ρ) (hν : 0 < ν)
    (hγ : 0 ≤ γ) (hε : 0 < ε)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hPnonneg : ∀ y, 0 ≤ P y) (hVp : Continuous Vprime)
    (a : ∀ n, EDP079GalerkinTrajectory n)
    (hs : ∀ n, EDP079GalerkinTrajectorySystem
      ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily
      (a n) ρ ν γ ε κ 0 Vprime)
    (hInitial : ∀ n,
      edp079GalerkinEnergy ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily
        (a n) ρ ε 0 P 0 ≤ E₀)
    {u₀ p₀ w₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    (I : EDP079P5PreparedData (edp079ConcreteBiharmonicSpectralFamily hL)
      a u₀ p₀ w₀ u₁) :
    ∃ (s : ℕ → ℕ) (u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)),
      EDP079P4ModalLimit (edp079ConcreteBiharmonicSpectralFamily hL) a hL
        ρ ν γ ε κ 0 Vprime u₀ u₁ s u p w v q ∧
      EDP079P4WeakSolution T L ρ ν γ ε κ 0 Vprime u₀ u₁ u p w v q ∧
      EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
        T ρ ν γ ε κ 0 Vprime P u₀ u₁
        (edp079ExactTotalEnergy L ρ ε 0 P u₀ p₀ w₀ u₁) u p w v q ∧
      WeakIntegralPDEMasterTheorem := by
  apply edp079P9_spectral_realization_of_initial_energy_gronwall
    hL hT hρ hν hγ hε (le_refl 0) hP hPnonneg hVp a hs hInitial _ I
  simpa using hε

/-- An arbitrary finite initial phase generates a regular Galerkin trajectory
on the requested time interval. No equation is asserted outside that interval. -/
theorem edp079P9_finite_time_trajectory
    {L T : ℝ} {n : ℕ} (hL : 0 < L) (hT : 0 ≤ T)
    (ρ ν γ ε κ c : ℝ) (P Vprime : ℝ → ℝ)
    (hρ : 0 < ρ) (hε : 0 < ε) (hc : 0 ≤ c)
    (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hPnonneg : ∀ y, 0 ≤ P y) (hVp : ContDiff ℝ 1 Vprime)
    (Xinit : EDP079GalerkinPhase n) :
    ∃ a : EDP079GalerkinTrajectory n,
      (a.d 0, a.dVelocity 0) = Xinit ∧
      Continuous a.dAcceleration ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ k : Fin n,
        edp079GalerkinTrajectoryModeResidual
          ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily a
          ρ ν γ ε κ c Vprime t k = 0) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        edp079GalerkinEnergy ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily
          a ρ ε c P t ≤
          edp079GalerkinPhaseEnergy
            ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toEDP079IntervalIndependentGalerkinFamily
            ρ ε c P Xinit *
            Real.exp ((|κ| * L / Real.sqrt (ρ * ε)) * t) := by
  let basis := ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toEDP079IntervalIndependentGalerkinFamily
  obtain ⟨b, hb, X, hX0, hX, henergy⟩ :=
    edp079GalerkinConcrete_global_solution_of_energy basis hL
      ρ ν γ ε κ c P Vprime hρ hε hc hν hγ hP hPnonneg hVp Xinit
  obtain ⟨l, r, hl, hr, hlocal⟩ :=
    edp079GalerkinConcrete_forward_solution_local_problem basis hL
      ρ ν γ ε κ c Vprime X b T hb hT hX
  obtain ⟨a, hacc, hagree⟩ :=
    edp079GalerkinConcrete_local_solution_regular_extension basis hL
      ρ ν γ ε κ c Vprime hVp.continuous ⟨hl, lt_of_le_of_lt hT hr⟩
      (X 0) X hlocal
  have hsub : Set.Icc (0 : ℝ) T ⊆ Set.Ioo l r := by
    intro t ht
    exact ⟨lt_of_lt_of_le hl ht.1, lt_of_le_of_lt ht.2 hr⟩
  refine ⟨a, ?_, hacc, ?_, ?_⟩
  · obtain ⟨hd, hv, _⟩ := hagree 0 (hsub ⟨le_rfl, hT⟩)
    rw [hd, hv, Prod.mk.eta, hX0]
  · intro t ht k
    obtain ⟨hd, hv, ha⟩ := hagree t (hsub ht)
    apply edp079GalerkinTrajectory_mode_residual_zero_of_resolved
      basis hL ρ ν γ ε κ c Vprime (ne_of_gt hρ) hVp.continuous a t
    rw [hd, hv, ha]
  · intro t ht
    obtain ⟨hd, hv, _⟩ := hagree t (hsub ht)
    have hp : (a.d t, a.dVelocity t) = X t := by rw [hd, hv, Prod.mk.eta]
    have he := henergy t ht.1
    have he' : edp079GalerkinPhaseEnergy basis ρ ε c P (a.d t, a.dVelocity t) ≤
        edp079GalerkinPhaseEnergy basis ρ ε c P Xinit *
          Real.exp ((|κ| * L / Real.sqrt (ρ * ε)) * t) := by simpa [hp] using he
    simpa [edp079GalerkinEnergy, edp079ExactEnergyDensity,
      edp079GalerkinPhaseEnergy, edp079GalerkinDiscreteEnergy,
      edp079ContinuousTotalEnergy, edp079ContinuousTotalEnergyDensity,
      edp079ContinuousIndurationDensity, edp079EnergyDensityPath,
      edp079GalerkinDisplacementField, edp079GalerkinVelocityField,
      edp079GalerkinDisplacementFieldX, edp079GalerkinDisplacementFieldXX,
      edp079GalerkinField, edp079GalerkinFieldT, edp079GalerkinFieldX,
      edp079GalerkinFieldXX] using he'

/-- Every sequence of finite initial phases admits trajectories satisfying the
finite Galerkin equations on `[0,T]` and the physical energy estimate. -/
theorem edp079P9_finite_time_trajectory_family
    {L T : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    (ρ ν γ ε κ c : ℝ) (P Vprime : ℝ → ℝ)
    (hρ : 0 < ρ) (hε : 0 < ε) (hc : 0 ≤ c)
    (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hPnonneg : ∀ y, 0 ≤ P y) (hVp : ContDiff ℝ 1 Vprime)
    (Xinit : ∀ n, EDP079GalerkinPhase n) :
    ∃ a : ∀ n, EDP079GalerkinTrajectory n, ∀ n,
      ((a n).d 0, (a n).dVelocity 0) = Xinit n ∧
      Continuous (a n).dAcceleration ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ k : Fin n,
        edp079GalerkinTrajectoryModeResidual
          ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily (a n)
          ρ ν γ ε κ c Vprime t k = 0) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        edp079GalerkinEnergy ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily
          (a n) ρ ε c P t ≤
          edp079GalerkinPhaseEnergy
            ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toEDP079IntervalIndependentGalerkinFamily
            ρ ε c P (Xinit n) *
            Real.exp ((|κ| * L / Real.sqrt (ρ * ε)) * t) := by
  have h := fun n => edp079P9_finite_time_trajectory (n := n) hL hT ρ ν γ ε κ c P Vprime
    hρ hε hc hν hγ hP hPnonneg hVp (Xinit n)
  exact ⟨fun n => Classical.choose (h n), fun n => Classical.choose_spec (h n)⟩

/-- P9 from energy control and Galerkin equations on the physical time interval. -/
theorem edp079P9_spectral_realization_of_energy_bound_on_interval
    {T L : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c Ebound : ℝ} (hρ : 0 < ρ) (hν : 0 < ν)
    (hγ : 0 ≤ γ) (hε : 0 < ε) (hc : 0 ≤ c)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hPnonneg : ∀ y, 0 ≤ P y) (hVp : Continuous Vprime)
    (a : ∀ n, EDP079GalerkinTrajectory n)
    (hs : ∀ n t, t ∈ Set.Icc (0 : ℝ) T → ∀ k : Fin n,
      edp079GalerkinTrajectoryModeResidual
        ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily
        (a n) ρ ν γ ε κ c Vprime t k = 0)
    (ha : ∀ n, Continuous (a n).dAcceleration)
    (hE : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      edp079GalerkinEnergy ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily
        (a n) ρ ε c P t ≤ Ebound)
    (hsmall : 4 * |c| * L * (2 * Ebound / ε) * edp079VirialA2Constant < ε)
    {u₀ p₀ w₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    (I : EDP079P5PreparedData (edp079ConcreteBiharmonicSpectralFamily hL)
      a u₀ p₀ w₀ u₁) :
    ∃ (s : ℕ → ℕ) (u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)),
      EDP079P4ModalLimit (edp079ConcreteBiharmonicSpectralFamily hL) a hL
        ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q ∧
      EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime u₀ u₁ u p w v q ∧
      EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
        T ρ ν γ ε κ c Vprime P u₀ u₁
        (edp079ExactTotalEnergy L ρ ε c P u₀ p₀ w₀ u₁) u p w v q ∧
      WeakIntegralPDEMasterTheorem := by
  have hPc : Continuous P :=
    (show Differentiable ℝ P from fun y => (hP y).differentiableAt).continuous
  have hbounds (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :=
    edp079GalerkinEnergy_coercive_fields hL.le
      ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toEDP079IntervalIndependentGalerkinFamily
      (a n) ρ ε c Ebound P hρ hε hc hPc hPnonneg t (hE n t ht)
  have hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        edp079P3CurvatureField (edp079ConcreteBiharmonicSpectralFamily hL) a n (t, x) ^ 2)
        ≤ 2 * Ebound / ε := fun n t ht => (hbounds n t ht).2
  have hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        edp079P4VelocityField (edp079ConcreteBiharmonicSpectralFamily hL) a n (t, x) ^ 2)
        ≤ 2 * Ebound / ρ := fun n t ht => (hbounds n t ht).1
  obtain ⟨s, u, p, w, v, q, hlimit, hweak, hP7⟩ :=
    edp079_spectral_realization_of_virial_smallness_on_interval
      (edp079ConcreteBiharmonicSpectralFamily hL) a hL hT hρ hν hγ hP hVp
      hs ha hB hK hsmall I (edp079P9_spatialDensity hL)
  exact ⟨s, u, p, w, v, q, hlimit, hweak, hP7, (edp079_master_ses_instance hP7).1⟩

/-- The energy-controlled P9 realization also satisfies the full integrated
spectral energy inequality, including nonlinear energy and transport work. -/
theorem edp079P9_full_ses_realization_of_energy_bound_on_interval
    {T L : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c Ebound : ℝ} (hρ : 0 < ρ) (hν : 0 < ν)
    (hγ : 0 ≤ γ) (hε : 0 < ε) (hc : 0 ≤ c)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hPnonneg : ∀ y, 0 ≤ P y) (hVp : Continuous Vprime)
    (a : ∀ n, EDP079GalerkinTrajectory n)
    (hs : ∀ n t, t ∈ Set.Icc (0 : ℝ) T → ∀ k : Fin n,
      edp079GalerkinTrajectoryModeResidual
        ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily
        (a n) ρ ν γ ε κ c Vprime t k = 0)
    (ha : ∀ n, Continuous (a n).dAcceleration)
    (hE : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      edp079GalerkinEnergy ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily
        (a n) ρ ε c P t ≤ Ebound)
    (hsmall : 4 * |c| * L * (2 * Ebound / ε) * edp079VirialA2Constant < ε)
    {u₀ p₀ w₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    (I : EDP079P5PreparedData (edp079ConcreteBiharmonicSpectralFamily hL)
      a u₀ p₀ w₀ u₁) :
    ∃ (s : ℕ → ℕ) (u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)),
      EDP079P4ModalLimit (edp079ConcreteBiharmonicSpectralFamily hL) a hL
        ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q ∧
      EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime u₀ u₁ u p w v q ∧
      EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
        T ρ ν γ ε κ c Vprime P u₀ u₁
        (edp079ExactTotalEnergy L ρ ε c P u₀ p₀ w₀ u₁) u p w v q ∧
      ∀ η : EDP079P5EnergyTest T,
        (∫ t in (0 : ℝ)..T, (-η.eta' t) *
          (infSpectralQWeighted
            (edp079SpectralSystem (edp079ConcreteBiharmonicSpectralFamily hL) ρ ε)
            edp079HalfWeight
            (edp079P7PhaseState (edp079ConcreteBiharmonicSpectralFamily hL) u v t) +
            edp079P7EnergyCorrection c P u p w t)) +
          (∫ t in (0 : ℝ)..T, η.eta t *
            (edp079P7QuadraticDissipation (edp079ConcreteBiharmonicSpectralFamily hL)
              ν γ v q t + edp079P7TransportWork κ p v t)) ≤
          η.eta 0 * edp079ExactTotalEnergy L ρ ε c P u₀ p₀ w₀ u₁ := by
  have hPc : Continuous P :=
    (show Differentiable ℝ P from fun y => (hP y).differentiableAt).continuous
  have hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        edp079P3CurvatureField (edp079ConcreteBiharmonicSpectralFamily hL) a n (t, x) ^ 2)
        ≤ 2 * Ebound / ε := by
    intro n t ht
    exact (edp079GalerkinEnergy_coercive_fields hL.le
      ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toEDP079IntervalIndependentGalerkinFamily
      (a n) ρ ε c Ebound P hρ hε hc hPc hPnonneg t (hE n t ht)).2
  obtain ⟨s, u, p, w, v, q, hM, hweak, hP7, _⟩ :=
    edp079P9_spectral_realization_of_energy_bound_on_interval
      hL hT hρ hν hγ hε hc hP hPnonneg hVp a hs ha hE hsmall I
  exact ⟨s, u, p, w, v, q, hM, hweak, hP7,
    fun η => edp079P7_full_integrated_energy_of_modal_limit hL hT hρ.le hε.le
      hPc hB hM hP7 η⟩

/-- Prepared finite phases yield a P9 realization with its full integrated
spectral energy law under the stated initial-energy bound and smallness condition. -/
theorem edp079P9_full_ses_realization_of_prepared_initial_phases
    {L T : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c E₀ : ℝ} (hρ : 0 < ρ) (hν : 0 < ν)
    (hγ : 0 ≤ γ) (hε : 0 < ε) (hc : 0 ≤ c)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hPnonneg : ∀ y, 0 ≤ P y) (hVp : ContDiff ℝ 1 Vprime)
    (Xinit : ∀ n, EDP079GalerkinPhase n)
    (hInitial : ∀ n,
      edp079GalerkinPhaseEnergy
        ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toEDP079IntervalIndependentGalerkinFamily
        ρ ε c P (Xinit n) ≤ E₀)
    (hsmall : 4 * |c| * L *
      (2 * (E₀ * Real.exp ((|κ| * L / Real.sqrt (ρ * ε)) * T)) / ε) *
        edp079VirialA2Constant < ε)
    {u₀ p₀ w₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    (hU : EDP079P4StrongLimit (edp079P4SpaceMeasure L) 2
      (fun n x => edp079GalerkinApproximation
        ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily (Xinit n).1 x) u₀)
    (hP₀ : EDP079P4StrongLimit (edp079P4SpaceMeasure L) 2
      (fun n x => edp079GalerkinApproximationX
        ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily (Xinit n).1 x) p₀)
    (hW : EDP079P4StrongLimit (edp079P4SpaceMeasure L) 2
      (fun n x => edp079GalerkinApproximationXX
        ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily (Xinit n).1 x) w₀)
    (hV : EDP079P4StrongLimit (edp079P4SpaceMeasure L) 2
      (fun n x => edp079GalerkinApproximation
        ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily (Xinit n).2 x) u₁) :
    ∃ (a : ∀ n, EDP079GalerkinTrajectory n)
      (s : ℕ → ℕ) (u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)),
      EDP079P4ModalLimit (edp079ConcreteBiharmonicSpectralFamily hL) a hL
        ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q ∧
      EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime u₀ u₁ u p w v q ∧
      EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
        T ρ ν γ ε κ c Vprime P u₀ u₁
        (edp079ExactTotalEnergy L ρ ε c P u₀ p₀ w₀ u₁) u p w v q ∧
      WeakIntegralPDEMasterTheorem ∧
      EDP079P7FullIntegratedEnergy (edp079ConcreteBiharmonicSpectralFamily hL)
        ρ ν γ ε κ c (edp079ExactTotalEnergy L ρ ε c P u₀ p₀ w₀ u₁) P u p w v q := by
  obtain ⟨a, ha⟩ := edp079P9_finite_time_trajectory_family hL hT ρ ν γ ε κ c
    P Vprime hρ hε hc hν.le hγ hP hPnonneg hVp Xinit
  have hInitEnergy (n : ℕ) :
      edp079GalerkinEnergy ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily
        (a n) ρ ε c P 0 ≤ E₀ := by
    have h := (ha n).2.2.2 0 ⟨le_rfl, hT⟩
    simp only [mul_zero, Real.exp_zero, mul_one] at h
    exact h.trans (hInitial n)
  have hPc : Continuous P :=
    (show Differentiable ℝ P from fun y => (hP y).differentiableAt).continuous
  have hE₀ : 0 ≤ E₀ :=
    edp079P9_initialEnergyBound_nonneg hL hρ hε hc hPc hPnonneg (a 0) (hInitEnergy 0)
  have hd (n : ℕ) : (a n).d 0 = (Xinit n).1 := congrArg Prod.fst (ha n).1
  have hv (n : ℕ) : (a n).dVelocity 0 = (Xinit n).2 := congrArg Prod.snd (ha n).1
  have hdata : EDP079P5PreparedData (edp079ConcreteBiharmonicSpectralFamily hL)
      a u₀ p₀ w₀ u₁ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [edp079P3DisplacementField, edp079GalerkinField, hd] using hU
    · simpa only [edp079P3SlopeField, edp079GalerkinFieldX, hd] using hP₀
    · simpa only [edp079P3CurvatureField, edp079GalerkinFieldXX, hd] using hW
    · simpa only [edp079P4VelocityField, edp079GalerkinFieldT, hv] using hV
  have hrate : 0 ≤ |κ| * L / Real.sqrt (ρ * ε) := by positivity
  have henergy (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
      edp079GalerkinEnergy ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily
        (a n) ρ ε c P t ≤ E₀ * Real.exp ((|κ| * L / Real.sqrt (ρ * ε)) * T) := by
    calc
      _ ≤ edp079GalerkinPhaseEnergy
          ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toEDP079IntervalIndependentGalerkinFamily
          ρ ε c P (Xinit n) * Real.exp ((|κ| * L / Real.sqrt (ρ * ε)) * t) :=
        (ha n).2.2.2 t ht
      _ ≤ E₀ * Real.exp ((|κ| * L / Real.sqrt (ρ * ε)) * t) :=
        mul_le_mul_of_nonneg_right (hInitial n) (Real.exp_pos _).le
      _ ≤ E₀ * Real.exp ((|κ| * L / Real.sqrt (ρ * ε)) * T) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left ht.2 hrate)) hE₀
  obtain ⟨s,u,p,w,v,q,hM,hweak,hP7,hfull⟩ :=
    edp079P9_full_ses_realization_of_energy_bound_on_interval
      hL hT hρ hν hγ hε hc hP hPnonneg hVp.continuous a
      (fun n => (ha n).2.2.1) (fun n => (ha n).2.1) henergy hsmall hdata
  exact ⟨a,s,u,p,w,v,q,hM,hweak,hP7, (edp079_master_ses_instance hP7).1,hfull⟩

/-- Construct Galerkin trajectories and a P9 realization from prepared finite
initial phases, a uniform initial-energy bound and the stated smallness condition. -/
theorem edp079P9_realization_of_prepared_initial_phases
    {L T : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c E₀ : ℝ} (hρ : 0 < ρ) (hν : 0 < ν)
    (hγ : 0 ≤ γ) (hε : 0 < ε) (hc : 0 ≤ c)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hPnonneg : ∀ y, 0 ≤ P y) (hVp : ContDiff ℝ 1 Vprime)
    (Xinit : ∀ n, EDP079GalerkinPhase n)
    (hInitial : ∀ n,
      edp079GalerkinPhaseEnergy
        ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toEDP079IntervalIndependentGalerkinFamily
        ρ ε c P (Xinit n) ≤ E₀)
    (hsmall : 4 * |c| * L *
      (2 * (E₀ * Real.exp ((|κ| * L / Real.sqrt (ρ * ε)) * T)) / ε) *
        edp079VirialA2Constant < ε)
    {u₀ p₀ w₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    (hU : EDP079P4StrongLimit (edp079P4SpaceMeasure L) 2
      (fun n x => edp079GalerkinApproximation
        ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily (Xinit n).1 x) u₀)
    (hP₀ : EDP079P4StrongLimit (edp079P4SpaceMeasure L) 2
      (fun n x => edp079GalerkinApproximationX
        ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily (Xinit n).1 x) p₀)
    (hW : EDP079P4StrongLimit (edp079P4SpaceMeasure L) 2
      (fun n x => edp079GalerkinApproximationXX
        ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily (Xinit n).1 x) w₀)
    (hV : EDP079P4StrongLimit (edp079P4SpaceMeasure L) 2
      (fun n x => edp079GalerkinApproximation
        ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily (Xinit n).2 x) u₁) :
    ∃ (a : ∀ n, EDP079GalerkinTrajectory n)
      (s : ℕ → ℕ) (u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)),
      EDP079P4ModalLimit (edp079ConcreteBiharmonicSpectralFamily hL) a hL
        ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q ∧
      EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime u₀ u₁ u p w v q ∧
      EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
        T ρ ν γ ε κ c Vprime P u₀ u₁
        (edp079ExactTotalEnergy L ρ ε c P u₀ p₀ w₀ u₁) u p w v q ∧
      WeakIntegralPDEMasterTheorem := by
  obtain ⟨a,s,u,p,w,v,q,hM,hweak,hP7,hmaster,_⟩ :=
    edp079P9_full_ses_realization_of_prepared_initial_phases hL hT hρ hν hγ hε hc
      hP hPnonneg hVp Xinit hInitial hsmall hU hP₀ hW hV
  exact ⟨a,s,u,p,w,v,q,hM,hweak,hP7,hmaster⟩

/-- Prepared initial phases give a realization without a separate initial-energy
bound or virial smallness hypothesis when the nonlinear bending coefficient is zero. -/
theorem edp079P9_linear_prepared_phase_realization
    {L T : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ : ℝ} (hρ : 0 < ρ) (hν : 0 < ν)
    (hγ : 0 ≤ γ) (hε : 0 < ε)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hPnonneg : ∀ y, 0 ≤ P y) (hVp : ContDiff ℝ 1 Vprime)
    (Xinit : ∀ n, EDP079GalerkinPhase n)
    {u₀ p₀ w₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    (hU : EDP079P4StrongLimit (edp079P4SpaceMeasure L) 2
      (fun n x => edp079GalerkinApproximation
        ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily (Xinit n).1 x) u₀)
    (hP₀ : EDP079P4StrongLimit (edp079P4SpaceMeasure L) 2
      (fun n x => edp079GalerkinApproximationX
        ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily (Xinit n).1 x) p₀)
    (hW : EDP079P4StrongLimit (edp079P4SpaceMeasure L) 2
      (fun n x => edp079GalerkinApproximationXX
        ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily (Xinit n).1 x) w₀)
    (hV : EDP079P4StrongLimit (edp079P4SpaceMeasure L) 2
      (fun n x => edp079GalerkinApproximation
        ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily (Xinit n).2 x) u₁) :
    ∃ (a : ∀ n, EDP079GalerkinTrajectory n)
      (s : ℕ → ℕ) (u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)),
      EDP079P4ModalLimit (edp079ConcreteBiharmonicSpectralFamily hL) a hL
        ρ ν γ ε κ 0 Vprime u₀ u₁ s u p w v q ∧
      EDP079P4WeakSolution T L ρ ν γ ε κ 0 Vprime u₀ u₁ u p w v q ∧
      EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
        T ρ ν γ ε κ 0 Vprime P u₀ u₁
        (edp079ExactTotalEnergy L ρ ε 0 P u₀ p₀ w₀ u₁) u p w v q ∧
      WeakIntegralPDEMasterTheorem := by
  obtain ⟨a, ha⟩ := edp079P9_finite_time_trajectory_family hL hT ρ ν γ ε κ 0
    P Vprime hρ hε le_rfl hν.le hγ hP hPnonneg hVp Xinit
  have hd (n : ℕ) : (a n).d 0 = (Xinit n).1 := congrArg Prod.fst (ha n).1
  have hv (n : ℕ) : (a n).dVelocity 0 = (Xinit n).2 := congrArg Prod.snd (ha n).1
  have hdata : EDP079P5PreparedData (edp079ConcreteBiharmonicSpectralFamily hL)
      a u₀ p₀ w₀ u₁ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [edp079P3DisplacementField, edp079GalerkinField, hd] using hU
    · simpa only [edp079P3SlopeField, edp079GalerkinFieldX, hd] using hP₀
    · simpa only [edp079P3CurvatureField, edp079GalerkinFieldXX, hd] using hW
    · simpa only [edp079P4VelocityField, edp079GalerkinFieldT, hv] using hV
  have hPc : Continuous P :=
    (show Differentiable ℝ P from fun y => (hP y).differentiableAt).continuous
  obtain ⟨E₀, hE⟩ := edp079P5_prepared_initial_energy_bounded
    (edp079ConcreteBiharmonicSpectralFamily hL) a hL ρ ε 0 hPc hdata
  have hInit n :
      edp079GalerkinPhaseEnergy
        ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toEDP079IntervalIndependentGalerkinFamily
        ρ ε 0 P (Xinit n) ≤ E₀ := by
    have h := hE n
    simpa [edp079GalerkinEnergy, edp079ExactEnergyDensity,
      edp079GalerkinPhaseEnergy, edp079GalerkinDiscreteEnergy,
      edp079ContinuousTotalEnergy, edp079ContinuousTotalEnergyDensity,
      edp079ContinuousIndurationDensity, edp079EnergyDensityPath,
      edp079GalerkinDisplacementField, edp079GalerkinVelocityField,
      edp079GalerkinDisplacementFieldX, edp079GalerkinDisplacementFieldXX,
      edp079GalerkinField, edp079GalerkinFieldT, edp079GalerkinFieldX,
      edp079GalerkinFieldXX, hd, hv] using h
  apply edp079P9_realization_of_prepared_initial_phases hL hT hρ hν hγ hε le_rfl
    hP hPnonneg hVp Xinit hInit _ hU hP₀ hW hV
  simpa using hε

/-- Regular clamped displacement and zero velocity admit strongly prepared
finite modal initial phases. -/
theorem edp079P9_regular_zero_velocity_prepared {L : ℝ} (hL : 0 < L)
    (φ : EDP079RegularClampedTest L) :
    ∃ Xinit : ∀ n, EDP079GalerkinPhase n,
    EDP079P4StrongLimit (edp079P4SpaceMeasure L) 2
      (fun n x => edp079GalerkinApproximation
        ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily (Xinit n).1 x)
      (edp079H02ValueLp hL φ) ∧
    EDP079P4StrongLimit (edp079P4SpaceMeasure L) 2
      (fun n x => edp079GalerkinApproximationX
        ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily (Xinit n).1 x)
      (edp079H02SlopeLp hL φ) ∧
    EDP079P4StrongLimit (edp079P4SpaceMeasure L) 2
      (fun n x => edp079GalerkinApproximationXX
        ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily (Xinit n).1 x)
      (edp079H02CurvatureLp hL φ) ∧
    EDP079P4StrongLimit (edp079P4SpaceMeasure L) 2
      (fun n x => edp079GalerkinApproximation
        ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily (Xinit n).2 x)
      (0 : Lp ℝ 2 (edp079P4SpaceMeasure L)) := by
  let F := edp079ConcreteBiharmonicSpectralFamily hL
  obtain ⟨d, hd⟩ := edp079P9_spatialDensity hL φ
  let ψ : ℕ → EDP079RegularClampedTest L := fun n => edp079P4ModalSum F (d n)
  let X : ∀ n, EDP079GalerkinPhase n := fun n => (d n, 0)
  have heq (n : ℕ) (i : Fin n) :
      (F.finite n).toGalerkinFamily.mode i = edp079P4Mode F i.val :=
    F.mode_compatible n (i.val+1) i ⟨i.val, Nat.lt_succ_self _⟩ rfl
  have ha (n : ℕ) : (fun x => edp079GalerkinApproximation
      (F.finite n).toGalerkinFamily (X n).1 x) = (ψ n).phi := by
    funext x
    change (∑ i : Fin n, d n i * ((F.finite n).toGalerkinFamily.mode i).phi x) =
      ∑ i : Fin n, d n i * (edp079P4Mode F i.val).phi x
    simp only [heq]
  have hb (n : ℕ) : (fun x => edp079GalerkinApproximationX
      (F.finite n).toGalerkinFamily (X n).1 x) = (ψ n).phix := by
    funext x
    change (∑ i : Fin n, d n i * ((F.finite n).toGalerkinFamily.mode i).phix x) =
      ∑ i : Fin n, d n i * (edp079P4Mode F i.val).phix x
    simp only [heq]
  have hc (n : ℕ) : (fun x => edp079GalerkinApproximationXX
      (F.finite n).toGalerkinFamily (X n).1 x) = (ψ n).phixx := by
    funext x
    change (∑ i : Fin n, d n i * ((F.finite n).toGalerkinFamily.mode i).phixx x) =
      ∑ i : Fin n, d n i * (edp079P4Mode F i.val).phixx x
    simp only [heq]
  have hconv := edp079P4_clamped_test_convergence hL.le hd
  have hu := edp079P4_space_strong hL.le
    (fun n => by simpa only [Set.uIcc_of_le hL.le] using (ψ n).phi_continuousOn)
    (by simpa only [Set.uIcc_of_le hL.le] using φ.phi_continuousOn) hconv.1.1
  have hp := edp079P4_space_strong hL.le
    (fun n => by simpa only [Set.uIcc_of_le hL.le] using (ψ n).phix_continuousOn)
    (by simpa only [Set.uIcc_of_le hL.le] using φ.phix_continuousOn) hconv.2.1
  have hw := edp079P4_space_strong hL.le
    (fun n => by simpa only [Set.uIcc_of_le hL.le] using (ψ n).phixx_continuousOn)
    (by simpa only [Set.uIcc_of_le hL.le] using φ.phixx_continuousOn) hd
  refine ⟨X, ?_, ?_, ?_, ?_⟩
  · apply EDP079P4StrongLimit.of_Lp hu.tendsto_toLp
    · intro n
      rw [ha n]
      exact (hu.memSeq n).coeFn_toLp
    · exact Filter.EventuallyEq.rfl
  · apply EDP079P4StrongLimit.of_Lp hp.tendsto_toLp
    · intro n
      rw [hb n]
      exact (hp.memSeq n).coeFn_toLp
    · exact Filter.EventuallyEq.rfl
  · apply EDP079P4StrongLimit.of_Lp hw.tendsto_toLp
    · intro n
      rw [hc n]
      exact (hw.memSeq n).coeFn_toLp
    · exact Filter.EventuallyEq.rfl
  · apply EDP079P4StrongLimit.of_Lp
      (vN := fun _ => (0 : Lp ℝ 2 (edp079P4SpaceMeasure L)))
      tendsto_const_nhds
    · intro n
      convert Lp.coeFn_zero ℝ 2 (edp079P4SpaceMeasure L) using 1
      funext x
      simp [edp079GalerkinApproximation, X]
    · exact Filter.EventuallyEq.rfl

/-- Every spatial `L²` velocity is the strong limit of finite modal sums. -/
theorem edp079P9_velocity_prepared {L : ℝ} (hL : 0 < L)
    (v : Lp ℝ 2 (edp079P4SpaceMeasure L)) :
    ∃ d : (n : ℕ) → Fin n → ℝ,
      EDP079P4StrongLimit (edp079P4SpaceMeasure L) 2
        (fun n x => edp079GalerkinApproximation
          ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily (d n) x) v := by
  let e : ℕ → Lp ℝ 2 (edp079P4SpaceMeasure L) :=
    fun k => edp079H02ValueLp hL (clampedTestMode hL k)
  have ho : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro i j
    simpa [e, edp079H02ValueLp, clampedTestMode] using
      edp079H02_Lp_inner_eq_intervalIntegral hL
        (edp079H02ValueMemLp hL (clampedTestMode hL i))
        (edp079H02ValueMemLp hL (clampedTestMode hL j)) |>.trans
      (clampedPhi_orthonormal hL i j)
  have hd : (Submodule.span ℝ (Set.range e)).topologicalClosure = ⊤ :=
    (edp079P9_modal_density_of_classical_regularity hL
      (edp079P9_greenEigenvectorClassicalRegularity hL)).1
  have hd' : ⊤ ≤ (Submodule.span ℝ (Set.range e)).topologicalClosure := by rw [hd]
  let b : HilbertBasis ℕ ℝ (Lp ℝ 2 (edp079P4SpaceMeasure L)) :=
    HilbertBasis.mk ho hd'
  have hb (k : ℕ) : b k = e k := congrFun (HilbertBasis.coe_mk ho hd') k
  let d : (n : ℕ) → Fin n → ℝ := fun _ i => b.repr v i.val
  refine ⟨d, ?_⟩
  let vN : ℕ → Lp ℝ 2 (edp079P4SpaceMeasure L) :=
    fun n => ∑ i : Fin n, d n i • e i.val
  have ht : Tendsto vN atTop (𝓝 v) := by
    have heq (n : ℕ) : vN n = ∑ k ∈ Finset.range n, b.repr v k • b k := by
      rw [← Fin.sum_univ_eq_sum_range]
      simp only [vN, d, hb]
    convert (b.hasSum_repr v).tendsto_sum_nat using 1
    funext n
    exact heq n
  apply EDP079P4StrongLimit.of_Lp ht
  · intro n
    have hp (i : Fin n) : ∀ᵐ x ∂edp079P4SpaceMeasure L,
        (d n i • e i.val : Lp ℝ 2 (edp079P4SpaceMeasure L)) x =
          d n i * (clampedTestMode hL i.val).phi x := by
      filter_upwards [Lp.coeFn_smul (d n i) (e i.val),
        (edp079H02ValueMemLp hL (clampedTestMode hL i.val)).coeFn_toLp] with x hs hc
      rw [hs]
      simpa [e, edp079H02ValueLp] using congrArg (fun y : ℝ => d n i * y) hc
    filter_upwards [Lp.coeFn_finsetSum Finset.univ
      (fun i : Fin n => d n i • e i.val), Filter.eventually_all.mpr hp] with x hs hp'
    change (∑ i : Fin n, d n i • e i.val : Lp ℝ 2 (edp079P4SpaceMeasure L)) x = _
    rw [hs]
    simp only [Finset.sum_apply, hp']
    rfl
  · exact Filter.EventuallyEq.rfl

/-- Regular clamped displacement and arbitrary `L²` velocity admit prepared phases. -/
theorem edp079P9_regular_prepared {L : ℝ} (hL : 0 < L)
    (φ : EDP079RegularClampedTest L) (v : Lp ℝ 2 (edp079P4SpaceMeasure L)) :
    ∃ Xinit : ∀ n, EDP079GalerkinPhase n,
    EDP079P4StrongLimit (edp079P4SpaceMeasure L) 2
      (fun n x => edp079GalerkinApproximation
        ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily (Xinit n).1 x)
      (edp079H02ValueLp hL φ) ∧
    EDP079P4StrongLimit (edp079P4SpaceMeasure L) 2
      (fun n x => edp079GalerkinApproximationX
        ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily (Xinit n).1 x)
      (edp079H02SlopeLp hL φ) ∧
    EDP079P4StrongLimit (edp079P4SpaceMeasure L) 2
      (fun n x => edp079GalerkinApproximationXX
        ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily (Xinit n).1 x)
      (edp079H02CurvatureLp hL φ) ∧
    EDP079P4StrongLimit (edp079P4SpaceMeasure L) 2
      (fun n x => edp079GalerkinApproximation
        ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily (Xinit n).2 x) v := by
  obtain ⟨X, hU, hP, hW, _⟩ := edp079P9_regular_zero_velocity_prepared hL φ
  obtain ⟨d, hv⟩ := edp079P9_velocity_prepared hL v
  exact ⟨fun n => ((X n).1, d n), hU, hP, hW, hv⟩

/-- Every completed energy displacement and spatial `L²` velocity admit
strongly prepared finite modal initial phases. -/
theorem edp079P9_energy_prepared {L : ℝ} (hL : 0 < L)
    (z : edp079H02CurvatureCompletion hL)
    (v : Lp ℝ 2 (edp079P4SpaceMeasure L)) :
    ∃ Xinit : ∀ n, EDP079GalerkinPhase n,
    EDP079P4StrongLimit (edp079P4SpaceMeasure L) 2
      (fun n x => edp079GalerkinApproximation
        ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily (Xinit n).1 x)
      (edp079H02CurvatureCompletionToValueLp hL z) ∧
    EDP079P4StrongLimit (edp079P4SpaceMeasure L) 2
      (fun n x => edp079GalerkinApproximationX
        ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily (Xinit n).1 x)
      (edp079H02CurvatureCompletionToSlopeLp hL z) ∧
    EDP079P4StrongLimit (edp079P4SpaceMeasure L) 2
      (fun n x => edp079GalerkinApproximationXX
        ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily (Xinit n).1 x)
      (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) ∧
    EDP079P4StrongLimit (edp079P4SpaceMeasure L) 2
      (fun n x => edp079GalerkinApproximation
        ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily (Xinit n).2 x) v := by
  let F := edp079ConcreteBiharmonicSpectralFamily hL
  let e := edp079P9NormalizedCurvatureMode hL
  have hdense := (edp079P9_modal_density_of_classical_regularity hL
    (edp079P9_greenEigenvectorClassicalRegularity hL)).2
  let b : HilbertBasis ℕ ℝ (edp079H02CurvatureCompletion hL) :=
    HilbertBasis.mk (edp079P9_normalizedCurvatureMode_orthonormal hL) (by
      rw [edp079P9_normalizedCurvatureMode_span, hdense])
  have hb (k : ℕ) : b k = e k := congrFun
    (HilbertBasis.coe_mk (edp079P9_normalizedCurvatureMode_orthonormal hL) _) k
  let d : (n : ℕ) → Fin n → ℝ := fun _ i =>
    b.repr z i.val * (Real.sqrt (clampedEigenvalue L i.val))⁻¹
  let ψ : ℕ → EDP079RegularClampedTest L := fun n => edp079P4ModalSum F (d n)
  let zN : ℕ → edp079H02CurvatureCompletion hL := fun n =>
    edp079H02CurvatureCoreIntoCompletion hL
      ⟨edp079H02CurvatureLp hL (ψ n), Submodule.subset_span ⟨ψ n, rfl⟩⟩
  have hfinite (n : ℕ) :
      (∑ i : Fin n, d n i • edp079H02ClampedModeCurvatureCompletion hL i.val) =
        ∑ k ∈ Finset.range n, b.repr z k • b k := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [hb]
    simp [d, e, edp079P9NormalizedCurvatureMode, smul_smul]
  have hzN (n : ℕ) : zN n =
      ∑ i : Fin n, d n i • edp079H02ClampedModeCurvatureCompletion hL i.val := by
    apply Subtype.ext
    exact edp079P9_modalSum_curvature_coordinate hL (d n)
  have ht : Tendsto zN atTop (𝓝 z) := by
    convert (b.hasSum_repr z).tendsto_sum_nat using 1
    funext n
    exact (hzN n).trans (hfinite n)
  have hu : Tendsto (fun n => edp079H02ValueLp hL (ψ n)) atTop
      (𝓝 (edp079H02CurvatureCompletionToValueLp hL z)) := by
    have h := (edp079H02CurvatureCompletionToValueLp hL).continuous.tendsto z |>.comp ht
    simpa only [Function.comp_def, zN, edp079H02_regular_curvatureCompletionToValueLp] using h
  have hp : Tendsto (fun n => edp079H02SlopeLp hL (ψ n)) atTop
      (𝓝 (edp079H02CurvatureCompletionToSlopeLp hL z)) := by
    have h := (edp079H02CurvatureCompletionToSlopeLp hL).continuous.tendsto z |>.comp ht
    simpa only [Function.comp_def, zN, edp079H02_regular_curvatureCompletionToSlopeLp] using h
  have hw : Tendsto (fun n => edp079H02CurvatureLp hL (ψ n)) atTop
      (𝓝 (z : Lp ℝ 2 (edp079P4SpaceMeasure L))) := by
    have h := continuous_subtype_val.continuousAt.tendsto.comp ht
    change Tendsto (fun n => edp079H02CurvatureLp hL (ψ n)) atTop
      (𝓝 (z : Lp ℝ 2 (edp079P4SpaceMeasure L))) at h
    exact h
  obtain ⟨dv, hv⟩ := edp079P9_velocity_prepared hL v
  let X : ∀ n, EDP079GalerkinPhase n := fun n => (d n, dv n)
  have heq (n : ℕ) (i : Fin n) :
      (F.finite n).toGalerkinFamily.mode i = edp079P4Mode F i.val :=
    F.mode_compatible n (i.val+1) i ⟨i.val, Nat.lt_succ_self _⟩ rfl
  have ha (n : ℕ) : (fun x => edp079GalerkinApproximation
      (F.finite n).toGalerkinFamily (X n).1 x) = (ψ n).phi := by
    funext x
    change (∑ i : Fin n, d n i * ((F.finite n).toGalerkinFamily.mode i).phi x) =
      ∑ i : Fin n, d n i * (edp079P4Mode F i.val).phi x
    simp only [heq]
  have hs (n : ℕ) : (fun x => edp079GalerkinApproximationX
      (F.finite n).toGalerkinFamily (X n).1 x) = (ψ n).phix := by
    funext x
    change (∑ i : Fin n, d n i * ((F.finite n).toGalerkinFamily.mode i).phix x) =
      ∑ i : Fin n, d n i * (edp079P4Mode F i.val).phix x
    simp only [heq]
  have hc (n : ℕ) : (fun x => edp079GalerkinApproximationXX
      (F.finite n).toGalerkinFamily (X n).1 x) = (ψ n).phixx := by
    funext x
    change (∑ i : Fin n, d n i * ((F.finite n).toGalerkinFamily.mode i).phixx x) =
      ∑ i : Fin n, d n i * (edp079P4Mode F i.val).phixx x
    simp only [heq]
  refine ⟨X, ?_, ?_, ?_, hv⟩
  · apply EDP079P4StrongLimit.of_Lp hu
    · intro n
      rw [ha n]
      exact (edp079H02ValueMemLp hL (ψ n)).coeFn_toLp
    · exact Filter.EventuallyEq.rfl
  · apply EDP079P4StrongLimit.of_Lp hp
    · intro n
      rw [hs n]
      exact (edp079H02SlopeMemLp hL (ψ n)).coeFn_toLp
    · exact Filter.EventuallyEq.rfl
  · apply EDP079P4StrongLimit.of_Lp hw
    · intro n
      rw [hc n]
      exact (edp079H02CurvatureMemLp hL (ψ n)).coeFn_toLp
    · exact Filter.EventuallyEq.rfl

/-- In the linear-bending regime, all completed energy initial data yield
a weak solution and a P7 realization, without a separate smallness bound. -/
theorem edp079P9_linear_energy_realization
    {L T : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ : ℝ} (hρ : 0 < ρ) (hν : 0 < ν)
    (hγ : 0 ≤ γ) (hε : 0 < ε)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hPnonneg : ∀ y, 0 ≤ P y) (hVp : ContDiff ℝ 1 Vprime)
    (z : edp079H02CurvatureCompletion hL) (v₀ : Lp ℝ 2 (edp079P4SpaceMeasure L)) :
    ∃ (a : ∀ n, EDP079GalerkinTrajectory n)
      (s : ℕ → ℕ) (u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)),
      EDP079P4ModalLimit (edp079ConcreteBiharmonicSpectralFamily hL) a hL
        ρ ν γ ε κ 0 Vprime (edp079H02CurvatureCompletionToValueLp hL z) v₀ s u p w v q ∧
      EDP079P4WeakSolution T L ρ ν γ ε κ 0 Vprime
        (edp079H02CurvatureCompletionToValueLp hL z) v₀ u p w v q ∧
      EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
        T ρ ν γ ε κ 0 Vprime P (edp079H02CurvatureCompletionToValueLp hL z) v₀
        (edp079ExactTotalEnergy L ρ ε 0 P (edp079H02CurvatureCompletionToValueLp hL z)
          (edp079H02CurvatureCompletionToSlopeLp hL z) (z : Lp ℝ 2 (edp079P4SpaceMeasure L))
          v₀) u p w v q ∧
      WeakIntegralPDEMasterTheorem := by
  obtain ⟨Xinit, hU, hP₀, hW, hV⟩ := edp079P9_energy_prepared hL z v₀
  exact edp079P9_linear_prepared_phase_realization (κ := κ) hL hT hρ hν hγ hε
    hP hPnonneg hVp Xinit hU hP₀ hW hV

/-- Every energy datum yields a weak integrated SES trajectory in the purely
quadratic regime. -/
theorem edp079P9_quadratic_energy_ses_realization
    {L T : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε : ℝ} (hρ : 0 < ρ) (hν : 0 < ν)
    (hγ : 0 ≤ γ) (hε : 0 < ε)
    (z : edp079H02CurvatureCompletion hL) (v₀ : Lp ℝ 2 (edp079P4SpaceMeasure L)) :
    ∃ (a : ∀ n, EDP079GalerkinTrajectory n)
      (s : ℕ → ℕ) (u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)),
      EDP079P4ModalLimit (edp079ConcreteBiharmonicSpectralFamily hL) a hL
        ρ ν γ ε 0 0 (fun _ => 0) (edp079H02CurvatureCompletionToValueLp hL z) v₀ s u p w v q ∧
      EDP079P4WeakSolution T L ρ ν γ ε 0 0 (fun _ => 0)
        (edp079H02CurvatureCompletionToValueLp hL z) v₀ u p w v q ∧
      EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
        T ρ ν γ ε 0 0 (fun _ => 0) (fun _ => 0)
        (edp079H02CurvatureCompletionToValueLp hL z) v₀
        (edp079ExactTotalEnergy L ρ ε 0 (fun _ => 0)
          (edp079H02CurvatureCompletionToValueLp hL z)
          (edp079H02CurvatureCompletionToSlopeLp hL z)
          (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) v₀) u p w v q ∧
      IsWeakIntegratedSpectralTrajectory
        (S := edp079SpectralSystem (edp079ConcreteBiharmonicSpectralFamily hL) ρ ε)
        edp079HalfWeight T
        (edp079ExactTotalEnergy L ρ ε 0 (fun _ => 0)
          (edp079H02CurvatureCompletionToValueLp hL z)
          (edp079H02CurvatureCompletionToSlopeLp hL z)
          (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) v₀)
        (edp079P7QuadraticDissipation (edp079ConcreteBiharmonicSpectralFamily hL) ν γ v q)
        (edp079P7PhaseState (edp079ConcreteBiharmonicSpectralFamily hL) u v) := by
  have hP : ∀ y : ℝ, HasDerivAt (fun _ : ℝ => (0 : ℝ)) (- (fun _ : ℝ => (0 : ℝ)) y) y := by
    intro y
    simpa using hasDerivAt_const y (0 : ℝ)
  have hPnonneg : ∀ y : ℝ, 0 ≤ (fun _ : ℝ => (0 : ℝ)) y := fun _ => le_rfl
  have hVp : ContDiff ℝ 1 (fun _ : ℝ => (0 : ℝ)) := contDiff_const
  obtain ⟨a, s, u, p, w, v, q, hm, hw, hp, _⟩ :=
    edp079P9_linear_energy_realization (κ := 0) hL hT hρ hν hγ hε hP hPnonneg hVp z v₀
  exact ⟨a, s, u, p, w, v, q, hm, hw, hp,
    edp079P7_quadratic_integrated_ses hT hρ.le hε.le hp⟩

/-- Every energy datum has a finite initial-energy bound for which the
displayed virial smallness condition yields a P9 realization. -/
theorem edp079P9_energy_realization_under_smallness
    {L T : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c : ℝ} (hρ : 0 < ρ) (hν : 0 < ν)
    (hγ : 0 ≤ γ) (hε : 0 < ε) (hc : 0 ≤ c)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hPnonneg : ∀ y, 0 ≤ P y) (hVp : ContDiff ℝ 1 Vprime)
    (z : edp079H02CurvatureCompletion hL) (v₀ : Lp ℝ 2 (edp079P4SpaceMeasure L)) :
    ∃ E₀ : ℝ, 0 ≤ E₀ ∧
      (4 * |c| * L *
        (2 * (E₀ * Real.exp ((|κ| * L / Real.sqrt (ρ * ε)) * T)) / ε) *
          edp079VirialA2Constant < ε →
      ∃ (a : ∀ n, EDP079GalerkinTrajectory n)
        (s : ℕ → ℕ) (u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)),
        EDP079P4ModalLimit (edp079ConcreteBiharmonicSpectralFamily hL) a hL
          ρ ν γ ε κ c Vprime (edp079H02CurvatureCompletionToValueLp hL z) v₀ s u p w v q ∧
        EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime
          (edp079H02CurvatureCompletionToValueLp hL z) v₀ u p w v q ∧
        EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
          T ρ ν γ ε κ c Vprime P (edp079H02CurvatureCompletionToValueLp hL z) v₀
          (edp079ExactTotalEnergy L ρ ε c P (edp079H02CurvatureCompletionToValueLp hL z)
            (edp079H02CurvatureCompletionToSlopeLp hL z) (z : Lp ℝ 2 (edp079P4SpaceMeasure L))
            v₀) u p w v q ∧
        WeakIntegralPDEMasterTheorem) := by
  obtain ⟨Xinit, hU, hP₀, hW, hV⟩ := edp079P9_energy_prepared hL z v₀
  obtain ⟨a, ha⟩ := edp079P9_finite_time_trajectory_family hL hT ρ ν γ ε κ c
    P Vprime hρ hε hc hν.le hγ hP hPnonneg hVp Xinit
  have hd (n : ℕ) : (a n).d 0 = (Xinit n).1 := congrArg Prod.fst (ha n).1
  have hv (n : ℕ) : (a n).dVelocity 0 = (Xinit n).2 := congrArg Prod.snd (ha n).1
  have hdata : EDP079P5PreparedData (edp079ConcreteBiharmonicSpectralFamily hL)
      a (edp079H02CurvatureCompletionToValueLp hL z)
      (edp079H02CurvatureCompletionToSlopeLp hL z) z v₀ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [edp079P3DisplacementField, edp079GalerkinField, hd] using hU
    · simpa only [edp079P3SlopeField, edp079GalerkinFieldX, hd] using hP₀
    · simpa only [edp079P3CurvatureField, edp079GalerkinFieldXX, hd] using hW
    · simpa only [edp079P4VelocityField, edp079GalerkinFieldT, hv] using hV
  have hPc : Continuous P :=
    (show Differentiable ℝ P from fun y => (hP y).differentiableAt).continuous
  obtain ⟨E₀, hE⟩ := edp079P5_prepared_initial_energy_bounded
    (edp079ConcreteBiharmonicSpectralFamily hL) a hL ρ ε c hPc hdata
  have hInit n :
      edp079GalerkinPhaseEnergy
        ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toEDP079IntervalIndependentGalerkinFamily
        ρ ε c P (Xinit n) ≤ E₀ := by
    have h := hE n
    simpa [edp079GalerkinEnergy, edp079ExactEnergyDensity,
      edp079GalerkinPhaseEnergy, edp079GalerkinDiscreteEnergy,
      edp079ContinuousTotalEnergy, edp079ContinuousTotalEnergyDensity,
      edp079ContinuousIndurationDensity, edp079EnergyDensityPath,
      edp079GalerkinDisplacementField, edp079GalerkinVelocityField,
      edp079GalerkinDisplacementFieldX, edp079GalerkinDisplacementFieldXX,
      edp079GalerkinField, edp079GalerkinFieldT, edp079GalerkinFieldX,
      edp079GalerkinFieldXX, hd, hv] using h
  refine ⟨max E₀ 0, le_max_right _ _, fun hsmall => ?_⟩
  exact edp079P9_realization_of_prepared_initial_phases hL hT hρ hν hγ hε hc
    hP hPnonneg hVp Xinit (fun n => (hInit n).trans (le_max_left _ _)) hsmall hU hP₀ hW hV

private theorem edp079P9_strong_zero_prefix {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} {v : Ω → ℝ}
    (N : ℕ) (h : EDP079P4StrongLimit μ 2 f v) :
    EDP079P4StrongLimit μ 2 (fun n x => if n < N then 0 else f n x) v := by
  refine ⟨?_, h.memLimit, ?_⟩
  · intro n
    by_cases hn : n < N
    · simp only [hn, ite_true]
      change MemLp (0 : Ω → ℝ) 2 μ
      exact MemLp.zero
    · simpa only [hn, ite_false] using h.memSeq n
  · apply h.tends.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    simp only [not_lt.mpr hn, ite_false]

private theorem edp079P9_zero_phase_energy {L : ℝ}
    {n : ℕ} (F : EDP079SpectralEigenGalerkinFamily L) (ρ ε c : ℝ) (P : ℝ → ℝ) :
    edp079GalerkinPhaseEnergy (F.finite n).toEDP079IntervalIndependentGalerkinFamily
      ρ ε c P (0, 0) = L * P 0 := by
  simp [edp079GalerkinPhaseEnergy, edp079GalerkinDiscreteEnergy,
    edp079ContinuousTotalEnergy, edp079ContinuousTotalEnergyDensity,
    edp079ContinuousIndurationDensity,
    edp079GalerkinDisplacementField, edp079GalerkinVelocityField,
    edp079GalerkinDisplacementFieldX, edp079GalerkinDisplacementFieldXX,
    edp079GalerkinApproximation, edp079GalerkinApproximationX,
    edp079GalerkinApproximationXX, intervalIntegral.integral_const, mul_comm]

/-- Prepare finite phases with an initial-energy bound retaining the strict
virial smallness of the completed datum. -/
theorem edp079P9_energy_prepared_with_exact_smallness
    {L T : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c : ℝ} (hρ : 0 < ρ) (hν : 0 < ν)
    (hγ : 0 ≤ γ) (hε : 0 < ε) (hc : 0 ≤ c)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hPnonneg : ∀ y, 0 ≤ P y) (hVp : ContDiff ℝ 1 Vprime)
    (z : edp079H02CurvatureCompletion hL) (v₀ : Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hsmall : 4 * |c| * L *
      (2 * ((max (L * P 0)
        (edp079ExactTotalEnergy L ρ ε c P (edp079H02CurvatureCompletionToValueLp hL z)
          (edp079H02CurvatureCompletionToSlopeLp hL z) (z : Lp ℝ 2 (edp079P4SpaceMeasure L))
          v₀)) * Real.exp ((|κ| * L / Real.sqrt (ρ * ε)) * T)) / ε) *
        edp079VirialA2Constant < ε) :
    ∃ (E₀ : ℝ) (X : ∀ n, EDP079GalerkinPhase n),
      (∀ n, edp079GalerkinPhaseEnergy
        ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toEDP079IntervalIndependentGalerkinFamily
        ρ ε c P (X n) ≤ E₀) ∧
      4 * |c| * L * (2 * (E₀ * Real.exp ((|κ| * L / Real.sqrt (ρ * ε)) * T)) / ε) *
        edp079VirialA2Constant < ε ∧
      EDP079P4StrongLimit (edp079P4SpaceMeasure L) 2
        (fun n x => edp079GalerkinApproximation
          ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily (X n).1 x)
        (edp079H02CurvatureCompletionToValueLp hL z) ∧
      EDP079P4StrongLimit (edp079P4SpaceMeasure L) 2
        (fun n x => edp079GalerkinApproximationX
          ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily (X n).1 x)
        (edp079H02CurvatureCompletionToSlopeLp hL z) ∧
      EDP079P4StrongLimit (edp079P4SpaceMeasure L) 2
        (fun n x => edp079GalerkinApproximationXX
          ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily (X n).1 x)
        (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) ∧
      EDP079P4StrongLimit (edp079P4SpaceMeasure L) 2
        (fun n x => edp079GalerkinApproximation
          ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily (X n).2 x) v₀ := by
  let F := edp079ConcreteBiharmonicSpectralFamily hL
  let E := edp079ExactTotalEnergy L ρ ε c P (edp079H02CurvatureCompletionToValueLp hL z)
    (edp079H02CurvatureCompletionToSlopeLp hL z) (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) v₀
  have hmargin : ∃ δ > 0, 4 * |c| * L *
      (2 * ((max (L * P 0) E + δ) *
        Real.exp ((|κ| * L / Real.sqrt (ρ * ε)) * T)) / ε) *
        edp079VirialA2Constant < ε := by
    let f : ℝ → ℝ := fun D => 4 * |c| * L *
      (2 * (D * Real.exp ((|κ| * L / Real.sqrt (ρ * ε)) * T)) / ε) *
        edp079VirialA2Constant
    have hcont : Continuous f := by dsimp [f]; fun_prop
    have hevent : ∀ᶠ D in 𝓝 (max (L * P 0) E), f D < ε :=
      hcont.continuousAt.eventually (Iio_mem_nhds hsmall)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hevent
    refine ⟨r / 2, by positivity, ?_⟩
    apply hball
    rw [Metric.mem_ball, Real.dist_eq]
    have hr' : 0 < r / 2 := by positivity
    rw [show max (L * P 0) E + r / 2 - max (L * P 0) E = r / 2 by ring, abs_of_pos hr']
    linarith
  obtain ⟨δ, hδ, hsmall'⟩ := hmargin
  obtain ⟨X, hU, hP₀, hW, hV⟩ := edp079P9_energy_prepared hL z v₀
  obtain ⟨a, ha⟩ := edp079P9_finite_time_trajectory_family hL hT ρ ν γ ε κ c
    P Vprime hρ hε hc hν.le hγ hP hPnonneg hVp X
  have hd (n : ℕ) : (a n).d 0 = (X n).1 := congrArg Prod.fst (ha n).1
  have hv (n : ℕ) : (a n).dVelocity 0 = (X n).2 := congrArg Prod.snd (ha n).1
  have hdata : EDP079P5PreparedData F a (edp079H02CurvatureCompletionToValueLp hL z)
      (edp079H02CurvatureCompletionToSlopeLp hL z) z v₀ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [edp079P3DisplacementField, edp079GalerkinField, hd] using hU
    · simpa only [edp079P3SlopeField, edp079GalerkinFieldX, hd] using hP₀
    · simpa only [edp079P3CurvatureField, edp079GalerkinFieldXX, hd] using hW
    · simpa only [edp079P4VelocityField, edp079GalerkinFieldT, hv] using hV
  have hPc : Continuous P :=
    (show Differentiable ℝ P from fun y => (hP y).differentiableAt).continuous
  have henergy := edp079P5_prepared_initial_energy_tendsto F a hL ρ ε c hPc hdata
  have hphase : Tendsto (fun n => edp079GalerkinPhaseEnergy
      (F.finite n).toEDP079IntervalIndependentGalerkinFamily ρ ε c P (X n)) atTop (𝓝 E) := by
    apply henergy.congr
    intro n
    simp [edp079GalerkinEnergy, edp079ExactEnergyDensity,
      edp079GalerkinPhaseEnergy, edp079GalerkinDiscreteEnergy,
      edp079ContinuousTotalEnergy, edp079ContinuousTotalEnergyDensity,
      edp079ContinuousIndurationDensity,
      edp079GalerkinDisplacementField, edp079GalerkinVelocityField,
      edp079GalerkinDisplacementFieldX, edp079GalerkinDisplacementFieldXX,
      edp079GalerkinField, edp079GalerkinFieldT, edp079GalerkinFieldX,
      edp079GalerkinFieldXX, hd, hv]
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hphase.eventually_lt_const
    (show E < E + δ from lt_add_of_pos_right E hδ))
  let X' : ∀ n, EDP079GalerkinPhase n := fun n => if n < N then (0,0) else X n
  have hU' : EDP079P4StrongLimit (edp079P4SpaceMeasure L) 2
      (fun n x => edp079GalerkinApproximation
        (F.finite n).toGalerkinFamily (X' n).1 x) (edp079H02CurvatureCompletionToValueLp hL z) := by
    convert edp079P9_strong_zero_prefix N hU using 1
    funext n x
    by_cases hn : n < N <;> simp [X', F, hn, edp079GalerkinApproximation]
  have hP' : EDP079P4StrongLimit (edp079P4SpaceMeasure L) 2
      (fun n x => edp079GalerkinApproximationX
        (F.finite n).toGalerkinFamily (X' n).1 x) (edp079H02CurvatureCompletionToSlopeLp hL z) := by
    convert edp079P9_strong_zero_prefix N hP₀ using 1
    funext n x
    by_cases hn : n < N <;> simp [X', F, hn, edp079GalerkinApproximationX]
  have hW' : EDP079P4StrongLimit (edp079P4SpaceMeasure L) 2
      (fun n x => edp079GalerkinApproximationXX
        (F.finite n).toGalerkinFamily (X' n).1 x) (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) := by
    convert edp079P9_strong_zero_prefix N hW using 1
    funext n x
    by_cases hn : n < N <;> simp [X', F, hn, edp079GalerkinApproximationXX]
  have hV' : EDP079P4StrongLimit (edp079P4SpaceMeasure L) 2
      (fun n x => edp079GalerkinApproximation
        (F.finite n).toGalerkinFamily (X' n).2 x) v₀ := by
    convert edp079P9_strong_zero_prefix N hV using 1
    funext n x
    by_cases hn : n < N <;> simp [X', F, hn, edp079GalerkinApproximation]
  have hInit n : edp079GalerkinPhaseEnergy (F.finite n).toEDP079IntervalIndependentGalerkinFamily
      ρ ε c P (X' n) ≤ max (L * P 0) E + δ := by
    by_cases hn : n < N
    · rw [show X' n = (0,0) by simp [X', hn], edp079P9_zero_phase_energy]
      exact (le_max_left _ _).trans (le_add_of_nonneg_right hδ.le)
    · rw [show X' n = X n by simp [X', hn]]
      exact (hN n (Nat.le_of_not_gt hn)).le.trans (add_le_add (le_max_right _ _) le_rfl)
  exact ⟨max (L * P 0) E + δ, X', hInit, hsmall', hU', hP', hW', hV'⟩

/-- Every completed energy datum gives a P9 realization with its full integrated
energy law under the explicit smallness condition. -/
theorem edp079P9_full_ses_energy_realization_of_exact_smallness
    {L T : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c : ℝ} (hρ : 0 < ρ) (hν : 0 < ν)
    (hγ : 0 ≤ γ) (hε : 0 < ε) (hc : 0 ≤ c)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hPnonneg : ∀ y, 0 ≤ P y) (hVp : ContDiff ℝ 1 Vprime)
    (z : edp079H02CurvatureCompletion hL) (v₀ : Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hsmall : 4 * |c| * L *
      (2 * ((max (L * P 0)
        (edp079ExactTotalEnergy L ρ ε c P (edp079H02CurvatureCompletionToValueLp hL z)
          (edp079H02CurvatureCompletionToSlopeLp hL z) (z : Lp ℝ 2 (edp079P4SpaceMeasure L))
          v₀)) * Real.exp ((|κ| * L / Real.sqrt (ρ * ε)) * T)) / ε) *
        edp079VirialA2Constant < ε) :
    ∃ (a : ∀ n, EDP079GalerkinTrajectory n)
      (s : ℕ → ℕ) (u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)),
      EDP079P4ModalLimit (edp079ConcreteBiharmonicSpectralFamily hL) a hL
        ρ ν γ ε κ c Vprime (edp079H02CurvatureCompletionToValueLp hL z) v₀ s u p w v q ∧
      EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime
        (edp079H02CurvatureCompletionToValueLp hL z) v₀ u p w v q ∧
      EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
        T ρ ν γ ε κ c Vprime P (edp079H02CurvatureCompletionToValueLp hL z) v₀
        (edp079ExactTotalEnergy L ρ ε c P (edp079H02CurvatureCompletionToValueLp hL z)
          (edp079H02CurvatureCompletionToSlopeLp hL z) (z : Lp ℝ 2 (edp079P4SpaceMeasure L))
          v₀) u p w v q ∧
      WeakIntegralPDEMasterTheorem ∧
      EDP079P7FullIntegratedEnergy (edp079ConcreteBiharmonicSpectralFamily hL)
        ρ ν γ ε κ c
        (edp079ExactTotalEnergy L ρ ε c P (edp079H02CurvatureCompletionToValueLp hL z)
          (edp079H02CurvatureCompletionToSlopeLp hL z) (z : Lp ℝ 2 (edp079P4SpaceMeasure L))
          v₀) P u p w v q := by
  obtain ⟨E₀, X, hInit, hsmall', hU, hP₀, hW, hV⟩ :=
    edp079P9_energy_prepared_with_exact_smallness hL hT hρ hν hγ hε hc
      hP hPnonneg hVp z v₀ hsmall
  exact edp079P9_full_ses_realization_of_prepared_initial_phases hL hT hρ hν hγ hε hc
    hP hPnonneg hVp X hInit hsmall' hU hP₀ hW hV

/-- Every completed energy datum gives a P9 realization if the explicit virial
smallness condition holds for the larger of its exact energy and the zero-phase energy. -/
theorem edp079P9_energy_realization_of_exact_smallness
    {L T : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c : ℝ} (hρ : 0 < ρ) (hν : 0 < ν)
    (hγ : 0 ≤ γ) (hε : 0 < ε) (hc : 0 ≤ c)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hPnonneg : ∀ y, 0 ≤ P y) (hVp : ContDiff ℝ 1 Vprime)
    (z : edp079H02CurvatureCompletion hL) (v₀ : Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hsmall : 4 * |c| * L *
      (2 * ((max (L * P 0)
        (edp079ExactTotalEnergy L ρ ε c P (edp079H02CurvatureCompletionToValueLp hL z)
          (edp079H02CurvatureCompletionToSlopeLp hL z) (z : Lp ℝ 2 (edp079P4SpaceMeasure L))
          v₀)) * Real.exp ((|κ| * L / Real.sqrt (ρ * ε)) * T)) / ε) *
        edp079VirialA2Constant < ε) :
    ∃ (a : ∀ n, EDP079GalerkinTrajectory n)
      (s : ℕ → ℕ) (u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)),
      EDP079P4ModalLimit (edp079ConcreteBiharmonicSpectralFamily hL) a hL
        ρ ν γ ε κ c Vprime (edp079H02CurvatureCompletionToValueLp hL z) v₀ s u p w v q ∧
      EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime
        (edp079H02CurvatureCompletionToValueLp hL z) v₀ u p w v q ∧
      EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
        T ρ ν γ ε κ c Vprime P (edp079H02CurvatureCompletionToValueLp hL z) v₀
        (edp079ExactTotalEnergy L ρ ε c P (edp079H02CurvatureCompletionToValueLp hL z)
          (edp079H02CurvatureCompletionToSlopeLp hL z) (z : Lp ℝ 2 (edp079P4SpaceMeasure L))
          v₀) u p w v q ∧
      WeakIntegralPDEMasterTheorem := by
  obtain ⟨a,s,u,p,w,v,q,hM,hweak,hP7,hmaster,_⟩ :=
    edp079P9_full_ses_energy_realization_of_exact_smallness
      hL hT hρ hν hγ hε hc hP hPnonneg hVp z v₀ hsmall
  exact ⟨a,s,u,p,w,v,q,hM,hweak,hP7,hmaster⟩

/-- The exact energy is nonnegative under the coercive sign assumptions. -/
theorem edp079P9_exact_energy_nonneg {L ρ ε c : ℝ} (hL : 0 ≤ L)
    (hρ : 0 ≤ ρ) (hε : 0 ≤ ε) (hc : 0 ≤ c)
    {P : ℝ → ℝ} (hP : ∀ y, 0 ≤ P y) (u p w v : ℝ → ℝ) :
    0 ≤ edp079ExactTotalEnergy L ρ ε c P u p w v := by
  apply intervalIntegral.integral_nonneg hL
  intro x _
  dsimp [edp079ExactEnergyDensity]
  have hp := hP (u x)
  positivity

/-- With zero baseline potential, full SES energy control requires only
smallness of the exact energy of the prescribed initial datum. -/
theorem edp079P9_full_ses_energy_realization_zero_baseline
    {L T : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c : ℝ} (hρ : 0 < ρ) (hν : 0 < ν)
    (hγ : 0 ≤ γ) (hε : 0 < ε) (hc : 0 ≤ c)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hPnonneg : ∀ y, 0 ≤ P y) (hPzero : P 0 = 0) (hVp : ContDiff ℝ 1 Vprime)
    (z : edp079H02CurvatureCompletion hL) (v₀ : Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hsmall : 4 * |c| * L *
      (2 * ((edp079ExactTotalEnergy L ρ ε c P (edp079H02CurvatureCompletionToValueLp hL z)
        (edp079H02CurvatureCompletionToSlopeLp hL z) (z : Lp ℝ 2 (edp079P4SpaceMeasure L))
        v₀) * Real.exp ((|κ| * L / Real.sqrt (ρ * ε)) * T)) / ε) *
        edp079VirialA2Constant < ε) :
    ∃ (a : ∀ n, EDP079GalerkinTrajectory n)
      (s : ℕ → ℕ) (u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)),
      EDP079P4ModalLimit (edp079ConcreteBiharmonicSpectralFamily hL) a hL
        ρ ν γ ε κ c Vprime (edp079H02CurvatureCompletionToValueLp hL z) v₀ s u p w v q ∧
      EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime
        (edp079H02CurvatureCompletionToValueLp hL z) v₀ u p w v q ∧
      EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
        T ρ ν γ ε κ c Vprime P (edp079H02CurvatureCompletionToValueLp hL z) v₀
        (edp079ExactTotalEnergy L ρ ε c P (edp079H02CurvatureCompletionToValueLp hL z)
          (edp079H02CurvatureCompletionToSlopeLp hL z) (z : Lp ℝ 2 (edp079P4SpaceMeasure L))
          v₀) u p w v q ∧
      WeakIntegralPDEMasterTheorem ∧
      EDP079P7FullIntegratedEnergy (edp079ConcreteBiharmonicSpectralFamily hL)
        ρ ν γ ε κ c
        (edp079ExactTotalEnergy L ρ ε c P (edp079H02CurvatureCompletionToValueLp hL z)
          (edp079H02CurvatureCompletionToSlopeLp hL z) (z : Lp ℝ 2 (edp079P4SpaceMeasure L))
          v₀) P u p w v q := by
  have hE := edp079P9_exact_energy_nonneg hL.le hρ.le hε.le hc hPnonneg
    (edp079H02CurvatureCompletionToValueLp hL z)
    (edp079H02CurvatureCompletionToSlopeLp hL z)
    (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) v₀
  apply edp079P9_full_ses_energy_realization_of_exact_smallness hL hT hρ hν hγ hε hc
    hP hPnonneg hVp z v₀
  simpa only [hPzero, mul_zero, max_eq_right hE] using hsmall

/-- Linear bending gives the full integrated spectral energy law for every
energy datum, without a smallness condition, even with potential and transport. -/
theorem edp079P9_full_ses_linear_energy_realization
    {L T : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ : ℝ} (hρ : 0 < ρ) (hν : 0 < ν)
    (hγ : 0 ≤ γ) (hε : 0 < ε)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hPnonneg : ∀ y, 0 ≤ P y) (hVp : ContDiff ℝ 1 Vprime)
    (z : edp079H02CurvatureCompletion hL) (v₀ : Lp ℝ 2 (edp079P4SpaceMeasure L)) :
    ∃ (a : ∀ n, EDP079GalerkinTrajectory n)
      (s : ℕ → ℕ) (u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)),
      EDP079P4ModalLimit (edp079ConcreteBiharmonicSpectralFamily hL) a hL
        ρ ν γ ε κ 0 Vprime (edp079H02CurvatureCompletionToValueLp hL z) v₀ s u p w v q ∧
      EDP079P4WeakSolution T L ρ ν γ ε κ 0 Vprime
        (edp079H02CurvatureCompletionToValueLp hL z) v₀ u p w v q ∧
      EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
        T ρ ν γ ε κ 0 Vprime P (edp079H02CurvatureCompletionToValueLp hL z) v₀
        (edp079ExactTotalEnergy L ρ ε 0 P (edp079H02CurvatureCompletionToValueLp hL z)
          (edp079H02CurvatureCompletionToSlopeLp hL z) (z : Lp ℝ 2 (edp079P4SpaceMeasure L))
          v₀) u p w v q ∧
      WeakIntegralPDEMasterTheorem ∧
      EDP079P7FullIntegratedEnergy (edp079ConcreteBiharmonicSpectralFamily hL)
        ρ ν γ ε κ 0
        (edp079ExactTotalEnergy L ρ ε 0 P (edp079H02CurvatureCompletionToValueLp hL z)
          (edp079H02CurvatureCompletionToSlopeLp hL z) (z : Lp ℝ 2 (edp079P4SpaceMeasure L))
          v₀) P u p w v q := by
  apply edp079P9_full_ses_energy_realization_of_exact_smallness hL hT hρ hν hγ hε le_rfl
    hP hPnonneg hVp z v₀
  simpa using hε

/-- If the potential vanishes at zero, virial smallness depends only on
the exact initial energy. -/
theorem edp079P9_energy_realization_zero_baseline
    {L T : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c : ℝ} (hρ : 0 < ρ) (hν : 0 < ν)
    (hγ : 0 ≤ γ) (hε : 0 < ε) (hc : 0 ≤ c)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hPnonneg : ∀ y, 0 ≤ P y) (hPzero : P 0 = 0) (hVp : ContDiff ℝ 1 Vprime)
    (z : edp079H02CurvatureCompletion hL) (v₀ : Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hsmall : 4 * |c| * L *
      (2 * ((edp079ExactTotalEnergy L ρ ε c P (edp079H02CurvatureCompletionToValueLp hL z)
        (edp079H02CurvatureCompletionToSlopeLp hL z) (z : Lp ℝ 2 (edp079P4SpaceMeasure L))
        v₀) * Real.exp ((|κ| * L / Real.sqrt (ρ * ε)) * T)) / ε) *
        edp079VirialA2Constant < ε) :
    ∃ (a : ∀ n, EDP079GalerkinTrajectory n)
      (s : ℕ → ℕ) (u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)),
      EDP079P4ModalLimit (edp079ConcreteBiharmonicSpectralFamily hL) a hL
        ρ ν γ ε κ c Vprime (edp079H02CurvatureCompletionToValueLp hL z) v₀ s u p w v q ∧
      EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime
        (edp079H02CurvatureCompletionToValueLp hL z) v₀ u p w v q ∧
      EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
        T ρ ν γ ε κ c Vprime P (edp079H02CurvatureCompletionToValueLp hL z) v₀
        (edp079ExactTotalEnergy L ρ ε c P (edp079H02CurvatureCompletionToValueLp hL z)
          (edp079H02CurvatureCompletionToSlopeLp hL z) (z : Lp ℝ 2 (edp079P4SpaceMeasure L))
          v₀) u p w v q ∧
      WeakIntegralPDEMasterTheorem := by
  have hE := edp079P9_exact_energy_nonneg hL.le hρ.le hε.le hc hPnonneg
    (edp079H02CurvatureCompletionToValueLp hL z)
    (edp079H02CurvatureCompletionToSlopeLp hL z)
    (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) v₀
  apply edp079P9_energy_realization_of_exact_smallness hL hT hρ hν hγ hε hc
    hP hPnonneg hVp z v₀
  simpa only [hPzero, mul_zero, max_eq_right hE] using hsmall

/-- Linear bending admits a weak solution and a P7 realization for regular
clamped displacement and arbitrary initial `L²` velocity. -/
theorem edp079P9_linear_regular_realization
    {L T : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ : ℝ} (hρ : 0 < ρ) (hν : 0 < ν)
    (hγ : 0 ≤ γ) (hε : 0 < ε)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hPnonneg : ∀ y, 0 ≤ P y) (hVp : ContDiff ℝ 1 Vprime)
    (φ : EDP079RegularClampedTest L) (v₀ : Lp ℝ 2 (edp079P4SpaceMeasure L)) :
    ∃ (a : ∀ n, EDP079GalerkinTrajectory n)
      (s : ℕ → ℕ) (u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)),
      EDP079P4ModalLimit (edp079ConcreteBiharmonicSpectralFamily hL) a hL
        ρ ν γ ε κ 0 Vprime (edp079H02ValueLp hL φ) v₀ s u p w v q ∧
      EDP079P4WeakSolution T L ρ ν γ ε κ 0 Vprime (edp079H02ValueLp hL φ) v₀ u p w v q ∧
      EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
        T ρ ν γ ε κ 0 Vprime P (edp079H02ValueLp hL φ) v₀
        (edp079ExactTotalEnergy L ρ ε 0 P (edp079H02ValueLp hL φ)
          (edp079H02SlopeLp hL φ) (edp079H02CurvatureLp hL φ) v₀) u p w v q ∧
      WeakIntegralPDEMasterTheorem := by
  obtain ⟨Xinit, hU, hP₀, hW, hV⟩ := edp079P9_regular_prepared hL φ v₀
  exact edp079P9_linear_prepared_phase_realization (κ := κ) hL hT hρ hν hγ hε
    hP hPnonneg hVp Xinit hU hP₀ hW hV

/-- In the linear-bending regime, every regular clamped displacement with
zero initial velocity gives a weak solution and a P7 realization. -/
theorem edp079P9_linear_regular_zero_velocity_realization
    {L T : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ : ℝ} (hρ : 0 < ρ) (hν : 0 < ν)
    (hγ : 0 ≤ γ) (hε : 0 < ε)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hPnonneg : ∀ y, 0 ≤ P y) (hVp : ContDiff ℝ 1 Vprime)
    (φ : EDP079RegularClampedTest L) :
    ∃ (a : ∀ n, EDP079GalerkinTrajectory n)
      (s : ℕ → ℕ) (u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)),
      EDP079P4ModalLimit (edp079ConcreteBiharmonicSpectralFamily hL) a hL
        ρ ν γ ε κ 0 Vprime (edp079H02ValueLp hL φ) 0 s u p w v q ∧
      EDP079P4WeakSolution T L ρ ν γ ε κ 0 Vprime (edp079H02ValueLp hL φ) 0 u p w v q ∧
      EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
        T ρ ν γ ε κ 0 Vprime P (edp079H02ValueLp hL φ) 0
        (edp079ExactTotalEnergy L ρ ε 0 P (edp079H02ValueLp hL φ)
          (edp079H02SlopeLp hL φ) (edp079H02CurvatureLp hL φ)
          (0 : Lp ℝ 2 (edp079P4SpaceMeasure L))) u p w v q ∧
      WeakIntegralPDEMasterTheorem := by
  obtain ⟨Xinit, hU, hP₀, hW, hV⟩ := edp079P9_regular_zero_velocity_prepared hL φ
  exact edp079P9_linear_prepared_phase_realization (κ := κ) hL hT hρ hν hγ hε
    hP hPnonneg hVp Xinit hU hP₀ hW hV

private def edp079P9_zeroTrajectory (n : ℕ) : EDP079GalerkinTrajectory n where
  d := fun _ _ => 0
  dVelocity := fun _ _ => 0
  dAcceleration := fun _ _ => 0
  hasDerivAt_d := fun _ _ => hasDerivAt_const _ _
  hasDerivAt_dVelocity := fun _ _ => hasDerivAt_const _ _

/-- The Galerkin hypotheses are inhabited by zero initial data when the force
vanishes at zero. This does not assert existence for arbitrary initial data. -/
theorem edp079P9_zero_data_realization
    {T L ρ ν γ ε κ c : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ) (hε : 0 < ε)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hVp : Continuous Vprime) (hzero : Vprime 0 = 0) :
    ∃ (u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)),
      EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime 0 0 u p w v q ∧
      EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
        T ρ ν γ ε κ c Vprime P 0 0
        (edp079ExactTotalEnergy L ρ ε c P
          (0 : Lp ℝ 2 (edp079P4SpaceMeasure L))
          (0 : Lp ℝ 2 (edp079P4SpaceMeasure L))
          (0 : Lp ℝ 2 (edp079P4SpaceMeasure L))
          (0 : Lp ℝ 2 (edp079P4SpaceMeasure L))) u p w v q ∧
      WeakIntegralPDEMasterTheorem := by
  have hz : EDP079P4StrongLimit (edp079P4SpaceMeasure L) 2
      (fun (_ : ℕ) (_ : ℝ) => 0) (0 : Lp ℝ 2 (edp079P4SpaceMeasure L)) := by
    apply EDP079P4StrongLimit.of_Lp
      (vN := fun _ => (0 : Lp ℝ 2 (edp079P4SpaceMeasure L)))
      tendsto_const_nhds
    · intro n
      exact Lp.coeFn_zero ℝ 2 (edp079P4SpaceMeasure L)
    · exact Filter.EventuallyEq.rfl
  have hdata : EDP079P5PreparedData
      (edp079ConcreteBiharmonicSpectralFamily hL) edp079P9_zeroTrajectory 0 0 0 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals simpa [edp079P3DisplacementField, edp079P3SlopeField,
      edp079P3CurvatureField, edp079P4VelocityField, edp079GalerkinField,
      edp079GalerkinFieldX, edp079GalerkinFieldXX, edp079GalerkinFieldT,
      edp079GalerkinApproximation, edp079GalerkinApproximationX,
      edp079GalerkinApproximationXX, edp079P9_zeroTrajectory] using hz
  have hs : ∀ n, EDP079GalerkinTrajectorySystem
      ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily
      (edp079P9_zeroTrajectory n) ρ ν γ ε κ c Vprime := by
    intro n t k
    simp [edp079GalerkinTrajectoryModeResidual, edp079GalerkinModeResidual,
      edp079ContinuousWeakResidual, edp079ContinuousWeakResidualDensity,
      edp079GalerkinField, edp079GalerkinFieldX, edp079GalerkinFieldXX,
      edp079GalerkinFieldT, edp079GalerkinFieldTT, edp079GalerkinFieldXT,
      edp079GalerkinApproximation, edp079GalerkinApproximationX,
      edp079GalerkinApproximationXX, edp079P9_zeroTrajectory, hzero]
  have hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        edp079P3CurvatureField (edp079ConcreteBiharmonicSpectralFamily hL)
          edp079P9_zeroTrajectory n (t, x) ^ 2) ≤ 0 := by
    intro n t _
    simp [edp079P3CurvatureField, edp079GalerkinFieldXX,
      edp079GalerkinApproximationXX, edp079P9_zeroTrajectory]
  have hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        edp079P4VelocityField (edp079ConcreteBiharmonicSpectralFamily hL)
          edp079P9_zeroTrajectory n (t, x) ^ 2) ≤ 0 := by
    intro n t _
    simp [edp079P4VelocityField, edp079GalerkinFieldT,
      edp079GalerkinApproximation, edp079P9_zeroTrajectory]
  have hsmall : 4 * |c| * L * (0 : ℝ) * edp079VirialA2Constant < ε := by
    simpa using hε
  obtain ⟨s, u, p, w, v, q, _, hweak, hP7, hmaster⟩ :=
    edp079P9_spectral_realization_of_virial_smallness
      hL hT hρ hν hγ hP hVp edp079P9_zeroTrajectory hs hB hK hsmall hdata
  exact ⟨u, p, w, v, q, hweak, hP7, hmaster⟩

#print axioms edp079P9_continuous_curvature_decomposition
#print axioms edp079P9_curvature_affine_orthogonal_eq_zero
#print axioms edp079P9_affine_orthogonal_curvature
#print axioms edp079P9_orthogonal_curvatures_are_affine
#print axioms edp079P9_curvatureCompletion_iff_affine_orthogonal
#print axioms edp079P9_curvatureCompletion_iff_zero_moments
#print axioms edp079P9_clamped_AC_curvature_mem_completion
#print axioms edp079P9_clamped_AC_primitives_in_completion
#print axioms edp079P9_completion_has_clamped_AC_primitives
#print axioms edp079P9_weak_second_derivative_is_primitive
#print axioms edp079P9_bootstrap_clamped_primitives
#print axioms edp079P9_normalizedCurvatureMode_orthonormal
#print axioms edp079P9_normalizedCurvatureMode_span
#print axioms edp079P9_modalSum_curvature_coordinate
#print axioms edp079P9_spatialDensity_of_curvatureSpan_dense
#print axioms edp079P9_green_eigenvector_has_C1_representative
#print axioms edp079P9_green_eigenvector_curvature_primitive
#print axioms edp079P9_greenEigenvectorClassicalRegularity
#print axioms edp079P9_classical_representative_eq_mode
#print axioms edp079P9_classical_green_eigenvector_classification
#print axioms edp079P9_green_eigenvalues_of_classical_regularity
#print axioms edp079P9_modal_density_of_classical_regularity
#print axioms edp079P9_spatialDensity_of_classical_regularity
#print axioms edp079P9_green_eigenvector_classification
#print axioms edp079P9_green_eigenvector_classical_ode
#print axioms edp079P9_green_eigenvalues_exhaustive
#print axioms edp079P9_spatialDensity
#print axioms edp079P9_biharmonicCompleteness
#print axioms edp079P9_end_to_end_without_completeness_assumption
#print axioms edp079P9_spectral_realization_of_virial_smallness
#print axioms edp079P9_spectral_realization_of_energy_bound
#print axioms edp079P9_energy_bound_of_lyapunov
#print axioms edp079P9_spectral_realization_of_initial_energy
#print axioms edp079P9_energy_bound_of_gronwall
#print axioms edp079P9_spectral_realization_of_initial_energy_gronwall
#print axioms edp079P9_spectral_realization_linear_bending
#print axioms edp079P9_finite_time_trajectory
#print axioms edp079P9_finite_time_trajectory_family
#print axioms edp079P9_spectral_realization_of_energy_bound_on_interval
#print axioms edp079P9_full_ses_realization_of_energy_bound_on_interval
#print axioms edp079P9_full_ses_realization_of_prepared_initial_phases
#print axioms edp079P9_full_ses_energy_realization_of_exact_smallness
#print axioms edp079P9_full_ses_energy_realization_zero_baseline
#print axioms edp079P9_full_ses_linear_energy_realization
#print axioms edp079P9_realization_of_prepared_initial_phases
#print axioms edp079P9_linear_prepared_phase_realization
#print axioms edp079P9_regular_zero_velocity_prepared
#print axioms edp079P9_velocity_prepared
#print axioms edp079P9_regular_prepared
#print axioms edp079P9_energy_prepared
#print axioms edp079P9_linear_energy_realization
#print axioms edp079P9_quadratic_energy_ses_realization
#print axioms edp079P9_energy_realization_under_smallness
#print axioms edp079P9_energy_realization_of_exact_smallness
#print axioms edp079P9_energy_realization_zero_baseline
#print axioms edp079P9_linear_regular_realization
#print axioms edp079P9_linear_regular_zero_velocity_realization
#print axioms edp079P9_zero_data_realization

end EDP079

module

public import MCDS.EDP079IntrinsicSpectralP9
public import MCDS.EDP079IntrinsicIndurationP9

@[expose] public section

open Filter MeasureTheory SpectralEvolutionSystem Topology
open scoped InnerProductSpace Real lp ContDiff

namespace EDP079

/-- Strong space-time `L²` convergence admits a subsequence whose squared
spatial slice errors converge to zero for almost every time. -/
theorem edp079P4_strong_convergence_slice_errors
    {T L : ℝ} {f : ℕ → ℝ × ℝ → ℝ}
    {g : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (hf : ∀ n, MemLp (f n) 2 (edp079P3SpacetimeMeasure T L))
    (hconv : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 g)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧
      ∀ᵐ t ∂edp079P4SpaceMeasure T,
        Tendsto (fun n => ∫ x, (f (s n) (t, x) - g (t, x)) ^ 2
          ∂edp079P4SpaceMeasure L) atTop (𝓝 0) := by
  let d n t := ∫ x, (f n (t, x) - g (t, x)) ^ 2 ∂edp079P4SpaceMeasure L
  have hm n := (hf n).sub (Lp.memLp g)
  have hd n : Integrable (d n) (edp079P4SpaceMeasure T) :=
    (hm n).integrable_sq.integral_prod_left
  have hnorm n : ‖(hd n).toL1 (d n)‖ = ‖(hf n).toLp (f n) - g‖ ^ 2 := by
    rw [L1.norm_eq_integral_norm]
    calc
      _ = ∫ t, d n t ∂edp079P4SpaceMeasure T :=
        integral_congr_ae ((hd n).coeFn_toL1.mono fun t ht => by
          rw [ht, Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)])
      _ = ‖(hm n).toLp _‖ ^ 2 := by
        rw [edp079_memLp_norm_sq_integral]
        exact (integral_prod (μ := edp079P4SpaceMeasure T)
          (ν := edp079P4SpaceMeasure L) _ (hm n).integrable_sq).symm
      _ = _ := by rw [MemLp.toLp_sub (hf n) (Lp.memLp g), Lp.toLp_coeFn]
  have hdlim : Tendsto (fun n => (hd n).toL1 (d n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [hnorm]
    simpa only [dist_eq_norm, zero_pow (by decide : 2 ≠ 0)] using
      (tendsto_iff_dist_tendsto_zero.1 hconv).pow 2
  have hdmeasure : TendstoInMeasure (edp079P4SpaceMeasure T) d atTop 0 :=
    TendstoInMeasure.congr (fun n => (hd n).coeFn_toL1) (Lp.coeFn_zero ℝ 1 _)
      (tendstoInMeasure_of_tendsto_Lp hdlim)
  exact hdmeasure.exists_seq_tendsto_ae

/-- Vanishing squared `L²` error implies convergence of the corresponding
spatial equivalence classes. -/
theorem edp079P4_slice_Lp_convergence_of_errors
    {L : ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ n, MemLp (f n) 2 (edp079P4SpaceMeasure L))
    (hg : MemLp g 2 (edp079P4SpaceMeasure L))
    (hconv : Tendsto (fun n => ∫ x, (f n x - g x) ^ 2
      ∂edp079P4SpaceMeasure L) atTop (𝓝 0)) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
  have hnorm n : ‖(hf n).toLp (f n) - hg.toLp g‖ ^ 2 =
      ∫ x, (f n x - g x) ^ 2 ∂edp079P4SpaceMeasure L := by
    rw [← MemLp.toLp_sub (hf n) hg, edp079_memLp_norm_sq_integral]
    rfl
  apply (tendsto_iff_dist_tendsto_zero).2
  have hsqrt := hconv.sqrt
  simp only [Real.sqrt_zero] at hsqrt
  convert hsqrt using 1
  ext n
  rw [dist_eq_norm, ← hnorm, Real.sqrt_sq (norm_nonneg _)]

/-- The completed Sobolev triplets are sequentially closed in the product
of the three spatial `L²` spaces. -/
theorem edp079P9_sobolev_triplet_closed_under_limit
    {L : ℝ} (hL : 0 < L)
    (f : ℕ → edp079P9SpatialLp L × edp079P9SpatialLp L × edp079P9SpatialLp L)
    (v : edp079P9SpatialLp L × edp079P9SpatialLp L × edp079P9SpatialLp L)
    (hf : ∀ n, f n ∈ (edp079P9SobolevTripletMap hL).range)
    (hconv : Tendsto f atTop (𝓝 v)) :
    v ∈ (edp079P9SobolevTripletMap hL).range := by
  choose z hz using hf
  have hwconv : Tendsto (fun n => (z n : edp079P9SpatialLp L)) atTop (𝓝 v.2.2) := by
    have heq : (fun n => (z n : edp079P9SpatialLp L)) =
        (fun n => (f n).2.2) := by
      funext n
      exact congrArg (fun p => p.2.2) (hz n)
    rw [heq]
    exact (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hconv
  have hw : v.2.2 ∈ edp079H02CurvatureCompletion hL :=
    (edp079H02CurvatureCore hL).isClosed_topologicalClosure.mem_of_tendsto
      hwconv (Eventually.of_forall fun n => (z n).property)
  let zv : edp079H02CurvatureCompletion hL := ⟨v.2.2, hw⟩
  have hzconv : Tendsto z atTop (𝓝 zv) := tendsto_subtype_rng.2 hwconv
  have hu : edp079H02CurvatureCompletionToValueLp hL zv = v.1 := by
    apply tendsto_nhds_unique
      ((edp079H02CurvatureCompletionToValueLp hL).continuous.tendsto zv |>.comp hzconv)
    have heq : (fun n => edp079H02CurvatureCompletionToValueLp hL (z n)) =
        (fun n => (f n).1) := by
      funext n
      exact congrArg Prod.fst (hz n)
    rw [show (edp079H02CurvatureCompletionToValueLp hL) ∘ z =
      (fun n => edp079H02CurvatureCompletionToValueLp hL (z n)) from rfl, heq]
    exact continuous_fst.continuousAt.tendsto.comp hconv
  have hp : edp079H02CurvatureCompletionToSlopeLp hL zv = v.2.1 := by
    apply tendsto_nhds_unique
      ((edp079H02CurvatureCompletionToSlopeLp hL).continuous.tendsto zv |>.comp hzconv)
    have heq : (fun n => edp079H02CurvatureCompletionToSlopeLp hL (z n)) =
        (fun n => (f n).2.1) := by
      funext n
      exact congrArg (fun p => p.2.1) (hz n)
    rw [show (edp079H02CurvatureCompletionToSlopeLp hL) ∘ z =
      (fun n => edp079H02CurvatureCompletionToSlopeLp hL (z n)) from rfl, heq]
    exact (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hconv
  refine ⟨zv, ?_⟩
  change (edp079H02CurvatureCompletionToValueLp hL zv,
    edp079H02CurvatureCompletionToSlopeLp hL zv, (zv : edp079P9SpatialLp L)) = v
  exact Prod.ext hu (Prod.ext hp rfl)

/-- A fixed-time finite Galerkin field is a regular clamped test. -/
def edp079P4GalerkinSliceTest {L : ℝ}
    (F : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (n : ℕ) (t : ℝ) :
    EDP079RegularClampedTest L where
  phi := fun x => edp079P3DisplacementField F a n (t, x)
  phix := fun x => edp079P3SlopeField F a n (t, x)
  phixx := fun x => edp079P3CurvatureField F a n (t, x)
  phi_continuousOn := edp079GalerkinApproximation_continuousOn
    (F.finite n).toEDP079IntervalIndependentGalerkinFamily ((a n).d t)
  phix_continuousOn := edp079GalerkinApproximationX_continuousOn
    (F.finite n).toEDP079IntervalIndependentGalerkinFamily ((a n).d t)
  phixx_continuousOn := edp079GalerkinApproximationXX_continuousOn
    (F.finite n).toEDP079IntervalIndependentGalerkinFamily ((a n).d t)
  hasDerivAt_phi := edp079GalerkinField_spatial_hasDerivAt
    (F.finite n).toGalerkinFamily (a n) t
  hasDerivAt_phix := edp079GalerkinApproximationX_hasDerivAt
    (F.finite n).toGalerkinFamily ((a n).d t)
  phi_zero_left := edp079GalerkinApproximation_zero_left _ _
  phi_zero_right := edp079GalerkinApproximation_zero_right _ _
  phix_zero_left := edp079GalerkinApproximationX_zero_left _ _
  phix_zero_right := edp079GalerkinApproximationX_zero_right _ _

/-- The actual P4 limit slices belong to the completed Sobolev energy
space. Strong convergence supplies one common subsequence for all three
components; closedness then passes the clamped traces to the limit. -/
theorem EDP079P4ModalLimit.sobolev_slices
    {T L ρ ν γ ε κ c : ℝ} {hL : 0 < L}
    {F : EDP079SpectralEigenGalerkinFamily L}
    {a : ∀ n, EDP079GalerkinTrajectory n}
    {Vprime : ℝ → ℝ} {u₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q) :
    ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ U P W : edp079P9SpatialLp L,
        (U, P, W) ∈ (edp079P9SobolevTripletMap hL).range ∧
        (∀ᵐ x ∂edp079P4SpaceMeasure L,
          u (t, x) = U x ∧ p (t, x) = P x ∧ w (t, x) = W x) := by
  let fu n := edp079P3DisplacementField F a (s n)
  let fp n := edp079P3SlopeField F a (s n)
  let fw n := edp079P3CurvatureField F a (s n)
  have hu n : MemLp (fu n) 2 (edp079P3SpacetimeMeasure T L) :=
    edp079P3DisplacementField_memLp F a T (s n)
  have hp n : MemLp (fp n) 2 (edp079P3SpacetimeMeasure T L) :=
    edp079P3SlopeField_memLp F a T (s n)
  have hw n : MemLp (fw n) 2 (edp079P3SpacetimeMeasure T L) :=
    edp079P3CurvatureField_memLp hL.le F a T (s n)
  obtain ⟨i, hi, hui⟩ := edp079P4_strong_convergence_slice_errors hu M.displacement
  obtain ⟨j, hj, hpj⟩ := edp079P4_strong_convergence_slice_errors
    (fun n => hp (i n)) (M.slope.comp hi.tendsto_atTop)
  obtain ⟨k, hk, hwk⟩ := edp079P4_strong_convergence_slice_errors
    (fun n => hw (i (j n))) (M.curvature.comp (hi.comp hj).tendsto_atTop)
  filter_upwards [hui, hpj, hwk, edp079P4_memLp_slices (Lp.memLp u),
    edp079P4_memLp_slices (Lp.memLp p), edp079P4_memLp_slices (Lp.memLp w)]
    with t hut hpt hwt hU hP hW
  let test n := edp079P4GalerkinSliceTest F a (s (i (j (k n)))) t
  let U := hU.toLp (fun x => u (t, x))
  let P := hP.toLp (fun x => p (t, x))
  let W := hW.toLp (fun x => w (t, x))
  have huc : Tendsto (fun n => edp079H02ValueLp hL (test n)) atTop (𝓝 U) :=
    edp079P4_slice_Lp_convergence_of_errors
      (fun n => edp079H02ValueMemLp hL (test n)) hU
      (hut.comp (hj.comp hk).tendsto_atTop)
  have hpc : Tendsto (fun n => edp079H02SlopeLp hL (test n)) atTop (𝓝 P) :=
    edp079P4_slice_Lp_convergence_of_errors
      (fun n => edp079H02SlopeMemLp hL (test n)) hP
      (hpt.comp hk.tendsto_atTop)
  have hwc : Tendsto (fun n => edp079H02CurvatureLp hL (test n)) atTop (𝓝 W) :=
    edp079P4_slice_Lp_convergence_of_errors
      (fun n => edp079H02CurvatureMemLp hL (test n)) hW hwt
  have hmem n :
      (edp079H02ValueLp hL (test n), edp079H02SlopeLp hL (test n),
        edp079H02CurvatureLp hL (test n)) ∈ (edp079P9SobolevTripletMap hL).range := by
    let z := edp079H02CurvatureCoreIntoCompletion hL
      ⟨edp079H02CurvatureLp hL (test n), Submodule.subset_span ⟨test n, rfl⟩⟩
    refine ⟨z, ?_⟩
    change (edp079H02CurvatureCompletionToValueLp hL z,
      edp079H02CurvatureCompletionToSlopeLp hL z, (z : edp079P9SpatialLp L)) = _
    rw [edp079H02_regular_curvatureCompletionToValueLp,
      edp079H02_regular_curvatureCompletionToSlopeLp]
    rfl
  refine ⟨U, P, W, edp079P9_sobolev_triplet_closed_under_limit hL _ _ hmem
    (huc.prodMk_nhds (hpc.prodMk_nhds hwc)), ?_⟩
  filter_upwards [hU.coeFn_toLp, hP.coeFn_toLp, hW.coeFn_toLp] with x hx hy hz
  exact ⟨hx.symm, hy.symm, hz.symm⟩

/-- Every fixed spectral state admits space-time `L²` slope and curvature
slices satisfying the projection hypothesis on any finite time interval.
No evolution equation is asserted. -/
theorem edp079P7_stationary_projection_slices_exist
    {L ε : ℝ} (hL : 0 < L) (T : ℝ) (X : SpectralPhaseSpace) :
    ∃ p w : Lp ℝ 2 (edp079P3SpacetimeMeasure T L),
      ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ᵐ x ∂edp079P4SpaceMeasure L,
        p (t, x) = edp079SpectralSlopeBounded (ε := ε) hL X x ∧
        w (t, x) =
          (((edp079SpectralCurvature (ε := ε) hL X :
            edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x) := by
  let s := edp079H02CurvatureCompletionToSlopeLp hL
    (edp079SpectralCurvature (ε := ε) hL X)
  let z : Lp ℝ 2 (edp079P4SpaceMeasure L) :=
    (edp079SpectralCurvature (ε := ε) hL X : edp079H02CurvatureCompletion hL)
  let hs := (Lp.memLp s).comp_snd (edp079P4SpaceMeasure T)
  let hz := (Lp.memLp z).comp_snd (edp079P4SpaceMeasure T)
  let p : Lp ℝ 2 (edp079P3SpacetimeMeasure T L) := hs.toLp (fun y => s y.2)
  let w : Lp ℝ 2 (edp079P3SpacetimeMeasure T L) := hz.toLp (fun y => z y.2)
  refine ⟨p, w, ?_⟩
  have hp := Measure.ae_ae_of_ae_prod (μ := edp079P4SpaceMeasure T)
    (ν := edp079P4SpaceMeasure L) hs.coeFn_toLp
  have hw := Measure.ae_ae_of_ae_prod (μ := edp079P4SpaceMeasure T)
    (ν := edp079P4SpaceMeasure L) hz.coeFn_toLp
  filter_upwards [hp, hw] with t hpt hwt
  filter_upwards [hpt, hwt, edp079_spectral_slope_bounded_ae (ε := ε) hL X]
    with x hpx hwx hsx
  exact ⟨hpx.trans hsx, hwx⟩

/-- Modal identification and Sobolev membership imply the projection
hypothesis used by the P7 induration bridge, for almost every time slice. -/
theorem edp079P7_projection_slices_of_sobolev_modal
    {T L ε : ℝ} (hL : 0 < L)
    (p w : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (X : ℝ → SpectralPhaseSpace)
    (hslices : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ U P W : edp079P9SpatialLp L,
        (U, P, W) ∈ (edp079P9SobolevTripletMap hL).range ∧
        (∀ k, ⟪edp079SpectralValueBasis hL k, U⟫_ℝ =
          edp079SpectralAmplitude (L := L) (ε := ε) (X t) k) ∧
        (∀ᵐ x ∂edp079P4SpaceMeasure L,
          p (t, x) = P x ∧ w (t, x) = W x)) :
    ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ᵐ x ∂edp079P4SpaceMeasure L,
      p (t, x) = edp079SpectralSlopeBounded (ε := ε) hL (X t) x ∧
      w (t, x) =
        (((edp079SpectralCurvature (ε := ε) hL (X t) :
          edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x) := by
  filter_upwards [hslices] with t ht
  obtain ⟨U, P, W, htriplet, hcoeff, hslice⟩ := ht
  obtain ⟨_, hp, hw⟩ :=
    edp079_spectral_sobolev_triplet_of_modal_coefficients hL (X t) U P W htriplet hcoeff
  rw [hp, hw] at hslice
  filter_upwards [hslice, edp079_spectral_slope_bounded_ae (ε := ε) hL (X t)]
    with x hx hs
  exact ⟨hx.1.trans hs, hx.2⟩

/-- The `L²` coefficient of a slice is its P7 integral coefficient. -/
theorem edp079P7_slice_inner_eq_coefficient
    {T L : ℝ} (hL : 0 < L)
    (f : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)) (t : ℝ)
    (hf : MemLp (fun x => f (t, x)) 2 (edp079P4SpaceMeasure L)) (k : ℕ) :
    ⟪edp079SpectralValueBasis hL k, hf.toLp (fun x => f (t, x))⟫_ℝ =
      edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) f k t := by
  rw [edp079_spectralValueBasis_apply, L2.inner_def, edp079P7Coeff]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, (edp079H02ValueMemLp hL (clampedTestMode hL k)).coeFn_toLp]
    with x hx hmode
  change (edp079H02ValueLp hL (clampedTestMode hL k)) x =
    (clampedTestMode hL k).phi x at hmode
  rw [Real.inner_apply, hmode, hx]
  change (clampedTestMode hL k).phi x * f (t, x) =
    f (t, x) * (clampedTestMode hL k).phi x
  ring

/-- Matching P7 coefficients reconstructs both displacement and velocity
almost everywhere, without requiring pointwise differentiability in space. -/
theorem edp079P7_displacement_velocity_projection_of_coefficients
    {T L ε ρ : ℝ} (hL : 0 < L)
    (u v : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (X : ℝ → SpectralPhaseSpace)
    (hcoeff : ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ k,
      edp079SpectralAmplitude (L := L) (ε := ε) (X t) k =
        edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) u k t ∧
      edp079SpectralVelocityAmplitude (ρ := ρ) (X t) k =
        edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) v k t) :
    ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ᵐ x ∂edp079P4SpaceMeasure L,
      u (t, x) = edp079SpectralDisplacement (ε := ε) hL (X t) x ∧
      v (t, x) = edp079SpectralVelocity (ρ := ρ) hL (X t) x := by
  filter_upwards [hcoeff, edp079P4_memLp_slices (Lp.memLp u),
    edp079P4_memLp_slices (Lp.memLp v)] with t ht hu hv
  have hU : hu.toLp (fun x => u (t, x)) = edp079SpectralDisplacement (ε := ε) hL (X t) := by
    apply (edp079SpectralValueBasis hL).repr.injective
    ext k
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
      edp079P7_slice_inner_eq_coefficient, edp079_spectral_displacement_coefficient]
    exact (ht k).1.symm
  have hV : hv.toLp (fun x => v (t, x)) = edp079SpectralVelocity (ρ := ρ) hL (X t) := by
    apply (edp079SpectralValueBasis hL).repr.injective
    ext k
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
      edp079P7_slice_inner_eq_coefficient, edp079_spectral_velocity_coefficient]
    exact (ht k).2.symm
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hx hy
  rw [hU] at hx
  rw [hV] at hy
  exact ⟨hx.symm, hy.symm⟩

/-- A spatial identity for separated tests passes to almost every time
slice for a fixed differentiable spatial test and its derivative. -/
theorem edp079P4_weak_spatial_pair_ae_of_pred
    {T L : ℝ} (hL : 0 < L)
    {v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (P : (ℝ × ℝ → ℝ) → Prop)
    (hspace : ∀ φ φx, EDP079P3SpatialTestPair T L φ φx → P φ →
      (∫ z, q z * φ z ∂edp079P3SpacetimeMeasure T L) =
        -(∫ z, v z * φx z ∂edp079P3SpacetimeMeasure T L))
    (ψ ψx : ℝ → ℝ)
    (hψ : ContinuousOn ψ (Set.uIcc (0 : ℝ) L))
    (hψx : ContinuousOn ψx (Set.uIcc (0 : ℝ) L))
    (hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) L, HasDerivAt ψ (ψx x) x)
    (hP : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → P (fun z => g z.1 * ψ z.2)) :
    ∀ᵐ t ∂edp079P4SpaceMeasure T,
      (∫ x, q (t, x) * ψ x ∂edp079P4SpaceMeasure L) =
        -(∫ x, v (t, x) * ψx x ∂edp079P4SpaceMeasure L) := by
  have hψmem : MemLp ψ 2 (edp079P4SpaceMeasure L) :=
    edp079P4_interval_memLp (hψ.mono Set.Icc_subset_uIcc) 2
  have hψxmem : MemLp ψx 2 (edp079P4SpaceMeasure L) :=
    edp079P4_interval_memLp (hψx.mono Set.Icc_subset_uIcc) 2
  have hqint : Integrable (fun z => q z * ψ z.2)
      (edp079P3SpacetimeMeasure T L) :=
    (Lp.memLp q).integrable_mul (hψmem.comp_snd (edp079P4SpaceMeasure T))
  have hvint : Integrable (fun z => v z * ψx z.2)
      (edp079P3SpacetimeMeasure T L) :=
    (Lp.memLp v).integrable_mul (hψxmem.comp_snd (edp079P4SpaceMeasure T))
  apply ae_eq_of_integral_contDiff_smul_eq hqint.integral_prod_left.locallyIntegrable
    hvint.integral_prod_left.neg.locallyIntegrable
  intro g hg _
  let f : ℝ × ℝ → ℝ := fun z => g z.1 * ψ z.2
  let fx : ℝ × ℝ → ℝ := fun z => g z.1 * ψx z.2
  have hfcont : ContinuousOn f (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) L) := by
    apply (hg.continuous.comp continuous_fst).continuousOn.mul
    apply hψ.comp continuous_snd.continuousOn
    intro z hz
    simpa [Set.uIcc_of_le hL.le] using hz.2
  have hfxcont : ContinuousOn fx (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) L) := by
    apply (hg.continuous.comp continuous_fst).continuousOn.mul
    apply hψx.comp continuous_snd.continuousOn
    intro z hz
    simpa [Set.uIcc_of_le hL.le] using hz.2
  have hpair : EDP079P3SpatialTestPair T L f fx := by
    refine ⟨edp079P3_memLp_of_continuousOn hfcont,
      edp079P3_memLp_of_continuousOn hfxcont, ?_, ?_, ?_⟩
    · intro t ht
      exact hfcont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hx => ⟨ht, hx⟩)
    · intro t ht
      exact hfxcont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hx => ⟨ht, hx⟩)
    · intro t _ x hx
      exact (hderiv x hx).const_mul (g t)
  have htest := hspace f fx hpair (hP g hg)
  have hqtest : Integrable (fun z => q z * f z) (edp079P3SpacetimeMeasure T L) :=
    (Lp.memLp q).integrable_mul hpair.memLp
  have hvtest : Integrable (fun z => v z * fx z) (edp079P3SpacetimeMeasure T L) :=
    (Lp.memLp v).integrable_mul hpair.memLp_x
  have hqeq : (∫ t, g t * (∫ x, q (t, x) * ψ x
      ∂edp079P4SpaceMeasure L) ∂edp079P4SpaceMeasure T) =
      ∫ z, q z * f z ∂edp079P3SpacetimeMeasure T L := by
    change (∫ t, g t * (∫ x, q (t, x) * ψ x
      ∂edp079P4SpaceMeasure L) ∂edp079P4SpaceMeasure T) =
      ∫ z, q z * f z ∂(edp079P4SpaceMeasure T).prod (edp079P4SpaceMeasure L)
    rw [integral_prod (μ := edp079P4SpaceMeasure T)
      (ν := edp079P4SpaceMeasure L) _ hqtest]
    apply integral_congr_ae
    filter_upwards with t
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    dsimp [f]
    ring
  have hveq : (∫ t, g t * (∫ x, v (t, x) * ψx x
      ∂edp079P4SpaceMeasure L) ∂edp079P4SpaceMeasure T) =
      ∫ z, v z * fx z ∂edp079P3SpacetimeMeasure T L := by
    change (∫ t, g t * (∫ x, v (t, x) * ψx x
      ∂edp079P4SpaceMeasure L) ∂edp079P4SpaceMeasure T) =
      ∫ z, v z * fx z ∂(edp079P4SpaceMeasure T).prod (edp079P4SpaceMeasure L)
    rw [integral_prod (μ := edp079P4SpaceMeasure T)
      (ν := edp079P4SpaceMeasure L) _ hvtest]
    apply integral_congr_ae
    filter_upwards with t
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    dsimp [fx]
    ring
  rw [← hqeq, ← hveq] at htest
  simpa only [smul_eq_mul, Pi.neg_apply, mul_neg, integral_neg] using htest

/-- Weak spatial differentiation passes to almost every time slice for a
fixed differentiable spatial test and its derivative. -/
theorem edp079P4_weak_spatial_pair_ae
    {T L : ℝ} (hL : 0 < L)
    {v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (hspace : EDP079P3WeakSpatialDerivative T L v q)
    (ψ ψx : ℝ → ℝ)
    (hψ : ContinuousOn ψ (Set.uIcc (0 : ℝ) L))
    (hψx : ContinuousOn ψx (Set.uIcc (0 : ℝ) L))
    (hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) L, HasDerivAt ψ (ψx x) x) :
    ∀ᵐ t ∂edp079P4SpaceMeasure T,
      (∫ x, q (t, x) * ψ x ∂edp079P4SpaceMeasure L) =
        -(∫ x, v (t, x) * ψx x ∂edp079P4SpaceMeasure L) :=
  edp079P4_weak_spatial_pair_ae_of_pred hL (fun _ => True)
    (fun φ φx hφ _ => hspace φ φx hφ) ψ ψx hψ hψx hderiv (fun _ _ => trivial)

/-- The same slicing principle applies when the spatial tests vanish at
both endpoints, without imposing boundary conditions on the field. -/
theorem edp079P4_weak_spatial_zero_test_pair_ae
    {T L : ℝ} (hL : 0 < L)
    {v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (hspace : ∀ φ φx, EDP079P3SpatialTestPair T L φ φx →
      (∀ t ∈ Set.Icc (0 : ℝ) T, φ (t, 0) = 0) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, φ (t, L) = 0) →
      (∫ z, q z * φ z ∂edp079P3SpacetimeMeasure T L) =
        -(∫ z, v z * φx z ∂edp079P3SpacetimeMeasure T L))
    (ψ ψx : ℝ → ℝ)
    (hψ : ContinuousOn ψ (Set.uIcc (0 : ℝ) L))
    (hψx : ContinuousOn ψx (Set.uIcc (0 : ℝ) L))
    (hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) L, HasDerivAt ψ (ψx x) x)
    (h0 : ψ 0 = 0) (hL0 : ψ L = 0) :
    ∀ᵐ t ∂edp079P4SpaceMeasure T,
      (∫ x, q (t, x) * ψ x ∂edp079P4SpaceMeasure L) =
        -(∫ x, v (t, x) * ψx x ∂edp079P4SpaceMeasure L) := by
  apply edp079P4_weak_spatial_pair_ae_of_pred hL
    (fun φ => (∀ t ∈ Set.Icc (0 : ℝ) T, φ (t, 0) = 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, φ (t, L) = 0))
    (fun φ φx hφ hb => hspace φ φx hφ hb.1 hb.2) ψ ψx hψ hψx hderiv
  intro g _
  exact ⟨fun t _ => by simp [h0], fun t _ => by simp [hL0]⟩

/-- On almost every time slice, weak spatial differentiation transfers the
viscous modal pairing from the velocity derivative to the test curvature. -/
theorem edp079P4_velocity_derivative_modal_ae
    {T L : ℝ} (hL : 0 < L)
    {v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (hspace : EDP079P3WeakSpatialDerivative T L v q)
    (φ : EDP079RegularClampedTest L) :
    ∀ᵐ t ∂edp079P4SpaceMeasure T,
      (∫ x, q (t, x) * φ.phix x ∂edp079P4SpaceMeasure L) =
        -(∫ x, v (t, x) * φ.phixx x ∂edp079P4SpaceMeasure L) :=
  edp079P4_weak_spatial_pair_ae hL hspace φ.phix φ.phixx
    φ.phix_continuousOn φ.phixx_continuousOn (fun x _ => φ.hasDerivAt_phix x)

/-- Modal coordinates of the distributional derivative of the reconstructed
velocity. Their square summability is an additional regularity condition. -/
noncomputable def edp079SpectralVelocityDerivativeCoefficient
    {L ρ : ℝ} (hL : 0 < L) (X : SpectralPhaseSpace) (k : ℕ) : ℝ :=
  -(∫ x, edp079SpectralVelocity (ρ := ρ) hL X x *
    (clampedTestMode hL k).phix x ∂edp079P4SpaceMeasure L)

/-- The phase-domain on which the velocity derivative has finite modal energy. -/
def edp079SpectralViscousDomain {L ρ : ℝ} (hL : 0 < L)
    (X : SpectralPhaseSpace) : Prop :=
  Summable (fun k => edp079SpectralVelocityDerivativeCoefficient (ρ := ρ) hL X k ^ 2)

/-- The derivative energy is used only on the explicit viscous domain. -/
noncomputable def edp079SpectralViscousEnergy {L ρ : ℝ} (hL : 0 < L)
    (X : SpectralPhaseSpace) : ℝ :=
  ∑' k, edp079SpectralVelocityDerivativeCoefficient (ρ := ρ) hL X k ^ 2

/-- Synthesis of the derivative's modal coefficients, on their explicit
square-summability domain. This alone does not impose boundary traces. -/
noncomputable def edp079SpectralModalVelocityDerivative
    {L ρ : ℝ} (hL : 0 < L) (X : SpectralPhaseSpace)
    (hX : edp079SpectralViscousDomain (ρ := ρ) hL X) : edp079P9SpatialLp L :=
  (edp079SpectralValueBasis hL).repr.symm
    ⟨edp079SpectralVelocityDerivativeCoefficient (ρ := ρ) hL X,
      (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).2
        (by simpa [edp079SpectralViscousDomain, Real.rpow_natCast, Real.norm_eq_abs]
          using hX)⟩

/-- The synthesized element has exactly the prescribed derivative
coefficients; completeness also makes it the unique such element. -/
theorem edp079_spectral_modal_velocity_derivative_coefficients
    {L ρ : ℝ} (hL : 0 < L) (X : SpectralPhaseSpace)
    (hX : edp079SpectralViscousDomain (ρ := ρ) hL X) (k : ℕ) :
    ⟪edp079SpectralValueBasis hL k,
      edp079SpectralModalVelocityDerivative (ρ := ρ) hL X hX⟫_ℝ =
      edp079SpectralVelocityDerivativeCoefficient (ρ := ρ) hL X k := by
  rw [← HilbertBasis.repr_apply_apply]
  simp [edp079SpectralModalVelocityDerivative]

theorem edp079_spectral_modal_velocity_derivative_unique
    {L ρ : ℝ} (hL : 0 < L) (X : SpectralPhaseSpace)
    (hX : edp079SpectralViscousDomain (ρ := ρ) hL X)
    (Q : edp079P9SpatialLp L)
    (hQ : ∀ k, ⟪edp079SpectralValueBasis hL k, Q⟫_ℝ =
      edp079SpectralVelocityDerivativeCoefficient (ρ := ρ) hL X k) :
    Q = edp079SpectralModalVelocityDerivative (ρ := ρ) hL X hX := by
  apply (edp079SpectralValueBasis hL).repr.injective
  ext k
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, hQ k,
    edp079_spectral_modal_velocity_derivative_coefficients]

/-- Its squared `L²` norm is the intrinsic viscous energy. -/
theorem edp079_spectral_modal_velocity_derivative_energy
    {L ρ : ℝ} (hL : 0 < L) (X : SpectralPhaseSpace)
    (hX : edp079SpectralViscousDomain (ρ := ρ) hL X) :
    ‖edp079SpectralModalVelocityDerivative (ρ := ρ) hL X hX‖ ^ 2 =
      edp079SpectralViscousEnergy (ρ := ρ) hL X := by
  have hs := (edp079SpectralValueBasis hL).hasSum_inner_mul_inner
    (edp079SpectralModalVelocityDerivative (ρ := ρ) hL X hX)
    (edp079SpectralModalVelocityDerivative (ρ := ρ) hL X hX)
  rw [real_inner_self_eq_norm_sq] at hs
  have hs' : HasSum
      (fun k => edp079SpectralVelocityDerivativeCoefficient (ρ := ρ) hL X k ^ 2)
      (‖edp079SpectralModalVelocityDerivative (ρ := ρ) hL X hX‖ ^ 2) := by
    apply hs.congr_fun
    intro k
    rw [← edp079_spectral_modal_velocity_derivative_coefficients hL X hX k]
    simp only [real_inner_comm, pow_two]
  exact hs'.tsum_eq.symm

/-- Square summability is equivalent to the existence of an `L²` element
with the prescribed modal coefficients, without asserting trace conditions. -/
theorem edp079_spectral_viscous_domain_iff_modal_derivative
    {L ρ : ℝ} (hL : 0 < L) (X : SpectralPhaseSpace) :
    edp079SpectralViscousDomain (ρ := ρ) hL X ↔
      ∃ Q : edp079P9SpatialLp L, ∀ k,
        ⟪edp079SpectralValueBasis hL k, Q⟫_ℝ =
          edp079SpectralVelocityDerivativeCoefficient (ρ := ρ) hL X k := by
  constructor
  · intro hX
    exact ⟨edp079SpectralModalVelocityDerivative hL X hX,
      edp079_spectral_modal_velocity_derivative_coefficients hL X hX⟩
  · rintro ⟨Q, hQ⟩
    have hs := (edp079SpectralValueBasis hL).hasSum_inner_mul_inner Q Q
    have hs' : HasSum
        (fun k => edp079SpectralVelocityDerivativeCoefficient (ρ := ρ) hL X k ^ 2)
        (‖Q‖ ^ 2) := by
      rw [real_inner_self_eq_norm_sq] at hs
      apply hs.congr_fun
      intro k
      rw [← hQ k]
      simp only [real_inner_comm, pow_two]
    exact hs'.summable

/-- A constant velocity is an energy phase even though its boundary traces
do not satisfy the homogeneous velocity condition. -/
noncomputable def edp079SpectralConstantVelocityState {L : ℝ} (hL : 0 < L) :
    SpectralPhaseSpace :=
  (edp079SpectralSynthesis hL).symm (WithLp.toLp 2
    (0, (memLp_const (μ := edp079P4SpaceMeasure L) (p := 2) (1 : ℝ)).toLp
      (fun _ => 1)))

theorem edp079_spectral_constant_velocity_ae {L : ℝ} (hL : 0 < L) :
    ∀ᵐ x ∂edp079P4SpaceMeasure L,
      edp079SpectralVelocity (ρ := 1) hL (edp079SpectralConstantVelocityState hL) x = 1 := by
  have heq : edp079SpectralVelocity (ρ := 1) hL
      (edp079SpectralConstantVelocityState hL) =
      (memLp_const (μ := edp079P4SpaceMeasure L) (p := 2) (1 : ℝ)).toLp
        (fun _ => 1) := by
    simp [edp079SpectralVelocity, edp079SpectralConstantVelocityState]
  rw [heq]
  exact (memLp_const (μ := edp079P4SpaceMeasure L) (p := 2) (1 : ℝ)).coeFn_toLp

theorem edp079_spectral_constant_velocity_derivative_coefficient
    {L : ℝ} (hL : 0 < L) (k : ℕ) :
    edp079SpectralVelocityDerivativeCoefficient (ρ := 1) hL
      (edp079SpectralConstantVelocityState hL) k = 0 := by
  have hzero : (∫ x, (clampedTestMode hL k).phix x ∂edp079P4SpaceMeasure L) = 0 := by
    rw [edp079P4SpaceMeasure, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hL.le]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (clampedTestMode hL k).hasDerivAt_phi x)
      (clampedTestMode hL k).phix_continuousOn.intervalIntegrable]
    rw [(clampedTestMode hL k).phi_zero_right, (clampedTestMode hL k).phi_zero_left]
    ring
  unfold edp079SpectralVelocityDerivativeCoefficient
  have heq : (∫ x, edp079SpectralVelocity (ρ := 1) hL
      (edp079SpectralConstantVelocityState hL) x * (clampedTestMode hL k).phix x
        ∂edp079P4SpaceMeasure L) =
      ∫ x, (clampedTestMode hL k).phix x ∂edp079P4SpaceMeasure L := by
    apply integral_congr_ae
    filter_upwards [edp079_spectral_constant_velocity_ae hL] with x hx
    simp [hx]
  rw [heq, hzero, neg_zero]

theorem edp079_spectral_constant_velocity_in_viscous_domain
    {L : ℝ} (hL : 0 < L) :
    edp079SpectralViscousDomain (ρ := 1) hL (edp079SpectralConstantVelocityState hL) := by
  simp [edp079SpectralViscousDomain,
    edp079_spectral_constant_velocity_derivative_coefficient hL]

/-- Modal tests miss the homogeneous boundary condition: the constant
velocity is in the modal domain, but fails the weak identity for test `x`. -/
theorem edp079_spectral_constant_velocity_fails_boundary_identity
    {L : ℝ} (hL : 0 < L) :
    let X := edp079SpectralConstantVelocityState hL
    let hX := edp079_spectral_constant_velocity_in_viscous_domain hL
    (∫ x, edp079SpectralModalVelocityDerivative (ρ := 1) hL X hX x * x
        ∂edp079P4SpaceMeasure L) ≠
      -(∫ x, edp079SpectralVelocity (ρ := 1) hL X x ∂edp079P4SpaceMeasure L) := by
  dsimp only
  have hQ : edp079SpectralModalVelocityDerivative (ρ := 1) hL
      (edp079SpectralConstantVelocityState hL)
      (edp079_spectral_constant_velocity_in_viscous_domain hL) = 0 := by
    apply (edp079_spectral_modal_velocity_derivative_unique hL
      (edp079SpectralConstantVelocityState hL)
      (edp079_spectral_constant_velocity_in_viscous_domain hL) 0 ?_).symm
    intro k
    simp [edp079_spectral_constant_velocity_derivative_coefficient hL]
  have hv : (∫ x, edp079SpectralVelocity (ρ := 1) hL
      (edp079SpectralConstantVelocityState hL) x ∂edp079P4SpaceMeasure L) = L := by
    calc
      _ = ∫ _ : ℝ, (1 : ℝ) ∂edp079P4SpaceMeasure L := by
        apply integral_congr_ae
        exact edp079_spectral_constant_velocity_ae hL
      _ = L := by simp [edp079P4SpaceMeasure, hL.le]
  have hz : (∫ x, (0 : edp079P9SpatialLp L) x * x
      ∂edp079P4SpaceMeasure L) = 0 := by
    calc
      _ = ∫ _ : ℝ, (0 : ℝ) ∂edp079P4SpaceMeasure L := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_zero ℝ 2 (edp079P4SpaceMeasure L)] with x hx
        change (0 : edp079P9SpatialLp L) x = 0 at hx
        rw [hx, zero_mul]
      _ = 0 := by simp
  rw [hQ, hv]
  rw [hz]
  linarith

/-- No element realizing the constant phase's modal coefficients can also
satisfy the integration-by-parts identity for the non-clamped test `x`. -/
theorem edp079_spectral_constant_velocity_no_full_weak_derivative
    {L : ℝ} (hL : 0 < L) (Q : edp079P9SpatialLp L)
    (hQ : ∀ k, ⟪edp079SpectralValueBasis hL k, Q⟫_ℝ =
      edp079SpectralVelocityDerivativeCoefficient (ρ := 1) hL
        (edp079SpectralConstantVelocityState hL) k) :
    (∫ x, Q x * x ∂edp079P4SpaceMeasure L) ≠
      -(∫ x, edp079SpectralVelocity (ρ := 1) hL
        (edp079SpectralConstantVelocityState hL) x ∂edp079P4SpaceMeasure L) := by
  rw [edp079_spectral_modal_velocity_derivative_unique hL
    (edp079SpectralConstantVelocityState hL)
    (edp079_spectral_constant_velocity_in_viscous_domain hL) Q hQ]
  exact edp079_spectral_constant_velocity_fails_boundary_identity hL

/-- For an actual weak spatial derivative, its complete value-basis
coefficients are determined by the reconstructed velocity. Parseval then
identifies the derivative energy without requiring fourth-order regularity. -/
theorem edp079P4_intrinsic_viscous_parseval
    {T L ρ : ℝ} (hL : 0 < L)
    {v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (hspace : EDP079P3WeakSpatialDerivative T L v q)
    {X : ℝ → SpectralPhaseSpace}
    (hv : ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ᵐ x ∂edp079P4SpaceMeasure L,
      v (t, x) = edp079SpectralVelocity (ρ := ρ) hL (X t) x) :
    ∀ᵐ t ∂edp079P4SpaceMeasure T,
      HasSum (fun k => edp079SpectralVelocityDerivativeCoefficient (ρ := ρ) hL (X t) k ^ 2)
        (∫ x, q (t, x) ^ 2 ∂edp079P4SpaceMeasure L) := by
  have hpairs : ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ k,
      (∫ x, q (t, x) * (clampedTestMode hL k).phi x ∂edp079P4SpaceMeasure L) =
        -(∫ x, v (t, x) * (clampedTestMode hL k).phix x
          ∂edp079P4SpaceMeasure L) := by
    rw [ae_all_iff]
    intro k
    exact edp079P4_weak_spatial_pair_ae hL hspace _ _
      (clampedTestMode hL k).phi_continuousOn
      (clampedTestMode hL k).phix_continuousOn
      (fun x _ => (clampedTestMode hL k).hasDerivAt_phi x)
  filter_upwards [hpairs, hv, edp079P4_memLp_slices (Lp.memLp q)] with t ht hvt hq
  have hcoeff : ∀ k, edp079SpectralVelocityDerivativeCoefficient (ρ := ρ) hL (X t) k =
      ⟪edp079SpectralValueBasis hL k, hq.toLp (fun x => q (t, x))⟫_ℝ := by
    intro k
    rw [edp079_spectralValueBasis_apply, L2.inner_def]
    have hinner : (∫ x, ⟪edp079H02ValueLp hL (clampedTestMode hL k) x,
          hq.toLp (fun x => q (t, x)) x⟫_ℝ ∂edp079P4SpaceMeasure L) =
        ∫ x, q (t, x) * (clampedTestMode hL k).phi x ∂edp079P4SpaceMeasure L := by
      apply integral_congr_ae
      filter_upwards [hq.coeFn_toLp,
        (edp079H02ValueMemLp hL (clampedTestMode hL k)).coeFn_toLp] with x hx hm
      change edp079H02ValueLp hL (clampedTestMode hL k) x =
        (clampedTestMode hL k).phi x at hm
      rw [Real.inner_apply, hm, hx, mul_comm]
    rw [hinner, ht k]
    unfold edp079SpectralVelocityDerivativeCoefficient
    congr 1
    apply integral_congr_ae
    filter_upwards [hvt] with x hx
    rw [hx]
  have hs := (edp079SpectralValueBasis hL).hasSum_inner_mul_inner
    (hq.toLp (fun x => q (t, x))) (hq.toLp (fun x => q (t, x)))
  rw [real_inner_self_eq_norm_sq, edp079_memLp_norm_sq_integral hq] at hs
  apply hs.congr_fun
  intro k
  rw [hcoeff k]
  simp only [real_inner_comm, pow_two]

/-- The weak spatial derivative is unique: the value modes determine its
entire `L²` class on almost every time slice. -/
theorem edp079P4_weak_spatial_derivative_unique
    {T L : ℝ} (hL : 0 < L)
    {v q r : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (hq : EDP079P3WeakSpatialDerivative T L v q)
    (hr : EDP079P3WeakSpatialDerivative T L v r) :
    ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ᵐ x ∂edp079P4SpaceMeasure L,
      q (t, x) = r (t, x) := by
  have hpairs : ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ k,
      (∫ x, q (t, x) * (clampedTestMode hL k).phi x ∂edp079P4SpaceMeasure L) =
        ∫ x, r (t, x) * (clampedTestMode hL k).phi x ∂edp079P4SpaceMeasure L := by
    rw [ae_all_iff]
    intro k
    have h₁ := edp079P4_weak_spatial_pair_ae hL hq
      (clampedTestMode hL k).phi (clampedTestMode hL k).phix
      (clampedTestMode hL k).phi_continuousOn (clampedTestMode hL k).phix_continuousOn
      (fun x _ => (clampedTestMode hL k).hasDerivAt_phi x)
    have h₂ := edp079P4_weak_spatial_pair_ae hL hr
      (clampedTestMode hL k).phi (clampedTestMode hL k).phix
      (clampedTestMode hL k).phi_continuousOn (clampedTestMode hL k).phix_continuousOn
      (fun x _ => (clampedTestMode hL k).hasDerivAt_phi x)
    filter_upwards [h₁, h₂] with t ht hs
    exact ht.trans hs.symm
  filter_upwards [hpairs, edp079P4_memLp_slices (Lp.memLp q),
    edp079P4_memLp_slices (Lp.memLp r)] with t ht hqt hrt
  have heq : hqt.toLp (fun x => q (t, x)) = hrt.toLp (fun x => r (t, x)) := by
    apply (edp079SpectralValueBasis hL).repr.injective
    ext k
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
      edp079P7_slice_inner_eq_coefficient, edp079P7_slice_inner_eq_coefficient]
    simpa [edp079P7Coeff, edp079P4Mode, edp079ConcreteBiharmonicSpectralFamily,
      clampedBiharmonicFiniteFamily, EDP079IntervalIndependentGalerkinFamily.toGalerkinFamily,
      EDP079IndependentGalerkinFamily.toEDP079GalerkinFamily] using ht k
  filter_upwards [hqt.coeFn_toLp, hrt.coeFn_toLp] with x hx hy
  rw [heq] at hx
  exact hx.symm.trans hy

/-- Whenever a P3 derivative exists, its slices agree with the uniquely
reconstructed modal derivative of the current phase. -/
theorem edp079P4_modal_derivative_reconstructs_weak_slice
    {T L ρ : ℝ} (hL : 0 < L)
    {v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (hspace : EDP079P3WeakSpatialDerivative T L v q)
    {X : ℝ → SpectralPhaseSpace}
    (hv : ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ᵐ x ∂edp079P4SpaceMeasure L,
      v (t, x) = edp079SpectralVelocity (ρ := ρ) hL (X t) x) :
    ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ (hX : edp079SpectralViscousDomain (ρ := ρ) hL (X t))
        (hq : MemLp (fun x => q (t, x)) 2 (edp079P4SpaceMeasure L)),
        hq.toLp (fun x => q (t, x)) =
          edp079SpectralModalVelocityDerivative (ρ := ρ) hL (X t) hX := by
  have hpairs : ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ k,
      (∫ x, q (t, x) * (clampedTestMode hL k).phi x ∂edp079P4SpaceMeasure L) =
        -(∫ x, v (t, x) * (clampedTestMode hL k).phix x
          ∂edp079P4SpaceMeasure L) := by
    rw [ae_all_iff]
    intro k
    exact edp079P4_weak_spatial_pair_ae hL hspace _ _
      (clampedTestMode hL k).phi_continuousOn
      (clampedTestMode hL k).phix_continuousOn
      (fun x _ => (clampedTestMode hL k).hasDerivAt_phi x)
  filter_upwards [edp079P4_intrinsic_viscous_parseval hL hspace hv, hpairs, hv,
    edp079P4_memLp_slices (Lp.memLp q)] with t hsum hp ht hq
  have hX : edp079SpectralViscousDomain (ρ := ρ) hL (X t) := hsum.summable
  refine ⟨hX, hq, edp079_spectral_modal_velocity_derivative_unique hL (X t) hX _ ?_⟩
  intro k
  rw [edp079P7_slice_inner_eq_coefficient]
  have hmode : edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) q k t =
      ∫ x, q (t, x) * (clampedTestMode hL k).phi x ∂edp079P4SpaceMeasure L := by
    simp [edp079P7Coeff, edp079P4Mode, edp079ConcreteBiharmonicSpectralFamily,
      clampedBiharmonicFiniteFamily, EDP079IntervalIndependentGalerkinFamily.toGalerkinFamily]
  rw [hmode, hp k]
  unfold edp079SpectralVelocityDerivativeCoefficient
  congr 1
  apply integral_congr_ae
  filter_upwards [ht] with x hx
  rw [hx]

/-- A continuous potential force is integrable against every regular mode
for every finite-energy spectral state. -/
theorem edp079_spectral_potential_modal_integrable
    {L ε : ℝ} (hL : 0 < L) (Vprime : ℝ → ℝ) (hVprime : Continuous Vprime)
    (X : SpectralPhaseSpace) (φ : EDP079RegularClampedTest L) :
    Integrable (fun x => Vprime (edp079SpectralDisplacement (ε := ε) hL X x) * φ.phi x)
      (edp079P4SpaceMeasure L) := by
  obtain ⟨u, v, hu, _, _⟩ := edp079H02_curvatureCompletionToValueLp_has_representative hL
    (edp079SpectralCurvature (ε := ε) hL X)
  have hcont : ContinuousOn
      (fun x => Vprime (edp079H02ExtendContinuousMap hL u x) * φ.phi x)
      (Set.Icc (0 : ℝ) L) :=
    (hVprime.comp (edp079H02ExtendContinuousMap hL u).continuous).continuousOn.mul
      (φ.phi_continuousOn.mono Set.Icc_subset_uIcc)
  have hi : Integrable
      (fun x => Vprime (edp079H02ExtendContinuousMap hL u x) * φ.phi x)
      (edp079P4SpaceMeasure L) :=
    hcont.integrableOn_compact isCompact_Icc
  have hu_ae : edp079SpectralDisplacement (ε := ε) hL X =ᵐ[edp079P4SpaceMeasure L]
      edp079H02ExtendContinuousMap hL u := by
    rw [edp079SpectralDisplacement, hu]
    exact edp079P9_continuousMapToValueLp_ae hL u
  apply hi.congr
  filter_upwards [hu_ae] with x hx
  rw [hx]

/-- P7 displacement coefficients supply the modal hypothesis for the
Sobolev-slice bridge. Membership of the actual slices remains explicit. -/
theorem edp079P7_projection_slices_of_P7_coefficients
    {T L ε : ℝ} (hL : 0 < L)
    (u p w : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (X : ℝ → SpectralPhaseSpace)
    (hcoeff : ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ k,
      edp079SpectralAmplitude (L := L) (ε := ε) (X t) k =
        edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) u k t)
    (hslices : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ U P W : edp079P9SpatialLp L,
        (U, P, W) ∈ (edp079P9SobolevTripletMap hL).range ∧
        (∀ᵐ x ∂edp079P4SpaceMeasure L,
          u (t, x) = U x ∧ p (t, x) = P x ∧ w (t, x) = W x)) :
    ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ᵐ x ∂edp079P4SpaceMeasure L,
      p (t, x) = edp079SpectralSlopeBounded (ε := ε) hL (X t) x ∧
      w (t, x) =
        (((edp079SpectralCurvature (ε := ε) hL (X t) :
          edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x) := by
  apply edp079P7_projection_slices_of_sobolev_modal hL p w X
  filter_upwards [hcoeff, hslices] with t ht htSlices
  obtain ⟨U, P, W, htriplet, hslice⟩ := htSlices
  refine ⟨U, P, W, htriplet, ?_, ?_⟩
  · intro k
    rw [ht k]
    rw [edp079_spectralValueBasis_apply, L2.inner_def, edp079P7Coeff]
    apply integral_congr_ae
    filter_upwards [hslice, (edp079H02ValueMemLp hL (clampedTestMode hL k)).coeFn_toLp]
      with x hx hmode
    change (edp079H02ValueLp hL (clampedTestMode hL k)) x =
      (clampedTestMode hL k).phi x at hmode
    rw [Real.inner_apply, hmode, hx.1]
    change (clampedTestMode hL k).phi x * U x = U x * (clampedTestMode hL k).phi x
    ring
  · filter_upwards [hslice] with x hx
    exact ⟨hx.2.1, hx.2.2⟩

/-- The trajectory obtained from P2 has the correct spatial projections;
the Sobolev property of the actual P4 slices follows from strong convergence. -/
theorem edp079P7_intrinsic_trajectory_with_sobolev_slices_of_P2
    {T L ρ ν γ ε κ c B K E₀ : ℝ} (hL : 0 < L)
    {a : ∀ n, EDP079GalerkinTrajectory n}
    {P Vprime : ℝ → ℝ} {u₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (hT : 0 < T) (hε : 0 < ε) (hρ : 0 < ρ)
    (M : EDP079P4ModalLimit (edp079ConcreteBiharmonicSpectralFamily hL)
      a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (H : EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
      T ρ ν γ ε κ c Vprime P u₀ u₁ E₀ u p w v q)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField
        (edp079ConcreteBiharmonicSpectralFamily hL) a n (t, x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P4VelocityField
        (edp079ConcreteBiharmonicSpectralFamily hL) a n (t, x) ^ 2) ≤ K)
    :
    ∃ X : ℝ → SpectralPhaseSpace,
      EDP079IntrinsicSpectralKinematics L ε ρ T X ∧
      (∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ k,
        edp079SpectralAmplitude (L := L) (ε := ε) (X t) k =
          edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) u k t ∧
        edp079SpectralVelocityAmplitude (ρ := ρ) (X t) k =
          edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) v k t) ∧
      (∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ᵐ x ∂edp079P4SpaceMeasure L,
        p (t, x) = edp079SpectralSlopeBounded (ε := ε) hL (X t) x ∧
        w (t, x) =
          (((edp079SpectralCurvature (ε := ε) hL (X t) :
            edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x)) := by
  obtain ⟨X, hkin, hcoeff⟩ := edp079P7_intrinsic_trajectory_of_P2 hL hT hε hρ M H hB hK
  refine ⟨X, hkin, hcoeff, ?_⟩
  apply edp079P7_projection_slices_of_P7_coefficients hL u p w X _ M.sobolev_slices
  filter_upwards [hcoeff] with t ht k
  exact (ht k).1

/-- Conditional identification of the intrinsic force with the induration
terms in the P7 modal equation. The spatial slices and test modes must be
identified with the corresponding spectral projections almost everywhere. -/
theorem edp079P7_intrinsic_induration_modal_ae
    {T L ε : ℝ} (hL : 0 < L) (c : ℝ)
    (p w : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (X : ℝ → SpectralPhaseSpace) (Y : ℕ → SpectralPhaseSpace)
    (hstate : ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ᵐ x ∂edp079P4SpaceMeasure L,
      p (t, x) = edp079SpectralSlopeBounded (ε := ε) hL (X t) x ∧
      w (t, x) =
        (((edp079SpectralCurvature (ε := ε) hL (X t) :
          edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x))
    (hmode : ∀ k, ∀ᵐ x ∂edp079P4SpaceMeasure L,
      (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k).phix x =
        edp079SpectralSlopeBounded (ε := ε) hL (Y k) x ∧
      (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k).phixx x =
        (((edp079SpectralCurvature (ε := ε) hL (Y k) :
          edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x)) :
    ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ k,
      edp079SpectralIndurationTestForce (ε := ε) hL c (X t) (Y k) =
        c * (∫ x, p (t,x) * w (t,x) ^ 2 *
          (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k).phix x
          ∂edp079P4SpaceMeasure L) +
        c * (∫ x, p (t,x) ^ 2 * w (t,x) *
          (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k).phixx x
          ∂edp079P4SpaceMeasure L) := by
  filter_upwards [hstate] with t ht k
  rw [edp079_spectral_induration_test_force_apply]
  unfold edp079SpectralIndurationPairing
  have hA : (∫ x, (edp079SpectralSlopeBounded (ε := ε) hL (X t) x *
      edp079SpectralSlopeBounded (ε := ε) hL (Y k) x) *
      (((edp079SpectralCurvature (ε := ε) hL (X t) :
        edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x) ^ 2
      ∂edp079P4SpaceMeasure L) =
      ∫ x, p (t,x) * w (t,x) ^ 2 *
        (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k).phix x
        ∂edp079P4SpaceMeasure L := by
    apply integral_congr_ae
    filter_upwards [ht, hmode k] with x hx hy
    rw [hx.1, hx.2, hy.1]
    ring
  have hB : (∫ x, (edp079SpectralSlopeBounded (ε := ε) hL (X t) x) ^ 2 *
      ((((edp079SpectralCurvature (ε := ε) hL (X t) :
        edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x) *
       (((edp079SpectralCurvature (ε := ε) hL (Y k) :
        edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x))
      ∂edp079P4SpaceMeasure L) =
      ∫ x, p (t,x) ^ 2 * w (t,x) *
        (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k).phixx x
        ∂edp079P4SpaceMeasure L := by
    apply integral_congr_ae
    filter_upwards [ht, hmode k] with x hx hy
    rw [hx.1, hx.2, hy.2]
    ring
  rw [hA, hB]
  ring

/-- The P7 test modes always have canonical spectral representatives.
Only identification of the background slices remains an assumption. -/
theorem edp079P7_intrinsic_induration_canonical_modal_ae
    {T L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) (c : ℝ)
    (p w : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (X : ℝ → SpectralPhaseSpace)
    (hstate : ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ᵐ x ∂edp079P4SpaceMeasure L,
      p (t, x) = edp079SpectralSlopeBounded (ε := ε) hL (X t) x ∧
      w (t, x) =
        (((edp079SpectralCurvature (ε := ε) hL (X t) :
          edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x)) :
    ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ k,
      edp079SpectralIndurationTestForce (ε := ε) hL c (X t)
          (edp079SpectralRegularTestState (ε := ε) hL
            (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k)) =
        c * (∫ x, p (t,x) * w (t,x) ^ 2 *
          (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k).phix x
          ∂edp079P4SpaceMeasure L) +
        c * (∫ x, p (t,x) ^ 2 * w (t,x) *
          (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k).phixx x
          ∂edp079P4SpaceMeasure L) := by
  apply edp079P7_intrinsic_induration_modal_ae hL c p w X
    (fun k => edp079SpectralRegularTestState (ε := ε) hL
      (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k)) hstate
  intro k
  exact edp079_spectral_regular_test_projections_ae hL hε
    (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k)

/-- The spatial P7 induration energy equals the intrinsic quartic energy
when the spatial slope and curvature are the projections of the phase. -/
theorem edp079P7_intrinsic_induration_energy_ae
    {T L ε : ℝ} (hL : 0 < L) (c : ℝ)
    (p w : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (X : ℝ → SpectralPhaseSpace)
    (hstate : ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ᵐ x ∂edp079P4SpaceMeasure L,
      p (t, x) = edp079SpectralSlopeBounded (ε := ε) hL (X t) x ∧
      w (t, x) =
        (((edp079SpectralCurvature (ε := ε) hL (X t) :
          edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x)) :
    ∀ᵐ t ∂edp079P4SpaceMeasure T,
      edp079SpectralIndurationEnergy (ε := ε) hL c (X t) =
        c / 2 * ∫ x, p (t,x) ^ 2 * w (t,x) ^ 2 ∂edp079P4SpaceMeasure L := by
  filter_upwards [hstate] with t ht
  unfold edp079SpectralIndurationEnergy
  congr 1
  apply integral_congr_ae
  filter_upwards [ht] with x hx
  rw [hx.1, hx.2]

/-- The P7 modal acceleration law with its induration terms replaced by
the intrinsic force, conditional on identification of the background slices. -/
theorem edp079P7_modal_rate_with_intrinsic_induration
    {T L ρ ν γ ε κ c E₀ : ℝ} (hL : 0 < L) (hε : 0 < ε)
    {P Vprime : ℝ → ℝ} {u₀ v₀ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (H : EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
      T ρ ν γ ε κ c Vprime P u₀ v₀ E₀ u p w v q)
    (X : ℝ → SpectralPhaseSpace)
    (hstate : ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ᵐ x ∂edp079P4SpaceMeasure L,
      p (t, x) = edp079SpectralSlopeBounded (ε := ε) hL (X t) x ∧
      w (t, x) =
        (((edp079SpectralCurvature (ε := ε) hL (X t) :
          edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x)) :
    ∀ k, ∃ B : ℝ → ℝ, AbsolutelyContinuousOnInterval B 0 T ∧
      B 0 = (∫ x, v₀ x *
        (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k).phi x
        ∂edp079P4SpaceMeasure L) ∧
      edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) v k
        =ᵐ[edp079P4SpaceMeasure T] B ∧
      ∀ᵐ t ∂edp079P4SpaceMeasure T, HasDerivAt B
        (-(ρ⁻¹ * (ν * (∫ x, q (t,x) *
          (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k).phix x
          ∂edp079P4SpaceMeasure L) +
          γ * edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) v k t +
          ε * ((edp079ConcreteBiharmonicSpectralFamily hL).eigenvalue k *
            edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) u k t) +
          κ * (∫ x, p (t,x) *
            (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k).phi x
            ∂edp079P4SpaceMeasure L) +
          (edp079SpectralIndurationTestForce (ε := ε) hL c (X t)
              (edp079SpectralRegularTestState (ε := ε) hL
                (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k)) -
            ∫ x, Vprime (u (t,x)) *
              (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k).phi x
              ∂edp079P4SpaceMeasure L)))) t := by
  intro k
  obtain ⟨B, hB, hB0, hcoeff, hrate⟩ := H.rate k
  refine ⟨B, hB, hB0, hcoeff, ?_⟩
  filter_upwards [hrate,
    edp079P7_intrinsic_induration_canonical_modal_ae hL hε c p w X hstate] with t ht hn
  rw [hn k]
  exact ht

/-- Almost every time admits one modal acceleration law for every mode,
with the induration term evaluated intrinsically on the primary trajectory. -/
theorem edp079P7_intrinsic_modal_rate_with_induration
    {T L ρ ν γ ε κ c E₀ : ℝ} (hL : 0 < L)
    {P Vprime : ℝ → ℝ} {u₀ v₀ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (hT : 0 < T) (hε : 0 < ε)
    (H : EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
      T ρ ν γ ε κ c Vprime P u₀ v₀ E₀ u p w v q)
    {X : ℝ → SpectralPhaseSpace} (hX : EDP079IntrinsicSpectralKinematics L ε ρ T X)
    (hcoeff : ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ k,
      edp079SpectralAmplitude (L := L) (ε := ε) (X t) k =
        edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) u k t ∧
      edp079SpectralVelocityAmplitude (ρ := ρ) (X t) k =
        edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) v k t)
    (hstate : ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ᵐ x ∂edp079P4SpaceMeasure L,
      p (t, x) = edp079SpectralSlopeBounded (ε := ε) hL (X t) x ∧
      w (t, x) =
        (((edp079SpectralCurvature (ε := ε) hL (X t) :
          edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x)) :
    ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ k,
      HasDerivAt (fun s => edp079SpectralVelocityAmplitude (ρ := ρ) (X s) k)
        (-(ρ⁻¹ * (γ * edp079SpectralVelocityAmplitude (ρ := ρ) (X t) k +
          ε * (clampedEigenvalue L k *
            edp079SpectralAmplitude (L := L) (ε := ε) (X t) k) +
          ν * (∫ x, q (t,x) *
            (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k).phix x
            ∂edp079P4SpaceMeasure L) +
          κ * (∫ x, p (t,x) *
            (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k).phi x
            ∂edp079P4SpaceMeasure L) +
          edp079SpectralIndurationTestForce (ε := ε) hL c (X t)
            (edp079SpectralRegularTestState (ε := ε) hL
              (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k)) -
          ∫ x, Vprime (u (t,x)) *
            (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k).phi x
            ∂edp079P4SpaceMeasure L))) t := by
  filter_upwards [edp079P7_intrinsic_modal_rate hL hT H hX hcoeff,
    edp079P7_intrinsic_induration_canonical_modal_ae hL hε c p w X hstate] with t ht hn
  intro k
  have hr := ht k
  rw [hn k]
  convert hr using 1
  simp only [edp079P7ModalExchange]
  ring

/-- The modal force, potential and transport terms are determined by the
spectral phase. The viscous term retains the weak derivative field `q`. -/
theorem edp079P7_intrinsic_modal_rate_with_projected_terms
    {T L ρ ν γ ε κ c E₀ : ℝ} (hL : 0 < L)
    {P Vprime : ℝ → ℝ} {u₀ v₀ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (hT : 0 < T) (hε : 0 < ε)
    (H : EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
      T ρ ν γ ε κ c Vprime P u₀ v₀ E₀ u p w v q)
    {X : ℝ → SpectralPhaseSpace} (hX : EDP079IntrinsicSpectralKinematics L ε ρ T X)
    (hcoeff : ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ k,
      edp079SpectralAmplitude (L := L) (ε := ε) (X t) k =
        edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) u k t ∧
      edp079SpectralVelocityAmplitude (ρ := ρ) (X t) k =
        edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) v k t)
    (hstate : ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ᵐ x ∂edp079P4SpaceMeasure L,
      p (t, x) = edp079SpectralSlopeBounded (ε := ε) hL (X t) x ∧
      w (t, x) =
        (((edp079SpectralCurvature (ε := ε) hL (X t) :
          edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x)) :
    ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ k,
      HasDerivAt (fun s => edp079SpectralVelocityAmplitude (ρ := ρ) (X s) k)
        (-(ρ⁻¹ * (γ * edp079SpectralVelocityAmplitude (ρ := ρ) (X t) k +
          ε * (clampedEigenvalue L k *
            edp079SpectralAmplitude (L := L) (ε := ε) (X t) k) +
          ν * (∫ x, q (t, x) *
            (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k).phix x
            ∂edp079P4SpaceMeasure L) +
          κ * (∫ x, edp079SpectralSlopeBounded (ε := ε) hL (X t) x *
            (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k).phi x
            ∂edp079P4SpaceMeasure L) +
          edp079SpectralIndurationTestForce (ε := ε) hL c (X t)
            (edp079SpectralRegularTestState (ε := ε) hL
              (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k)) -
          ∫ x, Vprime (edp079SpectralDisplacement (ε := ε) hL (X t) x) *
            (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k).phi x
            ∂edp079P4SpaceMeasure L))) t := by
  filter_upwards [edp079P7_intrinsic_modal_rate_with_induration hL hT hε H hX hcoeff hstate,
    edp079P7_displacement_velocity_projection_of_coefficients hL u v X hcoeff, hstate]
    with t ht hu hp k
  have hpotential : (∫ x, Vprime (u (t, x)) *
      (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k).phi x
      ∂edp079P4SpaceMeasure L) =
      ∫ x, Vprime (edp079SpectralDisplacement (ε := ε) hL (X t) x) *
        (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k).phi x
        ∂edp079P4SpaceMeasure L := by
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    rw [hx.1]
  have htransport : (∫ x, p (t, x) *
      (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k).phi x
      ∂edp079P4SpaceMeasure L) =
      ∫ x, edp079SpectralSlopeBounded (ε := ε) hL (X t) x *
        (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k).phi x
        ∂edp079P4SpaceMeasure L := by
    apply integral_congr_ae
    filter_upwards [hp] with x hx
    rw [hx.1]
  rw [← hpotential, ← htransport]
  exact ht k

/-- Weak integration by parts removes the auxiliary viscous field from
each modal rate. This does not claim that the resulting rates form an `ℓ²`
vector field or generate a global flow. -/
theorem edp079P7_intrinsic_modal_rate_closed_on_phase
    {T L ρ ν γ ε κ c E₀ : ℝ} (hL : 0 < L)
    {P Vprime : ℝ → ℝ} {u₀ v₀ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (hT : 0 < T) (hε : 0 < ε)
    (H : EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
      T ρ ν γ ε κ c Vprime P u₀ v₀ E₀ u p w v q)
    (hspace : EDP079P3WeakSpatialDerivative T L v q)
    {X : ℝ → SpectralPhaseSpace} (hX : EDP079IntrinsicSpectralKinematics L ε ρ T X)
    (hcoeff : ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ k,
      edp079SpectralAmplitude (L := L) (ε := ε) (X t) k =
        edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) u k t ∧
      edp079SpectralVelocityAmplitude (ρ := ρ) (X t) k =
        edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) v k t)
    (hstate : ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ᵐ x ∂edp079P4SpaceMeasure L,
      p (t, x) = edp079SpectralSlopeBounded (ε := ε) hL (X t) x ∧
      w (t, x) =
        (((edp079SpectralCurvature (ε := ε) hL (X t) :
          edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x)) :
    ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ k,
      HasDerivAt (fun s => edp079SpectralVelocityAmplitude (ρ := ρ) (X s) k)
        (-(ρ⁻¹ * (γ * edp079SpectralVelocityAmplitude (ρ := ρ) (X t) k +
          ε * (clampedEigenvalue L k *
            edp079SpectralAmplitude (L := L) (ε := ε) (X t) k) -
          ν * (∫ x, edp079SpectralVelocity (ρ := ρ) hL (X t) x *
            (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k).phixx x
            ∂edp079P4SpaceMeasure L) +
          κ * (∫ x, edp079SpectralSlopeBounded (ε := ε) hL (X t) x *
            (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k).phi x
            ∂edp079P4SpaceMeasure L) +
          edp079SpectralIndurationTestForce (ε := ε) hL c (X t)
            (edp079SpectralRegularTestState (ε := ε) hL
              (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k)) -
          ∫ x, Vprime (edp079SpectralDisplacement (ε := ε) hL (X t) x) *
            (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k).phi x
            ∂edp079P4SpaceMeasure L))) t := by
  have hv := ae_all_iff.2 (fun k =>
    edp079P4_velocity_derivative_modal_ae hL hspace
      (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k))
  filter_upwards [edp079P7_intrinsic_modal_rate_with_projected_terms
      hL hT hε H hX hcoeff hstate,
    edp079P7_displacement_velocity_projection_of_coefficients hL u v X hcoeff, hv]
    with t ht hproj hweak k
  have hvel : (∫ x, v (t, x) *
      (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k).phixx x
      ∂edp079P4SpaceMeasure L) =
      ∫ x, edp079SpectralVelocity (ρ := ρ) hL (X t) x *
        (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k).phixx x
        ∂edp079P4SpaceMeasure L := by
    apply integral_congr_ae
    filter_upwards [hproj] with x hx
    rw [hx.2]
  have hrate := ht k
  rw [hweak k, hvel] at hrate
  convert hrate using 1
  ring

/-- In the special case without Kelvin--Voigt viscosity, the modal rate
depends only on the present spectral phase and the model parameters. -/
theorem edp079P7_intrinsic_modal_rate_without_viscosity
    {T L ρ γ ε κ c E₀ : ℝ} (hL : 0 < L)
    {P Vprime : ℝ → ℝ} {u₀ v₀ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (hT : 0 < T) (hε : 0 < ε)
    (H : EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
      T ρ 0 γ ε κ c Vprime P u₀ v₀ E₀ u p w v q)
    {X : ℝ → SpectralPhaseSpace} (hX : EDP079IntrinsicSpectralKinematics L ε ρ T X)
    (hcoeff : ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ k,
      edp079SpectralAmplitude (L := L) (ε := ε) (X t) k =
        edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) u k t ∧
      edp079SpectralVelocityAmplitude (ρ := ρ) (X t) k =
        edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) v k t)
    (hstate : ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ᵐ x ∂edp079P4SpaceMeasure L,
      p (t, x) = edp079SpectralSlopeBounded (ε := ε) hL (X t) x ∧
      w (t, x) =
        (((edp079SpectralCurvature (ε := ε) hL (X t) :
          edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x)) :
    ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ k,
      HasDerivAt (fun s => edp079SpectralVelocityAmplitude (ρ := ρ) (X s) k)
        (-(ρ⁻¹ * (γ * edp079SpectralVelocityAmplitude (ρ := ρ) (X t) k +
          ε * (clampedEigenvalue L k *
            edp079SpectralAmplitude (L := L) (ε := ε) (X t) k) +
          κ * (∫ x, edp079SpectralSlopeBounded (ε := ε) hL (X t) x *
            (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k).phi x
            ∂edp079P4SpaceMeasure L) +
          edp079SpectralIndurationTestForce (ε := ε) hL c (X t)
            (edp079SpectralRegularTestState (ε := ε) hL
              (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k)) -
          ∫ x, Vprime (edp079SpectralDisplacement (ε := ε) hL (X t) x) *
            (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k).phi x
            ∂edp079P4SpaceMeasure L))) t := by
  have h := edp079P7_intrinsic_modal_rate_with_projected_terms hL hT hε H hX hcoeff hstate
  simpa only [zero_mul, add_zero] using h

/-- The coordinatewise acceleration of the primary phase. Continuity of the
potential force ensures that its modal integral is defined on every state. -/
noncomputable def edp079IntrinsicModalAcceleration
    {L ε ρ : ℝ} (hL : 0 < L) (_hε : 0 < ε) (_hρ : 0 < ρ)
    (ν γ κ c : ℝ) (Vprime : ℝ → ℝ) (_hVprime : Continuous Vprime)
    (X : SpectralPhaseSpace) (k : ℕ) : ℝ :=
  -(ρ⁻¹ * (γ * edp079SpectralVelocityAmplitude (ρ := ρ) X k +
    ε * (clampedEigenvalue L k * edp079SpectralAmplitude (L := L) (ε := ε) X k) -
    ν * (∫ x, edp079SpectralVelocity (ρ := ρ) hL X x *
      (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k).phixx x
      ∂edp079P4SpaceMeasure L) +
    κ * (∫ x, edp079SpectralSlopeBounded (ε := ε) hL X x *
      (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k).phi x
      ∂edp079P4SpaceMeasure L) +
    edp079SpectralIndurationTestForce (ε := ε) hL c X
      (edp079SpectralRegularTestState (ε := ε) hL
        (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k)) -
    ∫ x, Vprime (edp079SpectralDisplacement (ε := ε) hL X x) *
      (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k).phi x
      ∂edp079P4SpaceMeasure L))

/-- Coordinatewise intrinsic evolution on the energy phase. This definition
does not assert phase-norm differentiability or a global flow. -/
structure IntrinsicSpectralEvolution
    {L ε ρ : ℝ} (hL : 0 < L) (hε : 0 < ε) (hρ : 0 < ρ)
    (ν γ κ c : ℝ) (Vprime : ℝ → ℝ) (hVprime : Continuous Vprime)
    (T : ℝ) (X : ℝ → SpectralPhaseSpace) : Prop where
  kinematics : EDP079IntrinsicSpectralKinematics L ε ρ T X
  acceleration : ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ k,
    HasDerivAt (fun s => edp079SpectralVelocityAmplitude (ρ := ρ) (X s) k)
      (edp079IntrinsicModalAcceleration hL hε hρ ν γ κ c Vprime hVprime (X t) k) t

/-- The autonomous tangent of a finite spectral observation. -/
noncomputable def edp079IntrinsicSpectralWindowClosedRate
    {L ε ρ : ℝ} (hL : 0 < L) (hε : 0 < ε) (hρ : 0 < ρ)
    (ν γ κ c : ℝ) (Vprime : ℝ → ℝ) (hVprime : Continuous Vprime)
    (K : ℕ) (X : SpectralPhaseSpace) : Fin K × Bool → ℝ
  | (k, false) => edp079SpectralVelocityAmplitude (ρ := ρ) X k
  | (k, true) => edp079IntrinsicModalAcceleration hL hε hρ ν γ κ c Vprime hVprime X k

/-- Every differentiable cylindrical observable satisfies a transport
law whose finite-window tangent depends only on the present phase. -/
theorem edp079_intrinsic_cylindrical_transport_closed
    {L ε ρ T : ℝ} (hL : 0 < L) (hε : 0 < ε) (hρ : 0 < ρ)
    (ν γ κ c : ℝ) (Vprime : ℝ → ℝ) (hVprime : Continuous Vprime)
    (hT : 0 < T) {X : ℝ → SpectralPhaseSpace}
    (H : IntrinsicSpectralEvolution hL hε hρ ν γ κ c Vprime hVprime T X)
    (K : ℕ) (Φ : (Fin K × Bool → ℝ) → ℝ) (hΦ : Differentiable ℝ Φ) :
    ∀ᵐ t ∂edp079P4SpaceMeasure T,
      HasDerivAt (fun s => Φ (edp079IntrinsicSpectralWindow L ε ρ K X s))
        ((fderiv ℝ Φ (edp079IntrinsicSpectralWindow L ε ρ K X t))
          (edp079IntrinsicSpectralWindowClosedRate hL hε hρ ν γ κ c Vprime hVprime K (X t))) t := by
  filter_upwards [edp079_intrinsic_cylindrical_transport hT H.kinematics K Φ hΦ,
    H.acceleration] with t ht ha
  have hrates : edp079IntrinsicSpectralWindowRate L ε ρ K X t =
      edp079IntrinsicSpectralWindowClosedRate hL hε hρ ν γ κ c Vprime hVprime K (X t) := by
    funext i
    rcases i with ⟨k, b⟩
    cases b
    · rfl
    · exact (ha k).deriv
  rw [hrates] at ht
  exact ht

/-- The intrinsic evolution is nonempty for arbitrary finite-energy initial
states in the free biharmonic case. -/
theorem edp079_free_biharmonic_intrinsic_evolution
    {L ε ρ T : ℝ} (hL : 0 < L) (hε : 0 < ε) (hρ : 0 < ρ)
    (X : SpectralPhaseSpace) :
    IntrinsicSpectralEvolution hL hε hρ 0 0 0 0 (fun _ => 0) continuous_const T
      (edp079FreeSpectralEvolution (edp079FreeBiharmonicFrequency L ε ρ) X) := by
  constructor
  · exact edp079_free_biharmonic_kinematics hL hε hρ X
  · filter_upwards with t k
    have h := (edp079_free_biharmonic_modal_derivatives hL hε hρ X t k).2
    convert h using 1
    simp only [edp079IntrinsicModalAcceleration, zero_mul,
      edp079_spectral_induration_test_force_apply, edp079SpectralIndurationPairing,
      integral_zero, add_zero, sub_zero, div_eq_mul_inv]
    ring

/-- At matching modal coefficients, the P7 energy is half the squared norm
of the intrinsic P9 phase. The equality is almost everywhere in time. -/
theorem edp079P7_intrinsic_phase_energy_ae
    {T L ρ ν γ ε κ c E₀ : ℝ} (hL : 0 < L)
    {P Vprime : ℝ → ℝ} {u₀ v₀ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (hε : 0 < ε) (hρ : 0 < ρ)
    (H : EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
      T ρ ν γ ε κ c Vprime P u₀ v₀ E₀ u p w v q)
    {X : ℝ → SpectralPhaseSpace}
    (hcoeff : ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ k,
      edp079SpectralAmplitude (L := L) (ε := ε) (X t) k =
        edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) u k t ∧
      edp079SpectralVelocityAmplitude (ρ := ρ) (X t) k =
        edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) v k t) :
    ∀ᵐ t ∂edp079P4SpaceMeasure T,
      infSpectralQWeighted
        (edp079SpectralSystem (edp079ConcreteBiharmonicSpectralFamily hL) ρ ε)
        edp079HalfWeight
        (edp079P7PhaseState (edp079ConcreteBiharmonicSpectralFamily hL) u v t) =
      ‖X t‖ ^ 2 / 2 := by
  filter_upwards [hcoeff, H.parseval, edp079P7_phase_energy_ae hρ.le hε.le H] with t hc hp he
  have hs := edp079_spectral_phase_has_energy hL hε hρ (X t)
  have hs' : HasSum
      (fun k => ε * ((edp079ConcreteBiharmonicSpectralFamily hL).eigenvalue k *
          edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) u k t ^ 2) +
        ρ * edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) v k t ^ 2)
      (‖X t‖ ^ 2) := by
    convert hs using 1
    funext k
    rw [(hc k).1, (hc k).2]
    simp only [edp079ConcreteBiharmonicSpectralFamily]
    ring
  have hp' := (hp.2.1.mul_left ε).add (hp.1.mul_left ρ)
  have hn := hs'.unique hp'
  rw [he]
  linarith

/-- The full P7 inequality, including nonlinear stored energy and signed
transport work, expressed in the intrinsic phase norm. No nonlinear closure
or norm continuity of the trajectory is asserted. -/
theorem edp079P7_intrinsic_full_energy_inequality
    {T L ρ ν γ ε κ c E₀ : ℝ} (hL : 0 < L)
    {P Vprime : ℝ → ℝ} {u₀ v₀ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (hT : 0 ≤ T) (hε : 0 < ε) (hρ : 0 < ρ)
    (H : EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
      T ρ ν γ ε κ c Vprime P u₀ v₀ E₀ u p w v q)
    {X : ℝ → SpectralPhaseSpace}
    (hcoeff : ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ k,
      edp079SpectralAmplitude (L := L) (ε := ε) (X t) k =
        edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) u k t ∧
      edp079SpectralVelocityAmplitude (ρ := ρ) (X t) k =
        edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) v k t)
    (hind : Integrable (fun z => p z ^ 2 * w z ^ 2) (edp079P3SpacetimeMeasure T L))
    (hpot : Integrable (fun z => P (u z)) (edp079P3SpacetimeMeasure T L))
    (η : EDP079P5EnergyTest T) :
    (∫ t in (0 : ℝ)..T, (-η.eta' t) *
      (‖X t‖ ^ 2 / 2 + edp079P7EnergyCorrection c P u p w t)) +
      (∫ t in (0 : ℝ)..T, η.eta t *
        (edp079P7QuadraticDissipation (edp079ConcreteBiharmonicSpectralFamily hL)
          ν γ v q t + edp079P7TransportWork κ p v t)) ≤ η.eta 0 * E₀ := by
  have h := edp079P7_full_integrated_energy_inequality hT hρ.le hε.le H hind hpot η
  have heq : (∫ t in (0 : ℝ)..T, (-η.eta' t) *
      (infSpectralQWeighted
        (edp079SpectralSystem (edp079ConcreteBiharmonicSpectralFamily hL) ρ ε)
        edp079HalfWeight
        (edp079P7PhaseState (edp079ConcreteBiharmonicSpectralFamily hL) u v t) +
          edp079P7EnergyCorrection c P u p w t)) =
      ∫ t in (0 : ℝ)..T, (-η.eta' t) *
        (‖X t‖ ^ 2 / 2 + edp079P7EnergyCorrection c P u p w t) := by
    rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    filter_upwards [edp079P7_intrinsic_phase_energy_ae hL hε hρ H hcoeff] with t ht
    rw [ht]
  rwa [heq] at h

/-- The integrated P7 energy inequality with both quadratic and induration
energy expressed intrinsically, under explicit slice identification. -/
theorem edp079P7_intrinsic_energy_inequality_with_induration
    {T L ρ ν γ ε κ c E₀ : ℝ} (hL : 0 < L)
    {P Vprime : ℝ → ℝ} {u₀ v₀ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (hT : 0 ≤ T) (hε : 0 < ε) (hρ : 0 < ρ)
    (H : EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
      T ρ ν γ ε κ c Vprime P u₀ v₀ E₀ u p w v q)
    {X : ℝ → SpectralPhaseSpace}
    (hcoeff : ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ k,
      edp079SpectralAmplitude (L := L) (ε := ε) (X t) k =
        edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) u k t ∧
      edp079SpectralVelocityAmplitude (ρ := ρ) (X t) k =
        edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) v k t)
    (hstate : ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ᵐ x ∂edp079P4SpaceMeasure L,
      p (t, x) = edp079SpectralSlopeBounded (ε := ε) hL (X t) x ∧
      w (t, x) =
        (((edp079SpectralCurvature (ε := ε) hL (X t) :
          edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x))
    (hind : Integrable (fun z => p z ^ 2 * w z ^ 2) (edp079P3SpacetimeMeasure T L))
    (hpot : Integrable (fun z => P (u z)) (edp079P3SpacetimeMeasure T L))
    (η : EDP079P5EnergyTest T) :
    (∫ t in (0 : ℝ)..T, (-η.eta' t) *
      (‖X t‖ ^ 2 / 2 + edp079SpectralIndurationEnergy (ε := ε) hL c (X t) +
        ∫ x, P (u (t,x)) ∂edp079P4SpaceMeasure L)) +
      (∫ t in (0 : ℝ)..T, η.eta t *
        (edp079P7QuadraticDissipation (edp079ConcreteBiharmonicSpectralFamily hL)
          ν γ v q t + edp079P7TransportWork κ p v t)) ≤ η.eta 0 * E₀ := by
  have h := edp079P7_intrinsic_full_energy_inequality hL hT hε hρ H hcoeff hind hpot η
  have heq : (∫ t in (0 : ℝ)..T, (-η.eta' t) *
      (‖X t‖ ^ 2 / 2 + edp079P7EnergyCorrection c P u p w t)) =
      ∫ t in (0 : ℝ)..T, (-η.eta' t) *
        (‖X t‖ ^ 2 / 2 + edp079SpectralIndurationEnergy (ε := ε) hL c (X t) +
          ∫ x, P (u (t,x)) ∂edp079P4SpaceMeasure L) := by
    rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    filter_upwards [edp079P7_intrinsic_induration_energy_ae hL c p w X hstate] with t ht
    rw [ht]
    simp only [edp079P7EnergyCorrection]
    ring
  rwa [heq] at h

/-- The potential, friction and transport terms can also be expressed
through the reconstructed phase. Kelvin--Voigt viscosity still uses `q`. -/
theorem edp079P7_intrinsic_energy_inequality_with_projected_terms
    {T L ρ ν γ ε κ c E₀ : ℝ} (hL : 0 < L)
    {P Vprime : ℝ → ℝ} {u₀ v₀ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (hT : 0 ≤ T) (hε : 0 < ε) (hρ : 0 < ρ)
    (H : EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
      T ρ ν γ ε κ c Vprime P u₀ v₀ E₀ u p w v q)
    {X : ℝ → SpectralPhaseSpace}
    (hcoeff : ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ k,
      edp079SpectralAmplitude (L := L) (ε := ε) (X t) k =
        edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) u k t ∧
      edp079SpectralVelocityAmplitude (ρ := ρ) (X t) k =
        edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) v k t)
    (hstate : ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ᵐ x ∂edp079P4SpaceMeasure L,
      p (t, x) = edp079SpectralSlopeBounded (ε := ε) hL (X t) x ∧
      w (t, x) =
        (((edp079SpectralCurvature (ε := ε) hL (X t) :
          edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x))
    (hind : Integrable (fun z => p z ^ 2 * w z ^ 2) (edp079P3SpacetimeMeasure T L))
    (hpot : Integrable (fun z => P (u z)) (edp079P3SpacetimeMeasure T L))
    (η : EDP079P5EnergyTest T) :
    (∫ t in (0 : ℝ)..T, (-η.eta' t) *
      (‖X t‖ ^ 2 / 2 + edp079SpectralIndurationEnergy (ε := ε) hL c (X t) +
        ∫ x, P (edp079SpectralDisplacement (ε := ε) hL (X t) x)
          ∂edp079P4SpaceMeasure L)) +
      (∫ t in (0 : ℝ)..T, η.eta t *
        (ν * (∑' i, edp079P7ViscousCoeff
            (edp079ConcreteBiharmonicSpectralFamily hL) q i t ^ 2) +
          γ * (∑' k, edp079SpectralVelocityAmplitude (ρ := ρ) (X t) k ^ 2) +
          κ * (∫ x, edp079SpectralSlopeBounded (ε := ε) hL (X t) x *
            edp079SpectralVelocity (ρ := ρ) hL (X t) x ∂edp079P4SpaceMeasure L))) ≤
      η.eta 0 * E₀ := by
  have h := edp079P7_intrinsic_energy_inequality_with_induration
    hL hT hε hρ H hcoeff hstate hind hpot η
  have hproj := edp079P7_displacement_velocity_projection_of_coefficients hL u v X hcoeff
  have hpotential : (∫ t in (0 : ℝ)..T, (-η.eta' t) *
      (‖X t‖ ^ 2 / 2 + edp079SpectralIndurationEnergy (ε := ε) hL c (X t) +
        ∫ x, P (u (t, x)) ∂edp079P4SpaceMeasure L)) =
      ∫ t in (0 : ℝ)..T, (-η.eta' t) *
        (‖X t‖ ^ 2 / 2 + edp079SpectralIndurationEnergy (ε := ε) hL c (X t) +
          ∫ x, P (edp079SpectralDisplacement (ε := ε) hL (X t) x)
            ∂edp079P4SpaceMeasure L) := by
    rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    filter_upwards [hproj] with t ht
    congr 2
    apply integral_congr_ae
    filter_upwards [ht] with x hx
    rw [hx.1]
  have hdiss : (∫ t in (0 : ℝ)..T, η.eta t *
      (edp079P7QuadraticDissipation (edp079ConcreteBiharmonicSpectralFamily hL) ν γ v q t +
        edp079P7TransportWork κ p v t)) =
      ∫ t in (0 : ℝ)..T, η.eta t *
        (ν * (∑' i, edp079P7ViscousCoeff
            (edp079ConcreteBiharmonicSpectralFamily hL) q i t ^ 2) +
          γ * (∑' k, edp079SpectralVelocityAmplitude (ρ := ρ) (X t) k ^ 2) +
          κ * (∫ x, edp079SpectralSlopeBounded (ε := ε) hL (X t) x *
            edp079SpectralVelocity (ρ := ρ) hL (X t) x ∂edp079P4SpaceMeasure L)) := by
    rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    filter_upwards [hproj, hstate, hcoeff] with t ht hs hc
    have hfriction : (∑' k, edp079P7Coeff
        (edp079ConcreteBiharmonicSpectralFamily hL) v k t ^ 2) =
        ∑' k, edp079SpectralVelocityAmplitude (ρ := ρ) (X t) k ^ 2 := by
      congr 1
      funext k
      rw [(hc k).2]
    have htransport : (∫ x, p (t, x) * v (t, x) ∂edp079P4SpaceMeasure L) =
        ∫ x, edp079SpectralSlopeBounded (ε := ε) hL (X t) x *
          edp079SpectralVelocity (ρ := ρ) hL (X t) x ∂edp079P4SpaceMeasure L := by
      apply integral_congr_ae
      filter_upwards [ht, hs] with x hx hy
      rw [hx.2, hy.1]
    simp only [edp079P7QuadraticDissipation, edp079P7TransportWork, hfriction, htransport]
  rwa [hpotential, hdiss] at h

/-- P2 bounds produce an intrinsic trajectory satisfying the full integrated
P7 energy inequality. The nonlinear correction and transport remain spatial. -/
theorem edp079P7_intrinsic_full_energy_of_P2
    {T L ρ ν γ ε κ c B K E₀ : ℝ} (hL : 0 < L)
    {a : ∀ n, EDP079GalerkinTrajectory n}
    {P Vprime : ℝ → ℝ} {u₀ v₀ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (hT : 0 < T) (hε : 0 < ε) (hρ : 0 < ρ) (hP : Continuous P)
    (M : EDP079P4ModalLimit (edp079ConcreteBiharmonicSpectralFamily hL)
      a hL ρ ν γ ε κ c Vprime u₀ v₀ s u p w v q)
    (H : EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
      T ρ ν γ ε κ c Vprime P u₀ v₀ E₀ u p w v q)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField
        (edp079ConcreteBiharmonicSpectralFamily hL) a n (t,x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P4VelocityField
        (edp079ConcreteBiharmonicSpectralFamily hL) a n (t,x) ^ 2) ≤ K) :
    ∃ X : ℝ → SpectralPhaseSpace,
      EDP079IntrinsicSpectralKinematics L ε ρ T X ∧
      (∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ k,
        edp079SpectralAmplitude (L := L) (ε := ε) (X t) k =
          edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) u k t ∧
        edp079SpectralVelocityAmplitude (ρ := ρ) (X t) k =
          edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) v k t) ∧
      ∀ η : EDP079P5EnergyTest T,
        (∫ t in (0 : ℝ)..T, (-η.eta' t) *
          (‖X t‖ ^ 2 / 2 + edp079P7EnergyCorrection c P u p w t)) +
          (∫ t in (0 : ℝ)..T, η.eta t *
            (edp079P7QuadraticDissipation (edp079ConcreteBiharmonicSpectralFamily hL)
              ν γ v q t + edp079P7TransportWork κ p v t)) ≤ η.eta 0 * E₀ := by
  obtain ⟨X, hX, hc⟩ := edp079P7_intrinsic_trajectory_of_P2 hL hT hε hρ M H hB hK
  obtain ⟨hind, hpot⟩ := edp079P5_limit_energy_terms_integrable
    (edp079ConcreteBiharmonicSpectralFamily hL) a hL hP hB M
  exact ⟨X, hX, hc, fun η =>
    edp079P7_intrinsic_full_energy_inequality hL hT.le hε hρ H hc hind hpot η⟩

/-- P2 and the P4/P7 realization produce a trajectory whose quartic
induration energy occurs in the integrated energy inequality. -/
theorem edp079P7_intrinsic_induration_energy_of_P2
    {T L ρ ν γ ε κ c B K E₀ : ℝ} (hL : 0 < L)
    {a : ∀ n, EDP079GalerkinTrajectory n}
    {P Vprime : ℝ → ℝ} {u₀ v₀ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (hT : 0 < T) (hε : 0 < ε) (hρ : 0 < ρ) (hP : Continuous P)
    (M : EDP079P4ModalLimit (edp079ConcreteBiharmonicSpectralFamily hL)
      a hL ρ ν γ ε κ c Vprime u₀ v₀ s u p w v q)
    (H : EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
      T ρ ν γ ε κ c Vprime P u₀ v₀ E₀ u p w v q)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField
        (edp079ConcreteBiharmonicSpectralFamily hL) a n (t, x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P4VelocityField
        (edp079ConcreteBiharmonicSpectralFamily hL) a n (t, x) ^ 2) ≤ K) :
    ∃ X : ℝ → SpectralPhaseSpace,
      EDP079IntrinsicSpectralKinematics L ε ρ T X ∧
      (∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ k,
        edp079SpectralAmplitude (L := L) (ε := ε) (X t) k =
          edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) u k t ∧
        edp079SpectralVelocityAmplitude (ρ := ρ) (X t) k =
          edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) v k t) ∧
      (∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ᵐ x ∂edp079P4SpaceMeasure L,
        p (t, x) = edp079SpectralSlopeBounded (ε := ε) hL (X t) x ∧
        w (t, x) =
          (((edp079SpectralCurvature (ε := ε) hL (X t) :
            edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x)) ∧
      ∀ η : EDP079P5EnergyTest T,
        (∫ t in (0 : ℝ)..T, (-η.eta' t) *
          (‖X t‖ ^ 2 / 2 + edp079SpectralIndurationEnergy (ε := ε) hL c (X t) +
            ∫ x, P (u (t, x)) ∂edp079P4SpaceMeasure L)) +
          (∫ t in (0 : ℝ)..T, η.eta t *
            (edp079P7QuadraticDissipation (edp079ConcreteBiharmonicSpectralFamily hL)
              ν γ v q t + edp079P7TransportWork κ p v t)) ≤ η.eta 0 * E₀ := by
  obtain ⟨X, hX, hc, hs⟩ :=
    edp079P7_intrinsic_trajectory_with_sobolev_slices_of_P2 hL hT hε hρ M H hB hK
  obtain ⟨hind, hpot⟩ := edp079P5_limit_energy_terms_integrable
    (edp079ConcreteBiharmonicSpectralFamily hL) a hL hP hB M
  exact ⟨X, hX, hc, hs, fun η =>
    edp079P7_intrinsic_energy_inequality_with_induration hL hT.le hε hρ
      H hc hs hind hpot η⟩

/-- The P2 trajectory satisfies the P7 acceleration equations with
intrinsic induration, without a separate projection assumption. -/
theorem edp079P7_intrinsic_modal_rate_with_induration_of_P2
    {T L ρ ν γ ε κ c B K E₀ : ℝ} (hL : 0 < L)
    {a : ∀ n, EDP079GalerkinTrajectory n}
    {P Vprime : ℝ → ℝ} {u₀ v₀ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (hT : 0 < T) (hε : 0 < ε) (hρ : 0 < ρ)
    (M : EDP079P4ModalLimit (edp079ConcreteBiharmonicSpectralFamily hL)
      a hL ρ ν γ ε κ c Vprime u₀ v₀ s u p w v q)
    (H : EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
      T ρ ν γ ε κ c Vprime P u₀ v₀ E₀ u p w v q)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField
        (edp079ConcreteBiharmonicSpectralFamily hL) a n (t, x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P4VelocityField
        (edp079ConcreteBiharmonicSpectralFamily hL) a n (t, x) ^ 2) ≤ K) :
    ∃ X : ℝ → SpectralPhaseSpace,
      EDP079IntrinsicSpectralKinematics L ε ρ T X ∧
      (∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ k,
        edp079SpectralAmplitude (L := L) (ε := ε) (X t) k =
          edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) u k t ∧
        edp079SpectralVelocityAmplitude (ρ := ρ) (X t) k =
          edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) v k t) ∧
      (∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ k,
        HasDerivAt (fun s => edp079SpectralVelocityAmplitude (ρ := ρ) (X s) k)
          (-(ρ⁻¹ * (γ * edp079SpectralVelocityAmplitude (ρ := ρ) (X t) k +
            ε * (clampedEigenvalue L k *
              edp079SpectralAmplitude (L := L) (ε := ε) (X t) k) +
            ν * (∫ x, q (t, x) *
              (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k).phix x
              ∂edp079P4SpaceMeasure L) +
            κ * (∫ x, p (t, x) *
              (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k).phi x
              ∂edp079P4SpaceMeasure L) +
            edp079SpectralIndurationTestForce (ε := ε) hL c (X t)
              (edp079SpectralRegularTestState (ε := ε) hL
                (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k)) -
            ∫ x, Vprime (u (t, x)) *
              (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k).phi x
              ∂edp079P4SpaceMeasure L))) t) := by
  obtain ⟨X, hX, hc, hs⟩ :=
    edp079P7_intrinsic_trajectory_with_sobolev_slices_of_P2 hL hT hε hρ M H hB hK
  exact ⟨X, hX, hc, edp079P7_intrinsic_modal_rate_with_induration hL hT hε H hX hc hs⟩

/-- P2, P4 and P7 provide a spectral trajectory satisfying the coordinatewise
phase-closed modal law, including Kelvin--Voigt viscosity. -/
theorem edp079P7_intrinsic_modal_rate_closed_on_phase_of_P2
    {T L ρ ν γ ε κ c B K E₀ : ℝ} (hL : 0 < L)
    {a : ∀ n, EDP079GalerkinTrajectory n}
    {P Vprime : ℝ → ℝ} {u₀ v₀ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (hT : 0 < T) (hε : 0 < ε) (hρ : 0 < ρ)
    (M : EDP079P4ModalLimit (edp079ConcreteBiharmonicSpectralFamily hL)
      a hL ρ ν γ ε κ c Vprime u₀ v₀ s u p w v q)
    (H : EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
      T ρ ν γ ε κ c Vprime P u₀ v₀ E₀ u p w v q)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField
        (edp079ConcreteBiharmonicSpectralFamily hL) a n (t, x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P4VelocityField
        (edp079ConcreteBiharmonicSpectralFamily hL) a n (t, x) ^ 2) ≤ K) :
    ∃ X : ℝ → SpectralPhaseSpace,
      EDP079IntrinsicSpectralKinematics L ε ρ T X ∧
      (∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ k,
        edp079SpectralAmplitude (L := L) (ε := ε) (X t) k =
          edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) u k t ∧
        edp079SpectralVelocityAmplitude (ρ := ρ) (X t) k =
          edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) v k t) ∧
      (∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ k,
        HasDerivAt (fun s => edp079SpectralVelocityAmplitude (ρ := ρ) (X s) k)
          (-(ρ⁻¹ * (γ * edp079SpectralVelocityAmplitude (ρ := ρ) (X t) k +
            ε * (clampedEigenvalue L k *
              edp079SpectralAmplitude (L := L) (ε := ε) (X t) k) -
            ν * (∫ x, edp079SpectralVelocity (ρ := ρ) hL (X t) x *
              (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k).phixx x
              ∂edp079P4SpaceMeasure L) +
            κ * (∫ x, edp079SpectralSlopeBounded (ε := ε) hL (X t) x *
              (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k).phi x
              ∂edp079P4SpaceMeasure L) +
            edp079SpectralIndurationTestForce (ε := ε) hL c (X t)
              (edp079SpectralRegularTestState (ε := ε) hL
                (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k)) -
            ∫ x, Vprime (edp079SpectralDisplacement (ε := ε) hL (X t) x) *
              (edp079P4Mode (edp079ConcreteBiharmonicSpectralFamily hL) k).phi x
              ∂edp079P4SpaceMeasure L))) t) := by
  obtain ⟨X, hX, hc, hs⟩ :=
    edp079P7_intrinsic_trajectory_with_sobolev_slices_of_P2 hL hT hε hρ M H hB hK
  exact ⟨X, hX, hc,
    edp079P7_intrinsic_modal_rate_closed_on_phase hL hT hε H M.velocitySpace hX hc hs⟩

/-- P2/P4/P7 construct a trajectory of the intrinsic coordinatewise system. -/
theorem edp079P7_intrinsic_evolution_of_P2
    {T L ρ ν γ ε κ c B K E₀ : ℝ} (hL : 0 < L)
    {a : ∀ n, EDP079GalerkinTrajectory n}
    {P Vprime : ℝ → ℝ} {u₀ v₀ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (hT : 0 < T) (hε : 0 < ε) (hρ : 0 < ρ) (hVprime : Continuous Vprime)
    (M : EDP079P4ModalLimit (edp079ConcreteBiharmonicSpectralFamily hL)
      a hL ρ ν γ ε κ c Vprime u₀ v₀ s u p w v q)
    (H : EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
      T ρ ν γ ε κ c Vprime P u₀ v₀ E₀ u p w v q)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField
        (edp079ConcreteBiharmonicSpectralFamily hL) a n (t, x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P4VelocityField
        (edp079ConcreteBiharmonicSpectralFamily hL) a n (t, x) ^ 2) ≤ K) :
    ∃ X : ℝ → SpectralPhaseSpace,
      IntrinsicSpectralEvolution hL hε hρ ν γ κ c Vprime hVprime T X ∧
      ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ k,
        edp079SpectralAmplitude (L := L) (ε := ε) (X t) k =
          edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) u k t ∧
        edp079SpectralVelocityAmplitude (ρ := ρ) (X t) k =
          edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) v k t := by
  obtain ⟨X, hX, hc, hr⟩ :=
    edp079P7_intrinsic_modal_rate_closed_on_phase_of_P2 hL hT hε hρ M H hB hK
  refine ⟨X, ⟨hX, ?_⟩, hc⟩
  simpa only [edp079IntrinsicModalAcceleration] using hr

/-- One P2 trajectory satisfies both the intrinsic modal evolution and the
projected infinite energy inequality. Viscous dissipation retains `q`. -/
theorem edp079P7_intrinsic_evolution_energy_of_P2
    {T L ρ ν γ ε κ c B K E₀ : ℝ} (hL : 0 < L)
    {a : ∀ n, EDP079GalerkinTrajectory n}
    {P Vprime : ℝ → ℝ} {u₀ v₀ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (hT : 0 < T) (hε : 0 < ε) (hρ : 0 < ρ)
    (hP : Continuous P) (hVprime : Continuous Vprime)
    (M : EDP079P4ModalLimit (edp079ConcreteBiharmonicSpectralFamily hL)
      a hL ρ ν γ ε κ c Vprime u₀ v₀ s u p w v q)
    (H : EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
      T ρ ν γ ε κ c Vprime P u₀ v₀ E₀ u p w v q)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField
        (edp079ConcreteBiharmonicSpectralFamily hL) a n (t, x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P4VelocityField
        (edp079ConcreteBiharmonicSpectralFamily hL) a n (t, x) ^ 2) ≤ K) :
    ∃ X : ℝ → SpectralPhaseSpace,
      IntrinsicSpectralEvolution hL hε hρ ν γ κ c Vprime hVprime T X ∧
      ∀ η : EDP079P5EnergyTest T,
        (∫ t in (0 : ℝ)..T, (-η.eta' t) *
          (‖X t‖ ^ 2 / 2 + edp079SpectralIndurationEnergy (ε := ε) hL c (X t) +
            ∫ x, P (edp079SpectralDisplacement (ε := ε) hL (X t) x)
              ∂edp079P4SpaceMeasure L)) +
          (∫ t in (0 : ℝ)..T, η.eta t *
            (ν * (∑' i, edp079P7ViscousCoeff
                (edp079ConcreteBiharmonicSpectralFamily hL) q i t ^ 2) +
              γ * (∑' k, edp079SpectralVelocityAmplitude (ρ := ρ) (X t) k ^ 2) +
              κ * (∫ x, edp079SpectralSlopeBounded (ε := ε) hL (X t) x *
                edp079SpectralVelocity (ρ := ρ) hL (X t) x
                ∂edp079P4SpaceMeasure L))) ≤ η.eta 0 * E₀ := by
  obtain ⟨X, hX, hc, hs⟩ :=
    edp079P7_intrinsic_trajectory_with_sobolev_slices_of_P2 hL hT hε hρ M H hB hK
  have hr := edp079P7_intrinsic_modal_rate_closed_on_phase hL hT hε H M.velocitySpace hX hc hs
  obtain ⟨hind, hpot⟩ := edp079P5_limit_energy_terms_integrable
    (edp079ConcreteBiharmonicSpectralFamily hL) a hL hP hB M
  refine ⟨X, ⟨hX, ?_⟩, ?_⟩
  · simpa only [edp079IntrinsicModalAcceleration] using hr
  · intro η
    exact edp079P7_intrinsic_energy_inequality_with_projected_terms hL hT.le hε hρ
      H hc hs hind hpot η

/-- The P2/P4/P7 trajectory has finite viscous energy almost everywhere,
and its integrated energy inequality is entirely expressed through its phase. -/
theorem edp079P7_intrinsic_evolution_phase_energy_of_P2
    {T L ρ ν γ ε κ c B K E₀ : ℝ} (hL : 0 < L)
    {a : ∀ n, EDP079GalerkinTrajectory n}
    {P Vprime : ℝ → ℝ} {u₀ v₀ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (hT : 0 < T) (hε : 0 < ε) (hρ : 0 < ρ)
    (hP : Continuous P) (hVprime : Continuous Vprime)
    (M : EDP079P4ModalLimit (edp079ConcreteBiharmonicSpectralFamily hL)
      a hL ρ ν γ ε κ c Vprime u₀ v₀ s u p w v q)
    (H : EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
      T ρ ν γ ε κ c Vprime P u₀ v₀ E₀ u p w v q)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField
        (edp079ConcreteBiharmonicSpectralFamily hL) a n (t, x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P4VelocityField
        (edp079ConcreteBiharmonicSpectralFamily hL) a n (t, x) ^ 2) ≤ K) :
    ∃ X : ℝ → SpectralPhaseSpace,
      IntrinsicSpectralEvolution hL hε hρ ν γ κ c Vprime hVprime T X ∧
      (∀ᵐ t ∂edp079P4SpaceMeasure T, edp079SpectralViscousDomain (ρ := ρ) hL (X t)) ∧
      ∀ η : EDP079P5EnergyTest T,
        (∫ t in (0 : ℝ)..T, (-η.eta' t) *
          (‖X t‖ ^ 2 / 2 + edp079SpectralIndurationEnergy (ε := ε) hL c (X t) +
            ∫ x, P (edp079SpectralDisplacement (ε := ε) hL (X t) x)
              ∂edp079P4SpaceMeasure L)) +
          (∫ t in (0 : ℝ)..T, η.eta t *
            (ν * edp079SpectralViscousEnergy (ρ := ρ) hL (X t) +
              γ * (∑' k, edp079SpectralVelocityAmplitude (ρ := ρ) (X t) k ^ 2) +
              κ * (∫ x, edp079SpectralSlopeBounded (ε := ε) hL (X t) x *
                edp079SpectralVelocity (ρ := ρ) hL (X t) x
                ∂edp079P4SpaceMeasure L))) ≤ η.eta 0 * E₀ := by
  obtain ⟨X, hX, hc, hs⟩ :=
    edp079P7_intrinsic_trajectory_with_sobolev_slices_of_P2 hL hT hε hρ M H hB hK
  have hr := edp079P7_intrinsic_modal_rate_closed_on_phase hL hT hε H M.velocitySpace hX hc hs
  obtain ⟨hind, hpot⟩ := edp079P5_limit_energy_terms_integrable
    (edp079ConcreteBiharmonicSpectralFamily hL) a hL hP hB M
  have hv : ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ᵐ x ∂edp079P4SpaceMeasure L,
      v (t, x) = edp079SpectralVelocity (ρ := ρ) hL (X t) x := by
    filter_upwards [edp079P7_displacement_velocity_projection_of_coefficients hL u v X hc]
      with t ht
    filter_upwards [ht] with x hx
    exact hx.2
  have hp := edp079P4_intrinsic_viscous_parseval hL M.velocitySpace hv
  have hdomain : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      edp079SpectralViscousDomain (ρ := ρ) hL (X t) := by
    filter_upwards [hp] with t ht
    exact ht.summable
  have heq : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      (∑' i, edp079P7ViscousCoeff
        (edp079ConcreteBiharmonicSpectralFamily hL) q i t ^ 2) =
        edp079SpectralViscousEnergy (ρ := ρ) hL (X t) := by
    filter_upwards [H.parseval, hp] with t h₁ h₂
    exact h₁.2.2.tsum_eq.trans h₂.tsum_eq.symm
  refine ⟨X, ⟨hX, ?_⟩, hdomain, ?_⟩
  · simpa only [edp079IntrinsicModalAcceleration] using hr
  · intro η
    have h := edp079P7_intrinsic_energy_inequality_with_projected_terms hL hT.le hε hρ
      H hc hs hind hpot η
    have hdiss : (∫ t in (0 : ℝ)..T, η.eta t *
        (ν * (∑' i, edp079P7ViscousCoeff
            (edp079ConcreteBiharmonicSpectralFamily hL) q i t ^ 2) +
          γ * (∑' k, edp079SpectralVelocityAmplitude (ρ := ρ) (X t) k ^ 2) +
          κ * (∫ x, edp079SpectralSlopeBounded (ε := ε) hL (X t) x *
            edp079SpectralVelocity (ρ := ρ) hL (X t) x ∂edp079P4SpaceMeasure L))) =
        ∫ t in (0 : ℝ)..T, η.eta t *
          (ν * edp079SpectralViscousEnergy (ρ := ρ) hL (X t) +
            γ * (∑' k, edp079SpectralVelocityAmplitude (ρ := ρ) (X t) k ^ 2) +
            κ * (∫ x, edp079SpectralSlopeBounded (ε := ε) hL (X t) x *
              edp079SpectralVelocity (ρ := ρ) hL (X t) x ∂edp079P4SpaceMeasure L)) := by
      rw [intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc]
      apply integral_congr_ae
      filter_upwards [heq] with t ht
      rw [ht]
    rwa [hdiss] at h

#print axioms edp079P4_strong_convergence_slice_errors
#print axioms edp079P4_slice_Lp_convergence_of_errors
#print axioms edp079P9_sobolev_triplet_closed_under_limit
#print axioms EDP079P4ModalLimit.sobolev_slices
#print axioms edp079P7_stationary_projection_slices_exist
#print axioms edp079P7_projection_slices_of_sobolev_modal
#print axioms edp079P7_slice_inner_eq_coefficient
#print axioms edp079P7_displacement_velocity_projection_of_coefficients
#print axioms edp079P4_velocity_derivative_modal_ae
#print axioms edp079P4_weak_spatial_pair_ae
#print axioms edp079P4_weak_spatial_pair_ae_of_pred
#print axioms edp079P4_weak_spatial_zero_test_pair_ae
#print axioms edp079_spectral_modal_velocity_derivative_coefficients
#print axioms edp079_spectral_modal_velocity_derivative_unique
#print axioms edp079_spectral_modal_velocity_derivative_energy
#print axioms edp079_spectral_viscous_domain_iff_modal_derivative
#print axioms edp079_spectral_constant_velocity_fails_boundary_identity
#print axioms edp079_spectral_constant_velocity_no_full_weak_derivative
#print axioms edp079P4_intrinsic_viscous_parseval
#print axioms edp079P4_weak_spatial_derivative_unique
#print axioms edp079P4_modal_derivative_reconstructs_weak_slice
#print axioms edp079_spectral_potential_modal_integrable
#print axioms edp079P7_projection_slices_of_P7_coefficients
#print axioms edp079P7_intrinsic_trajectory_with_sobolev_slices_of_P2
#print axioms edp079P7_intrinsic_induration_modal_ae
#print axioms edp079P7_intrinsic_induration_canonical_modal_ae
#print axioms edp079P7_intrinsic_induration_energy_ae
#print axioms edp079P7_modal_rate_with_intrinsic_induration
#print axioms edp079P7_intrinsic_modal_rate_with_induration
#print axioms edp079P7_intrinsic_modal_rate_with_projected_terms
#print axioms edp079P7_intrinsic_modal_rate_closed_on_phase
#print axioms edp079IntrinsicModalAcceleration
#print axioms edp079_intrinsic_cylindrical_transport_closed
#print axioms edp079_free_biharmonic_intrinsic_evolution
#print axioms edp079P7_intrinsic_modal_rate_without_viscosity
#print axioms edp079P7_intrinsic_phase_energy_ae
#print axioms edp079P7_intrinsic_full_energy_inequality
#print axioms edp079P7_intrinsic_energy_inequality_with_induration
#print axioms edp079P7_intrinsic_energy_inequality_with_projected_terms
#print axioms edp079P7_intrinsic_full_energy_of_P2
#print axioms edp079P7_intrinsic_induration_energy_of_P2
#print axioms edp079P7_intrinsic_modal_rate_with_induration_of_P2
#print axioms edp079P7_intrinsic_modal_rate_closed_on_phase_of_P2
#print axioms edp079P7_intrinsic_evolution_of_P2
#print axioms edp079P7_intrinsic_evolution_energy_of_P2
#print axioms edp079P7_intrinsic_evolution_phase_energy_of_P2

end EDP079

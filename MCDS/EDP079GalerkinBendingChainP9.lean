module

public import MCDS.EDP079GalerkinDualProjectionP9
public import MCDS.EDP079GalerkinP6Uniqueness
public import MCDS.EDP079GalerkinEnergyDefectP9
public import MCDS.EDP079IntrinsicIndurationRegularityP9
public import MCDS.EDP079SpectralClassificationP9
public import MCDS.EDP079GalerkinPhaseBridgeP9
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.Holder

@[expose] public section

open Filter MeasureTheory Topology
open scoped Real InnerProductSpace Convolution ContDiff BoundedContinuousFunction

namespace EDP079

/-- The pivot regularizer applied twice still converges strongly to the
identity. -/
theorem edp079H1_pivotRegularizer_squared_tendsto {L : ℝ} (hL : 0 < L)
    {ι : Type*} (F : Filter ι) (ε : ι → ℝ) (hε : ∀ i, 0 < ε i)
    (hε0 : Tendsto ε F (𝓝 0)) (u : Lp ℝ 2 (edp079P4SpaceMeasure L)) :
    Tendsto (fun i => edp079H1PivotRegularizer hL (hε i)
      (edp079H1PivotRegularizer hL (hε i) u)) F (𝓝 u) := by
  have h := edp079H1_pivotRegularizer_tendsto hL F ε hε hε0 u
  rw [Metric.tendsto_nhds] at h ⊢
  intro δ hδ
  filter_upwards [h (δ / 2) (by linarith)] with i hi
  let A := edp079H1PivotRegularizer hL (hε i)
  have hc : ‖A (A u - u)‖ ≤ ‖A u - u‖ :=
    edp079H1_pivotRegularizer_contraction hL (hε i) _
  have ht : ‖A (A u) - u‖ ≤ ‖A (A u - u)‖ + ‖A u - u‖ := by
    have heq : A (A u) - u = A (A u - u) + (A u - u) := by
      rw [map_sub]
      abel
    rw [heq]
    exact norm_add_le _ _
  change dist (A (A u)) u < δ
  rw [dist_eq_norm]
  change dist (A u) u < δ / 2 at hi
  rw [dist_eq_norm] at hi
  linarith

#print axioms edp079H1_pivotRegularizer_squared_tendsto

set_option maxHeartbeats 1200000 in
/-- Chain rule for the squared curvature norm, with the spatial operator
represented by the adjoint gradient embedding. -/
theorem edp079H1_bending_chain_rule {L : ℝ} (hL : 0 < L)
    (a b : ℝ) (hab : a ≤ b)
    (P Q K : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (W : ℝ → edp079H1GradientCompletion hL)
    (hP : AbsolutelyContinuousOnInterval P a b)
    (hder : ∀ᵐ t, t ∈ Set.uIcc a b → HasDerivAt P (Q t) t)
    (hPa : edp079H1GradientToValue hL (W a) = P a)
    (hPb : edp079H1GradientToValue hL (W b) = P b)
    (hK : ∀ᵐ t ∂volume.restrict (Set.Icc a b),
      W t = edp079H1GradientForce hL (K t))
    (hPW : ∀ᵐ t ∂volume.restrict (Set.Icc a b),
      P t = edp079H1GradientToValue hL (W t))
    (hQmem : MemLp Q 2 (volume.restrict (Set.Icc a b)))
    (hKmem : MemLp K 2 (volume.restrict (Set.Icc a b))) :
    ‖W b‖ ^ 2 - ‖W a‖ ^ 2 = 2 * ∫ t in a..b, ⟪Q t, K t⟫_ℝ := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n := by
    intro n
    dsimp [ε]
    positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let R (n : ℕ) := edp079H1GradientGramResolvent hL (hε n)
  let A (n : ℕ) := edp079H1PivotRegularizer hL (hε n)
  let Wn (n : ℕ) (t : ℝ) := R n (edp079H1GradientForce hL (P t))
  have hwork : Tendsto (fun n =>
      ∫ t, ⟪Q t, A n (A n (K t))⟫_ℝ ∂volume.restrict (Set.Icc a b)) atTop
      (𝓝 (∫ t, ⟪Q t, K t⟫_ℝ ∂volume.restrict (Set.Icc a b))) := by
    apply tendsto_integral_of_dominated_convergence (fun t => ‖Q t‖ * ‖K t‖)
    · intro n
      exact hQmem.aestronglyMeasurable.inner
        (((A n).comp (A n)).continuous.comp_aestronglyMeasurable hKmem.aestronglyMeasurable)
    · exact hQmem.norm.integrable_mul hKmem.norm
    · intro n
      filter_upwards [] with t
      exact (norm_inner_le_norm (Q t) _).trans
        (mul_le_mul_of_nonneg_left
          ((edp079H1_pivotRegularizer_contraction hL (hε n) (A n (K t))).trans
            (edp079H1_pivotRegularizer_contraction hL (hε n) (K t))) (norm_nonneg _))
    · filter_upwards [] with t
      exact tendsto_const_nhds.inner
        (edp079H1_pivotRegularizer_squared_tendsto hL atTop ε hε hε0 (K t))
  have hend (t : ℝ) (ht : edp079H1GradientToValue hL (W t) = P t) :
      Tendsto (fun n => ‖Wn n t‖ ^ 2) atTop (𝓝 (‖W t‖ ^ 2)) := by
    have h := edp079H1_gradientGramResolvent_tendsto hL atTop ε hε hε0 (W t)
    have h' : Tendsto (fun n => Wn n t) atTop (𝓝 (W t)) := by
      simpa only [Wn, R, edp079H1GradientGram, ContinuousLinearMap.comp_apply, ht] using h
    exact h'.norm.pow 2
  have hregularized (n : ℕ) :
      2 * (∫ t, ⟪Q t, A n (A n (K t))⟫_ℝ ∂volume.restrict (Set.Icc a b)) =
        ‖Wn n b‖ ^ 2 - ‖Wn n a‖ ^ 2 := by
    have hac : AbsolutelyContinuousOnInterval (Wn n) a b := by
      let S := (R n).comp (edp079H1GradientForce hL)
      have hS : LocallyLipschitz S := S.contDiff.locallyLipschitz
      change AbsolutelyContinuousOnInterval (S ∘ P) a b
      exact edp079_absoluteContinuous_comp_locallyLipschitz (G := S) hP hS
    have heac : AbsolutelyContinuousOnInterval (fun t => ‖Wn n t‖ ^ 2) a b := by
      have h := edp079_quadraticForm_absolutelyContinuous
        (ContinuousLinearMap.id ℝ (edp079H1GradientCompletion hL)) (Wn n) hac
      simpa only [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq] using h
    have heq : (∫ t in a..b, 2 * ⟪Wn n t,
        R n (edp079H1GradientForce hL (Q t))⟫_ℝ) =
        ‖Wn n b‖ ^ 2 - ‖Wn n a‖ ^ 2 := by
      rw [← heac.integral_deriv_eq_sub]
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hder] with t ht htI
      have hd := ((R n).comp (edp079H1GradientForce hL)).hasFDerivAt.comp_hasDerivAt t
        (ht (Set.uIoc_subset_uIcc htI))
      change HasDerivAt (Wn n) (R n (edp079H1GradientForce hL (Q t))) t at hd
      have hi := HasDerivAt.inner ℝ hd hd
      have hi' : HasDerivAt (fun t => ‖Wn n t‖ ^ 2)
          (2 * ⟪Wn n t, R n (edp079H1GradientForce hL (Q t))⟫_ℝ) t := by
        simpa only [real_inner_self_eq_norm_sq, real_inner_comm, ← two_mul] using hi
      exact hi'.deriv.symm
    have hpairs : ∀ᵐ t ∂volume.restrict (Set.Icc a b),
        ⟪Wn n t, R n (edp079H1GradientForce hL (Q t))⟫_ℝ =
          ⟪Q t, A n (A n (K t))⟫_ℝ := by
      filter_upwards [hK, hPW] with t hkt hpt
      calc
        _ = ⟪edp079H1GradientForce hL (Q t), R n (Wn n t)⟫_ℝ := by
          rw [real_inner_comm, edp079H1_gradientGramResolvent_pairing]
        _ = ⟪Q t, edp079H1GradientToValue hL (R n (Wn n t))⟫_ℝ :=
          edp079H1_gradientForce_full_pairing hL _ _
        _ = _ := by
          congr 1
          rw [show Wn n t = R n (edp079H1GradientGram hL
              (edp079H1GradientForce hL (K t))) by
            simp only [Wn, hpt, hkt, edp079H1GradientGram, ContinuousLinearMap.comp_apply]]
          change edp079H1GradientToValue hL
              (R n (R n (edp079H1GradientGram hL (edp079H1GradientForce hL (K t))))) =
            edp079H1GradientToValue hL
              (R n (edp079H1GradientGram hL (R n (edp079H1GradientForce hL (K t)))))
          rw [edp079H1_gradientGramResolvent_commutes]
    have hw : (∫ t in a..b, 2 * ⟪Wn n t,
        R n (edp079H1GradientForce hL (Q t))⟫_ℝ) =
        2 * ∫ t, ⟪Q t, A n (A n (K t))⟫_ℝ ∂volume.restrict (Set.Icc a b) := by
      rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc, ← integral_const_mul]
      apply integral_congr_ae
      exact hpairs.mono fun t ht => by
        simpa only [Pi.mul_apply] using congrArg (fun x : ℝ => 2 * x) ht
    rw [← hw]
    exact heq
  have ht := (hend b hPb).sub (hend a hPa)
  have hl := tendsto_nhds_unique_of_forall (hwork.const_mul 2) ht hregularized
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  exact hl.symm

#print axioms edp079H1_bending_chain_rule

set_option synthInstance.maxHeartbeats 200000 in
/-- The weak spatial derivative of curvature is the pivot representative
of its gradient-dual functional, with the integration-by-parts sign. -/
theorem edp079P4_curvature_gradient_pivot_lift {L T : ℝ} (hL : 0 < L)
    (w k : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hgradient : ∀ φ φx, EDP079P3SpatialTestPair T L φ φx →
      (∀ t ∈ Set.Icc (0 : ℝ) T, φ (t,0) = 0) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, φ (t,L) = 0) →
      (∫ z, k z * φ z ∂edp079P3SpacetimeMeasure T L) =
        -(∫ z, w z * φx z ∂edp079P3SpacetimeMeasure T L))
    (P : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L)) (hP : Continuous P)
    (W : ℝ → edp079H1GradientCompletion hL)
    (hWP : ∀ᵐ t ∂edp079P4SpaceMeasure T, edp079H1GradientToValue hL (W t) = P t)
    (hWslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ hwt : MemLp (fun x => w (t,x)) 2 (edp079P4SpaceMeasure L),
        (W t : Lp ℝ 2 (edp079P4SpaceMeasure L)) = hwt.toLp _) :
    ∃ K : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L),
      MemLp K 2 (edp079P4SpaceMeasure T) ∧
      (∀ᵐ t ∂edp079P4SpaceMeasure T, W t = edp079H1GradientForce hL (K t)) ∧
      ∀ᵐ t ∂edp079P4SpaceMeasure T,
        ∃ hkt : MemLp (fun x => k (t,x)) 2 (edp079P4SpaceMeasure L),
          K t = -hkt.toLp _ := by
  classical
  let μ := edp079P4SpaceMeasure T
  let K : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L) := fun t =>
    if h : MemLp (fun x => k (t,x)) 2 (edp079P4SpaceMeasure L)
    then -h.toLp _ else 0
  have hKslice : ∀ᵐ t ∂μ,
      ∃ hkt : MemLp (fun x => k (t,x)) 2 (edp079P4SpaceMeasure L),
        K t = -hkt.toLp _ := by
    filter_upwards [edp079P4_memLp_slices (Lp.memLp k)] with t ht
    exact ⟨ht, by simp [K, ht]⟩
  have hpair : ∀ᵐ t ∂μ, ∀ g : edp079H1GradientCompletion hL,
      ⟪W t, g⟫_ℝ = ⟪K t, edp079H1GradientToValue hL g⟫_ℝ := by
    have h := edp079H1_regular_pairing_extends_ae hL W (fun _ => 0) K (by
      intro φ
      have hs := edp079P4_weak_spatial_zero_test_pair_ae hL hgradient φ.phi φ.phix
        φ.phi_continuousOn φ.phix_continuousOn (fun x _ => φ.hasDerivAt_phi x)
        φ.phi_zero_left φ.phi_zero_right
      filter_upwards [hs, hWslice, hKslice] with t hs hw hk
      obtain ⟨hwt, hwtW⟩ := hw
      obtain ⟨hkt, hktK⟩ := hk
      have hgrad : ((edp079H1GradientOfRegular hL φ :
          edp079H1GradientCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) =
          edp079H02SlopeLp hL φ := by
        unfold edp079H1GradientOfRegular
        exact edp079H02_regular_curvatureCompletionToSlopeLp hL φ
      have hw : ⟪W t, edp079H1GradientOfRegular hL φ⟫_ℝ =
          ∫ x, w (t,x) * φ.phix x ∂edp079P4SpaceMeasure L := by
        change ⟪(W t : Lp ℝ 2 (edp079P4SpaceMeasure L)),
          (edp079H1GradientOfRegular hL φ : Lp ℝ 2 (edp079P4SpaceMeasure L))⟫_ℝ = _
        rw [hwtW, hgrad, L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hwt.coeFn_toLp, (edp079H02SlopeMemLp hL φ).coeFn_toLp] with x hx hy
        change edp079H02SlopeLp hL φ x = φ.phix x at hy
        simp only [hx, hy, Real.inner_apply]
      have hk : ⟪K t, edp079H1GradientToValue hL
          (edp079H1GradientOfRegular hL φ)⟫_ℝ =
          -(∫ x, k (t,x) * φ.phi x ∂edp079P4SpaceMeasure L) := by
        rw [hktK, inner_neg_left, edp079H1_gradientToValue_regular, L2.inner_def]
        congr 1
        apply integral_congr_ae
        filter_upwards [hkt.coeFn_toLp, (edp079H02ValueMemLp hL φ).coeFn_toLp] with x hx hy
        change edp079H02ValueLp hL φ x = φ.phi x at hy
        simp only [hx, hy, Real.inner_apply]
      rw [inner_zero_left, zero_add, hw, hk]
      linarith)
    filter_upwards [h] with t ht g
    simpa only [inner_zero_left, zero_add] using ht g
  have hforce : ∀ᵐ t ∂μ, W t = edp079H1GradientForce hL (K t) := by
    filter_upwards [hpair] with t ht
    apply ext_inner_right ℝ
    intro g
    rw [ht, edp079H1_gradientForce_full_pairing]
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  let : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩
  let : MeasurableSpace (edp079H1GradientCompletion hL) :=
    borel (edp079H1GradientCompletion hL)
  let : BorelSpace (edp079H1GradientCompletion hL) := ⟨rfl⟩
  let : MeasurableSpace (Lp ℝ 2 (edp079P4SpaceMeasure L)) :=
    borel (Lp ℝ 2 (edp079P4SpaceMeasure L))
  let : BorelSpace (Lp ℝ 2 (edp079P4SpaceMeasure L)) := ⟨rfl⟩
  have hWmeas : AEStronglyMeasurable W μ := by
    apply aestronglyMeasurable_iff_aemeasurable.2
    apply ((edp079H1GradientToValue hL).continuous.measurableEmbedding
      (edp079H1_gradientToValue_injective hL)).aemeasurable_comp_iff.1
    have hJP : ((edp079H1GradientToValue hL) ∘ W) =ᵐ[μ] P := hWP
    exact hP.measurable.aemeasurable.congr hJP.symm
  have hKmeas : AEStronglyMeasurable K μ := by
    apply aestronglyMeasurable_iff_aemeasurable.2
    apply ((edp079H1GradientForce hL).continuous.measurableEmbedding
      (edp079H1_gradientForce_injective hL)).aemeasurable_comp_iff.1
    have hFK : ((edp079H1GradientForce hL) ∘ K) =ᵐ[μ] W :=
      hforce.mono fun _ h => h.symm
    exact hWmeas.aemeasurable.congr hFK.symm
  have hnorm : ∀ᵐ t ∂μ,
      ‖K t‖ ^ 2 = ∫ x, k (t,x) ^ 2 ∂edp079P4SpaceMeasure L := by
    filter_upwards [hKslice] with t ht
    obtain ⟨hkt, hk⟩ := ht
    rw [hk, norm_neg, edp079_memLp_norm_sq_integral hkt]
  have hint : Integrable (fun t => ‖K t‖ ^ 2) μ := by
    apply ((Lp.memLp k).integrable_sq.integral_prod_left).congr
    exact hnorm.mono fun _ h => h.symm
  exact ⟨K, (memLp_two_iff_integrable_sq_norm hKmeas).2 hint, hforce, hKslice⟩

#print axioms edp079P4_curvature_gradient_pivot_lift

/-- The weak curvature gradient closes the bending energy balance on every
subinterval, without differentiating curvature in the strong sense. -/
theorem edp079P4_weak_bending_energy_balance {L T : ℝ} (hL : 0 < L)
    (q w k : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hgradient : ∀ φ φx, EDP079P3SpatialTestPair T L φ φx →
      (∀ t ∈ Set.Icc (0 : ℝ) T, φ (t,0) = 0) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, φ (t,L) = 0) →
      (∫ z, k z * φ z ∂edp079P3SpacetimeMeasure T L) =
        -(∫ z, w z * φx z ∂edp079P3SpacetimeMeasure T L))
    (P Q : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (W : ℝ → edp079H1GradientCompletion hL)
    (hPc : Continuous P) (hPac : AbsolutelyContinuousOnInterval P 0 T)
    (hPder : ∀ᵐ t, t ∈ Set.Icc (0 : ℝ) T → HasDerivAt P (Q t) t)
    (hQmem : MemLp Q 2 (edp079P4SpaceMeasure T))
    (hQslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ hqt : MemLp (fun x => q (t,x)) 2 (edp079P4SpaceMeasure L),
        Q t = hqt.toLp _)
    (hWP : ∀ t ∈ Set.Icc (0 : ℝ) T, edp079H1GradientToValue hL (W t) = P t)
    (hWslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ hwt : MemLp (fun x => w (t,x)) 2 (edp079P4SpaceMeasure L),
        (W t : Lp ℝ 2 (edp079P4SpaceMeasure L)) = hwt.toLp _)
    (s t : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) T) (ht : t ∈ Set.Icc (0 : ℝ) T) (hst : s ≤ t) :
    ‖W t‖ ^ 2 - ‖W s‖ ^ 2 =
      -2 * ∫ r in s..t, ∫ x, q (r,x) * k (r,x) ∂edp079P4SpaceMeasure L := by
  have hWPae : ∀ᵐ r ∂edp079P4SpaceMeasure T, edp079H1GradientToValue hL (W r) = P r :=
    (ae_restrict_mem measurableSet_Icc).mono fun r hr => hWP r hr
  obtain ⟨K, hKmem, hK, hKslice⟩ :=
    edp079P4_curvature_gradient_pivot_lift hL w k hgradient P hPc W hWPae hWslice
  have hsub : Set.Icc s t ⊆ Set.Icc (0 : ℝ) T := Set.Icc_subset_Icc hs.1 ht.2
  have hμ : volume.restrict (Set.Icc s t) ≤ edp079P4SpaceMeasure T :=
    Measure.restrict_mono_set volume hsub
  have hT : 0 ≤ T := hs.1.trans hs.2
  have hsub' : Set.uIcc s t ⊆ Set.uIcc (0 : ℝ) T := by
    rw [Set.uIcc_of_le hst, Set.uIcc_of_le hT]
    exact hsub
  have hder : ∀ᵐ r, r ∈ Set.uIcc s t → HasDerivAt P (Q r) r := by
    filter_upwards [hPder] with r hr hmem
    apply hr
    simpa only [Set.uIcc_of_le hT] using hsub' hmem
  have hPWforward : ∀ᵐ r ∂volume.restrict (Set.Icc s t),
      edp079H1GradientToValue hL (W r) = P r := ae_mono hμ hWPae
  have hPW : ∀ᵐ r ∂volume.restrict (Set.Icc s t),
      P r = edp079H1GradientToValue hL (W r) := by
    filter_upwards [hPWforward] with r hr
    exact hr.symm
  have hpair := edp079H1_bending_chain_rule hL s t hst P Q K W
    (hPac.mono hsub') hder (hWP s hs) (hWP t ht) (ae_mono hμ hK)
    hPW
    (hQmem.mono_measure hμ) (hKmem.mono_measure hμ)
  have hwork : (∫ r in s..t, ⟪Q r, K r⟫_ℝ) =
      -(∫ r in s..t, ∫ x, q (r,x) * k (r,x) ∂edp079P4SpaceMeasure L) := by
    rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst,
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [ae_mono hμ hQslice, ae_mono hμ hKslice] with r hq hk
    obtain ⟨hqt, hqtQ⟩ := hq
    obtain ⟨hkt, hktK⟩ := hk
    rw [hqtQ, hktK, inner_neg_right, L2.inner_def]
    congr 1
    apply integral_congr_ae
    filter_upwards [hqt.coeFn_toLp, hkt.coeFn_toLp] with x hx hy
    simp only [hx, hy, Real.inner_apply]
  rw [hwork] at hpair
  linarith

#print axioms edp079P4_weak_bending_energy_balance

/-- A weakly continuous curvature trace becomes strongly continuous once
its bending energy satisfies the weak chain rule. -/
theorem edp079P4_bending_trace_strong_continuity {L T : ℝ} (hL : 0 < L)
    (q k : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (W : ℝ → edp079H1GradientCompletion hL)
    (hweak : ∀ z, ContinuousOn (fun t => ⟪W t, z⟫_ℝ) (Set.Icc 0 T))
    (henergy : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖W t‖ ^ 2 - ‖W 0‖ ^ 2 =
        -2 * ∫ r in (0 : ℝ)..t, ∫ x, q (r,x) * k (r,x) ∂edp079P4SpaceMeasure L) :
    ContinuousOn W (Set.Icc 0 T) := by
  let F : ℝ → ℝ := fun t => ∫ x, q (t,x) * k (t,x) ∂edp079P4SpaceMeasure L
  have hF : Integrable F (edp079P4SpaceMeasure T) :=
    ((Lp.memLp q).integrable_mul (Lp.memLp k)).integral_prod_left
  let G := (Set.Icc (0 : ℝ) T).indicator F
  have hG : Integrable G volume := by
    change IntegrableOn F (Set.Icc (0 : ℝ) T) volume at hF
    exact hF.integrable_indicator measurableSet_Icc
  let A : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..t, G r
  have hAc : Continuous A := hG.continuous_primitive 0
  have hnorm : ContinuousOn (fun t => ‖W t‖ ^ 2) (Set.Icc 0 T) := by
    have hc : ContinuousOn (fun t => ‖W 0‖ ^ 2 - 2 * A t) (Set.Icc 0 T) := by
      fun_prop
    apply hc.congr
    intro t ht
    have hI : (∫ r in (0 : ℝ)..t, G r) = ∫ r in (0 : ℝ)..t, F r := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [] with r hr
      have hr' : r ∈ Set.Icc (0 : ℝ) T := by
        have hr'' : r ∈ Set.Icc (0 : ℝ) t := by
          simpa only [Set.uIcc_of_le ht.1] using Set.uIoc_subset_uIcc hr
        exact ⟨hr''.1, hr''.2.trans ht.2⟩
      simp [G, hr']
    have he := henergy t ht
    change ‖W t‖ ^ 2 - ‖W 0‖ ^ 2 =
      -2 * ∫ r in (0 : ℝ)..t, F r at he
    change ‖W t‖ ^ 2 = ‖W 0‖ ^ 2 - 2 * A t
    dsimp [A]
    rw [hI]
    change ‖(W t : Lp ℝ 2 (edp079P4SpaceMeasure L))‖ ^ 2 -
      ‖(W 0 : Lp ℝ 2 (edp079P4SpaceMeasure L))‖ ^ 2 =
        -2 * ∫ r in (0 : ℝ)..t, F r at he
    linarith
  intro t ht
  have hw := (hweak (W t) t ht).tendsto
  have hn := (hnorm t ht).tendsto
  have hsq : Tendsto (fun r => ‖W r - W t‖ ^ 2) (𝓝[Set.Icc 0 T] t) (𝓝 0) := by
    have h := (hn.sub (hw.const_mul 2)).add (tendsto_const_nhds (x := ‖W t‖ ^ 2))
    convert h using 1
    · funext r
      rw [norm_sub_sq_real]
    · rw [real_inner_self_eq_norm_sq]
      ring
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  change Tendsto (fun r => Real.sqrt (‖W r - W t‖ ^ 2))
    (𝓝[Set.Icc 0 T] t) (𝓝 (Real.sqrt 0)) at h
  simp only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] at h
  exact tendsto_iff_norm_sub_tendsto_zero.mpr h

#print axioms edp079P4_bending_trace_strong_continuity

/-- The Galerkin virial bound and the kinetic lift yield the weak bending
balance and a strongly continuous curvature trace on one subsequence. -/
theorem edp079Galerkin_virial_weak_bending_balance {L T : ℝ}
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (hL : 0 < L) (hT : 0 < T)
    {ρ ν γ ε κ c B V : ℝ} (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ) (hB : 0 ≤ B)
    {Pot Vprime : ℝ → ℝ} (hPot : ∀ y, HasDerivAt Pot (-Vprime y) y)
    (hVp : Continuous Vprime)
    (hs : ∀ j t, t ∈ Set.Icc (0 : ℝ) T → ∀ i : Fin j,
      edp079GalerkinTrajectoryModeResidual (family.finite j).toGalerkinFamily (a j)
        ρ ν γ ε κ c Vprime t i = 0)
    (ha : ∀ j, Continuous (a j).dAcceleration)
    (hBbound : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXX (family.finite j).toGalerkinFamily (a j) t x) ^ 2) ≤ B)
    (hVbound : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (family.finite j).toGalerkinFamily (a j) t x) ^ 2) ≤ V)
    (hsmall : 4 * |c| * L * B * edp079VirialA2Constant < ε)
    {u₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (H : EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime u₀ u₁ u p w v q)
    (s : ℕ → ℕ)
    (hp : Tendsto (fun n => edp079P3SlopeLp family a T (s n)) atTop (𝓝 p))
    (hw : Tendsto (fun n => edp079P3CurvatureLp hL.le family a T (s n)) atTop (𝓝 w))
    (g : ℝ → edp079H1GradientCompletion hL)
    (hg : MemLp g 2 (edp079P4SpaceMeasure T))
    (U : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hgU : ∀ᵐ t ∂edp079P4SpaceMeasure T, edp079H1GradientToValue hL (g t) = U t)
    (hU : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ hv : MemLp (fun x => v (t,x)) 2 (edp079P4SpaceMeasure L),
        U t = ρ • hv.toLp _) :
    ∃ (r : ℕ → ℕ) (k : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
      (P Q : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
      (W : ℝ → edp079H1GradientCompletion hL)
      (K : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L)),
      StrictMono r ∧
      EDP079P4WeakLimit (edp079P3SpacetimeMeasure T L)
        (fun n => edp079GalerkinThirdDerivativeField family a (s (r n))) k ∧
      (∀ φ φx, EDP079P3SpatialTestPair T L φ φx →
        (∀ t ∈ Set.Icc (0 : ℝ) T, φ (t, 0) = 0) →
        (∀ t ∈ Set.Icc (0 : ℝ) T, φ (t, L) = 0) →
        (∫ z, k z * φ z ∂edp079P3SpacetimeMeasure T L) =
          -(∫ z, w z * φx z ∂edp079P3SpacetimeMeasure T L)) ∧
      (∀ φ φx, EDP079P3SpatialTestPair T L φ φx →
        (∀ t ∈ Set.Icc (0 : ℝ) T, φ (t, 0) = 0) →
        (∀ t ∈ Set.Icc (0 : ℝ) T, φ (t, L) = 0) →
        2 * (∫ z, (p z * w z ^ 2) * φ z ∂edp079P3SpacetimeMeasure T L) +
          (∫ z, k z * (p z ^ 2 * φ z) ∂edp079P3SpacetimeMeasure T L) =
            -(∫ z, (p z ^ 2 * w z) * φx z ∂edp079P3SpacetimeMeasure T L)) ∧
      Continuous P ∧ AbsolutelyContinuousOnInterval P 0 T ∧
      MemLp Q 2 (edp079P4SpaceMeasure T) ∧
      (∀ᵐ t, t ∈ Set.Icc (0 : ℝ) T → HasDerivAt P (Q t) t) ∧
      MemLp K 2 (edp079P4SpaceMeasure T) ∧
      (∀ᵐ t ∂edp079P4SpaceMeasure T, W t = edp079H1GradientForce hL (K t)) ∧
      (∀ᵐ t ∂edp079P4SpaceMeasure T,
        ∃ hkt : MemLp (fun x => k (t,x)) 2 (edp079P4SpaceMeasure L),
          -K t = hkt.toLp _) ∧
      ContinuousOn W (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        ‖W t‖ ≤ √B ∧ edp079H1GradientToValue hL (W t) = P t) ∧
      (∀ᵐ t ∂edp079P4SpaceMeasure T,
        ∃ hpt : MemLp (fun x => p (t,x)) 2 (edp079P4SpaceMeasure L),
          P t = hpt.toLp _) ∧
      (∀ᵐ t ∂edp079P4SpaceMeasure T,
        ∃ hqt : MemLp (fun x => q (t,x)) 2 (edp079P4SpaceMeasure L),
          Q t = hqt.toLp _) ∧
      (∀ᵐ t ∂edp079P4SpaceMeasure T,
        ∃ hwt : MemLp (fun x => w (t,x)) 2 (edp079P4SpaceMeasure L),
          (W t : Lp ℝ 2 (edp079P4SpaceMeasure L)) = hwt.toLp _) ∧
      ∀ s' ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T, s' ≤ t →
        ‖W t‖ ^ 2 - ‖W s'‖ ^ 2 =
          -2 * ∫ r' in s'..t, ∫ x, q (r',x) * k (r',x) ∂edp079P4SpaceMeasure L := by
  obtain ⟨P, Q, hQ, hPc, hPac, hPslice, hQslice, _, hPder⟩ :=
    edp079P4_weak_solution_slope_time_trace hL hT hρ.ne' H g hg U hgU hU
  obtain ⟨W, hWP, hWweak, hWslice⟩ :=
    edp079Galerkin_slope_curvature_weak_trace hL hT hB family a s p w hw hBbound
      H.spatial.curvature P hPc hPslice
  obtain ⟨r, k, hr, hk, _, _, hgradient, hcubic⟩ :=
    edp079Galerkin_curvature_and_cubic_flux_gradients_of_virial family a hL hT.le
      hρ hν hγ hPot hVp hs ha hBbound hVbound hsmall s p w hp hw
  have hbalance (s' : ℝ) (hs' : s' ∈ Set.Icc (0 : ℝ) T)
      (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) (hst : s' ≤ t) :
      ‖W t‖ ^ 2 - ‖W s'‖ ^ 2 =
        -2 * ∫ r' in s'..t, ∫ x, q (r',x) * k (r',x) ∂edp079P4SpaceMeasure L :=
    edp079P4_weak_bending_energy_balance hL q w k hgradient P Q W hPc hPac hPder
      hQ hQslice (fun t ht => (hWP t ht).2) hWslice s' t hs' ht hst
  have hstrong : ContinuousOn W (Set.Icc 0 T) :=
    edp079P4_bending_trace_strong_continuity hL q k W hWweak
      (fun t ht => hbalance 0 ⟨le_rfl, hT.le⟩ t ht ht.1)
  have hWPae : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      edp079H1GradientToValue hL (W t) = P t :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => (hWP t ht).2
  obtain ⟨K, hK, hforce, hKslice⟩ :=
    edp079P4_curvature_gradient_pivot_lift hL w k hgradient P hPc W hWPae hWslice
  have hks : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ hkt : MemLp (fun x => k (t,x)) 2 (edp079P4SpaceMeasure L),
        -K t = hkt.toLp _ := by
    filter_upwards [hKslice] with t ht
    obtain ⟨hkt, ht⟩ := ht
    exact ⟨hkt, by rw [ht, neg_neg]⟩
  exact ⟨r, k, P, Q, W, K, hr, hk, hgradient, hcubic, hPc, hPac, hQ, hPder,
    hK, hforce, hks, hstrong, hWP,
    hPslice, hQslice, hWslice, hbalance⟩

#print axioms edp079Galerkin_virial_weak_bending_balance

/-- The weak kinetic and bending chains cancel the bending work. The
remaining work includes the cubic term and is not assumed to be an
energy derivative. -/
theorem edp079P4_kinetic_bending_balance {L T ρ ε : ℝ} (hL : 0 < L)
    (hρ : ρ ≠ 0)
    (q k : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (F g : ℝ → edp079H1GradientCompletion hL)
    (U : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L))
    (W : ℝ → edp079H1GradientCompletion hL) (R : ℝ → ℝ)
    (hwork : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ⟪F t, g t⟫_ℝ = ρ * (ε * (∫ x, q (t,x) * k (t,x)
        ∂edp079P4SpaceMeasure L) + R t))
    (hkinetic : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖U t‖ ^ 2 - ρ ^ 2 * ‖u₁‖ ^ 2 =
        2 * ∫ r in (0 : ℝ)..t, ⟪F r, g r⟫_ℝ)
    (hbending : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖W t‖ ^ 2 - ‖W 0‖ ^ 2 =
        -2 * ∫ r in (0 : ℝ)..t, ∫ x, q (r,x) * k (r,x)
          ∂edp079P4SpaceMeasure L)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T)
    (hR : IntervalIntegrable R volume 0 t) :
    (‖U t‖ ^ 2 / (2 * ρ) + ε / 2 * ‖W t‖ ^ 2) -
        (ρ / 2 * ‖u₁‖ ^ 2 + ε / 2 * ‖W 0‖ ^ 2) =
      ∫ r in (0 : ℝ)..t, R r := by
  let K : ℝ → ℝ := fun r => ∫ x, q (r,x) * k (r,x) ∂edp079P4SpaceMeasure L
  have hK : Integrable K (edp079P4SpaceMeasure T) :=
    ((Lp.memLp q).integrable_mul (Lp.memLp k)).integral_prod_left
  have hsub : Set.uIcc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T := by
    rw [Set.uIcc_of_le ht.1]
    exact fun r hr => ⟨hr.1, hr.2.trans ht.2⟩
  have hKi : IntervalIntegrable K volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2
      (hK.mono_measure (Measure.restrict_mono_set volume (by
        simpa [Set.uIcc_of_le ht.1] using hsub)))
  have hk := edp079P4_kinetic_balance_of_velocity_work hL F g U u₁
    (fun r => ε * K r + R r) hwork hkinetic t ht
  have hb := hbending t ht
  change ‖W t‖ ^ 2 - ‖W 0‖ ^ 2 = -2 * ∫ r in (0 : ℝ)..t, K r at hb
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hKi.const_mul ε) hR,
    intervalIntegral.integral_const_mul] at hk
  have hcancel := congrArg (fun x : ℝ => ρ * ε * x) hb
  field_simp [hρ]
  nlinarith [hcancel]

#print axioms edp079P4_kinetic_bending_balance

/-- The slope trace retains its zero spatial mean at every time, including
the endpoints, when it is the weak derivative of a clamped displacement. -/
theorem edp079P4_slope_trace_mem_gradient_completion {L T : ℝ}
    (hL : 0 < L) (hT : 0 < T)
    (u p : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hspace : EDP079P3WeakSpatialDerivative T L u p)
    (P : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L)) (hP : Continuous P)
    (hPslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ hpt : MemLp (fun x => p (t,x)) 2 (edp079P4SpaceMeasure L),
        P t = hpt.toLp _) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, P t ∈ edp079H1GradientCompletion hL := by
  have hclosed : IsClosed (P ⁻¹' (edp079H1GradientCompletion hL :
      Set (Lp ℝ 2 (edp079P4SpaceMeasure L)))) :=
    ((edp079H02CurvatureCompletionToSlopeLp hL).toLinearMap.range.isClosed_topologicalClosure).preimage hP
  have hae : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      P t ∈ edp079H1GradientCompletion hL := by
    filter_upwards [hPslice, edp079P4_weak_spatial_gradient_slices_ae hL u p hspace]
      with t hp hs
    obtain ⟨hpt, hptP⟩ := hp
    obtain ⟨_, _, g, hg, _⟩ := hs
    rw [hptP, ← hg]
    exact g.property
  have hsupp : (edp079P4SpaceMeasure T).support ⊆
      P ⁻¹' (edp079H1GradientCompletion hL : Set (Lp ℝ 2 (edp079P4SpaceMeasure L))) :=
    Measure.support_subset_of_isClosed hclosed hae
  have hinterior : Set.Ioo (0 : ℝ) T ⊆
      P ⁻¹' (edp079H1GradientCompletion hL : Set (Lp ℝ 2 (edp079P4SpaceMeasure L))) := by
    intro t ht
    apply hsupp
    apply (Measure.interior_inter_support (μ := (volume : Measure ℝ))
      (s := Set.Icc (0 : ℝ) T))
    exact ⟨by simpa only [interior_Icc] using ht, by
      rw [Measure.support_eq_univ]
      exact Set.mem_univ _⟩
  have hsub : Set.Icc (0 : ℝ) T ⊆
      P ⁻¹' (edp079H1GradientCompletion hL : Set (Lp ℝ 2 (edp079P4SpaceMeasure L))) := by
    rw [← closure_Ioo (ne_of_lt hT)]
    exact closure_minimal hinterior hclosed
  exact fun t ht => hsub ht

#print axioms edp079P4_slope_trace_mem_gradient_completion

/-- A completed gradient whose primitive also has zero mean is a clamped
curvature, with both affine moments equal to zero. -/
theorem edp079H1_gradient_mem_curvature_completion {L : ℝ} (hL : 0 < L)
    (w : edp079H1GradientCompletion hL)
    (hp : edp079H1GradientToValue hL w ∈ edp079H1GradientCompletion hL) :
    (w : Lp ℝ 2 (edp079P4SpaceMeasure L)) ∈ edp079H02CurvatureCompletion hL := by
  rw [edp079P9_curvatureCompletion_iff_affine_orthogonal]
  constructor
  · simpa [edp079P9AffineOneLp, edp079H1ConstantLp] using
      edp079H1_gradient_mean_zero hL w
  · have hm := edp079H1_gradient_first_moment hL w
    have hpzero := edp079H1_gradient_mean_zero hL
      ⟨edp079H1GradientToValue hL w, hp⟩
    rw [hpzero, neg_zero] at hm
    have hid : edp079P9AffineIdLp hL = edp079H1CoordinateLp L := by
      apply Lp.ext
      filter_upwards [(edp079P4_interval_memLp
        (L := L) (b := id) continuous_id.continuousOn 2).coeFn_toLp,
        (edp079P4_interval_memLp (L := L) (b := fun x : ℝ => x)
          continuous_id.continuousOn 2).coeFn_toLp] with x h₁ h₂
      change (edp079P4_interval_memLp (L := L) (b := fun x : ℝ => x)
        continuous_id.continuousOn 2).toLp _ x = _
      rw [h₂]
      change x = (edp079P4_interval_memLp (L := L) (b := id)
        continuous_id.continuousOn 2).toLp _ x
      rw [h₁]
      rfl
    rw [hid]
    exact hm

#print axioms edp079H1_gradient_mem_curvature_completion

/-- The weak displacement relation and the slope-curvature trace give
clamped curvature at every time, not merely almost everywhere. -/
theorem edp079P4_curvature_trace_mem_clamped_completion {L T : ℝ}
    (hL : 0 < L) (hT : 0 < T)
    (u p : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hspace : EDP079P3WeakSpatialDerivative T L u p)
    (P : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L)) (hP : Continuous P)
    (hPslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ hpt : MemLp (fun x => p (t,x)) 2 (edp079P4SpaceMeasure L),
        P t = hpt.toLp _)
    (W : ℝ → edp079H1GradientCompletion hL)
    (hWP : ∀ t ∈ Set.Icc (0 : ℝ) T, edp079H1GradientToValue hL (W t) = P t) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      (W t : Lp ℝ 2 (edp079P4SpaceMeasure L)) ∈ edp079H02CurvatureCompletion hL := by
  intro t ht
  apply edp079H1_gradient_mem_curvature_completion hL
  rw [hWP t ht]
  exact edp079P4_slope_trace_mem_gradient_completion hL hT u p hspace P hP hPslice t ht

#print axioms edp079P4_curvature_trace_mem_clamped_completion

/-- A strongly continuous curvature trace can be viewed continuously in
the clamped curvature space when its values lie there. -/
theorem edp079P4_clamped_curvature_strong_trace {L T : ℝ} (hL : 0 < L)
    (W : ℝ → edp079H1GradientCompletion hL)
    (hW : ContinuousOn W (Set.Icc (0 : ℝ) T))
    (hclamped : ∀ t ∈ Set.Icc (0 : ℝ) T,
      (W t : Lp ℝ 2 (edp079P4SpaceMeasure L)) ∈ edp079H02CurvatureCompletion hL) :
    ∃ Z : ℝ → edp079H02CurvatureCompletion hL,
      ContinuousOn Z (Set.Icc (0 : ℝ) T) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        (Z t : Lp ℝ 2 (edp079P4SpaceMeasure L)) = W t := by
  classical
  let Z : ℝ → edp079H02CurvatureCompletion hL := fun t =>
    if ht : t ∈ Set.Icc (0 : ℝ) T then ⟨W t, hclamped t ht⟩ else 0
  have hZ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
      (Z t : Lp ℝ 2 (edp079P4SpaceMeasure L)) = W t := by
    simp only [Z, dite_eq_left ht]
  refine ⟨Z, ?_, hZ⟩
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous (fun t : Set.Icc (0 : ℝ) T =>
      (W t : Lp ℝ 2 (edp079P4SpaceMeasure L))) :=
    (continuousOn_iff_continuous_domRestrict.mp hW).subtype_val
  have hsub : Continuous (fun t : Set.Icc (0 : ℝ) T =>
      (⟨(W t : Lp ℝ 2 (edp079P4SpaceMeasure L)),
        hclamped t t.property⟩ : edp079H02CurvatureCompletion hL)) :=
    hc.subtype_mk _
  convert hsub using 1
  funext t
  apply Subtype.ext
  exact hZ t t.property

#print axioms edp079P4_clamped_curvature_strong_trace

/-- The spectral state with prescribed curvature and zero velocity,
using unit bending normalization. -/
noncomputable def edp079P4_curvature_phase {L : ℝ} (hL : 0 < L)
    (z : edp079H02CurvatureCompletion hL) : SpectralPhaseSpace :=
  (edp079SpectralSynthesis hL).symm (WithLp.toLp 2 (z, 0))

theorem edp079P4_curvature_phase_continuous {L : ℝ} (hL : 0 < L) :
    Continuous (edp079P4_curvature_phase hL) := by
  unfold edp079P4_curvature_phase
  exact (edp079SpectralSynthesis hL).symm.continuous.comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (edp079H02CurvatureCompletion hL)
      (edp079P9SpatialLp L)).symm.continuous.comp
        (continuous_id.prodMk continuous_const))

theorem edp079P4_curvature_phase_curvature {L : ℝ} (hL : 0 < L)
    (z : edp079H02CurvatureCompletion hL) :
    edp079SpectralCurvature (ε := 1) hL (edp079P4_curvature_phase hL z) = z := by
  simp [edp079SpectralCurvature, edp079P4_curvature_phase]

/-- The two reconstructions of the slope from a clamped curvature agree. -/
theorem edp079P4_clamped_curvature_slope_eq {L : ℝ} (hL : 0 < L)
    (w : edp079H1GradientCompletion hL) (z : edp079H02CurvatureCompletion hL)
    (hz : (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) = w) :
    edp079H1GradientToValue hL w = edp079H02CurvatureCompletionToSlopeLp hL z := by
  let X := edp079P4_curvature_phase hL z
  have hcurv : edp079SpectralCurvature (ε := 1) hL X = z :=
    edp079P4_curvature_phase_curvature hL z
  obtain ⟨F, _, hFac, hFeq, hFder, hF0, _⟩ :=
    edp079H1_gradientToValue_zero_traces hL w
  have hprimitive (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) L) :
      F x = ∫ y in (0 : ℝ)..x, (w : Lp ℝ 2 (edp079P4SpaceMeasure L)) y := by
    have hsub : Set.uIcc (0 : ℝ) x ⊆ Set.uIcc (0 : ℝ) L := by
      rw [Set.uIcc_of_le hx.1, Set.uIcc_of_le hL.le]
      exact Set.Icc_subset_Icc_right hx.2
    have hf := (hFac.mono hsub).integral_deriv_eq_sub
    have hi : (∫ y in (0 : ℝ)..x, deriv F y) =
        ∫ y in (0 : ℝ)..x, (w : Lp ℝ 2 (edp079P4SpaceMeasure L)) y := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hFder] with y hy hyI
      have hy' : y ∈ Set.Icc (0 : ℝ) x := by
        simpa only [Set.uIcc_of_le hx.1] using Set.uIoc_subset_uIcc hyI
      exact (hy ⟨hy'.1, hy'.2.trans hx.2⟩).deriv
    rw [hF0, sub_zero, hi] at hf
    exact hf.symm
  have hbound := edp079_spectral_slope_bounded_ae (ε := 1) hL X
  rw [hcurv] at hbound
  apply Lp.ext
  filter_upwards [hFeq, hbound, ae_restrict_mem measurableSet_Icc] with x hF hS hx
  have hrepr : edp079SpectralSlopeBounded (ε := 1) hL X x = F x := by
    have h := edp079_spectral_slope_primitive (ε := 1) hL X ⟨x, hx⟩
    rw [hcurv, hz] at h
    simpa [edp079SpectralSlopeBounded, Set.projIcc_of_mem hL.le hx,
      hprimitive x hx] using h
  exact hF.symm.trans (hrepr.symm.trans hS.symm)

#print axioms edp079P4_clamped_curvature_slope_eq

/-- Quartic induration energy has a continuous trace along any strongly
continuous trajectory in the clamped curvature space. -/
theorem edp079P4_induration_energy_continuous_of_clamped_trace
    {L T : ℝ} (hL : 0 < L) (c : ℝ)
    (Z : ℝ → edp079H02CurvatureCompletion hL)
    (hZ : ContinuousOn Z (Set.Icc (0 : ℝ) T)) :
    ContinuousOn (fun t =>
      c / 2 * ∫ x,
        (edp079H02CurvatureCompletionToSlopeLp hL (Z t) x) ^ 2 *
        ((Z t : Lp ℝ 2 (edp079P4SpaceMeasure L)) x) ^ 2
        ∂edp079P4SpaceMeasure L) (Set.Icc (0 : ℝ) T) := by
  have henergy : Continuous (edp079SpectralIndurationEnergy (ε := 1) hL c) :=
    continuous_iff_continuousAt.mpr fun X =>
      (edp079_spectral_induration_energy_hasFDerivAt (ε := 1) hL c X).continuousAt
  have hc : ContinuousOn (fun t =>
      edp079SpectralIndurationEnergy (ε := 1) hL c
        (edp079P4_curvature_phase hL (Z t))) (Set.Icc (0 : ℝ) T) :=
    (henergy.comp (edp079P4_curvature_phase_continuous hL)).comp_continuousOn hZ
  apply hc.congr
  intro t _
  exact (edp079_spectral_induration_energy_eq_of_projections hL c _
    (edp079H02CurvatureCompletionToSlopeLp hL (Z t)) (Z t)
    (by rw [edp079P4_curvature_phase_curvature])
    (by rw [edp079P4_curvature_phase_curvature])).symm

#print axioms edp079P4_induration_energy_continuous_of_clamped_trace

/-- The weak physical induration energy has a continuous representative
up to both endpoints. This does not assert a time chain rule. -/
theorem edp079P4_weak_induration_energy_continuous_trace
    {L T : ℝ} (hL : 0 < L) (c : ℝ)
    (p w : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (P : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (W : ℝ → edp079H1GradientCompletion hL)
    (hW : ContinuousOn W (Set.Icc (0 : ℝ) T))
    (hclamped : ∀ t ∈ Set.Icc (0 : ℝ) T,
      (W t : Lp ℝ 2 (edp079P4SpaceMeasure L)) ∈ edp079H02CurvatureCompletion hL)
    (hWP : ∀ t ∈ Set.Icc (0 : ℝ) T, edp079H1GradientToValue hL (W t) = P t)
    (hPslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ hpt : MemLp (fun x => p (t,x)) 2 (edp079P4SpaceMeasure L),
        P t = hpt.toLp _)
    (hWslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ hwt : MemLp (fun x => w (t,x)) 2 (edp079P4SpaceMeasure L),
        (W t : Lp ℝ 2 (edp079P4SpaceMeasure L)) = hwt.toLp _) :
    ContinuousOn (fun t => c / 2 * ∫ x, (P t x) ^ 2 *
        ((W t : Lp ℝ 2 (edp079P4SpaceMeasure L)) x) ^ 2
        ∂edp079P4SpaceMeasure L) (Set.Icc (0 : ℝ) T) ∧
      ∀ᵐ t ∂edp079P4SpaceMeasure T,
        c / 2 * (∫ x, (P t x) ^ 2 *
          ((W t : Lp ℝ 2 (edp079P4SpaceMeasure L)) x) ^ 2
          ∂edp079P4SpaceMeasure L) =
        c / 2 * ∫ x, p (t,x) ^ 2 * w (t,x) ^ 2 ∂edp079P4SpaceMeasure L := by
  obtain ⟨Z, hZc, hZ⟩ := edp079P4_clamped_curvature_strong_trace hL W hW hclamped
  constructor
  · have hc := edp079P4_induration_energy_continuous_of_clamped_trace hL c Z hZc
    apply hc.congr
    intro t ht
    have hs := edp079P4_clamped_curvature_slope_eq hL (W t) (Z t) (hZ t ht)
    rw [hWP t ht] at hs
    change c / 2 * (∫ x, (P t x) ^ 2 *
      ((W t : Lp ℝ 2 (edp079P4SpaceMeasure L)) x) ^ 2
      ∂edp079P4SpaceMeasure L) =
      c / 2 * ∫ x, (edp079H02CurvatureCompletionToSlopeLp hL (Z t) x) ^ 2 *
        ((Z t : Lp ℝ 2 (edp079P4SpaceMeasure L)) x) ^ 2 ∂edp079P4SpaceMeasure L
    rw [hs, hZ t ht]
  · filter_upwards [hPslice, hWslice] with t hp hw
    obtain ⟨hpt, hptP⟩ := hp
    obtain ⟨hwt, hwtW⟩ := hw
    rw [hptP, hwtW]
    congr 1
    apply integral_congr_ae
    filter_upwards [hpt.coeFn_toLp, hwt.coeFn_toLp] with x hp' hw'
    rw [hp', hw']

#print axioms edp079P4_weak_induration_energy_continuous_trace

/-- The weak spatial equation supplies the clamped condition needed for
the continuous induration-energy trace. -/
theorem edp079P4_weak_solution_induration_energy_trace
    {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (c : ℝ)
    (u p w : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hspace : EDP079P3WeakSpatialDerivative T L u p)
    (P : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L)) (hP : Continuous P)
    (W : ℝ → edp079H1GradientCompletion hL)
    (hW : ContinuousOn W (Set.Icc (0 : ℝ) T))
    (hWP : ∀ t ∈ Set.Icc (0 : ℝ) T, edp079H1GradientToValue hL (W t) = P t)
    (hPslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ hpt : MemLp (fun x => p (t,x)) 2 (edp079P4SpaceMeasure L),
        P t = hpt.toLp _)
    (hWslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ hwt : MemLp (fun x => w (t,x)) 2 (edp079P4SpaceMeasure L),
        (W t : Lp ℝ 2 (edp079P4SpaceMeasure L)) = hwt.toLp _) :
    ContinuousOn (fun t => c / 2 * ∫ x, (P t x) ^ 2 *
        ((W t : Lp ℝ 2 (edp079P4SpaceMeasure L)) x) ^ 2
        ∂edp079P4SpaceMeasure L) (Set.Icc (0 : ℝ) T) ∧
      ∀ᵐ t ∂edp079P4SpaceMeasure T,
        c / 2 * (∫ x, (P t x) ^ 2 *
          ((W t : Lp ℝ 2 (edp079P4SpaceMeasure L)) x) ^ 2
          ∂edp079P4SpaceMeasure L) =
        c / 2 * ∫ x, p (t,x) ^ 2 * w (t,x) ^ 2 ∂edp079P4SpaceMeasure L :=
  edp079P4_weak_induration_energy_continuous_trace hL c p w P W hW
    (edp079P4_curvature_trace_mem_clamped_completion hL hT u p hspace P hP hPslice W hWP)
    hWP hPslice hWslice

#print axioms edp079P4_weak_solution_induration_energy_trace

/-- Strong convergence of the cubic velocity work under bounded slopes,
strong `L²` convergence of the curvature squares, curvature gradients and
velocity gradients. The slope multipliers need only converge in measure. -/
theorem edp079P4_cubic_velocity_work_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {pN wN kN qN : ℕ → Ω → ℝ} {p w k q : Ω → ℝ} {M : ℝ}
    (hm : ∀ n, AEStronglyMeasurable (pN n) μ)
    (hp : TendstoInMeasure μ pN atTop p)
    (hM : ∀ n, ∀ᵐ z ∂μ, |pN n z| ≤ M)
    (hw2 : EDP079P4StrongLimit μ 2 (fun n z => wN n z ^ 2) (fun z => w z ^ 2))
    (hk : EDP079P4StrongLimit μ 2 kN k)
    (hq : EDP079P4StrongLimit μ 2 qN q) :
    Tendsto (fun n => ∫ z,
      (pN n z * wN n z ^ 2 + pN n z ^ 2 * kN n z) * qN n z ∂μ) atTop
      (𝓝 (∫ z, (p z * w z ^ 2 + p z ^ 2 * k z) * q z ∂μ)) := by
  have hfirst := edp079P4_bounded_multiplier_strong_limit
    (by norm_num : (1 : ENNReal) ≤ 2) (by norm_num : (2 : ENNReal) ≠ ⊤)
    hm hp hM hw2
  have hpk := edp079P4_bounded_multiplier_strong_limit
    (by norm_num : (1 : ENNReal) ≤ 2) (by norm_num : (2 : ENNReal) ≠ ⊤)
    hm hp hM hk
  have hlast : EDP079P4StrongLimit μ 2
      (fun n z => pN n z ^ 2 * kN n z) (fun z => p z ^ 2 * k z) := by
    simpa only [pow_two, mul_assoc] using
      (edp079P4_bounded_multiplier_strong_limit
        (by norm_num : (1 : ENNReal) ≤ 2) (by norm_num : (2 : ENNReal) ≠ ⊤)
        hm hp hM hpk)
  have pair_limit {aN : ℕ → Ω → ℝ} {a : Ω → ℝ}
      (ha : EDP079P4StrongLimit μ 2 aN a) :
      Tendsto (fun n => ∫ z, aN n z * qN n z ∂μ) atTop
        (𝓝 (∫ z, a z * q z ∂μ)) := by
    let B := (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 2 2
    have pair_eq {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
        B (hf.toLp f) (hg.toLp g) = ∫ z, f z * g z ∂μ := by
      dsimp only [B]
      rw [ContinuousLinearMap.lpPairing_eq_integral]
      exact integral_congr_ae (hf.coeFn_toLp.mul hg.coeFn_toLp)
    simpa only [pair_eq] using edp079_tendsto_continuous_bilinear B _ _
      _ _ ha.tendsto_toLp hq.tendsto_toLp
  have hsum := (pair_limit hfirst).add (pair_limit hlast)
  have hseq (n : ℕ) :
      (∫ z, (pN n z * wN n z ^ 2 + pN n z ^ 2 * kN n z) * qN n z ∂μ) =
        (∫ z, (pN n z * wN n z ^ 2) * qN n z ∂μ) +
          ∫ z, (pN n z ^ 2 * kN n z) * qN n z ∂μ := by
    simp_rw [add_mul]
    exact integral_add ((hfirst.memSeq n).integrable_mul (hq.memSeq n))
      ((hlast.memSeq n).integrable_mul (hq.memSeq n))
  have hlim :
      (∫ z, (p z * w z ^ 2 + p z ^ 2 * k z) * q z ∂μ) =
        (∫ z, (p z * w z ^ 2) * q z ∂μ) +
          ∫ z, (p z ^ 2 * k z) * q z ∂μ := by
    simp_rw [add_mul]
    exact integral_add (hfirst.memLimit.integrable_mul hq.memLimit)
      (hlast.memLimit.integrable_mul hq.memLimit)
  simpa only [hseq, hlim] using hsum

#print axioms edp079P4_cubic_velocity_work_tendsto

/-- Strong `L⁴` convergence gives the strong `L²` convergence of the
curvature squares needed in the cubic work limit. -/
theorem edp079P4_square_strong_limit_of_L4
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {wN : ℕ → Ω → ℝ} {w : Ω → ℝ}
    (hw : EDP079P4StrongLimit μ 4 wN w) :
    EDP079P4StrongLimit μ 2 (fun n z => wN n z ^ 2) (fun z => w z ^ 2) := by
  let : Fact ((1 : ENNReal) ≤ 4) := ⟨by norm_num⟩
  let : ENNReal.HolderTriple 4 4 2 := ⟨by
    have h : (4 : ℝ)⁻¹ + (4 : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by norm_num
    simpa [ENNReal.ofReal_add, ENNReal.ofReal_inv_of_pos] using congrArg ENNReal.ofReal h⟩
  let B := (ContinuousLinearMap.mul ℝ ℝ).holderL μ 4 4 2
  have hrep (f : Ω → ℝ) (hf : MemLp f 4 μ) :
      ⇑(B (hf.toLp f) (hf.toLp f)) =ᵐ[μ] fun z => f z ^ 2 := by
    have h := (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder
      (hf.toLp f) (hf.toLp f) (p := 4) (q := 4) (r := 2)
    filter_upwards [h, hf.coeFn_toLp] with z hz hfz
    simpa [B, pow_two, hfz] using hz
  apply EDP079P4StrongLimit.of_Lp
    (edp079_tendsto_continuous_bilinear B _ _ _ _ hw.tendsto_toLp hw.tendsto_toLp)
  · intro n
    exact hrep (wN n) (hw.memSeq n)
  · exact hrep w hw.memLimit

#print axioms edp079P4_square_strong_limit_of_L4

/-- The cubic work limit follows directly from strong `L⁴` curvature
convergence and strong `L²` convergence of the two gradients. -/
theorem edp079P4_cubic_velocity_work_tendsto_of_L4
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {pN wN kN qN : ℕ → Ω → ℝ} {p w k q : Ω → ℝ} {M : ℝ}
    (hm : ∀ n, AEStronglyMeasurable (pN n) μ)
    (hp : TendstoInMeasure μ pN atTop p)
    (hM : ∀ n, ∀ᵐ z ∂μ, |pN n z| ≤ M)
    (hw : EDP079P4StrongLimit μ 4 wN w)
    (hk : EDP079P4StrongLimit μ 2 kN k)
    (hq : EDP079P4StrongLimit μ 2 qN q) :
    Tendsto (fun n => ∫ z,
      (pN n z * wN n z ^ 2 + pN n z ^ 2 * kN n z) * qN n z ∂μ) atTop
      (𝓝 (∫ z, (p z * w z ^ 2 + p z ^ 2 * k z) * q z ∂μ)) :=
  edp079P4_cubic_velocity_work_tendsto hm hp hM
    (edp079P4_square_strong_limit_of_L4 hw) hk hq

#print axioms edp079P4_cubic_velocity_work_tendsto_of_L4

/-- The products in the cubic work are integrable, both before and
after taking the strong limits. -/
theorem edp079P4_cubic_velocity_work_integrable_of_L4
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {pN wN kN qN : ℕ → Ω → ℝ} {p w k q : Ω → ℝ} {M : ℝ}
    (hm : ∀ n, AEStronglyMeasurable (pN n) μ)
    (hp : TendstoInMeasure μ pN atTop p)
    (hM : ∀ n, ∀ᵐ z ∂μ, |pN n z| ≤ M)
    (hw : EDP079P4StrongLimit μ 4 wN w)
    (hk : EDP079P4StrongLimit μ 2 kN k)
    (hq : EDP079P4StrongLimit μ 2 qN q) :
    (∀ n, Integrable (fun z =>
      (pN n z * wN n z ^ 2 + pN n z ^ 2 * kN n z) * qN n z) μ) ∧
      Integrable (fun z => (p z * w z ^ 2 + p z ^ 2 * k z) * q z) μ := by
  have hfirst := edp079P4_bounded_multiplier_strong_limit
    (by norm_num : (1 : ENNReal) ≤ 2) (by norm_num : (2 : ENNReal) ≠ ⊤)
    hm hp hM (edp079P4_square_strong_limit_of_L4 hw)
  have hpk := edp079P4_bounded_multiplier_strong_limit
    (by norm_num : (1 : ENNReal) ≤ 2) (by norm_num : (2 : ENNReal) ≠ ⊤)
    hm hp hM hk
  have hlast : EDP079P4StrongLimit μ 2
      (fun n z => pN n z ^ 2 * kN n z) (fun z => p z ^ 2 * k z) := by
    simpa only [pow_two, mul_assoc] using
      (edp079P4_bounded_multiplier_strong_limit
        (by norm_num : (1 : ENNReal) ≤ 2) (by norm_num : (2 : ENNReal) ≠ ⊤)
        hm hp hM hpk)
  constructor
  · intro n
    have h := ((hfirst.memSeq n).integrable_mul (hq.memSeq n)).add
      ((hlast.memSeq n).integrable_mul (hq.memSeq n))
    convert h using 1
    funext z
    simp only [Pi.add_apply, Pi.mul_apply, add_mul]
  · have h := (hfirst.memLimit.integrable_mul hq.memLimit).add
      (hlast.memLimit.integrable_mul hq.memLimit)
    convert h using 1
    funext z
    simp only [Pi.add_apply, Pi.mul_apply, add_mul]

#print axioms edp079P4_cubic_velocity_work_integrable_of_L4

/-- Joint measurability and square-integrable Bochner slices imply
space-time square integrability of the representative. -/
theorem edp079P4_spacetime_memLp_of_bochnerslices
    {L T : ℝ} (f : ℝ × ℝ → ℝ)
    (F : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hf : AEStronglyMeasurable f (edp079P3SpacetimeMeasure T L))
    (hF : MemLp F 2 (edp079P4SpaceMeasure T))
    (hslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => f (t, x)) 2 (edp079P4SpaceMeasure L),
        F t = ht.toLp _) :
    MemLp f 2 (edp079P3SpacetimeMeasure T L) := by
  apply (memLp_two_iff_integrable_sq hf).2
  have hm : AEStronglyMeasurable (fun z => f z ^ 2)
      ((edp079P4SpaceMeasure T).prod (edp079P4SpaceMeasure L)) := by
    change AEStronglyMeasurable (fun z => f z ^ 2) (edp079P3SpacetimeMeasure T L)
    convert hf.pow 2 using 1
  rw [edp079P3SpacetimeMeasure]
  apply (integrable_prod_iff hm).2
  constructor
  · filter_upwards [hslice] with t ht
    exact ht.choose.integrable_sq
  · apply hF.norm.integrable_sq.congr
    filter_upwards [hslice] with t ht
    obtain ⟨ht, heq⟩ := ht
    rw [heq, edp079_memLp_norm_sq_integral ht]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f (t, x)))]

#print axioms edp079P4_spacetime_memLp_of_bochnerslices

/-- A measurable space-time field and a Bochner field with the same
spatial slices have the same squared `L²` norm. -/
theorem edp079P4_spacetime_bochnerslice_norm_sq
    {L T : ℝ} (f : ℝ × ℝ → ℝ)
    (F : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hf : MemLp f 2 (edp079P3SpacetimeMeasure T L))
    (hF : MemLp F 2 (edp079P4SpaceMeasure T))
    (hslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => f (t, x)) 2 (edp079P4SpaceMeasure L),
        F t = ht.toLp _) :
    ‖hf.toLp f‖ ^ 2 = ‖hF.toLp F‖ ^ 2 := by
  have hnorm : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      (∫ x, f (t, x) ^ 2 ∂edp079P4SpaceMeasure L) = ‖F t‖ ^ 2 := by
    filter_upwards [hslice] with t ht
    obtain ⟨ht, heq⟩ := ht
    rw [heq, edp079_memLp_norm_sq_integral ht]
  rw [edp079_memLp_norm_sq_integral, edp079P3SpacetimeMeasure,
    integral_prod _ hf.integrable_sq]
  have hreal := edp079_memLp_norm_sq_integral hF.norm
  calc
    _ = ∫ t, ‖F t‖ ^ 2 ∂edp079P4SpaceMeasure T := integral_congr_ae hnorm
    _ = ‖hF.toLp F‖ ^ 2 := by
      rw [← hreal]
      simp only [Lp.norm_toLp, eLpNorm_norm _ hF.aestronglyMeasurable]

#print axioms edp079P4_spacetime_bochnerslice_norm_sq

/-- Strong Bochner `L²` convergence transfers to jointly measurable
space-time representatives when their spatial slices agree. -/
theorem edp079P4_spacetime_strong_of_bochnerslices
    {L T : ℝ} (fN : ℕ → ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ)
    (FN : ℕ → ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (F : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hmN : ∀ n, AEStronglyMeasurable (fN n) (edp079P3SpacetimeMeasure T L))
    (hm : AEStronglyMeasurable f (edp079P3SpacetimeMeasure T L))
    (hFN : ∀ n, MemLp (FN n) 2 (edp079P4SpaceMeasure T))
    (hF : MemLp F 2 (edp079P4SpaceMeasure T))
    (hsN : ∀ n, ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => fN n (t, x)) 2 (edp079P4SpaceMeasure L),
        FN n t = ht.toLp _)
    (hs : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => f (t, x)) 2 (edp079P4SpaceMeasure L),
        F t = ht.toLp _)
    (hconv : Tendsto (fun n => eLpNorm (FN n - F) 2
      (edp079P4SpaceMeasure T)) atTop (𝓝 0)) :
    EDP079P4StrongLimit (edp079P3SpacetimeMeasure T L) 2 fN f := by
  have hfN (n : ℕ) : MemLp (fN n) 2 (edp079P3SpacetimeMeasure T L) :=
    edp079P4_spacetime_memLp_of_bochnerslices (fN n) (FN n) (hmN n) (hFN n) (hsN n)
  have hf : MemLp f 2 (edp079P3SpacetimeMeasure T L) :=
    edp079P4_spacetime_memLp_of_bochnerslices f F hm hF hs
  refine ⟨hfN, hf, ?_⟩
  have hnorm (n : ℕ) :
      ‖((hfN n).sub hf).toLp (fN n - f)‖ ^ 2 =
        ‖((hFN n).sub hF).toLp (FN n - F)‖ ^ 2 := by
    apply edp079P4_spacetime_bochnerslice_norm_sq
    filter_upwards [hsN n, hs] with t hnt ht
    obtain ⟨hnt, heqn⟩ := hnt
    obtain ⟨ht, heq⟩ := ht
    refine ⟨hnt.sub ht, ?_⟩
    change FN n t - F t = (hnt.sub ht).toLp _
    rw [heqn, heq, MemLp.toLp_sub]
  have he (n : ℕ) :
      eLpNorm (fN n - f) 2 (edp079P3SpacetimeMeasure T L) =
        eLpNorm (FN n - F) 2 (edp079P4SpaceMeasure T) := by
    have hn := hnorm n
    have hn' : ‖((hfN n).sub hf).toLp (fN n - f)‖ =
        ‖((hFN n).sub hF).toLp (FN n - F)‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hn
    have hm := congrArg ENNReal.ofReal hn'
    simpa only [Lp.norm_toLp, ENNReal.ofReal_toReal
      ((hfN n).sub hf).eLpNorm_ne_top, ENNReal.ofReal_toReal
      ((hFN n).sub hF).eLpNorm_ne_top] using hm
  simpa only [he] using hconv

#print axioms edp079P4_spacetime_strong_of_bochnerslices

/-- Cauchy--Schwarz on an interval for square-integrable fields, without
requiring continuous representatives. -/
theorem edp079P4_interval_cauchy_schwarz_memLp
    {L : ℝ} (hL : 0 ≤ L) (f g : ℝ → ℝ)
    (hf : MemLp f 2 (edp079P4SpaceMeasure L))
    (hg : MemLp g 2 (edp079P4SpaceMeasure L)) :
    |∫ x in (0 : ℝ)..L, f x * g x| ≤
      Real.sqrt (∫ x in (0 : ℝ)..L, f x ^ 2) *
        Real.sqrt (∫ x in (0 : ℝ)..L, g x ^ 2) := by
  have hi {u : ℝ → ℝ} (hu : Integrable u (edp079P4SpaceMeasure L)) :
      IntervalIntegrable u volume 0 L := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hL).2
    exact hu
  have hff := hi hf.integrable_sq
  have hgg := hi hg.integrable_sq
  have hfg : IntervalIntegrable (fun x => f x * g x) volume 0 L := by
    apply hi
    change Integrable (f * g) (edp079P4SpaceMeasure L)
    exact hf.integrable_mul hg
  let A := ∫ x in (0 : ℝ)..L, f x ^ 2
  let B := ∫ x in (0 : ℝ)..L, g x ^ 2
  let C := ∫ x in (0 : ℝ)..L, f x * g x
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hL (fun _ _ => sq_nonneg _)
  have hquad : ∀ t : ℝ, 0 ≤ B * (t * t) + (-2 * C) * t + A := by
    intro t
    have hn : 0 ≤ ∫ x in (0 : ℝ)..L, (f x - t * g x) ^ 2 :=
      intervalIntegral.integral_nonneg hL (fun _ _ => sq_nonneg _)
    have heq : (fun x => (f x - t * g x) ^ 2) =
        fun x => (f x ^ 2 + (-2 * t) * (f x * g x)) + t ^ 2 * g x ^ 2 := by
      funext x
      ring
    rw [heq, intervalIntegral.integral_add (hff.add (hfg.const_mul _)) (hgg.const_mul _),
      intervalIntegral.integral_add hff (hfg.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hn
    change 0 ≤ A + (-2 * t) * C + t ^ 2 * B at hn
    nlinarith
  have hdisc := discrim_le_zero hquad
  have hsq : C ^ 2 ≤ A * B := by
    dsimp [discrim] at hdisc
    nlinarith
  calc
    |C| = Real.sqrt (C ^ 2) := (Real.sqrt_sq_eq_abs C).symm
    _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA B

#print axioms edp079P4_interval_cauchy_schwarz_memLp

/-- One-dimensional quartic interpolation for clamped, absolutely
continuous representatives. It applies to differences of curvature
traces when their spatial gradients are only in `L²`. -/
theorem edp079P4_curvature_fourth_power_bound_ac
    {L A : ℝ} (hL : 0 ≤ L) (hA : 0 ≤ A) (a b : ℝ → ℝ)
    (ha : AbsolutelyContinuousOnInterval a 0 L)
    (hb : AbsolutelyContinuousOnInterval b 0 L)
    (hader : ∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L → HasDerivAt a (b x) x)
    (ha0 : a 0 = 0) (haL : a L = 0)
    (habound : ∀ x ∈ Set.Icc (0 : ℝ) L, |a x| ≤ A)
    (hdb : MemLp (deriv b) 2 (edp079P4SpaceMeasure L)) :
    (∫ x in (0 : ℝ)..L, b x ^ 4) ≤
      9 * A ^ 2 * ∫ x in (0 : ℝ)..L, (deriv b x) ^ 2 := by
  let F : ℝ → ℝ := fun x => b x * b x * b x
  have hF : AbsolutelyContinuousOnInterval F 0 L := (hb.fun_mul hb).fun_mul hb
  have hder :
      (∫ x in (0 : ℝ)..L, deriv F x * a x) =
        3 * ∫ x in (0 : ℝ)..L, a x * b x ^ 2 * deriv b x := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hb.ae_differentiableAt] with x hx hxi
    have hd := ((hx (Set.uIoc_subset_uIcc hxi)).hasDerivAt.mul
      (hx (Set.uIoc_subset_uIcc hxi)).hasDerivAt).mul
        (hx (Set.uIoc_subset_uIcc hxi)).hasDerivAt
    change HasDerivAt F _ x at hd
    rw [hd.deriv]
    simp only [Pi.mul_apply]
    ring
  have hfirst :
      (∫ x in (0 : ℝ)..L, F x * deriv a x) =
        ∫ x in (0 : ℝ)..L, b x ^ 4 := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hader] with x hx hxi
    have hxi' : x ∈ Set.Icc (0 : ℝ) L := by
      simpa only [Set.uIcc_of_le hL] using Set.uIoc_subset_uIcc hxi
    rw [(hx hxi').deriv]
    dsimp [F]
    ring
  have hparts := hF.integral_mul_deriv_eq_deriv_mul ha
  rw [ha0, haL, mul_zero, mul_zero, sub_self, zero_sub, hder, hfirst] at hparts
  have hmem : MemLp (fun x => a x * b x ^ 2) 2 (edp079P4SpaceMeasure L) := by
    apply edp079P4_interval_memLp
    change ContinuousOn (a * b ^ 2) (Set.Icc 0 L)
    simpa only [Set.uIcc_of_le hL] using ha.continuousOn.mul (hb.continuousOn.pow 2)
  have hcs := edp079P4_interval_cauchy_schwarz_memLp hL
    (fun x => a x * b x ^ 2) (deriv b) hmem hdb
  have hbound :
      (∫ x in (0 : ℝ)..L, (a x * b x ^ 2) ^ 2) ≤
        A ^ 2 * ∫ x in (0 : ℝ)..L, b x ^ 4 := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hL
      ((ha.continuousOn.mul (hb.continuousOn.pow 2)).pow 2).intervalIntegrable
      (((hb.continuousOn.pow 4).const_mul (A ^ 2)).intervalIntegrable)
    intro x hx
    simp only [Pi.mul_apply, Pi.pow_apply]
    have hh := pow_le_pow_left₀ (abs_nonneg (a x)) (habound x hx) 2
    rw [sq_abs] at hh
    have hh' := mul_le_mul_of_nonneg_right hh (sq_nonneg (b x ^ 2))
    nlinarith
  have hroot := Real.sqrt_le_sqrt hbound
  rw [Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA] at hroot
  have hquart : 0 ≤ ∫ x in (0 : ℝ)..L, b x ^ 4 :=
    intervalIntegral.integral_nonneg hL (fun _ _ => by positivity)
  have hk : 0 ≤ ∫ x in (0 : ℝ)..L, (deriv b x) ^ 2 :=
    intervalIntegral.integral_nonneg hL (fun _ _ => sq_nonneg _)
  have hcs' := hcs.trans (mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg _))
  have hsqrt := Real.sq_sqrt hquart
  have hsqrtk := Real.sq_sqrt hk
  have hnonneg : 0 ≤ A * Real.sqrt (∫ x in (0 : ℝ)..L, b x ^ 4) *
      Real.sqrt (∫ x in (0 : ℝ)..L, (deriv b x) ^ 2) := by positivity
  have hmain : (∫ x in (0 : ℝ)..L, b x ^ 4) ≤
      3 * (A * Real.sqrt (∫ x in (0 : ℝ)..L, b x ^ 4) *
        Real.sqrt (∫ x in (0 : ℝ)..L, (deriv b x) ^ 2)) := by
    have := neg_abs_le (∫ x in (0 : ℝ)..L, a x * b x ^ 2 * deriv b x)
    nlinarith [hparts]
  by_cases hz : (∫ x in (0 : ℝ)..L, b x ^ 4) = 0
  · rw [hz]
    positivity
  · have hspos : 0 < Real.sqrt (∫ x in (0 : ℝ)..L, b x ^ 4) :=
      Real.sqrt_pos.2 (lt_of_le_of_ne hquart (Ne.symm hz))
    have hcancel : Real.sqrt (∫ x in (0 : ℝ)..L, b x ^ 4) ≤
        3 * A * Real.sqrt (∫ x in (0 : ℝ)..L, (deriv b x) ^ 2) := by
      nlinarith [hsqrt]
    nlinarith [sq_nonneg (Real.sqrt (∫ x in (0 : ℝ)..L, b x ^ 4) -
      3 * A * Real.sqrt (∫ x in (0 : ℝ)..L, (deriv b x) ^ 2)),
      mul_self_le_mul_self (Real.sqrt_nonneg _) hcancel]

#print axioms edp079P4_curvature_fourth_power_bound_ac

/-- The spatial quartic estimate itself supplies space-time `L⁴`
integrability; it need not be assumed separately. -/
theorem edp079P4_spacetime_curvature_memLp_four_of_ac
    {L T A : ℝ} (hL : 0 ≤ L) (hA : 0 ≤ A)
    (a b : ℝ → ℝ → ℝ)
    (hb : AEStronglyMeasurable (fun z : ℝ × ℝ => b z.1 z.2)
      (edp079P3SpacetimeMeasure T L))
    (hgrad : Integrable (fun z : ℝ × ℝ => deriv (b z.1) z.2 ^ 2)
      (edp079P3SpacetimeMeasure T L))
    (hslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      AbsolutelyContinuousOnInterval (a t) 0 L ∧
      AbsolutelyContinuousOnInterval (b t) 0 L ∧
      (∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L → HasDerivAt (a t) (b t x) x) ∧
      a t 0 = 0 ∧ a t L = 0 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) L, |a t x| ≤ A) ∧
      MemLp (deriv (b t)) 2 (edp079P4SpaceMeasure L)) :
    MemLp (fun z : ℝ × ℝ => b z.1 z.2) 4 (edp079P3SpacetimeMeasure T L) := by
  have hm : AEStronglyMeasurable (fun z : ℝ × ℝ => b z.1 z.2 ^ 4)
      ((edp079P4SpaceMeasure T).prod (edp079P4SpaceMeasure L)) := by
    change AEStronglyMeasurable (fun z : ℝ × ℝ => b z.1 z.2 ^ 4)
      (edp079P3SpacetimeMeasure T L)
    convert hb.pow 4 using 1
  have hi : Integrable (fun z : ℝ × ℝ => b z.1 z.2 ^ 4)
      (edp079P3SpacetimeMeasure T L) := by
    rw [edp079P3SpacetimeMeasure]
    apply (integrable_prod_iff hm).2
    constructor
    · filter_upwards [hslice] with t ht
      have hc : ContinuousOn (fun x => b t x ^ 4) (Set.Icc (0 : ℝ) L) := by
        change ContinuousOn (b t ^ 4) (Set.Icc (0 : ℝ) L)
        simpa only [Set.uIcc_of_le hL] using ht.2.1.continuousOn.pow 4
      exact (edp079P4_interval_memLp hc 1).integrable (by norm_num)
    · have hdom := hgrad.integral_prod_left.const_mul (9 * A ^ 2)
      apply hdom.mono' hm.norm.integral_prod_right'
      filter_upwards [hslice] with t ht
      obtain ⟨ha, hb, hader, ha0, haL, habound, hdb⟩ := ht
      have h := edp079P4_curvature_fourth_power_bound_ac hL hA (a t) (b t)
        ha hb hader ha0 haL habound hdb
      rw [intervalIntegral.integral_of_le hL, ← integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le hL, ← integral_Icc_eq_integral_Ioc] at h
      have hnonneg (x : ℝ) : 0 ≤ b t x ^ 4 := by positivity
      have hnorm : (fun x => ‖b t x ^ 4‖) = fun x => b t x ^ 4 := by
        funext x
        simp only [Real.norm_eq_abs, abs_of_nonneg (hnonneg x)]
      rw [hnorm, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg hnonneg)]
      exact h
  apply (integrable_norm_rpow_iff (p := 4) hb (by norm_num) (by norm_num)).1
  convert hi using 1
  funext z
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs]
  calc
    |b z.1 z.2| ^ 4 = (|b z.1 z.2| ^ 2) ^ 2 := by ring
    _ = (b z.1 z.2 ^ 2) ^ 2 := by rw [sq_abs]
    _ = b z.1 z.2 ^ 4 := by ring

#print axioms edp079P4_spacetime_curvature_memLp_four_of_ac

/-- Integrating the weak quartic interpolation over time. The
space-time integrability assumptions are explicit so that Fubini does
not introduce unproved regularity of the slices. -/
theorem edp079P4_spacetime_curvature_fourth_power_bound_ac
    {L T A : ℝ} (hL : 0 ≤ L) (hA : 0 ≤ A)
    (a b : ℝ → ℝ → ℝ)
    (hfour : Integrable (fun z : ℝ × ℝ => b z.1 z.2 ^ 4)
      (edp079P3SpacetimeMeasure T L))
    (hgrad : Integrable (fun z : ℝ × ℝ => deriv (b z.1) z.2 ^ 2)
      (edp079P3SpacetimeMeasure T L))
    (hslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      AbsolutelyContinuousOnInterval (a t) 0 L ∧
      AbsolutelyContinuousOnInterval (b t) 0 L ∧
      (∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L → HasDerivAt (a t) (b t x) x) ∧
      a t 0 = 0 ∧ a t L = 0 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) L, |a t x| ≤ A) ∧
      MemLp (deriv (b t)) 2 (edp079P4SpaceMeasure L)) :
    (∫ z, b z.1 z.2 ^ 4 ∂edp079P3SpacetimeMeasure T L) ≤
      9 * A ^ 2 * ∫ z, deriv (b z.1) z.2 ^ 2 ∂edp079P3SpacetimeMeasure T L := by
  have hf := hfour
  have hg := hgrad
  rw [edp079P3SpacetimeMeasure] at hf hg ⊢
  rw [integral_prod _ hf, integral_prod _ hg, ← integral_const_mul]
  apply integral_mono_ae hf.integral_prod_left (hg.integral_prod_left.const_mul _)
  filter_upwards [hslice] with t ht
  obtain ⟨ha, hb, hader, ha0, haL, habound, hdb⟩ := ht
  have h := edp079P4_curvature_fourth_power_bound_ac hL hA (a t) (b t)
    ha hb hader ha0 haL habound hdb
  simpa only [intervalIntegral.integral_of_le hL, ← integral_Icc_eq_integral_Ioc] using h

#print axioms edp079P4_spacetime_curvature_fourth_power_bound_ac

/-- Uniform convergence of clamped slope differences, combined with a
uniform space-time `L²` bound on their curvature gradients, forces the
fourth-power curvature error to vanish. -/
theorem edp079P4_curvature_fourth_integral_tendsto
    {L T B : ℝ} (hL : 0 ≤ L)
    (a b : ℕ → ℝ → ℝ → ℝ) (A : ℕ → ℝ)
    (hA : ∀ n, 0 ≤ A n) (hA0 : Tendsto A atTop (𝓝 0))
    (hfour : ∀ n, Integrable (fun z : ℝ × ℝ => b n z.1 z.2 ^ 4)
      (edp079P3SpacetimeMeasure T L))
    (hgrad : ∀ n, Integrable (fun z : ℝ × ℝ => deriv (b n z.1) z.2 ^ 2)
      (edp079P3SpacetimeMeasure T L))
    (hB : ∀ n, (∫ z, deriv (b n z.1) z.2 ^ 2
      ∂edp079P3SpacetimeMeasure T L) ≤ B)
    (hslice : ∀ n, ∀ᵐ t ∂edp079P4SpaceMeasure T,
      AbsolutelyContinuousOnInterval (a n t) 0 L ∧
      AbsolutelyContinuousOnInterval (b n t) 0 L ∧
      (∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L → HasDerivAt (a n t) (b n t x) x) ∧
      a n t 0 = 0 ∧ a n t L = 0 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) L, |a n t x| ≤ A n) ∧
      MemLp (deriv (b n t)) 2 (edp079P4SpaceMeasure L)) :
    Tendsto (fun n => ∫ z, b n z.1 z.2 ^ 4
      ∂edp079P3SpacetimeMeasure T L) atTop (𝓝 0) := by
  have hbound (n : ℕ) :
      (∫ z, b n z.1 z.2 ^ 4 ∂edp079P3SpacetimeMeasure T L) ≤
        9 * A n ^ 2 * B :=
    (edp079P4_spacetime_curvature_fourth_power_bound_ac hL (hA n)
      (a n) (b n) (hfour n) (hgrad n) (hslice n)).trans
      (mul_le_mul_of_nonneg_left (hB n) (by positivity))
  have hzero : Tendsto (fun n => 9 * A n ^ 2 * B) atTop (𝓝 0) := by
    simpa using ((hA0.pow 2).const_mul 9).mul_const B
  exact squeeze_zero (fun n => integral_nonneg fun _ => by positivity) hbound hzero

#print axioms edp079P4_curvature_fourth_integral_tendsto

/-- Vanishing fourth-power error integral gives strong `L⁴` convergence
of the actual representatives. -/
theorem edp079P4_strong_L4_of_fourth_integral
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {fN : ℕ → Ω → ℝ} {f : Ω → ℝ}
    (hfN : ∀ n, MemLp (fN n) 4 μ) (hf : MemLp f 4 μ)
    (hfour : Tendsto (fun n => ∫ z, (fN n z - f z) ^ 4 ∂μ) atTop (𝓝 0)) :
    EDP079P4StrongLimit μ 4 fN f := by
  have habs (x : ℝ) : |x| ^ 4 = x ^ 4 := by
    calc
      |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
      _ = (x ^ 2) ^ 2 := by rw [sq_abs]
      _ = x ^ 4 := by ring
  refine ⟨hfN, hf, ?_⟩
  have hroot : Tendsto (fun n =>
      (∫ z, (fN n z - f z) ^ 4 ∂μ) ^ (4 : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (4 : ℝ)⁻¹ ≠ 0)] using
      ((Real.continuous_rpow_const (by positivity : 0 ≤ (4 : ℝ)⁻¹)).continuousAt.tendsto.comp hfour)
  have hfinal := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hroot
  have hident (n : ℕ) :
      eLpNorm (fN n - f) 4 μ =
        ENNReal.ofReal ((∫ z, (fN n z - f z) ^ 4 ∂μ) ^ (4 : ℝ)⁻¹) := by
    rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) ((hfN n).sub hf)]
    norm_num only [ENNReal.toReal_ofNat, Pi.sub_apply, Real.norm_eq_abs]
    simp only [Real.rpow_ofNat, habs]
  simpa only [Function.comp_def, ENNReal.ofReal_zero, ← hident] using hfinal

#print axioms edp079P4_strong_L4_of_fourth_integral

/-- Strong `L⁴` curvature convergence follows from uniform convergence
of clamped slope differences and a uniform `L²` bound on the spatial
gradient of the curvature difference. -/
theorem edp079P4_strong_L4_of_uniform_slope_and_gradient_bound
    {L T B : ℝ} (hL : 0 ≤ L)
    (a : ℕ → ℝ → ℝ → ℝ) (A : ℕ → ℝ)
    (wN : ℕ → ℝ × ℝ → ℝ) (w : ℝ × ℝ → ℝ)
    (hA : ∀ n, 0 ≤ A n) (hA0 : Tendsto A atTop (𝓝 0))
    (hwN : ∀ n, MemLp (wN n) 4 (edp079P3SpacetimeMeasure T L))
    (hw : MemLp w 4 (edp079P3SpacetimeMeasure T L))
    (hgrad : ∀ n, Integrable (fun z : ℝ × ℝ =>
      deriv (fun x => wN n (z.1, x) - w (z.1, x)) z.2 ^ 2)
      (edp079P3SpacetimeMeasure T L))
    (hB : ∀ n, (∫ z, deriv (fun x => wN n (z.1, x) - w (z.1, x)) z.2 ^ 2
      ∂edp079P3SpacetimeMeasure T L) ≤ B)
    (hslice : ∀ n, ∀ᵐ t ∂edp079P4SpaceMeasure T,
      AbsolutelyContinuousOnInterval (a n t) 0 L ∧
      AbsolutelyContinuousOnInterval (fun x => wN n (t, x) - w (t, x)) 0 L ∧
      (∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L →
        HasDerivAt (a n t) (wN n (t, x) - w (t, x)) x) ∧
      a n t 0 = 0 ∧ a n t L = 0 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) L, |a n t x| ≤ A n) ∧
      MemLp (deriv (fun x => wN n (t, x) - w (t, x)))
        2 (edp079P4SpaceMeasure L)) :
    EDP079P4StrongLimit (edp079P3SpacetimeMeasure T L) 4 wN w := by
  have hfour (n : ℕ) : Integrable (fun z : ℝ × ℝ => (wN n z - w z) ^ 4)
      (edp079P3SpacetimeMeasure T L) := by
    have h := ((hwN n).sub hw).integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
    convert h using 1
    funext z
    simp only [Pi.sub_apply, Real.norm_eq_abs]
    calc
      (wN n z - w z) ^ 4 = ((wN n z - w z) ^ 2) ^ 2 := by ring
      _ = (|wN n z - w z| ^ 2) ^ 2 := by rw [sq_abs]
      _ = |wN n z - w z| ^ 4 := by ring
  apply edp079P4_strong_L4_of_fourth_integral hwN hw
  exact edp079P4_curvature_fourth_integral_tendsto hL a
    (fun n t x => wN n (t, x) - w (t, x)) A hA hA0 hfour hgrad hB hslice

#print axioms edp079P4_strong_L4_of_uniform_slope_and_gradient_bound

/-- The interpolation criterion only requires joint measurability of
the approximating curvatures: their `L⁴` integrability follows from the
clamped slope and gradient hypotheses. -/
theorem edp079P4_strong_L4_of_measurable_slope_and_gradient_bound
    {L T B : ℝ} (hL : 0 ≤ L)
    (a : ℕ → ℝ → ℝ → ℝ) (A : ℕ → ℝ)
    (wN : ℕ → ℝ × ℝ → ℝ) (w : ℝ × ℝ → ℝ)
    (hA : ∀ n, 0 ≤ A n) (hA0 : Tendsto A atTop (𝓝 0))
    (hmN : ∀ n, AEStronglyMeasurable (wN n) (edp079P3SpacetimeMeasure T L))
    (hw : MemLp w 4 (edp079P3SpacetimeMeasure T L))
    (hgrad : ∀ n, Integrable (fun z : ℝ × ℝ =>
      deriv (fun x => wN n (z.1, x) - w (z.1, x)) z.2 ^ 2)
      (edp079P3SpacetimeMeasure T L))
    (hB : ∀ n, (∫ z, deriv (fun x => wN n (z.1, x) - w (z.1, x)) z.2 ^ 2
      ∂edp079P3SpacetimeMeasure T L) ≤ B)
    (hslice : ∀ n, ∀ᵐ t ∂edp079P4SpaceMeasure T,
      AbsolutelyContinuousOnInterval (a n t) 0 L ∧
      AbsolutelyContinuousOnInterval (fun x => wN n (t, x) - w (t, x)) 0 L ∧
      (∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L →
        HasDerivAt (a n t) (wN n (t, x) - w (t, x)) x) ∧
      a n t 0 = 0 ∧ a n t L = 0 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) L, |a n t x| ≤ A n) ∧
      MemLp (deriv (fun x => wN n (t, x) - w (t, x)))
        2 (edp079P4SpaceMeasure L)) :
    EDP079P4StrongLimit (edp079P3SpacetimeMeasure T L) 4 wN w := by
  have hwN (n : ℕ) : MemLp (wN n) 4 (edp079P3SpacetimeMeasure T L) := by
    have hm : AEStronglyMeasurable (fun z : ℝ × ℝ => wN n z - w z)
        (edp079P3SpacetimeMeasure T L) := by
      convert (hmN n).sub hw.aestronglyMeasurable using 1
    have hd := edp079P4_spacetime_curvature_memLp_four_of_ac hL (hA n) (a n)
      (fun t x => wN n (t, x) - w (t, x)) hm (hgrad n) (hslice n)
    have hsum := hd.add hw
    apply hsum.ae_eq
    filter_upwards [] with z
    simp only [Pi.add_apply, sub_add_cancel]
  exact edp079P4_strong_L4_of_uniform_slope_and_gradient_bound hL a A wN w
    hA hA0 hwN hw hgrad hB hslice

#print axioms edp079P4_strong_L4_of_measurable_slope_and_gradient_bound

/-- Spatial integration by parts for the regularized cubic energy:
only absolutely continuous spatial representatives are required. -/
theorem edp079P4_cubic_work_spatial_integration_by_parts
    {L : ℝ} (hL : 0 ≤ L) (p w q : ℝ → ℝ)
    (hp : AbsolutelyContinuousOnInterval p 0 L)
    (hw : AbsolutelyContinuousOnInterval w 0 L)
    (hq : AbsolutelyContinuousOnInterval q 0 L)
    (hpder : ∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L → HasDerivAt p (w x) x)
    (hq0 : q 0 = 0) (hqL : q L = 0) :
    (∫ x in (0 : ℝ)..L, p x * w x ^ 2 * q x) +
      (∫ x in (0 : ℝ)..L, p x ^ 2 * w x * deriv q x) =
      -(∫ x in (0 : ℝ)..L,
        (p x * w x ^ 2 + p x ^ 2 * deriv w x) * q x) := by
  let F : ℝ → ℝ := fun x => p x * p x * w x
  have hF : AbsolutelyContinuousOnInterval F 0 L :=
    (hp.fun_mul hp).fun_mul hw
  have hfirst : IntervalIntegrable (fun x => p x * w x ^ 2 * q x) volume 0 L :=
    ((hp.continuousOn.mul (hw.continuousOn.pow 2)).mul hq.continuousOn).intervalIntegrable
  have hlast : IntervalIntegrable (fun x => p x ^ 2 * deriv w x * q x) volume 0 L := by
    have h := hw.intervalIntegrable_deriv.mul_continuousOn
      ((hp.continuousOn.pow 2).mul hq.continuousOn)
    convert h using 1
    funext x
    simp only [Pi.mul_apply, Pi.pow_apply]
    ring
  have hder :
      (∫ x in (0 : ℝ)..L, deriv F x * q x) =
        2 * (∫ x in (0 : ℝ)..L, p x * w x ^ 2 * q x) +
          ∫ x in (0 : ℝ)..L, p x ^ 2 * deriv w x * q x := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hfirst.const_mul 2) hlast]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hpder, hw.ae_differentiableAt] with x hpx hwx hx
    have hx' : x ∈ Set.Icc (0 : ℝ) L := by
      simpa only [Set.uIcc_of_le hL] using Set.uIoc_subset_uIcc hx
    have hd := ((hpx hx').mul (hpx hx')).mul
      (hwx (Set.uIoc_subset_uIcc hx)).hasDerivAt
    change HasDerivAt F _ x at hd
    rw [hd.deriv]
    simp only [Pi.mul_apply]
    ring
  have hparts := hF.integral_mul_deriv_eq_deriv_mul hq
  rw [hq0, hqL, mul_zero, mul_zero, sub_self, zero_sub, hder] at hparts
  have hright :
      (∫ x in (0 : ℝ)..L, (p x * w x ^ 2 + p x ^ 2 * deriv w x) * q x) =
        (∫ x in (0 : ℝ)..L, p x * w x ^ 2 * q x) +
          ∫ x in (0 : ℝ)..L, p x ^ 2 * deriv w x * q x := by
    rw [← intervalIntegral.integral_add hfirst hlast]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [] with x hx
    ring
  change (∫ x in (0 : ℝ)..L, p x * p x * w x * deriv q x) = _ at hparts
  rw [hright]
  simp only [← pow_two] at hparts
  linarith

#print axioms edp079P4_cubic_work_spatial_integration_by_parts

/-- At a strongly differentiable clamped curvature state, the intrinsic
energy derivative equals the first-order cubic work whenever the spatial
representatives have the stated weak regularity. -/
theorem edp079P4_regularized_induration_energy_hasDerivAt
    {L : ℝ} (hL : 0 < L) (c : ℝ)
    (Z : ℝ → edp079H02CurvatureCompletion hL) (t : ℝ)
    (V : edp079H02CurvatureCompletion hL) (hZ : HasDerivAt Z V t)
    (p w q : ℝ → ℝ)
    (hp : AbsolutelyContinuousOnInterval p 0 L)
    (hw : AbsolutelyContinuousOnInterval w 0 L)
    (hq : AbsolutelyContinuousOnInterval q 0 L)
    (hpder : ∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L → HasDerivAt p (w x) x)
    (hq0 : q 0 = 0) (hqL : q L = 0)
    (hpLp : (edp079H02CurvatureCompletionToSlopeLp hL (Z t) :
      ℝ → ℝ) =ᵐ[edp079P4SpaceMeasure L] p)
    (hwLp : ((Z t : Lp ℝ 2 (edp079P4SpaceMeasure L)) :
      ℝ → ℝ) =ᵐ[edp079P4SpaceMeasure L] w)
    (hqLp : (edp079H02CurvatureCompletionToSlopeLp hL V :
      ℝ → ℝ) =ᵐ[edp079P4SpaceMeasure L] q)
    (hrLp : ((V : Lp ℝ 2 (edp079P4SpaceMeasure L)) :
      ℝ → ℝ) =ᵐ[edp079P4SpaceMeasure L] deriv q) :
    HasDerivAt (fun s => edp079SpectralIndurationEnergy (ε := 1) hL c
      (edp079P4_curvature_phase hL (Z s)))
      (-c * ∫ x in (0 : ℝ)..L,
        (p x * w x ^ 2 + p x ^ 2 * deriv w x) * q x) t := by
  let A : edp079H02CurvatureCompletion hL →L[ℝ] SpectralPhaseSpace :=
    (edp079SpectralSynthesis hL).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (edp079H02CurvatureCompletion hL)
        (edp079P9SpatialLp L)).symm.toContinuousLinearMap.comp
          ((ContinuousLinearMap.id ℝ (edp079H02CurvatureCompletion hL)).prod 0))
  have hphase : HasDerivAt (fun s => edp079P4_curvature_phase hL (Z s))
      (edp079P4_curvature_phase hL V) t := by
    change HasDerivAt (fun s => A (Z s)) (A V) t
    exact A.hasFDerivAt.comp_hasDerivAt t hZ
  have hd := (edp079_spectral_induration_energy_hasFDerivAt (ε := 1) hL c
    (edp079P4_curvature_phase hL (Z t))).comp_hasDerivAt t hphase
  have hfirst :
      (∫ x, ((edp079H02CurvatureCompletionToSlopeLp hL (Z t)) x *
        (edp079H02CurvatureCompletionToSlopeLp hL V) x) *
        ((Z t : Lp ℝ 2 (edp079P4SpaceMeasure L)) x) ^ 2
        ∂edp079P4SpaceMeasure L) =
      ∫ x in (0 : ℝ)..L, p x * w x ^ 2 * q x := by
    rw [intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    filter_upwards [hpLp, hwLp, hqLp] with x hp' hw' hq'
    rw [hp', hw', hq']
    ring
  have hsecond :
      (∫ x, ((edp079H02CurvatureCompletionToSlopeLp hL (Z t)) x) ^ 2 *
        (((Z t : Lp ℝ 2 (edp079P4SpaceMeasure L)) x) *
          ((V : Lp ℝ 2 (edp079P4SpaceMeasure L)) x))
        ∂edp079P4SpaceMeasure L) =
      ∫ x in (0 : ℝ)..L, p x ^ 2 * w x * deriv q x := by
    rw [intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    filter_upwards [hpLp, hwLp, hrLp] with x hp' hw' hr'
    rw [hp', hw', hr']
    ring
  have hwork := edp079P4_cubic_work_spatial_integration_by_parts hL.le
    p w q hp hw hq hpder hq0 hqL
  rw [edp079_spectral_induration_test_force_apply,
    edp079_spectral_induration_pairing_eq_projections,
    edp079P4_curvature_phase_curvature, edp079P4_curvature_phase_curvature,
    hfirst, hsecond, hwork] at hd
  simpa only [Function.comp_def, neg_mul, mul_neg] using hd

#print axioms edp079P4_regularized_induration_energy_hasDerivAt

/-- Explicit temporal mollifiers with shrinking support. -/
noncomputable def edp079P4TimeMollifier (n : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨(1 / ((n : ℝ) + 1)) / 2, 1 / ((n : ℝ) + 1), by positivity,
    half_lt_self (by positivity)⟩

/-- Time translation of a Bochner `L²` class on the whole line. -/
noncomputable def edp079P4TimeTranslation
    {E : Type*} [NormedAddCommGroup E]
    (u : Lp E 2 (volume : Measure ℝ)) (s : ℝ) :
    Lp E 2 (volume : Measure ℝ) :=
  Lp.compMeasurePreserving (ContinuousMap.addRight s)
    (measurePreserving_add_right volume s) u

/-- Time translations are strongly continuous in the Bochner `L²` norm. -/
theorem edp079P4_timeTranslation_continuous
    {E : Type*} [NormedAddCommGroup E]
    (u : Lp E 2 (volume : Measure ℝ)) :
    Continuous (edp079P4TimeTranslation u) := by
  have hg : Continuous (fun s : ℝ => ContinuousMap.addRight s) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : ℝ × ℝ => z.2 + z.1)
    exact continuous_snd.add continuous_fst
  exact Continuous.compMeasurePreservingLp continuous_const hg
    (fun s => measurePreserving_add_right volume s) (by norm_num)

#print axioms edp079P4_timeTranslation_continuous

/-- Translation continuity stated directly for an `L²` representative,
without choosing pointwise representatives of the translated classes. -/
theorem edp079P4_timeTranslation_eLpNorm_tendsto
    {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → E) (hf : MemLp f 2 (volume : Measure ℝ)) :
    Tendsto (fun s : ℝ => eLpNorm
      ((fun t => f (t + s)) - f) 2 (volume : Measure ℝ)) (𝓝 0) (𝓝 0) := by
  have hshift (s : ℝ) : MemLp (fun t => f (t + s)) 2 (volume : Measure ℝ) :=
    hf.comp_measurePreserving (measurePreserving_add_right volume s)
  have hz : edp079P4TimeTranslation (hf.toLp f) 0 = hf.toLp f := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (hf.toLp f)
      (measurePreserving_add_right volume (0 : ℝ))] with x hx
    simpa [edp079P4TimeTranslation] using hx
  have ht : Tendsto (fun s => (hshift s).toLp (fun t => f (t + s)))
      (𝓝 0) (𝓝 (hf.toLp f)) := by
    have h := (edp079P4_timeTranslation_continuous (hf.toLp f)).tendsto (0 : ℝ)
    rw [hz] at h
    convert h using 1
    funext s
    exact (Lp.toLp_compMeasurePreserving hf (measurePreserving_add_right volume s)).symm
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hshift _ hf).1 ht

#print axioms edp079P4_timeTranslation_eLpNorm_tendsto

/-- Averaging translated `L²` classes with the temporal mollifier gives
a strongly convergent approximation in `L²`. -/
theorem edp079P4_timeTranslation_mollification_tendsto
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (u : Lp E 2 (volume : Measure ℝ)) :
    Tendsto (fun n =>
      ((edp079P4TimeMollifier n).normed volume
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] edp079P4TimeTranslation u) 0)
      atTop (𝓝 u) := by
  have hr : Tendsto (fun n => (edp079P4TimeMollifier n).rOut) atTop (𝓝 0) := by
    simpa only [edp079P4TimeMollifier] using tendsto_one_div_add_atTop_nhds_zero_nat
  have h := ContDiffBump.convolution_tendsto_right_of_continuous
    (μ := volume) hr (edp079P4_timeTranslation_continuous u) 0
  have hz : edp079P4TimeTranslation u 0 = u := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving u
      (measurePreserving_add_right volume (0 : ℝ))] with x hx
    simpa [edp079P4TimeTranslation] using hx
  simpa only [hz] using h

#print axioms edp079P4_timeTranslation_mollification_tendsto

/-- A continuous clamped curvature trace has an explicit smooth temporal
mollification converging at every time, including the endpoints. This
statement does not claim convergence of spatial or temporal derivatives. -/
theorem edp079P4_clamped_curvature_temporal_mollification
    {L T : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    (Z : ℝ → edp079H02CurvatureCompletion hL)
    (hZ : ContinuousOn Z (Set.Icc (0 : ℝ) T)) :
    ∃ (Zext : ℝ → edp079H02CurvatureCompletion hL),
      Continuous Zext ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, Zext t = Z t) ∧
      (∀ n, ContDiff ℝ ∞
        ((edp079P4TimeMollifier n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Zext)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        Tendsto (fun n =>
          ((edp079P4TimeMollifier n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            Zext) t) atTop (𝓝 (Z t))) ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc (0 : ℝ) T,
        dist (((edp079P4TimeMollifier n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          Zext) t) (Z t) < ε := by
  let : CompleteSpace (edp079H02CurvatureCompletion hL) :=
    edp079H02_curvatureCompletion_complete hL
  let Zext : ℝ → edp079H02CurvatureCompletion hL := fun t =>
    Z (Set.projIcc 0 T hT t)
  have hZext : Continuous Zext :=
    (continuousOn_iff_continuous_domRestrict.mp hZ).comp continuous_projIcc
  have hZuniform : UniformContinuous Zext :=
    (CompactSpace.uniformContinuous_of_continuous
      (continuousOn_iff_continuous_domRestrict.mp hZ)).comp
        (LipschitzWith.projIcc hT).uniformContinuous
  have hsame (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) : Zext t = Z t := by
    simp only [Zext, Set.projIcc_of_mem hT ht]
  have hr : Tendsto (fun n => (edp079P4TimeMollifier n).rOut) atTop (𝓝 0) := by
    simpa only [edp079P4TimeMollifier] using tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨Zext, hZext, hsame, ?_, ?_⟩
  · intro n
    exact (edp079P4TimeMollifier n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (edp079P4TimeMollifier n).contDiff_normed
      hZext.locallyIntegrable
  · constructor
    · intro t ht
      have h := ContDiffBump.convolution_tendsto_right_of_continuous
        (μ := volume) hr hZext t
      simpa only [hsame t ht] using h
    · intro ε hε
      obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp hZuniform (ε / 2) (half_pos hε)
      have hevent : ∀ᶠ n in atTop, (edp079P4TimeMollifier n).rOut < δ :=
        (tendsto_order.1 hr).2 δ hδ
      obtain ⟨N, hN⟩ := eventually_atTop.1 hevent
      refine ⟨N, ?_⟩
      intro n hn t ht
      have hb := (edp079P4TimeMollifier n).dist_normed_convolution_le
        (μ := volume) (x₀ := t) (ε := ε / 2) hZext.aestronglyMeasurable
          (fun x hx => (hmod ((Metric.mem_ball.mp hx).trans (hN n hn))).le)
      rw [hsame t ht] at hb
      exact hb.trans_lt (half_lt_self hε)

#print axioms edp079P4_clamped_curvature_temporal_mollification

/-- A globally continuous trace needs no separate uniform mollification
assumption on a compact time interval. -/
theorem edp079P4_continuous_temporal_mollification_uniform
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (Z : ℝ → E) (hZ : Continuous Z) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc (0 : ℝ) T,
      dist (((edp079P4TimeMollifier n).normed volume
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Z) t) (Z t) < ε := by
  have huniform := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := Set.Icc (-1 : ℝ) (T + 1)) hZ.continuousOn
  have hr : Tendsto (fun n => (edp079P4TimeMollifier n).rOut) atTop (𝓝 0) := by
    simpa only [edp079P4TimeMollifier] using tendsto_one_div_add_atTop_nhds_zero_nat
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp huniform (ε / 2) (half_pos hε)
  have hevent : ∀ᶠ n in atTop, (edp079P4TimeMollifier n).rOut < min δ 1 :=
    (tendsto_order.1 hr).2 _ (lt_min hδ zero_lt_one)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hevent
  refine ⟨N, ?_⟩
  intro n hn t ht
  have ht' : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hb := (edp079P4TimeMollifier n).dist_normed_convolution_le
    (μ := volume) (x₀ := t) (ε := ε / 2) hZ.aestronglyMeasurable (by
      intro x hx
      have hdist : dist x t < min δ 1 := (Metric.mem_ball.mp hx).trans (hN n hn)
      have habs : |x - t| < 1 := by
        rw [← Real.dist_eq]
        exact hdist.trans_le (min_le_right _ _)
      have hx' : x ∈ Set.Icc (-1 : ℝ) (T + 1) := by
        have hxlo := (abs_lt.mp habs).1
        have hxhi := (abs_lt.mp habs).2
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact (hmod x hx' t ht' (hdist.trans_le (min_le_left _ _))).le)
  exact hb.trans_lt (half_lt_self hε)

#print axioms edp079P4_continuous_temporal_mollification_uniform

/-- A bounded spatial operator commutes with scalar time convolution.
The equality of the unregularized fields is required only almost
everywhere, and the convolution integrand must be integrable. -/
theorem edp079P4_temporal_convolution_commutes_with_spatial_operator
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (J : E →L[ℝ] F) (φ : ℝ → ℝ) (K : ℝ → E) (W : ℝ → F)
    (hWK : ∀ᵐ t, W t = J (K t)) (t : ℝ)
    (hint : Integrable (fun s => φ s • K (t - s))) :
    (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W) t =
      J ((φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] K) t) := by
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply]
  rw [← J.integral_comp_comm hint]
  apply integral_congr_ae
  filter_upwards [(quasiMeasurePreserving_sub_left_of_right_invariant volume t).ae hWK] with s hs
  simp only [hs, map_smul]

#print axioms edp079P4_temporal_convolution_commutes_with_spatial_operator

/-- Integrating a time convolution over a measurable time set commutes
with averaging its translated slices. -/
theorem edp079P4_temporal_convolution_setIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (φ : ℝ → ℝ) (K : ℝ → E) (S : Set ℝ)
    (hφ : Integrable φ volume) (hK : Integrable K volume) :
    (∫ t in S, (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] K) t) =
      ∫ s, φ s • ∫ t in S, K (t - s) := by
  have hint : Integrable (fun p : ℝ × ℝ => φ p.2 • K (p.1 - p.2))
      ((volume.restrict S).prod volume) := by
    apply (hφ.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hK).mono_measure
    exact Measure.prod_mono Measure.restrict_le_self le_rfl
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply]
  rw [integral_integral_swap hint]
  simp only [← integral_smul]

#print axioms edp079P4_temporal_convolution_setIntegral

/-- Integration by parts for an absolutely continuous temporal trace
with an almost-everywhere derivative and a vanishing test at both ends. -/
theorem edp079P4_ac_time_test_integration_by_parts
    (a b : ℝ) (f g η : ℝ → ℝ)
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hη : AbsolutelyContinuousOnInterval η a b)
    (hder : ∀ᵐ t, t ∈ Set.uIcc a b → HasDerivAt f (g t) t)
    (hηa : η a = 0) (hηb : η b = 0) :
    (∫ t in a..b, deriv η t * f t) = -(∫ t in a..b, η t * g t) := by
  have hibp := hη.integral_mul_deriv_eq_deriv_mul hf
  have heq : (∫ t in a..b, η t * deriv f t) = ∫ t in a..b, η t * g t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hder] with t ht htI
    rw [(ht (Set.uIoc_subset_uIcc htI)).deriv]
  rw [hηa, hηb, zero_mul, zero_mul, sub_self, zero_sub, heq] at hibp
  exact neg_eq_iff_eq_neg.mp hibp.symm

#print axioms edp079P4_ac_time_test_integration_by_parts

/-- A scalar energy trace with an integrable derivative yields its
weighted balance for tests vanishing at the terminal time. -/
theorem edp079P4_ac_energy_trace_test_balance
    {T : ℝ} (hT : 0 ≤ T) (E R : ℝ → ℝ) (η : EDP079P5EnergyTest T)
    (hE : @AbsolutelyContinuousOnInterval ℝ Real.metricSpace.toPseudoMetricSpace E 0 T)
    (hη : @AbsolutelyContinuousOnInterval ℝ Real.metricSpace.toPseudoMetricSpace η.eta 0 T)
    (hder : ∀ᵐ t, t ∈ Set.uIcc (0 : ℝ) T →
      HasDerivAt E (R t) t) :
    (∫ t in (0 : ℝ)..T, -η.eta' t * E t) -
      ∫ t in (0 : ℝ)..T, η.eta t * R t =
        η.eta 0 * E 0 := by
  have hηparts := hη.integral_mul_deriv_eq_deriv_mul hE
  have hforce :
      (∫ t in (0 : ℝ)..T, η.eta t * deriv E t) =
        ∫ t in (0 : ℝ)..T, η.eta t * R t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hder] with t ht htI
    rw [(ht (Set.uIoc_subset_uIcc htI)).deriv]
  have hηder :
      (∫ t in (0 : ℝ)..T, deriv η.eta t * E t) =
        ∫ t in (0 : ℝ)..T, η.eta' t * E t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne (0 : ℝ), volume.ae_ne T] with t h0 hTne ht
    have htI : t ∈ Set.Icc (0 : ℝ) T := by
      simpa only [Set.uIcc_of_le hT] using Set.uIoc_subset_uIcc ht
    have htOpen : t ∈ Set.Ioo (0 : ℝ) T := by
      constructor
      · rcases lt_or_eq_of_le htI.1 with hlt | heq
        · exact hlt
        · exact (h0 heq.symm).elim
      · rcases lt_or_eq_of_le htI.2 with hlt | heq
        · exact hlt
        · exact (hTne heq).elim
    rw [(η.deriv t htOpen).deriv]
  rw [η.zero_T, zero_mul, hforce] at hηparts
  rw [hηder] at hηparts
  simp only [neg_mul, intervalIntegral.integral_neg]
  linarith

#print axioms edp079P4_ac_energy_trace_test_balance

/-- The `C¹` time tests used by P5 are absolutely continuous on the
closed interval, including tests whose derivative is prescribed only
in the interior. -/
theorem edp079P4_time_test_absolutelyContinuous
    {T : ℝ} (hT : 0 ≤ T) (η : EDP079P4TimeTest T) :
    @AbsolutelyContinuousOnInterval ℝ Real.metricSpace.toPseudoMetricSpace η.eta 0 T := by
  have hη' : IntervalIntegrable η.eta' volume 0 T :=
    ContinuousOn.intervalIntegrable (by
      simpa only [Set.uIcc_of_le hT] using η.hdc)
  have hprimitive :
      AbsolutelyContinuousOnInterval
        (fun t => ∫ r in (0 : ℝ)..t, η.eta' r) 0 T :=
    hη'.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by
      simp only [Set.uIcc_of_le hT]
      exact ⟨le_rfl, hT⟩)
  let F : ℝ → ℝ := fun t => η.eta 0 + ∫ r in (0 : ℝ)..t, η.eta' r
  have hshift : LipschitzWith 1 (fun x : ℝ => η.eta 0 + x) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      simp only [Real.dist_eq]
      rw [show (η.eta 0 + x) - (η.eta 0 + y) = x - y by ring]
      simp
  have hFcomp := hshift.comp_absolutelyContinuousOnInterval hprimitive
  have hF : @AbsolutelyContinuousOnInterval ℝ Real.metricSpace.toPseudoMetricSpace F 0 T := by
    apply hFcomp.congr
    intro t ht
    dsimp [F, Function.comp_apply]
  have hEq (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) : F t = η.eta t := by
    by_cases ht0 : t = 0
    · subst t
      simp [F]
    · have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T :=
        Set.Icc_subset_Icc_right ht.2
      have hcont : ContinuousOn η.eta (Set.Icc (0 : ℝ) t) :=
        η.hc.mono hsub
      have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) t,
          HasDerivAt η.eta (η.eta' x) x := fun x hx =>
        η.deriv x ⟨hx.1, hx.2.trans_le ht.2⟩
      have hint : IntervalIntegrable η.eta' volume 0 t :=
        ContinuousOn.intervalIntegrable (by
          simpa only [Set.uIcc_of_le ht.1] using η.hdc.mono hsub)
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        ht.1 hcont hderiv hint
      dsimp [F]
      rw [hFTC]
      ring
  have hEqOn : Set.EqOn F η.eta (Set.uIcc 0 T) := by
    intro t ht
    exact hEq t (by simpa only [Set.uIcc_of_le hT] using ht)
  exact hF.congr hEqOn

#print axioms edp079P4_time_test_absolutelyContinuous

/-- An interval energy balance supplies the trace regularity and
derivative needed to test that balance against every P5 energy test. -/
theorem edp079P4_integrated_energy_trace_test_balance
    {T : ℝ} (hT : 0 < T) (E R : ℝ → ℝ) (η : EDP079P5EnergyTest T)
    (hR : IntervalIntegrable R volume 0 T)
    (hbalance : ∀ t ∈ Set.Icc (0 : ℝ) T,
      E t - E 0 = ∫ r in (0 : ℝ)..t, R r) :
    (∫ t in (0 : ℝ)..T, -η.eta' t * E t) -
      ∫ t in (0 : ℝ)..T, η.eta t * R t =
        η.eta 0 * E 0 := by
  let F : ℝ → ℝ := fun t => E 0 + ∫ r in (0 : ℝ)..t, R r
  have hprimitive :
      AbsolutelyContinuousOnInterval
        (fun t => ∫ r in (0 : ℝ)..t, R r) 0 T :=
    hR.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by
      simp only [Set.uIcc_of_le hT.le]
      exact ⟨le_rfl, hT.le⟩)
  have hshift : LipschitzWith 1 (fun x : ℝ => E 0 + x) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      simp only [Real.dist_eq]
      rw [show (E 0 + x) - (E 0 + y) = x - y by ring]
      simp
  have hFcomp := hshift.comp_absolutelyContinuousOnInterval hprimitive
  have hF : @AbsolutelyContinuousOnInterval ℝ Real.metricSpace.toPseudoMetricSpace F 0 T := by
    apply hFcomp.congr
    intro t ht
    dsimp [F, Function.comp_apply]
  have hEq (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) : F t = E t := by
    dsimp [F]
    have h := hbalance t ht
    linarith
  have hEqOn : Set.EqOn F E (Set.uIcc 0 T) := by
    intro t ht
    exact hEq t (by simpa only [Set.uIcc_of_le hT.le] using ht)
  have hE : @AbsolutelyContinuousOnInterval ℝ Real.metricSpace.toPseudoMetricSpace E 0 T :=
    hF.congr hEqOn
  have hprimitiveDeriv := hR.ae_hasDerivAt_integral
  have hFderiv : ∀ᵐ t, t ∈ Set.uIcc (0 : ℝ) T →
      HasDerivAt F (R t) t := by
    filter_upwards [hprimitiveDeriv] with t ht htI
    have hzero : (0 : ℝ) ∈ Set.uIcc (0 : ℝ) T := by
      simp only [Set.uIcc_of_le hT.le]
      exact ⟨le_rfl, hT.le⟩
    simpa [F] using (ht htI 0 hzero).add_const (E 0)
  have hEderiv : ∀ᵐ t, t ∈ Set.uIcc (0 : ℝ) T →
      HasDerivAt E (R t) t := by
    filter_upwards [hFderiv, volume.ae_ne (0 : ℝ), volume.ae_ne T]
      with t ht hzero hterminal htI
    have ht' : t ∈ Set.Icc (0 : ℝ) T := by
      simpa only [Set.uIcc_of_le hT.le] using htI
    have htOpen : t ∈ Set.Ioo (0 : ℝ) T := by
      constructor
      · rcases lt_or_eq_of_le ht'.1 with hlt | heq
        · exact hlt
        · exact (hzero heq.symm).elim
      · rcases lt_or_eq_of_le ht'.2 with hlt | heq
        · exact hlt
        · exact (hterminal heq).elim
    have hnear : (fun x => E x) =ᶠ[nhds t] F := by
      filter_upwards [Ioo_mem_nhds htOpen.1 htOpen.2] with x hx
      exact (hEq x ⟨hx.1.le, hx.2.le⟩).symm
    exact (ht htI).congr_of_eventuallyEq hnear
  exact edp079P4_ac_energy_trace_test_balance hT.le E R η hE
    (edp079P4_time_test_absolutelyContinuous hT.le η.toEDP079P4TimeTest)
    hEderiv

#print axioms edp079P4_integrated_energy_trace_test_balance

/-- An absolutely continuous scalar trace satisfies the distributional
time derivative identity for every smooth interior test. -/
theorem edp079P4_ac_time_distributional_derivative
    {T : ℝ} (hT : 0 ≤ T) (f g η : ℝ → ℝ)
    (hf : AbsolutelyContinuousOnInterval f 0 T)
    (hder : ∀ᵐ t, t ∈ Set.Icc (0 : ℝ) T → HasDerivAt f (g t) t)
    (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ Set.Ioo 0 T) :
    (∫ t, deriv η t * f t) = -(∫ t, η t * g t) := by
  have hηac : AbsolutelyContinuousOnInterval η 0 T :=
    (hη.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn.absolutelyContinuousOnInterval
  have hη0 : η 0 = 0 := by
    apply Function.notMem_support.mp
    intro h
    exact (lt_irrefl (0 : ℝ)) (hs (subset_closure h)).1
  have hηT : η T = 0 := by
    apply Function.notMem_support.mp
    intro h
    exact (lt_irrefl T) (hs (subset_closure h)).2
  have hder' : ∀ᵐ t, t ∈ Set.uIcc (0 : ℝ) T → HasDerivAt f (g t) t := by
    simpa only [Set.uIcc_of_le hT] using hder
  have h := edp079P4_ac_time_test_integration_by_parts 0 T f g η
    hf hηac hder' hη0 hηT
  have hs0 : Function.support η ⊆ Set.Ioc (0 : ℝ) T :=
    (subset_closure : Function.support η ⊆ tsupport η).trans (hs.trans Set.Ioo_subset_Ioc_self)
  have hs1 : Function.support (deriv η) ⊆ Set.Ioc (0 : ℝ) T :=
    support_deriv_subset.trans (hs.trans Set.Ioo_subset_Ioc_self)
  have hleft : (∫ t in (0 : ℝ)..T, deriv η t * f t) =
      ∫ t, deriv η t * f t :=
    intervalIntegral.integral_eq_integral_of_support_subset
      ((Function.support_mul_subset_left _ _).trans hs1)
  have hright : (∫ t in (0 : ℝ)..T, η t * g t) =
      ∫ t, η t * g t :=
    intervalIntegral.integral_eq_integral_of_support_subset
      ((Function.support_mul_subset_left _ _).trans hs0)
  simpa only [hleft, hright] using h

#print axioms edp079P4_ac_time_distributional_derivative

/-- Every continuous linear scalar observation of a Banach-valued
absolutely continuous trace has the expected weak time derivative. -/
theorem edp079P4_ac_time_distributional_derivative_scalarized
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 ≤ T) (P Q : ℝ → E)
    (hP : AbsolutelyContinuousOnInterval P 0 T)
    (hder : ∀ᵐ t, t ∈ Set.Icc (0 : ℝ) T → HasDerivAt P (Q t) t)
    (J : E →L[ℝ] ℝ) (η : ℝ → ℝ)
    (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ Set.Ioo 0 T) :
    (∫ t, deriv η t * J (P t)) = -(∫ t, η t * J (Q t)) := by
  have hJP : AbsolutelyContinuousOnInterval (J ∘ P) 0 T :=
    edp079_absoluteContinuous_comp_locallyLipschitz hP J.contDiff.locallyLipschitz
  have hJder : ∀ᵐ t, t ∈ Set.Icc (0 : ℝ) T →
      HasDerivAt (J ∘ P) (J (Q t)) t := by
    filter_upwards [hder] with t ht htI
    exact J.hasFDerivAt.comp_hasDerivAt t (ht htI)
  exact edp079P4_ac_time_distributional_derivative hT (J ∘ P) (J ∘ Q) η
    hJP hJder hη hs

#print axioms edp079P4_ac_time_distributional_derivative_scalarized

/-- An interior mollifier, viewed as a function of the integration
variable, is a smooth test supported strictly inside the time interval. -/
theorem edp079P4_interior_mollifier_time_test
    {T t : ℝ} (n : ℕ)
    (ht0 : (edp079P4TimeMollifier n).rOut < t)
    (htT : t + (edp079P4TimeMollifier n).rOut < T) :
    ContDiff ℝ ∞ (fun s => (edp079P4TimeMollifier n).normed volume (t - s)) ∧
      tsupport (fun s => (edp079P4TimeMollifier n).normed volume (t - s))
        ⊆ Set.Ioo (0 : ℝ) T := by
  let φ := (edp079P4TimeMollifier n).normed volume
  have hφ : ContDiff ℝ ∞ φ := (edp079P4TimeMollifier n).contDiff_normed
  refine ⟨hφ.comp (contDiff_const.sub contDiff_id), ?_⟩
  have hsupport : Function.support (fun s => φ (t - s)) ⊆
      Set.Icc (t - (edp079P4TimeMollifier n).rOut)
        (t + (edp079P4TimeMollifier n).rOut) := by
    intro s hs
    have hsball : t - s ∈ Metric.ball (0 : ℝ) (edp079P4TimeMollifier n).rOut := by
      rw [← (edp079P4TimeMollifier n).support_normed_eq (μ := volume)]
      exact hs
    have hsabs : |t - s| < (edp079P4TimeMollifier n).rOut := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hsball
    have h := abs_lt.mp hsabs
    constructor <;> linarith
  have hclosed : tsupport (fun s => φ (t - s)) ⊆
      Set.Icc (t - (edp079P4TimeMollifier n).rOut)
        (t + (edp079P4TimeMollifier n).rOut) :=
    closure_minimal hsupport isClosed_Icc
  intro s hs
  obtain ⟨hl, hu⟩ := hclosed hs
  constructor <;> linarith

#print axioms edp079P4_interior_mollifier_time_test

/-- Scalar observations commute with temporal differentiation under
interior mollification, in the integral form needed for the Banach lift. -/
theorem edp079P4_interior_mollification_scalarized_derivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T t : ℝ} (hT : 0 ≤ T) (P Q : ℝ → E)
    (hP : AbsolutelyContinuousOnInterval P 0 T)
    (hder : ∀ᵐ r, r ∈ Set.Icc (0 : ℝ) T → HasDerivAt P (Q r) r)
    (J : E →L[ℝ] ℝ) (n : ℕ)
    (ht0 : (edp079P4TimeMollifier n).rOut < t)
    (htT : t + (edp079P4TimeMollifier n).rOut < T) :
    (∫ s, deriv ((edp079P4TimeMollifier n).normed volume) s * J (P (t - s))) =
      ∫ s, (edp079P4TimeMollifier n).normed volume s * J (Q (t - s)) := by
  let φ := (edp079P4TimeMollifier n).normed volume
  obtain ⟨hη, hs⟩ := edp079P4_interior_mollifier_time_test n ht0 htT
  have h := edp079P4_ac_time_distributional_derivative_scalarized hT P Q hP hder J
    (fun s => φ (t - s)) hη hs
  simp only [deriv_comp_const_sub, neg_mul, integral_neg, neg_inj] at h
  have hleft := integral_sub_left_eq_self
    (fun s => deriv φ s * J (P (t - s))) volume t
  have hright := integral_sub_left_eq_self
    (fun s => φ s * J (Q (t - s))) volume t
  simp only [sub_sub_cancel] at hleft hright
  exact hleft.symm.trans (h.trans hright)

#print axioms edp079P4_interior_mollification_scalarized_derivative

/-- Interior time mollification differentiates the strong trace by
mollifying its `L²` derivative, extended by zero outside the interval. -/
theorem edp079P4_interior_mollification_hasDerivAt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T t : ℝ} (hT : 0 ≤ T) (P Q : ℝ → E)
    (hPc : Continuous P) (hP : AbsolutelyContinuousOnInterval P 0 T)
    (hQ : MemLp Q 2 (edp079P4SpaceMeasure T))
    (hder : ∀ᵐ r, r ∈ Set.Icc (0 : ℝ) T → HasDerivAt P (Q r) r)
    (n : ℕ) (ht0 : (edp079P4TimeMollifier n).rOut < t)
    (htT : t + (edp079P4TimeMollifier n).rOut < T) :
    HasDerivAt ((edp079P4TimeMollifier n).normed volume
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] P)
      (((edp079P4TimeMollifier n).normed volume
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (Set.Icc (0 : ℝ) T).indicator Q) t) t := by
  let φ := (edp079P4TimeMollifier n).normed volume
  let Qext := (Set.Icc (0 : ℝ) T).indicator Q
  have hφcompact : HasCompactSupport φ :=
    (edp079P4TimeMollifier n).hasCompactSupport_normed (μ := volume)
  have hφsmooth : ContDiff ℝ ∞ φ :=
    (edp079P4TimeMollifier n).contDiff_normed
  have hφcont : Continuous φ := hφsmooth.continuous
  have hφdercont : Continuous (deriv φ) :=
    hφsmooth.continuous_deriv (by simp)
  have hQint : IntegrableOn Q (Set.Icc (0 : ℝ) T) volume :=
    hQ.integrable (by norm_num)
  have hQext : Integrable Qext volume :=
    hQint.integrable_indicator measurableSet_Icc
  have hleft : Integrable (fun s => deriv φ s • P (t - s)) volume :=
    (hφcompact.deriv.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      hφdercont hPc.locallyIntegrable t).integrable
  have hright : Integrable (fun s => φ s • Qext (t - s)) volume :=
    (hφcompact.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      hφcont hQext.locallyIntegrable t).integrable
  have heq : ((deriv φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] P) t) =
      ((φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Qext) t) := by
    apply ext_inner_left ℝ
    intro z
    let J : E →L[ℝ] ℝ := innerSL ℝ z
    change J ((deriv φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] P) t) =
      J ((φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Qext) t)
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply]
    rw [← J.integral_comp_comm hleft, ← J.integral_comp_comm hright]
    simp only [map_smul, smul_eq_mul]
    have hs := edp079P4_interior_mollification_scalarized_derivative hT P Q hP hder J n ht0 htT
    calc
      _ = ∫ s, φ s * J (Q (t - s)) := hs
      _ = ∫ s, φ s * J (Qext (t - s)) := by
        apply integral_congr_ae
        filter_upwards with s
        by_cases hz : φ s = 0
        · simp [hz]
        · have hsball : s ∈ Metric.ball (0 : ℝ) (edp079P4TimeMollifier n).rOut := by
            rw [← (edp079P4TimeMollifier n).support_normed_eq (μ := volume)]
            exact hz
          have hsabs : |s| < (edp079P4TimeMollifier n).rOut := by
            simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hsball
          have hmem : t - s ∈ Set.Icc (0 : ℝ) T := by
            have h := abs_lt.mp hsabs
            constructor <;> linarith
          simp only [Qext, Set.indicator_of_mem hmem]
  have hd := hφcompact.hasDerivAt_convolution_left (μ := volume) (ContinuousLinearMap.lsmul ℝ ℝ)
    (hφsmooth.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)) hPc.locallyIntegrable t
  simpa only [heq] using hd

#print axioms edp079P4_interior_mollification_hasDerivAt

/-- Integration on a finite-measure time set is a bounded linear map
on Bochner `L²`. -/
noncomputable def edp079P4_setIntegralCLM
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (S : Set ℝ) (hS : MeasurableSet S) (hfinite : volume S ≠ (⊤ : ENNReal)) :
    Lp E 2 (volume : Measure ℝ) →L[ℝ] E :=
  ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).lpPairing
    volume 2 2) (indicatorConstLp 2 hS hfinite (1 : ℝ))

theorem edp079P4_setIntegralCLM_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (S : Set ℝ) (hS : MeasurableSet S) (hfinite : volume S ≠ (⊤ : ENNReal))
    (u : Lp E 2 (volume : Measure ℝ)) :
    edp079P4_setIntegralCLM S hS hfinite u = ∫ t in S, u t := by
  rw [edp079P4_setIntegralCLM, ContinuousLinearMap.lpPairing_eq_integral]
  rw [← integral_indicator hS]
  apply integral_congr_ae
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hS) (hμs := hfinite)
    (c := (1 : ℝ))] with t ht
  rw [ht]
  by_cases h : t ∈ S <;> simp [h]

#print axioms edp079P4_setIntegralCLM_apply

/-- Interior version of operator commutation: the relation need only
hold on the original time interval, so no regularity of endpoint
extensions is assumed. -/
theorem edp079P4_interior_mollification_commutes_with_spatial_operator
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (J : E →L[ℝ] F) (K : ℝ → E) (W : ℝ → F)
    {T t : ℝ} (n : ℕ)
    (hWK : ∀ᵐ r ∂edp079P4SpaceMeasure T, W r = J (K r))
    (ht0 : (edp079P4TimeMollifier n).rOut ≤ t)
    (htT : t + (edp079P4TimeMollifier n).rOut ≤ T)
    (hK : LocallyIntegrable K volume) :
    ((edp079P4TimeMollifier n).normed volume
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W) t =
      J (((edp079P4TimeMollifier n).normed volume
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] K) t) := by
  have hrel : ∀ᵐ r, r ∈ Set.Icc (0 : ℝ) T → W r = J (K r) :=
    (ae_restrict_iff' measurableSet_Icc).1 hWK
  have hint : Integrable (fun s => (edp079P4TimeMollifier n).normed volume s • K (t - s)) := by
    have h := ((edp079P4TimeMollifier n).hasCompactSupport_normed (μ := volume)).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ)
      ((edp079P4TimeMollifier n).contDiff_normed (μ := volume) (n := 0)).continuous hK t
    exact h.integrable
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply]
  rw [← J.integral_comp_comm hint]
  apply integral_congr_ae
  filter_upwards [(quasiMeasurePreserving_sub_left_of_right_invariant volume t).ae hrel] with s hs
  by_cases hz : (edp079P4TimeMollifier n).normed volume s = 0
  · simp [hz]
  · have hsball : s ∈ Metric.ball (0 : ℝ) (edp079P4TimeMollifier n).rOut := by
      rw [← (edp079P4TimeMollifier n).support_normed_eq (μ := volume)]
      exact hz
    have hsabs : |s| < (edp079P4TimeMollifier n).rOut := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hsball
    have hmem : t - s ∈ Set.Icc (0 : ℝ) T := by
      have h := abs_lt.mp hsabs
      constructor <;> linarith
    simp only [hs hmem, map_smul]

#print axioms edp079P4_interior_mollification_commutes_with_spatial_operator

/-- If the continuous curvature trace reconstructs an absolutely
continuous slope, then the derivative of the mollified curvature
reconstructs the mollified velocity gradient. -/
theorem edp079P4_interior_mollified_trace_derivative
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {T t : ℝ} (hT : 0 ≤ T) (J : E →L[ℝ] F)
    (Z : ℝ → E) (P Q : ℝ → F)
    (hZ : Continuous Z) (hPc : Continuous P)
    (hP : AbsolutelyContinuousOnInterval P 0 T)
    (hQ : MemLp Q 2 (edp079P4SpaceMeasure T))
    (hder : ∀ᵐ r, r ∈ Set.Icc (0 : ℝ) T → HasDerivAt P (Q r) r)
    (hPZ : ∀ᵐ r ∂edp079P4SpaceMeasure T, P r = J (Z r))
    (n : ℕ) (ht0 : (edp079P4TimeMollifier n).rOut < t)
    (htT : t + (edp079P4TimeMollifier n).rOut < T) :
    ∃ V : E,
      HasDerivAt ((edp079P4TimeMollifier n).normed volume
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Z) V t ∧
      J V = (((edp079P4TimeMollifier n).normed volume
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (Set.Icc (0 : ℝ) T).indicator Q) t) := by
  let φ := (edp079P4TimeMollifier n).normed volume
  let Zm := φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Z
  let Pm := φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] P
  have hZm : ContDiff ℝ ∞ Zm :=
    (edp079P4TimeMollifier n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ)
      (edp079P4TimeMollifier n).contDiff_normed hZ.locallyIntegrable
  have hV : HasDerivAt Zm (deriv Zm t) t :=
    (hZm.differentiable (by simp)).differentiableAt.hasDerivAt
  have hJ : HasDerivAt (fun s => J (Zm s)) (J (deriv Zm t)) t :=
    J.hasFDerivAt.comp_hasDerivAt t hV
  have hlocal : (fun s => J (Zm s)) =ᶠ[𝓝 t] Pm := by
    have ht : t ∈ Set.Ioo (edp079P4TimeMollifier n).rOut
        (T - (edp079P4TimeMollifier n).rOut) := ⟨ht0, by linarith⟩
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have hs0 : (edp079P4TimeMollifier n).rOut ≤ s := hs.1.le
    have hsT : s + (edp079P4TimeMollifier n).rOut ≤ T := by linarith [hs.2]
    exact (edp079P4_interior_mollification_commutes_with_spatial_operator
      J Z P n hPZ hs0 hsT hZ.locallyIntegrable).symm
  have hPm := edp079P4_interior_mollification_hasDerivAt
    hT P Q hPc hP hQ hder n ht0 htT
  exact ⟨deriv Zm t, hV, (hJ.congr_of_eventuallyEq hlocal.symm).unique hPm⟩

#print axioms edp079P4_interior_mollified_trace_derivative

/-- A square-integrable spatial lift can be extended by zero before
interior mollification; the trace itself need not have such an extension. -/
theorem edp079P4_interior_mollification_of_L2_spatial_lift
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (J : E →L[ℝ] F) (K : ℝ → E) (W : ℝ → F)
    {T t : ℝ} (n : ℕ)
    (hK : MemLp K 2 (edp079P4SpaceMeasure T))
    (hWK : ∀ᵐ r ∂edp079P4SpaceMeasure T, W r = J (K r))
    (ht0 : (edp079P4TimeMollifier n).rOut ≤ t)
    (htT : t + (edp079P4TimeMollifier n).rOut ≤ T) :
    ((edp079P4TimeMollifier n).normed volume
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W) t =
      J (((edp079P4TimeMollifier n).normed volume
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (Set.Icc (0 : ℝ) T).indicator K) t) := by
  have hKint : IntegrableOn K (Set.Icc (0 : ℝ) T) volume :=
    hK.integrable (by norm_num)
  have hKext : Integrable ((Set.Icc (0 : ℝ) T).indicator K) volume :=
    hKint.integrable_indicator measurableSet_Icc
  have hrel : ∀ᵐ r ∂edp079P4SpaceMeasure T,
      W r = J (((Set.Icc (0 : ℝ) T).indicator K) r) := by
    filter_upwards [hWK, ae_restrict_mem measurableSet_Icc] with r hr hmem
    simpa only [Set.indicator_of_mem hmem] using hr
  exact edp079P4_interior_mollification_commutes_with_spatial_operator
    J _ W n hrel ht0 htT hKext.locallyIntegrable

#print axioms edp079P4_interior_mollification_of_L2_spatial_lift

/-- The mollified clamped curvature is represented by the same
mollified pivot lift as its weak spatial gradient. -/
theorem edp079P4_interior_mollified_clamped_curvature_pivot
    {L T t : ℝ} (hL : 0 < L)
    (Z : ℝ → edp079H02CurvatureCompletion hL)
    (K : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hZ : Continuous Z) (hK : MemLp K 2 (edp079P4SpaceMeasure T))
    (hrel : ∀ᵐ r ∂edp079P4SpaceMeasure T,
      (Z r : Lp ℝ 2 (edp079P4SpaceMeasure L)) =
        (edp079H1GradientForce hL (K r) : Lp ℝ 2 (edp079P4SpaceMeasure L)))
    (n : ℕ) (ht0 : (edp079P4TimeMollifier n).rOut ≤ t)
    (htT : t + (edp079P4TimeMollifier n).rOut ≤ T) :
    (((edp079P4TimeMollifier n).normed volume
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Z) t :
        Lp ℝ 2 (edp079P4SpaceMeasure L)) =
    (edp079H1GradientForce hL (((edp079P4TimeMollifier n).normed volume
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (Set.Icc (0 : ℝ) T).indicator K) t) :
        Lp ℝ 2 (edp079P4SpaceMeasure L)) := by
  let : CompleteSpace (edp079H02CurvatureCompletion hL) :=
    edp079H02_curvatureCompletion_complete hL
  let JZ := (edp079H02CurvatureCompletion hL).subtypeL
  let JK := (edp079H1GradientCompletion hL).subtypeL.comp (edp079H1GradientForce hL)
  let W : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L) := fun r => JZ (Z r)
  have h₁ := edp079P4_interior_mollification_commutes_with_spatial_operator
    JZ Z W n (Filter.Eventually.of_forall fun _ => rfl) ht0 htT hZ.locallyIntegrable
  have h₂ := edp079P4_interior_mollification_of_L2_spatial_lift
    JK K W n hK hrel ht0 htT
  exact h₁.symm.trans h₂

#print axioms edp079P4_interior_mollified_clamped_curvature_pivot

/-- Mollifying a zero-extended `L²` lift produces smooth, compactly
supported time functions that themselves belong to Bochner `L²`. -/
theorem edp079P4_L2_lift_temporal_mollification_memLp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (K : ℝ → E) (hK : MemLp K 2 (edp079P4SpaceMeasure T)) (n : ℕ) :
    ContDiff ℝ ∞ ((edp079P4TimeMollifier n).normed volume
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (Set.Icc (0 : ℝ) T).indicator K) ∧
    MemLp ((edp079P4TimeMollifier n).normed volume
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (Set.Icc (0 : ℝ) T).indicator K)
      2 (volume : Measure ℝ) := by
  have hKint : IntegrableOn K (Set.Icc (0 : ℝ) T) volume :=
    hK.integrable (by norm_num)
  have hKext : Integrable ((Set.Icc (0 : ℝ) T).indicator K) volume :=
    hKint.integrable_indicator measurableSet_Icc
  have hKcompact : HasCompactSupport ((Set.Icc (0 : ℝ) T).indicator K) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc Set.support_indicator_subset
  have hφcompact := (edp079P4TimeMollifier n).hasCompactSupport_normed (μ := volume)
  have hsmooth : ContDiff ℝ ∞ ((edp079P4TimeMollifier n).normed volume
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (Set.Icc (0 : ℝ) T).indicator K) :=
    hφcompact.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (edp079P4TimeMollifier n).contDiff_normed hKext.locallyIntegrable
  have hcompact := hφcompact.convolution (μ := volume)
    (ContinuousLinearMap.lsmul ℝ ℝ) hKcompact
  exact ⟨hsmooth, hsmooth.continuous.memLp_of_hasCompactSupport hcompact⟩

#print axioms edp079P4_L2_lift_temporal_mollification_memLp

/-- The pointwise convolution of a zero-extended lift represents the
Bochner integral of its translated `L²` classes. -/
theorem edp079P4_L2_lift_mollification_eq_translation_average
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (K : ℝ → E) (hK : MemLp K 2 (edp079P4SpaceMeasure T)) (n : ℕ) :
    ((edp079P4_L2_lift_temporal_mollification_memLp K hK n).2.toLp
      ((edp079P4TimeMollifier n).normed volume
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (Set.Icc (0 : ℝ) T).indicator K)) =
      ((edp079P4TimeMollifier n).normed volume
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          edp079P4TimeTranslation
            ((memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).2 hK |>.toLp
              ((Set.Icc (0 : ℝ) T).indicator K))) 0 := by
  let f := (Set.Icc (0 : ℝ) T).indicator K
  let φ := (edp079P4TimeMollifier n).normed volume
  have hf : MemLp f 2 (volume : Measure ℝ) :=
    (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).2 hK
  have hKint : IntegrableOn K (Set.Icc (0 : ℝ) T) volume :=
    hK.integrable (by norm_num)
  have hfint : Integrable f volume :=
    hKint.integrable_indicator measurableSet_Icc
  have hφcompact : HasCompactSupport φ :=
    (edp079P4TimeMollifier n).hasCompactSupport_normed (μ := volume)
  have hφcont : Continuous φ :=
    ((edp079P4TimeMollifier n).contDiff_normed (μ := volume) (n := 0)).continuous
  have hφint : Integrable φ volume := hφcont.integrable_of_hasCompactSupport hφcompact
  let u := hf.toLp f
  let g : ℝ → Lp E 2 (volume : Measure ℝ) := edp079P4TimeTranslation u
  have htransint : Integrable (fun s => φ s • g (0 - s)) volume := by
    exact (hφcompact.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      hφcont (edp079P4_timeTranslation_continuous u).locallyIntegrable 0).integrable
  apply Lp.ext
  apply Lp.ae_eq_of_forall_setIntegral_eq _ _ (by norm_num) (by simp)
  · intro S hS hfinite
    exact integrableOn_Lp_of_measure_ne_top _ (by norm_num) hfinite.ne
  · intro S hS hfinite
    exact integrableOn_Lp_of_measure_ne_top _ (by norm_num) hfinite.ne
  · intro S hS hfinite
    have hSfinite : volume S ≠ (⊤ : ENNReal) := hfinite.ne
    let J := edp079P4_setIntegralCLM (E := E) S hS hSfinite
    have hshift (s : ℝ) : ∫ t in S, g (0 - s) t = ∫ t in S, f (t - s) := by
      apply integral_congr_ae
      apply ae_restrict_of_ae
      filter_upwards [Lp.coeFn_compMeasurePreserving u
        (measurePreserving_add_right volume (0 - s)),
        (measurePreserving_add_right volume (0 - s)).quasiMeasurePreserving.ae hf.coeFn_toLp] with t ht hu
      simpa [g, edp079P4TimeTranslation, sub_eq_add_neg] using ht.trans hu
    change (∫ t in S, ((edp079P4_L2_lift_temporal_mollification_memLp K hK n).2.toLp
      (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f)) t) =
      ∫ t in S, (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) 0 t
    rw [integral_congr_ae (ae_restrict_of_ae (MemLp.coeFn_toLp _))]
    rw [edp079P4_temporal_convolution_setIntegral φ f S hφint hfint]
    rw [← edp079P4_setIntegralCLM_apply S hS hSfinite]
    change _ = J ((φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) 0)
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply]
    rw [← J.integral_comp_comm htransint]
    apply integral_congr_ae
    filter_upwards with s
    simp only [map_smul]
    rw [edp079P4_setIntegralCLM_apply, hshift]

#print axioms edp079P4_L2_lift_mollification_eq_translation_average

/-- The concrete mollification of the zero-extended lift converges
strongly in Bochner `L²` on the whole time line. -/
theorem edp079P4_L2_lift_temporal_mollification_strong
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (K : ℝ → E) (hK : MemLp K 2 (edp079P4SpaceMeasure T)) :
    Tendsto (fun n => eLpNorm
      (((edp079P4TimeMollifier n).normed volume
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (Set.Icc (0 : ℝ) T).indicator K) -
        (Set.Icc (0 : ℝ) T).indicator K) 2 (volume : Measure ℝ))
      atTop (𝓝 0) := by
  let f := (Set.Icc (0 : ℝ) T).indicator K
  let F : ℕ → ℝ → E := fun n => (edp079P4TimeMollifier n).normed volume
    ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  have hf : MemLp f 2 (volume : Measure ℝ) :=
    (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).2 hK
  have hF (n : ℕ) : MemLp (F n) 2 (volume : Measure ℝ) :=
    (edp079P4_L2_lift_temporal_mollification_memLp K hK n).2
  have h : Tendsto (fun n => (hF n).toLp (F n)) atTop (𝓝 (hf.toLp f)) := by
    convert edp079P4_timeTranslation_mollification_tendsto (hf.toLp f) using 1
    funext n
    exact edp079P4_L2_lift_mollification_eq_translation_average K hK n
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hF _ hf).1 h

#print axioms edp079P4_L2_lift_temporal_mollification_strong

/-- On the original time interval, the mollified lift converges strongly
to the unextended field in Bochner `L²`. -/
theorem edp079P4_L2_lift_temporal_mollification_strong_on_interval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (K : ℝ → E) (hK : MemLp K 2 (edp079P4SpaceMeasure T)) :
    Tendsto (fun n => eLpNorm
      (((edp079P4TimeMollifier n).normed volume
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (Set.Icc (0 : ℝ) T).indicator K) - K)
      2 (edp079P4SpaceMeasure T)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (edp079P4_L2_lift_temporal_mollification_strong K hK)
    (Filter.Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards with n
  have heq : (((edp079P4TimeMollifier n).normed volume
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (Set.Icc (0 : ℝ) T).indicator K) - K)
      =ᵐ[edp079P4SpaceMeasure T]
    (((edp079P4TimeMollifier n).normed volume
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (Set.Icc (0 : ℝ) T).indicator K) -
        (Set.Icc (0 : ℝ) T).indicator K) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simp only [Pi.sub_apply, Set.indicator_of_mem ht]
  rw [eLpNorm_congr_ae heq]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

#print axioms edp079P4_L2_lift_temporal_mollification_strong_on_interval

/-- Translating the time variable and restricting to any bounded window
preserves strong `L²` convergence of the zero-extended mollified lift. -/
theorem edp079P4_L2_lift_mollification_strong_shifted
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T S : ℝ} (a : ℝ) (K : ℝ → E) (hK : MemLp K 2 (edp079P4SpaceMeasure T)) :
    MemLp (fun t => (Set.Icc (0 : ℝ) T).indicator K (t + a))
        2 (edp079P4SpaceMeasure S) ∧
      (∀ n, MemLp (fun t =>
        ((edp079P4TimeMollifier n).normed volume
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            (Set.Icc (0 : ℝ) T).indicator K) (t + a))
        2 (edp079P4SpaceMeasure S)) ∧
      Tendsto (fun n => eLpNorm (fun t =>
        ((edp079P4TimeMollifier n).normed volume
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            (Set.Icc (0 : ℝ) T).indicator K) (t + a) -
        (Set.Icc (0 : ℝ) T).indicator K (t + a))
        2 (edp079P4SpaceMeasure S)) atTop (𝓝 0) := by
  let f := (Set.Icc (0 : ℝ) T).indicator K
  let F : ℕ → ℝ → E := fun n =>
    (edp079P4TimeMollifier n).normed volume
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  have hf : MemLp f 2 (volume : Measure ℝ) :=
    (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).2 hK
  have hF (n : ℕ) : MemLp (F n) 2 (volume : Measure ℝ) :=
    (edp079P4_L2_lift_temporal_mollification_memLp K hK n).2
  refine ⟨(hf.comp_measurePreserving (measurePreserving_add_right volume a)).mono_measure
      Measure.restrict_le_self,
    fun n => ((hF n).comp_measurePreserving (measurePreserving_add_right volume a)).mono_measure
      Measure.restrict_le_self, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (edp079P4_L2_lift_temporal_mollification_strong K hK)
    (Filter.Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards with n
  calc
    _ ≤ eLpNorm (fun t => (F n - f) (t + a)) 2 (volume : Measure ℝ) :=
      eLpNorm_mono_measure _ Measure.restrict_le_self
    _ = eLpNorm (F n - f) 2 (volume : Measure ℝ) :=
      eLpNorm_comp_measurePreserving ((hF n).sub hf).aestronglyMeasurable
        (measurePreserving_add_right volume a)

#print axioms edp079P4_L2_lift_mollification_strong_shifted

/-- Jointly measurable representatives of the mollified spatial lifts
inherit their strong space-time `L²` convergence. -/
theorem edp079P4_mollified_bochnerslices_spacetime_strong
    {L T : ℝ} (K : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hK : MemLp K 2 (edp079P4SpaceMeasure T))
    (kN : ℕ → ℝ × ℝ → ℝ) (k : ℝ × ℝ → ℝ)
    (hmN : ∀ n, AEStronglyMeasurable (kN n) (edp079P3SpacetimeMeasure T L))
    (hm : AEStronglyMeasurable k (edp079P3SpacetimeMeasure T L))
    (hsN : ∀ n, ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => kN n (t, x)) 2 (edp079P4SpaceMeasure L),
        ((edp079P4TimeMollifier n).normed volume
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            (Set.Icc (0 : ℝ) T).indicator K) t = ht.toLp _)
    (hs : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => k (t, x)) 2 (edp079P4SpaceMeasure L),
        K t = ht.toLp _) :
    EDP079P4StrongLimit (edp079P3SpacetimeMeasure T L) 2 kN k := by
  apply edp079P4_spacetime_strong_of_bochnerslices kN k
    (fun n => (edp079P4TimeMollifier n).normed volume
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (Set.Icc (0 : ℝ) T).indicator K) K hmN hm
  · intro n
    exact (edp079P4_L2_lift_temporal_mollification_memLp K hK n).2.mono_measure
      Measure.restrict_le_self
  · exact hK
  · exact hsN
  · exact hs
  · exact edp079P4_L2_lift_temporal_mollification_strong_on_interval K hK

#print axioms edp079P4_mollified_bochnerslices_spacetime_strong

/-- The zero-extended `L²` lift is recovered almost everywhere by the
shrinking temporal mollifiers. This is pointwise convergence, not yet
strong `L²` convergence. -/
theorem edp079P4_L2_lift_temporal_mollification_ae
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (K : ℝ → E) (hK : MemLp K 2 (edp079P4SpaceMeasure T)) :
    ∀ᵐ t ∂edp079P4SpaceMeasure T,
      Tendsto (fun n =>
        ((edp079P4TimeMollifier n).normed volume
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            (Set.Icc (0 : ℝ) T).indicator K) t) atTop (𝓝 (K t)) := by
  have hKint : IntegrableOn K (Set.Icc (0 : ℝ) T) volume :=
    hK.integrable (by norm_num)
  have hKext : Integrable ((Set.Icc (0 : ℝ) T).indicator K) volume :=
    hKint.integrable_indicator measurableSet_Icc
  have hr : Tendsto (fun n => (edp079P4TimeMollifier n).rOut) atTop (𝓝 0) := by
    simpa only [edp079P4TimeMollifier] using tendsto_one_div_add_atTop_nhds_zero_nat
  have hratio : ∀ᶠ n in atTop,
      (edp079P4TimeMollifier n).rOut ≤ 2 * (edp079P4TimeMollifier n).rIn := by
    filter_upwards with n
    change 1 / ((n : ℝ) + 1) ≤ 2 * ((1 / ((n : ℝ) + 1)) / 2)
    linarith
  have ha := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := volume) (K := 2) hr hratio hKext.locallyIntegrable
  filter_upwards [ae_restrict_of_ae ha, ae_restrict_mem measurableSet_Icc] with t ht hmem
  simpa only [Set.indicator_of_mem hmem] using ht

#print axioms edp079P4_L2_lift_temporal_mollification_ae

/-- A gradient-dual functional represented by `K` has spatial
distributional derivative `-K`. -/
theorem edp079H1_gradientForce_distributional_derivative {L : ℝ} (hL : 0 < L)
    (K : Lp ℝ 2 (edp079P4SpaceMeasure L)) :
    EDP079DistributionalDerivative
      (edp079H1GradientForce hL K : Lp ℝ 2 (edp079P4SpaceMeasure L)) (-K) := by
  intro f hf hs
  let φ := edp079P9_compactSmoothClampedTest f hf hs
  have hw := edp079H1_gradientForce_full_pairing hL K (edp079H1GradientOfRegular hL φ)
  have hgrad : ((edp079H1GradientOfRegular hL φ : edp079H1GradientCompletion hL) :
      Lp ℝ 2 (edp079P4SpaceMeasure L)) = edp079H02SlopeLp hL φ := by
    unfold edp079H1GradientOfRegular
    exact edp079H02_regular_curvatureCompletionToSlopeLp hL φ
  have hleft :
      ⟪edp079H1GradientForce hL K, edp079H1GradientOfRegular hL φ⟫_ℝ =
      ∫ x, (edp079H1GradientForce hL K :
        Lp ℝ 2 (edp079P4SpaceMeasure L)) x * deriv f x ∂edp079P4SpaceMeasure L := by
    change ⟪(edp079H1GradientForce hL K : Lp ℝ 2 (edp079P4SpaceMeasure L)),
      (edp079H1GradientOfRegular hL φ : Lp ℝ 2 (edp079P4SpaceMeasure L))⟫_ℝ = _
    rw [hgrad, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(edp079H02SlopeMemLp hL φ).coeFn_toLp] with x hx
    change edp079H02SlopeLp hL φ x = deriv f x at hx
    simp only [Real.inner_apply, hx]
  have hright :
      ⟪K, edp079H1GradientToValue hL (edp079H1GradientOfRegular hL φ)⟫_ℝ =
      ∫ x, K x * f x ∂edp079P4SpaceMeasure L := by
    rw [edp079H1_gradientToValue_regular, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(edp079H02ValueMemLp hL φ).coeFn_toLp] with x hx
    change edp079H02ValueLp hL φ x = f x at hx
    simp only [Real.inner_apply, hx]
  rw [hleft, hright] at hw
  have hs0 : Function.support f ⊆ Set.Ioc (0 : ℝ) L :=
    (subset_closure : Function.support f ⊆ tsupport f).trans (hs.trans Set.Ioo_subset_Ioc_self)
  have hs1 : Function.support (deriv f) ⊆ Set.Ioc (0 : ℝ) L :=
    support_deriv_subset.trans (hs.trans Set.Ioo_subset_Ioc_self)
  have integral (a b : ℝ → ℝ) (hb : Function.support b ⊆ Set.Ioc (0 : ℝ) L) :
      (∫ x, a x * b x ∂edp079P4SpaceMeasure L) = ∫ x, a x * b x := by
    rw [edp079P4SpaceMeasure, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le]
    exact intervalIntegral.integral_eq_integral_of_support_subset
      ((Function.support_mul_subset_right a b).trans hb)
  rw [integral _ _ hs1, integral _ _ hs0] at hw
  rw [hw]
  have hneg : (fun x => (-K) x * f x) =ᵐ[volume] (fun x => -(K x * f x)) := by
    filter_upwards [ae_restrict_iff' measurableSet_Icc |>.1 (Lp.coeFn_neg K)] with x hx
    by_cases h : x ∈ Set.Icc (0 : ℝ) L
    · have hx' : (-K) x = -(K x) := hx h
      rw [hx', neg_mul]
    · have hnot : x ∉ Function.support f := by
        intro hx'
        exact h (Set.Ioo_subset_Icc_self (hs (subset_closure hx')))
      have : f x = 0 := Function.notMem_support.mp hnot
      simp [this]
  rw [integral_congr_ae hneg, integral_neg, neg_neg]

#print axioms edp079H1_gradientForce_distributional_derivative

/-- Every pivot-represented gradient has an absolutely continuous
spatial representative with derivative given by the pivot. -/
theorem edp079H1_gradientForce_spatial_representative {L : ℝ} (hL : 0 < L)
    (K : Lp ℝ 2 (edp079P4SpaceMeasure L)) :
    ∃ F : ℝ → ℝ, Continuous F ∧ AbsolutelyContinuousOnInterval F 0 L ∧
      F =ᵐ[edp079P4SpaceMeasure L] (edp079H1GradientForce hL K :
        Lp ℝ 2 (edp079P4SpaceMeasure L)) ∧
      ∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L → HasDerivAt F ((-K) x) x :=
  edp079P9_Lp_distributional_derivative_representative hL _ _
    (edp079H1_gradientForce_distributional_derivative hL K)

#print axioms edp079H1_gradientForce_spatial_representative

/-- The slope reconstructed from a completed clamped curvature has an
absolutely continuous representative with zero endpoint traces. -/
theorem edp079P4_clamped_slope_spatial_representative
    {L : ℝ} (hL : 0 < L) (z : edp079H02CurvatureCompletion hL) :
    ∃ p : ℝ → ℝ, Continuous p ∧ AbsolutelyContinuousOnInterval p 0 L ∧
      p 0 = 0 ∧ p L = 0 ∧
      p =ᵐ[edp079P4SpaceMeasure L] edp079H02CurvatureCompletionToSlopeLp hL z ∧
      ∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L →
        HasDerivAt p ((z : Lp ℝ 2 (edp079P4SpaceMeasure L)) x) x := by
  obtain ⟨u, v, _, _, hvac, _, _, hv0, hvL, _, hvder⟩ :=
    edp079P9_completion_has_clamped_AC_primitives hL z
  obtain ⟨u', v', _, hslope, hvprim, _⟩ :=
    edp079H02_curvatureCompletionToSlopeLp_has_representative hL z
  have hvEq : v = v' := by
    ext x
    have hsub : Set.uIcc (0 : ℝ) x.1 ⊆ Set.uIcc (0 : ℝ) L := by
      rw [Set.uIcc_of_le x.property.1, Set.uIcc_of_le hL.le]
      exact Set.Icc_subset_Icc_right x.property.2
    have hFTC := (hvac.mono hsub).integral_deriv_eq_sub
    have heq : (∫ y in (0 : ℝ)..x.1, deriv (edp079H02ExtendContinuousMap hL v) y) =
        ∫ y in (0 : ℝ)..x.1, (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) y := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hvder] with y hy hyI
      have hy' := hsub (Set.uIoc_subset_uIcc hyI)
      exact (hy (by simpa only [Set.uIcc_of_le hL.le] using hy')).deriv
    rw [heq] at hFTC
    have hvalue : edp079H02ExtendContinuousMap hL v x.1 = v x := by
      change v (Set.projIcc 0 L hL.le x.1) = v x
      rw [Set.projIcc_of_mem hL.le x.property]
    have hzero : edp079H02ExtendContinuousMap hL v 0 = 0 := by
      change v (Set.projIcc 0 L hL.le 0) = 0
      rw [Set.projIcc_of_mem hL.le ⟨le_rfl, hL.le⟩]
      exact hv0
    rw [hvalue, hzero, sub_zero] at hFTC
    exact hFTC.symm.trans (hvprim x).symm
  subst v'
  refine ⟨edp079H02ExtendContinuousMap hL v,
    (edp079H02ExtendContinuousMap hL v).continuous, hvac, ?_, ?_, ?_, hvder⟩
  · change v (Set.projIcc 0 L hL.le 0) = 0
    rw [Set.projIcc_of_mem hL.le ⟨le_rfl, hL.le⟩]
    exact hv0
  · change v (Set.projIcc 0 L hL.le L) = 0
    rw [Set.projIcc_of_mem hL.le ⟨hL.le, le_rfl⟩]
    exact hvL
  · rw [hslope]
    let b : BoundedContinuousFunction ℝ ℝ := (BoundedContinuousFunction.mkOfCompact v).compContinuous
      ⟨Set.projIcc 0 L hL.le, continuous_projIcc⟩
    have hb := BoundedContinuousFunction.coeFn_toLp 2 (edp079P4SpaceMeasure L) ℝ b
    exact hb.symm

#print axioms edp079P4_clamped_slope_spatial_representative

/-- The spatial representative hypotheses of the regularized
induration chain rule follow from a pivot-represented curvature. -/
theorem edp079P4_regularized_induration_derivative_of_pivot
    {L : ℝ} (hL : 0 < L) (c : ℝ)
    (Z : ℝ → edp079H02CurvatureCompletion hL) (t : ℝ)
    (V : edp079H02CurvatureCompletion hL) (hZ : HasDerivAt Z V t)
    (K : Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hK : (Z t : Lp ℝ 2 (edp079P4SpaceMeasure L)) =
      (edp079H1GradientForce hL K : Lp ℝ 2 (edp079P4SpaceMeasure L))) :
    ∃ p w q : ℝ → ℝ,
      (p =ᵐ[edp079P4SpaceMeasure L] edp079H02CurvatureCompletionToSlopeLp hL (Z t)) ∧
      (w =ᵐ[edp079P4SpaceMeasure L] (Z t : Lp ℝ 2 (edp079P4SpaceMeasure L))) ∧
      (q =ᵐ[edp079P4SpaceMeasure L] edp079H02CurvatureCompletionToSlopeLp hL V) ∧
      (∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L → HasDerivAt w ((-K) x) x) ∧
      HasDerivAt (fun s => edp079SpectralIndurationEnergy (ε := 1) hL c
        (edp079P4_curvature_phase hL (Z s)))
        (-c * ∫ x in (0 : ℝ)..L,
          (p x * w x ^ 2 + p x ^ 2 * deriv w x) * q x) t := by
  obtain ⟨p, _, hpac, _, _, hpeq, hpder⟩ :=
    edp079P4_clamped_slope_spatial_representative hL (Z t)
  obtain ⟨q, _, hqac, hq0, hqL, hqeq, hqder⟩ :=
    edp079P4_clamped_slope_spatial_representative hL V
  obtain ⟨w, _, hwac, hweq, hwder⟩ :=
    edp079H1_gradientForce_spatial_representative hL K
  have hwZ : w =ᵐ[edp079P4SpaceMeasure L]
      (Z t : Lp ℝ 2 (edp079P4SpaceMeasure L)) := by
    simpa only [hK] using hweq
  have hpder' : ∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L → HasDerivAt p (w x) x := by
    filter_upwards [hpder, (ae_restrict_iff' measurableSet_Icc).1 hwZ] with x hp hx hxI
    rw [hx hxI]
    exact hp hxI
  have hqder' : ((V : Lp ℝ 2 (edp079P4SpaceMeasure L)) : ℝ → ℝ)
      =ᵐ[edp079P4SpaceMeasure L] deriv q := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).2 hqder] with x hx
    exact hx.deriv.symm
  refine ⟨p, w, q, hpeq, hwZ, hqeq, hwder, ?_⟩
  exact edp079P4_regularized_induration_energy_hasDerivAt hL c Z t V hZ p w q
    hpac hwac hqac hpder' hq0 hqL hpeq.symm hwZ.symm hqeq.symm hqder'

#print axioms edp079P4_regularized_induration_derivative_of_pivot

/-- The concrete interior mollification has the regularized induration
chain rule, with spatial representatives of the mollified weak fields. -/
theorem edp079P4_mollified_induration_derivative
    {L T t : ℝ} (hL : 0 < L) (hT : 0 ≤ T) (c : ℝ)
    (Z : ℝ → edp079H02CurvatureCompletion hL)
    (P Q K : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hZ : Continuous Z) (hPc : Continuous P)
    (hP : AbsolutelyContinuousOnInterval P 0 T)
    (hQ : MemLp Q 2 (edp079P4SpaceMeasure T))
    (hK : MemLp K 2 (edp079P4SpaceMeasure T))
    (hder : ∀ᵐ r, r ∈ Set.Icc (0 : ℝ) T → HasDerivAt P (Q r) r)
    (hPZ : ∀ᵐ r ∂edp079P4SpaceMeasure T,
      P r = edp079H02CurvatureCompletionToSlopeLp hL (Z r))
    (hKZ : ∀ᵐ r ∂edp079P4SpaceMeasure T,
      (Z r : Lp ℝ 2 (edp079P4SpaceMeasure L)) =
        (edp079H1GradientForce hL (K r) : Lp ℝ 2 (edp079P4SpaceMeasure L)))
    (n : ℕ) (ht0 : (edp079P4TimeMollifier n).rOut < t)
    (htT : t + (edp079P4TimeMollifier n).rOut < T) :
    ∃ V : edp079H02CurvatureCompletion hL, ∃ p w q : ℝ → ℝ,
      HasDerivAt ((edp079P4TimeMollifier n).normed volume
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Z) V t ∧
      (p =ᵐ[edp079P4SpaceMeasure L] edp079H02CurvatureCompletionToSlopeLp hL
        (((edp079P4TimeMollifier n).normed volume
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Z) t)) ∧
      (w =ᵐ[edp079P4SpaceMeasure L]
        ((((edp079P4TimeMollifier n).normed volume
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Z) t) :
            Lp ℝ 2 (edp079P4SpaceMeasure L))) ∧
      (q =ᵐ[edp079P4SpaceMeasure L]
        (((edp079P4TimeMollifier n).normed volume
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            (Set.Icc (0 : ℝ) T).indicator Q) t)) ∧
      (∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L → HasDerivAt w
        ((-(((edp079P4TimeMollifier n).normed volume
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            (Set.Icc (0 : ℝ) T).indicator K) t)) x) x) ∧
      HasDerivAt (fun s => edp079SpectralIndurationEnergy (ε := 1) hL c
        (edp079P4_curvature_phase hL
          (((edp079P4TimeMollifier n).normed volume
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Z) s)))
        (-c * ∫ x in (0 : ℝ)..L,
          (p x * w x ^ 2 + p x ^ 2 * deriv w x) * q x) t := by
  let : CompleteSpace (edp079H02CurvatureCompletion hL) :=
    edp079H02_curvatureCompletion_complete hL
  let Zm := (edp079P4TimeMollifier n).normed volume
    ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Z
  let Km := ((edp079P4TimeMollifier n).normed volume
    ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (Set.Icc (0 : ℝ) T).indicator K) t
  obtain ⟨V, hV, hVq⟩ := edp079P4_interior_mollified_trace_derivative hT
    (edp079H02CurvatureCompletionToSlopeLp hL) Z P Q hZ hPc hP hQ hder hPZ n ht0 htT
  have hKm : (Zm t : Lp ℝ 2 (edp079P4SpaceMeasure L)) =
      (edp079H1GradientForce hL Km : Lp ℝ 2 (edp079P4SpaceMeasure L)) :=
    edp079P4_interior_mollified_clamped_curvature_pivot hL Z K hZ hK hKZ n ht0.le htT.le
  obtain ⟨p, w, q, hp, hw, hq, hwder, henergy⟩ :=
    edp079P4_regularized_induration_derivative_of_pivot hL c Zm t V hV Km hKm
  refine ⟨V, p, w, q, hV, hp, hw, ?_, hwder, henergy⟩
  simpa only [hVq] using hq

#print axioms edp079P4_mollified_induration_derivative

/-- The energy of a mollified clamped trajectory has a continuous
rate and satisfies its integrated balance on every time interval. -/
theorem edp079P4_mollified_induration_energy_rate
    {L : ℝ} (hL : 0 < L) (c : ℝ)
    (Z : ℝ → edp079H02CurvatureCompletion hL) (hZ : Continuous Z) (n : ℕ) :
    let E : ℝ → ℝ := fun t => edp079SpectralIndurationEnergy (ε := 1) hL c
      (edp079P4_curvature_phase hL (((edp079P4TimeMollifier n).normed volume
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Z) t))
    Continuous (deriv E) ∧ ∀ a b, E b - E a = ∫ t in a..b, deriv E t := by
  let : CompleteSpace (edp079H02CurvatureCompletion hL) :=
    edp079H02_curvatureCompletion_complete hL
  let A : edp079H02CurvatureCompletion hL →L[ℝ] SpectralPhaseSpace :=
    (edp079SpectralSynthesis hL).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (edp079H02CurvatureCompletion hL)
        (edp079P9SpatialLp L)).symm.toContinuousLinearMap.comp
          ((ContinuousLinearMap.id ℝ (edp079H02CurvatureCompletion hL)).prod 0))
  let Zm := (edp079P4TimeMollifier n).normed volume
    ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Z
  have hZm : ContDiff ℝ ∞ Zm :=
    (edp079P4TimeMollifier n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ)
      (edp079P4TimeMollifier n).contDiff_normed hZ.locallyIntegrable
  have henergy : ContDiff ℝ 1 (edp079SpectralIndurationEnergy (ε := 1) hL c) :=
    contDiff_one_iff_hasFDerivAt.mpr ⟨_,
      (edp079_spectral_induration_force_locallyLipschitz (ε := 1) hL c).continuous,
      edp079_spectral_induration_energy_hasFDerivAt hL c⟩
  have hE : ContDiff ℝ 1 (fun t => edp079SpectralIndurationEnergy (ε := 1) hL c
      (edp079P4_curvature_phase hL (Zm t))) := by
    change ContDiff ℝ 1 (fun t => edp079SpectralIndurationEnergy (ε := 1) hL c (A (Zm t)))
    exact henergy.comp (A.contDiff.comp (hZm.of_le (by simp)))
  refine ⟨hE.continuous_deriv (by simp), ?_⟩
  intro a b
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => (hE.differentiable (by simp)).differentiableAt.hasDerivAt)
    ((hE.continuous_deriv (by simp)).intervalIntegrable a b)
  exact h.symm

#print axioms edp079P4_mollified_induration_energy_rate

/-- The integrated mollified balance has a continuous rate which, at
every interior time, equals the cubic work of representatives of the
mollified weak fields. -/
theorem edp079P4_mollified_induration_balance_with_spatial_work
    {L T : ℝ} (hL : 0 < L) (hT : 0 ≤ T) (c : ℝ)
    (Z : ℝ → edp079H02CurvatureCompletion hL)
    (P Q K : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hZ : Continuous Z) (hPc : Continuous P)
    (hP : AbsolutelyContinuousOnInterval P 0 T)
    (hQ : MemLp Q 2 (edp079P4SpaceMeasure T))
    (hK : MemLp K 2 (edp079P4SpaceMeasure T))
    (hder : ∀ᵐ r, r ∈ Set.Icc (0 : ℝ) T → HasDerivAt P (Q r) r)
    (hPZ : ∀ᵐ r ∂edp079P4SpaceMeasure T,
      P r = edp079H02CurvatureCompletionToSlopeLp hL (Z r))
    (hKZ : ∀ᵐ r ∂edp079P4SpaceMeasure T,
      (Z r : Lp ℝ 2 (edp079P4SpaceMeasure L)) =
        (edp079H1GradientForce hL (K r) : Lp ℝ 2 (edp079P4SpaceMeasure L)))
    (n : ℕ) :
    ∃ R : ℝ → ℝ, Continuous R ∧
      (∀ a b,
        edp079SpectralIndurationEnergy (ε := 1) hL c
            (edp079P4_curvature_phase hL (((edp079P4TimeMollifier n).normed volume
              ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Z) b)) -
          edp079SpectralIndurationEnergy (ε := 1) hL c
            (edp079P4_curvature_phase hL (((edp079P4TimeMollifier n).normed volume
              ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Z) a)) =
          ∫ t in a..b, R t) ∧
      ∀ t, (edp079P4TimeMollifier n).rOut < t →
        t + (edp079P4TimeMollifier n).rOut < T →
        ∃ p w q : ℝ → ℝ,
          (p =ᵐ[edp079P4SpaceMeasure L] edp079H02CurvatureCompletionToSlopeLp hL
            (((edp079P4TimeMollifier n).normed volume
              ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Z) t)) ∧
          (w =ᵐ[edp079P4SpaceMeasure L]
            ((((edp079P4TimeMollifier n).normed volume
              ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Z) t) :
                Lp ℝ 2 (edp079P4SpaceMeasure L))) ∧
          (q =ᵐ[edp079P4SpaceMeasure L]
            (((edp079P4TimeMollifier n).normed volume
              ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
                (Set.Icc (0 : ℝ) T).indicator Q) t)) ∧
          (∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L → HasDerivAt w
            ((-(((edp079P4TimeMollifier n).normed volume
              ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
                (Set.Icc (0 : ℝ) T).indicator K) t)) x) x) ∧
          R t = -c * ∫ x in (0 : ℝ)..L,
            (p x * w x ^ 2 + p x ^ 2 * deriv w x) * q x := by
  let E : ℝ → ℝ := fun t => edp079SpectralIndurationEnergy (ε := 1) hL c
    (edp079P4_curvature_phase hL (((edp079P4TimeMollifier n).normed volume
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Z) t))
  obtain ⟨hR, hbalance⟩ := edp079P4_mollified_induration_energy_rate hL c Z hZ n
  refine ⟨deriv E, hR, hbalance, ?_⟩
  intro t ht0 htT
  obtain ⟨V, p, w, q, hV, hp, hw, hq, hk, henergy⟩ :=
    edp079P4_mollified_induration_derivative hL hT c Z P Q K hZ hPc hP hQ hK
      hder hPZ hKZ n ht0 htT
  exact ⟨p, w, q, hp, hw, hq, hk, henergy.deriv⟩

#print axioms edp079P4_mollified_induration_balance_with_spatial_work

/-- On an interior time window, the mollified weak curvature has an
absolutely continuous spatial representative whose derivative is the
negative mollified dual lift. -/
theorem edp079P4_interior_mollified_curvature_spatial_representative
    {L T t : ℝ} (hL : 0 < L)
    (K : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (W : ℝ → edp079H1GradientCompletion hL) (n : ℕ)
    (hK : MemLp K 2 (edp079P4SpaceMeasure T))
    (hWK : ∀ᵐ r ∂edp079P4SpaceMeasure T, W r = edp079H1GradientForce hL (K r))
    (ht0 : (edp079P4TimeMollifier n).rOut ≤ t)
    (htT : t + (edp079P4TimeMollifier n).rOut ≤ T) :
    ∃ F : ℝ → ℝ, Continuous F ∧ AbsolutelyContinuousOnInterval F 0 L ∧
      F =ᵐ[edp079P4SpaceMeasure L]
        (((edp079P4TimeMollifier n).normed volume
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W) t :
          Lp ℝ 2 (edp079P4SpaceMeasure L)) ∧
      ∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L →
        HasDerivAt F
          ((-(((edp079P4TimeMollifier n).normed volume
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
              (Set.Icc (0 : ℝ) T).indicator K) t)) x) x := by
  have heq := edp079P4_interior_mollification_of_L2_spatial_lift
    (edp079H1GradientForce hL) K W n hK hWK ht0 htT
  simpa only [heq] using edp079H1_gradientForce_spatial_representative hL
    (((edp079P4TimeMollifier n).normed volume
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (Set.Icc (0 : ℝ) T).indicator K) t)

#print axioms edp079P4_interior_mollified_curvature_spatial_representative

set_option synthInstance.maxHeartbeats 200000 in
/-- The weak curvature gradient admits a single `L²` lift whose
mollification converges strongly and represents the mollified curvature
on every interior time window. -/
theorem edp079P4_mollified_curvature_gradient_pivot_lift
    {L T : ℝ} (hL : 0 < L)
    (w k : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hgradient : ∀ φ φx, EDP079P3SpatialTestPair T L φ φx →
      (∀ t ∈ Set.Icc (0 : ℝ) T, φ (t,0) = 0) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, φ (t,L) = 0) →
      (∫ z, k z * φ z ∂edp079P3SpacetimeMeasure T L) =
        -(∫ z, w z * φx z ∂edp079P3SpacetimeMeasure T L))
    (P : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L)) (hP : Continuous P)
    (W : ℝ → edp079H1GradientCompletion hL)
    (hWP : ∀ᵐ t ∂edp079P4SpaceMeasure T, edp079H1GradientToValue hL (W t) = P t)
    (hWslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ hwt : MemLp (fun x => w (t,x)) 2 (edp079P4SpaceMeasure L),
        (W t : Lp ℝ 2 (edp079P4SpaceMeasure L)) = hwt.toLp _) :
    ∃ K : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L),
      MemLp K 2 (edp079P4SpaceMeasure T) ∧
      (∀ᵐ t ∂edp079P4SpaceMeasure T,
        ∃ hkt : MemLp (fun x => k (t,x)) 2 (edp079P4SpaceMeasure L),
          K t = -hkt.toLp _) ∧
      Tendsto (fun n => eLpNorm
        (((edp079P4TimeMollifier n).normed volume
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            (Set.Icc (0 : ℝ) T).indicator K) - K)
        2 (edp079P4SpaceMeasure T)) atTop (𝓝 0) ∧
      ∀ n t, (edp079P4TimeMollifier n).rOut ≤ t →
        t + (edp079P4TimeMollifier n).rOut ≤ T →
        ((edp079P4TimeMollifier n).normed volume
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W) t =
          edp079H1GradientForce hL
            (((edp079P4TimeMollifier n).normed volume
              ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
                (Set.Icc (0 : ℝ) T).indicator K) t) := by
  obtain ⟨K, hK, hWK, hKslice⟩ :=
    edp079P4_curvature_gradient_pivot_lift hL w k hgradient P hP W hWP hWslice
  refine ⟨K, hK, hKslice,
    edp079P4_L2_lift_temporal_mollification_strong_on_interval K hK, ?_⟩
  intro n t ht0 htT
  exact edp079P4_interior_mollification_of_L2_spatial_lift
    (edp079H1GradientForce hL) K W n hK hWK ht0 htT

#print axioms edp079P4_mollified_curvature_gradient_pivot_lift

/-- Curvature convergence controls the reconstructed slope uniformly in
space, without invoking stronger time regularity. -/
theorem edp079P4_curvature_slope_uniform_bound {L : ℝ} (hL : 0 < L)
    (z y : edp079H02CurvatureCompletion hL) :
    ‖edp079SpectralSlopeBounded (ε := 1) hL (edp079P4_curvature_phase hL z) -
      edp079SpectralSlopeBounded (ε := 1) hL (edp079P4_curvature_phase hL y)‖ ≤
      Real.sqrt L * ‖z - y‖ := by
  have hnorm : ‖edp079P4_curvature_phase hL z - edp079P4_curvature_phase hL y‖ =
      ‖z - y‖ := by
    unfold edp079P4_curvature_phase
    rw [← map_sub, LinearIsometryEquiv.norm_map, ← WithLp.toLp_sub]
    simp only [Prod.mk_sub_mk, sub_zero, WithLp.norm_toLp_fst]
  have h := edp079_spectral_slope_bounded_difference_le (ε := 1) hL
    (edp079P4_curvature_phase hL z) (edp079P4_curvature_phase hL y)
  simpa only [Real.sqrt_one, inv_one, mul_one, hnorm] using h

#print axioms edp079P4_curvature_slope_uniform_bound

/-- The canonical bounded slope has the clamped traces and is an
absolutely continuous primitive of the completed curvature. -/
theorem edp079P4_canonical_slope_spatial_properties
    {L : ℝ} (hL : 0 < L) (z : edp079H02CurvatureCompletion hL) :
    let p : ℝ → ℝ :=
      edp079SpectralSlopeBounded (ε := 1) hL (edp079P4_curvature_phase hL z)
    AbsolutelyContinuousOnInterval p 0 L ∧ p 0 = 0 ∧ p L = 0 ∧
      ∀ᵐ x ∂edp079P4SpaceMeasure L,
        HasDerivAt p ((z : Lp ℝ 2 (edp079P4SpaceMeasure L)) x) x := by
  let p : ℝ → ℝ :=
    edp079SpectralSlopeBounded (ε := 1) hL (edp079P4_curvature_phase hL z)
  obtain ⟨v, hvc, hvac, hv0, hvL, hv, hvder⟩ :=
    edp079P4_clamped_slope_spatial_representative hL z
  have hpLp : p =ᵐ[edp079P4SpaceMeasure L]
      edp079H02CurvatureCompletionToSlopeLp hL z := by
    have h := edp079_spectral_slope_bounded_ae (ε := 1) hL
      (edp079P4_curvature_phase hL z)
    rw [edp079P4_curvature_phase_curvature] at h
    filter_upwards [h] with x hx
    exact hx.symm
  have heq : Set.EqOn p v (Set.Icc (0 : ℝ) L) :=
    Measure.eqOn_Icc_of_ae_eq (μ := volume) (ne_of_lt hL)
      (hpLp.trans hv.symm)
      (edp079SpectralSlopeBounded (ε := 1) hL
        (edp079P4_curvature_phase hL z)).continuous.continuousOn hvc.continuousOn
  refine ⟨hvac.congr (by simpa only [Set.uIcc_of_le hL.le] using heq.symm),
    (heq ⟨le_rfl, hL.le⟩).trans hv0,
    (heq ⟨hL.le, le_rfl⟩).trans hvL, ?_⟩
  have hinterior : ∀ᵐ x ∂edp079P4SpaceMeasure L, x ∈ Set.Ioo (0 : ℝ) L := by
    change ∀ᵐ x ∂volume.restrict (Set.Icc (0 : ℝ) L), x ∈ Set.Ioo (0 : ℝ) L
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hinterior, ae_restrict_of_ae hvder] with x hx hd
  have hlocal : p =ᶠ[𝓝 x] v := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact heq (Set.Ioo_subset_Icc_self hy)
  exact (hd (Set.Ioo_subset_Icc_self hx)).congr_of_eventuallyEq hlocal

#print axioms edp079P4_canonical_slope_spatial_properties

/-- A continuous clamped curvature trajectory has a jointly measurable
space-time representative, obtained by differentiating its canonical
continuous slope in space. -/
theorem edp079P4_continuous_curvature_joint_representative
    {L : ℝ} (hL : 0 < L)
    (Z : ℝ → edp079H02CurvatureCompletion hL) (hZ : Continuous Z) :
    ∃ w : ℝ × ℝ → ℝ, Measurable w ∧
      ∀ t, w ∘ Prod.mk t =ᵐ[edp079P4SpaceMeasure L]
        (Z t : Lp ℝ 2 (edp079P4SpaceMeasure L)) := by
  let S : edp079H02CurvatureCompletion hL → BoundedContinuousFunction ℝ ℝ := fun z =>
    edp079SpectralSlopeBounded (ε := 1) hL (edp079P4_curvature_phase hL z)
  have hS : Continuous S := by
    apply (show LipschitzWith ⟨Real.sqrt L, Real.sqrt_nonneg L⟩ S from ?_).continuous
    apply LipschitzWith.of_dist_le_mul
    intro z y
    rw [dist_eq_norm, dist_eq_norm]
    change ‖S z - S y‖ ≤ Real.sqrt L * ‖z - y‖
    simpa only [S] using
      edp079P4_curvature_slope_uniform_bound hL z y
  let p : ℝ → ℝ → ℝ := fun t x => S (Z t) x
  have hp : Continuous (Function.uncurry p) := by
    exact continuous_eval.comp ((hS.comp hZ).comp continuous_fst |>.prodMk continuous_snd)
  refine ⟨fun z => deriv (p z.1) z.2, measurable_deriv_with_param hp, ?_⟩
  intro t
  obtain ⟨v, hvc, _, _, _, hv, hvder⟩ :=
    edp079P4_clamped_slope_spatial_representative hL (Z t)
  have hpLp : (p t) =ᵐ[edp079P4SpaceMeasure L]
      edp079H02CurvatureCompletionToSlopeLp hL (Z t) := by
    have h := edp079_spectral_slope_bounded_ae (ε := 1) hL
      (edp079P4_curvature_phase hL (Z t))
    rw [edp079P4_curvature_phase_curvature] at h
    filter_upwards [h] with x hx
    exact hx.symm
  have heq : Set.EqOn (p t) v (Set.Icc (0 : ℝ) L) :=
    Measure.eqOn_Icc_of_ae_eq (μ := volume) (ne_of_lt hL)
      (hpLp.trans hv.symm) (S (Z t)).continuous.continuousOn hvc.continuousOn
  have hinterior : ∀ᵐ x ∂edp079P4SpaceMeasure L, x ∈ Set.Ioo (0 : ℝ) L := by
    change ∀ᵐ x ∂volume.restrict (Set.Icc (0 : ℝ) L), x ∈ Set.Ioo (0 : ℝ) L
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hinterior, ae_restrict_of_ae hvder] with x hx hd
  have hlocal : p t =ᶠ[𝓝 x] v := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact heq (Set.Ioo_subset_Icc_self hy)
  exact ((hd (Set.Ioo_subset_Icc_self hx)).congr_of_eventuallyEq hlocal).deriv

#print axioms edp079P4_continuous_curvature_joint_representative

/-- The jointly measurable curvature representative is square-integrable
on every bounded time interval. -/
theorem edp079P4_continuous_curvature_spacetime_representative
    {L T : ℝ} (hL : 0 < L)
    (Z : ℝ → edp079H02CurvatureCompletion hL) (hZ : Continuous Z) :
    ∃ w : ℝ × ℝ → ℝ, Measurable w ∧
      MemLp w 2 (edp079P3SpacetimeMeasure T L) ∧
      ∀ t, w ∘ Prod.mk t =ᵐ[edp079P4SpaceMeasure L]
        (Z t : Lp ℝ 2 (edp079P4SpaceMeasure L)) := by
  obtain ⟨w, hw, hslice⟩ :=
    edp079P4_continuous_curvature_joint_representative hL Z hZ
  let F : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L) := fun t => Z t
  have hFc : Continuous F := continuous_subtype_val.comp hZ
  have hFn : MemLp (fun t => ‖F t‖) 2 (edp079P4SpaceMeasure T) :=
    edp079P4_interval_memLp hFc.norm.continuousOn 2
  have hF : MemLp F 2 (edp079P4SpaceMeasure T) :=
    (memLp_norm_iff hFc.aestronglyMeasurable).1 hFn
  have hs : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => w (t, x)) 2 (edp079P4SpaceMeasure L),
        F t = ht.toLp _ := by
    filter_upwards [] with t
    have ht : MemLp (fun x => w (t, x)) 2 (edp079P4SpaceMeasure L) :=
      (Lp.memLp (F t)).ae_eq (hslice t).symm
    refine ⟨ht, ?_⟩
    apply Lp.ext
    exact (ht.coeFn_toLp.trans (hslice t)).symm
  exact ⟨w, hw, edp079P4_spacetime_memLp_of_bochnerslices w F
    hw.aestronglyMeasurable hF hs, hslice⟩

#print axioms edp079P4_continuous_curvature_spacetime_representative

/-- A primitive of a spatial `L²` class, extended by zero before
integration outside the physical interval. -/
noncomputable def edp079P4_spatialLpPrimitive {L : ℝ}
    (u : Lp ℝ 2 (edp079P4SpaceMeasure L)) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, (Set.Icc (0 : ℝ) L).indicator u y

theorem edp079P4_spatialLpPrimitive_joint_continuous {L : ℝ} (hL : 0 < L) :
    Continuous (fun z : Lp ℝ 2 (edp079P4SpaceMeasure L) × ℝ =>
      edp079P4_spatialLpPrimitive z.1 z.2) := by
  let C := ‖edp079H1ConstantLp L‖
  have hint (u : Lp ℝ 2 (edp079P4SpaceMeasure L)) :
      Integrable ((Set.Icc (0 : ℝ) L).indicator u) volume := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Icc
    exact (Lp.memLp u).integrable (by norm_num)
  have hnorm (u : Lp ℝ 2 (edp079P4SpaceMeasure L)) :
      (∫ x, ‖(Set.Icc (0 : ℝ) L).indicator u x‖) ≤ ‖u‖ * C := by
    have hfun : (fun x => ‖(Set.Icc (0 : ℝ) L).indicator u x‖) =
        (Set.Icc (0 : ℝ) L).indicator (fun x => ‖u x‖) := by
      funext x
      by_cases hx : x ∈ Set.Icc (0 : ℝ) L <;> simp [hx]
    rw [hfun, integral_indicator measurableSet_Icc]
    change (∫ x, ‖u x‖ ∂edp079P4SpaceMeasure L) ≤ ‖u‖ * C
    have hpair := edp079H02_Lp_inner_eq_intervalIntegral hL
      (Lp.memLp u).norm
        (edp079P4_interval_memLp (L := L) (b := fun _ => (1 : ℝ)) continuousOn_const 2)
    rw [intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc] at hpair
    simp only [mul_one] at hpair
    have hbound := norm_inner_le_norm (𝕜 := ℝ) ((Lp.memLp u).norm.toLp (fun x => ‖u x‖))
      (edp079H1ConstantLp L)
    have hn : ‖((Lp.memLp u).norm).toLp (fun x => ‖u x‖)‖ = ‖u‖ := by
      have hu := Lp.norm_toLp (u : ℝ → ℝ) (Lp.memLp u)
      rw [Lp.toLp_coeFn] at hu
      rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable u)]
      exact hu.symm
    rw [hn] at hbound
    have hp : (∫ x, ‖u x‖ ∂edp079P4SpaceMeasure L) =
        ⟪((Lp.memLp u).norm).toLp (fun x => ‖u x‖), edp079H1ConstantLp L⟫_ℝ := by
      simpa only [edp079P4SpaceMeasure, edp079H1ConstantLp] using hpair.symm
    rw [hp]
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, C] using hbound)
  have hdiff (u v : Lp ℝ 2 (edp079P4SpaceMeasure L)) (x : ℝ) :
      edp079P4_spatialLpPrimitive u x - edp079P4_spatialLpPrimitive v x =
        edp079P4_spatialLpPrimitive (u - v) x := by
    unfold edp079P4_spatialLpPrimitive
    rw [← intervalIntegral.integral_sub (hint u).intervalIntegrable
      (hint v).intervalIntegrable]
    apply intervalIntegral.integral_congr_ae
    have h := (ae_eq_restrict_iff_indicator_ae_eq measurableSet_Icc).1 (Lp.coeFn_sub u v)
    filter_upwards [h] with y hy _
    by_cases hmem : y ∈ Set.Icc (0 : ℝ) L
    · simpa [hmem] using hy.symm
    · simp [hmem]
  apply continuous_prod_of_continuous_lipschitzWith _ ⟨C, norm_nonneg _⟩
  · intro u
    exact intervalIntegral.continuous_primitive
      (fun _ _ => (hint u).intervalIntegrable) 0
  · intro x
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [Real.dist_eq, dist_eq_norm, hdiff]
    change ‖edp079P4_spatialLpPrimitive (u - v) x‖ ≤ C * ‖u - v‖
    calc
      _ ≤ ∫ y in Set.uIoc (0 : ℝ) x,
          ‖(Set.Icc (0 : ℝ) L).indicator (u - v) y‖ :=
        intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ ≤ ∫ y, ‖(Set.Icc (0 : ℝ) L).indicator (u - v) y‖ :=
        setIntegral_le_integral (hint (u - v)).norm (ae_of_all _ fun _ => norm_nonneg _)
      _ ≤ C * ‖u - v‖ := by simpa only [mul_comm] using hnorm (u - v)

#print axioms edp079P4_spatialLpPrimitive_joint_continuous

/-- The unique primitive with the same spatial mean as `u`. -/
noncomputable def edp079P4_spatialLpRepresentative {L : ℝ}
    (u v : Lp ℝ 2 (edp079P4SpaceMeasure L)) (x : ℝ) : ℝ :=
  (⟪u, edp079H1ConstantLp L⟫_ℝ -
    ∫ y in (0 : ℝ)..L, edp079P4_spatialLpPrimitive v y) / L +
      edp079P4_spatialLpPrimitive v x

theorem edp079P4_spatialLpRepresentative_joint_continuous {L : ℝ}
    (hL : 0 < L) {α : Type*} [TopologicalSpace α]
    (F G : α → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hF : Continuous F) (hG : Continuous G) :
    Continuous (fun z : α × ℝ => edp079P4_spatialLpRepresentative
      (F z.1) (G z.1) z.2) := by
  have hP : Continuous (fun z : α × ℝ => edp079P4_spatialLpPrimitive (G z.1) z.2) :=
    (edp079P4_spatialLpPrimitive_joint_continuous hL).comp
      ((hG.comp continuous_fst).prodMk continuous_snd)
  have hmean : Continuous (fun t => ∫ y in (0 : ℝ)..L,
      edp079P4_spatialLpPrimitive (G t) y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hP 0 L
  exact (((hF.inner continuous_const).sub hmean).div_const L).comp continuous_fst |>.add hP

#print axioms edp079P4_spatialLpRepresentative_joint_continuous

/-- The mean-normalized primitive represents the original class whenever
the second class is its distributional derivative. -/
theorem edp079P4_spatialLpRepresentative_spec {L : ℝ} (hL : 0 < L)
    (u g : Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hweak : EDP079DistributionalDerivative u g) :
    AbsolutelyContinuousOnInterval (edp079P4_spatialLpRepresentative u g) 0 L ∧
      edp079P4_spatialLpRepresentative u g =ᵐ[edp079P4SpaceMeasure L] u ∧
      ∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L →
        HasDerivAt (edp079P4_spatialLpRepresentative u g) (g x) x := by
  let P := edp079P4_spatialLpPrimitive g
  let G := (Set.Icc (0 : ℝ) L).indicator g
  have hG : Integrable G volume := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Icc
    exact (Lp.memLp g).integrable (by norm_num)
  have hPc : Continuous P := intervalIntegral.continuous_primitive
    (fun _ _ => hG.intervalIntegrable) 0
  have hPac : AbsolutelyContinuousOnInterval P 0 L := by
    exact hG.intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral
      (c := 0) (by simp [hL.le])
  have hPder : ∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L → HasDerivAt P (g x) x := by
    filter_upwards [hG.intervalIntegrable.ae_hasDerivAt_integral] with x hx hmem
    have hxI : x ∈ Set.uIcc (0 : ℝ) L := by
      simpa only [Set.uIcc_of_le hL.le] using hmem
    have hd := hx hxI 0 (by simp [hL.le])
    change HasDerivAt (fun x => ∫ y in (0 : ℝ)..x, G y) (g x) x
    simpa only [G, Set.indicator_of_mem hmem] using hd
  obtain ⟨v, hvc, hvac, hveq, hvder⟩ :=
    edp079P9_Lp_distributional_derivative_representative hL u g hweak
  have hpoint (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) L) :
      v x = v 0 + P x := by
    have hsub : Set.uIcc (0 : ℝ) x ⊆ Set.uIcc (0 : ℝ) L := by
      rw [Set.uIcc_of_le hx.1, Set.uIcc_of_le hL.le]
      exact Set.Icc_subset_Icc_right hx.2
    have hvFTC := (hvac.mono hsub).integral_deriv_eq_sub
    have hpFTC := (hPac.mono hsub).integral_deriv_eq_sub
    have heq : (∫ y in (0 : ℝ)..x, deriv v y) =
        ∫ y in (0 : ℝ)..x, deriv P y := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hvder, hPder] with y hv hp hy
      have hy' : y ∈ Set.Icc (0 : ℝ) L := by
        simpa only [Set.uIcc_of_le hL.le] using hsub (Set.uIoc_subset_uIcc hy)
      exact (hv hy').deriv.trans (hp hy').deriv.symm
    have hP0 : P 0 = 0 := by simp [P, edp079P4_spatialLpPrimitive]
    rw [heq] at hvFTC
    linarith
  have hvmean : (∫ x in (0 : ℝ)..L, v x) = ⟪u, edp079H1ConstantLp L⟫_ℝ := by
    rw [L2.inner_def, intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    filter_upwards [hveq,
      (edp079P4_interval_memLp (L := L) (b := fun _ => (1 : ℝ))
        continuousOn_const 2).coeFn_toLp] with x hv hc
    change edp079H1ConstantLp L x = 1 at hc
    simp only [Real.inner_apply, hc, mul_one]
    exact hv
  have hvmean' : (∫ x in (0 : ℝ)..L, v x) =
      L * v 0 + ∫ x in (0 : ℝ)..L, P x := by
    have heq : (∫ x in (0 : ℝ)..L, v x) =
        ∫ x in (0 : ℝ)..L, (v 0 + P x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      exact hpoint x (by simpa only [Set.uIcc_of_le hL.le] using hx)
    rw [heq, intervalIntegral.integral_add intervalIntegrable_const
      (hPc.intervalIntegrable 0 L), intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
  have hconstant :
      (⟪u, edp079H1ConstantLp L⟫_ℝ - ∫ y in (0 : ℝ)..L, P y) / L = v 0 := by
    apply (div_eq_iff (ne_of_gt hL)).2
    linarith
  have hrep : Set.EqOn (edp079P4_spatialLpRepresentative u g) v
      (Set.Icc (0 : ℝ) L) := by
    intro x hx
    change (⟪u, edp079H1ConstantLp L⟫_ℝ - ∫ y in (0 : ℝ)..L, P y) / L + P x = v x
    rw [hconstant, hpoint x hx]
  refine ⟨?_, ?_, ?_⟩
  · change AbsolutelyContinuousOnInterval (fun x =>
      (⟪u, edp079H1ConstantLp L⟫_ℝ - ∫ y in (0 : ℝ)..L, P y) / L + P x) 0 L
    exact ((LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval).add hPac
  · filter_upwards [ae_restrict_mem measurableSet_Icc, hveq] with x hx hv
    exact (hrep hx).trans hv
  · filter_upwards [hPder] with x hx hmem
    exact (hx hmem).const_add _

#print axioms edp079P4_spatialLpRepresentative_spec

/-- Mean-normalized weak spatial representatives can be selected jointly
measurably, even when their time dependence is only Bochner measurable. -/
theorem edp079P4_spatialLpRepresentative_spacetime_measurable
    {L T : ℝ} (hL : 0 < L)
    (F G : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hF : AEStronglyMeasurable F (edp079P4SpaceMeasure T))
    (hG : AEStronglyMeasurable G (edp079P4SpaceMeasure T)) :
    AEStronglyMeasurable (fun z : ℝ × ℝ =>
      edp079P4_spatialLpRepresentative (F z.1) (G z.1) z.2)
      (edp079P3SpacetimeMeasure T L) := by
  have hc := edp079P4_spatialLpRepresentative_joint_continuous hL
    (fun p : Lp ℝ 2 (edp079P4SpaceMeasure L) × Lp ℝ 2 (edp079P4SpaceMeasure L) => p.1)
    (fun p : Lp ℝ 2 (edp079P4SpaceMeasure L) × Lp ℝ 2 (edp079P4SpaceMeasure L) => p.2)
    continuous_fst continuous_snd
  have hm : AEStronglyMeasurable
      (fun z : ℝ × ℝ => ((F z.1, G z.1), z.2))
      (edp079P3SpacetimeMeasure T L) := by
    change AEStronglyMeasurable (fun z : ℝ × ℝ => ((F z.1, G z.1), z.2))
      ((edp079P4SpaceMeasure T).prod (edp079P4SpaceMeasure L))
    exact (hF.comp_fst.prodMk hG.comp_fst).prodMk continuous_snd.aestronglyMeasurable
  exact hc.comp_aestronglyMeasurable hm

#print axioms edp079P4_spatialLpRepresentative_spacetime_measurable

/-- A Bochner-measurable weak derivative admits a jointly measurable
representative whose spatial slices have that derivative. -/
theorem edp079P4_joint_weak_spatial_representative
    {L T : ℝ} (hL : 0 < L)
    (F G : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hF : AEStronglyMeasurable F (edp079P4SpaceMeasure T))
    (hG : AEStronglyMeasurable G (edp079P4SpaceMeasure T))
    (hweak : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      EDP079DistributionalDerivative (F t) (G t)) :
    ∃ f : ℝ × ℝ → ℝ,
      AEStronglyMeasurable f (edp079P3SpacetimeMeasure T L) ∧
      ∀ᵐ t ∂edp079P4SpaceMeasure T,
        AbsolutelyContinuousOnInterval (fun x => f (t, x)) 0 L ∧
        (fun x => f (t, x)) =ᵐ[edp079P4SpaceMeasure L] F t ∧
        ∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L →
          HasDerivAt (fun x => f (t, x)) (G t x) x := by
  refine ⟨fun z => edp079P4_spatialLpRepresentative (F z.1) (G z.1) z.2,
    edp079P4_spatialLpRepresentative_spacetime_measurable hL F G hF hG, ?_⟩
  filter_upwards [hweak] with t ht
  exact edp079P4_spatialLpRepresentative_spec hL (F t) (G t) ht

#print axioms edp079P4_joint_weak_spatial_representative

/-- In the Kelvin--Voigt gradient pivot, the joint curvature representative
has weak spatial derivative given by the negative pivot lift. -/
theorem edp079P4_joint_curvature_gradient_representative
    {L T : ℝ} (hL : 0 < L)
    (F K : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hF : AEStronglyMeasurable F (edp079P4SpaceMeasure T))
    (hK : AEStronglyMeasurable K (edp079P4SpaceMeasure T))
    (hrel : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      F t = (edp079H1GradientForce hL (K t) :
        Lp ℝ 2 (edp079P4SpaceMeasure L))) :
    ∃ w : ℝ × ℝ → ℝ,
      AEStronglyMeasurable w (edp079P3SpacetimeMeasure T L) ∧
      ∀ᵐ t ∂edp079P4SpaceMeasure T,
        AbsolutelyContinuousOnInterval (fun x => w (t, x)) 0 L ∧
        (fun x => w (t, x)) =ᵐ[edp079P4SpaceMeasure L] F t ∧
        ∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L →
          HasDerivAt (fun x => w (t, x)) ((-K t) x) x := by
  apply edp079P4_joint_weak_spatial_representative hL F (fun t => -K t) hF hK.neg
  filter_upwards [hrel] with t ht
  rw [ht]
  exact edp079H1_gradientForce_distributional_derivative hL (K t)

#print axioms edp079P4_joint_curvature_gradient_representative

/-- The spatial derivative of the canonical joint representative
represents the prescribed weak gradient on almost every time slice. -/
theorem edp079P4_joint_weak_representative_gradient_slices
    {L T : ℝ} (hL : 0 < L)
    (F G : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hweak : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      EDP079DistributionalDerivative (F t) (G t)) :
    ∀ᵐ t ∂edp079P4SpaceMeasure T,
      (deriv (edp079P4_spatialLpRepresentative (F t) (G t)))
        =ᵐ[edp079P4SpaceMeasure L] G t := by
  filter_upwards [hweak] with t ht
  have hder := (edp079P4_spatialLpRepresentative_spec hL (F t) (G t) ht).2.2
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).2 hder] with x hx
  exact hx.deriv

#print axioms edp079P4_joint_weak_representative_gradient_slices

/-- A continuous spatial family differentiated in space remains jointly
measurable after an almost-everywhere strongly measurable time change. -/
theorem edp079P4_deriv_measurable_after_time_change
    {E : Type*} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {L T : ℝ} (P : E → ℝ → ℝ) (hP : Continuous (Function.uncurry P))
    (H : ℝ → E) (hH : AEStronglyMeasurable H (edp079P4SpaceMeasure T)) :
    AEStronglyMeasurable (fun z : ℝ × ℝ => deriv (P (H z.1)) z.2)
      (edp079P3SpacetimeMeasure T L) := by
  have hd : Measurable (fun z : E × ℝ => deriv (P z.1) z.2) :=
    measurable_deriv_with_param hP
  have hm : AEMeasurable (fun z : ℝ × ℝ => H z.1)
      (edp079P3SpacetimeMeasure T L) := by
    change AEMeasurable (fun z : ℝ × ℝ => H z.1)
      ((edp079P4SpaceMeasure T).prod (edp079P4SpaceMeasure L))
    exact hH.comp_fst.aemeasurable
  have hmap : AEMeasurable (fun z : ℝ × ℝ => (H z.1, z.2))
      (edp079P3SpacetimeMeasure T L) :=
    hm.prodMk measurable_snd.aemeasurable
  exact hd.aestronglyMeasurable.comp_aemeasurable hmap

#print axioms edp079P4_deriv_measurable_after_time_change

/-- For Bochner-measurable time-dependent classes, the spatial derivative
of the canonical representative is jointly measurable. -/
theorem edp079P4_spatialLpRepresentative_deriv_spacetime_measurable
    {L T : ℝ} (hL : 0 < L)
    (F G : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hF : AEStronglyMeasurable F (edp079P4SpaceMeasure T))
    (hG : AEStronglyMeasurable G (edp079P4SpaceMeasure T)) :
    AEStronglyMeasurable (fun z : ℝ × ℝ =>
      deriv (edp079P4_spatialLpRepresentative (F z.1) (G z.1)) z.2)
      (edp079P3SpacetimeMeasure T L) := by
  let E : Type := ↥(Lp ℝ 2 (edp079P4SpaceMeasure L)) ×
    ↥(Lp ℝ 2 (edp079P4SpaceMeasure L))
  let P : E → ℝ → ℝ := fun p x => edp079P4_spatialLpRepresentative p.1 p.2 x
  have hP : Continuous (Function.uncurry P) :=
    edp079P4_spatialLpRepresentative_joint_continuous hL Prod.fst Prod.snd
      continuous_fst continuous_snd
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  exact edp079P4_deriv_measurable_after_time_change P hP
    (fun t => (F t, G t)) (hF.prodMk hG)

#print axioms edp079P4_spatialLpRepresentative_deriv_spacetime_measurable

/-- The spatial derivative of a difference of canonical representatives is
jointly measurable, including for weakly regular time dependence. -/
theorem edp079P4_spatialLpRepresentative_sub_deriv_spacetime_measurable
    {L T : ℝ} (hL : 0 < L)
    (F G F' G' : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hF : AEStronglyMeasurable F (edp079P4SpaceMeasure T))
    (hG : AEStronglyMeasurable G (edp079P4SpaceMeasure T))
    (hF' : AEStronglyMeasurable F' (edp079P4SpaceMeasure T))
    (hG' : AEStronglyMeasurable G' (edp079P4SpaceMeasure T)) :
    AEStronglyMeasurable (fun z : ℝ × ℝ =>
      deriv (fun x =>
        edp079P4_spatialLpRepresentative (F z.1) (G z.1) x -
        edp079P4_spatialLpRepresentative (F' z.1) (G' z.1) x) z.2)
      (edp079P3SpacetimeMeasure T L) := by
  let E₁ : Type := ↥(Lp ℝ 2 (edp079P4SpaceMeasure L)) ×
    ↥(Lp ℝ 2 (edp079P4SpaceMeasure L))
  let E : Type := E₁ × E₁
  let P : E → ℝ → ℝ := fun q x =>
    edp079P4_spatialLpRepresentative q.1.1 q.1.2 x -
    edp079P4_spatialLpRepresentative q.2.1 q.2.2 x
  have hrep : Continuous (fun z : E₁ × ℝ =>
      edp079P4_spatialLpRepresentative z.1.1 z.1.2 z.2) :=
    edp079P4_spatialLpRepresentative_joint_continuous hL Prod.fst Prod.snd
      continuous_fst continuous_snd
  have hP : Continuous (Function.uncurry P) :=
    (hrep.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).sub
      (hrep.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  exact edp079P4_deriv_measurable_after_time_change P hP
    (fun t => ((F t, G t), (F' t, G' t))) ((hF.prodMk hG).prodMk (hF'.prodMk hG'))

#print axioms edp079P4_spatialLpRepresentative_sub_deriv_spacetime_measurable

/-- Jointly measurable functions equal on almost every spatial slice are
equal almost everywhere on space-time. -/
theorem edp079P4_ae_eq_of_ae_spatial_slices
    {L T : ℝ} (f g : ℝ × ℝ → ℝ)
    (hf : AEStronglyMeasurable f (edp079P3SpacetimeMeasure T L))
    (hg : AEStronglyMeasurable g (edp079P3SpacetimeMeasure T L))
    (hs : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      (fun x => f (t, x)) =ᵐ[edp079P4SpaceMeasure L] fun x => g (t, x)) :
    f =ᵐ[edp079P3SpacetimeMeasure T L] g := by
  have hf' := hf.ae_eq_mk
  have hg' := hg.ae_eq_mk
  have hfs := Measure.ae_ae_of_ae_prod hf'
  have hgs := Measure.ae_ae_of_ae_prod hg'
  have hm : MeasurableSet {z | hf.mk f z = hg.mk g z} :=
    hf.stronglyMeasurable_mk.measurableSet_eq_fun hg.stronglyMeasurable_mk
  have heq : ∀ᵐ z ∂edp079P3SpacetimeMeasure T L, hf.mk f z = hg.mk g z := by
    apply (Measure.ae_prod_iff_ae_ae hm).2
    filter_upwards [hs, hfs, hgs] with t ht hft hgt
    filter_upwards [ht, hft, hgt] with x hx hfx hgx
    exact hfx.symm.trans (hx.trans hgx)
  filter_upwards [hf', hg', heq] with z hfz hgz hz
  exact hfz.trans (hz.trans hgz.symm)

#print axioms edp079P4_ae_eq_of_ae_spatial_slices

/-- Differentiation commutes almost everywhere with the difference of two
canonical weak spatial representatives. -/
theorem edp079P4_joint_representative_deriv_sub_ae
    {L T : ℝ} (hL : 0 < L)
    (F G F' G' : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hF : AEStronglyMeasurable F (edp079P4SpaceMeasure T))
    (hG : AEStronglyMeasurable G (edp079P4SpaceMeasure T))
    (hF' : AEStronglyMeasurable F' (edp079P4SpaceMeasure T))
    (hG' : AEStronglyMeasurable G' (edp079P4SpaceMeasure T))
    (hweak : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      EDP079DistributionalDerivative (F t) (G t))
    (hweak' : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      EDP079DistributionalDerivative (F' t) (G' t)) :
    (fun z : ℝ × ℝ => deriv (fun x =>
      edp079P4_spatialLpRepresentative (F z.1) (G z.1) x -
      edp079P4_spatialLpRepresentative (F' z.1) (G' z.1) x) z.2)
    =ᵐ[edp079P3SpacetimeMeasure T L]
    (fun z : ℝ × ℝ =>
      deriv (edp079P4_spatialLpRepresentative (F z.1) (G z.1)) z.2 -
      deriv (edp079P4_spatialLpRepresentative (F' z.1) (G' z.1)) z.2) := by
  apply edp079P4_ae_eq_of_ae_spatial_slices
  · exact edp079P4_spatialLpRepresentative_sub_deriv_spacetime_measurable
      hL F G F' G' hF hG hF' hG'
  · exact (edp079P4_spatialLpRepresentative_deriv_spacetime_measurable hL F G hF hG).sub
      (edp079P4_spatialLpRepresentative_deriv_spacetime_measurable hL F' G' hF' hG')
  · filter_upwards [hweak, hweak'] with t ht ht'
    have hd := (edp079P4_spatialLpRepresentative_spec hL (F t) (G t) ht).2.2
    have hd' := (edp079P4_spatialLpRepresentative_spec hL (F' t) (G' t) ht').2.2
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).2 hd,
      (ae_restrict_iff' measurableSet_Icc).2 hd'] with x hx hx'
    have hs := (hx.sub hx').deriv
    rw [hx.deriv, hx'.deriv]
    exact hs

#print axioms edp079P4_joint_representative_deriv_sub_ae

/-- Under the weak derivative relation, joint representatives inherit
the Bochner `L²` norm of their spatial gradients on space-time. -/
theorem edp079P4_joint_representative_gradient_L2
    {L T : ℝ} (hL : 0 < L)
    (F G : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hF : AEStronglyMeasurable F (edp079P4SpaceMeasure T))
    (hGLp : MemLp G 2 (edp079P4SpaceMeasure T))
    (hweak : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      EDP079DistributionalDerivative (F t) (G t)) :
    ∃ hg : MemLp (fun z : ℝ × ℝ =>
        deriv (edp079P4_spatialLpRepresentative (F z.1) (G z.1)) z.2)
        2 (edp079P3SpacetimeMeasure T L),
      ‖hg.toLp _‖ ^ 2 = ‖hGLp.toLp G‖ ^ 2 := by
  let g : ℝ × ℝ → ℝ := fun z =>
    deriv (edp079P4_spatialLpRepresentative (F z.1) (G z.1)) z.2
  have hslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => g (t, x)) 2 (edp079P4SpaceMeasure L),
        G t = ht.toLp _ := by
    filter_upwards [edp079P4_joint_weak_representative_gradient_slices hL F G hweak] with t ht
    have hgt : MemLp (fun x => g (t, x)) 2 (edp079P4SpaceMeasure L) :=
      (Lp.memLp (G t)).ae_eq ht.symm
    refine ⟨hgt, ?_⟩
    apply Lp.ext
    exact (hgt.coeFn_toLp.trans ht).symm
  have hg : MemLp g 2 (edp079P3SpacetimeMeasure T L) :=
    edp079P4_spacetime_memLp_of_bochnerslices g G
      (edp079P4_spatialLpRepresentative_deriv_spacetime_measurable hL F G hF
        hGLp.aestronglyMeasurable)
      hGLp hslice
  exact ⟨hg, edp079P4_spacetime_bochnerslice_norm_sq g G hg hGLp hslice⟩

#print axioms edp079P4_joint_representative_gradient_L2

/-- Strong Bochner convergence of weak gradients transfers to the spatial
derivatives of their canonical joint representatives. -/
theorem edp079P4_joint_representative_gradients_strong
    {L T : ℝ} (hL : 0 < L)
    (F G : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (FN GN : ℕ → ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hF : AEStronglyMeasurable F (edp079P4SpaceMeasure T))
    (hFN : ∀ n, AEStronglyMeasurable (FN n) (edp079P4SpaceMeasure T))
    (hG : MemLp G 2 (edp079P4SpaceMeasure T))
    (hGN : ∀ n, MemLp (GN n) 2 (edp079P4SpaceMeasure T))
    (hweak : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      EDP079DistributionalDerivative (F t) (G t))
    (hweakN : ∀ n, ∀ᵐ t ∂edp079P4SpaceMeasure T,
      EDP079DistributionalDerivative (FN n t) (GN n t))
    (hconv : Tendsto (fun n => eLpNorm (GN n - G) 2
      (edp079P4SpaceMeasure T)) atTop (𝓝 0)) :
    EDP079P4StrongLimit (edp079P3SpacetimeMeasure T L) 2
      (fun n z => deriv (edp079P4_spatialLpRepresentative (FN n z.1) (GN n z.1)) z.2)
      (fun z => deriv (edp079P4_spatialLpRepresentative (F z.1) (G z.1)) z.2) := by
  let g : ℝ × ℝ → ℝ := fun z =>
    deriv (edp079P4_spatialLpRepresentative (F z.1) (G z.1)) z.2
  let gN : ℕ → ℝ × ℝ → ℝ := fun n z =>
    deriv (edp079P4_spatialLpRepresentative (FN n z.1) (GN n z.1)) z.2
  have hslice (f k : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
      (hw : ∀ᵐ t ∂edp079P4SpaceMeasure T,
        EDP079DistributionalDerivative (f t) (k t)) :
      ∀ᵐ t ∂edp079P4SpaceMeasure T,
        ∃ ht : MemLp (fun x =>
          deriv (edp079P4_spatialLpRepresentative (f t) (k t)) x)
          2 (edp079P4SpaceMeasure L), k t = ht.toLp _ := by
    filter_upwards [edp079P4_joint_weak_representative_gradient_slices hL f k hw] with t ht
    have hk : MemLp (deriv (edp079P4_spatialLpRepresentative (f t) (k t)))
        2 (edp079P4SpaceMeasure L) := (Lp.memLp (k t)).ae_eq ht.symm
    refine ⟨hk, ?_⟩
    apply Lp.ext
    exact (hk.coeFn_toLp.trans ht).symm
  exact edp079P4_spacetime_strong_of_bochnerslices gN g GN G
    (fun n => edp079P4_spatialLpRepresentative_deriv_spacetime_measurable hL
      (FN n) (GN n) (hFN n) (hGN n).aestronglyMeasurable)
    (edp079P4_spatialLpRepresentative_deriv_spacetime_measurable hL
      F G hF hG.aestronglyMeasurable)
    hGN hG (fun n => hslice (FN n) (GN n) (hweakN n))
    (hslice F G hweak) hconv

#print axioms edp079P4_joint_representative_gradients_strong

/-- Strong convergence of Bochner gradients supplies the space-time
integrability and uniform energy bound for the gradient differences. -/
theorem edp079P4_joint_representative_gradient_difference_bound
    {L T : ℝ} (hL : 0 < L)
    (F G : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (FN GN : ℕ → ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hF : AEStronglyMeasurable F (edp079P4SpaceMeasure T))
    (hFN : ∀ n, AEStronglyMeasurable (FN n) (edp079P4SpaceMeasure T))
    (hG : MemLp G 2 (edp079P4SpaceMeasure T))
    (hGN : ∀ n, MemLp (GN n) 2 (edp079P4SpaceMeasure T))
    (hweak : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      EDP079DistributionalDerivative (F t) (G t))
    (hweakN : ∀ n, ∀ᵐ t ∂edp079P4SpaceMeasure T,
      EDP079DistributionalDerivative (FN n t) (GN n t))
    (hconv : Tendsto (fun n => eLpNorm (GN n - G) 2
      (edp079P4SpaceMeasure T)) atTop (𝓝 0)) :
    ∃ B : ℝ, ∀ n,
      Integrable (fun z : ℝ × ℝ =>
        deriv (fun x =>
          edp079P4_spatialLpRepresentative (FN n z.1) (GN n z.1) x -
          edp079P4_spatialLpRepresentative (F z.1) (G z.1) x) z.2 ^ 2)
        (edp079P3SpacetimeMeasure T L) ∧
      (∫ z, deriv (fun x =>
        edp079P4_spatialLpRepresentative (FN n z.1) (GN n z.1) x -
        edp079P4_spatialLpRepresentative (F z.1) (G z.1) x) z.2 ^ 2
        ∂edp079P3SpacetimeMeasure T L) ≤ B := by
  let g : ℝ × ℝ → ℝ := fun z =>
    deriv (edp079P4_spatialLpRepresentative (F z.1) (G z.1)) z.2
  let gN : ℕ → ℝ × ℝ → ℝ := fun n z =>
    deriv (edp079P4_spatialLpRepresentative (FN n z.1) (GN n z.1)) z.2
  let d : ℕ → ℝ × ℝ → ℝ := fun n z =>
    deriv (fun x =>
      edp079P4_spatialLpRepresentative (FN n z.1) (GN n z.1) x -
      edp079P4_spatialLpRepresentative (F z.1) (G z.1) x) z.2
  have hs := edp079P4_joint_representative_gradients_strong hL F G FN GN
    hF hFN hG hGN hweak hweakN hconv
  have heq (n : ℕ) : d n =ᵐ[edp079P3SpacetimeMeasure T L] gN n - g :=
    edp079P4_joint_representative_deriv_sub_ae hL (FN n) (GN n) F G
      (hFN n) (hGN n).aestronglyMeasurable hF hG.aestronglyMeasurable (hweakN n) hweak
  have hd (n : ℕ) : MemLp (d n) 2 (edp079P3SpacetimeMeasure T L) :=
    ((hs.memSeq n).sub hs.memLimit).ae_eq (heq n).symm
  have ht : Tendsto (fun n => ((hs.memSeq n).sub hs.memLimit).toLp (gN n - g))
      atTop (𝓝 0) := by
    have h := hs.tendsto_toLp.sub (tendsto_const_nhds (x := hs.memLimit.toLp g))
    change Tendsto (fun n => (hs.memSeq n).toLp (gN n) - hs.memLimit.toLp g)
      atTop (𝓝 (hs.memLimit.toLp g - hs.memLimit.toLp g)) at h
    change Tendsto (fun n => (hs.memSeq n).toLp (gN n) - hs.memLimit.toLp g)
      atTop (𝓝 0)
    simpa only [sub_self] using h
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ ht)
  refine ⟨B ^ 2, fun n => ⟨(hd n).integrable_sq, ?_⟩⟩
  have hn : ‖(hd n).toLp (d n)‖ ≤ B := by
    rw [MemLp.toLp_congr (hd n) ((hs.memSeq n).sub hs.memLimit) (heq n)]
    exact hB _ ⟨n, rfl⟩
  rw [← edp079_memLp_norm_sq_integral (hd n)]
  exact pow_le_pow_left₀ (norm_nonneg _) hn 2

#print axioms edp079P4_joint_representative_gradient_difference_bound

/-- A continuous clamped curvature with a Bochner `L²` gradient has a
jointly measurable `L⁴` representative. -/
theorem edp079P4_clamped_curvature_joint_memLp_four
    {L T : ℝ} (hL : 0 < L)
    (Z : ℝ → edp079H02CurvatureCompletion hL)
    (G : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hZ : Continuous Z)
    (hG : MemLp G 2 (edp079P4SpaceMeasure T))
    (hweak : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      EDP079DistributionalDerivative
        (Z t : Lp ℝ 2 (edp079P4SpaceMeasure L)) (G t)) :
    MemLp (fun z : ℝ × ℝ =>
      edp079P4_spatialLpRepresentative
        (Z z.1 : Lp ℝ 2 (edp079P4SpaceMeasure L)) (G z.1) z.2)
      4 (edp079P3SpacetimeMeasure T L) := by
  let F : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L) := fun t => Z t
  let w : ℝ → ℝ → ℝ := fun t x => edp079P4_spatialLpRepresentative (F t) (G t) x
  let p : ℝ → ℝ → ℝ := fun t =>
    edp079SpectralSlopeBounded (ε := 1) hL (edp079P4_curvature_phase hL (Z t))
  let S : edp079H02CurvatureCompletion hL → BoundedContinuousFunction ℝ ℝ := fun z =>
    edp079SpectralSlopeBounded (ε := 1) hL (edp079P4_curvature_phase hL z)
  have hS : Continuous S := by
    apply (show LipschitzWith ⟨Real.sqrt L, Real.sqrt_nonneg L⟩ S from ?_).continuous
    apply LipschitzWith.of_dist_le_mul
    intro z y
    rw [dist_eq_norm, dist_eq_norm]
    exact edp079P4_curvature_slope_uniform_bound hL z y
  obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) T)).bddAbove_image
    ((hS.comp hZ).norm.continuousOn)
  let A := max B 0
  have hA : 0 ≤ A := le_max_right B 0
  have hbound : ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ x ∈ Set.Icc (0 : ℝ) L,
      |p t x| ≤ A := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht x _
    have hBt : ‖S (Z t)‖ ≤ B := hB ⟨t, ht, rfl⟩
    have hpx : |p t x| ≤ ‖S (Z t)‖ := by
      simpa only [Real.norm_eq_abs] using
        BoundedContinuousFunction.norm_coe_le_norm (S (Z t)) x
    exact hpx.trans (hBt.trans (le_max_left B 0))
  have hF : AEStronglyMeasurable F (edp079P4SpaceMeasure T) :=
    (continuous_subtype_val.comp hZ).aestronglyMeasurable
  have hwmeas : AEStronglyMeasurable (fun z : ℝ × ℝ => w z.1 z.2)
      (edp079P3SpacetimeMeasure T L) :=
    edp079P4_spatialLpRepresentative_spacetime_measurable hL F G hF hG.aestronglyMeasurable
  obtain ⟨hg, _⟩ := edp079P4_joint_representative_gradient_L2 hL F G hF hG hweak
  have hslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      AbsolutelyContinuousOnInterval (p t) 0 L ∧
      AbsolutelyContinuousOnInterval (w t) 0 L ∧
      (∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L → HasDerivAt (p t) (w t x) x) ∧
      p t 0 = 0 ∧ p t L = 0 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) L, |p t x| ≤ A) ∧
      MemLp (deriv (w t)) 2 (edp079P4SpaceMeasure L) := by
    filter_upwards [hweak, hbound,
      edp079P4_joint_weak_representative_gradient_slices hL F G hweak] with t ht hb hd
    have hp := edp079P4_canonical_slope_spatial_properties hL (Z t)
    have hw := edp079P4_spatialLpRepresentative_spec hL (F t) (G t) ht
    refine ⟨hp.1, hw.1, ?_, hp.2.1, hp.2.2.1, hb,
      (Lp.memLp (G t)).ae_eq hd.symm⟩
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hp.2.2.2,
      (ae_restrict_iff' measurableSet_Icc).1 hw.2.1] with x hp' hw' hx
    change HasDerivAt (p t) (edp079P4_spatialLpRepresentative (F t) (G t) x) x
    rw [hw' hx]
    exact hp' hx
  exact edp079P4_spacetime_curvature_memLp_four_of_ac hL.le hA p w hwmeas
    hg.integrable_sq hslice

#print axioms edp079P4_clamped_curvature_joint_memLp_four

/-- Uniform convergence of canonical clamped slopes and strong Bochner
convergence of curvature gradients imply strong space-time `L⁴` convergence
of the canonical curvature representatives. -/
theorem edp079P4_clamped_curvature_joint_strong_L4
    {L T : ℝ} (hL : 0 < L)
    (Z : ℝ → edp079H02CurvatureCompletion hL)
    (ZN : ℕ → ℝ → edp079H02CurvatureCompletion hL)
    (G : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (GN : ℕ → ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (A : ℕ → ℝ) (hA : ∀ n, 0 ≤ A n) (hA0 : Tendsto A atTop (𝓝 0))
    (hZ : Continuous Z) (hZN : ∀ n, Continuous (ZN n))
    (hG : MemLp G 2 (edp079P4SpaceMeasure T))
    (hGN : ∀ n, MemLp (GN n) 2 (edp079P4SpaceMeasure T))
    (hweak : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      EDP079DistributionalDerivative
        (Z t : Lp ℝ 2 (edp079P4SpaceMeasure L)) (G t))
    (hweakN : ∀ n, ∀ᵐ t ∂edp079P4SpaceMeasure T,
      EDP079DistributionalDerivative
        (ZN n t : Lp ℝ 2 (edp079P4SpaceMeasure L)) (GN n t))
    (hconv : Tendsto (fun n => eLpNorm (GN n - G) 2
      (edp079P4SpaceMeasure T)) atTop (𝓝 0))
    (hslope : ∀ n, ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∀ x ∈ Set.Icc (0 : ℝ) L,
        |edp079SpectralSlopeBounded (ε := 1) hL
          (edp079P4_curvature_phase hL (ZN n t)) x -
         edp079SpectralSlopeBounded (ε := 1) hL
          (edp079P4_curvature_phase hL (Z t)) x| ≤ A n) :
    EDP079P4StrongLimit (edp079P3SpacetimeMeasure T L) 4
      (fun n z => edp079P4_spatialLpRepresentative
        (ZN n z.1 : Lp ℝ 2 (edp079P4SpaceMeasure L)) (GN n z.1) z.2)
      (fun z => edp079P4_spatialLpRepresentative
        (Z z.1 : Lp ℝ 2 (edp079P4SpaceMeasure L)) (G z.1) z.2) := by
  let F : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L) := fun t => Z t
  let FN : ℕ → ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L) := fun n t => ZN n t
  let w : ℝ × ℝ → ℝ := fun z => edp079P4_spatialLpRepresentative (F z.1) (G z.1) z.2
  let wN : ℕ → ℝ × ℝ → ℝ := fun n z =>
    edp079P4_spatialLpRepresentative (FN n z.1) (GN n z.1) z.2
  let p : ℝ → ℝ → ℝ := fun t =>
    edp079SpectralSlopeBounded (ε := 1) hL (edp079P4_curvature_phase hL (Z t))
  let pN : ℕ → ℝ → ℝ → ℝ := fun n t =>
    edp079SpectralSlopeBounded (ε := 1) hL (edp079P4_curvature_phase hL (ZN n t))
  let a : ℕ → ℝ → ℝ → ℝ := fun n t x => pN n t x - p t x
  have hF : AEStronglyMeasurable F (edp079P4SpaceMeasure T) :=
    (continuous_subtype_val.comp hZ).aestronglyMeasurable
  have hFN (n : ℕ) : AEStronglyMeasurable (FN n) (edp079P4SpaceMeasure T) :=
    (continuous_subtype_val.comp (hZN n)).aestronglyMeasurable
  obtain ⟨B, hB⟩ := edp079P4_joint_representative_gradient_difference_bound
    hL F G FN GN hF hFN hG hGN hweak hweakN hconv
  apply edp079P4_strong_L4_of_measurable_slope_and_gradient_bound hL.le a A wN w hA hA0
    (fun n => edp079P4_spatialLpRepresentative_spacetime_measurable hL
      (FN n) (GN n) (hFN n) (hGN n).aestronglyMeasurable)
    (edp079P4_clamped_curvature_joint_memLp_four hL Z G hZ hG hweak)
    (fun n => (hB n).1) (fun n => (hB n).2)
  intro n
  filter_upwards [hweak, hweakN n, hslope n] with t ht htN hb
  have hp := edp079P4_canonical_slope_spatial_properties hL (Z t)
  have hpN := edp079P4_canonical_slope_spatial_properties hL (ZN n t)
  have hw := edp079P4_spatialLpRepresentative_spec hL (F t) (G t) ht
  have hwN := edp079P4_spatialLpRepresentative_spec hL (FN n t) (GN n t) htN
  have hder : ∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L →
      HasDerivAt (a n t) (wN n (t, x) - w (t, x)) x := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hp.2.2.2,
      (ae_restrict_iff' measurableSet_Icc).1 hpN.2.2.2,
      (ae_restrict_iff' measurableSet_Icc).1 hw.2.1,
      (ae_restrict_iff' measurableSet_Icc).1 hwN.2.1] with x hp' hpN' hw' hwN' hx
    change HasDerivAt (fun x => pN n t x - p t x)
      (edp079P4_spatialLpRepresentative (FN n t) (GN n t) x -
        edp079P4_spatialLpRepresentative (F t) (G t) x) x
    rw [hwN' hx, hw' hx]
    exact (hpN' hx).sub (hp' hx)
  have hdiff : MemLp (deriv (fun x => wN n (t, x) - w (t, x)))
      2 (edp079P4SpaceMeasure L) := by
    have h := (Lp.memLp (GN n t)).sub (Lp.memLp (G t))
    apply h.ae_eq
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).2 hw.2.2,
      (ae_restrict_iff' measurableSet_Icc).2 hwN.2.2] with x hx hxN
    exact (hxN.sub hx).deriv.symm
  refine ⟨hpN.1.sub hp.1, hwN.1.sub hw.1, hder, ?_, ?_, hb, hdiff⟩
  · change pN n t 0 - p t 0 = 0
    rw [show pN n t 0 = 0 from hpN.2.1, show p t 0 = 0 from hp.2.1, sub_self]
  · change pN n t L - p t L = 0
    rw [show pN n t L = 0 from hpN.2.2.1, show p t L = 0 from hp.2.2.1, sub_self]

#print axioms edp079P4_clamped_curvature_joint_strong_L4

/-- Every continuous time-dependent spatial `L²` class admits a jointly
measurable representative which represents each time slice. -/
theorem edp079P4_continuous_L2_joint_representative
    {L : ℝ} (hL : 0 < L)
    (F : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L)) (hF : Continuous F) :
    ∃ f : ℝ × ℝ → ℝ, Measurable f ∧
      ∀ t, f ∘ Prod.mk t =ᵐ[edp079P4SpaceMeasure L] F t := by
  let P : ℝ → ℝ → ℝ := fun t x => edp079P4_spatialLpPrimitive (F t) x
  have hP : Continuous (Function.uncurry P) :=
    edp079P4_spatialLpPrimitive_joint_continuous hL |>.comp
      ((hF.comp continuous_fst).prodMk continuous_snd)
  refine ⟨fun z => deriv (P z.1) z.2, measurable_deriv_with_param hP, ?_⟩
  intro t
  have hi : Integrable ((Set.Icc (0 : ℝ) L).indicator (F t)) volume := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Icc
    exact (Lp.memLp (F t)).integrable (by norm_num)
  have hd := (hi.intervalIntegrable (a := 0) (b := L)).ae_hasDerivAt_integral
  filter_upwards [ae_restrict_of_ae hd, ae_restrict_mem measurableSet_Icc] with x hx hmem
  have hxI : x ∈ Set.uIcc (0 : ℝ) L := by
    simpa only [Set.uIcc_of_le hL.le] using hmem
  have h := (hx hxI 0 (by simp [hL.le])).deriv
  simpa only [P, edp079P4_spatialLpPrimitive, Set.indicator_of_mem hmem,
    Function.comp_apply] using h

#print axioms edp079P4_continuous_L2_joint_representative

/-- Every Bochner `L²` trajectory has a jointly measurable `L²`
representative, with the original class on every spatial slice. -/
theorem edp079P4_bochner_L2_joint_representative
    {L T : ℝ} (hL : 0 < L)
    (F : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hF : MemLp F 2 (edp079P4SpaceMeasure T)) :
    ∃ f : ℝ × ℝ → ℝ, MemLp f 2 (edp079P3SpacetimeMeasure T L) ∧
      ∀ t, f ∘ Prod.mk t =ᵐ[edp079P4SpaceMeasure L] F t := by
  let E : Type := ↥(Lp ℝ 2 (edp079P4SpaceMeasure L))
  let P : E → ℝ → ℝ := edp079P4_spatialLpPrimitive
  let f : ℝ × ℝ → ℝ := fun z => deriv (P (F z.1)) z.2
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have hf : AEStronglyMeasurable f (edp079P3SpacetimeMeasure T L) :=
    edp079P4_deriv_measurable_after_time_change P
      (edp079P4_spatialLpPrimitive_joint_continuous hL) F hF.aestronglyMeasurable
  have hslice (t : ℝ) : f ∘ Prod.mk t =ᵐ[edp079P4SpaceMeasure L] F t := by
    have hi : Integrable ((Set.Icc (0 : ℝ) L).indicator (F t)) volume := by
      apply IntegrableOn.integrable_indicator _ measurableSet_Icc
      exact (Lp.memLp (F t)).integrable (by norm_num)
    have hd := (hi.intervalIntegrable (a := 0) (b := L)).ae_hasDerivAt_integral
    filter_upwards [ae_restrict_of_ae hd, ae_restrict_mem measurableSet_Icc] with x hx hmem
    have hxI : x ∈ Set.uIcc (0 : ℝ) L := by
      simpa only [Set.uIcc_of_le hL.le] using hmem
    have h := (hx hxI 0 (by simp [hL.le])).deriv
    change deriv (fun y => ∫ s in (0 : ℝ)..y,
      (Set.Icc (0 : ℝ) L).indicator (F t) s) x = F t x
    simpa only [Set.indicator_of_mem hmem] using h
  have hs : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => f (t, x)) 2 (edp079P4SpaceMeasure L),
        F t = ht.toLp _ := by
    filter_upwards [] with t
    have ht : MemLp (fun x => f (t, x)) 2 (edp079P4SpaceMeasure L) :=
      (Lp.memLp (F t)).ae_eq (hslice t).symm
    refine ⟨ht, ?_⟩
    apply Lp.ext
    exact (ht.coeFn_toLp.trans (hslice t)).symm
  exact ⟨f, edp079P4_spacetime_memLp_of_bochnerslices f F hf hF hs, hslice⟩

#print axioms edp079P4_bochner_L2_joint_representative

/-- Strongly convergent Bochner `L²` fields admit jointly measurable
space-time representatives with the same strong convergence. -/
theorem edp079P4_bochner_L2_joint_representatives_strong
    {L T : ℝ} (hL : 0 < L)
    (F : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (FN : ℕ → ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hF : MemLp F 2 (edp079P4SpaceMeasure T))
    (hFN : ∀ n, MemLp (FN n) 2 (edp079P4SpaceMeasure T))
    (hconv : Tendsto (fun n => eLpNorm (FN n - F) 2
      (edp079P4SpaceMeasure T)) atTop (𝓝 0)) :
    ∃ (f : ℝ × ℝ → ℝ) (fN : ℕ → ℝ × ℝ → ℝ),
      (∀ t, f ∘ Prod.mk t =ᵐ[edp079P4SpaceMeasure L] F t) ∧
      (∀ n t, fN n ∘ Prod.mk t =ᵐ[edp079P4SpaceMeasure L] FN n t) ∧
      EDP079P4StrongLimit (edp079P3SpacetimeMeasure T L) 2 fN f := by
  obtain ⟨f, hf, hfs⟩ := edp079P4_bochner_L2_joint_representative hL F hF
  choose fN hfN hfNs using fun n =>
    edp079P4_bochner_L2_joint_representative hL (FN n) (hFN n)
  have hslice (g : ℝ × ℝ → ℝ) (G : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
      (hs : ∀ t, g ∘ Prod.mk t =ᵐ[edp079P4SpaceMeasure L] G t) :
      ∀ᵐ t ∂edp079P4SpaceMeasure T,
        ∃ ht : MemLp (fun x => g (t, x)) 2 (edp079P4SpaceMeasure L),
          G t = ht.toLp _ := by
    filter_upwards [] with t
    have ht : MemLp (fun x => g (t, x)) 2 (edp079P4SpaceMeasure L) :=
      (Lp.memLp (G t)).ae_eq (hs t).symm
    refine ⟨ht, ?_⟩
    apply Lp.ext
    exact (ht.coeFn_toLp.trans (hs t)).symm
  refine ⟨f, fN, hfs, hfNs, ?_⟩
  exact edp079P4_spacetime_strong_of_bochnerslices fN f FN F
    (fun n => (hfN n).aestronglyMeasurable) hf.aestronglyMeasurable
    hFN hF (fun n => hslice (fN n) (FN n) (hfNs n)) (hslice f F hfs) hconv

#print axioms edp079P4_bochner_L2_joint_representatives_strong

/-- The mollified lifts have jointly measurable representatives converging
strongly in space-time `L²` to any measurable representative of the
original lift. -/
theorem edp079P4_mollified_L2_joint_representatives_strong
    {L T : ℝ} (hL : 0 < L)
    (K : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hK : MemLp K 2 (edp079P4SpaceMeasure T))
    (k : ℝ × ℝ → ℝ)
    (hk : AEStronglyMeasurable k (edp079P3SpacetimeMeasure T L))
    (hs : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => k (t, x)) 2 (edp079P4SpaceMeasure L),
        K t = ht.toLp _) :
    ∃ kN : ℕ → ℝ × ℝ → ℝ,
      (∀ n, Measurable (kN n)) ∧
      (∀ n t, kN n ∘ Prod.mk t =ᵐ[edp079P4SpaceMeasure L]
        ((edp079P4TimeMollifier n).normed volume
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            (Set.Icc (0 : ℝ) T).indicator K) t) ∧
      EDP079P4StrongLimit (edp079P3SpacetimeMeasure T L) 2 kN k := by
  let KN : ℕ → ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L) := fun n =>
    (edp079P4TimeMollifier n).normed volume
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (Set.Icc (0 : ℝ) T).indicator K
  have hc (n : ℕ) : Continuous (KN n) :=
    (edp079P4_L2_lift_temporal_mollification_memLp K hK n).1.continuous
  choose kN hm heq using fun n =>
    edp079P4_continuous_L2_joint_representative hL (KN n) (hc n)
  refine ⟨kN, hm, heq, ?_⟩
  apply edp079P4_mollified_bochnerslices_spacetime_strong K hK kN k
    (fun n => (hm n).aestronglyMeasurable) hk
  · intro n
    filter_upwards [] with t
    have ht : MemLp (fun x => kN n (t, x)) 2 (edp079P4SpaceMeasure L) :=
      (Lp.memLp (KN n t)).ae_eq (heq n t).symm
    refine ⟨ht, ?_⟩
    apply Lp.ext
    exact (ht.coeFn_toLp.trans (heq n t)).symm
  · exact hs

#print axioms edp079P4_mollified_L2_joint_representatives_strong

/-- Uniform-in-time curvature convergence implies uniform-in-time and
uniform-in-space convergence of the canonical slope representatives. -/
theorem edp079P4_uniform_curvature_implies_uniform_slope
    {L T : ℝ} (hL : 0 < L)
    (Z : ℝ → edp079H02CurvatureCompletion hL)
    (Zn : ℕ → ℝ → edp079H02CurvatureCompletion hL)
    (hZ : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc (0 : ℝ) T,
      dist (Zn n t) (Z t) < ε) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖edp079SpectralSlopeBounded (ε := 1) hL (edp079P4_curvature_phase hL (Zn n t)) -
        edp079SpectralSlopeBounded (ε := 1) hL (edp079P4_curvature_phase hL (Z t))‖ < ε := by
  intro ε hε
  have hroot : 0 < Real.sqrt L := Real.sqrt_pos.2 hL
  obtain ⟨N, hN⟩ := hZ (ε / Real.sqrt L) (div_pos hε hroot)
  refine ⟨N, ?_⟩
  intro n hn t ht
  have hclose := hN n hn t ht
  rw [dist_eq_norm] at hclose
  calc
    _ ≤ Real.sqrt L * ‖Zn n t - Z t‖ :=
      edp079P4_curvature_slope_uniform_bound hL (Zn n t) (Z t)
    _ < Real.sqrt L * (ε / Real.sqrt L) := mul_lt_mul_of_pos_left hclose hroot
    _ = ε := by field_simp

#print axioms edp079P4_uniform_curvature_implies_uniform_slope

/-- Uniform curvature convergence supplies a vanishing uniform bound for
the corresponding canonical slope differences. -/
theorem edp079P4_uniform_curvature_slope_bound_sequence
    {L T : ℝ} (hL : 0 < L)
    (Z : ℝ → edp079H02CurvatureCompletion hL)
    (ZN : ℕ → ℝ → edp079H02CurvatureCompletion hL)
    (hZ : Continuous Z) (hZN : ∀ n, Continuous (ZN n))
    (hconv : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc (0 : ℝ) T,
      dist (ZN n t) (Z t) < ε) :
    ∃ A : ℕ → ℝ, (∀ n, 0 ≤ A n) ∧ Tendsto A atTop (𝓝 0) ∧
      ∀ n t, t ∈ Set.Icc (0 : ℝ) T → ∀ x ∈ Set.Icc (0 : ℝ) L,
        |edp079SpectralSlopeBounded (ε := 1) hL
          (edp079P4_curvature_phase hL (ZN n t)) x -
         edp079SpectralSlopeBounded (ε := 1) hL
          (edp079P4_curvature_phase hL (Z t)) x| ≤ A n := by
  let S : edp079H02CurvatureCompletion hL → BoundedContinuousFunction ℝ ℝ := fun z =>
    edp079SpectralSlopeBounded (ε := 1) hL (edp079P4_curvature_phase hL z)
  have hS : Continuous S := by
    apply (show LipschitzWith ⟨Real.sqrt L, Real.sqrt_nonneg L⟩ S from ?_).continuous
    apply LipschitzWith.of_dist_le_mul
    intro z y
    rw [dist_eq_norm, dist_eq_norm]
    exact edp079P4_curvature_slope_uniform_bound hL z y
  let D : ℕ → ℝ → ℝ := fun n t => ‖S (ZN n t) - S (Z t)‖
  let Q : ℕ → Set ℝ := fun n => insert 0 (D n '' Set.Icc (0 : ℝ) T)
  let A : ℕ → ℝ := fun n => sSup (Q n)
  have hD (n : ℕ) : Continuous (D n) :=
    ((hS.comp (hZN n)).sub (hS.comp hZ)).norm
  have hQ (n : ℕ) : BddAbove (Q n) := by
    apply bddAbove_insert.mpr
    exact (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) T)).bddAbove_image (hD n).continuousOn
  have hA (n : ℕ) : 0 ≤ A n := le_csSup (hQ n) (by simp [Q])
  have hbound (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
      D n t ≤ A n := by
    apply le_csSup (hQ n)
    exact Set.mem_insert_of_mem 0 ⟨t, ht, rfl⟩
  have hA0 : Tendsto A atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := edp079P4_uniform_curvature_implies_uniform_slope
      hL Z ZN hconv (ε / 2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have hupper : A n ≤ ε / 2 := by
      apply csSup_le (by exact ⟨0, by simp [Q]⟩)
      intro y hy
      rcases (Set.mem_insert_iff.mp hy) with rfl | ⟨t, ht, rfl⟩
      · positivity
      · exact le_of_lt (hN n hn t ht)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hA n)]
    linarith
  refine ⟨A, hA, hA0, ?_⟩
  intro n t ht x _
  have hx : |S (ZN n t) x - S (Z t) x| ≤ D n t := by
    simpa only [D, FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs] using
      BoundedContinuousFunction.norm_coe_le_norm (S (ZN n t) - S (Z t)) x
  exact hx.trans (hbound n t ht)

#print axioms edp079P4_uniform_curvature_slope_bound_sequence

/-- Uniform curvature convergence gives bounded, measurable canonical
slopes converging in measure on space-time. -/
theorem edp079P4_canonical_slopes_converge_in_measure
    {L T : ℝ} (hL : 0 < L)
    (Z : ℝ → edp079H02CurvatureCompletion hL)
    (ZN : ℕ → ℝ → edp079H02CurvatureCompletion hL)
    (hZ : Continuous Z) (hZN : ∀ n, Continuous (ZN n))
    (hconv : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc (0 : ℝ) T,
      dist (ZN n t) (Z t) < ε) :
    ∃ M : ℝ,
      (∀ n, AEStronglyMeasurable (fun z : ℝ × ℝ =>
        edp079SpectralSlopeBounded (ε := 1) hL
          (edp079P4_curvature_phase hL (ZN n z.1)) z.2)
        (edp079P3SpacetimeMeasure T L)) ∧
      TendstoInMeasure (edp079P3SpacetimeMeasure T L)
        (fun n z => edp079SpectralSlopeBounded (ε := 1) hL
          (edp079P4_curvature_phase hL (ZN n z.1)) z.2) atTop
        (fun z => edp079SpectralSlopeBounded (ε := 1) hL
          (edp079P4_curvature_phase hL (Z z.1)) z.2) ∧
      ∀ n, ∀ᵐ z ∂edp079P3SpacetimeMeasure T L,
        |edp079SpectralSlopeBounded (ε := 1) hL
          (edp079P4_curvature_phase hL (ZN n z.1)) z.2| ≤ M := by
  let S : edp079H02CurvatureCompletion hL → BoundedContinuousFunction ℝ ℝ := fun z =>
    edp079SpectralSlopeBounded (ε := 1) hL (edp079P4_curvature_phase hL z)
  let p : ℝ × ℝ → ℝ := fun z => S (Z z.1) z.2
  let pN : ℕ → ℝ × ℝ → ℝ := fun n z => S (ZN n z.1) z.2
  have hS : Continuous S := by
    apply (show LipschitzWith ⟨Real.sqrt L, Real.sqrt_nonneg L⟩ S from ?_).continuous
    apply LipschitzWith.of_dist_le_mul
    intro z y
    rw [dist_eq_norm, dist_eq_norm]
    exact edp079P4_curvature_slope_uniform_bound hL z y
  have hpN (n : ℕ) : Continuous (pN n) :=
    continuous_eval.comp ((hS.comp (hZN n)).comp continuous_fst |>.prodMk continuous_snd)
  obtain ⟨A, hA, hA0, hbound⟩ :=
    edp079P4_uniform_curvature_slope_bound_sequence hL Z ZN hZ hZN hconv
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto A hA0)
  obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) T)).bddAbove_image
    ((hS.comp hZ).norm.continuousOn)
  have ht : ∀ᵐ z ∂edp079P3SpacetimeMeasure T L, z.1 ∈ Set.Icc (0 : ℝ) T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have hx : ∀ᵐ z ∂edp079P3SpacetimeMeasure T L, z.2 ∈ Set.Icc (0 : ℝ) L :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
  have hpt : ∀ᵐ z ∂edp079P3SpacetimeMeasure T L,
      Tendsto (fun n => pN n z) atTop (𝓝 (p z)) := by
    filter_upwards [ht, hx] with z hzt hzx
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hA0 ε hε
    refine ⟨N, fun n hn => ?_⟩
    have hAn := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hA n)] at hAn
    rw [Real.dist_eq]
    exact (hbound n z.1 hzt z.2 hzx).trans_lt hAn
  have : IsFiniteMeasure (edp079P3SpacetimeMeasure T L) := by
    unfold edp079P3SpacetimeMeasure
    infer_instance
  have hmeasure : TendstoInMeasure (edp079P3SpacetimeMeasure T L) pN atTop p :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hpN n).aestronglyMeasurable)
      hpt
  refine ⟨B + C, fun n => (hpN n).aestronglyMeasurable, hmeasure, ?_⟩
  intro n
  filter_upwards [ht, hx] with z hzt hzx
  have hpn : |pN n z - p z| ≤ A n := hbound n z.1 hzt z.2 hzx
  have hpz : |p z| ≤ B := by
    have he := BoundedContinuousFunction.norm_coe_le_norm (S (Z z.1)) z.2
    have hb := hB ⟨z.1, hzt, rfl⟩
    have he' : |p z| ≤ ‖S (Z z.1)‖ := by simpa only [Real.norm_eq_abs] using he
    exact he'.trans hb
  have hAn : A n ≤ C := (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hC _ ⟨n, rfl⟩)
  have habs := abs_add_le (pN n z - p z) (p z)
  have heq : pN n z - p z + p z = pN n z := sub_add_cancel _ _
  rw [heq] at habs
  linarith

#print axioms edp079P4_canonical_slopes_converge_in_measure

/-- Uniform clamped curvature convergence and strong Bochner gradient
convergence imply strong space-time `L⁴` curvature convergence. -/
theorem edp079P4_clamped_curvature_joint_strong_L4_of_uniform
    {L T : ℝ} (hL : 0 < L)
    (Z : ℝ → edp079H02CurvatureCompletion hL)
    (ZN : ℕ → ℝ → edp079H02CurvatureCompletion hL)
    (G : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (GN : ℕ → ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hZ : Continuous Z) (hZN : ∀ n, Continuous (ZN n))
    (hG : MemLp G 2 (edp079P4SpaceMeasure T))
    (hGN : ∀ n, MemLp (GN n) 2 (edp079P4SpaceMeasure T))
    (hweak : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      EDP079DistributionalDerivative
        (Z t : Lp ℝ 2 (edp079P4SpaceMeasure L)) (G t))
    (hweakN : ∀ n, ∀ᵐ t ∂edp079P4SpaceMeasure T,
      EDP079DistributionalDerivative
        (ZN n t : Lp ℝ 2 (edp079P4SpaceMeasure L)) (GN n t))
    (hGconv : Tendsto (fun n => eLpNorm (GN n - G) 2
      (edp079P4SpaceMeasure T)) atTop (𝓝 0))
    (hZconv : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc (0 : ℝ) T,
      dist (ZN n t) (Z t) < ε) :
    EDP079P4StrongLimit (edp079P3SpacetimeMeasure T L) 4
      (fun n z => edp079P4_spatialLpRepresentative
        (ZN n z.1 : Lp ℝ 2 (edp079P4SpaceMeasure L)) (GN n z.1) z.2)
      (fun z => edp079P4_spatialLpRepresentative
        (Z z.1 : Lp ℝ 2 (edp079P4SpaceMeasure L)) (G z.1) z.2) := by
  obtain ⟨A, hA, hA0, hbound⟩ :=
    edp079P4_uniform_curvature_slope_bound_sequence hL Z ZN hZ hZN hZconv
  apply edp079P4_clamped_curvature_joint_strong_L4 hL Z ZN G GN A hA hA0
    hZ hZN hG hGN hweak hweakN hGconv
  intro n
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact hbound n t ht

#print axioms edp079P4_clamped_curvature_joint_strong_L4_of_uniform

/-- The complete cubic velocity work converges for canonical weak
curvature representatives under intrinsic curvature, gradient and
velocity convergence. -/
theorem edp079P4_canonical_cubic_work_tendsto
    {L T : ℝ} (hL : 0 < L)
    (Z : ℝ → edp079H02CurvatureCompletion hL)
    (ZN : ℕ → ℝ → edp079H02CurvatureCompletion hL)
    (G : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (GN : ℕ → ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (q : ℝ × ℝ → ℝ) (qN : ℕ → ℝ × ℝ → ℝ)
    (hZ : Continuous Z) (hZN : ∀ n, Continuous (ZN n))
    (hG : MemLp G 2 (edp079P4SpaceMeasure T))
    (hGN : ∀ n, MemLp (GN n) 2 (edp079P4SpaceMeasure T))
    (hweak : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      EDP079DistributionalDerivative
        (Z t : Lp ℝ 2 (edp079P4SpaceMeasure L)) (G t))
    (hweakN : ∀ n, ∀ᵐ t ∂edp079P4SpaceMeasure T,
      EDP079DistributionalDerivative
        (ZN n t : Lp ℝ 2 (edp079P4SpaceMeasure L)) (GN n t))
    (hGconv : Tendsto (fun n => eLpNorm (GN n - G) 2
      (edp079P4SpaceMeasure T)) atTop (𝓝 0))
    (hZconv : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc (0 : ℝ) T,
      dist (ZN n t) (Z t) < ε)
    (hq : EDP079P4StrongLimit (edp079P3SpacetimeMeasure T L) 2 qN q) :
    let p : ℝ × ℝ → ℝ := fun z => edp079SpectralSlopeBounded (ε := 1) hL
      (edp079P4_curvature_phase hL (Z z.1)) z.2
    let pN : ℕ → ℝ × ℝ → ℝ := fun n z => edp079SpectralSlopeBounded (ε := 1) hL
      (edp079P4_curvature_phase hL (ZN n z.1)) z.2
    let w : ℝ × ℝ → ℝ := fun z => edp079P4_spatialLpRepresentative
      (Z z.1 : Lp ℝ 2 (edp079P4SpaceMeasure L)) (G z.1) z.2
    let wN : ℕ → ℝ × ℝ → ℝ := fun n z => edp079P4_spatialLpRepresentative
      (ZN n z.1 : Lp ℝ 2 (edp079P4SpaceMeasure L)) (GN n z.1) z.2
    Tendsto (fun n => ∫ z,
      (pN n z * wN n z ^ 2 +
        pN n z ^ 2 * deriv (fun x => wN n (z.1, x)) z.2) * qN n z
        ∂edp079P3SpacetimeMeasure T L) atTop
      (𝓝 (∫ z, (p z * w z ^ 2 +
        p z ^ 2 * deriv (fun x => w (z.1, x)) z.2) * q z
        ∂edp079P3SpacetimeMeasure T L)) := by
  have hF : AEStronglyMeasurable
      (fun t => (Z t : Lp ℝ 2 (edp079P4SpaceMeasure L)))
      (edp079P4SpaceMeasure T) :=
    (continuous_subtype_val.comp hZ).aestronglyMeasurable
  have hFN (n : ℕ) : AEStronglyMeasurable
      (fun t => (ZN n t : Lp ℝ 2 (edp079P4SpaceMeasure L)))
      (edp079P4SpaceMeasure T) :=
    (continuous_subtype_val.comp (hZN n)).aestronglyMeasurable
  obtain ⟨M, hm, hp, hM⟩ :=
    edp079P4_canonical_slopes_converge_in_measure hL Z ZN hZ hZN hZconv
  have hw := edp079P4_clamped_curvature_joint_strong_L4_of_uniform
    hL Z ZN G GN hZ hZN hG hGN hweak hweakN hGconv hZconv
  have hk := edp079P4_joint_representative_gradients_strong hL
    (fun t => (Z t : Lp ℝ 2 (edp079P4SpaceMeasure L))) G
    (fun n t => (ZN n t : Lp ℝ 2 (edp079P4SpaceMeasure L))) GN
    hF hFN hG hGN hweak hweakN hGconv
  exact edp079P4_cubic_velocity_work_tendsto_of_L4 hm hp hM hw hk hq

#print axioms edp079P4_canonical_cubic_work_tendsto

/-- On any strictly interior time window, sufficiently narrow temporal
mollifiers converge strongly in `L⁴` through canonical joint curvature
representatives. The time coordinate is translated to start at zero. -/
theorem edp079P4_mollified_curvature_joint_strong_L4_interior
    {L T a b : ℝ} (hL : 0 < L) (ha : 0 < a) (_hab : a ≤ b) (hb : b < T)
    (Z : ℝ → edp079H02CurvatureCompletion hL)
    (K : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hZ : Continuous Z)
    (hK : MemLp K 2 (edp079P4SpaceMeasure T))
    (hrel : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      (Z t : Lp ℝ 2 (edp079P4SpaceMeasure L)) =
        (edp079H1GradientForce hL (K t) : Lp ℝ 2 (edp079P4SpaceMeasure L)))
    (hZconv : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc (0 : ℝ) T,
      dist (((edp079P4TimeMollifier n).normed volume
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Z) t) (Z t) < ε) :
    ∃ N : ℕ,
      (∀ n, (edp079P4TimeMollifier (n + N)).rOut < min a (T - b)) ∧
      EDP079P4StrongLimit (edp079P3SpacetimeMeasure (b - a) L) 4
        (fun n z => edp079P4_spatialLpRepresentative
          ((((edp079P4TimeMollifier (n + N)).normed volume
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Z) (z.1 + a)) :
              Lp ℝ 2 (edp079P4SpaceMeasure L))
          (-(((edp079P4TimeMollifier (n + N)).normed volume
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
              (Set.Icc (0 : ℝ) T).indicator K) (z.1 + a))) z.2)
        (fun z => edp079P4_spatialLpRepresentative
          (Z (z.1 + a) : Lp ℝ 2 (edp079P4SpaceMeasure L))
          (-(Set.Icc (0 : ℝ) T).indicator K (z.1 + a)) z.2) ∧
      EDP079P4StrongLimit (edp079P3SpacetimeMeasure (b - a) L) 2
        (fun n z => deriv (fun x => edp079P4_spatialLpRepresentative
          ((((edp079P4TimeMollifier (n + N)).normed volume
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Z) (z.1 + a)) :
              Lp ℝ 2 (edp079P4SpaceMeasure L))
          (-(((edp079P4TimeMollifier (n + N)).normed volume
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
              (Set.Icc (0 : ℝ) T).indicator K) (z.1 + a))) x) z.2)
        (fun z => deriv (fun x => edp079P4_spatialLpRepresentative
          (Z (z.1 + a) : Lp ℝ 2 (edp079P4SpaceMeasure L))
          (-(Set.Icc (0 : ℝ) T).indicator K (z.1 + a)) x) z.2) := by
  let : CompleteSpace (edp079H02CurvatureCompletion hL) :=
    edp079H02_curvatureCompletion_complete hL
  let f := (Set.Icc (0 : ℝ) T).indicator K
  let KM : ℕ → ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L) := fun n =>
    (edp079P4TimeMollifier n).normed volume
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  let ZM : ℕ → ℝ → edp079H02CurvatureCompletion hL := fun n =>
    (edp079P4TimeMollifier n).normed volume
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Z
  have hr : Tendsto (fun n => (edp079P4TimeMollifier n).rOut) atTop (𝓝 0) := by
    simpa only [edp079P4TimeMollifier] using tendsto_one_div_add_atTop_nhds_zero_nat
  have hmargin : 0 < min a (T - b) := lt_min ha (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hr).2 _ hmargin)
  let Zs : ℝ → edp079H02CurvatureCompletion hL := fun t => Z (t + a)
  let ZN : ℕ → ℝ → edp079H02CurvatureCompletion hL := fun n t => ZM (n + N) (t + a)
  let G : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L) := fun t => -f (t + a)
  let GN : ℕ → ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L) := fun n t => -KM (n + N) (t + a)
  have hZm (n : ℕ) : Continuous (ZM n) := by
    have hcd : ContDiff ℝ ∞ (ZM n) :=
      (edp079P4TimeMollifier n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (edp079P4TimeMollifier n).contDiff_normed
      hZ.locallyIntegrable
    exact hcd.continuous
  have hZs : Continuous Zs := hZ.comp (continuous_id.add continuous_const)
  have hZN (n : ℕ) : Continuous (ZN n) :=
    (hZm (n + N)).comp (continuous_id.add continuous_const)
  have hshift := edp079P4_L2_lift_mollification_strong_shifted
    (S := b - a) a K hK
  have hG : MemLp G 2 (edp079P4SpaceMeasure (b - a)) := hshift.1.neg
  have hGN (n : ℕ) : MemLp (GN n) 2 (edp079P4SpaceMeasure (b - a)) :=
    (hshift.2.1 (n + N)).neg
  have hGconv : Tendsto (fun n => eLpNorm (GN n - G) 2
      (edp079P4SpaceMeasure (b - a))) atTop (𝓝 0) := by
    have h := hshift.2.2.comp (tendsto_add_atTop_nat N)
    convert h using 1
    funext n
    have heq : GN n - G = -(fun t => KM (n + N) (t + a) - f (t + a)) := by
      funext t
      change -KM (n + N) (t + a) - -f (t + a) =
        -(KM (n + N) (t + a) - f (t + a))
      abel
    rw [heq, eLpNorm_neg]
    rfl
  have hrelGlobal := (ae_restrict_iff' measurableSet_Icc).1 hrel
  have hrelShift := (measurePreserving_add_right volume a).quasiMeasurePreserving.ae hrelGlobal
  have hweak : ∀ᵐ t ∂edp079P4SpaceMeasure (b - a),
      EDP079DistributionalDerivative
        (Zs t : Lp ℝ 2 (edp079P4SpaceMeasure L)) (G t) := by
    filter_upwards [ae_restrict_of_ae hrelShift, ae_restrict_mem measurableSet_Icc] with t ht htI
    have htT : t + a ∈ Set.Icc (0 : ℝ) T :=
      ⟨by linarith [htI.1], by linarith [htI.2]⟩
    change EDP079DistributionalDerivative
      (Z (t + a) : Lp ℝ 2 (edp079P4SpaceMeasure L)) (-f (t + a))
    rw [show f (t + a) = K (t + a) from Set.indicator_of_mem htT K]
    rw [ht htT]
    exact edp079H1_gradientForce_distributional_derivative hL (K (t + a))
  have hweakN (n : ℕ) : ∀ᵐ t ∂edp079P4SpaceMeasure (b - a),
      EDP079DistributionalDerivative
        (ZN n t : Lp ℝ 2 (edp079P4SpaceMeasure L)) (GN n t) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hrn := hN (n + N) (by omega)
    have hr0 : (edp079P4TimeMollifier (n + N)).rOut ≤ t + a := by
      have h := hrn.trans_le (min_le_left a (T - b))
      linarith [ht.1]
    have hrT : t + a + (edp079P4TimeMollifier (n + N)).rOut ≤ T := by
      have h := hrn.trans_le (min_le_right a (T - b))
      linarith [ht.2]
    have h := edp079P4_interior_mollified_clamped_curvature_pivot hL Z K hZ hK hrel
      (n + N) hr0 hrT
    change EDP079DistributionalDerivative
      (ZM (n + N) (t + a) : Lp ℝ 2 (edp079P4SpaceMeasure L)) (-KM (n + N) (t + a))
    rw [h]
    exact edp079H1_gradientForce_distributional_derivative hL (KM (n + N) (t + a))
  have hZconv' : ∀ ε > 0, ∃ M : ℕ, ∀ n ≥ M, ∀ t ∈ Set.Icc (0 : ℝ) (b - a),
      dist (ZN n t) (Zs t) < ε := by
    intro ε hε
    obtain ⟨M, hM⟩ := hZconv ε hε
    refine ⟨M, fun n hn t ht => ?_⟩
    exact hM (n + N) (by omega) (t + a) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hF : AEStronglyMeasurable
      (fun t => (Zs t : Lp ℝ 2 (edp079P4SpaceMeasure L)))
      (edp079P4SpaceMeasure (b - a)) :=
    (continuous_subtype_val.comp hZs).aestronglyMeasurable
  have hFN (n : ℕ) : AEStronglyMeasurable
      (fun t => (ZN n t : Lp ℝ 2 (edp079P4SpaceMeasure L)))
      (edp079P4SpaceMeasure (b - a)) :=
    (continuous_subtype_val.comp (hZN n)).aestronglyMeasurable
  refine ⟨N, fun n => hN (n + N) (by omega),
    edp079P4_clamped_curvature_joint_strong_L4_of_uniform
    hL Zs ZN G GN hZs hZN hG hGN hweak hweakN hGconv hZconv', ?_⟩
  exact edp079P4_joint_representative_gradients_strong hL
    (fun t => (Zs t : Lp ℝ 2 (edp079P4SpaceMeasure L))) G
    (fun n t => (ZN n t : Lp ℝ 2 (edp079P4SpaceMeasure L))) GN
    hF hFN hG hGN hweak hweakN hGconv

#print axioms edp079P4_mollified_curvature_joint_strong_L4_interior

/-- The continuous clamped trace itself supplies the extension and the
uniform convergence required for interior `L⁴` mollification. -/
theorem edp079P4_clamped_trace_mollified_joint_strong_L4_interior
    {L T a b : ℝ} (hL : 0 < L) (ha : 0 < a) (hab : a ≤ b) (hb : b < T)
    (Z : ℝ → edp079H02CurvatureCompletion hL)
    (K : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hZ : ContinuousOn Z (Set.Icc (0 : ℝ) T))
    (hK : MemLp K 2 (edp079P4SpaceMeasure T))
    (hrel : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      (Z t : Lp ℝ 2 (edp079P4SpaceMeasure L)) =
        (edp079H1GradientForce hL (K t) : Lp ℝ 2 (edp079P4SpaceMeasure L))) :
    ∃ Zext : ℝ → edp079H02CurvatureCompletion hL,
      Continuous Zext ∧ (∀ t ∈ Set.Icc (0 : ℝ) T, Zext t = Z t) ∧
      ∃ N : ℕ,
        (∀ n, (edp079P4TimeMollifier (n + N)).rOut < min a (T - b)) ∧
        EDP079P4StrongLimit (edp079P3SpacetimeMeasure (b - a) L) 4
          (fun n z => edp079P4_spatialLpRepresentative
            ((((edp079P4TimeMollifier (n + N)).normed volume
              ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Zext) (z.1 + a)) :
                Lp ℝ 2 (edp079P4SpaceMeasure L))
            (-(((edp079P4TimeMollifier (n + N)).normed volume
              ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
                (Set.Icc (0 : ℝ) T).indicator K) (z.1 + a))) z.2)
          (fun z => edp079P4_spatialLpRepresentative
            (Zext (z.1 + a) : Lp ℝ 2 (edp079P4SpaceMeasure L))
            (-(Set.Icc (0 : ℝ) T).indicator K (z.1 + a)) z.2) ∧
        EDP079P4StrongLimit (edp079P3SpacetimeMeasure (b - a) L) 2
          (fun n z => deriv (fun x => edp079P4_spatialLpRepresentative
            ((((edp079P4TimeMollifier (n + N)).normed volume
              ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Zext) (z.1 + a)) :
                Lp ℝ 2 (edp079P4SpaceMeasure L))
            (-(((edp079P4TimeMollifier (n + N)).normed volume
              ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
                (Set.Icc (0 : ℝ) T).indicator K) (z.1 + a))) x) z.2)
          (fun z => deriv (fun x => edp079P4_spatialLpRepresentative
            (Zext (z.1 + a) : Lp ℝ 2 (edp079P4SpaceMeasure L))
            (-(Set.Icc (0 : ℝ) T).indicator K (z.1 + a)) x) z.2) := by
  have hT : 0 ≤ T := by linarith
  obtain ⟨Zext, hZext, hsame, _, _, hconv⟩ :=
    edp079P4_clamped_curvature_temporal_mollification hL hT Z hZ
  have hrelExt : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      (Zext t : Lp ℝ 2 (edp079P4SpaceMeasure L)) =
        (edp079H1GradientForce hL (K t) : Lp ℝ 2 (edp079P4SpaceMeasure L)) := by
    filter_upwards [hrel, ae_restrict_mem measurableSet_Icc] with t ht htI
    rw [hsame t htI]
    exact ht
  have hconvExt : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc (0 : ℝ) T,
      dist (((edp079P4TimeMollifier n).normed volume
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Zext) t) (Zext t) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hconv ε hε
    refine ⟨N, fun n hn t ht => ?_⟩
    rw [hsame t ht]
    exact hN n hn t ht
  exact ⟨Zext, hZext, hsame,
    edp079P4_mollified_curvature_joint_strong_L4_interior hL ha hab hb
      Zext K hZext hK hrelExt hconvExt⟩

#print axioms edp079P4_clamped_trace_mollified_joint_strong_L4_interior

/-- On every interior window, the complete cubic work of the mollified
curvature and velocity converges to the canonical weak work. -/
theorem edp079P4_mollified_cubic_work_tendsto_interior
    {L T a b : ℝ} (hL : 0 < L) (ha : 0 < a) (hab : a ≤ b) (hb : b < T)
    (Z : ℝ → edp079H02CurvatureCompletion hL)
    (K Q : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hZ : Continuous Z)
    (hK : MemLp K 2 (edp079P4SpaceMeasure T))
    (hQ : MemLp Q 2 (edp079P4SpaceMeasure T))
    (hrel : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      (Z t : Lp ℝ 2 (edp079P4SpaceMeasure L)) =
        (edp079H1GradientForce hL (K t) : Lp ℝ 2 (edp079P4SpaceMeasure L)))
    (hZconv : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc (0 : ℝ) T,
      dist (((edp079P4TimeMollifier n).normed volume
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Z) t) (Z t) < ε) :
    let ZM : ℕ → ℝ → edp079H02CurvatureCompletion hL := fun n =>
      (edp079P4TimeMollifier n).normed volume
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Z
    let KM : ℕ → ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L) := fun n =>
      (edp079P4TimeMollifier n).normed volume
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (Set.Icc (0 : ℝ) T).indicator K
    let QM : ℕ → ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L) := fun n =>
      (edp079P4TimeMollifier n).normed volume
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (Set.Icc (0 : ℝ) T).indicator Q
    ∃ (N : ℕ) (q : ℝ × ℝ → ℝ) (qN : ℕ → ℝ × ℝ → ℝ),
      (∀ n, (edp079P4TimeMollifier (n + N)).rOut < min a (T - b)) ∧
      (∀ t, q ∘ Prod.mk t =ᵐ[edp079P4SpaceMeasure L]
        ((Set.Icc (0 : ℝ) T).indicator Q (t + a) :
          Lp ℝ 2 (edp079P4SpaceMeasure L))) ∧
      (∀ n t, qN n ∘ Prod.mk t =ᵐ[edp079P4SpaceMeasure L]
        (QM (n + N) (t + a) : Lp ℝ 2 (edp079P4SpaceMeasure L))) ∧
      EDP079P4StrongLimit (edp079P3SpacetimeMeasure (b - a) L) 2 qN q ∧
      let p : ℝ × ℝ → ℝ := fun z => edp079SpectralSlopeBounded (ε := 1) hL
        (edp079P4_curvature_phase hL (Z (z.1 + a))) z.2
      let pN : ℕ → ℝ × ℝ → ℝ := fun n z => edp079SpectralSlopeBounded (ε := 1) hL
        (edp079P4_curvature_phase hL (ZM (n + N) (z.1 + a))) z.2
      let w : ℝ × ℝ → ℝ := fun z => edp079P4_spatialLpRepresentative
        (Z (z.1 + a) : Lp ℝ 2 (edp079P4SpaceMeasure L))
        (-(Set.Icc (0 : ℝ) T).indicator K (z.1 + a)) z.2
      let wN : ℕ → ℝ × ℝ → ℝ := fun n z => edp079P4_spatialLpRepresentative
        (ZM (n + N) (z.1 + a) : Lp ℝ 2 (edp079P4SpaceMeasure L))
        (-KM (n + N) (z.1 + a)) z.2
      (∀ n, Integrable (fun z =>
        (pN n z * wN n z ^ 2 +
          pN n z ^ 2 * deriv (fun x => wN n (z.1, x)) z.2) * qN n z)
          (edp079P3SpacetimeMeasure (b - a) L)) ∧
      Integrable (fun z => (p z * w z ^ 2 +
        p z ^ 2 * deriv (fun x => w (z.1, x)) z.2) * q z)
        (edp079P3SpacetimeMeasure (b - a) L) ∧
      Tendsto (fun n => ∫ z,
        (pN n z * wN n z ^ 2 +
          pN n z ^ 2 * deriv (fun x => wN n (z.1, x)) z.2) * qN n z
          ∂edp079P3SpacetimeMeasure (b - a) L) atTop
        (𝓝 (∫ z, (p z * w z ^ 2 +
          p z ^ 2 * deriv (fun x => w (z.1, x)) z.2) * q z
          ∂edp079P3SpacetimeMeasure (b - a) L)) := by
  let : CompleteSpace (edp079H02CurvatureCompletion hL) :=
    edp079H02_curvatureCompletion_complete hL
  dsimp only
  let ZM : ℕ → ℝ → edp079H02CurvatureCompletion hL := fun n =>
    (edp079P4TimeMollifier n).normed volume
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Z
  let QM : ℕ → ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L) := fun n =>
    (edp079P4TimeMollifier n).normed volume
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (Set.Icc (0 : ℝ) T).indicator Q
  obtain ⟨N, hradius, hw, hk⟩ :=
    edp079P4_mollified_curvature_joint_strong_L4_interior hL ha hab hb
      Z K hZ hK hrel hZconv
  have hQshift := edp079P4_L2_lift_mollification_strong_shifted
    (S := b - a) a Q hQ
  let Qs : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L) :=
    fun t => (Set.Icc (0 : ℝ) T).indicator Q (t + a)
  let QN : ℕ → ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L) := fun n t => QM (n + N) (t + a)
  have hQconv : Tendsto (fun n => eLpNorm (QN n - Qs) 2
      (edp079P4SpaceMeasure (b - a))) atTop (𝓝 0) := by
    change Tendsto (fun n => eLpNorm (fun t => QN n t - Qs t) 2
      (edp079P4SpaceMeasure (b - a))) atTop (𝓝 0)
    simpa only [QN, Qs, QM, Function.comp_def] using
      hQshift.2.2.comp (tendsto_add_atTop_nat N)
  obtain ⟨q, qN, hqs, hqNs, hq⟩ :=
    edp079P4_bochner_L2_joint_representatives_strong hL Qs QN hQshift.1
      (fun n => hQshift.2.1 (n + N)) hQconv
  let Zs : ℝ → edp079H02CurvatureCompletion hL := fun t => Z (t + a)
  let ZN : ℕ → ℝ → edp079H02CurvatureCompletion hL := fun n t => ZM (n + N) (t + a)
  have hZs : Continuous Zs := hZ.comp (continuous_id.add continuous_const)
  have hZN (n : ℕ) : Continuous (ZN n) := by
    have hcd : ContDiff ℝ ∞ (ZM (n + N)) :=
      (edp079P4TimeMollifier (n + N)).hasCompactSupport_normed.contDiff_convolution_left
        (ContinuousLinearMap.lsmul ℝ ℝ) (edp079P4TimeMollifier (n + N)).contDiff_normed
        hZ.locallyIntegrable
    exact hcd.continuous.comp (continuous_id.add continuous_const)
  have hZconv' : ∀ ε > 0, ∃ M : ℕ, ∀ n ≥ M, ∀ t ∈ Set.Icc (0 : ℝ) (b - a),
      dist (ZN n t) (Zs t) < ε := by
    intro ε hε
    obtain ⟨M, hM⟩ := hZconv ε hε
    exact ⟨M, fun n hn t ht =>
      hM (n + N) (by omega) (t + a) ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  obtain ⟨M, hm, hp, hM⟩ :=
    edp079P4_canonical_slopes_converge_in_measure hL Zs ZN hZs hZN hZconv'
  have hint := edp079P4_cubic_velocity_work_integrable_of_L4 hm hp hM hw hk hq
  exact ⟨N, q, qN, hradius, hqs, hqNs, hq,
    hint.1, hint.2,
    edp079P4_cubic_velocity_work_tendsto_of_L4 hm hp hM hw hk hq⟩

#print axioms edp079P4_mollified_cubic_work_tendsto_interior

/-- The mollified energy rate can be expressed using the canonical
joint curvature representative and any representative of the velocity
lift on the corresponding spatial slice. -/
theorem edp079P4_mollified_induration_balance_canonical_work
    {L T : ℝ} (hL : 0 < L) (hT : 0 ≤ T) (c : ℝ)
    (Z : ℝ → edp079H02CurvatureCompletion hL)
    (P Q K : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hZ : Continuous Z) (hPc : Continuous P)
    (hP : AbsolutelyContinuousOnInterval P 0 T)
    (hQ : MemLp Q 2 (edp079P4SpaceMeasure T))
    (hK : MemLp K 2 (edp079P4SpaceMeasure T))
    (hder : ∀ᵐ r, r ∈ Set.Icc (0 : ℝ) T → HasDerivAt P (Q r) r)
    (hPZ : ∀ᵐ r ∂edp079P4SpaceMeasure T,
      P r = edp079H02CurvatureCompletionToSlopeLp hL (Z r))
    (hKZ : ∀ᵐ r ∂edp079P4SpaceMeasure T,
      (Z r : Lp ℝ 2 (edp079P4SpaceMeasure L)) =
        (edp079H1GradientForce hL (K r) : Lp ℝ 2 (edp079P4SpaceMeasure L)))
    (n : ℕ) :
    ∃ R : ℝ → ℝ, Continuous R ∧
      (∀ a b, edp079SpectralIndurationEnergy (ε := 1) hL c
            (edp079P4_curvature_phase hL (((edp079P4TimeMollifier n).normed volume
              ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Z) b)) -
          edp079SpectralIndurationEnergy (ε := 1) hL c
            (edp079P4_curvature_phase hL (((edp079P4TimeMollifier n).normed volume
              ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Z) a)) =
          ∫ t in a..b, R t) ∧
      ∀ t, (edp079P4TimeMollifier n).rOut < t →
        t + (edp079P4TimeMollifier n).rOut < T →
        ∀ q : ℝ → ℝ, q =ᵐ[edp079P4SpaceMeasure L]
          (((edp079P4TimeMollifier n).normed volume
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
              (Set.Icc (0 : ℝ) T).indicator Q) t) →
        let z := ((edp079P4TimeMollifier n).normed volume
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Z) t
        let k := ((edp079P4TimeMollifier n).normed volume
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            (Set.Icc (0 : ℝ) T).indicator K) t
        let p := edp079SpectralSlopeBounded (ε := 1) hL (edp079P4_curvature_phase hL z)
        let w := edp079P4_spatialLpRepresentative
          (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) (-k)
        R t = -c * ∫ x in (0 : ℝ)..L,
          (p x * w x ^ 2 + p x ^ 2 * deriv w x) * q x := by
  obtain ⟨R, hR, hbalance, hwork⟩ :=
    edp079P4_mollified_induration_balance_with_spatial_work hL hT c Z P Q K
      hZ hPc hP hQ hK hder hPZ hKZ n
  refine ⟨R, hR, hbalance, ?_⟩
  intro t ht0 htT q hq
  obtain ⟨p₀, w₀, q₀, hp₀, hw₀, hq₀, hk₀, hrate⟩ := hwork t ht0 htT
  let z := ((edp079P4TimeMollifier n).normed volume
    ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Z) t
  let k := ((edp079P4TimeMollifier n).normed volume
    ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (Set.Icc (0 : ℝ) T).indicator K) t
  let p := edp079SpectralSlopeBounded (ε := 1) hL (edp079P4_curvature_phase hL z)
  let w := edp079P4_spatialLpRepresentative (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) (-k)
  have hp : p₀ =ᵐ[edp079P4SpaceMeasure L] p := by
    have hs := edp079_spectral_slope_bounded_ae (ε := 1) hL (edp079P4_curvature_phase hL z)
    rw [edp079P4_curvature_phase_curvature] at hs
    exact hp₀.trans hs
  have hpivot : (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) =
      (edp079H1GradientForce hL k : Lp ℝ 2 (edp079P4SpaceMeasure L)) :=
    edp079P4_interior_mollified_clamped_curvature_pivot hL Z K hZ hK hKZ
      n ht0.le htT.le
  have hweak : EDP079DistributionalDerivative
      (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) (-k) := by
    rw [hpivot]
    exact edp079H1_gradientForce_distributional_derivative hL k
  have hw := edp079P4_spatialLpRepresentative_spec hL
    (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) (-k) hweak
  have hweq : w₀ =ᵐ[edp079P4SpaceMeasure L] w := hw₀.trans hw.2.1.symm
  have hqeq : q₀ =ᵐ[edp079P4SpaceMeasure L] q := hq₀.trans hq.symm
  have hi :
      (∫ x in (0 : ℝ)..L, (p₀ x * w₀ x ^ 2 + p₀ x ^ 2 * deriv w₀ x) * q₀ x) =
        ∫ x in (0 : ℝ)..L, (p x * w x ^ 2 + p x ^ 2 * deriv w x) * q x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hp,
      (ae_restrict_iff' measurableSet_Icc).1 hweq,
      (ae_restrict_iff' measurableSet_Icc).1 hqeq, hk₀, hw.2.2] with x hp' hw' hq' hd₀ hd hx
    have hxI : x ∈ Set.Icc (0 : ℝ) L := by
      simpa only [Set.uIcc_of_le hL.le] using Set.uIoc_subset_uIcc hx
    rw [hp' hxI, hw' hxI, hq' hxI, (hd₀ hxI).deriv, (hd hxI).deriv]
  rw [hrate, hi]

#print axioms edp079P4_mollified_induration_balance_canonical_work

/-- A spatially integrated energy rate on an interior window equals
the corresponding translated space-time work. -/
theorem edp079P4_shifted_energy_rate_eq_spacetime_work
    {L a b : ℝ} (hab : a ≤ b) (c : ℝ)
    (R : ℝ → ℝ) (J : ℝ × ℝ → ℝ)
    (hJ : Integrable J (edp079P3SpacetimeMeasure (b - a) L))
    (hR : ∀ᵐ t ∂edp079P4SpaceMeasure (b - a),
      R (t + a) = -c * ∫ x, J (t, x) ∂edp079P4SpaceMeasure L) :
    (∫ t in a..b, R t) = -c * ∫ z, J z ∂edp079P3SpacetimeMeasure (b - a) L := by
  have hshift : (∫ t in a..b, R t) = ∫ t in (0 : ℝ)..(b - a), R (t + a) := by
    simpa only [zero_add, sub_add_cancel] using
      (intervalIntegral.integral_comp_add_right R a (a := 0) (b := b - a)).symm
  rw [hshift, intervalIntegral.integral_of_le (sub_nonneg.mpr hab),
    ← integral_Icc_eq_integral_Ioc]
  change (∫ t, R (t + a) ∂edp079P4SpaceMeasure (b - a)) = _
  rw [integral_congr_ae hR, integral_const_mul]
  change -c * (∫ t, ∫ x, J (t, x) ∂edp079P4SpaceMeasure L
      ∂edp079P4SpaceMeasure (b - a)) = _
  rw [edp079P3SpacetimeMeasure] at hJ ⊢
  rw [integral_prod _ hJ]

#print axioms edp079P4_shifted_energy_rate_eq_spacetime_work

/-- Integrated induration balance for a regularized trajectory with
explicit spatial representatives and integrable cubic work. -/
theorem edp079P4_regularized_induration_energy_balance
    {L : ℝ} (hL : 0 < L) (c a b : ℝ)
    (Z V : ℝ → edp079H02CurvatureCompletion hL)
    (p w q : ℝ → ℝ → ℝ)
    (hZ : ∀ t ∈ Set.uIcc a b, HasDerivAt Z (V t) t)
    (hp : ∀ t ∈ Set.uIcc a b, AbsolutelyContinuousOnInterval (p t) 0 L)
    (hw : ∀ t ∈ Set.uIcc a b, AbsolutelyContinuousOnInterval (w t) 0 L)
    (hq : ∀ t ∈ Set.uIcc a b, AbsolutelyContinuousOnInterval (q t) 0 L)
    (hpder : ∀ t ∈ Set.uIcc a b, ∀ᵐ x,
      x ∈ Set.Icc (0 : ℝ) L → HasDerivAt (p t) (w t x) x)
    (hq0 : ∀ t ∈ Set.uIcc a b, q t 0 = 0)
    (hqL : ∀ t ∈ Set.uIcc a b, q t L = 0)
    (hpLp : ∀ t ∈ Set.uIcc a b,
      (edp079H02CurvatureCompletionToSlopeLp hL (Z t) : ℝ → ℝ)
        =ᵐ[edp079P4SpaceMeasure L] p t)
    (hwLp : ∀ t ∈ Set.uIcc a b,
      ((Z t : Lp ℝ 2 (edp079P4SpaceMeasure L)) : ℝ → ℝ)
        =ᵐ[edp079P4SpaceMeasure L] w t)
    (hqLp : ∀ t ∈ Set.uIcc a b,
      (edp079H02CurvatureCompletionToSlopeLp hL (V t) : ℝ → ℝ)
        =ᵐ[edp079P4SpaceMeasure L] q t)
    (hrLp : ∀ t ∈ Set.uIcc a b,
      ((V t : Lp ℝ 2 (edp079P4SpaceMeasure L)) : ℝ → ℝ)
        =ᵐ[edp079P4SpaceMeasure L] deriv (q t))
    (hint : IntervalIntegrable (fun t => -c * ∫ x in (0 : ℝ)..L,
      (p t x * w t x ^ 2 + p t x ^ 2 * deriv (w t) x) * q t x) volume a b) :
    edp079SpectralIndurationEnergy (ε := 1) hL c
        (edp079P4_curvature_phase hL (Z b)) -
      edp079SpectralIndurationEnergy (ε := 1) hL c
        (edp079P4_curvature_phase hL (Z a)) =
      -c * ∫ t in a..b, ∫ x in (0 : ℝ)..L,
        (p t x * w t x ^ 2 + p t x ^ 2 * deriv (w t) x) * q t x := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => edp079P4_regularized_induration_energy_hasDerivAt hL c Z t (V t)
      (hZ t ht) (p t) (w t) (q t) (hp t ht) (hw t ht) (hq t ht)
      (hpder t ht) (hq0 t ht) (hqL t ht) (hpLp t ht) (hwLp t ht)
      (hqLp t ht) (hrLp t ht)) hint
  rw [intervalIntegral.integral_const_mul] at h
  exact h.symm

#print axioms edp079P4_regularized_induration_energy_balance

/-- Passing to the limit in regularized balances requires convergence
only of the endpoint states and the integrated cubic works. -/
theorem edp079P4_induration_balance_of_regularized_limits
    {L : ℝ} (hL : 0 < L) (c : ℝ)
    (za zb : edp079H02CurvatureCompletion hL)
    (zaN zbN : ℕ → edp079H02CurvatureCompletion hL)
    (workN : ℕ → ℝ) (work : ℝ)
    (ha : Tendsto zaN atTop (𝓝 za))
    (hb : Tendsto zbN atTop (𝓝 zb))
    (hwork : Tendsto workN atTop (𝓝 work))
    (hbalance : ∀ n,
      edp079SpectralIndurationEnergy (ε := 1) hL c
          (edp079P4_curvature_phase hL (zbN n)) -
        edp079SpectralIndurationEnergy (ε := 1) hL c
          (edp079P4_curvature_phase hL (zaN n)) = -c * workN n) :
    edp079SpectralIndurationEnergy (ε := 1) hL c
        (edp079P4_curvature_phase hL zb) -
      edp079SpectralIndurationEnergy (ε := 1) hL c
        (edp079P4_curvature_phase hL za) = -c * work := by
  have henergy : Continuous (fun z : edp079H02CurvatureCompletion hL =>
      edp079SpectralIndurationEnergy (ε := 1) hL c
        (edp079P4_curvature_phase hL z)) := by
    have hc : Continuous (edp079SpectralIndurationEnergy (ε := 1) hL c) :=
      continuous_iff_continuousAt.mpr fun X =>
        (edp079_spectral_induration_energy_hasFDerivAt (ε := 1) hL c X).continuousAt
    exact hc.comp (edp079P4_curvature_phase_continuous hL)
  have hleft := (henergy.continuousAt.tendsto.comp hb).sub
    (henergy.continuousAt.tendsto.comp ha)
  have hright : Tendsto (fun n => -c * workN n) atTop (𝓝 (-c * work)) :=
    tendsto_const_nhds.mul hwork
  have hleft' : Tendsto (fun n => -c * workN n) atTop
      (𝓝 (edp079SpectralIndurationEnergy (ε := 1) hL c
          (edp079P4_curvature_phase hL zb) -
        edp079SpectralIndurationEnergy (ε := 1) hL c
          (edp079P4_curvature_phase hL za))) := by
    simpa only [Function.comp_def, hbalance] using hleft
  exact tendsto_nhds_unique hleft' hright

#print axioms edp079P4_induration_balance_of_regularized_limits

/-- The weak induration energy satisfies its chain rule on every closed
strictly interior time window, with a jointly measurable velocity lift. -/
theorem edp079P4_weak_induration_balance_interior
    {L T a b : ℝ} (hL : 0 < L) (ha : 0 < a) (hab : a ≤ b) (hb : b < T)
    (c : ℝ) (Z : ℝ → edp079H02CurvatureCompletion hL)
    (P Q K : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hZ : Continuous Z) (hPc : Continuous P)
    (hP : AbsolutelyContinuousOnInterval P 0 T)
    (hQ : MemLp Q 2 (edp079P4SpaceMeasure T))
    (hK : MemLp K 2 (edp079P4SpaceMeasure T))
    (hder : ∀ᵐ r, r ∈ Set.Icc (0 : ℝ) T → HasDerivAt P (Q r) r)
    (hPZ : ∀ᵐ r ∂edp079P4SpaceMeasure T,
      P r = edp079H02CurvatureCompletionToSlopeLp hL (Z r))
    (hKZ : ∀ᵐ r ∂edp079P4SpaceMeasure T,
      (Z r : Lp ℝ 2 (edp079P4SpaceMeasure L)) =
        (edp079H1GradientForce hL (K r) : Lp ℝ 2 (edp079P4SpaceMeasure L)))
    (hZconv : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc (0 : ℝ) T,
      dist (((edp079P4TimeMollifier n).normed volume
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Z) t) (Z t) < ε) :
    ∃ q : ℝ × ℝ → ℝ,
      (∀ t, q ∘ Prod.mk t =ᵐ[edp079P4SpaceMeasure L]
        ((Set.Icc (0 : ℝ) T).indicator Q (t + a) :
          Lp ℝ 2 (edp079P4SpaceMeasure L))) ∧
      let p : ℝ × ℝ → ℝ := fun z => edp079SpectralSlopeBounded (ε := 1) hL
        (edp079P4_curvature_phase hL (Z (z.1 + a))) z.2
      let w : ℝ × ℝ → ℝ := fun z => edp079P4_spatialLpRepresentative
        (Z (z.1 + a) : Lp ℝ 2 (edp079P4SpaceMeasure L))
        (-(Set.Icc (0 : ℝ) T).indicator K (z.1 + a)) z.2
      Integrable (fun z => (p z * w z ^ 2 +
        p z ^ 2 * deriv (fun x => w (z.1, x)) z.2) * q z)
        (edp079P3SpacetimeMeasure (b - a) L) ∧
      edp079SpectralIndurationEnergy (ε := 1) hL c
          (edp079P4_curvature_phase hL (Z b)) -
        edp079SpectralIndurationEnergy (ε := 1) hL c
          (edp079P4_curvature_phase hL (Z a)) =
        -c * ∫ z, (p z * w z ^ 2 +
          p z ^ 2 * deriv (fun x => w (z.1, x)) z.2) * q z
          ∂edp079P3SpacetimeMeasure (b - a) L := by
  let : CompleteSpace (edp079H02CurvatureCompletion hL) :=
    edp079H02_curvatureCompletion_complete hL
  let ZM : ℕ → ℝ → edp079H02CurvatureCompletion hL := fun n =>
    (edp079P4TimeMollifier n).normed volume
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Z
  let KM : ℕ → ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L) := fun n =>
    (edp079P4TimeMollifier n).normed volume
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (Set.Icc (0 : ℝ) T).indicator K
  obtain ⟨N, q, qN, hradius, hqs, hqNs, hq, hintN, hint, hwork⟩ :=
    edp079P4_mollified_cubic_work_tendsto_interior hL ha hab hb Z K Q
      hZ hK hQ hKZ hZconv
  let p : ℝ × ℝ → ℝ := fun z => edp079SpectralSlopeBounded (ε := 1) hL
    (edp079P4_curvature_phase hL (Z (z.1 + a))) z.2
  let pN : ℕ → ℝ × ℝ → ℝ := fun n z => edp079SpectralSlopeBounded (ε := 1) hL
    (edp079P4_curvature_phase hL (ZM (n + N) (z.1 + a))) z.2
  let w : ℝ × ℝ → ℝ := fun z => edp079P4_spatialLpRepresentative
    (Z (z.1 + a) : Lp ℝ 2 (edp079P4SpaceMeasure L))
    (-(Set.Icc (0 : ℝ) T).indicator K (z.1 + a)) z.2
  let wN : ℕ → ℝ × ℝ → ℝ := fun n z => edp079P4_spatialLpRepresentative
    (ZM (n + N) (z.1 + a) : Lp ℝ 2 (edp079P4SpaceMeasure L))
    (-KM (n + N) (z.1 + a)) z.2
  let J : ℝ × ℝ → ℝ := fun z =>
    (p z * w z ^ 2 + p z ^ 2 * deriv (fun x => w (z.1, x)) z.2) * q z
  let JN : ℕ → ℝ × ℝ → ℝ := fun n z =>
    (pN n z * wN n z ^ 2 + pN n z ^ 2 * deriv (fun x => wN n (z.1, x)) z.2) * qN n z
  have hT : 0 ≤ T := by linarith
  have hba : b ∈ Set.Icc (0 : ℝ) T := ⟨by linarith, by linarith⟩
  have haa : a ∈ Set.Icc (0 : ℝ) T := ⟨ha.le, by linarith⟩
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
      Tendsto (fun n => ZM (n + N) t) atTop (𝓝 (Z t)) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨M, hM⟩ := hZconv ε hε
    exact ⟨M, fun n hn => hM (n + N) (by omega) t ht⟩
  have hbalance (n : ℕ) :
      edp079SpectralIndurationEnergy (ε := 1) hL c
          (edp079P4_curvature_phase hL (ZM (n + N) b)) -
        edp079SpectralIndurationEnergy (ε := 1) hL c
          (edp079P4_curvature_phase hL (ZM (n + N) a)) =
        -c * ∫ z, JN n z ∂edp079P3SpacetimeMeasure (b - a) L := by
    obtain ⟨R, _, hRbalance, hRwork⟩ :=
      edp079P4_mollified_induration_balance_canonical_work hL hT c Z P Q K
        hZ hPc hP hQ hK hder hPZ hKZ (n + N)
    have hrate : ∀ᵐ t ∂edp079P4SpaceMeasure (b - a),
        R (t + a) = -c * ∫ x, JN n (t, x) ∂edp079P4SpaceMeasure L := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have hr := hradius n
      have hr0 : (edp079P4TimeMollifier (n + N)).rOut < t + a := by
        have h := hr.trans_le (min_le_left a (T - b))
        linarith [ht.1]
      have hrT : t + a + (edp079P4TimeMollifier (n + N)).rOut < T := by
        have h := hr.trans_le (min_le_right a (T - b))
        linarith [ht.2]
      have h := hRwork (t + a) hr0 hrT (fun x => qN n (t, x)) (hqNs n t)
      change R (t + a) = -c * ∫ x in (0 : ℝ)..L, JN n (t, x) at h
      rw [intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc] at h
      exact h
    exact (hRbalance a b).trans
      (edp079P4_shifted_energy_rate_eq_spacetime_work hab c R (JN n) (hintN n) hrate)
  have hfinal := edp079P4_induration_balance_of_regularized_limits hL c
    (Z a) (Z b) (fun n => ZM (n + N) a) (fun n => ZM (n + N) b)
    (fun n => ∫ z, JN n z ∂edp079P3SpacetimeMeasure (b - a) L)
    (∫ z, J z ∂edp079P3SpacetimeMeasure (b - a) L)
    (hpoint a haa) (hpoint b hba) hwork hbalance
  exact ⟨q, hqs, hint, hfinal⟩

#print axioms edp079P4_weak_induration_balance_interior

/-- The weak curvature and velocity admit a common space-time representative
whose complete cubic work is integrable on the whole time interval. -/
theorem edp079P4_global_cubic_work_integrable
    {L T : ℝ} (hL : 0 < L)
    (Z : ℝ → edp079H02CurvatureCompletion hL)
    (K Q : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hZ : Continuous Z)
    (hK : MemLp K 2 (edp079P4SpaceMeasure T))
    (hQ : MemLp Q 2 (edp079P4SpaceMeasure T))
    (hrel : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      (Z t : Lp ℝ 2 (edp079P4SpaceMeasure L)) =
        (edp079H1GradientForce hL (K t) : Lp ℝ 2 (edp079P4SpaceMeasure L))) :
    ∃ q : ℝ × ℝ → ℝ,
      MemLp q 2 (edp079P3SpacetimeMeasure T L) ∧
      (∀ t, q ∘ Prod.mk t =ᵐ[edp079P4SpaceMeasure L] Q t) ∧
      let p : ℝ × ℝ → ℝ := fun z => edp079SpectralSlopeBounded (ε := 1) hL
        (edp079P4_curvature_phase hL (Z z.1)) z.2
      let w : ℝ × ℝ → ℝ := fun z => edp079P4_spatialLpRepresentative
        (Z z.1 : Lp ℝ 2 (edp079P4SpaceMeasure L)) (-K z.1) z.2
      Integrable (fun z => (p z * w z ^ 2 +
        p z ^ 2 * deriv (fun x => w (z.1, x)) z.2) * q z)
        (edp079P3SpacetimeMeasure T L) := by
  let F : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L) := fun t => Z t
  let G : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L) := fun t => -K t
  let w : ℝ × ℝ → ℝ := fun z => edp079P4_spatialLpRepresentative (F z.1) (G z.1) z.2
  let k : ℝ × ℝ → ℝ := fun z => deriv (fun x => w (z.1, x)) z.2
  have hweak : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      EDP079DistributionalDerivative (F t) (G t) := by
    filter_upwards [hrel] with t ht
    change EDP079DistributionalDerivative (Z t : Lp ℝ 2 (edp079P4SpaceMeasure L)) (-K t)
    rw [ht]
    exact edp079H1_gradientForce_distributional_derivative hL (K t)
  have hF : AEStronglyMeasurable F (edp079P4SpaceMeasure T) :=
    (continuous_subtype_val.comp hZ).aestronglyMeasurable
  have hw : MemLp w 4 (edp079P3SpacetimeMeasure T L) :=
    edp079P4_clamped_curvature_joint_memLp_four hL Z G hZ hK.neg hweak
  have hk : MemLp k 2 (edp079P3SpacetimeMeasure T L) :=
    (edp079P4_joint_representative_gradient_L2 hL F G hF hK.neg hweak).1
  obtain ⟨q, hq, hqs⟩ := edp079P4_bochner_L2_joint_representative hL Q hQ
  obtain ⟨M, hm, hp, hM⟩ :=
    edp079P4_canonical_slopes_converge_in_measure hL Z (fun _ => Z)
      hZ (fun _ => hZ) (by
        intro ε hε
        exact ⟨0, fun _ _ _ _ => by simpa only [dist_self] using hε⟩)
  have hwstrong : EDP079P4StrongLimit (edp079P3SpacetimeMeasure T L) 4
      (fun _ => w) w := ⟨fun _ => hw, hw, by simp⟩
  have hkstrong : EDP079P4StrongLimit (edp079P3SpacetimeMeasure T L) 2
      (fun _ => k) k := ⟨fun _ => hk, hk, by simp⟩
  have hqstrong : EDP079P4StrongLimit (edp079P3SpacetimeMeasure T L) 2
      (fun _ => q) q := ⟨fun _ => hq, hq, by simp⟩
  exact ⟨q, hq, hqs,
    (edp079P4_cubic_velocity_work_integrable_of_L4 hm hp hM hwstrong hkstrong hqstrong).2⟩

#print axioms edp079P4_global_cubic_work_integrable

/-- A continuous energy and an integrable global rate extend every
interior balance to both endpoints. -/
theorem edp079P4_extend_interior_balance_to_endpoints
    {T : ℝ} (hT : 0 < T) (E r : ℝ → ℝ)
    (hE : Continuous E) (hr : Integrable r volume)
    (hbal : ∀ a b, 0 < a → a ≤ b → b < T →
      E b - E a = ∫ t in a..b, r t) :
    ∀ a b, a ∈ Set.Icc (0 : ℝ) T → b ∈ Set.Icc (0 : ℝ) T →
      E b - E a = ∫ t in a..b, r t := by
  let F : ℝ → ℝ := fun t => E t - ∫ s in (0 : ℝ)..t, r s
  let m := T / 2
  have hm : m ∈ Set.Ioo (0 : ℝ) T := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hF : Continuous F :=
    hE.sub (intervalIntegral.continuous_primitive (fun _ _ => hr.intervalIntegrable) 0)
  have hinner : Set.EqOn F (fun _ => F m) (Set.Ioo (0 : ℝ) T) := by
    intro t ht
    have hdiff : E t - E m = ∫ s in m..t, r s := by
      rcases le_total m t with hmt | htm
      · exact hbal m t hm.1 hmt ht.2
      · have h := hbal t m ht.1 htm hm.2
        rw [intervalIntegral.integral_symm] at h
        linarith
    have hint := intervalIntegral.integral_interval_sub_left
      (hr.intervalIntegrable (a := 0) (b := t))
      (hr.intervalIntegrable (a := 0) (b := m))
    dsimp only [F]
    linarith
  have hclosed : Set.EqOn F (fun _ => F m) (Set.Icc (0 : ℝ) T) := by
    have h := hinner.closure hF continuous_const
    simpa only [closure_Ioo (ne_of_lt hT)] using h
  intro a b ha hb
  have heq : F b = F a := (hclosed hb).trans (hclosed ha).symm
  have hint := intervalIntegral.integral_interval_sub_left
    (hr.intervalIntegrable (a := 0) (b := b))
    (hr.intervalIntegrable (a := 0) (b := a))
  dsimp only [F] at heq
  linarith

#print axioms edp079P4_extend_interior_balance_to_endpoints

/-- The weak induration chain rule holds on the closed time interval,
including both endpoints, for one globally integrable cubic work. -/
theorem edp079P4_weak_induration_balance_global
    {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (c : ℝ) (Z : ℝ → edp079H02CurvatureCompletion hL)
    (P Q K : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hZ : Continuous Z) (hPc : Continuous P)
    (hP : AbsolutelyContinuousOnInterval P 0 T)
    (hQ : MemLp Q 2 (edp079P4SpaceMeasure T))
    (hK : MemLp K 2 (edp079P4SpaceMeasure T))
    (hder : ∀ᵐ r, r ∈ Set.Icc (0 : ℝ) T → HasDerivAt P (Q r) r)
    (hPZ : ∀ᵐ r ∂edp079P4SpaceMeasure T,
      P r = edp079H02CurvatureCompletionToSlopeLp hL (Z r))
    (hKZ : ∀ᵐ r ∂edp079P4SpaceMeasure T,
      (Z r : Lp ℝ 2 (edp079P4SpaceMeasure L)) =
        (edp079H1GradientForce hL (K r) : Lp ℝ 2 (edp079P4SpaceMeasure L))) :
    ∃ q : ℝ × ℝ → ℝ,
      MemLp q 2 (edp079P3SpacetimeMeasure T L) ∧
      (∀ t, q ∘ Prod.mk t =ᵐ[edp079P4SpaceMeasure L] Q t) ∧
      let p : ℝ × ℝ → ℝ := fun z => edp079SpectralSlopeBounded (ε := 1) hL
        (edp079P4_curvature_phase hL (Z z.1)) z.2
      let w : ℝ × ℝ → ℝ := fun z => edp079P4_spatialLpRepresentative
        (Z z.1 : Lp ℝ 2 (edp079P4SpaceMeasure L)) (-K z.1) z.2
      let J : ℝ × ℝ → ℝ := fun z => (p z * w z ^ 2 +
        p z ^ 2 * deriv (fun x => w (z.1, x)) z.2) * q z
      Integrable J (edp079P3SpacetimeMeasure T L) ∧
      ∀ a b, a ∈ Set.Icc (0 : ℝ) T → b ∈ Set.Icc (0 : ℝ) T →
        edp079SpectralIndurationEnergy (ε := 1) hL c
            (edp079P4_curvature_phase hL (Z b)) -
          edp079SpectralIndurationEnergy (ε := 1) hL c
            (edp079P4_curvature_phase hL (Z a)) =
        -c * ∫ t in a..b, ∫ x, J (t, x) ∂edp079P4SpaceMeasure L := by
  let : CompleteSpace (edp079H02CurvatureCompletion hL) :=
    edp079H02_curvatureCompletion_complete hL
  obtain ⟨q, hq, hqs, hJ⟩ :=
    edp079P4_global_cubic_work_integrable hL Z K Q hZ hK hQ hKZ
  let p : ℝ × ℝ → ℝ := fun z => edp079SpectralSlopeBounded (ε := 1) hL
    (edp079P4_curvature_phase hL (Z z.1)) z.2
  let w : ℝ × ℝ → ℝ := fun z => edp079P4_spatialLpRepresentative
    (Z z.1 : Lp ℝ 2 (edp079P4SpaceMeasure L)) (-K z.1) z.2
  let J : ℝ × ℝ → ℝ := fun z => (p z * w z ^ 2 +
    p z ^ 2 * deriv (fun x => w (z.1, x)) z.2) * q z
  let E : ℝ → ℝ := fun t => edp079SpectralIndurationEnergy (ε := 1) hL c
    (edp079P4_curvature_phase hL (Z t))
  let R : ℝ → ℝ := (Set.Icc (0 : ℝ) T).indicator
    (fun t => -c * ∫ x, J (t, x) ∂edp079P4SpaceMeasure L)
  have hE : Continuous E := by
    have hc : Continuous (edp079SpectralIndurationEnergy (ε := 1) hL c) :=
      continuous_iff_continuousAt.mpr fun X =>
        (edp079_spectral_induration_energy_hasFDerivAt (ε := 1) hL c X).continuousAt
    exact hc.comp ((edp079P4_curvature_phase_continuous hL).comp hZ)
  have hR : Integrable R volume := by
    have hJ' : Integrable J ((edp079P4SpaceMeasure T).prod (edp079P4SpaceMeasure L)) := hJ
    have hI : IntegrableOn
        (fun t => -c * ∫ x, J (t, x) ∂edp079P4SpaceMeasure L)
        (Set.Icc (0 : ℝ) T) volume := hJ'.integral_prod_left.const_mul (-c)
    exact hI.integrable_indicator measurableSet_Icc
  have hbal : ∀ a b, 0 < a → a ≤ b → b < T →
      E b - E a = ∫ t in a..b, R t := by
    intro a b ha hab hb
    obtain ⟨qa, hqa, hJa, hEa⟩ :=
      edp079P4_weak_induration_balance_interior hL ha hab hb c Z P Q K
        hZ hPc hP hQ hK hder hPZ hKZ
        (edp079P4_continuous_temporal_mollification_uniform Z hZ)
    let pa : ℝ × ℝ → ℝ := fun z => p (z.1 + a, z.2)
    let wa : ℝ × ℝ → ℝ := fun z => edp079P4_spatialLpRepresentative
      (Z (z.1 + a) : Lp ℝ 2 (edp079P4SpaceMeasure L))
      (-(Set.Icc (0 : ℝ) T).indicator K (z.1 + a)) z.2
    let Ja : ℝ × ℝ → ℝ := fun z => (pa z * wa z ^ 2 +
      pa z ^ 2 * deriv (fun x => wa (z.1, x)) z.2) * qa z
    have hrate : ∀ᵐ t ∂edp079P4SpaceMeasure (b - a),
        R (t + a) = -c * ∫ x, Ja (t, x) ∂edp079P4SpaceMeasure L := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have htT : t + a ∈ Set.Icc (0 : ℝ) T :=
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hqeq : (fun x => qa (t, x)) =ᵐ[edp079P4SpaceMeasure L]
          (fun x => q (t + a, x)) := by
        have h := hqa t
        rw [Set.indicator_of_mem htT Q] at h
        filter_upwards [h, hqs (t + a)] with x hx hy
        exact hx.trans hy.symm
      rw [show R (t + a) = -c * ∫ x, J (t + a, x) ∂edp079P4SpaceMeasure L
        from Set.indicator_of_mem htT _]
      congr 1
      apply integral_congr_ae
      filter_upwards [hqeq] with x hx
      simp only [J, Ja, pa, p, w, wa, Set.indicator_of_mem htT K, hx]
    have hrateInt :=
      edp079P4_shifted_energy_rate_eq_spacetime_work hab c R Ja hJa hrate
    exact hEa.trans hrateInt.symm
  have hglobal := edp079P4_extend_interior_balance_to_endpoints hT E R hE hR hbal
  refine ⟨q, hq, hqs, hJ, ?_⟩
  intro a b ha hb
  have h := hglobal a b ha hb
  have hind : ∀ t ∈ Set.uIcc a b, R t =
      -c * ∫ x, J (t, x) ∂edp079P4SpaceMeasure L := by
    intro t ht
    apply Set.indicator_of_mem _ _
    rcases le_total a b with hab | hba
    · rw [Set.uIcc_of_le hab] at ht
      exact ⟨le_trans ha.1 ht.1, le_trans ht.2 hb.2⟩
    · rw [Set.uIcc_of_ge hba] at ht
      exact ⟨le_trans hb.1 ht.1, le_trans ht.2 ha.2⟩
  rw [intervalIntegral.integral_congr hind, intervalIntegral.integral_const_mul] at h
  exact h

#print axioms edp079P4_weak_induration_balance_global

/-- A continuous clamped curvature trace supplies the extension and
mollifier convergence needed for the global induration chain rule. -/
theorem edp079P4_weak_induration_balance_global_of_trace
    {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (c : ℝ) (Z : ℝ → edp079H02CurvatureCompletion hL)
    (P Q K : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hZ : ContinuousOn Z (Set.Icc (0 : ℝ) T)) (hPc : Continuous P)
    (hP : AbsolutelyContinuousOnInterval P 0 T)
    (hQ : MemLp Q 2 (edp079P4SpaceMeasure T))
    (hK : MemLp K 2 (edp079P4SpaceMeasure T))
    (hder : ∀ᵐ r, r ∈ Set.Icc (0 : ℝ) T → HasDerivAt P (Q r) r)
    (hPZ : ∀ᵐ r ∂edp079P4SpaceMeasure T,
      P r = edp079H02CurvatureCompletionToSlopeLp hL (Z r))
    (hKZ : ∀ᵐ r ∂edp079P4SpaceMeasure T,
      (Z r : Lp ℝ 2 (edp079P4SpaceMeasure L)) =
        (edp079H1GradientForce hL (K r) : Lp ℝ 2 (edp079P4SpaceMeasure L))) :
    ∃ Zext : ℝ → edp079H02CurvatureCompletion hL,
      Continuous Zext ∧ (∀ t ∈ Set.Icc (0 : ℝ) T, Zext t = Z t) ∧
      ∃ q : ℝ × ℝ → ℝ,
        MemLp q 2 (edp079P3SpacetimeMeasure T L) ∧
        (∀ t, q ∘ Prod.mk t =ᵐ[edp079P4SpaceMeasure L] Q t) ∧
        let p : ℝ × ℝ → ℝ := fun z => edp079SpectralSlopeBounded (ε := 1) hL
          (edp079P4_curvature_phase hL (Zext z.1)) z.2
        let w : ℝ × ℝ → ℝ := fun z => edp079P4_spatialLpRepresentative
          (Zext z.1 : Lp ℝ 2 (edp079P4SpaceMeasure L)) (-K z.1) z.2
        let J : ℝ × ℝ → ℝ := fun z => (p z * w z ^ 2 +
          p z ^ 2 * deriv (fun x => w (z.1, x)) z.2) * q z
        Integrable J (edp079P3SpacetimeMeasure T L) ∧
        ∀ a b, a ∈ Set.Icc (0 : ℝ) T → b ∈ Set.Icc (0 : ℝ) T →
          edp079SpectralIndurationEnergy (ε := 1) hL c
              (edp079P4_curvature_phase hL (Z b)) -
            edp079SpectralIndurationEnergy (ε := 1) hL c
              (edp079P4_curvature_phase hL (Z a)) =
          -c * ∫ t in a..b, ∫ x, J (t, x) ∂edp079P4SpaceMeasure L := by
  obtain ⟨Zext, hZext, hsame, _, _, _⟩ :=
    edp079P4_clamped_curvature_temporal_mollification hL hT.le Z hZ
  have hPZext : ∀ᵐ r ∂edp079P4SpaceMeasure T,
      P r = edp079H02CurvatureCompletionToSlopeLp hL (Zext r) := by
    filter_upwards [hPZ, ae_restrict_mem measurableSet_Icc] with r hr hrt
    simpa only [hsame r hrt] using hr
  have hKZext : ∀ᵐ r ∂edp079P4SpaceMeasure T,
      (Zext r : Lp ℝ 2 (edp079P4SpaceMeasure L)) =
        (edp079H1GradientForce hL (K r) : Lp ℝ 2 (edp079P4SpaceMeasure L)) := by
    filter_upwards [hKZ, ae_restrict_mem measurableSet_Icc] with r hr hrt
    simpa only [hsame r hrt] using hr
  obtain ⟨q, hq, hqs, hJ, hbalance⟩ :=
    edp079P4_weak_induration_balance_global hL hT c Zext P Q K
      hZext hPc hP hQ hK hder hPZext hKZext
  refine ⟨Zext, hZext, hsame, q, hq, hqs, hJ, ?_⟩
  intro a b ha hb
  simpa only [hsame a ha, hsame b hb] using hbalance a b ha hb

#print axioms edp079P4_weak_induration_balance_global_of_trace

/-- The canonical fields used in the global chain rule agree with the
physical space-time fields when their Bochner slices agree. -/
theorem edp079P4_canonical_induration_fields_eq_physical
    {L T : ℝ} (hL : 0 < L)
    (Z : ℝ → edp079H02CurvatureCompletion hL)
    (P Q K : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (p w k q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (qc : ℝ × ℝ → ℝ)
    (hZ : Continuous Z)
    (hK : MemLp K 2 (edp079P4SpaceMeasure T))
    (hqc : MemLp qc 2 (edp079P3SpacetimeMeasure T L))
    (hqcs : ∀ t, qc ∘ Prod.mk t =ᵐ[edp079P4SpaceMeasure L] Q t)
    (hPZ : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      P t = edp079H02CurvatureCompletionToSlopeLp hL (Z t))
    (hKZ : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      (Z t : Lp ℝ 2 (edp079P4SpaceMeasure L)) =
        (edp079H1GradientForce hL (K t) : Lp ℝ 2 (edp079P4SpaceMeasure L)))
    (hps : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => p (t, x)) 2 (edp079P4SpaceMeasure L),
        P t = ht.toLp _)
    (hws : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => w (t, x)) 2 (edp079P4SpaceMeasure L),
        (Z t : Lp ℝ 2 (edp079P4SpaceMeasure L)) = ht.toLp _)
    (hks : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => k (t, x)) 2 (edp079P4SpaceMeasure L),
        -K t = ht.toLp _)
    (hqs : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => q (t, x)) 2 (edp079P4SpaceMeasure L),
        Q t = ht.toLp _) :
    (fun z : ℝ × ℝ => edp079SpectralSlopeBounded (ε := 1) hL
      (edp079P4_curvature_phase hL (Z z.1)) z.2)
        =ᵐ[edp079P3SpacetimeMeasure T L] p ∧
    (fun z : ℝ × ℝ => edp079P4_spatialLpRepresentative
      (Z z.1 : Lp ℝ 2 (edp079P4SpaceMeasure L)) (-K z.1) z.2)
        =ᵐ[edp079P3SpacetimeMeasure T L] w ∧
    (fun z : ℝ × ℝ => deriv (fun x => edp079P4_spatialLpRepresentative
      (Z z.1 : Lp ℝ 2 (edp079P4SpaceMeasure L)) (-K z.1) x) z.2)
        =ᵐ[edp079P3SpacetimeMeasure T L] k ∧
    qc =ᵐ[edp079P3SpacetimeMeasure T L] q := by
  let F : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L) := fun t => Z t
  let G : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L) := fun t => -K t
  have hF : AEStronglyMeasurable F (edp079P4SpaceMeasure T) :=
    (continuous_subtype_val.comp hZ).aestronglyMeasurable
  have hweak : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      EDP079DistributionalDerivative (F t) (G t) := by
    filter_upwards [hKZ] with t ht
    change EDP079DistributionalDerivative (Z t : Lp ℝ 2 (edp079P4SpaceMeasure L)) (-K t)
    rw [ht]
    exact edp079H1_gradientForce_distributional_derivative hL (K t)
  obtain ⟨_, hpm, _, _⟩ :=
    edp079P4_canonical_slopes_converge_in_measure hL Z (fun _ => Z)
      hZ (fun _ => hZ) (by
        intro ε hε
        exact ⟨0, fun _ _ _ _ => by simpa only [dist_self] using hε⟩)
  have hp' : (fun z : ℝ × ℝ => edp079SpectralSlopeBounded (ε := 1) hL
      (edp079P4_curvature_phase hL (Z z.1)) z.2)
        =ᵐ[edp079P3SpacetimeMeasure T L] p := by
    apply edp079P4_ae_eq_of_ae_spatial_slices _ _ (hpm 0)
      (Lp.memLp p).aestronglyMeasurable
    filter_upwards [hPZ, hps] with t hpt ht
    obtain ⟨ht, heq⟩ := ht
    have hs := edp079_spectral_slope_bounded_ae (ε := 1) hL
      (edp079P4_curvature_phase hL (Z t))
    rw [edp079P4_curvature_phase_curvature] at hs
    rw [← hpt, heq] at hs
    filter_upwards [hs, ht.coeFn_toLp] with x hx hy
    exact hx.symm.trans hy
  have hw' : (fun z : ℝ × ℝ => edp079P4_spatialLpRepresentative
      (F z.1) (G z.1) z.2) =ᵐ[edp079P3SpacetimeMeasure T L] w := by
    apply edp079P4_ae_eq_of_ae_spatial_slices _ _
      (edp079P4_spatialLpRepresentative_spacetime_measurable hL F G hF hK.neg.aestronglyMeasurable)
      (Lp.memLp w).aestronglyMeasurable
    filter_upwards [hweak, hws] with t ht hw
    obtain ⟨hw, heq⟩ := hw
    have hs := (edp079P4_spatialLpRepresentative_spec hL (F t) (G t) ht).2.1
    change (edp079P4_spatialLpRepresentative (F t) (G t)) =ᵐ[edp079P4SpaceMeasure L]
      (Z t : Lp ℝ 2 (edp079P4SpaceMeasure L)) at hs
    rw [heq] at hs
    exact hs.trans hw.coeFn_toLp
  have hk' : (fun z : ℝ × ℝ => deriv
      (edp079P4_spatialLpRepresentative (F z.1) (G z.1)) z.2)
        =ᵐ[edp079P3SpacetimeMeasure T L] k := by
    apply edp079P4_ae_eq_of_ae_spatial_slices _ _
      (edp079P4_spatialLpRepresentative_deriv_spacetime_measurable hL F G hF
        hK.neg.aestronglyMeasurable) (Lp.memLp k).aestronglyMeasurable
    filter_upwards [edp079P4_joint_weak_representative_gradient_slices hL F G hweak,
      hks] with t ht hk
    obtain ⟨hk, heq⟩ := hk
    change G t = hk.toLp _ at heq
    have hrep : (G t : ℝ → ℝ) =ᵐ[edp079P4SpaceMeasure L] fun x => k (t, x) := by
      rw [heq]
      exact hk.coeFn_toLp
    exact ht.trans hrep
  have hq' : qc =ᵐ[edp079P3SpacetimeMeasure T L] q := by
    apply edp079P4_ae_eq_of_ae_spatial_slices _ _
      hqc.aestronglyMeasurable (Lp.memLp q).aestronglyMeasurable
    filter_upwards [hqs] with t ht
    obtain ⟨ht, heq⟩ := ht
    have hs := hqcs t
    rw [heq] at hs
    exact hs.trans ht.coeFn_toLp
  exact ⟨hp', hw', hk', hq'⟩

#print axioms edp079P4_canonical_induration_fields_eq_physical

/-- The global induration chain rule uses the original physical
space-time fields whenever their slices agree with the weak traces. -/
theorem edp079P4_weak_induration_balance_physical
    {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (c : ℝ) (Z : ℝ → edp079H02CurvatureCompletion hL)
    (P Q K : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (p w k q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hZ : Continuous Z) (hPc : Continuous P)
    (hP : AbsolutelyContinuousOnInterval P 0 T)
    (hQ : MemLp Q 2 (edp079P4SpaceMeasure T))
    (hK : MemLp K 2 (edp079P4SpaceMeasure T))
    (hder : ∀ᵐ r, r ∈ Set.Icc (0 : ℝ) T → HasDerivAt P (Q r) r)
    (hPZ : ∀ᵐ r ∂edp079P4SpaceMeasure T,
      P r = edp079H02CurvatureCompletionToSlopeLp hL (Z r))
    (hKZ : ∀ᵐ r ∂edp079P4SpaceMeasure T,
      (Z r : Lp ℝ 2 (edp079P4SpaceMeasure L)) =
        (edp079H1GradientForce hL (K r) : Lp ℝ 2 (edp079P4SpaceMeasure L)))
    (hps : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => p (t, x)) 2 (edp079P4SpaceMeasure L), P t = ht.toLp _)
    (hws : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => w (t, x)) 2 (edp079P4SpaceMeasure L),
        (Z t : Lp ℝ 2 (edp079P4SpaceMeasure L)) = ht.toLp _)
    (hks : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => k (t, x)) 2 (edp079P4SpaceMeasure L), -K t = ht.toLp _)
    (hqs : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => q (t, x)) 2 (edp079P4SpaceMeasure L), Q t = ht.toLp _) :
    Integrable (fun z => (p z * w z ^ 2 + p z ^ 2 * k z) * q z)
        (edp079P3SpacetimeMeasure T L) ∧
      ∀ a b, a ∈ Set.Icc (0 : ℝ) T → b ∈ Set.Icc (0 : ℝ) T →
        edp079SpectralIndurationEnergy (ε := 1) hL c
            (edp079P4_curvature_phase hL (Z b)) -
          edp079SpectralIndurationEnergy (ε := 1) hL c
            (edp079P4_curvature_phase hL (Z a)) =
        -c * ∫ t in a..b, ∫ x,
          (p (t, x) * w (t, x) ^ 2 + p (t, x) ^ 2 * k (t, x)) * q (t, x)
          ∂edp079P4SpaceMeasure L := by
  obtain ⟨qc, hqc, hqcs, hJ, hbalance⟩ :=
    edp079P4_weak_induration_balance_global hL hT c Z P Q K
      hZ hPc hP hQ hK hder hPZ hKZ
  obtain ⟨hp, hw, hk, hq⟩ :=
    edp079P4_canonical_induration_fields_eq_physical hL Z P Q K p w k q qc
      hZ hK hqc hqcs hPZ hKZ hps hws hks hqs
  let pc : ℝ × ℝ → ℝ := fun z => edp079SpectralSlopeBounded (ε := 1) hL
    (edp079P4_curvature_phase hL (Z z.1)) z.2
  let wc : ℝ × ℝ → ℝ := fun z => edp079P4_spatialLpRepresentative
    (Z z.1 : Lp ℝ 2 (edp079P4SpaceMeasure L)) (-K z.1) z.2
  let Jc : ℝ × ℝ → ℝ := fun z => (pc z * wc z ^ 2 +
    pc z ^ 2 * deriv (fun x => wc (z.1, x)) z.2) * qc z
  let J : ℝ × ℝ → ℝ := fun z => (p z * w z ^ 2 + p z ^ 2 * k z) * q z
  have heq : Jc =ᵐ[edp079P3SpacetimeMeasure T L] J := by
    filter_upwards [hp, hw, hk, hq] with z hpz hwz hkz hqz
    simp only [Jc, J, pc, wc, hpz, hwz, hkz, hqz]
  have hJslices := Measure.ae_ae_of_ae_prod heq
  refine ⟨hJ.congr heq, ?_⟩
  intro a b ha hb
  have hInt : (∫ t in a..b, ∫ x, Jc (t, x) ∂edp079P4SpaceMeasure L) =
      ∫ t in a..b, ∫ x, J (t, x) ∂edp079P4SpaceMeasure L := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hJslices] with t ht htI
    have htT : t ∈ Set.Icc (0 : ℝ) T := by
      have ht' := Set.uIoc_subset_uIcc htI
      rcases le_total a b with hab | hba
      · rw [Set.uIcc_of_le hab] at ht'
        exact ⟨le_trans ha.1 ht'.1, le_trans ht'.2 hb.2⟩
      · rw [Set.uIcc_of_ge hba] at ht'
        exact ⟨le_trans hb.1 ht'.1, le_trans ht'.2 ha.2⟩
    exact integral_congr_ae (ht htT)
  have h := hbalance a b ha hb
  rw [hInt] at h
  exact h

#print axioms edp079P4_weak_induration_balance_physical

/-- The integrated cubic-work convergence closes the induration balance
when the approximate balances and endpoint convergence are available. -/
theorem edp079P4_induration_balance_of_L4_regularization
    {L : ℝ} (hL : 0 < L) (c : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (za zb : edp079H02CurvatureCompletion hL)
    (zaN zbN : ℕ → edp079H02CurvatureCompletion hL)
    {pN wN kN qN : ℕ → Ω → ℝ} {p w k q : Ω → ℝ} {M : ℝ}
    (ha : Tendsto zaN atTop (𝓝 za))
    (hb : Tendsto zbN atTop (𝓝 zb))
    (hm : ∀ n, AEStronglyMeasurable (pN n) μ)
    (hp : TendstoInMeasure μ pN atTop p)
    (hM : ∀ n, ∀ᵐ z ∂μ, |pN n z| ≤ M)
    (hw : EDP079P4StrongLimit μ 4 wN w)
    (hk : EDP079P4StrongLimit μ 2 kN k)
    (hq : EDP079P4StrongLimit μ 2 qN q)
    (hbalance : ∀ n,
      edp079SpectralIndurationEnergy (ε := 1) hL c
          (edp079P4_curvature_phase hL (zbN n)) -
        edp079SpectralIndurationEnergy (ε := 1) hL c
          (edp079P4_curvature_phase hL (zaN n)) =
        -c * ∫ z, (pN n z * wN n z ^ 2 + pN n z ^ 2 * kN n z) * qN n z ∂μ) :
    edp079SpectralIndurationEnergy (ε := 1) hL c
        (edp079P4_curvature_phase hL zb) -
      edp079SpectralIndurationEnergy (ε := 1) hL c
        (edp079P4_curvature_phase hL za) =
      -c * ∫ z, (p z * w z ^ 2 + p z ^ 2 * k z) * q z ∂μ :=
  edp079P4_induration_balance_of_regularized_limits hL c za zb zaN zbN _ _
    ha hb (edp079P4_cubic_velocity_work_tendsto_of_L4 hm hp hM hw hk hq) hbalance

#print axioms edp079P4_induration_balance_of_L4_regularization

/-- Conditional assembly of the weak kinetic, bending and induration
balances. The induration chain is an explicit hypothesis, not a
consequence of the kinetic and bending chains alone. -/
theorem edp079P4_kinetic_bending_induration_balance
    {L T ρ ε : ℝ} (hL : 0 < L) (hρ : ρ ≠ 0) (c : ℝ)
    (q k : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (F g : ℝ → edp079H1GradientCompletion hL)
    (U : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L))
    (W : ℝ → edp079H1GradientCompletion hL)
    (Z : ℝ → edp079H02CurvatureCompletion hL) (R I : ℝ → ℝ)
    (hwork : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ⟪F t, g t⟫_ℝ = ρ * (ε * (∫ x, q (t,x) * k (t,x)
        ∂edp079P4SpaceMeasure L) + (R t + c * I t)))
    (hkinetic : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖U t‖ ^ 2 - ρ ^ 2 * ‖u₁‖ ^ 2 =
        2 * ∫ r in (0 : ℝ)..t, ⟪F r, g r⟫_ℝ)
    (hbending : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖W t‖ ^ 2 - ‖W 0‖ ^ 2 =
        -2 * ∫ r in (0 : ℝ)..t, ∫ x, q (r,x) * k (r,x)
          ∂edp079P4SpaceMeasure L)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T)
    (hR : IntervalIntegrable R volume 0 t)
    (hI : IntervalIntegrable I volume 0 t)
    (hinduration :
      edp079SpectralIndurationEnergy (ε := 1) hL c (edp079P4_curvature_phase hL (Z t)) -
        edp079SpectralIndurationEnergy (ε := 1) hL c (edp079P4_curvature_phase hL (Z 0)) =
          -c * ∫ r in (0 : ℝ)..t, I r) :
    (‖U t‖ ^ 2 / (2 * ρ) + ε / 2 * ‖W t‖ ^ 2 +
        edp079SpectralIndurationEnergy (ε := 1) hL c (edp079P4_curvature_phase hL (Z t))) -
      (ρ / 2 * ‖u₁‖ ^ 2 + ε / 2 * ‖W 0‖ ^ 2 +
        edp079SpectralIndurationEnergy (ε := 1) hL c (edp079P4_curvature_phase hL (Z 0))) =
      ∫ r in (0 : ℝ)..t, R r := by
  have h := edp079P4_kinetic_bending_balance hL hρ q k F g U u₁ W
    (fun r => R r + c * I r) hwork hkinetic hbending t ht (hR.add (hI.const_mul c))
  rw [intervalIntegral.integral_add hR (hI.const_mul c),
    intervalIntegral.integral_const_mul] at h
  linarith

#print axioms edp079P4_kinetic_bending_induration_balance

/-- The residual velocity work is integrable when the physical potential
force is square-integrable. -/
theorem edp079P4_residual_velocity_work_integrable
    {L T ν γ κ : ℝ} {Vprime : ℝ → ℝ}
    (u p v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hpot : MemLp (fun z => Vprime (u z)) 2 (edp079P3SpacetimeMeasure T L)) :
    Integrable (fun t =>
      (-ν * ∫ x, q (t,x) ^ 2 ∂edp079P4SpaceMeasure L) +
        ∫ x, (-(γ * v (t,x) + κ * p (t,x) - Vprime (u (t,x)))) * v (t,x)
          ∂edp079P4SpaceMeasure L) (edp079P4SpaceMeasure T) := by
  have hB : MemLp (fun z => -(γ * v z + κ * p z - Vprime (u z)))
      2 (edp079P3SpacetimeMeasure T L) :=
    (((Lp.memLp v).const_mul γ).add ((Lp.memLp p).const_mul κ) |>.sub hpot).neg
  exact ((Lp.memLp q).integrable_sq.integral_prod_left.const_mul (-ν)).add
    ((hB.integrable_mul (Lp.memLp v)).integral_prod_left)

#print axioms edp079P4_residual_velocity_work_integrable

/-- Split the physical dual velocity work into bending, induration and
the residual viscous, drag, transport and potential work. -/
theorem edp079P4_split_dual_velocity_work_ae
    {L T ρ ν γ ε κ c : ℝ} (hL : 0 < L)
    {Vprime : ℝ → ℝ}
    (u p w v q k : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (F g : ℝ → edp079H1GradientCompletion hL)
    (hJ : Integrable (fun z => (p z * w z ^ 2 + p z ^ 2 * k z) * q z)
      (edp079P3SpacetimeMeasure T L))
    (hwork : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ⟪F t, g t⟫_ℝ =
        ρ * ((∫ x, (-(ν * q (t,x) - ε * k (t,x) -
          c * (p (t,x) * w (t,x) ^ 2 + p (t,x) ^ 2 * k (t,x)))) * q (t,x)
          ∂edp079P4SpaceMeasure L) +
          ∫ x, (-(γ * v (t,x) + κ * p (t,x) - Vprime (u (t,x)))) * v (t,x)
            ∂edp079P4SpaceMeasure L)) :
    ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ⟪F t, g t⟫_ℝ =
        ρ * (ε * (∫ x, q (t,x) * k (t,x) ∂edp079P4SpaceMeasure L) +
          ((-ν * ∫ x, q (t,x) ^ 2 ∂edp079P4SpaceMeasure L) +
            (∫ x, (-(γ * v (t,x) + κ * p (t,x) - Vprime (u (t,x)))) * v (t,x)
              ∂edp079P4SpaceMeasure L) +
            c * ∫ x, (p (t,x) * w (t,x) ^ 2 + p (t,x) ^ 2 * k (t,x)) * q (t,x)
              ∂edp079P4SpaceMeasure L)) := by
  have hJslices := hJ.prod_right_ae
  filter_upwards [hwork, hJslices, edp079P4_memLp_slices (Lp.memLp q),
    edp079P4_memLp_slices (Lp.memLp k)] with t ht hJt hqt hkt
  have hQ : Integrable (fun x => q (t,x) ^ 2) (edp079P4SpaceMeasure L) :=
    hqt.integrable_sq
  have hK : Integrable (fun x => k (t,x) * q (t,x)) (edp079P4SpaceMeasure L) :=
    hkt.integrable_mul hqt
  have hsplit : (∫ x, (-(ν * q (t,x) - ε * k (t,x) -
      c * (p (t,x) * w (t,x) ^ 2 + p (t,x) ^ 2 * k (t,x)))) * q (t,x)
        ∂edp079P4SpaceMeasure L) =
      -ν * (∫ x, q (t,x) ^ 2 ∂edp079P4SpaceMeasure L) +
        ε * (∫ x, k (t,x) * q (t,x) ∂edp079P4SpaceMeasure L) +
        c * (∫ x, (p (t,x) * w (t,x) ^ 2 + p (t,x) ^ 2 * k (t,x)) * q (t,x)
          ∂edp079P4SpaceMeasure L) := by
    have heq : (fun x => (-(ν * q (t,x) - ε * k (t,x) -
        c * (p (t,x) * w (t,x) ^ 2 + p (t,x) ^ 2 * k (t,x)))) * q (t,x)) =
        fun x => (-ν * q (t,x) ^ 2 + ε * (k (t,x) * q (t,x))) +
          c * ((p (t,x) * w (t,x) ^ 2 + p (t,x) ^ 2 * k (t,x)) * q (t,x)) := by
      funext x
      ring
    rw [heq]
    change (∫ x, ((fun x => -ν * q (t,x) ^ 2) +
        (fun x => ε * (k (t,x) * q (t,x)))) x +
          (fun x => c * ((p (t,x) * w (t,x) ^ 2 + p (t,x) ^ 2 * k (t,x)) *
            q (t,x))) x ∂edp079P4SpaceMeasure L) = _
    rw [integral_add ((hQ.const_mul (-ν)).add (hK.const_mul ε)) (hJt.const_mul c)]
    simp only [Pi.add_apply]
    rw [integral_add (hQ.const_mul (-ν)) (hK.const_mul ε)]
    simp only [integral_const_mul]
  rw [hsplit] at ht
  have hcomm : (∫ x, k (t,x) * q (t,x) ∂edp079P4SpaceMeasure L) =
      ∫ x, q (t,x) * k (t,x) ∂edp079P4SpaceMeasure L := by
    apply integral_congr_ae
    filter_upwards [] with x
    ring
  rw [hcomm] at ht
  linarith

#print axioms edp079P4_split_dual_velocity_work_ae

/-- The physical induration chain closes the kinetic--bending
assembly using the dual velocity work, without assuming a separate
cubic energy balance or an integrable residual. -/
theorem edp079P4_kinetic_bending_induration_balance_of_physical_trace
    {L T ρ ν γ ε κ : ℝ} (hL : 0 < L) (hT : 0 < T) (hρ : ρ ≠ 0) (c : ℝ)
    {Vprime : ℝ → ℝ}
    (u p w v q k : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (F g : ℝ → edp079H1GradientCompletion hL)
    (U : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L))
    (W : ℝ → edp079H1GradientCompletion hL)
    (Z : ℝ → edp079H02CurvatureCompletion hL)
    (P Q K : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hZ : Continuous Z) (hPc : Continuous P)
    (hP : AbsolutelyContinuousOnInterval P 0 T)
    (hQ : MemLp Q 2 (edp079P4SpaceMeasure T))
    (hK : MemLp K 2 (edp079P4SpaceMeasure T))
    (hder : ∀ᵐ r, r ∈ Set.Icc (0 : ℝ) T → HasDerivAt P (Q r) r)
    (hPZ : ∀ᵐ r ∂edp079P4SpaceMeasure T,
      P r = edp079H02CurvatureCompletionToSlopeLp hL (Z r))
    (hKZ : ∀ᵐ r ∂edp079P4SpaceMeasure T,
      (Z r : Lp ℝ 2 (edp079P4SpaceMeasure L)) =
        (edp079H1GradientForce hL (K r) : Lp ℝ 2 (edp079P4SpaceMeasure L)))
    (hps : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => p (t, x)) 2 (edp079P4SpaceMeasure L), P t = ht.toLp _)
    (hws : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => w (t, x)) 2 (edp079P4SpaceMeasure L),
        (Z t : Lp ℝ 2 (edp079P4SpaceMeasure L)) = ht.toLp _)
    (hks : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => k (t, x)) 2 (edp079P4SpaceMeasure L), -K t = ht.toLp _)
    (hqs : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => q (t, x)) 2 (edp079P4SpaceMeasure L), Q t = ht.toLp _)
    (hpot : MemLp (fun z => Vprime (u z)) 2 (edp079P3SpacetimeMeasure T L))
    (hwork : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ⟪F t, g t⟫_ℝ =
        ρ * ((∫ x, (-(ν * q (t,x) - ε * k (t,x) -
          c * (p (t,x) * w (t,x) ^ 2 + p (t,x) ^ 2 * k (t,x)))) * q (t,x)
          ∂edp079P4SpaceMeasure L) +
          ∫ x, (-(γ * v (t,x) + κ * p (t,x) - Vprime (u (t,x)))) * v (t,x)
            ∂edp079P4SpaceMeasure L))
    (hkinetic : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖U t‖ ^ 2 - ρ ^ 2 * ‖u₁‖ ^ 2 =
        2 * ∫ r in (0 : ℝ)..t, ⟪F r, g r⟫_ℝ)
    (hbending : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖W t‖ ^ 2 - ‖W 0‖ ^ 2 =
        -2 * ∫ r in (0 : ℝ)..t, ∫ x, q (r,x) * k (r,x)
          ∂edp079P4SpaceMeasure L)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    (‖U t‖ ^ 2 / (2 * ρ) + ε / 2 * ‖W t‖ ^ 2 +
        edp079SpectralIndurationEnergy (ε := 1) hL c (edp079P4_curvature_phase hL (Z t))) -
      (ρ / 2 * ‖u₁‖ ^ 2 + ε / 2 * ‖W 0‖ ^ 2 +
        edp079SpectralIndurationEnergy (ε := 1) hL c (edp079P4_curvature_phase hL (Z 0))) =
      ∫ r in (0 : ℝ)..t,
        ((-ν * ∫ x, q (r,x) ^ 2 ∂edp079P4SpaceMeasure L) +
          ∫ x, (-(γ * v (r,x) + κ * p (r,x) - Vprime (u (r,x)))) * v (r,x)
            ∂edp079P4SpaceMeasure L) := by
  let I : ℝ → ℝ := fun r => ∫ x,
    (p (r,x) * w (r,x) ^ 2 + p (r,x) ^ 2 * k (r,x)) * q (r,x)
      ∂edp079P4SpaceMeasure L
  let R : ℝ → ℝ := fun r =>
    (-ν * ∫ x, q (r,x) ^ 2 ∂edp079P4SpaceMeasure L) +
      ∫ x, (-(γ * v (r,x) + κ * p (r,x) - Vprime (u (r,x)))) * v (r,x)
        ∂edp079P4SpaceMeasure L
  obtain ⟨hJ, hchain⟩ :=
    edp079P4_weak_induration_balance_physical hL hT c Z P Q K p w k q
      hZ hPc hP hQ hK hder hPZ hKZ hps hws hks hqs
  have hsplit := edp079P4_split_dual_velocity_work_ae hL u p w v q k F g hJ hwork
  have hRt : IntegrableOn R (Set.Icc (0 : ℝ) T) volume :=
    edp079P4_residual_velocity_work_integrable u p v q hpot
  have hR : IntervalIntegrable R volume 0 t := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2
    exact hRt.mono_set (Set.Icc_subset_Icc_right ht.2)
  have hIt : IntegrableOn I (Set.Icc (0 : ℝ) T) volume := hJ.integral_prod_left
  have hI : IntervalIntegrable I volume 0 t := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2
    exact hIt.mono_set (Set.Icc_subset_Icc_right ht.2)
  exact edp079P4_kinetic_bending_induration_balance hL hρ c q k F g U u₁ W Z R I
    hsplit hkinetic hbending t ht hR hI (hchain 0 t ⟨le_rfl, hT.le⟩ ht)

#print axioms edp079P4_kinetic_bending_induration_balance_of_physical_trace

/-- Mechanical energy trace assembled from the velocity, bending and
induration representatives used by the physical trace balance. -/
noncomputable def edp079P4_physical_trace_energy
    {L ρ ε c : ℝ} (hL : 0 < L)
    (U : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (W : ℝ → edp079H1GradientCompletion hL)
    (Z : ℝ → edp079H02CurvatureCompletion hL) (t : ℝ) : ℝ :=
  ‖U t‖ ^ 2 / (2 * ρ) + ε / 2 * ‖W t‖ ^ 2 +
    edp079SpectralIndurationEnergy (ε := 1) hL c
      (edp079P4_curvature_phase hL (Z t))

/-- Physical residual in the kinetic--bending--induration energy trace. -/
noncomputable def edp079P4_physical_trace_residual
    {L T ν γ κ : ℝ} {Vprime : ℝ → ℝ}
    (u p v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)) (t : ℝ) : ℝ :=
  (-ν * ∫ x, q (t,x) ^ 2 ∂edp079P4SpaceMeasure L) +
    ∫ x, (-(γ * v (t,x) + κ * p (t,x) - Vprime (u (t,x)))) * v (t,x)
      ∂edp079P4SpaceMeasure L

/-- The pointwise physical trace balance can be tested in time. This is the
scalar mechanical identity preceding its identification with the P5 space-time
energy and dissipation integrals. -/
theorem edp079P4_physical_trace_test_balance
    {L T ρ ν γ ε κ c : ℝ} (hL : 0 < L) (hT : 0 < T)
    (U : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L))
    (W : ℝ → edp079H1GradientCompletion hL)
    (Z : ℝ → edp079H02CurvatureCompletion hL)
    {Vprime : ℝ → ℝ}
    (u p v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hpot : MemLp (fun z => Vprime (u z)) 2 (edp079P3SpacetimeMeasure T L))
    (η : EDP079P5EnergyTest T)
    (htrace : ∀ t ∈ Set.Icc (0 : ℝ) T,
      edp079P4_physical_trace_energy (ρ := ρ) (ε := ε) (c := c) hL U W Z t -
        (ρ / 2 * ‖u₁‖ ^ 2 + ε / 2 * ‖W 0‖ ^ 2 +
          edp079SpectralIndurationEnergy (ε := 1) hL c
            (edp079P4_curvature_phase hL (Z 0))) =
        ∫ r in (0 : ℝ)..t,
          edp079P4_physical_trace_residual (ν := ν) (γ := γ) (κ := κ)
            (Vprime := Vprime) u p v q r) :
    (∫ t in (0 : ℝ)..T,
      -η.eta' t * edp079P4_physical_trace_energy (ρ := ρ) (ε := ε)
        (c := c) hL U W Z t) -
      ∫ t in (0 : ℝ)..T,
        η.eta t * edp079P4_physical_trace_residual (ν := ν) (γ := γ)
          (κ := κ) (Vprime := Vprime) u p v q t =
      η.eta 0 * edp079P4_physical_trace_energy (ρ := ρ) (ε := ε)
        (c := c) hL U W Z 0 := by
  let E := edp079P4_physical_trace_energy (ρ := ρ) (ε := ε) (c := c) hL U W Z
  let R := edp079P4_physical_trace_residual (ν := ν) (γ := γ)
    (κ := κ) (Vprime := Vprime) u p v q
  have hRspace : Integrable R (edp079P4SpaceMeasure T) := by
    apply (edp079P4_residual_velocity_work_integrable
      (ν := ν) (γ := γ) (κ := κ) u p v q hpot).congr
    filter_upwards [] with t
    dsimp [R, edp079P4_physical_trace_residual]
  have hR : IntervalIntegrable R volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le]
    change Integrable R (edp079P4SpaceMeasure T)
    exact hRspace
  have hzero := htrace 0 ⟨le_rfl, hT.le⟩
  have hzero' : E 0 -
      (ρ / 2 * ‖u₁‖ ^ 2 + ε / 2 * ‖W 0‖ ^ 2 +
        edp079SpectralIndurationEnergy (ε := 1) hL c
          (edp079P4_curvature_phase hL (Z 0))) = 0 := by
    simpa [E, R] using hzero
  have hE0 :
      E 0 = ρ / 2 * ‖u₁‖ ^ 2 + ε / 2 * ‖W 0‖ ^ 2 +
        edp079SpectralIndurationEnergy (ε := 1) hL c
          (edp079P4_curvature_phase hL (Z 0)) := by
    linarith
  have hbalance : ∀ t ∈ Set.Icc (0 : ℝ) T,
      E t - E 0 = ∫ r in (0 : ℝ)..t, R r := by
    intro t ht
    have h := htrace t ht
    rw [hE0]
    simpa only [E, R, edp079P4_physical_trace_energy,
      edp079P4_physical_trace_residual] using h
  have htest := edp079P4_integrated_energy_trace_test_balance hT E R η hR hbalance
  simpa only [E, R, edp079P4_physical_trace_energy,
    edp079P4_physical_trace_residual] using htest

#print axioms edp079P4_physical_trace_test_balance

/-- Fubini converts a tested trace balance to a space-time balance once
the energy and residual traces are identified with their spatial slices. -/
theorem edp079P4_trace_test_balance_to_spacetime
    {L T : ℝ} (hT : 0 < T) (E R : ℝ → ℝ)
    (e d f : ℝ × ℝ → ℝ) (η : EDP079P5EnergyTest T)
    (he : Integrable e (edp079P3SpacetimeMeasure T L))
    (hd : Integrable d (edp079P3SpacetimeMeasure T L))
    (hf : Integrable f (edp079P3SpacetimeMeasure T L))
    (hηd : Integrable (fun z => η.eta z.1 * d z)
      (edp079P3SpacetimeMeasure T L))
    (hηf : Integrable (fun z => η.eta z.1 * f z)
      (edp079P3SpacetimeMeasure T L))
    (hEslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      E t = ∫ x, e (t, x) ∂edp079P4SpaceMeasure L)
    (hRslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      R t = -(∫ x, d (t, x) ∂edp079P4SpaceMeasure L) +
        ∫ x, f (t, x) ∂edp079P4SpaceMeasure L)
    (htrace :
      (∫ t in (0 : ℝ)..T, -η.eta' t * E t) -
        ∫ t in (0 : ℝ)..T, η.eta t * R t = η.eta 0 * E 0) :
    (∫ z, -η.eta' z.1 * e z ∂edp079P3SpacetimeMeasure T L) +
      ∫ z, η.eta z.1 * d z ∂edp079P3SpacetimeMeasure T L =
        η.eta 0 * E 0 +
          ∫ z, η.eta z.1 * f z ∂edp079P3SpacetimeMeasure T L := by
  have hEpair := edp079P4_time_weight_pair
    (L := L) (T := T) (e := fun t => -η.eta' t) η.hdc.neg he
  have hRintegrable : Integrable (fun z => -d z + f z)
      (edp079P3SpacetimeMeasure T L) := hd.neg.add hf
  have hRpair := edp079P4_time_weight_pair
    (L := L) (T := T) η.hc hRintegrable
  have hinterval (g : ℝ → ℝ) :
      (∫ t in (0 : ℝ)..T, g t) =
        ∫ t, g t ∂edp079P4SpaceMeasure T := by
    rw [intervalIntegral.integral_of_le hT.le,
      ← integral_Icc_eq_integral_Ioc]
  have hEtime :
      (∫ t in (0 : ℝ)..T, -η.eta' t * E t) =
        ∫ z, -η.eta' z.1 * e z ∂edp079P3SpacetimeMeasure T L := by
    rw [hinterval]
    calc
      (∫ t, -η.eta' t * E t ∂edp079P4SpaceMeasure T) =
          ∫ t, -η.eta' t *
            (∫ x, e (t, x) ∂edp079P4SpaceMeasure L)
              ∂edp079P4SpaceMeasure T := by
        apply integral_congr_ae
        filter_upwards [hEslice] with t ht
        rw [ht]
      _ = ∫ z, -η.eta' z.1 * e z
          ∂edp079P3SpacetimeMeasure T L := hEpair.symm
  have hDwork :
      (∫ z, η.eta z.1 * (-d z + f z)
          ∂edp079P3SpacetimeMeasure T L) =
        -(∫ z, η.eta z.1 * d z
            ∂edp079P3SpacetimeMeasure T L) +
          ∫ z, η.eta z.1 * f z
            ∂edp079P3SpacetimeMeasure T L := by
    calc
      (∫ z, η.eta z.1 * (-d z + f z)
          ∂edp079P3SpacetimeMeasure T L) =
          ∫ z, -(η.eta z.1 * d z) + η.eta z.1 * f z
            ∂edp079P3SpacetimeMeasure T L := by
        apply integral_congr_ae
        filter_upwards [] with z
        ring
      _ = (∫ z, -(η.eta z.1 * d z)
            ∂edp079P3SpacetimeMeasure T L) +
          ∫ z, η.eta z.1 * f z
            ∂edp079P3SpacetimeMeasure T L := by
        rw [integral_add (f := fun z => -(η.eta z.1 * d z))
          (g := fun z => η.eta z.1 * f z) hηd.neg hηf]
      _ = -(∫ z, η.eta z.1 * d z
            ∂edp079P3SpacetimeMeasure T L) +
          ∫ z, η.eta z.1 * f z
            ∂edp079P3SpacetimeMeasure T L := by
        simp only [integral_neg]
  have hRtime :
      (∫ t in (0 : ℝ)..T, η.eta t * R t) =
        ∫ z, η.eta z.1 * (-d z + f z)
          ∂edp079P3SpacetimeMeasure T L := by
    rw [hinterval]
    calc
      (∫ t, η.eta t * R t ∂edp079P4SpaceMeasure T) =
          ∫ t, η.eta t *
            (∫ x, -d (t, x) + f (t, x)
              ∂edp079P4SpaceMeasure L) ∂edp079P4SpaceMeasure T := by
        apply integral_congr_ae
        have hds := hd.prod_right_ae
        have hfs := hf.prod_right_ae
        filter_upwards [hRslice, hds, hfs] with t hRt hdt hft
        have hsum :
            (∫ x, -d (t, x) + f (t, x)
                ∂edp079P4SpaceMeasure L) =
              -(∫ x, d (t, x) ∂edp079P4SpaceMeasure L) +
                ∫ x, f (t, x) ∂edp079P4SpaceMeasure L :=
          by
            calc
              (∫ x, -d (t, x) + f (t, x)
                  ∂edp079P4SpaceMeasure L) =
                  (∫ x, -d (t, x)
                    ∂edp079P4SpaceMeasure L) +
                    ∫ x, f (t, x) ∂edp079P4SpaceMeasure L :=
                integral_add hdt.neg hft
              _ = -(∫ x, d (t, x) ∂edp079P4SpaceMeasure L) +
                  ∫ x, f (t, x) ∂edp079P4SpaceMeasure L := by
                rw [integral_neg]
        rw [hRt, hsum]
      _ = ∫ z, η.eta z.1 * (-d z + f z)
          ∂edp079P3SpacetimeMeasure T L := hRpair.symm
  rw [hEtime, hRtime, hDwork] at htrace
  linarith

#print axioms edp079P4_trace_test_balance_to_spacetime

/-- Identify the mechanical trace with the physical energy density from
the velocity, slope and curvature slice representatives. -/
theorem edp079P4_physical_trace_energy_slices
    {L T ρ ε c : ℝ} (hL : 0 < L) (hρ : 0 < ρ)
    (U : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (W : ℝ → edp079H1GradientCompletion hL)
    (Z : ℝ → edp079H02CurvatureCompletion hL)
    (p w v : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hind : Integrable (fun z => p z ^ 2 * w z ^ 2) (edp079P3SpacetimeMeasure T L))
    (hvs : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => v (t,x)) 2 (edp079P4SpaceMeasure L),
        U t = ρ • ht.toLp _)
    (hws : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => w (t,x)) 2 (edp079P4SpaceMeasure L),
        (W t : Lp ℝ 2 (edp079P4SpaceMeasure L)) = ht.toLp _ ∧
        (Z t : Lp ℝ 2 (edp079P4SpaceMeasure L)) = ht.toLp _)
    (hps : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => p (t,x)) 2 (edp079P4SpaceMeasure L),
        edp079H02CurvatureCompletionToSlopeLp hL (Z t) = ht.toLp _) :
    ∀ᵐ t ∂edp079P4SpaceMeasure T,
      edp079P4_physical_trace_energy (ρ := ρ) (ε := ε) (c := c) hL U W Z t =
        ∫ x, (ρ / 2 * v (t,x) ^ 2 + ε / 2 * w (t,x) ^ 2 +
          c / 2 * (p (t,x) ^ 2 * w (t,x) ^ 2)) ∂edp079P4SpaceMeasure L := by
  filter_upwards [hvs, hws, hps, hind.prod_right_ae] with t hv hw hp hi
  obtain ⟨hv, hvU⟩ := hv
  obtain ⟨hw, hwW, hwZ⟩ := hw
  obtain ⟨hp, hpZ⟩ := hp
  have hvnorm := edp079_memLp_norm_sq_integral hv
  have hwnorm := edp079_memLp_norm_sq_integral hw
  have hkin : ‖U t‖ ^ 2 / (2 * ρ) =
      ρ / 2 * ∫ x, v (t,x) ^ 2 ∂edp079P4SpaceMeasure L := by
    rw [hvU, norm_smul, Real.norm_eq_abs, abs_of_pos hρ, mul_pow, hvnorm]
    field_simp
  have hbend : ‖W t‖ ^ 2 = ∫ x, w (t,x) ^ 2 ∂edp079P4SpaceMeasure L := by
    change ‖(W t : Lp ℝ 2 (edp079P4SpaceMeasure L))‖ ^ 2 = _
    rw [hwW]
    exact hwnorm
  have hinduration :
      edp079SpectralIndurationEnergy (ε := 1) hL c
        (edp079P4_curvature_phase hL (Z t)) =
      c / 2 * ∫ x, p (t,x) ^ 2 * w (t,x) ^ 2 ∂edp079P4SpaceMeasure L := by
    have h := edp079_spectral_induration_energy_eq_of_projections hL c
      (edp079P4_curvature_phase hL (Z t)) (hp.toLp _) (hw.toLp _)
      (by rw [edp079P4_curvature_phase_curvature, hpZ])
      (by rw [edp079P4_curvature_phase_curvature, hwZ])
    rw [h]
    congr 1
    apply integral_congr_ae
    filter_upwards [hp.coeFn_toLp, hw.coeFn_toLp] with x hpx hwx
    rw [hpx, hwx]
  dsimp only [edp079P4_physical_trace_energy]
  rw [hkin, hbend, hinduration]
  rw [integral_add (f := fun x => ρ / 2 * v (t,x) ^ 2 + ε / 2 * w (t,x) ^ 2)
      (g := fun x => c / 2 * (p (t,x) ^ 2 * w (t,x) ^ 2))
      (((hv.integrable_sq).const_mul _).add ((hw.integrable_sq).const_mul _))
      (hi.const_mul _),
    integral_add (f := fun x => ρ / 2 * v (t,x) ^ 2)
      (g := fun x => ε / 2 * w (t,x) ^ 2)
      ((hv.integrable_sq).const_mul _) ((hw.integrable_sq).const_mul _)]
  simp only [integral_const_mul]

#print axioms edp079P4_physical_trace_energy_slices

/-- The physical trace balance yields the P5 mechanical identity once the
mechanical trace is identified with its spatial energy density. -/
theorem edp079P4_physical_trace_mechanical_test
    {L T ρ ν γ ε κ c : ℝ} (hL : 0 < L) (hT : 0 < T)
    (U : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L))
    (W : ℝ → edp079H1GradientCompletion hL)
    (Z : ℝ → edp079H02CurvatureCompletion hL)
    {Vprime : ℝ → ℝ}
    (u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hpot : MemLp (fun z => Vprime (u z)) 2 (edp079P3SpacetimeMeasure T L))
    (hind : Integrable (fun z => p z ^ 2 * w z ^ 2) (edp079P3SpacetimeMeasure T L))
    (hEslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      edp079P4_physical_trace_energy (ρ := ρ) (ε := ε) (c := c) hL U W Z t =
        ∫ x, (ρ / 2 * v (t,x) ^ 2 + ε / 2 * w (t,x) ^ 2 +
          c / 2 * (p (t,x) ^ 2 * w (t,x) ^ 2)) ∂edp079P4SpaceMeasure L)
    (htrace : ∀ t ∈ Set.Icc (0 : ℝ) T,
      edp079P4_physical_trace_energy (ρ := ρ) (ε := ε) (c := c) hL U W Z t -
        (ρ / 2 * ‖u₁‖ ^ 2 + ε / 2 * ‖W 0‖ ^ 2 +
          edp079SpectralIndurationEnergy (ε := 1) hL c
            (edp079P4_curvature_phase hL (Z 0))) =
        ∫ r in (0 : ℝ)..t,
          edp079P4_physical_trace_residual (ν := ν) (γ := γ) (κ := κ)
            (Vprime := Vprime) u p v q r)
    (η : EDP079P5EnergyTest T) :
    edp079P5Energy (edp079P3SpacetimeMeasure T L) (fun z => -η.eta' z.1)
        ρ ε c (fun _ => 0) u p w v +
      edp079P5DissipationWork (edp079P3SpacetimeMeasure T L)
        (fun z => η.eta z.1) ν γ κ p v q =
      η.eta 0 * edp079P4_physical_trace_energy (ρ := ρ) (ε := ε) (c := c) hL U W Z 0 +
        ∫ z, η.eta z.1 * Vprime (u z) * v z ∂edp079P3SpacetimeMeasure T L := by
  let μ := edp079P3SpacetimeMeasure T L
  let e : ℝ × ℝ → ℝ := fun z =>
    ρ / 2 * v z ^ 2 + ε / 2 * w z ^ 2 + c / 2 * (p z ^ 2 * w z ^ 2)
  let d : ℝ × ℝ → ℝ := fun z =>
    ν * q z ^ 2 + γ * v z ^ 2 + κ * (p z * v z)
  let f : ℝ × ℝ → ℝ := fun z => Vprime (u z) * v z
  have hv := (Lp.memLp v).integrable_sq
  have hw := (Lp.memLp w).integrable_sq
  have hq := (Lp.memLp q).integrable_sq
  have hpv := (Lp.memLp p).integrable_mul (Lp.memLp v)
  have hforce := hpot.integrable_mul (Lp.memLp v)
  have he : Integrable e μ :=
    ((hv.const_mul (ρ / 2)).add (hw.const_mul (ε / 2))).add (hind.const_mul (c / 2))
  have hd : Integrable d μ :=
    ((hq.const_mul ν).add (hv.const_mul γ)).add (hpv.const_mul κ)
  have hf : Integrable f μ := hforce
  have hb : MemLp (fun z : ℝ × ℝ => η.eta z.1) ⊤ μ :=
    (edp079P4_interval_memLp η.hc ⊤).comp_fst (edp079P4SpaceMeasure L)
  have hb' : MemLp (fun z : ℝ × ℝ => -η.eta' z.1) ⊤ μ :=
    (edp079P4_interval_memLp η.hdc.neg ⊤).comp_fst (edp079P4SpaceMeasure L)
  have hwd : Integrable (fun z => η.eta z.1 * d z) μ :=
    hb.integrable_mul (memLp_one_iff_integrable.2 hd)
  have hwf : Integrable (fun z => η.eta z.1 * f z) μ :=
    hb.integrable_mul (memLp_one_iff_integrable.2 hf)
  have hRslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      edp079P4_physical_trace_residual (ν := ν) (γ := γ) (κ := κ)
        (Vprime := Vprime) u p v q t =
        -(∫ x, d (t,x) ∂edp079P4SpaceMeasure L) +
          ∫ x, f (t,x) ∂edp079P4SpaceMeasure L := by
    filter_upwards [hq.prod_right_ae, hv.prod_right_ae, hpv.prod_right_ae,
      hforce.prod_right_ae] with t hqt hvt hpvt hft
    change Integrable (fun x => p (t,x) * v (t,x)) (edp079P4SpaceMeasure L) at hpvt
    change Integrable (fun x => Vprime (u (t,x)) * v (t,x)) (edp079P4SpaceMeasure L) at hft
    dsimp [edp079P4_physical_trace_residual, d, f]
    have hsplit : (fun x => (-(γ * v (t,x) + κ * p (t,x) - Vprime (u (t,x)))) * v (t,x)) =
        fun x => -γ * v (t,x) ^ 2 - κ * (p (t,x) * v (t,x)) + Vprime (u (t,x)) * v (t,x) := by
      funext x
      ring
    rw [hsplit]
    change -ν * (∫ x, q (t,x) ^ 2 ∂edp079P4SpaceMeasure L) +
      (∫ x, ((fun x => -γ * v (t,x) ^ 2) -
        (fun x => κ * (p (t,x) * v (t,x))) +
        (fun x => Vprime (u (t,x)) * v (t,x))) x ∂edp079P4SpaceMeasure L) =
      -(∫ x, ((fun x => ν * q (t,x) ^ 2) + (fun x => γ * v (t,x) ^ 2) +
        (fun x => κ * (p (t,x) * v (t,x)))) x ∂edp079P4SpaceMeasure L) +
      ∫ x, Vprime (u (t,x)) * v (t,x) ∂edp079P4SpaceMeasure L
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [integral_add (f := fun x => -γ * v (t,x) ^ 2 - κ * (p (t,x) * v (t,x)))
        (g := fun x => Vprime (u (t,x)) * v (t,x))
        ((hvt.const_mul (-γ)).sub (hpvt.const_mul κ)) hft,
      integral_sub (f := fun x => -γ * v (t,x) ^ 2)
        (g := fun x => κ * (p (t,x) * v (t,x)))
        (hvt.const_mul (-γ)) (hpvt.const_mul κ),
      integral_add (f := fun x => ν * q (t,x) ^ 2 + γ * v (t,x) ^ 2)
        (g := fun x => κ * (p (t,x) * v (t,x)))
        ((hqt.const_mul ν).add (hvt.const_mul γ)) (hpvt.const_mul κ),
      integral_add (f := fun x => ν * q (t,x) ^ 2) (g := fun x => γ * v (t,x) ^ 2)
        (hqt.const_mul ν) (hvt.const_mul γ)]
    simp only [integral_const_mul]
    ring
  have htraceTest := edp079P4_physical_trace_test_balance hL hT U u₁ W Z u p v q hpot η htrace
  have h := edp079P4_trace_test_balance_to_spacetime hT
    (edp079P4_physical_trace_energy (ρ := ρ) (ε := ε) (c := c) hL U W Z)
    (edp079P4_physical_trace_residual (ν := ν) (γ := γ) (κ := κ) (Vprime := Vprime) u p v q)
    e d f η he hd hf hwd hwf hEslice hRslice htraceTest
  have hwev := hb'.integrable_mul (memLp_one_iff_integrable.2 hv)
  have hwew := hb'.integrable_mul (memLp_one_iff_integrable.2 hw)
  have hwei := hb'.integrable_mul (memLp_one_iff_integrable.2 hind)
  have hwdq := hb.integrable_mul (memLp_one_iff_integrable.2 hq)
  have hwdv := hb.integrable_mul (memLp_one_iff_integrable.2 hv)
  have hwdp := hb.integrable_mul (memLp_one_iff_integrable.2 hpv)
  dsimp only [e, d, f] at h
  simp_rw [mul_add, mul_left_comm (η.eta _) ν, mul_left_comm (η.eta _) γ,
    mul_left_comm (η.eta _) κ, mul_left_comm (-η.eta' _) (ρ / 2),
    mul_left_comm (-η.eta' _) (ε / 2), mul_left_comm (-η.eta' _) (c / 2)] at h
  rw [integral_add (f := fun z : ℝ × ℝ => ρ / 2 * (-η.eta' z.1 * v z ^ 2) +
        ε / 2 * (-η.eta' z.1 * w z ^ 2))
      (g := fun z : ℝ × ℝ => c / 2 * (-η.eta' z.1 * (p z ^ 2 * w z ^ 2)))
      ((hwev.const_mul _).add (hwew.const_mul _)) (hwei.const_mul _),
    integral_add (f := fun z : ℝ × ℝ => ρ / 2 * (-η.eta' z.1 * v z ^ 2))
      (g := fun z : ℝ × ℝ => ε / 2 * (-η.eta' z.1 * w z ^ 2))
      (hwev.const_mul _) (hwew.const_mul _),
    integral_add (f := fun z : ℝ × ℝ => ν * (η.eta z.1 * q z ^ 2) +
        γ * (η.eta z.1 * v z ^ 2))
      (g := fun z : ℝ × ℝ => κ * (η.eta z.1 * (p z * v z)))
      ((hwdq.const_mul _).add (hwdv.const_mul _)) (hwdp.const_mul _),
    integral_add (f := fun z : ℝ × ℝ => ν * (η.eta z.1 * q z ^ 2))
      (g := fun z : ℝ × ℝ => γ * (η.eta z.1 * v z ^ 2))
      (hwdq.const_mul _) (hwdv.const_mul _)] at h
  simp only [integral_const_mul] at h
  simpa only [edp079P5Energy, edp079P5DissipationWork, edp079P5Pair,
    mul_zero, integral_zero, add_zero, mul_assoc] using h

#print axioms edp079P4_physical_trace_mechanical_test

/-- Add the potential chain rule to a mechanical balance without changing
the Galerkin subsequence: both identities use the same modal limit `M`. -/
theorem edp079P4_full_weak_energy_equality_same_subsequence
    {L T ρ ν γ ε κ c B K : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hVp : Continuous Vprime)
    {u₀ p₀ w₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit family a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (I : EDP079P5PreparedData family a u₀ p₀ w₀ u₁)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        edp079P3CurvatureField family a n (t, x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        edp079P4VelocityField family a n (t, x) ^ 2) ≤ K)
    (E₀ : ℝ)
    (hmechanical : ∀ η : EDP079P5EnergyTest T,
      edp079P5Energy (edp079P3SpacetimeMeasure T L) (fun z => -η.eta' z.1)
          ρ ε c (fun _ => 0) u p w v +
        edp079P5DissipationWork (edp079P3SpacetimeMeasure T L)
          (fun z => η.eta z.1) ν γ κ p v q =
        η.eta 0 * E₀ +
          ∫ z, η.eta z.1 * Vprime (u z) * v z
            ∂edp079P3SpacetimeMeasure T L)
    (η : EDP079P5EnergyTest T) :
    edp079P5Energy (edp079P3SpacetimeMeasure T L) (fun z => -η.eta' z.1)
        ρ ε c P u p w v +
      edp079P5DissipationWork (edp079P3SpacetimeMeasure T L)
        (fun z => η.eta z.1) ν γ κ p v q =
      η.eta 0 * (E₀ + ∫ x, P (u₀ x) ∂edp079P4SpaceMeasure L) := by
  have hpot := edp079P6_potential_chain hT hP hVp M I hB hK η.toEDP079P4TimeTest
  have hforce :
      (∫ z, v z * (η.eta z.1 * Vprime (u z))
        ∂edp079P3SpacetimeMeasure T L) =
      ∫ z, η.eta z.1 * Vprime (u z) * v z
        ∂edp079P3SpacetimeMeasure T L := by
    apply integral_congr_ae
    filter_upwards [] with z
    ring
  rw [hforce] at hpot
  have hmech := hmechanical η
  dsimp only [edp079P5Energy, edp079P5Pair, edp079P5DissipationWork] at hmech ⊢
  simp only [integral_zero, mul_zero, add_zero] at hmech
  dsimp only [edp079P3SpacetimeMeasure] at hpot hmech ⊢
  linarith

#print axioms edp079P4_full_weak_energy_equality_same_subsequence

/-- A physical trace balance and its slice representatives give the full
weak energy equality, including the potential, on the same modal subsequence. -/
theorem edp079P4_full_energy_of_physical_trace_same_subsequence
    {L T ρ ν γ ε κ c B K : ℝ} (hL : 0 < L) (hT : 0 < T) (hρ : 0 < ρ)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hVp : Continuous Vprime)
    {u₀ p₀ w₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit family a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (I : EDP079P5PreparedData family a u₀ p₀ w₀ u₁)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField family a n (t, x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P4VelocityField family a n (t, x) ^ 2) ≤ K)
    (U : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (W : ℝ → edp079H1GradientCompletion hL)
    (Z : ℝ → edp079H02CurvatureCompletion hL)
    (hvs : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => v (t,x)) 2 (edp079P4SpaceMeasure L),
        U t = ρ • ht.toLp _)
    (hws : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => w (t,x)) 2 (edp079P4SpaceMeasure L),
        (W t : Lp ℝ 2 (edp079P4SpaceMeasure L)) = ht.toLp _ ∧
        (Z t : Lp ℝ 2 (edp079P4SpaceMeasure L)) = ht.toLp _)
    (hps : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => p (t,x)) 2 (edp079P4SpaceMeasure L),
        edp079H02CurvatureCompletionToSlopeLp hL (Z t) = ht.toLp _)
    (htrace : ∀ t ∈ Set.Icc (0 : ℝ) T,
      edp079P4_physical_trace_energy (ρ := ρ) (ε := ε) (c := c) hL U W Z t -
        (ρ / 2 * ‖u₁‖ ^ 2 + ε / 2 * ‖W 0‖ ^ 2 +
          edp079SpectralIndurationEnergy (ε := 1) hL c
            (edp079P4_curvature_phase hL (Z 0))) =
        ∫ r in (0 : ℝ)..t,
          edp079P4_physical_trace_residual (ν := ν) (γ := γ) (κ := κ)
            (Vprime := Vprime) u p v q r)
    (η : EDP079P5EnergyTest T) :
    edp079P5Energy (edp079P3SpacetimeMeasure T L) (fun z => -η.eta' z.1)
        ρ ε c P u p w v +
      edp079P5DissipationWork (edp079P3SpacetimeMeasure T L)
        (fun z => η.eta z.1) ν γ κ p v q =
      η.eta 0 * (edp079P4_physical_trace_energy (ρ := ρ) (ε := ε) (c := c) hL U W Z 0 +
        ∫ x, P (u₀ x) ∂edp079P4SpaceMeasure L) := by
  have hpot := M.nonlinear.potential.memLimit
  have hind := (edp079P5_limit_energy_terms_integrable family a hL
    (show Continuous (fun _ : ℝ => (0 : ℝ)) from continuous_const) hB M).1
  have hEslice := edp079P4_physical_trace_energy_slices (ε := ε) (c := c)
    hL hρ U W Z p w v hind hvs hws hps
  apply edp079P4_full_weak_energy_equality_same_subsequence hL hT.le family a hP hVp M I hB hK
    (edp079P4_physical_trace_energy (ρ := ρ) (ε := ε) (c := c) hL U W Z 0) ?_ η
  intro η'
  exact edp079P4_physical_trace_mechanical_test hL hT U u₁ W Z u p w v q
    hpot hind hEslice htrace η'

#print axioms edp079P4_full_energy_of_physical_trace_same_subsequence

/-- Extend the clamped curvature trace while retaining its physical
slope and curvature representatives on the same time interval. -/
theorem edp079P4_virial_clamped_trace_extension
    {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (u p w : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hspace : EDP079P3WeakSpatialDerivative T L u p)
    (P : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L)) (hP : Continuous P)
    (W : ℝ → edp079H1GradientCompletion hL)
    (hW : ContinuousOn W (Set.Icc (0 : ℝ) T))
    (hWP : ∀ t ∈ Set.Icc (0 : ℝ) T, edp079H1GradientToValue hL (W t) = P t)
    (hps : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => p (t,x)) 2 (edp079P4SpaceMeasure L), P t = ht.toLp _)
    (hws : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => w (t,x)) 2 (edp079P4SpaceMeasure L),
        (W t : Lp ℝ 2 (edp079P4SpaceMeasure L)) = ht.toLp _) :
    ∃ Z : ℝ → edp079H02CurvatureCompletion hL,
      Continuous Z ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        (Z t : Lp ℝ 2 (edp079P4SpaceMeasure L)) = W t ∧
        P t = edp079H02CurvatureCompletionToSlopeLp hL (Z t)) ∧
      (∀ᵐ t ∂edp079P4SpaceMeasure T,
        ∃ ht : MemLp (fun x => w (t,x)) 2 (edp079P4SpaceMeasure L),
          (W t : Lp ℝ 2 (edp079P4SpaceMeasure L)) = ht.toLp _ ∧
          (Z t : Lp ℝ 2 (edp079P4SpaceMeasure L)) = ht.toLp _) ∧
      ∀ᵐ t ∂edp079P4SpaceMeasure T,
        ∃ ht : MemLp (fun x => p (t,x)) 2 (edp079P4SpaceMeasure L),
          edp079H02CurvatureCompletionToSlopeLp hL (Z t) = ht.toLp _ := by
  have hclamped := edp079P4_curvature_trace_mem_clamped_completion
    hL hT u p hspace P hP hps W hWP
  obtain ⟨Z₀, hZ₀, hZ₀W⟩ :=
    edp079P4_clamped_curvature_strong_trace hL W hW hclamped
  let Z : ℝ → edp079H02CurvatureCompletion hL := fun t => Z₀ (Set.projIcc 0 T hT.le t)
  have hZ : Continuous Z :=
    (continuousOn_iff_continuous_domRestrict.mp hZ₀).comp continuous_projIcc
  have hZW (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
      (Z t : Lp ℝ 2 (edp079P4SpaceMeasure L)) = W t := by
    simp only [Z, Set.projIcc_of_mem hT.le ht]
    exact hZ₀W t ht
  have hPZ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
      P t = edp079H02CurvatureCompletionToSlopeLp hL (Z t) := by
    rw [← hWP t ht]
    exact edp079P4_clamped_curvature_slope_eq hL (W t) (Z t) (hZW t ht)
  refine ⟨Z, hZ, fun t ht => ⟨hZW t ht, hPZ t ht⟩, ?_, ?_⟩
  · filter_upwards [hws, ae_restrict_mem measurableSet_Icc] with t ht htI
    obtain ⟨hm, hmW⟩ := ht
    exact ⟨hm, hmW, (hZW t htI).trans hmW⟩
  · filter_upwards [hps, ae_restrict_mem measurableSet_Icc] with t ht htI
    obtain ⟨hm, hmP⟩ := ht
    exact ⟨hm, (hPZ t htI).symm.trans hmP⟩

#print axioms edp079P4_virial_clamped_trace_extension

/-- The virial construction supplies the physical induration chain and
the bending trace together on one further Galerkin subsequence. -/
theorem edp079Galerkin_virial_induration_bending_chain
    {L T : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (hL : 0 < L) (hT : 0 < T)
    {ρ ν γ ε κ c B V : ℝ} (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ) (hB : 0 ≤ B)
    {Pot Vprime : ℝ → ℝ} (hPot : ∀ y, HasDerivAt Pot (-Vprime y) y)
    (hVp : Continuous Vprime)
    (hs : ∀ j t, t ∈ Set.Icc (0 : ℝ) T → ∀ i : Fin j,
      edp079GalerkinTrajectoryModeResidual (family.finite j).toGalerkinFamily (a j)
        ρ ν γ ε κ c Vprime t i = 0)
    (ha : ∀ j, Continuous (a j).dAcceleration)
    (hBbound : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXX (family.finite j).toGalerkinFamily (a j) t x) ^ 2) ≤ B)
    (hVbound : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (family.finite j).toGalerkinFamily (a j) t x) ^ 2) ≤ V)
    (hsmall : 4 * |c| * L * B * edp079VirialA2Constant < ε)
    {u₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (H : EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime u₀ u₁ u p w v q)
    (s : ℕ → ℕ)
    (hp : Tendsto (fun n => edp079P3SlopeLp family a T (s n)) atTop (𝓝 p))
    (hw : Tendsto (fun n => edp079P3CurvatureLp hL.le family a T (s n)) atTop (𝓝 w))
    (g : ℝ → edp079H1GradientCompletion hL)
    (hg : MemLp g 2 (edp079P4SpaceMeasure T))
    (U : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hgU : ∀ᵐ t ∂edp079P4SpaceMeasure T, edp079H1GradientToValue hL (g t) = U t)
    (hU : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ hv : MemLp (fun x => v (t,x)) 2 (edp079P4SpaceMeasure L),
        U t = ρ • hv.toLp _) :
    ∃ (r : ℕ → ℕ) (k : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
      (W : ℝ → edp079H1GradientCompletion hL)
      (Z : ℝ → edp079H02CurvatureCompletion hL),
      StrictMono r ∧
      EDP079P4WeakLimit (edp079P3SpacetimeMeasure T L)
        (fun n => edp079GalerkinThirdDerivativeField family a (s (r n))) k ∧
      Continuous Z ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, (Z t : Lp ℝ 2 (edp079P4SpaceMeasure L)) = W t) ∧
      (∀ᵐ t ∂edp079P4SpaceMeasure T,
        ∃ ht : MemLp (fun x => w (t,x)) 2 (edp079P4SpaceMeasure L),
          (W t : Lp ℝ 2 (edp079P4SpaceMeasure L)) = ht.toLp _ ∧
          (Z t : Lp ℝ 2 (edp079P4SpaceMeasure L)) = ht.toLp _) ∧
      (∀ᵐ t ∂edp079P4SpaceMeasure T,
        ∃ ht : MemLp (fun x => p (t,x)) 2 (edp079P4SpaceMeasure L),
          edp079H02CurvatureCompletionToSlopeLp hL (Z t) = ht.toLp _) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        ‖W t‖ ^ 2 - ‖W 0‖ ^ 2 =
          -2 * ∫ r' in (0 : ℝ)..t, ∫ x, q (r',x) * k (r',x)
            ∂edp079P4SpaceMeasure L) ∧
      (∀ F : ℝ → edp079H1GradientCompletion hL,
        (∀ φ : EDP079RegularClampedTest L,
          ∀ᵐ t ∂edp079P4SpaceMeasure T,
            ⟪F t, edp079H1GradientOfRegular hL φ⟫_ℝ =
              -edp079P4ModalForce ν γ ε κ c Vprime u p w v q φ t) →
        ∀ᵐ t ∂edp079P4SpaceMeasure T,
          ⟪F t, g t⟫_ℝ =
            ρ * ((∫ x, (-(ν * q (t,x) - ε * k (t,x) -
              c * (p (t,x) * w (t,x) ^ 2 + p (t,x) ^ 2 * k (t,x)))) * q (t,x)
              ∂edp079P4SpaceMeasure L) +
              ∫ x, (-(γ * v (t,x) + κ * p (t,x) - Vprime (u (t,x)))) * v (t,x)
                ∂edp079P4SpaceMeasure L)) ∧
      Integrable (fun z => (p z * w z ^ 2 + p z ^ 2 * k z) * q z)
        (edp079P3SpacetimeMeasure T L) ∧
      ∀ a b, a ∈ Set.Icc (0 : ℝ) T → b ∈ Set.Icc (0 : ℝ) T →
        edp079SpectralIndurationEnergy (ε := 1) hL c
            (edp079P4_curvature_phase hL (Z b)) -
          edp079SpectralIndurationEnergy (ε := 1) hL c
            (edp079P4_curvature_phase hL (Z a)) =
        -c * ∫ t in a..b, ∫ x,
          (p (t,x) * w (t,x) ^ 2 + p (t,x) ^ 2 * k (t,x)) * q (t,x)
            ∂edp079P4SpaceMeasure L := by
  obtain ⟨r, k, P, Q, W, K, hr, hk, hgradient, hcubic, hPc, hPac, hQ, hder, hK, hforce, hks,
    hW, hWP, hps, hqs, hws, hbending⟩ :=
    edp079Galerkin_virial_weak_bending_balance family a hL hT hρ hν hγ hB hPot hVp
      hs ha hBbound hVbound hsmall H s hp hw g hg U hgU hU
  obtain ⟨Z, hZ, hZW, hwsZ, hpsZ⟩ :=
    edp079P4_virial_clamped_trace_extension hL hT u p w H.spatial.slope P hPc W hW
      (fun t ht => (hWP t ht).2) hps hws
  have hPZ : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      P t = edp079H02CurvatureCompletionToSlopeLp hL (Z t) :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => (hZW t ht).2
  have hKZ : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      (Z t : Lp ℝ 2 (edp079P4SpaceMeasure L)) =
        (edp079H1GradientForce hL (K t) : Lp ℝ 2 (edp079P4SpaceMeasure L)) := by
    filter_upwards [hforce, ae_restrict_mem measurableSet_Icc] with t ht htI
    rw [(hZW t htI).1, ht]
  have hZslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => w (t,x)) 2 (edp079P4SpaceMeasure L),
        (Z t : Lp ℝ 2 (edp079P4SpaceMeasure L)) = ht.toLp _ := by
    filter_upwards [hwsZ] with t ht
    obtain ⟨hm, _, hz⟩ := ht
    exact ⟨hm, hz⟩
  obtain ⟨hJ, hchain⟩ := edp079P4_weak_induration_balance_physical hL hT c
    Z P Q K p w k q hZ hPc hPac hQ hK hder hPZ hKZ hps hZslice hks hqs
  have hptop := edp079Galerkin_slope_memLp_top_of_curvature_bound hL family a s B hBbound p hp
  have hw2 := edp079Galerkin_curvature_square_memLp_of_virial family a hL hT.le hρ hν hγ
    hPot hVp hs ha hBbound hVbound hsmall s w hw
  have hwork (F : ℝ → edp079H1GradientCompletion hL)
      (hmodal : ∀ φ : EDP079RegularClampedTest L,
        ∀ᵐ t ∂edp079P4SpaceMeasure T,
          ⟪F t, edp079H1GradientOfRegular hL φ⟫_ℝ =
            -edp079P4ModalForce ν γ ε κ c Vprime u p w v q φ t) :
      ∀ᵐ t ∂edp079P4SpaceMeasure T,
        ⟪F t, g t⟫_ℝ =
          ρ * ((∫ x, (-(ν * q (t,x) - ε * k (t,x) -
            c * (p (t,x) * w (t,x) ^ 2 + p (t,x) ^ 2 * k (t,x)))) * q (t,x)
            ∂edp079P4SpaceMeasure L) +
            ∫ x, (-(γ * v (t,x) + κ * p (t,x) - Vprime (u (t,x)))) * v (t,x)
              ∂edp079P4SpaceMeasure L) := by
    obtain ⟨A, B', hpair, hrep⟩ :=
      edp079P4_dual_force_variable_test_ae hL H F hmodal hptop hw2 hgradient hcubic
    exact edp079P4_dual_force_velocity_work_ae hL F g A B' hpair hrep H.velocitySpace U hgU hU
  refine ⟨r, k, W, Z, hr, hk, hZ, (fun t ht => (hZW t ht).1),
    hwsZ, hpsZ, ?_, hwork, hJ, hchain⟩
  intro t ht
  exact hbending 0 ⟨le_rfl, hT.le⟩ t ht ht.1

#print axioms edp079Galerkin_virial_induration_bending_chain

/-- The physical dual work and the three energy chains give the full
weak energy equality on the modal Galerkin subsequence. -/
theorem edp079P4_full_energy_of_physical_work_same_subsequence
    {L T ρ ν γ ε κ c B K₀ : ℝ} (hL : 0 < L) (hT : 0 < T) (hρ : 0 < ρ)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hVp : Continuous Vprime)
    {u₀ p₀ w₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit family a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (I : EDP079P5PreparedData family a u₀ p₀ w₀ u₁)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField family a n (t, x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P4VelocityField family a n (t, x) ^ 2) ≤ K₀)
    (k : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (F g : ℝ → edp079H1GradientCompletion hL)
    (U : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (W : ℝ → edp079H1GradientCompletion hL)
    (Z : ℝ → edp079H02CurvatureCompletion hL)
    (hvs : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => v (t,x)) 2 (edp079P4SpaceMeasure L),
        U t = ρ • ht.toLp _)
    (hws : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => w (t,x)) 2 (edp079P4SpaceMeasure L),
        (W t : Lp ℝ 2 (edp079P4SpaceMeasure L)) = ht.toLp _ ∧
        (Z t : Lp ℝ 2 (edp079P4SpaceMeasure L)) = ht.toLp _)
    (hps : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => p (t,x)) 2 (edp079P4SpaceMeasure L),
        edp079H02CurvatureCompletionToSlopeLp hL (Z t) = ht.toLp _)
    (hwork : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ⟪F t, g t⟫_ℝ =
        ρ * ((∫ x, (-(ν * q (t,x) - ε * k (t,x) -
          c * (p (t,x) * w (t,x) ^ 2 + p (t,x) ^ 2 * k (t,x)))) * q (t,x)
          ∂edp079P4SpaceMeasure L) +
          ∫ x, (-(γ * v (t,x) + κ * p (t,x) - Vprime (u (t,x)))) * v (t,x)
            ∂edp079P4SpaceMeasure L))
    (hkinetic : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖U t‖ ^ 2 - ρ ^ 2 * ‖u₁‖ ^ 2 =
        2 * ∫ r in (0 : ℝ)..t, ⟪F r, g r⟫_ℝ)
    (hbending : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖W t‖ ^ 2 - ‖W 0‖ ^ 2 =
        -2 * ∫ r in (0 : ℝ)..t, ∫ x, q (r,x) * k (r,x)
          ∂edp079P4SpaceMeasure L)
    (hJ : Integrable (fun z => (p z * w z ^ 2 + p z ^ 2 * k z) * q z)
      (edp079P3SpacetimeMeasure T L))
    (hchain : ∀ a b, a ∈ Set.Icc (0 : ℝ) T → b ∈ Set.Icc (0 : ℝ) T →
      edp079SpectralIndurationEnergy (ε := 1) hL c
          (edp079P4_curvature_phase hL (Z b)) -
        edp079SpectralIndurationEnergy (ε := 1) hL c
          (edp079P4_curvature_phase hL (Z a)) =
      -c * ∫ t in a..b, ∫ x,
        (p (t,x) * w (t,x) ^ 2 + p (t,x) ^ 2 * k (t,x)) * q (t,x)
          ∂edp079P4SpaceMeasure L)
    (η : EDP079P5EnergyTest T) :
    edp079P5Energy (edp079P3SpacetimeMeasure T L) (fun z => -η.eta' z.1)
        ρ ε c P u p w v +
      edp079P5DissipationWork (edp079P3SpacetimeMeasure T L)
        (fun z => η.eta z.1) ν γ κ p v q =
      η.eta 0 * (edp079P4_physical_trace_energy (ρ := ρ) (ε := ε) (c := c) hL U W Z 0 +
        ∫ x, P (u₀ x) ∂edp079P4SpaceMeasure L) := by
  let R : ℝ → ℝ := edp079P4_physical_trace_residual (ν := ν) (γ := γ) (κ := κ)
    (Vprime := Vprime) u p v q
  let J : ℝ → ℝ := fun t => ∫ x,
    (p (t,x) * w (t,x) ^ 2 + p (t,x) ^ 2 * k (t,x)) * q (t,x)
      ∂edp079P4SpaceMeasure L
  have hsplit := edp079P4_split_dual_velocity_work_ae hL u p w v q k F g hJ hwork
  have hR : IntegrableOn R (Set.Icc (0 : ℝ) T) volume :=
    edp079P4_residual_velocity_work_integrable u p v q M.nonlinear.potential.memLimit
  have hJI : IntegrableOn J (Set.Icc (0 : ℝ) T) volume := hJ.integral_prod_left
  have htrace : ∀ t ∈ Set.Icc (0 : ℝ) T,
      edp079P4_physical_trace_energy (ρ := ρ) (ε := ε) (c := c) hL U W Z t -
        (ρ / 2 * ‖u₁‖ ^ 2 + ε / 2 * ‖W 0‖ ^ 2 +
          edp079SpectralIndurationEnergy (ε := 1) hL c
            (edp079P4_curvature_phase hL (Z 0))) =
        ∫ r in (0 : ℝ)..t, R r := by
    intro t ht
    have hRt : IntervalIntegrable R volume 0 t := by
      apply (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2
      exact hR.mono_set (Set.Icc_subset_Icc_right ht.2)
    have hJt : IntervalIntegrable J volume 0 t := by
      apply (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2
      exact hJI.mono_set (Set.Icc_subset_Icc_right ht.2)
    exact edp079P4_kinetic_bending_induration_balance hL hρ.ne' c q k F g U u₁ W Z R J
      hsplit hkinetic hbending t ht hRt hJt (hchain 0 t ⟨le_rfl, hT.le⟩ ht)
  exact edp079P4_full_energy_of_physical_trace_same_subsequence hL hT hρ family a hP hVp
    M I hB hK U W Z hvs hws hps htrace η

#print axioms edp079P4_full_energy_of_physical_work_same_subsequence

/-- The virial and kinetic constructions yield the complete weak energy
identity on one refinement of the modal Galerkin subsequence. -/
theorem edp079Galerkin_virial_full_weak_energy
    {L T ρ ν γ ε κ c B K : ℝ} (hL : 0 < L) (hT : 0 < T)
    (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ) (hB₀ : 0 ≤ B)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hVp : Continuous Vprime)
    (hs : ∀ n t, t ∈ Set.Icc (0 : ℝ) T → ∀ i : Fin n,
      edp079GalerkinTrajectoryModeResidual (family.finite n).toGalerkinFamily (a n)
        ρ ν γ ε κ c Vprime t i = 0)
    (ha : ∀ n, Continuous (a n).dAcceleration)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXX (family.finite n).toGalerkinFamily (a n) t x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (family.finite n).toGalerkinFamily (a n) t x) ^ 2) ≤ K)
    (hsmall : 4 * |c| * L * B * edp079VirialA2Constant < ε)
    {u₀ p₀ w₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit family a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (H : EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime u₀ u₁ u p w v q)
    (I : EDP079P5PreparedData family a u₀ p₀ w₀ u₁)
    (hv : ∀ j, MemLp (edp079GalerkinVelocityGradientForce hL
      (family.finite j).toGalerkinFamily (a j) ρ) 2 (edp079P4SpaceMeasure T))
    (f d : Lp (edp079H1GradientCompletion hL) 2 (edp079P4SpaceMeasure T))
    (hvlim : ∀ z, Tendsto (fun j => ⟪(hv (s j)).toLp _, z⟫_ℝ) atTop (𝓝 ⟪d, z⟫_ℝ))
    (hweak : ∀ (η : EDP079P4TimeTest T), η.eta 0 = 0 →
      ∀ z : edp079H1GradientCompletion hL,
        ⟪f, (edp079_gradient_time_test_memLp hL η.eta η.hc z).toLp _⟫_ℝ =
          -⟪d, (edp079_gradient_time_test_memLp hL η.eta' η.hdc z).toLp _⟫_ℝ) :
    ∃ (r : ℕ → ℕ) (k : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
      (U : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
      (W : ℝ → edp079H1GradientCompletion hL)
      (Z : ℝ → edp079H02CurvatureCompletion hL),
      StrictMono r ∧
      EDP079P4WeakLimit (edp079P3SpacetimeMeasure T L)
        (fun n => edp079GalerkinThirdDerivativeField family a (s (r n))) k ∧
      U 0 = ρ • u₁ ∧ Continuous Z ∧
      (Z 0 : Lp ℝ 2 (edp079P4SpaceMeasure L)) = W 0 ∧
      (∀ᵐ t ∂edp079P4SpaceMeasure T,
        ∃ ht : MemLp (fun x => p (t,x)) 2 (edp079P4SpaceMeasure L),
          edp079H02CurvatureCompletionToSlopeLp hL (Z t) = ht.toLp _) ∧
      ∀ η : EDP079P5EnergyTest T,
        edp079P5Energy (edp079P3SpacetimeMeasure T L) (fun z => -η.eta' z.1)
            ρ ε c P u p w v +
          edp079P5DissipationWork (edp079P3SpacetimeMeasure T L)
            (fun z => η.eta z.1) ν γ κ p v q =
          η.eta 0 * (edp079P4_physical_trace_energy (ρ := ρ) (ε := ε) (c := c) hL U W Z 0 +
            ∫ x, P (u₀ x) ∂edp079P4SpaceMeasure L) := by
  obtain ⟨V, g, U, _, _, hg, hgU, hU, _, hU0, hmodal, hkinetic⟩ :=
    edp079Galerkin_weak_solution_kinetic_chain_and_force hL hT hρ H family a K hK
      hv s f d hvlim hweak M.velocity
  obtain ⟨r, k, W, Z, hr, hk, hZ, hZW, hws, hps, hbending, hwork, hJ, hchain⟩ :=
    edp079Galerkin_virial_induration_bending_chain family a hL hT hρ hν hγ hB₀ hP hVp
      hs ha hB hK hsmall H s M.slope M.curvature g hg U hgU hU
  refine ⟨r, k, U, W, Z, hr, hk, hU0, hZ, hZW 0 ⟨le_rfl, hT.le⟩, hps, ?_⟩
  intro η
  apply edp079P4_full_energy_of_physical_work_same_subsequence hL hT hρ family a hP hVp
    M I (by simpa only [edp079P3CurvatureField] using hB)
    (by simpa only [edp079P4VelocityField] using hK)
    k f g U W Z hU hws hps (hwork f hmodal) hkinetic hbending hJ hchain η

#print axioms edp079Galerkin_virial_full_weak_energy

/-- Strong field convergence is preserved by a strictly increasing extraction. -/
theorem EDP079P4StrongLimit.restrict_subsequence
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ENNReal} {fN : ℕ → Ω → ℝ} {f : Ω → ℝ}
    (h : EDP079P4StrongLimit μ p fN f) {r : ℕ → ℕ} (hr : StrictMono r) :
    EDP079P4StrongLimit μ p (fun n => fN (r n)) f :=
  ⟨fun n => h.memSeq (r n), h.memLimit, h.tends.comp hr.tendsto_atTop⟩

/-- Every component of the modal limit survives the same further extraction. -/
theorem EDP079P4ModalLimit.restrict_subsequence
    {T L ρ ν γ ε κ c : ℝ} {hL : 0 < L}
    {F : EDP079SpectralEigenGalerkinFamily L} {a : ∀ n, EDP079GalerkinTrajectory n}
    {Vprime : ℝ → ℝ} {u₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)} {s r : ℕ → ℕ}
    {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (hr : StrictMono r) :
    EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ (s ∘ r) u p w v q := by
  refine ⟨M.indices.comp hr, ?_, ?_, ?_, M.displacement.comp hr.tendsto_atTop,
    M.slope.comp hr.tendsto_atTop, M.curvature.comp hr.tendsto_atTop,
    ?_, ?_, M.spatial, M.timeTrace, M.slopeTime, M.velocitySpace,
    M.velocityTrace, ?_, M.balance, ?_⟩
  · intro ψ hψ
    exact (M.initialVelocityWeak ψ hψ).comp hr.tendsto_atTop
  · intro j t ht i
    exact M.galerkinSystem (r j) t ht i
  · intro j
    exact M.accelerationContinuous (r j)
  · intro ψ hψ
    exact (M.velocity ψ hψ).comp hr.tendsto_atTop
  · intro ψ hψ
    exact (M.velocityX ψ hψ).comp hr.tendsto_atTop
  · intro k
    obtain ⟨hc, hz, ht, hae⟩ := M.moment k
    exact ⟨hc, hz, fun t ht' => (ht t ht').comp hr.tendsto_atTop, hae⟩
  · exact ⟨M.nonlinear.firstFlux.restrict_subsequence hr,
      M.nonlinear.secondFlux.restrict_subsequence hr,
      M.nonlinear.potential.restrict_subsequence hr⟩

#print axioms EDP079P4ModalLimit.restrict_subsequence

/-- The continuous kinetic pivot trace identifies the terminal modal velocity
moments used in the Galerkin limit. -/
theorem EDP079P4ModalLimit.velocity_trace_eq_pivot
    {L T ρ ν γ ε κ c : ℝ} {hL : 0 < L}
    {family : EDP079SpectralEigenGalerkinFamily L}
    {a : ∀ n, EDP079GalerkinTrajectory n}
    {Vprime : ℝ → ℝ} {u₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit family a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (hT : 0 < T) (U : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hU : ContinuousOn U (Set.Icc 0 T))
    (hphysical : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => v (t, x)) 2 (edp079P4SpaceMeasure L),
        U t = ρ • ht.toLp (fun x => v (t, x)))
    (k : ℕ) :
    ⟪U T, edp079H02ValueLp hL (edp079P4Mode family k)⟫_ℝ =
      ρ * EDP079P4ModalLimit.velocityTraceValue family a M k := by
  let m := Classical.choose (M.velocityTrace k)
  obtain ⟨hm, _, hmrepr, _⟩ := Classical.choose_spec (M.velocityTrace k)
  have hpair : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ⟪U t, edp079H02ValueLp hL (edp079P4Mode family k)⟫_ℝ = ρ * m t := by
    filter_upwards [hphysical, hmrepr] with t ht hmt
    obtain ⟨ht, htU⟩ := ht
    change (∫ x, v (t, x) * (edp079P4Mode family k).phi x
      ∂edp079P4SpaceMeasure L) = m t at hmt
    rw [htU, real_inner_smul_left, L2.inner_def, ← hmt]
    apply congrArg (fun r : ℝ => ρ * r)
    apply integral_congr_ae
    filter_upwards [ht.coeFn_toLp,
      (edp079H02ValueMemLp hL (edp079P4Mode family k)).coeFn_toLp] with x hx hy
    change edp079H02ValueLp hL (edp079P4Mode family k) x =
      (edp079P4Mode family k).phi x at hy
    simp only [hx, hy, Real.inner_apply]
  have hmcont : ContinuousOn m (Set.Icc 0 T) := by
    simpa only [Set.uIcc_of_le hT.le] using hm.continuousOn
  have heq := Measure.eqOn_Icc_of_ae_eq volume (ne_of_lt hT) hpair
    (hU.inner continuousOn_const) (continuousOn_const.mul hmcont)
    (show T ∈ Set.Icc (0 : ℝ) T from ⟨hT.le, le_rfl⟩)
  simpa only [EDP079P4ModalLimit.velocityTraceValue, m] using heq

#print axioms EDP079P4ModalLimit.velocity_trace_eq_pivot

/-- Completeness of the value modes upgrades the finite modal bounds to
lower semicontinuity of the terminal kinetic energy. -/
theorem EDP079P4ModalLimit.terminal_kinetic_energy_lower
    {L T ρ ν γ ε κ c : ℝ} {hL : 0 < L}
    {family : EDP079SpectralEigenGalerkinFamily L}
    {a : ∀ n, EDP079GalerkinTrajectory n}
    {Vprime : ℝ → ℝ} {u₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit family a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (hT : 0 < T) (hVp : Continuous Vprime) (hρ : 0 < ρ)
    (U : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hU : ContinuousOn U (Set.Icc 0 T))
    (hphysical : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => v (t, x)) 2 (edp079P4SpaceMeasure L),
        U t = ρ • ht.toLp (fun x => v (t, x)))
    (ho : Orthonormal ℝ (fun k : ℕ =>
      edp079H02ValueLp hL (edp079P4Mode family k)))
    (hd : (Submodule.span ℝ (Set.range (fun k : ℕ =>
      edp079H02ValueLp hL (edp079P4Mode family k)))).topologicalClosure = ⊤) :
    ∀ δ > 0, ∀ᶠ j in atTop,
      ‖ρ⁻¹ • U T‖ ^ 2 - δ <
      ∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (family.finite (s j)).toGalerkinFamily
          (a (s j)) T x) ^ 2 := by
  let e : ℕ → Lp ℝ 2 (edp079P4SpaceMeasure L) :=
    fun k => edp079H02ValueLp hL (edp079P4Mode family k)
  have hd' : ⊤ ≤ (Submodule.span ℝ (Set.range e)).topologicalClosure := by
    rw [hd]
  let b : HilbertBasis ℕ ℝ (Lp ℝ 2 (edp079P4SpaceMeasure L)) := HilbertBasis.mk ho hd'
  have hb (k : ℕ) : b k = e k := congrFun (HilbertBasis.coe_mk ho hd') k
  let vT : Lp ℝ 2 (edp079P4SpaceMeasure L) := ρ⁻¹ • U T
  have hmoment (k : ℕ) :
      ⟪vT, b k⟫_ℝ = EDP079P4ModalLimit.velocityTraceValue family a M k := by
    rw [hb, show e k = edp079H02ValueLp hL (edp079P4Mode family k) from rfl,
      show vT = ρ⁻¹ • U T from rfl, real_inner_smul_left,
      M.velocity_trace_eq_pivot hT U hU hphysical k]
    field_simp
  have hsum : Tendsto (fun K : ℕ =>
      ∑ k ∈ Finset.range K, (EDP079P4ModalLimit.velocityTraceValue family a M k) ^ 2)
      atTop (𝓝 (‖vT‖ ^ 2)) := by
    have hterm (k : ℕ) : ⟪vT, b k⟫_ℝ * ⟪b k, vT⟫_ℝ =
        (EDP079P4ModalLimit.velocityTraceValue family a M k) ^ 2 := by
      have hm' : ⟪b k, vT⟫_ℝ = EDP079P4ModalLimit.velocityTraceValue family a M k := by
        calc
          _ = ⟪vT, b k⟫_ℝ := real_inner_comm _ _
          _ = _ := hmoment k
      rw [hmoment k, hm']
      ring
    have hs := (b.hasSum_inner_mul_inner vT vT).tendsto_sum_nat
    simpa only [hterm, real_inner_self_eq_norm_sq] using hs
  intro δ hδ
  have hδ2 : 0 < δ / 2 := by positivity
  obtain ⟨K, hK⟩ := (hsum.eventually
    (Ioi_mem_nhds (by linarith : ‖vT‖ ^ 2 - δ / 2 < ‖vT‖ ^ 2))).exists
  filter_upwards [M.terminal_velocity_finite_mode_energy_lower
    family a hT.le hVp hρ K (δ / 2) hδ2] with j hj
  change ‖vT‖ ^ 2 - δ < _
  linarith

#print axioms EDP079P4ModalLimit.terminal_kinetic_energy_lower

/-- The concrete clamped biharmonic modes satisfy the completeness and
orthonormality hypotheses needed for terminal kinetic lower semicontinuity. -/
theorem EDP079P4ModalLimit.concrete_terminal_kinetic_energy_lower
    {L T ρ ν γ ε κ c : ℝ} (hL : 0 < L)
    {a : ∀ n, EDP079GalerkinTrajectory n}
    {Vprime : ℝ → ℝ} {u₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit (edp079ConcreteBiharmonicSpectralFamily hL) a hL
      ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (hT : 0 < T) (hVp : Continuous Vprime) (hρ : 0 < ρ)
    (U : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hU : ContinuousOn U (Set.Icc 0 T))
    (hphysical : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => v (t, x)) 2 (edp079P4SpaceMeasure L),
        U t = ρ • ht.toLp (fun x => v (t, x))) :
    ∀ δ > 0, ∀ᶠ j in atTop,
      ‖ρ⁻¹ • U T‖ ^ 2 - δ <
      ∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT
          ((edp079ConcreteBiharmonicSpectralFamily hL).finite (s j)).toGalerkinFamily
          (a (s j)) T x) ^ 2 := by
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
  apply M.terminal_kinetic_energy_lower hT hVp hρ U hU hphysical
  · simpa [e, edp079P4Mode, edp079ConcreteBiharmonicSpectralFamily,
      clampedBiharmonicFiniteFamily, EDP079IntervalIndependentGalerkinFamily.toGalerkinFamily,
      EDP079IndependentGalerkinFamily.toEDP079GalerkinFamily] using ho
  · simpa [e, edp079P4Mode, edp079ConcreteBiharmonicSpectralFamily,
      clampedBiharmonicFiniteFamily, EDP079IntervalIndependentGalerkinFamily.toGalerkinFamily,
      EDP079IndependentGalerkinFamily.toEDP079GalerkinFamily] using hd

#print axioms EDP079P4ModalLimit.concrete_terminal_kinetic_energy_lower

/-- The virial comparison constant dominates one. -/
theorem edp079VirialA2Constant_one_le : 1 ≤ edp079VirialA2Constant := by
  have hp := Real.pi_pos
  have hpi := Real.pi_lt_four
  have hfirst : 1 ≤ 4 * (1 + Real.pi ^ 4) / Real.pi ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hp)).2
    nlinarith [sq_nonneg (Real.pi ^ 2 - 1)]
  have hsecond : 0 ≤ (6053 / 105 : ℝ) *
      (2 * Real.sqrt 2 / (Real.sqrt 2 - 1)) := by
    have hs := Real.one_lt_sqrt_two
    positivity
  have ht : 1 ≤ edp079VirialA2TestConstant := by
    unfold edp079VirialA2TestConstant
    apply (le_div_iff₀ (by positivity : 0 < Real.pi / 2)).2
    linarith
  have hr1 : 1 ≤ Real.sqrt edp079VirialA2TestConstant := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ht
  have hr2 : 1 ≤ Real.sqrt (6 / 5 : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 6 / 5)
  unfold edp079VirialA2Constant
  nlinarith

/-- Smallness of the virial coefficient keeps the combined bending and
induration weight strictly positive, without assuming `c ≥ 0`. -/
theorem edp079Virial_elastic_weight_pos {L B ε c p : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hsmall : 4 * |c| * L * B * edp079VirialA2Constant < ε)
    (hp : p ^ 2 ≤ L * B) :
    0 < ε + c * p ^ 2 := by
  have hscale : 0 ≤ |c| * L * B := by positivity
  have hweight := mul_le_mul_of_nonneg_left hp (abs_nonneg c)
  have hsign := mul_le_mul_of_nonneg_right (neg_abs_le c) (sq_nonneg p)
  have hA := edp079VirialA2Constant_one_le
  have hscaled := mul_nonneg hscale (show 0 ≤ 4 * edp079VirialA2Constant - 1 by linarith)
  nlinarith

/-- The positive combined elastic weight applies at every Galerkin time,
including the terminal time. -/
theorem edp079Galerkin_virial_elastic_weight_pos {L T B ε c : ℝ}
    (hL : 0 < L) (hB : 0 ≤ B)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n)
    (hbound : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXX (family.finite n).toGalerkinFamily (a n) t x) ^ 2) ≤ B)
    (hsmall : 4 * |c| * L * B * edp079VirialA2Constant < ε)
    (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T)
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) L) :
    0 < ε + c * (edp079GalerkinFieldX (family.finite n).toGalerkinFamily (a n) t x) ^ 2 := by
  let F := (family.finite n).toGalerkinFamily
  let d := (a n).d t
  let p := edp079GalerkinApproximationX F d
  let w := edp079GalerkinApproximationXX F d
  have hp : ContinuousOn p (Set.Icc (0 : ℝ) L) := by
    simpa only [Set.uIcc_of_le hL.le] using
      edp079GalerkinApproximationX_continuousOn
        (family.finite n).toEDP079IntervalIndependentGalerkinFamily d
  have hw : ContinuousOn w (Set.Icc (0 : ℝ) L) := by
    simpa only [Set.uIcc_of_le hL.le] using
      edp079GalerkinApproximationXX_continuousOn
        (family.finite n).toEDP079IntervalIndependentGalerkinFamily d
  have hpoint := edp079_clamped_poincare_pointwise_L2 p w B hL.le hp hw
    (fun x _ => edp079GalerkinApproximationX_hasDerivAt F d x)
    (hbound n t ht) (edp079GalerkinApproximationX_zero_left F d) x hx
  have hsqrt := Real.sq_sqrt (mul_nonneg hL.le hB)
  have hsq : p x ^ 2 ≤ L * B := by
    have hs := (sq_le_sq₀ (abs_nonneg (p x)) (Real.sqrt_nonneg (L * B))).2 hpoint
    simpa only [sq_abs, hsqrt] using hs
  exact edp079Virial_elastic_weight_pos hL.le hB hsmall hsq

#print axioms edp079Galerkin_virial_elastic_weight_pos

/-- Uniform essential convergence of bounded slopes gives uniform essential
convergence of their elastic weights, for either sign of `c`. -/
theorem edp079P5_elastic_weight_convergence
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {pn : ℕ → Ω → ℝ} {p : Ω → ℝ} {R ε c : ℝ} (hR : 0 ≤ R)
    (hpn : ∀ n, ∀ᵐ x ∂μ, |pn n x| ≤ R)
    (hp : ∀ᵐ x ∂μ, |p x| ≤ R)
    (hconv : ∀ δ > 0, ∀ᶠ n in atTop, ∀ᵐ x ∂μ, |pn n x - p x| ≤ δ) :
    ∀ δ > 0, ∀ᶠ n in atTop, ∀ᵐ x ∂μ,
      |(ε + c * pn n x ^ 2) - (ε + c * p x ^ 2)| ≤ δ := by
  intro δ hδ
  let K := |c| * (2 * R)
  let e := δ / (K + 1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have he : 0 < e := by dsimp [e]; positivity
  have hsmall : K * e ≤ δ := by
    dsimp [e]
    have hd : 0 < K + 1 := by linarith
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hd).2
    nlinarith
  filter_upwards [hconv e he] with n hn
  filter_upwards [hpn n, hp, hn] with x hpnx hpx hdiff
  have hsum : |pn n x + p x| ≤ 2 * R := by
    exact (abs_add_le _ _).trans (by linarith)
  have hprod :
      |c| * (|pn n x - p x| * |pn n x + p x|) ≤ K * e := by
    calc
      _ ≤ |c| * (e * (2 * R)) := by gcongr
      _ = K * e := by dsimp [K]; ring
  have heq : (ε + c * pn n x ^ 2) - (ε + c * p x ^ 2) =
      c * ((pn n x - p x) * (pn n x + p x)) := by ring
  rw [heq, abs_mul, abs_mul]
  exact hprod.trans hsmall

#print axioms edp079P5_elastic_weight_convergence

/-- Weak lower semicontinuity survives uniformly converging nonnegative
limit weights when the squared fields have uniformly bounded integrals. -/
theorem edp079P5_variable_weight_square_lower
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} {v : Lp ℝ 2 μ} {b : Ω → ℝ} {bn : ℕ → Ω → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hv : EDP079P4WeakLimit μ f v)
    (hb : MemLp b ⊤ μ) (hbn : ∀ n, MemLp (bn n) ⊤ μ)
    (hpos : ∀ᵐ x ∂μ, 0 ≤ b x) (B : ℝ)
    (hB : ∀ n, ∫ x, f n x ^ 2 ∂μ ≤ B)
    (hweights : ∀ δ > 0, ∀ᶠ n in atTop, ∀ᵐ x ∂μ, |bn n x - b x| ≤ δ) :
    ∀ δ > 0, ∀ᶠ n in atTop,
      (∫ x, b x * v x ^ 2 ∂μ) - δ < ∫ x, bn n x * f n x ^ 2 ∂μ := by
  have hB0 : 0 ≤ B := (integral_nonneg (fun _ => sq_nonneg (f 0 _))).trans (hB 0)
  let D := fun n => ∫ x, (bn n x - b x) * f n x ^ 2 ∂μ
  have hD : Tendsto D atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr
    intro δ hδ
    let e := δ / (B + 1)
    have he : 0 < e := by dsimp [e]; positivity
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hweights e he)
    refine ⟨N, ?_⟩
    intro n hn
    have hi : Integrable (fun x => (bn n x - b x) * f n x ^ 2) μ :=
      ((hbn n).sub hb).integrable_mul (memLp_one_iff_integrable.2 (hf n).integrable_sq)
    have hg : Integrable (fun x => e * f n x ^ 2) μ := (hf n).integrable_sq.const_mul e
    have hpoint : ∀ᵐ x ∂μ, |(bn n x - b x) * f n x ^ 2| ≤ e * f n x ^ 2 := by
      filter_upwards [hN n hn] with x hx
      rw [abs_mul, abs_of_nonneg (sq_nonneg (f n x))]
      exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
    have hle : |D n| ≤ e * B := by
      calc
        |D n| ≤ ∫ x, |(bn n x - b x) * f n x ^ 2| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ x, e * f n x ^ 2 ∂μ := integral_mono_ae hi.abs hg hpoint
        _ = e * (∫ x, f n x ^ 2 ∂μ) := integral_const_mul _ _
        _ ≤ e * B := mul_le_mul_of_nonneg_left (hB n) he.le
    have hsmall : e * B < δ := by
      dsimp [e]
      have hd : 0 < B + 1 := by linarith
      rw [div_mul_eq_mul_div]
      apply (div_lt_iff₀ hd).2
      nlinarith
    simpa only [Real.dist_eq, sub_zero] using hle.trans_lt hsmall
  obtain ⟨m, hm, hmle⟩ := edp079P5_weighted_square_minorant hf hv hb hpos
  have hminor : Tendsto (fun n => m n + D n) atTop
      (𝓝 (∫ x, b x * v x ^ 2 ∂μ)) := by
    simpa only [add_zero] using hm.add hD
  intro δ hδ
  filter_upwards [hminor.eventually (Ioi_mem_nhds (by linarith : _ - δ < _))] with n hn
  have hbnint : Integrable (fun x => bn n x * f n x ^ 2) μ :=
    (hbn n).integrable_mul (memLp_one_iff_integrable.2 (hf n).integrable_sq)
  have hbint : Integrable (fun x => b x * f n x ^ 2) μ :=
    hb.integrable_mul (memLp_one_iff_integrable.2 (hf n).integrable_sq)
  have hdiff : D n = (∫ x, bn n x * f n x ^ 2 ∂μ) -
      (∫ x, b x * f n x ^ 2 ∂μ) := by
    dsimp [D]
    rw [← integral_sub hbnint hbint]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by ring
  rw [hdiff] at hn
  linarith [hmle n]

#print axioms edp079P5_variable_weight_square_lower

/-- The virial estimates construct the dual kinetic limits on a refinement
of the modal subsequence; no independent dual-limit hypothesis is needed. -/
theorem edp079Galerkin_virial_full_weak_energy_refined
    {L T ρ ν γ ε κ c B K : ℝ} (hL : 0 < L) (hT : 0 < T)
    (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ) (hB₀ : 0 ≤ B)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hVp : Continuous Vprime)
    (hs : ∀ n t, t ∈ Set.Icc (0 : ℝ) T → ∀ i : Fin n,
      edp079GalerkinTrajectoryModeResidual (family.finite n).toGalerkinFamily (a n)
        ρ ν γ ε κ c Vprime t i = 0)
    (ha : ∀ n, Continuous (a n).dAcceleration)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXX (family.finite n).toGalerkinFamily (a n) t x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (family.finite n).toGalerkinFamily (a n) t x) ^ 2) ≤ K)
    (hsmall : 4 * |c| * L * B * edp079VirialA2Constant < ε)
    {u₀ p₀ w₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit family a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (H : EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime u₀ u₁ u p w v q)
    (I : EDP079P5PreparedData family a u₀ p₀ w₀ u₁) :
    ∃ (r : ℕ → ℕ) (k : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
      (U : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
      (W : ℝ → edp079H1GradientCompletion hL)
      (Z : ℝ → edp079H02CurvatureCompletion hL),
      StrictMono r ∧
      EDP079P4WeakLimit (edp079P3SpacetimeMeasure T L)
        (fun n => edp079GalerkinThirdDerivativeField family a (s (r n))) k ∧
      U 0 = ρ • u₁ ∧ Continuous Z ∧
      (Z 0 : Lp ℝ 2 (edp079P4SpaceMeasure L)) = W 0 ∧
      (∀ᵐ t ∂edp079P4SpaceMeasure T,
        ∃ ht : MemLp (fun x => p (t,x)) 2 (edp079P4SpaceMeasure L),
          edp079H02CurvatureCompletionToSlopeLp hL (Z t) = ht.toLp _) ∧
      ∀ η : EDP079P5EnergyTest T,
        edp079P5Energy (edp079P3SpacetimeMeasure T L) (fun z => -η.eta' z.1)
            ρ ε c P u p w v +
          edp079P5DissipationWork (edp079P3SpacetimeMeasure T L)
            (fun z => η.eta z.1) ν γ κ p v q =
          η.eta 0 * (edp079P4_physical_trace_energy (ρ := ρ) (ε := ε) (c := c) hL U W Z 0 +
            ∫ x, P (u₀ x) ∂edp079P4SpaceMeasure L) := by
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  let : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩
  obtain ⟨Bf, _, hf⟩ :=
    edp079Galerkin_accelerationGradientForce_uniform_L2 family a hL hT.le hρ hν hγ
      hP hVp hs ha hB hK hsmall
  obtain ⟨Bv, _, hv⟩ :=
    edp079Galerkin_velocityGradientForce_uniform_L2 family a hL hT.le ρ K hK
  choose f hfbound using hf
  choose v hvbound using hv
  obtain ⟨r₁, F, hr₁, hF⟩ := edp079P4_weak_subsequence
    (fun j => (f (s j)).toLp _) (R := √Bf) (fun j => by
      have h := Real.sqrt_le_sqrt (hfbound (s j))
      simpa only [Real.sqrt_sq (norm_nonneg _)] using h)
  obtain ⟨r₂, D, hr₂, hD⟩ := edp079P4_weak_subsequence
    (fun j => (v (s (r₁ j))).toLp _) (R := √Bv) (fun j => by
      have h := Real.sqrt_le_sqrt (hvbound (s (r₁ j)))
      simpa only [Real.sqrt_sq (norm_nonneg _)] using h)
  let r := r₁ ∘ r₂
  have hr : StrictMono r := hr₁.comp hr₂
  have hF' : ∀ z, Tendsto (fun j => ⟪(f (s (r j))).toLp _, z⟫_ℝ) atTop (𝓝 ⟪F, z⟫_ℝ) :=
    fun z => (hF z).comp hr₂.tendsto_atTop
  have hD' : ∀ z, Tendsto (fun j => ⟪(v (s (r j))).toLp _, z⟫_ℝ) atTop (𝓝 ⟪D, z⟫_ℝ) :=
    hD
  have hweak : ∀ (η : EDP079P4TimeTest T), η.eta 0 = 0 →
      ∀ z : edp079H1GradientCompletion hL,
        ⟪F, (edp079_gradient_time_test_memLp hL η.eta η.hc z).toLp _⟫_ℝ =
          -⟪D, (edp079_gradient_time_test_memLp hL η.eta' η.hdc z).toLp _⟫_ℝ := by
    intro η hη z
    exact edp079Galerkin_gradientForce_weak_time_derivative hL hT.le family a ρ ha (s ∘ r)
      (fun j => f (s (r j))) (fun j => v (s (r j))) F D hF' hD' η hη z
  obtain ⟨r', k, U, W, Z, hr', hk, hU0, hZ, hZW, hps, henergy⟩ :=
    edp079Galerkin_virial_full_weak_energy hL hT hρ hν hγ hB₀ family a hP hVp hs ha
      hB hK hsmall (M.restrict_subsequence hr) H I v F D hD' hweak
  exact ⟨r ∘ r', k, U, W, Z, hr.comp hr', hk, hU0, hZ, hZW, hps, henergy⟩

#print axioms edp079Galerkin_virial_full_weak_energy_refined

/-- A continuous representative of the limiting slope starts at the
strongly prepared Galerkin slope. -/
theorem edp079P4_prepared_slope_trace_initial
    {L T ρ ν γ ε κ c : ℝ} (hT : 0 < T) {hL : 0 < L}
    {family : EDP079SpectralEigenGalerkinFamily L}
    {a : ∀ n, EDP079GalerkinTrajectory n}
    {Vprime : ℝ → ℝ} {u₀ p₀ w₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit family a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (I : EDP079P5PreparedData family a u₀ p₀ w₀ u₁)
    (P : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L)) (hP : Continuous P)
    (hPslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => p (t,x)) 2 (edp079P4SpaceMeasure L),
        P t = ht.toLp _) :
    P 0 = p₀ := by
  apply ext_inner_right ℝ
  intro y
  let b : ℝ → ℝ := y
  have hb : MemLp b 2 (edp079P4SpaceMeasure L) := Lp.memLp y
  obtain ⟨m, hmc, hmac, hmeq, hmder⟩ :=
    edp079P4_slope_moment_time_trace hT p q M.slopeTime b hb
  have heq : ∀ᵐ t ∂edp079P4SpaceMeasure T, ⟪P t, y⟫_ℝ = m t := by
    filter_upwards [hPslice, hmeq] with t hp hm
    obtain ⟨ht, htP⟩ := hp
    rw [htP, L2.inner_def]
    calc
      _ = ∫ x, p (t,x) * b x ∂edp079P4SpaceMeasure L := by
        apply integral_congr_ae
        filter_upwards [ht.coeFn_toLp] with x hx
        simpa only [Real.inner_apply, b] using congrArg (fun z : ℝ => z * y x) hx
      _ = m t := hm.symm
  have heq0 : ⟪P 0, y⟫_ℝ = m 0 := by
    have h := Measure.eqOn_Icc_of_ae_eq volume (ne_of_lt hT) heq
      ((hP.inner continuous_const).continuousOn) hmc.continuousOn
    exact h ⟨le_rfl, hT.le⟩
  rw [heq0, L2.inner_def]
  let η : ℝ → ℝ := fun t => T - t
  let η' : ℝ → ℝ := fun _ => -1
  have hη : ContinuousOn η (Set.Icc (0 : ℝ) T) := (continuous_const.sub continuous_id).continuousOn
  have hη' : ContinuousOn η' (Set.Icc (0 : ℝ) T) := continuousOn_const
  let ζ : ℝ × ℝ → ℝ := fun z => η z.1 * b z.2
  let ζt : ℝ × ℝ → ℝ := fun z => η' z.1 * b z.2
  have hζ : EDP079P4TimeTestPair T L ζ ζt := by
    refine ⟨edp079P7_tensor_memLp hb (edp079P4_interval_memLp hη 2),
      edp079P7_tensor_memLp hb (edp079P4_interval_memLp hη' 2), ?_, ?_, ?_, ?_, ?_⟩
    · simpa [ζ, η] using hb.const_mul T
    · intro x hx
      change ContinuousOn (fun t => η t * b x) (Set.Icc 0 T)
      exact hη.mul continuousOn_const
    · intro x hx
      change ContinuousOn (fun t => η' t * b x) (Set.Icc 0 T)
      exact hη'.mul continuousOn_const
    · intro x hx t ht
      simpa [ζ, ζt, η, η'] using ((hasDerivAt_const t T).sub (hasDerivAt_id t)).mul_const (b x)
    · intro x hx
      simp [ζ, η]
  have htest := M.preparedSlopeTrace I hT.le ζ ζt hζ
  have hp : Integrable (fun z : ℝ × ℝ => p z * b z.2) (edp079P3SpacetimeMeasure T L) :=
    (Lp.memLp p).integrable_mul (hb.comp_snd (edp079P4SpaceMeasure T))
  have hq : Integrable (fun z : ℝ × ℝ => q z * b z.2) (edp079P3SpacetimeMeasure T L) :=
    (Lp.memLp q).integrable_mul (hb.comp_snd (edp079P4SpaceMeasure T))
  have htest' :
      (∫ t, η t * (∫ x, q (t,x) * b x ∂edp079P4SpaceMeasure L) ∂edp079P4SpaceMeasure T) -
        (∫ t, (∫ x, p (t,x) * b x ∂edp079P4SpaceMeasure L) ∂edp079P4SpaceMeasure T) =
        -(T * ∫ x, p₀ x * b x ∂edp079P4SpaceMeasure L) := by
    have hq' := edp079P4_time_weight_pair hη hq
    have hp' := edp079P4_time_weight_pair hη' hp
    have hζq : (∫ z, q z * ζ z ∂edp079P3SpacetimeMeasure T L) =
        ∫ z, η z.1 * (q z * b z.2) ∂edp079P3SpacetimeMeasure T L := by
      apply integral_congr_ae; filter_upwards [] with z; dsimp [ζ]; ring
    have hζp : (∫ z, p z * ζt z ∂edp079P3SpacetimeMeasure T L) =
        ∫ z, η' z.1 * (p z * b z.2) ∂edp079P3SpacetimeMeasure T L := by
      apply integral_congr_ae; filter_upwards [] with z; dsimp [ζt]; ring
    rw [hζq, hζp, hq', hp'] at htest
    simp only [η', ζ, η, sub_zero, neg_one_mul, integral_neg] at htest
    have hinit : (∫ x, p₀ x * (T * b x) ∂edp079P4SpaceMeasure L) =
        T * ∫ x, p₀ x * b x ∂edp079P4SpaceMeasure L := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      ring
    rw [hinit] at htest
    linarith
  have hetaAC : AbsolutelyContinuousOnInterval η 0 T :=
    ((contDiffOn_const (c := T)).sub contDiffOn_id).absolutelyContinuousOnInterval
  have hibp := hmac.integral_mul_deriv_eq_deriv_mul hetaAC
  have hder : (∫ t in (0 : ℝ)..T, deriv m t * η t) =
      ∫ t in (0 : ℝ)..T, (∫ x, q (t,x) * b x ∂edp079P4SpaceMeasure L) * η t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hmder] with t ht htI
    exact congrArg (fun r : ℝ => r * η t) ((ht (by
      have h := Set.uIoc_subset_uIcc htI
      simpa only [Set.uIcc_of_le hT.le] using h)).deriv)
  have hmInt : (∫ t in (0 : ℝ)..T, m t) =
      ∫ t, (∫ x, p (t,x) * b x ∂edp079P4SpaceMeasure L) ∂edp079P4SpaceMeasure T := by
    rw [intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc]
    exact integral_congr_ae hmeq
  have hqInt : (∫ t in (0 : ℝ)..T, (∫ x, q (t,x) * b x ∂edp079P4SpaceMeasure L) * η t) =
      ∫ t, η t * (∫ x, q (t,x) * b x ∂edp079P4SpaceMeasure L) ∂edp079P4SpaceMeasure T := by
    rw [intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    filter_upwards [] with t
    ring
  have hetaDeriv (t : ℝ) : deriv η t = -1 := by
    have hd : HasDerivAt η (0 - 1) t := by
      convert (hasDerivAt_const t T).sub (hasDerivAt_id t) using 1
      funext x
      rfl
    simpa only [zero_sub] using hd.deriv
  simp only [hetaDeriv, mul_neg, mul_one, intervalIntegral.integral_neg] at hibp
  simp only [η, sub_self, mul_zero, sub_zero] at hibp
  rw [hder, hmInt, hqInt] at hibp
  simp only [Real.inner_apply]
  have htpos : T ≠ 0 := hT.ne'
  apply mul_left_cancel₀ htpos
  linarith

#print axioms edp079P4_prepared_slope_trace_initial

/-- The Galerkin slope increment is the time integral of the viscous field. -/
theorem edp079Galerkin_slope_increment
    {L : ℝ} {n : ℕ} (F : EDP079GalerkinFamily L n)
    (a : EDP079GalerkinTrajectory n) (T x : ℝ) :
    edp079GalerkinFieldX F a T x - edp079GalerkinFieldX F a 0 x =
      ∫ t in (0 : ℝ)..T, edp079GalerkinFieldXT F a t x := by
  have hc : Continuous (fun t => edp079GalerkinFieldXT F a t x) := by
    change Continuous (fun t => ∑ i, a.dVelocity t i * (F.mode i).phix x)
    apply continuous_finsetSum
    intro i _
    exact (continuous_iff_continuousAt.2 (fun t =>
      (a.hasDerivAt_dVelocity t i).continuousAt)).mul continuous_const
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => edp079GalerkinFieldX_hasDerivAt F a t x)
    (hc.intervalIntegrable _ _)).symm

/-- Every terminal slope moment is the prepared initial moment plus the
space-time viscous moment. -/
theorem edp079Galerkin_slope_terminal_pair {L T : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n)
    (n : ℕ) (b : ℝ → ℝ) (hb : MemLp b 2 (edp079P4SpaceMeasure L)) :
    (∫ x, edp079GalerkinFieldX (family.finite n).toGalerkinFamily (a n) T x * b x
      ∂edp079P4SpaceMeasure L) -
    (∫ x, edp079GalerkinFieldX (family.finite n).toGalerkinFamily (a n) 0 x * b x
      ∂edp079P4SpaceMeasure L) =
    ∫ z, edp079P4VelocityXField family a n z * b z.2
      ∂edp079P3SpacetimeMeasure T L := by
  let F := (family.finite n).toGalerkinFamily
  have hp (t : ℝ) : MemLp (fun x => edp079GalerkinFieldX F (a n) t x) 2
      (edp079P4SpaceMeasure L) := by
    apply edp079P4_interval_memLp _ 2
    change ContinuousOn (edp079GalerkinApproximationX F ((a n).d t)) (Set.Icc 0 L)
    simpa only [Set.uIcc_of_le hL.le] using
      edp079GalerkinApproximationX_continuousOn
        (family.finite n).toEDP079IntervalIndependentGalerkinFamily ((a n).d t)
  have htensor : MemLp (fun z : ℝ × ℝ => b z.2) 2 (edp079P3SpacetimeMeasure T L) := by
    simpa using edp079P7_tensor_memLp hb
      (edp079P4_interval_memLp (L := T) (b := fun _ => (1 : ℝ)) continuousOn_const 2)
  have hi : Integrable (fun z => edp079P4VelocityXField family a n z * b z.2)
      (edp079P3SpacetimeMeasure T L) :=
    (edp079P4_velocityX_mem family a T n).integrable_mul htensor
  change (∫ x, edp079GalerkinFieldX F (a n) T x * b x ∂edp079P4SpaceMeasure L) -
    (∫ x, edp079GalerkinFieldX F (a n) 0 x * b x ∂edp079P4SpaceMeasure L) = _
  have hsub := integral_sub ((hp T).integrable_mul hb) ((hp 0).integrable_mul hb)
  simp only [Pi.mul_apply] at hsub
  rw [← hsub]
  change (∫ x, (edp079GalerkinFieldX F (a n) T x * b x -
    edp079GalerkinFieldX F (a n) 0 x * b x) ∂edp079P4SpaceMeasure L) = _
  change _ = ∫ z, edp079P4VelocityXField family a n z * b z.2
    ∂(edp079P4SpaceMeasure T).prod (edp079P4SpaceMeasure L)
  rw [integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards [] with x
  have hincrement := edp079Galerkin_slope_increment F (a n) T x
  rw [integral_mul_const]
  change edp079GalerkinFieldX F (a n) T x * b x -
      edp079GalerkinFieldX F (a n) 0 x * b x =
    (∫ t, edp079GalerkinFieldXT F (a n) t x ∂edp079P4SpaceMeasure T) * b x
  have hiTime : (∫ t, edp079GalerkinFieldXT F (a n) t x ∂edp079P4SpaceMeasure T) =
      ∫ t in (0 : ℝ)..T, edp079GalerkinFieldXT F (a n) t x := by
    simp only [edp079P4SpaceMeasure, intervalIntegral.integral_of_le hT,
      ← integral_Icc_eq_integral_Ioc]
  rw [hiTime, ← hincrement]
  ring

/-- On the original modal subsequence, all terminal slope moments converge to
the continuous weak slope trace. -/
theorem EDP079P4ModalLimit.terminal_slope_weak
    {L T ρ ν γ ε κ c : ℝ} (hT : 0 < T) {hL : 0 < L}
    {family : EDP079SpectralEigenGalerkinFamily L}
    {a : ∀ n, EDP079GalerkinTrajectory n}
    {Vprime : ℝ → ℝ} {u₀ p₀ w₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit family a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (I : EDP079P5PreparedData family a u₀ p₀ w₀ u₁)
    (P : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L)) (hP : Continuous P)
    (hPslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => p (t,x)) 2 (edp079P4SpaceMeasure L), P t = ht.toLp _)
    (b : Lp ℝ 2 (edp079P4SpaceMeasure L)) :
    Tendsto (fun j => ∫ x, edp079GalerkinFieldX
      (family.finite (s j)).toGalerkinFamily (a (s j)) T x * b x
      ∂edp079P4SpaceMeasure L) atTop
      (𝓝 (∫ x, P T x * b x ∂edp079P4SpaceMeasure L)) := by
  have hb : MemLp (fun x => b x) 2 (edp079P4SpaceMeasure L) := Lp.memLp b
  have htensor : MemLp (fun z : ℝ × ℝ => b z.2) 2 (edp079P3SpacetimeMeasure T L) := by
    simpa using edp079P7_tensor_memLp hb
      (edp079P4_interval_memLp (L := T) (b := fun _ => (1 : ℝ)) continuousOn_const 2)
  have hinit := (I.slope.tested hb).comp M.indices.tendsto_atTop
  have hq := M.velocityX (fun z : ℝ × ℝ => b z.2) htensor
  obtain ⟨m, hmc, _, hmrepr, hmbal⟩ :=
    edp079P4_slope_moment_time_balance hT p q M.slopeTime b hb
  have hmP : ∀ᵐ t ∂edp079P4SpaceMeasure T, ⟪P t, b⟫_ℝ = m t := by
    filter_upwards [hPslice, hmrepr] with t hp hm
    obtain ⟨ht, htP⟩ := hp
    rw [htP, L2.inner_def]
    calc
      _ = ∫ x, p (t,x) * b x ∂edp079P4SpaceMeasure L := by
        apply integral_congr_ae
        filter_upwards [ht.coeFn_toLp] with x hx
        simpa only [Real.inner_apply] using congrArg (fun z : ℝ => z * b x) hx
      _ = m t := hm.symm
  have heq : ∀ t ∈ Set.Icc (0 : ℝ) T, ⟪P t, b⟫_ℝ = m t :=
    Measure.eqOn_Icc_of_ae_eq volume (ne_of_lt hT) hmP
      ((hP.inner continuous_const).continuousOn) hmc.continuousOn
  have hP0 := edp079P4_prepared_slope_trace_initial hT M I P hP hPslice
  have htime := hmbal 0 ⟨le_rfl, hT.le⟩ T ⟨hT.le, le_rfl⟩
  have hi : Integrable (fun z : ℝ × ℝ => q z * b z.2)
      (edp079P3SpacetimeMeasure T L) := (Lp.memLp q).integrable_mul htensor
  have hpair := edp079P4_time_weight_pair (e := fun _ => (1 : ℝ)) continuousOn_const hi
  have htimepair :
      (∫ t in (0 : ℝ)..T, ∫ x, q (t,x) * b x ∂edp079P4SpaceMeasure L) =
        ∫ z, q z * b z.2 ∂edp079P3SpacetimeMeasure T L := by
    simpa only [one_mul, edp079P4SpaceMeasure, intervalIntegral.integral_of_le hT.le,
      ← integral_Icc_eq_integral_Ioc] using hpair.symm
  have htarget :
      (∫ x, P T x * b x ∂edp079P4SpaceMeasure L) =
      (∫ x, p₀ x * b x ∂edp079P4SpaceMeasure L) +
        ∫ z, q z * b z.2 ∂edp079P3SpacetimeMeasure T L := by
    rw [htimepair] at htime
    rw [← heq T ⟨hT.le, le_rfl⟩, ← heq 0 ⟨le_rfl, hT.le⟩, hP0,
      L2.inner_def, L2.inner_def] at htime
    simp only [Real.inner_apply] at htime
    linarith
  rw [htarget]
  apply (hinit.add hq).congr'
  filter_upwards [] with j
  have h := edp079Galerkin_slope_terminal_pair hL hT.le family a (s j) b hb
  simpa only [edp079P3SlopeField, Function.comp_apply, add_comm] using
    (sub_eq_iff_eq_add.mp h).symm

#print axioms EDP079P4ModalLimit.terminal_slope_weak

/-- A further extraction converges uniformly in space at the terminal time,
and its limit has the same moments as the weak slope trace. -/
theorem EDP079P4ModalLimit.terminal_slope_compact
    {L T ρ ν γ ε κ c B : ℝ} (hT : 0 < T) {hL : 0 < L}
    {family : EDP079SpectralEigenGalerkinFamily L}
    {a : ∀ n, EDP079GalerkinTrajectory n}
    {Vprime : ℝ → ℝ} {u₀ p₀ w₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit family a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (I : EDP079P5PreparedData family a u₀ p₀ w₀ u₁)
    (P : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L)) (hP : Continuous P)
    (hPslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => p (t,x)) 2 (edp079P4SpaceMeasure L), P t = ht.toLp _)
    (hB : ∀ j, (∫ x in (0 : ℝ)..L,
      (edp079GalerkinFieldXX (family.finite (s j)).toGalerkinFamily
        (a (s j)) T x) ^ 2) ≤ B) :
    ∃ (r : ℕ → ℕ) (g : (↥(Set.Icc (0 : ℝ) L)) →ᵇ ℝ),
      StrictMono r ∧
      Tendsto (edp079GalerkinApproximationX_bcf s
        (fun j => (family.finite (s j)).toEDP079IntervalIndependentGalerkinFamily)
        (fun j => (a (s j)).d T) hL.le ∘ r) atTop (𝓝 g) ∧
      ∀ b : Lp ℝ 2 (edp079P4SpaceMeasure L),
        (∫ x, g (Set.projIcc 0 L hL.le x) * b x ∂edp079P4SpaceMeasure L) =
          ∫ x, P T x * b x ∂edp079P4SpaceMeasure L := by
  let basis := fun j => (family.finite (s j)).toEDP079IntervalIndependentGalerkinFamily
  let d := fun j => (a (s j)).d T
  let f := edp079GalerkinApproximationX_bcf s basis d hL.le
  have hcurv : ∀ j, (∫ x in (0 : ℝ)..L,
      (edp079GalerkinApproximationXX (basis j).toGalerkinFamily (d j) x) ^ 2) ≤ B := hB
  obtain ⟨g, _, r, hr, hlim⟩ :=
    edp079GalerkinApproximationX_uniform_subsequence_from_curvature_L2 s basis d B hL.le hcurv
  refine ⟨r, g, hr, hlim, ?_⟩
  intro b
  have hb : Integrable (fun x => ‖b x‖) (edp079P4SpaceMeasure L) :=
    ((Lp.memLp b).integrable (by norm_num)).norm
  have hbg : Integrable (fun x => √(L * B) * ‖b x‖) (edp079P4SpaceMeasure L) :=
    hb.const_mul _
  have hLp (j : ℕ) : MemLp (fun x =>
      edp079GalerkinFieldX (family.finite (s (r j))).toGalerkinFamily
        (a (s (r j))) T x) 2 (edp079P4SpaceMeasure L) := by
    apply edp079P4_interval_memLp _ 2
    change ContinuousOn (edp079GalerkinApproximationX
      (basis (r j)).toGalerkinFamily (d (r j))) (Set.Icc 0 L)
    simpa only [Set.uIcc_of_le hL.le] using
      edp079GalerkinApproximationX_continuousOn (basis (r j)) (d (r j))
  have hm := (M.terminal_slope_weak hT I P hP hPslice b).comp hr.tendsto_atTop
  have hlimit : Tendsto (fun j => ∫ x, edp079GalerkinFieldX
      (family.finite (s (r j))).toGalerkinFamily (a (s (r j))) T x * b x
      ∂edp079P4SpaceMeasure L) atTop
      (𝓝 (∫ x, g (Set.projIcc 0 L hL.le x) * b x ∂edp079P4SpaceMeasure L)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => √(L * B) * ‖b x‖)
    · intro j
      exact ((hLp j).aestronglyMeasurable.mul (Lp.memLp b).aestronglyMeasurable)
    · exact hbg
    · intro j
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
      let S := (basis (r j)).toGalerkinFamily
      let pj := edp079GalerkinApproximationX S (d (r j))
      let wj := edp079GalerkinApproximationXX S (d (r j))
      have hpc : ContinuousOn pj (Set.Icc (0 : ℝ) L) := by
        simpa only [Set.uIcc_of_le hL.le] using
          edp079GalerkinApproximationX_continuousOn (basis (r j)) (d (r j))
      have hwc : ContinuousOn wj (Set.Icc (0 : ℝ) L) := by
        simpa only [Set.uIcc_of_le hL.le] using
          edp079GalerkinApproximationXX_continuousOn (basis (r j)) (d (r j))
      have hpt := edp079_clamped_poincare_pointwise_L2 pj wj B hL.le hpc hwc
        (fun x _ => edp079GalerkinApproximationX_hasDerivAt S (d (r j)) x)
        (hcurv (r j)) (edp079GalerkinApproximationX_zero_left S (d (r j))) x hx
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hpt (abs_nonneg _)
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
      have h := (BoundedContinuousFunction.lipschitz_eval_const ⟨x, hx⟩).continuous.continuousAt.tendsto.comp hlim
      change Tendsto (fun j => edp079GalerkinFieldX
        (family.finite (s (r j))).toGalerkinFamily (a (s (r j))) T x)
        atTop (𝓝 (g ⟨x, hx⟩)) at h
      simpa only [Set.projIcc_of_mem hL.le hx] using h.mul_const (b x)
  exact tendsto_nhds_unique hlimit hm

/-- The uniformly convergent terminal slope subsequence represents exactly
the continuous `L²` slope trace. -/
theorem EDP079P4ModalLimit.terminal_slope_compact_lp
    {L T ρ ν γ ε κ c B : ℝ} (hT : 0 < T) {hL : 0 < L}
    {family : EDP079SpectralEigenGalerkinFamily L}
    {a : ∀ n, EDP079GalerkinTrajectory n}
    {Vprime : ℝ → ℝ} {u₀ p₀ w₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit family a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (I : EDP079P5PreparedData family a u₀ p₀ w₀ u₁)
    (P : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L)) (hP : Continuous P)
    (hPslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => p (t,x)) 2 (edp079P4SpaceMeasure L), P t = ht.toLp _)
    (hB : ∀ j, (∫ x in (0 : ℝ)..L,
      (edp079GalerkinFieldXX (family.finite (s j)).toGalerkinFamily
        (a (s j)) T x) ^ 2) ≤ B) :
    ∃ (r : ℕ → ℕ) (g : (↥(Set.Icc (0 : ℝ) L)) →ᵇ ℝ),
      StrictMono r ∧
      Tendsto (edp079GalerkinApproximationX_bcf s
        (fun j => (family.finite (s j)).toEDP079IntervalIndependentGalerkinFamily)
        (fun j => (a (s j)).d T) hL.le ∘ r) atTop (𝓝 g) ∧
      ∃ hg : MemLp (fun x => g (Set.projIcc 0 L hL.le x)) 2 (edp079P4SpaceMeasure L),
        hg.toLp _ = P T := by
  obtain ⟨r, g, hr, hlim, hpair⟩ := M.terminal_slope_compact hT I P hP hPslice hB
  have hg : MemLp (fun x => g (Set.projIcc 0 L hL.le x)) 2
      (edp079P4SpaceMeasure L) :=
    edp079P4_interval_memLp (g.continuous.comp continuous_projIcc).continuousOn 2
  refine ⟨r, g, hr, hlim, hg, ?_⟩
  apply ext_inner_right ℝ
  intro b
  rw [L2.inner_def, L2.inner_def]
  calc
    _ = ∫ x, g (Set.projIcc 0 L hL.le x) * b x ∂edp079P4SpaceMeasure L := by
      apply integral_congr_ae
      filter_upwards [hg.coeFn_toLp] with x hx
      simp only [hx, Real.inner_apply]
    _ = _ := by simpa only [Real.inner_apply] using hpair b

#print axioms EDP079P4ModalLimit.terminal_slope_compact_lp

/-- On one refinement, the terminal elastic weights converge uniformly
essentially to a strictly positive weight representing the slope trace. -/
theorem EDP079P4ModalLimit.terminal_slope_weight_compact
    {L T ρ ν γ ε κ c B : ℝ} (hT : 0 < T) {hL : 0 < L}
    (hB0 : 0 ≤ B)
    {family : EDP079SpectralEigenGalerkinFamily L}
    {a : ∀ n, EDP079GalerkinTrajectory n}
    {Vprime : ℝ → ℝ} {u₀ p₀ w₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit family a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (I : EDP079P5PreparedData family a u₀ p₀ w₀ u₁)
    (P : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L)) (hP : Continuous P)
    (hPslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => p (t,x)) 2 (edp079P4SpaceMeasure L), P t = ht.toLp _)
    (hB : ∀ j, (∫ x in (0 : ℝ)..L,
      (edp079GalerkinFieldXX (family.finite (s j)).toGalerkinFamily
        (a (s j)) T x) ^ 2) ≤ B)
    (hsmall : 4 * |c| * L * B * edp079VirialA2Constant < ε) :
    ∃ (r : ℕ → ℕ) (g : (↥(Set.Icc (0 : ℝ) L)) →ᵇ ℝ),
      StrictMono r ∧
      (∃ hg : MemLp (fun x => g (Set.projIcc 0 L hL.le x)) 2 (edp079P4SpaceMeasure L),
        hg.toLp _ = P T) ∧
      (∀ᵐ x ∂edp079P4SpaceMeasure L, 0 < ε + c * (g (Set.projIcc 0 L hL.le x)) ^ 2) ∧
      (∀ δ > 0, ∀ᶠ j in atTop, ∀ᵐ x ∂edp079P4SpaceMeasure L,
        |(ε + c * (edp079GalerkinFieldX (family.finite (s (r j))).toGalerkinFamily
          (a (s (r j))) T x) ^ 2) -
          (ε + c * (g (Set.projIcc 0 L hL.le x)) ^ 2)| ≤ δ) := by
  obtain ⟨r, g, hr, hlim, hg, hgP⟩ :=
    M.terminal_slope_compact_lp hT I P hP hPslice hB
  let F := edp079GalerkinApproximationX_bcf s
    (fun j => (family.finite (s j)).toEDP079IntervalIndependentGalerkinFamily)
    (fun j => (a (s j)).d T) hL.le
  let pn := fun j x => edp079GalerkinFieldX (family.finite (s (r j))).toGalerkinFamily
    (a (s (r j))) T x
  let pg := fun x => g (Set.projIcc 0 L hL.le x)
  let R := √(L * B)
  have hpt (j : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) L) : |pn j x| ≤ R := by
    let b := (family.finite (s (r j))).toEDP079IntervalIndependentGalerkinFamily
    let d := (a (s (r j))).d T
    let v := edp079GalerkinApproximationX b.toGalerkinFamily d
    let w := edp079GalerkinApproximationXX b.toGalerkinFamily d
    have hv : ContinuousOn v (Set.Icc (0 : ℝ) L) := by
      simpa only [Set.uIcc_of_le hL.le] using edp079GalerkinApproximationX_continuousOn b d
    have hw : ContinuousOn w (Set.Icc (0 : ℝ) L) := by
      simpa only [Set.uIcc_of_le hL.le] using edp079GalerkinApproximationXX_continuousOn b d
    exact edp079_clamped_poincare_pointwise_L2 v w B hL.le hv hw
      (fun x _ => edp079GalerkinApproximationX_hasDerivAt b.toGalerkinFamily d x)
      (hB (r j)) (edp079GalerkinApproximationX_zero_left b.toGalerkinFamily d) x hx
  have hgpoint (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) L) : |pg x| ≤ R := by
    have heval := (BoundedContinuousFunction.lipschitz_eval_const ⟨x, hx⟩).continuous.continuousAt.tendsto.comp hlim
    change Tendsto (fun j => pn j x) atTop (𝓝 (g ⟨x, hx⟩)) at heval
    have h := le_of_tendsto (continuous_abs.tendsto _ |>.comp heval)
      (Filter.Eventually.of_forall fun j => hpt j x hx)
    simpa [pg, Set.projIcc_of_mem hL.le hx] using h
  have hpn : ∀ j, ∀ᵐ x ∂edp079P4SpaceMeasure L, |pn j x| ≤ R := by
    intro j
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
    exact hpt j x hx
  have hpg : ∀ᵐ x ∂edp079P4SpaceMeasure L, |pg x| ≤ R := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
    exact hgpoint x hx
  have hconv : ∀ δ > 0, ∀ᶠ j in atTop, ∀ᵐ x ∂edp079P4SpaceMeasure L,
      |pn j x - pg x| ≤ δ := by
    intro δ hδ
    filter_upwards [hlim.eventually (Metric.ball_mem_nhds g hδ)] with j hj
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
    have hdist : dist (F (r j)) g < δ := hj
    have h := (BoundedContinuousFunction.dist_coe_le_dist (f := F (r j)) (g := g) ⟨x, hx⟩).trans
      (le_of_lt hdist)
    change |pn j x - g ⟨x, hx⟩| ≤ δ at h
    simpa only [pg, Set.projIcc_of_mem hL.le hx] using h
  have hpos : ∀ᵐ x ∂edp079P4SpaceMeasure L, 0 < ε + c * (pg x) ^ 2 := by
    filter_upwards [hpg] with x hx
    have hsq := (sq_le_sq₀ (abs_nonneg (pg x)) (Real.sqrt_nonneg (L * B))).2 hx
    have hs : pg x ^ 2 ≤ L * B := by
      simpa [R, sq_abs, Real.sq_sqrt (mul_nonneg hL.le hB0)] using hsq
    exact edp079Virial_elastic_weight_pos hL.le hB0 hsmall hs
  refine ⟨r, g, hr, ⟨hg, hgP⟩, hpos, ?_⟩
  exact edp079P5_elastic_weight_convergence (Real.sqrt_nonneg _) hpn hpg hconv

#print axioms EDP079P4ModalLimit.terminal_slope_weight_compact

/-- Terminal spatial integration by parts for a regular clamped test. -/
theorem edp079Galerkin_curvature_slope_pair
    {L : ℝ} (hL : 0 < L)
    {n : ℕ} (F : EDP079IntervalIndependentGalerkinFamily L n)
    (a : EDP079GalerkinTrajectory n) (t : ℝ) (φ : EDP079RegularClampedTest L) :
    (∫ x, edp079GalerkinFieldXX F.toGalerkinFamily a t x * φ.phi x
      ∂edp079P4SpaceMeasure L) =
    -(∫ x, edp079GalerkinFieldX F.toGalerkinFamily a t x * φ.phix x
      ∂edp079P4SpaceMeasure L) := by
  have hp := edp079GalerkinApproximationX_continuousOn F (a.d t)
  have hq := edp079GalerkinApproximationXX_continuousOn F (a.d t)
  have h := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt hp φ.phi_continuousOn
    (fun x _ => edp079GalerkinApproximationX_hasDerivAt F.toGalerkinFamily (a.d t) x)
    (fun x _ => φ.hasDerivAt_phi x) hq.intervalIntegrable φ.phix_continuousOn.intervalIntegrable
  simp only [φ.phi_zero_left, φ.phi_zero_right, mul_zero, sub_self] at h
  simp only [intervalIntegral.integral_of_le hL.le,
    ← integral_Icc_eq_integral_Ioc] at h
  have h1 : Integrable (fun x => edp079GalerkinFieldXX F.toGalerkinFamily a t x * φ.phi x)
      (edp079P4SpaceMeasure L) := by
    change IntegrableOn (edp079GalerkinApproximationXX F.toGalerkinFamily (a.d t) * φ.phi)
      (Set.Icc (0 : ℝ) L)
    simpa only [Set.uIcc_of_le hL.le] using
      (hq.mul φ.phi_continuousOn).integrableOn_compact isCompact_uIcc
  have h2 : Integrable (fun x => edp079GalerkinFieldX F.toGalerkinFamily a t x * φ.phix x)
      (edp079P4SpaceMeasure L) := by
    change IntegrableOn (edp079GalerkinApproximationX F.toGalerkinFamily (a.d t) * φ.phix)
      (Set.Icc (0 : ℝ) L)
    simpa only [Set.uIcc_of_le hL.le] using
      (hp.mul φ.phix_continuousOn).integrableOn_compact isCompact_uIcc
  change (∫ x, (edp079GalerkinFieldXX F.toGalerkinFamily a t x * φ.phi x +
    edp079GalerkinFieldX F.toGalerkinFamily a t x * φ.phix x)
    ∂edp079P4SpaceMeasure L) = 0 at h
  rw [integral_add h1 h2] at h
  linarith

/-- Terminal curvature moments against regular tests converge to the
curvature associated with the continuous slope trace. -/
theorem EDP079P4ModalLimit.terminal_curvature_regular
    {L T ρ ν γ ε κ c : ℝ} (hT : 0 < T) {hL : 0 < L}
    {family : EDP079SpectralEigenGalerkinFamily L}
    {a : ∀ n, EDP079GalerkinTrajectory n}
    {Vprime : ℝ → ℝ} {u₀ p₀ w₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit family a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (I : EDP079P5PreparedData family a u₀ p₀ w₀ u₁)
    (P : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L)) (hP : Continuous P)
    (hPslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => p (t,x)) 2 (edp079P4SpaceMeasure L), P t = ht.toLp _)
    (W : edp079H1GradientCompletion hL)
    (hW : edp079H1GradientToValue hL W = P T)
    (φ : EDP079RegularClampedTest L) :
    Tendsto (fun j => ∫ x, edp079GalerkinFieldXX
      (family.finite (s j)).toGalerkinFamily (a (s j)) T x * φ.phi x
      ∂edp079P4SpaceMeasure L) atTop
      (𝓝 (∫ x, (W : Lp ℝ 2 (edp079P4SpaceMeasure L)) x * φ.phi x
        ∂edp079P4SpaceMeasure L)) := by
  have hp := (M.terminal_slope_weak hT I P hP hPslice (edp079H02SlopeLp hL φ)).neg
  have hp' : Tendsto (fun j => -(∫ x, edp079GalerkinFieldX
      (family.finite (s j)).toGalerkinFamily (a (s j)) T x * φ.phix x
      ∂edp079P4SpaceMeasure L)) atTop
      (𝓝 (-(∫ x, P T x * φ.phix x ∂edp079P4SpaceMeasure L))) := by
    have hφ := (edp079H02SlopeMemLp hL φ).coeFn_toLp
    change (edp079H02SlopeLp hL φ : ℝ → ℝ) =ᵐ[edp079P4SpaceMeasure L] φ.phix at hφ
    convert hp using 1
    · funext j
      congr 1
      apply integral_congr_ae
      filter_upwards [hφ] with x hx
      rw [hx]
    · apply congrArg 𝓝
      apply congrArg Neg.neg
      apply integral_congr_ae
      filter_upwards [hφ] with x hx
      rw [hx]
  have htarget : (∫ x, (W : Lp ℝ 2 (edp079P4SpaceMeasure L)) x * φ.phi x
      ∂edp079P4SpaceMeasure L) =
      -(∫ x, P T x * φ.phix x ∂edp079P4SpaceMeasure L) := by
    have h := edp079H1_gradientToValue_weak_derivative hL W φ
    rw [hW, L2.inner_def, L2.inner_def] at h
    have hv := (edp079H02ValueMemLp hL φ).coeFn_toLp
    have hs := (edp079H02SlopeMemLp hL φ).coeFn_toLp
    change (edp079H02ValueLp hL φ : ℝ → ℝ) =ᵐ[edp079P4SpaceMeasure L] φ.phi at hv
    change (edp079H02SlopeLp hL φ : ℝ → ℝ) =ᵐ[edp079P4SpaceMeasure L] φ.phix at hs
    have he₁ : (∫ x, ⟪(W : Lp ℝ 2 (edp079P4SpaceMeasure L)) x,
        edp079H02ValueLp hL φ x⟫_ℝ ∂edp079P4SpaceMeasure L) =
        ∫ x, (W : Lp ℝ 2 (edp079P4SpaceMeasure L)) x * φ.phi x
          ∂edp079P4SpaceMeasure L := by
      apply integral_congr_ae
      filter_upwards [hv] with x hx
      simp only [Real.inner_apply, hx]
    have he₂ : (∫ x, ⟪P T x, edp079H02SlopeLp hL φ x⟫_ℝ
        ∂edp079P4SpaceMeasure L) =
        ∫ x, P T x * φ.phix x ∂edp079P4SpaceMeasure L := by
      apply integral_congr_ae
      filter_upwards [hs] with x hx
      simp only [Real.inner_apply, hx]
    rw [he₁, he₂] at h
    exact h
  rw [htarget]
  refine hp'.congr fun j => ?_
  exact (edp079Galerkin_curvature_slope_pair hL
    (family.finite (s j)).toEDP079IntervalIndependentGalerkinFamily
    (a (s j)) T φ).symm

#print axioms EDP079P4ModalLimit.terminal_curvature_regular

/-- Every prescribed subsequence has a refinement whose terminal curvatures
converge weakly to the curvature of the physical slope trace. -/
theorem EDP079P4ModalLimit.terminal_curvature_extraction
    {L T ρ ν γ ε κ c B : ℝ} (hT : 0 < T) {hL : 0 < L}
    {family : EDP079SpectralEigenGalerkinFamily L}
    {a : ∀ n, EDP079GalerkinTrajectory n}
    {Vprime : ℝ → ℝ} {u₀ p₀ w₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit family a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (I : EDP079P5PreparedData family a u₀ p₀ w₀ u₁)
    (P : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L)) (hP : Continuous P)
    (hPslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => p (t,x)) 2 (edp079P4SpaceMeasure L), P t = ht.toLp _)
    (W : edp079H1GradientCompletion hL)
    (hW : edp079H1GradientToValue hL W = P T)
    (hB : ∀ j, (∫ x in (0 : ℝ)..L,
      (edp079GalerkinFieldXX (family.finite (s j)).toGalerkinFamily
        (a (s j)) T x) ^ 2) ≤ B)
    (r : ℕ → ℕ) (hr : StrictMono r) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      EDP079P4WeakLimit (edp079P4SpaceMeasure L)
        (fun j x => edp079GalerkinFieldXX (family.finite (s (r (k j)))).toGalerkinFamily
          (a (s (r (k j)))) T x) (W : Lp ℝ 2 (edp079P4SpaceMeasure L)) := by
  let f := fun j x => edp079GalerkinFieldXX
    (family.finite (s (r j))).toGalerkinFamily (a (s (r j))) T x
  have hf (j : ℕ) : MemLp (f j) 2 (edp079P4SpaceMeasure L) := by
    apply edp079P4_interval_memLp _ 2
    change ContinuousOn (edp079GalerkinApproximationXX
      (family.finite (s (r j))).toGalerkinFamily ((a (s (r j))).d T)) (Set.Icc 0 L)
    simpa only [Set.uIcc_of_le hL.le] using edp079GalerkinApproximationXX_continuousOn
      (family.finite (s (r j))).toEDP079IntervalIndependentGalerkinFamily ((a (s (r j))).d T)
  have hnorm (j : ℕ) : ‖(hf j).toLp _‖ ^ 2 ≤ B := by
    rw [edp079_memLp_norm_sq_integral]
    simpa only [edp079P4SpaceMeasure, intervalIntegral.integral_of_le hL.le,
      ← integral_Icc_eq_integral_Ioc] using hB (r j)
  have hb (j : ℕ) : ‖(hf j).toLp _‖ ≤ √B := by
    have h := Real.sqrt_le_sqrt (hnorm j)
    simpa only [Real.sqrt_sq (norm_nonneg _)] using h
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have : TopologicalSpace.SeparableSpace (Lp ℝ 2 (edp079P4SpaceMeasure L)) := by
    unfold edp079P4SpaceMeasure
    infer_instance
  obtain ⟨k, z, hk, hz⟩ := edp079P4_weak_subsequence (fun j => (hf j).toLp _) hb
  have heq : z = (W : Lp ℝ 2 (edp079P4SpaceMeasure L)) := by
    apply ext_inner_right ℝ
    intro b
    have hc : IsClosed {g : Lp ℝ 2 (edp079P4SpaceMeasure L) |
        ⟪z, g⟫_ℝ = ⟪(W : Lp ℝ 2 (edp079P4SpaceMeasure L)), g⟫_ℝ} :=
      isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
    refine (edp079H02_regularValueLp_denseRange hL).induction_on
      (p := fun g => ⟪z, g⟫_ℝ = ⟪(W : Lp ℝ 2 (edp079P4SpaceMeasure L)), g⟫_ℝ)
      b hc ?_
    intro φ
    have hleft := hz (edp079H02ValueLp hL φ)
    have hright := (M.terminal_curvature_regular hT I P hP hPslice W hW φ).comp
      (hr.tendsto_atTop.comp hk.tendsto_atTop)
    have hφ := (edp079H02ValueMemLp hL φ).coeFn_toLp
    change (edp079H02ValueLp hL φ : ℝ → ℝ) =ᵐ[edp079P4SpaceMeasure L] φ.phi at hφ
    have hi (j : ℕ) :
        ⟪(hf (k j)).toLp _, edp079H02ValueLp hL φ⟫_ℝ =
          ∫ x, f (k j) x * φ.phi x ∂edp079P4SpaceMeasure L := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(hf (k j)).coeFn_toLp, hφ] with x hx hy
      simp only [Real.inner_apply, hx, hy]
    have ht : ⟪(W : Lp ℝ 2 (edp079P4SpaceMeasure L)), edp079H02ValueLp hL φ⟫_ℝ =
        ∫ x, (W : Lp ℝ 2 (edp079P4SpaceMeasure L)) x * φ.phi x
          ∂edp079P4SpaceMeasure L := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hφ] with x hx
      simp only [Real.inner_apply, hx]
    rw [ht]
    exact tendsto_nhds_unique hleft (hright.congr fun j => (hi j).symm)
  refine ⟨k, hk, ?_⟩
  intro ψ hψ
  have h := hz (hψ.toLp ψ)
  rw [heq] at h
  have hpair (b : Lp ℝ 2 (edp079P4SpaceMeasure L)) :
      ⟪b, hψ.toLp ψ⟫_ℝ = ∫ x, b x * ψ x ∂edp079P4SpaceMeasure L := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hψ.coeFn_toLp] with x hx
    simp only [Real.inner_apply, hx]
  simp only [hpair] at h
  exact h.congr fun j => integral_congr_ae ((hf (k j)).coeFn_toLp.mul EventuallyEq.rfl)

#print axioms EDP079P4ModalLimit.terminal_curvature_extraction

/-- On one refinement, the terminal bending energy is bounded below by
the weighted energy of the physical curvature and slope traces. -/
theorem EDP079P4ModalLimit.terminal_elastic_lower
    {L T ρ ν γ ε κ c B : ℝ} (hT : 0 < T) {hL : 0 < L}
    (hB0 : 0 ≤ B)
    {family : EDP079SpectralEigenGalerkinFamily L}
    {a : ∀ n, EDP079GalerkinTrajectory n}
    {Vprime : ℝ → ℝ} {u₀ p₀ w₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit family a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (I : EDP079P5PreparedData family a u₀ p₀ w₀ u₁)
    (P : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L)) (hP : Continuous P)
    (hPslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => p (t,x)) 2 (edp079P4SpaceMeasure L), P t = ht.toLp _)
    (W : edp079H1GradientCompletion hL)
    (hW : edp079H1GradientToValue hL W = P T)
    (hB : ∀ j, (∫ x in (0 : ℝ)..L,
      (edp079GalerkinFieldXX (family.finite (s j)).toGalerkinFamily
        (a (s j)) T x) ^ 2) ≤ B)
    (hsmall : 4 * |c| * L * B * edp079VirialA2Constant < ε) :
    ∃ (r : ℕ → ℕ) (g : (↥(Set.Icc (0 : ℝ) L)) →ᵇ ℝ),
      StrictMono r ∧
      (∃ hg : MemLp (fun x => g (Set.projIcc 0 L hL.le x)) 2 (edp079P4SpaceMeasure L),
        hg.toLp _ = P T) ∧
      ∀ δ > 0, ∀ᶠ j in atTop,
        (∫ x, (ε + c * (g (Set.projIcc 0 L hL.le x)) ^ 2) *
          (W : Lp ℝ 2 (edp079P4SpaceMeasure L)) x ^ 2 ∂edp079P4SpaceMeasure L) - δ <
        ∫ x, (ε + c * (edp079GalerkinFieldX
          (family.finite (s (r j))).toGalerkinFamily (a (s (r j))) T x) ^ 2) *
          (edp079GalerkinFieldXX (family.finite (s (r j))).toGalerkinFamily
            (a (s (r j))) T x) ^ 2 ∂edp079P4SpaceMeasure L := by
  obtain ⟨r, g, hr, hg, hpos, hweights⟩ :=
    M.terminal_slope_weight_compact hT hB0 I P hP hPslice hB hsmall
  obtain ⟨k, hk, hweak⟩ :=
    M.terminal_curvature_extraction hT I P hP hPslice W hW hB r hr
  let f := fun j x => edp079GalerkinFieldXX
    (family.finite (s (r (k j)))).toGalerkinFamily (a (s (r (k j)))) T x
  let bn := fun j x => ε + c * (edp079GalerkinFieldX
    (family.finite (s (r (k j)))).toGalerkinFamily (a (s (r (k j)))) T x) ^ 2
  let b := fun x => ε + c * (g (Set.projIcc 0 L hL.le x)) ^ 2
  have hf (j : ℕ) : MemLp (f j) 2 (edp079P4SpaceMeasure L) := by
    apply edp079P4_interval_memLp _ 2
    change ContinuousOn (edp079GalerkinApproximationXX
      (family.finite (s (r (k j)))).toGalerkinFamily ((a (s (r (k j)))).d T)) (Set.Icc 0 L)
    simpa only [Set.uIcc_of_le hL.le] using edp079GalerkinApproximationXX_continuousOn
      (family.finite (s (r (k j)))).toEDP079IntervalIndependentGalerkinFamily
      ((a (s (r (k j)))).d T)
  have hbn (j : ℕ) : MemLp (bn j) ⊤ (edp079P4SpaceMeasure L) := by
    apply edp079P4_interval_memLp _ ⊤
    have hp : ContinuousOn (fun x => edp079GalerkinFieldX
        (family.finite (s (r (k j)))).toGalerkinFamily (a (s (r (k j)))) T x)
        (Set.Icc 0 L) := by
      change ContinuousOn (edp079GalerkinApproximationX
        (family.finite (s (r (k j)))).toGalerkinFamily ((a (s (r (k j)))).d T)) (Set.Icc 0 L)
      simpa only [Set.uIcc_of_le hL.le] using edp079GalerkinApproximationX_continuousOn
        (family.finite (s (r (k j)))).toEDP079IntervalIndependentGalerkinFamily
        ((a (s (r (k j)))).d T)
    exact continuousOn_const.add (continuousOn_const.mul (hp.pow 2))
  have hb : MemLp b ⊤ (edp079P4SpaceMeasure L) := by
    apply edp079P4_interval_memLp _ ⊤
    exact continuousOn_const.add (continuousOn_const.mul
      ((g.continuous.comp continuous_projIcc).continuousOn.pow 2))
  have hbound (j : ℕ) : (∫ x, f j x ^ 2 ∂edp079P4SpaceMeasure L) ≤ B := by
    simpa only [edp079P4SpaceMeasure, intervalIntegral.integral_of_le hL.le,
      ← integral_Icc_eq_integral_Ioc] using hB (r (k j))
  refine ⟨r ∘ k, g, hr.comp hk, hg, ?_⟩
  exact edp079P5_variable_weight_square_lower hf hweak hb hbn
    (hpos.mono fun _ hx => hx.le) B hbound
    (fun δ hδ => (hk.tendsto_atTop.eventually (hweights δ hδ)))

#print axioms EDP079P4ModalLimit.terminal_elastic_lower

/-- The terminal curvature converges weakly on the original modal
subsequence, not merely on a further extraction. -/
theorem EDP079P4ModalLimit.terminal_curvature_weak
    {L T ρ ν γ ε κ c B : ℝ} (hT : 0 < T) {hL : 0 < L}
    {family : EDP079SpectralEigenGalerkinFamily L}
    {a : ∀ n, EDP079GalerkinTrajectory n}
    {Vprime : ℝ → ℝ} {u₀ p₀ w₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit family a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (I : EDP079P5PreparedData family a u₀ p₀ w₀ u₁)
    (P : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L)) (hP : Continuous P)
    (hPslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => p (t,x)) 2 (edp079P4SpaceMeasure L), P t = ht.toLp _)
    (W : edp079H1GradientCompletion hL)
    (hW : edp079H1GradientToValue hL W = P T)
    (hB : ∀ j, (∫ x in (0 : ℝ)..L,
      (edp079GalerkinFieldXX (family.finite (s j)).toGalerkinFamily
        (a (s j)) T x) ^ 2) ≤ B) :
    EDP079P4WeakLimit (edp079P4SpaceMeasure L)
      (fun j x => edp079GalerkinFieldXX (family.finite (s j)).toGalerkinFamily
        (a (s j)) T x) (W : Lp ℝ 2 (edp079P4SpaceMeasure L)) := by
  intro ψ hψ
  apply Filter.tendsto_of_subseq_tendsto
  intro r hr
  obtain ⟨l, hl, hrl⟩ := strictMono_subseq_of_tendsto_atTop hr
  obtain ⟨k, hk, hweak⟩ :=
    M.terminal_curvature_extraction hT I P hP hPslice W hW hB (r ∘ l) hrl
  refine ⟨l ∘ k, ?_⟩
  exact hweak ψ hψ

#print axioms EDP079P4ModalLimit.terminal_curvature_weak

/-- The physical weighted bending energy is an asymptotic lower bound on
the original modal subsequence. -/
theorem EDP079P4ModalLimit.terminal_elastic_lower_full
    {L T ρ ν γ ε κ c B : ℝ} (hT : 0 < T) {hL : 0 < L}
    (hB0 : 0 ≤ B)
    {family : EDP079SpectralEigenGalerkinFamily L}
    {a : ∀ n, EDP079GalerkinTrajectory n}
    {Vprime : ℝ → ℝ} {u₀ p₀ w₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit family a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (I : EDP079P5PreparedData family a u₀ p₀ w₀ u₁)
    (P : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L)) (hP : Continuous P)
    (hPslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => p (t,x)) 2 (edp079P4SpaceMeasure L), P t = ht.toLp _)
    (W : edp079H1GradientCompletion hL)
    (hW : edp079H1GradientToValue hL W = P T)
    (hB : ∀ j, (∫ x in (0 : ℝ)..L,
      (edp079GalerkinFieldXX (family.finite (s j)).toGalerkinFamily
        (a (s j)) T x) ^ 2) ≤ B)
    (hsmall : 4 * |c| * L * B * edp079VirialA2Constant < ε) :
    ∀ δ > 0, ∀ᶠ j in atTop,
      (∫ x, (ε + c * (P T x) ^ 2) *
        (W : Lp ℝ 2 (edp079P4SpaceMeasure L)) x ^ 2 ∂edp079P4SpaceMeasure L) - δ <
      ∫ x, (ε + c * (edp079GalerkinFieldX
        (family.finite (s j)).toGalerkinFamily (a (s j)) T x) ^ 2) *
        (edp079GalerkinFieldXX (family.finite (s j)).toGalerkinFamily
          (a (s j)) T x) ^ 2 ∂edp079P4SpaceMeasure L := by
  intro δ hδ
  by_contra h
  have hfreq := not_eventually.mp h
  obtain ⟨r, hr, hbad⟩ := extraction_of_frequently_atTop hfreq
  have hBr : ∀ j, (∫ x in (0 : ℝ)..L,
      (edp079GalerkinFieldXX (family.finite ((s ∘ r) j)).toGalerkinFamily
        (a ((s ∘ r) j)) T x) ^ 2) ≤ B := fun j => hB (r j)
  obtain ⟨k, g, hk, ⟨hg, hgP⟩, hlower⟩ :=
    (M.restrict_subsequence hr).terminal_elastic_lower hT hB0 I P hP hPslice
      W hW hBr hsmall
  have heq : (∫ x, (ε + c * (g (Set.projIcc 0 L hL.le x)) ^ 2) *
      (W : Lp ℝ 2 (edp079P4SpaceMeasure L)) x ^ 2 ∂edp079P4SpaceMeasure L) =
      ∫ x, (ε + c * (P T x) ^ 2) *
        (W : Lp ℝ 2 (edp079P4SpaceMeasure L)) x ^ 2 ∂edp079P4SpaceMeasure L := by
    apply integral_congr_ae
    have h := hg.coeFn_toLp
    rw [hgP] at h
    filter_upwards [h] with x hx
    rw [hx]
  obtain ⟨j, hj⟩ := (hlower δ hδ).exists
  rw [heq] at hj
  exact hbad (k j) hj

#print axioms EDP079P4ModalLimit.terminal_elastic_lower_full

/-- The concrete terminal total energy is bounded below by the physical
kinetic and elastic traces plus the limiting potential energy. -/
theorem EDP079P4ModalLimit.concrete_terminal_total_lower
    {L T ρ ν γ ε κ c B : ℝ} (hL : 0 < L) (hT : 0 < T)
    (hρ : 0 < ρ) (hB0 : 0 ≤ B)
    {a : ∀ n, EDP079GalerkinTrajectory n}
    {Vprime Pot : ℝ → ℝ} (hVp : Continuous Vprime) (hPot : Continuous Pot)
    {u₀ p₀ w₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit (edp079ConcreteBiharmonicSpectralFamily hL) a hL
      ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (I : EDP079P5PreparedData (edp079ConcreteBiharmonicSpectralFamily hL) a u₀ p₀ w₀ u₁)
    (U P : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hU : ContinuousOn U (Set.Icc 0 T))
    (hUslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => v (t,x)) 2 (edp079P4SpaceMeasure L), U t = ρ • ht.toLp _)
    (hP : Continuous P)
    (hPslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => p (t,x)) 2 (edp079P4SpaceMeasure L), P t = ht.toLp _)
    (W : edp079H1GradientCompletion hL)
    (hW : edp079H1GradientToValue hL W = P T)
    (hB : ∀ j, (∫ x in (0 : ℝ)..L,
      (edp079GalerkinFieldXX ((edp079ConcreteBiharmonicSpectralFamily hL).finite (s j)).toGalerkinFamily
        (a (s j)) T x) ^ 2) ≤ B)
    (hsmall : 4 * |c| * L * B * edp079VirialA2Constant < ε)
    (potT : ℝ)
    (hpotT : Tendsto (fun j => ∫ x, Pot (edp079GalerkinField
      ((edp079ConcreteBiharmonicSpectralFamily hL).finite (s j)).toGalerkinFamily
      (a (s j)) T x) ∂edp079P4SpaceMeasure L) atTop (𝓝 potT)) :
    ∀ δ > 0, ∀ᶠ j in atTop,
      (ρ / 2 * ‖ρ⁻¹ • U T‖ ^ 2 +
        (1 / 2) * (∫ x, (ε + c * (P T x) ^ 2) *
          (W : Lp ℝ 2 (edp079P4SpaceMeasure L)) x ^ 2 ∂edp079P4SpaceMeasure L) +
        potT) - δ <
      edp079GalerkinEnergy ((edp079ConcreteBiharmonicSpectralFamily hL).finite (s j)).toGalerkinFamily
        (a (s j)) ρ ε c Pot T := by
  intro δ hδ
  let F := edp079ConcreteBiharmonicSpectralFamily hL
  have hkin := M.concrete_terminal_kinetic_energy_lower hL hT hVp hρ U hU hUslice
    (δ / (3 * (ρ / 2 + 1))) (by positivity)
  have hel := M.terminal_elastic_lower_full hT hB0 I P hP hPslice W hW hB hsmall
    (δ / 3) (by positivity)
  have hpt := hpotT.eventually (Ioi_mem_nhds (show potT - δ / 3 < potT by linarith))
  filter_upwards [hkin, hel, hpt] with j hjk hje hjp
  let b := (F.finite (s j)).toEDP079IntervalIndependentGalerkinFamily
  let d := (a (s j)).d T
  let dn := (a (s j)).dVelocity T
  let vel := edp079GalerkinFieldT b.toGalerkinFamily (a (s j)) T
  let sl := edp079GalerkinFieldX b.toGalerkinFamily (a (s j)) T
  let cur := edp079GalerkinFieldXX b.toGalerkinFamily (a (s j)) T
  let val := edp079GalerkinField b.toGalerkinFamily (a (s j)) T
  have hv : ContinuousOn vel (Set.Icc (0 : ℝ) L) := by
    change ContinuousOn (edp079GalerkinApproximation b.toGalerkinFamily dn) _
    simpa only [Set.uIcc_of_le hL.le] using edp079GalerkinApproximation_continuousOn b dn
  have hp : ContinuousOn sl (Set.Icc (0 : ℝ) L) := by
    change ContinuousOn (edp079GalerkinApproximationX b.toGalerkinFamily d) _
    simpa only [Set.uIcc_of_le hL.le] using edp079GalerkinApproximationX_continuousOn b d
  have hw : ContinuousOn cur (Set.Icc (0 : ℝ) L) := by
    change ContinuousOn (edp079GalerkinApproximationXX b.toGalerkinFamily d) _
    simpa only [Set.uIcc_of_le hL.le] using edp079GalerkinApproximationXX_continuousOn b d
  have hu : ContinuousOn val (Set.Icc (0 : ℝ) L) := by
    change ContinuousOn (edp079GalerkinApproximation b.toGalerkinFamily d) _
    simpa only [Set.uIcc_of_le hL.le] using edp079GalerkinApproximation_continuousOn b d
  have hi₁ : Integrable (fun x => ρ / 2 * vel x ^ 2) (edp079P4SpaceMeasure L) :=
    ((hv.pow 2).const_mul _).integrableOn_compact isCompact_Icc
  have hi₂ : Integrable (fun x => (1 / 2) * ((ε + c * sl x ^ 2) * cur x ^ 2))
      (edp079P4SpaceMeasure L) := by
    have hc : ContinuousOn (fun x => (1 / 2) * ((ε + c * sl x ^ 2) * cur x ^ 2))
        (Set.Icc (0 : ℝ) L) :=
      ((continuousOn_const.add (continuousOn_const.mul (hp.pow 2))).mul (hw.pow 2)).const_mul _
    exact hc.integrableOn_compact isCompact_Icc
  have hi₃ : Integrable (fun x => Pot (val x)) (edp079P4SpaceMeasure L) :=
    (hPot.comp_continuousOn hu).integrableOn_compact isCompact_Icc
  have hsplit : edp079GalerkinEnergy b.toGalerkinFamily (a (s j)) ρ ε c Pot T =
      ρ / 2 * (∫ x, vel x ^ 2 ∂edp079P4SpaceMeasure L) +
      (1 / 2) * (∫ x, (ε + c * sl x ^ 2) * cur x ^ 2 ∂edp079P4SpaceMeasure L) +
      ∫ x, Pot (val x) ∂edp079P4SpaceMeasure L := by
    unfold edp079GalerkinEnergy
    rw [intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc]
    change (∫ x, edp079ExactEnergyDensity ρ ε c Pot val sl cur vel x
      ∂edp079P4SpaceMeasure L) = _
    have hid : (fun x => edp079ExactEnergyDensity ρ ε c Pot val sl cur vel x) =
        fun x => (ρ / 2 * vel x ^ 2 + (1 / 2) * ((ε + c * sl x ^ 2) * cur x ^ 2)) +
          Pot (val x) := by
      funext x
      simp only [edp079ExactEnergyDensity]
      ring
    rw [hid]
    have hadd := integral_add (hi₁.add hi₂) hi₃
    simp only [Pi.add_apply] at hadd
    rw [hadd, integral_add hi₁ hi₂, integral_const_mul, integral_const_mul]
  change _ < edp079GalerkinEnergy b.toGalerkinFamily (a (s j)) ρ ε c Pot T
  rw [hsplit]
  simp only [intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc] at hjk
  change ‖ρ⁻¹ • U T‖ ^ 2 - δ / (3 * (ρ / 2 + 1)) < ∫ x, vel x ^ 2
    ∂edp079P4SpaceMeasure L at hjk
  change _ < ∫ x, (ε + c * sl x ^ 2) * cur x ^ 2 ∂edp079P4SpaceMeasure L at hje
  change potT - δ / 3 < ∫ x, Pot (val x) ∂edp079P4SpaceMeasure L at hjp
  have hscale : ρ / 2 * (δ / (3 * (ρ / 2 + 1))) ≤ δ / 3 := by
    have hd : 0 < 3 * (ρ / 2 + 1) := by positivity
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hd).2
    nlinarith
  nlinarith

#print axioms EDP079P4ModalLimit.concrete_terminal_total_lower

/-- The terminal kinetic and weighted elastic terms coincide with the
physical trace energy when the clamped and gradient traces agree. -/
theorem edp079P4_terminal_weighted_trace_energy {L ρ ε c : ℝ} (hL : 0 < L)
    (hρ : 0 < ρ) (U P : Lp ℝ 2 (edp079P4SpaceMeasure L))
    (W : edp079H1GradientCompletion hL) (Z : edp079H02CurvatureCompletion hL)
    (hW : edp079H1GradientToValue hL W = P)
    (hZ : (Z : Lp ℝ 2 (edp079P4SpaceMeasure L)) = W) :
    ρ / 2 * ‖ρ⁻¹ • U‖ ^ 2 +
      (1 / 2) * (∫ x, (ε + c * P x ^ 2) *
        (W : Lp ℝ 2 (edp079P4SpaceMeasure L)) x ^ 2 ∂edp079P4SpaceMeasure L) =
    ‖U‖ ^ 2 / (2 * ρ) + ε / 2 * ‖W‖ ^ 2 +
      edp079SpectralIndurationEnergy (ε := 1) hL c
        (edp079P4_curvature_phase hL Z) := by
  let X := edp079P4_curvature_phase hL Z
  have hp : P = edp079H02CurvatureCompletionToSlopeLp hL
      (edp079SpectralCurvature (ε := 1) hL X) := by
    rw [edp079P4_curvature_phase_curvature]
    rw [← hW]
    exact edp079P4_clamped_curvature_slope_eq hL W Z hZ
  have hw : (W : Lp ℝ 2 (edp079P4SpaceMeasure L)) =
      (edp079SpectralCurvature (ε := 1) hL X : edp079H02CurvatureCompletion hL) := by
    rw [edp079P4_curvature_phase_curvature, hZ]
  have he := edp079_spectral_induration_energy_eq_of_projections hL c X P
    (W : Lp ℝ 2 (edp079P4SpaceMeasure L)) hp hw
  have hpbd := edp079_spectral_slope_bounded_ae (ε := 1) hL X
  rw [← hp] at hpbd
  have hptop : MemLp (fun x => P x ^ 2) ⊤ (edp079P4SpaceMeasure L) := by
    apply (MemLp.of_bound
      ((Lp.memLp P).aestronglyMeasurable.pow 2)
      (‖edp079SpectralSlopeBounded (ε := 1) hL X‖ ^ 2) ?_)
    filter_upwards [hpbd] with x hx
    change ‖P x ^ 2‖ ≤ _
    rw [hx, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (BoundedContinuousFunction.norm_coe_le_norm _ x) 2
  have hw2 := (Lp.memLp (W : Lp ℝ 2 (edp079P4SpaceMeasure L))).integrable_sq
  have hi : Integrable (fun x => P x ^ 2 * (W : Lp ℝ 2 (edp079P4SpaceMeasure L)) x ^ 2)
      (edp079P4SpaceMeasure L) :=
    hptop.integrable_mul (memLp_one_iff_integrable.2 hw2)
  have hsplit : (∫ x, (ε + c * P x ^ 2) *
      (W : Lp ℝ 2 (edp079P4SpaceMeasure L)) x ^ 2 ∂edp079P4SpaceMeasure L) =
      ε * ‖W‖ ^ 2 + c * (∫ x, P x ^ 2 *
        (W : Lp ℝ 2 (edp079P4SpaceMeasure L)) x ^ 2 ∂edp079P4SpaceMeasure L) := by
    have hid : (fun x => (ε + c * P x ^ 2) *
        (W : Lp ℝ 2 (edp079P4SpaceMeasure L)) x ^ 2) =
        fun x => ε * (W : Lp ℝ 2 (edp079P4SpaceMeasure L)) x ^ 2 +
          c * (P x ^ 2 * (W : Lp ℝ 2 (edp079P4SpaceMeasure L)) x ^ 2) := by
      funext x
      ring
    rw [hid, integral_add (hw2.const_mul ε) (hi.const_mul c),
      integral_const_mul, integral_const_mul]
    have hn := edp079_memLp_norm_sq_integral (Lp.memLp (W : Lp ℝ 2 (edp079P4SpaceMeasure L)))
    rw [Lp.toLp_coeFn] at hn
    change ‖W‖ ^ 2 = _ at hn
    rw [hn]
  rw [hsplit, he]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hρ.le)]
  field_simp
  ring

#print axioms edp079P4_terminal_weighted_trace_energy

/-- Compactness of the clamped displacement embedding upgrades weak
terminal curvature convergence to strong displacement convergence. -/
theorem EDP079P4ModalLimit.terminal_displacement_strong
    {L T ρ ν γ ε κ c B : ℝ} (hT : 0 < T) {hL : 0 < L}
    {family : EDP079SpectralEigenGalerkinFamily L}
    {a : ∀ n, EDP079GalerkinTrajectory n}
    {Vprime : ℝ → ℝ} {u₀ p₀ w₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit family a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (I : EDP079P5PreparedData family a u₀ p₀ w₀ u₁)
    (P : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L)) (hP : Continuous P)
    (hPslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => p (t,x)) 2 (edp079P4SpaceMeasure L), P t = ht.toLp _)
    (W : edp079H1GradientCompletion hL)
    (hW : edp079H1GradientToValue hL W = P T)
    (Z : edp079H02CurvatureCompletion hL)
    (hZ : (Z : Lp ℝ 2 (edp079P4SpaceMeasure L)) = W)
    (hB : ∀ j, (∫ x in (0 : ℝ)..L,
      (edp079GalerkinFieldXX (family.finite (s j)).toGalerkinFamily
        (a (s j)) T x) ^ 2) ≤ B) :
    EDP079P4StrongLimit (edp079P4SpaceMeasure L) 2
      (fun j x => edp079GalerkinField (family.finite (s j)).toGalerkinFamily (a (s j)) T x)
      (edp079H02CurvatureCompletionToValueLp hL Z) := by
  let : CompleteSpace (edp079H02CurvatureCompletion hL) :=
    edp079H02_curvatureCompletion_complete hL
  let z := fun j => edp079GalerkinPhaseCurvature hL
    (family.finite (s j)).toGalerkinFamily ((a (s j)).d T)
  let A := edp079H02CurvatureCompletionToValueLp hL
  have hzbound (j : ℕ) : ‖z j‖ ≤ √B := by
    have hmem : MemLp (fun x => edp079GalerkinFieldXX
        (family.finite (s j)).toGalerkinFamily (a (s j)) T x) 2
        (edp079P4SpaceMeasure L) := by
      apply edp079P4_interval_memLp _ 2
      change ContinuousOn (edp079GalerkinApproximationXX
        (family.finite (s j)).toGalerkinFamily ((a (s j)).d T)) (Set.Icc 0 L)
      simpa only [Set.uIcc_of_le hL.le] using edp079GalerkinApproximationXX_continuousOn
        (family.finite (s j)).toEDP079IntervalIndependentGalerkinFamily ((a (s j)).d T)
    have heq : (z j : Lp ℝ 2 (edp079P4SpaceMeasure L)) = hmem.toLp _ := by
      apply Lp.ext
      filter_upwards [edp079_galerkin_phase_curvature_ae hL
        (family.finite (s j)).toGalerkinFamily ((a (s j)).d T),
        hmem.coeFn_toLp] with x hx hy
      exact hx.trans hy.symm
    have hs : ‖z j‖ ^ 2 ≤ B := by
      change ‖(z j : Lp ℝ 2 (edp079P4SpaceMeasure L))‖ ^ 2 ≤ B
      rw [heq, edp079_memLp_norm_sq_integral]
      simpa only [edp079P4SpaceMeasure, intervalIntegral.integral_of_le hL.le,
        ← integral_Icc_eq_integral_Ioc] using hB j
    have hsqrt := Real.sqrt_le_sqrt hs
    simpa only [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hweak (y : edp079H02CurvatureCompletion hL) :
      Tendsto (fun j => ⟪z j, y⟫_ℝ) atTop (𝓝 ⟪Z, y⟫_ℝ) := by
    have h := M.terminal_curvature_weak hT I P hP hPslice W hW hB
      (y : Lp ℝ 2 (edp079P4SpaceMeasure L)) (Lp.memLp _)
    have heq (j : ℕ) :
        ⟪z j, y⟫_ℝ = ∫ x, edp079GalerkinFieldXX
          (family.finite (s j)).toGalerkinFamily (a (s j)) T x *
            (y : Lp ℝ 2 (edp079P4SpaceMeasure L)) x ∂edp079P4SpaceMeasure L := by
      change ⟪(z j : Lp ℝ 2 (edp079P4SpaceMeasure L)),
        (y : Lp ℝ 2 (edp079P4SpaceMeasure L))⟫_ℝ = _
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [edp079_galerkin_phase_curvature_ae hL
        (family.finite (s j)).toGalerkinFamily ((a (s j)).d T)] with x hx
      rw [Real.inner_apply]
      change (edp079GalerkinPhaseCurvature hL
        (family.finite (s j)).toGalerkinFamily ((a (s j)).d T) :
          Lp ℝ 2 (edp079P4SpaceMeasure L)) x *
            (y : Lp ℝ 2 (edp079P4SpaceMeasure L)) x =
          edp079GalerkinApproximationXX (family.finite (s j)).toGalerkinFamily
            ((a (s j)).d T) x * (y : Lp ℝ 2 (edp079P4SpaceMeasure L)) x
      rw [hx]
    have htarget : ⟪Z, y⟫_ℝ =
        ∫ x, (W : Lp ℝ 2 (edp079P4SpaceMeasure L)) x *
          (y : Lp ℝ 2 (edp079P4SpaceMeasure L)) x ∂edp079P4SpaceMeasure L := by
      change ⟪(Z : Lp ℝ 2 (edp079P4SpaceMeasure L)),
        (y : Lp ℝ 2 (edp079P4SpaceMeasure L))⟫_ℝ = _
      rw [hZ, L2.inner_def]
      simp only [Real.inner_apply]
    rw [htarget]
    exact h.congr fun j => (heq j).symm
  have hstrong : Tendsto (fun j => A (z j)) atTop (𝓝 (A Z)) := by
    apply Filter.tendsto_of_subseq_tendsto
    intro r hr
    obtain ⟨l, hl, hrl⟩ := strictMono_subseq_of_tendsto_atTop hr
    obtain ⟨k, hk, y, hy⟩ := edp079_rellich_compact_embedding_subsequence A
      (edp079H02_curvatureCompletionToValueLp_compact hL) (fun j => z (r (l j))) √B
      (fun j => hzbound (r (l j)))
    have hyZ : y = A Z := by
      apply ext_inner_right ℝ
      intro b
      have h₁ : Tendsto (fun j => ⟪A (z (r (l (k j)))), b⟫_ℝ) atTop
          (𝓝 ⟪y, b⟫_ℝ) :=
        ((continuous_id.inner (𝕜 := ℝ) continuous_const).tendsto y).comp hy
      have h₂ := (hweak (A.adjoint b)).comp (hrl.tendsto_atTop.comp hk.tendsto_atTop)
      have heq (j : ℕ) : ⟪A (z (r (l (k j)))), b⟫_ℝ =
          ⟪z (r (l (k j))), A.adjoint b⟫_ℝ := by
        rw [ContinuousLinearMap.adjoint_inner_right]
      have heq' : ⟪A Z, b⟫_ℝ = ⟪Z, A.adjoint b⟫_ℝ := by
        rw [ContinuousLinearMap.adjoint_inner_right]
      rw [heq']
      exact tendsto_nhds_unique (h₁.congr fun j => heq j) h₂
    refine ⟨l ∘ k, ?_⟩
    simpa only [hyZ, Function.comp_apply] using hy
  apply EDP079P4StrongLimit.of_Lp hstrong
  · intro j
    exact edp079_galerkin_phase_value_ae hL
      (family.finite (s j)).toGalerkinFamily ((a (s j)).d T)
  · exact Filter.EventuallyEq.rfl

#print axioms EDP079P4ModalLimit.terminal_displacement_strong

/-- Every continuous potential is recovered at the terminal displacement
on the original modal subsequence. -/
theorem EDP079P4ModalLimit.terminal_potential_tendsto
    {L T ρ ν γ ε κ c B : ℝ} (hT : 0 < T) {hL : 0 < L}
    {family : EDP079SpectralEigenGalerkinFamily L}
    {a : ∀ n, EDP079GalerkinTrajectory n}
    {Vprime Pot : ℝ → ℝ} (hPot : Continuous Pot)
    {u₀ p₀ w₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit family a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (I : EDP079P5PreparedData family a u₀ p₀ w₀ u₁)
    (P : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L)) (hP : Continuous P)
    (hPslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => p (t,x)) 2 (edp079P4SpaceMeasure L), P t = ht.toLp _)
    (W : edp079H1GradientCompletion hL)
    (hW : edp079H1GradientToValue hL W = P T)
    (Z : edp079H02CurvatureCompletion hL)
    (hZ : (Z : Lp ℝ 2 (edp079P4SpaceMeasure L)) = W)
    (hB : ∀ j, (∫ x in (0 : ℝ)..L,
      (edp079GalerkinFieldXX (family.finite (s j)).toGalerkinFamily
        (a (s j)) T x) ^ 2) ≤ B) :
    Tendsto (fun j => ∫ x, Pot (edp079GalerkinField
      (family.finite (s j)).toGalerkinFamily (a (s j)) T x)
      ∂edp079P4SpaceMeasure L) atTop
      (𝓝 (∫ x, Pot (edp079H02CurvatureCompletionToValueLp hL Z x)
        ∂edp079P4SpaceMeasure L)) := by
  have : IsFiniteMeasure (edp079P4SpaceMeasure L) := by
    unfold edp079P4SpaceMeasure
    infer_instance
  let R := √(L * (L ^ 2 * B))
  have hu := M.terminal_displacement_strong hT I P hP hPslice W hW Z hZ hB
  have hbound (j : ℕ) : ∀ᵐ x ∂edp079P4SpaceMeasure L,
      |edp079GalerkinField (family.finite (s j)).toGalerkinFamily (a (s j)) T x| ≤ R := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
    exact edp079Galerkin_displacement_abs_of_curvature family a (s j) hL T (hB j) x hx
  have hp := edp079P4_potential_tendsto (Real.sqrt_nonneg _) hPot.continuousOn hu hbound
  have ht := hp.tested (memLp_const (μ := edp079P4SpaceMeasure L) (p := (2 : ENNReal)) (1 : ℝ))
  simpa only [mul_one] using ht

#print axioms EDP079P4ModalLimit.terminal_potential_tendsto

/-- The finite-dimensional potential chain includes the terminal slice. -/
theorem edp079P4_finite_potential_terminal
    {L T : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    (F : EDP079SpectralEigenGalerkinFamily L) (a : ∀ n, EDP079GalerkinTrajectory n)
    {Pot Vprime : ℝ → ℝ} (hPot : ∀ y, HasDerivAt Pot (-Vprime y) y)
    (hVp : Continuous Vprime) (n : ℕ) :
    (∫ x, Pot (edp079P3DisplacementField F a n (T,x)) ∂edp079P4SpaceMeasure L) -
      (∫ x, Pot (edp079P3DisplacementField F a n (0,x)) ∂edp079P4SpaceMeasure L) =
    -(∫ z, Vprime (edp079P3DisplacementField F a n z) *
      edp079P4VelocityField F a n z ∂edp079P3SpacetimeMeasure T L) := by
  let U := edp079P3DisplacementField F a n
  let V := edp079P4VelocityField F a n
  let d : ℝ × ℝ → ℝ := fun z => -Vprime (U z) * V z
  let box := Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) L
  have hp : Continuous Pot := continuous_iff_continuousAt.2 fun y => (hPot y).continuousAt
  obtain ⟨hu, _, _, hv, _⟩ := edp079P5_fields_continuousOn (T := T) F a hL.le n
  have hd : ContinuousOn d box := by dsimp [d]; fun_prop
  have hi : Integrable d (edp079P3SpacetimeMeasure T L) := by
    rw [edp079P3SpacetimeMeasure, Measure.prod_restrict]
    exact hd.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hs (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
      Integrable (fun x => Pot (U (t,x))) (edp079P4SpaceMeasure L) :=
    ((hp.comp_continuousOn hu).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨ht,hx⟩)).integrableOn_compact isCompact_Icc
  have hpoint (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) L) :
      (∫ t in (0 : ℝ)..T, d (t,x)) = Pot (U (T,x)) - Pot (U (0,x)) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t _
      exact (hPot _).comp t (edp079GalerkinField_hasDerivAt
        (F.finite n).toGalerkinFamily (a n) t x)
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hT]
      exact hd.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht,hx⟩)
  have hprod := integral_prod_symm d hi
  change (∫ z, d z ∂edp079P3SpacetimeMeasure T L) =
    ∫ x, ∫ t, d (t,x) ∂edp079P4SpaceMeasure T ∂edp079P4SpaceMeasure L at hprod
  have hp' : (∫ z, d z ∂edp079P3SpacetimeMeasure T L) =
      ∫ x, (Pot (U (T,x)) - Pot (U (0,x))) ∂edp079P4SpaceMeasure L := by
    rw [hprod]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
    simpa only [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc,
      edp079P4SpaceMeasure] using hpoint x hx
  rw [integral_sub (hs T ⟨hT, le_rfl⟩) (hs 0 ⟨le_rfl, hT⟩)] at hp'
  change _ = -(∫ z, Vprime (U z) * V z ∂edp079P3SpacetimeMeasure T L)
  have he : (∫ z, d z ∂edp079P3SpacetimeMeasure T L) =
      -(∫ z, Vprime (U z) * V z ∂edp079P3SpacetimeMeasure T L) := by
    simp only [d, neg_mul, integral_neg]
  linarith

/-- Passing the finite potential chain to the original modal subsequence
identifies the potential trace at `T` without terminal dissipation recovery. -/
theorem EDP079P4ModalLimit.terminal_potential_chain
    {L T ρ ν γ ε κ c B K : ℝ} {hL : 0 < L} (hT : 0 < T)
    {F : EDP079SpectralEigenGalerkinFamily L} {a : ∀ n, EDP079GalerkinTrajectory n}
    {Pot Vprime : ℝ → ℝ} (hPot : ∀ y, HasDerivAt Pot (-Vprime y) y)
    (hVp : Continuous Vprime)
    {u₀ p₀ w₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (I : EDP079P5PreparedData F a u₀ p₀ w₀ u₁)
    (P : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L)) (hP : Continuous P)
    (hPslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => p (t,x)) 2 (edp079P4SpaceMeasure L), P t = ht.toLp _)
    (W : edp079H1GradientCompletion hL) (hW : edp079H1GradientToValue hL W = P T)
    (Z : edp079H02CurvatureCompletion hL)
    (hZ : (Z : Lp ℝ 2 (edp079P4SpaceMeasure L)) = W)
    (hB : ∀ n t, t ∈ Set.Icc 0 T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField F a n (t,x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc 0 T →
      (∫ x in (0 : ℝ)..L, edp079P4VelocityField F a n (t,x) ^ 2) ≤ K) :
    (∫ x, Pot (edp079H02CurvatureCompletionToValueLp hL Z x)
        ∂edp079P4SpaceMeasure L) - (∫ x, Pot (u₀ x) ∂edp079P4SpaceMeasure L) =
      -(∫ z, Vprime (u z) * v z ∂edp079P3SpacetimeMeasure T L) := by
  have : IsFiniteMeasure (edp079P4SpaceMeasure L) := by unfold edp079P4SpaceMeasure; infer_instance
  have hc : Continuous Pot := continuous_iff_continuousAt.2 fun y => (hPot y).continuousAt
  have hBT j : (∫ x in (0 : ℝ)..L,
      edp079GalerkinFieldXX (F.finite (s j)).toGalerkinFamily (a (s j)) T x ^ 2) ≤ B := by
    simpa only [edp079P3CurvatureField] using hB (s j) T ⟨hT.le, le_rfl⟩
  have ht := M.terminal_potential_tendsto hT hc I P hP hPslice W hW Z hZ hBT
  let R := √(L * (L ^ 2 * B))
  have hb (n : ℕ) : ∀ᵐ x ∂edp079P4SpaceMeasure L,
      |edp079P3DisplacementField F a n (0,x)| ≤ R := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
    exact edp079Galerkin_displacement_abs_of_curvature F a n hL 0 (hB n 0 ⟨le_rfl, hT.le⟩) x hx
  have hp0 := edp079P4_potential_tendsto (Real.sqrt_nonneg _) hc.continuousOn I.displacement hb
  have h0 := (hp0.tested (memLp_const (μ := edp079P4SpaceMeasure L) (p := (2 : ENNReal)) (1 : ℝ))).comp
    M.indices.tendsto_atTop
  simp only [mul_one] at h0
  have hw := M.velocity.weighted_work (fun j => edp079P4_velocity_mem F a T (s j))
    (fun j => edp079P4_velocity_norm_bound F a hT.le hL.le (s j) (hK _))
    M.nonlinear.potential (memLp_top_const (μ := edp079P3SpacetimeMeasure T L) (1 : ℝ))
  simp only [one_mul] at hw
  have he := (ht.sub h0).add hw
  have hz : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0) := tendsto_const_nhds
  have he' : Tendsto (fun j => (∫ x, Pot (edp079P3DisplacementField F a (s j) (T,x))
      ∂edp079P4SpaceMeasure L) -
        (∫ x, Pot (edp079P3DisplacementField F a (s j) (0,x)) ∂edp079P4SpaceMeasure L) +
        (∫ z, edp079P4VelocityField F a (s j) z *
          Vprime (edp079P3DisplacementField F a (s j) z) ∂edp079P3SpacetimeMeasure T L))
      atTop (nhds 0) := by
    apply hz.congr
    intro j
    have h := edp079P4_finite_potential_terminal hL hT.le F a hPot hVp (s j)
    have hcomm : (∫ z, Vprime (edp079P3DisplacementField F a (s j) z) *
        edp079P4VelocityField F a (s j) z ∂edp079P3SpacetimeMeasure T L) =
        ∫ z, edp079P4VelocityField F a (s j) z *
          Vprime (edp079P3DisplacementField F a (s j) z) ∂edp079P3SpacetimeMeasure T L := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => mul_comm _ _
    rw [hcomm] at h
    linarith
  have hh := tendsto_nhds_unique he he'
  have hcomm : (∫ z, v z * Vprime (u z) ∂edp079P3SpacetimeMeasure T L) =
      ∫ z, Vprime (u z) * v z ∂edp079P3SpacetimeMeasure T L := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => mul_comm _ _
  rw [hcomm] at hh
  linarith

#print axioms EDP079P4ModalLimit.terminal_potential_chain

/-- The integrated mechanical residual is the negative full dissipation and
transport work plus the potential-force work. -/
theorem edp079P4_terminal_residual_integral
    {L T ν γ κ : ℝ} (hT : 0 ≤ T) {Vprime : ℝ → ℝ}
    (u p v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hpot : MemLp (fun z => Vprime (u z)) 2 (edp079P3SpacetimeMeasure T L)) :
    (∫ t in (0 : ℝ)..T,
      edp079P4_physical_trace_residual (ν := ν) (γ := γ) (κ := κ)
        (Vprime := Vprime) u p v q t) =
      -(ν * (∫ z, q z ^ 2 ∂edp079P3SpacetimeMeasure T L) +
        γ * (∫ z, v z ^ 2 ∂edp079P3SpacetimeMeasure T L) +
        κ * (∫ z, p z * v z ∂edp079P3SpacetimeMeasure T L)) +
        ∫ z, Vprime (u z) * v z ∂edp079P3SpacetimeMeasure T L := by
  let μ := edp079P3SpacetimeMeasure T L
  let d : ℝ × ℝ → ℝ := fun z => ν * q z ^ 2 + γ * v z ^ 2 + κ * (p z * v z)
  let f : ℝ × ℝ → ℝ := fun z => Vprime (u z) * v z
  have hv := (Lp.memLp v).integrable_sq
  have hq := (Lp.memLp q).integrable_sq
  have hpv := (Lp.memLp p).integrable_mul (Lp.memLp v)
  have hforce := hpot.integrable_mul (Lp.memLp v)
  have hd : Integrable d μ :=
    ((hq.const_mul ν).add (hv.const_mul γ)).add (hpv.const_mul κ)
  have hf : Integrable f μ := hforce
  have hRslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      edp079P4_physical_trace_residual (ν := ν) (γ := γ) (κ := κ)
        (Vprime := Vprime) u p v q t =
        -(∫ x, d (t,x) ∂edp079P4SpaceMeasure L) +
          ∫ x, f (t,x) ∂edp079P4SpaceMeasure L := by
    filter_upwards [hq.prod_right_ae, hv.prod_right_ae, hpv.prod_right_ae,
      hforce.prod_right_ae] with t hqt hvt hpvt hft
    change Integrable (fun x => p (t,x) * v (t,x)) (edp079P4SpaceMeasure L) at hpvt
    change Integrable (fun x => Vprime (u (t,x)) * v (t,x)) (edp079P4SpaceMeasure L) at hft
    dsimp [edp079P4_physical_trace_residual, d, f]
    have hsplit : (fun x => (-(γ * v (t,x) + κ * p (t,x) - Vprime (u (t,x)))) * v (t,x)) =
        fun x => -γ * v (t,x) ^ 2 - κ * (p (t,x) * v (t,x)) + Vprime (u (t,x)) * v (t,x) := by
      funext x
      ring
    rw [hsplit]
    rw [integral_add (f := fun x => -γ * v (t,x) ^ 2 - κ * (p (t,x) * v (t,x)))
        (g := fun x => Vprime (u (t,x)) * v (t,x))
        ((hvt.const_mul (-γ)).sub (hpvt.const_mul κ)) hft,
      integral_sub (f := fun x => -γ * v (t,x) ^ 2)
        (g := fun x => κ * (p (t,x) * v (t,x)))
        (hvt.const_mul (-γ)) (hpvt.const_mul κ),
      integral_add (f := fun x => ν * q (t,x) ^ 2 + γ * v (t,x) ^ 2)
        (g := fun x => κ * (p (t,x) * v (t,x)))
        ((hqt.const_mul ν).add (hvt.const_mul γ)) (hpvt.const_mul κ),
      integral_add (f := fun x => ν * q (t,x) ^ 2) (g := fun x => γ * v (t,x) ^ 2)
        (hqt.const_mul ν) (hvt.const_mul γ)]
    simp only [integral_const_mul]
    ring
  rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
  change (∫ t, edp079P4_physical_trace_residual (ν := ν) (γ := γ) (κ := κ)
    (Vprime := Vprime) u p v q t ∂edp079P4SpaceMeasure T) = _
  have hdt : Integrable (fun t => ∫ x, d (t,x) ∂edp079P4SpaceMeasure L)
      (edp079P4SpaceMeasure T) := hd.integral_prod_left
  have hft : Integrable (fun t => ∫ x, f (t,x) ∂edp079P4SpaceMeasure L)
      (edp079P4SpaceMeasure T) := hf.integral_prod_left
  have hdp := integral_prod d hd
  change (∫ z, d z ∂μ) = ∫ t, ∫ x, d (t,x) ∂edp079P4SpaceMeasure L
    ∂edp079P4SpaceMeasure T at hdp
  have hfp := integral_prod f hf
  change (∫ z, f z ∂μ) = ∫ t, ∫ x, f (t,x) ∂edp079P4SpaceMeasure L
    ∂edp079P4SpaceMeasure T at hfp
  rw [integral_congr_ae hRslice,
    integral_add (f := fun t => -(∫ x, d (t,x) ∂edp079P4SpaceMeasure L))
      (g := fun t => ∫ x, f (t,x) ∂edp079P4SpaceMeasure L) hdt.neg hft,
    integral_neg, ← hdp, ← hfp]
  dsimp only [d, f]
  change -(∫ z, ((fun z => ν * q z ^ 2) + (fun z => γ * v z ^ 2)) z +
    κ * (p z * v z) ∂μ) + _ = _
  have hpv' : Integrable (fun z => p z * v z) μ := hpv
  rw [integral_add ((hq.const_mul ν).add (hv.const_mul γ)) (hpv'.const_mul κ)]
  simp only [Pi.add_apply]
  rw [integral_add (hq.const_mul ν) (hv.const_mul γ)]
  simp only [integral_const_mul]
  rfl

/-- The mechanical trace balance and the terminal potential chain identify
the complete physical energy at `T` with the limiting balance energy. -/
theorem EDP079P4ModalLimit.terminal_full_energy_balance
    {L T ρ ν γ ε κ c B K E₀ : ℝ} {hL : 0 < L} (hT : 0 < T)
    {F : EDP079SpectralEigenGalerkinFamily L} {a : ∀ n, EDP079GalerkinTrajectory n}
    {Pot Vprime : ℝ → ℝ} (hPot : ∀ y, HasDerivAt Pot (-Vprime y) y)
    (hVp : Continuous Vprime)
    {u₀ p₀ w₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (I : EDP079P5PreparedData F a u₀ p₀ w₀ u₁)
    (U P : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L)) (hP : Continuous P)
    (hPslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => p (t,x)) 2 (edp079P4SpaceMeasure L), P t = ht.toLp _)
    (W : ℝ → edp079H1GradientCompletion hL)
    (hW : edp079H1GradientToValue hL (W T) = P T)
    (Z : ℝ → edp079H02CurvatureCompletion hL)
    (hZ : (Z T : Lp ℝ 2 (edp079P4SpaceMeasure L)) = W T)
    (hB : ∀ n t, t ∈ Set.Icc 0 T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField F a n (t,x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc 0 T →
      (∫ x in (0 : ℝ)..L, edp079P4VelocityField F a n (t,x) ^ 2) ≤ K)
    (hinit : E₀ = edp079P4_physical_trace_energy (ρ := ρ) (ε := ε) (c := c) hL U W Z 0 +
      ∫ x, Pot (u₀ x) ∂edp079P4SpaceMeasure L)
    (hmech : edp079P4_physical_trace_energy (ρ := ρ) (ε := ε) (c := c) hL U W Z T -
      edp079P4_physical_trace_energy (ρ := ρ) (ε := ε) (c := c) hL U W Z 0 =
      ∫ t in (0 : ℝ)..T, edp079P4_physical_trace_residual (ν := ν) (γ := γ) (κ := κ)
        (Vprime := Vprime) u p v q t) :
    edp079P5_balance_energy E₀ ν γ κ p v q T =
      edp079P4_physical_trace_energy (ρ := ρ) (ε := ε) (c := c) hL U W Z T +
        ∫ x, Pot (edp079H02CurvatureCompletionToValueLp hL (Z T) x)
          ∂edp079P4SpaceMeasure L := by
  have hpot := M.terminal_potential_chain hT hPot hVp I P hP hPslice (W T) hW (Z T) hZ hB hK
  have hres := edp079P4_terminal_residual_integral (ν := ν) (γ := γ) (κ := κ)
    hT.le u p v q M.nonlinear.potential.memLimit
  rw [hres] at hmech
  unfold edp079P5_balance_energy
  rw [← edp079P5_rect_restrict (L := L) (le_rfl : T ≤ T)]
  linarith

#print axioms EDP079P4ModalLimit.terminal_full_energy_balance

/-- The complete physical terminal trace, including the potential, is an
asymptotic lower bound for the concrete Galerkin energies. -/
theorem EDP079P4ModalLimit.concrete_terminal_physical_energy_lower
    {L T ρ ν γ ε κ c B : ℝ} (hL : 0 < L) (hT : 0 < T)
    (hρ : 0 < ρ) (hB0 : 0 ≤ B)
    {a : ∀ n, EDP079GalerkinTrajectory n}
    {Vprime Pot : ℝ → ℝ} (hVp : Continuous Vprime) (hPot : Continuous Pot)
    {u₀ p₀ w₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit (edp079ConcreteBiharmonicSpectralFamily hL) a hL
      ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (I : EDP079P5PreparedData (edp079ConcreteBiharmonicSpectralFamily hL) a u₀ p₀ w₀ u₁)
    (U P : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hU : ContinuousOn U (Set.Icc 0 T))
    (hUslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => v (t,x)) 2 (edp079P4SpaceMeasure L), U t = ρ • ht.toLp _)
    (hP : Continuous P)
    (hPslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => p (t,x)) 2 (edp079P4SpaceMeasure L), P t = ht.toLp _)
    (W : edp079H1GradientCompletion hL)
    (hW : edp079H1GradientToValue hL W = P T)
    (Z : edp079H02CurvatureCompletion hL)
    (hZ : (Z : Lp ℝ 2 (edp079P4SpaceMeasure L)) = W)
    (hB : ∀ j, (∫ x in (0 : ℝ)..L,
      (edp079GalerkinFieldXX ((edp079ConcreteBiharmonicSpectralFamily hL).finite (s j)).toGalerkinFamily
        (a (s j)) T x) ^ 2) ≤ B)
    (hsmall : 4 * |c| * L * B * edp079VirialA2Constant < ε) :
    ∀ δ > 0, ∀ᶠ j in atTop,
      edp079P4_physical_trace_energy (ρ := ρ) (ε := ε) (c := c) hL U
        (fun _ => W) (fun _ => Z) T +
        (∫ x, Pot (edp079H02CurvatureCompletionToValueLp hL Z x)
          ∂edp079P4SpaceMeasure L) - δ <
      edp079GalerkinEnergy ((edp079ConcreteBiharmonicSpectralFamily hL).finite (s j)).toGalerkinFamily
        (a (s j)) ρ ε c Pot T := by
  have hpot := M.terminal_potential_tendsto hT hPot I P hP hPslice W hW Z hZ hB
  have hlower := M.concrete_terminal_total_lower hL hT hρ hB0 hVp hPot I U P hU
    hUslice hP hPslice W hW hB hsmall
    (∫ x, Pot (edp079H02CurvatureCompletionToValueLp hL Z x) ∂edp079P4SpaceMeasure L) hpot
  have heq := edp079P4_terminal_weighted_trace_energy (ε := ε) (c := c)
    hL hρ (U T) (P T) W Z hW hZ
  intro δ hδ
  filter_upwards [hlower δ hδ] with j hj
  rw [heq] at hj
  simpa only [edp079P4_physical_trace_energy] using hj

#print axioms EDP079P4ModalLimit.concrete_terminal_physical_energy_lower

/-- Interior energy convergence and the matching left energy trace now imply
uniform terminal dissipation control for the concrete Galerkin sequence. -/
theorem EDP079P4ModalLimit.concrete_terminal_tail_of_physical_trace
    {L T ρ ν γ ε κ c B K : ℝ} (hL : 0 < L) (hT : 0 < T)
    (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ) (hB0 : 0 ≤ B)
    {a : ∀ n, EDP079GalerkinTrajectory n}
    {Vprime Pot : ℝ → ℝ} (hPot : ∀ y, HasDerivAt Pot (-Vprime y) y)
    (hVp : Continuous Vprime)
    {u₀ p₀ w₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit (edp079ConcreteBiharmonicSpectralFamily hL) a hL
      ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (I : EDP079P5PreparedData (edp079ConcreteBiharmonicSpectralFamily hL) a u₀ p₀ w₀ u₁)
    (U P : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hU : ContinuousOn U (Set.Icc 0 T))
    (hUslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => v (t,x)) 2 (edp079P4SpaceMeasure L), U t = ρ • ht.toLp _)
    (hP : Continuous P)
    (hPslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => p (t,x)) 2 (edp079P4SpaceMeasure L), P t = ht.toLp _)
    (W : edp079H1GradientCompletion hL)
    (hW : edp079H1GradientToValue hL W = P T)
    (Z : edp079H02CurvatureCompletion hL)
    (hZ : (Z : Lp ℝ 2 (edp079P4SpaceMeasure L)) = W)
    (hs : ∀ n t, t ∈ Set.Icc 0 T → ∀ k : Fin n,
      edp079GalerkinTrajectoryModeResidual
        ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily
        (a n) ρ ν γ ε κ c Vprime t k = 0)
    (ha : ∀ n, Continuous (a n).dAcceleration)
    (hB : ∀ n t, t ∈ Set.Icc 0 T →
      (∫ x in (0 : ℝ)..L,
        edp079P3CurvatureField (edp079ConcreteBiharmonicSpectralFamily hL) a n (t,x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc 0 T →
      (∫ x in (0 : ℝ)..L,
        edp079P4VelocityField (edp079ConcreteBiharmonicSpectralFamily hL) a n (t,x) ^ 2) ≤ K)
    (hsmall : 4 * |c| * L * B * edp079VirialA2Constant < ε)
    (limitEnergy : ℝ → ℝ)
    (hInterior : ∀ t, 0 ≤ t → t < T → Tendsto (fun j =>
      edp079GalerkinEnergy ((edp079ConcreteBiharmonicSpectralFamily hL).finite (s j)).toGalerkinFamily
        (a (s j)) ρ ε c Pot t) atTop (𝓝 (limitEnergy t)))
    (hTrace : ∀ η > 0, ∃ δ > 0, ∀ t, 0 ≤ t → t ≤ T → T - t < δ →
      |limitEnergy t - (edp079P4_physical_trace_energy (ρ := ρ) (ε := ε) (c := c) hL U
        (fun _ => W) (fun _ => Z) T +
        ∫ x, Pot (edp079H02CurvatureCompletionToValueLp hL Z x)
          ∂edp079P4SpaceMeasure L)| < η) :
    ∀ η > 0, ∃ δ > 0, ∀ j t, 0 ≤ t → t ≤ T → T - t < δ →
      (∫ τ in t..T, ∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXT
          ((edp079ConcreteBiharmonicSpectralFamily hL).finite (s j)).toGalerkinFamily
          (a (s j)) τ x) ^ 2) < η := by
  have hBterm : ∀ j, (∫ x in (0 : ℝ)..L,
      (edp079GalerkinFieldXX ((edp079ConcreteBiharmonicSpectralFamily hL).finite (s j)).toGalerkinFamily
        (a (s j)) T x) ^ 2) ≤ B := by
    intro j
    simpa only [edp079P3CurvatureField] using hB (s j) T ⟨hT.le, le_rfl⟩
  have hc : Continuous Pot := continuous_iff_continuousAt.2 fun y => (hPot y).continuousAt
  have hlower := M.concrete_terminal_physical_energy_lower hL hT hρ hB0 hVp hc I U P hU
    hUslice hP hPslice W hW Z hZ hBterm hsmall
  exact (edp079P5_endpoint_energy_lower_iff_uniform_terminal_dissipation
    hL hT hν hγ (edp079ConcreteBiharmonicSpectralFamily hL) a s hPot hVp hs ha hB hK
    limitEnergy hInterior hTrace).1 hlower

#print axioms EDP079P4ModalLimit.concrete_terminal_tail_of_physical_trace

/-- A lower bound on the terminal physical energy by the limiting balance
implies H3. Interior convergence and the balance trace are proved independently,
and the conclusion holds on the original modal subsequence. -/
theorem EDP079P4ModalLimit.concrete_terminal_tail_of_terminal_balance
    {L T ρ ν γ ε κ c B K E₀ : ℝ} (hL : 0 < L) (hT : 0 < T)
    (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ) (hB0 : 0 ≤ B)
    {a : ∀ n, EDP079GalerkinTrajectory n}
    {Vprime Pot : ℝ → ℝ} (hPot : ∀ y, HasDerivAt Pot (-Vprime y) y)
    (hVp : Continuous Vprime)
    {u₀ p₀ w₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit (edp079ConcreteBiharmonicSpectralFamily hL) a hL
      ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (I : EDP079P5PreparedData (edp079ConcreteBiharmonicSpectralFamily hL) a u₀ p₀ w₀ u₁)
    (U P : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hU : ContinuousOn U (Set.Icc 0 T))
    (hUslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => v (t,x)) 2 (edp079P4SpaceMeasure L), U t = ρ • ht.toLp _)
    (hP : Continuous P)
    (hPslice : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => p (t,x)) 2 (edp079P4SpaceMeasure L), P t = ht.toLp _)
    (W : edp079H1GradientCompletion hL)
    (hW : edp079H1GradientToValue hL W = P T)
    (Z : edp079H02CurvatureCompletion hL)
    (hZ : (Z : Lp ℝ 2 (edp079P4SpaceMeasure L)) = W)
    (hs : ∀ n t, t ∈ Set.Icc 0 T → ∀ k : Fin n,
      edp079GalerkinTrajectoryModeResidual
        ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily
        (a n) ρ ν γ ε κ c Vprime t k = 0)
    (ha : ∀ n, Continuous (a n).dAcceleration)
    (hB : ∀ n t, t ∈ Set.Icc 0 T →
      (∫ x in (0 : ℝ)..L,
        edp079P3CurvatureField (edp079ConcreteBiharmonicSpectralFamily hL) a n (t,x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc 0 T →
      (∫ x in (0 : ℝ)..L,
        edp079P4VelocityField (edp079ConcreteBiharmonicSpectralFamily hL) a n (t,x) ^ 2) ≤ K)
    (hsmall : 4 * |c| * L * B * edp079VirialA2Constant < ε)
    (hinit : Tendsto (fun j => edp079GalerkinEnergy
        ((edp079ConcreteBiharmonicSpectralFamily hL).finite (s j)).toGalerkinFamily
          (a (s j)) ρ ε c Pot 0) atTop (nhds E₀))
    (heq : let η : EDP079P5EnergyTest T :=
        edp079P5EnergyTestOfWeight (fun _ => 1) continuous_const (fun _ _ => zero_le_one)
      edp079P5Energy (edp079P3SpacetimeMeasure T L) (fun z => -η.eta' z.1)
          ρ ε c Pot u p w v +
        edp079P5DissipationWork (edp079P3SpacetimeMeasure T L)
          (fun z => η.eta z.1) ν γ κ p v q = η.eta 0 * E₀)
    (hterminal : edp079P5_balance_energy E₀ ν γ κ p v q T ≤
      edp079P4_physical_trace_energy (ρ := ρ) (ε := ε) (c := c) hL U
        (fun _ => W) (fun _ => Z) T +
        ∫ x, Pot (edp079H02CurvatureCompletionToValueLp hL Z x)
          ∂edp079P4SpaceMeasure L) :
    ∀ η > 0, ∃ δ > 0, ∀ j t, 0 ≤ t → t ≤ T → T - t < δ →
      (∫ τ in t..T, ∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXT
          ((edp079ConcreteBiharmonicSpectralFamily hL).finite (s j)).toGalerkinFamily
          (a (s j)) τ x) ^ 2) < η := by
  have hint := edp079P5_interior_energy_of_energy_equality hL hT.le hρ hν hγ
      (edp079ConcreteBiharmonicSpectralFamily hL) a hPot hVp hs ha hB hK M hinit heq
  have hBterm : ∀ j, (∫ x in (0 : ℝ)..L,
      (edp079GalerkinFieldXX ((edp079ConcreteBiharmonicSpectralFamily hL).finite (s j)).toGalerkinFamily
        (a (s j)) T x) ^ 2) ≤ B := by
    intro j
    simpa only [edp079P3CurvatureField] using hB (s j) T ⟨hT.le, le_rfl⟩
  have hc : Continuous Pot := continuous_iff_continuousAt.2 fun y => (hPot y).continuousAt
  have hlower := M.concrete_terminal_physical_energy_lower hL hT hρ hB0 hVp hc I U P hU
    hUslice hP hPslice W hW Z hZ hBterm hsmall
  apply (edp079P5_endpoint_energy_lower_iff_uniform_terminal_dissipation
    hL hT hν hγ (edp079ConcreteBiharmonicSpectralFamily hL) a s hPot hVp hs ha hB hK
    (edp079P5_balance_energy E₀ ν γ κ p v q) hint
      (edp079P5_balance_energy_terminal_trace hT.le E₀ ν γ κ p v q)).1
  intro δ hδ
  filter_upwards [hlower δ hδ] with j hj
  linarith

#print axioms EDP079P4ModalLimit.concrete_terminal_tail_of_terminal_balance

/-- A completed curvature with the prepared slope is the prepared curvature. -/
theorem edp079P4_prepared_curvature_of_slope
    {L : ℝ} (hL : 0 < L)
    {family : EDP079SpectralEigenGalerkinFamily L}
    {a : ∀ n, EDP079GalerkinTrajectory n}
    {u₀ p₀ w₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    (I : EDP079P5PreparedData family a u₀ p₀ w₀ u₁)
    (W : edp079H1GradientCompletion hL)
    (hW : edp079H1GradientToValue hL W = p₀) :
    (W : Lp ℝ 2 (edp079P4SpaceMeasure L)) = w₀ := by
  apply ext_inner_right ℝ
  intro y
  have hclosed : IsClosed {z : Lp ℝ 2 (edp079P4SpaceMeasure L) |
      ⟪(W : Lp ℝ 2 (edp079P4SpaceMeasure L)), z⟫_ℝ = ⟪w₀, z⟫_ℝ} :=
    isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
  apply (edp079H02_regularValueLp_denseRange hL).induction_on
    (p := fun z => ⟪(W : Lp ℝ 2 (edp079P4SpaceMeasure L)), z⟫_ℝ = ⟪w₀, z⟫_ℝ) y hclosed
  intro φ
  have hp := I.curvature_pair hL
    (by simpa only [Set.uIcc_of_le hL.le] using φ.phi_continuousOn)
    (by simpa only [Set.uIcc_of_le hL.le] using φ.phix_continuousOn)
    (fun x hx => φ.hasDerivAt_phi x)
  have hv : ⟪w₀, edp079H02ValueLp hL φ⟫_ℝ =
      ∫ x, w₀ x * φ.phi x ∂edp079P4SpaceMeasure L := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(edp079H02ValueMemLp hL φ).coeFn_toLp] with x hx
    change edp079H02ValueLp hL φ x = φ.phi x at hx
    simp only [Real.inner_apply, hx]
  have hs : ⟪p₀, edp079H02SlopeLp hL φ⟫_ℝ =
      ∫ x, p₀ x * φ.phix x ∂edp079P4SpaceMeasure L := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(edp079H02SlopeMemLp hL φ).coeFn_toLp] with x hx
    change edp079H02SlopeLp hL φ x = φ.phix x at hx
    simp only [Real.inner_apply, hx]
  have h := edp079H1_gradientToValue_weak_derivative hL W φ
  rw [hW, hs] at h
  rw [hv]
  exact h.trans hp.symm

#print axioms edp079P4_prepared_curvature_of_slope

/-- The continuous clamped curvature trace recovers both prepared elastic
initial fields, rather than only their interior representatives. -/
theorem edp079P4_prepared_clamped_trace_initial
    {L T ρ ν γ ε κ c : ℝ} (hT : 0 < T) {hL : 0 < L}
    {family : EDP079SpectralEigenGalerkinFamily L}
    {a : ∀ n, EDP079GalerkinTrajectory n}
    {Vprime : ℝ → ℝ} {u₀ p₀ w₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit family a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (I : EDP079P5PreparedData family a u₀ p₀ w₀ u₁)
    (W : ℝ → edp079H1GradientCompletion hL)
    (Z : ℝ → edp079H02CurvatureCompletion hL) (hZ : Continuous Z)
    (hZW : (Z 0 : Lp ℝ 2 (edp079P4SpaceMeasure L)) = W 0)
    (hps : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      ∃ ht : MemLp (fun x => p (t,x)) 2 (edp079P4SpaceMeasure L),
        edp079H02CurvatureCompletionToSlopeLp hL (Z t) = ht.toLp _) :
    edp079H02CurvatureCompletionToSlopeLp hL (Z 0) = p₀ ∧
      (W 0 : Lp ℝ 2 (edp079P4SpaceMeasure L)) = w₀ ∧
      (Z 0 : Lp ℝ 2 (edp079P4SpaceMeasure L)) = w₀ := by
  have hp := edp079P4_prepared_slope_trace_initial hT M I
    (fun t => edp079H02CurvatureCompletionToSlopeLp hL (Z t))
    ((edp079H02CurvatureCompletionToSlopeLp hL).continuous.comp hZ) hps
  have hw := edp079P4_prepared_curvature_of_slope hL I (W 0)
    ((edp079P4_clamped_curvature_slope_eq hL (W 0) (Z 0) hZW).trans hp)
  exact ⟨hp, hw, hZW.trans hw⟩

#print axioms edp079P4_prepared_clamped_trace_initial

/-- Matching the three mechanical traces to prepared data identifies the
initial weak energy with the exact Galerkin initial-energy limit. -/
theorem edp079P4_prepared_initial_trace_energy
    {L ρ ε c B : ℝ} (hL : 0 < L) (hρ : 0 < ρ)
    {family : EDP079SpectralEigenGalerkinFamily L}
    {a : ∀ n, EDP079GalerkinTrajectory n}
    {P : ℝ → ℝ} (hP : Continuous P)
    (hB : ∀ n, (∫ x in (0 : ℝ)..L,
      (edp079GalerkinFieldXX (family.finite n).toGalerkinFamily (a n) 0 x) ^ 2) ≤ B)
    {u₀ p₀ w₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    (I : EDP079P5PreparedData family a u₀ p₀ w₀ u₁)
    (U : ℝ → Lp ℝ 2 (edp079P4SpaceMeasure L))
    (W : ℝ → edp079H1GradientCompletion hL)
    (Z : ℝ → edp079H02CurvatureCompletion hL)
    (hU : U 0 = ρ • u₁)
    (hp : edp079H02CurvatureCompletionToSlopeLp hL (Z 0) = p₀)
    (hw : (W 0 : Lp ℝ 2 (edp079P4SpaceMeasure L)) = w₀)
    (hz : (Z 0 : Lp ℝ 2 (edp079P4SpaceMeasure L)) = w₀) :
    edp079P4_physical_trace_energy (ρ := ρ) (ε := ε) (c := c) hL U W Z 0 +
      ∫ x, P (u₀ x) ∂edp079P4SpaceMeasure L =
        edp079ExactTotalEnergy L ρ ε c P u₀ p₀ w₀ u₁ := by
  let X := edp079P4_curvature_phase hL (Z 0)
  have hcurv : edp079SpectralCurvature (ε := 1) hL X = Z 0 :=
    edp079P4_curvature_phase_curvature hL (Z 0)
  have hi : Integrable (fun x => p₀ x ^ 2 * w₀ x ^ 2) (edp079P4SpaceMeasure L) := by
    apply (edp079_spectral_induration_density_integrable hL X).congr
    filter_upwards [edp079_spectral_slope_bounded_ae (ε := 1) hL X] with x hx
    have hs : (edp079H02CurvatureCompletionToSlopeLp hL
        (edp079SpectralCurvature (ε := 1) hL X) : Lp ℝ 2 (edp079P4SpaceMeasure L)) = p₀ := by
      rw [hcurv, hp]
    rw [hs] at hx
    have hc : ((edp079SpectralCurvature (ε := 1) hL X :
        edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) = w₀ := by
      rw [hcurv, hz]
    rw [hc, hx]
  have hpot := edp079P4_potential_tendsto
    (R := √(L * (L ^ 2 * B))) (Real.sqrt_nonneg _) hP.continuousOn I.displacement
    (fun n => (ae_restrict_mem (μ := volume) measurableSet_Icc).mono fun x hx =>
      edp079Galerkin_displacement_abs_of_curvature family a n hL 0 (hB n) x hx)
  have hpotI : Integrable (fun x => P (u₀ x)) (edp079P4SpaceMeasure L) :=
    hpot.memLimit.integrable (by norm_num)
  have hvi := (Lp.memLp u₁).integrable_sq
  have hwi := (Lp.memLp w₀).integrable_sq
  have hJ := edp079_spectral_induration_energy_eq_of_projections (ε := 1) hL c X p₀ w₀
    (by rw [hcurv, hp]) (by rw [hcurv, hz])
  have hn : ‖W 0‖ = ‖w₀‖ := by
    change ‖(W 0 : Lp ℝ 2 (edp079P4SpaceMeasure L))‖ = ‖w₀‖
    rw [hw]
  have hkin : ‖U 0‖ ^ 2 / (2 * ρ) = ρ / 2 * ‖u₁‖ ^ 2 := by
    rw [hU, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    field_simp
  rw [edp079P4_physical_trace_energy, hkin, hn, show
    edp079SpectralIndurationEnergy (ε := 1) hL c
      (edp079P4_curvature_phase hL (Z 0)) = _ from hJ]
  unfold edp079ExactTotalEnergy edp079ExactEnergyDensity
  rw [intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc]
  change _ = ∫ x, ρ / 2 * (u₁ x) ^ 2 + ε / 2 * (w₀ x) ^ 2 +
    c / 2 * (p₀ x) ^ 2 * (w₀ x) ^ 2 + P (u₀ x) ∂edp079P4SpaceMeasure L
  simp only [mul_assoc]
  rw [integral_add (f := fun x => ρ / 2 * (u₁ x) ^ 2 + ε / 2 * (w₀ x) ^ 2 +
      c / 2 * ((p₀ x) ^ 2 * (w₀ x) ^ 2))
      (((hvi.const_mul _).add (hwi.const_mul _)).add (hi.const_mul _)) hpotI,
    integral_add (f := fun x => ρ / 2 * (u₁ x) ^ 2 + ε / 2 * (w₀ x) ^ 2)
      ((hvi.const_mul _).add (hwi.const_mul _)) (hi.const_mul _),
    integral_add (f := fun x => ρ / 2 * (u₁ x) ^ 2)
      (hvi.const_mul _) (hwi.const_mul _)]
  simp only [integral_const_mul]
  have hnorm (u : Lp ℝ 2 (edp079P4SpaceMeasure L)) :
      ‖u‖ ^ 2 = ∫ x, u x ^ 2 ∂edp079P4SpaceMeasure L := by
    have h := edp079_memLp_norm_sq_integral (Lp.memLp u)
    rw [Lp.toLp_coeFn] at h
    simpa only [Real.norm_eq_abs, sq_abs] using h
  rw [← hnorm u₁, ← hnorm w₀]

#print axioms edp079P4_prepared_initial_trace_energy

/-- The physical kinetic, bending and potential chains close both H3 and
H2 on the same modal subsequence when the dual limits are supplied. -/
theorem edp079Galerkin_concrete_recovery_of_dual_limits
    {L T ρ ν γ ε κ c B K : ℝ} (hL : 0 < L) (hT : 0 < T)
    (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ) (hB₀ : 0 ≤ B)
    (a : ∀ n, EDP079GalerkinTrajectory n)
    {Pot Vprime : ℝ → ℝ} (hPot : ∀ y, HasDerivAt Pot (-Vprime y) y)
    (hVp : Continuous Vprime)
    (hs : ∀ n t, t ∈ Set.Icc (0 : ℝ) T → ∀ i : Fin n,
      edp079GalerkinTrajectoryModeResidual
        ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily (a n)
        ρ ν γ ε κ c Vprime t i = 0)
    (ha : ∀ n, Continuous (a n).dAcceleration)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXX ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily
          (a n) t x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily
          (a n) t x) ^ 2) ≤ K)
    (hsmall : 4 * |c| * L * B * edp079VirialA2Constant < ε)
    {u₀ p₀ w₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit (edp079ConcreteBiharmonicSpectralFamily hL) a hL
      ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (H : EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime u₀ u₁ u p w v q)
    (I : EDP079P5PreparedData (edp079ConcreteBiharmonicSpectralFamily hL) a u₀ p₀ w₀ u₁)
    (hv : ∀ j, MemLp (edp079GalerkinVelocityGradientForce hL
      ((edp079ConcreteBiharmonicSpectralFamily hL).finite j).toGalerkinFamily (a j) ρ)
        2 (edp079P4SpaceMeasure T))
    (f d : Lp (edp079H1GradientCompletion hL) 2 (edp079P4SpaceMeasure T))
    (hvlim : ∀ z, Tendsto (fun j => ⟪(hv (s j)).toLp _, z⟫_ℝ) atTop (𝓝 ⟪d, z⟫_ℝ))
    (hweak : ∀ (η : EDP079P4TimeTest T), η.eta 0 = 0 →
      ∀ z : edp079H1GradientCompletion hL,
        ⟪f, (edp079_gradient_time_test_memLp hL η.eta η.hc z).toLp _⟫_ℝ =
          -⟪d, (edp079_gradient_time_test_memLp hL η.eta' η.hdc z).toLp _⟫_ℝ) :
    (∀ η > 0, ∃ δ > 0, ∀ j t, 0 ≤ t → t ≤ T → T - t < δ →
      (∫ τ in t..T, ∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXT
          ((edp079ConcreteBiharmonicSpectralFamily hL).finite (s j)).toGalerkinFamily
          (a (s j)) τ x) ^ 2) < η) ∧
    Tendsto (fun j => (edp079P4_velocityX_mem (edp079ConcreteBiharmonicSpectralFamily hL)
      a T (s j)).toLp (edp079P4VelocityXField (edp079ConcreteBiharmonicSpectralFamily hL)
        a (s j))) atTop (nhds q) := by
  let family := edp079ConcreteBiharmonicSpectralFamily hL
  have hB' : ∀ n t, t ∈ Set.Icc 0 T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField family a n (t,x) ^ 2) ≤ B := by
    simpa only [edp079P3CurvatureField] using hB
  have hK' : ∀ n t, t ∈ Set.Icc 0 T →
      (∫ x in (0 : ℝ)..L, edp079P4VelocityField family a n (t,x) ^ 2) ≤ K := by
    simpa only [edp079P4VelocityField] using hK
  obtain ⟨V, g, U, _, _, hg, hgU, hUs, hUc, hU0, hmodal, hkinetic⟩ :=
    edp079Galerkin_weak_solution_kinetic_chain_and_force hL hT hρ H family a K hK
      hv s f d hvlim hweak M.velocity
  obtain ⟨r, k, W, Z, hr, hk, hZc, hZW, hws, hps, hbending, hwork, hJ, hchain⟩ :=
    edp079Galerkin_virial_induration_bending_chain family a hL hT hρ hν hγ hB₀ hPot hVp
      hs ha hB hK hsmall H s M.slope M.curvature g hg U hgU hUs
  let P := fun t => edp079H02CurvatureCompletionToSlopeLp hL (Z t)
  have hPc : Continuous P := (edp079H02CurvatureCompletionToSlopeLp hL).continuous.comp hZc
  have hPW : edp079H1GradientToValue hL (W T) = P T :=
    edp079P4_clamped_curvature_slope_eq hL (W T) (Z T) (hZW T ⟨hT.le, le_rfl⟩)
  let R : ℝ → ℝ := edp079P4_physical_trace_residual (ν := ν) (γ := γ) (κ := κ)
    (Vprime := Vprime) u p v q
  let J : ℝ → ℝ := fun t => ∫ x,
    (p (t,x) * w (t,x) ^ 2 + p (t,x) ^ 2 * k (t,x)) * q (t,x)
      ∂edp079P4SpaceMeasure L
  have hsplit := edp079P4_split_dual_velocity_work_ae hL u p w v q k f g hJ (hwork f hmodal)
  have hR : IntegrableOn R (Set.Icc (0 : ℝ) T) volume :=
    edp079P4_residual_velocity_work_integrable u p v q M.nonlinear.potential.memLimit
  have hJI : IntegrableOn J (Set.Icc (0 : ℝ) T) volume := hJ.integral_prod_left
  have htrace : ∀ t ∈ Set.Icc (0 : ℝ) T,
      edp079P4_physical_trace_energy (ρ := ρ) (ε := ε) (c := c) hL U W Z t -
        (ρ / 2 * ‖u₁‖ ^ 2 + ε / 2 * ‖W 0‖ ^ 2 +
          edp079SpectralIndurationEnergy (ε := 1) hL c
            (edp079P4_curvature_phase hL (Z 0))) =
        ∫ r in (0 : ℝ)..t, R r := by
    intro t ht
    have hRt : IntervalIntegrable R volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2
        (hR.mono_set (Set.Icc_subset_Icc_right ht.2))
    have hJt : IntervalIntegrable J volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2
        (hJI.mono_set (Set.Icc_subset_Icc_right ht.2))
    exact edp079P4_kinetic_bending_induration_balance hL hρ.ne' c q k f g U u₁ W Z R J
      hsplit hkinetic hbending t ht hRt hJt (hchain 0 t ⟨le_rfl, hT.le⟩ ht)
  have htrace0 := htrace 0 ⟨le_rfl, hT.le⟩
  simp only [intervalIntegral.integral_same] at htrace0
  have hmech : edp079P4_physical_trace_energy (ρ := ρ) (ε := ε) (c := c) hL U W Z T -
      edp079P4_physical_trace_energy (ρ := ρ) (ε := ε) (c := c) hL U W Z 0 =
      ∫ t in (0 : ℝ)..T, R t := by
    have ht := htrace T ⟨hT.le, le_rfl⟩
    linarith
  have hinitial := edp079P4_prepared_clamped_trace_initial hT M I W Z hZc
    (hZW 0 ⟨le_rfl, hT.le⟩) hps
  have hinit := edp079P4_prepared_initial_trace_energy (ε := ε) (c := c) hL hρ
    (continuous_iff_continuousAt.2 fun y => (hPot y).continuousAt)
    (fun n => hB n 0 ⟨le_rfl, hT.le⟩) I U W Z hU0 hinitial.1 hinitial.2.1 hinitial.2.2
  let E₀ := edp079ExactTotalEnergy L ρ ε c Pot u₀ p₀ w₀ u₁
  have hEinit := (edp079P5_prepared_initial_energy_tendsto family a hL ρ ε c
    (continuous_iff_continuousAt.2 fun y => (hPot y).continuousAt) I).comp M.indices.tendsto_atTop
  let η : EDP079P5EnergyTest T :=
    edp079P5EnergyTestOfWeight (fun _ => 1) continuous_const (fun _ _ => zero_le_one)
  have heq := edp079P4_full_energy_of_physical_work_same_subsequence hL hT hρ family a hPot hVp
    M I hB' hK' k f g U W Z hUs hws hps (hwork f hmodal) hkinetic hbending hJ hchain η
  rw [hinit] at heq
  have hterm := M.terminal_full_energy_balance hT hPot hVp I U P hPc hps W hPW Z
    (hZW T ⟨hT.le, le_rfl⟩) hB' hK' hinit.symm hmech
  have htail := M.concrete_terminal_tail_of_terminal_balance hL hT hρ hν hγ hB₀ hPot hVp I U P
    hUc hUs hPc hps (W T) hPW (Z T) (hZW T ⟨hT.le, le_rfl⟩) hs ha hB' hK' hsmall
    hEinit heq (by simpa only [edp079P4_physical_trace_energy] using hterm.le)
  refine ⟨htail, ?_⟩
  apply (edp079P5_viscous_strong_iff_energy_equality_and_terminal_tail
    hL hT hρ hν hγ family a hPot hVp hs ha hB' hK' M hEinit).2
  exact ⟨heq, htail⟩

#print axioms edp079Galerkin_concrete_recovery_of_dual_limits

/-- The virial bounds construct a common refinement on which both uniform
terminal dissipation control H3 and strong viscous recovery H2 hold. -/
theorem edp079Galerkin_concrete_H2_H3_refined
    {L T ρ ν γ ε κ c B K : ℝ} (hL : 0 < L) (hT : 0 < T)
    (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ) (hB₀ : 0 ≤ B)
    (a : ∀ n, EDP079GalerkinTrajectory n)
    {Pot Vprime : ℝ → ℝ} (hPot : ∀ y, HasDerivAt Pot (-Vprime y) y)
    (hVp : Continuous Vprime)
    (hs : ∀ n t, t ∈ Set.Icc (0 : ℝ) T → ∀ i : Fin n,
      edp079GalerkinTrajectoryModeResidual
        ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily (a n)
        ρ ν γ ε κ c Vprime t i = 0)
    (ha : ∀ n, Continuous (a n).dAcceleration)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXX ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily
          (a n) t x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily
          (a n) t x) ^ 2) ≤ K)
    (hsmall : 4 * |c| * L * B * edp079VirialA2Constant < ε)
    {u₀ p₀ w₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit (edp079ConcreteBiharmonicSpectralFamily hL) a hL
      ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (H : EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime u₀ u₁ u p w v q)
    (I : EDP079P5PreparedData (edp079ConcreteBiharmonicSpectralFamily hL) a u₀ p₀ w₀ u₁) :
    ∃ r : ℕ → ℕ, StrictMono r ∧
      (∀ η > 0, ∃ δ > 0, ∀ j t, 0 ≤ t → t ≤ T → T - t < δ →
        (∫ τ in t..T, ∫ x in (0 : ℝ)..L,
          (edp079GalerkinFieldXT
            ((edp079ConcreteBiharmonicSpectralFamily hL).finite (s (r j))).toGalerkinFamily
            (a (s (r j))) τ x) ^ 2) < η) ∧
      Tendsto (fun j => (edp079P4_velocityX_mem (edp079ConcreteBiharmonicSpectralFamily hL)
        a T (s (r j))).toLp (edp079P4VelocityXField (edp079ConcreteBiharmonicSpectralFamily hL)
          a (s (r j)))) atTop (nhds q) := by
  let family := edp079ConcreteBiharmonicSpectralFamily hL
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  let : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩
  obtain ⟨Bf, _, hf⟩ :=
    edp079Galerkin_accelerationGradientForce_uniform_L2 family a hL hT.le hρ hν hγ
      hPot hVp hs ha hB hK hsmall
  obtain ⟨Bv, _, hv⟩ :=
    edp079Galerkin_velocityGradientForce_uniform_L2 family a hL hT.le ρ K hK
  choose f hfbound using hf
  choose vel hvbound using hv
  obtain ⟨r₁, F, hr₁, hF⟩ := edp079P4_weak_subsequence
    (fun j => (f (s j)).toLp _) (R := √Bf) (fun j => by
      have h := Real.sqrt_le_sqrt (hfbound (s j))
      simpa only [Real.sqrt_sq (norm_nonneg _)] using h)
  obtain ⟨r₂, D, hr₂, hD⟩ := edp079P4_weak_subsequence
    (fun j => (vel (s (r₁ j))).toLp _) (R := √Bv) (fun j => by
      have h := Real.sqrt_le_sqrt (hvbound (s (r₁ j)))
      simpa only [Real.sqrt_sq (norm_nonneg _)] using h)
  let r := r₁ ∘ r₂
  have hr : StrictMono r := hr₁.comp hr₂
  have hF' : ∀ z, Tendsto (fun j => ⟪(f (s (r j))).toLp _, z⟫_ℝ) atTop (𝓝 ⟪F, z⟫_ℝ) :=
    fun z => (hF z).comp hr₂.tendsto_atTop
  have hD' : ∀ z, Tendsto (fun j => ⟪(vel (s (r j))).toLp _, z⟫_ℝ) atTop (𝓝 ⟪D, z⟫_ℝ) :=
    hD
  have hweak : ∀ (η : EDP079P4TimeTest T), η.eta 0 = 0 →
      ∀ z : edp079H1GradientCompletion hL,
        ⟪F, (edp079_gradient_time_test_memLp hL η.eta η.hc z).toLp _⟫_ℝ =
          -⟪D, (edp079_gradient_time_test_memLp hL η.eta' η.hdc z).toLp _⟫_ℝ := by
    intro η hη z
    exact edp079Galerkin_gradientForce_weak_time_derivative hL hT.le family a ρ ha (s ∘ r)
      (fun j => f (s (r j))) (fun j => vel (s (r j))) F D hF' hD' η hη z
  have h := edp079Galerkin_concrete_recovery_of_dual_limits hL hT hρ hν hγ hB₀ a hPot hVp
    hs ha hB hK hsmall (M.restrict_subsequence hr) H I vel F D hD' hweak
  exact ⟨r, hr, h⟩

#print axioms edp079Galerkin_concrete_H2_H3_refined

/-- The weak energy balance has exactly the strongly prepared initial
energy, without an additional dual-limit or initial-trace hypothesis. -/
theorem edp079Galerkin_virial_prepared_weak_energy
    {L T ρ ν γ ε κ c B K : ℝ} (hL : 0 < L) (hT : 0 < T)
    (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ) (hB₀ : 0 ≤ B)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hVp : Continuous Vprime)
    (hs : ∀ n t, t ∈ Set.Icc (0 : ℝ) T → ∀ i : Fin n,
      edp079GalerkinTrajectoryModeResidual (family.finite n).toGalerkinFamily (a n)
        ρ ν γ ε κ c Vprime t i = 0)
    (ha : ∀ n, Continuous (a n).dAcceleration)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXX (family.finite n).toGalerkinFamily (a n) t x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (family.finite n).toGalerkinFamily (a n) t x) ^ 2) ≤ K)
    (hsmall : 4 * |c| * L * B * edp079VirialA2Constant < ε)
    {u₀ p₀ w₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit family a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (H : EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime u₀ u₁ u p w v q)
    (I : EDP079P5PreparedData family a u₀ p₀ w₀ u₁)
    (η : EDP079P5EnergyTest T) :
    edp079P5Energy (edp079P3SpacetimeMeasure T L) (fun z => -η.eta' z.1)
        ρ ε c P u p w v +
      edp079P5DissipationWork (edp079P3SpacetimeMeasure T L)
        (fun z => η.eta z.1) ν γ κ p v q =
      η.eta 0 * edp079ExactTotalEnergy L ρ ε c P u₀ p₀ w₀ u₁ := by
  obtain ⟨r, k, U, W, Z, hr, hk, hU, hZ, hZW, hps, he⟩ :=
    edp079Galerkin_virial_full_weak_energy_refined hL hT hρ hν hγ hB₀ family a
      hP hVp hs ha hB hK hsmall M H I
  obtain ⟨hp, hw, hz⟩ := edp079P4_prepared_clamped_trace_initial hT M I W Z hZ hZW hps
  have hPc : Continuous P := continuous_iff_continuousAt.2 fun y => (hP y).continuousAt
  have hinit := edp079P4_prepared_initial_trace_energy (ε := ε) (c := c) hL hρ hPc
    (fun n => hB n 0 ⟨le_rfl, hT.le⟩) I U W Z hU hp hw hz
  rw [← hinit]
  exact he η

#print axioms edp079Galerkin_virial_prepared_weak_energy

/-- Viscous dissipation is recovered strongly on every strict subinterval
of the existence interval, on the original modal subsequence. -/
theorem edp079Galerkin_virial_local_viscous_recovery
    {L T T' ρ ν γ ε κ c B K : ℝ} (hL : 0 < L) (hT : 0 < T) (hT' : T' < T)
    (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ) (hB₀ : 0 ≤ B)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hVp : Continuous Vprime)
    (hs : ∀ n t, t ∈ Set.Icc (0 : ℝ) T → ∀ i : Fin n,
      edp079GalerkinTrajectoryModeResidual (family.finite n).toGalerkinFamily (a n)
        ρ ν γ ε κ c Vprime t i = 0)
    (ha : ∀ n, Continuous (a n).dAcceleration)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXX (family.finite n).toGalerkinFamily (a n) t x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (family.finite n).toGalerkinFamily (a n) t x) ^ 2) ≤ K)
    (hsmall : 4 * |c| * L * B * edp079VirialA2Constant < ε)
    {u₀ p₀ w₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit family a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (H : EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime u₀ u₁ u p w v q)
    (I : EDP079P5PreparedData family a u₀ p₀ w₀ u₁) :
    Tendsto (fun j => ∫ z in Prod.fst ⁻¹' Set.Icc (0 : ℝ) T',
      (edp079P4VelocityXField family a (s j) z - q z) ^ 2
        ∂edp079P3SpacetimeMeasure T L) atTop (𝓝 0) := by
  have hPc : Continuous P := continuous_iff_continuousAt.2 fun y => (hP y).continuousAt
  apply edp079P5_local_viscous_error_of_energy_equality hL hT.le hT' hρ hν hγ
    family a hP hVp hs ha (by simpa only [edp079P3CurvatureField] using hB)
    (by simpa only [edp079P4VelocityField] using hK) M
    ((edp079P5_prepared_initial_energy_tendsto family a hL ρ ε c hPc I).comp M.indices.tendsto_atTop)
  exact edp079Galerkin_virial_prepared_weak_energy hL hT hρ hν hγ hB₀ family a
    hP hVp hs ha hB hK hsmall M H I _

#print axioms edp079Galerkin_virial_local_viscous_recovery

/-- For the virial Galerkin limit, global viscous recovery is equivalent
to uniform exclusion of terminal dissipation concentration. -/
theorem edp079Galerkin_virial_viscous_recovery_iff_terminal_tail
    {L T ρ ν γ ε κ c B K : ℝ} (hL : 0 < L) (hT : 0 < T)
    (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ) (hB₀ : 0 ≤ B)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hVp : Continuous Vprime)
    (hs : ∀ n t, t ∈ Set.Icc (0 : ℝ) T → ∀ i : Fin n,
      edp079GalerkinTrajectoryModeResidual (family.finite n).toGalerkinFamily (a n)
        ρ ν γ ε κ c Vprime t i = 0)
    (ha : ∀ n, Continuous (a n).dAcceleration)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXX (family.finite n).toGalerkinFamily (a n) t x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (family.finite n).toGalerkinFamily (a n) t x) ^ 2) ≤ K)
    (hsmall : 4 * |c| * L * B * edp079VirialA2Constant < ε)
    {u₀ p₀ w₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit family a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (H : EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime u₀ u₁ u p w v q)
    (I : EDP079P5PreparedData family a u₀ p₀ w₀ u₁) :
    Tendsto (fun j => (edp079P4_velocityX_mem family a T (s j)).toLp
      (edp079P4VelocityXField family a (s j))) atTop (𝓝 q) ↔
    ∀ η > 0, ∃ δ > 0, ∀ j t,
      0 ≤ t → t ≤ T → T - t < δ →
      (∫ τ in t..T, ∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXT
          (family.finite (s j)).toGalerkinFamily (a (s j)) τ x) ^ 2) < η := by
  apply edp079P5_velocityX_strong_iff_full_terminal_tail_of_local_error hL.le hT family a s q
  intro t ht
  exact edp079Galerkin_virial_local_viscous_recovery hL hT ht hρ hν hγ hB₀
    family a hP hVp hs ha hB hK hsmall M H I

#print axioms edp079Galerkin_virial_viscous_recovery_iff_terminal_tail

/-- The weak solution and spectral realization obtained from the finite
Galerkin equations admit one common extraction with exact energy balance,
strong viscous recovery and uniform exclusion of terminal dissipation. -/
theorem edp079Galerkin_concrete_spectral_H2_H3_of_virial
    {L T ρ ν γ ε κ c B K : ℝ} (hL : 0 < L) (hT : 0 < T)
    (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ)
    (a : ∀ n, EDP079GalerkinTrajectory n)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hVp : Continuous Vprime)
    (hs : ∀ n t, t ∈ Set.Icc (0 : ℝ) T → ∀ i : Fin n,
      edp079GalerkinTrajectoryModeResidual
        ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily (a n)
        ρ ν γ ε κ c Vprime t i = 0)
    (ha : ∀ n, Continuous (a n).dAcceleration)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXX ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily
          (a n) t x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily
          (a n) t x) ^ 2) ≤ K)
    (hsmall : 4 * |c| * L * B * edp079VirialA2Constant < ε)
    {u₀ p₀ w₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    (I : EDP079P5PreparedData (edp079ConcreteBiharmonicSpectralFamily hL) a u₀ p₀ w₀ u₁) :
    ∃ (s : ℕ → ℕ) (u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)),
      EDP079P4ModalLimit (edp079ConcreteBiharmonicSpectralFamily hL) a hL
        ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q ∧
      EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime u₀ u₁ u p w v q ∧
      EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
        T ρ ν γ ε κ c Vprime P u₀ u₁
        (edp079ExactTotalEnergy L ρ ε c P u₀ p₀ w₀ u₁) u p w v q ∧
      (∀ η : EDP079P5EnergyTest T,
        edp079P5Energy (edp079P3SpacetimeMeasure T L) (fun z => -η.eta' z.1)
            ρ ε c P u p w v +
          edp079P5DissipationWork (edp079P3SpacetimeMeasure T L)
            (fun z => η.eta z.1) ν γ κ p v q =
          η.eta 0 * edp079ExactTotalEnergy L ρ ε c P u₀ p₀ w₀ u₁) ∧
      (∀ η > 0, ∃ δ > 0, ∀ j t, 0 ≤ t → t ≤ T → T - t < δ →
        (∫ τ in t..T, ∫ x in (0 : ℝ)..L,
          (edp079GalerkinFieldXT
            ((edp079ConcreteBiharmonicSpectralFamily hL).finite (s j)).toGalerkinFamily
            (a (s j)) τ x) ^ 2) < η) ∧
      Tendsto (fun j => (edp079P4_velocityX_mem (edp079ConcreteBiharmonicSpectralFamily hL)
        a T (s j)).toLp (edp079P4VelocityXField (edp079ConcreteBiharmonicSpectralFamily hL)
          a (s j))) atTop (nhds q) ∧
      Tendsto (fun j => (edp079P4_velocity_mem (edp079ConcreteBiharmonicSpectralFamily hL)
        a T (s j)).toLp (edp079P4VelocityField (edp079ConcreteBiharmonicSpectralFamily hL)
          a (s j))) atTop (nhds v) ∧
      Tendsto (fun j => edp079GalerkinEnergy
        ((edp079ConcreteBiharmonicSpectralFamily hL).finite (s j)).toGalerkinFamily
        (a (s j)) ρ ε c P T) atTop
        (nhds (edp079P5_balance_energy
          (edp079ExactTotalEnergy L ρ ε c P u₀ p₀ w₀ u₁) ν γ κ p v q T)) := by
  let F := edp079ConcreteBiharmonicSpectralFamily hL
  have hB₀ : 0 ≤ B := (intervalIntegral.integral_nonneg hL.le
    (fun x _ => sq_nonneg (edp079GalerkinFieldXX
      (F.finite 0).toGalerkinFamily (a 0) 0 x))).trans (hB 0 0 ⟨le_rfl, hT.le⟩)
  have hB' : ∀ n t, t ∈ Set.Icc 0 T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField F a n (t,x) ^ 2) ≤ B := by
    simpa only [edp079P3CurvatureField] using hB
  have hK' : ∀ n t, t ∈ Set.Icc 0 T →
      (∫ x in (0 : ℝ)..L, edp079P4VelocityField F a n (t,x) ^ 2) ≤ K := by
    simpa only [edp079P4VelocityField] using hK
  obtain ⟨s,u,p,w,v,q,M,H,S⟩ :=
    edp079_spectral_realization_of_virial_smallness_on_interval F a hL hT.le hρ hν hγ
      hP hVp hs ha hB' hK' hsmall I (edp079P9_spatialDensity hL)
  obtain ⟨r, hr, htail, hstrong⟩ :=
    edp079Galerkin_concrete_H2_H3_refined hL hT hρ hν hγ hB₀ a hP hVp hs ha
      hB hK hsmall M H I
  have M' := M.restrict_subsequence hr
  have hbalance := fun η => edp079Galerkin_virial_prepared_weak_energy hL hT hρ hν hγ
    hB₀ F a hP hVp hs ha hB hK hsmall M' H I η
  have hvelocity := edp079P5_velocity_strong_of_velocityX_strong hL.le F a
    (s ∘ r) v q M'.velocity hstrong
  have hPc : Continuous P := continuous_iff_continuousAt.2 fun y => (hP y).continuousAt
  have hinit := (edp079P5_prepared_initial_energy_tendsto F a hL ρ ε c hPc I).comp
    M'.indices.tendsto_atTop
  let η : EDP079P5EnergyTest T :=
    edp079P5EnergyTestOfWeight (fun _ => 1) continuous_const (fun _ _ => zero_le_one)
  have hint := edp079P5_interior_energy_of_energy_equality hL hT.le hρ hν hγ
    F a hP hVp hs ha hB' hK' M' hinit (hbalance η)
  have hend := (edp079P5_endpoint_energy_iff_uniform_terminal_dissipation
    hL hT hν hγ F a (s ∘ r) hP hVp hs ha hB' hK'
    (edp079P5_balance_energy (edp079ExactTotalEnergy L ρ ε c P u₀ p₀ w₀ u₁)
      ν γ κ p v q) hint
    (edp079P5_balance_energy_terminal_trace hT.le
      (edp079ExactTotalEnergy L ρ ε c P u₀ p₀ w₀ u₁) ν γ κ p v q)).2 htail
  exact ⟨s ∘ r, u, p, w, v, q, M', H, S, hbalance, htail, hstrong, hvelocity, hend⟩

#print axioms edp079Galerkin_concrete_spectral_H2_H3_of_virial

/-- Prepared finite phases construct a Galerkin family and a spectral weak
solution with H2, H3 and the full energy identity on the same extraction. -/
theorem edp079Galerkin_prepared_spectral_H2_H3
    {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {ρ ν γ ε κ c E₀ : ℝ} (hρ : 0 < ρ) (hν : 0 < ν)
    (hγ : 0 ≤ γ) (hε : 0 < ε) (hc : 0 ≤ c)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hPnonneg : ∀ y, 0 ≤ P y) (hVp : ContDiff ℝ 1 Vprime)
    (Xinit : ∀ n, EDP079GalerkinPhase n)
    (hInitial : ∀ n, edp079GalerkinPhaseEnergy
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
      (∀ n t, t ∈ Set.Icc (0 : ℝ) T → ∀ i : Fin n,
        edp079GalerkinTrajectoryModeResidual
          ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily (a n)
          ρ ν γ ε κ c Vprime t i = 0) ∧
      EDP079P4ModalLimit (edp079ConcreteBiharmonicSpectralFamily hL) a hL
        ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q ∧
      EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime u₀ u₁ u p w v q ∧
      EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
        T ρ ν γ ε κ c Vprime P u₀ u₁
        (edp079ExactTotalEnergy L ρ ε c P u₀ p₀ w₀ u₁) u p w v q ∧
      (∀ η : EDP079P5EnergyTest T,
        edp079P5Energy (edp079P3SpacetimeMeasure T L) (fun z => -η.eta' z.1)
            ρ ε c P u p w v +
          edp079P5DissipationWork (edp079P3SpacetimeMeasure T L)
            (fun z => η.eta z.1) ν γ κ p v q =
          η.eta 0 * edp079ExactTotalEnergy L ρ ε c P u₀ p₀ w₀ u₁) ∧
      (∀ η > 0, ∃ δ > 0, ∀ j t, 0 ≤ t → t ≤ T → T - t < δ →
        (∫ τ in t..T, ∫ x in (0 : ℝ)..L,
          (edp079GalerkinFieldXT
            ((edp079ConcreteBiharmonicSpectralFamily hL).finite (s j)).toGalerkinFamily
            (a (s j)) τ x) ^ 2) < η) ∧
      Tendsto (fun j => (edp079P4_velocityX_mem (edp079ConcreteBiharmonicSpectralFamily hL)
        a T (s j)).toLp (edp079P4VelocityXField (edp079ConcreteBiharmonicSpectralFamily hL)
          a (s j))) atTop (nhds q) ∧
      Tendsto (fun j => (edp079P4_velocity_mem (edp079ConcreteBiharmonicSpectralFamily hL)
        a T (s j)).toLp (edp079P4VelocityField (edp079ConcreteBiharmonicSpectralFamily hL)
          a (s j))) atTop (nhds v) ∧
      Tendsto (fun j => edp079GalerkinEnergy
        ((edp079ConcreteBiharmonicSpectralFamily hL).finite (s j)).toGalerkinFamily
        (a (s j)) ρ ε c P T) atTop
        (nhds (edp079P5_balance_energy
          (edp079ExactTotalEnergy L ρ ε c P u₀ p₀ w₀ u₁) ν γ κ p v q T)) := by
  let F := edp079ConcreteBiharmonicSpectralFamily hL
  obtain ⟨a, ha⟩ := edp079P9_finite_time_trajectory_family hL hT.le ρ ν γ ε κ c
    P Vprime hρ hε hc hν.le hγ hP hPnonneg hVp Xinit
  have hInitEnergy (n : ℕ) :
      edp079GalerkinEnergy (F.finite n).toGalerkinFamily (a n) ρ ε c P 0 ≤ E₀ := by
    have h := (ha n).2.2.2 0 ⟨le_rfl, hT.le⟩
    simp only [mul_zero, Real.exp_zero, mul_one] at h
    exact h.trans (hInitial n)
  have hPc : Continuous P :=
    (show Differentiable ℝ P from fun y => (hP y).differentiableAt).continuous
  have hE₀ : 0 ≤ E₀ := by
    have hcoercive := (edp079GalerkinEnergy_coercive_fields hL.le
      (F.finite 0).toEDP079IntervalIndependentGalerkinFamily
      (a 0) ρ ε c E₀ P hρ hε hc hPc hPnonneg 0 (hInitEnergy 0)).1
    have hnonneg : 0 ≤ (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (F.finite 0).toGalerkinFamily (a 0) 0 x) ^ 2) :=
      intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)
    have hmul := mul_nonneg (hnonneg.trans hcoercive) hρ.le
    rw [div_mul_cancel₀ _ (ne_of_gt hρ)] at hmul
    linarith
  have hd (n : ℕ) : (a n).d 0 = (Xinit n).1 := congrArg Prod.fst (ha n).1
  have hv (n : ℕ) : (a n).dVelocity 0 = (Xinit n).2 := congrArg Prod.snd (ha n).1
  have hdata : EDP079P5PreparedData F a u₀ p₀ w₀ u₁ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [edp079P3DisplacementField, edp079GalerkinField, hd] using hU
    · simpa only [edp079P3SlopeField, edp079GalerkinFieldX, hd] using hP₀
    · simpa only [edp079P3CurvatureField, edp079GalerkinFieldXX, hd] using hW
    · simpa only [edp079P4VelocityField, edp079GalerkinFieldT, hv] using hV
  have hrate : 0 ≤ |κ| * L / Real.sqrt (ρ * ε) := by positivity
  let Ebound := E₀ * Real.exp ((|κ| * L / Real.sqrt (ρ * ε)) * T)
  have henergy (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
      edp079GalerkinEnergy (F.finite n).toGalerkinFamily (a n) ρ ε c P t ≤ Ebound := by
    calc
      _ ≤ edp079GalerkinPhaseEnergy (F.finite n).toEDP079IntervalIndependentGalerkinFamily
          ρ ε c P (Xinit n) * Real.exp ((|κ| * L / Real.sqrt (ρ * ε)) * t) :=
        (ha n).2.2.2 t ht
      _ ≤ E₀ * Real.exp ((|κ| * L / Real.sqrt (ρ * ε)) * t) :=
        mul_le_mul_of_nonneg_right (hInitial n) (Real.exp_pos _).le
      _ ≤ Ebound := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ht.2 hrate)) hE₀
  have hbounds (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :=
    edp079GalerkinEnergy_coercive_fields hL.le
      (F.finite n).toEDP079IntervalIndependentGalerkinFamily
      (a n) ρ ε c Ebound P hρ hε hc hPc hPnonneg t (henergy n t ht)
  have hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXX (F.finite n).toGalerkinFamily (a n) t x) ^ 2) ≤
          2 * Ebound / ε := by
    intro n t ht
    simpa only [edp079P3CurvatureField] using (hbounds n t ht).2
  have hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (F.finite n).toGalerkinFamily (a n) t x) ^ 2) ≤
          2 * Ebound / ρ := by
    intro n t ht
    simpa only [edp079P4VelocityField] using (hbounds n t ht).1
  obtain ⟨s,u,p,w,v,q,M,H,S,hbalance,htail,hstrong,hvelocity,hend⟩ :=
    edp079Galerkin_concrete_spectral_H2_H3_of_virial hL hT hρ hν hγ a hP hVp.continuous
      (fun n => (ha n).2.2.1) (fun n => (ha n).2.1) hB hK hsmall hdata
  exact ⟨a,s,u,p,w,v,q,fun n => (ha n).2.2.1,M,H,S,hbalance,htail,hstrong,hvelocity,hend⟩

#print axioms edp079Galerkin_prepared_spectral_H2_H3

/-- A completed energy datum satisfying explicit virial smallness yields a
Galerkin spectral realization with exact balance and both H2 and H3. -/
theorem edp079Galerkin_energy_datum_spectral_H2_H3
    {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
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
      (∀ n t, t ∈ Set.Icc (0 : ℝ) T → ∀ i : Fin n,
        edp079GalerkinTrajectoryModeResidual
          ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily (a n)
          ρ ν γ ε κ c Vprime t i = 0) ∧
      EDP079P4ModalLimit (edp079ConcreteBiharmonicSpectralFamily hL) a hL
        ρ ν γ ε κ c Vprime (edp079H02CurvatureCompletionToValueLp hL z) v₀ s u p w v q ∧
      EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime
        (edp079H02CurvatureCompletionToValueLp hL z) v₀ u p w v q ∧
      EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
        T ρ ν γ ε κ c Vprime P (edp079H02CurvatureCompletionToValueLp hL z) v₀
        (edp079ExactTotalEnergy L ρ ε c P (edp079H02CurvatureCompletionToValueLp hL z)
          (edp079H02CurvatureCompletionToSlopeLp hL z) (z : Lp ℝ 2 (edp079P4SpaceMeasure L))
          v₀) u p w v q ∧
      (∀ η : EDP079P5EnergyTest T,
        edp079P5Energy (edp079P3SpacetimeMeasure T L) (fun x => -η.eta' x.1)
            ρ ε c P u p w v +
          edp079P5DissipationWork (edp079P3SpacetimeMeasure T L)
            (fun x => η.eta x.1) ν γ κ p v q =
          η.eta 0 * edp079ExactTotalEnergy L ρ ε c P
            (edp079H02CurvatureCompletionToValueLp hL z)
            (edp079H02CurvatureCompletionToSlopeLp hL z)
            (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) v₀) ∧
      (∀ η > 0, ∃ δ > 0, ∀ j t, 0 ≤ t → t ≤ T → T - t < δ →
        (∫ τ in t..T, ∫ x in (0 : ℝ)..L,
          (edp079GalerkinFieldXT
            ((edp079ConcreteBiharmonicSpectralFamily hL).finite (s j)).toGalerkinFamily
            (a (s j)) τ x) ^ 2) < η) ∧
      Tendsto (fun j => (edp079P4_velocityX_mem (edp079ConcreteBiharmonicSpectralFamily hL)
        a T (s j)).toLp (edp079P4VelocityXField (edp079ConcreteBiharmonicSpectralFamily hL)
          a (s j))) atTop (nhds q) ∧
      Tendsto (fun j => (edp079P4_velocity_mem (edp079ConcreteBiharmonicSpectralFamily hL)
        a T (s j)).toLp (edp079P4VelocityField (edp079ConcreteBiharmonicSpectralFamily hL)
          a (s j))) atTop (nhds v) ∧
      Tendsto (fun j => edp079GalerkinEnergy
        ((edp079ConcreteBiharmonicSpectralFamily hL).finite (s j)).toGalerkinFamily
        (a (s j)) ρ ε c P T) atTop
        (nhds (edp079P5_balance_energy
          (edp079ExactTotalEnergy L ρ ε c P (edp079H02CurvatureCompletionToValueLp hL z)
            (edp079H02CurvatureCompletionToSlopeLp hL z)
            (z : Lp ℝ 2 (edp079P4SpaceMeasure L)) v₀) ν γ κ p v q T)) := by
  obtain ⟨E₀, X, hInit, hsmall', hU, hP₀, hW, hV⟩ :=
    edp079P9_energy_prepared_with_exact_smallness hL hT.le hρ hν hγ hε hc
      hP hPnonneg hVp z v₀ hsmall
  exact edp079Galerkin_prepared_spectral_H2_H3 hL hT hρ hν hγ hε hc
    hP hPnonneg hVp X hInit hsmall' hU hP₀ hW hV

#print axioms edp079Galerkin_energy_datum_spectral_H2_H3

/-- Parseval transfers the exact physical energy balance to the modal
series, without introducing another Galerkin extraction. -/
theorem edp079P7_spectral_energy_equality_of_physical_balance
    {L T ρ ν γ ε κ c E₀ : ℝ} {hL : 0 < L}
    {F : EDP079SpectralEigenGalerkinFamily L}
    {a : ∀ n, EDP079GalerkinTrajectory n}
    {P Vprime : ℝ → ℝ} {u₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (η : EDP079P5EnergyTest T)
    (hE : edp079P5Energy (edp079P3SpacetimeMeasure T L) (fun z => -η.eta' z.1)
        ρ ε c P u p w v +
      edp079P5DissipationWork (edp079P3SpacetimeMeasure T L)
        (fun z => η.eta z.1) ν γ κ p v q = η.eta 0 * E₀) :
    ρ / 2 * (∫ t, -η.eta' t * ∑' k, edp079P7Coeff F v k t ^ 2
        ∂edp079P4SpaceMeasure T) +
      ε / 2 * (∫ t, -η.eta' t * ∑' k, F.eigenvalue k * edp079P7Coeff F u k t ^ 2
        ∂edp079P4SpaceMeasure T) +
      c / 2 * edp079P5Pair (edp079P3SpacetimeMeasure T L)
        (fun z => -η.eta' z.1) (fun z => p z ^ 2 * w z ^ 2) +
      edp079P5Pair (edp079P3SpacetimeMeasure T L)
        (fun z => -η.eta' z.1) (fun z => P (u z)) +
      (ν * (∫ t, η.eta t * ∑' i, edp079P7ViscousCoeff F q i t ^ 2
          ∂edp079P4SpaceMeasure T) +
        γ * (∫ t, η.eta t * ∑' k, edp079P7Coeff F v k t ^ 2
          ∂edp079P4SpaceMeasure T) +
        κ * edp079P5Pair (edp079P3SpacetimeMeasure T L)
          (fun z => η.eta z.1) (fun z => p z * v z)) = η.eta 0 * E₀ := by
  have hp := edp079P7_energy_parseval F a M
  have hq := edp079P7_viscous_parseval F a M
  have e₁ : edp079P5Pair (edp079P3SpacetimeMeasure T L) (fun z => -η.eta' z.1)
      (fun z => v z ^ 2) =
      ∫ t, -η.eta' t * ∑' k, edp079P7Coeff F v k t ^ 2 ∂edp079P4SpaceMeasure T := by
    have he := edp079P4_time_weight_pair η.hdc.neg (Lp.memLp v).integrable_sq
    simp only [Pi.neg_apply] at he
    rw [edp079P5Pair, he]
    apply integral_congr_ae
    filter_upwards [hp] with t ht
    simp only [ht.1.tsum_eq]
  have e₂ : edp079P5Pair (edp079P3SpacetimeMeasure T L) (fun z => -η.eta' z.1)
      (fun z => w z ^ 2) =
      ∫ t, -η.eta' t * ∑' k, F.eigenvalue k * edp079P7Coeff F u k t ^ 2
        ∂edp079P4SpaceMeasure T := by
    have he := edp079P4_time_weight_pair η.hdc.neg (Lp.memLp w).integrable_sq
    simp only [Pi.neg_apply] at he
    rw [edp079P5Pair, he]
    apply integral_congr_ae
    filter_upwards [hp] with t ht
    simp only [ht.2.tsum_eq]
  have e₃ : edp079P5Pair (edp079P3SpacetimeMeasure T L) (fun z => η.eta z.1)
      (fun z => q z ^ 2) =
      ∫ t, η.eta t * ∑' i, edp079P7ViscousCoeff F q i t ^ 2
        ∂edp079P4SpaceMeasure T := by
    rw [edp079P5Pair, edp079P4_time_weight_pair η.hc (Lp.memLp q).integrable_sq]
    apply integral_congr_ae
    filter_upwards [hq] with t ht
    rw [ht.tsum_eq]
  have e₄ : edp079P5Pair (edp079P3SpacetimeMeasure T L) (fun z => η.eta z.1)
      (fun z => v z ^ 2) =
      ∫ t, η.eta t * ∑' k, edp079P7Coeff F v k t ^ 2
        ∂edp079P4SpaceMeasure T := by
    rw [edp079P5Pair, edp079P4_time_weight_pair η.hc (Lp.memLp v).integrable_sq]
    apply integral_congr_ae
    filter_upwards [hp] with t ht
    rw [ht.1.tsum_eq]
  unfold edp079P5Energy edp079P5DissipationWork at hE
  rwa [e₁, e₂, e₃, e₄] at hE

#print axioms edp079P7_spectral_energy_equality_of_physical_balance

end EDP079

module

public import MCDS.EDP079TangentResolventP10
public import MCDS.EDP079GalerkinDualProjectionP9
public import MCDS.EDP079DistributionalSobolevP9

@[expose] public section

open Filter InnerProductSpace MeasureTheory Topology
open scoped BoundedContinuousFunction InnerProductSpace

namespace EDP079

set_option synthInstance.maxHeartbeats 200000
set_option maxSynthPendingDepth 4

local instance (L : ℝ) (hL : 0 < L) :
    CompleteSpace (edp079H02CurvatureCompletion hL) :=
  edp079H02_curvatureCompletion_complete hL

/-- Slope and its weak derivative, equipped with the product graph norm. -/
noncomputable def edp079CompletedSlopeGraphMap {L : ℝ} (hL : 0 < L) :
    edp079H02CurvatureCompletion hL →L[ℝ] (edp079P9SpatialLp L × edp079P9SpatialLp L) :=
  (edp079H02CurvatureCompletionToSlopeLp hL).prod
    (edp079H02CurvatureCompletion hL).subtypeL

/-- The slope graph is a subspace of the zero-trace first-order Sobolev graph;
it need not contain every zero-trace first-order function. -/
noncomputable def edp079CompletedClampedSlopeGraph {L : ℝ} (hL : 0 < L) :
    Submodule ℝ (edp079P9SpatialLp L × edp079P9SpatialLp L) :=
  (edp079CompletedSlopeGraphMap hL).toLinearMap.range

noncomputable def edp079CompletedSlopeToClampedGraph {L : ℝ} (hL : 0 < L) :
    edp079H02CurvatureCompletion hL →L[ℝ] edp079CompletedClampedSlopeGraph hL :=
  (edp079CompletedSlopeGraphMap hL).codRestrict _ (fun z => ⟨z, rfl⟩)

theorem edp079_completed_slope_graph_weak_clamped {L : ℝ} (hL : 0 < L)
    (z : edp079H02CurvatureCompletion hL) :
    ∃ hder : EDP079DistributionalDerivative
        (edp079CompletedSlopeGraphMap hL z).1 (edp079CompletedSlopeGraphMap hL z).2,
      (edp079P9DistributionalRepresentative hL _ _ hder) 0 = 0 ∧
      (edp079P9DistributionalRepresentative hL _ _ hder) L = 0 := by
  have htriplet : edp079P9SobolevTripletMap hL z ∈ EDP079SobolevH02 hL := ⟨z, rfl⟩
  obtain ⟨_, hder, _, _, hzero, hend⟩ :=
    (edp079P9_sobolevH02_iff_distributional_clamped hL _).1 htriplet
  exact ⟨hder, hzero, hend⟩

/-- The slope embedding is compact: bounded curvature gives uniformly
bounded one-half-Hölder slope representatives on the clamped interval. -/
theorem edp079H02_curvatureCompletionToSlopeLp_compact {L : ℝ} (hL : 0 < L) :
    IsCompactOperator (edp079H02CurvatureCompletionToSlopeLp hL).toLinearMap := by
  let : CompactSpace (Set.Icc (0 : ℝ) L) := isCompact_iff_compactSpace.1 isCompact_Icc
  choose u v hu₀ hv₀ hvBound hvMod huMod hprimitive hvaluePrimitive using
    (fun z : edp079H02CurvatureCompletion hL =>
      edp079H02_curvatureCompletion_representatives_have_moduli hL z)
  let approximation : edp079H02CurvatureCompletion hL → (Set.Icc (0 : ℝ) L →ᵇ ℝ) :=
    fun z => BoundedContinuousFunction.mkOfCompact (v z)
  let A := approximation '' Metric.closedBall (0 : edp079H02CurvatureCompletion hL) 1
  have hnorm (z : edp079H02CurvatureCompletion hL)
      (hz : z ∈ Metric.closedBall 0 1) : ‖z‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hRange (f : Set.Icc (0 : ℝ) L →ᵇ ℝ) (x : Set.Icc (0 : ℝ) L)
      (hf : f ∈ A) : f x ∈ Set.Icc (-Real.sqrt L) (Real.sqrt L) := by
    obtain ⟨z, hz, rfl⟩ := hf
    have h := (hvBound z x).trans
      (by simpa using mul_le_mul_of_nonneg_right (hnorm z hz) (Real.sqrt_nonneg L))
    exact abs_le.mp h
  have hEquicontinuous :
      Equicontinuous ((↑) : A → Set.Icc (0 : ℝ) L → ℝ) := by
    intro x₀
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε ^ 2, sq_pos_of_pos hε, ?_⟩
    intro x hx f
    obtain ⟨z, hz, hf⟩ := f.property
    have hdist : dist x x₀ < ε ^ 2 := hx
    have hnormz := hnorm z hz
    have hmod : |v z x - v z x₀| ≤ Real.sqrt (dist x x₀) := by
      rcases le_total x.1 x₀.1 with hle | hle
      · have hd : dist x x₀ = x₀.1 - x.1 := by
          change dist (x : ℝ) (x₀ : ℝ) = _
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]
          ring
        have h := hvMod z x x₀ hle
        have hb := mul_le_mul_of_nonneg_right hnormz (Real.sqrt_nonneg (x₀.1 - x.1))
        rw [hd]
        calc
          |v z x - v z x₀| = |v z x₀ - v z x| := abs_sub_comm _ _
          _ ≤ ‖z‖ * Real.sqrt (x₀.1 - x.1) := h
          _ ≤ Real.sqrt (x₀.1 - x.1) := by simpa using hb
      · have hd : dist x x₀ = x.1 - x₀.1 := by
          change dist (x : ℝ) (x₀ : ℝ) = _
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
        have h := hvMod z x₀ x hle
        have hb := mul_le_mul_of_nonneg_right hnormz (Real.sqrt_nonneg (x.1 - x₀.1))
        rw [hd]
        exact h.trans (by simpa using hb)
    have hsqrt : Real.sqrt (dist x x₀) < ε := (Real.sqrt_lt' hε).2 hdist
    rw [← hf]
    change |v z x₀ - v z x| < ε
    exact lt_of_le_of_lt (by simpa [abs_sub_comm] using hmod) hsqrt
  have hcompact : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli
      (Set.Icc (-Real.sqrt L) (Real.sqrt L)) isCompact_Icc A hRange hEquicontinuous
  let projection : ContinuousMap ℝ (Set.Icc (0 : ℝ) L) :=
    ⟨Set.projIcc 0 L hL.le, continuous_projIcc⟩
  let toLpMap : (ℝ →ᵇ ℝ) →L[ℝ] edp079P9SpatialLp L :=
    BoundedContinuousFunction.toLp (E := ℝ) (2 : ENNReal) (edp079P4SpaceMeasure L) ℝ
  let convert : (Set.Icc (0 : ℝ) L →ᵇ ℝ) → edp079P9SpatialLp L :=
    fun f => toLpMap (f.compContinuous projection)
  have hconvert : Continuous convert :=
    toLpMap.continuous.comp (BoundedContinuousFunction.lipschitz_compContinuous projection).continuous
  have hrep (z : edp079H02CurvatureCompletion hL) :
      edp079H02CurvatureCompletionToSlopeLp hL z = convert (approximation z) := by
    obtain ⟨u', v', _, hslope, hprim', _⟩ :=
      edp079H02_curvatureCompletionToSlopeLp_has_representative hL z
    have hv : v z = v' := by
      ext x
      rw [hprimitive z x, hprim' x]
    change edp079H02CurvatureCompletionToSlopeLp hL z =
      edp079H02ContinuousMapToValueLp hL (v z)
    rw [hv]
    exact hslope
  apply (isCompactOperator_iff_image_closedBall_subset_compact
    (edp079H02CurvatureCompletionToSlopeLp hL).toLinearMap zero_lt_one).2
  refine ⟨convert '' closure A, hcompact.image hconvert, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨approximation z, subset_closure ⟨z, hz, rfl⟩, (hrep z).symm⟩

theorem edp079_completed_value_slope_skew {L : ℝ} (hL : 0 < L)
    (z y : edp079H02CurvatureCompletion hL) :
    ⟪edp079H02CurvatureCompletionToSlopeLp hL z,
      edp079H02CurvatureCompletionToValueLp hL y⟫_ℝ =
    -⟪edp079H02CurvatureCompletionToValueLp hL z,
      edp079H02CurvatureCompletionToSlopeLp hL y⟫_ℝ := by
  have hdense : DenseRange (edp079H02CurvatureCoreIntoCompletion hL) := by
    change DenseRange (Set.inclusion
      (show (edp079H02CurvatureCore hL : Set (edp079P9SpatialLp L)) ⊆
        closure (edp079H02CurvatureCore hL : Set (edp079P9SpatialLp L)) from
          subset_closure))
    rw [denseRange_inclusion_iff]
  have hclosed : IsClosed {y : edp079H02CurvatureCompletion hL |
      ⟪edp079H02CurvatureCompletionToSlopeLp hL z,
        edp079H02CurvatureCompletionToValueLp hL y⟫_ℝ =
      -⟪edp079H02CurvatureCompletionToValueLp hL z,
        edp079H02CurvatureCompletionToSlopeLp hL y⟫_ℝ} :=
    isClosed_eq (continuous_const.inner (edp079H02CurvatureCompletionToValueLp hL).continuous)
      ((continuous_const.inner (edp079H02CurvatureCompletionToSlopeLp hL).continuous).neg)
  refine hdense.induction_on y hclosed ?_
  intro v
  obtain ⟨φ, hφ⟩ := (edp079H02_curvatureCore_mem_iff hL v).1 v.property
  have hv : v = ⟨edp079H02CurvatureLp hL φ,
      Submodule.subset_span ⟨φ, rfl⟩⟩ := Subtype.ext hφ.symm
  rw [hv, edp079H02_regular_curvatureCompletionToValueLp,
    edp079H02_regular_curvatureCompletionToSlopeLp]
  exact edp079H02_value_slope_inner_weak_derivative hL z φ

theorem edp079_completed_transport_diagonal_zero {L : ℝ} (hL : 0 < L)
    (z : edp079H02CurvatureCompletion hL) :
    ⟪edp079H02CurvatureCompletionToSlopeLp hL z,
      edp079H02CurvatureCompletionToValueLp hL z⟫_ℝ = 0 := by
  have h := edp079_completed_value_slope_skew hL z z
  have hcomm := real_inner_comm (edp079H02CurvatureCompletionToSlopeLp hL z)
    (edp079H02CurvatureCompletionToValueLp hL z)
  linarith

noncomputable def edp079CompletedTransportForm {L : ℝ} (hL : 0 < L) (κ : ℝ) :
    edp079H02CurvatureCompletion hL →L[ℝ]
      edp079H02CurvatureCompletion hL →L[ℝ] ℝ :=
  κ • (innerSL ℝ (E := edp079H02CurvatureCompletion hL)).comp
    ((edp079H02CurvatureCompletionToValueLp hL).adjoint.comp
      (edp079H02CurvatureCompletionToSlopeLp hL))

theorem edp079_completed_transport_form_apply {L : ℝ} (hL : 0 < L) (κ : ℝ)
    (z y : edp079H02CurvatureCompletion hL) :
    edp079CompletedTransportForm hL κ z y =
      κ * ⟪edp079H02CurvatureCompletionToSlopeLp hL z,
        edp079H02CurvatureCompletionToValueLp hL y⟫_ℝ := by
  change κ * ⟪(edp079H02CurvatureCompletionToValueLp hL).adjoint
    (edp079H02CurvatureCompletionToSlopeLp hL z), y⟫_ℝ = _
  rw [ContinuousLinearMap.adjoint_inner_left]

noncomputable def edp079TransportTangentForm {L : ℝ} (hL : 0 < L)
    (ε c κ : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L)) :
    edp079H02CurvatureCompletion hL →L[ℝ]
      edp079H02CurvatureCompletion hL →L[ℝ] ℝ :=
  edp079CompletedTangentForm hL ε c p w + edp079CompletedTransportForm hL κ

/-- Real constant transport is skew, so it leaves coercivity unchanged,
independently of the magnitude of the transport coefficient. -/
theorem edp079_transport_tangent_coercive {L : ℝ} (hL : 0 < L)
    (ε c P κ : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε) :
    IsCoercive (edp079TransportTangentForm hL ε c κ p w) := by
  refine ⟨ε - 3 * c * P ^ 2, sub_pos.mpr hsmall, ?_⟩
  intro z
  have ht : edp079CompletedTransportForm hL κ z z = 0 := by
    rw [edp079_completed_transport_form_apply,
      edp079_completed_transport_diagonal_zero, mul_zero]
  change (ε - 3 * c * P ^ 2) * ‖z‖ * ‖z‖ ≤
    edp079CompletedTangentForm hL ε c p w z z +
      edp079CompletedTransportForm hL κ z z
  rw [ht, add_zero]
  exact edp079_completed_tangent_form_lower_bound hL ε c P p w hc hp z

noncomputable def edp079TransportTangentResolvent {L : ℝ} (hL : 0 < L)
    (ε c P κ : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε) :
    edp079P9SpatialLp L →L[ℝ] edp079P9SpatialLp L :=
  edp079CoerciveSpatialResolvent hL
    (edp079TransportTangentForm hL ε c κ p w)
    (edp079_transport_tangent_coercive hL ε c P κ p w hc hp hsmall)

theorem edp079_transport_tangent_resolvent_compact {L : ℝ} (hL : 0 < L)
    (ε c P κ : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε) :
    IsCompactOperator
      (edp079TransportTangentResolvent hL ε c P κ p w hc hp hsmall).toLinearMap :=
  edp079_coercive_spatial_resolvent_compact hL _ _

theorem edp079_transport_tangent_resolvent_bound {L : ℝ} (hL : 0 < L)
    (ε c P κ : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε)
    (f : edp079P9SpatialLp L) :
    ‖edp079TransportTangentResolvent hL ε c P κ p w hc hp hsmall f‖ ≤
      ‖edp079H02CurvatureCompletionToValueLp hL‖ ^ 2 * ‖f‖ /
        (ε - 3 * c * P ^ 2) := by
  apply edp079_coercive_spatial_resolvent_bound hL _ _ _ (sub_pos.mpr hsmall) _ f
  intro z
  have ht : edp079CompletedTransportForm hL κ z z = 0 := by
    rw [edp079_completed_transport_form_apply,
      edp079_completed_transport_diagonal_zero, mul_zero]
  change _ ≤ edp079CompletedTangentForm hL ε c p w z z +
    edp079CompletedTransportForm hL κ z z
  rw [ht, add_zero]
  exact edp079_completed_tangent_form_lower_bound hL ε c P p w hc hp z

/-- The Lax--Milgram solution before the compact displacement embedding. -/
noncomputable def edp079CoerciveSolutionLift {L : ℝ} (hL : 0 < L)
    (B : edp079H02CurvatureCompletion hL →L[ℝ]
      edp079H02CurvatureCompletion hL →L[ℝ] ℝ)
    (hB : IsCoercive B) :
    edp079P9SpatialLp L →L[ℝ] edp079H02CurvatureCompletion hL :=
  hB.continuousLinearEquivOfBilin.symm.toContinuousLinearMap.comp
    (edp079H02CurvatureCompletionToValueLp hL).adjoint

theorem edp079_coercive_solution_lift_energy {L : ℝ} (hL : 0 < L)
    (B : edp079H02CurvatureCompletion hL →L[ℝ]
      edp079H02CurvatureCompletion hL →L[ℝ] ℝ)
    (hB : IsCoercive B) (α : ℝ) (hco : ∀ z, α * ‖z‖ * ‖z‖ ≤ B z z)
    (f : edp079P9SpatialLp L) :
    α * ‖edp079CoerciveSolutionLift hL B hB f‖ ^ 2 ≤
      ‖f‖ * ‖edp079CoerciveSpatialResolvent hL B hB f‖ := by
  have heq := edp079_coercive_spatial_resolvent_equation hL B hB f
    (edp079CoerciveSolutionLift hL B hB f)
  have h := (hco (edp079CoerciveSolutionLift hL B hB f)).trans
    (heq.le.trans (real_inner_le_norm f
      (edp079H02CurvatureCompletionToValueLp hL
        (edp079CoerciveSolutionLift hL B hB f))))
  change α * ‖edp079CoerciveSolutionLift hL B hB f‖ ^ 2 ≤
    ‖f‖ * ‖edp079H02CurvatureCompletionToValueLp hL
      (edp079CoerciveSolutionLift hL B hB f)‖
  nlinarith

theorem edp079_coercive_solution_lift_compact {L : ℝ} (hL : 0 < L)
    (B : edp079H02CurvatureCompletion hL →L[ℝ]
      edp079H02CurvatureCompletion hL →L[ℝ] ℝ)
    (hB : IsCoercive B) :
    IsCompactOperator (edp079CoerciveSolutionLift hL B hB).toLinearMap := by
  obtain ⟨α, hα, hco⟩ := hB
  let T := edp079CoerciveSolutionLift hL B ⟨α, hα, hco⟩
  let R := edp079CoerciveSpatialResolvent hL B ⟨α, hα, hco⟩
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap zero_lt_one]
  apply (isCompact_iff_isSeqCompact).2
  intro y hy
  have hapx (n : ℕ) :
      ∃ f : edp079P9SpatialLp L, ‖f‖ ≤ 1 ∧
        dist (T f) (y n) < 1 / ((n : ℝ) + 1) := by
    obtain ⟨u, hu, hdist⟩ :=
      (Metric.mem_closure_iff.1 (hy n)) (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨f, hf, rfl⟩ := hu
    refine ⟨f, ?_, ?_⟩
    · simpa [Metric.mem_closedBall, dist_eq_norm] using hf
    · simpa [dist_comm] using hdist
  let fseq : ℕ → edp079P9SpatialLp L := fun n => Classical.choose (hapx n)
  have hf (n : ℕ) : ‖fseq n‖ ≤ 1 := (Classical.choose_spec (hapx n)).1
  have hnear (n : ℕ) : dist (T (fseq n)) (y n) < 1 / ((n : ℝ) + 1) :=
    (Classical.choose_spec (hapx n)).2
  have hRcompact : IsCompact (closure (R '' Metric.closedBall 0 1)) :=
    (edp079_coercive_spatial_resolvent_compact hL B
      ⟨α, hα, hco⟩).isCompact_closure_image_closedBall 1
  obtain ⟨r, hrmem, subseq, hsub, hr⟩ :=
    (isCompact_iff_isSeqCompact.mp hRcompact) (x := fun n => R (fseq n)) (fun n =>
      subset_closure ⟨fseq n, by simpa [Metric.mem_closedBall, dist_eq_norm] using hf n, rfl⟩)
  have hRcauchy : CauchySeq (fun n => R (fseq (subseq n))) := hr.cauchySeq
  have hTcauchy : CauchySeq (fun n => T (fseq (subseq n))) := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hRcauchy)
      (α * δ ^ 2 / 3) (by positivity)
    refine ⟨N, ?_⟩
    intro n hn m hm
    have hdiff : ‖fseq (subseq n) - fseq (subseq m)‖ ≤ 2 := by
      calc
        _ ≤ ‖fseq (subseq n)‖ + ‖fseq (subseq m)‖ := norm_sub_le _ _
        _ ≤ 2 := by linarith [hf (subseq n), hf (subseq m)]
    have he := edp079_coercive_solution_lift_energy hL B ⟨α, hα, hco⟩ α hco
      (fseq (subseq n) - fseq (subseq m))
    change α * ‖T (fseq (subseq n) - fseq (subseq m))‖ ^ 2 ≤
      ‖fseq (subseq n) - fseq (subseq m)‖ *
        ‖R (fseq (subseq n) - fseq (subseq m))‖ at he
    rw [map_sub, map_sub, ← dist_eq_norm] at he
    have hd := hN n hn m hm
    rw [dist_eq_norm] at hd
    have hprod := mul_le_mul_of_nonneg_right hdiff
      (norm_nonneg (R (fseq (subseq n)) - R (fseq (subseq m))))
    have ht0 : 0 ≤ dist (T (fseq (subseq n))) (T (fseq (subseq m))) := dist_nonneg
    by_contra hnlt
    have hsq : δ ^ 2 ≤ dist (T (fseq (subseq n))) (T (fseq (subseq m))) ^ 2 :=
      pow_le_pow_left₀ hδ.le (le_of_not_gt hnlt) 2
    have hsq' := mul_le_mul_of_nonneg_left hsq hα.le
    nlinarith
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hTcauchy
  have hnearZero : Tendsto (fun n => dist (T (fseq (subseq n))) (y (subseq n)))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun n => dist_nonneg) ?_
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hsub.tendsto_atTop)
    exact fun n => (hnear (subseq n)).le
  have hyv : Tendsto (fun n => y (subseq n)) atTop (𝓝 v) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [Metric.tendsto_nhds.mp hv (δ / 2) (by linarith),
      Metric.tendsto_nhds.mp hnearZero (δ / 2) (by linarith)] with n hT hn
    calc
      dist (y (subseq n)) v ≤
          dist (y (subseq n)) (T (fseq (subseq n))) +
            dist (T (fseq (subseq n))) v := dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add (by simpa [dist_comm] using hn) hT
      _ = δ := by ring
  refine ⟨v, ?_, subseq, hsub, hyv⟩
  exact mem_closure_of_tendsto hv (Filter.Eventually.of_forall fun n =>
    ⟨fseq (subseq n), by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hf (subseq n), rfl⟩)

/-- `κ ∂ₓ K⁻¹` is defined through the form-domain lift, not by
applying the unbounded derivative to an arbitrary spatial `L²` vector. -/
noncomputable def edp079TransportAfterCoerciveResolvent {L : ℝ} (hL : 0 < L)
    (B : edp079H02CurvatureCompletion hL →L[ℝ]
      edp079H02CurvatureCompletion hL →L[ℝ] ℝ)
    (hB : IsCoercive B) (κ : ℝ) :
    edp079P9SpatialLp L →L[ℝ] edp079P9SpatialLp L :=
  (κ • edp079H02CurvatureCompletionToSlopeLp hL).comp
    (edp079CoerciveSolutionLift hL B hB)

theorem edp079_transport_after_coercive_resolvent_compact {L : ℝ} (hL : 0 < L)
    (B : edp079H02CurvatureCompletion hL →L[ℝ]
      edp079H02CurvatureCompletion hL →L[ℝ] ℝ)
    (hB : IsCoercive B) (κ : ℝ) :
    IsCompactOperator (edp079TransportAfterCoerciveResolvent hL B hB κ).toLinearMap := by
  exact (edp079_coercive_solution_lift_compact hL B hB).clm_comp
    (κ • edp079H02CurvatureCompletionToSlopeLp hL)

/-- Weak extension of `K⁻¹ κ∂ₓ` to spatial `L²`, using the
distributional derivative `⟨κ∂ₓ f, y⟩ = -κ⟨f, yₓ⟩`. -/
noncomputable def edp079CoerciveResolventAfterDualTransport {L : ℝ} (hL : 0 < L)
    (B : edp079H02CurvatureCompletion hL →L[ℝ]
      edp079H02CurvatureCompletion hL →L[ℝ] ℝ)
    (hB : IsCoercive B) (κ : ℝ) :
    edp079P9SpatialLp L →L[ℝ] edp079P9SpatialLp L :=
  (-κ) • (edp079H02CurvatureCompletionToValueLp hL).comp
    (hB.continuousLinearEquivOfBilin.symm.toContinuousLinearMap.comp
      (edp079H02CurvatureCompletionToSlopeLp hL).adjoint)

theorem edp079_coercive_resolvent_after_dual_transport_compact
    {L : ℝ} (hL : 0 < L)
    (B : edp079H02CurvatureCompletion hL →L[ℝ]
      edp079H02CurvatureCompletion hL →L[ℝ] ℝ)
    (hB : IsCoercive B) (κ : ℝ) :
    IsCompactOperator
      (edp079CoerciveResolventAfterDualTransport hL B hB κ).toLinearMap := by
  have h := (edp079H02_curvatureCompletionToValueLp_compact hL).comp_clm
    (hB.continuousLinearEquivOfBilin.symm.toContinuousLinearMap.comp
      (edp079H02CurvatureCompletionToSlopeLp hL).adjoint)
  exact h.smul (-κ)

theorem edp079_transport_after_coercive_resolvent_bound {L : ℝ} (hL : 0 < L)
    (B : edp079H02CurvatureCompletion hL →L[ℝ]
      edp079H02CurvatureCompletion hL →L[ℝ] ℝ)
    (hB : IsCoercive B) (α : ℝ) (hα : 0 < α)
    (hco : ∀ z, α * ‖z‖ * ‖z‖ ≤ B z z) (κ : ℝ) (f : edp079P9SpatialLp L) :
    ‖edp079TransportAfterCoerciveResolvent hL B hB κ f‖ ≤
      |κ| * L * (‖edp079H02CurvatureCompletionToValueLp hL‖ * ‖f‖ / α) := by
  have hs := edp079H02_curvatureCompletionToSlopeLp_norm_bound hL
    (edp079CoerciveSolutionLift hL B hB f)
  have hz := edp079_coercive_spatial_solution_bound hL B hB α hα hco f
  change ‖κ • edp079H02CurvatureCompletionToSlopeLp hL
    (edp079CoerciveSolutionLift hL B hB f)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs]
  simpa only [mul_assoc] using
    (mul_le_mul_of_nonneg_left hs (abs_nonneg κ)).trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hz hL.le) (abs_nonneg κ))

theorem edp079_coercive_solution_lift_equation {L : ℝ} (hL : 0 < L)
    (B : edp079H02CurvatureCompletion hL →L[ℝ]
      edp079H02CurvatureCompletion hL →L[ℝ] ℝ)
    (hB : IsCoercive B) (f : edp079P9SpatialLp L)
    (y : edp079H02CurvatureCompletion hL) :
    B (edp079CoerciveSolutionLift hL B hB f) y =
      ⟪f, edp079H02CurvatureCompletionToValueLp hL y⟫_ℝ :=
  edp079_coercive_spatial_resolvent_equation hL B hB f y

theorem edp079_transport_lift_factorization {L : ℝ} (hL : 0 < L)
    (ε c P κ : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε)
    (f : edp079P9SpatialLp L) :
    let B₀ := edp079CompletedTangentForm hL ε c p w
    let Bκ := edp079TransportTangentForm hL ε c κ p w
    let h₀ := edp079_completed_tangent_form_coercive hL ε c P p w hc hp hsmall
    let hκ := edp079_transport_tangent_coercive hL ε c P κ p w hc hp hsmall
    let A₀ := edp079CoerciveSolutionLift hL B₀ h₀
    let Aκ := edp079CoerciveSolutionLift hL Bκ hκ
    Aκ (f + κ • edp079H02CurvatureCompletionToSlopeLp hL (A₀ f)) = A₀ f ∧
      A₀ (f - κ • edp079H02CurvatureCompletionToSlopeLp hL (Aκ f)) = Aκ f := by
  dsimp only
  let B₀ := edp079CompletedTangentForm hL ε c p w
  let Bκ := edp079TransportTangentForm hL ε c κ p w
  let h₀ := edp079_completed_tangent_form_coercive hL ε c P p w hc hp hsmall
  let hκ := edp079_transport_tangent_coercive hL ε c P κ p w hc hp hsmall
  let A₀ := edp079CoerciveSolutionLift hL B₀ h₀
  let Aκ := edp079CoerciveSolutionLift hL Bκ hκ
  let S := edp079H02CurvatureCompletionToSlopeLp hL
  let J := edp079H02CurvatureCompletionToValueLp hL
  change Aκ (f + κ • S (A₀ f)) = A₀ f ∧ A₀ (f - κ • S (Aκ f)) = Aκ f
  constructor
  · apply hκ.continuousLinearEquivOfBilin.injective
    apply ext_inner_right ℝ
    intro y
    rw [hκ.continuousLinearEquivOfBilin_apply, hκ.continuousLinearEquivOfBilin_apply]
    have h1 := edp079_coercive_solution_lift_equation hL Bκ hκ (f + κ • S (A₀ f)) y
    have h0 := edp079_coercive_solution_lift_equation hL B₀ h₀ f y
    change Bκ (Aκ (f + κ • S (A₀ f))) y = ⟪f + κ • S (A₀ f), J y⟫_ℝ at h1
    change B₀ (A₀ f) y = ⟪f, J y⟫_ℝ at h0
    change Bκ (Aκ (f + κ • S (A₀ f))) y = Bκ (A₀ f) y
    rw [h1]
    change ⟪f + κ • S (A₀ f), J y⟫_ℝ =
      B₀ (A₀ f) y + edp079CompletedTransportForm hL κ (A₀ f) y
    rw [h0, edp079_completed_transport_form_apply]
    simp [J, S, inner_add_left, real_inner_smul_left]
  · apply h₀.continuousLinearEquivOfBilin.injective
    apply ext_inner_right ℝ
    intro y
    rw [h₀.continuousLinearEquivOfBilin_apply, h₀.continuousLinearEquivOfBilin_apply]
    have h0 := edp079_coercive_solution_lift_equation hL B₀ h₀ (f - κ • S (Aκ f)) y
    have h1 := edp079_coercive_solution_lift_equation hL Bκ hκ f y
    change B₀ (A₀ (f - κ • S (Aκ f))) y = ⟪f - κ • S (Aκ f), J y⟫_ℝ at h0
    change Bκ (Aκ f) y = ⟪f, J y⟫_ℝ at h1
    change B₀ (A₀ (f - κ • S (Aκ f))) y = B₀ (Aκ f) y
    rw [h0]
    change B₀ (Aκ f) y + edp079CompletedTransportForm hL κ (Aκ f) y =
      ⟪f, J y⟫_ℝ at h1
    rw [edp079_completed_transport_form_apply] at h1
    simp only [inner_sub_left, real_inner_smul_left]
    linarith

/-- Both inverse identities and the perturbed resolvent formula hold for
every real transport coefficient, because the transport form is skew. -/
theorem edp079_transport_resolvent_factorization {L : ℝ} (hL : 0 < L)
    (ε c P κ : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε)
    (f : edp079P9SpatialLp L) :
    let B₀ := edp079CompletedTangentForm hL ε c p w
    let Bκ := edp079TransportTangentForm hL ε c κ p w
    let h₀ := edp079_completed_tangent_form_coercive hL ε c P p w hc hp hsmall
    let hκ := edp079_transport_tangent_coercive hL ε c P κ p w hc hp hsmall
    let T₀ := edp079TransportAfterCoerciveResolvent hL B₀ h₀ κ
    let Tκ := edp079TransportAfterCoerciveResolvent hL Bκ hκ κ
    (f + T₀ f) - Tκ (f + T₀ f) = f ∧
      (f - Tκ f) + T₀ (f - Tκ f) = f ∧
      edp079TransportTangentResolvent hL ε c P κ p w hc hp hsmall f =
        edp079TangentSpatialResolvent hL ε c P p w hc hp hsmall (f - Tκ f) := by
  dsimp only
  let B₀ := edp079CompletedTangentForm hL ε c p w
  let Bκ := edp079TransportTangentForm hL ε c κ p w
  let h₀ := edp079_completed_tangent_form_coercive hL ε c P p w hc hp hsmall
  let hκ := edp079_transport_tangent_coercive hL ε c P κ p w hc hp hsmall
  let A₀ := edp079CoerciveSolutionLift hL B₀ h₀
  let Aκ := edp079CoerciveSolutionLift hL Bκ hκ
  let S := edp079H02CurvatureCompletionToSlopeLp hL
  let J := edp079H02CurvatureCompletionToValueLp hL
  let T₀ := edp079TransportAfterCoerciveResolvent hL B₀ h₀ κ
  let Tκ := edp079TransportAfterCoerciveResolvent hL Bκ hκ κ
  have h := edp079_transport_lift_factorization hL ε c P κ p w hc hp hsmall f
  change Aκ (f + κ • S (A₀ f)) = A₀ f ∧
    A₀ (f - κ • S (Aκ f)) = Aκ f at h
  have hT₀ : T₀ f = κ • S (A₀ f) := rfl
  have hTκ : Tκ f = κ • S (Aκ f) := rfl
  have hleft : Tκ (f + T₀ f) = T₀ f := by
    change κ • S (Aκ (f + T₀ f)) = κ • S (A₀ f)
    rw [hT₀, h.1]
  have hright : T₀ (f - Tκ f) = Tκ f := by
    change κ • S (A₀ (f - Tκ f)) = κ • S (Aκ f)
    rw [hTκ, h.2]
  change (f + T₀ f) - Tκ (f + T₀ f) = f ∧
    (f - Tκ f) + T₀ (f - Tκ f) = f ∧
    J (Aκ f) = J (A₀ (f - Tκ f))
  rw [hleft, hright]
  refine ⟨add_sub_cancel_right _ _, sub_add_cancel _ _, ?_⟩
  rw [hTκ, h.2]

noncomputable def edp079SlopeEnergyForm {L : ℝ} (hL : 0 < L) :
    edp079H02CurvatureCompletion hL →L[ℝ]
      edp079H02CurvatureCompletion hL →L[ℝ] ℝ :=
  (edp079H02CurvatureCompletionToSlopeLp hL).toSesqForm.comp
    (edp079H02CurvatureCompletionToSlopeLp hL)

noncomputable def edp079ValueEnergyForm {L : ℝ} (hL : 0 < L) :
    edp079H02CurvatureCompletion hL →L[ℝ]
      edp079H02CurvatureCompletion hL →L[ℝ] ℝ :=
  (edp079H02CurvatureCompletionToValueLp hL).toSesqForm.comp
    (edp079H02CurvatureCompletionToValueLp hL)

/-- Weak quadratic pencil for real `λ`, with gradient viscosity
`ν∫uₓvₓ`, drag and inertia. -/
noncomputable def edp079TransportPencilForm {L : ℝ} (hL : 0 < L)
    (ε c κ ρ γ ν s : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L)) :
    edp079H02CurvatureCompletion hL →L[ℝ]
      edp079H02CurvatureCompletion hL →L[ℝ] ℝ :=
  edp079TransportTangentForm hL ε c κ p w +
    (s * ν) • edp079SlopeEnergyForm hL +
    (s * γ + s ^ 2 * ρ) • edp079ValueEnergyForm hL

theorem edp079_transport_pencil_coercive {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ γ ν s : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε)
    (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hs : 0 ≤ s) :
    IsCoercive (edp079TransportPencilForm hL ε c κ ρ γ ν s p w) := by
  refine ⟨ε - 3 * c * P ^ 2, sub_pos.mpr hsmall, ?_⟩
  intro z
  have hbase := edp079_completed_tangent_form_lower_bound hL ε c P p w hc hp z
  have ht := edp079_completed_transport_diagonal_zero hL z
  change (ε - 3 * c * P ^ 2) * ‖z‖ * ‖z‖ ≤
    edp079CompletedTangentForm hL ε c p w z z +
      edp079CompletedTransportForm hL κ z z +
      (s * ν) * ⟪edp079H02CurvatureCompletionToSlopeLp hL z,
        edp079H02CurvatureCompletionToSlopeLp hL z⟫_ℝ +
      (s * γ + s ^ 2 * ρ) * ⟪edp079H02CurvatureCompletionToValueLp hL z,
        edp079H02CurvatureCompletionToValueLp hL z⟫_ℝ
  rw [edp079_completed_transport_form_apply, ht, mul_zero, add_zero]
  simp only [real_inner_self_eq_norm_sq]
  have h₁ : 0 ≤ (s * ν) * ‖edp079H02CurvatureCompletionToSlopeLp hL z‖ ^ 2 := by
    positivity
  have h₂ : 0 ≤ (s * γ + s ^ 2 * ρ) *
      ‖edp079H02CurvatureCompletionToValueLp hL z‖ ^ 2 := by positivity
  linarith

theorem edp079_transport_pencil_compact_resolvent {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ γ ν s : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε)
    (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hs : 0 ≤ s) :
    IsCompactOperator (edp079CoerciveSpatialResolvent hL
      (edp079TransportPencilForm hL ε c κ ρ γ ν s p w)
      (edp079_transport_pencil_coercive hL ε c P κ ρ γ ν s p w
        hc hp hsmall hρ hγ hν hs)).toLinearMap :=
  edp079_coercive_spatial_resolvent_compact hL _ _

theorem edp079_transport_pencil_no_nonnegative_real_mode {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ γ ν s : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε)
    (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hs : 0 ≤ s)
    (z : edp079H02CurvatureCompletion hL)
    (hz : ∀ y, edp079TransportPencilForm hL ε c κ ρ γ ν s p w z y = 0) :
    z = 0 := by
  obtain ⟨α, hα, hco⟩ :=
    edp079_transport_pencil_coercive hL ε c P κ ρ γ ν s p w
      hc hp hsmall hρ hγ hν hs
  have h := hco z
  rw [hz z] at h
  have hn : ‖z‖ = 0 := by
    by_contra hn
    have hpos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
    have : 0 < α * ‖z‖ * ‖z‖ := mul_pos (mul_pos hα hpos) hpos
    linarith
  exact norm_eq_zero.mp hn

/-- Graph of the first-order tangent dynamics on the curvature--velocity
phase space. The velocity must have a form-domain lift, and acceleration
is defined through the weak balance with gradient viscosity. -/
def edp079TransportPhaseGraph {L : ℝ} (hL : 0 < L)
    (ε c κ ρ γ ν : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L)) :
    Set ((edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) ×
      (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L)) :=
  {pq | ∃ v : edp079H02CurvatureCompletion hL,
    pq.1.2 = edp079H02CurvatureCompletionToValueLp hL v ∧
    pq.2.1 = v ∧
    ∀ y : edp079H02CurvatureCompletion hL,
      ρ * ⟪pq.2.2, edp079H02CurvatureCompletionToValueLp hL y⟫_ℝ =
        -(edp079TransportTangentForm hL ε c κ p w pq.1.1 y +
          ν * ⟪edp079H02CurvatureCompletionToSlopeLp hL v,
            edp079H02CurvatureCompletionToSlopeLp hL y⟫_ℝ +
          γ * ⟪pq.1.2, edp079H02CurvatureCompletionToValueLp hL y⟫_ℝ)}

theorem edp079_transport_phase_graph_single_valued {L : ℝ} (hL : 0 < L)
    (ε c κ ρ γ ν : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hρ : ρ ≠ 0)
    {x q₁ q₂ : edp079H02CurvatureCompletion hL × edp079P9SpatialLp L}
    (h₁ : (x, q₁) ∈ edp079TransportPhaseGraph hL ε c κ ρ γ ν p w)
    (h₂ : (x, q₂) ∈ edp079TransportPhaseGraph hL ε c κ ρ γ ν p w) :
    q₁ = q₂ := by
  obtain ⟨v₁, hv₁, hq₁, hf₁⟩ := h₁
  obtain ⟨v₂, hv₂, hq₂, hf₂⟩ := h₂
  have hv : v₁ = v₂ :=
    (edp079H02_curvatureCompletionToValueLp_injective hL) (hv₁.symm.trans hv₂)
  have hfst : q₁.1 = q₂.1 := hq₁.trans (hv.trans hq₂.symm)
  rw [← hv] at hf₂
  have hrange (y : edp079H02CurvatureCompletion hL) :
      ⟪q₁.2 - q₂.2, edp079H02CurvatureCompletionToValueLp hL y⟫_ℝ = 0 := by
    have h := (hf₁ y).trans (hf₂ y).symm
    rw [inner_sub_left]
    apply sub_eq_zero.mpr
    exact mul_left_cancel₀ hρ h
  have hcont : Continuous (fun y : edp079P9SpatialLp L => ⟪q₁.2 - q₂.2, y⟫_ℝ) :=
    continuous_inner.comp (continuous_const.prodMk continuous_id)
  have hclosed : IsClosed {y : edp079P9SpatialLp L | ⟪q₁.2 - q₂.2, y⟫_ℝ = 0} :=
    isClosed_eq hcont continuous_const
  have hall (y : edp079P9SpatialLp L) : ⟪q₁.2 - q₂.2, y⟫_ℝ = 0 :=
    (edp079H02_curvatureCompletionToValueLp_denseRange hL).induction_on y hclosed hrange
  have hsnd : q₁.2 = q₂.2 :=
    sub_eq_zero.mp (inner_self_eq_zero.mp (hall (q₁.2 - q₂.2)))
  exact Prod.ext hfst hsnd

/-- Explicit bounded solution map for the phase equation `-A x = f`
at the real spectral parameter zero. -/
noncomputable def edp079TransportPhaseZeroInverse {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ γ ν : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε) :
    (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) →L[ℝ]
      (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) :=
  let J := edp079H02CurvatureCompletionToValueLp hL
  let S := edp079H02CurvatureCompletionToSlopeLp hL
  let fst := ContinuousLinearMap.fst ℝ (edp079H02CurvatureCompletion hL) (edp079P9SpatialLp L)
  let snd := ContinuousLinearMap.snd ℝ (edp079H02CurvatureCompletion hL) (edp079P9SpatialLp L)
  let hκ := edp079_transport_tangent_coercive hL ε c P κ p w hc hp hsmall
  let load := ρ • (J.adjoint.comp snd) + ν • ((S.adjoint.comp S).comp fst) +
    γ • ((J.adjoint.comp J).comp fst)
  (hκ.continuousLinearEquivOfBilin.symm.toContinuousLinearMap.comp load).prod
    (-(J.comp fst))

theorem edp079_transport_phase_zero_inverse_graph {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ γ ν : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε)
    (f : edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) :
    (edp079TransportPhaseZeroInverse hL ε c P κ ρ γ ν p w hc hp hsmall f, -f) ∈
      edp079TransportPhaseGraph hL ε c κ ρ γ ν p w := by
  let J := edp079H02CurvatureCompletionToValueLp hL
  let S := edp079H02CurvatureCompletionToSlopeLp hL
  let B := edp079TransportTangentForm hL ε c κ p w
  let hκ := edp079_transport_tangent_coercive hL ε c P κ p w hc hp hsmall
  let load := ρ • J.adjoint f.2 + ν • S.adjoint (S f.1) +
    γ • J.adjoint (J f.1)
  let z := hκ.continuousLinearEquivOfBilin.symm load
  change ((z, -J f.1), -f) ∈ edp079TransportPhaseGraph hL ε c κ ρ γ ν p w
  refine ⟨-f.1, ?_, ?_, ?_⟩
  · change -J f.1 = J (-f.1)
    rw [map_neg]
  · rfl
  · intro y
    change ρ * ⟪-f.2, J y⟫_ℝ =
      -(B z y + ν * ⟪S (-f.1), S y⟫_ℝ + γ * ⟪-J f.1, J y⟫_ℝ)
    have hform : B z y = ⟪load, y⟫_ℝ := by
      rw [← hκ.continuousLinearEquivOfBilin_apply]
      simp [z]
    rw [hform]
    have hJ₁ : ⟪J.adjoint f.2, y⟫_ℝ = ⟪f.2, J y⟫_ℝ :=
      J.adjoint_inner_left y f.2
    have hJ₂ : ⟪J.adjoint (J f.1), y⟫_ℝ = ⟪J f.1, J y⟫_ℝ :=
      J.adjoint_inner_left y (J f.1)
    have hS : ⟪S.adjoint (S f.1), y⟫_ℝ = ⟪S f.1, S y⟫_ℝ :=
      S.adjoint_inner_left y (S f.1)
    dsimp only [load]
    simp only [inner_add_left, real_inner_smul_left, map_neg, inner_neg_left]
    rw [hJ₁, hJ₂, hS]
    ring

theorem edp079_transport_phase_zero_inverse_unique {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ γ ν : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε)
    (f x : edp079H02CurvatureCompletion hL × edp079P9SpatialLp L)
    (hx : (x, -f) ∈ edp079TransportPhaseGraph hL ε c κ ρ γ ν p w) :
    x = edp079TransportPhaseZeroInverse hL ε c P κ ρ γ ν p w hc hp hsmall f := by
  let z := edp079TransportPhaseZeroInverse hL ε c P κ ρ γ ν p w hc hp hsmall f
  have hz : (z, -f) ∈ edp079TransportPhaseGraph hL ε c κ ρ γ ν p w :=
    edp079_transport_phase_zero_inverse_graph hL ε c P κ ρ γ ν p w hc hp hsmall f
  obtain ⟨v₁, hv₁, hq₁, hf₁⟩ := hx
  obtain ⟨v₂, hv₂, hq₂, hf₂⟩ := hz
  have hv : v₁ = v₂ := hq₁.symm.trans hq₂
  have hsecond : x.2 = z.2 := hv₁.trans (by rw [hv, ← hv₂])
  let hκ := edp079_transport_tangent_coercive hL ε c P κ p w hc hp hsmall
  have hfirst : x.1 = z.1 := by
    apply hκ.continuousLinearEquivOfBilin.injective
    apply ext_inner_right ℝ
    intro y
    rw [hκ.continuousLinearEquivOfBilin_apply, hκ.continuousLinearEquivOfBilin_apply]
    have h1 := hf₁ y
    have h2 := hf₂ y
    change ρ * ⟪(-f).2, edp079H02CurvatureCompletionToValueLp hL y⟫_ℝ =
      -(edp079TransportTangentForm hL ε c κ p w x.1 y +
        ν * ⟪edp079H02CurvatureCompletionToSlopeLp hL v₁,
          edp079H02CurvatureCompletionToSlopeLp hL y⟫_ℝ +
        γ * ⟪x.2, edp079H02CurvatureCompletionToValueLp hL y⟫_ℝ) at h1
    change ρ * ⟪(-f).2, edp079H02CurvatureCompletionToValueLp hL y⟫_ℝ =
      -(edp079TransportTangentForm hL ε c κ p w z.1 y +
        ν * ⟪edp079H02CurvatureCompletionToSlopeLp hL v₂,
          edp079H02CurvatureCompletionToSlopeLp hL y⟫_ℝ +
        γ * ⟪z.2, edp079H02CurvatureCompletionToValueLp hL y⟫_ℝ) at h2
    rw [hv, hsecond] at h1
    linarith
  exact Prod.ext hfirst hsecond

theorem edp079_compact_operator_prod
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : E →L[ℝ] F) (B : E →L[ℝ] G)
    (hA : IsCompactOperator A.toLinearMap) (hB : IsCompactOperator B.toLinearMap) :
    IsCompactOperator (A.prod B).toLinearMap := by
  obtain ⟨K, hK, hKA⟩ := hA.image_closedBall_subset_compact 1
  obtain ⟨Q, hQ, hQB⟩ := hB.image_closedBall_subset_compact 1
  apply (isCompactOperator_iff_image_closedBall_subset_compact
    (A.prod B).toLinearMap zero_lt_one).2
  refine ⟨K ×ˢ Q, hK.prod hQ, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨hKA ⟨x, hx, rfl⟩, hQB ⟨x, hx, rfl⟩⟩

/-- Compactness of the zero-phase inverse if gradient viscosity vanishes
or the slope embedding is compact. -/
theorem edp079_transport_phase_zero_inverse_compact_conditional
    {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ γ ν : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε)
    (hS : ν = 0 ∨
      IsCompactOperator (edp079H02CurvatureCompletionToSlopeLp hL).toLinearMap) :
    IsCompactOperator
      (edp079TransportPhaseZeroInverse hL ε c P κ ρ γ ν p w hc hp hsmall).toLinearMap := by
  let J := edp079H02CurvatureCompletionToValueLp hL
  let S := edp079H02CurvatureCompletionToSlopeLp hL
  let B := edp079TransportTangentForm hL ε c κ p w
  let hκ := edp079_transport_tangent_coercive hL ε c P κ p w hc hp hsmall
  let A := edp079CoerciveSolutionLift hL B hκ
  let I := hκ.continuousLinearEquivOfBilin.symm.toContinuousLinearMap
  let fst := ContinuousLinearMap.fst ℝ (edp079H02CurvatureCompletion hL) (edp079P9SpatialLp L)
  let snd := ContinuousLinearMap.snd ℝ (edp079H02CurvatureCompletion hL) (edp079P9SpatialLp L)
  let U := ρ • (A.comp snd) + ν • ((I.comp S.adjoint).comp (S.comp fst)) +
    γ • (A.comp (J.comp fst))
  let V := -(J.comp fst)
  have hA := edp079_coercive_solution_lift_compact hL B hκ
  have hU : IsCompactOperator U.toLinearMap := by
    have h₁ := (hA.comp_clm snd).smul ρ
    have h₂ : IsCompactOperator
        (ν • ((I.comp S.adjoint).comp (S.comp fst))).toLinearMap := by
      rcases hS with hzero | hcompact
      · rw [hzero]
        simp only [zero_smul, ContinuousLinearMap.toLinearMap_zero]
        exact isCompactOperator_zero
      · exact ((hcompact.comp_clm fst).clm_comp (I.comp S.adjoint)).smul ν
    have h₃ := (hA.comp_clm (J.comp fst)).smul γ
    exact (h₁.add h₂).add h₃
  have hV : IsCompactOperator V.toLinearMap :=
    ((edp079H02_curvatureCompletionToValueLp_compact hL).comp_clm fst).neg
  have heq : edp079TransportPhaseZeroInverse hL ε c P κ ρ γ ν p w hc hp hsmall =
      U.prod V := by
    apply ContinuousLinearMap.ext
    intro f
    apply Prod.ext
    · change I (ρ • J.adjoint f.2 + ν • S.adjoint (S f.1) +
        γ • J.adjoint (J f.1)) =
          ρ • I (J.adjoint f.2) + ν • I (S.adjoint (S f.1)) +
            γ • I (J.adjoint (J f.1))
      simp only [map_add, map_smul]
    · rfl
  rw [heq]
  exact edp079_compact_operator_prod U V hU hV

/-- Compactness at zero for every real gradient-viscosity coefficient. -/
theorem edp079_transport_phase_zero_inverse_compact
    {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ γ ν : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε) :
    IsCompactOperator
      (edp079TransportPhaseZeroInverse hL ε c P κ ρ γ ν p w hc hp hsmall).toLinearMap :=
  edp079_transport_phase_zero_inverse_compact_conditional
    hL ε c P κ ρ γ ν p w hc hp hsmall
    (Or.inr (edp079H02_curvatureCompletionToSlopeLp_compact hL))

theorem edp079_transport_phase_zero_inverse_compact_no_gradient_viscosity
    {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ γ : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε) :
    IsCompactOperator
      (edp079TransportPhaseZeroInverse hL ε c P κ ρ γ 0 p w hc hp hsmall).toLinearMap :=
  edp079_transport_phase_zero_inverse_compact_conditional
    hL ε c P κ ρ γ 0 p w hc hp hsmall (Or.inl rfl)

theorem edp079_unit_stationary_transport_resolvent
    (κ : ℝ) (f : edp079P9SpatialLp 1) :
    let hL : (0 : ℝ) < 1 := by norm_num
    let hc : (0 : ℝ) ≤ 1 := by norm_num
    let hs : 3 * (1 : ℝ) * 2 ^ 2 < 13 := by norm_num
    let B := edp079CompletedTangentForm hL 13 1
      edp079UnitStationarySlope edp079UnitStationaryCurvature
    let hB := edp079_completed_tangent_form_coercive hL 13 1 2
      edp079UnitStationarySlope edp079UnitStationaryCurvature
      hc edp079_unit_stationary_slope_norm_le hs
    IsCompactOperator (edp079TransportAfterCoerciveResolvent hL B hB κ).toLinearMap ∧
      IsCompactOperator (edp079TransportTangentResolvent hL 13 1 2 κ
        edp079UnitStationarySlope edp079UnitStationaryCurvature
        hc edp079_unit_stationary_slope_norm_le hs).toLinearMap ∧
      ‖edp079TransportTangentResolvent hL 13 1 2 κ
        edp079UnitStationarySlope edp079UnitStationaryCurvature
        hc edp079_unit_stationary_slope_norm_le hs f‖ ≤
          ‖edp079H02CurvatureCompletionToValueLp hL‖ ^ 2 * ‖f‖ := by
  dsimp only
  refine ⟨edp079_transport_after_coercive_resolvent_compact _ _ _ _, ?_, ?_⟩
  · exact edp079_transport_tangent_resolvent_compact _ _ _ _ _ _ _ _ _ _
  · have h := edp079_transport_tangent_resolvent_bound (L := 1) (by norm_num)
      13 1 2 κ edp079UnitStationarySlope edp079UnitStationaryCurvature
      (by norm_num) edp079_unit_stationary_slope_norm_le (by norm_num) f
    norm_num at h ⊢
    exact h

theorem edp079_unit_stationary_transport_factorization
    (κ : ℝ) (f : edp079P9SpatialLp 1) :
    let hL : (0 : ℝ) < 1 := by norm_num
    let hc : (0 : ℝ) ≤ 1 := by norm_num
    let hs : 3 * (1 : ℝ) * 2 ^ 2 < 13 := by norm_num
    let B₀ := edp079CompletedTangentForm hL 13 1
      edp079UnitStationarySlope edp079UnitStationaryCurvature
    let Bκ := edp079TransportTangentForm hL 13 1 κ
      edp079UnitStationarySlope edp079UnitStationaryCurvature
    let h₀ := edp079_completed_tangent_form_coercive hL 13 1 2
      edp079UnitStationarySlope edp079UnitStationaryCurvature
      hc edp079_unit_stationary_slope_norm_le hs
    let hκ := edp079_transport_tangent_coercive hL 13 1 2 κ
      edp079UnitStationarySlope edp079UnitStationaryCurvature
      hc edp079_unit_stationary_slope_norm_le hs
    let T₀ := edp079TransportAfterCoerciveResolvent hL B₀ h₀ κ
    let Tκ := edp079TransportAfterCoerciveResolvent hL Bκ hκ κ
    (f + T₀ f) - Tκ (f + T₀ f) = f ∧
      (f - Tκ f) + T₀ (f - Tκ f) = f ∧
      edp079TransportTangentResolvent hL 13 1 2 κ
        edp079UnitStationarySlope edp079UnitStationaryCurvature
        hc edp079_unit_stationary_slope_norm_le hs f =
      edp079TangentSpatialResolvent hL 13 1 2
        edp079UnitStationarySlope edp079UnitStationaryCurvature
        hc edp079_unit_stationary_slope_norm_le hs (f - Tκ f) :=
  edp079_transport_resolvent_factorization (L := 1) (by norm_num)
    13 1 2 κ edp079UnitStationarySlope edp079UnitStationaryCurvature
    (by norm_num) edp079_unit_stationary_slope_norm_le (by norm_num) f

#print axioms edp079CompletedSlopeGraphMap
#print axioms edp079CompletedSlopeToClampedGraph
#print axioms edp079_completed_slope_graph_weak_clamped
#print axioms edp079H02_curvatureCompletionToSlopeLp_compact
#print axioms edp079_completed_value_slope_skew
#print axioms edp079_completed_transport_diagonal_zero
#print axioms edp079_completed_transport_form_apply
#print axioms edp079_transport_tangent_coercive
#print axioms edp079_transport_tangent_resolvent_compact
#print axioms edp079_transport_tangent_resolvent_bound
#print axioms edp079_coercive_solution_lift_energy
#print axioms edp079_coercive_solution_lift_compact
#print axioms edp079_transport_after_coercive_resolvent_compact
#print axioms edp079_coercive_resolvent_after_dual_transport_compact
#print axioms edp079_transport_after_coercive_resolvent_bound
#print axioms edp079_coercive_solution_lift_equation
#print axioms edp079_transport_lift_factorization
#print axioms edp079_transport_resolvent_factorization
#print axioms edp079_transport_pencil_coercive
#print axioms edp079_transport_pencil_compact_resolvent
#print axioms edp079_transport_pencil_no_nonnegative_real_mode
#print axioms edp079_transport_phase_graph_single_valued
#print axioms edp079_transport_phase_zero_inverse_graph
#print axioms edp079_transport_phase_zero_inverse_unique
#print axioms edp079_compact_operator_prod
#print axioms edp079_transport_phase_zero_inverse_compact_conditional
#print axioms edp079_transport_phase_zero_inverse_compact
#print axioms edp079_transport_phase_zero_inverse_compact_no_gradient_viscosity
#print axioms edp079_unit_stationary_transport_resolvent
#print axioms edp079_unit_stationary_transport_factorization

end EDP079

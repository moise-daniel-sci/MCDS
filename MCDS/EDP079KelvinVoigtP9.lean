module

public import MCDS.EDP079ViscousGraphP9
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram

@[expose] public section

open InnerProductSpace
open scoped InnerProductSpace

namespace EDP079

local instance (L : ℝ) (hL : 0 < L) :
    CompleteSpace (edp079H02CurvatureCompletion hL) :=
  edp079H02_curvatureCompletion_complete hL

/-- Resolvent form in energy-normalized coordinates. The parameters are
`k = sqrt ε / sqrt ρ`, `d = ν / ρ`, and `e = γ / ρ`. -/
noncomputable def edp079KelvinVoigtResolventForm {L : ℝ} (hL : 0 < L)
    (k d e s : ℝ) :
    edp079H02CurvatureCompletion hL →L[ℝ]
      edp079H02CurvatureCompletion hL →L[ℝ] ℝ :=
  (k ^ 2) • (innerSL ℝ (E := edp079H02CurvatureCompletion hL)) +
    (s * d) • (((edp079H02CurvatureCompletionToSlopeLp hL).toSesqForm).comp
      (edp079H02CurvatureCompletionToSlopeLp hL)) +
    (s * (s + e)) • (((edp079H02CurvatureCompletionToValueLp hL).toSesqForm).comp
      (edp079H02CurvatureCompletionToValueLp hL))

theorem edp079_kelvin_voigt_resolvent_form_apply {L : ℝ} (hL : 0 < L)
    (k d e s : ℝ) (z w : edp079H02CurvatureCompletion hL) :
    edp079KelvinVoigtResolventForm hL k d e s z w =
      k ^ 2 * ⟪z, w⟫_ℝ +
      (s * d) * ⟪edp079H02CurvatureCompletionToSlopeLp hL z,
        edp079H02CurvatureCompletionToSlopeLp hL w⟫_ℝ +
      (s * (s + e)) * ⟪edp079H02CurvatureCompletionToValueLp hL z,
        edp079H02CurvatureCompletionToValueLp hL w⟫_ℝ := by
  simp [edp079KelvinVoigtResolventForm, ContinuousLinearMap.toSesqForm_apply_coe,
    innerSL_apply_apply, smul_eq_mul]
  left
  rfl

theorem edp079_kelvin_voigt_resolvent_form_coercive {L : ℝ} (hL : 0 < L)
    {k d e s : ℝ} (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e) (hs : 0 < s) :
    IsCoercive (edp079KelvinVoigtResolventForm hL k d e s) := by
  refine ⟨k ^ 2, sq_pos_of_pos hk, ?_⟩
  intro z
  rw [edp079_kelvin_voigt_resolvent_form_apply]
  simp only [real_inner_self_eq_norm_sq]
  have h₁ : 0 ≤ s * d *
      ‖edp079H02CurvatureCompletionToSlopeLp hL z‖ ^ 2 := by positivity
  have h₂ : 0 ≤ s * (s + e) *
      ‖edp079H02CurvatureCompletionToValueLp hL z‖ ^ 2 := by positivity
  nlinarith [sq_nonneg ‖z‖]

/-- Lax--Milgram solves the complete coupled viscous resolvent form for
every energy-space load, with no smallness assumption on damping. -/
theorem edp079_kelvin_voigt_resolvent_variational_exists_unique
    {L : ℝ} (hL : 0 < L) {k d e s : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e) (hs : 0 < s)
    (f : edp079H02CurvatureCompletion hL) :
    ∃! z : edp079H02CurvatureCompletion hL,
      ∀ w, edp079KelvinVoigtResolventForm hL k d e s z w = ⟪f, w⟫_ℝ := by
  let hc := edp079_kelvin_voigt_resolvent_form_coercive hL hk hd he hs
  let E := hc.continuousLinearEquivOfBilin
  refine ⟨E.symm f, ?_, ?_⟩
  · intro w
    rw [← hc.continuousLinearEquivOfBilin_apply]
    simp [E]
  · intro z hz
    apply E.injective
    apply ext_inner_right ℝ
    intro w
    rw [hc.continuousLinearEquivOfBilin_apply, hz]
    simp [E]

/-- Coupled Kelvin--Voigt graph in normalized curvature--velocity
coordinates. The acceleration is defined by the joint variational form;
separate fourth and second spatial derivatives are not required. -/
def edp079KelvinVoigtGraph {L : ℝ} (hL : 0 < L) (k d e : ℝ) :
    Set (EDP079ScaledPhysicalPhase hL × EDP079ScaledPhysicalPhase hL) :=
  {p | ∃ z : edp079H02CurvatureCompletion hL,
    p.1.snd = edp079H02CurvatureCompletionToValueLp hL z ∧
    p.2.fst = k • z ∧
    ∀ w : edp079H02CurvatureCompletion hL,
      ⟪p.2.snd, edp079H02CurvatureCompletionToValueLp hL w⟫_ℝ =
        -(k * ⟪p.1.fst, w⟫_ℝ +
          d * ⟪edp079H02CurvatureCompletionToSlopeLp hL z,
            edp079H02CurvatureCompletionToSlopeLp hL w⟫_ℝ +
          e * ⟪edp079H02CurvatureCompletionToValueLp hL z,
            edp079H02CurvatureCompletionToValueLp hL w⟫_ℝ)}

/-- The coupled graph is dissipative, with exact viscous and drag power. -/
theorem edp079_kelvin_voigt_graph_power {L : ℝ} (hL : 0 < L)
    {k d e : ℝ} {p q : EDP079ScaledPhysicalPhase hL}
    (h : (p, q) ∈ edp079KelvinVoigtGraph hL k d e) :
    ∃ z : edp079H02CurvatureCompletion hL,
      p.snd = edp079H02CurvatureCompletionToValueLp hL z ∧
      ⟪p, q⟫_ℝ =
        -(d * ‖edp079H02CurvatureCompletionToSlopeLp hL z‖ ^ 2 +
          e * ‖p.snd‖ ^ 2) := by
  obtain ⟨z, hv, hq, hform⟩ := h
  refine ⟨z, hv, ?_⟩
  change p.snd = edp079H02CurvatureCompletionToValueLp hL z at hv
  change q.fst = k • z at hq
  change ∀ w, ⟪q.snd, edp079H02CurvatureCompletionToValueLp hL w⟫_ℝ =
    -(k * ⟪(p.fst : edp079P9SpatialLp L), (w : edp079P9SpatialLp L)⟫_ℝ +
      d * ⟪edp079H02CurvatureCompletionToSlopeLp hL z,
        edp079H02CurvatureCompletionToSlopeLp hL w⟫_ℝ +
      e * ⟪edp079H02CurvatureCompletionToValueLp hL z,
        edp079H02CurvatureCompletionToValueLp hL w⟫_ℝ) at hform
  rw [WithLp.prod_inner_apply]
  change ⟪p.fst, q.fst⟫_ℝ + ⟪p.snd, q.snd⟫_ℝ = _
  rw [hq, hv]
  change ⟪(p.fst : edp079P9SpatialLp L), k • (z : edp079P9SpatialLp L)⟫_ℝ +
    ⟪edp079H02CurvatureCompletionToValueLp hL z, q.snd⟫_ℝ = _
  rw [real_inner_smul_right,
    real_inner_comm q.snd (edp079H02CurvatureCompletionToValueLp hL z), hform z]
  simp only [real_inner_self_eq_norm_sq]
  ring

theorem edp079_kelvin_voigt_graph_dissipative {L : ℝ} (hL : 0 < L)
    {k d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    {p q : EDP079ScaledPhysicalPhase hL} (h : (p, q) ∈ edp079KelvinVoigtGraph hL k d e) :
    ⟪p, q⟫_ℝ ≤ 0 := by
  obtain ⟨z, _, hp⟩ := edp079_kelvin_voigt_graph_power hL h
  rw [hp]
  have : 0 ≤ d * ‖edp079H02CurvatureCompletionToSlopeLp hL z‖ ^ 2 +
      e * ‖p.snd‖ ^ 2 := by positivity
  linarith

/-- Differences of graph elements remain in the coupled graph. -/
theorem edp079_kelvin_voigt_graph_sub {L : ℝ} (hL : 0 < L) (k d e : ℝ)
    {p₁ q₁ p₂ q₂ : EDP079ScaledPhysicalPhase hL}
    (h₁ : (p₁, q₁) ∈ edp079KelvinVoigtGraph hL k d e)
    (h₂ : (p₂, q₂) ∈ edp079KelvinVoigtGraph hL k d e) :
    (p₁ - p₂, q₁ - q₂) ∈ edp079KelvinVoigtGraph hL k d e := by
  obtain ⟨z₁, hv₁, hq₁, hf₁⟩ := h₁
  obtain ⟨z₂, hv₂, hq₂, hf₂⟩ := h₂
  refine ⟨z₁ - z₂, ?_, ?_, ?_⟩
  · change p₁.snd - p₂.snd = _
    rw [hv₁, hv₂, map_sub]
  · change q₁.fst - q₂.fst = _
    rw [hq₁, hq₂, smul_sub]
  · intro w
    change ⟪q₁.snd - q₂.snd, edp079H02CurvatureCompletionToValueLp hL w⟫_ℝ =
      -(k * ⟪p₁.fst - p₂.fst, w⟫_ℝ +
        d * ⟪edp079H02CurvatureCompletionToSlopeLp hL (z₁ - z₂),
          edp079H02CurvatureCompletionToSlopeLp hL w⟫_ℝ +
        e * ⟪edp079H02CurvatureCompletionToValueLp hL (z₁ - z₂),
          edp079H02CurvatureCompletionToValueLp hL w⟫_ℝ)
    rw [inner_sub_left, hf₁ w, hf₂ w]
    simp only [map_sub, inner_sub_left]
    ring

theorem edp079_kelvin_voigt_graph_smul {L : ℝ} (hL : 0 < L) (k d e a : ℝ)
    {p q : EDP079ScaledPhysicalPhase hL}
    (h : (p, q) ∈ edp079KelvinVoigtGraph hL k d e) :
    (a • p, a • q) ∈ edp079KelvinVoigtGraph hL k d e := by
  obtain ⟨z, hv, hq, hf⟩ := h
  refine ⟨a • z, ?_, ?_, ?_⟩
  · change a • p.snd = _
    rw [hv, map_smul]
  · change a • q.fst = _
    rw [hq, smul_comm]
  · intro w
    change ⟪a • q.snd, edp079H02CurvatureCompletionToValueLp hL w⟫_ℝ =
      -(k * ⟪((a • p.fst : edp079H02CurvatureCompletion hL) :
          edp079P9SpatialLp L), (w : edp079P9SpatialLp L)⟫_ℝ +
        d * ⟪edp079H02CurvatureCompletionToSlopeLp hL (a • z),
          edp079H02CurvatureCompletionToSlopeLp hL w⟫_ℝ +
        e * ⟪edp079H02CurvatureCompletionToValueLp hL (a • z),
          edp079H02CurvatureCompletionToValueLp hL w⟫_ℝ)
    simp only [Submodule.coe_smul, map_smul, real_inner_smul_left]
    change a * ⟪q.snd, edp079H02CurvatureCompletionToValueLp hL w⟫_ℝ =
      -(k * (a * ⟪p.fst, w⟫_ℝ) +
        d * (a * ⟪edp079H02CurvatureCompletionToSlopeLp hL z,
          edp079H02CurvatureCompletionToSlopeLp hL w⟫_ℝ) +
        e * (a * ⟪edp079H02CurvatureCompletionToValueLp hL z,
          edp079H02CurvatureCompletionToValueLp hL w⟫_ℝ))
    rw [hf w]
    ring

theorem edp079_kelvin_voigt_graph_zero {L : ℝ} (hL : 0 < L) (k d e : ℝ) :
    ((0 : EDP079ScaledPhysicalPhase hL), 0) ∈ edp079KelvinVoigtGraph hL k d e := by
  refine ⟨0, ?_, ?_, ?_⟩ <;> simp

theorem edp079_kelvin_voigt_graph_add {L : ℝ} (hL : 0 < L) (k d e : ℝ)
    {p₁ q₁ p₂ q₂ : EDP079ScaledPhysicalPhase hL}
    (h₁ : (p₁, q₁) ∈ edp079KelvinVoigtGraph hL k d e)
    (h₂ : (p₂, q₂) ∈ edp079KelvinVoigtGraph hL k d e) :
    (p₁ + p₂, q₁ + q₂) ∈ edp079KelvinVoigtGraph hL k d e := by
  have hneg := edp079_kelvin_voigt_graph_smul hL k d e (-1) h₂
  have h := edp079_kelvin_voigt_graph_sub hL k d e h₁ hneg
  have hp : (-1 : ℝ) • p₂ = -p₂ := neg_one_smul ℝ p₂
  have hq : (-1 : ℝ) • q₂ = -q₂ := neg_one_smul ℝ q₂
  rw [hp, hq, sub_neg_eq_add, sub_neg_eq_add] at h
  exact h

/-- The weak acceleration is unique because clamped test functions are
dense in the spatial energy space. -/
theorem edp079_kelvin_voigt_graph_single_valued {L : ℝ} (hL : 0 < L)
    (k d e : ℝ) {p q₁ q₂ : EDP079ScaledPhysicalPhase hL}
    (h₁ : (p, q₁) ∈ edp079KelvinVoigtGraph hL k d e)
    (h₂ : (p, q₂) ∈ edp079KelvinVoigtGraph hL k d e) :
    q₁ = q₂ := by
  obtain ⟨z₁, hv₁, hq₁, hf₁⟩ := h₁
  obtain ⟨z₂, hv₂, hq₂, hf₂⟩ := h₂
  have hz : z₁ = z₂ :=
    (edp079H02_curvatureCompletionToValueLp_injective hL) (hv₁.symm.trans hv₂)
  subst z₂
  have hfst : q₁.fst = q₂.fst := hq₁.trans hq₂.symm
  have hrange (w : edp079H02CurvatureCompletion hL) :
      ⟪q₁.snd - q₂.snd, edp079H02CurvatureCompletionToValueLp hL w⟫_ℝ = 0 := by
    rw [inner_sub_left, hf₁ w, hf₂ w, sub_self]
  have hcont : Continuous (fun y : edp079P9SpatialLp L => ⟪q₁.snd - q₂.snd, y⟫_ℝ) :=
    continuous_inner.comp (continuous_const.prodMk continuous_id)
  have hclosed : IsClosed {y : edp079P9SpatialLp L | ⟪q₁.snd - q₂.snd, y⟫_ℝ = 0} :=
    isClosed_eq hcont continuous_const
  have hforall (y : edp079P9SpatialLp L) : ⟪q₁.snd - q₂.snd, y⟫_ℝ = 0 :=
    (edp079H02_curvatureCompletionToValueLp_denseRange hL).induction_on y hclosed hrange
  have hsnd : q₁.snd = q₂.snd :=
    sub_eq_zero.mp (inner_self_eq_zero.mp (hforall (q₁.snd - q₂.snd)))
  apply WithLp.ofLp_injective 2
  exact Prod.ext hfst hsnd

/-- Domain of the weak Kelvin--Voigt generator in the energy phase space. -/
def edp079KelvinVoigtDomain {L : ℝ} (hL : 0 < L) (k d e : ℝ) :
    Submodule ℝ (EDP079ScaledPhysicalPhase hL) where
  carrier := {p | ∃ q, (p, q) ∈ edp079KelvinVoigtGraph hL k d e}
  zero_mem' := ⟨0, edp079_kelvin_voigt_graph_zero hL k d e⟩
  add_mem' := by
    rintro p₁ p₂ ⟨q₁, h₁⟩ ⟨q₂, h₂⟩
    exact ⟨q₁ + q₂, edp079_kelvin_voigt_graph_add hL k d e h₁ h₂⟩
  smul_mem' := by
    rintro a p ⟨q, h⟩
    exact ⟨a • q, edp079_kelvin_voigt_graph_smul hL k d e a h⟩

/-- The unique acceleration defines a linear operator on the coupled domain. -/
noncomputable def edp079KelvinVoigtOperator {L : ℝ} (hL : 0 < L) (k d e : ℝ) :
    edp079KelvinVoigtDomain hL k d e →ₗ[ℝ] EDP079ScaledPhysicalPhase hL where
  toFun p := Classical.choose p.property
  map_add' := by
    intro p₁ p₂
    apply edp079_kelvin_voigt_graph_single_valued hL k d e
    · exact Classical.choose_spec (p₁ + p₂).property
    · exact edp079_kelvin_voigt_graph_add hL k d e
        (Classical.choose_spec p₁.property) (Classical.choose_spec p₂.property)
  map_smul' := by
    intro a p
    apply edp079_kelvin_voigt_graph_single_valued hL k d e
    · exact Classical.choose_spec (a • p).property
    · exact edp079_kelvin_voigt_graph_smul hL k d e a (Classical.choose_spec p.property)

theorem edp079_kelvin_voigt_operator_graph {L : ℝ} (hL : 0 < L) (k d e : ℝ)
    (p : edp079KelvinVoigtDomain hL k d e) :
    (p.val, edp079KelvinVoigtOperator hL k d e p) ∈
      edp079KelvinVoigtGraph hL k d e :=
  Classical.choose_spec p.property

/-- Every positive resolvent is injective on the coupled graph. -/
theorem edp079_kelvin_voigt_graph_resolvent_injective {L : ℝ} (hL : 0 < L)
    {k d e s : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (hs : 0 < s)
    {p₁ q₁ p₂ q₂ : EDP079ScaledPhysicalPhase hL}
    (h₁ : (p₁, q₁) ∈ edp079KelvinVoigtGraph hL k d e)
    (h₂ : (p₂, q₂) ∈ edp079KelvinVoigtGraph hL k d e)
    (hres : s • p₁ - q₁ = s • p₂ - q₂) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  have hz : s • (p₁ - p₂) - (q₁ - q₂) = 0 := by
    rw [smul_sub]
    calc
      (s • p₁ - s • p₂) - (q₁ - q₂) =
          (s • p₁ - q₁) - (s • p₂ - q₂) := by abel
      _ = 0 := sub_eq_zero.mpr hres
  have hq : q₁ - q₂ = s • (p₁ - p₂) := (sub_eq_zero.mp hz).symm
  have hdiss := edp079_kelvin_voigt_graph_dissipative hL hd he
    (edp079_kelvin_voigt_graph_sub hL k d e h₁ h₂)
  rw [hq] at hdiss
  have hinner : ⟪p₁ - p₂, s • (p₁ - p₂)⟫_ℝ = s * ‖p₁ - p₂‖ ^ 2 := by
    calc
      _ = s * ⟪p₁ - p₂, p₁ - p₂⟫_ℝ := real_inner_smul_right _ _ _
      _ = _ := by rw [real_inner_self_eq_norm_sq]
  rw [hinner] at hdiss
  have hp : p₁ = p₂ := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have hn : ‖p₁ - p₂‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hdiss hs
    nlinarith [norm_nonneg (p₁ - p₂)]
  exact ⟨hp, edp079_kelvin_voigt_graph_single_valued hL k d e (hp ▸ h₁) h₂⟩

/-- Explicit graph elements with arbitrary clamped velocity and spatial load. -/
theorem edp079_kelvin_voigt_graph_core {L : ℝ} (hL : 0 < L)
    {k d e : ℝ} (hk : k ≠ 0)
    (z : edp079H02CurvatureCompletion hL) (f : edp079P9SpatialLp L) :
    (WithLp.toLp 2
        (k⁻¹ • ((edp079H02CurvatureCompletionToValueLp hL).adjoint f -
          d • (edp079H02CurvatureCompletionToSlopeLp hL).adjoint
            (edp079H02CurvatureCompletionToSlopeLp hL z)),
          edp079H02CurvatureCompletionToValueLp hL z),
      WithLp.toLp 2
        (k • z, -f - e • edp079H02CurvatureCompletionToValueLp hL z)) ∈
      edp079KelvinVoigtGraph hL k d e := by
  let J := edp079H02CurvatureCompletionToValueLp hL
  let S := edp079H02CurvatureCompletionToSlopeLp hL
  refine ⟨z, rfl, rfl, ?_⟩
  intro w
  change ⟪-f - e • J z, J w⟫_ℝ =
    -(k * ⟪((k⁻¹ • (J.adjoint f - d • S.adjoint (S z)) :
        edp079H02CurvatureCompletion hL) : edp079P9SpatialLp L),
        (w : edp079P9SpatialLp L)⟫_ℝ +
      d * ⟪S z, S w⟫_ℝ + e * ⟪J z, J w⟫_ℝ)
  simp only [Submodule.coe_smul, Submodule.coe_sub, inner_sub_left,
    inner_neg_left, real_inner_smul_left]
  change -⟪f, J w⟫_ℝ - e * ⟪J z, J w⟫_ℝ =
    -(k * (k⁻¹ * (⟪J.adjoint f, w⟫_ℝ - d * ⟪S.adjoint (S z), w⟫_ℝ)) +
      d * ⟪S z, S w⟫_ℝ + e * ⟪J z, J w⟫_ℝ)
  rw [J.adjoint_inner_left, S.adjoint_inner_left]
  field_simp
  ring

theorem edp079_kelvin_voigt_value_adjoint_dense {L : ℝ} (hL : 0 < L) :
    DenseRange (edp079H02CurvatureCompletionToValueLp hL).adjoint.toLinearMap := by
  let J := edp079H02CurvatureCompletionToValueLp hL
  have horth : J.adjoint.toLinearMap.rangeᗮ = ⊥ := by
    rw [J.adjoint.orthogonal_range, ContinuousLinearMap.adjoint_adjoint]
    exact LinearMap.ker_eq_bot.mpr (edp079H02_curvatureCompletionToValueLp_injective hL)
  have hclosure : J.adjoint.toLinearMap.range.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, horth]
    simp
  rw [denseRange_iff_closure_range]
  change closure (J.adjoint.toLinearMap.range : Set (edp079H02CurvatureCompletion hL)) =
    Set.univ
  exact congrArg (fun V : Submodule ℝ (edp079H02CurvatureCompletion hL) =>
    (V : Set (edp079H02CurvatureCompletion hL))) hclosure

/-- The domain of the coupled graph is dense in the full energy phase space. -/
theorem edp079_kelvin_voigt_graph_domain_dense {L : ℝ} (hL : 0 < L)
    {k d e : ℝ} (hk : k ≠ 0) :
    Dense {p : EDP079ScaledPhysicalPhase hL |
      ∃ q, (p, q) ∈ edp079KelvinVoigtGraph hL k d e} := by
  let D : Set (EDP079ScaledPhysicalPhase hL) :=
    {p | ∃ q, (p, q) ∈ edp079KelvinVoigtGraph hL k d e}
  let J := edp079H02CurvatureCompletionToValueLp hL
  let S := edp079H02CurvatureCompletionToSlopeLp hL
  have hfirst (x z : edp079H02CurvatureCompletion hL) :
      WithLp.toLp 2 (x, J z) ∈ closure D := by
    let b := d • S.adjoint (S z)
    let G : edp079H02CurvatureCompletion hL → EDP079ScaledPhysicalPhase hL :=
      fun a => WithLp.toLp 2 (k⁻¹ • (a - b), J z)
    have hpart : Continuous (fun a : edp079H02CurvatureCompletion hL =>
        k⁻¹ • (a - b)) := by fun_prop
    have hG : Continuous G :=
      (WithLp.prod_continuous_toLp 2 _ _).comp
        (hpart.prodMk continuous_const)
    have hclosed : IsClosed {a : edp079H02CurvatureCompletion hL |
        G a ∈ closure D} := isClosed_closure.preimage hG
    have hcore (f : edp079P9SpatialLp L) : G (J.adjoint f) ∈ closure D := by
      apply subset_closure
      exact ⟨WithLp.toLp 2 (k • z, -f - e • J z),
        edp079_kelvin_voigt_graph_core hL hk z f⟩
    have hx : G (k • x + b) ∈ closure D :=
      (edp079_kelvin_voigt_value_adjoint_dense hL).induction_on
      (k • x + b) hclosed hcore
    simpa [G, smul_smul, inv_mul_cancel₀ hk] using hx
  apply dense_iff_closure_eq.mpr
  change closure D = Set.univ
  apply Set.eq_univ_of_forall
  intro p
  let F : edp079P9SpatialLp L → EDP079ScaledPhysicalPhase hL :=
    fun v => WithLp.toLp 2 (p.fst, v)
  have hF : Continuous F :=
    (WithLp.prod_continuous_toLp 2 _ _).comp (continuous_const.prodMk continuous_id)
  have hclosed : IsClosed {v : edp079P9SpatialLp L | F v ∈ closure D} :=
    isClosed_closure.preimage hF
  have hcore (z : edp079H02CurvatureCompletion hL) : F (J z) ∈ closure D :=
    hfirst p.fst z
  have hp : F p.snd ∈ closure D :=
    (edp079H02_curvatureCompletionToValueLp_denseRange hL).induction_on
    p.snd hclosed hcore
  have he : WithLp.toLp 2 (p.fst, p.snd) = p := by
    change WithLp.toLp 2 (WithLp.ofLp p) = p
    exact WithLp.toLp_ofLp 2 p
  simpa [F, he] using hp

/-- Every positive resolvent parameter has full range for the coupled graph.
The acceleration is obtained from the variational solution, allowing
cancellation between bending and Kelvin--Voigt terms. -/
theorem edp079_kelvin_voigt_graph_resolvent_surjective {L : ℝ} (hL : 0 < L)
    {k d e s : ℝ} (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e) (hs : 0 < s)
    (f : EDP079ScaledPhysicalPhase hL) :
    ∃ p q : EDP079ScaledPhysicalPhase hL,
      (p, q) ∈ edp079KelvinVoigtGraph hL k d e ∧ s • p - q = f := by
  let J := edp079H02CurvatureCompletionToValueLp hL
  let S := edp079H02CurvatureCompletionToSlopeLp hL
  let rhs : edp079H02CurvatureCompletion hL := s • J.adjoint f.snd - k • f.fst
  obtain ⟨z, hz, _⟩ :=
    edp079_kelvin_voigt_resolvent_variational_exists_unique hL hk hd he hs rhs
  let p : EDP079ScaledPhysicalPhase hL :=
    WithLp.toLp 2 (s⁻¹ • (f.fst + k • z), J z)
  let q : EDP079ScaledPhysicalPhase hL := WithLp.toLp 2 (k • z, s • J z - f.snd)
  refine ⟨p, q, ?_, ?_⟩
  · refine ⟨z, rfl, rfl, ?_⟩
    intro w
    have hw := hz w
    rw [edp079_kelvin_voigt_resolvent_form_apply] at hw
    change k ^ 2 * ⟪(z : edp079P9SpatialLp L), (w : edp079P9SpatialLp L)⟫_ℝ +
      (s * d) * ⟪S z, S w⟫_ℝ + (s * (s + e)) * ⟪J z, J w⟫_ℝ =
      ⟪rhs, w⟫_ℝ at hw
    have hrhs : ⟪rhs, w⟫_ℝ =
        s * ⟪f.snd, J w⟫_ℝ -
          k * ⟪(f.fst : edp079P9SpatialLp L), (w : edp079P9SpatialLp L)⟫_ℝ := by
      change ⟪((s • J.adjoint f.snd - k • f.fst :
          edp079H02CurvatureCompletion hL) : edp079P9SpatialLp L),
          (w : edp079P9SpatialLp L)⟫_ℝ = _
      simp only [Submodule.coe_sub, Submodule.coe_smul, inner_sub_left,
        real_inner_smul_left]
      change s * ⟪J.adjoint f.snd, w⟫_ℝ - _ = _
      rw [J.adjoint_inner_left]
    rw [hrhs] at hw
    change ⟪s • J z - f.snd, J w⟫_ℝ =
      -(k * ⟪((s⁻¹ • (f.fst + k • z) :
          edp079H02CurvatureCompletion hL) : edp079P9SpatialLp L),
          (w : edp079P9SpatialLp L)⟫_ℝ +
        d * ⟪S z, S w⟫_ℝ + e * ⟪J z, J w⟫_ℝ)
    have hs0 : s ≠ 0 := ne_of_gt hs
    simp only [inner_sub_left, real_inner_smul_left, Submodule.coe_smul,
      Submodule.coe_add, inner_add_left]
    field_simp
    nlinarith
  · apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change s • (s⁻¹ • (f.fst + k • z)) - k • z = f.fst
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hs), one_smul, add_sub_cancel_right]
    · change s • J z - (s • J z - f.snd) = f.snd
      exact sub_sub_cancel _ _

/-- Dissipativity yields the sharp positive-resolvent estimate. -/
theorem edp079_kelvin_voigt_resolvent_norm_bound {L : ℝ} (hL : 0 < L)
    {k d e s : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    {p q f : EDP079ScaledPhysicalPhase hL}
    (hgraph : (p, q) ∈ edp079KelvinVoigtGraph hL k d e)
    (hres : s • p - q = f) :
    s * ‖p‖ ≤ ‖f‖ := by
  have hdiss := edp079_kelvin_voigt_graph_dissipative hL hd he hgraph
  have hscalar : ⟪p, s • p⟫_ℝ = s * ‖p‖ ^ 2 := by
    calc
      _ = s * ⟪p, p⟫_ℝ := real_inner_smul_right _ _ _
      _ = _ := by rw [real_inner_self_eq_norm_sq]
  have heq : ⟪p, f⟫_ℝ = s * ‖p‖ ^ 2 - ⟪p, q⟫_ℝ := by
    rw [← hres, inner_sub_right, hscalar]
  have hcs := real_inner_le_norm p f
  by_cases hp : p = 0
  · simp [hp]
  · have hn : 0 < ‖p‖ := norm_pos_iff.mpr hp
    have hmul : (s * ‖p‖) * ‖p‖ ≤ ‖f‖ * ‖p‖ := by
      rw [heq] at hcs
      nlinarith
    exact le_of_mul_le_mul_right hmul hn

/-- The unique positive resolvent is defined for every energy-space load. -/
noncomputable def edp079KelvinVoigtResolvent {L : ℝ} (hL : 0 < L)
    {k d e s : ℝ} (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e) (hs : 0 < s)
    (f : EDP079ScaledPhysicalPhase hL) : EDP079ScaledPhysicalPhase hL :=
  Classical.choose (edp079_kelvin_voigt_graph_resolvent_surjective hL hk hd he hs f)

theorem edp079_kelvin_voigt_resolvent_spec {L : ℝ} (hL : 0 < L)
    {k d e s : ℝ} (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e) (hs : 0 < s)
    (f : EDP079ScaledPhysicalPhase hL) :
    ∃ q, (edp079KelvinVoigtResolvent hL hk hd he hs f, q) ∈
        edp079KelvinVoigtGraph hL k d e ∧
      s • edp079KelvinVoigtResolvent hL hk hd he hs f - q = f :=
  Classical.choose_spec (edp079_kelvin_voigt_graph_resolvent_surjective hL hk hd he hs f)

/-- Positive resolvents are `1/s`-Lipschitz in the energy norm. -/
theorem edp079_kelvin_voigt_resolvent_difference_bound {L : ℝ} (hL : 0 < L)
    {k d e s : ℝ} (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e) (hs : 0 < s)
    (f g : EDP079ScaledPhysicalPhase hL) :
    s * ‖edp079KelvinVoigtResolvent hL hk hd he hs f -
      edp079KelvinVoigtResolvent hL hk hd he hs g‖ ≤ ‖f - g‖ := by
  obtain ⟨qf, hf, hrf⟩ := edp079_kelvin_voigt_resolvent_spec hL hk hd he hs f
  obtain ⟨qg, hg, hrg⟩ := edp079_kelvin_voigt_resolvent_spec hL hk hd he hs g
  apply edp079_kelvin_voigt_resolvent_norm_bound hL hd he
    (edp079_kelvin_voigt_graph_sub hL k d e hf hg)
  rw [smul_sub]
  calc
    _ = (s • edp079KelvinVoigtResolvent hL hk hd he hs f - qf) -
        (s • edp079KelvinVoigtResolvent hL hk hd he hs g - qg) := by abel
    _ = f - g := by rw [hrf, hrg]

/-- The implicit Euler step `(I - A/s)⁻¹` is a contraction. -/
noncomputable def edp079KelvinVoigtImplicitStep {L : ℝ} (hL : 0 < L)
    {k d e s : ℝ} (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e) (hs : 0 < s)
    (f : EDP079ScaledPhysicalPhase hL) : EDP079ScaledPhysicalPhase hL :=
  s • edp079KelvinVoigtResolvent hL hk hd he hs f

theorem edp079_kelvin_voigt_implicit_step_nonexpansive {L : ℝ} (hL : 0 < L)
    {k d e s : ℝ} (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e) (hs : 0 < s)
    (f g : EDP079ScaledPhysicalPhase hL) :
    ‖edp079KelvinVoigtImplicitStep hL hk hd he hs f -
      edp079KelvinVoigtImplicitStep hL hk hd he hs g‖ ≤ ‖f - g‖ := by
  unfold edp079KelvinVoigtImplicitStep
  have hsub : s • (edp079KelvinVoigtResolvent hL hk hd he hs f -
      edp079KelvinVoigtResolvent hL hk hd he hs g) =
      s • edp079KelvinVoigtResolvent hL hk hd he hs f -
        s • edp079KelvinVoigtResolvent hL hk hd he hs g := smul_sub s _ _
  rw [← hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  exact edp079_kelvin_voigt_resolvent_difference_bound hL hk hd he hs f g

/-- On the generator domain, one implicit step differs from the identity by
at most `‖A p‖ / s`. -/
theorem edp079_kelvin_voigt_implicit_step_consistent {L : ℝ} (hL : 0 < L)
    {k d e s : ℝ} (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e) (hs : 0 < s)
    (p : edp079KelvinVoigtDomain hL k d e) :
    s * ‖edp079KelvinVoigtImplicitStep hL hk hd he hs p.val - p.val‖ ≤
      ‖edp079KelvinVoigtOperator hL k d e p‖ := by
  obtain ⟨q, hqgraph, hqres⟩ :=
    edp079_kelvin_voigt_resolvent_spec hL hk hd he hs p.val
  have hg := edp079_kelvin_voigt_graph_sub hL k d e
    (edp079_kelvin_voigt_graph_smul hL k d e s hqgraph)
    (edp079_kelvin_voigt_operator_graph hL k d e p)
  have heq : s • (edp079KelvinVoigtImplicitStep hL hk hd he hs p.val - p.val) -
      (s • q - edp079KelvinVoigtOperator hL k d e p) =
        edp079KelvinVoigtOperator hL k d e p := by
    have hq : q = s • edp079KelvinVoigtResolvent hL hk hd he hs p.val - p.val := by
      calc
        q = s • edp079KelvinVoigtResolvent hL hk hd he hs p.val -
            (s • edp079KelvinVoigtResolvent hL hk hd he hs p.val - q) := by abel
        _ = _ := by rw [hqres]
    rw [hq]
    unfold edp079KelvinVoigtImplicitStep
    rw [smul_sub]
    abel
  exact edp079_kelvin_voigt_resolvent_norm_bound hL hd he hg heq

/-- Every finite implicit Euler evolution is contractive; convergence as the
time step tends to zero is a separate question. -/
theorem edp079_kelvin_voigt_implicit_iterate_nonexpansive {L : ℝ} (hL : 0 < L)
    {k d e s : ℝ} (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e) (hs : 0 < s)
    (n : ℕ) (f g : EDP079ScaledPhysicalPhase hL) :
    ‖(edp079KelvinVoigtImplicitStep hL hk hd he hs)^[n] f -
      (edp079KelvinVoigtImplicitStep hL hk hd he hs)^[n] g‖ ≤ ‖f - g‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (edp079_kelvin_voigt_implicit_step_nonexpansive hL hk hd he hs _ _).trans ih

/-- No proper dissipative relation can extend the coupled graph. -/
theorem edp079_kelvin_voigt_graph_maximal_dissipative {L : ℝ} (hL : 0 < L)
    {k d e : ℝ} (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    {p q : EDP079ScaledPhysicalPhase hL}
    (hrel : ∀ p' q', (p', q') ∈ edp079KelvinVoigtGraph hL k d e →
      ⟪p - p', q - q'⟫_ℝ ≤ 0) :
    (p, q) ∈ edp079KelvinVoigtGraph hL k d e := by
  obtain ⟨p', q', hg, hr⟩ :=
    edp079_kelvin_voigt_graph_resolvent_surjective hL hk hd he
      (show (0 : ℝ) < 1 by norm_num) (p - q)
  have hq : q - q' = p - p' := by
    simp only [one_smul] at hr
    calc
      q - q' = (p - p') + ((p' - q') - (p - q)) := by abel
      _ = p - p' := by rw [hr, sub_self, add_zero]
  have hdiss := hrel p' q' hg
  rw [hq, real_inner_self_eq_norm_sq] at hdiss
  have hp : p = p' := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg (p - p')]
  have hqeq : q = q' := sub_eq_zero.mp (hq.trans (sub_eq_zero.mpr hp))
  simpa [hp, hqeq] using hg

/-- Maximal dissipativity and linearity imply that the graph is closed. -/
theorem edp079_kelvin_voigt_graph_closed {L : ℝ} (hL : 0 < L)
    {k d e : ℝ} (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e) :
    IsClosed (edp079KelvinVoigtGraph hL k d e) := by
  apply isClosed_of_closure_subset
  intro r hr
  apply edp079_kelvin_voigt_graph_maximal_dissipative hL hk hd he
  intro p q hpq
  let C : Set (EDP079ScaledPhysicalPhase hL × EDP079ScaledPhysicalPhase hL) :=
    {r | ⟪r.1 - p, r.2 - q⟫_ℝ ≤ 0}
  have hcont : Continuous (fun r : EDP079ScaledPhysicalPhase hL ×
      EDP079ScaledPhysicalPhase hL => ⟪r.1 - p, r.2 - q⟫_ℝ) := by fun_prop
  have hclosed : IsClosed C := isClosed_le hcont continuous_const
  have hsubset : edp079KelvinVoigtGraph hL k d e ⊆ C := by
    intro r' hgraph
    exact edp079_kelvin_voigt_graph_dissipative hL hd he
      (edp079_kelvin_voigt_graph_sub hL k d e hgraph hpq)
  exact closure_minimal hsubset hclosed hr

#print axioms edp079_kelvin_voigt_resolvent_form_apply
#print axioms edp079_kelvin_voigt_resolvent_form_coercive
#print axioms edp079_kelvin_voigt_resolvent_variational_exists_unique
#print axioms edp079_kelvin_voigt_graph_power
#print axioms edp079_kelvin_voigt_graph_dissipative
#print axioms edp079_kelvin_voigt_graph_sub
#print axioms edp079_kelvin_voigt_graph_smul
#print axioms edp079_kelvin_voigt_graph_zero
#print axioms edp079_kelvin_voigt_graph_add
#print axioms edp079_kelvin_voigt_graph_single_valued
#print axioms edp079KelvinVoigtDomain
#print axioms edp079KelvinVoigtOperator
#print axioms edp079_kelvin_voigt_operator_graph
#print axioms edp079_kelvin_voigt_graph_resolvent_injective
#print axioms edp079_kelvin_voigt_graph_core
#print axioms edp079_kelvin_voigt_value_adjoint_dense
#print axioms edp079_kelvin_voigt_graph_domain_dense
#print axioms edp079_kelvin_voigt_graph_resolvent_surjective
#print axioms edp079_kelvin_voigt_resolvent_norm_bound
#print axioms edp079KelvinVoigtResolvent
#print axioms edp079_kelvin_voigt_resolvent_spec
#print axioms edp079_kelvin_voigt_resolvent_difference_bound
#print axioms edp079KelvinVoigtImplicitStep
#print axioms edp079_kelvin_voigt_implicit_step_nonexpansive
#print axioms edp079_kelvin_voigt_implicit_step_consistent
#print axioms edp079_kelvin_voigt_implicit_iterate_nonexpansive
#print axioms edp079_kelvin_voigt_graph_maximal_dissipative
#print axioms edp079_kelvin_voigt_graph_closed

end EDP079

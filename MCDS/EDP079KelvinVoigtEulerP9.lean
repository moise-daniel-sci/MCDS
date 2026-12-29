module

public import MCDS.EDP079KelvinVoigtP9

@[expose] public section

open Filter InnerProductSpace
open scoped InnerProductSpace Topology

namespace EDP079

local instance {L : ℝ} (hL : 0 < L) :
    CompleteSpace (edp079H02CurvatureCompletion hL) :=
  edp079H02_curvatureCompletion_complete hL

/-- An implicit step belongs to the generator domain, with its generator
value given by the discrete time difference. -/
theorem edp079_kelvin_voigt_implicit_step_graph
    {L : ℝ} (hL : 0 < L) {k d e s : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e) (hs : 0 < s)
    (x : EDP079ScaledPhysicalPhase hL) :
    (edp079KelvinVoigtImplicitStep hL hk hd he hs x,
      s • (edp079KelvinVoigtImplicitStep hL hk hd he hs x - x)) ∈
        edp079KelvinVoigtGraph hL k d e := by
  obtain ⟨q, hg, hr⟩ := edp079_kelvin_voigt_resolvent_spec hL hk hd he hs x
  have hq : q = edp079KelvinVoigtImplicitStep hL hk hd he hs x - x := by
    unfold edp079KelvinVoigtImplicitStep
    calc
      q = s • edp079KelvinVoigtResolvent hL hk hd he hs x -
          (s • edp079KelvinVoigtResolvent hL hk hd he hs x - q) := by abel
      _ = _ := by rw [hr]
  rw [← hq]
  exact edp079_kelvin_voigt_graph_smul hL k d e s hg

theorem edp079_kelvin_voigt_implicit_step_add
    {L : ℝ} (hL : 0 < L) {k d e s : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e) (hs : 0 < s)
    (x y : EDP079ScaledPhysicalPhase hL) :
    edp079KelvinVoigtImplicitStep hL hk hd he hs (x + y) =
      edp079KelvinVoigtImplicitStep hL hk hd he hs x +
        edp079KelvinVoigtImplicitStep hL hk hd he hs y := by
  let J := edp079KelvinVoigtImplicitStep hL hk hd he hs
  have hleft := edp079_kelvin_voigt_implicit_step_graph hL hk hd he hs (x + y)
  have hright := edp079_kelvin_voigt_graph_add hL k d e
    (edp079_kelvin_voigt_implicit_step_graph hL hk hd he hs x)
    (edp079_kelvin_voigt_implicit_step_graph hL hk hd he hs y)
  apply (edp079_kelvin_voigt_graph_resolvent_injective hL hd he hs hleft hright ?_).1
  change s • J (x + y) - s • (J (x + y) - (x + y)) =
    s • (J x + J y) - (s • (J x - x) + s • (J y - y))
  simp only [smul_add, smul_sub]
  abel

theorem edp079_kelvin_voigt_implicit_step_smul
    {L : ℝ} (hL : 0 < L) {k d e s : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e) (hs : 0 < s)
    (a : ℝ) (x : EDP079ScaledPhysicalPhase hL) :
    edp079KelvinVoigtImplicitStep hL hk hd he hs (a • x) =
      a • edp079KelvinVoigtImplicitStep hL hk hd he hs x := by
  let J := edp079KelvinVoigtImplicitStep hL hk hd he hs
  have hleft := edp079_kelvin_voigt_implicit_step_graph hL hk hd he hs (a • x)
  have hright := edp079_kelvin_voigt_graph_smul hL k d e a
    (edp079_kelvin_voigt_implicit_step_graph hL hk hd he hs x)
  apply (edp079_kelvin_voigt_graph_resolvent_injective hL hd he hs hleft hright ?_).1
  change s • J (a • x) - s • (J (a • x) - a • x) =
    s • (a • J x) - a • (s • (J x - x))
  simp only [smul_sub, ← smul_assoc, smul_eq_mul, mul_comm a s]
  abel

noncomputable def edp079KelvinVoigtImplicitStepLinear
    {L : ℝ} (hL : 0 < L) {k d e s : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e) (hs : 0 < s) :
    Module.End ℝ (EDP079ScaledPhysicalPhase hL) where
  toFun := edp079KelvinVoigtImplicitStep hL hk hd he hs
  map_add' := edp079_kelvin_voigt_implicit_step_add hL hk hd he hs
  map_smul' := edp079_kelvin_voigt_implicit_step_smul hL hk hd he hs

/-- Comparison inequality for implicit steps with different positive
resolvent parameters. It is the two-grid estimate underlying Euler
refinement arguments. -/
theorem edp079_kelvin_voigt_implicit_step_two_grid
    {L : ℝ} (hL : 0 < L) {k d e s r : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hs : 0 < s) (hr : 0 < r)
    (x y : EDP079ScaledPhysicalPhase hL) :
    (s + r) * ‖edp079KelvinVoigtImplicitStep hL hk hd he hs x -
        edp079KelvinVoigtImplicitStep hL hk hd he hr y‖ ≤
      s * ‖x - edp079KelvinVoigtImplicitStep hL hk hd he hr y‖ +
        r * ‖edp079KelvinVoigtImplicitStep hL hk hd he hs x - y‖ := by
  let u := edp079KelvinVoigtImplicitStep hL hk hd he hs x
  let v := edp079KelvinVoigtImplicitStep hL hk hd he hr y
  have hg := edp079_kelvin_voigt_graph_sub hL k d e
    (edp079_kelvin_voigt_implicit_step_graph hL hk hd he hs x)
    (edp079_kelvin_voigt_implicit_step_graph hL hk hd he hr y)
  have hdiss := edp079_kelvin_voigt_graph_dissipative hL hd he hg
  change ⟪u - v, s • (u - x) - r • (v - y)⟫_ℝ ≤ 0 at hdiss
  have hsinner : ⟪u - v, s • (u - x)⟫_ℝ = s * ⟪u - v, u - x⟫_ℝ :=
    real_inner_smul_right (u - v) (u - x) s
  have hrinner : ⟪u - v, r • (v - y)⟫_ℝ = r * ⟪u - v, v - y⟫_ℝ :=
    real_inner_smul_right (u - v) (v - y) r
  rw [inner_sub_right, hsinner, hrinner] at hdiss
  have hu : ⟪u - v, u - x⟫_ℝ =
      ‖u - v‖ ^ 2 - ⟪u - v, x - v⟫_ℝ := by
    have hid : u - x = (u - v) - (x - v) := by abel
    rw [hid, inner_sub_right, real_inner_self_eq_norm_sq]
  have hv : ⟪u - v, v - y⟫_ℝ =
      ⟪u - v, u - y⟫_ℝ - ‖u - v‖ ^ 2 := by
    have hid : v - y = (u - y) - (u - v) := by abel
    rw [hid, inner_sub_right, real_inner_self_eq_norm_sq]
  rw [hu, hv] at hdiss
  have hx := real_inner_le_norm (u - v) (x - v)
  have hy := real_inner_le_norm (u - v) (u - y)
  have hx' := mul_le_mul_of_nonneg_left hx hs.le
  have hy' := mul_le_mul_of_nonneg_left hy hr.le
  change (s + r) * ‖u - v‖ ≤ s * ‖x - v‖ + r * ‖u - y‖
  by_cases huv : u - v = 0
  · rw [huv, norm_zero, mul_zero]
    positivity
  · have hn : 0 < ‖u - v‖ := norm_pos_iff.mpr huv
    have hmul : ((s + r) * ‖u - v‖) * ‖u - v‖ ≤
        (s * ‖x - v‖ + r * ‖u - y‖) * ‖u - v‖ := by nlinarith
    exact le_of_mul_le_mul_right hmul hn

/-- Squared two-grid comparison, suitable for induction over both grids. -/
theorem edp079_kelvin_voigt_implicit_step_two_grid_sq
    {L : ℝ} (hL : 0 < L) {k d e s r : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hs : 0 < s) (hr : 0 < r)
    (x y : EDP079ScaledPhysicalPhase hL) :
    (s + r) * ‖edp079KelvinVoigtImplicitStep hL hk hd he hs x -
        edp079KelvinVoigtImplicitStep hL hk hd he hr y‖ ^ 2 ≤
      s * ‖x - edp079KelvinVoigtImplicitStep hL hk hd he hr y‖ ^ 2 +
        r * ‖edp079KelvinVoigtImplicitStep hL hk hd he hs x - y‖ ^ 2 := by
  let u := edp079KelvinVoigtImplicitStep hL hk hd he hs x
  let v := edp079KelvinVoigtImplicitStep hL hk hd he hr y
  have h := edp079_kelvin_voigt_implicit_step_two_grid hL hk hd he hs hr x y
  change (s + r) * ‖u - v‖ ≤ s * ‖x - v‖ + r * ‖u - y‖ at h
  have hm := mul_le_mul_of_nonneg_right h (norm_nonneg (u - v))
  have h₁ := mul_nonneg hs.le (sq_nonneg (‖u - v‖ - ‖x - v‖))
  have h₂ := mul_nonneg hr.le (sq_nonneg (‖u - v‖ - ‖u - y‖))
  change (s + r) * ‖u - v‖ ^ 2 ≤ s * ‖x - v‖ ^ 2 + r * ‖u - y‖ ^ 2
  nlinarith

noncomputable def edp079KelvinVoigtImplicitStepDomain
    {L : ℝ} (hL : 0 < L) {k d e s : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e) (hs : 0 < s)
    (p : edp079KelvinVoigtDomain hL k d e) : edp079KelvinVoigtDomain hL k d e :=
  ⟨edp079KelvinVoigtImplicitStep hL hk hd he hs p.val,
    ⟨_, edp079_kelvin_voigt_implicit_step_graph hL hk hd he hs p.val⟩⟩

/-- The implicit step commutes with the unbounded generator on its domain. -/
theorem edp079_kelvin_voigt_implicit_step_commutes_generator
    {L : ℝ} (hL : 0 < L) {k d e s : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e) (hs : 0 < s)
    (p : edp079KelvinVoigtDomain hL k d e) :
    edp079KelvinVoigtOperator hL k d e
        (edp079KelvinVoigtImplicitStepDomain hL hk hd he hs p) =
      edp079KelvinVoigtImplicitStep hL hk hd he hs
        (edp079KelvinVoigtOperator hL k d e p) := by
  let J := edp079KelvinVoigtImplicitStep hL hk hd he hs
  let A := edp079KelvinVoigtOperator hL k d e
  have hstep := edp079_kelvin_voigt_implicit_step_graph hL hk hd he hs p.val
  have hdiff := edp079_kelvin_voigt_graph_sub hL k d e hstep
    (edp079_kelvin_voigt_operator_graph hL k d e p)
  have hres : s • (J p.val - p.val) - (s • (J p.val - p.val) - A p) = A p := by
    abel
  obtain ⟨q, hq, hqr⟩ := edp079_kelvin_voigt_resolvent_spec hL hk hd he hs (A p)
  have heq : J p.val - p.val = edp079KelvinVoigtResolvent hL hk hd he hs (A p) :=
    (edp079_kelvin_voigt_graph_resolvent_injective hL hd he hs hdiff hq
      (hres.trans hqr.symm)).1
  have hA : A (edp079KelvinVoigtImplicitStepDomain hL hk hd he hs p) =
      s • (J p.val - p.val) := by
    apply edp079_kelvin_voigt_graph_single_valued hL k d e
    · exact edp079_kelvin_voigt_operator_graph hL k d e _
    · exact hstep
  rw [hA, heq]
  rfl

/-- Iterating the implicit step preserves the graph and commutes with the
generator on its domain. -/
theorem edp079_kelvin_voigt_implicit_iterate_graph
    {L : ℝ} (hL : 0 < L) {k d e s : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e) (hs : 0 < s)
    (p : edp079KelvinVoigtDomain hL k d e) (n : ℕ) :
    ((edp079KelvinVoigtImplicitStep hL hk hd he hs)^[n] p.val,
      (edp079KelvinVoigtImplicitStep hL hk hd he hs)^[n]
        (edp079KelvinVoigtOperator hL k d e p)) ∈ edp079KelvinVoigtGraph hL k d e := by
  let J := edp079KelvinVoigtImplicitStep hL hk hd he hs
  let A := edp079KelvinVoigtOperator hL k d e
  change (J^[n] p.val, J^[n] (A p)) ∈ edp079KelvinVoigtGraph hL k d e
  induction n with
  | zero => simpa only [Function.iterate_zero_apply] using
      edp079_kelvin_voigt_operator_graph hL k d e p
  | succ n ih =>
    let pn : edp079KelvinVoigtDomain hL k d e := ⟨J^[n] p.val, ⟨J^[n] (A p), ih⟩⟩
    have hA : A pn = J^[n] (A p) :=
      edp079_kelvin_voigt_graph_single_valued hL k d e
        (edp079_kelvin_voigt_operator_graph hL k d e pn) ih
    have hcomm := edp079_kelvin_voigt_implicit_step_commutes_generator hL hk hd he hs pn
    rw [hA] at hcomm
    have hg := edp079_kelvin_voigt_operator_graph hL k d e
      (edp079KelvinVoigtImplicitStepDomain hL hk hd he hs pn)
    rw [hcomm] at hg
    simpa only [Function.iterate_succ_apply', edp079KelvinVoigtImplicitStepDomain, pn, J]
      using hg

/-- Each discrete increment is the implicit-step image of the generator
applied to the initial datum. -/
theorem edp079_kelvin_voigt_implicit_iterate_increment
    {L : ℝ} (hL : 0 < L) {k d e s : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e) (hs : 0 < s)
    (p : edp079KelvinVoigtDomain hL k d e) (n : ℕ) :
    s • ((edp079KelvinVoigtImplicitStep hL hk hd he hs)^[n + 1] p.val -
        (edp079KelvinVoigtImplicitStep hL hk hd he hs)^[n] p.val) =
      (edp079KelvinVoigtImplicitStep hL hk hd he hs)^[n + 1]
        (edp079KelvinVoigtOperator hL k d e p) := by
  let J := edp079KelvinVoigtImplicitStep hL hk hd he hs
  let A := edp079KelvinVoigtOperator hL k d e
  have hg := edp079_kelvin_voigt_implicit_iterate_graph hL hk hd he hs p (n + 1)
  have hstep := edp079_kelvin_voigt_implicit_step_graph hL hk hd he hs (J^[n] p.val)
  change (J^[n + 1] p.val, J^[n + 1] (A p)) ∈ edp079KelvinVoigtGraph hL k d e at hg
  change (J (J^[n] p.val), s • (J (J^[n] p.val) - J^[n] p.val)) ∈
    edp079KelvinVoigtGraph hL k d e at hstep
  rw [← Function.iterate_succ_apply' J n p.val] at hstep
  exact (edp079_kelvin_voigt_graph_single_valued hL k d e hstep hg)

/-- A uniform error bound for the discrete generator along a grid controls
the total error in its telescoping displacement. -/
theorem edp079_kelvin_voigt_implicit_iterate_telescope
    {L : ℝ} (hL : 0 < L) {k d e s : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e) (hs : 0 < s)
    (p : edp079KelvinVoigtDomain hL k d e) (N : ℕ) (B : ℝ)
    (hB : ∀ j < N,
      ‖(edp079KelvinVoigtImplicitStep hL hk hd he hs)^[j + 1]
        (edp079KelvinVoigtOperator hL k d e p) -
        edp079KelvinVoigtOperator hL k d e p‖ ≤ B) :
    ‖s • ((edp079KelvinVoigtImplicitStep hL hk hd he hs)^[N] p.val - p.val) -
        (N : ℝ) • edp079KelvinVoigtOperator hL k d e p‖ ≤ (N : ℝ) * B := by
  let J := edp079KelvinVoigtImplicitStep hL hk hd he hs
  let z := edp079KelvinVoigtOperator hL k d e p
  change ‖s • (J^[N] p.val - p.val) - (N : ℝ) • z‖ ≤ (N : ℝ) * B
  induction N with
  | zero =>
    have hz : (0 : ℝ) • z = 0 := zero_smul ℝ z
    simp only [Function.iterate_zero_apply, sub_self, smul_zero, Nat.cast_zero,
      hz, norm_zero, zero_mul, le_refl]
  | succ N ih =>
    have hprevious := ih (fun j hj => hB j (by omega))
    have hnext := hB N (by omega)
    change ‖J^[N + 1] z - z‖ ≤ B at hnext
    have hinc := edp079_kelvin_voigt_implicit_iterate_increment hL hk hd he hs p N
    change s • (J^[N + 1] p.val - J^[N] p.val) = J^[N + 1] z at hinc
    have heq : s • (J^[N + 1] p.val - p.val) - ((N + 1 : ℕ) : ℝ) • z =
        (s • (J^[N] p.val - p.val) - (N : ℝ) • z) +
          (J^[N + 1] z - z) := by
      rw [← hinc]
      have hadd : ((N : ℝ) + 1) • z = (N : ℝ) • z + z := by
        calc
          _ = (N : ℝ) • z + (1 : ℝ) • z := add_smul (N : ℝ) (1 : ℝ) z
          _ = _ := by rw [one_smul]
      simp only [Nat.cast_add, Nat.cast_one, hadd, smul_sub]
      abel
    rw [heq]
    have htri := norm_add_le
      (s • (J^[N] p.val - p.val) - (N : ℝ) • z) (J^[N + 1] z - z)
    push_cast
    nlinarith

/-- Over any finite number of steps, the displacement of a domain element
is bounded by elapsed discrete time times the initial generator norm. -/
theorem edp079_kelvin_voigt_implicit_iterate_displacement_bound
    {L : ℝ} (hL : 0 < L) {k d e s : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e) (hs : 0 < s)
    (p : edp079KelvinVoigtDomain hL k d e) (n : ℕ) :
    s * ‖(edp079KelvinVoigtImplicitStep hL hk hd he hs)^[n] p.val - p.val‖ ≤
      (n : ℝ) * ‖edp079KelvinVoigtOperator hL k d e p‖ := by
  let J := edp079KelvinVoigtImplicitStep hL hk hd he hs
  have hstep : s * ‖J p.val - p.val‖ ≤ ‖edp079KelvinVoigtOperator hL k d e p‖ :=
    edp079_kelvin_voigt_implicit_step_consistent hL hk hd he hs p
  induction n with
  | zero => simp
  | succ n ih =>
    have hcontr : ‖J^[n] (J p.val) - J^[n] p.val‖ ≤ ‖J p.val - p.val‖ :=
      edp079_kelvin_voigt_implicit_iterate_nonexpansive hL hk hd he hs n
        (J p.val) p.val
    have htri : ‖J^[n] (J p.val) - p.val‖ ≤
        ‖J^[n] (J p.val) - J^[n] p.val‖ + ‖J^[n] p.val - p.val‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hmul := mul_le_mul_of_nonneg_left htri hs.le
    change s * ‖J^[n + 1] p.val - p.val‖ ≤ _
    rw [Function.iterate_succ_apply]
    push_cast
    nlinarith

/-- Discrete displacement of arbitrary data, controlled by an approximating
domain element. -/
theorem edp079_kelvin_voigt_implicit_iterate_displacement_dense
    {L : ℝ} (hL : 0 < L) {k d e s : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e) (hs : 0 < s)
    (z : EDP079ScaledPhysicalPhase hL) (q : edp079KelvinVoigtDomain hL k d e)
    (j : ℕ) :
    ‖(edp079KelvinVoigtImplicitStep hL hk hd he hs)^[j] z - z‖ ≤
      2 * ‖z - q.val‖ + ((j : ℝ) / s) * ‖edp079KelvinVoigtOperator hL k d e q‖ := by
  let J := edp079KelvinVoigtImplicitStep hL hk hd he hs
  have hcontr := edp079_kelvin_voigt_implicit_iterate_nonexpansive hL hk hd he hs j z q.val
  have hq := edp079_kelvin_voigt_implicit_iterate_displacement_bound hL hk hd he hs q j
  have hq' : ‖J^[j] q.val - q.val‖ ≤
      ((j : ℝ) / s) * ‖edp079KelvinVoigtOperator hL k d e q‖ := by
    apply le_of_mul_le_mul_right ?_ hs
    have heq : ((j : ℝ) / s) * ‖edp079KelvinVoigtOperator hL k d e q‖ * s =
        (j : ℝ) * ‖edp079KelvinVoigtOperator hL k d e q‖ := by field_simp
    rw [heq]
    nlinarith
  have htri : ‖J^[j] z - z‖ ≤ ‖J^[j] z - J^[j] q.val‖ +
      (‖J^[j] q.val - q.val‖ + ‖q.val - z‖) := by
    calc
      _ ≤ ‖J^[j] z - J^[j] q.val‖ + ‖J^[j] q.val - z‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by
        have h := norm_sub_le_norm_sub_add_norm_sub (J^[j] q.val) q.val z
        linarith
  rw [norm_sub_rev q.val z] at htri
  change ‖J^[j] z - J^[j] q.val‖ ≤ ‖z - q.val‖ at hcontr
  change ‖J^[j] z - z‖ ≤ _
  linarith

/-- Uniform time-translation estimate for all discrete trajectories starting
in the generator domain. -/
theorem edp079_kelvin_voigt_implicit_iterate_time_bound
    {L : ℝ} (hL : 0 < L) {k d e s : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e) (hs : 0 < s)
    (p : edp079KelvinVoigtDomain hL k d e) (n m : ℕ) :
    s * ‖(edp079KelvinVoigtImplicitStep hL hk hd he hs)^[n + m] p.val -
        (edp079KelvinVoigtImplicitStep hL hk hd he hs)^[n] p.val‖ ≤
      (m : ℝ) * ‖edp079KelvinVoigtOperator hL k d e p‖ := by
  let J := edp079KelvinVoigtImplicitStep hL hk hd he hs
  change s * ‖J^[n + m] p.val - J^[n] p.val‖ ≤ _
  rw [Function.iterate_add_apply]
  have h := edp079_kelvin_voigt_implicit_iterate_nonexpansive hL hk hd he hs n
    (J^[m] p.val) p.val
  have hb := edp079_kelvin_voigt_implicit_iterate_displacement_bound hL hk hd he hs p m
  exact (mul_le_mul_of_nonneg_left h hs.le).trans hb

/-- Squared single-grid displacement estimate on the generator domain. -/
theorem edp079_kelvin_voigt_implicit_iterate_displacement_sq
    {L : ℝ} (hL : 0 < L) {k d e s : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e) (hs : 0 < s)
    (p : edp079KelvinVoigtDomain hL k d e) (n : ℕ) :
    ‖(edp079KelvinVoigtImplicitStep hL hk hd he hs)^[n] p.val - p.val‖ ^ 2 ≤
      ((n : ℝ) / s) ^ 2 * ‖edp079KelvinVoigtOperator hL k d e p‖ ^ 2 := by
  have hb := edp079_kelvin_voigt_implicit_iterate_displacement_bound hL hk hd he hs p n
  have hn : ‖(edp079KelvinVoigtImplicitStep hL hk hd he hs)^[n] p.val - p.val‖ ≤
      (n : ℝ) * ‖edp079KelvinVoigtOperator hL k d e p‖ / s := by
    apply (le_div_iff₀ hs).2
    nlinarith
  have hq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hn
  calc
    _ ≤ ((n : ℝ) * ‖edp079KelvinVoigtOperator hL k d e p‖ / s) ^ 2 := hq
    _ = _ := by ring

/-- Quadratic discrepancy of two implicit Euler grids, expressed in their
elapsed times and time steps. -/
noncomputable def edp079EulerGridError (s r : ℝ) (n m : ℕ) : ℝ :=
  ((n : ℝ) / s - (m : ℝ) / r) ^ 2 +
    (n : ℝ) / s ^ 2 + (m : ℝ) / r ^ 2

private theorem euler_grid_error_recurrence {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (n m : ℕ) :
    (s + r) * edp079EulerGridError s r (n + 1) (m + 1) =
      s * edp079EulerGridError s r n (m + 1) +
        r * edp079EulerGridError s r (n + 1) m := by
  unfold edp079EulerGridError
  push_cast
  field_simp
  ring

/-- Quantitative comparison of arbitrary implicit Euler grids for initial
data in the generator domain. -/
theorem edp079_kelvin_voigt_implicit_two_grid_error
    {L : ℝ} (hL : 0 < L) {k d e s r : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e) (hs : 0 < s) (hr : 0 < r)
    (p : edp079KelvinVoigtDomain hL k d e) (n m : ℕ) :
    ‖(edp079KelvinVoigtImplicitStep hL hk hd he hs)^[n] p.val -
        (edp079KelvinVoigtImplicitStep hL hk hd he hr)^[m] p.val‖ ^ 2 ≤
      edp079EulerGridError s r n m * ‖edp079KelvinVoigtOperator hL k d e p‖ ^ 2 := by
  let Js := edp079KelvinVoigtImplicitStep hL hk hd he hs
  let Jr := edp079KelvinVoigtImplicitStep hL hk hd he hr
  let K := ‖edp079KelvinVoigtOperator hL k d e p‖
  have hbaseS (n : ℕ) : ‖Js^[n] p.val - p.val‖ ^ 2 ≤ ((n : ℝ) / s) ^ 2 * K ^ 2 :=
    edp079_kelvin_voigt_implicit_iterate_displacement_sq hL hk hd he hs p n
  have hbaseR (m : ℕ) : ‖Jr^[m] p.val - p.val‖ ^ 2 ≤ ((m : ℝ) / r) ^ 2 * K ^ 2 :=
    edp079_kelvin_voigt_implicit_iterate_displacement_sq hL hk hd he hr p m
  change ‖Js^[n] p.val - Jr^[m] p.val‖ ^ 2 ≤ edp079EulerGridError s r n m * K ^ 2
  induction n generalizing m with
  | zero =>
    simp only [Function.iterate_zero_apply]
    rw [norm_sub_rev]
    have hb := hbaseR m
    have hnonneg : 0 ≤ ((m : ℝ) / r ^ 2) * K ^ 2 := by positivity
    simp only [edp079EulerGridError, Nat.cast_zero, zero_div, zero_sub]
    nlinarith
  | succ n ih =>
    induction m with
    | zero =>
      simp only [Function.iterate_zero_apply]
      have hb := hbaseS (n + 1)
      have hnonneg : 0 ≤ (((n + 1 : ℕ) : ℝ) / s ^ 2) * K ^ 2 := by positivity
      simp only [edp079EulerGridError, Nat.cast_zero, zero_div, sub_zero, add_zero]
      nlinarith
    | succ m ihm =>
      have hg := edp079_kelvin_voigt_implicit_step_two_grid_sq hL hk hd he hs hr
        (Js^[n] p.val) (Jr^[m] p.val)
      change (s + r) * ‖Js (Js^[n] p.val) - Jr (Jr^[m] p.val)‖ ^ 2 ≤
        s * ‖Js^[n] p.val - Jr (Jr^[m] p.val)‖ ^ 2 +
          r * ‖Js (Js^[n] p.val) - Jr^[m] p.val‖ ^ 2 at hg
      rw [← Function.iterate_succ_apply' Js n p.val,
        ← Function.iterate_succ_apply' Jr m p.val] at hg
      have hleft := mul_le_mul_of_nonneg_left (ih (m + 1)) hs.le
      have hright := mul_le_mul_of_nonneg_left ihm hr.le
      have herr := euler_grid_error_recurrence hs hr n m
      have htotal : (s + r) * ‖Js^[n + 1] p.val - Jr^[m + 1] p.val‖ ^ 2 ≤
          (s + r) * (edp079EulerGridError s r (n + 1) (m + 1) * K ^ 2) := by
        rw [← mul_assoc, herr, add_mul]
        nlinarith
      exact le_of_mul_le_mul_left htotal (by linarith)

/-- Uniform-grid implicit Euler approximation at a positive final time. -/
noncomputable def edp079KelvinVoigtEulerApprox
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (t : ℝ) (ht : 0 < t) (n : ℕ) (x : EDP079ScaledPhysicalPhase hL) :
    EDP079ScaledPhysicalPhase hL :=
  (edp079KelvinVoigtImplicitStep hL hk hd he
    (show 0 < ((n + 1 : ℕ) : ℝ) / t by positivity))^[n + 1] x

noncomputable def edp079KelvinVoigtEulerApproxLinear
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (t : ℝ) (ht : 0 < t) (n : ℕ) : Module.End ℝ (EDP079ScaledPhysicalPhase hL) :=
  (edp079KelvinVoigtImplicitStepLinear hL hk hd he
    (show 0 < ((n + 1 : ℕ) : ℝ) / t by positivity)) ^ (n + 1)

theorem edp079_kelvin_voigt_euler_approx_linear_apply
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (t : ℝ) (ht : 0 < t) (n : ℕ) (x : EDP079ScaledPhysicalPhase hL) :
    edp079KelvinVoigtEulerApproxLinear hL hk hd he t ht n x =
      edp079KelvinVoigtEulerApprox hL hk hd he t ht n x := by
  simp only [edp079KelvinVoigtEulerApproxLinear, Module.End.coe_pow,
    edp079KelvinVoigtImplicitStepLinear, LinearMap.coe_mk, AddHom.coe_mk,
    edp079KelvinVoigtEulerApprox]

/-- Refining any two uniform grids at the same positive time gives a
quantitative squared error for initial data in the generator domain. -/
theorem edp079_kelvin_voigt_euler_approx_error
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (t : ℝ) (ht : 0 < t) (p : edp079KelvinVoigtDomain hL k d e) (n m : ℕ) :
    ‖edp079KelvinVoigtEulerApprox hL hk hd he t ht n p.val -
        edp079KelvinVoigtEulerApprox hL hk hd he t ht m p.val‖ ^ 2 ≤
      (t ^ 2 / ((n + 1 : ℕ) : ℝ) + t ^ 2 / ((m + 1 : ℕ) : ℝ)) *
        ‖edp079KelvinVoigtOperator hL k d e p‖ ^ 2 := by
  have hs : 0 < ((n + 1 : ℕ) : ℝ) / t := by positivity
  have hr : 0 < ((m + 1 : ℕ) : ℝ) / t := by positivity
  have h := edp079_kelvin_voigt_implicit_two_grid_error hL hk hd he hs hr p (n + 1) (m + 1)
  change ‖edp079KelvinVoigtEulerApprox hL hk hd he t ht n p.val -
      edp079KelvinVoigtEulerApprox hL hk hd he t ht m p.val‖ ^ 2 ≤ _ at h
  have herr : edp079EulerGridError (((n + 1 : ℕ) : ℝ) / t)
      (((m + 1 : ℕ) : ℝ) / t) (n + 1) (m + 1) =
      t ^ 2 / ((n + 1 : ℕ) : ℝ) + t ^ 2 / ((m + 1 : ℕ) : ℝ) := by
    have hn : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have hm : (((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have ht0 : t ≠ 0 := ne_of_gt ht
    unfold edp079EulerGridError
    field_simp
    ring
  rwa [herr] at h

/-- The Euler approximations are nonexpansive in the initial phase. -/
theorem edp079_kelvin_voigt_euler_approx_nonexpansive
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (t : ℝ) (ht : 0 < t) (n : ℕ) (x y : EDP079ScaledPhysicalPhase hL) :
    ‖edp079KelvinVoigtEulerApprox hL hk hd he t ht n x -
      edp079KelvinVoigtEulerApprox hL hk hd he t ht n y‖ ≤ ‖x - y‖ := by
  exact edp079_kelvin_voigt_implicit_iterate_nonexpansive hL hk hd he
    (show 0 < ((n + 1 : ℕ) : ℝ) / t by positivity) (n + 1) x y

/-- The Euler approximations form a Cauchy sequence on the generator domain. -/
theorem edp079_kelvin_voigt_euler_approx_cauchy_domain
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (t : ℝ) (ht : 0 < t) (p : edp079KelvinVoigtDomain hL k d e) :
    CauchySeq (fun n => edp079KelvinVoigtEulerApprox hL hk hd he t ht n p.val) := by
  let K := ‖edp079KelvinVoigtOperator hL k d e p‖
  have hlim : Tendsto (fun n : ℕ => (t ^ 2 * K ^ 2) / ((n : ℝ) + 1))
      atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t ^ 2 * K ^ 2)
  apply Metric.cauchySeq_iff.mpr
  intro δ hδ
  have hδsq : 0 < δ ^ 2 / 2 := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hδsq))
  refine ⟨N, ?_⟩
  intro n hn m hm
  have hn' := hN n hn
  have hm' := hN m hm
  have h := edp079_kelvin_voigt_euler_approx_error hL hk hd he t ht p n m
  change ‖edp079KelvinVoigtEulerApprox hL hk hd he t ht n p.val -
      edp079KelvinVoigtEulerApprox hL hk hd he t ht m p.val‖ ^ 2 ≤
      (t ^ 2 / ((n + 1 : ℕ) : ℝ) + t ^ 2 / ((m + 1 : ℕ) : ℝ)) * K ^ 2 at h
  simp only [Nat.cast_add, Nat.cast_one] at h
  have hid : (t ^ 2 / ((n : ℝ) + 1) + t ^ 2 / ((m : ℝ) + 1)) * K ^ 2 =
      (t ^ 2 * K ^ 2) / ((n : ℝ) + 1) + (t ^ 2 * K ^ 2) / ((m : ℝ) + 1) := by
    ring
  rw [hid] at h
  rw [dist_eq_norm]
  have hnrm := norm_nonneg (edp079KelvinVoigtEulerApprox hL hk hd he t ht n p.val -
    edp079KelvinVoigtEulerApprox hL hk hd he t ht m p.val)
  nlinarith

/-- Density and nonexpansiveness extend Euler Cauchy convergence to every
initial phase. -/
theorem edp079_kelvin_voigt_euler_approx_cauchy
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (t : ℝ) (ht : 0 < t) (x : EDP079ScaledPhysicalPhase hL) :
    CauchySeq (fun n => edp079KelvinVoigtEulerApprox hL hk hd he t ht n x) := by
  apply Metric.cauchySeq_iff.mpr
  intro δ hδ
  have hδ3 : 0 < δ / 3 := by positivity
  obtain ⟨y, hy, hxy⟩ :=
    (edp079_kelvin_voigt_graph_domain_dense hL (ne_of_gt hk)).exists_dist_lt x hδ3
  let p : edp079KelvinVoigtDomain hL k d e := ⟨y, hy⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp
    (edp079_kelvin_voigt_euler_approx_cauchy_domain hL hk hd he t ht p) (δ / 3) hδ3
  refine ⟨N, ?_⟩
  intro n hn m hm
  let E := edp079KelvinVoigtEulerApprox hL hk hd he t ht
  have hclose : ‖x - y‖ < δ / 3 := by simpa [dist_eq_norm] using hxy
  have hmid : ‖E n y - E m y‖ < δ / 3 := by
    simpa [dist_eq_norm, p, E] using hN n hn m hm
  have hleft := edp079_kelvin_voigt_euler_approx_nonexpansive hL hk hd he t ht n x y
  have hright := edp079_kelvin_voigt_euler_approx_nonexpansive hL hk hd he t ht m y x
  have htri : ‖E n x - E m x‖ ≤ ‖E n x - E n y‖ +
      (‖E n y - E m y‖ + ‖E m y - E m x‖) := by
    calc
      _ ≤ ‖E n x - E n y‖ + ‖E n y - E m x‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by
        have hh := norm_sub_le_norm_sub_add_norm_sub (E n y) (E m y) (E m x)
        linarith
  rw [dist_eq_norm]
  change ‖E n x - E m x‖ < δ
  rw [norm_sub_rev y x] at hright
  nlinarith

/-- A fixed positive time has a strong Euler limit for every initial phase. -/
theorem edp079_kelvin_voigt_euler_approx_converges
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (t : ℝ) (ht : 0 < t) (x : EDP079ScaledPhysicalPhase hL) :
    ∃ y, Tendsto (fun n => edp079KelvinVoigtEulerApprox hL hk hd he t ht n x)
      atTop (𝓝 y) :=
  cauchySeq_tendsto_of_complete
    (edp079_kelvin_voigt_euler_approx_cauchy hL hk hd he t ht x)

/-- Strong Euler limit at positive times, extended by the identity at
nonpositive times. No semigroup law is asserted by this definition. -/
noncomputable def edp079KelvinVoigtEulerLimit
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (t : ℝ) (x : EDP079ScaledPhysicalPhase hL) : EDP079ScaledPhysicalPhase hL :=
  if ht : 0 < t then
    Classical.choose (edp079_kelvin_voigt_euler_approx_converges hL hk hd he t ht x)
  else x

theorem edp079_kelvin_voigt_euler_tendsto_limit
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (t : ℝ) (ht : 0 < t) (x : EDP079ScaledPhysicalPhase hL) :
    Tendsto (fun n => edp079KelvinVoigtEulerApprox hL hk hd he t ht n x) atTop
      (𝓝 (edp079KelvinVoigtEulerLimit hL hk hd he t x)) := by
  simpa only [edp079KelvinVoigtEulerLimit, dite_eq_left ht] using
    Classical.choose_spec (edp079_kelvin_voigt_euler_approx_converges hL hk hd he t ht x)

/-- The Euler difference quotient is controlled uniformly in the grid by
any domain approximation of the initial generator value. -/
theorem edp079_kelvin_voigt_euler_approx_difference_quotient
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    {t : ℝ} (ht : 0 < t) (p q : edp079KelvinVoigtDomain hL k d e) (n : ℕ) :
    ‖t⁻¹ • (edp079KelvinVoigtEulerApprox hL hk hd he t ht n p.val - p.val) -
        edp079KelvinVoigtOperator hL k d e p‖ ≤
      2 * ‖edp079KelvinVoigtOperator hL k d e p - q.val‖ +
        t * ‖edp079KelvinVoigtOperator hL k d e q‖ := by
  let N := n + 1
  let s : ℝ := (N : ℝ) / t
  let J := edp079KelvinVoigtImplicitStep hL hk hd he
    (show 0 < s by dsimp [s, N]; positivity)
  let z := edp079KelvinVoigtOperator hL k d e p
  let K := ‖edp079KelvinVoigtOperator hL k d e q‖
  let B := 2 * ‖z - q.val‖ + t * K
  have hN : 0 < (N : ℝ) := by dsimp [N]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have hst : s * t = (N : ℝ) := by dsimp [s]; field_simp
  have hB (j : ℕ) (hj : j < N) : ‖J^[j + 1] z - z‖ ≤ B := by
    have h := edp079_kelvin_voigt_implicit_iterate_displacement_dense hL hk hd he hs z q (j + 1)
    change ‖J^[j + 1] z - z‖ ≤ 2 * ‖z - q.val‖ +
      (((j + 1 : ℕ) : ℝ) / s) * K at h
    have hjN : (((j + 1 : ℕ) : ℝ)) ≤ (N : ℝ) := by exact_mod_cast (show j + 1 ≤ N by omega)
    have htime : (((j + 1 : ℕ) : ℝ) / s) ≤ t := (div_le_iff₀ hs).2 (by nlinarith)
    have hmul := mul_le_mul_of_nonneg_right htime (show 0 ≤ K by dsimp [K]; positivity)
    exact h.trans (by dsimp [B]; linarith)
  have htel := edp079_kelvin_voigt_implicit_iterate_telescope hL hk hd he hs p N B hB
  change ‖s • (J^[N] p.val - p.val) - (N : ℝ) • z‖ ≤ (N : ℝ) * B at htel
  have heq : s • (J^[N] p.val - p.val) - (N : ℝ) • z =
      (N : ℝ) • (t⁻¹ • (J^[N] p.val - p.val) - z) := by
    have hs' : s = (N : ℝ) * t⁻¹ := by dsimp [s]; ring
    rw [smul_sub (N : ℝ) (t⁻¹ • (J^[N] p.val - p.val)) z, ← smul_assoc, smul_eq_mul]
    rw [hs']
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hN] at htel
  have hresult := le_of_mul_le_mul_left htel hN
  change ‖t⁻¹ • (J^[N] p.val - p.val) - z‖ ≤ B
  exact hresult

theorem edp079_kelvin_voigt_euler_limit_difference_quotient_bound
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    {t : ℝ} (ht : 0 < t) (p q : edp079KelvinVoigtDomain hL k d e) :
    ‖t⁻¹ • (edp079KelvinVoigtEulerLimit hL hk hd he t p.val - p.val) -
        edp079KelvinVoigtOperator hL k d e p‖ ≤
      2 * ‖edp079KelvinVoigtOperator hL k d e p - q.val‖ +
        t * ‖edp079KelvinVoigtOperator hL k d e q‖ := by
  have hlim := (((tendsto_const_nhds (x := t⁻¹)).smul
    ((edp079_kelvin_voigt_euler_tendsto_limit hL hk hd he t ht p.val).sub_const p.val)).sub_const
      (edp079KelvinVoigtOperator hL k d e p)).norm
  exact le_of_tendsto' hlim
    (fun n => edp079_kelvin_voigt_euler_approx_difference_quotient hL hk hd he ht p q n)

/-- Every element of the graph domain has the expected right derivative at
zero under the Euler semigroup. -/
theorem edp079_kelvin_voigt_euler_limit_generator_tendsto
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (p : edp079KelvinVoigtDomain hL k d e) :
    Tendsto (fun t : ℝ => t⁻¹ •
        (edp079KelvinVoigtEulerLimit hL hk hd he t p.val - p.val))
      (𝓝[Set.Ioi 0] 0) (𝓝 (edp079KelvinVoigtOperator hL k d e p)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨y, hy, hxy⟩ :=
    (edp079_kelvin_voigt_graph_domain_dense hL (ne_of_gt hk)).exists_dist_lt
      (edp079KelvinVoigtOperator hL k d e p) hε4
  let q : edp079KelvinVoigtDomain hL k d e := ⟨y, hy⟩
  let K := ‖edp079KelvinVoigtOperator hL k d e q‖
  let δ := ε / (4 * (K + 1))
  have hδ : 0 < δ := by dsimp [δ, K]; positivity
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ)]
    with t ht htδ
  have htpos : 0 < t := ht
  have htlt : t < δ := (le_abs_self t).trans_lt (by simpa [Metric.mem_ball, Real.dist_eq] using htδ)
  have hclose : ‖edp079KelvinVoigtOperator hL k d e p - q.val‖ < ε / 4 := by
    simpa [dist_eq_norm, q] using hxy
  have hbound := edp079_kelvin_voigt_euler_limit_difference_quotient_bound hL hk hd he htpos p q
  have hK : 0 ≤ K := norm_nonneg _
  have hδeq : δ * (K + 1) = ε / 4 := by dsimp [δ]; field_simp
  have hmul := mul_lt_mul_of_pos_right htlt (show 0 < K + 1 by linarith)
  rw [dist_eq_norm]
  change ‖t⁻¹ • (edp079KelvinVoigtEulerLimit hL hk hd he t p.val - p.val) -
    edp079KelvinVoigtOperator hL k d e p‖ < ε
  change ‖t⁻¹ • (edp079KelvinVoigtEulerLimit hL hk hd he t p.val - p.val) -
    edp079KelvinVoigtOperator hL k d e p‖ ≤
      2 * ‖edp079KelvinVoigtOperator hL k d e p - q.val‖ + t * K at hbound
  nlinarith

theorem edp079_kelvin_voigt_euler_limit_add
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (t : ℝ) (x y : EDP079ScaledPhysicalPhase hL) :
    edp079KelvinVoigtEulerLimit hL hk hd he t (x + y) =
      edp079KelvinVoigtEulerLimit hL hk hd he t x +
        edp079KelvinVoigtEulerLimit hL hk hd he t y := by
  by_cases ht : 0 < t
  · have hxy := edp079_kelvin_voigt_euler_tendsto_limit hL hk hd he t ht (x + y)
    have hsum := (edp079_kelvin_voigt_euler_tendsto_limit hL hk hd he t ht x).add
      (edp079_kelvin_voigt_euler_tendsto_limit hL hk hd he t ht y)
    apply tendsto_nhds_unique hxy
    convert hsum using 1
    funext n
    simpa only [edp079_kelvin_voigt_euler_approx_linear_apply] using
      (edp079KelvinVoigtEulerApproxLinear hL hk hd he t ht n).map_add x y
  · simp [edp079KelvinVoigtEulerLimit, ht]

theorem edp079_kelvin_voigt_euler_limit_smul
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (t a : ℝ) (x : EDP079ScaledPhysicalPhase hL) :
    edp079KelvinVoigtEulerLimit hL hk hd he t (a • x) =
      a • edp079KelvinVoigtEulerLimit hL hk hd he t x := by
  by_cases ht : 0 < t
  · have hax := edp079_kelvin_voigt_euler_tendsto_limit hL hk hd he t ht (a • x)
    have hsmul := (tendsto_const_nhds (x := a)).smul
      (edp079_kelvin_voigt_euler_tendsto_limit hL hk hd he t ht x)
    apply tendsto_nhds_unique hax
    convert hsmul using 1
    funext n
    simpa only [edp079_kelvin_voigt_euler_approx_linear_apply] using
      (edp079KelvinVoigtEulerApproxLinear hL hk hd he t ht n).map_smul a x
  · simp [edp079KelvinVoigtEulerLimit, ht]

/-- Linear realization of the strongly continuous contraction family. -/
noncomputable def edp079KelvinVoigtEulerLimitLinear
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e) (t : ℝ) :
    Module.End ℝ (EDP079ScaledPhysicalPhase hL) where
  toFun := edp079KelvinVoigtEulerLimit hL hk hd he t
  map_add' := edp079_kelvin_voigt_euler_limit_add hL hk hd he t
  map_smul' := edp079_kelvin_voigt_euler_limit_smul hL hk hd he t

theorem edp079_kelvin_voigt_euler_limit_nonexpansive
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (t : ℝ) (x y : EDP079ScaledPhysicalPhase hL) :
    ‖edp079KelvinVoigtEulerLimit hL hk hd he t x -
      edp079KelvinVoigtEulerLimit hL hk hd he t y‖ ≤ ‖x - y‖ := by
  by_cases ht : 0 < t
  · have hx := edp079_kelvin_voigt_euler_tendsto_limit hL hk hd he t ht x
    have hy := edp079_kelvin_voigt_euler_tendsto_limit hL hk hd he t ht y
    exact le_of_tendsto' (hx.sub hy).norm
      (fun n => edp079_kelvin_voigt_euler_approx_nonexpansive hL hk hd he t ht n x y)
  · simp [edp079KelvinVoigtEulerLimit, ht]

/-- Rate of convergence of each uniform grid to its Euler limit, for data
in the generator domain. -/
theorem edp079_kelvin_voigt_euler_limit_error
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (t : ℝ) (ht : 0 < t) (p : edp079KelvinVoigtDomain hL k d e) (n : ℕ) :
    ‖edp079KelvinVoigtEulerApprox hL hk hd he t ht n p.val -
        edp079KelvinVoigtEulerLimit hL hk hd he t p.val‖ ^ 2 ≤
      (t ^ 2 / ((n + 1 : ℕ) : ℝ)) * ‖edp079KelvinVoigtOperator hL k d e p‖ ^ 2 := by
  have hl := edp079_kelvin_voigt_euler_tendsto_limit hL hk hd he t ht p.val
  have hr : Tendsto (fun m : ℕ =>
      (t ^ 2 / ((n + 1 : ℕ) : ℝ) + t ^ 2 / ((m + 1 : ℕ) : ℝ)) *
        ‖edp079KelvinVoigtOperator hL k d e p‖ ^ 2) atTop
      (𝓝 ((t ^ 2 / ((n + 1 : ℕ) : ℝ)) *
        ‖edp079KelvinVoigtOperator hL k d e p‖ ^ 2)) := by
    have hzero : Tendsto (fun m : ℕ => t ^ 2 / ((m : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t ^ 2)
    simpa only [Nat.cast_add, Nat.cast_one, add_zero] using
      (tendsto_const_nhds.add hzero).mul_const (‖edp079KelvinVoigtOperator hL k d e p‖ ^ 2)
  exact le_of_tendsto_of_tendsto' ((tendsto_const_nhds.sub hl).norm.pow 2) hr
    (fun m => edp079_kelvin_voigt_euler_approx_error hL hk hd he t ht p n m)

/-- Quantitative displacement from initial data in the generator domain. -/
theorem edp079_kelvin_voigt_euler_limit_displacement
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (t : ℝ) (ht : 0 ≤ t) (p : edp079KelvinVoigtDomain hL k d e) :
    ‖edp079KelvinVoigtEulerLimit hL hk hd he t p.val - p.val‖ ≤
      t * ‖edp079KelvinVoigtOperator hL k d e p‖ := by
  by_cases ht' : 0 < t
  · apply le_of_tendsto'
      ((edp079_kelvin_voigt_euler_tendsto_limit hL hk hd he t ht' p.val).sub_const p.val).norm
    intro n
    have hs : 0 < ((n + 1 : ℕ) : ℝ) / t := by positivity
    have h := edp079_kelvin_voigt_implicit_iterate_displacement_bound hL hk hd he hs p (n + 1)
    change (((n + 1 : ℕ) : ℝ) / t) *
      ‖edp079KelvinVoigtEulerApprox hL hk hd he t ht' n p.val - p.val‖ ≤ _ at h
    have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left h ht
    have heq : t * (((n + 1 : ℕ) : ℝ) / t) = ((n + 1 : ℕ) : ℝ) := by
      field_simp
    rw [← mul_assoc, heq] at hmul
    exact le_of_mul_le_mul_left (by nlinarith) hn
  · have hz : t = 0 := le_antisymm (le_of_not_gt ht') ht
    simp [edp079KelvinVoigtEulerLimit, hz]

/-- The Euler limit is strongly continuous at zero on the entire phase space. -/
theorem edp079_kelvin_voigt_euler_limit_tendsto_zero
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (x : EDP079ScaledPhysicalPhase hL) :
    Tendsto (fun t : ℝ => edp079KelvinVoigtEulerLimit hL hk hd he t x)
      (𝓝 0) (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨y, hy, hxy⟩ :=
    (edp079_kelvin_voigt_graph_domain_dense hL (ne_of_gt hk)).exists_dist_lt x hε3
  let p : edp079KelvinVoigtDomain hL k d e := ⟨y, hy⟩
  let K := ‖edp079KelvinVoigtOperator hL k d e p‖
  let δ := ε / (3 * (K + 1))
  have hδ : 0 < δ := by dsimp [δ, K]; positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
  have htδ : |t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
  have hxy' : ‖x - y‖ < ε / 3 := by simpa [dist_eq_norm] using hxy
  have hmid : ‖edp079KelvinVoigtEulerLimit hL hk hd he t y - y‖ < ε / 3 := by
    by_cases htpos : 0 < t
    · have hbound := edp079_kelvin_voigt_euler_limit_displacement hL hk hd he t htpos.le p
      change ‖edp079KelvinVoigtEulerLimit hL hk hd he t y - y‖ ≤ t * K at hbound
      have hK : 0 ≤ K := norm_nonneg _
      have htk : t * K < ε / 3 := by
        have hδeq : δ * (K + 1) = ε / 3 := by
          dsimp [δ]
          field_simp
        have htlt : t < δ := (le_abs_self t).trans_lt htδ
        have hmul := mul_lt_mul_of_pos_right htlt (show 0 < K + 1 by linarith)
        nlinarith
      exact hbound.trans_lt htk
    · simp [edp079KelvinVoigtEulerLimit, htpos, hε3]
  have hcontr := edp079_kelvin_voigt_euler_limit_nonexpansive hL hk hd he t x y
  have htri : ‖edp079KelvinVoigtEulerLimit hL hk hd he t x - x‖ ≤
      ‖edp079KelvinVoigtEulerLimit hL hk hd he t x -
        edp079KelvinVoigtEulerLimit hL hk hd he t y‖ +
      (‖edp079KelvinVoigtEulerLimit hL hk hd he t y - y‖ + ‖y - x‖) := by
    calc
      _ ≤ ‖edp079KelvinVoigtEulerLimit hL hk hd he t x -
          edp079KelvinVoigtEulerLimit hL hk hd he t y‖ +
          ‖edp079KelvinVoigtEulerLimit hL hk hd he t y - x‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by
        have hh := norm_sub_le_norm_sub_add_norm_sub
          (edp079KelvinVoigtEulerLimit hL hk hd he t y) y x
        linarith
  rw [dist_eq_norm]
  rw [norm_sub_rev y x] at htri
  linarith

/-- On the generator domain the positive-time Euler limit is Lipschitz in
time, with constant the generator norm. -/
theorem edp079_kelvin_voigt_euler_limit_time_bound
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (p : edp079KelvinVoigtDomain hL k d e) :
    ‖edp079KelvinVoigtEulerLimit hL hk hd he t p.val -
        edp079KelvinVoigtEulerLimit hL hk hd he u p.val‖ ≤
      |t - u| * ‖edp079KelvinVoigtOperator hL k d e p‖ := by
  let K := ‖edp079KelvinVoigtOperator hL k d e p‖
  have hgrid (n : ℕ) :
      ‖edp079KelvinVoigtEulerApprox hL hk hd he t ht n p.val -
          edp079KelvinVoigtEulerApprox hL hk hd he u hu n p.val‖ ^ 2 ≤
        ((t - u) ^ 2 + (t ^ 2 + u ^ 2) / ((n : ℝ) + 1)) * K ^ 2 := by
    have hs : 0 < ((n + 1 : ℕ) : ℝ) / t := by positivity
    have hr : 0 < ((n + 1 : ℕ) : ℝ) / u := by positivity
    have h := edp079_kelvin_voigt_implicit_two_grid_error hL hk hd he hs hr p (n + 1) (n + 1)
    change ‖edp079KelvinVoigtEulerApprox hL hk hd he t ht n p.val -
        edp079KelvinVoigtEulerApprox hL hk hd he u hu n p.val‖ ^ 2 ≤
      edp079EulerGridError _ _ _ _ * K ^ 2 at h
    have herr : edp079EulerGridError (((n + 1 : ℕ) : ℝ) / t)
        (((n + 1 : ℕ) : ℝ) / u) (n + 1) (n + 1) =
        (t - u) ^ 2 + (t ^ 2 + u ^ 2) / ((n : ℝ) + 1) := by
      have hn : (0 : ℝ) < ((n : ℝ) + 1) := by positivity
      have ht0 : t ≠ 0 := ne_of_gt ht
      have hu0 : u ≠ 0 := ne_of_gt hu
      unfold edp079EulerGridError
      push_cast
      field_simp
      ring
    rwa [herr] at h
  have hzero : Tendsto (fun n : ℕ => (t ^ 2 + u ^ 2) / ((n : ℝ) + 1))
      atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t ^ 2 + u ^ 2)
  have hright : Tendsto (fun n : ℕ =>
      ((t - u) ^ 2 + (t ^ 2 + u ^ 2) / ((n : ℝ) + 1)) * K ^ 2)
      atTop (𝓝 ((t - u) ^ 2 * K ^ 2)) := by
    simpa only [add_zero] using (tendsto_const_nhds.add hzero).mul_const (K ^ 2)
  have htend := edp079_kelvin_voigt_euler_tendsto_limit hL hk hd he t ht p.val
  have huend := edp079_kelvin_voigt_euler_tendsto_limit hL hk hd he u hu p.val
  have hsq := le_of_tendsto_of_tendsto' ((htend.sub huend).norm.pow 2) hright hgrid
  have hrnonneg : 0 ≤ |t - u| * K := by positivity
  apply (sq_le_sq₀ (norm_nonneg _) hrnonneg).mp
  simpa only [mul_pow, sq_abs] using hsq

/-- The identity extension to nonpositive times preserves the same time
Lipschitz bound on domain elements. -/
theorem edp079_kelvin_voigt_euler_limit_time_bound_all
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (t u : ℝ) (p : edp079KelvinVoigtDomain hL k d e) :
    ‖edp079KelvinVoigtEulerLimit hL hk hd he t p.val -
        edp079KelvinVoigtEulerLimit hL hk hd he u p.val‖ ≤
      |t - u| * ‖edp079KelvinVoigtOperator hL k d e p‖ := by
  by_cases ht : 0 < t
  · by_cases hu : 0 < u
    · exact edp079_kelvin_voigt_euler_limit_time_bound hL hk hd he ht hu p
    · have h := edp079_kelvin_voigt_euler_limit_displacement hL hk hd he t ht.le p
      have htu : t ≤ |t - u| := by
        have hh := le_abs_self (t - u)
        linarith [le_of_not_gt hu]
      have hb := mul_le_mul_of_nonneg_right htu
        (norm_nonneg (edp079KelvinVoigtOperator hL k d e p))
      simpa only [edp079KelvinVoigtEulerLimit, dite_eq_right hu] using h.trans hb
  · by_cases hu : 0 < u
    · have h := edp079_kelvin_voigt_euler_limit_displacement hL hk hd he u hu.le p
      have hut : u ≤ |t - u| := by
        have hh := neg_le_abs (t - u)
        linarith [le_of_not_gt ht]
      have hb := mul_le_mul_of_nonneg_right hut
        (norm_nonneg (edp079KelvinVoigtOperator hL k d e p))
      have h' := h.trans hb
      rw [norm_sub_rev] at h'
      simpa only [edp079KelvinVoigtEulerLimit, dite_eq_right ht] using h'
    · simp only [edp079KelvinVoigtEulerLimit, dite_eq_right ht, dite_eq_right hu,
        sub_self, norm_zero]
      positivity

/-- Every Euler-limit trajectory is strongly continuous in time. -/
theorem edp079_kelvin_voigt_euler_limit_continuous
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (x : EDP079ScaledPhysicalPhase hL) :
    Continuous (fun t : ℝ => edp079KelvinVoigtEulerLimit hL hk hd he t x) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨y, hy, hxy⟩ :=
    (edp079_kelvin_voigt_graph_domain_dense hL (ne_of_gt hk)).exists_dist_lt x hε3
  let p : edp079KelvinVoigtDomain hL k d e := ⟨y, hy⟩
  let K := ‖edp079KelvinVoigtOperator hL k d e p‖
  let δ := ε / (3 * (K + 1))
  have hδ : 0 < δ := by dsimp [δ, K]; positivity
  refine ⟨δ, hδ, ?_⟩
  intro t ht
  have htδ : |t - u| < δ := by simpa [Real.dist_eq] using ht
  have hxy' : ‖x - y‖ < ε / 3 := by simpa [dist_eq_norm] using hxy
  have hmid := edp079_kelvin_voigt_euler_limit_time_bound_all hL hk hd he t u p
  change ‖edp079KelvinVoigtEulerLimit hL hk hd he t y -
      edp079KelvinVoigtEulerLimit hL hk hd he u y‖ ≤ |t - u| * K at hmid
  have hK : 0 ≤ K := norm_nonneg _
  have hδeq : δ * (K + 1) = ε / 3 := by
    dsimp [δ]
    field_simp
  have hmul := mul_lt_mul_of_pos_right htδ (show 0 < K + 1 by linarith)
  have hmid' : ‖edp079KelvinVoigtEulerLimit hL hk hd he t y -
      edp079KelvinVoigtEulerLimit hL hk hd he u y‖ < ε / 3 := by nlinarith
  have hleft := edp079_kelvin_voigt_euler_limit_nonexpansive hL hk hd he t x y
  have hright := edp079_kelvin_voigt_euler_limit_nonexpansive hL hk hd he u y x
  have htri : ‖edp079KelvinVoigtEulerLimit hL hk hd he t x -
      edp079KelvinVoigtEulerLimit hL hk hd he u x‖ ≤
      ‖edp079KelvinVoigtEulerLimit hL hk hd he t x -
        edp079KelvinVoigtEulerLimit hL hk hd he t y‖ +
      (‖edp079KelvinVoigtEulerLimit hL hk hd he t y -
        edp079KelvinVoigtEulerLimit hL hk hd he u y‖ +
        ‖edp079KelvinVoigtEulerLimit hL hk hd he u y -
        edp079KelvinVoigtEulerLimit hL hk hd he u x‖) := by
    calc
      _ ≤ ‖edp079KelvinVoigtEulerLimit hL hk hd he t x -
          edp079KelvinVoigtEulerLimit hL hk hd he t y‖ +
          ‖edp079KelvinVoigtEulerLimit hL hk hd he t y -
          edp079KelvinVoigtEulerLimit hL hk hd he u x‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by
        have hh := norm_sub_le_norm_sub_add_norm_sub
          (edp079KelvinVoigtEulerLimit hL hk hd he t y)
          (edp079KelvinVoigtEulerLimit hL hk hd he u y)
          (edp079KelvinVoigtEulerLimit hL hk hd he u x)
        linarith
  rw [norm_sub_rev y x] at hright
  rw [dist_eq_norm]
  linarith

/-- Composition of two identical limiting evolutions agrees with evolution
for twice the time. This does not yet assert the general semigroup law. -/
theorem edp079_kelvin_voigt_euler_limit_double
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    {t : ℝ} (ht : 0 < t) (x : EDP079ScaledPhysicalPhase hL) :
    edp079KelvinVoigtEulerLimit hL hk hd he (2 * t) x =
      edp079KelvinVoigtEulerLimit hL hk hd he t
        (edp079KelvinVoigtEulerLimit hL hk hd he t x) := by
  let T := edp079KelvinVoigtEulerLimit hL hk hd he t
  let E := edp079KelvinVoigtEulerApprox hL hk hd he t ht
  have hseq : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono' atTop (Filter.Eventually.of_forall (fun n => by
      change n ≤ 2 * n + 1
      omega)) tendsto_id
  have hdouble : Tendsto
      (fun n : ℕ => edp079KelvinVoigtEulerApprox hL hk hd he (2 * t)
        (by positivity) (2 * n + 1) x)
      atTop (𝓝 (edp079KelvinVoigtEulerLimit hL hk hd he (2 * t) x)) :=
    (edp079_kelvin_voigt_euler_tendsto_limit hL hk hd he (2 * t) (by positivity) x).comp hseq
  have hiter (n : ℕ) :
      edp079KelvinVoigtEulerApprox hL hk hd he (2 * t) (by positivity) (2 * n + 1) x =
        E n (E n x) := by
    have hparam : (((2 * n + 1 + 1 : ℕ) : ℝ) / (2 * t)) =
        (((n + 1 : ℕ) : ℝ) / t) := by
      push_cast
      field_simp
      ring
    have hcount : 2 * n + 1 + 1 = (n + 1) + (n + 1) := by omega
    have hpair : (⟨(((2 * n + 1 + 1 : ℕ) : ℝ) / (2 * t)), by positivity⟩ :
        {s : ℝ // 0 < s}) =
        ⟨(((n + 1 : ℕ) : ℝ) / t), by positivity⟩ := Subtype.ext hparam
    have hstep := congrArg (fun a : {s : ℝ // 0 < s} =>
      edp079KelvinVoigtImplicitStep hL hk hd he a.property) hpair
    dsimp only [E, edp079KelvinVoigtEulerApprox]
    rw [hstep, hcount, Function.iterate_add_apply]
  have hx := edp079_kelvin_voigt_euler_tendsto_limit hL hk hd he t ht x
  have hy := edp079_kelvin_voigt_euler_tendsto_limit hL hk hd he t ht (T x)
  have hcomp : Tendsto (fun n => E n (E n x)) atTop (𝓝 (T (T x))) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hzero := (tendsto_iff_dist_tendsto_zero.mp hx).add
      (tendsto_iff_dist_tendsto_zero.mp hy)
    have hzero' : Tendsto (fun n => dist (E n x) (T x) + dist (E n (T x)) (T (T x)))
        atTop (𝓝 0) := by simpa only [add_zero] using hzero
    apply squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hzero'
    have hcontract := edp079_kelvin_voigt_euler_approx_nonexpansive hL hk hd he t ht n
      (E n x) (T x)
    have htriangle := dist_triangle (E n (E n x)) (E n (T x)) (T (T x))
    have hc : dist (E n (E n x)) (E n (T x)) ≤ dist (E n x) (T x) := by
      simpa only [dist_eq_norm, E] using hcontract
    linarith
  apply tendsto_nhds_unique hdouble
  convert hcomp using 1
  funext n
  exact hiter n

/-- Integer multiples of a positive time are obtained by iterating the
limiting evolution at that time. -/
theorem edp079_kelvin_voigt_euler_limit_nat_mul
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    {t : ℝ} (ht : 0 < t) (a : ℕ) (x : EDP079ScaledPhysicalPhase hL) :
    edp079KelvinVoigtEulerLimit hL hk hd he (((a + 1 : ℕ) : ℝ) * t) x =
      (edp079KelvinVoigtEulerLimit hL hk hd he t)^[a + 1] x := by
  let T := edp079KelvinVoigtEulerLimit hL hk hd he t
  let E := edp079KelvinVoigtEulerApprox hL hk hd he t ht
  have hseq : Tendsto (fun n : ℕ => (a + 1) * n + a) atTop atTop :=
    tendsto_atTop_mono' atTop (Filter.Eventually.of_forall (fun n => by
      change n ≤ (a + 1) * n + a
      nlinarith)) tendsto_id
  have hat : 0 < (((a + 1 : ℕ) : ℝ) * t) := by positivity
  have hlarge := (edp079_kelvin_voigt_euler_tendsto_limit hL hk hd he
    (((a + 1 : ℕ) : ℝ) * t) hat x).comp hseq
  have hiter (n : ℕ) :
      edp079KelvinVoigtEulerApprox hL hk hd he (((a + 1 : ℕ) : ℝ) * t)
          hat ((a + 1) * n + a) x = (E n)^[a + 1] x := by
    have hcount : (a + 1) * n + a + 1 = (n + 1) * (a + 1) := by ring
    have hparam : ((((a + 1) * n + a + 1 : ℕ) : ℝ) /
        (((a + 1 : ℕ) : ℝ) * t)) = (((n + 1 : ℕ) : ℝ) / t) := by
      have ha : (((a + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      have ht0 : t ≠ 0 := ne_of_gt ht
      rw [hcount]
      push_cast
      field_simp
    have hpair : (⟨((((a + 1) * n + a + 1 : ℕ) : ℝ) /
        (((a + 1 : ℕ) : ℝ) * t)), by positivity⟩ : {s : ℝ // 0 < s}) =
        ⟨(((n + 1 : ℕ) : ℝ) / t), by positivity⟩ := Subtype.ext hparam
    have hstep := congrArg (fun q : {s : ℝ // 0 < s} =>
      edp079KelvinVoigtImplicitStep hL hk hd he q.property) hpair
    dsimp only [E, edp079KelvinVoigtEulerApprox]
    rw [hstep, hcount, Function.iterate_mul]
    rfl
  have hiterate (b : ℕ) : Tendsto (fun n => (E n)^[b] x) atTop (𝓝 (T^[b] x)) := by
    induction b with
    | zero => simpa only [Function.iterate_zero_apply] using tendsto_const_nhds
    | succ b ih =>
      have hy := edp079_kelvin_voigt_euler_tendsto_limit hL hk hd he t ht (T^[b] x)
      apply tendsto_iff_dist_tendsto_zero.mpr
      have hzero := (tendsto_iff_dist_tendsto_zero.mp ih).add
        (tendsto_iff_dist_tendsto_zero.mp hy)
      have hzero' : Tendsto (fun n => dist ((E n)^[b] x) (T^[b] x) +
          dist (E n (T^[b] x)) (T (T^[b] x))) atTop (𝓝 0) := by
        simpa only [add_zero] using hzero
      apply squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hzero'
      simp only [Function.iterate_succ_apply']
      have hcontract := edp079_kelvin_voigt_euler_approx_nonexpansive hL hk hd he t ht n
        ((E n)^[b] x) (T^[b] x)
      have hc : dist (E n ((E n)^[b] x)) (E n (T^[b] x)) ≤
          dist ((E n)^[b] x) (T^[b] x) := by simpa only [dist_eq_norm, E] using hcontract
      have htri := dist_triangle (E n ((E n)^[b] x)) (E n (T^[b] x)) (T (T^[b] x))
      linarith
  apply tendsto_nhds_unique hlarge
  convert hiterate (a + 1) using 1
  funext n
  exact hiter n

/-- Composition holds when both times are integer multiples of one common
positive time step. -/
theorem edp079_kelvin_voigt_euler_limit_common_grid
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    {t : ℝ} (ht : 0 < t) (a b : ℕ) (x : EDP079ScaledPhysicalPhase hL) :
    edp079KelvinVoigtEulerLimit hL hk hd he (((a + b : ℕ) : ℝ) * t) x =
      edp079KelvinVoigtEulerLimit hL hk hd he ((a : ℝ) * t)
        (edp079KelvinVoigtEulerLimit hL hk hd he ((b : ℝ) * t) x) := by
  have hnat (n : ℕ) (y : EDP079ScaledPhysicalPhase hL) :
      edp079KelvinVoigtEulerLimit hL hk hd he ((n : ℝ) * t) y =
        (edp079KelvinVoigtEulerLimit hL hk hd he t)^[n] y := by
    cases n with
    | zero => simp [edp079KelvinVoigtEulerLimit]
    | succ n =>
      exact edp079_kelvin_voigt_euler_limit_nat_mul hL hk hd he ht n y
  rw [hnat (a + b) x, hnat b x, hnat a, Function.iterate_add_apply]

/-- Composition holds when the second time is a nonnegative rational
multiple of the first. -/
theorem edp079_kelvin_voigt_euler_limit_rat_mul
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    {t : ℝ} (ht : 0 < t) (q : ℚ) (hq : 0 ≤ q)
    (x : EDP079ScaledPhysicalPhase hL) :
    edp079KelvinVoigtEulerLimit hL hk hd he (t + (q : ℝ) * t) x =
      edp079KelvinVoigtEulerLimit hL hk hd he t
        (edp079KelvinVoigtEulerLimit hL hk hd he ((q : ℝ) * t) x) := by
  have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  have hnumcast : ((q.num.natAbs : ℕ) : ℝ) = (q.num : ℝ) := by
    calc
      ((q.num.natAbs : ℕ) : ℝ) = (((q.num.natAbs : ℕ) : ℤ) : ℝ) := by
        simp only [Int.cast_natCast]
      _ = (q.num : ℝ) := by rw [Int.natAbs_of_nonneg hnum]
  have hqcast : (q : ℝ) = ((q.num.natAbs : ℕ) : ℝ) / (q.den : ℝ) := by
    rw [Rat.cast_def, hnumcast]
  have hden : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hbase : 0 < t / (q.den : ℝ) := div_pos ht hden
  have h₁ : (q.den : ℝ) * (t / (q.den : ℝ)) = t := by field_simp
  have h₂ : ((q.num.natAbs : ℕ) : ℝ) * (t / (q.den : ℝ)) = (q : ℝ) * t := by
    rw [hqcast]
    ring
  have h₃ : (((q.den + q.num.natAbs : ℕ) : ℝ) * (t / (q.den : ℝ))) =
      t + (q : ℝ) * t := by
    push_cast
    rw [add_mul, h₁, h₂]
  have h := edp079_kelvin_voigt_euler_limit_common_grid hL hk hd he hbase
    q.den q.num.natAbs x
  rwa [h₃, h₁, h₂] at h

/-- Every fixed-time Euler-limit map is continuous in the phase variable. -/
theorem edp079_kelvin_voigt_euler_limit_continuous_initial
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e) (t : ℝ) :
    Continuous (edp079KelvinVoigtEulerLimit hL hk hd he t) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  refine ⟨ε, hε, ?_⟩
  intro y hy
  have h := edp079_kelvin_voigt_euler_limit_nonexpansive hL hk hd he t y x
  rw [dist_eq_norm] at hy ⊢
  exact h.trans_lt hy

/-- Joint strong continuity of the semigroup in time and phase. In
particular, time-dependent continuous phase-valued forcing can be
composed with the semigroup in a Duhamel integrand. -/
theorem edp079_kelvin_voigt_euler_limit_joint_continuous
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e) :
    Continuous (fun p : ℝ × EDP079ScaledPhysicalPhase hL =>
      edp079KelvinVoigtEulerLimit hL hk hd he p.1 p.2) := by
  apply continuous_prod_of_continuous_lipschitzWith' _ 1
  · intro t
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa [dist_eq_norm] using
      edp079_kelvin_voigt_euler_limit_nonexpansive hL hk hd he t x y
  · intro x
    exact edp079_kelvin_voigt_euler_limit_continuous hL hk hd he x

/-- Each Euler-limit operator is a bounded linear operator on the energy
phase space. -/
noncomputable def edp079KelvinVoigtSemigroupOperator
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e) (t : ℝ) :
    EDP079ScaledPhysicalPhase hL →L[ℝ] EDP079ScaledPhysicalPhase hL :=
  ⟨edp079KelvinVoigtEulerLimitLinear hL hk hd he t,
    edp079_kelvin_voigt_euler_limit_continuous_initial hL hk hd he t⟩

theorem edp079_kelvin_voigt_semigroup_operator_norm_le_one
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e) (t : ℝ) :
    ‖edp079KelvinVoigtSemigroupOperator hL hk hd he t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  have h := edp079_kelvin_voigt_euler_limit_nonexpansive hL hk hd he t x 0
  have hz : edp079KelvinVoigtEulerLimit hL hk hd he t 0 = 0 :=
    (edp079KelvinVoigtEulerLimitLinear hL hk hd he t).map_zero
  change ‖edp079KelvinVoigtEulerLimit hL hk hd he t x‖ ≤ 1 * ‖x‖
  simpa only [hz, sub_zero, one_mul] using h

/-- The Euler limit satisfies the semigroup law for all nonnegative times. -/
theorem edp079_kelvin_voigt_euler_limit_semigroup
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (x : EDP079ScaledPhysicalPhase hL) :
    edp079KelvinVoigtEulerLimit hL hk hd he (t + u) x =
      edp079KelvinVoigtEulerLimit hL hk hd he t
        (edp079KelvinVoigtEulerLimit hL hk hd he u x) := by
  by_cases htpos : 0 < t
  · obtain ⟨q, _, hqab, hq⟩ := Real.exists_seq_rat_strictAnti_tendsto (u / t)
    have hqnonneg (n : ℕ) : 0 ≤ q n := by
      have hratio : 0 ≤ u / t := div_nonneg hu htpos.le
      have hqpos : (0 : ℝ) < (q n : ℝ) := hratio.trans_lt (hqab n)
      exact_mod_cast hqpos.le
    have htime : Tendsto (fun n => (q n : ℝ) * t) atTop (𝓝 u) := by
      have h := hq.mul_const t
      have heq : u / t * t = u := by field_simp
      simpa only [heq] using h
    have hleft : Tendsto
        (fun n => edp079KelvinVoigtEulerLimit hL hk hd he (t + (q n : ℝ) * t) x)
        atTop (𝓝 (edp079KelvinVoigtEulerLimit hL hk hd he (t + u) x)) :=
      ((edp079_kelvin_voigt_euler_limit_continuous hL hk hd he x).tendsto (t + u)).comp
        (tendsto_const_nhds.add htime)
    have hinner := ((edp079_kelvin_voigt_euler_limit_continuous hL hk hd he x).tendsto u).comp htime
    have hright : Tendsto
        (fun n => edp079KelvinVoigtEulerLimit hL hk hd he t
          (edp079KelvinVoigtEulerLimit hL hk hd he ((q n : ℝ) * t) x)) atTop
        (𝓝 (edp079KelvinVoigtEulerLimit hL hk hd he t
          (edp079KelvinVoigtEulerLimit hL hk hd he u x))) :=
      ((edp079_kelvin_voigt_euler_limit_continuous_initial hL hk hd he t).tendsto _).comp hinner
    apply tendsto_nhds_unique hleft
    convert hright using 1
    funext n
    exact edp079_kelvin_voigt_euler_limit_rat_mul hL hk hd he htpos (q n) (hqnonneg n) x
  · have hz : t = 0 := le_antisymm (le_of_not_gt htpos) ht
    simp [hz, edp079KelvinVoigtEulerLimit]

/-- The Euler semigroup preserves the generator graph and commutes with the
generator on its domain. -/
theorem edp079_kelvin_voigt_euler_limit_graph
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (t : ℝ) (p : edp079KelvinVoigtDomain hL k d e) :
    (edp079KelvinVoigtEulerLimit hL hk hd he t p.val,
      edp079KelvinVoigtEulerLimit hL hk hd he t
        (edp079KelvinVoigtOperator hL k d e p)) ∈ edp079KelvinVoigtGraph hL k d e := by
  by_cases ht : 0 < t
  · have hx := edp079_kelvin_voigt_euler_tendsto_limit hL hk hd he t ht p.val
    have ha := edp079_kelvin_voigt_euler_tendsto_limit hL hk hd he t ht
      (edp079KelvinVoigtOperator hL k d e p)
    apply (edp079_kelvin_voigt_graph_closed hL hk hd he).mem_of_tendsto (hx.prodMk_nhds ha)
    filter_upwards with n
    exact edp079_kelvin_voigt_implicit_iterate_graph hL hk hd he
      (show 0 < ((n + 1 : ℕ) : ℝ) / t by positivity) p (n + 1)
  · simpa only [edp079KelvinVoigtEulerLimit, dite_eq_right ht] using
      edp079_kelvin_voigt_operator_graph hL k d e p

private theorem euler_limit_dissipative_of_contraction
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : ℝ → H → H) (z y : H)
    (hcontract : ∀ t : ℝ, 0 < t → ‖T t z‖ ≤ ‖z‖)
    (hlim : Tendsto (fun t : ℝ => t⁻¹ • (T t z - z)) (𝓝[Set.Ioi 0] 0) (𝓝 y)) :
    ⟪z, y⟫_ℝ ≤ 0 := by
  have hinner : Tendsto (fun t : ℝ => ⟪z, t⁻¹ • (T t z - z)⟫_ℝ)
      (𝓝[Set.Ioi 0] 0) (𝓝 ⟪z, y⟫_ℝ) :=
    ((continuous_inner (𝕜 := ℝ) (E := H)).tendsto (z, y)).comp
      (tendsto_const_nhds.prodMk_nhds hlim)
  apply le_of_tendsto hinner
  filter_upwards [self_mem_nhdsWithin] with t ht
  have htpos : 0 < t := ht
  have hcauchy := real_inner_le_norm z (T t z)
  have hmul := mul_le_mul_of_nonneg_left (hcontract t htpos) (norm_nonneg z)
  have hinnerle : ⟪z, T t z⟫_ℝ ≤ ‖z‖ ^ 2 := by nlinarith
  rw [real_inner_smul_right z (T t z - z) t⁻¹, inner_sub_right,
    real_inner_self_eq_norm_sq]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr htpos.le) (sub_nonpos.mpr hinnerle)

/-- Conversely, any phase with a right derivative at zero belongs to the
Kelvin--Voigt generator graph with that derivative. -/
theorem edp079_kelvin_voigt_euler_limit_generator_graph
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (x y : EDP079ScaledPhysicalPhase hL)
    (hx : Tendsto (fun t : ℝ => t⁻¹ •
        (edp079KelvinVoigtEulerLimit hL hk hd he t x - x))
      (𝓝[Set.Ioi 0] 0) (𝓝 y)) :
    (x, y) ∈ edp079KelvinVoigtGraph hL k d e := by
  apply edp079_kelvin_voigt_graph_maximal_dissipative hL hk hd he
  intro p' q' hpq
  let p : edp079KelvinVoigtDomain hL k d e := ⟨p', ⟨q', hpq⟩⟩
  have hpgen : edp079KelvinVoigtOperator hL k d e p = q' :=
    edp079_kelvin_voigt_graph_single_valued hL k d e
      (edp079_kelvin_voigt_operator_graph hL k d e p) hpq
  have hp := edp079_kelvin_voigt_euler_limit_generator_tendsto hL hk hd he p
  rw [hpgen] at hp
  let z := x - p'
  have hzlim : Tendsto (fun t : ℝ => t⁻¹ •
      (edp079KelvinVoigtEulerLimit hL hk hd he t z - z))
      (𝓝[Set.Ioi 0] 0) (𝓝 (y - q')) := by
    have h := hx.sub hp
    convert h using 1
    funext t
    have hsub : edp079KelvinVoigtEulerLimit hL hk hd he t (x - p') =
        edp079KelvinVoigtEulerLimit hL hk hd he t x -
          edp079KelvinVoigtEulerLimit hL hk hd he t p' :=
      (edp079KelvinVoigtEulerLimitLinear hL hk hd he t).map_sub x p'
    dsimp only [z]
    rw [hsub]
    change t⁻¹ • (edp079KelvinVoigtEulerLimit hL hk hd he t x -
        edp079KelvinVoigtEulerLimit hL hk hd he t p' - (x - p')) =
      t⁻¹ • (edp079KelvinVoigtEulerLimit hL hk hd he t x - x) -
        t⁻¹ • (edp079KelvinVoigtEulerLimit hL hk hd he t p' - p')
    rw [← smul_sub t⁻¹
      (edp079KelvinVoigtEulerLimit hL hk hd he t x - x)
      (edp079KelvinVoigtEulerLimit hL hk hd he t p' - p')]
    congr 1
    abel
  change ⟪z, y - q'⟫_ℝ ≤ 0
  apply euler_limit_dissipative_of_contraction
    (edp079KelvinVoigtEulerLimit hL hk hd he) z (y - q') ?_ hzlim
  intro t _
  have hzero : edp079KelvinVoigtEulerLimit hL hk hd he t 0 = 0 :=
    (edp079KelvinVoigtEulerLimitLinear hL hk hd he t).map_zero
  have hcontract := edp079_kelvin_voigt_euler_limit_nonexpansive hL hk hd he t z 0
  simpa only [hzero, sub_zero] using hcontract

/-- Exact graph characterization of the infinitesimal generator. -/
theorem edp079_kelvin_voigt_euler_generator_iff_graph
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (x y : EDP079ScaledPhysicalPhase hL) :
    (x, y) ∈ edp079KelvinVoigtGraph hL k d e ↔
      Tendsto (fun t : ℝ => t⁻¹ •
          (edp079KelvinVoigtEulerLimit hL hk hd he t x - x))
        (𝓝[Set.Ioi 0] 0) (𝓝 y) := by
  constructor
  · intro h
    let p : edp079KelvinVoigtDomain hL k d e := ⟨x, ⟨y, h⟩⟩
    have hy : edp079KelvinVoigtOperator hL k d e p = y :=
      edp079_kelvin_voigt_graph_single_valued hL k d e
        (edp079_kelvin_voigt_operator_graph hL k d e p) h
    simpa only [hy] using edp079_kelvin_voigt_euler_limit_generator_tendsto hL hk hd he p
  · exact edp079_kelvin_voigt_euler_limit_generator_graph hL hk hd he x y

/-- At every nonnegative time, a domain trajectory has the expected
right derivative, transported by the semigroup. -/
theorem edp079_kelvin_voigt_euler_limit_right_derivative
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    {t : ℝ} (ht : 0 ≤ t) (p : edp079KelvinVoigtDomain hL k d e) :
    Tendsto (fun h : ℝ => h⁻¹ •
        (edp079KelvinVoigtEulerLimit hL hk hd he (t + h) p.val -
          edp079KelvinVoigtEulerLimit hL hk hd he t p.val))
      (𝓝[Set.Ioi 0] 0) (𝓝 (edp079KelvinVoigtEulerLimit hL hk hd he t
        (edp079KelvinVoigtOperator hL k d e p))) := by
  have hg := edp079_kelvin_voigt_euler_limit_graph hL hk hd he t p
  let q : edp079KelvinVoigtDomain hL k d e :=
    ⟨edp079KelvinVoigtEulerLimit hL hk hd he t p.val,
      ⟨edp079KelvinVoigtEulerLimit hL hk hd he t
        (edp079KelvinVoigtOperator hL k d e p), hg⟩⟩
  have hq : edp079KelvinVoigtOperator hL k d e q =
      edp079KelvinVoigtEulerLimit hL hk hd he t (edp079KelvinVoigtOperator hL k d e p) :=
    edp079_kelvin_voigt_graph_single_valued hL k d e
      (edp079_kelvin_voigt_operator_graph hL k d e q) hg
  have hlim := edp079_kelvin_voigt_euler_limit_generator_tendsto hL hk hd he q
  rw [hq] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hhpos : 0 < h := hh
  change h⁻¹ • (edp079KelvinVoigtEulerLimit hL hk hd he h
      (edp079KelvinVoigtEulerLimit hL hk hd he t p.val) -
        edp079KelvinVoigtEulerLimit hL hk hd he t p.val) = _
  rw [← edp079_kelvin_voigt_euler_limit_semigroup hL hk hd he hhpos.le ht p.val, add_comm]

/-- The implicit resolvent step tends strongly to the identity on the whole
energy space as its positive resolvent parameter tends to infinity.
This is not yet convergence of repeated steps to a semigroup. -/
theorem edp079_kelvin_voigt_implicit_step_strong_consistency
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (x : EDP079ScaledPhysicalPhase hL) (δ : ℝ) (hδ : 0 < δ) :
    ∃ S : ℝ, 0 < S ∧ ∀ s : ℝ, S ≤ s → ∀ hs : 0 < s,
      ‖edp079KelvinVoigtImplicitStep hL hk hd he hs x - x‖ < δ := by
  have hδ4 : 0 < δ / 4 := by positivity
  obtain ⟨y, hy, hxy⟩ :=
    (edp079_kelvin_voigt_graph_domain_dense hL (ne_of_gt hk)).exists_dist_lt x hδ4
  let p : edp079KelvinVoigtDomain hL k d e := ⟨y, hy⟩
  let S : ℝ := 4 * (‖edp079KelvinVoigtOperator hL k d e p‖ + 1) / δ
  have hS : 0 < S := by dsimp [S]; positivity
  refine ⟨S, hS, ?_⟩
  intro s hsS hs
  let J := edp079KelvinVoigtImplicitStep hL hk hd he hs
  have hclose : ‖x - y‖ < δ / 4 := by simpa [dist_eq_norm] using hxy
  have hscale : ‖edp079KelvinVoigtOperator hL k d e p‖ + 1 ≤ s * (δ / 4) := by
    calc
      _ = S * (δ / 4) := by dsimp [S]; field_simp
      _ ≤ s * (δ / 4) := mul_le_mul_of_nonneg_right hsS hδ4.le
  have hcons : s * ‖J y - y‖ ≤ ‖edp079KelvinVoigtOperator hL k d e p‖ :=
    edp079_kelvin_voigt_implicit_step_consistent hL hk hd he hs p
  have hmid : ‖J y - y‖ < δ / 4 := by nlinarith
  have hcontr : ‖J x - J y‖ ≤ ‖x - y‖ :=
    edp079_kelvin_voigt_implicit_step_nonexpansive hL hk hd he hs x y
  have htriangle : ‖J x - x‖ ≤ ‖J x - J y‖ + (‖J y - y‖ + ‖y - x‖) := by
    calc
      _ ≤ ‖J x - J y‖ + ‖J y - x‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by
        have h := norm_sub_le_norm_sub_add_norm_sub (J y) y x
        linarith
  have hsymm : ‖y - x‖ = ‖x - y‖ := norm_sub_rev y x
  rw [hsymm] at htriangle
  nlinarith

#print axioms edp079_kelvin_voigt_implicit_step_graph
#print axioms edp079_kelvin_voigt_implicit_step_add
#print axioms edp079_kelvin_voigt_implicit_step_smul
#print axioms edp079KelvinVoigtImplicitStepLinear
#print axioms edp079_kelvin_voigt_euler_approx_linear_apply
#print axioms edp079_kelvin_voigt_implicit_step_two_grid
#print axioms edp079_kelvin_voigt_implicit_step_two_grid_sq
#print axioms edp079KelvinVoigtImplicitStepDomain
#print axioms edp079_kelvin_voigt_implicit_step_commutes_generator
#print axioms edp079_kelvin_voigt_implicit_iterate_graph
#print axioms edp079_kelvin_voigt_implicit_iterate_increment
#print axioms edp079_kelvin_voigt_implicit_iterate_telescope
#print axioms edp079_kelvin_voigt_implicit_iterate_displacement_bound
#print axioms edp079_kelvin_voigt_implicit_iterate_displacement_dense
#print axioms edp079_kelvin_voigt_implicit_iterate_time_bound
#print axioms edp079_kelvin_voigt_implicit_iterate_displacement_sq
#print axioms edp079_kelvin_voigt_implicit_two_grid_error
#print axioms edp079_kelvin_voigt_euler_approx_error
#print axioms edp079_kelvin_voigt_euler_approx_nonexpansive
#print axioms edp079_kelvin_voigt_euler_approx_cauchy_domain
#print axioms edp079_kelvin_voigt_euler_approx_cauchy
#print axioms edp079_kelvin_voigt_euler_approx_converges
#print axioms edp079_kelvin_voigt_euler_tendsto_limit
#print axioms edp079_kelvin_voigt_euler_approx_difference_quotient
#print axioms edp079_kelvin_voigt_euler_limit_difference_quotient_bound
#print axioms edp079_kelvin_voigt_euler_limit_generator_tendsto
#print axioms edp079_kelvin_voigt_euler_limit_add
#print axioms edp079_kelvin_voigt_euler_limit_smul
#print axioms edp079KelvinVoigtEulerLimitLinear
#print axioms edp079_kelvin_voigt_euler_limit_nonexpansive
#print axioms edp079_kelvin_voigt_euler_limit_error
#print axioms edp079_kelvin_voigt_euler_limit_displacement
#print axioms edp079_kelvin_voigt_euler_limit_tendsto_zero
#print axioms edp079_kelvin_voigt_euler_limit_time_bound
#print axioms edp079_kelvin_voigt_euler_limit_time_bound_all
#print axioms edp079_kelvin_voigt_euler_limit_continuous
#print axioms edp079_kelvin_voigt_euler_limit_double
#print axioms edp079_kelvin_voigt_euler_limit_nat_mul
#print axioms edp079_kelvin_voigt_euler_limit_common_grid
#print axioms edp079_kelvin_voigt_euler_limit_rat_mul
#print axioms edp079_kelvin_voigt_euler_limit_continuous_initial
#print axioms edp079_kelvin_voigt_euler_limit_joint_continuous
#print axioms edp079KelvinVoigtSemigroupOperator
#print axioms edp079_kelvin_voigt_semigroup_operator_norm_le_one
#print axioms edp079_kelvin_voigt_euler_limit_semigroup
#print axioms edp079_kelvin_voigt_euler_limit_graph
#print axioms edp079_kelvin_voigt_euler_limit_generator_graph
#print axioms edp079_kelvin_voigt_euler_generator_iff_graph
#print axioms edp079_kelvin_voigt_euler_limit_right_derivative
#print axioms edp079_kelvin_voigt_implicit_step_strong_consistency

end EDP079

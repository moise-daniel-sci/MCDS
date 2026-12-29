module

public import MCDS.EDP079ZieglerP10
public import MCDS.EDP079GalerkinCompactness
public import MCDS.EDP079BiharmonicModesP9

@[expose] public section

namespace EDP079

/-- A normalized approximate null vector forces every bounded left inverse
to have norm at least the reciprocal residual. This is a pseudospectral
statement; it does not assert proximity to the spectrum. -/
theorem edp079_approximate_null_resolvent_lower_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : E →L[ℂ] F) (S : F →L[ℂ] E) (u : E) (δ : ℝ)
    (hnorm : ‖u‖ = 1) (hres : ‖T u‖ ≤ δ)
    (hleft : S (T u) = u) :
    1 ≤ ‖S‖ * δ := by
  have hop := S.le_opNorm (T u)
  rw [hleft, hnorm] at hop
  exact hop.trans (mul_le_mul_of_nonneg_left hres (norm_nonneg S))

/-- A bounded inverse taking `L²` data to a stronger space, followed by a
compact inclusion into `L²`, gives a compact resolvent on `L²`. The actual
coercive inverse for the EDP operator must be constructed separately. -/
theorem edp079_compact_resolvent_of_compact_embedding
    {H X : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (embedding : H →L[ℝ] X) (regularizingInverse : X →L[ℝ] H)
    (hEmbedding : IsCompactOperator embedding.toLinearMap) :
    IsCompactOperator (embedding.comp regularizingInverse).toLinearMap :=
  hEmbedding.comp_clm regularizingInverse

/-- Explicit polynomial bounds on the actual clamped biharmonic roots. -/
theorem edp079_clamped_root_growth (k : ℕ) :
    (k : ℝ) + 1 ≤ edp079P9Root k ∧
      edp079P9Root k ≤ Real.pi * ((k : ℝ) + 2) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · have h := edp079P9Root_even m
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hm := mul_le_mul_of_nonneg_left Real.pi_gt_three.le (Nat.cast_nonneg (α := ℝ) m)
    push_cast
    constructor <;> nlinarith [Real.pi_gt_three, h.1, h.2, hm, hm0]
  · have h := edp079P9Root_odd m
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hm := mul_le_mul_of_nonneg_left Real.pi_gt_three.le (Nat.cast_nonneg (α := ℝ) m)
    push_cast
    constructor <;> nlinarith [Real.pi_gt_three, h.1, h.2, hm, hm0]

/-- The concrete clamped bending eigenvalues have explicit fourth-order
growth bounds for every positive interval length. -/
theorem edp079_clamped_eigenvalue_fourth_growth {L : ℝ} (hL : 0 < L) (k : ℕ) :
    (((k : ℝ) + 1) / L) ^ 4 ≤ edp079P9Eigenvalue L k ∧
      edp079P9Eigenvalue L k ≤ (Real.pi * ((k : ℝ) + 2) / L) ^ 4 := by
  unfold edp079P9Eigenvalue
  constructor
  · apply pow_le_pow_left₀ (by positivity)
    exact div_le_div_of_nonneg_right (edp079_clamped_root_growth k).1 hL.le
  · apply pow_le_pow_left₀ (div_nonneg (edp079P9Root_pos k).le hL.le)
    exact div_le_div_of_nonneg_right (edp079_clamped_root_growth k).2 hL.le

/-- A bound on the actual bending-eigenvalue weighted coefficients implies
a fourth-order tail estimate. The residual identification is separate. -/
theorem edp079_biharmonic_weighted_tail
    {L : ℝ} (hL : 0 < L) (indices : Finset ℕ) (coefficient : ℕ → ℝ)
    (N : ℕ) (bound : ℝ)
    (hindices : ∀ k ∈ indices, N ≤ k)
    (hbound : (∑ k ∈ indices, edp079P9Eigenvalue L k * coefficient k ^ 2) ≤ bound) :
    (∑ k ∈ indices, coefficient k ^ 2) ≤ bound / (((N : ℝ) + 1) / L) ^ 4 := by
  apply edp079_weighted_spectral_tail_bound indices coefficient
    (edp079P9Eigenvalue L) ((((N : ℝ) + 1) / L) ^ 4) bound
  · positivity
  · intro k hk
    have h : (N : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right (hindices k hk) 1
    have hg : (((N : ℝ) + 1) / L) ^ 4 ≤ (((k : ℝ) + 1) / L) ^ 4 := by
      gcongr
    exact hg.trans (edp079_clamped_eigenvalue_fourth_growth hL k).1
  · exact hbound

/-- A square-summable strong residual has a smaller curvature-dual tail.
The finite sum is an explicit spectral estimate; identifying the coefficients
with the residual of an EDP eigenmode requires separate operator bounds. -/
theorem edp079_biharmonic_dual_residual_tail
    {L : ℝ} (hL : 0 < L) (indices : Finset ℕ) (coefficient : ℕ → ℝ)
    (N : ℕ) (bound : ℝ)
    (hindices : ∀ k ∈ indices, N ≤ k)
    (hbound : (∑ k ∈ indices, coefficient k ^ 2) ≤ bound) :
    (∑ k ∈ indices, coefficient k ^ 2 / edp079P9Eigenvalue L k) ≤
      bound / (((N : ℝ) + 1) / L) ^ 4 := by
  have hg : 0 < (((N : ℝ) + 1) / L) ^ 4 := by positivity
  calc
    _ ≤ ∑ k ∈ indices, coefficient k ^ 2 / (((N : ℝ) + 1) / L) ^ 4 := by
      apply Finset.sum_le_sum
      intro k hk
      have hN : (N : ℝ) + 1 ≤ (k : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right (hindices k hk) 1
      have heigen : (((N : ℝ) + 1) / L) ^ 4 ≤ edp079P9Eigenvalue L k := by
        have hpow : (((N : ℝ) + 1) / L) ^ 4 ≤ (((k : ℝ) + 1) / L) ^ 4 := by
          gcongr
        exact hpow.trans (edp079_clamped_eigenvalue_fourth_growth hL k).1
      exact div_le_div_of_nonneg_left (sq_nonneg _) hg heigen
    _ = (∑ k ∈ indices, coefficient k ^ 2) / (((N : ℝ) + 1) / L) ^ 4 := by
      rw [Finset.sum_div]
    _ ≤ _ := div_le_div_of_nonneg_right hbound hg.le

/-- Explicit absorption and finite dual-tail estimate. The two inequalities
must separately be established from the projected EDP and elliptic
regularity; they are not consequences of this scalar theorem. -/
theorem edp079_absorbed_graph_dual_tail
    (indices : Finset ℕ) (coefficient : ℕ → ℝ) (N : ℕ)
    (graph strong K curvature : ℝ)
    (hstrong : 0 ≤ strong)
    (hK : 0 ≤ K) (hcurvature : 0 ≤ curvature)
    (hindices : ∀ k ∈ indices, N ≤ k)
    (hprojection : 13 * graph ≤ strong)
    (hstrongBound : strong ≤ (17 / 4 : ℝ) * graph + K * curvature)
    (hcoefficients : (∑ k ∈ indices, coefficient k ^ 2) ≤ strong ^ 2) :
    graph ≤ (4 / 35 : ℝ) * K * curvature ∧
      (∑ k ∈ indices, coefficient k ^ 2 / edp079P9Eigenvalue 1 k) ≤
        (((52 / 35 : ℝ) * K * curvature) ^ 2) / ((N : ℝ) + 1) ^ 4 := by
  have hKc : 0 ≤ K * curvature := mul_nonneg hK hcurvature
  have hgraphBound : graph ≤ (4 / 35 : ℝ) * K * curvature := by
    nlinarith
  have hstrongBound' : strong ≤ (52 / 35 : ℝ) * K * curvature := by
    nlinarith
  have hsquare : strong ^ 2 ≤ ((52 / 35 : ℝ) * K * curvature) ^ 2 :=
    pow_le_pow_left₀ hstrong hstrongBound' 2
  refine ⟨hgraphBound, ?_⟩
  have h := edp079_biharmonic_dual_residual_tail (L := 1) (by norm_num)
    indices coefficient N _ hindices (hcoefficients.trans hsquare)
  simpa using h

/-- A contractive Galerkin projection turns the projected eigen-equation
into the graph inequality used by the absorption estimate. -/
theorem edp079_projected_graph_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : E →L[ℂ] E) (au b : E) (hP : ‖P‖ ≤ 1)
    (hbalance : (13 : ℂ) • au + P b = 0) :
    13 * ‖au‖ ≤ ‖b‖ := by
  have hcontract : ‖P b‖ ≤ ‖b‖ := by
    calc
      ‖P b‖ ≤ ‖P‖ * ‖b‖ := P.le_opNorm b
      _ ≤ ‖b‖ := by nlinarith [norm_nonneg b]
  have heq : P b = -((13 : ℂ) • au) := by
    apply eq_neg_of_add_eq_zero_left
    simpa [add_comm] using hbalance
  rw [heq, norm_neg, norm_smul] at hcontract
  norm_num at hcontract
  exact hcontract

/-- The finite dual-tail estimate with its graph hypothesis derived from a
contractive projected equation. The strong-form bound and identification
of residual coefficients remain separate hypotheses. -/
theorem edp079_projected_absorbed_dual_tail
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : E →L[ℂ] E) (au b : E) (hP : ‖P‖ ≤ 1)
    (hbalance : (13 : ℂ) • au + P b = 0)
    (indices : Finset ℕ) (coefficient : ℕ → ℝ) (N : ℕ)
    (K curvature : ℝ) (hK : 0 ≤ K) (hcurvature : 0 ≤ curvature)
    (hindices : ∀ k ∈ indices, N ≤ k)
    (hstrongBound : ‖b‖ ≤ (17 / 4 : ℝ) * ‖au‖ + K * curvature)
    (hcoefficients : (∑ k ∈ indices, coefficient k ^ 2) ≤ ‖b‖ ^ 2) :
    ‖au‖ ≤ (4 / 35 : ℝ) * K * curvature ∧
      (∑ k ∈ indices, coefficient k ^ 2 / edp079P9Eigenvalue 1 k) ≤
        (((52 / 35 : ℝ) * K * curvature) ^ 2) / ((N : ℝ) + 1) ^ 4 :=
  edp079_absorbed_graph_dual_tail indices coefficient N ‖au‖ ‖b‖ K curvature
    (norm_nonneg b) hK hcurvature hindices
    (edp079_projected_graph_bound P au b hP hbalance) hstrongBound hcoefficients

/-- Fourth-power weights give an explicit finite spectral-tail estimate.
Identifying these coefficients with an EDP residual requires additional
regularity and a projection theorem. -/
theorem edp079_fourth_order_weighted_tail
    (indices : Finset ℕ) (coefficient : ℕ → ℝ) (N : ℕ) (bound : ℝ)
    (hindices : ∀ k ∈ indices, N ≤ k)
    (hbound : (∑ k ∈ indices, ((k : ℝ) + 1) ^ 4 * coefficient k ^ 2) ≤ bound) :
    (∑ k ∈ indices, coefficient k ^ 2) ≤ bound / ((N : ℝ) + 1) ^ 4 := by
  apply edp079_weighted_spectral_tail_bound indices coefficient
    (fun k => ((k : ℝ) + 1) ^ 4) (((N : ℝ) + 1) ^ 4) bound
  · positivity
  · intro k hk
    have h : (N : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right (hindices k hk) 1
    gcongr
  · exact hbound

/-- In a nonnormal two-by-two pencil, a normalized approximate null vector
can have arbitrarily small residual at zero even though the only eigenvalue
is one. Thus residual size alone does not bound spectral distance. -/
theorem edp079_small_residual_far_from_eigenvalue (δ : ℝ) (hδ : 0 < δ) :
    ∃ K x y : ℝ, |x| = 1 ∧ |y| ≤ 1 ∧
      |x + K * y| ≤ δ ∧ |y| ≤ δ ∧
      ∀ z a b : ℂ, (1 - z) * a + (K : ℂ) * b = 0 →
        (1 - z) * b = 0 → (a ≠ 0 ∨ b ≠ 0) → z = 1 := by
  let e : ℝ := min δ 1 / 2
  have he : 0 < e := by dsimp [e]; positivity
  have heδ : e ≤ δ := by
    dsimp [e]
    have h := min_le_left δ (1 : ℝ)
    linarith
  have he1 : e ≤ 1 := by
    dsimp [e]
    have h := min_le_right δ (1 : ℝ)
    linarith
  refine ⟨1 / e, 1, -e, by norm_num, ?_, ?_, ?_, ?_⟩
  · simpa [abs_of_pos he] using he1
  · have h : 1 + (1 / e) * (-e) = 0 := by field_simp; ring
    rw [h, abs_zero]
    exact hδ.le
  · simpa [abs_of_pos he] using heδ
  · intro z a b h1 h2 hnonzero
    by_contra hz
    have hne : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
    have hb : b = 0 := (mul_eq_zero.mp h2).resolve_left hne
    rw [hb, mul_zero, add_zero] at h1
    have ha : a = 0 := (mul_eq_zero.mp h1).resolve_left hne
    exact hnonzero.elim (fun h => h ha) (fun h => h hb)

#print axioms edp079_approximate_null_resolvent_lower_bound
#print axioms edp079_compact_resolvent_of_compact_embedding
#print axioms edp079_clamped_root_growth
#print axioms edp079_clamped_eigenvalue_fourth_growth
#print axioms edp079_biharmonic_weighted_tail
#print axioms edp079_biharmonic_dual_residual_tail
#print axioms edp079_absorbed_graph_dual_tail
#print axioms edp079_projected_graph_bound
#print axioms edp079_projected_absorbed_dual_tail
#print axioms edp079_fourth_order_weighted_tail
#print axioms edp079_small_residual_far_from_eigenvalue

end EDP079

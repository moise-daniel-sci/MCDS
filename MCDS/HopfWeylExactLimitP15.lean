import MCDS.EDP079IntrinsicCoercivityP14
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace MCDS.HopfWeylExactLimitP15

open Real Filter Topology MCDS.DynamicClosuresP12

/-!
# Pilier XV : Limite Spectrale Exacte de Weyl sur la Sphère de Hopf `lim_{t → 0⁺} t P_disc(t) = 1`
À partir du spectre discret exact `hopfBaseHeatMode t ℓ = (2ℓ + 1) * exp(-t * ℓ * (ℓ + 1))`
de l'opérateur réduit sur la base de Hopf `S²`, nous établissons :
1. Borne inférieure explicite à coupure `M` :
     `1 - t * (M : ℝ) ≤ (1 + 1 / ((2 * M + 1 : ℕ) : ℝ)) * (t * ∑' ℓ, hopfBaseHeatMode t ℓ)`.
2. Borne supérieure explicite à coupure `L` (pour `t * (2 * L) ≤ 1`) :
     `(1 - t * (2 * L : ℕ)) * (t * ∑' ℓ, hopfBaseHeatMode t ℓ) ≤ 1 + (t + 2) * exp(-t * L * (L + 1))`.
3. Convergence exacte `lim_{t → 0⁺} t * P_disc(t) = 1 = Ω / 2` par le théorème des gendarmes.
-/

/-- Lemme 1A (Identité télescopique inférieure pour tout mode `n : ℕ`) -/
lemma hopf_mode_lower_telescoping (t : ℝ) (n : ℕ) :
    Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ)) -
      Real.exp (-t * (((n + 1) * (n + 2) : ℕ) : ℝ)) ≤
    t * hopfBaseHeatMode t n + t * Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ)) := by
  unfold hopfBaseHeatMode
  have h_step_val : (((n + 1) * (n + 2) : ℕ) : ℝ) =
      ((n * (n + 1) : ℕ) : ℝ) + ((2 * (n + 1) : ℕ) : ℝ) := by
    push_cast; ring
  set δ : ℝ := t * ((2 * (n + 1) : ℕ) : ℝ)
  have hbase_pos : 0 < Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ)) := Real.exp_pos _
  have h_exp_rel : Real.exp (-t * (((n + 1) * (n + 2) : ℕ) : ℝ)) =
      Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ)) * Real.exp (-δ) := by
    rw [← Real.exp_add]
    congr 1
    rw [h_step_val]
    dsimp only [δ]; ring
  rw [h_exp_rel]
  have h1 : 1 - Real.exp (-δ) ≤ δ := by
    have := Real.add_one_le_exp (-δ); linarith
  have h_split_deg : ((2 * (n + 1) : ℕ) : ℝ) = ((2 * n + 1 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  calc Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ)) -
         Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ)) * Real.exp (-δ)
      = Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ)) * (1 - Real.exp (-δ)) := by ring
    _ ≤ Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ)) * δ :=
        mul_le_mul_of_nonneg_left h1 hbase_pos.le
    _ = t * (((2 * (n + 1) : ℕ) : ℝ) * Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ))) := by
        dsimp only [δ]; ring
    _ = t * (((2 * n + 1 : ℕ) : ℝ) * Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ))) +
        t * Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ)) := by
        rw [h_split_deg]; ring

/-- Lemme 1B (Borne inférieure explicite sur `t * P_disc(t)` à coupure `M : ℕ`) -/
theorem hopf_heat_trace_sharp_lower_bound
    (t : ℝ) (ht : 0 < t) (M : ℕ) :
    1 - t * (M : ℝ) ≤
      (1 + 1 / ((2 * M + 1 : ℕ) : ℝ)) * (t * ∑' ℓ : ℕ, hopfBaseHeatMode t ℓ) := by
  have h_sum_mode := (hopf_infinite_heat_trace_uv_bounds t ht).1
  have h_nonneg_mode : ∀ n : ℕ, 0 ≤ hopfBaseHeatMode t n := by
    intro n; unfold hopfBaseHeatMode; positivity
  have h_part : ∀ N : ℕ, M ≤ N →
      1 - Real.exp (-t * ((N * (N + 1) : ℕ) : ℝ)) ≤
      (1 + 1 / ((2 * M + 1 : ℕ) : ℝ)) * (t * ∑ ℓ ∈ Finset.range N, hopfBaseHeatMode t ℓ) +
      t * (M : ℝ) := by
    intro N hMN
    have h_tel : 1 - Real.exp (-t * ((N * (N + 1) : ℕ) : ℝ)) =
        ∑ n ∈ Finset.range N,
          (Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ)) -
           Real.exp (-t * (((n + 1) * (n + 2) : ℕ) : ℝ))) := by
      clear hMN
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ← ih]
        ring
    have h_sum_ineq :
        ∑ n ∈ Finset.range N,
          (Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ)) -
           Real.exp (-t * (((n + 1) * (n + 2) : ℕ) : ℝ))) ≤
        t * (∑ n ∈ Finset.range N, hopfBaseHeatMode t n) +
        t * (∑ n ∈ Finset.range N, Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun n _ => hopf_mode_lower_telescoping t n)
    have h_exp_bound :
        ∑ n ∈ Finset.range N, Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ)) ≤
        (M : ℝ) + (1 / ((2 * M + 1 : ℕ) : ℝ)) *
          (∑ n ∈ Finset.range N, hopfBaseHeatMode t n) := by
      rw [← Finset.sum_range_add_sum_Ico _ hMN]
      have h_head : ∑ n ∈ Finset.range M, Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ)) ≤ (M : ℝ) := by
        calc ∑ n ∈ Finset.range M, Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ))
            ≤ ∑ _n ∈ Finset.range M, (1 : ℝ) := by
              refine Finset.sum_le_sum (fun n _ => Real.exp_le_one_iff.mpr ?_)
              have : 0 ≤ t * ((n * (n + 1) : ℕ) : ℝ) := by positivity
              linarith
          _ = (M : ℝ) := by simp
      have h_tail : ∑ n ∈ Finset.Ico M N, Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ)) ≤
          (1 / ((2 * M + 1 : ℕ) : ℝ)) * (∑ n ∈ Finset.range N, hopfBaseHeatMode t n) := by
        have h_ico_le : ∑ n ∈ Finset.Ico M N, Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ)) ≤
            ∑ n ∈ Finset.Ico M N, (1 / ((2 * M + 1 : ℕ) : ℝ)) * hopfBaseHeatMode t n := by
          refine Finset.sum_le_sum (fun n hn => ?_)
          have hMn : M ≤ n := (Finset.mem_Ico.mp hn).1
          have hMn_cast : (M : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hMn
          unfold hopfBaseHeatMode
          have hden_pos : (0 : ℝ) < ((2 * M + 1 : ℕ) : ℝ) := by positivity
          have hdeg_ge : ((2 * M + 1 : ℕ) : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by
            push_cast; linarith
          have hexp_pos : 0 < Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ)) := Real.exp_pos _
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hden_pos]
          nlinarith
        rw [← Finset.mul_sum] at h_ico_le
        have h_sub : ∑ n ∈ Finset.Ico M N, hopfBaseHeatMode t n ≤
            ∑ n ∈ Finset.range N, hopfBaseHeatMode t n :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun _ hn => Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2)
            (fun _ _ _ => h_nonneg_mode _)
        exact le_trans h_ico_le (mul_le_mul_of_nonneg_left h_sub (by positivity))
      linarith
    have h_mult_t : t * (∑ n ∈ Finset.range N, Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ))) ≤
        t * (M : ℝ) + (1 / ((2 * M + 1 : ℕ) : ℝ)) *
          (t * ∑ n ∈ Finset.range N, hopfBaseHeatMode t n) := by
      have := mul_le_mul_of_nonneg_left h_exp_bound ht.le
      linarith
    linarith
  have h_lhs_tendsto : Filter.Tendsto
      (fun N : ℕ => 1 - Real.exp (-t * ((N * (N + 1) : ℕ) : ℝ)))
      Filter.atTop (nhds 1) := by
    have h_lin : Filter.Tendsto (fun N : ℕ => ((N * (N + 1) : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
      refine tendsto_natCast_atTop_atTop.comp ?_
      exact Filter.tendsto_atTop_mono (fun N => Nat.le_mul_of_pos_right N (Nat.succ_pos N)) Filter.tendsto_id
    have h_neg : Filter.Tendsto (fun N : ℕ => -t * ((N * (N + 1) : ℕ) : ℝ))
        Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ht) h_lin
    have h_exp0 : Filter.Tendsto (fun N : ℕ => Real.exp (-t * ((N * (N + 1) : ℕ) : ℝ)))
        Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp h_neg
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h_exp0
  have h_rhs_tendsto : Filter.Tendsto
      (fun N : ℕ =>
        (1 + 1 / ((2 * M + 1 : ℕ) : ℝ)) * (t * ∑ ℓ ∈ Finset.range N, hopfBaseHeatMode t ℓ) +
        t * (M : ℝ))
      Filter.atTop
      (nhds ((1 + 1 / ((2 * M + 1 : ℕ) : ℝ)) * (t * ∑' ℓ : ℕ, hopfBaseHeatMode t ℓ) + t * (M : ℝ))) :=
    (((h_sum_mode.hasSum.tendsto_sum_nat).const_mul t).const_mul _).add tendsto_const_nhds
  have h_lim := le_of_tendsto_of_tendsto h_lhs_tendsto h_rhs_tendsto
    (Filter.eventually_ge_atTop M |>.mono fun N hMN => h_part N hMN)
  linarith

/-- Lemme 2A (Borne supérieure locale sur un mode `n < L` quand `t * (2 * L) ≤ 1`) -/
lemma hopf_mode_upper_telescoping (t : ℝ) (ht : 0 < t) (L n : ℕ) (hnL : n < L)
    (h_small : t * ((2 * L : ℕ) : ℝ) ≤ 1) :
    (1 - t * ((2 * L : ℕ) : ℝ)) * (t * hopfBaseHeatMode t n) ≤
      Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ)) -
      Real.exp (-t * (((n + 1) * (n + 2) : ℕ) : ℝ)) := by
  unfold hopfBaseHeatMode
  have h_step_val : (((n + 1) * (n + 2) : ℕ) : ℝ) =
      ((n * (n + 1) : ℕ) : ℝ) + ((2 * (n + 1) : ℕ) : ℝ) := by
    push_cast; ring
  set δ : ℝ := t * ((2 * (n + 1) : ℕ) : ℝ)
  have hδ_nonneg : 0 ≤ δ := by positivity
  have hbase_pos : 0 < Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ)) := Real.exp_pos _
  have h_exp_rel : Real.exp (-t * (((n + 1) * (n + 2) : ℕ) : ℝ)) =
      Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ)) * Real.exp (-δ) := by
    rw [← Real.exp_add]
    congr 1
    rw [h_step_val]
    dsimp only [δ]; ring
  rw [h_exp_rel]
  have hexp_ge : 1 + δ ≤ Real.exp δ := by
    have := Real.add_one_le_exp δ; linarith
  have hinv : Real.exp (-δ) ≤ (1 + δ)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) hexp_ge
  have hden : 0 < 1 + δ := by positivity
  have h_quad : (1 - δ) * δ ≤ 1 - Real.exp (-δ) := by
    have h1 : (1 - δ) * δ ≤ 1 - (1 + δ)⁻¹ := by
      rw [show 1 - (1 + δ)⁻¹ = δ / (1 + δ) by field_simp [hden.ne']; ring]
      rw [le_div_iff₀ hden]
      nlinarith [sq_nonneg δ]
    linarith
  have hδ_le : δ ≤ t * ((2 * L : ℕ) : ℝ) := by
    dsimp only [δ]
    have hdeg_nat : 2 * (n + 1) ≤ 2 * L := by omega
    have hdeg : ((2 * (n + 1) : ℕ) : ℝ) ≤ ((2 * L : ℕ) : ℝ) := Nat.cast_le.mpr hdeg_nat
    exact mul_le_mul_of_nonneg_left hdeg ht.le
  have h_deg_le : ((2 * n + 1 : ℕ) : ℝ) ≤ ((2 * (n + 1) : ℕ) : ℝ) := by
    push_cast; linarith
  have h_factor_nonneg : 0 ≤ 1 - t * ((2 * L : ℕ) : ℝ) := by linarith
  calc (1 - t * ((2 * L : ℕ) : ℝ)) *
         (t * (((2 * n + 1 : ℕ) : ℝ) * Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ))))
      ≤ (1 - δ) * (t * (((2 * (n + 1) : ℕ) : ℝ) * Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ)))) := by
        have h1 : (1 - t * ((2 * L : ℕ) : ℝ)) * ((2 * n + 1 : ℕ) : ℝ) ≤
            (1 - δ) * ((2 * (n + 1) : ℕ) : ℝ) := by
          nlinarith [show (0 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) by positivity]
        have h2 : 0 ≤ t * Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ)) := by positivity
        nlinarith
    _ = Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ)) * ((1 - δ) * δ) := by
        dsimp only [δ]; ring
    _ ≤ Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ)) * (1 - Real.exp (-δ)) :=
        mul_le_mul_of_nonneg_left h_quad hbase_pos.le
    _ = Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ)) -
        Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ)) * Real.exp (-δ) := by ring

/-- Lemme 2B (Borne supérieure explicite sur toute la trace infinie à coupure `L : ℕ`) -/
theorem hopf_heat_trace_sharp_upper_bound
    (t : ℝ) (ht : 0 < t) (L : ℕ) (h_small : t * ((2 * L : ℕ) : ℝ) ≤ 1) :
    (1 - t * ((2 * L : ℕ) : ℝ)) * (t * ∑' ℓ : ℕ, hopfBaseHeatMode t ℓ) ≤
      1 + ((2 * L + 1 : ℕ) : ℝ) * (t + 2) * Real.exp (-t * ((L * (L + 1) : ℕ) : ℝ)) := by
  have h_sum_mode := (hopf_infinite_heat_trace_uv_bounds t ht).1
  have h_nonneg_mode : ∀ n : ℕ, 0 ≤ hopfBaseHeatMode t n := by
    intro n; unfold hopfBaseHeatMode; positivity
  have h_factor_nonneg : 0 ≤ 1 - t * ((2 * L : ℕ) : ℝ) := by linarith
  have h_split_tsum : (∑' ℓ : ℕ, hopfBaseHeatMode t ℓ) =
      (∑ ℓ ∈ Finset.range L, hopfBaseHeatMode t ℓ) +
      (∑' k : ℕ, hopfBaseHeatMode t (k + L)) :=
    (h_sum_mode.sum_add_tsum_nat_add L).symm
  have h_head_bound :
      (1 - t * ((2 * L : ℕ) : ℝ)) * (t * ∑ ℓ ∈ Finset.range L, hopfBaseHeatMode t ℓ) ≤
      1 - Real.exp (-t * ((L * (L + 1) : ℕ) : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    have h_tel : 1 - Real.exp (-t * ((L * (L + 1) : ℕ) : ℝ)) =
        ∑ n ∈ Finset.range L,
          (Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ)) -
           Real.exp (-t * (((n + 1) * (n + 2) : ℕ) : ℝ))) := by
      clear h_small h_factor_nonneg h_split_tsum
      induction L with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ← ih]
        ring
    rw [h_tel]
    exact Finset.sum_le_sum (fun n hn =>
      hopf_mode_upper_telescoping t ht L n (Finset.mem_range.mp hn) h_small)
  have h_tail_bound :
      t * (∑' k : ℕ, hopfBaseHeatMode t (k + L)) ≤
      ((2 * L + 1 : ℕ) : ℝ) * (t + 2) * Real.exp (-t * ((L * (L + 1) : ℕ) : ℝ)) := by
    have h_sum_shift : Summable (fun k : ℕ => hopfBaseHeatMode t (k + L)) :=
      (summable_nat_add_iff L).mpr h_sum_mode
    have h_mode_simpler : ∀ k : ℕ,
        hopfBaseHeatMode t (k + L) ≤
        (((2 * L + 1 : ℕ) : ℝ) * Real.exp (-t * ((L * (L + 1) : ℕ) : ℝ))) *
          hopfBaseHeatMode t k := by
      intro k
      unfold hopfBaseHeatMode
      have h_idx_ge : ((L * (L + 1) : ℕ) : ℝ) + ((k * (k + 1) : ℕ) : ℝ) ≤
          (((k + L) * (k + L + 1) : ℕ) : ℝ) := by
        have hnat : L * (L + 1) + k * (k + 1) ≤ (k + L) * (k + L + 1) := by nlinarith
        exact_mod_cast hnat
      have h_exp_le : Real.exp (-t * (((k + L) * (k + L + 1) : ℕ) : ℝ)) ≤
          Real.exp (-t * ((L * (L + 1) : ℕ) : ℝ)) *
          Real.exp (-t * ((k * (k + 1) : ℕ) : ℝ)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith [mul_le_mul_of_nonneg_left h_idx_ge ht.le]
      have h_deg_prod : ((2 * (k + L) + 1 : ℕ) : ℝ) ≤
          ((2 * L + 1 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) := by
        have hnat : 2 * (k + L) + 1 ≤ (2 * L + 1) * (2 * k + 1) := by nlinarith
        exact_mod_cast hnat
      calc ((2 * (k + L) + 1 : ℕ) : ℝ) * Real.exp (-t * (((k + L) * (k + L + 1) : ℕ) : ℝ))
          ≤ (((2 * L + 1 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ)) *
            (Real.exp (-t * ((L * (L + 1) : ℕ) : ℝ)) *
             Real.exp (-t * ((k * (k + 1) : ℕ) : ℝ))) :=
            mul_le_mul h_deg_prod h_exp_le (Real.exp_pos _).le (by positivity)
        _ = (((2 * L + 1 : ℕ) : ℝ) * Real.exp (-t * ((L * (L + 1) : ℕ) : ℝ))) *
            (((2 * k + 1 : ℕ) : ℝ) * Real.exp (-t * ((k * (k + 1) : ℕ) : ℝ))) := by ring
    have h_tsum_tail := h_sum_shift.tsum_le_tsum h_mode_simpler (h_sum_mode.mul_left _)
    rw [tsum_mul_left] at h_tsum_tail
    have h_uv_ub := (hopf_infinite_heat_trace_uv_bounds t ht).2.2
    calc t * (∑' k : ℕ, hopfBaseHeatMode t (k + L))
        ≤ t * ((((2 * L + 1 : ℕ) : ℝ) * Real.exp (-t * ((L * (L + 1) : ℕ) : ℝ))) *
              (∑' k : ℕ, hopfBaseHeatMode t k)) :=
          mul_le_mul_of_nonneg_left h_tsum_tail ht.le
      _ = (((2 * L + 1 : ℕ) : ℝ) * Real.exp (-t * ((L * (L + 1) : ℕ) : ℝ))) *
          (t * (∑' k : ℕ, hopfBaseHeatMode t k)) := by ring
      _ ≤ (((2 * L + 1 : ℕ) : ℝ) * Real.exp (-t * ((L * (L + 1) : ℕ) : ℝ))) * (t + 2) :=
          mul_le_mul_of_nonneg_left h_uv_ub (by positivity)
      _ = ((2 * L + 1 : ℕ) : ℝ) * (t + 2) * Real.exp (-t * ((L * (L + 1) : ℕ) : ℝ)) := by ring
  rw [h_split_tsum, mul_add, mul_add]
  have h_tail_scaled :
      (1 - t * ((2 * L : ℕ) : ℝ)) * (t * ∑' k : ℕ, hopfBaseHeatMode t (k + L)) ≤
      t * (∑' k : ℕ, hopfBaseHeatMode t (k + L)) := by
    have h_t_nonneg : 0 ≤ t * (∑' k : ℕ, hopfBaseHeatMode t (k + L)) :=
      mul_nonneg ht.le (tsum_nonneg (fun k => h_nonneg_mode (k + L)))
    have h_pos_term : 0 ≤ t * ((2 * L : ℕ) : ℝ) := by positivity
    nlinarith
  have hexp_nonneg : 0 ≤ Real.exp (-t * ((L * (L + 1) : ℕ) : ℝ)) := (Real.exp_pos _).le
  linarith

#print axioms hopf_mode_lower_telescoping
#print axioms hopf_heat_trace_sharp_lower_bound
#print axioms hopf_mode_upper_telescoping
#print axioms hopf_heat_trace_sharp_upper_bound

/-- Théorème 3 (Limite spectrale exacte de Weyl sur la sphère de Hopf `S²`) :
    Sans aucun postulat de noyau de la chaleur continu `P(t) = C/t`, la trace discrète
    exacte `P_disc(t) = ∑' ℓ : ℕ, (2ℓ + 1) * exp(-t * ℓ * (ℓ + 1))` de l'opérateur réduit
    sur la base de Hopf `S²` (sous courbure de Berry–Cartan `Ω = 2`) satisfait :
      `lim_{t → 0⁺} t * P_disc(t) = 1 = Ω / 2`. -/
theorem hopf_weyl_exact_uv_limit_one :
    Filter.Tendsto
      (fun t : ℝ => t * ∑' ℓ : ℕ, hopfBaseHeatMode t ℓ)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds 1) := by
  let lowFn : ℝ → ℝ := fun t => (1 - t ^ (1 / 2 : ℝ)) / (1 + t ^ (1 / 2 : ℝ))
  let highFn : ℝ → ℝ := fun t =>
    (1 + 9 * (t ^ (-(3 / 4 : ℝ)) * Real.exp (-(1 / 4 : ℝ) * t ^ (-(1 / 2 : ℝ))))) /
    (1 - 2 * t ^ (1 / 4 : ℝ))
  have h_rpow_half : Filter.Tendsto (fun t : ℝ => t ^ (1 / 2 : ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hc : Continuous (fun t : ℝ => t ^ (1 / 2 : ℝ)) :=
      Real.continuous_rpow_const (by norm_num)
    have hcw : ContinuousWithinAt (fun t : ℝ => t ^ (1 / 2 : ℝ)) (Set.Ioi 0) 0 :=
      hc.continuousWithinAt
    simpa only [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using hcw.tendsto
  have h_rpow_quarter : Filter.Tendsto (fun t : ℝ => t ^ (1 / 4 : ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hc : Continuous (fun t : ℝ => t ^ (1 / 4 : ℝ)) :=
      Real.continuous_rpow_const (by norm_num)
    have hcw : ContinuousWithinAt (fun t : ℝ => t ^ (1 / 4 : ℝ)) (Set.Ioi 0) 0 :=
      hc.continuousWithinAt
    simpa only [Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] using hcw.tendsto
  have h_low_tendsto : Filter.Tendsto lowFn (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    dsimp only [lowFn]
    have hnum : Filter.Tendsto (fun t : ℝ => 1 - t ^ (1 / 2 : ℝ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h_rpow_half
    have hden : Filter.Tendsto (fun t : ℝ => 1 + t ^ (1 / 2 : ℝ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h_rpow_half
    have hdiv := hnum.div hden one_ne_zero
    simpa only [div_one] using (show Filter.Tendsto (fun t : ℝ => (1 - t ^ (1 / 2 : ℝ)) / (1 + t ^ (1 / 2 : ℝ))) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 1)) from hdiv)
  have h_tail_tendsto : Filter.Tendsto
      (fun t : ℝ => t ^ (-(3 / 4 : ℝ)) * Real.exp (-(1 / 4 : ℝ) * t ^ (-(1 / 2 : ℝ))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h_u_top : Filter.Tendsto (fun t : ℝ => (1 / 4 : ℝ) * t ^ (-(1 / 2 : ℝ)))
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
      have h_inv_half : Filter.Tendsto (fun t : ℝ => (t ^ (1 / 2 : ℝ))⁻¹)
          (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
        refine tendsto_inv_nhdsGT_zero.comp ?_
        rw [tendsto_nhdsWithin_iff]
        exact ⟨h_rpow_half, Filter.eventually_of_mem self_mem_nhdsWithin
          (fun t ht => Real.rpow_pos_of_pos ht _)⟩
      have h_mul := Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4) h_inv_half
      refine h_mul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [Real.rpow_neg ht.le (1 / 2 : ℝ)]
    have h_z2 : Filter.Tendsto (fun u : ℝ => u ^ 2 * Real.exp (-u)) Filter.atTop (nhds 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have h_comp := (h_z2.comp h_u_top).const_mul 16
    simp only [mul_zero] at h_comp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_comp ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : 0 < t := ht
      positivity
    · filter_upwards [Filter.eventually_of_mem
        (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 81)) (fun _ h => h)] with t ht
      have ht_pos : 0 < t := ht.1
      have ht_le : t ≤ 1 / 81 := ht.2.le
      have ht_le16 : t ≤ 1 / 16 := by linarith
      have h_thalf_ge : 4 ≤ t ^ (-(1 / 2 : ℝ)) := by
        have h1 : t ^ (1 / 2 : ℝ) ≤ 1 / 4 := by
          calc t ^ (1 / 2 : ℝ) ≤ ((1 / 16 : ℝ)) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow ht_pos.le ht_le16 (by norm_num)
            _ = (((1 / 4 : ℝ) ^ 2)) ^ (1 / 2 : ℝ) := by norm_num
            _ = (((1 / 4 : ℝ) ^ (2 : ℝ))) ^ (1 / 2 : ℝ) := by norm_cast
            _ = (1 / 4 : ℝ) ^ ((2 : ℝ) * (1 / 2 : ℝ)) := (Real.rpow_mul (by norm_num) _ _).symm
            _ = 1 / 4 := by norm_num
        rw [Real.rpow_neg ht_pos.le (1 / 2 : ℝ)]
        have hp : 0 < t ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ht_pos _
        rw [le_inv_comm₀ (by norm_num) hp]
        simpa [one_div] using h1
      have h_t34_le : t ^ (-(3 / 4 : ℝ)) ≤ 16 * ((1 / 4 : ℝ) * t ^ (-(1 / 2 : ℝ))) ^ 2 := by
        have h_pow_rel : t ^ (-(3 / 4 : ℝ)) ≤ t ^ (-1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_ge ht_pos (by linarith) (by norm_num)
        have h_tm1 : t ^ (-1 : ℝ) = (t ^ (-(1 / 2 : ℝ))) ^ 2 := by
          calc t ^ (-1 : ℝ) = t ^ ((-(1 / 2 : ℝ)) * (2 : ℝ)) := by norm_num
            _ = (t ^ (-(1 / 2 : ℝ))) ^ (2 : ℝ) := Real.rpow_mul ht_pos.le _ _
            _ = (t ^ (-(1 / 2 : ℝ))) ^ 2 := by norm_cast
        have h_id : 16 * ((1 / 4 : ℝ) * t ^ (-(1 / 2 : ℝ))) ^ 2 = (t ^ (-(1 / 2 : ℝ))) ^ 2 := by ring
        linarith
      calc t ^ (-(3 / 4 : ℝ)) * Real.exp (-(1 / 4 : ℝ) * t ^ (-(1 / 2 : ℝ)))
          ≤ (16 * ((1 / 4 : ℝ) * t ^ (-(1 / 2 : ℝ))) ^ 2) *
            Real.exp (-((1 / 4 : ℝ) * t ^ (-(1 / 2 : ℝ)))) := by
            have h_eq_arg : -(1 / 4 : ℝ) * t ^ (-(1 / 2 : ℝ)) = -((1 / 4 : ℝ) * t ^ (-(1 / 2 : ℝ))) := by ring
            rw [h_eq_arg]
            exact mul_le_mul_of_nonneg_right h_t34_le (Real.exp_pos _).le
        _ = 16 * (((1 / 4 : ℝ) * t ^ (-(1 / 2 : ℝ))) ^ 2 *
              Real.exp (-((1 / 4 : ℝ) * t ^ (-(1 / 2 : ℝ))))) := by ring
  have h_high_tendsto : Filter.Tendsto highFn (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    dsimp only [highFn]
    have hnum : Filter.Tendsto
        (fun t : ℝ => 1 + 9 * (t ^ (-(3 / 4 : ℝ)) * Real.exp (-(1 / 4 : ℝ) * t ^ (-(1 / 2 : ℝ)))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (h_tail_tendsto.const_mul 9)
    have hden : Filter.Tendsto (fun t : ℝ => 1 - 2 * t ^ (1 / 4 : ℝ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (h_rpow_quarter.const_mul 2)
    have hdiv := hnum.div hden one_ne_zero
    simpa only [div_one] using (show Filter.Tendsto (fun t : ℝ => (1 + 9 * (t ^ (-(3 / 4 : ℝ)) * Real.exp (-(1 / 4 : ℝ) * t ^ (-(1 / 2 : ℝ))))) / (1 - 2 * t ^ (1 / 4 : ℝ))) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 1)) from hdiv)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_low_tendsto h_high_tendsto ?_ ?_
  · filter_upwards [Filter.eventually_of_mem
      (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 81)) (fun _ h => h)] with t ht
    have ht_pos : 0 < t := ht.1
    set M : ℕ := Nat.floor (t ^ (-(1 / 2 : ℝ)))
    have hM_le : (M : ℝ) ≤ t ^ (-(1 / 2 : ℝ)) := Nat.floor_le (by positivity)
    have hM_gt : t ^ (-(1 / 2 : ℝ)) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    have ht_half_pos : 0 < t ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ht_pos _
    have h_t_mul_half : t * t ^ (-(1 / 2 : ℝ)) = t ^ (1 / 2 : ℝ) := by
      calc t * t ^ (-(1 / 2 : ℝ)) = t ^ (1 : ℝ) * t ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
        _ = t ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := (Real.rpow_add ht_pos _ _).symm
        _ = t ^ (1 / 2 : ℝ) := by norm_num
    have h_tM : t * (M : ℝ) ≤ t ^ (1 / 2 : ℝ) := by
      calc t * (M : ℝ) ≤ t * t ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hM_le ht_pos.le
        _ = t ^ (1 / 2 : ℝ) := h_t_mul_half
    have h_inv_2M1 : 1 / ((2 * M + 1 : ℕ) : ℝ) ≤ t ^ (1 / 2 : ℝ) := by
      have h2M1_ge : t ^ (-(1 / 2 : ℝ)) ≤ ((2 * M + 1 : ℕ) : ℝ) := by
        have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
        push_cast; linarith
      have h_thalf_inv : t ^ (1 / 2 : ℝ) = (t ^ (-(1 / 2 : ℝ)))⁻¹ := by
        rw [Real.rpow_neg ht_pos.le (1 / 2 : ℝ), inv_inv]
      rw [h_thalf_inv, one_div]
      exact inv_anti₀ (Real.rpow_pos_of_pos ht_pos _) h2M1_ge
    have h_lb := hopf_heat_trace_sharp_lower_bound t ht_pos M
    have h_trace_nonneg : 0 ≤ t * ∑' ℓ : ℕ, hopfBaseHeatMode t ℓ :=
      mul_nonneg ht_pos.le (tsum_nonneg (fun ℓ => by unfold hopfBaseHeatMode; positivity))
    dsimp only [lowFn]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · filter_upwards [Filter.eventually_of_mem
      (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 81)) (fun _ h => h)] with t ht
    have ht_pos : 0 < t := ht.1
    have ht_le : t ≤ 1 / 81 := ht.2.le
    have ht_le16 : t ≤ 1 / 16 := by linarith
    set L : ℕ := Nat.floor (t ^ (-(3 / 4 : ℝ)))
    have hL_le : (L : ℝ) ≤ t ^ (-(3 / 4 : ℝ)) := Nat.floor_le (by positivity)
    have hL_gt : t ^ (-(3 / 4 : ℝ)) < (L : ℝ) + 1 := Nat.lt_floor_add_one _
    have h_t_mul_34 : t * t ^ (-(3 / 4 : ℝ)) = t ^ (1 / 4 : ℝ) := by
      calc t * t ^ (-(3 / 4 : ℝ)) = t ^ (1 : ℝ) * t ^ (-(3 / 4 : ℝ)) := by rw [Real.rpow_one]
        _ = t ^ ((1 : ℝ) + -(3 / 4 : ℝ)) := (Real.rpow_add ht_pos _ _).symm
        _ = t ^ (1 / 4 : ℝ) := by norm_num
    have h_t14_le : t ^ (1 / 4 : ℝ) ≤ 1 / 3 := by
      calc t ^ (1 / 4 : ℝ) ≤ ((1 / 81 : ℝ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow ht_pos.le ht_le (by norm_num)
        _ = (((1 / 3 : ℝ) ^ 4)) ^ (1 / 4 : ℝ) := by norm_num
        _ = (((1 / 3 : ℝ) ^ (4 : ℝ))) ^ (1 / 4 : ℝ) := by norm_cast
        _ = (1 / 3 : ℝ) ^ ((4 : ℝ) * (1 / 4 : ℝ)) := (Real.rpow_mul (by norm_num) _ _).symm
        _ = 1 / 3 := by norm_num
    have h_t2L : t * ((2 * L : ℕ) : ℝ) ≤ 2 * t ^ (1 / 4 : ℝ) := by
      have h2L : ((2 * L : ℕ) : ℝ) ≤ 2 * t ^ (-(3 / 4 : ℝ)) := by push_cast; linarith
      calc t * ((2 * L : ℕ) : ℝ) ≤ t * (2 * t ^ (-(3 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left h2L ht_pos.le
        _ = 2 * (t * t ^ (-(3 / 4 : ℝ))) := by ring
        _ = 2 * t ^ (1 / 4 : ℝ) := by rw [h_t_mul_34]
    have h_small : t * ((2 * L : ℕ) : ℝ) ≤ 1 := by linarith
    have h_ub := hopf_heat_trace_sharp_upper_bound t ht_pos L h_small
    have h_t34_ge : 8 ≤ t ^ (-(3 / 4 : ℝ)) := by
      have h1 : t ^ (3 / 4 : ℝ) ≤ 1 / 8 := by
        calc t ^ (3 / 4 : ℝ) ≤ ((1 / 16 : ℝ)) ^ (3 / 4 : ℝ) :=
              Real.rpow_le_rpow ht_pos.le ht_le16 (by norm_num)
          _ = (((1 / 2 : ℝ) ^ 4)) ^ (3 / 4 : ℝ) := by norm_num
          _ = (((1 / 2 : ℝ) ^ (4 : ℝ))) ^ (3 / 4 : ℝ) := by norm_cast
          _ = (1 / 2 : ℝ) ^ ((4 : ℝ) * (3 / 4 : ℝ)) := (Real.rpow_mul (by norm_num) _ _).symm
          _ = 1 / 8 := by norm_num
      rw [Real.rpow_neg ht_pos.le (3 / 4 : ℝ)]
      have hp : 0 < t ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos ht_pos _
      rw [le_inv_comm₀ (by norm_num) hp]
      simpa [one_div] using h1
    have h_L1_ge : (1 / 2 : ℝ) * t ^ (-(3 / 4 : ℝ)) ≤ (L : ℝ) + 1 := by linarith
    have h_L_ge : (1 / 2 : ℝ) * t ^ (-(3 / 4 : ℝ)) ≤ (L : ℝ) := by linarith
    have h_tLL1 : (1 / 4 : ℝ) * t ^ (-(1 / 2 : ℝ)) ≤ t * ((L * (L + 1) : ℕ) : ℝ) := by
      have h_sq_t34 : (t ^ (-(3 / 4 : ℝ))) ^ 2 = t ^ (-(3 / 2 : ℝ)) := by
        calc (t ^ (-(3 / 4 : ℝ))) ^ 2 = (t ^ (-(3 / 4 : ℝ))) ^ (2 : ℝ) := by norm_cast
          _ = t ^ ((-(3 / 4 : ℝ)) * 2) := (Real.rpow_mul ht_pos.le _ _).symm
          _ = t ^ (-(3 / 2 : ℝ)) := by norm_num
      have h_t_sq : t * (t ^ (-(3 / 4 : ℝ))) ^ 2 = t ^ (-(1 / 2 : ℝ)) := by
        rw [h_sq_t34]
        calc t * t ^ (-(3 / 2 : ℝ)) = t ^ (1 : ℝ) * t ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_one]
          _ = t ^ ((1 : ℝ) + -(3 / 2 : ℝ)) := (Real.rpow_add ht_pos _ _).symm
          _ = t ^ (-(1 / 2 : ℝ)) := by norm_num
      have h_prod_L : (1 / 4 : ℝ) * (t ^ (-(3 / 4 : ℝ))) ^ 2 ≤ ((L * (L + 1) : ℕ) : ℝ) := by
        push_cast
        nlinarith [show (0 : ℝ) ≤ t ^ (-(3 / 4 : ℝ)) by positivity]
      calc (1 / 4 : ℝ) * t ^ (-(1 / 2 : ℝ))
          = t * ((1 / 4 : ℝ) * (t ^ (-(3 / 4 : ℝ))) ^ 2) := by rw [← h_t_sq]; ring
        _ ≤ t * ((L * (L + 1) : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h_prod_L ht_pos.le
    have h_exp_ub : Real.exp (-t * ((L * (L + 1) : ℕ) : ℝ)) ≤
        Real.exp (-(1 / 4 : ℝ) * t ^ (-(1 / 2 : ℝ))) := by
      apply Real.exp_le_exp.mpr
      linarith
    have h_2L1_ub : ((2 * L + 1 : ℕ) : ℝ) ≤ 3 * t ^ (-(3 / 4 : ℝ)) := by
      push_cast; linarith
    have h_t2_ub : t + 2 ≤ 3 := by linarith
    have h_tail_total : ((2 * L + 1 : ℕ) : ℝ) * (t + 2) * Real.exp (-t * ((L * (L + 1) : ℕ) : ℝ)) ≤
        9 * (t ^ (-(3 / 4 : ℝ)) * Real.exp (-(1 / 4 : ℝ) * t ^ (-(1 / 2 : ℝ)))) := by
      calc ((2 * L + 1 : ℕ) : ℝ) * (t + 2) * Real.exp (-t * ((L * (L + 1) : ℕ) : ℝ))
          ≤ (3 * t ^ (-(3 / 4 : ℝ))) * 3 * Real.exp (-(1 / 4 : ℝ) * t ^ (-(1 / 2 : ℝ))) := by
            have h1 : ((2 * L + 1 : ℕ) : ℝ) * (t + 2) ≤ (3 * t ^ (-(3 / 4 : ℝ))) * 3 := by
              nlinarith [show (0 : ℝ) ≤ ((2 * L + 1 : ℕ) : ℝ) by positivity]
            exact mul_le_mul h1 h_exp_ub (Real.exp_pos _).le (by positivity)
        _ = 9 * (t ^ (-(3 / 4 : ℝ)) * Real.exp (-(1 / 4 : ℝ) * t ^ (-(1 / 2 : ℝ)))) := by ring
    have h_den_pos : 0 < 1 - 2 * t ^ (1 / 4 : ℝ) := by linarith
    have h_trace_nonneg : 0 ≤ t * ∑' ℓ : ℕ, hopfBaseHeatMode t ℓ :=
      mul_nonneg ht_pos.le (tsum_nonneg (fun ℓ => by unfold hopfBaseHeatMode; positivity))
    dsimp only [highFn]
    rw [le_div_iff₀ h_den_pos]
    nlinarith

#print axioms hopf_weyl_exact_uv_limit_one

end MCDS.HopfWeylExactLimitP15

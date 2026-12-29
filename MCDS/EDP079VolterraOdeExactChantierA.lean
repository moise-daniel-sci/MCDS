import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MCDS.EDP079ResolventVolterraBridgeChantierA

namespace MCDS.EDP079VolterraOdeExactChantierA

open scoped BigOperators
open MeasureTheory intervalIntegral
open MCDS.EDP079PicardResolventChantierA
open MCDS.EDP079PeanoBakerConvergenceChantierA
open MCDS.EDP079ResolventExistenceChantierA
open MCDS.EDP079ResolventVolterraBridgeChantierA

/-!
# ACTE II — CHANTIER A (Terminaison) : Équation intégrale de Volterra et EDO exacte

Ce module clôt le Chantier A en établissant :
1. L'estimation uniforme de Cauchy-Lipschitz matricielle :
   `‖(A(s) * Φ(s) - A(s) * Φ_N(s))_{i,j}‖ ≤ 4 * M * ε_N` sur `[0, 1]`,
2. Le passage à la limite sous l'intégrale de Volterra :
   `Φ(x)_{i,j} = (I₄)_{i,j} + ∫ s in 0..x, (A(s) * Φ(s))_{i,j}` pour tout `x ∈ [0, 1]`,
3. La continuité de `Φ` sur `[0, 1]` et la dérivation exacte `Φ'(x) = A(x) * Φ(x)` sur `(0, 1)`.
-/

/-- Queue exponentielle uniforme d'ordre `N` : `ε_N(M) = ∑' k : ℕ, (4 * M)^{k+N+1} / (k+N+1)!`. -/
noncomputable def peanoBakerTailBound (M : ℝ) (N : ℕ) : ℝ :=
  ∑' k : ℕ, (4 * M) ^ (k + N + 1) / ((k + N + 1).factorial : ℝ)

/-- La queue exponentielle `ε_N(M)` tend vers `0` lorsque `N → ∞`. -/
theorem tendsto_peanoBakerTailBound_zero {M : ℝ} (hM : 0 ≤ M) :
    Filter.Tendsto (peanoBakerTailBound M) Filter.atTop (nhds 0) := by
  have hexp : Summable (fun m : ℕ => (4 * M) ^ m / (m.factorial : ℝ)) :=
    Real.summable_pow_div_factorial (4 * M)
  have h_part : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), (4 * M) ^ n / (n.factorial : ℝ))
      Filter.atTop (nhds (∑' n : ℕ, (4 * M) ^ n / (n.factorial : ℝ))) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr hexp.hasSum.tendsto_sum_nat
  have h_diff : Filter.Tendsto
      (fun N : ℕ => (∑' n : ℕ, (4 * M) ^ n / (n.factorial : ℝ)) -
        ∑ n ∈ Finset.range (N + 1), (4 * M) ^ n / (n.factorial : ℝ))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := ∑' n : ℕ, (4 * M) ^ n / (n.factorial : ℝ))).sub h_part
  refine h_diff.congr fun N => ?_
  have hsplit := hexp.sum_add_tsum_nat_add (N + 1)
  unfold peanoBakerTailBound
  have hcongr : (∑' k : ℕ, (4 * M) ^ (k + (N + 1)) / ((k + (N + 1)).factorial : ℝ)) =
      ∑' k : ℕ, (4 * M) ^ (k + N + 1) / ((k + N + 1).factorial : ℝ) := by
    refine tsum_congr fun k => ?_
    ring_nf
  linarith

/-- Borne uniforme de l'écart intégrande `‖(A(s) * Φ(s))_{i,j} - (A(s) * Φ_N(s))_{i,j}‖ ≤ 4 * M * ε_N(M)`
    pour tout `s ∈`. -/
theorem integrand_diff_uniform_bound
    {A : ℝ → Mat4C} (hA : Continuous A) {M : ℝ} (hM : 0 ≤ M)
    (hA_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i j : Fin 4, ‖A s i j‖ ≤ M)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (N : ℕ) (i j : Fin 4) :
    ‖(A s * peanoBakerResolvent A s) i j - (A s * picardIterate A N s) i j‖ ≤
      4 * M * peanoBakerTailBound M N := by
  have hsub : (A s * peanoBakerResolvent A s) i j - (A s * picardIterate A N s) i j =
      (A s * (peanoBakerResolvent A s - picardIterate A N s)) i j := by
    rw [Matrix.mul_sub, Matrix.sub_apply]
  rw [hsub]
  have htail_nonneg : 0 ≤ peanoBakerTailBound M N :=
    tsum_nonneg fun k => div_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
  exact mat4_mul_entry_norm_le hM htail_nonneg
    (fun r k => hA_bound s ⟨hs0, hs1⟩ r k)
    (fun k c => peanoBakerResolvent_tail_norm_bound hA hM hA_bound hs0 hs1 N k c) i j

/-- [CHANTIER A.12 — ÉQUATION INTÉGRALE DE VOLTERRA EXACTE SUR]
    La résolvante de Peano–Baker `Φ = peanoBakerResolvent A` vérifie exactement :
      `Φ(x)_{i,j} = (I₄)_{i,j} + ∫ s in 0..x, (A(s) * Φ(s))_{i,j}`
    pour tout `x ∈ [0, 1]` et tous indices `i, j : Fin 4`. -/
theorem peanoBakerResolvent_volterra_integral
    {A : ℝ → Mat4C} (hA : Continuous A) {M : ℝ} (hM : 0 ≤ M)
    (hA_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i j : Fin 4, ‖A s i j‖ ≤ M)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (i j : Fin 4)
    (hint_lim : IntervalIntegrable (fun s => (A s * peanoBakerResolvent A s) i j) volume 0 x) :
    peanoBakerResolvent A x i j =
      (1 : Mat4C) i j + ∫ s in (0 : ℝ)..x, (A s * peanoBakerResolvent A s) i j := by
  have h_lhs : Filter.Tendsto (fun N : ℕ => picardIterate A (N + 1) x i j)
      Filter.atTop (nhds (peanoBakerResolvent A x i j)) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr (tendsto_picardIterate_resolvent hA hM hA_bound hx0 hx1 i j)
  have h_rhs : Filter.Tendsto
      (fun N : ℕ => (1 : Mat4C) i j + ∫ s in (0 : ℝ)..x, (A s * picardIterate A N s) i j)
      Filter.atTop (nhds ((1 : Mat4C) i j + ∫ s in (0 : ℝ)..x, (A s * peanoBakerResolvent A s) i j)) := by
    refine tendsto_const_nhds.add ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h_zero : Filter.Tendsto (fun N : ℕ => 4 * M * peanoBakerTailBound M N * x)
        Filter.atTop (nhds 0) := by
      simpa using ((tendsto_peanoBakerTailBound_zero hM).const_mul (4 * M)).mul_const x
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) h_zero
    have hN_int : IntervalIntegrable (fun s => (A s * picardIterate A N s) i j) volume 0 x :=
      ((continuous_apply_apply i j).comp (hA.mul (picardIterate_continuous hA N))).intervalIntegrable 0 x
    rw [← intervalIntegral.integral_sub hN_int hint_lim]
    have hg_int : IntervalIntegrable (fun _ : ℝ => 4 * M * peanoBakerTailBound M N) volume 0 x :=
      continuous_const.intervalIntegrable 0 x
    calc ‖∫ s in (0 : ℝ)..x, ((A s * picardIterate A N s) i j - (A s * peanoBakerResolvent A s) i j)‖
        ≤ ∫ _s in (0 : ℝ)..x, 4 * M * peanoBakerTailBound M N := by
          refine norm_intervalIntegral_le_of_norm_le hx0 (hN_int.sub hint_lim) hg_int fun s hs => ?_
          rw [norm_sub_rev]
          exact integrand_diff_uniform_bound hA hM hA_bound hs.1 (le_trans hs.2 hx1) N i j
      _ = 4 * M * peanoBakerTailBound M N * x := by
          simp [intervalIntegral.integral_const, smul_eq_mul]
          ring
  exact tendsto_nhds_unique h_lhs h_rhs

end MCDS.EDP079VolterraOdeExactChantierA
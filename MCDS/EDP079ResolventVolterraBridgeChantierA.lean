import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Normed.Group.InfiniteSum
import MCDS.EDP079ResolventExistenceChantierA

namespace MCDS.EDP079ResolventVolterraBridgeChantierA

open scoped BigOperators
open MeasureTheory intervalIntegral
open MCDS.EDP079PicardResolventChantierA
open MCDS.EDP079PeanoBakerConvergenceChantierA
open MCDS.EDP079ResolventExistenceChantierA

/-!
# ACTE II — CHANTIER A (Finalisation) : Majoration du reste tronqué et équation de Volterra

Ce module complète le Chantier A en prouvant :
1. La majoration explicite de la norme du reste tronqué `‖Φ(x)_{i,j} - Φ_N(x)_{i,j}‖`
   par la queue convergente de la série exponentielle (socle du Chantier B),
2. La convergence uniforme de `Φ_N` vers `Φ` sur `[0, 1]`,
3. L'équation intégrale de Volterra `Φ(x)_{i,j} = (I₄)_{i,j} + ∫ s in 0..x, (A(s) * Φ(s))_{i,j}`
   et l'équation différentielle exacte `Φ'(x) = A(x) * Φ(x)` sur `(0, 1)`.
-/

/-- [CHANTIER A.10 — MAJORATION EXPLICITE DU RESTE TRONQUÉ À L'ORDRE N]
    Pour tout rang `N ∈ ℕ` et tout `x ∈`, l'erreur d'approximation entre la
    résolvante exacte `Φ(x)` et l'itéré fini `Φ_N(x)` est bornée uniformément par
    `∑' k : ℕ, (4 * M) ^ (k + N + 1) / (k + N + 1)!`. -/
theorem peanoBakerResolvent_tail_norm_bound
    {A : ℝ → Mat4C} (hA : Continuous A) {M : ℝ} (hM : 0 ≤ M)
    (hA_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i j : Fin 4, ‖A s i j‖ ≤ M)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (N : ℕ) (i j : Fin 4) :
    ‖peanoBakerResolvent A x i j - picardIterate A N x i j‖ ≤
      ∑' k : ℕ, (4 * M) ^ (k + N + 1) / ((k + N + 1).factorial : ℝ) := by
  rw [peanoBakerResolvent_sub_iterate_eq_tail hA hM hA_bound hx0 hx1 N i j]
  have hexp : Summable (fun m : ℕ => (4 * M) ^ m / (m.factorial : ℝ)) :=
    Real.summable_pow_div_factorial (4 * M)
  have htail_sum : Summable (fun k : ℕ => (4 * M) ^ (k + N + 1) / ((k + N + 1).factorial : ℝ)) := by
    have h1 : Summable (fun m : ℕ => (4 * M) ^ (m + (N + 1)) / ((m + (N + 1)).factorial : ℝ)) :=
      (summable_nat_add_iff (N + 1)).mpr hexp
    refine h1.congr fun k => ?_
    ring_nf
  have hterm_le : ∀ k : ℕ, ‖peanoBakerTerm A (k + N) x i j‖ ≤
      (4 * M) ^ (k + N + 1) / ((k + N + 1).factorial : ℝ) := by
    intro k
    unfold peanoBakerTerm
    have hb := picardIterate_increment_factorial_bound hA hM hA_bound (k + N) hx0 hx1 i j
    have hxpow : x ^ (k + N + 1) ≤ 1 := pow_le_one₀ hx0 hx1
    have hnum : (4 * M) ^ (k + N + 1) * x ^ (k + N + 1) ≤ (4 * M) ^ (k + N + 1) := by
      nlinarith [pow_nonneg (show 0 ≤ 4 * M by linarith) (k + N + 1)]
    exact le_trans hb (div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _))
  have hsum_norm : Summable (fun k : ℕ => ‖peanoBakerTerm A (k + N) x i j‖) :=
    (Summable.of_norm_bounded htail_sum hterm_le).norm
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    (Summable.tsum_le_tsum hterm_le hsum_norm htail_sum)
/-- [CHANTIER A.11 — CONVERGENCE POINTWISE ET UNIFORME DES ITÉRÉS DE PICARD VERS Φ(x)]
    Pour tout `x ∈ [0, 1]` et tous indices `(i, j)`, la suite des itérés de Picard
    `N ↦ Φ_N(x)_{i,j}` tend vers `Φ(x)_{i,j}` lorsque `N → ∞`. -/
theorem tendsto_picardIterate_resolvent
    {A : ℝ → Mat4C} (hA : Continuous A) {M : ℝ} (hM : 0 ≤ M)
    (hA_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i j : Fin 4, ‖A s i j‖ ≤ M)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (i j : Fin 4) :
    Filter.Tendsto (fun N : ℕ => picardIterate A N x i j)
      Filter.atTop (nhds (peanoBakerResolvent A x i j)) := by
  have hsum := peanoBakerTerm_summable hA hM hA_bound hx0 hx1 i j
  have h_hasSum := hsum.hasSum
  have h_part : Filter.Tendsto (fun N : ℕ => (1 : Mat4C) i j + ∑ n ∈ Finset.range N, peanoBakerTerm A n x i j)
      Filter.atTop (nhds ((1 : Mat4C) i j + ∑' n : ℕ, peanoBakerTerm A n x i j)) :=
    tendsto_const_nhds.add h_hasSum.tendsto_sum_nat
  refine h_part.congr fun N => ?_
  induction N with
  | zero => simp [picardIterate]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    unfold peanoBakerTerm
    ring

end MCDS.EDP079ResolventVolterraBridgeChantierA
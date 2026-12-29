import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Exponential
import MCDS.EDP079PeanoBakerConvergenceChantierA

namespace MCDS.EDP079ResolventExistenceChantierA

open scoped BigOperators
open MCDS.EDP079PicardResolventChantierA
open MCDS.EDP079PeanoBakerConvergenceChantierA

/-!
# ACTE II — CHANTIER A (Clôture) : Convergence de la série de Peano–Baker et résolvante Φ(x)

Ce module finalise le Chantier A en définissant la limite de Peano–Baker :
  Φ(x)_{i,j} = (I₄)_{i,j} + ∑' n : ℕ, (Φ_{n+1}(x) - Φ_n(x))_{i,j}
et en prouvant :
1. La sommabilité normale uniforme de la série de Peano–Baker sur `[0, 1]`,
2. La condition initiale exacte `Φ(0) = I₄`,
3. L'estimation de reste tronqué à l'ordre `N` (passerelle directe vers le Chantier B).
-/

/-- Terme général d'ordre `n` de la série télescopique de Peano–Baker. -/
noncomputable def peanoBakerTerm (A : ℝ → Mat4C) (n : ℕ) (x : ℝ) (i j : Fin 4) : ℂ :=
  picardIterate A (n + 1) x i j - picardIterate A n x i j

/-- Résolvante fondamentale de Peano–Baker définie par somme infinie composante par composante. -/
noncomputable def peanoBakerResolvent (A : ℝ → Mat4C) (x : ℝ) : Mat4C :=
  Matrix.of fun i j => (1 : Mat4C) i j + ∑' n : ℕ, peanoBakerTerm A n x i j

/-- [CHANTIER A.7 — CONVERGENCE NORMALE SUR]
    Si `A` est continue et bornée par `M ≥ 0` sur `[0, 1]`, alors pour tout `x ∈ [0, 1]`
    et tous indices `(i, j)`, la série de Peano–Baker `∑' n, (Φ_{n+1}(x) - Φ_n(x))_{i,j}`
    converge normalement, majorée terme à terme par `(4 * M) ^ (n + 1) / (n + 1)!`. -/
theorem peanoBakerTerm_summable
    {A : ℝ → Mat4C} (hA : Continuous A) {M : ℝ} (hM : 0 ≤ M)
    (hA_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i j : Fin 4, ‖A s i j‖ ≤ M)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (i j : Fin 4) :
    Summable (fun n : ℕ => peanoBakerTerm A n x i j) := by
  have hexp : Summable (fun k : ℕ => (4 * M) ^ k / (k.factorial : ℝ)) :=
    Real.summable_pow_div_factorial (4 * M)
  have hshift : Summable (fun n : ℕ => (4 * M) ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
    (summable_nat_add_iff 1).mpr hexp
  refine Summable.of_norm_bounded hshift fun n => ?_
  have hb := picardIterate_increment_factorial_bound hA hM hA_bound n hx0 hx1 i j
  have hxpow : x ^ (n + 1) ≤ 1 := pow_le_one₀ hx0 hx1
  have hnum : (4 * M) ^ (n + 1) * x ^ (n + 1) ≤ (4 * M) ^ (n + 1) := by
    nlinarith [pow_nonneg (show 0 ≤ 4 * M by linarith) (n + 1)]
  have hdiv : (4 * M) ^ (n + 1) * x ^ (n + 1) / ((n + 1).factorial : ℝ) ≤
      (4 * M) ^ (n + 1) / ((n + 1).factorial : ℝ) :=
    div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)
  exact le_trans hb hdiv

/-- [CHANTIER A.8 — CONDITION INITIALE EXACTE DE LA RÉSOLVANTE]
    La résolvante de Peano–Baker vérifie `Φ(0) = I₄` pour toute matrice `A`. -/
theorem peanoBakerResolvent_at_zero (A : ℝ → Mat4C) :
    peanoBakerResolvent A 0 = 1 := by
  ext i j
  unfold peanoBakerResolvent peanoBakerTerm
  simp only [Matrix.of_apply, picardIterate_at_zero, sub_self, tsum_zero, add_zero]

/-- [CHANTIER A.9 — PASSERELLE VERS LE CHANTIER B (RESTE TRONQUÉ À L'ORDRE N)]
    L'écart entre la résolvante exacte `Φ(x)` et l'itéré fini de Picard `Φ_N(x)`
    s'exprime exactement comme le reste de la série de Peano–Baker à partir du rang `N`. -/
theorem peanoBakerResolvent_sub_iterate_eq_tail
    {A : ℝ → Mat4C} (hA : Continuous A) {M : ℝ} (hM : 0 ≤ M)
    (hA_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i j : Fin 4, ‖A s i j‖ ≤ M)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (N : ℕ) (i j : Fin 4) :
    peanoBakerResolvent A x i j - picardIterate A N x i j =
      ∑' k : ℕ, peanoBakerTerm A (k + N) x i j := by
  have hsum := peanoBakerTerm_summable hA hM hA_bound hx0 hx1 i j
  have htel : ∑ n ∈ Finset.range N, peanoBakerTerm A n x i j =
      picardIterate A N x i j - (1 : Mat4C) i j := by
    induction N with
    | zero => simp [picardIterate]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      unfold peanoBakerTerm
      ring
  have hsplit := hsum.sum_add_tsum_nat_add N
  unfold peanoBakerResolvent
  simp only [Matrix.of_apply]
  rw [← hsplit, htel]
  ring

end MCDS.EDP079ResolventExistenceChantierA
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import MCDS.EDP079PicardResolventChantierA

namespace MCDS.EDP079PeanoBakerConvergenceChantierA

open MeasureTheory intervalIntegral Finset
open MCDS.EDP079PicardResolventChantierA

/-!
# ACTE II — CHANTIER A (Suite) : Majoration factorielle de Peano–Baker sur [0, 1]

Ce module prouve la borne récurrente explicite :
  ‖(Φ_{n+1}(x) - Φ_n(x))_{i,j}‖ ≤ (4 * M)^ (n + 1) * x ^ (n + 1) / (n + 1)!
pour tout `x ∈ [0, 1]` dès que `∀ s ∈, ∀ i j, ‖A s i j‖ ≤ M`.
-/

/-- Borne sur le produit matriciel 4×4 par norme sup composante par composante :
    si `∀ i k, ‖A i k‖ ≤ M` et `∀ k j, ‖B k j‖ ≤ R`, alors `‖(A * B) i j‖ ≤ 4 * M * R`. -/
theorem mat4_mul_entry_norm_le
    {A B : Mat4C} {M R : ℝ} (hM : 0 ≤ M) (_hR : 0 ≤ R)
    (hA : ∀ i k : Fin 4, ‖A i k‖ ≤ M)
    (hB : ∀ k j : Fin 4, ‖B k j‖ ≤ R)
    (i j : Fin 4) :
    ‖(A * B) i j‖ ≤ 4 * M * R := by
  rw [Matrix.mul_apply]
  calc ‖∑ k : Fin 4, A i k * B k j‖
      ≤ ∑ k : Fin 4, ‖A i k * B k j‖ := norm_sum_le _ _
    _ = ∑ k : Fin 4, ‖A i k‖ * ‖B k j‖ := by
        refine Finset.sum_congr rfl fun k _ => norm_mul _ _
    _ ≤ ∑ _k : Fin 4, M * R := by
        refine Finset.sum_le_sum fun k _ => ?_
        exact mul_le_mul (hA i k) (hB k j) (norm_nonneg _) hM
    _ = 4 * M * R := by
        simp [Finset.sum_const]
        ring

/-- Majoration d'intégrale sur `[0, x]` (`0 ≤ x`) par un majorant continu positif. -/
theorem norm_intervalIntegral_le_of_norm_le
    {f : ℝ → ℂ} {g : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hf : IntervalIntegrable f volume 0 x)
    (hg : IntervalIntegrable g volume 0 x)
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) x, ‖f s‖ ≤ g s) :
    ‖∫ s in (0 : ℝ)..x, f s‖ ≤ ∫ s in (0 : ℝ)..x, g s := by
  rw [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx]
  calc ‖∫ s in Set.Ioc (0 : ℝ) x, f s‖
      ≤ ∫ s in Set.Ioc (0 : ℝ) x, ‖f s‖ := norm_integral_le_integral_norm f
    _ ≤ ∫ s in Set.Ioc (0 : ℝ) x, g s := by
        refine setIntegral_mono_on hf.norm.1 hg.1 measurableSet_Ioc fun s hs => ?_
        exact hbound s ⟨le_of_lt hs.1, hs.2⟩

/-- [CHANTIER A.6 — THÉORÈME DE DÉCROISSANCE FACTORIELLE DE PEANO–BAKER]
    Si `A : ℝ → Mat4C` est continue et bornée par `M ≥ 0` sur `[0, 1]`
    (`∀ s ∈, ∀ i j, ‖A s i j‖ ≤ M`), alors pour tout `n ∈ ℕ`, tout `x ∈ [0, 1]`
    et tous indices `i, j : Fin 4`, l'incrément de Picard vérifie :
      `‖(Φ_{n+1}(x) - Φ_n(x))_{i,j}‖ ≤ (4 * M) ^ (n + 1) * x ^ (n + 1) / (n + 1)!`. -/
theorem picardIterate_increment_factorial_bound
    {A : ℝ → Mat4C} (hA : Continuous A) {M : ℝ} (hM : 0 ≤ M)
    (hA_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i j : Fin 4, ‖A s i j‖ ≤ M) :
    ∀ (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (i j : Fin 4),
      ‖picardIterate A (n + 1) x i j - picardIterate A n x i j‖ ≤
        (4 * M) ^ (n + 1) * x ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro x hx0 hx1 i j
    have hdiff : picardIterate A 1 x i j - picardIterate A 0 x i j =
        ∫ s in (0 : ℝ)..x, (A s * (1 : Mat4C)) i j := by
      unfold picardIterate picardStep
      simp [picardIterate]
    rw [hdiff]
    have hf_int : IntervalIntegrable (fun s => (A s * (1 : Mat4C)) i j) volume 0 x :=
      ((continuous_apply_apply i j).comp (hA.mul continuous_const)).intervalIntegrable 0 x
    have hg_int : IntervalIntegrable (fun _ : ℝ => M) volume 0 x :=
      continuous_const.intervalIntegrable 0 x
    calc ‖∫ s in (0 : ℝ)..x, (A s * (1 : Mat4C)) i j‖
        ≤ ∫ _s in (0 : ℝ)..x, M := by
          refine norm_intervalIntegral_le_of_norm_le hx0 hf_int hg_int fun s hs => ?_
          simpa using hA_bound s ⟨hs.1, le_trans hs.2 hx1⟩ i j
      _ = M * x := by simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      _ ≤ (4 * M) ^ 1 * x ^ 1 / ((1 : ℕ).factorial : ℝ) := by
          simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
          nlinarith
  | succ m ih =>
    intro x hx0 hx1 i j
    rw [picardIterate_diff_entry_integral hA m i j x]
    have hf_int : IntervalIntegrable
        (fun s => (A s * (picardIterate A (m + 1) s - picardIterate A m s)) i j) volume 0 x :=
      ((continuous_apply_apply i j).comp
        (hA.mul ((picardIterate_continuous hA (m + 1)).sub (picardIterate_continuous hA m)))).intervalIntegrable 0 x
    have hg_cont : Continuous (fun s : ℝ => (4 * M) * ((4 * M) ^ (m + 1) * s ^ (m + 1) / ((m + 1).factorial : ℝ))) :=
      continuous_const.mul ((continuous_const.mul (continuous_pow (m + 1))).div_const _)
    have hg_int : IntervalIntegrable _ volume 0 x := hg_cont.intervalIntegrable 0 x
    calc ‖∫ s in (0 : ℝ)..x, (A s * (picardIterate A (m + 1) s - picardIterate A m s)) i j‖
        ≤ ∫ s in (0 : ℝ)..x, (4 * M) * ((4 * M) ^ (m + 1) * s ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
          refine norm_intervalIntegral_le_of_norm_le hx0 hf_int hg_int fun s hs => ?_
          have hs1 : s ≤ 1 := le_trans hs.2 hx1
          have hR_nonneg : 0 ≤ (4 * M) ^ (m + 1) * s ^ (m + 1) / ((m + 1).factorial : ℝ) := by
            exact div_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hs.1 _)) (Nat.cast_nonneg _)
          exact mat4_mul_entry_norm_le hM hR_nonneg
            (fun r k => hA_bound s ⟨hs.1, hs1⟩ r k)
            (fun k c => ih hs.1 hs1 k c) i j
      _ = (4 * M) ^ (m + 2) * x ^ (m + 2) / ((m + 2).factorial : ℝ) :=
          factorial_majorant_integral_step (4 * M) x (m + 1)

end MCDS.EDP079PeanoBakerConvergenceChantierA
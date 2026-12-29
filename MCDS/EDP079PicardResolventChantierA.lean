import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Matrix.Basic
import MCDS.EDP079FundamentalMatrixBridge

namespace MCDS.EDP079PicardResolventChantierA

open MeasureTheory intervalIntegral
open MCDS.EDP079FundamentalMatrixBridge

/-!
# ACTE II — CHANTIER A : Opérateur de Picard matriciel et série de Peano–Baker sur [0, 1]

Ce module autonome construit l'itération intégrale de Picard composante par composante
sur `M₄(ℂ)` pour le système différentiel linéaire du premier ordre à coefficients variables :
  Y'(x) = A(x) Y(x),   Y(0) = I₄
issu de la réduction canonique d'ordre 4 de l'EDP 079 (`EDP079FundamentalMatrixBridge`).
-/

abbrev Mat4C := Matrix (Fin 4) (Fin 4) ℂ

/-- Opérateur intégral de Picard d'un pas sur `C(ℝ, M₄(ℂ))` défini composante par composante :
    `(𝒯_A(Φ)(x))_{i,j} = (I₄)_{i,j} + ∫ s in 0..x, (A(s) * Φ(s))_{i,j}`. -/
noncomputable def picardStep (A : ℝ → Mat4C) (Φ : ℝ → Mat4C) (x : ℝ) : Mat4C :=
  Matrix.of fun i j => (1 : Mat4C) i j + ∫ s in (0 : ℝ)..x, (A s * Φ s) i j

/-- Suite des itérés de Picard (sommes partielles de la série de Peano–Baker) :
    `Φ₀(x) = I₄` et `Φ_{n+1}(x) = 𝒯_A(Φ_n)(x)`. -/
noncomputable def picardIterate (A : ℝ → Mat4C) : ℕ → ℝ → Mat4C
  | 0, _ => 1
  | n + 1, x => picardStep A (picardIterate A n) x

/-- [CHANTIER A.1] Conservation exacte de la condition initiale `Φ_n(0) = I₄`
    pour tout itéré de Picard `n ∈ ℕ`. -/
theorem picardIterate_at_zero (A : ℝ → Mat4C) (n : ℕ) :
    picardIterate A n 0 = 1 := by
  cases n with
  | zero => rfl
  | succ m =>
    ext i j
    unfold picardIterate picardStep
    simp

/-- [CHANTIER A.2] Différentiabilité exacte composante par composante de chaque pas de Picard :
    si `A` et `Φ` sont continues sur `ℝ`, alors pour tout `(i, j)` et tout `x ∈ ℝ`,
    `t ↦ (𝒯_A(Φ)(t))_{i,j}` est dérivable en `x` avec dérivée `(A(x) * Φ(x))_{i,j}`. -/
theorem picardStep_entry_hasDerivAt
    {A Φ : ℝ → Mat4C} (hA : Continuous A) (hΦ : Continuous Φ)
    (i j : Fin 4) (x : ℝ) :
    HasDerivAt (fun t => picardStep A Φ t i j) ((A x * Φ x) i j) x := by
  have hprod : Continuous (fun s => (A s * Φ s) i j) :=
    (continuous_apply_apply i j).comp (hA.mul hΦ)
  have hint : HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, (A s * Φ s) i j) ((A x * Φ x) i j) x :=
    integral_hasDerivAt_right (hprod.intervalIntegrable 0 x)
      (hprod.stronglyMeasurableAtFilter volume (nhds x)) hprod.continuousAt
  simpa [picardStep] using hint.const_add ((1 : Mat4C) i j)

/-- Continuité globale de chaque pas de Picard `𝒯_A(Φ)` dès que `A` et `Φ` sont continues. -/
theorem picardStep_continuous
    {A Φ : ℝ → Mat4C} (hA : Continuous A) (hΦ : Continuous Φ) :
    Continuous (picardStep A Φ) := by
  exact continuous_matrix fun i j => continuous_iff_continuousAt.mpr fun x => (picardStep_entry_hasDerivAt hA hΦ i j x).continuousAt

/-- Continuité globale de tous les itérés de Picard `Φ_n` par récurrence sur `n`. -/
theorem picardIterate_continuous {A : ℝ → Mat4C} (hA : Continuous A) (n : ℕ) :
    Continuous (picardIterate A n) := by
  induction n with
  | zero => exact continuous_const
  | succ m ih => exact picardStep_continuous hA ih

/-- [CHANTIER A.3] Équation différentielle exacte des itérés de Peano–Baker :
    pour tout `n ∈ ℕ`, tout `(i, j)` et tout `x ∈ ℝ`,
    `(Φ'_{n+1}(x))_{i,j} = (A(x) * Φ_n(x))_{i,j}`. -/
theorem picardIterate_succ_entry_hasDerivAt
    {A : ℝ → Mat4C} (hA : Continuous A) (n : ℕ) (i j : Fin 4) (x : ℝ) :
    HasDerivAt (fun t => picardIterate A (n + 1) t i j) ((A x * picardIterate A n x) i j) x :=
  picardStep_entry_hasDerivAt hA (picardIterate_continuous hA n) i j x

/-- [CHANTIER A.4] Relation télescopique intégrale composante par composante entre deux
    incréments successifs de la série de Peano–Baker. -/
theorem picardIterate_diff_entry_integral
    {A : ℝ → Mat4C} (hA : Continuous A) (n : ℕ) (i j : Fin 4) (x : ℝ) :
    picardIterate A (n + 2) x i j - picardIterate A (n + 1) x i j =
      ∫ s in (0 : ℝ)..x, (A s * (picardIterate A (n + 1) s - picardIterate A n s)) i j := by
  have h1 : IntervalIntegrable (fun s => (A s * picardIterate A (n + 1) s) i j) volume 0 x :=
    ((continuous_apply_apply i j).comp (hA.mul (picardIterate_continuous hA (n + 1)))).intervalIntegrable 0 x
  have h0 : IntervalIntegrable (fun s => (A s * picardIterate A n s) i j) volume 0 x :=
    ((continuous_apply_apply i j).comp (hA.mul (picardIterate_continuous hA n))).intervalIntegrable 0 x
  change picardStep A (picardIterate A (n + 1)) x i j - picardStep A (picardIterate A n) x i j = _
  simp only [picardStep, Matrix.of_apply, add_sub_add_left_eq_sub]
  rw [← integral_sub h1 h0]
  refine integral_congr fun s _ => ?_
  rw [Matrix.mul_sub, Matrix.sub_apply]

/-- [CHANTIER A.5] Identité intégrale exacte du majorant factoriel de Peano–Baker :
    `∫ s in 0..x, M * (M^n * s^n / n!) = M^(n+1) * x^(n+1) / (n+1)!`. -/
theorem factorial_majorant_integral_step (M x : ℝ) (n : ℕ) :
    (∫ s in (0 : ℝ)..x, M * (M ^ n * s ^ n / (n.factorial : ℝ))) =
      M ^ (n + 1) * x ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have h_eq : (fun s : ℝ => M * (M ^ n * s ^ n / (n.factorial : ℝ))) =
      (fun s : ℝ => (M ^ (n + 1) / (n.factorial : ℝ)) * s ^ n) := by
    ext s
    rw [pow_succ']
    ring
  rw [h_eq, intervalIntegral.integral_const_mul, integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

end MCDS.EDP079PicardResolventChantierA
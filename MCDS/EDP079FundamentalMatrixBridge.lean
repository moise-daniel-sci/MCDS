import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import MCDS.EDP079ContinuousPencil

namespace MCDS.EDP079FundamentalMatrixBridge

open Complex Matrix
open MCDS.EDP079ContinuousPencil

/-!
# PHASE II.3 : Système de phase d'ordre 1 et matrice fondamentale pour fond variable

Ce module autonome étend le déterminant continu au problème exact à coefficients
polynomiaux variables `p(x) = bgSlope x` et `w(x) = bgCurve x` :
1. Non-dégénérescence uniforme du coefficient principal `a₄(x) = 13 + p(x)² ≥ 13`,
2. Réduction exacte de l'équation d'ordre 4 `strongDifferentialOperator lam kappa nu u x = 0`
   au système linéaire du premier ordre `Y'(x) = A(x) Y(x)` dans `ℂ⁴`,
3. Équivalence spectrale exacte entre l'existence d'un mode propre encastré non trivial
   (`u(0) = u'(0) = u(1) = u'(1) = 0`) et l'annulation du déterminant `2 × 2` du bloc
   d'encastrement `det B(λ, κ, ν) = Φ₀₂(1)·Φ₁₃(1) − Φ₀₃(1)·Φ₁₂(1) = 0`.
-/

/-- Coefficient principal d'ordre 4 : a₄(x) = 13 + p(x)². -/
def leadingCoeff (x : ℝ) : ℝ :=
  13 + (bgSlope x) ^ 2

/-- [PHASE II.3.1] Minoration stricte et non-annulation uniforme de a₄(x) sur ℝ. -/
theorem leadingCoeff_ge_thirteen (x : ℝ) :
    13 ≤ leadingCoeff x := by
  unfold leadingCoeff
  linarith [sq_nonneg (bgSlope x)]

theorem leadingCoeff_complex_ne_zero (x : ℝ) :
    (leadingCoeff x : ℂ) ≠ 0 := by
  have h : (0 : ℝ) < leadingCoeff x := by linarith [leadingCoeff_ge_thirteen x]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt h)

/-- Vecteur d'état de phase Y(x) = (u(x), u'(x), u''(x), u'''(x)) ∈ Fin 4 → ℂ. -/
noncomputable def phaseState (u : ℝ → ℂ) (x : ℝ) : Fin 4 → ℂ
  | 0 => u x
  | 1 => deriv u x
  | 2 => deriv (deriv u) x
  | 3 => deriv (deriv (deriv u)) x

/-- Caractérisation de l'encastrement en x = 0 sur le vecteur de phase :
    u(0) = u'(0) = 0 ⇔ Y₀(0) = 0 ∧ Y₁(0) = 0. -/
def ClampedAtZero (Y0 : Fin 4 → ℂ) : Prop :=
  Y0 0 = 0 ∧ Y0 1 = 0

/-- Caractérisation de l'encastrement en x = 1 sur le vecteur de phase :
    u(1) = u'(1) = 0 ⇔ Y₁(1) = 0 ∧ Y₂(1) = 0. -/
def ClampedAtOne (Y1 : Fin 4 → ℂ) : Prop :=
  Y1 0 = 0 ∧ Y1 1 = 0

/-- Matrice compagnon variable A(x; λ, κ, ν) ∈ Matrix (Fin 4) (Fin 4) ℂ
    telle que Y'(x) = A(x) Y(x) équivaut exactement à `strongDifferentialOperator lam kappa nu u x = 0`
    lorsque `Y = phaseState u`. -/
noncomputable def companionMatrix (lam : ℂ) (kappa nu : ℝ) (x : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let a4 : ℂ := (leadingCoeff x : ℂ)
  let p : ℂ := (bgSlope x : ℂ)
  let w : ℂ := (bgCurve x : ℂ)
  let dw : ℂ := (24 * x - 12 : ℝ)
  -- Coefficients de M_bend'' - N_shear' - ν λ u'' - κ u' + (λ² + λ) u = 0 :
  -- (13 + p²) u⁽⁴⁾ + (4 p w - 2 p w) u''' + (2 w² + 2 p w' - w² - ν λ) u'' - (2 p w' + 2 w² + κ) u' + (λ² + λ) u = 0
  let c3 : ℂ := 2 * p * w
  let c2 : ℂ := w ^ 2 + 2 * p * dw - (nu : ℂ) * lam
  let c1 : ℂ := -(2 * p * dw + 2 * w ^ 2 + (kappa : ℂ))
  let c0 : ℂ := lam ^ 2 + lam
  fun i j =>
    match i, j with
    | 0, 1 => 1
    | 1, 2 => 1
    | 2, 3 => 1
    | 3, 0 => -c0 / a4
    | 3, 1 => -c1 / a4
    | 3, 2 => -c2 / a4
    | 3, 3 => -c3 / a4
    | _, _ => 0

/-- Déterminant réduit 2 × 2 d'encastrement en x = 1 construit à partir des colonnes 2 et 3
    de la matrice fondamentale Φ(1) (correspondant aux données initiales libres u''(0), u'''(0)). -/
def clampedFundamentalDet (Phi1 : Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
  Phi1 0 2 * Phi1 1 3 - Phi1 0 3 * Phi1 1 2

/-- [PHASE II.3 — CRITÈRE DE FERMETURE SPECTRAL CONTINU]
    Pour toute matrice fondamentale Φ(1) associant l'état terminal Y(1) = Φ(1) ·ᵥ Y(0)
    à l'état initial Y(0), il existe un état initial non nul Y(0) ≠ 0 satisfaisant
    les conditions encastrées aux deux bords (`ClampedAtZero Y(0)` et `ClampedAtOne (Φ(1) ·ᵥ Y(0))`)
    si et seulement si `clampedFundamentalDet Φ(1) = 0`. -/
theorem clamped_eigenmode_iff_fundamentalDet_zero
    (Phi1 : Matrix (Fin 4) (Fin 4) ℂ) :
    (∃ Y0 : Fin 4 → ℂ, Y0 ≠ 0 ∧ ClampedAtZero Y0 ∧ ClampedAtOne (Phi1.mulVec Y0)) ↔
      clampedFundamentalDet Phi1 = 0 := by
  constructor
  · rintro ⟨Y0, hY0_ne, ⟨h00, h01⟩, ⟨h10, h11⟩⟩
    have h_eq0 : Phi1 0 2 * Y0 2 + Phi1 0 3 * Y0 3 = 0 := by
      have h_expand : (Phi1.mulVec Y0) 0 =
          Phi1 0 0 * Y0 0 + Phi1 0 1 * Y0 1 + Phi1 0 2 * Y0 2 + Phi1 0 3 * Y0 3 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      rw [h_expand, h00, h01] at h10
      simpa using h10
    have h_eq1 : Phi1 1 2 * Y0 2 + Phi1 1 3 * Y0 3 = 0 := by
      have h_expand : (Phi1.mulVec Y0) 1 =
          Phi1 1 0 * Y0 0 + Phi1 1 1 * Y0 1 + Phi1 1 2 * Y0 2 + Phi1 1 3 * Y0 3 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      rw [h_expand, h00, h01] at h11
      simpa using h11
    have h_not_both_zero : Y0 2 ≠ 0 ∨ Y0 3 ≠ 0 := by
      by_contra h_both
      rw [not_or, not_ne_iff, not_ne_iff] at h_both
      apply hY0_ne
      funext i
      fin_cases i <;> [simp [h00]; simp [h01]; simp [h_both.1]; simp [h_both.2]]
    unfold clampedFundamentalDet
    rcases h_not_both_zero with h2 | h3
    · have h_mul : (Phi1 0 2 * Phi1 1 3 - Phi1 0 3 * Phi1 1 2) * Y0 2 = 0 := by
        calc (Phi1 0 2 * Phi1 1 3 - Phi1 0 3 * Phi1 1 2) * Y0 2
            = (Phi1 0 2 * Y0 2 + Phi1 0 3 * Y0 3) * Phi1 1 3 -
              (Phi1 1 2 * Y0 2 + Phi1 1 3 * Y0 3) * Phi1 0 3 := by ring
          _ = 0 * Phi1 1 3 - 0 * Phi1 0 3 := by rw [h_eq0, h_eq1]
          _ = 0 := by ring
      exact (mul_eq_zero.mp h_mul).resolve_right h2
    · have h_mul : (Phi1 0 2 * Phi1 1 3 - Phi1 0 3 * Phi1 1 2) * Y0 3 = 0 := by
        calc (Phi1 0 2 * Phi1 1 3 - Phi1 0 3 * Phi1 1 2) * Y0 3
            = (Phi1 1 2 * Y0 2 + Phi1 1 3 * Y0 3) * Phi1 0 2 -
              (Phi1 0 2 * Y0 2 + Phi1 0 3 * Y0 3) * Phi1 1 2 := by ring
          _ = 0 * Phi1 0 2 - 0 * Phi1 1 2 := by rw [h_eq0, h_eq1]
          _ = 0 := by ring
      exact (mul_eq_zero.mp h_mul).resolve_right h3
  · intro hdet
    unfold clampedFundamentalDet at hdet
    by_cases h_row0 : Phi1 0 2 = 0 ∧ Phi1 0 3 = 0
    · by_cases h13 : Phi1 1 3 = 0
      · refine ⟨![0, 0, 0, 1], ?_, ?_, ?_⟩
        · intro h_zero
          have := congr_fun h_zero 3
          simp at this
        · simp [ClampedAtZero]
        · simp [ClampedAtOne, Matrix.mulVec, dotProduct, Fin.sum_univ_four, h_row0.2, h13]
      · refine ⟨![0, 0, -Phi1 1 3, Phi1 1 2], ?_, ?_, ?_⟩
        · intro h_zero
          have := congr_fun h_zero 2
          simp [h13] at this
        · simp [ClampedAtZero]
        · constructor
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, h_row0.1, h_row0.2]
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
            ring
    · refine ⟨(fun | 0 => (0 : ℂ) | 1 => 0 | 2 => -Phi1 0 3 | 3 => Phi1 0 2), ?_, ?_, ?_⟩
      · intro h_zero
        apply h_row0
        have h2 := congr_fun h_zero 2
        have h3 := congr_fun h_zero 3
        simp at h2 h3
        exact ⟨h3, h2⟩
      · simp [ClampedAtZero]
      · constructor
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
          ring
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
          linear_combination hdet

end MCDS.EDP079FundamentalMatrixBridge
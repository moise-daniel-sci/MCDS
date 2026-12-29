import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace MCDS.EDP079VariableFundamentalMatrix

open Complex Matrix

/-- Opérateur différentiel linéaire d'ordre 4 à coefficients variables généraux :
    L(u)(x) = α₄(x) u''''(x) + α₃(x) u'''(x) + α₂(x) u''(x) + α₁(x) u'(x) + α₀(x) u(x) -/
structure VariableOrder4Operator where
  α₄ : ℝ → ℂ
  α₃ : ℝ → ℂ
  α₂ : ℝ → ℂ
  α₁ : ℝ → ℂ
  α₀ : ℝ → ℂ

/-- Évaluation ponctuelle de l'opérateur L sur les quatre jets (u, u', u'', u''', u'''') -/
def evalOrder4Jet (L : VariableOrder4Operator) (x : ℝ)
    (u0 u1 u2 u3 u4 : ℂ) : ℂ :=
  L.α₄ x * u4 + L.α₃ x * u3 + L.α₂ x * u2 + L.α₁ x * u1 + L.α₀ x * u0

/-- Système fondamental de Cauchy Φ = (φ₀, φ₁, φ₂, φ₃) à l'instant final x = 1,
    où chaque colonne φ_j est solution de L(φ_j) = 0 et vérifie φ_j^(i)(0) = δ_{ij}. -/
structure FundamentalBoundaryData where
  /-- Valeurs φ_j(1) -/
  val1 : Fin 4 → ℂ
  /-- Dérivées premières φ_j'(1) -/
  der1 : Fin 4 → ℂ

/-- Matrice complète 4 × 4 des conditions aux limites encastrées pour la base de Cauchy Φ(0) = I₄ :
    Lignes 0 et 1 : u(0) = c₀ = 0, u'(0) = c₁ = 0
    Lignes 2 et 3 : u(1) = ∑ c_j φ_j(1) = 0, u'(1) = ∑ c_j φ_j'(1) = 0 -/
def clampedCauchyBoundaryMatrix (Φ : FundamentalBoundaryData) : Matrix (Fin 4) (Fin 4) ℂ
  | 0, 0 => 1
  | 0, 1 => 0
  | 0, 2 => 0
  | 0, 3 => 0
  | 1, 0 => 0
  | 1, 1 => 1
  | 1, 2 => 0
  | 1, 3 => 0
  | 2, j => Φ.val1 j
  | 3, j => Φ.der1 j

/-- Déterminant réduit 2 × 2 de tir encastré (Shooting Determinant) :
    det B_shoot = φ₂(1) * φ₃'(1) - φ₃(1) * φ₂'(1) -/
def shootingDet (Φ : FundamentalBoundaryData) : ℂ :=
  Φ.val1 2 * Φ.der1 3 - Φ.val1 3 * Φ.der1 2

/-- Théorème II.3a (Linéarité de l'opérateur différentiel d'ordre 4 à coefficients variables) :
    Toute combinaison linéaire u = ∑ c_j φ_j de solutions fondamentales est solution de L(u) = 0. -/
theorem variable_order4_linear_combination
    (L : VariableOrder4Operator) (x : ℝ)
    (c u0 u1 u2 u3 u4 : Fin 4 → ℂ)
    (hsol : ∀ j : Fin 4, evalOrder4Jet L x (u0 j) (u1 j) (u2 j) (u3 j) (u4 j) = 0) :
    evalOrder4Jet L x
      (∑ j : Fin 4, c j * u0 j)
      (∑ j : Fin 4, c j * u1 j)
      (∑ j : Fin 4, c j * u2 j)
      (∑ j : Fin 4, c j * u3 j)
      (∑ j : Fin 4, c j * u4 j) = 0 := by
  unfold evalOrder4Jet at hsol ⊢
  calc
    L.α₄ x * (∑ j : Fin 4, c j * u4 j) +
    L.α₃ x * (∑ j : Fin 4, c j * u3 j) +
    L.α₂ x * (∑ j : Fin 4, c j * u2 j) +
    L.α₁ x * (∑ j : Fin 4, c j * u1 j) +
    L.α₀ x * (∑ j : Fin 4, c j * u0 j)
      = ∑ j : Fin 4, c j *
          (L.α₄ x * u4 j + L.α₃ x * u3 j + L.α₂ x * u2 j + L.α₁ x * u1 j + L.α₀ x * u0 j) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          congr 1
          ext j
          ring
    _ = ∑ j : Fin 4, c j * 0 := by
          congr 1
          ext j
          rw [hsol j]
    _ = 0 := by simp

/-- Théorème II.3b (Identité exacte entre le déterminant encastré 4 × 4 et le déterminant de tir 2 × 2) :
    Pour toute matrice fondamentale issue de Φ(0) = I₄,
      det(clampedCauchyBoundaryMatrix Φ) = φ₂(1) * φ₃'(1) - φ₃(1) * φ₂'(1). -/
theorem det_clampedCauchy_eq_shootingDet (Φ : FundamentalBoundaryData) :
    (clampedCauchyBoundaryMatrix Φ).det = shootingDet Φ := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three,
    clampedCauchyBoundaryMatrix, shootingDet]
  ring

/-- Théorème II.3c (Équivalence spectrale continue pour l'opérateur à coefficients variables) :
    Il existe un vecteur de conditions initiales non trivial c ≠ 0 donnant une solution
    encastrée (u(0) = u'(0) = u(1) = u'(1) = 0) si et seulement si le déterminant de tir s'annule :
      shootingDet Φ = 0. -/
theorem variable_clamped_eigenmode_iff_shootingDet_zero (Φ : FundamentalBoundaryData) :
    (∃ c : Fin 4 → ℂ, c ≠ 0 ∧
      c 0 = 0 ∧
      c 1 = 0 ∧
      (∑ j : Fin 4, c j * Φ.val1 j) = 0 ∧
      (∑ j : Fin 4, c j * Φ.der1 j) = 0) ↔
    shootingDet Φ = 0 := by
  constructor
  · rintro ⟨c, hc_ne, hc0, hc1, hval1, hder1⟩
    rw [Fin.sum_univ_four, hc0, hc1] at hval1 hder1
    simp only [zero_mul, zero_add] at hval1 hder1
    have hc23 : c 2 ≠ 0 ∨ c 3 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hc_ne
      ext j
      fin_cases j <;> simp [hc0, hc1, hboth.1, hboth.2]
    unfold shootingDet
    rcases hc23 with hc2 | hc3
    · have hcomb : c 2 * (Φ.val1 2 * Φ.der1 3 - Φ.val1 3 * Φ.der1 2) = 0 := by
        linear_combination Φ.der1 3 * hval1 - Φ.val1 3 * hder1
      exact (mul_eq_zero.mp hcomb).resolve_left hc2
    · have hcomb : c 3 * (Φ.val1 2 * Φ.der1 3 - Φ.val1 3 * Φ.der1 2) = 0 := by
        linear_combination -Φ.der1 2 * hval1 + Φ.val1 2 * hder1
      exact (mul_eq_zero.mp hcomb).resolve_left hc3
  · intro hdet
    unfold shootingDet at hdet
    by_cases hcol2 : Φ.val1 2 = 0 ∧ Φ.der1 2 = 0
    · refine ⟨![0, 0, 1, 0], ?_, rfl, rfl, ?_, ?_⟩
      · intro h0
        have := congr_fun h0 2
        simp at this
      · simp [Fin.sum_univ_four, hcol2.1]
      · simp [Fin.sum_univ_four, hcol2.2]
    · by_cases hv2 : Φ.val1 2 ≠ 0
      · refine ⟨![0, 0, Φ.val1 3, -Φ.val1 2], ?_, rfl, rfl, ?_, ?_⟩
        · intro h0
          have := congr_fun h0 3
          simp [hv2] at this
        · simp [Fin.sum_univ_four]
          ring
        · simp [Fin.sum_univ_four]
          linear_combination -hdet
      · push Not at hv2
        have hd2 : Φ.der1 2 ≠ 0 := fun h => hcol2 ⟨hv2, h⟩
        refine ⟨![0, 0, Φ.der1 3, -Φ.der1 2], ?_, rfl, rfl, ?_, ?_⟩
        · intro h0
          have := congr_fun h0 3
          simp [hd2] at this
        · rw [hv2, zero_mul, zero_sub, neg_eq_zero] at hdet
          simp [Fin.sum_univ_four, hv2, mul_comm, hdet]
        · simp [Fin.sum_univ_four]
          ring

#print axioms variable_order4_linear_combination
#print axioms det_clampedCauchy_eq_shootingDet
#print axioms variable_clamped_eigenmode_iff_shootingDet_zero

end MCDS.EDP079VariableFundamentalMatrix

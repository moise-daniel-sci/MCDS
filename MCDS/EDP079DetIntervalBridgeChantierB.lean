import MCDS.EDP079IntervalCertChantierB
import MCDS.EDP079FundamentalMatrixBridge

/-!
# ACTE II — CHANTIER B (Pont Déterminant & Matrices 4×4 par Boîtes)

Ce module relie l'arithmétique d'intervalles rationnels de `EDP079IntervalCertChantierB`
au déterminant réduit 2×2 `clampedFundamentalDet` de `EDP079FundamentalMatrixBridge` :
1. **Produit matriciel 4×4 par boîtes (`ComplexBoxMat4`)** : addition, produit et
   élargissement uniforme préservant l'inclusion de `Mat4C`, avec raccord direct à
   la résolvante de Peano–Baker (`peanoBakerResolvent_in_widened_boxMat4`).
2. **Encadrement rationnel du déterminant réduit 2×2 (`detBox2x2`)** :
   `reducedBoundaryDet Phi1 = clampedFundamentalDet Phi1` est certifié appartenir à
   `detBox2x2 BM` dès que `BM.contains Phi1`.
3. **Certificats de signe et de changement de signe sur l'axe imaginaire** :
   `Re(det B) > 0`, `Re(det B) < 0`, `Im(det B) > 0`, `Im(det B) < 0`, et
   théorème de changement de signe `imagAxis_det_sign_change_cert`.
-/

namespace MCDS.EDP079DetIntervalBridgeChantierB

open Complex Matrix
open MCDS.EDP079PicardResolventChantierA
open MCDS.EDP079ResolventExistenceChantierA
open MCDS.EDP079IntervalCertChantierB
open MCDS.EDP079FundamentalMatrixBridge

-- ============================================================================
-- 1. PRODUIT MATRICIEL 4×4 PAR BOÎTES (`ComplexBoxMat4`)
-- ============================================================================

/-- Matrice 4×4 de boîtes complexes rationnelles. -/
abbrev ComplexBoxMat4 := Fin 4 → Fin 4 → ComplexBox

namespace ComplexBoxMat4

/-- Inclusion d'une matrice complexe 4×4 dans une `ComplexBoxMat4`. -/
def contains (BM : ComplexBoxMat4) (M : Mat4C) : Prop :=
  ∀ i j : Fin 4, (BM i j).contains (M i j)

/-- Addition terme à terme de deux `ComplexBoxMat4`. -/
def add (A B : ComplexBoxMat4) : ComplexBoxMat4 :=
  fun i j => ComplexBox.add (A i j) (B i j)

theorem contains_add {A B : ComplexBoxMat4} {M₁ M₂ : Mat4C}
    (h₁ : contains A M₁) (h₂ : contains B M₂) :
    contains (add A B) (M₁ + M₂) :=
  fun i j => ComplexBox.contains_add (h₁ i j) (h₂ i j)

/-- Produit matriciel 4×4 par boîtes complexes rationnelles. -/
def mul (A B : ComplexBoxMat4) : ComplexBoxMat4 :=
  fun i j =>
    ComplexBox.add
      (ComplexBox.add (ComplexBox.mul (A i 0) (B 0 j)) (ComplexBox.mul (A i 1) (B 1 j)))
      (ComplexBox.add (ComplexBox.mul (A i 2) (B 2 j)) (ComplexBox.mul (A i 3) (B 3 j)))

theorem contains_mul {A B : ComplexBoxMat4} {M₁ M₂ : Mat4C}
    (h₁ : contains A M₁) (h₂ : contains B M₂) :
    contains (mul A B) (M₁ * M₂) := by
  intro i j
  have h_entry : (M₁ * M₂) i j =
      (M₁ i 0 * M₂ 0 j + M₁ i 1 * M₂ 1 j) + (M₁ i 2 * M₂ 2 j + M₁ i 3 * M₂ 3 j) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_four]
    ring
  rw [h_entry]
  exact ComplexBox.contains_add
    (ComplexBox.contains_add
      (ComplexBox.contains_mul (h₁ i 0) (h₂ 0 j))
      (ComplexBox.contains_mul (h₁ i 1) (h₂ 1 j)))
    (ComplexBox.contains_add
      (ComplexBox.contains_mul (h₁ i 2) (h₂ 2 j))
      (ComplexBox.contains_mul (h₁ i 3) (h₂ 3 j)))

/-- Élargissement uniforme de toutes les entrées d'une `ComplexBoxMat4` par `ε ≥ 0`. -/
def widen (BM : ComplexBoxMat4) (ε : ℚ) (hε : 0 ≤ ε) : ComplexBoxMat4 :=
  fun i j => (BM i j).widen ε hε

/-- Raccord à la résolvante de Peano–Baker : si `BM` encadre l'itéré fini
    `picardIterate A N x` et `8 * M ≤ N + 2`, alors `BM.widen (peanoBakerTailRatBound M N)`
    encadre la résolvante exacte `peanoBakerResolvent A x`. -/
theorem peanoBakerResolvent_in_widened_boxMat4
    {A : ℝ → Mat4C} (hA : Continuous A) {M : ℚ} (hM : 0 ≤ M)
    (hA_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i j : Fin 4, ‖A s i j‖ ≤ (M : ℝ))
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (N : ℕ)
    (h_regime : 8 * M ≤ (N : ℚ) + 2)
    {BM : ComplexBoxMat4} (hBM : contains BM (picardIterate A N x)) :
    contains (widen BM (peanoBakerTailRatBound M N) (peanoBakerTailRatBound_nonneg hM N))
      (peanoBakerResolvent A x) :=
  fun i j =>
    peanoBakerResolvent_entry_in_widened_box hA hM hA_bound hx0 hx1 N h_regime i j (hBM i j)

end ComplexBoxMat4

-- ============================================================================
-- 2. DÉTERMINANT RÉDUIT 2×2 PAR BOÎTES (`detBox2x2`)
-- ============================================================================

/-- Déterminant réduit 2×2 d'encastrement au bord `x = 1`. -/
abbrev reducedBoundaryDet (Phi1 : Mat4C) : ℂ :=
  clampedFundamentalDet Phi1

/-- Boîte complexe rationnelle encadrant `reducedBoundaryDet`. -/
def detBox2x2 (BM : ComplexBoxMat4) : ComplexBox :=
  ComplexBox.sub
    (ComplexBox.mul (BM 0 2) (BM 1 3))
    (ComplexBox.mul (BM 0 3) (BM 1 2))

/-- Correction de l'encadrement rationnel du déterminant réduit 2×2. -/
theorem detBox2x2_contains_reducedBoundaryDet
    {BM : ComplexBoxMat4} {Phi1 : Mat4C} (hBM : ComplexBoxMat4.contains BM Phi1) :
    (detBox2x2 BM).contains (reducedBoundaryDet Phi1) := by
  unfold detBox2x2 reducedBoundaryDet clampedFundamentalDet
  exact ComplexBox.contains_sub
    (ComplexBox.contains_mul (hBM 0 2) (hBM 1 3))
    (ComplexBox.contains_mul (hBM 0 3) (hBM 1 2))

/-- Raccord direct Peano–Baker → `detBox2x2` : si `BM` encadre `picardIterate A N 1`
    et `8 * M ≤ N + 2`, alors `detBox2x2 (BM.widen (peanoBakerTailRatBound M N) _)`
    encadre `reducedBoundaryDet (peanoBakerResolvent A 1)`. -/
theorem detBox2x2_peanoBaker_one
    {A : ℝ → Mat4C} (hA : Continuous A) {M : ℚ} (hM : 0 ≤ M)
    (hA_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i j : Fin 4, ‖A s i j‖ ≤ (M : ℝ))
    (N : ℕ) (h_regime : 8 * M ≤ (N : ℚ) + 2)
    {BM : ComplexBoxMat4} (hBM : ComplexBoxMat4.contains BM (picardIterate A N 1)) :
    (detBox2x2
      (ComplexBoxMat4.widen BM (peanoBakerTailRatBound M N)
        (peanoBakerTailRatBound_nonneg hM N))).contains
      (reducedBoundaryDet (peanoBakerResolvent A 1)) :=
  detBox2x2_contains_reducedBoundaryDet
    (ComplexBoxMat4.peanoBakerResolvent_in_widened_boxMat4
      hA hM hA_bound zero_le_one le_rfl N h_regime hBM)

-- ============================================================================
-- 3. CERTIFICATS DE SIGNE ET DE CHANGEMENT DE SIGNE SUR L'AXE IMAGINAIRE
-- ============================================================================

theorem reducedBoundaryDet_re_pos_of_box
    {BM : ComplexBoxMat4} {Phi1 : Mat4C} (hBM : ComplexBoxMat4.contains BM Phi1)
    (h_lo : 0 < (detBox2x2 BM).re.lo) :
    0 < (reducedBoundaryDet Phi1).re :=
  RatInterval.pos_of_lo_pos h_lo (detBox2x2_contains_reducedBoundaryDet hBM).1

theorem reducedBoundaryDet_re_neg_of_box
    {BM : ComplexBoxMat4} {Phi1 : Mat4C} (hBM : ComplexBoxMat4.contains BM Phi1)
    (h_hi : (detBox2x2 BM).re.hi < 0) :
    (reducedBoundaryDet Phi1).re < 0 :=
  RatInterval.neg_of_hi_neg h_hi (detBox2x2_contains_reducedBoundaryDet hBM).1

theorem reducedBoundaryDet_im_pos_of_box
    {BM : ComplexBoxMat4} {Phi1 : Mat4C} (hBM : ComplexBoxMat4.contains BM Phi1)
    (h_lo : 0 < (detBox2x2 BM).im.lo) :
    0 < (reducedBoundaryDet Phi1).im :=
  RatInterval.pos_of_lo_pos h_lo (detBox2x2_contains_reducedBoundaryDet hBM).2

theorem reducedBoundaryDet_im_neg_of_box
    {BM : ComplexBoxMat4} {Phi1 : Mat4C} (hBM : ComplexBoxMat4.contains BM Phi1)
    (h_hi : (detBox2x2 BM).im.hi < 0) :
    (reducedBoundaryDet Phi1).im < 0 :=
  RatInterval.neg_of_hi_neg h_hi (detBox2x2_contains_reducedBoundaryDet hBM).2

/-- Certificat de changement de signe sur l'axe imaginaire (partie réelle positive à gauche,
    négative à droite, ou partie imaginaire négative) : garantit en particulier la
    non-annulation aux extrémités et l'inversion stricte de signe entre deux points
    `Phi_a` et `Phi_b` encadrés par `BM_a` et `BM_b`. -/
theorem imagAxis_det_sign_change_cert
    {BM_a BM_b : ComplexBoxMat4} {Phi_a Phi_b : Mat4C}
    (ha : ComplexBoxMat4.contains BM_a Phi_a)
    (hb : ComplexBoxMat4.contains BM_b Phi_b)
    (h_re_pos : 0 < (detBox2x2 BM_a).re.lo)
    (h_im_neg : (detBox2x2 BM_b).im.hi < 0) :
    0 < (reducedBoundaryDet Phi_a).re ∧
      (reducedBoundaryDet Phi_b).im < 0 ∧
      reducedBoundaryDet Phi_a ≠ 0 ∧
      reducedBoundaryDet Phi_b ≠ 0 := by
  have hre := reducedBoundaryDet_re_pos_of_box ha h_re_pos
  have him := reducedBoundaryDet_im_neg_of_box hb h_im_neg
  refine ⟨hre, him, ?_, ?_⟩
  · intro hz
    rw [hz, Complex.zero_re] at hre
    exact lt_irrefl 0 hre
  · intro hz
    rw [hz, Complex.zero_im] at him
    exact lt_irrefl 0 him

/-- Variante purement réelle de changement de signe (`Re(det B_a) > 0` et `Re(det B_b) < 0`). -/
theorem imagAxis_det_re_sign_change_cert
    {BM_a BM_b : ComplexBoxMat4} {Phi_a Phi_b : Mat4C}
    (ha : ComplexBoxMat4.contains BM_a Phi_a)
    (hb : ComplexBoxMat4.contains BM_b Phi_b)
    (h_re_pos : 0 < (detBox2x2 BM_a).re.lo)
    (h_re_neg : (detBox2x2 BM_b).re.hi < 0) :
    0 < (reducedBoundaryDet Phi_a).re ∧
      (reducedBoundaryDet Phi_b).re < 0 ∧
      (reducedBoundaryDet Phi_a).re * (reducedBoundaryDet Phi_b).re < 0 := by
  have ha_pos := reducedBoundaryDet_re_pos_of_box ha h_re_pos
  have hb_neg := reducedBoundaryDet_re_neg_of_box hb h_re_neg
  exact ⟨ha_pos, hb_neg, mul_neg_of_pos_of_neg ha_pos hb_neg⟩

#print axioms ComplexBoxMat4.contains_mul
#print axioms ComplexBoxMat4.peanoBakerResolvent_in_widened_boxMat4
#print axioms detBox2x2_contains_reducedBoundaryDet
#print axioms detBox2x2_peanoBaker_one
#print axioms imagAxis_det_sign_change_cert
#print axioms imagAxis_det_re_sign_change_cert

end MCDS.EDP079DetIntervalBridgeChantierB

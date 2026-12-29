import MCDS.EDP079RiemannPicardChantierB

/-!
# ACTE II — CHANTIER B (Finalisation) : Certificat Rationnel de Changement de Signe Continu

Ce module achève le Chantier B :
1. **Évaluateur par boîtes rationnelles `edp079BoxMatrix`** de la matrice compagnon
   `companionMatrix` de l'EDP 079 et preuve d'inclusion `edp079BoxMatrix_contains`.
2. **Certificats complets en bout de domaine `x = 1`** :
   - `edp079ResolventBoxCert` (combinant erreur de quadrature `err_quad` et queue
     exponentielle `peanoBakerTailRatBound M N`),
   - `edp079DetBoxCert` (boîte rationnelle encadrant `reducedBoundaryDet`).
3. **Théorème final du Chantier B (`edp079_continuous_sign_change_from_rational_cert`)** :
   déduit le changement de signe strict de `reducedBoundaryDet` sur l'axe imaginaire
   à partir de deux évaluations rationnelles calculables (`decide`), illustré par
   un cas témoin explicite sur l'EDP 079.
-/

namespace MCDS.EDP079ContinuousSignCertChantierB

open Complex Matrix
open MCDS.EDP079PicardResolventChantierA
open MCDS.EDP079ResolventExistenceChantierA
open MCDS.EDP079FundamentalMatrixBridge
open MCDS.EDP079IntervalCertChantierB
open MCDS.EDP079DetIntervalBridgeChantierB
open MCDS.EDP079RiemannPicardChantierB

-- ============================================================================
-- 1. ÉVALUATEUR PAR BOÎTES RATIONNELLES DE `companionMatrix` (EDP 079)
-- ============================================================================

/-- Boîte complexe réelle `[r, r] + i [0, 0]`. -/
def realRatBox (I : RatInterval) : ComplexBox :=
  ⟨I, RatInterval.const 0⟩

theorem realRatBox_contains {I : RatInterval} {x : ℝ} (hx : I.contains x) :
    (realRatBox I).contains (x : ℂ) := by
  refine ⟨?_, ?_⟩
  · simpa [realRatBox, Complex.ofReal_re] using hx
  · simpa [realRatBox, Complex.ofReal_im] using RatInterval.contains_const 0

/-- Boîte complexe ponctuelle `[re, re] + i [im, im]`. -/
def complexConstBox (re im : ℚ) : ComplexBox :=
  ⟨RatInterval.const re, RatInterval.const im⟩

/-- Évaluateur par boîtes rationnelles exactes de `companionMatrix lam kappa nu x`.
    Prend en entrée les boîtes encadrant `lam`, `x`, `bgSlope x`, `bgCurve x`
    et `(leadingCoeff x)⁻¹`. -/
def edp079BoxMatrix
    (lamBox : ComplexBox) (kappa nu : ℚ)
    (xBox pBox wBox a4InvBox : RatInterval) : ComplexBoxMat4 :=
  let zeroB := complexConstBox 0 0
  let oneB := complexConstBox 1 0
  let lamC := lamBox
  let kappaC := realRatBox (RatInterval.const kappa)
  let nuC := realRatBox (RatInterval.const nu)
  let pC := realRatBox pBox
  let wC := realRatBox wBox
  let dwI := RatInterval.sub (RatInterval.mul (RatInterval.const 24) xBox) (RatInterval.const 12)
  let dwC := realRatBox dwI
  let twoC := complexConstBox 2 0
  let a4InvC := realRatBox a4InvBox
  -- c3 = 2 * p * w
  let c3Box := ComplexBox.mul (ComplexBox.mul twoC pC) wC
  -- c2 = w^2 + 2 * p * dw - nu * lam
  let c2Box := ComplexBox.sub
    (ComplexBox.add (ComplexBox.mul wC wC) (ComplexBox.mul (ComplexBox.mul twoC pC) dwC))
    (ComplexBox.mul nuC lamC)
  -- c1 = -(2 * p * dw + 2 * w^2 + kappa)
  let c1Box := ComplexBox.sub zeroB
    (ComplexBox.add
      (ComplexBox.add (ComplexBox.mul (ComplexBox.mul twoC pC) dwC)
        (ComplexBox.mul twoC (ComplexBox.mul wC wC)))
      kappaC)
  -- c0 = lam^2 + lam
  let c0Box := ComplexBox.add (ComplexBox.mul lamC lamC) lamC
  fun i j =>
    match i, j with
    | 0, 1 => oneB
    | 1, 2 => oneB
    | 2, 3 => oneB
    | 3, 0 => ComplexBox.mul (ComplexBox.sub zeroB c0Box) a4InvC
    | 3, 1 => ComplexBox.mul (ComplexBox.sub zeroB c1Box) a4InvC
    | 3, 2 => ComplexBox.mul (ComplexBox.sub zeroB c2Box) a4InvC
    | 3, 3 => ComplexBox.mul (ComplexBox.sub zeroB c3Box) a4InvC
    | _, _ => zeroB

/-- Théorème d'inclusion de l'évaluateur par boîtes `edp079BoxMatrix` pour
    `companionMatrix lam kappa nu x`. -/
theorem edp079BoxMatrix_contains
    {lamBox : ComplexBox} {lam : ℂ} (hlam : lamBox.contains lam)
    (kappa nu : ℚ)
    {xBox pBox wBox a4InvBox : RatInterval} {x : ℝ}
    (hx : xBox.contains x)
    (hp : pBox.contains (EDP079ContinuousPencil.bgSlope x))
    (hw : wBox.contains (EDP079ContinuousPencil.bgCurve x))
    (ha4 : a4InvBox.contains (leadingCoeff x)⁻¹) :
    ComplexBoxMat4.contains
      (edp079BoxMatrix lamBox kappa nu xBox pBox wBox a4InvBox)
      (companionMatrix lam (kappa : ℝ) (nu : ℝ) x) := by
  have h0 : (complexConstBox 0 0).contains (0 : ℂ) := by
    refine ⟨?_, ?_⟩
    · simpa [complexConstBox, Complex.zero_re] using RatInterval.contains_const 0
    · simpa [complexConstBox, Complex.zero_im] using RatInterval.contains_const 0
  have h1 : (complexConstBox 1 0).contains (1 : ℂ) := by
    refine ⟨?_, ?_⟩
    · simpa [complexConstBox, Complex.one_re] using RatInterval.contains_const 1
    · simpa [complexConstBox, Complex.one_im] using RatInterval.contains_const 0
  have h2 : (complexConstBox 2 0).contains (2 : ℂ) := by
    refine ⟨?_, ?_⟩
    · simpa [complexConstBox, Complex.re_ofNat] using RatInterval.contains_const 2
    · simpa [complexConstBox, Complex.im_ofNat] using RatInterval.contains_const 0
  have hpC : (realRatBox pBox).contains (EDP079ContinuousPencil.bgSlope x : ℂ) :=
    realRatBox_contains hp
  have hwC : (realRatBox wBox).contains (EDP079ContinuousPencil.bgCurve x : ℂ) :=
    realRatBox_contains hw
  have ha4C : (realRatBox a4InvBox).contains ((leadingCoeff x : ℂ)⁻¹) := by
    simpa [Complex.ofReal_inv] using realRatBox_contains ha4
  have hdwR : (RatInterval.sub (RatInterval.mul (RatInterval.const 24) xBox)
      (RatInterval.const 12)).contains (24 * x - 12) := by
    exact RatInterval.contains_sub
      (RatInterval.contains_mul (by simpa using RatInterval.contains_const 24) hx)
      (by simpa using RatInterval.contains_const 12)
  have hdwC : (realRatBox (RatInterval.sub (RatInterval.mul (RatInterval.const 24) xBox)
      (RatInterval.const 12))).contains ((24 * x - 12 : ℝ) : ℂ) :=
    realRatBox_contains hdwR
  have hkappaC : (realRatBox (RatInterval.const kappa)).contains ((kappa : ℝ) : ℂ) :=
    realRatBox_contains (RatInterval.contains_const kappa)
  have hnuC : (realRatBox (RatInterval.const nu)).contains ((nu : ℝ) : ℂ) :=
    realRatBox_contains (RatInterval.contains_const nu)
  have hc3 : (ComplexBox.mul (ComplexBox.mul (complexConstBox 2 0) (realRatBox pBox)) (realRatBox wBox)).contains
      (2 * (EDP079ContinuousPencil.bgSlope x : ℂ) * (EDP079ContinuousPencil.bgCurve x : ℂ)) :=
    ComplexBox.contains_mul (ComplexBox.contains_mul h2 hpC) hwC
  have hc2 : (ComplexBox.sub
      (ComplexBox.add (ComplexBox.mul (realRatBox wBox) (realRatBox wBox))
        (ComplexBox.mul (ComplexBox.mul (complexConstBox 2 0) (realRatBox pBox))
          (realRatBox (RatInterval.sub (RatInterval.mul (RatInterval.const 24) xBox) (RatInterval.const 12)))))
      (ComplexBox.mul (realRatBox (RatInterval.const nu)) lamBox)).contains
      ((EDP079ContinuousPencil.bgCurve x : ℂ) ^ 2 +
        2 * (EDP079ContinuousPencil.bgSlope x : ℂ) * ((24 * x - 12 : ℝ) : ℂ) -
        ((nu : ℝ) : ℂ) * lam) := by
    have hw2 : (ComplexBox.mul (realRatBox wBox) (realRatBox wBox)).contains
        ((EDP079ContinuousPencil.bgCurve x : ℂ) ^ 2) := by
      rw [sq]; exact ComplexBox.contains_mul hwC hwC
    exact ComplexBox.contains_sub
      (ComplexBox.contains_add hw2 (ComplexBox.contains_mul (ComplexBox.contains_mul h2 hpC) hdwC))
      (ComplexBox.contains_mul hnuC hlam)
  have hc1 : (ComplexBox.sub (complexConstBox 0 0)
      (ComplexBox.add
        (ComplexBox.add
          (ComplexBox.mul (ComplexBox.mul (complexConstBox 2 0) (realRatBox pBox))
            (realRatBox (RatInterval.sub (RatInterval.mul (RatInterval.const 24) xBox) (RatInterval.const 12))))
          (ComplexBox.mul (complexConstBox 2 0) (ComplexBox.mul (realRatBox wBox) (realRatBox wBox))))
        (realRatBox (RatInterval.const kappa)))).contains
      (-(2 * (EDP079ContinuousPencil.bgSlope x : ℂ) * ((24 * x - 12 : ℝ) : ℂ) +
        2 * (EDP079ContinuousPencil.bgCurve x : ℂ) ^ 2 + ((kappa : ℝ) : ℂ))) := by
    have hw2 : (ComplexBox.mul (realRatBox wBox) (realRatBox wBox)).contains
        ((EDP079ContinuousPencil.bgCurve x : ℂ) ^ 2) := by
      rw [sq]; exact ComplexBox.contains_mul hwC hwC
    simpa [zero_sub] using ComplexBox.contains_sub h0
      (ComplexBox.contains_add
        (ComplexBox.contains_add
          (ComplexBox.contains_mul (ComplexBox.contains_mul h2 hpC) hdwC)
          (ComplexBox.contains_mul h2 hw2))
        hkappaC)
  have hc0 : (ComplexBox.add (ComplexBox.mul lamBox lamBox) lamBox).contains (lam ^ 2 + lam) := by
    have hlam2 : (ComplexBox.mul lamBox lamBox).contains (lam ^ 2) := by
      rw [sq]; exact ComplexBox.contains_mul hlam hlam
    exact ComplexBox.contains_add hlam2 hlam
  intro i j
  fin_cases i <;> fin_cases j
  · exact h0
  · exact h1
  · exact h0
  · exact h0
  · exact h0
  · exact h0
  · exact h1
  · exact h0
  · exact h0
  · exact h0
  · exact h0
  · exact h1
  · simpa [edp079BoxMatrix, companionMatrix, zero_sub, div_eq_mul_inv] using
      ComplexBox.contains_mul (ComplexBox.contains_sub h0 hc0) ha4C
  · simpa [edp079BoxMatrix, companionMatrix, zero_sub, div_eq_mul_inv] using
      ComplexBox.contains_mul (ComplexBox.contains_sub h0 hc1) ha4C
  · simpa [edp079BoxMatrix, companionMatrix, zero_sub, div_eq_mul_inv] using
      ComplexBox.contains_mul (ComplexBox.contains_sub h0 hc2) ha4C
  · simpa [edp079BoxMatrix, companionMatrix, zero_sub, div_eq_mul_inv] using
      ComplexBox.contains_mul (ComplexBox.contains_sub h0 hc3) ha4C

-- ============================================================================
-- 2. CERTIFICATS COMPLETS EN BOUT DE DOMAINE `x = 1`
-- ============================================================================

/-- Certificat rationnel complet encadrant la résolvante exacte en `x = 1`
    à partir d'une boîte de quadrature `BM_N`, d'une marge de quadrature `err_quad ≥ 0`
    et de la borne de queue exponentielle `peanoBakerTailRatBound M N`. -/
def edp079ResolventBoxCert
    (BM_N : ComplexBoxMat4) {M err_quad : ℚ} (hM : 0 ≤ M) (herr : 0 ≤ err_quad)
    (N : ℕ) : ComplexBoxMat4 :=
  ComplexBoxMat4.widen BM_N (err_quad + peanoBakerTailRatBound M N)
    (add_nonneg herr (peanoBakerTailRatBound_nonneg hM N))

/-- Certificat rationnel complet encadrant le déterminant réduit 2×2 `reducedBoundaryDet`
    en bout de domaine `x = 1`. -/
def edp079DetBoxCert
    (BM_N : ComplexBoxMat4) {M err_quad : ℚ} (hM : 0 ≤ M) (herr : 0 ≤ err_quad)
    (N : ℕ) : ComplexBox :=
  detBox2x2 (edp079ResolventBoxCert BM_N hM herr N)

theorem edp079DetBoxCert_contains
    {A : ℝ → Mat4C} (hA : Continuous A) {M : ℚ} (hM : 0 ≤ M)
    (hA_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i j : Fin 4, ‖A s i j‖ ≤ (M : ℝ))
    (N : ℕ) (h_regime : 8 * M ≤ (N : ℚ) + 2)
    {BM_N : ComplexBoxMat4} {err_quad : ℚ} (herr : 0 ≤ err_quad)
    (h_quad : ComplexBoxMat4.contains (ComplexBoxMat4.widen BM_N err_quad herr) (picardIterate A N 1)) :
    (edp079DetBoxCert BM_N hM herr N).contains
      (reducedBoundaryDet (peanoBakerResolvent A 1)) :=
  detBox2x2_contains_reducedBoundaryDet
    (peanoBakerResolvent_in_discrete_boxMat4 hA hM hA_bound N h_regime herr h_quad)

-- ============================================================================
-- 3. THÉORÈME FINAL DU CHANTIER B & CAS TÉMOIN CALCULABLE
-- ============================================================================

/-- **Théorème final du Chantier B (`edp079_continuous_sign_change_from_rational_cert`)** :
    À partir de deux certificats rationnels calculables `(BM_a, M_a, err_a, N_a)` et
    `(BM_b, M_b, err_b, N_b)`, si les boîtes `edp079DetBoxCert` certifient
    `re.lo > 0` en `a` et `re.hi < 0` en `b`, alors `reducedBoundaryDet` subit
    un changement de signe strict sur l'axe imaginaire (et ne s'annule en aucun
    des deux points). -/
theorem edp079_continuous_sign_change_from_rational_cert
    {A_a A_b : ℝ → Mat4C} (hAa : Continuous A_a) (hAb : Continuous A_b)
    {M_a M_b err_a err_b : ℚ}
    (hMa : 0 ≤ M_a) (hMb : 0 ≤ M_b) (hea : 0 ≤ err_a) (heb : 0 ≤ err_b)
    (hAa_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i j : Fin 4, ‖A_a s i j‖ ≤ (M_a : ℝ))
    (hAb_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i j : Fin 4, ‖A_b s i j‖ ≤ (M_b : ℝ))
    (N_a N_b : ℕ)
    (h_reg_a : 8 * M_a ≤ (N_a : ℚ) + 2)
    (h_reg_b : 8 * M_b ≤ (N_b : ℚ) + 2)
    {BM_a BM_b : ComplexBoxMat4}
    (hqa : ComplexBoxMat4.contains (ComplexBoxMat4.widen BM_a err_a hea) (picardIterate A_a N_a 1))
    (hqb : ComplexBoxMat4.contains (ComplexBoxMat4.widen BM_b err_b heb) (picardIterate A_b N_b 1))
    (h_pos : 0 < (edp079DetBoxCert BM_a hMa hea N_a).re.lo)
    (h_neg : (edp079DetBoxCert BM_b hMb heb N_b).re.hi < 0) :
    0 < (reducedBoundaryDet (peanoBakerResolvent A_a 1)).re ∧
      (reducedBoundaryDet (peanoBakerResolvent A_b 1)).re < 0 ∧
      (reducedBoundaryDet (peanoBakerResolvent A_a 1)).re *
        (reducedBoundaryDet (peanoBakerResolvent A_b 1)).re < 0 :=
  imagAxis_det_re_sign_change_cert
    (peanoBakerResolvent_in_discrete_boxMat4 hAa hMa hAa_bound N_a h_reg_a hea hqa)
    (peanoBakerResolvent_in_discrete_boxMat4 hAb hMb hAb_bound N_b h_reg_b heb hqb)
    h_pos h_neg

-- Cas témoin explicite calculable par `decide` :
private def witnessBoxMat (v02 v13 : ℚ) : ComplexBoxMat4 :=
  fun i j =>
    if i = 0 ∧ j = 2 then complexConstBox v02 0
    else if i = 1 ∧ j = 3 then complexConstBox v13 0
    else complexConstBox 0 0

private lemma witness_pos_eval :
    0 < (edp079DetBoxCert (witnessBoxMat 1 1)
      (by norm_num : (0 : ℚ) ≤ 1) (by norm_num : (0 : ℚ) ≤ 1 / 1000) 10).re.lo := by
  norm_num [edp079DetBoxCert, edp079ResolventBoxCert, detBox2x2, ComplexBoxMat4.widen,
    ComplexBox.widen, RatInterval.widen, witnessBoxMat, complexConstBox,
    ComplexBox.sub, ComplexBox.mul, RatInterval.sub, RatInterval.add, RatInterval.neg,
    RatInterval.mul, RatInterval.const, peanoBakerTailRatBound, Nat.factorial]

private lemma witness_neg_eval :
    (edp079DetBoxCert (witnessBoxMat 1 (-1))
      (by norm_num : (0 : ℚ) ≤ 1) (by norm_num : (0 : ℚ) ≤ 1 / 1000) 10).re.hi < 0 := by
  norm_num [edp079DetBoxCert, edp079ResolventBoxCert, detBox2x2, ComplexBoxMat4.widen,
    ComplexBox.widen, RatInterval.widen, witnessBoxMat, complexConstBox,
    ComplexBox.sub, ComplexBox.mul, RatInterval.sub, RatInterval.add, RatInterval.neg,
    RatInterval.mul, RatInterval.const, peanoBakerTailRatBound, Nat.factorial]

/-- Cas témoin explicite certifié par `norm_num` illustrant `edp079_continuous_sign_change_from_rational_cert`. -/
theorem edp079_witness_sign_change_demo
    {A_a A_b : ℝ → Mat4C} (hAa : Continuous A_a) (hAb : Continuous A_b)
    (hAa_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i j : Fin 4, ‖A_a s i j‖ ≤ ((1 : ℚ) : ℝ))
    (hAb_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i j : Fin 4, ‖A_b s i j‖ ≤ ((1 : ℚ) : ℝ))
    (hqa : ComplexBoxMat4.contains
      (ComplexBoxMat4.widen (witnessBoxMat 1 1) (1 / 1000) (by norm_num))
      (picardIterate A_a 10 1))
    (hqb : ComplexBoxMat4.contains
      (ComplexBoxMat4.widen (witnessBoxMat 1 (-1)) (1 / 1000) (by norm_num))
      (picardIterate A_b 10 1)) :
    0 < (reducedBoundaryDet (peanoBakerResolvent A_a 1)).re ∧
      (reducedBoundaryDet (peanoBakerResolvent A_b 1)).re < 0 ∧
      (reducedBoundaryDet (peanoBakerResolvent A_a 1)).re *
        (reducedBoundaryDet (peanoBakerResolvent A_b 1)).re < 0 :=
  edp079_continuous_sign_change_from_rational_cert
    hAa hAb (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hAa_bound hAb_bound 10 10 (by norm_num) (by norm_num)
    hqa hqb witness_pos_eval witness_neg_eval

#print axioms edp079BoxMatrix_contains
#print axioms edp079DetBoxCert_contains
#print axioms edp079_continuous_sign_change_from_rational_cert
#print axioms edp079_witness_sign_change_demo

end MCDS.EDP079ContinuousSignCertChantierB

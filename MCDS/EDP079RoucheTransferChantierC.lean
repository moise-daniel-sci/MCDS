import MCDS.EDP079SpectralExclusionChantierC
import MCDS.EDP079DetIntervalBridgeChantierB

/-!
# ACTE II — CHANTIER C (Clôture) : Stabilité Homotopique & Transfert de Rouché

Ce module clôt le Chantier C en démontrant :
1. **Contour fermé du demi-plan droit `RightHalfDiskContour R`** (`Γ_R`) :
   réunion de l'arc droit `{ Re(λ) ≥ 0, ‖λ‖ = R }` et du segment imaginaire
   `{ Re(λ) = 0, |Im(λ)| ≤ R }`.
2. **Non-annulation homotopique (`homotopy_nonvanishing_on_contour`)** :
   dès que `0 < m ≤ ‖detB λ‖` et `‖detB λ - detBh λ‖ < m` sur `Γ_R`,
   l'homotopie linéaire `(1 - t) * detB λ + t * detBh λ` reste strictement
   minorée en norme par `m - ‖detB λ - detBh λ‖ > 0` et ne s'annule nulle part
   sur `Γ_R` pour tout `t ∈ [0, 1]`, en préservant les signes stricts de `Re` et `Im`.
3. **Théorème récapitulatif du Chantier C (`chantierC_spectral_transfer_confinement`)** :
   combine la borne extérieure `unstable_eigenvalue_norm_bound` (confinement strict
   de tout mode instable dans `‖λ‖ ≤ R_max < R`) et la stabilité homotopique
   de Rouché sur `Γ_R`.
-/

namespace MCDS.EDP079RoucheTransferChantierC

open Complex
open MCDS.EDP079PicardResolventChantierA
open MCDS.EDP079DetIntervalBridgeChantierB
open MCDS.EDP079SpectralExclusionChantierC

-- ============================================================================
-- 1. CONTOUR FERMÉ `Γ_R` & HOMOTOPIE LINÉAIRE
-- ============================================================================

/-- Contour fermé `Γ_R` bordant le demi-disque droit `{ Re(λ) ≥ 0, ‖λ‖ ≤ R }` :
    arc extérieur `{ Re(λ) ≥ 0, ‖λ‖ = R }` union le segment imaginaire `[-iR, iR]`. -/
def RightHalfDiskContour (R : ℝ) (lam : ℂ) : Prop :=
  (0 ≤ lam.re ∧ ‖lam‖ = R) ∨ (lam.re = 0 ∧ |lam.im| ≤ R)

/-- Homotopie linéaire entre `f` (`t = 0`) et `g` (`t = 1`). -/
noncomputable def linearHomotopy (f g : ℂ → ℂ) (t : ℝ) (lam : ℂ) : ℂ :=
  ((1 - t : ℝ) : ℂ) * f lam + (t : ℂ) * g lam

theorem linearHomotopy_zero (f g : ℂ → ℂ) (lam : ℂ) :
    linearHomotopy f g 0 lam = f lam := by
  simp [linearHomotopy]

theorem linearHomotopy_one (f g : ℂ → ℂ) (lam : ℂ) :
    linearHomotopy f g 1 lam = g lam := by
  simp [linearHomotopy]

theorem linearHomotopy_eq_sub (f g : ℂ → ℂ) (t : ℝ) (lam : ℂ) :
    linearHomotopy f g t lam = f lam - (t : ℂ) * (f lam - g lam) := by
  unfold linearHomotopy
  push_cast
  ring

-- ============================================================================
-- 2. NON-ANNULATION HOMOTOPIQUE & PRÉSERVATION DES SIGNES SUR `Γ_R`
-- ============================================================================

/-- **Théorème C.6 (Non-annulation homotopique de Rouché sur un contour `Γ`)** :
    si `0 < m ≤ ‖f λ‖` et `‖f λ - g λ‖ < m` pour tout `λ` sur `Γ`, alors pour tout
    `t ∈ [0, 1]` et tout `λ` sur `Γ`,
    1. `0 < m - ‖f λ - g λ‖ ≤ ‖linearHomotopy f g t λ‖`,
    2. `linearHomotopy f g t λ ≠ 0`,
    3. en particulier `g λ ≠ 0` sur `Γ`. -/
theorem homotopy_nonvanishing_on_contour
    {Γ : ℂ → Prop} {f g : ℂ → ℂ} {m : ℝ}
    (_hm_pos : 0 < m)
    (hf_lb : ∀ lam, Γ lam → m ≤ ‖f lam‖)
    (h_err : ∀ lam, Γ lam → ‖f lam - g lam‖ < m) :
    ∀ lam, Γ lam → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 < m - ‖f lam - g lam‖ ∧
      m - ‖f lam - g lam‖ ≤ ‖linearHomotopy f g t lam‖ ∧
      linearHomotopy f g t lam ≠ 0 ∧
      g lam ≠ 0 := by
  intro lam hlam t ht
  have h_gap : 0 < m - ‖f lam - g lam‖ := sub_pos.mpr (h_err lam hlam)
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have h_t_norm : ‖(t : ℂ) * (f lam - g lam)‖ ≤ ‖f lam - g lam‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
    exact mul_le_of_le_one_left (norm_nonneg _) ht1
  have h_rev : ‖f lam‖ - ‖(t : ℂ) * (f lam - g lam)‖ ≤
      ‖f lam - (t : ℂ) * (f lam - g lam)‖ :=
    norm_sub_norm_le (f lam) ((t : ℂ) * (f lam - g lam))
  have h_lb_hom : m - ‖f lam - g lam‖ ≤ ‖linearHomotopy f g t lam‖ := by
    rw [linearHomotopy_eq_sub]
    linarith [hf_lb lam hlam, h_t_norm, h_rev]
  have h_hom_ne : linearHomotopy f g t lam ≠ 0 := by
    intro h0
    have h0_norm : ‖linearHomotopy f g t lam‖ = 0 := by rw [h0, norm_zero]
    linarith
  have hg_ne : g lam ≠ 0 := by
    intro hg0
    have hf_sub : ‖f lam - g lam‖ = ‖f lam‖ := by simp [hg0]
    linarith [hf_lb lam hlam, h_err lam hlam]
  exact ⟨h_gap, h_lb_hom, h_hom_ne, hg_ne⟩

/-- Préservation des composantes de signe strictes de `Re` et `Im` le long de
    l'homotopie linéaire pour tout `t ∈ [0, 1]`. -/
theorem homotopy_preserves_re_pos
    {f g : ℂ → ℂ} {lam : ℂ} (_hre : 0 < (f lam).re)
    (herr : ‖f lam - g lam‖ < (f lam).re)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < (linearHomotopy f g t lam).re := by
  have h_re_eq : (linearHomotopy f g t lam).re =
      (f lam).re - t * (f lam - g lam).re := by
    rw [linearHomotopy_eq_sub]
    simp [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  have h_abs : |t * (f lam - g lam).re| ≤ ‖f lam - g lam‖ := by
    rw [abs_mul, abs_of_nonneg ht.1]
    calc
      t * |(f lam - g lam).re| ≤ 1 * |(f lam - g lam).re| :=
        mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
      _ = |(f lam - g lam).re| := one_mul _
      _ ≤ ‖f lam - g lam‖ := Complex.abs_re_le_norm _
  have h_le : t * (f lam - g lam).re ≤ ‖f lam - g lam‖ :=
    le_trans (le_abs_self _) h_abs
  linarith

theorem homotopy_preserves_re_neg
    {f g : ℂ → ℂ} {lam : ℂ} (_hre : (f lam).re < 0)
    (herr : ‖f lam - g lam‖ < -(f lam).re)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (linearHomotopy f g t lam).re < 0 := by
  have h_re_eq : (linearHomotopy f g t lam).re =
      (f lam).re - t * (f lam - g lam).re := by
    rw [linearHomotopy_eq_sub]
    simp [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  have h_abs : |t * (f lam - g lam).re| ≤ ‖f lam - g lam‖ := by
    rw [abs_mul, abs_of_nonneg ht.1]
    calc
      t * |(f lam - g lam).re| ≤ 1 * |(f lam - g lam).re| :=
        mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
      _ = |(f lam - g lam).re| := one_mul _
      _ ≤ ‖f lam - g lam‖ := Complex.abs_re_le_norm _
  have h_ge : -‖f lam - g lam‖ ≤ t * (f lam - g lam).re := by
    linarith [(abs_le.mp h_abs).1]
  linarith

theorem homotopy_preserves_im_neg
    {f g : ℂ → ℂ} {lam : ℂ} (_him : (f lam).im < 0)
    (herr : ‖f lam - g lam‖ < -(f lam).im)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (linearHomotopy f g t lam).im < 0 := by
  have h_im_eq : (linearHomotopy f g t lam).im =
      (f lam).im - t * (f lam - g lam).im := by
    rw [linearHomotopy_eq_sub]
    simp [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  have h_abs : |t * (f lam - g lam).im| ≤ ‖f lam - g lam‖ := by
    rw [abs_mul, abs_of_nonneg ht.1]
    calc
      t * |(f lam - g lam).im| ≤ 1 * |(f lam - g lam).im| :=
        mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
      _ = |(f lam - g lam).im| := one_mul _
      _ ≤ ‖f lam - g lam‖ := Complex.abs_im_le_norm _
  have h_ge : -‖f lam - g lam‖ ≤ t * (f lam - g lam).im := by
    linarith [(abs_le.mp h_abs).1]
  linarith

-- ============================================================================
-- 3. THÉORÈME RÉCAPITULATIF DU CHANTIER C (`chantierC_spectral_transfer_confinement`)
-- ============================================================================

/-- **Théorème récapitulatif du Chantier C (`chantierC_spectral_transfer_confinement`)** :
    Pour tout contour fermé `Γ_R` (`RightHalfDiskContour R`) de rayon `R > R_max(κ, c_K, c_G, c_T)` :
    1. **Confinement strict** : tout mode propre instable (`Re(λ) ≥ 0`) satisfaisant
       l'équation énergétique du crayon continu vérifie `‖λ‖ ≤ R_max < R` (et ne
       peut pas siéger sur la partie extérieure de `Γ_R`) ;
    2. **Transfert homotopique de Rouché** : si `0 < m ≤ ‖detB λ‖` et `‖detB λ - detBh λ‖ < m`
       sur `Γ_R`, alors l'homotopie `(1 - t) detB(λ) + t detBh(λ)` ne s'annule nulle part
       sur `Γ_R` pour tout `t ∈ [0, 1]`, et `detBh λ ≠ 0` sur `Γ_R` ;
    3. **Transfert de changement de signe** : si `detB` change de signe en deux points
       `λ_a, λ_b` de `Γ_R` (ex. sur l'axe imaginaire) avec erreur `< |Re(detB)|`,
       alors `detBh` conserve exactement ce changement de signe. -/
theorem chantierC_spectral_transfer_confinement
    {kappa nu R m : ℝ} (E : ClampedModeEnergyData)
    (hnu : 0 ≤ nu)
    (hR : radiusMax kappa E.c_K E.c_G E.c_T < R)
    (hm_pos : 0 < m)
    {detB detBh : ℂ → ℂ}
    (hdet_lb : ∀ lam, RightHalfDiskContour R lam → m ≤ ‖detB lam‖)
    (hdet_err : ∀ lam, RightHalfDiskContour R lam → ‖detB lam - detBh lam‖ < m) :
    -- (1) Confinement strict de toute valeur propre instable à l'intérieur de Γ_R
    (∀ lam : ℂ, 0 ≤ lam.re → SatisfiesPencilEigenEquation lam kappa nu E →
      ‖lam‖ ≤ radiusMax kappa E.c_K E.c_G E.c_T ∧ ‖lam‖ < R) ∧
    -- (2) Non-annulation sur le bord courbe extérieur {Re(λ) ≥ 0, ‖λ‖ = R}
    (∀ lam : ℂ, 0 ≤ lam.re → ‖lam‖ = R →
      ¬ SatisfiesPencilEigenEquation lam kappa nu E) ∧
    -- (3) Non-annulation homotopique de Rouché sur tout Γ_R pour tout t ∈ [0, 1]
    (∀ lam, RightHalfDiskContour R lam → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 < m - ‖detB lam - detBh lam‖ ∧
      m - ‖detB lam - detBh lam‖ ≤ ‖linearHomotopy detB detBh t lam‖ ∧
      linearHomotopy detB detBh t lam ≠ 0 ∧
      detBh lam ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro lam hre h_eq
    have h_norm := (unstable_eigenvalue_norm_bound hnu hre h_eq).2.2
    exact ⟨h_norm, lt_of_le_of_lt h_norm hR⟩
  · intro lam hre hnorm
    exact exterior_contour_nonvanishing E hnu hre (by rw [hnorm]; exact hR)
  · exact homotopy_nonvanishing_on_contour hm_pos hdet_lb hdet_err

/-- Transfert explicite d'un changement de signe réel sur le bord imaginaire via Rouché. -/
theorem chantierC_sign_change_transfer
    {detB detBh : ℂ → ℂ} {lam_a lam_b : ℂ}
    (ha_pos : 0 < (detB lam_a).re)
    (hb_neg : (detB lam_b).re < 0)
    (ha_err : ‖detB lam_a - detBh lam_a‖ < (detB lam_a).re)
    (hb_err : ‖detB lam_b - detBh lam_b‖ < -(detB lam_b).re) :
    0 < (detBh lam_a).re ∧
      (detBh lam_b).re < 0 ∧
      (detBh lam_a).re * (detBh lam_b).re < 0 := by
  have ha_h : 0 < (detBh lam_a).re := by
    simpa [linearHomotopy_one] using
      homotopy_preserves_re_pos ha_pos ha_err (t := 1) ⟨zero_le_one, le_rfl⟩
  have hb_h : (detBh lam_b).re < 0 := by
    simpa [linearHomotopy_one] using
      homotopy_preserves_re_neg hb_neg hb_err (t := 1) ⟨zero_le_one, le_rfl⟩
  exact ⟨ha_h, hb_h, mul_neg_of_pos_of_neg ha_h hb_h⟩

#print axioms homotopy_nonvanishing_on_contour
#print axioms homotopy_preserves_re_pos
#print axioms homotopy_preserves_re_neg
#print axioms chantierC_spectral_transfer_confinement
#print axioms chantierC_sign_change_transfer

end MCDS.EDP079RoucheTransferChantierC

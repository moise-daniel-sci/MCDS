import MCDS.EDP079ContinuousPencil
import MCDS.EDP079FlutterDeterminantBridge
import MCDS.EDP079ContinuousSignCertChantierB

/-!
# ACTE II — CHANTIER C : Exclusion des Branches Parasites dans le Demi-Plan Droit

Ce module certifie l'exclusion des zéros parasites du crayon spectral continu
`P(λ; κ, ν) = λ² M + λ (M + ν G) + K + κ T` dans le demi-plan droit `Re(λ) ≥ 0` :

1. **Borne spectrale a priori de coercivité** (`unstable_eigenvalue_frequency_bound`,
   `unstable_eigenvalue_norm_bound`) : pour tout mode propre encastré normalisé
   (`M_u = 1`) et tout `ν ≥ 0`, toute valeur propre instable (`Re(λ) ≥ 0`) a sa
   fréquence `|Im(λ)|` et son module `‖λ‖` explicitement bornés par les constantes
   d'énergie `(c_K, c_G, c_T)` de l'opérateur continu.
2. **Principe de non-annulation sur le bord du contour extérieur**
   (`exterior_contour_nonvanishing`, `strong_operator_exterior_contour_injective`) :
   sur tout contour du demi-plan droit `Re(λ) ≥ 0` de rayon `‖λ‖ > R_max(κ, ν)`,
   le crayon continu et l'opérateur différentiel fort ne peuvent pas s'annuler
   (aucun zéro parasite à l'infini).
-/

namespace MCDS.EDP079SpectralExclusionChantierC

open Complex MeasureTheory
open MCDS.EDP079ContinuousPencil
open MCDS.EDP079FlutterDeterminantBridge

-- ============================================================================
-- 1. STRUCTURE ÉNERGÉTIQUE DE COERCIVITÉ `(c_K, c_G, c_T)`
-- ============================================================================

/-- Données d'énergie d'un mode propre encastré normalisé (`M_u = 1`) pour le
    crayon spectral continu `P(λ; κ, ν)` avec transport antisymétrique `T = i Q_u`. -/
structure ClampedModeEnergyData where
  M_u : ℝ
  G_u : ℝ
  H_u : ℝ
  K_u : ℝ
  Q_u : ℝ
  c_K : ℝ
  c_G : ℝ
  c_T : ℝ
  hM_eq : M_u = 1
  hG_nonneg : 0 ≤ G_u
  hH_nonneg : 0 ≤ H_u
  hK_nonneg : 0 ≤ K_u
  hcK_pos : 0 < c_K
  hcG_pos : 0 < c_G
  hcT_nonneg : 0 ≤ c_T
  /-- Coercivité biharmonique de la rigidité tangentielle : `c_K * H_u ≤ K_u`. -/
  h_coercive : c_K * H_u ≤ K_u
  /-- Interpolation gradient–courbure sur `[0, 1]` : `G_u² ≤ c_G * M_u * H_u`. -/
  h_interp : G_u ^ 2 ≤ c_G * M_u * H_u
  /-- Borne du transport antisymétrique : `Q_u² ≤ c_T² * M_u * G_u`. -/
  h_transport : Q_u ^ 2 ≤ c_T ^ 2 * M_u * G_u

/-- Équation spectrale complexe du crayon `P(λ; κ, ν)[u, u] = 0` sur les données
    énergétiques réelles `(M_u, G_u, K_u, Q_u)`. -/
def SatisfiesPencilEigenEquation
    (lam : ℂ) (kappa nu : ℝ) (E : ClampedModeEnergyData) : Prop :=
  lam ^ 2 * (E.M_u : ℂ) +
  lam * ((E.M_u : ℂ) + (nu : ℂ) * (E.G_u : ℂ)) +
  (E.K_u : ℂ) +
  (kappa : ℂ) * (Complex.I * (E.Q_u : ℂ)) = 0

/-- Décomposition réelle–imaginaire de `P(λ; κ, ν)[u, u] = 0` pour `λ = σ + i ω`. -/
theorem pencil_re_im_balance
    {lam : ℂ} {kappa nu : ℝ} {E : ClampedModeEnergyData}
    (h_eq : SatisfiesPencilEigenEquation lam kappa nu E) :
    (lam.re ^ 2 - lam.im ^ 2) * E.M_u +
      lam.re * (E.M_u + nu * E.G_u) + E.K_u = 0 ∧
    lam.im * (2 * lam.re * E.M_u + E.M_u + nu * E.G_u) + kappa * E.Q_u = 0 := by
  have h_re := congr_arg Complex.re h_eq
  have h_im := congr_arg Complex.im h_eq
  have h_re_simp :
      (lam ^ 2 * (E.M_u : ℂ) +
        lam * ((E.M_u : ℂ) + (nu : ℂ) * (E.G_u : ℂ)) +
        (E.K_u : ℂ) +
        (kappa : ℂ) * (Complex.I * (E.Q_u : ℂ))).re =
      (lam.re ^ 2 - lam.im ^ 2) * E.M_u +
        lam.re * (E.M_u + nu * E.G_u) + E.K_u := by
    simp [sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
  have h_im_simp :
      (lam ^ 2 * (E.M_u : ℂ) +
        lam * ((E.M_u : ℂ) + (nu : ℂ) * (E.G_u : ℂ)) +
        (E.K_u : ℂ) +
        (kappa : ℂ) * (Complex.I * (E.Q_u : ℂ))).im =
      lam.im * (2 * lam.re * E.M_u + E.M_u + nu * E.G_u) + kappa * E.Q_u := by
    simp [sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
    ring
  rw [h_re_simp] at h_re
  rw [h_im_simp] at h_im
  exact ⟨h_re, h_im⟩

-- ============================================================================
-- 2. BORNES SPECTRALES A PRIORI DANS LE DEMI-PLAN DROIT (`Re(λ) ≥ 0`)
-- ============================================================================

/-- Fréquence maximale au carré autorisée pour une valeur propre instable (`Re(λ) ≥ 0`) :
    `Ω_max²(κ) = (κ * c_T)⁴ * c_G / c_K`. -/
noncomputable def omegaMaxSq (kappa c_K c_G c_T : ℝ) : ℝ :=
  (kappa * c_T) ^ 4 * c_G / c_K

/-- Fréquence critique maximale `Ω_max(κ) = √(Ω_max²(κ))`. -/
noncomputable def omegaMax (kappa c_K c_G c_T : ℝ) : ℝ :=
  Real.sqrt (omegaMaxSq kappa c_K c_G c_T)

/-- Rayon critique du contour extérieur `R_max(κ) = √(2 * Ω_max²(κ))`. -/
noncomputable def radiusMax (kappa c_K c_G c_T : ℝ) : ℝ :=
  Real.sqrt (2 * omegaMaxSq kappa c_K c_G c_T)

theorem omegaMaxSq_nonneg {kappa c_K c_G c_T : ℝ}
    (hcK : 0 < c_K) (hcG : 0 ≤ c_G) :
    0 ≤ omegaMaxSq kappa c_K c_G c_T := by
  unfold omegaMaxSq
  positivity

/-- **Théorème C.1 (Borne a priori de l'énergie de gradient et de la fréquence)** :
    Pour tout mode propre encastré normalisé (`M_u = 1`) et tout `ν ≥ 0`,
    toute valeur propre du demi-plan droit `Re(λ) ≥ 0` vérifie :
    1. `G_u ≤ (κ * c_T)² * c_G / c_K`,
    2. `Im(λ)² ≤ Ω_max²(κ, c_K, c_G, c_T)`,
    3. `|Im(λ)| ≤ Ω_max(κ, c_K, c_G, c_T)`. -/
theorem unstable_eigenvalue_frequency_bound
    {lam : ℂ} {kappa nu : ℝ} {E : ClampedModeEnergyData}
    (hnu : 0 ≤ nu) (hre : 0 ≤ lam.re)
    (h_eq : SatisfiesPencilEigenEquation lam kappa nu E) :
    E.G_u ≤ (kappa * E.c_T) ^ 2 * E.c_G / E.c_K ∧
      lam.im ^ 2 ≤ omegaMaxSq kappa E.c_K E.c_G E.c_T ∧
      |lam.im| ≤ omegaMax kappa E.c_K E.c_G E.c_T := by
  obtain ⟨h_re_bal, h_im_bal⟩ := pencil_re_im_balance h_eq
  rw [E.hM_eq] at h_re_bal h_im_bal
  have h_damp_ge_one : 1 ≤ 2 * lam.re * 1 + 1 + nu * E.G_u := by
    have h1 : 0 ≤ nu * E.G_u := mul_nonneg hnu E.hG_nonneg
    linarith
  have h_im_eq : lam.im * (2 * lam.re * 1 + 1 + nu * E.G_u) = -(kappa * E.Q_u) := by
    linarith
  have h_im_sq_le : lam.im ^ 2 ≤ (kappa * E.c_T) ^ 2 * E.G_u := by
    have h_mul_sq : lam.im ^ 2 * (2 * lam.re * 1 + 1 + nu * E.G_u) ^ 2 =
        kappa ^ 2 * E.Q_u ^ 2 := by
      have := congr_arg (fun t : ℝ => t ^ 2) h_im_eq
      linarith [this]
    have h_damp_sq : 1 ≤ (2 * lam.re * 1 + 1 + nu * E.G_u) ^ 2 := by nlinarith
    have h_lhs : lam.im ^ 2 ≤ lam.im ^ 2 * (2 * lam.re * 1 + 1 + nu * E.G_u) ^ 2 := by
      nlinarith [sq_nonneg lam.im]
    have h_tr := E.h_transport
    rw [E.hM_eq, mul_one] at h_tr
    have h_rhs : kappa ^ 2 * E.Q_u ^ 2 ≤ (kappa * E.c_T) ^ 2 * E.G_u := by
      have := mul_le_mul_of_nonneg_left h_tr (sq_nonneg kappa)
      linarith
    linarith
  have h_re_sq : lam.im ^ 2 = lam.re ^ 2 + lam.re * (1 + nu * E.G_u) + E.K_u := by
    linarith
  have h_K_le_im_sq : E.K_u ≤ lam.im ^ 2 := by
    have h1 : 0 ≤ lam.re * (1 + nu * E.G_u) :=
      mul_nonneg hre (by linarith [mul_nonneg hnu E.hG_nonneg])
    linarith [sq_nonneg lam.re]
  have h_G_sq_le_K : E.c_K / E.c_G * E.G_u ^ 2 ≤ E.K_u := by
    have h_int := E.h_interp
    rw [E.hM_eq, mul_one] at h_int
    have h_div : E.G_u ^ 2 / E.c_G ≤ E.H_u := (div_le_iff₀' E.hcG_pos).mpr h_int
    have h_mul := mul_le_mul_of_nonneg_left h_div E.hcK_pos.le
    calc
      E.c_K / E.c_G * E.G_u ^ 2 = E.c_K * (E.G_u ^ 2 / E.c_G) := by ring
      _ ≤ E.c_K * E.H_u := h_mul
      _ ≤ E.K_u := E.h_coercive
  have h_G_bound : E.G_u ≤ (kappa * E.c_T) ^ 2 * E.c_G / E.c_K := by
    by_cases hG0 : E.G_u = 0
    · rw [hG0]
      exact div_nonneg (mul_nonneg (sq_nonneg _) E.hcG_pos.le) E.hcK_pos.le
    · have hG_pos : 0 < E.G_u := lt_of_le_of_ne E.hG_nonneg (Ne.symm hG0)
      have h_chain : E.c_K / E.c_G * E.G_u ^ 2 ≤ (kappa * E.c_T) ^ 2 * E.G_u :=
        le_trans h_G_sq_le_K (le_trans h_K_le_im_sq h_im_sq_le)
      have h_divG : E.c_K / E.c_G * E.G_u ≤ (kappa * E.c_T) ^ 2 := by
        nlinarith
      have h_pos_cKcG : 0 < E.c_K / E.c_G := div_pos E.hcK_pos E.hcG_pos
      have h_res := (le_div_iff₀' h_pos_cKcG).mpr h_divG
      calc
        E.G_u ≤ (kappa * E.c_T) ^ 2 / (E.c_K / E.c_G) := h_res
        _ = (kappa * E.c_T) ^ 2 * E.c_G / E.c_K := by
            field_simp [ne_of_gt E.hcK_pos, ne_of_gt E.hcG_pos]
  have h_im_sq_omega : lam.im ^ 2 ≤ omegaMaxSq kappa E.c_K E.c_G E.c_T := by
    have h_mul := mul_le_mul_of_nonneg_left h_G_bound (sq_nonneg (kappa * E.c_T))
    unfold omegaMaxSq
    linarith [show (kappa * E.c_T) ^ 2 * ((kappa * E.c_T) ^ 2 * E.c_G / E.c_K) =
      (kappa * E.c_T) ^ 4 * E.c_G / E.c_K by ring]
  have h_abs_im : |lam.im| ≤ omegaMax kappa E.c_K E.c_G E.c_T := by
    unfold omegaMax
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt h_im_sq_omega
  exact ⟨h_G_bound, h_im_sq_omega, h_abs_im⟩

/-- **Théorème C.2 (Borne a priori du module `‖λ‖` dans le demi-plan droit)** :
    Pour toute valeur propre instable (`Re(λ) ≥ 0`) et tout `ν ≥ 0`,
    `0 ≤ Re(λ) ≤ |Im(λ)|` et `‖λ‖ ≤ R_max(κ, c_K, c_G, c_T)`. -/
theorem unstable_eigenvalue_norm_bound
    {lam : ℂ} {kappa nu : ℝ} {E : ClampedModeEnergyData}
    (hnu : 0 ≤ nu) (hre : 0 ≤ lam.re)
    (h_eq : SatisfiesPencilEigenEquation lam kappa nu E) :
    lam.re ^ 2 ≤ lam.im ^ 2 ∧
      ‖lam‖ ^ 2 ≤ 2 * omegaMaxSq kappa E.c_K E.c_G E.c_T ∧
      ‖lam‖ ≤ radiusMax kappa E.c_K E.c_G E.c_T := by
  obtain ⟨h_re_bal, _⟩ := pencil_re_im_balance h_eq
  rw [E.hM_eq] at h_re_bal
  have h_re_sq : lam.re ^ 2 ≤ lam.im ^ 2 := by
    have h1 : 0 ≤ lam.re * (1 + nu * E.G_u) :=
      mul_nonneg hre (by linarith [mul_nonneg hnu E.hG_nonneg])
    linarith [E.hK_nonneg]
  have h_im_sq := (unstable_eigenvalue_frequency_bound hnu hre h_eq).2.1
  have h_norm_sq : ‖lam‖ ^ 2 = lam.re ^ 2 + lam.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, sq]
  have h_norm_bound_sq : ‖lam‖ ^ 2 ≤ 2 * omegaMaxSq kappa E.c_K E.c_G E.c_T := by
    linarith
  have h_norm_bound : ‖lam‖ ≤ radiusMax kappa E.c_K E.c_G E.c_T := by
    unfold radiusMax
    rw [← Real.sqrt_sq (norm_nonneg lam)]
    exact Real.sqrt_le_sqrt h_norm_bound_sq
  exact ⟨h_re_sq, h_norm_bound_sq, h_norm_bound⟩

-- ============================================================================
-- 3. NON-ANNULATION SUR LE BORD DU CONTOUR EXTÉRIEUR (`‖λ‖ > R_max`)
-- ============================================================================

/-- **Théorème C.3 (Principe de non-annulation sur le bord du contour extérieur)** :
    Sur tout contour du demi-plan droit `Re(λ) ≥ 0` de rayon strictement supérieur à
    `R_max(κ, c_K, c_G, c_T)`, aucun mode propre encastré normalisé ne peut annuler
    le crayon spectral continu (aucun zéro parasite à l'infini). -/
theorem exterior_contour_nonvanishing
    {lam : ℂ} {kappa nu : ℝ} (E : ClampedModeEnergyData)
    (hnu : 0 ≤ nu) (hre : 0 ≤ lam.re)
    (h_out : radiusMax kappa E.c_K E.c_G E.c_T < ‖lam‖) :
    ¬ SatisfiesPencilEigenEquation lam kappa nu E := by
  intro h_eq
  have h_le := (unstable_eigenvalue_norm_bound hnu hre h_eq).2.2
  linarith

/-- **Théorème C.4 (Absence de branche parasite haute fréquence `|ω| > Ω_max`)** :
    Pour toute fréquence `|Im(λ)| > Ω_max(κ, c_K, c_G, c_T)` dans le demi-plan droit
    `Re(λ) ≥ 0`, le crayon continu ne s'annule jamais. -/
theorem high_frequency_branch_excluded
    {lam : ℂ} {kappa nu : ℝ} (E : ClampedModeEnergyData)
    (hnu : 0 ≤ nu) (hre : 0 ≤ lam.re)
    (h_hf : omegaMax kappa E.c_K E.c_G E.c_T < |lam.im|) :
    ¬ SatisfiesPencilEigenEquation lam kappa nu E := by
  intro h_eq
  have h_le := (unstable_eigenvalue_frequency_bound hnu hre h_eq).2.2
  linarith

/-- **Théorème C.5 (Injectivité uniforme de l'opérateur fort sur le contour extérieur)** :
    Si `∫₀¹ (L_{λ,κ,ν} u)(x) ū(x) dx = P(λ; κ, ν)[u, u]` (via `weak_eq_strong_spectral_pencil`),
    alors pour tout `λ` vérifiant `Re(λ) ≥ 0` et `‖λ‖ > R_max`, `L_{λ,κ,ν} u` ne peut
    pas être nul sur `[0, 1]` pour un champ encastré normalisé `u` (l'opérateur est
    injectif / inversible sur le contour extérieur). -/
theorem strong_operator_exterior_contour_injective
    {lam : ℂ} {kappa nu : ℝ} {u : ℝ → ℂ} (E : ClampedModeEnergyData)
    (hnu : 0 ≤ nu) (hre : 0 ≤ lam.re)
    (h_out : radiusMax kappa E.c_K E.c_G E.c_T < ‖lam‖)
    (h_weak_eq :
      (∫ x in (0 : ℝ)..1, strongDifferentialOperator lam kappa nu u x * star (u x)) =
        lam ^ 2 * (E.M_u : ℂ) +
        lam * ((E.M_u : ℂ) + (nu : ℂ) * (E.G_u : ℂ)) +
        (E.K_u : ℂ) +
        (kappa : ℂ) * (Complex.I * (E.Q_u : ℂ))) :
    ¬ (∀ x ∈ Set.uIcc (0 : ℝ) 1, strongDifferentialOperator lam kappa nu u x = 0) := by
  intro h_zero
  have h_int_zero :
      (∫ x in (0 : ℝ)..1, strongDifferentialOperator lam kappa nu u x * star (u x)) = 0 := by
    have h_pt : Set.EqOn
        (fun x => strongDifferentialOperator lam kappa nu u x * star (u x))
        (fun _ => (0 : ℂ)) (Set.uIcc 0 1) := by
      intro x hx
      simp [h_zero x hx]
    rw [intervalIntegral.integral_congr h_pt]
    simp
  rw [h_int_zero] at h_weak_eq
  exact exterior_contour_nonvanishing E hnu hre h_out h_weak_eq.symm

#print axioms pencil_re_im_balance
#print axioms unstable_eigenvalue_frequency_bound
#print axioms unstable_eigenvalue_norm_bound
#print axioms exterior_contour_nonvanishing
#print axioms high_frequency_branch_excluded
#print axioms strong_operator_exterior_contour_injective

end MCDS.EDP079SpectralExclusionChantierC

module

public import Mathlib
public import MCDS.SpectralEvolutionSystem

@[expose] public section

open Complex Real

namespace ZetaSpectralEquivalences

-- ============================================================================
-- 1. GÉOMÉTRIE UNITAIRE DE LI : |1 - 1/ρ| = 1  ⇔  Re(ρ) = 1/2
-- ============================================================================

/-- Transformation de Möbius de Li envoyant la bande critique sur le disque/cercle unité :
    w(ρ) = 1 - 1 / ρ. -/
noncomputable def liTransform (ρ : ℂ) : ℂ :=
  1 - 1 / ρ

/-- Symétrie fonctionnelle autour de la droite critique : ρ ↦ 1 - conj(ρ). -/
def zetaSymm (ρ : ℂ) : ℂ :=
  1 - starRingEnd ℂ ρ

-- LEMME 1 : Expression rationnelle exacte du module au carré |1 - 1/ρ|²
theorem norm_sq_liTransform {ρ : ℂ} (hρ : ρ ≠ 0) :
    ‖liTransform ρ‖ ^ 2 =
      ((ρ.re - 1) ^ 2 + ρ.im ^ 2) / (ρ.re ^ 2 + ρ.im ^ 2) := by
  dsimp [liTransform]
  rw [one_sub_div hρ, norm_div, div_pow]
  rw [← Complex.normSq_eq_norm_sq (ρ - 1), ← Complex.normSq_eq_norm_sq ρ]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
  ring

-- THÉORÈME 1 (Fermeture unitaire exacte : |1 - 1/ρ| = 1  ⇔  Re(ρ) = 1/2) :
-- La droite critique Re(ρ) = 1/2 s'identifie exactement au cercle unité |w(ρ)| = 1.
theorem norm_liTransform_eq_one_iff {ρ : ℂ} (hρ : ρ ≠ 0) :
    ‖liTransform ρ‖ = 1 ↔ ρ.re = 1 / 2 := by
  have h_norm_nonneg : 0 ≤ ‖liTransform ρ‖ := norm_nonneg _
  have h_sq_iff : ‖liTransform ρ‖ = 1 ↔ ‖liTransform ρ‖ ^ 2 = 1 := by
    constructor
    · intro h; rw [h, one_pow]
    · intro h; nlinarith
  rw [h_sq_iff, norm_sq_liTransform hρ]
  have h_den_pos : 0 < ρ.re ^ 2 + ρ.im ^ 2 := by
    have h_ns : 0 < Complex.normSq ρ := Complex.normSq_pos.mpr hρ
    rw [Complex.normSq_apply] at h_ns
    nlinarith
  rw [div_eq_one_iff_eq (ne_of_gt h_den_pos)]
  constructor <;> intro h <;> linarith

-- THÉORÈME 2 (Intérieur du disque unité : |1 - 1/ρ| < 1  ⇔  Re(ρ) > 1/2) :
-- Le demi-plan ouvert à droite de la ligne critique correspond exactement au disque unité ouvert.

theorem norm_liTransform_lt_one_iff {ρ : ℂ} (hρ : ρ ≠ 0) :
    ‖liTransform ρ‖ < 1 ↔ (1 : ℝ) / 2 < ρ.re := by
  have h_norm_nonneg : 0 ≤ ‖liTransform ρ‖ := norm_nonneg _
  have h_sq_iff : ‖liTransform ρ‖ < 1 ↔ ‖liTransform ρ‖ ^ 2 < 1 := by
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  rw [h_sq_iff, norm_sq_liTransform hρ]
  have h_den_pos : 0 < ρ.re ^ 2 + ρ.im ^ 2 := by
    have h_ns : 0 < Complex.normSq ρ := Complex.normSq_pos.mpr hρ
    rw [Complex.normSq_apply] at h_ns
    nlinarith
  rw [div_lt_one h_den_pos]
  constructor <;> intro h <;> linarith

-- THÉORÈME 3 (Extérieur du disque unité : |1 - 1/ρ| > 1  ⇔  Re(ρ) < 1/2) :
-- Tout zéro situé à gauche de la droite critique est projeté strictement à l'extérieur du cercle unité.

theorem norm_liTransform_gt_one_iff {ρ : ℂ} (hρ : ρ ≠ 0) :
    1 < ‖liTransform ρ‖ ↔ ρ.re < (1 : ℝ) / 2 := by
  have h_norm_nonneg : 0 ≤ ‖liTransform ρ‖ := norm_nonneg _
  have h_sq_iff : 1 < ‖liTransform ρ‖ ↔ 1 < ‖liTransform ρ‖ ^ 2 := by
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  rw [h_sq_iff, norm_sq_liTransform hρ]
  have h_den_pos : 0 < ρ.re ^ 2 + ρ.im ^ 2 := by
    have h_ns : 0 < Complex.normSq ρ := Complex.normSq_pos.mpr hρ
    rw [Complex.normSq_apply] at h_ns
    nlinarith
  rw [one_lt_div h_den_pos]
  constructor <;> intro h <;> linarith

-- ============================================================================
-- 2. INVOLUTION UNITAIRE & POSITIVITÉ DES MOMENTS DE LI SUR LA LIGNE CRITIQUE
-- ============================================================================

-- THÉORÈME 4 (Dualité entre symétrie fonctionnelle ρ ↔ 1 - conj(ρ) et inversion circulaire) :
-- Si ρ ≠ 0 et ρ ≠ 1, alors w(1 - conj(ρ)) * conj(w(ρ)) = 1.
-- (La symétrie de l'équation fonctionnelle de ζ correspond exactement à l'inversion w ↦ 1 / conj(w)).
theorem liTransform_zetaSymm_duality {ρ : ℂ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) :
    liTransform (zetaSymm ρ) * starRingEnd ℂ (liTransform ρ) = 1 := by
  dsimp [liTransform, zetaSymm]
  have h_symm_ne : 1 - starRingEnd ℂ ρ ≠ 0 := by
    intro h
    have h1 : (1 : ℂ) = starRingEnd ℂ ρ := sub_eq_zero.mp h
    have h2 : (1 : ℂ) = ρ := by
      simpa using congr_arg (starRingEnd ℂ) h1
    exact hρ1 h2.symm
  have h_conj_sub_ne : starRingEnd ℂ ρ - 1 ≠ 0 := by
    intro h
    have h1 : starRingEnd ℂ ρ = 1 := sub_eq_zero.mp h
    have h2 : ρ = 1 := by
      simpa using congr_arg (starRingEnd ℂ) h1
    exact hρ1 h2
  rw [one_sub_div h_symm_ne, one_sub_div hρ0, map_div₀, map_sub, map_one]
  field_simp [h_symm_ne, h_conj_sub_ne, hρ0]
  ring

-- Terme individuel de la somme de Li d'ordre n : Re(1 - (1 - 1/ρ)^n)
noncomputable def liMomentTerm (n : ℕ) (ρ : ℂ) : ℝ :=
  (1 - (liTransform ρ) ^ n).re

-- THÉORÈME 5 (Positivité terme à terme des moments de Li sur la droite critique) :
-- Si Re(ρ) = 1/2 (et ρ ≠ 0), alors pour TOUT ordre n ∈ ℕ, la contribution spectrale
-- individuelle Re(1 - (1 - 1/ρ)^n) est STRICTEMENT POSITIVE OU NULLE (≥ 0).

theorem liMomentTerm_nonneg_of_critical
    {ρ : ℂ} (hρ : ρ ≠ 0) (h_crit : ρ.re = 1 / 2) (n : ℕ) :
    0 ≤ liMomentTerm n ρ := by
  dsimp [liMomentTerm]
  have h_unit : ‖liTransform ρ‖ = 1 := (norm_liTransform_eq_one_iff hρ).mpr h_crit
  have h_pow_norm : ‖(liTransform ρ) ^ n‖ = 1 := by
    rw [norm_pow, h_unit, one_pow]
  have h_re_le : ((liTransform ρ) ^ n).re ≤ 1 := by
    calc ((liTransform ρ) ^ n).re ≤ ‖(liTransform ρ) ^ n‖ := Complex.re_le_norm _
      _ = 1 := h_pow_norm
  linarith

-- THÉORÈME 6 (Instabilité géométrique d'un zéro hors ligne : explosion exponentielle) :
-- Si un zéro hypothétique ρ quitte la droite critique (Re(ρ) ≠ 1/2), alors parmi la paire
-- symétrique {ρ, 1 - conj(ρ)}, l'un des deux zéros vérifie |w| > 1 : son module |w|^n tend
-- vers +∞ lorsque n → ∞ (violant la borne unitaire).
theorem off_critical_pair_has_gt_one
    {ρ : ℂ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) (h_off : ρ.re ≠ 1 / 2) :
    1 < ‖liTransform ρ‖ ∨ 1 < ‖liTransform (zetaSymm ρ)‖ := by
  rcases lt_trichotomy ρ.re ((1 : ℝ) / 2) with h_lt | h_eq | h_gt
  · left
    exact (norm_liTransform_gt_one_iff hρ0).mpr h_lt
  · exact absurd h_eq h_off
  · right
    have h_symm_ne : zetaSymm ρ ≠ 0 := by
      dsimp [zetaSymm]
      intro h
      have h1 : (1 : ℂ) = starRingEnd ℂ ρ := sub_eq_zero.mp h
      have h2 : (1 : ℂ) = ρ := by
        simpa using congr_arg (starRingEnd ℂ) h1
      exact hρ1 h2.symm
    apply (norm_liTransform_gt_one_iff h_symm_ne).mpr
    dsimp [zetaSymm]
    linarith

-- ============================================================================
-- 3. SOMMES DE LI, DIVERGENCE HORS LIGNE & FERMETURE UNITAIRE DISCRÈTE
-- ============================================================================

/-- Somme finie de Li d'ordre n associée à un ensemble fini Z de zéros non triviaux :
    λ_n(Z) = ∑_{ρ ∈ Z} Re(1 - (1 - 1/ρ)^n). -/
noncomputable def liFiniteSum (Z : Finset ℂ) (n : ℕ) : ℝ :=
  ∑ ρ ∈ Z, liMomentTerm n ρ

-- THÉORÈME 7 (Sens direct du critère de Li : RH ⇒ ∀ n, λ_n(Z) ≥ 0) :
-- Si tout zéro ρ ∈ Z est non nul et situé sur la droite critique Re(ρ) = 1/2,
-- alors la somme spectrale de Li `liFiniteSum Z n` est ≥ 0 pour tout entier n ∈ ℕ.
theorem rh_implies_liFiniteSum_nonneg
    {Z : Finset ℂ}
    (h_crit : ∀ ρ ∈ Z, ρ ≠ 0 ∧ ρ.re = 1 / 2)
    (n : ℕ) :
    0 ≤ liFiniteSum Z n := by
  apply Finset.sum_nonneg
  intro ρ hρ
  rcases h_crit ρ hρ with ⟨hρ0, hρ_re⟩
  exact liMomentTerm_nonneg_of_critical hρ0 hρ_re n

-- THÉORÈME 8 (Conservation du produit des modules par symétrie fonctionnelle) :
-- Pour tout ρ ∉ {0, 1}, le produit |w(1 - conj(ρ))| * |w(ρ)| vaut exactement 1.
theorem liTransform_zetaSymm_norm_mul
    {ρ : ℂ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) :
    ‖liTransform (zetaSymm ρ)‖ * ‖liTransform ρ‖ = 1 := by
  have h := congr_arg norm (liTransform_zetaSymm_duality hρ0 hρ1)
  rw [norm_mul, Complex.norm_conj, norm_one] at h
  exact h

-- THÉORÈME 9 (Divergence exponentielle asymptotique d'une paire hors ligne) :
-- Si ρ ∉ {0, 1} quitte la droite critique (Re(ρ) ≠ 1/2), alors le maximum des puissances
-- max(|w(ρ)|^n, |w(1 - conj(ρ))|^n) diverge vers +∞ lorsque n → ∞.
theorem off_critical_pair_max_pow_tendsto_atTop
    {ρ : ℂ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) (h_off : ρ.re ≠ 1 / 2) :
    Filter.Tendsto
      (fun n : ℕ => max (‖liTransform ρ‖ ^ n) (‖liTransform (zetaSymm ρ)‖ ^ n))
      Filter.atTop
      Filter.atTop := by
  rcases off_critical_pair_has_gt_one hρ0 hρ1 h_off with h1 | h2
  · exact Filter.tendsto_atTop_mono (fun n => le_max_left _ _)
      (tendsto_pow_atTop_atTop_of_one_lt h1)
  · exact Filter.tendsto_atTop_mono (fun n => le_max_right _ _)
      (tendsto_pow_atTop_atTop_of_one_lt h2)

-- Orbite discrète engendrée par la transformation de Li : z_n = w(ρ)^n * z₀
noncomputable def liDiscreteOrbit (ρ : ℂ) (n : ℕ) (z₀ : ℂ) : ℂ :=
  (liTransform ρ) ^ n * z₀

-- THÉORÈME 10 (Caractérisation dynamique de la fermeture unitaire sur le cercle unité) :
-- Soit z₀ ∈ ℂ sur le cercle unité (‖z₀‖ = 1) et ρ ≠ 0.
-- L'orbite discrète `liDiscreteOrbit ρ n z₀` reste confinée sur le cercle unité pour tout n ∈ ℕ
-- SI ET SEULEMENT SI ρ appartient à la droite critique Re(ρ) = 1/2.


theorem liDiscreteOrbit_preserves_unit_circle_iff
    {ρ : ℂ} (hρ : ρ ≠ 0) {z₀ : ℂ} (hz₀ : ‖z₀‖ = 1) :
    (∀ n : ℕ, ‖liDiscreteOrbit ρ n z₀‖ = 1) ↔ ρ.re = 1 / 2 := by
  constructor
  · intro h_orb
    have h1 := h_orb 1
    dsimp [liDiscreteOrbit] at h1
    rw [pow_one, norm_mul, hz₀, mul_one] at h1
    exact (norm_liTransform_eq_one_iff hρ).mp h1
  · intro h_re n
    dsimp [liDiscreteOrbit]
    rw [norm_mul, norm_pow, (norm_liTransform_eq_one_iff hρ).mpr h_re, one_pow, hz₀, mul_one]

-- ============================================================================
-- 4. INVOLUTION UNITAIRE DE MELLIN-WEIL & POSITIVITÉ SUR LA LIGNE CRITIQUE
-- ============================================================================

/-- Involution unitaire de Weil en coordonnées logarithmiques u ∈ ℝ (x = exp u) :
    correspond à Φ̃(x) = x⁻¹ · conj(Φ(x⁻¹)) sur L²(ℝ_{>0}, dx/x). -/
def weilInvolution (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  starRingEnd ℂ (f (-u))

/-- Transformée de Mellin-Laplace centrée sur la droite critique Re(s) = 1/2 :
    M[f](s) = ∫ u : ℝ, f(u) * exp((s - 1/2) * u). -/
noncomputable def centeredMellin (f : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ u : ℝ, f u * Complex.exp ((s - (1 / 2 : ℂ)) * (u : ℂ))

-- LEMME 1 : L'involution de Weil est involutive ((f♯)♯ = f) et préserve la norme ponctuelle.
theorem weilInvolution_involutive (f : ℝ → ℂ) (u : ℝ) :
    weilInvolution (weilInvolution f) u = f u := by
  dsimp [weilInvolution]
  rw [neg_neg, starRingEnd_self_apply]

theorem norm_weilInvolution (f : ℝ → ℂ) (u : ℝ) :
    ‖weilInvolution f u‖ = ‖f (-u)‖ := by
  dsimp [weilInvolution]
  exact Complex.norm_conj (f (-u))

-- LEMME 2 : Identité algébrique entre le décalage critique (s - 1/2) et la symétrie ζ :
--   -(conj(zetaSymm s - 1/2)) = s - 1/2.
lemma centered_zetaSymm_exponent (s : ℂ) :
    -starRingEnd ℂ (zetaSymm s - (1 / 2 : ℂ)) = s - (1 / 2 : ℂ) := by
  dsimp [zetaSymm]
  simp only [map_sub, map_one, map_div₀, map_ofNat, starRingEnd_self_apply]
  ring

-- THÉORÈME 11 (Dualité fondamentale de Mellin-Weil autour de Re(s) = 1/2) :
-- Pour toute fonction test f : ℝ → ℂ et tout paramètre spectral s ∈ ℂ :
--   M[f♯](s) = conj(M[f](1 - conj(s))).

theorem centeredMellin_weilInvolution (f : ℝ → ℂ) (s : ℂ) :
    centeredMellin (weilInvolution f) s = starRingEnd ℂ (centeredMellin f (zetaSymm s)) := by
  dsimp [centeredMellin, weilInvolution]
  have h_subst :
      (∫ u : ℝ, starRingEnd ℂ (f (-u)) * Complex.exp ((s - (1 / 2 : ℂ)) * (u : ℂ))) =
      ∫ u : ℝ, starRingEnd ℂ (f u) * Complex.exp (-(s - (1 / 2 : ℂ)) * (u : ℂ)) := by
    rw [← MeasureTheory.integral_neg_eq_self
      (fun u : ℝ => starRingEnd ℂ (f u) * Complex.exp (-(s - (1 / 2 : ℂ)) * (u : ℂ)))]
    congr 1
    funext u
    simp only [Complex.ofReal_neg, mul_neg, neg_mul, neg_neg]
  rw [h_subst]
  have h_conj_integrand :
      (fun u : ℝ => starRingEnd ℂ (f u) * Complex.exp (-(s - (1 / 2 : ℂ)) * (u : ℂ))) =
      fun u : ℝ => starRingEnd ℂ (f u * Complex.exp ((zetaSymm s - (1 / 2 : ℂ)) * (u : ℂ))) := by
    funext u
    rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]
    have h_exp : -starRingEnd ℂ (zetaSymm s - (1 / 2 : ℂ)) = s - (1 / 2 : ℂ) :=
      centered_zetaSymm_exponent s
    have h_neg : starRingEnd ℂ (zetaSymm s - (1 / 2 : ℂ)) = -(s - (1 / 2 : ℂ)) := by
      linear_combination -h_exp
    rw [h_neg]
  rw [h_conj_integrand]
  exact integral_conj

-- Symbole spectral de la forme hermitienne de Weil W_s(f) = M[f](s) * M[f♯](s)
noncomputable def weilSpectralSymbol (f : ℝ → ℂ) (s : ℂ) : ℂ :=
  centeredMellin f s * centeredMellin (weilInvolution f) s

-- LEMME 3 : Caractérisation de la droite critique par invariance sous `zetaSymm` :
--   1 - conj(s) = s  ⇔  Re(s) = 1/2.

theorem zetaSymm_eq_self_iff (s : ℂ) :
    zetaSymm s = s ↔ s.re = 1 / 2 := by
  dsimp [zetaSymm]
  rw [Complex.ext_iff]
  simp only [Complex.sub_re, Complex.one_re, Complex.conj_re,
             Complex.sub_im, Complex.one_im, Complex.conj_im]
  constructor
  · rintro ⟨h_re, _⟩
    linarith
  · intro h_re
    refine ⟨by linarith, by ring⟩

-- THÉORÈME 12 (Positivité spectrale de Weil sur la droite critique Re(s) = 1/2) :
-- Si s appartient à la droite critique (Re(s) = 1/2), alors pour TOUTE fonction test f,
-- le symbole de Weil W_s(f) = M[f](s) * M[f♯](s) est un nombre réel STRICTEMENT POSITIF OU NUL :
--   W_s(f) = (‖M[f](s)‖ ^ 2 : ℂ),   Re(W_s(f)) = ‖M[f](s)‖ ^ 2 ≥ 0   et   Im(W_s(f)) = 0.

theorem weilSpectralSymbol_critical_line_nonneg
    (f : ℝ → ℂ) {s : ℂ} (h_crit : s.re = 1 / 2) :
    weilSpectralSymbol f s = ((‖centeredMellin f s‖ ^ 2 : ℝ) : ℂ) ∧
      0 ≤ (weilSpectralSymbol f s).re ∧
      (weilSpectralSymbol f s).im = 0 := by
  dsimp [weilSpectralSymbol]
  rw [centeredMellin_weilInvolution, (zetaSymm_eq_self_iff s).mpr h_crit]
  have h_mul : centeredMellin f s * starRingEnd ℂ (centeredMellin f s) =
      ((‖centeredMellin f s‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.ofReal_pow, Complex.normSq_eq_norm_sq]
    norm_cast
  rw [h_mul]
  refine ⟨rfl, ?_, Complex.ofReal_im _⟩
  rw [Complex.ofReal_re]
  exact sq_nonneg _

-- ============================================================================
-- 5. VOIE 2 : Matrices de Redheffer R_N & Déterminant de Mertens det(R_N) = M(N)
-- ============================================================================

/-- Fonction de Mertens M(N) = ∑_{k=1}^N μ(k), somme partielle de la fonction de Möbius. -/
def mertensFunction (N : ℕ) : ℤ :=
  ∑ k ∈ Finset.range N, ArithmeticFunction.moebius (k + 1)

/-- Matrice de Redheffer R_N ∈ M_N(ℤ) :
    R_N(i, j) = 1 si j + 1 = 1 ou (i + 1) ∣ (j + 1), et 0 sinon. -/
def redhefferMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℤ :=
  fun i j => if (j.1 + 1 = 1) ∨ ((i.1 + 1) ∣ (j.1 + 1)) then 1 else 0

/-- Matrice d'incidence divisorielle D_N ∈ M_N(ℤ) :
    D_N(i, j) = 1 si (i + 1) ∣ (j + 1), et 0 sinon (triangulaire supérieure unitaire). -/
def divisorIncidenceMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℤ :=
  fun i j => if (i.1 + 1) ∣ (j.1 + 1) then 1 else 0

/-- Matrice de Möbius M_N ∈ M_N(ℤ) :
    M_N(i, j) = μ((j + 1) / (i + 1)) si (i + 1) ∣ (j + 1), et 0 sinon. -/
def moebiusMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℤ :=
  fun i j =>
    if (i.1 + 1) ∣ (j.1 + 1) then ArithmeticFunction.moebius ((j.1 + 1) / (i.1 + 1)) else 0

-- LEMME 1 : Identité d'inversion de Möbius ∑_{d ∣ m} μ(d) = δ_{m, 1} pour tout m > 0
lemma sum_moebius_divisors_eq_ite {m : ℕ} (hm : 0 < m) :
    (∑ d ∈ m.divisors, ArithmeticFunction.moebius d) = if m = 1 then 1 else 0 := by
  have h1 :
      (∑ d ∈ m.divisors, ArithmeticFunction.moebius d) =
      ∑ x ∈ m.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℤ) * (1 : ℤ) := by
    rw [Nat.sum_divisorsAntidiagonal (fun d _ => (ArithmeticFunction.moebius d : ℤ) * (1 : ℤ))]
    simp
  rw [h1]
  have h2 := ArithmeticFunction.moebius_mul_coe_zeta
  have h3 := DFunLike.congr_fun h2 m
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
             ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply] at h3
  by_cases hm1 : m = 1
  · subst hm1
    simp at h3 ⊢
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hm1)]
    have h4 :
        (∑ x ∈ m.divisorsAntidiagonal, ArithmeticFunction.moebius x.1) =
        ∑ x ∈ m.divisorsAntidiagonal,
          ArithmeticFunction.moebius x.1 * ((if x.2 = 0 then 0 else 1 : ℕ) : ℤ) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hx_mul : x.1 * x.2 = m := (Nat.mem_divisorsAntidiagonal.mp hx).1
      have hx2_ne : x.2 ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hx_mul
        omega
      rw [ite_eq_right_iff.mpr (fun h => absurd h hx2_ne)]
      norm_num
    simp only [mul_one]
    rw [h4, h3, ite_eq_right_iff.mpr (fun h => absurd h hm1)]

-- LEMME 2 : M_N * D_N = 1 (la matrice de Möbius est l'inverse exact de la matrice divisorielle)
theorem moebiusMatrix_mul_divisorIncidence (N : ℕ) :
    moebiusMatrix N * divisorIncidenceMatrix N = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  dsimp [moebiusMatrix, divisorIncidenceMatrix]
  by_cases h_div : (i.1 + 1) ∣ (j.1 + 1)
  · rcases h_div with ⟨q, hq⟩
    have hi_pos : 0 < i.1 + 1 := Nat.succ_pos _
    have hq_pos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hpos
      · simp at hq
      · exact hpos
    have h_rewrite_prod :
        (∑ k : Fin N,
          (if (i.1 + 1) ∣ (k.1 + 1) then ArithmeticFunction.moebius ((k.1 + 1) / (i.1 + 1)) else 0) *
          (if (k.1 + 1) ∣ (j.1 + 1) then (1 : ℤ) else 0)) =
        ∑ k : Fin N,
          if (i.1 + 1) ∣ (k.1 + 1) ∧ (k.1 + 1) ∣ (j.1 + 1) then
            ArithmeticFunction.moebius ((k.1 + 1) / (i.1 + 1))
          else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases h1 : (i.1 + 1) ∣ (k.1 + 1) <;> by_cases h2 : (k.1 + 1) ∣ (j.1 + 1) <;>
        simp [h1, h2]
    have h_bij :
        (∑ k : Fin N,
          (if (i.1 + 1) ∣ (k.1 + 1) then ArithmeticFunction.moebius ((k.1 + 1) / (i.1 + 1)) else 0) *
          (if (k.1 + 1) ∣ (j.1 + 1) then (1 : ℤ) else 0)) =
        ∑ d ∈ q.divisors, ArithmeticFunction.moebius d := by
      rw [h_rewrite_prod, ← Finset.sum_filter]
      refine Finset.sum_bij
        (fun k _ => (k.1 + 1) / (i.1 + 1))
        ?_ ?_ ?_ ?_
      · intro k hk
        rcases (Finset.mem_filter.mp hk).2 with ⟨⟨d, hd⟩, hkj⟩
        have h_quot : (k.1 + 1) / (i.1 + 1) = d := by
          rw [hd, Nat.mul_div_cancel_left d hi_pos]
        rw [h_quot, Nat.mem_divisors]
        refine ⟨?_, ne_of_gt hq_pos⟩
        rw [hq, hd] at hkj
        exact (Nat.mul_dvd_mul_iff_left hi_pos).mp hkj
      · intro k₁ hk₁ k₂ hk₂ h_eq
        rcases (Finset.mem_filter.mp hk₁).2 with ⟨⟨d₁, hd₁⟩, _⟩
        rcases (Finset.mem_filter.mp hk₂).2 with ⟨⟨d₂, hd₂⟩, _⟩
        have h1 : (k₁.1 + 1) / (i.1 + 1) = d₁ := by rw [hd₁, Nat.mul_div_cancel_left d₁ hi_pos]
        have h2 : (k₂.1 + 1) / (i.1 + 1) = d₂ := by rw [hd₂, Nat.mul_div_cancel_left d₂ hi_pos]
        rw [h1, h2] at h_eq
        have hk_eq : k₁.1 + 1 = k₂.1 + 1 := by rw [hd₁, hd₂, h_eq]
        ext
        omega
      · intro d hd
        rcases Nat.mem_divisors.mp hd with ⟨hdq, _⟩
        have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
        have hd_le : d ≤ q := Nat.divisor_le hd
        have h_prod_pos : 1 ≤ (i.1 + 1) * d := by nlinarith
        have h_prod_le : (i.1 + 1) * d ≤ j.1 + 1 := by
          rw [hq]
          exact Nat.mul_le_mul_left _ hd_le
        refine ⟨⟨(i.1 + 1) * d - 1, by omega⟩, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_, ?_⟩
          · have h_sub : (i.1 + 1) * d - 1 + 1 = (i.1 + 1) * d := Nat.sub_add_cancel h_prod_pos
            rw [h_sub]
            exact dvd_mul_right _ _
          · have h_sub : (i.1 + 1) * d - 1 + 1 = (i.1 + 1) * d := Nat.sub_add_cancel h_prod_pos
            rw [h_sub, hq]
            exact Nat.mul_dvd_mul_left _ hdq
        · dsimp
          have h_sub : (i.1 + 1) * d - 1 + 1 = (i.1 + 1) * d := Nat.sub_add_cancel h_prod_pos
          rw [h_sub, Nat.mul_div_cancel_left d hi_pos]
      · intro _ _
        rfl
    rw [h_bij, sum_moebius_divisors_eq_ite hq_pos]
    have h_iff : q = 1 ↔ i = j := by
      constructor
      · intro hq1
        subst hq1
        rw [mul_one] at hq
        ext
        omega
      · intro hij
        subst hij
        have h_mul : (i.1 + 1) * 1 = (i.1 + 1) * q := by simpa using hq
        exact (Nat.mul_left_cancel hi_pos h_mul).symm
    by_cases hq1 : q = 1
    · simp [hq1, h_iff.mp hq1]
    · simp [hq1, mt h_iff.mpr hq1]
  · have h_ne : i ≠ j := by
      intro hij
      subst hij
      exact h_div (dvd_refl _)
    rw [ite_eq_right_iff.mpr (fun h => absurd h h_ne)]
    apply Finset.sum_eq_zero
    intro k _
    by_cases h1 : (i.1 + 1) ∣ (k.1 + 1)
    · have h2 : ¬ ((k.1 + 1) ∣ (j.1 + 1)) := fun hkj => h_div (dvd_trans h1 hkj)
      simp [h1, h2]
    · simp [h1]

-- LEMME 3 : det(D_N) = 1 et det(M_N) = 1
theorem divisorIncidenceMatrix_det (N : ℕ) :
    (divisorIncidenceMatrix N).det = 1 := by
  have h_tri : (divisorIncidenceMatrix N).BlockTriangular id := by
    intro i j hij
    dsimp [divisorIncidenceMatrix]
    refine ite_eq_right_iff.mpr (fun h_div => ?_)
    have h_le : i.1 + 1 ≤ j.1 + 1 := Nat.le_of_dvd (Nat.succ_pos _) h_div
    exact absurd h_le (not_le_of_gt (Nat.succ_lt_succ hij))
  rw [Matrix.det_of_isUpperTriangular h_tri]
  apply Finset.prod_eq_one
  intro i _
  simp [divisorIncidenceMatrix]

theorem moebiusMatrix_det (N : ℕ) :
    (moebiusMatrix N).det = 1 := by
  have h := congr_arg Matrix.det (moebiusMatrix_mul_divisorIncidence N)
  rw [Matrix.det_mul, divisorIncidenceMatrix_det N, mul_one, Matrix.det_one] at h
  exact h

-- THÉORÈME 13 (Théorème de Redheffer, 1977 : det(R_{M+1}) = M(M + 1) = ∑_{k=1}^{M+1} μ(k)) :
-- Pour tout ordre N = M + 1 ≥ 1, le déterminant de la matrice de Redheffer R_N est
-- exactement égal à la fonction de Mertens M(N).
theorem redhefferMatrix_det_eq_mertens (M : ℕ) :
    (redhefferMatrix (M + 1)).det = mertensFunction (M + 1) := by
  have h_det_eq :
      (redhefferMatrix (M + 1)).det =
      (moebiusMatrix (M + 1) * redhefferMatrix (M + 1)).det := by
    rw [Matrix.det_mul, moebiusMatrix_det (M + 1), one_mul]
  rw [h_det_eq]
  have h_col_ne_zero : ∀ (i j : Fin (M + 1)), j.1 ≠ 0 →
      (moebiusMatrix (M + 1) * redhefferMatrix (M + 1)) i j = if i = j then 1 else 0 := by
    intro i j hj
    have h_col_eq : ∀ k : Fin (M + 1),
        redhefferMatrix (M + 1) k j = divisorIncidenceMatrix (M + 1) k j := by
      intro k
      dsimp [redhefferMatrix, divisorIncidenceMatrix]
      simp [hj]
    have h_entry :
        (moebiusMatrix (M + 1) * redhefferMatrix (M + 1)) i j =
        (moebiusMatrix (M + 1) * divisorIncidenceMatrix (M + 1)) i j := by
      simp only [Matrix.mul_apply, h_col_eq]
    rw [h_entry, moebiusMatrix_mul_divisorIncidence (M + 1), Matrix.one_apply]
  have h_upper_T :
      (Matrix.transpose (moebiusMatrix (M + 1) * redhefferMatrix (M + 1))).BlockTriangular id := by
    intro i j hij
    rw [Matrix.transpose_apply]
    have hij' : j.1 < i.1 := hij
    have hi_ne : i.1 ≠ 0 := by omega
    have h_ne : j ≠ i := Fin.ne_of_lt hij'
    rw [h_col_ne_zero j i hi_ne]
    exact ite_eq_right_iff.mpr (fun h => absurd h h_ne)
  rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular h_upper_T, Fin.prod_univ_succ]
  have h_tail :
      (∏ i : Fin M,
        Matrix.transpose (moebiusMatrix (M + 1) * redhefferMatrix (M + 1)) i.succ i.succ) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    rw [Matrix.transpose_apply, h_col_ne_zero i.succ i.succ (Nat.succ_ne_zero _)]
    exact ite_eq_left_iff.mpr (fun h => absurd rfl h)
  rw [h_tail, mul_one, Matrix.transpose_apply, Matrix.mul_apply]
  dsimp [moebiusMatrix, redhefferMatrix, mertensFunction]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  simp

-- COROLLAIRE CONCRET : Valeur exacte det(R_3) = M(3) = μ(1) + μ(2) + μ(3) = -1
theorem redhefferMatrix_det_three :
    (redhefferMatrix 3).det = -1 := by
  rw [redhefferMatrix_det_eq_mertens 2]
  dsimp [mertensFunction]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.reduceAdd, ArithmeticFunction.moebius_apply_one,
             ArithmeticFunction.moebius_apply_prime Nat.prime_two,
             ArithmeticFunction.moebius_apply_prime Nat.prime_three]
  norm_num

-- ============================================================================
-- 6. DILATATION UNITAIRE DE BERRY-CONNES & GÉNÉRATEUR H = -i(x ∂_x + 1/2)
-- ============================================================================

/-- Opérateur de dilatation critique de Berry-Connes sur ℝ_{>0} :
    (U_λ f)(x) = λ^(1/2) · f(λ · x)  pour λ > 0. -/
noncomputable def berryConnesDilation (lam : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (Real.rpow lam ((1 : ℝ) / 2) : ℂ) * f (lam * x)

-- LEMME 1 : Structure de groupe multiplicatif : U_1 = Id et U_{λ₁} ∘ U_{λ₂} = U_{λ₁·λ₂}
theorem berryConnesDilation_one (f : ℝ → ℂ) (x : ℝ) :
    berryConnesDilation 1 f x = f x := by
  dsimp [berryConnesDilation]
  rw [Real.one_rpow, Complex.ofReal_one, one_mul, one_mul]

theorem berryConnesDilation_mul
    {lam₁ lam₂ : ℝ} (h1 : 0 ≤ lam₁) (h2 : 0 ≤ lam₂) (f : ℝ → ℂ) (x : ℝ) :
    berryConnesDilation lam₁ (berryConnesDilation lam₂ f) x =
    berryConnesDilation (lam₁ * lam₂) f x := by
  dsimp [berryConnesDilation]
  rw [Real.mul_rpow h1 h2, Complex.ofReal_mul]
  have h_arg : lam₂ * (lam₁ * x) = lam₁ * lam₂ * x := by ring
  rw [h_arg]
  ring

-- THÉORÈME 14 (Isométrie L²(ℝ_{>0}) de la dilatation critique de Berry-Connes) :
-- Pour tout facteur d'échelle λ > 0 et toute fonction f : ℝ → ℂ, la norme L² sur (0, +∞)
-- est exactement préservée : ∫ x in Ioi 0, ‖(U_λ f)(x)‖² = ∫ x in Ioi 0, ‖f(x)‖².
theorem berryConnesDilation_isometry_sq
    {lam : ℝ} (hlam : 0 < lam) (f : ℝ → ℂ) :
    (∫ x in Set.Ioi (0 : ℝ), ‖berryConnesDilation lam f x‖ ^ 2) =
    ∫ x in Set.Ioi (0 : ℝ), ‖f x‖ ^ 2 := by
  have h_pointwise :
      ∀ x : ℝ, ‖berryConnesDilation lam f x‖ ^ 2 = lam * ‖f (lam * x)‖ ^ 2 := by
    intro x
    dsimp [berryConnesDilation]
    rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hlam) _),
        mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hlam)]
    norm_num
  simp_rw [h_pointwise, MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_comp_mul_left_Ioi (fun x => ‖f x‖ ^ 2) (0 : ℝ) hlam,
      mul_zero, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hlam), one_mul]

-- THÉORÈME 15 (Unicité de l'exposant critique α = 1/2 pour l'unitarité) :
-- Si une dilatation généralisée (V_{λ, α} f)(x) = λ^α · f(λ x) préserve une énergie L²
-- non nulle E = ∫₀^∞ ‖f(x)‖² dx > 0 pour un facteur λ > 0 (λ ≠ 1), alors α = 1/2.
theorem berryConnes_critical_exponent_unique
    {lam α E : ℝ} (hlam : 0 < lam) (hlam_ne : lam ≠ 1) (hE : 0 < E)
    (h_unit : (lam ^ α) ^ 2 * lam⁻¹ * E = E) :
    α = 1 / 2 := by
  have h_fac : (lam ^ α) ^ 2 * lam⁻¹ = 1 := by
    nlinarith
  have h_pow : lam ^ (2 * α - 1) = 1 := by
    calc lam ^ (2 * α - 1)
        = lam ^ (2 * α) / lam ^ (1 : ℝ) := Real.rpow_sub hlam _ _
      _ = lam ^ (α * 2) * lam⁻¹ := by
            rw [Real.rpow_one, div_eq_mul_inv, mul_comm 2 α]
      _ = (lam ^ α) ^ 2 * lam⁻¹ := by
            rw [Real.rpow_mul (le_of_lt hlam), Real.rpow_two]
      _ = 1 := h_fac
  have h_log := congr_arg Real.log h_pow
  rw [Real.log_rpow hlam, Real.log_one] at h_log
  have h_log_ne : Real.log lam ≠ 0 :=
    (Real.log_ne_zero).mpr ⟨ne_of_gt hlam, hlam_ne, by linarith⟩
  have h_exp_zero : 2 * α - 1 = 0 :=
    (mul_eq_zero.mp h_log).resolve_right h_log_ne
  linarith

-- Générateur différentiel symétrisé de Berry-Connes : D_BC f(x) = x · f'(x) + (1/2) · f(x)
-- (correspondant à i · H où H = -i(x ∂_x + 1/2)).
noncomputable def berryConnesGen (f f' : ℝ → ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) * f' x + ((1 / 2 : ℝ) : ℂ) * f x

-- THÉORÈME 16 (Identité d'intégration par parties / Anti-symétrie formelle de D_BC) :
-- Grâce au terme critique +1/2, la dérivée du flux de bord B(x) = x · conj(f(x)) · g(x)
-- vérifie exactement :
--   d/dx [ x · conj(f(x)) · g(x) ] = conj(D_BC f(x)) · g(x) + conj(f(x)) · D_BC g(x).
theorem berryConnesGen_skew_symmetry_deriv
    {f f' g g' : ℝ → ℂ} {x : ℝ}
    (hf : HasDerivAt f (f' x) x)
    (hg : HasDerivAt g (g' x) x) :
    HasDerivAt (fun t : ℝ => (t : ℂ) * starRingEnd ℂ (f t) * g t)
      (starRingEnd ℂ (berryConnesGen f f' x) * g x +
       starRingEnd ℂ (f x) * berryConnesGen g g' x) x := by
  have hx_deriv : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have hf_conj : HasDerivAt (fun t : ℝ => starRingEnd ℂ (f t)) (starRingEnd ℂ (f' x)) x :=
    hf.star
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * starRingEnd ℂ (f t))
      (1 * starRingEnd ℂ (f x) + (x : ℂ) * starRingEnd ℂ (f' x)) x :=
    hx_deriv.mul hf_conj
  have h2 := h1.mul hg
  convert h2 using 1
  dsimp [berryConnesGen]
  simp only [map_add, map_mul, Complex.conj_ofReal]
  push_cast
  ring

-- ============================================================================
-- 7. SYNTHÈSE : La Droite Critique Re(s) = 1/2 comme Fermeture Cohérente
-- ============================================================================

/-- Définition unifiée d'une FERMETURE CRITIQUE pour un paramètre spectral s ∈ ℂ
    (incarnation spectrale de la Loi inter-régimes des fermetures :
     1. Stationnarité sous symétrie fonctionnelle : zetaSymm s = s,
     2. Stabilité unitaire de Li : ‖1 - 1/s‖ = 1,
     3. Saturation critique de la partie réelle : Re(s) = 1/2). -/
structure IsCriticalLineClosure (s : ℂ) : Prop where
  functional_stationary : zetaSymm s = s
  unitary_stable : ‖liTransform s‖ = 1
  critical_saturated : s.re = 1 / 2

-- THÉORÈME 17 (Équivalence triangulaire de la Fermeture Critique pour tout s ≠ 0) :
-- Pour tout s ≠ 0, les trois piliers (Stationnarité fonctionnelle, Stabilité unitaire
-- de Li et Saturation critique Re(s) = 1/2) sont strictement équivalents entre eux.
theorem criticalLineClosure_tfae {s : ℂ} (hs : s ≠ 0) :
    List.TFAE [
      IsCriticalLineClosure s,
      zetaSymm s = s,
      ‖liTransform s‖ = 1,
      s.re = 1 / 2
    ] := by
  tfae_have 1 → 2 := fun h => h.functional_stationary
  tfae_have 2 → 4 := (zetaSymm_eq_self_iff s).mp
  tfae_have 4 → 3 := (norm_liTransform_eq_one_iff hs).mpr
  tfae_have 3 → 4 := (norm_liTransform_eq_one_iff hs).mp
  tfae_have 4 → 1 := fun h_re =>
    { functional_stationary := (zetaSymm_eq_self_iff s).mpr h_re
      unitary_stable := (norm_liTransform_eq_one_iff hs).mpr h_re
      critical_saturated := h_re }
  tfae_finish

-- THÉORÈME 18 (Sélection unique de la fermeture critique par confinement unitaire) :
-- Si un zéro non trivial ρ ≠ 0 engendre une orbite discrète de Li bornée sur le cercle unité
-- (∀ n ∈ ℕ, ‖liDiscreteOrbit ρ n 1‖ = 1), alors ρ réalise l'unique fermeture critique
-- `IsCriticalLineClosure ρ`.
theorem criticalLineClosure_of_unit_orbit
    {ρ : ℂ} (hρ : ρ ≠ 0)
    (h_orb : ∀ n : ℕ, ‖liDiscreteOrbit ρ n 1‖ = 1) :
    IsCriticalLineClosure ρ := by
  have h_re : ρ.re = 1 / 2 :=
    (liDiscreteOrbit_preserves_unit_circle_iff hρ norm_one).mp h_orb
  exact {
    functional_stationary := (zetaSymm_eq_self_iff ρ).mpr h_re
    unitary_stable := (norm_liTransform_eq_one_iff hρ).mpr h_re
    critical_saturated := h_re
  }

-- ============================================================================
-- 8. CONVOLUTION HERMITIENNE DE WEIL (f * f♯) & FACTORISATION DE MELLIN
-- ============================================================================

/-- Produit de convolution additif sur ℝ (correspondant à la convolution multiplicative
    (Φ₁ ⋆ Φ₂)(x) = ∫₀^∞ Φ₁(y) Φ₂(x/y) dy/y en coordonnées logarithmiques x = exp u) :
    (f * g)(u) = ∫ v : ℝ, f(v) · g(u - v). -/
noncomputable def weilConv (f g : ℝ → ℂ) (u : ℝ) : ℂ :=
  ∫ v : ℝ, f v * g (u - v)

/-- Noyau d'autocorrélation hermitien de Weil : K_f(u) = (f * f♯)(u). -/
noncomputable def weilKernel (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  weilConv f (weilInvolution f) u

-- LEMME 1 : Symétrie hermitienne ponctuelle de l'intégrande de (f * f♯)♯(u)
lemma weilKernel_integrand_symm (f : ℝ → ℂ) (u v : ℝ) :
    starRingEnd ℂ (f v * weilInvolution f (-u - v)) =
    f (u + v) * weilInvolution f (u - (u + v)) := by
  dsimp [weilInvolution]
  rw [map_mul, starRingEnd_self_apply]
  have h1 : -(-u - v) = u + v := by ring
  have h2 : u - (u + v) = -v := by ring
  rw [h1, h2]; ring_nf

-- THÉORÈME 19 (Invariance hermitienne exacte du noyau de Weil : (f * f♯)♯(u) = (f * f♯)(u)) :
-- Le noyau d'autocorrélation K_f = f * f♯ est un point fixe de l'involution unitaire de Weil.
theorem weilKernel_self_adjoint (f : ℝ → ℂ) (u : ℝ) :
    weilInvolution (weilKernel f) u = weilKernel f u := by
  dsimp [weilInvolution, weilKernel, weilConv]
  rw [← integral_conj]
  have h_eq_integrand :
      (fun v : ℝ => starRingEnd ℂ (f v * weilInvolution f (-u - v))) =
      fun v : ℝ => f (u + v) * weilInvolution f (u - (u + v)) := by
    funext v
    exact weilKernel_integrand_symm f u v
  change (∫ v : ℝ, starRingEnd ℂ (f v * weilInvolution f (-u - v))) =
    ∫ v : ℝ, f v * weilInvolution f (u - v)
  rw [h_eq_integrand]
  simpa [add_comm u] using
    (MeasureTheory.integral_add_right_eq_self
      (fun v : ℝ => f v * weilInvolution f (u - v)) u)

-- THÉORÈME 20 (Théorème de factorisation de Mellin-Fubini : M[f * g](s) = M[f](s) · M[g](s)) :
-- Sous intégrabilité jointe de (u, v) ↦ f(v) · g(u - v) · exp((s - 1/2) · u) sur ℝ × ℝ,
-- la transformée de Mellin centrée d'une convolution se factorise exactement en produit.
theorem centeredMellin_weilConv
    (f g : ℝ → ℂ) (s : ℂ)
    (h_int : MeasureTheory.Integrable
      (fun p : ℝ × ℝ => f p.2 * g (p.1 - p.2) * Complex.exp ((s - (1 / 2 : ℂ)) * (p.1 : ℂ)))
      (MeasureTheory.volume.prod MeasureTheory.volume)) :
    centeredMellin (weilConv f g) s = centeredMellin f s * centeredMellin g s := by
  dsimp [centeredMellin, weilConv]
  have h_pull :
      (∫ u : ℝ, (∫ v : ℝ, f v * g (u - v)) * Complex.exp ((s - (1 / 2 : ℂ)) * (u : ℂ))) =
      ∫ u : ℝ, ∫ v : ℝ, f v * g (u - v) * Complex.exp ((s - (1 / 2 : ℂ)) * (u : ℂ)) := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards with u
    rw [← MeasureTheory.integral_mul_const]
  rw [h_pull, MeasureTheory.integral_integral_swap h_int]
  have h_inner :
      ∀ v : ℝ,
        (∫ u : ℝ, f v * g (u - v) * Complex.exp ((s - (1 / 2 : ℂ)) * (u : ℂ))) =
        (f v * Complex.exp ((s - (1 / 2 : ℂ)) * (v : ℂ))) *
        ∫ w : ℝ, g w * Complex.exp ((s - (1 / 2 : ℂ)) * (w : ℂ)) := by
    intro v
    have h_shift :
        (∫ u : ℝ, f v * g (u - v) * Complex.exp ((s - (1 / 2 : ℂ)) * (u : ℂ))) =
        ∫ w : ℝ, (f v * Complex.exp ((s - (1 / 2 : ℂ)) * (v : ℂ))) *
          (g w * Complex.exp ((s - (1 / 2 : ℂ)) * (w : ℂ))) := by
      rw [← MeasureTheory.integral_sub_right_eq_self
        (fun w : ℝ => (f v * Complex.exp ((s - (1 / 2 : ℂ)) * (v : ℂ))) *
          (g w * Complex.exp ((s - (1 / 2 : ℂ)) * (w : ℂ)))) v]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with u
      have h_exp :
          Complex.exp ((s - (1 / 2 : ℂ)) * (u : ℂ)) =
          Complex.exp ((s - (1 / 2 : ℂ)) * (v : ℂ)) *
          Complex.exp ((s - (1 / 2 : ℂ)) * ((u - v : ℝ) : ℂ)) := by
        rw [← Complex.exp_add, ← mul_add]
        congr 2
        push_cast
        ring
      rw [h_exp]
      ring
    rw [h_shift, MeasureTheory.integral_const_mul]
  simp_rw [h_inner, MeasureTheory.integral_mul_const]

-- THÉORÈME 21 (Positivité spectrale complète de Weil sur la droite critique Re(s) = 1/2) :
-- Pour toute fonction test f vérifiant la condition de Fubini sur f * f♯,
-- la transformée de Mellin centrée du noyau hermitien K_f = f * f♯ en tout point s
-- de la droite critique Re(s) = 1/2 est un réel STRICTEMENT POSITIF OU NUL égal à ‖M[f](s)‖² :
--   M[f * f♯](s) = ‖M[f](s)‖² ≥ 0.
theorem centeredMellin_weilKernel_critical_nonneg
    (f : ℝ → ℂ) {s : ℂ} (h_crit : s.re = 1 / 2)
    (h_int : MeasureTheory.Integrable
      (fun p : ℝ × ℝ =>
        f p.2 * weilInvolution f (p.1 - p.2) * Complex.exp ((s - (1 / 2 : ℂ)) * (p.1 : ℂ)))
      (MeasureTheory.volume.prod MeasureTheory.volume)) :
    centeredMellin (weilKernel f) s = ((‖centeredMellin f s‖ ^ 2 : ℝ) : ℂ) ∧
      0 ≤ (centeredMellin (weilKernel f) s).re ∧
      (centeredMellin (weilKernel f) s).im = 0 := by
  have h_fac : centeredMellin (weilKernel f) s = weilSpectralSymbol f s := by
    dsimp [weilKernel, weilSpectralSymbol]
    exact centeredMellin_weilConv f (weilInvolution f) s h_int
  rw [h_fac]
  exact weilSpectralSymbol_critical_line_nonneg f h_crit



-- ============================================================================
-- 9. RÉCIPROQUE CONSTRUCTIVE DU CRITÈRE DE LI (DIVERGENCE NÉGATIVE HORS LIGNE)
-- ============================================================================

-- LEMME 1 : Invariance des moments de Li par conjugaison complexe : λ_n(conj(ρ)) = λ_n(ρ)
theorem liMomentTerm_conj (n : ℕ) (ρ : ℂ) :
    liMomentTerm n (starRingEnd ℂ ρ) = liMomentTerm n ρ := by
  dsimp [liMomentTerm, liTransform]
  have h_conj : (1 - 1 / starRingEnd ℂ ρ) ^ n = starRingEnd ℂ ((1 - 1 / ρ) ^ n) := by
    simp only [map_pow, map_sub, map_div₀, map_one]
  rw [h_conj]
  simp only [Complex.conj_re]

-- LEMME 2 : Identités algébriques de Tchebychev pour u, u², u³, u⁴ sur le cercle unité ‖u‖ = 1
lemma unit_circle_pow_re_identities {u : ℂ} (hu : ‖u‖ = 1) :
    (u ^ 2).re = 2 * u.re ^ 2 - 1 ∧
    (u ^ 3).re = 4 * u.re ^ 3 - 3 * u.re ∧
    (u ^ 4).re = 8 * u.re ^ 4 - 8 * u.re ^ 2 + 1 := by
  have h_ns : u.re ^ 2 + u.im ^ 2 = 1 := by
    have h1 : Complex.normSq u = 1 := by
      rw [Complex.normSq_eq_norm_sq, hu, one_pow]
    rw [Complex.normSq_apply] at h1
    linarith
  have h2_re : (u ^ 2).re = 2 * u.re ^ 2 - 1 := by
    rw [sq, Complex.mul_re]
    linarith
  have h2_im : (u ^ 2).im = 2 * u.re * u.im := by
    rw [sq, Complex.mul_im]
    ring
  have h3_re : (u ^ 3).re = 4 * u.re ^ 3 - 3 * u.re := by
    have h_pow3 : u ^ 3 = u * u ^ 2 := by ring
    rw [h_pow3, Complex.mul_re, h2_re, h2_im]
    have him : u.im ^ 2 = 1 - u.re ^ 2 := by linarith
    calc u.re * (2 * u.re ^ 2 - 1) - u.im * (2 * u.re * u.im)
        = 2 * u.re ^ 3 - u.re - 2 * u.re * (u.im ^ 2) := by ring
      _ = 2 * u.re ^ 3 - u.re - 2 * u.re * (1 - u.re ^ 2) := by rw [him]
      _ = 4 * u.re ^ 3 - 3 * u.re := by ring
  have h4_re : (u ^ 4).re = 8 * u.re ^ 4 - 8 * u.re ^ 2 + 1 := by
    have h_pow4 : u ^ 4 = (u ^ 2) ^ 2 := by ring
    rw [h_pow4, sq, Complex.mul_re]
    have h2_norm : ‖u ^ 2‖ = 1 := by rw [norm_pow, hu, one_pow]
    have h2_ns : (u ^ 2).re ^ 2 + (u ^ 2).im ^ 2 = 1 := by
      have h1 : Complex.normSq (u ^ 2) = 1 := by
        rw [Complex.normSq_eq_norm_sq, h2_norm, one_pow]
      rw [Complex.normSq_apply] at h1
      linarith
    rw [h2_re] at h2_ns ⊢
    nlinarith
  exact ⟨h2_re, h3_re, h4_re⟩

-- LEMME 3 (Non-annulation constructive de phase sur le cercle unité) :
-- Pour tout u ∈ ℂ de module 1, au moins l'une des puissances u, u², u³, u⁴ vérifie Re(u^k) ≥ 1/4.
theorem unit_circle_exists_pow_re_ge_quarter {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ k ∈ ({1, 2, 3, 4} : Finset ℕ), (1 : ℝ) / 4 ≤ (u ^ k).re := by
  rcases unit_circle_pow_re_identities hu with ⟨h2, h3, h4⟩
  set c := u.re
  by_cases hc_ge : (1 : ℝ) / 4 ≤ c
  · exact ⟨1, by simp, by simpa using hc_ge⟩
  push Not at hc_ge
  by_cases hc_le1 : c ≤ -(4 : ℝ) / 5
  · refine ⟨2, by simp, ?_⟩
    rw [h2]
    nlinarith
  push Not at hc_le1
  by_cases hc_le2 : c ≤ -(1 : ℝ) / 5
  · refine ⟨3, by simp, ?_⟩
    rw [h3]
    have h_fac : 0 ≤ (5 * c + 4) * (100 * c ^ 2 - 80 * c - 11) := by nlinarith
    linarith
  push Not at hc_le2
  refine ⟨4, by simp, ?_⟩
  rw [h4]
  have hc_sq : c ^ 2 ≤ 1 / 16 := by nlinarith
  nlinarith

-- THÉORÈME 22 (Divergence supérieure de Re(w^n) pour tout |w| > 1) :
-- Si ‖w‖ > 1, alors pour tout seuil B > 0 et tout rang N, il existe n ≥ N tel que Re(w^n) ≥ B.
theorem exists_pow_re_ge_of_one_lt_norm
    {w : ℂ} (hw : 1 < ‖w‖) (B : ℝ) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ B ≤ (w ^ n).re := by
  have hw_pos : 0 < ‖w‖ := lt_trans zero_lt_one hw
  set u : ℂ := w / (‖w‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hw_pos),
        div_self (ne_of_gt hw_pos)]
  have hw_eq : w = (‖w‖ : ℂ) * u := by
    dsimp [u]
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hw_pos))]
  have h_tendsto : Filter.Tendsto (fun m : ℕ => ((1 : ℝ) / 4) * ‖w‖ ^ m)
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop_atTop_of_one_lt hw)
  have h_ev : ∀ᶠ m : ℕ in Filter.atTop, B ≤ ((1 : ℝ) / 4) * ‖w‖ ^ m :=
    h_tendsto.eventually (Filter.eventually_ge_atTop B)
  rw [Filter.eventually_atTop] at h_ev
  obtain ⟨M, hM⟩ := h_ev
  let m := max M (N + 1)
  have hum_norm : ‖u ^ m‖ = 1 := by rw [norm_pow, hu_norm, one_pow]
  obtain ⟨k, hk_mem, hk_re⟩ := unit_circle_exists_pow_re_ge_quarter hum_norm
  have hk_pos : 1 ≤ k := by fin_cases hk_mem <;> norm_num
  have hm_ge_N : N + 1 ≤ m := le_max_right M (N + 1)
  have h_w_pow : w ^ (m * k) = ((‖w‖ ^ (m * k) : ℝ) : ℂ) * ((u ^ m) ^ k) := by
    rw [congrArg (· ^ (m * k)) hw_eq, mul_pow, ← Complex.ofReal_pow, pow_mul, pow_mul u m k]
  have h_pow_split : (w ^ (m * k)).re = ‖w‖ ^ (m * k) * ((u ^ m) ^ k).re := by
    rw [h_w_pow, Complex.re_ofReal_mul]
  have h_pow_mono : ‖w‖ ^ m ≤ ‖w‖ ^ (m * k) :=
    pow_le_pow_right₀ (le_of_lt hw) (Nat.le_mul_of_pos_right m hk_pos)
  refine ⟨m * k, by nlinarith, ?_⟩
  rw [h_pow_split]
  calc B ≤ ((1 : ℝ) / 4) * ‖w‖ ^ m := hM m (le_max_left M (N + 1))
    _ ≤ ((1 : ℝ) / 4) * ‖w‖ ^ (m * k) := by nlinarith
    _ = ‖w‖ ^ (m * k) * ((1 : ℝ) / 4) := by ring
    _ ≤ ‖w‖ ^ (m * k) * ((u ^ m) ^ k).re :=
        mul_le_mul_of_nonneg_left hk_re (pow_nonneg (le_of_lt hw_pos) _)

-- THÉORÈME 23 (Réciproque constructive sur toute paire symétrique hors ligne) :
-- Pour toute paire symétrique {ρ, 1 - conj(ρ)} avec ρ ∉ {0, 1} et Re(ρ) ≠ 1/2,
-- la contribution de la paire λ_n({ρ, 1 - conj(ρ)}) = liMomentTerm n ρ + liMomentTerm n (zetaSymm ρ)
-- plonge au-dessous de -B (en particulier < 0) pour une infinité d'entiers n.
theorem off_critical_pair_liSum_lt_of_large
    {ρ : ℂ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) (h_off : ρ.re ≠ 1 / 2)
    (B : ℝ) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ liMomentTerm n ρ + liMomentTerm n (zetaSymm ρ) ≤ -B := by
  rcases off_critical_pair_has_gt_one hρ0 hρ1 h_off with h_gt | h_gt_symm
  · obtain ⟨n, hnN, hnB⟩ := exists_pow_re_ge_of_one_lt_norm h_gt (B + 3) N
    refine ⟨n, hnN, ?_⟩
    have h_symm_lt : ‖liTransform (zetaSymm ρ)‖ < 1 := by
      have h_mul := liTransform_zetaSymm_norm_mul hρ0 hρ1
      have h_pos : 0 < ‖liTransform ρ‖ := lt_trans zero_lt_one h_gt
      nlinarith [norm_nonneg (liTransform (zetaSymm ρ))]
    have h_symm_bound : liMomentTerm n (zetaSymm ρ) ≤ 2 := by
      dsimp [liMomentTerm]
      have h1 : -‖(liTransform (zetaSymm ρ)) ^ n‖ ≤ ((liTransform (zetaSymm ρ)) ^ n).re :=
        neg_le_of_abs_le (Complex.abs_re_le_norm _)
      have h2 : ‖(liTransform (zetaSymm ρ)) ^ n‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (le_of_lt h_symm_lt)
      linarith
    have h_symm_unfold : 1 - ((liTransform (zetaSymm ρ)) ^ n).re ≤ 2 := h_symm_bound
    dsimp [liMomentTerm]
    linarith
  · obtain ⟨n, hnN, hnB⟩ := exists_pow_re_ge_of_one_lt_norm h_gt_symm (B + 3) N
    refine ⟨n, hnN, ?_⟩
    have h_lt : ‖liTransform ρ‖ < 1 := by
      have h_mul := liTransform_zetaSymm_norm_mul hρ0 hρ1
      have h_pos : 0 < ‖liTransform (zetaSymm ρ)‖ := lt_trans zero_lt_one h_gt_symm
      nlinarith [norm_nonneg (liTransform ρ)]
    have h_bound : liMomentTerm n ρ ≤ 2 := by
      dsimp [liMomentTerm]
      have h1 : -‖(liTransform ρ) ^ n‖ ≤ ((liTransform ρ) ^ n).re :=
        neg_le_of_abs_le (Complex.abs_re_le_norm _)
      have h2 : ‖(liTransform ρ) ^ n‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (le_of_lt h_lt)
      linarith
    have h_unfold : 1 - ((liTransform ρ) ^ n).re ≤ 2 := h_bound
    dsimp [liMomentTerm]
    linarith

-- ============================================================================
-- 10. PONT UNITAIRE EXP/LOG : ENTRELACEMENT BERRY-CONNES ↔ MELLIN-WEIL
-- ============================================================================

/-- Isomorphisme unitaire de Mellin-Lie entre L²(ℝ, du) et L²(ℝ_{>0}, dx) :
    (J f)(x) = x^(-1/2) · f(log x)  pour x > 0. -/
noncomputable def logUnitaryLift (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (Real.rpow x (-(1 : ℝ) / 2) : ℂ) * f (Real.log x)

/-- Opérateur de translation logarithmique sur ℝ : (T_a f)(u) = f(u + a). -/
def logShift (a : ℝ) (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  f (u + a)

/-- Involution multiplicative de Weil sur ℝ_{>0} : Φ̃(x) = x⁻¹ · conj(Φ(x⁻¹)). -/
noncomputable def multWeilInvolution (Phi : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((x⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (Phi x⁻¹)

-- THÉORÈME 24 (Entrelacement exact : la dilatation de Berry-Connes est une translation en log) :
-- Pour tout λ > 0 et x > 0 : U_λ (J f) (x) = J (T_{log λ} f) (x).
theorem berryConnesDilation_intertwines_logShift
    {lam x : ℝ} (hlam : 0 < lam) (hx : 0 < x) (f : ℝ → ℂ) :
    berryConnesDilation lam (logUnitaryLift f) x =
    logUnitaryLift (logShift (Real.log lam) f) x := by
  dsimp [berryConnesDilation, logUnitaryLift, logShift]
  have h_log_mul : Real.log (lam * x) = Real.log x + Real.log lam := by
    rw [Real.log_mul (ne_of_gt hlam) (ne_of_gt hx), add_comm]
  rw [h_log_mul, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  rw [Real.mul_rpow (le_of_lt hlam) (le_of_lt hx)]
  have h_exp : lam ^ ((1 : ℝ) / 2) * lam ^ (-(1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hlam]
    norm_num
  change lam ^ ((1 : ℝ) / 2) * (lam ^ (-(1 : ℝ) / 2) * x ^ (-(1 : ℝ) / 2)) =
    x ^ (-(1 : ℝ) / 2)
  calc lam ^ ((1 : ℝ) / 2) * (lam ^ (-(1 : ℝ) / 2) * x ^ (-(1 : ℝ) / 2))
      = (lam ^ ((1 : ℝ) / 2) * lam ^ (-(1 : ℝ) / 2)) * x ^ (-(1 : ℝ) / 2) := by ring
    _ = x ^ (-(1 : ℝ) / 2) := by rw [h_exp, one_mul]

-- THÉORÈME 25 (Conjugaison exacte des involutions de Weil additive et multiplicative) :
-- Pour tout x > 0 : multWeilInvolution (J f) (x) = J (weilInvolution f) (x).
theorem multWeilInvolution_intertwines_weilInvolution
    {x : ℝ} (hx : 0 < x) (f : ℝ → ℂ) :
    multWeilInvolution (logUnitaryLift f) x =
    logUnitaryLift (weilInvolution f) x := by
  dsimp [multWeilInvolution, logUnitaryLift, weilInvolution]
  rw [Real.log_inv, map_mul, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  change x⁻¹ * (x⁻¹) ^ (-(1 : ℝ) / 2) = x ^ (-(1 : ℝ) / 2)
  have h_rpow_inv : (x⁻¹) ^ (-(1 : ℝ) / 2) = x ^ ((1 : ℝ) / 2) := by
    rw [Real.inv_rpow (le_of_lt hx), ← Real.rpow_neg (le_of_lt hx)]
    norm_num
  rw [h_rpow_inv]
  calc x⁻¹ * x ^ ((1 : ℝ) / 2)
      = x ^ (-1 : ℝ) * x ^ ((1 : ℝ) / 2) := by rw [Real.rpow_neg_one]
    _ = x ^ (-1 + (1 : ℝ) / 2) := by rw [← Real.rpow_add hx]
    _ = x ^ (-(1 : ℝ) / 2) := by norm_num

-- ============================================================================
-- 11. INCARNATION DE LA LOI INTER-RÉGIMES DES FERMETURES (LIEN SPECTRAL-EVOLUTION)
-- ============================================================================

lemma zetaSymm_involutive (s : ℂ) : zetaSymm (zetaSymm s) = s := by
  dsimp [zetaSymm]
  simp only [map_sub, map_one, starRingEnd_self_apply]
  ring

/-- Triplet de cohérence spectrale sur la droite critique (écho direct à `CoherentSystem`
    dans `SpectralEvolutionSystem`, doi:10.5281/zenodo.24447093) :
    1. Symétrie fonctionnelle involutive : T(T(s)) = s,
    2. Transformation unitaire de Li : |w(s)| = 1 ⇔ T(s) = s,
    3. Quantité critique saturée : Re(s) = 1/2. -/
structure ZetaCoherentArchitecture where
  symmOp : ℂ → ℂ
  unitaryMap : ℂ → ℂ
  criticalInvariant : ℂ → ℝ
  symm_involutive : ∀ s : ℂ, symmOp (symmOp s) = s
  symm_fix_iff_critical : ∀ s : ℂ, symmOp s = s ↔ criticalInvariant s = 1 / 2
  unitary_iff_critical : ∀ s : ℂ, s ≠ 0 → (‖unitaryMap s‖ = 1 ↔ criticalInvariant s = 1 / 2)

/-- L'architecture canonique (zetaSymm, liTransform, Complex.re) réalise un
    `ZetaCoherentArchitecture` complet et sans hypothèse auxiliaire. -/
noncomputable def canonicalZetaCoherentArchitecture : ZetaCoherentArchitecture where
  symmOp := zetaSymm
  unitaryMap := liTransform
  criticalInvariant := Complex.re
  symm_involutive := zetaSymm_involutive
  symm_fix_iff_critical := zetaSymm_eq_self_iff
  unitary_iff_critical := fun _ hs => norm_liTransform_eq_one_iff hs

-- THÉORÈME 26 (Rigidité de sélection dans toute architecture cohérente canonique) :
-- Tout zéro non nul s ≠ 0 invariant sous `canonicalZetaCoherentArchitecture.symmOp`
-- réalise automatiquement la fermeture critique `IsCriticalLineClosure s`.
theorem canonical_coherent_selection {s : ℂ} (hs : s ≠ 0)
    (h_fix : canonicalZetaCoherentArchitecture.symmOp s = s) :
    IsCriticalLineClosure s := by
  have h_crit : s.re = 1 / 2 :=
    (canonicalZetaCoherentArchitecture.symm_fix_iff_critical s).mp h_fix
  exact ((criticalLineClosure_tfae hs).out 4 1).mp h_crit

-- ============================================================================
-- 13. PONT 1 : DUALITÉ DE WEIL ET FONCTION DE VON MANGOLDT Λ(n)
-- ============================================================================

/-- Fonction de von Mangoldt Λ(n) : vaut log(p) si n = p^k est une puissance d'un nombre
    premier p (k ≥ 1), et 0 sinon. -/
noncomputable def vonMangoldt (n : ℕ) : ℝ :=
  if IsPrimePow n then Real.log (Nat.minFac n) else 0

/-- Accouplement arithmétique de Weil sur la grille logarithmique u = ± log n (2 ≤ n ≤ N) :
    W_arith(N, g) = ∑_{n=2}^N (Λ(n) / √n) · (g(log n) + g(-log n)). -/
noncomputable def weilPrimeSum (N : ℕ) (g : ℝ → ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 2 N,
    ((vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
      (g (Real.log n) + g (-Real.log n))

/-- Somme partielle de Dirichlet de la dérivée logarithmique -ζ'(s)/ζ(s) :
    Ψ_N(s) = ∑_{n=2}^N Λ(n) · n^(-s). -/
noncomputable def vonMangoldtDirichletPartial (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 2 N,
    ((vonMangoldt n : ℝ) : ℂ) * (n : ℂ) ^ (-s)

-- THÉORÈME 30 (Support arithmétique sur les puissances de nombres premiers) :
-- Tout terme non nul de `weilPrimeSum N g` provient exclusivement d'une puissance de nombre
-- premier n = p^k (IsPrimePow n), où Λ(n) = Real.log (Nat.minFac n) > 0.
theorem weilPrimeSum_term_eq_zero_of_not_isPrimePow
    {n : ℕ} (hn : ¬ IsPrimePow n) (g : ℝ → ℂ) :
    ((vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
      (g (Real.log n) + g (-Real.log n)) = 0 := by
  dsimp [vonMangoldt]
  rw [ite_eq_right hn, zero_div, Complex.ofReal_zero, zero_mul]

-- LEMME AUXILIAIRE : Identité spectrale n^(-1/2) · exp(∓ i t log n) = n^(-(1/2 ± i t))
theorem weilPrimeSum_eq_sum_primePowers (N : ℕ) (g : ℝ → ℂ) :
    weilPrimeSum N g =
    ∑ n ∈ (Finset.Icc 2 N).filter IsPrimePow,
      ((Real.log (Nat.minFac n) / Real.sqrt n : ℝ) : ℂ) *
        (g (Real.log n) + g (-Real.log n)) := by
  dsimp [weilPrimeSum, vonMangoldt]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  split_ifs <;> simp

-- THÉORÈME 31 (Hermiticité exacte de la distribution arithmétique de Weil) :
-- Pour toute fonction test g : ℝ → ℂ, l'involution de Weil g#(u) = conj(g(-u)) vérifie :
--   W_arith(N, g#) = conj(W_arith(N, g)).
-- En particulier, W_arith(N, g) ∈ ℝ dès que g est auto-adjointe (g# = g).
theorem weilPrimeSum_weilInvolution (N : ℕ) (g : ℝ → ℂ) :
    weilPrimeSum N (weilInvolution g) = starRingEnd ℂ (weilPrimeSum N g) := by
  dsimp [weilPrimeSum, weilInvolution]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [map_mul, Complex.conj_ofReal, map_add, neg_neg, add_comm]

theorem weilPrimeSum_im_eq_zero_of_selfAdjoint
    {g : ℝ → ℂ} (hg : weilInvolution g = g) (N : ℕ) :
    (weilPrimeSum N g).im = 0 := by
  have h_conj : starRingEnd ℂ (weilPrimeSum N g) = weilPrimeSum N g := by
    rw [← weilPrimeSum_weilInvolution, hg]
  exact Complex.conj_eq_iff_im.mp h_conj


lemma rpow_neg_half_mul_exp_log_eq_cpow
    {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ((1 / Real.sqrt n : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (t : ℂ) * (Real.log n : ℂ)) =
    (n : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I * (t : ℂ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hn)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_of_lt_of_le zero_lt_one hn))
  rw [Complex.cpow_def_of_ne_zero hn_ne, Complex.ofReal_log (le_of_lt hn_pos)]
  have h_sqrt : (1 / Real.sqrt n : ℝ) = Real.exp (-(1 / 2 : ℝ) * Real.log n) := by
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg (le_of_lt hn_pos),
        Real.rpow_def_of_pos hn_pos]
    ring_nf
  rw [h_sqrt, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

-- THÉORÈME 32 (Pont spectral Weil ↔ Série de Dirichlet -ζ'(s)/ζ(s) sur la droite critique) :
-- Sur les modes propres de dilatation g_t(u) = exp(-i t u), l'accouplement arithmétique de Weil
-- coïncide exactement avec la somme symétrisée de von Mangoldt sur s = 1/2 + i t :
--   W_arith(N, u ↦ exp(-i t u)) = Ψ_N(1/2 + i t) + Ψ_N(1/2 - i t).
theorem weilPrimeSum_critical_mode_eq_dirichlet (N : ℕ) (t : ℝ) :
    weilPrimeSum N (fun u => Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ))) =
    vonMangoldtDirichletPartial N ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) +
    vonMangoldtDirichletPartial N ((1 / 2 : ℂ) - Complex.I * (t : ℂ)) := by
  dsimp [weilPrimeSum, vonMangoldtDirichletPartial]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hn1 : 1 ≤ n := le_trans (by decide : 1 ≤ 2) (Finset.mem_Icc.mp hn).1
  have h_plus := rpow_neg_half_mul_exp_log_eq_cpow hn1 t
  have h_minus := rpow_neg_half_mul_exp_log_eq_cpow hn1 (-t)
  have h_minus_simp :
      ((1 / Real.sqrt n : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (t : ℂ) * ((-Real.log n : ℝ) : ℂ)) =
      (n : ℂ) ^ (-((1 / 2 : ℂ) - Complex.I * (t : ℂ))) := by
    convert h_minus using 2
    · push_cast
      ring_nf
    · push_cast
      ring
  have h_split :
      ((vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
        (Complex.exp (-Complex.I * (t : ℂ) * (Real.log n : ℂ)) +
         Complex.exp (-Complex.I * (t : ℂ) * ((-Real.log n : ℝ) : ℂ))) =
      ((vonMangoldt n : ℝ) : ℂ) *
        (((1 / Real.sqrt n : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (t : ℂ) * (Real.log n : ℂ)) +
         ((1 / Real.sqrt n : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (t : ℂ) * ((-Real.log n : ℝ) : ℂ))) := by
    push_cast
    ring
  rw [h_split, h_plus, h_minus_simp, mul_add]

-- COROLLAIRE 33 (Réalité spectrale stricte de la dualité de Weil sur Re(s) = 1/2) :
-- Le mode harmonique critique g_t(u) = exp(-i t u) est invariant par involution de Weil,
-- d'où Im(Ψ_N(1/2 + i t) + Ψ_N(1/2 - i t)) = 0 pour tout t ∈ ℝ et tout N ∈ ℕ.
theorem weilPrimeSum_critical_mode_im_zero (N : ℕ) (t : ℝ) :
    (weilPrimeSum N (fun u => Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ)))).im = 0 := by
  apply weilPrimeSum_im_eq_zero_of_selfAdjoint
  ext u
  dsimp [weilInvolution]
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

-- ============================================================================
-- 14. PONT 2 : PROJECTION HILBERTIENNE DE NYMAN-BEURLING-BÁEZ-DUARTE
-- ============================================================================

/-- Noyau de partie fractionnaire de Nyman-Beurling :
    ρ_θ(x) = Int.fract(θ / x) - θ · Int.fract(1 / x)  pour x > 0 (et 0 sinon). -/
noncomputable def nymanBeurlingKernel (theta x : ℝ) : ℝ :=
  if 0 < x then Int.fract (theta / x) - theta * Int.fract (1 / x) else 0

/-- Base discrète de Báez-Duarte : b_k(x) = ρ_{1/k}(x) pour k ≥ 1. -/
noncomputable def baezDuarteBasis (k : ℕ) (x : ℝ) : ℝ :=
  nymanBeurlingKernel (1 / (k : ℝ)) x

-- THÉORÈME 34 (Annulation au bord, troncature supérieure et support dans (0, 1]) :
-- 1. ρ_θ(1) = Int.fract(θ) (et s'annule pour tout θ ∈ ℤ),
-- 2. Pour x > 1, ρ_θ(x) = 0 dès que 0 ≤ θ ≤ 1 (support compact dans (0, 1]),
-- 3. Sur l'intervalle supérieur max(θ, 1/2) < x < 1 (avec 0 ≤ θ), ρ_θ(x) = θ.
theorem nymanBeurlingKernel_one_eq_fract (theta : ℝ) :
    nymanBeurlingKernel theta 1 = Int.fract theta := by
  dsimp [nymanBeurlingKernel]
  rw [ite_eq_left zero_lt_one]
  norm_num

theorem nymanBeurlingKernel_one_eq_zero_of_int (m : ℤ) :
    nymanBeurlingKernel (m : ℝ) 1 = 0 := by
  rw [nymanBeurlingKernel_one_eq_fract, Int.fract_intCast]

theorem nymanBeurlingKernel_eq_zero_of_one_lt
    {theta x : ℝ} (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1) (hx : 1 < x) :
    nymanBeurlingKernel theta x = 0 := by
  have hx_pos : 0 < x := lt_trans zero_lt_one hx
  dsimp [nymanBeurlingKernel]
  rw [ite_eq_left hx_pos]
  have h1 : Int.fract (theta / x) = theta / x := by
    apply Int.fract_eq_self.mpr
    constructor
    · exact div_nonneg ht0 (le_of_lt hx_pos)
    · rw [div_lt_one hx_pos]
      exact lt_of_le_of_lt ht1 hx
  have h2 : Int.fract (1 / x) = 1 / x := by
    apply Int.fract_eq_self.mpr
    constructor
    · positivity
    · rw [div_lt_one hx_pos]
      exact hx
  rw [h1, h2]
  ring

theorem nymanBeurlingKernel_eq_theta_on_half_upper
    {theta x : ℝ} (ht0 : 0 ≤ theta) (htx : theta < x) (hx_half : (1 : ℝ) / 2 < x) (hx1 : x < 1) :
    nymanBeurlingKernel theta x = theta := by
  have hx_pos : 0 < x := lt_of_le_of_lt ht0 htx
  dsimp [nymanBeurlingKernel]
  rw [ite_eq_left hx_pos]
  have h1 : Int.fract (theta / x) = theta / x := by
    apply Int.fract_eq_self.mpr
    constructor
    · exact div_nonneg ht0 (le_of_lt hx_pos)
    · rw [div_lt_one hx_pos]
      exact htx
  have h_floor_one : ⌊1 / x⌋ = 1 := by
    rw [Int.floor_eq_iff]
    constructor
    · rw [Int.cast_one]
      exact (le_div_iff₀ hx_pos).mpr (by linarith)
    · rw [Int.cast_one, one_add_one_eq_two]
      rw [div_lt_iff₀ hx_pos]
      linarith
  have h2 : Int.fract (1 / x) = 1 / x - 1 := by
    rw [Int.fract, h_floor_one, Int.cast_one]
  rw [h1, h2]
  ring

-- THÉORÈME 35 (Échelle de Berry-Connes sur le noyau fractionnaire) :
-- Pour tout k ≥ 1 et tout x > 0 :
--   b_k(x) = Int.fract(1 / (k x)) - (1 / k) · Int.fract(1 / x).
theorem baezDuarteBasis_eq_fract_diff {k : ℕ} (_hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    baezDuarteBasis k x =
    Int.fract (1 / ((k : ℝ) * x)) - (1 / (k : ℝ)) * Int.fract (1 / x) := by
  dsimp [baezDuarteBasis, nymanBeurlingKernel]
  rw [ite_eq_left hx, div_div]

-- LEMME AUXILIAIRE : Correspondance entre `mertensFunction N` (somme sur `range N`)
-- et la somme directe sur `Finset.Icc 1 N`.
lemma mertensFunction_eq_sum_Icc (N : ℕ) :
    (mertensFunction N : ℝ) =
    ∑ k ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius k : ℤ) : ℝ) := by
  dsimp [mertensFunction]
  push_cast
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n))]

-- THÉORÈME 36 (Identité combinatoire exacte de Báez-Duarte-Möbius) :
-- Pour la combinaison de Möbius F_N(x) = ∑_{k=1}^N μ(k) · k · b_k(x) avec x > 0 :
--   F_N(x) = ∑_{k=1}^N μ(k) · (⌊1 / x⌋ - k · ⌊1 / (k x)⌋).
theorem baezDuarte_moebius_combination_identity
    (N : ℕ) {x : ℝ} (hx : 0 < x) :
    (∑ k ∈ Finset.Icc 1 N,
      ((ArithmeticFunction.moebius k : ℤ) : ℝ) * (k : ℝ) * baezDuarteBasis k x) =
    ∑ k ∈ Finset.Icc 1 N,
      ((ArithmeticFunction.moebius k : ℤ) : ℝ) *
        ((⌊1 / x⌋ : ℝ) - (k : ℝ) * (⌊1 / ((k : ℝ) * x)⌋ : ℝ)) := by
  have h_sub : 1 / x - Int.fract (1 / x) = (⌊1 / x⌋ : ℝ) := by
    have h := Int.fract_add_floor (1 / x)
    linarith
  apply Finset.sum_congr rfl
  intro k hk
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_of_lt_of_le zero_lt_one hk1))
  rw [baezDuarteBasis_eq_fract_diff hk1 hx]
  change ((ArithmeticFunction.moebius k : ℤ) : ℝ) * (k : ℝ) *
      (1 / ((k : ℝ) * x) - (⌊1 / ((k : ℝ) * x)⌋ : ℝ) -
       (1 / (k : ℝ)) * Int.fract (1 / x)) = _
  set μk : ℝ := ((ArithmeticFunction.moebius k : ℤ) : ℝ)
  set kr : ℝ := (k : ℝ)
  set a : ℝ := (⌊1 / x⌋ : ℝ)
  set b : ℝ := (⌊1 / (kr * x)⌋ : ℝ)
  set f : ℝ := Int.fract (1 / x)
  have h1 : kr * (1 / (kr * x)) = 1 / x := by field_simp [hk_ne, ne_of_gt hx]
  have h2 : kr * ((1 / kr) * f) = f := by field_simp [hk_ne]
  calc μk * kr * (1 / (kr * x) - b - (1 / kr) * f)
      = μk * (kr * (1 / (kr * x)) - kr * b - kr * ((1 / kr) * f)) := by ring
    _ = μk * ((1 / x - f) - kr * b) := by rw [h1, h2]; ring
    _ = μk * (a - kr * b) := by rw [h_sub]

-- ============================================================================
-- 15. SYNTHÈSE GLOBALE V2 : ARCHITECTURE SPECTRALE ET ARITHMÉTIQUE UNIFIÉE
-- ============================================================================

-- THÉORÈME 37 (Synthèse générale v2 — preuves complètes) :
-- Pour tout s ∈ ℂ non nul et tout x > 0 :
-- 1. La fermeture critique `IsCriticalLineClosure s` équivaut à |w(s)| = 1 et Re(s) = 1/2,
-- 2. Hors de la droite critique (Re(s) ≠ 1/2, s ≠ 1), la paire symétrique {s, 1 - conj(s)}
--    fait plonger la somme de Li vers -∞,
-- 3. Le déterminant de Redheffer det(R_{N+1}) = M(N+1) et M(N) gouvernent la combinaison
--    fractionnaire de Báez-Duarte ∑_{k=1}^N μ(k) k b_k(x).
theorem zetaSpectral_unified_synthesis_v2
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (N : ℕ) {x : ℝ} (hx : 0 < x) :
    (IsCriticalLineClosure s ↔ s.re = 1 / 2) ∧
    (s.re ≠ 1 / 2 → ∀ B : ℝ, ∃ n : ℕ, N ≤ n ∧
      liMomentTerm n s + liMomentTerm n (zetaSymm s) ≤ -B) ∧
    ((redhefferMatrix (N + 1)).det : ℝ) = (mertensFunction (N + 1) : ℝ) ∧
    (∑ k ∈ Finset.Icc 1 N,
      ((ArithmeticFunction.moebius k : ℤ) : ℝ) * (k : ℝ) * baezDuarteBasis k x) =
    ∑ k ∈ Finset.Icc 1 N,
      ((ArithmeticFunction.moebius k : ℤ) : ℝ) *
        ((⌊1 / x⌋ : ℝ) - (k : ℝ) * (⌊1 / ((k : ℝ) * x)⌋ : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (criticalLineClosure_tfae hs0).out 1 4
  · intro hoff B
    exact off_critical_pair_liSum_lt_of_large hs0 hs1 hoff B N
  · exact congrArg (Int.cast : ℤ → ℝ) (redhefferMatrix_det_eq_mertens N)
  · exact baezDuarte_moebius_combination_identity N hx

-- ============================================================================
-- 16. CHANTIER A : SOMMATION D'ABEL SUR DET(R_N) = M(N) & DEMI-PLAN Re(s) > 1/2
-- ============================================================================

/-- Somme partielle de Dirichlet de l'inverse de la fonction zêta :
    D_N(s) = ∑_{n=1}^N μ(n) · n^(-s). -/
noncomputable def moebiusDirichletPartial (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N,
    ((ArithmeticFunction.moebius (n + 1) : ℤ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s)

/-- Déterminant de Redheffer décalé pour indexation 0-based (k ↦ det(R_{k+1}) = M(k+1)). -/
def redhefferDetSeq (k : ℕ) : ℤ :=
  (redhefferMatrix (k + 1)).det

lemma redhefferDetSeq_eq_mertens (k : ℕ) :
    redhefferDetSeq k = mertensFunction (k + 1) :=
  redhefferMatrix_det_eq_mertens k

-- LEMME 1 (Différence finie du déterminant de Redheffer : det(R_{k+2}) - det(R_{k+1}) = μ(k+2)) :
lemma redhefferDetSeq_succ_sub (k : ℕ) :
    redhefferDetSeq (k + 1) - redhefferDetSeq k =
    ArithmeticFunction.moebius (k + 2) := by
  rw [redhefferDetSeq_eq_mertens (k + 1), redhefferDetSeq_eq_mertens k]
  dsimp [mertensFunction]
  rw [Finset.sum_range_succ]
  ring

-- THÉORÈME 38 (Identité exacte de Sommation d'Abel sur les déterminants de Redheffer) :
-- Pour tout N ≥ 1 et tout s ∈ ℂ, la somme partielle ∑_{n=1}^N μ(n) n^(-s) s'exprime
-- intégralement à partir des déterminants de Redheffer det(R_k) :
--   D_N(s) = det(R_N) · N^(-s) + ∑_{k=1}^{N-1} det(R_k) · (k^(-s) - (k + 1)^(-s)).
theorem moebiusDirichletPartial_abel_redheffer (N : ℕ) (s : ℂ) :
    moebiusDirichletPartial (N + 1) s =
      (redhefferDetSeq N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-s) +
      ∑ k ∈ Finset.range N,
        (redhefferDetSeq k : ℂ) *
          (((k + 1 : ℕ) : ℂ) ^ (-s) - ((k + 2 : ℕ) : ℂ) ^ (-s)) := by
  induction N with
  | zero =>
    simp [moebiusDirichletPartial, redhefferDetSeq, redhefferMatrix]
  | succ m ih =>
    rw [moebiusDirichletPartial, Finset.sum_range_succ]
    change moebiusDirichletPartial (m + 1) s +
      ((ArithmeticFunction.moebius (m + 2) : ℤ) : ℂ) * ((m + 2 : ℕ) : ℂ) ^ (-s) = _
    rw [ih, Finset.sum_range_succ]
    have h_diff : ((ArithmeticFunction.moebius (m + 2) : ℤ) : ℂ) =
        (redhefferDetSeq (m + 1) : ℂ) - (redhefferDetSeq m : ℂ) := by
      exact_mod_cast (redhefferDetSeq_succ_sub m).symm
    rw [h_diff]
    ring

-- LEMME 2 (Majoration du module de n^(-s) par n^(-Re(s)) pour n ≥ 1) :
lemma norm_nat_cpow_neg {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    ‖(n : ℂ) ^ (-s)‖ = (n : ℝ) ^ (-s.re) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hn)
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
  simp

-- THÉORÈME 39 (Borne uniforme du terme de bord sous hypothèse de croissance de Redheffer) :
-- Si |det(R_n)| ≤ C · n^θ pour tout n ≥ 1 (avec θ = 1/2 + ε en régime de Cramér/RH),
-- alors le terme de bord de la sommation d'Abel vérifie :
--   ‖det(R_n) · n^(-s)‖ ≤ C · n^(θ - Re(s)).
theorem redheffer_abel_boundary_bound
    {C θ : ℝ} (_hC : 0 ≤ C)
    (h_growth : ∀ k : ℕ, |(redhefferDetSeq k : ℝ)| ≤ C * ((k + 1 : ℕ) : ℝ) ^ θ)
    (k : ℕ) (s : ℂ) :
    ‖(redhefferDetSeq k : ℂ) * ((k + 1 : ℕ) : ℂ) ^ (-s)‖ ≤
      C * ((k + 1 : ℕ) : ℝ) ^ (θ - s.re) := by
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  rw [norm_mul, Complex.norm_intCast, norm_nat_cpow_neg (Nat.succ_pos k) s]
  calc |(redhefferDetSeq k : ℝ)| * ((k + 1 : ℕ) : ℝ) ^ (-s.re)
      ≤ (C * ((k + 1 : ℕ) : ℝ) ^ θ) * ((k + 1 : ℕ) : ℝ) ^ (-s.re) :=
        mul_le_mul_of_nonneg_right (h_growth k) (Real.rpow_nonneg (le_of_lt hk_pos) _)
    _ = C * (((k + 1 : ℕ) : ℝ) ^ θ * ((k + 1 : ℕ) : ℝ) ^ (-s.re)) := by ring
    _ = C * ((k + 1 : ℕ) : ℝ) ^ (θ - s.re) := by
        rw [← Real.rpow_add hk_pos, sub_eq_add_neg]

-- THÉORÈME 40 (Extinction asymptotique du bord de Redheffer dans le demi-plan Re(s) > θ) :
-- Sous |det(R_n)| ≤ C · n^θ, pour tout s ∈ ℂ vérifiant θ < Re(s), le terme de bord
-- de la transformation d'Abel tend vers 0 quand N → ∞.
theorem redheffer_abel_boundary_tendsto_zero
    {C θ : ℝ} (hC : 0 ≤ C)
    (h_growth : ∀ k : ℕ, |(redhefferDetSeq k : ℝ)| ≤ C * ((k + 1 : ℕ) : ℝ) ^ θ)
    {s : ℂ} (hs : θ < s.re) :
    Filter.Tendsto
      (fun k : ℕ => (redhefferDetSeq k : ℂ) * ((k + 1 : ℕ) : ℂ) ^ (-s))
      Filter.atTop
      (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => redheffer_abel_boundary_bound hC h_growth k s) ?_
  have h_nat_atTop : Filter.Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun k : ℕ => (k : ℝ) + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop
    simpa [Nat.cast_add, Nat.cast_one] using h1
  have h_rpow : Filter.Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (θ - s.re)) Filter.atTop (nhds 0) := by
    have h0 := (tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp h_nat_atTop
    have h_fn :
        ((fun x : ℝ => x ^ (-(s.re - θ))) ∘ fun k : ℕ => ((k + 1 : ℕ) : ℝ)) =
        fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (θ - s.re) := by
      funext k
      dsimp
      congr 1
      ring
    rwa [h_fn] at h0
  simpa using h_rpow.const_mul C

-- LEMME 3 (Accroissement fini complexe : ‖x^(-s) - (x+1)^(-s)‖ ≤ ‖s‖ · x^(-Re(s) - 1)) :
lemma norm_cpow_neg_sub_succ_le {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    ‖(x : ℂ) ^ (-s) - ((x + 1 : ℝ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * x ^ (-s.re - 1) := by
  let g : ℝ → ℂ := fun r => Complex.exp ((-s) * (Real.log r : ℂ))
  have hg_eq : ∀ r : ℝ, 0 < r → (r : ℂ) ^ (-s) = g r := by
    intro r hr
    dsimp [g]
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hr)),
        Complex.ofReal_log (le_of_lt hr), mul_comm]
  have h_deriv : ∀ t ∈ Set.Icc x (x + 1),
      HasDerivAt g ((-s) * (t : ℂ) ^ (-s - 1)) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hx ht.1
    have h_log_r : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log (ne_of_gt ht_pos)
    have h_log_c : HasDerivAt (fun r : ℝ => (Real.log r : ℂ)) ((t⁻¹ : ℝ) : ℂ) t :=
      h_log_r.ofReal_comp
    have h_arg : HasDerivAt (fun r : ℝ => (-s) * (Real.log r : ℂ)) ((-s) * ((t⁻¹ : ℝ) : ℂ)) t :=
      h_log_c.const_mul (-s)
    have h_exp : HasDerivAt g (Complex.exp ((-s) * (Real.log t : ℂ)) * ((-s) * ((t⁻¹ : ℝ) : ℂ))) t :=
      (Complex.hasDerivAt_exp ((-s) * (Real.log t : ℂ))).comp t h_arg
    have h_val :
        Complex.exp ((-s) * (Real.log t : ℂ)) * ((-s) * ((t⁻¹ : ℝ) : ℂ)) =
        (-s) * (t : ℂ) ^ (-s - 1) := by
      have h_cpow : Complex.exp ((-s) * (Real.log t : ℂ)) = (t : ℂ) ^ (-s) :=
        (hg_eq t ht_pos).symm
      rw [h_cpow, Complex.ofReal_inv,
          Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt ht_pos)),
          Complex.cpow_one, div_eq_mul_inv]
      ring
    exact h_exp.congr_deriv h_val
  have h_bound : ∀ t ∈ Set.Icc x (x + 1),
      ‖(-s) * (t : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * x ^ (-s.re - 1) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hx ht.1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg s)
    exact Real.rpow_le_rpow_of_nonpos hx ht.1 (by linarith)
  have h_mvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g)
    (f' := fun r : ℝ => (-s) * (r : ℂ) ^ (-s - 1))
    (s := Set.Icc x (x + 1))
    (fun t ht => (h_deriv t ht).hasDerivWithinAt)
    h_bound
    (convex_Icc x (x + 1))
    (Set.right_mem_Icc.mpr (by linarith))
    (Set.left_mem_Icc.mpr (by linarith))
  rw [hg_eq x hx, hg_eq (x + 1) (by linarith)]
  simpa using h_mvt

-- THÉORÈME 41 (Convergence normale de la série d'Abel-Redheffer dans Re(s) > θ) :
-- Si |det(R_n)| ≤ C · n^θ pour tout n ≥ 1 (avec θ ≥ 0), alors pour tout s ∈ ℂ
-- vérifiant θ < Re(s), la série d'Abel ∑_{k=0}^∞ det(R_{k+1}) · ((k+1)^(-s) - (k+2)^(-s))
-- est NORMABLEMENT SOMMABLE (car dominée par C · ‖s‖ · (k+1)^(θ - Re(s) - 1) avec exposant < -1).
theorem redheffer_abel_series_summable
    {C θ : ℝ} (hC : 0 ≤ C) (hθ : 0 ≤ θ)
    (h_growth : ∀ k : ℕ, |(redhefferDetSeq k : ℝ)| ≤ C * ((k + 1 : ℕ) : ℝ) ^ θ)
    {s : ℂ} (hs : θ < s.re) :
    Summable (fun k : ℕ =>
      (redhefferDetSeq k : ℂ) *
        (((k + 1 : ℕ) : ℂ) ^ (-s) - ((k + 2 : ℕ) : ℂ) ^ (-s))) := by
  have hs_pos : 0 < s.re := lt_of_le_of_lt hθ hs
  refine Summable.of_norm_bounded (g := fun k : ℕ => (C * ‖s‖) * ((k + 1 : ℕ) : ℝ) ^ (θ - s.re - 1)) ?_ ?_
  · have h_p : θ - s.re - 1 < -1 := by linarith
    have h_sum_nat : Summable (fun n : ℕ => (n : ℝ) ^ (θ - s.re - 1)) := by
      simpa using (Real.summable_nat_rpow.mpr h_p)
    exact (h_sum_nat.comp_injective (fun a b h => by omega)).mul_left (C * ‖s‖)
  · intro k
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have h_cast : (((k + 2 : ℕ) : ℂ)) = ((((k + 1 : ℕ) : ℝ) + 1 : ℝ) : ℂ) := by
      push_cast; ring
    rw [norm_mul, Complex.norm_intCast, ← Complex.ofReal_natCast, h_cast]
    have h_mvt := norm_cpow_neg_sub_succ_le hk_pos hs_pos
    calc |(redhefferDetSeq k : ℝ)| *
          ‖(((k + 1 : ℕ) : ℝ) : ℂ) ^ (-s) - ((((k + 1 : ℕ) : ℝ) + 1 : ℝ) : ℂ) ^ (-s)‖
        ≤ (C * ((k + 1 : ℕ) : ℝ) ^ θ) * (‖s‖ * ((k + 1 : ℕ) : ℝ) ^ (-s.re - 1)) :=
          mul_le_mul (h_growth k) h_mvt (norm_nonneg _) (mul_nonneg hC (Real.rpow_nonneg (le_of_lt hk_pos) _))
      _ = (C * ‖s‖) * (((k + 1 : ℕ) : ℝ) ^ θ * ((k + 1 : ℕ) : ℝ) ^ (-s.re - 1)) := by ring
      _ = (C * ‖s‖) * ((k + 1 : ℕ) : ℝ) ^ (θ - s.re - 1) := by
          rw [← Real.rpow_add hk_pos]
          congr 2; ring

-- THÉORÈME 42 (Convergence complète de ∑_{n=1}^∞ μ(n) n^(-s) dans Re(s) > θ) :
-- Si |det(R_n)| ≤ C · n^θ (en particulier θ = 1/2 + ε en régime de Cramér/RH), alors
-- la suite des sommes partielles `moebiusDirichletPartial N s` converge vers la série
-- d'Abel de Redheffer dans tout le demi-plan ouvert Re(s) > θ.
theorem moebiusDirichletPartial_tendsto_redheffer_abel
    {C θ : ℝ} (hC : 0 ≤ C) (hθ : 0 ≤ θ)
    (h_growth : ∀ k : ℕ, |(redhefferDetSeq k : ℝ)| ≤ C * ((k + 1 : ℕ) : ℝ) ^ θ)
    {s : ℂ} (hs : θ < s.re) :
    Filter.Tendsto
      (fun N : ℕ => moebiusDirichletPartial (N + 1) s)
      Filter.atTop
      (nhds (∑' k : ℕ,
        (redhefferDetSeq k : ℂ) *
          (((k + 1 : ℕ) : ℂ) ^ (-s) - ((k + 2 : ℕ) : ℂ) ^ (-s)))) := by
  have h_eq :
      (fun N : ℕ => moebiusDirichletPartial (N + 1) s) =
      fun N : ℕ =>
        (redhefferDetSeq N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-s) +
        ∑ k ∈ Finset.range N,
          (redhefferDetSeq k : ℂ) *
            (((k + 1 : ℕ) : ℂ) ^ (-s) - ((k + 2 : ℕ) : ℂ) ^ (-s)) := by
    funext N
    exact moebiusDirichletPartial_abel_redheffer N s
  rw [h_eq]
  have h_bd := redheffer_abel_boundary_tendsto_zero hC h_growth hs
  have h_ser := (redheffer_abel_series_summable hC hθ h_growth hs).hasSum.tendsto_sum_nat
  simpa using h_bd.add h_ser

-- ============================================================================
-- 17. CHANTIER B : PLONGEMENT HILBERTIEN L²(0, 1) DE NYMAN–BEURLING–BÁEZ-DUARTE
-- ============================================================================

/-- Atome dilaté de Nyman–Beurling : b_k(x) = {1/(kx)}. -/
noncomputable def nymanBeurlingAtom (k : ℕ) (x : ℝ) : ℝ :=
  Int.fract (((k : ℝ) * x)⁻¹)

/-- Combinaison linéaire finie de fonctions dilatées de Nyman–Beurling :
    S_N(c)(x) = ∑_{k=1}^N c_k · {1/(kx)}. -/
noncomputable def nymanBeurlingSpan (c : ℕ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, c (k + 1) * nymanBeurlingAtom (k + 1) x

/-- Produit scalaire réel sur L²(0, 1) : ⟪f, g⟫ = ∫ x in (0, 1), f(x) · g(x). -/
noncomputable def l2Inner01 (f g : ℝ → ℝ) : ℝ :=
  ∫ x in Set.Ioo (0 : ℝ) 1, f x * g x

/-- Norme quadratique sur L²(0, 1) : ‖f‖²_{L²(0,1)} = ∫ x in (0, 1), f(x)². -/
noncomputable def l2NormSq01 (f : ℝ → ℝ) : ℝ :=
  ∫ x in Set.Ioo (0 : ℝ) 1, (f x) ^ 2

-- LEMME 4 (Bornitude uniforme des fonctions dilatées b_k(x) = {1/(kx)} dans [0, 1)) :
lemma nymanBeurlingAtom_nonneg (k : ℕ) (x : ℝ) :
    0 ≤ nymanBeurlingAtom k x :=
  Int.fract_nonneg _

lemma nymanBeurlingAtom_lt_one (k : ℕ) (x : ℝ) :
    nymanBeurlingAtom k x < 1 :=
  Int.fract_lt_one _

lemma nymanBeurlingAtom_abs_le_one (k : ℕ) (x : ℝ) :

    |nymanBeurlingAtom k x| ≤ 1 := by
  rw [abs_of_nonneg (nymanBeurlingAtom_nonneg k x)]
  exact le_of_lt (nymanBeurlingAtom_lt_one k x)

-- LEMME 5 (Mesurabilité borélienne des atomes b_k et de toute combinaison finie) :
lemma nymanBeurlingAtom_measurable (k : ℕ) :
    Measurable (nymanBeurlingAtom k) := by
  unfold nymanBeurlingAtom
  exact Measurable.fract ((measurable_const.mul measurable_id).inv)

lemma nymanBeurlingSpan_measurable (c : ℕ → ℝ) (N : ℕ) :
    Measurable (nymanBeurlingSpan c N) := by
  unfold nymanBeurlingSpan
  exact Finset.measurable_sum (Finset.range N) fun k _ =>
    (nymanBeurlingAtom_measurable (k + 1)).const_mul (c (k + 1))

-- LEMME 6 (Intégrabilité au sens de Lebesgue sur (0, 1) de toute fonction mesurable bornée) :
lemma integrableOn_Ioo_of_measurable_bounded {f : ℝ → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hf_bound : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ‖f x‖ ≤ M) :
    MeasureTheory.IntegrableOn f (Set.Ioo (0 : ℝ) 1) := by
  have h_fin : MeasureTheory.volume (Set.Ioo (0 : ℝ) 1) < ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  exact MeasureTheory.IntegrableOn.of_bound h_fin hf_meas.aestronglyMeasurable M
    (Filter.eventually_of_mem (MeasureTheory.ae_restrict_mem measurableSet_Ioo) hf_bound)

-- LEMME 7 (Appartenance à L²(0, 1) : intégrabilité des produits et carrés sur (0, 1)) :
lemma nymanBeurlingAtom_integrableOn (k : ℕ) :
    MeasureTheory.IntegrableOn (nymanBeurlingAtom k) (Set.Ioo (0 : ℝ) 1) :=
  integrableOn_Ioo_of_measurable_bounded (nymanBeurlingAtom_measurable k) fun x _ => by
    rw [Real.norm_eq_abs]
    exact nymanBeurlingAtom_abs_le_one k x

lemma nymanBeurlingAtom_mul_integrableOn (j k : ℕ) :
    MeasureTheory.IntegrableOn
      (fun x => nymanBeurlingAtom j x * nymanBeurlingAtom k x)
      (Set.Ioo (0 : ℝ) 1) :=
  integrableOn_Ioo_of_measurable_bounded
    ((nymanBeurlingAtom_measurable j).mul (nymanBeurlingAtom_measurable k))
    fun x _ => by
      rw [Real.norm_eq_abs, abs_mul]
      calc |nymanBeurlingAtom j x| * |nymanBeurlingAtom k x|
          ≤ 1 * 1 := mul_le_mul (nymanBeurlingAtom_abs_le_one j x)
            (nymanBeurlingAtom_abs_le_one k x) (abs_nonneg _) zero_le_one
        _ = 1 := mul_one 1

-- LEMME 8 (Identité arithmétique exacte de Báez-Duarte pondérée par k · μ(k)) :
lemma baezDuarte_weighted_mobius_sum_eq (N : ℕ) (x : ℝ) :
    (∑ k ∈ Finset.range N,
      ((ArithmeticFunction.moebius (k + 1) : ℤ) : ℝ) * ((k + 1 : ℕ) : ℝ) *
        nymanBeurlingAtom (k + 1) x) =
    (mertensFunction N : ℝ) * x⁻¹ -
      ∑ k ∈ Finset.range N,
        ((ArithmeticFunction.moebius (k + 1) : ℤ) : ℝ) * ((k + 1 : ℕ) : ℝ) *
          (⌊(((k + 1 : ℕ) : ℝ) * x)⁻¹⌋ : ℝ) := by
  have h_term : ∀ k : ℕ,
      ((ArithmeticFunction.moebius (k + 1) : ℤ) : ℝ) * ((k + 1 : ℕ) : ℝ) *
        nymanBeurlingAtom (k + 1) x =
      ((ArithmeticFunction.moebius (k + 1) : ℤ) : ℝ) * x⁻¹ -
      ((ArithmeticFunction.moebius (k + 1) : ℤ) : ℝ) * ((k + 1 : ℕ) : ℝ) *
        (⌊(((k + 1 : ℕ) : ℝ) * x)⁻¹⌋ : ℝ) := by
    intro k
    unfold nymanBeurlingAtom
    rw [Int.fract]
    have h_inv : (((k + 1 : ℕ) : ℝ) * x)⁻¹ = ((k + 1 : ℕ) : ℝ)⁻¹ * x⁻¹ := by
      rw [mul_inv_rev, mul_comm]
    have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    calc ((ArithmeticFunction.moebius (k + 1) : ℤ) : ℝ) * ((k + 1 : ℕ) : ℝ) *
          ((((k + 1 : ℕ) : ℝ) * x)⁻¹ - (⌊(((k + 1 : ℕ) : ℝ) * x)⁻¹⌋ : ℝ))
        = ((ArithmeticFunction.moebius (k + 1) : ℤ) : ℝ) *
            (((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)⁻¹) * x⁻¹ -
          ((ArithmeticFunction.moebius (k + 1) : ℤ) : ℝ) * ((k + 1 : ℕ) : ℝ) *
            (⌊(((k + 1 : ℕ) : ℝ) * x)⁻¹⌋ : ℝ) := by
          rw [h_inv]; ring
      _ = ((ArithmeticFunction.moebius (k + 1) : ℤ) : ℝ) * x⁻¹ -
          ((ArithmeticFunction.moebius (k + 1) : ℤ) : ℝ) * ((k + 1 : ℕ) : ℝ) *
            (⌊(((k + 1 : ℕ) : ℝ) * x)⁻¹⌋ : ℝ) := by
          rw [mul_inv_cancel₀ hk_ne, mul_one]
  simp_rw [h_term, Finset.sum_sub_distrib, ← Finset.sum_mul]
  congr 1
  unfold mertensFunction
  push_cast
  rfl

-- THÉORÈME 43 (Identité ponctuelle du résidu pondéré de Báez-Duarte & déterminant de Redheffer) :
-- Pour les poids canoniques c_k = -μ(k)·k, le résidu d'approximation de 1_{(0,1)}
--   r_N(x) = 1 - ∑_{k=1}^N (-μ(k)·k) b_k(x) = 1 + ∑_{k=1}^N μ(k)·k·b_k(x)
-- s'exprime directement via le déterminant de Redheffer det(R_N) = M(N) :
--   r_{N+1}(x) = 1 + det(R_{N+1})·(1/x) - ∑_{k=1}^{N+1} μ(k)·k·⌊1/(kx)⌋.
noncomputable def baezDuarteWeightedCoeff (k : ℕ) : ℝ :=
  -((ArithmeticFunction.moebius k : ℤ) : ℝ) * (k : ℝ)

noncomputable def baezDuarteResidual (c : ℕ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  1 - nymanBeurlingSpan c N x

theorem baezDuarte_weighted_residual_eq_redheffer (N : ℕ) (x : ℝ) :
    baezDuarteResidual baezDuarteWeightedCoeff (N + 1) x =
      1 + ((redhefferMatrix (N + 1)).det : ℝ) * x⁻¹ -
        ∑ k ∈ Finset.range (N + 1),
          ((ArithmeticFunction.moebius (k + 1) : ℤ) : ℝ) * ((k + 1 : ℕ) : ℝ) *
            (⌊(((k + 1 : ℕ) : ℝ) * x)⁻¹⌋ : ℝ) := by
  unfold baezDuarteResidual nymanBeurlingSpan baezDuarteWeightedCoeff
  have h_sum :
      (∑ k ∈ Finset.range (N + 1),
        (-((ArithmeticFunction.moebius (k + 1) : ℤ) : ℝ) * ((k + 1 : ℕ) : ℝ)) *
          nymanBeurlingAtom (k + 1) x) =
      -(∑ k ∈ Finset.range (N + 1),
        ((ArithmeticFunction.moebius (k + 1) : ℤ) : ℝ) * ((k + 1 : ℕ) : ℝ) *
          nymanBeurlingAtom (k + 1) x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h_sum, sub_neg_eq_add, baezDuarte_weighted_mobius_sum_eq (N + 1) x,
      redhefferMatrix_det_eq_mertens N]
  ring

-- THÉORÈME 44 (Positivité de la distance quadratique d_N² dans L²(0, 1)) :
noncomputable def baezDuarteDistSq (c : ℕ → ℝ) (N : ℕ) : ℝ :=
  l2NormSq01 (baezDuarteResidual c N)

theorem baezDuarteDistSq_nonneg (c : ℕ → ℝ) (N : ℕ) :
    0 ≤ baezDuarteDistSq c N := by
  unfold baezDuarteDistSq l2NormSq01
  exact MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun x _ => sq_nonneg _

lemma integrableOn_range_sum {N : ℕ} {f : ℕ → ℝ → ℝ}
    (hf : ∀ k ∈ Finset.range N, MeasureTheory.IntegrableOn (f k) (Set.Ioo (0 : ℝ) 1)) :
    MeasureTheory.IntegrableOn (fun x => ∑ k ∈ Finset.range N, f k x) (Set.Ioo (0 : ℝ) 1) := by
  induction N with
  | zero => simp
  | succ m ih =>
    have h_fn : (fun x => ∑ k ∈ Finset.range (m + 1), f k x) =
        fun x => (∑ k ∈ Finset.range m, f k x) + f m x := by
      funext x; exact Finset.sum_range_succ _ m
    rw [h_fn]
    exact (ih fun k hk => hf k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))).add
      (hf m (Finset.self_mem_range_succ m))

lemma integral_range_sum {N : ℕ} {f : ℕ → ℝ → ℝ}
    (hf : ∀ k ∈ Finset.range N, MeasureTheory.IntegrableOn (f k) (Set.Ioo (0 : ℝ) 1)) :
    (∫ x in Set.Ioo (0 : ℝ) 1, ∑ k ∈ Finset.range N, f k x) =
      ∑ k ∈ Finset.range N, ∫ x in Set.Ioo (0 : ℝ) 1, f k x := by
  induction N with
  | zero => simp
  | succ m ih =>
    have h_fn : (fun x => ∑ k ∈ Finset.range (m + 1), f k x) =
        fun x => (∑ k ∈ Finset.range m, f k x) + f m x := by
      funext x; exact Finset.sum_range_succ _ m
    rw [h_fn, Finset.sum_range_succ]
    have hm_int := integrableOn_range_sum fun k hk =>
      hf k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
    have h_last := hf m (Finset.self_mem_range_succ m)
    rw [MeasureTheory.integral_add hm_int h_last, ih fun k hk =>
      hf k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))]

-- THÉORÈME 45 (Formule de Gram-Mellin exacte de la distance quadratique d_N²(c)) :
noncomputable def nymanBeurlingMoment (k : ℕ) : ℝ :=
  ∫ x in Set.Ioo (0 : ℝ) 1, nymanBeurlingAtom k x

noncomputable def nymanBeurlingGram (j k : ℕ) : ℝ :=
  l2Inner01 (nymanBeurlingAtom j) (nymanBeurlingAtom k)

theorem baezDuarteDistSq_eq_gram_expansion (c : ℕ → ℝ) (N : ℕ) :
    baezDuarteDistSq c N =
      1 - 2 * (∑ k ∈ Finset.range N, c (k + 1) * nymanBeurlingMoment (k + 1)) +
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          c (j + 1) * c (k + 1) * nymanBeurlingGram (j + 1) (k + 1) := by
  unfold baezDuarteDistSq l2NormSq01 baezDuarteResidual nymanBeurlingSpan
    nymanBeurlingMoment nymanBeurlingGram l2Inner01
  have h_one_int : MeasureTheory.IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo (0 : ℝ) 1) :=
    integrableOn_Ioo_of_measurable_bounded measurable_const (M := 1) fun _ _ => by norm_num
  have h_lin_int :
      MeasureTheory.IntegrableOn
        (fun x => ∑ k ∈ Finset.range N, c (k + 1) * nymanBeurlingAtom (k + 1) x)
        (Set.Ioo (0 : ℝ) 1) :=
    integrableOn_range_sum fun k _ =>
      (nymanBeurlingAtom_integrableOn (k + 1)).const_mul (c (k + 1))
  have h_quad_int :
      MeasureTheory.IntegrableOn
        (fun x =>
          ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
            c (j + 1) * c (k + 1) * (nymanBeurlingAtom (j + 1) x * nymanBeurlingAtom (k + 1) x))
        (Set.Ioo (0 : ℝ) 1) := by
    refine integrableOn_range_sum fun j _ => ?_
    refine integrableOn_range_sum fun k _ => ?_
    exact (nymanBeurlingAtom_mul_integrableOn (j + 1) (k + 1)).const_mul (c (j + 1) * c (k + 1))
  have h_expand :
      (fun x : ℝ => (1 - ∑ k ∈ Finset.range N, c (k + 1) * nymanBeurlingAtom (k + 1) x) ^ 2) =
      fun x : ℝ =>
        (1 : ℝ) -
        2 * (∑ k ∈ Finset.range N, c (k + 1) * nymanBeurlingAtom (k + 1) x) +
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          c (j + 1) * c (k + 1) * (nymanBeurlingAtom (j + 1) x * nymanBeurlingAtom (k + 1) x) := by
    funext x
    rw [sub_sq, one_pow, mul_one, sq, Finset.sum_mul]
    have h_double :
        (∑ j ∈ Finset.range N,
          (c (j + 1) * nymanBeurlingAtom (j + 1) x) *
            ∑ k ∈ Finset.range N, c (k + 1) * nymanBeurlingAtom (k + 1) x) =
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          c (j + 1) * c (k + 1) * (nymanBeurlingAtom (j + 1) x * nymanBeurlingAtom (k + 1) x) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [h_double]
  rw [h_expand]
  have h_add := MeasureTheory.integral_add
    (f := fun x : ℝ => (1 : ℝ) - 2 * ∑ k ∈ Finset.range N, c (k + 1) * nymanBeurlingAtom (k + 1) x)
    (g := fun x : ℝ => ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
      c (j + 1) * c (k + 1) * (nymanBeurlingAtom (j + 1) x * nymanBeurlingAtom (k + 1) x))
    (h_one_int.sub (h_lin_int.const_mul 2)) h_quad_int
  have h_sub := MeasureTheory.integral_sub
    (f := fun _ : ℝ => (1 : ℝ))
    (g := fun x : ℝ => 2 * ∑ k ∈ Finset.range N, c (k + 1) * nymanBeurlingAtom (k + 1) x)
    h_one_int (h_lin_int.const_mul 2)
  rw [h_add, h_sub, MeasureTheory.integral_const_mul]
  have h_int_one : (∫ _ in Set.Ioo (0 : ℝ) 1, (1 : ℝ)) = 1 := by
    simp [MeasureTheory.integral_const]
  have h_int_lin :
      (∫ x in Set.Ioo (0 : ℝ) 1, ∑ k ∈ Finset.range N, c (k + 1) * nymanBeurlingAtom (k + 1) x) =
      ∑ k ∈ Finset.range N, c (k + 1) * ∫ x in Set.Ioo (0 : ℝ) 1, nymanBeurlingAtom (k + 1) x := by
    rw [integral_range_sum fun k _ =>
      (nymanBeurlingAtom_integrableOn (k + 1)).const_mul (c (k + 1))]
    refine Finset.sum_congr rfl fun k _ => MeasureTheory.integral_const_mul _ _
  have h_int_quad :
      (∫ x in Set.Ioo (0 : ℝ) 1,
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          c (j + 1) * c (k + 1) * (nymanBeurlingAtom (j + 1) x * nymanBeurlingAtom (k + 1) x)) =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        c (j + 1) * c (k + 1) *
          ∫ x in Set.Ioo (0 : ℝ) 1, nymanBeurlingAtom (j + 1) x * nymanBeurlingAtom (k + 1) x := by
    rw [integral_range_sum fun j _ =>
      integrableOn_range_sum fun k _ =>
        (nymanBeurlingAtom_mul_integrableOn (j + 1) (k + 1)).const_mul (c (j + 1) * c (k + 1))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_range_sum fun k _ =>
      (nymanBeurlingAtom_mul_integrableOn (j + 1) (k + 1)).const_mul (c (j + 1) * c (k + 1))]
    refine Finset.sum_congr rfl fun k _ => MeasureTheory.integral_const_mul _ _
  rw [h_int_one, h_int_lin, h_int_quad]


-- THÉORÈME 46 (Spécialisation de Gram-Mellin pour les poids pondérés de Báez-Duarte) :
theorem baezDuarte_weighted_distSq_gram (N : ℕ) :
    baezDuarteDistSq baezDuarteWeightedCoeff N =
      1 + 2 * (∑ k ∈ Finset.range N,
          ((ArithmeticFunction.moebius (k + 1) : ℤ) : ℝ) * ((k + 1 : ℕ) : ℝ) *
            nymanBeurlingMoment (k + 1)) +
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          ((ArithmeticFunction.moebius (j + 1) : ℤ) : ℝ) * ((j + 1 : ℕ) : ℝ) *
          ((ArithmeticFunction.moebius (k + 1) : ℤ) : ℝ) * ((k + 1 : ℕ) : ℝ) *
          nymanBeurlingGram (j + 1) (k + 1) := by
  rw [baezDuarteDistSq_eq_gram_expansion]
  unfold baezDuarteWeightedCoeff
  have h1 :
      (∑ k ∈ Finset.range N,
        (-((ArithmeticFunction.moebius (k + 1) : ℤ) : ℝ) * ((k + 1 : ℕ) : ℝ)) *
          nymanBeurlingMoment (k + 1)) =
      -(∑ k ∈ Finset.range N,
        ((ArithmeticFunction.moebius (k + 1) : ℤ) : ℝ) * ((k + 1 : ℕ) : ℝ) *
          nymanBeurlingMoment (k + 1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have h2 :
      (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        (-((ArithmeticFunction.moebius (j + 1) : ℤ) : ℝ) * ((j + 1 : ℕ) : ℝ)) *
        (-((ArithmeticFunction.moebius (k + 1) : ℤ) : ℝ) * ((k + 1 : ℕ) : ℝ)) *
        nymanBeurlingGram (j + 1) (k + 1)) =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        ((ArithmeticFunction.moebius (j + 1) : ℤ) : ℝ) * ((j + 1 : ℕ) : ℝ) *
        ((ArithmeticFunction.moebius (k + 1) : ℤ) : ℝ) * ((k + 1 : ℕ) : ℝ) *
        nymanBeurlingGram (j + 1) (k + 1) := by
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [h1, h2]
  ring

-- ============================================================================
-- 18. CHANTIER C : UNIFICATION AVEC `SpectralEvolutionSystem` (THÉORÈMES 47–50)
-- ============================================================================

open SpectralEvolutionSystem

/-- Système spectral à 1 mode complexe associé à un zéro ρ ∈ ℂ via
    le générateur logarithmique de Li `ω(ρ) = Complex.log (1 - 1 / ρ)`. -/
noncomputable abbrev zetaLiSystem (ρ : ℂ) : SpectralEvolutionSystem where
  State := ℂ
  Mode := Unit
  amplitude z _ := ‖z‖
  eigenvalue _ := Complex.re (Complex.log (1 - 1 / ρ))

/-- Flot continu de Cayley–Li : Φ_t(z) = exp(t · log(1 - 1/ρ)) · z. -/
noncomputable def zetaLiFlow (ρ : ℂ) : SpectralFlow (zetaLiSystem ρ) where
  evolve t z := Complex.exp ((t : ℂ) * Complex.log (1 - 1 / ρ)) * z
  evolve_zero z := by simp
  evolve_add t s z := by
    dsimp [zetaLiSystem]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring

-- LEMME 9 (Norme le long du flot continu de Cayley–Li) :
lemma zetaLiFlow_norm_evolve (ρ : ℂ) (t : ℝ) (z : ℂ) :
    ‖(zetaLiFlow ρ).evolve t z‖ =
      Real.exp (t * Complex.re (Complex.log (1 - 1 / ρ))) * ‖z‖ := by
  dsimp [zetaLiFlow]
  rw [norm_mul, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

-- THÉORÈME 47 (Critère spectral d'unitarité : `ConservativeSpectralFlow (zetaLiFlow ρ)`
-- si et seulement si ρ ≠ 0, ρ ≠ 1 et Re(ρ) = 1/2) :
theorem zetaLiFlow_conservative_iff_critical_line
    {ρ : ℂ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) :
    Nonempty (ConservativeSpectralFlow (zetaLiFlow ρ)) ↔ ρ.re = 1 / 2 := by
  have hw_ne : 1 - 1 / ρ ≠ 0 := by
    intro h_eq
    have h1 : (1 : ℂ) = 1 / ρ := sub_eq_zero.mp h_eq
    have hρ_eq : ρ = 1 := by
      have h2 := congr_arg (fun z => z * ρ) h1
      simp only [one_mul, div_mul_cancel₀ _ hρ0] at h2
      exact h2
    exact hρ1 hρ_eq
  have h_unit_iff : ‖1 - 1 / ρ‖ = 1 ↔ ρ.re = 1 / 2 := by
    have h_norm_sq : ‖1 - 1 / ρ‖ ^ 2 = 1 ↔ ρ.re = 1 / 2 := by
      have h_id : 1 - 1 / ρ = (ρ - 1) / ρ := by
        rw [sub_div, div_self hρ0]
      rw [h_id, norm_div, div_pow, div_eq_one_iff_eq (pow_ne_zero 2 (norm_ne_zero_iff.mpr hρ0))]
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
        sub_zero]
      constructor <;> intro h <;> linarith
    constructor
    · intro h1
      exact h_norm_sq.mp (by rw [h1, one_pow])
    · intro hre
      have hsq := h_norm_sq.mpr hre
      nlinarith [norm_nonneg (1 - 1 / ρ)]
  have h_log_re : Complex.re (Complex.log (1 - 1 / ρ)) = Real.log ‖1 - 1 / ρ‖ :=
    Complex.log_re (1 - 1 / ρ)
  constructor
  · rintro ⟨h_cons⟩
    have h_pres := h_cons.modal_energy_preserved 1 (1 : ℂ) ()
    dsimp [modalEnergy, zetaLiSystem] at h_pres
    rw [zetaLiFlow_norm_evolve, one_mul, norm_one, mul_one, one_pow, sq_eq_one_iff] at h_pres
    rcases h_pres with h_pos | h_neg
    · have h_log0 : Complex.re (Complex.log (1 - 1 / ρ)) = 0 :=
        Real.exp_injective (by simpa using h_pos)
      rw [h_log_re] at h_log0
      have h_norm1 : ‖1 - 1 / ρ‖ = 1 := by
        have := congr_arg Real.exp h_log0
        rwa [Real.exp_log (norm_pos_iff.mpr hw_ne), Real.exp_zero] at this
      exact h_unit_iff.mp h_norm1
    · linarith [Real.exp_pos (Complex.re (Complex.log (1 - 1 / ρ)))]
  · intro hre
    have h_norm1 : ‖1 - 1 / ρ‖ = 1 := h_unit_iff.mpr hre
    have h_log0 : Complex.re (Complex.log (1 - 1 / ρ)) = 0 := by
      rw [h_log_re, h_norm1, Real.log_one]
    refine ⟨⟨fun t z _ => ?_⟩⟩
    dsimp [modalEnergy, zetaLiSystem]
    rw [zetaLiFlow_norm_evolve, h_log0, mul_zero, Real.exp_zero, one_mul]

-- THÉORÈME 48 (Instanciation directe de `CoherentSystem` sur la droite critique) :
-- Pour tout zéro critique ρ (Re(ρ) = 1/2, ρ ≠ 0, 1), le système spectral de Li
-- forme un `CoherentSystem` au sens de `SpectralEvolutionSystem.lean` (Chantier 22),
-- avec l'énergie quadratique ‖z‖² comme invariant et fonction de Lyapunov.
noncomputable def zetaCriticalCoherentSystem
    {ρ : ℂ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) (hcrit : ρ.re = 1 / 2) :
    CoherentSystem where
  sys := zetaLiSystem ρ
  flow := zetaLiFlow ρ
  lyapunov z := ‖z‖ ^ 2
  is_lyapunov := by
    have h_cons := Classical.choice ((zetaLiFlow_conservative_iff_critical_line hρ0 hρ1).mpr hcrit)
    intro t _ z
    have h := h_cons.modal_energy_preserved t z ()
    dsimp [modalEnergy, zetaLiSystem] at h
    exact le_of_eq h
  inv z := ‖z‖ ^ 2
  is_invariant := by
    have h_cons := Classical.choice ((zetaLiFlow_conservative_iff_critical_line hρ0 hρ1).mpr hcrit)
    intro t z
    exact h_cons.modal_energy_preserved t z ()

-- THÉORÈME 49 (Dérive adiabatique contrôlée de l'énergie hors de la droite critique) :
-- Pour tout ρ ∈ ℂ, si le taux de dérive logarithmique vérifie |Re(log(1 - 1/ρ))| ≤ ε,
-- alors l'amplitude ‖(zetaLiFlow ρ).evolve t z‖ vérifie l'encadrement exponentiel
--   exp(-ε |t|) · ‖z‖ ≤ ‖Φ_t(z)‖ ≤ exp(ε |t|) · ‖z‖.
theorem offCritical_liFlow_exponential_confinement
    (ρ : ℂ) {ε : ℝ} (h_rate : |Complex.re (Complex.log (1 - 1 / ρ))| ≤ ε)
    (t : ℝ) (z : ℂ) :
    Real.exp (-ε * |t|) * ‖z‖ ≤ ‖(zetaLiFlow ρ).evolve t z‖ ∧
    ‖(zetaLiFlow ρ).evolve t z‖ ≤ Real.exp (ε * |t|) * ‖z‖ := by
  rw [zetaLiFlow_norm_evolve]
  have h_abs : |t * Complex.re (Complex.log (1 - 1 / ρ))| ≤ ε * |t| := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right h_rate (abs_nonneg t)
  rcases abs_le.mp h_abs with ⟨h_lo, h_hi⟩
  constructor
  · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (norm_nonneg z)
  · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h_hi) (norm_nonneg z)

-- THÉORÈME 50 (Certificat d'Unification des 50 Théorèmes de `ZetaSpectralEquivalences`) :
-- Réunit sans doublon les trois piliers complétés dans ce fichier :
--   1. L'équivalence exacte entre unitarité du flot spectral `zetaLiFlow` et Re(ρ) = 1/2 ;
--   2. La convergence d'Abel de ∑ μ(n) n^(-s) dans Re(s) > θ sous borne de Redheffer |det(R_n)| ≤ C n^θ ;
--   3. La positivité de la distance hilbertienne L²(0, 1) de Nyman–Beurling–Báez-Duarte d_N²(c) ≥ 0.
theorem zeta_50_theorems_unified_certificate :
    (∀ {ρ : ℂ}, ρ ≠ 0 → ρ ≠ 1 →
      (Nonempty (ConservativeSpectralFlow (zetaLiFlow ρ)) ↔ ρ.re = 1 / 2)) ∧
    (∀ {C θ : ℝ}, 0 ≤ C → 0 ≤ θ →
      (∀ k : ℕ, |(redhefferDetSeq k : ℝ)| ≤ C * ((k + 1 : ℕ) : ℝ) ^ θ) →
      ∀ {s : ℂ}, θ < s.re →
        Summable (fun k : ℕ =>
          (redhefferDetSeq k : ℂ) *
            (((k + 1 : ℕ) : ℂ) ^ (-s) - ((k + 2 : ℕ) : ℂ) ^ (-s)))) ∧
    (∀ (c : ℕ → ℝ) (N : ℕ), 0 ≤ baezDuarteDistSq c N) :=
  ⟨fun {_ρ} h0 h1 => zetaLiFlow_conservative_iff_critical_line h0 h1,
   fun {_C} {_θ} hC hθ hg {_s} hs => redheffer_abel_series_summable hC hθ hg hs,
   fun c N => baezDuarteDistSq_nonneg c N⟩

end ZetaSpectralEquivalences

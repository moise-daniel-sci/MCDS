import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Thermodynamique des Horizons Réguliers & Résidu Froid de De Sitter (MCDS)
Module : MCDS.RegularHorizonThermodynamics
Auteur : Moïse DANIEL — Décembre 2026

Ce module certifie formellement sous Lean 4 :
1. La température de Hawking régularisée issue de f(r) = 1 - (r_s r²) / (r³ + ℓ₀³) :
   T_MCDS(r_h, ℓ₀) = C_H · (r_h³ - 2 ℓ₀³) / (r_h (r_h³ + ℓ₀³)).
2. Correspondance classique exacte pour ℓ₀ = 0 : T_MCDS(r_h, 0) = C_H / r_h.
3. Extinction thermique (zéro explosion UV) au rayon de résidu r_h³ = 2 ℓ₀³ :
   T_MCDS = 0 (gel de l'évaporation sur un cœur régulier stable).
4. Finitude et stricte positivité de l'entropie d'aire S_BH = (π r_h²) / (G_eff ℓ₀²).
-/

namespace MCDS.HorizonThermodynamics

/-- Température de Hawking classique : T_class(r_h) = C_H / r_h -/
noncomputable def classicalHawkingTemp (C_H rh : ℝ) : ℝ :=
  C_H / rh

/-- Température de Hawking régularisée par le cœur de de Sitter (échelle ℓ₀ ≥ 0) :
    T_MCDS(r_h, ℓ₀) = C_H · (r_h³ - 2 ℓ₀³) / (r_h (r_h³ + ℓ₀³)) -/
noncomputable def regularizedHawkingTemp (C_H rh ell0 : ℝ) : ℝ :=
  C_H * ((rh ^ 3 - 2 * ell0 ^ 3) / (rh * (rh ^ 3 + ell0 ^ 3)))

/-- Théorème 1 (Correspondance classique à la limite ℓ₀ = 0) :
    Lorsque l'échelle de régularisation s'annule (ℓ₀ = 0), la température
    régularisée restitue identiquement la loi classique de Hawking C_H / r_h. -/
theorem regularized_temp_reduces_to_classical (C_H rh : ℝ) (hrh : rh ≠ 0) :
    regularizedHawkingTemp C_H rh 0 = classicalHawkingTemp C_H rh := by
  unfold regularizedHawkingTemp classicalHawkingTemp
  have h0 : rh ^ 3 - 2 * (0 : ℝ) ^ 3 = rh ^ 3 := by ring
  have h1 : rh * (rh ^ 3 + (0 : ℝ) ^ 3) = rh ^ 4 := by ring
  rw [h0, h1]
  field_simp [hrh]

/-- Théorème 2 (Extinction thermique au résidu froid r_h³ = 2 ℓ₀³) :
    Au rayon critique r_h³ = 2 ℓ₀³, la gravité de surface et la température
    de Hawking régularisée s'annulent exactement (T_MCDS = 0), interdisant
    toute explosion thermique finale. -/
theorem remnant_zero_temperature_no_explosion (C_H rh ell0 : ℝ)
    (h_rem : rh ^ 3 = 2 * ell0 ^ 3) :
    regularizedHawkingTemp C_H rh ell0 = 0 := by
  unfold regularizedHawkingTemp
  rw [h_rem]
  ring

/-- Théorème 3 (Positivité et majoration stricte sous la courbe classique) :
    Pour tout horizon supra-résiduel (r_h³ > 2 ℓ₀³ avec ℓ₀ > 0, r_h > 0, C_H > 0),
    la température régularisée est strictement positive et strictement inférieure
    à la température classique de Hawking : 0 < T_MCDS < T_class. -/
theorem regularized_temp_pos_and_strictly_below_classical
    (C_H rh ell0 : ℝ) (hC : 0 < C_H) (hrh : 0 < rh) (hell : 0 < ell0)
    (h_supra : 2 * ell0 ^ 3 < rh ^ 3) :
    0 < regularizedHawkingTemp C_H rh ell0 ∧
    regularizedHawkingTemp C_H rh ell0 < classicalHawkingTemp C_H rh := by
  unfold regularizedHawkingTemp classicalHawkingTemp
  have hell3_pos : 0 < ell0 ^ 3 := pow_pos hell 3
  have hrh3_pos : 0 < rh ^ 3 := pow_pos hrh 3
  have hnum_pos : 0 < rh ^ 3 - 2 * ell0 ^ 3 := by linarith
  have hsum_pos : 0 < rh ^ 3 + ell0 ^ 3 := by linarith
  have hden_pos : 0 < rh * (rh ^ 3 + ell0 ^ 3) := mul_pos hrh hsum_pos
  constructor
  · exact mul_pos hC (div_pos hnum_pos hden_pos)
  · have h_frac_lt : (rh ^ 3 - 2 * ell0 ^ 3) / (rh * (rh ^ 3 + ell0 ^ 3)) < 1 / rh := by
      rw [div_lt_div_iff₀ hden_pos hrh]
      nlinarith
    have h_mul := mul_lt_mul_of_pos_left h_frac_lt hC
    have h_rhs : C_H * (1 / rh) = C_H / rh := by ring
    linarith

/-- Entropie d'aire de Bekenstein–Hawking régularisée :
    S_BH(r_h) = (π · r_h²) / (G_eff · ℓ₀²) -/
noncomputable def regularHorizonAreaEntropy (pi_val G_eff rh ell0 : ℝ) : ℝ :=
  (pi_val * rh ^ 2) / (G_eff * ell0 ^ 2)

/-- Théorème 4 (Entropie finie et non nulle du résidu froid) :
    Même lorsque la température s'annule sur le résidu (r_h > 0), l'entropie
    d'aire demeure strictement positive et finie (conservation de l'information). -/
theorem remnant_finite_positive_entropy (pi_val G_eff rh ell0 : ℝ)
    (hpi : 0 < pi_val) (hG : 0 < G_eff) (hrh : 0 < rh) (hell : 0 < ell0) :
    0 < regularHorizonAreaEntropy pi_val G_eff rh ell0 := by
  unfold regularHorizonAreaEntropy
  exact div_pos (mul_pos hpi (sq_pos_of_pos hrh)) (mul_pos hG (sq_pos_of_pos hell))

#print axioms regularized_temp_reduces_to_classical
#print axioms remnant_zero_temperature_no_explosion
#print axioms regularized_temp_pos_and_strictly_below_classical
#print axioms remnant_finite_positive_entropy

end MCDS.HorizonThermodynamics

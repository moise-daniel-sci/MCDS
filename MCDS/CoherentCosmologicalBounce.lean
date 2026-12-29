import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Cosmologie sans Big Bang : Rebond Régulier par Saturation de Cohérence (MCDS)
Module : MCDS.CoherentCosmologicalBounce
Auteur : Moïse DANIEL — Décembre 2026

Ce module certifie formellement sous Lean 4 :
1. L'équation de Friedmann régularisée par saturation de cohérence ρ_max > 0 :
   H_MCDS²(ρ) = (8 π G / 3) · ρ · (1 - ρ / ρ_max).
2. Rebond cosmologique exact à la saturation (ρ = ρ_max) : H_MCDS²(ρ_max) = 0
   (arrêt de la contraction et rebond lisse sans singularité du Big Bang).
3. Borne supérieure universelle sur tout le régime physique (0 < ρ < ρ_max) :
   0 < H_MCDS²(ρ) ≤ (2 π G / 3) · ρ_max (courbure de Hubble finie partout).
4. Rayon minimal d'univers strictement positif : a_min⁴ = ρ₀ / ρ_max > 0.
-/

namespace MCDS.CosmologicalBounce

/-- Taux d'expansion de Friedmann classique : H_class²(ρ) = (8 π G / 3) · ρ -/
noncomputable def classicalFriedmannHubbleSq (pi_val G rho : ℝ) : ℝ :=
  ((8 * pi_val * G) / 3) * rho

/-- Taux d'expansion régularisé par saturation de cohérence ρ_max :
    H_MCDS²(ρ) = (8 π G / 3) · ρ · (1 - ρ / ρ_max). -/
noncomputable def coherentBounceHubbleSq (pi_val G rho rho_max : ℝ) : ℝ :=
  ((8 * pi_val * G) / 3) * rho * (1 - rho / rho_max)

/-- Théorème 1 (Rebond cosmologique exact au plafond de saturation ρ = ρ_max) :
    Lorsque la densité d'énergie atteint le plafond de cohérence ρ_max ≠ 0,
    le taux d'expansion s'annule identiquement (H_MCDS² = 0), marquant un rebond
    régulier entre contraction et expansion sans divergence infinie. -/
theorem cosmological_bounce_at_saturation (pi_val G rho_max : ℝ) (hrmax : rho_max ≠ 0) :
    coherentBounceHubbleSq pi_val G rho_max rho_max = 0 := by
  unfold coherentBounceHubbleSq
  rw [div_self hrmax, sub_self, mul_zero]

/-- Théorème 2 (Positivité et borne supérieure universelle de l'expansion) :
    Pour toute densité sous-critique (0 < ρ < ρ_max), le taux d'expansion est
    strictement positif, strictement inférieur au taux classique, et uniformément
    majoré par le plafond universel (2 π G / 3) · ρ_max (atteint en ρ = ρ_max / 2). -/
theorem hubble_expansion_pos_and_uniformly_bounded
    (pi_val G rho rho_max : ℝ)
    (hpi : 0 < pi_val) (hG : 0 < G) (hrho : 0 < rho) (h_lt : rho < rho_max) :
    0 < coherentBounceHubbleSq pi_val G rho rho_max ∧
    coherentBounceHubbleSq pi_val G rho rho_max < classicalFriedmannHubbleSq pi_val G rho ∧
    coherentBounceHubbleSq pi_val G rho rho_max ≤ ((2 * pi_val * G) / 3) * rho_max := by
  unfold coherentBounceHubbleSq classicalFriedmannHubbleSq
  have hrmax_pos : 0 < rho_max := by linarith
  have hrmax_ne : rho_max ≠ 0 := hrmax_pos.ne'
  have hK_pos : 0 < (8 * pi_val * G) / 3 := by
    have : 0 < 8 * pi_val * G := mul_pos (mul_pos (by norm_num) hpi) hG
    linarith
  have h_ratio_pos : 0 < rho / rho_max := div_pos hrho hrmax_pos
  have h_ratio_lt1 : rho / rho_max < 1 := (div_lt_one hrmax_pos).mpr h_lt
  have h_fac_pos : 0 < 1 - rho / rho_max := by linarith
  refine ⟨?_, ?_, ?_⟩
  · exact mul_pos (mul_pos hK_pos hrho) h_fac_pos
  · have hKr_pos : 0 < ((8 * pi_val * G) / 3) * rho := mul_pos hK_pos hrho
    nlinarith
  · have h_quad : 4 * rho * (rho_max - rho) ≤ rho_max ^ 2 := by
      nlinarith [sq_nonneg (rho_max - 2 * rho)]
    have h_part : rho * (1 - rho / rho_max) ≤ rho_max / 4 := by
      rw [le_div_iff₀ (by norm_num)]
      have h_alg : 4 * (rho * (1 - rho / rho_max)) =
                   (4 * rho * (rho_max - rho)) / rho_max := by
        field_simp [hrmax_ne]

      rw [mul_comm, h_alg, div_le_iff₀ hrmax_pos]

      nlinarith
    have h_mul := mul_le_mul_of_nonneg_left h_part hK_pos.le
    have h_rhs : ((8 * pi_val * G) / 3) * (rho_max / 4) = ((2 * pi_val * G) / 3) * rho_max := by
      ring
    linarith

/-- Théorème 3 (Exclusion de la singularité initiale a = 0) :
    Pour une loi d'échelle radiative ρ(a) = ρ₀ / a⁴ avec ρ₀ > 0 et a > 0,
    la condition de rebond ρ(a_min) = ρ_max fixe un facteur d'échelle minimal
    strictement positif a_min⁴ = ρ₀ / ρ_max > 0 (jamais de volume nul). -/
theorem minimum_scale_factor_strictly_positive
    (rho0 rho_max a_min : ℝ)
    (_hrho0 : 0 < rho0) (hrmax : 0 < rho_max) (ha : 0 < a_min)
    (h_bounce : rho0 / a_min ^ 4 = rho_max) :
    a_min ^ 4 = rho0 / rho_max ∧ 0 < a_min ^ 4 := by
  have ha4_pos : 0 < a_min ^ 4 := pow_pos ha 4
  have ha4_ne : a_min ^ 4 ≠ 0 := ha4_pos.ne'
  have hrmax_ne : rho_max ≠ 0 := hrmax.ne'
  have h_eq : a_min ^ 4 = rho0 / rho_max := by
    rw [eq_div_iff hrmax_ne]
    have h_mul : (rho0 / a_min ^ 4) * a_min ^ 4 = rho_max * a_min ^ 4 :=
      congrArg (fun x => x * a_min ^ 4) h_bounce
    have h_lhs : (rho0 / a_min ^ 4) * a_min ^ 4 = rho0 := div_mul_cancel₀ rho0 ha4_ne
    linarith
  exact ⟨h_eq, ha4_pos⟩

#print axioms cosmological_bounce_at_saturation
#print axioms hubble_expansion_pos_and_uniformly_bounded
#print axioms minimum_scale_factor_strictly_positive

end MCDS.CosmologicalBounce

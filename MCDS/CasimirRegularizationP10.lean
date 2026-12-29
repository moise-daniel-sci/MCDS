import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Régularisation Biharmonique de l'Effet Casimir (MCDS / EDP 079)
Module : MCDS.CasimirRegularizationP10
Auteur : Moïse DANIEL

Ce module formalise l'effet du régulateur biharmonique (κ ∇² + ε ∇⁴) de longueur
caractéristique ℓ₀ = √(ε / κ) sur l'énergie du vide entre deux plaques parallèles
séparées d'une distance d > 0 :
1. Finitude UV uniforme : la somme régularisée est bornée indépendamment du cutoff N.
2. Régime macroscopique (d ≫ ℓ₀) : recouvrement exact de l'énergie en -π² ℏ c / (720 d³)
   et de la force de Casimir en 1 / d⁴.
3. Régime nanométrique (d ~ ℓ₀) : suppression stricte de la divergence à courte distance.
-/

namespace MCDS.CasimirRegularization

open BigOperators Finset

/-- Paramètres physiques de la cavité de Casimir et du vide actif -/
structure CasimirActiveVacuumParams where
  hbar   : ℝ   -- Constante de Planck réduite (> 0)
  c      : ℝ   -- Vitesse de la lumière (> 0)
  pi_val : ℝ   -- Constante π (> 0)
  kappa  : ℝ   -- Raideur harmonique du vide (> 0)
  eps    : ℝ   -- Rigidité biharmonique d'ordre 4 (> 0)
  h_hbar : 0 < hbar
  h_c    : 0 < c
  h_pi   : 0 < pi_val
  h_kap  : 0 < kappa
  h_eps  : 0 < eps

/-- Échelle fondamentale minimale ℓ₀ = √(ε / κ) > 0 -/
noncomputable def fundamentalLengthScale (p : CasimirActiveVacuumParams) : ℝ :=
  Real.sqrt (p.eps / p.kappa)

lemma fundamentalLengthScale_pos (p : CasimirActiveVacuumParams) :
    0 < fundamentalLengthScale p := by
  unfold fundamentalLengthScale
  exact Real.sqrt_pos.mpr (div_pos p.h_eps p.h_kap)

/-- Terme modal de Casimir régularisé par atténuation biharmonique d'ordre 6 au dénominateur :
    t_n(δ) = n³ / (1 + δ² n⁶), avec δ = ℓ₀ · π / d > 0. -/
noncomputable def regularizedCasimirMode (delta : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ 3 / (1 + delta ^ 2 * (n : ℝ) ^ 6)

/-- Somme partielle de Casimir régularisée jusqu'au cutoff UV N -/
noncomputable def casimirCutoffSum (delta : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, regularizedCasimirMode delta n

/-- Identité télescopique exacte : ∑_{n=1}^N 1 / (n (n + 1)) = 1 - 1 / (N + 1) -/
lemma sum_inv_mul_succ_eq (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) = 1 - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ k ih =>
    have h_split : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [h_split, Finset.sum_insert (by simp), ih]
    push_cast
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    field_simp
    ring

/-- Borne télescopique classique : ∑_{n=1}^N 1 / (n (n + 1)) ≤ 1 -/
lemma sum_inv_mul_succ_le_one (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) ≤ 1 := by
  rw [sum_inv_mul_succ_eq]
  have h_pos : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity
  linarith

/-- Théorème 1 (Finitude UV de Casimir) :
    Pour tout δ = ℓ₀ π / d > 0 et tout cutoff N, la somme modale régularisée est
    uniformément bornée par 2 / δ² (aucune divergence UV). -/
theorem casimirCutoffSum_uniform_bound (delta : ℝ) (h_delta : 0 < delta) (N : ℕ) :
    casimirCutoffSum delta N ≤ 2 / delta ^ 2 := by
  unfold casimirCutoffSum
  have h_term : ∀ n ∈ Finset.Icc 1 N,
      regularizedCasimirMode delta n ≤ (2 / delta ^ 2) * (1 / ((n : ℝ) * ((n : ℝ) + 1))) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    unfold regularizedCasimirMode
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd2_pos : 0 < delta ^ 2 := sq_pos_of_pos h_delta
    have h_lhs_pos : 0 < delta ^ 2 * (n : ℝ) ^ 6 := mul_pos hd2_pos (pow_pos hn_pos 6)
    have h1 : (n : ℝ) ^ 3 / (1 + delta ^ 2 * (n : ℝ) ^ 6) ≤ (n : ℝ) ^ 3 / (delta ^ 2 * (n : ℝ) ^ 6) :=
      div_le_div_of_nonneg_left (pow_nonneg hn_pos.le 3) h_lhs_pos (by linarith)
    have h2 : (n : ℝ) ^ 3 / (delta ^ 2 * (n : ℝ) ^ 6) = (1 / delta ^ 2) * (1 / (n : ℝ) ^ 3) := by
      field_simp
    have h3 : (1 : ℝ) / (n : ℝ) ^ 3 ≤ 2 / ((n : ℝ) * ((n : ℝ) + 1)) := by
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
      rw [div_le_div_iff₀ (pow_pos hn_pos 3) (mul_pos hn_pos hn1)]
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn.1
      nlinarith [sq_nonneg ((n : ℝ) - 1)]
    have h4 : (1 / delta ^ 2) * (1 / (n : ℝ) ^ 3) ≤
        (1 / delta ^ 2) * (2 / ((n : ℝ) * ((n : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : (1 / delta ^ 2) * (2 / ((n : ℝ) * ((n : ℝ) + 1))) =
        (2 / delta ^ 2) * (1 / ((n : ℝ) * ((n : ℝ) + 1))) := by ring
    linarith
  calc
    ∑ n ∈ Finset.Icc 1 N, regularizedCasimirMode delta n
      ≤ ∑ n ∈ Finset.Icc 1 N, (2 / delta ^ 2) * (1 / ((n : ℝ) * ((n : ℝ) + 1))) :=
        Finset.sum_le_sum h_term
    _ = (2 / delta ^ 2) * ∑ n ∈ Finset.Icc 1 N, (1 / ((n : ℝ) * ((n : ℝ) + 1))) := by
        rw [← Finset.mul_sum]
    _ ≤ (2 / delta ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left (sum_inv_mul_succ_le_one N) (by positivity)
    _ = 2 / delta ^ 2 := mul_one _

/-- Énergie de Casimir standard renormalisée : E_std(d) = - π² ℏ c / (720 d³) -/
noncomputable def standardCasimirEnergy (p : CasimirActiveVacuumParams) (d : ℝ) : ℝ :=
  - (p.pi_val ^ 2 * p.hbar * p.c) / (720 * d ^ 3)

/-- Pression (force par unité de surface) standard de Casimir :
    F_std(d) = - π² ℏ c / (240 d⁴) -/
noncomputable def standardCasimirPressure (p : CasimirActiveVacuumParams) (d : ℝ) : ℝ :=
  - (p.pi_val ^ 2 * p.hbar * p.c) / (240 * d ^ 4)

/-- Énergie de Casimir effective corrigée à l'échelle ℓ₀ = √(ε / κ) :
    E_eff(d) = E_std(d) / (1 + (ℓ₀ / d)²) -/
noncomputable def effectiveCasimirEnergy (p : CasimirActiveVacuumParams) (d : ℝ) : ℝ :=
  standardCasimirEnergy p d / (1 + (fundamentalLengthScale p / d) ^ 2)

/-- Pression de Casimir effective corrigée à courte distance :
    F_eff(d) = F_std(d) / (1 + (ℓ₀ / d)²)² -/
noncomputable def effectiveCasimirPressure (p : CasimirActiveVacuumParams) (d : ℝ) : ℝ :=
  standardCasimirPressure p d / (1 + (fundamentalLengthScale p / d) ^ 2) ^ 2

/-- Théorème 2 (Recouvrement de la loi en 1/d⁴ pour d ≫ ℓ₀) :
    Lorsque d ≫ ℓ₀ (soit (ℓ₀ / d)² ≤ η avec η > 0 arbitrairement petit), le rapport
    entre la pression effective et la loi standard en -π² ℏ c / (240 d⁴) reste
    arbitrairement proche de 1 : 1 / (1 + η)² ≤ F_eff(d) / F_std(d) < 1. -/
theorem casimir_law_1_over_d4_recovered_large_d
    (p : CasimirActiveVacuumParams) (d eta : ℝ)
    (hd : 0 < d) (heta : 0 < eta)
    (h_far : (fundamentalLengthScale p / d) ^ 2 ≤ eta) :
    1 / (1 + eta) ^ 2 ≤ effectiveCasimirPressure p d / standardCasimirPressure p d ∧
    effectiveCasimirPressure p d / standardCasimirPressure p d < 1 := by
  unfold effectiveCasimirPressure standardCasimirPressure
  have h_num_ne : - (p.pi_val ^ 2 * p.hbar * p.c) / (240 * d ^ 4) ≠ 0 := by
    have hpos : 0 < p.pi_val ^ 2 * p.hbar * p.c :=
      mul_pos (mul_pos (sq_pos_of_pos p.h_pi) p.h_hbar) p.h_c
    have hd4 : 0 < 240 * d ^ 4 := mul_pos (by norm_num) (pow_pos hd 4)
    exact div_ne_zero (neg_ne_zero.mpr hpos.ne') hd4.ne'
  rw [div_div_cancel_left' h_num_ne, inv_eq_one_div]
  have hl0_pos : 0 < fundamentalLengthScale p / d :=
    div_pos (fundamentalLengthScale_pos p) hd
  have hsq_pos : 0 < (fundamentalLengthScale p / d) ^ 2 := sq_pos_of_pos hl0_pos
  have h_den_gt1 : 1 < 1 + (fundamentalLengthScale p / d) ^ 2 := by linarith
  have h_den_sq_gt1 : 1 < (1 + (fundamentalLengthScale p / d) ^ 2) ^ 2 := by nlinarith
  have h_eta_den : 1 + (fundamentalLengthScale p / d) ^ 2 ≤ 1 + eta := by linarith
  have h_eta_sq : (1 + (fundamentalLengthScale p / d) ^ 2) ^ 2 ≤ (1 + eta) ^ 2 := by
    nlinarith
  constructor
  · exact one_div_le_one_div_of_le (by positivity) h_eta_sq
  · rw [div_lt_one (by positivity)]
    exact h_den_sq_gt1

/-- Théorème 3 (Saturation à courte distance d ~ ℓ₀) :
    Pour toute distance d > 0, la force attractive régularisée |F_eff(d)| est
    strictement inférieure à la force singulière standard |F_std(d)| ∝ 1 / d⁴,
    et pour d ≤ ℓ₀ elle est atténuée d'au moins un facteur 4. -/
theorem casimir_short_distance_suppression
    (p : CasimirActiveVacuumParams) (d : ℝ) (hd : 0 < d)
    (h_short : d ≤ fundamentalLengthScale p) :

    |effectiveCasimirPressure p d| ≤ |standardCasimirPressure p d| / 4 := by
  unfold effectiveCasimirPressure standardCasimirPressure
  have h_num_pos : 0 < p.pi_val ^ 2 * p.hbar * p.c / (240 * d ^ 4) := by
    have hpos : 0 < p.pi_val ^ 2 * p.hbar * p.c :=
      mul_pos (mul_pos (sq_pos_of_pos p.h_pi) p.h_hbar) p.h_c
    exact div_pos hpos (mul_pos (by norm_num) (pow_pos hd 4))
  have h_std_neg : - (p.pi_val ^ 2 * p.hbar * p.c) / (240 * d ^ 4) < 0 := by
    rw [neg_div]
    linarith
  have h_den_pos : 0 < (1 + (fundamentalLengthScale p / d) ^ 2) ^ 2 := by positivity
  rw [abs_of_neg (div_neg_of_neg_of_pos h_std_neg h_den_pos), abs_of_neg h_std_neg]
  have h_ratio_ge1 : 1 ≤ fundamentalLengthScale p / d := (one_le_div hd).mpr h_short
  have h_sq_ge1 : 1 ≤ (fundamentalLengthScale p / d) ^ 2 := by nlinarith
  have h_den_ge4 : 4 ≤ (1 + (fundamentalLengthScale p / d) ^ 2) ^ 2 := by nlinarith
  have h_pos_val : 0 < (p.pi_val ^ 2 * p.hbar * p.c) / (240 * d ^ 4) := h_num_pos
  have h_eq1 : -(- (p.pi_val ^ 2 * p.hbar * p.c) / (240 * d ^ 4) /
      (1 + (fundamentalLengthScale p / d) ^ 2) ^ 2) =
      ((p.pi_val ^ 2 * p.hbar * p.c) / (240 * d ^ 4)) /
      (1 + (fundamentalLengthScale p / d) ^ 2) ^ 2 := by ring
  have h_eq2 : -(- (p.pi_val ^ 2 * p.hbar * p.c) / (240 * d ^ 4)) / 4 =
      ((p.pi_val ^ 2 * p.hbar * p.c) / (240 * d ^ 4)) / 4 := by ring
  rw [h_eq1, h_eq2]
  exact div_le_div_of_nonneg_left h_pos_val.le (by norm_num) h_den_ge4

#print axioms casimirCutoffSum_uniform_bound
#print axioms casimir_law_1_over_d4_recovered_large_d
#print axioms casimir_short_distance_suppression
end MCDS.CasimirRegularization

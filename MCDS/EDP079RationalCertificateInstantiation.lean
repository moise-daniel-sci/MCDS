import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace MCDS.EDP079RationalCertificateInstantiation

open Set

/-- Déterminant de Hurwitz H₃ d'un polynôme quartique X⁴ + c₃ X³ + c₂ X² + c₁ X + c₀ -/
def routhHurwitzDet3 (c₃ c₂ c₁ c₀ : ℝ) : ℝ :=
  c₁ * c₂ * c₃ - c₁ ^ 2 - c₀ * c₃ ^ 2

/-- Théorème VIII.1 (Identité algébrique exacte de Routh-Hurwitz) :
    Pour toute factorisation en deux modes quadratiques (X² + p₁ X + q₁)(X² + p₂ X + q₂),
    le déterminant de Hurwitz H₃ se factorise en une somme de produits positifs :
      H₃ = p₁ p₂ ((q₁ - q₂)² + (p₁ + p₂)(p₁ q₂ + p₂ q₁)). -/
theorem routh_hurwitz_quartic_identity (p₁ q₁ p₂ q₂ : ℝ) :
    let c₃ := p₁ + p₂
    let c₂ := q₁ + q₂ + p₁ * p₂
    let c₁ := p₁ * q₂ + p₂ * q₁
    let c₀ := q₁ * q₂
    routhHurwitzDet3 c₃ c₂ c₁ c₀ =
      p₁ * p₂ * ((q₁ - q₂) ^ 2 + (p₁ + p₂) * (p₁ * q₂ + p₂ * q₁)) := by
  dsimp [routhHurwitzDet3]
  ring

/-- Corollaire VIII.2 (Certificat algébrique d'instabilité par Routh-Hurwitz) :
    Si une factorisation quadratique est stable au sens large (p₁ ≥ 0, p₂ ≥ 0, q₁ ≥ 0, q₂ ≥ 0),
    alors H₃ ≥ 0. Par contraposée, H₃  3 et la coercivité K ≥ 10 π⁴ M (Phase I),
    la condition énergétique de restabilisation (6500)² ≤ 10 π⁶ ν² (Phase IV)
    est satisfaite dès que ν ≥ 77. -/
theorem kappa6500_high_viscosity_rational_bound
    (pi_low nu : ℝ)
    (hpi : (3 : ℝ) ≤ pi_low)
    (hnu : (77 : ℝ) ≤ nu) :
    (6500 : ℝ) ^ 2 ≤ 10 * pi_low ^ 6 * nu ^ 2 := by
  have hpi6 : (3 : ℝ) ^ 6 ≤ pi_low ^ 6 := pow_le_pow_left₀ (by norm_num) hpi 6
  have hnu2 : (77 : ℝ) ^ 2 ≤ nu ^ 2 := pow_le_pow_left₀ (by norm_num) hnu 2
  have h1 : (6500 : ℝ) ^ 2 ≤ 10 * (3 : ℝ) ^ 6 * (77 : ℝ) ^ 2 := by norm_num
  have h2 : 10 * (3 : ℝ) ^ 6 * (77 : ℝ) ^ 2 ≤ 10 * pi_low ^ 6 * (77 : ℝ) ^ 2 := by
    nlinarith
  have h3 : 10 * pi_low ^ 6 * (77 : ℝ) ^ 2 ≤ 10 * pi_low ^ 6 * nu ^ 2 := by
    have hpos : 0 ≤ 10 * pi_low ^ 6 := by positivity
    exact mul_le_mul_of_nonneg_left hnu2 hpos
  linarith

/-- Structure d'encadrement rationnel certifié du taux de croissance dominant σ(ν) à κ = 6500 -/
structure Kappa6500RationalEnclosure (sigma : ℝ → ℝ) : Prop where
  sigma_continuous : Continuous sigma
  /-- Encadrement rationnel à ν = 0 : σ(0) ∈ [-2/5, -3/10] (cible numérique : -0,349) -/
  zero_lower : (-2 / 5 : ℝ) ≤ sigma 0
  zero_upper : sigma 0 ≤ (-3 / 10 : ℝ)
  /-- Encadrement rationnel à ν = 1 : σ(1) ∈ [5/4, 7/5] (cible numérique : +1,33) -/
  one_lower : (5 / 4 : ℝ) ≤ sigma 1
  one_upper : sigma 1 ≤ (7 / 5 : ℝ)
  /-- Restabilisation analytique certifiée pour tout ν ≥ 77 -/
  high_viscosity_stable : ∀ nu : ℝ, (77 : ℝ) ≤ nu → sigma nu < 0

/-- Théorème VIII.4 (Instanciation concrète de la fenêtre réentrante de l'EDP 079 à κ = 6500) :
    À partir des encadrements rationnels σ(0) ≤ -3/10, σ(1) ≥ 5/4 et de la borne ν ≥ 77,
    Lean certifie l'existence effective de deux seuils critiques ν₁ et ν₂ tels que :
      0 < ν₁ < 1 < ν₂ < 77   avec   σ(ν₁) = 0   et   σ(ν₂) = 0. -/
theorem edp079_kappa6500_certified_reentrant_window
    (sigma : ℝ → ℝ)
    (henc : Kappa6500RationalEnclosure sigma) :
    ∃ nu₁ nu₂ : ℝ,
      0 < nu₁ ∧ nu₁ < 1 ∧ 1 < nu₂ ∧ nu₂ < 77 ∧
      sigma nu₁ = 0 ∧ sigma nu₂ = 0 := by
  have hs0 : sigma 0 < 0 := lt_of_le_of_lt henc.zero_upper (by norm_num)
  have hs1 : 0 < sigma 1 := lt_of_lt_of_le (by norm_num) henc.one_lower
  have hs77 : sigma 77 < 0 := henc.high_viscosity_stable 77 (le_refl 77)
  -- 1. Première traversée ν₁ ∈ ]0, 1[
  have hivt1 : (0 : ℝ) ∈ Icc (sigma 0) (sigma 1) := ⟨le_of_lt hs0, le_of_lt hs1⟩
  obtain ⟨nu₁, hnu₁_mem, hnu₁_zero⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) henc.sigma_continuous.continuousOn hivt1
  have hnu₁_pos : 0 < nu₁ := by
    rcases eq_or_lt_of_le hnu₁_mem.1 with h0 | hgt
    · rw [← h0] at hnu₁_zero
      linarith
    · exact hgt
  have hnu₁_lt_one : nu₁ < 1 := by
    rcases eq_or_lt_of_le hnu₁_mem.2 with h1 | hlt
    · rw [h1] at hnu₁_zero
      linarith
    · exact hlt
  -- 2. Seconde traversée ν₂ ∈ ]1, 77[
  have hivt2 : (0 : ℝ) ∈ Icc (sigma 77) (sigma 1) := ⟨le_of_lt hs77, le_of_lt hs1⟩
  obtain ⟨nu₂, hnu₂_mem, hnu₂_zero⟩ :=
    intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 77) henc.sigma_continuous.continuousOn hivt2
  have hone_lt_nu₂ : 1 < nu₂ := by
    rcases eq_or_lt_of_le hnu₂_mem.1 with h1 | hgt
    · rw [← h1] at hnu₂_zero
      linarith
    · exact hgt
  have hnu₂_lt_77 : nu₂ < 77 := by
    rcases eq_or_lt_of_le hnu₂_mem.2 with h77 | hlt
    · rw [h77] at hnu₂_zero
      linarith
    · exact hlt
  exact ⟨nu₁, nu₂, hnu₁_pos, hnu₁_lt_one, hone_lt_nu₂, hnu₂_lt_77, hnu₁_zero, hnu₂_zero⟩

#print axioms routh_hurwitz_quartic_identity
#print axioms kappa6500_high_viscosity_rational_bound
#print axioms edp079_kappa6500_certified_reentrant_window

end MCDS.EDP079RationalCertificateInstantiation

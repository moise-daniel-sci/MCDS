import Mathlib.Topology.Order.IntermediateValue
import MCDS.EDP079FundamentalMatrixBridge
import MCDS.EDP079CriticalThresholdPhaseIII
import MCDS.EDP079RationalCertificateInstantiation

namespace MCDS.EDP079ReentrantWindowPhaseIV

open MCDS.EDP079FundamentalMatrixBridge
open MCDS.EDP079CriticalThresholdPhaseIII
open MCDS.EDP079RationalCertificateInstantiation

/-!
# PHASE IV : Fenêtre réentrante à κ = 6500 (ν₁ et ν₂) et unicité de la double traversée

Ce module autonome certifie :
1. L'extraction directe de la double traversée `0 < ν₁ < 1 < ν₂ < 77` à `κ = 6500`
   issue de `edp079_kappa6500_certified_reentrant_window`,
2. Le théorème continu général de double traversée neutre `[ν_a, ν_b, ν_c]`
   (`σ(ν_a) < 0`, `σ(ν_b) > 0`, `σ(ν_c) < 0`),
3. L'unicité stricte de la fenêtre réentrante `(ν₁, ν₂)` dès que le taux de croissance
   principal `σ(ν)` est strictement croissant sur `[ν_a, ν_b]` et strictement décroissant
   sur `[ν_b, ν_c]`, excluant toute traversée parasite supplémentaire.
-/

/-- [PHASE IV.1] Certificat rationnel de double traversée à κ = 6500 :
    existence de `0 < ν₁ < 1 < ν₂ < 77` annulant le taux de croissance dominant
    de l'EDP 079 à transport fixe `κ = 6500`. -/
theorem reentrant_window_kappa6500_certified
    (sigma : ℝ → ℝ) (henc : Kappa6500RationalEnclosure sigma) :
    ∃ (nu1 nu2 : ℝ), 0 < nu1 ∧ nu1 < 1 ∧ 1 < nu2 ∧ nu2 < 77 ∧
      sigma nu1 = 0 ∧ sigma nu2 = 0 :=
  edp079_kappa6500_certified_reentrant_window sigma henc

/-- [PHASE IV.2 — THÉORÈME CONTINU DE DOUBLE TRAVERSÉE NEUTRE]
    Pour toute branche spectrale continue `sigma : ℝ → ℝ` sur `[ν_a, ν_c]`
    avec `ν_a < ν_b < ν_c` telle que `sigma ν_a < 0`, `0 < sigma ν_b` et `sigma ν_c < 0`,
    il existe deux traversées neutres `ν₁ ∈ (ν_a, ν_b)` et `ν₂ ∈ (ν_b, ν_c)`
    telles que `sigma ν₁ = 0` et `sigma ν₂ = 0`. -/
theorem continuous_double_neutral_crossing
    (sigma : ℝ → ℝ) {nu_a nu_b nu_c : ℝ}
    (hab : nu_a < nu_b) (hbc : nu_b < nu_c)
    (hcont : ContinuousOn sigma (Set.Icc nu_a nu_c))
    (ha : sigma nu_a < 0) (hb : 0 < sigma nu_b) (hc : sigma nu_c < 0) :
    ∃ (nu1 nu2 : ℝ),
      nu_a < nu1 ∧ nu1 < nu_b ∧
      nu_b < nu2 ∧ nu2 < nu_c ∧
      sigma nu1 = 0 ∧ sigma nu2 = 0 := by
  have hcont1 : ContinuousOn sigma (Set.Icc nu_a nu_b) :=
    hcont.mono (Set.Icc_subset_Icc_right (le_of_lt hbc))
  have hcont2 : ContinuousOn sigma (Set.Icc nu_b nu_c) :=
    hcont.mono (Set.Icc_subset_Icc_left (le_of_lt hab))
  obtain ⟨nu1, hnu1_mem, hnu1_zero⟩ :=
    intermediate_value_Icc (le_of_lt hab) hcont1 ⟨le_of_lt ha, le_of_lt hb⟩
  obtain ⟨nu2, hnu2_mem, hnu2_zero⟩ :=
    intermediate_value_Icc' (le_of_lt hbc) hcont2 ⟨le_of_lt hc, le_of_lt hb⟩
  have hnu1_gt : nu_a < nu1 := by
    rcases eq_or_lt_of_le hnu1_mem.1 with rfl | hlt
    · linarith
    · exact hlt
  have hnu1_lt : nu1 < nu_b := by
    rcases eq_or_lt_of_le hnu1_mem.2 with heq | hlt
    · rw [heq] at hnu1_zero; linarith
    · exact hlt
  have hnu2_gt : nu_b < nu2 := by
    rcases eq_or_lt_of_le hnu2_mem.1 with rfl | hlt
    · linarith
    · exact hlt
  have hnu2_lt : nu2 < nu_c := by
    rcases eq_or_lt_of_le hnu2_mem.2 with heq | hlt
    · rw [heq] at hnu2_zero; linarith
    · exact hlt
  exact ⟨nu1, nu2, hnu1_gt, hnu1_lt, hnu2_gt, hnu2_lt, hnu1_zero, hnu2_zero⟩

/-- [PHASE IV.3 — UNICITÉ DE LA FENÊTRE RÉENTRANTE ET EXCLUSION D'AUTRES TRAVERSÉES]
    Sous les hypothèses de double traversée ci-dessus, si de plus `sigma` est strictement
    croissante sur `[ν_a, ν_b]` et strictement décroissante sur `[ν_b, ν_c]`, alors :
    1. Les deux seuils neutres `ν₁ ∈ (ν_a, ν_b)` et `ν₂ ∈ (ν_b, ν_c)` sont uniques,
    2. L'ensemble des modes instables sur `[ν_a, ν_c]` coïncide exactement avec
       l'intervalle ouvert `(ν₁, ν₂)` : `0 < sigma ν ↔ ν₁ < ν ∧ ν < ν₂`. -/
theorem reentrant_window_uniqueness_and_sign_characterization
    (sigma : ℝ → ℝ) {nu_a nu_b nu_c : ℝ}
    (hab : nu_a < nu_b) (hbc : nu_b < nu_c)
    (hcont : ContinuousOn sigma (Set.Icc nu_a nu_c))
    (ha : sigma nu_a < 0) (hb : 0 < sigma nu_b) (hc : sigma nu_c < 0)
    (hmono_inc : StrictMonoOn sigma (Set.Icc nu_a nu_b))
    (hmono_dec : StrictAntiOn sigma (Set.Icc nu_b nu_c)) :
    ∃! p : ℝ × ℝ,
      nu_a < p.1 ∧ p.1 < nu_b ∧
      nu_b < p.2 ∧ p.2 < nu_c ∧
      sigma p.1 = 0 ∧ sigma p.2 = 0 ∧
      (∀ nu ∈ Set.Icc nu_a nu_c, 0 < sigma nu ↔ p.1 < nu ∧ nu < p.2) := by
  obtain ⟨nu1, nu2, h1a, h1b, h2b, h2c, hz1, hz2⟩ :=
    continuous_double_neutral_crossing sigma hab hbc hcont ha hb hc
  have h1_mem : nu1 ∈ Set.Icc nu_a nu_b := ⟨le_of_lt h1a, le_of_lt h1b⟩
  have h2_mem : nu2 ∈ Set.Icc nu_b nu_c := ⟨le_of_lt h2b, le_of_lt h2c⟩
  refine ⟨(nu1, nu2), ⟨h1a, h1b, h2b, h2c, hz1, hz2, ?_⟩, ?_⟩
  · intro nu hnu
    constructor
    · intro hpos
      by_cases h_le_b : nu ≤ nu_b
      · have hnu_mem : nu ∈ Set.Icc nu_a nu_b := ⟨hnu.1, h_le_b⟩
        have h1_lt : nu1 < nu := by
          by_contra h_le
          push Not at h_le
          rcases eq_or_lt_of_le h_le with rfl | hlt
          · linarith
          · have := hmono_inc hnu_mem h1_mem hlt
            linarith
        exact ⟨h1_lt, lt_of_le_of_lt h_le_b h2b⟩
      · push Not at h_le_b
        have hnu_mem : nu ∈ Set.Icc nu_b nu_c := ⟨le_of_lt h_le_b, hnu.2⟩
        have h2_gt : nu < nu2 := by
          by_contra h_ge
          push Not at h_ge
          rcases eq_or_lt_of_le h_ge with rfl | hgt
          · linarith
          · have := hmono_dec h2_mem hnu_mem hgt
            linarith
        exact ⟨lt_trans h1b h_le_b, h2_gt⟩
    · rintro ⟨h_gt1, h_lt2⟩
      by_cases h_le_b : nu ≤ nu_b
      · have hnu_mem : nu ∈ Set.Icc nu_a nu_b := ⟨hnu.1, h_le_b⟩
        have := hmono_inc h1_mem hnu_mem h_gt1
        linarith
      · push Not at h_le_b
        have hnu_mem : nu ∈ Set.Icc nu_b nu_c := ⟨le_of_lt h_le_b, hnu.2⟩
        have := hmono_dec hnu_mem h2_mem h_lt2
        linarith
  · rintro ⟨u1, u2⟩ ⟨hu1a, hu1b, hu2b, hu2c, huz1, huz2, _⟩
    have hu1_mem : u1 ∈ Set.Icc nu_a nu_b := ⟨le_of_lt hu1a, le_of_lt hu1b⟩
    have hu2_mem : u2 ∈ Set.Icc nu_b nu_c := ⟨le_of_lt hu2b, le_of_lt hu2c⟩
    have heq1 : u1 = nu1 := by
      rcases lt_trichotomy u1 nu1 with hlt | rfl | hgt
      · have := hmono_inc hu1_mem h1_mem hlt; linarith
      · rfl
      · have := hmono_inc h1_mem hu1_mem hgt; linarith
    have heq2 : u2 = nu2 := by
      rcases lt_trichotomy u2 nu2 with hlt | rfl | hgt
      · have := hmono_dec hu2_mem h2_mem hlt; linarith
      · rfl
      · have := hmono_dec h2_mem hu2_mem hgt; linarith
    exact Prod.ext heq1 heq2

end MCDS.EDP079ReentrantWindowPhaseIV
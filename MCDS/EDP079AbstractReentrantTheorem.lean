import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

namespace MCDS.EDP079AbstractReentrantTheorem

open Set

/-- Théorème VII.1 (Théorème abstrait de double traversée neutre — Fenêtre réentrante) :
    Soit σ : ℝ → ℝ une fonction continue représentant le taux de croissance spectral
    dominant Re(λ(ν)) en fonction de la viscosité ν.
    Si :
      1. Le système est spectralement stable à viscosité nulle : σ(0) < 0,
      2. Il existe une viscosité intermédiaire ν_mid > 0 où le système est instable : σ(ν_mid) > 0,
      3. Il existe une forte viscosité ν_high > ν_mid où le système redevient stable : σ(ν_high) < 0,
    alors il existe nécessairement au moins deux seuils critiques ν₁ < ν₂ (avec 0 < ν₁ < ν_mid < ν₂ < ν_high)
    où la valeur propre traverse l'axe imaginaire (σ(ν₁) = 0 et σ(ν₂) = 0). -/
theorem exists_two_neutral_crossings
    (sigma : ℝ → ℝ)
    (hcont : Continuous sigma)
    (nu_mid nu_high : ℝ)
    (hpos_mid : 0 < nu_mid)
    (hlt_high : nu_mid < nu_high)
    (hstable_zero : sigma 0 < 0)
    (hunstable_mid : 0 < sigma nu_mid)
    (hstable_high : sigma nu_high < 0) :
    ∃ nu₁ nu₂ : ℝ,
      0 < nu₁ ∧ nu₁ < nu_mid ∧ nu_mid < nu₂ ∧ nu₂ < nu_high ∧
      sigma nu₁ = 0 ∧ sigma nu₂ = 0 := by
  -- 1. Première traversée ν₁ ∈ [0, ν_mid] par le théorème des valeurs intermédiaires
  have hivt1 : (0 : ℝ) ∈ Icc (sigma 0) (sigma nu_mid) :=
    ⟨le_of_lt hstable_zero, le_of_lt hunstable_mid⟩
  obtain ⟨nu₁, hnu₁_mem, hnu₁_zero⟩ :=
    intermediate_value_Icc (le_of_lt hpos_mid) hcont.continuousOn hivt1
  -- Exclusion des bornes 0 et ν_mid
  have hnu₁_pos : 0 < nu₁ := by
    rcases eq_or_lt_of_le hnu₁_mem.1 with h0 | hgt
    · rw [← h0] at hnu₁_zero
      linarith
    · exact hgt
  have hnu₁_lt_mid : nu₁ < nu_mid := by
    rcases eq_or_lt_of_le hnu₁_mem.2 with hmid | hlt
    · rw [← hmid, hnu₁_zero] at hunstable_mid
      exact False.elim (lt_irrefl 0 hunstable_mid)
    · exact hlt
  -- 2. Seconde traversée ν₂ ∈ [ν_mid, ν_high] par le théorème des valeurs intermédiaires
  have hivt2 : (0 : ℝ) ∈ Icc (sigma nu_high) (sigma nu_mid) :=
    ⟨le_of_lt hstable_high, le_of_lt hunstable_mid⟩
  obtain ⟨nu₂, hnu₂_mem, hnu₂_zero⟩ :=
    intermediate_value_Icc' (le_of_lt hlt_high) hcont.continuousOn hivt2
  -- Exclusion des bornes ν_mid et ν_high
  have hmid_lt_nu₂ : nu_mid < nu₂ := by
    rcases eq_or_lt_of_le hnu₂_mem.1 with hmid | hgt
    · rw [hmid, hnu₂_zero] at hunstable_mid
      exact False.elim (lt_irrefl 0 hunstable_mid)
    · exact hgt
  have hnu₂_lt_high : nu₂ < nu_high := by
    rcases eq_or_lt_of_le hnu₂_mem.2 with hhigh | hlt
    · rw [← hhigh, hnu₂_zero] at hstable_high
      exact False.elim (lt_irrefl 0 hstable_high)
    · exact hlt
  exact ⟨nu₁, nu₂, hnu₁_pos, hnu₁_lt_mid, hmid_lt_nu₂, hnu₂_lt_high, hnu₁_zero, hnu₂_zero⟩

/-- Théorème VII.2 (Unification Phase IV + Phase VII — Mécanisme complet de réentrance) :
    En combinant la borne analytique de restabilisation à forte viscosité (Phase IV)
    avec la continuité spectrale et l'instabilité en un point intérieur ν_mid,
    on obtient directement l'existence de la fenêtre d'instabilité réentrante [ν₁, ν₂]
    sans avoir besoin de localiser numériquement la sortie ν₂. -/
theorem reentrant_window_from_energy_restabilization
    (sigma : ℝ → ℝ)
    (hcont : Continuous sigma)
    (nu_mid nu_high : ℝ)
    (hpos_mid : 0 < nu_mid)
    (hlt_high : nu_mid < nu_high)
    (hstable_zero : sigma 0 < 0)
    (hunstable_mid : 0 < sigma nu_mid)
    (hrestab_energy : ∀ nu : ℝ, nu_high ≤ nu → sigma nu < 0) :
    ∃ nu₁ nu₂ : ℝ,
      0 < nu₁ ∧ nu₁ < nu_mid ∧ nu_mid < nu₂ ∧ nu₂ < nu_high ∧
      sigma nu₁ = 0 ∧ sigma nu₂ = 0 :=
  exists_two_neutral_crossings sigma hcont nu_mid nu_high
    hpos_mid hlt_high hstable_zero hunstable_mid (hrestab_energy nu_high (le_refl nu_high))

/-- Corollaire VII.3 : Strict ordonnancement ν₁ < ν₂ des deux seuils critiques -/
theorem reentrant_thresholds_strictly_ordered
    (sigma : ℝ → ℝ)
    (hcont : Continuous sigma)
    (nu_mid nu_high : ℝ)
    (hpos_mid : 0 < nu_mid)
    (hlt_high : nu_mid < nu_high)
    (hstable_zero : sigma 0 < 0)
    (hunstable_mid : 0 < sigma nu_mid)
    (hrestab_energy : ∀ nu : ℝ, nu_high ≤ nu → sigma nu < 0) :
    ∃ nu₁ nu₂ : ℝ, nu₁ < nu₂ ∧ sigma nu₁ = 0 ∧ sigma nu₂ = 0 := by
  obtain ⟨nu₁, nu₂, _, h1, h2, _, hz1, hz2⟩ :=
    reentrant_window_from_energy_restabilization sigma hcont nu_mid nu_high
      hpos_mid hlt_high hstable_zero hunstable_mid hrestab_energy
  exact ⟨nu₁, nu₂, lt_trans h1 h2, hz1, hz2⟩

#print axioms exists_two_neutral_crossings
#print axioms reentrant_window_from_energy_restabilization
#print axioms reentrant_thresholds_strictly_ordered

end MCDS.EDP079AbstractReentrantTheorem

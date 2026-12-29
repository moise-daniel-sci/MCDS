import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import MCDS.SpinStatisticsHopf
import MCDS.HopfStandardModelSpectrum

namespace MCDS.CasimirCutoffVacuumP24

open Real
open MCDS.SpinStatisticsHopf
open MCDS.HopfStandardModelSpectrum

/-!
# Pilier XXIV : Effet Casimir & Densité d'Énergie du Vide Finie sous Coupure `1 ≤ w ≤ 14`

Ce module exploite la coupure quantique 3D `1 ≤ w ≤ 14` (`MCDS.SpinStatisticsHopf`)
et la hiérarchie spectrale `μ(w) = w^(4/3)` (`MCDS.HopfStandardModelSpectrum`) pour
établir deux résultats exacts sur l'énergie du vide actif :
1. **Finitude sans renormalisation de l'énergie de point zéro topologique :**
   La somme des 14 modes admissibles `E_vac = (E₁ / 2) ∑_{w=1}^{14} w^(4/3)` est
   strictement finie et encadrée par `7 E₁ ≤ E_vac ≤ 7 · 14^(4/3) E₁ < 238 E₁`.
2. **Correction biharmonique à la pression de Casimir :**
   En présence de l'échelle dispersive UV `ℓ_UV > 0` issue de l'action d'ordre 4,
   la pression de Casimir entre deux plaques distantes de `d > 0` devient
   `P_eff(d) = -C_Cas / d⁴ - C_UV · ℓ_UV² / d⁶ < P_Casimir(d) < 0`
   (renforcement attractif à très courte distance `d ∼ ℓ_UV`).
-/

-- ============================================================================
-- 1. ÉNERGIE DE POINT ZÉRO FINIE DU SPECTRE DE HOPF (1 ≤ w ≤ 14)
-- ============================================================================

/-- Somme des rapports spectraux sans dimension sur les 14 modes admissibles :
      `Z_spec = ∑_{w ∈} w^(4/3)`. -/
noncomputable def totalAdmissibleSpectralSum : ℝ :=
  ∑ w ∈ admissibleWindingFinset, universalSpectralRatio w

/-- Énergie de point zéro topologique totale du secteur `1 ≤ w ≤ 14` pour une échelle
    fondamentale `E₁ > 0` : `E_vac(E₁) = (1 / 2) * E₁ * ∑_{w=1}^{14} w^(4/3)`. -/
noncomputable def finiteTopologicalVacuumEnergy (E₁ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * E₁ * totalAdmissibleSpectralSum

/-- **Théorème 1 (Finitude et encadrement strict de l'énergie du vide sous coupure `[1, 14]`)** :
    Sans recourir à la régularisation Zêta infinie, la somme spectrale des 14 modes
    topologiques satisfait :
      1. `14 ≤ ∑_{w=1}^{14} w^(4/3) ≤ 14 * 14^(4/3) < 476`,
      2. Pour toute échelle fondamentale `E₁ > 0`, l'énergie de point zéro `E_vac(E₁)`
         est strictement positive et finie :
           `7 * E₁ ≤ E_vac(E₁) ≤ 7 * (14^(4/3)) * E₁ < 238 * E₁`. -/
theorem finite_vacuum_energy_cutoff_bounds (E₁ : ℝ) (hE₁ : 0 < E₁) :
    (14 ≤ totalAdmissibleSpectralSum ∧
     totalAdmissibleSpectralSum ≤ 14 * universalSpectralRatio 14 ∧
     totalAdmissibleSpectralSum < 476) ∧
    (7 * E₁ ≤ finiteTopologicalVacuumEnergy E₁ ∧
     finiteTopologicalVacuumEnergy E₁ ≤ 7 * universalSpectralRatio 14 * E₁ ∧
     finiteTopologicalVacuumEnergy E₁ < 238 * E₁) := by
  have h_hier := hopf_spectral_hierarchy_and_alternation
  have h_card : admissibleWindingFinset.card = 14 := by decide
  have h_lb : (14 : ℝ) ≤ totalAdmissibleSpectralSum := by
    unfold totalAdmissibleSpectralSum
    have h1 : ∀ w ∈ admissibleWindingFinset, (1 : ℝ) ≤ universalSpectralRatio w := by
      intro w hw
      have hcut : QuantumCutoff w := by
        unfold QuantumCutoff admissibleWindingFinset at *
        exact Finset.mem_Icc.mp hw
      exact (h_hier.2.2.2 w hcut).1
    have hsum := Finset.sum_le_sum h1
    simp only [Finset.sum_const, h_card, nsmul_eq_mul, mul_one] at hsum
    exact hsum
  have h_ub : totalAdmissibleSpectralSum ≤ 14 * universalSpectralRatio 14 := by
    unfold totalAdmissibleSpectralSum
    have h2 : ∀ w ∈ admissibleWindingFinset,
        universalSpectralRatio w ≤ universalSpectralRatio 14 := by
      intro w hw
      have hcut : QuantumCutoff w := by
        unfold QuantumCutoff admissibleWindingFinset at *
        exact Finset.mem_Icc.mp hw
      exact (h_hier.2.2.2 w hcut).2.1
    have hsum := Finset.sum_le_sum h2
    simp only [Finset.sum_const, h_card, nsmul_eq_mul] at hsum
    exact hsum
  have h_lt476 : totalAdmissibleSpectralSum < 476 := by
    have h14 := h_hier.2.2.2 1 ⟨le_rfl, by decide⟩
    linarith [h14.2.2]
  refine ⟨⟨h_lb, h_ub, h_lt476⟩, ?_, ?_, ?_⟩
  · unfold finiteTopologicalVacuumEnergy
    nlinarith
  · unfold finiteTopologicalVacuumEnergy
    nlinarith
  · unfold finiteTopologicalVacuumEnergy
    nlinarith

-- ============================================================================
-- 2. EFFET CASIMIR BIHARMONIQUE D'ORDRE 4 ENTRE PLAQUES CONDUCTRICES
-- ============================================================================

/-- Relation de dispersion biharmonique d'ordre 4 pour un mode de cavité `k > 0`
    avec échelle dispersive UV `ℓ_UV ≥ 0` :
      `ω_sq(c, ℓ_UV, k) = c² * k² * (1 + ℓ_UV² * k²)`. -/
def biharmonicCavityFreqSq (c ℓ_UV k : ℝ) : ℝ :=
  c ^ 2 * k ^ 2 * (1 + ℓ_UV ^ 2 * k ^ 2)

/-- Pression de Casimir standard (attractive, `< 0`) entre deux plaques distantes de `d > 0` :
      `P_Casimir(C_Cas, d) = -C_Cas / d⁴`. -/
noncomputable def standardCasimirPressure (C_Cas d : ℝ) : ℝ :=
  -C_Cas / d ^ 4

/-- Pression de Casimir effective d'ordre 4 incluant la correction UV biharmonique en `1 / d⁶` :
      `P_eff(C_Cas, C_UV, ℓ_UV, d) = -C_Cas / d⁴ - C_UV * ℓ_UV² / d⁶`. -/
noncomputable def fourthOrderCasimirPressure (C_Cas C_UV ℓ_UV d : ℝ) : ℝ :=
  -C_Cas / d ^ 4 - (C_UV * ℓ_UV ^ 2) / d ^ 6

/-- **Théorème 2 (Relèvement modal UV et renforcement attractif de la pression de Casimir)** :
    Pour `c > 0`, `C_Cas > 0`, `C_UV > 0`, une échelle dispersive `ℓ_UV > 0` et toute
    séparation des plaques `d > 0` :
      1. **Relèvement de fréquence UV :** `c² k² < ω_sq(c, ℓ_UV, k)` pour tout `k > 0`,
      2. **Attractivité renforcée :** `P_eff(d) < P_Casimir(d) < 0` (la correction d'ordre 4
         amplifie l'attraction de Casimir aux échelles sub-microniques),
      3. **Contrôle expérimental de la déviation relative :**
         `|P_eff(d) - P_Casimir(d)| / |P_Casimir(d)| = (C_UV / C_Cas) * (ℓ_UV / d)²`. -/
theorem casimir_fourth_order_pressure_enhancement
    (c C_Cas C_UV ℓ_UV d k : ℝ)
    (hc : 0 < c) (hCas : 0 < C_Cas) (hUV : 0 < C_UV)
    (hℓ : 0 < ℓ_UV) (hd : 0 < d) (hk : 0 < k) :
    c ^ 2 * k ^ 2 < biharmonicCavityFreqSq c ℓ_UV k ∧
    fourthOrderCasimirPressure C_Cas C_UV ℓ_UV d < standardCasimirPressure C_Cas d ∧
    standardCasimirPressure C_Cas d < 0 ∧
    (standardCasimirPressure C_Cas d - fourthOrderCasimirPressure C_Cas C_UV ℓ_UV d) /
      (-standardCasimirPressure C_Cas d) =
      (C_UV / C_Cas) * (ℓ_UV / d) ^ 2 := by
  have hd4 : 0 < d ^ 4 := pow_pos hd 4
  have hd6 : 0 < d ^ 6 := pow_pos hd 6
  have hCas_ne : C_Cas ≠ 0 := hCas.ne'
  have hd_ne : d ≠ 0 := hd.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold biharmonicCavityFreqSq
    have h_term : 0 < c ^ 2 * k ^ 2 * (ℓ_UV ^ 2 * k ^ 2) := by positivity
    linarith [show c ^ 2 * k ^ 2 * (1 + ℓ_UV ^ 2 * k ^ 2) =
      c ^ 2 * k ^ 2 + c ^ 2 * k ^ 2 * (ℓ_UV ^ 2 * k ^ 2) by ring]
  · unfold fourthOrderCasimirPressure standardCasimirPressure
    have h_corr : 0 < (C_UV * ℓ_UV ^ 2) / d ^ 6 := by positivity
    linarith
  · unfold standardCasimirPressure
    have h_pos : 0 < C_Cas / d ^ 4 := by positivity
    linarith [show -C_Cas / d ^ 4 = -(C_Cas / d ^ 4) by ring]
  · unfold fourthOrderCasimirPressure standardCasimirPressure
    field_simp [hCas_ne, hd_ne]
    ring

#print axioms finite_vacuum_energy_cutoff_bounds
#print axioms casimir_fourth_order_pressure_enhancement

end MCDS.CasimirCutoffVacuumP24

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import MCDS.HiddenModeEntropyBounce

namespace MCDS.EmergentTimeArrowCohomology

open Real
open MCDS.HiddenModeEntropyBounce

/-!
# Pilier XXVI : Flèche du Temps Thermodynamique Émergente via `H_{C¹}(G)`

Ce module prolonge `MCDS.HiddenModeEntropyBounce` en formalisant l'émergence de
l'irréversibilité macroscopique (Second Principe) à partir de la projection spectrale :
1. **Entropie totale projetée :**
   `S_tot(S_obs, d_hidden, κ_mode) = S_obs + d_hidden · κ_mode`,
2. **Théorème H cohomologique (Croissance de l'entropie totale) :**
   Si la projection macroscopique ne détruit pas d'entropie au-delà de la capacité
   transférée aux modes cachés (`S_obs(t₁) - S_obs(t₂) ≤ (d_hidden(t₂) - d_hidden(t₁)) · κ_mode`),
   alors `S_tot(t₁) ≤ S_tot(t₂)` ; l'égalité `S_tot(t₁) = S_tot(t₂)` caractérise la
   réversibilité unitaire, tandis qu'un excédent de modes cachés impose `S_tot(t₁) < S_tot(t₂)`
   (flèche du temps stricte).
-/

-- ============================================================================
-- 1. BILAN ENTROPIQUE OBSERVABLE + MODES CACHÉS & SECOND PRINCIPE ÉMERGENT
-- ============================================================================

/-- Entropie totale effective d'un état projeté combinant l'entropie macroscopique
    observable `S_obs` et l'entropie des `d_hidden` modes cachés (`κ_mode > 0`). -/
def totalProjectedEntropy (S_obs : ℝ) (d_hidden : ℕ) (κ_mode : ℝ) : ℝ :=
  S_obs + hiddenModeEntropy d_hidden κ_mode

/-- Production nette d'entropie entre un instant initial `1` et un instant ultérieur `2`. -/
def netEntropyProduction
    (S_obs₁ S_obs₂ : ℝ) (d_hidden₁ d_hidden₂ : ℕ) (κ_mode : ℝ) : ℝ :=
  totalProjectedEntropy S_obs₂ d_hidden₂ κ_mode -
  totalProjectedEntropy S_obs₁ d_hidden₁ κ_mode

/-- **Théorème 1 (Théorème H Cohomologique & Caractérisation de la Réversibilité)** :
    Pour toute transition `(S_obs₁, d_hidden₁) → (S_obs₂, d_hidden₂)` avec `κ_mode > 0`
    et croissance des modes cachés `d_hidden₁ ≤ d_hidden₂` :
      1. **Décomposition exacte de la production d'entropie :**
         `ΔS_tot = (S_obs₂ - S_obs₁) + ((d_hidden₂ - d_hidden₁) : ℕ) * κ_mode`,
      2. **Second principe émergent (`ΔS_tot ≥ 0`) :**
         Dès que le transfert d'information vers les modes cachés compense au moins la
         variation macroscopique (`S_obs₁ - S_obs₂ ≤ ((d_hidden₂ - d_hidden₁) : ℕ) * κ_mode`),
         l'entropie totale projetée est croissante (`S_tot₁ ≤ S_tot₂`),
      3. **Flèche du temps stricte (`ΔS_tot > 0`) :**
         Si l'entropie observable reste constante ou croît (`S_obs₁ ≤ S_obs₂`) et qu'au
         moins un nouveau mode caché s'ouvre (`d_hidden₁ < d_hidden₂`), alors
         `S_tot₁ < S_tot₂` (irréversibilité thermodynamique stricte). -/
theorem cohomological_second_law_and_time_arrow
    (S_obs₁ S_obs₂ κ_mode : ℝ) (d_hidden₁ d_hidden₂ : ℕ)
    (hκ : 0 < κ_mode) (hd_le : d_hidden₁ ≤ d_hidden₂) :
    (netEntropyProduction S_obs₁ S_obs₂ d_hidden₁ d_hidden₂ κ_mode =
      (S_obs₂ - S_obs₁) + ((d_hidden₂ - d_hidden₁ : ℕ) : ℝ) * κ_mode) ∧
    (S_obs₁ - S_obs₂ ≤ ((d_hidden₂ - d_hidden₁ : ℕ) : ℝ) * κ_mode →
      totalProjectedEntropy S_obs₁ d_hidden₁ κ_mode ≤
      totalProjectedEntropy S_obs₂ d_hidden₂ κ_mode) ∧
    (S_obs₁ ≤ S_obs₂ → d_hidden₁ < d_hidden₂ →
      totalProjectedEntropy S_obs₁ d_hidden₁ κ_mode <
      totalProjectedEntropy S_obs₂ d_hidden₂ κ_mode) := by
  have h_cast_sub : ((d_hidden₂ - d_hidden₁ : ℕ) : ℝ) = (d_hidden₂ : ℝ) - (d_hidden₁ : ℝ) :=
    Nat.cast_sub hd_le
  have h_decomp :
      netEntropyProduction S_obs₁ S_obs₂ d_hidden₁ d_hidden₂ κ_mode =
      (S_obs₂ - S_obs₁) + ((d_hidden₂ - d_hidden₁ : ℕ) : ℝ) * κ_mode := by
    unfold netEntropyProduction totalProjectedEntropy hiddenModeEntropy
    rw [h_cast_sub]
    ring
  refine ⟨h_decomp, ?_, ?_⟩
  · intro h_comp
    have h_prod_nonneg : 0 ≤ netEntropyProduction S_obs₁ S_obs₂ d_hidden₁ d_hidden₂ κ_mode := by
      rw [h_decomp]
      linarith
    unfold netEntropyProduction at h_prod_nonneg
    linarith
  · intro hS_le hd_lt
    have h_diff_pos : (0 : ℝ) < ((d_hidden₂ - d_hidden₁ : ℕ) : ℝ) := by
      exact Nat.cast_pos.mpr (Nat.sub_pos_of_lt hd_lt)
    have h_term_pos : 0 < ((d_hidden₂ - d_hidden₁ : ℕ) : ℝ) * κ_mode :=
      mul_pos h_diff_pos hκ
    have h_prod_pos : 0 < netEntropyProduction S_obs₁ S_obs₂ d_hidden₁ d_hidden₂ κ_mode := by
      rw [h_decomp]
      linarith
    unfold netEntropyProduction at h_prod_pos
    linarith

-- ============================================================================
-- 2. MONOTONIE TEMPORELLE DISCRÈTE SUR UNE CHAÎNE DE PROJECTIONS SPECTRALES
-- ============================================================================

/-- **Théorème 2 (Flèche du temps sur une trajectoire spectrale discrète `n ↦ (S_obs n, d_hidden n)`)** :
    Pour toute suite d'états projetés dont le rang des modes cachés est monotone
    (`Monotone d_hidden`) et dont chaque pas satisfait le bilan de compensation
    informationnelle, la fonction d'entropie totale `n ↦ totalProjectedEntropy (S_obs n) (d_hidden n) κ_mode`
    est monotone croissante (`Antitone` en néguentropie). -/
theorem discrete_spectral_trajectory_entropy_monotone
    (S_obs : ℕ → ℝ) (d_hidden : ℕ → ℕ) (κ_mode : ℝ)
    (hκ : 0 < κ_mode)
    (hd_mono : Monotone d_hidden)
    (h_step : ∀ n : ℕ,
      S_obs n - S_obs (n + 1) ≤ ((d_hidden (n + 1) - d_hidden n : ℕ) : ℝ) * κ_mode) :
    Monotone (fun n : ℕ => totalProjectedEntropy (S_obs n) (d_hidden n) κ_mode) := by
  apply monotone_nat_of_le_succ
  intro n
  exact (cohomological_second_law_and_time_arrow
    (S_obs n) (S_obs (n + 1)) κ_mode (d_hidden n) (d_hidden (n + 1))
    hκ (hd_mono (Nat.le_succ n))).2.1 (h_step n)

#print axioms cohomological_second_law_and_time_arrow
#print axioms discrete_spectral_trajectory_entropy_monotone

end MCDS.EmergentTimeArrowCohomology

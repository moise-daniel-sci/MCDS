import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import MCDS.EDP079TopologicalBifurcationPillarXLIX

/-!
# Pilier L : Fermeture Non Linéaire de l'EDP 079 (Transfert Thermodynamique de Petitesse)

Ce module établit le pont exact entre le plafond dissipatif géométrique-informationnel
`M_cap` (Pilier XLVI–XLVII) et l'hypothèse de petitesse `3 * c * P ^ 2 < ε` utilisée
dans le transport de phase de Fredholm (`MCDS.EDP079ComplexPhaseP10`) :
1. **Dérivation thermodynamique de `3 * c * M_cap ^ 2 < ε` (`thermodynamic_virial_smallness_from_budget`)** :
   pour `0 < c`, `0 < ε`, `0 < T_eff`, `0 < κ_Ric` et `d_phase · κ_mode ≤ P_max`,
   si le surplus budgétaire satisfait `3 * c * (P_max - d_phase · κ_mode) ^ 2 < ε * (T_eff · κ_Ric) ^ 2`,
   alors le plafond d'amplitude `M_cap = availableGeometricAmplitudeCap T_eff κ_Ric κ_mode P_max d_phase`
   vérifie automatiquement `3 * c * M_cap ^ 2 < ε`.
2. **Propagation uniforme le long de la trajectoire saturée (`clamped_trajectory_preserves_smallness`)** :
   pour tout `t : ℝ`, l'amplitude régularisée `u_reg(t) = min (A · exp(r · t)) M_cap`
   (avec `0 < A`) vérifie `3 * c * (u_reg(t)) ^ 2 < ε`.
-/

namespace MCDS.NonlinearSpectralClosurePillarL

open MCDS.EDP079SaturationHorizonPillarXLVI
open MCDS.EDP079PostSaturationClampingPillarXLVII
open MCDS.EmergentSpectralRicciCurvature

/-- **Théorème 1 (Transfert thermodynamique de la condition de petitesse `3 * c * M_cap ^ 2 < ε`)** :
    Sous `0 < c`, `0 < T_eff`, `0 < κ_Ric` et `d_phase · κ_mode ≤ P_max`,
    la borne budgétaire quadratique
    `3 * c * (P_max - d_phase · κ_mode) ^ 2 < ε * (T_eff · κ_Ric) ^ 2`
    implique directement l'hypothèse virielle `3 * c * M_cap ^ 2 < ε`. -/
theorem thermodynamic_virial_smallness_from_budget
    (c ε T_eff κ_Ric κ_mode P_max : ℝ) (d_phase : ℕ)
    (hc : 0 < c) (hT : 0 < T_eff) (hκR : 0 < κ_Ric)
    (_h_net : (d_phase : ℝ) * κ_mode ≤ P_max)
    (h_budget_crit :
      3 * c * (P_max - (d_phase : ℝ) * κ_mode) ^ 2 < ε * (T_eff * κ_Ric) ^ 2) :
    let M_cap := availableGeometricAmplitudeCap T_eff κ_Ric κ_mode P_max d_phase
    3 * c * M_cap ^ 2 < ε := by
  intro M_cap
  unfold M_cap availableGeometricAmplitudeCap
  have h_denom : 0 < T_eff * κ_Ric := mul_pos hT hκR
  have h_denom_sq : 0 < (T_eff * κ_Ric) ^ 2 := sq_pos_of_pos h_denom
  have h_alg :
      3 * c * ((P_max - (d_phase : ℝ) * κ_mode) / (T_eff * κ_Ric)) ^ 2 =
      (3 * c * (P_max - (d_phase : ℝ) * κ_mode) ^ 2) / (T_eff * κ_Ric) ^ 2 := by
    field_simp [h_denom.ne']
  rw [h_alg, div_lt_iff₀ h_denom_sq]
  exact h_budget_crit

/-- **Théorème 2 (Préservation uniforme de la petitesse le long de `u_reg(t)`)** :
    Sous les mêmes hypothèses et `0 < A`, `0 < M_cap`, la trajectoire saturée
    `u_reg(t) = edp079ClampedModeAmplitude A r t M_cap` satisfait
    `3 * c * (u_reg(t)) ^ 2 < ε` à tout instant `t : ℝ`. -/
theorem clamped_trajectory_preserves_smallness
    (A r t c ε T_eff κ_Ric κ_mode P_max : ℝ) (d_phase : ℕ)
    (hA : 0 < A) (hc : 0 < c) (hT : 0 < T_eff) (hκR : 0 < κ_Ric)
    (h_net : (d_phase : ℝ) * κ_mode < P_max)
    (h_budget_crit :
      3 * c * (P_max - (d_phase : ℝ) * κ_mode) ^ 2 < ε * (T_eff * κ_Ric) ^ 2) :
    let M_cap := availableGeometricAmplitudeCap T_eff κ_Ric κ_mode P_max d_phase
    3 * c * (edp079ClampedModeAmplitude A r t M_cap) ^ 2 < ε := by
  intro M_cap
  have hM : 0 < M_cap := availableGeometricAmplitudeCap_pos T_eff κ_Ric κ_mode P_max d_phase hT hκR h_net
  have h_bounds := edp079_clamped_mode_bounds A r t M_cap hA hM
  have h_sq : (edp079ClampedModeAmplitude A r t M_cap) ^ 2 ≤ M_cap ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_pos h_bounds.1, abs_of_pos hM]; exact h_bounds.2)
  have h_scaled :
      3 * c * (edp079ClampedModeAmplitude A r t M_cap) ^ 2 ≤ 3 * c * M_cap ^ 2 :=
    mul_le_mul_of_nonneg_left h_sq (by linarith)
  have h_cap_small := thermodynamic_virial_smallness_from_budget
    c ε T_eff κ_Ric κ_mode P_max d_phase hc hT hκR h_net.le h_budget_crit
  exact lt_of_le_of_lt h_scaled h_cap_small

/-- **Certificat du Pilier L (`mcds_pillar_l_nonlinear_spectral_closure_certificate`)** :
    Scelle la dérivation thermodynamique de l'inégalité de petitesse virielle
    `3 * c * M_cap ^ 2 < ε` et sa propagation sur toute la trajectoire régularisée. -/
theorem mcds_pillar_l_nonlinear_spectral_closure_certificate
    (A r t c ε T_eff w d₁ d₂ κ_mode P_max : ℝ) (d_phase : ℕ)
    (hA : 0 < A) (hc : 0 < c) (hT : 0 < T_eff)
    (hw : 0 < w) (hd₁ : w ≤ d₁) (hd₂ : w ≤ d₂)
    (h_net : (d_phase : ℝ) * κ_mode < P_max)
    (h_budget_crit :
      3 * c * (P_max - (d_phase : ℝ) * κ_mode) ^ 2 <
        ε * (T_eff * spectralPairRicciCurvature w d₁ d₂) ^ 2) :
    let κ_Ric := spectralPairRicciCurvature w d₁ d₂
    let M_cap := availableGeometricAmplitudeCap T_eff κ_Ric κ_mode P_max d_phase
    3 * c * M_cap ^ 2 < ε ∧
    3 * c * (edp079ClampedModeAmplitude A r t M_cap) ^ 2 < ε := by
  intro κ_Ric M_cap
  have hκR : 0 < κ_Ric := (spectral_ricci_positivity_and_bounds w d₁ d₂ hw hd₁ hd₂).1
  exact ⟨thermodynamic_virial_smallness_from_budget
           c ε T_eff κ_Ric κ_mode P_max d_phase hc hT hκR h_net.le h_budget_crit,
         clamped_trajectory_preserves_smallness
           A r t c ε T_eff κ_Ric κ_mode P_max d_phase hA hc hT hκR h_net h_budget_crit⟩

#print axioms mcds_pillar_l_nonlinear_spectral_closure_certificate

end MCDS.NonlinearSpectralClosurePillarL
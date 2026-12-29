import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import MCDS.EDP079LandauerRegularizationBridge

/-!
# Pilier XLVI : Horizon Temporel Explicite de Saturation (`t_max`) sous Contrainte Landauer–Ricci

Ce module prolonge le Pilier XLV en extrayant l'horizon temporel exact `t_max`
jusqu'auquel le régime exponentiel `A · exp(r · t)` respecte le plafond dissipatif
géométrique-informationnel :
1. **Capacité disponible (`availableGeometricAmplitudeCap`)** :
   `M_cap = (P_max - d_phase · κ_mode) / (T_eff · κ_Ric) > 0` dès que
   `d_phase · κ_mode < P_max`.
2. **Horizon explicite `t_max = (1 / r) * Real.log (M_cap / A)`** :
   - Sous-horizon (`t ≤ t_max`) : `A · exp(r · t) ≤ M_cap`.
   - Au-delà de l'horizon (`t_max < t`) : `M_cap < A · exp(r · t)` (rupture du régime linéaire pur).
3. **Raccourcissement cohomologique (`phase_obstruction_shortens_horizon`)** :
   l'invariant d'obstruction de phase `H_{C¹}(G)` (`d_phase ≥ 1`, `κ_mode > 0`)
   réduit strictement l'horizon temporel `t_max`.
-/

namespace MCDS.EDP079SaturationHorizonPillarXLVI

open MCDS.EDP079LandauerRegularizationBridge
open MCDS.EmergentSpectralRicciCurvature

/-- Capacité maximale d'amplitude modale admissible sous flux `P_max` et obstruction `H_{C¹}(G)`. -/
noncomputable def availableGeometricAmplitudeCap
    (T_eff κ_Ric κ_mode P_max : ℝ) (d_phase : ℕ) : ℝ :=
  (P_max - (d_phase : ℝ) * κ_mode) / (T_eff * κ_Ric)

/-- Horizon temporel critique de saturation `t_max = (1 / r) * log(M_cap / A)`. -/
noncomputable def edp079SaturationHorizon (A r M_cap : ℝ) : ℝ :=
  (1 / r) * Real.log (M_cap / A)

/-- **Lemme 1 (Positivité de la capacité disponible)** :
    Si `d_phase · κ_mode < P_max`, `T_eff > 0` et `κ_Ric > 0`, alors `0 < M_cap`. -/
lemma availableGeometricAmplitudeCap_pos
    (T_eff κ_Ric κ_mode P_max : ℝ) (d_phase : ℕ)
    (hT : 0 < T_eff) (hκR : 0 < κ_Ric)
    (h_net : (d_phase : ℝ) * κ_mode < P_max) :
    0 < availableGeometricAmplitudeCap T_eff κ_Ric κ_mode P_max d_phase := by
  unfold availableGeometricAmplitudeCap
  exact div_pos (sub_pos.mpr h_net) (mul_pos hT hκR)

/-- **Théorème 1 (Caractérisation exacte de l'horizon `t_max`)** :
    Pour `0 < A`, `0 < M_cap` et `0 < r` :
    - `t ≤ edp079SaturationHorizon A r M_cap ↔ edp079UnstableModeAmplitude A r t ≤ M_cap`
    - `edp079SaturationHorizon A r M_cap < t ↔ M_cap < edp079UnstableModeAmplitude A r t`. -/
theorem edp079_saturation_horizon_iff
    (A r t M_cap : ℝ) (hA : 0 < A) (hM : 0 < M_cap) (hr : 0 < r) :
    (t ≤ edp079SaturationHorizon A r M_cap ↔
      edp079UnstableModeAmplitude A r t ≤ M_cap) ∧
    (edp079SaturationHorizon A r M_cap < t ↔
      M_cap < edp079UnstableModeAmplitude A r t) := by
  unfold edp079SaturationHorizon edp079UnstableModeAmplitude
  have hMA : 0 < M_cap / A := div_pos hM hA
  refine ⟨?_, ?_⟩
  · constructor
    · intro ht
      have hrt : r * t ≤ Real.log (M_cap / A) := by
        have h1 := mul_le_mul_of_nonneg_left ht hr.le
        have h2 : r * ((1 / r) * Real.log (M_cap / A)) = Real.log (M_cap / A) := by
          field_simp [hr.ne']
        linarith
      have hexp : Real.exp (r * t) ≤ M_cap / A := by
        calc
          Real.exp (r * t) ≤ Real.exp (Real.log (M_cap / A)) := Real.exp_le_exp.mpr hrt
          _ = M_cap / A := Real.exp_log hMA
      rw [le_div_iff₀ hA] at hexp
      linarith
    · intro hamp
      have hexp : Real.exp (r * t) ≤ M_cap / A := by
        rw [le_div_iff₀ hA]
        linarith
      have hrt : r * t ≤ Real.log (M_cap / A) := by
        calc
          r * t = Real.log (Real.exp (r * t)) := (Real.log_exp (r * t)).symm
          _ ≤ Real.log (M_cap / A) := Real.log_le_log (Real.exp_pos _) hexp
      have h1 := mul_le_mul_of_nonneg_left hrt (inv_nonneg.mpr hr.le)
      have h2 : r⁻¹ * (r * t) = t := by field_simp [hr.ne']
      have h3 : r⁻¹ * Real.log (M_cap / A) = (1 / r) * Real.log (M_cap / A) := by ring
      linarith
  · constructor
    · intro ht
      have hrt : Real.log (M_cap / A) < r * t := by
        have h1 := mul_lt_mul_of_pos_left ht hr
        have h2 : r * ((1 / r) * Real.log (M_cap / A)) = Real.log (M_cap / A) := by
          field_simp [hr.ne']
        linarith
      have hexp : M_cap / A < Real.exp (r * t) := by
        calc
          M_cap / A = Real.exp (Real.log (M_cap / A)) := (Real.exp_log hMA).symm
          _ < Real.exp (r * t) := Real.exp_lt_exp.mpr hrt
      rw [div_lt_iff₀ hA] at hexp
      linarith
    · intro hamp
      have hexp : M_cap / A < Real.exp (r * t) := by
        rw [div_lt_iff₀ hA]
        linarith
      have hrt : Real.log (M_cap / A) < r * t := by
        calc
          Real.log (M_cap / A) < Real.log (Real.exp (r * t)) := Real.log_lt_log hMA hexp
          _ = r * t := Real.log_exp (r * t)
      have h1 := mul_lt_mul_of_pos_left hrt (inv_pos.mpr hr)
      have h2 : r⁻¹ * (r * t) = t := by field_simp [hr.ne']
      have h3 : r⁻¹ * Real.log (M_cap / A) = (1 / r) * Real.log (M_cap / A) := by ring
      linarith

/-- **Théorème 2 (Raccourcissement de l'horizon par obstruction de phase `H_{C¹}(G)`)** :
    Dès que `d_phase ≥ 1`, `κ_mode > 0` et `0 < M_obstructed`, l'horizon temporel
    `t_max` sous obstruction est strictement inférieur à l'horizon sans obstruction. -/
theorem phase_obstruction_shortens_horizon
    (A r T_eff κ_Ric κ_mode P_max : ℝ) (d_phase : ℕ)
    (hA : 0 < A) (hr : 0 < r) (hT : 0 < T_eff) (hκR : 0 < κ_Ric)
    (hd : 1 ≤ d_phase) (hκm : 0 < κ_mode)
    (h_net : (d_phase : ℝ) * κ_mode < P_max) :
    edp079SaturationHorizon A r
      (availableGeometricAmplitudeCap T_eff κ_Ric κ_mode P_max d_phase) <
    edp079SaturationHorizon A r
      (availableGeometricAmplitudeCap T_eff κ_Ric κ_mode P_max 0) := by
  unfold edp079SaturationHorizon availableGeometricAmplitudeCap
  have hM_obs : 0 < (P_max - (d_phase : ℝ) * κ_mode) / (T_eff * κ_Ric) :=
    div_pos (sub_pos.mpr h_net) (mul_pos hT hκR)
  have h_cap_lt :
      (P_max - (d_phase : ℝ) * κ_mode) / (T_eff * κ_Ric) <
      (P_max - (0 : ℕ) * κ_mode) / (T_eff * κ_Ric) := by
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    exact phase_obstruction_lowers_instability_ceiling T_eff κ_Ric κ_mode P_max d_phase hT hκR hd hκm
  have h_div_lt :
      ((P_max - (d_phase : ℝ) * κ_mode) / (T_eff * κ_Ric)) / A <
      ((P_max - (0 : ℕ) * κ_mode) / (T_eff * κ_Ric)) / A :=
    div_lt_div_of_pos_right h_cap_lt hA
  have h_log_lt :
      Real.log (((P_max - (d_phase : ℝ) * κ_mode) / (T_eff * κ_Ric)) / A) <
      Real.log (((P_max - (0 : ℕ) * κ_mode) / (T_eff * κ_Ric)) / A) :=
    Real.log_lt_log (div_pos hM_obs hA) h_div_lt
  exact mul_lt_mul_of_pos_left h_log_lt (one_div_pos.mpr hr)

/-- **Certificat du Pilier XLVI (`mcds_pillar_xlvi_saturation_horizon_certificate`)** :
    Scelle l'horizon temporel explicite `t_max`, l'équivalence sous-horizon /
    post-horizon et la contraction de l'horizon par l'obstruction `H_{C¹}(G)`. -/
theorem mcds_pillar_xlvi_saturation_horizon_certificate
    (A r t T_eff w d₁ d₂ κ_mode P_max : ℝ) (d_phase : ℕ)
    (hA : 0 < A) (hr : 0 < r) (hT : 0 < T_eff)
    (hw : 0 < w) (hd₁ : w ≤ d₁) (hd₂ : w ≤ d₂)
    (hd : 1 ≤ d_phase) (hκm : 0 < κ_mode)
    (h_net : (d_phase : ℝ) * κ_mode < P_max) :
    let κ_Ric := spectralPairRicciCurvature w d₁ d₂
    let M_cap := availableGeometricAmplitudeCap T_eff κ_Ric κ_mode P_max d_phase
    0 < M_cap ∧
    (t ≤ edp079SaturationHorizon A r M_cap ↔
      edp079UnstableModeAmplitude A r t ≤ M_cap) ∧
    edp079SaturationHorizon A r M_cap <
      edp079SaturationHorizon A r
        (availableGeometricAmplitudeCap T_eff κ_Ric κ_mode P_max 0) := by
  intro κ_Ric M_cap
  have hκR : 0 < κ_Ric := (spectral_ricci_positivity_and_bounds w d₁ d₂ hw hd₁ hd₂).1
  have hM : 0 < M_cap :=
    availableGeometricAmplitudeCap_pos T_eff κ_Ric κ_mode P_max d_phase hT hκR h_net
  exact ⟨hM,
         (edp079_saturation_horizon_iff A r t M_cap hA hM hr).1,
         phase_obstruction_shortens_horizon A r T_eff κ_Ric κ_mode P_max d_phase hA hr hT hκR hd hκm h_net⟩

#print axioms mcds_pillar_xlvi_saturation_horizon_certificate

end MCDS.EDP079SaturationHorizonPillarXLVI
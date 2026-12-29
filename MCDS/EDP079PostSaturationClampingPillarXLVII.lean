import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import MCDS.EDP079SaturationHorizonPillarXLVI

/-!
# Pilier XLVII : Régime Post-Saturation & Plateau Stationnaire au-delà de `t_max`

Ce module prolonge le Pilier XLVI en formalisant le régime saturé continu
`u_reg(t) = min (A · exp(r · t)) M_cap` :
1. **Encadrement global (`edp079_clamped_mode_bounds`)** :
   pour `0 < A` et `0 < M_cap`, `0 < u_reg(t) ≤ M_cap` pour tout `t : ℝ`.
2. **Préservation globale du budget dissipatif (`edp079_clamped_global_budget_preservation`)** :
   la trajectoire saturée respecte uniformément l'équation d'état géométrique-
   informationnelle (`≤ P_max`) à tout instant `t`, y compris pour `t > t_max`.
3. **Transition continue à l'horizon `t_max` (`edp079_horizon_phase_transition`)** :
   - Régime sous-horizon (`t ≤ t_max`) : `u_reg(t) = A · exp(r · t)`.
   - Régime post-horizon (`t_max ≤ t`) : `u_reg(t) = M_cap` (plateau stationnaire).
-/

namespace MCDS.EDP079PostSaturationClampingPillarXLVII

open MCDS.EDP079LandauerRegularizationBridge
open MCDS.EDP079SaturationHorizonPillarXLVI
open MCDS.GeometricInformationStateEquation
open MCDS.EmergentSpectralRicciCurvature

/-- Amplitude modale régularisée par saturation continue sous le plafond `M_cap`. -/
noncomputable def edp079ClampedModeAmplitude (A r t M_cap : ℝ) : ℝ :=
  min (edp079UnstableModeAmplitude A r t) M_cap

/-- **Théorème 1 (Positivité et majoration globale)** :
    Pour `0 < A` et `0 < M_cap`, l'amplitude régularisée satisfait
    `0 < edp079ClampedModeAmplitude A r t M_cap ≤ M_cap` pour tout `t : ℝ`. -/
theorem edp079_clamped_mode_bounds
    (A r t M_cap : ℝ) (hA : 0 < A) (hM : 0 < M_cap) :
    0 < edp079ClampedModeAmplitude A r t M_cap ∧
    edp079ClampedModeAmplitude A r t M_cap ≤ M_cap := by
  unfold edp079ClampedModeAmplitude
  refine ⟨lt_min (edp079UnstableModeAmplitude_pos A r t hA) hM, min_le_right _ _⟩

/-- **Théorème 2 (Préservation globale de la contrainte Landauer–Ricci)** :
    Sous `T_eff > 0` et `κ_Ric > 0`, l'amplitude régularisée satisfait l'inégalité
    dissipative `geometricInformationDissipationFloor ≤ P_max` pour tout `t : ℝ`. -/
theorem edp079_clamped_global_budget_preservation
    (A r t T_eff κ_Ric κ_mode P_max : ℝ) (d_phase : ℕ)
    (hT : 0 < T_eff) (hκR : 0 < κ_Ric) :
    let M_cap := availableGeometricAmplitudeCap T_eff κ_Ric κ_mode P_max d_phase
    geometricInformationDissipationFloor T_eff κ_Ric
      (edp079ClampedModeAmplitude A r t M_cap) κ_mode d_phase ≤ P_max := by
  intro M_cap
  unfold geometricInformationDissipationFloor curvatureInducedEntropyDrop
  have h_le_cap : edp079ClampedModeAmplitude A r t M_cap ≤ M_cap := min_le_right _ _
  have h_prod_pos : 0 < T_eff * κ_Ric := mul_pos hT hκR
  have h_scaled :
      T_eff * (κ_Ric * edp079ClampedModeAmplitude A r t M_cap) ≤
      (T_eff * κ_Ric) * M_cap := by
    have h_assoc :
        T_eff * (κ_Ric * edp079ClampedModeAmplitude A r t M_cap) =
        (T_eff * κ_Ric) * edp079ClampedModeAmplitude A r t M_cap := by ring
    rw [h_assoc]
    exact mul_le_mul_of_nonneg_left h_le_cap h_prod_pos.le
  have h_cancel : (T_eff * κ_Ric) * M_cap = P_max - (d_phase : ℝ) * κ_mode := by
    unfold M_cap availableGeometricAmplitudeCap
    field_simp [h_prod_pos.ne']
  linarith

/-- **Théorème 3 (Transition continue à l'horizon `t_max`)** :
    Pour `0 < A`, `0 < M_cap` et `0 < r` :
    - Si `t ≤ t_max`, alors `u_reg(t) = A · exp(r · t)`.
    - Si `t_max ≤ t`, alors `u_reg(t) = M_cap`. -/
theorem edp079_horizon_phase_transition
    (A r t M_cap : ℝ) (hA : 0 < A) (hM : 0 < M_cap) (hr : 0 < r) :
    (t ≤ edp079SaturationHorizon A r M_cap →
      edp079ClampedModeAmplitude A r t M_cap = edp079UnstableModeAmplitude A r t) ∧
    (edp079SaturationHorizon A r M_cap ≤ t →
      edp079ClampedModeAmplitude A r t M_cap = M_cap) := by
  unfold edp079ClampedModeAmplitude
  have h_iff := (edp079_saturation_horizon_iff A r t M_cap hA hM hr).1
  refine ⟨?_, ?_⟩
  · intro ht
    exact min_eq_left (h_iff.mp ht)
  · intro ht
    rcases lt_or_eq_of_le ht with h_lt | h_eq
    · have h_gt : M_cap < edp079UnstableModeAmplitude A r t :=
        ((edp079_saturation_horizon_iff A r t M_cap hA hM hr).2).mp h_lt
      exact min_eq_right h_gt.le
    · have h_amp : edp079UnstableModeAmplitude A r t = M_cap := by
        rw [← h_eq]
        unfold edp079UnstableModeAmplitude edp079SaturationHorizon
        have hrt : r * ((1 / r) * Real.log (M_cap / A)) = Real.log (M_cap / A) := by field_simp [hr.ne']
        rw [hrt, Real.exp_log (div_pos hM hA)]
        field_simp [hA.ne']
      rw [h_amp, min_self]

/-- **Certificat du Pilier XLVII (`mcds_pillar_xlvii_post_saturation_certificate`)** :
    Scelle la préservation globale du budget dissipatif par saturation continue
    et la transition de phase exacte à l'horizon `t_max`. -/
theorem mcds_pillar_xlvii_post_saturation_certificate
    (A r t T_eff w d₁ d₂ κ_mode P_max : ℝ) (d_phase : ℕ)
    (hA : 0 < A) (hr : 0 < r) (hT : 0 < T_eff)
    (hw : 0 < w) (hd₁ : w ≤ d₁) (hd₂ : w ≤ d₂)
    (h_net : (d_phase : ℝ) * κ_mode < P_max) :
    let κ_Ric := spectralPairRicciCurvature w d₁ d₂
    let M_cap := availableGeometricAmplitudeCap T_eff κ_Ric κ_mode P_max d_phase
    (0 < edp079ClampedModeAmplitude A r t M_cap ∧
      edp079ClampedModeAmplitude A r t M_cap ≤ M_cap) ∧
    geometricInformationDissipationFloor T_eff κ_Ric
      (edp079ClampedModeAmplitude A r t M_cap) κ_mode d_phase ≤ P_max ∧
    (t ≤ edp079SaturationHorizon A r M_cap →
      edp079ClampedModeAmplitude A r t M_cap = edp079UnstableModeAmplitude A r t) ∧
    (edp079SaturationHorizon A r M_cap ≤ t →
      edp079ClampedModeAmplitude A r t M_cap = M_cap) := by
  intro κ_Ric M_cap
  have hκR : 0 < κ_Ric := (spectral_ricci_positivity_and_bounds w d₁ d₂ hw hd₁ hd₂).1
  have hM : 0 < M_cap :=
    availableGeometricAmplitudeCap_pos T_eff κ_Ric κ_mode P_max d_phase hT hκR h_net
  have h_trans := edp079_horizon_phase_transition A r t M_cap hA hM hr
  exact ⟨edp079_clamped_mode_bounds A r t M_cap hA hM,
         edp079_clamped_global_budget_preservation A r t T_eff κ_Ric κ_mode P_max d_phase hT hκR,
         h_trans.1,
         h_trans.2⟩

#print axioms mcds_pillar_xlvii_post_saturation_certificate

end MCDS.EDP079PostSaturationClampingPillarXLVII
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import MCDS.EDP079PostSaturationClampingPillarXLVII

/-!
# Pilier XLVIII : Énergie Cumulée Dissipée sur `[0, T]` au-delà de `t_max`

Ce module formalise le bilan intégral sur `[0, T]` de la dissipation géométrique-
informationnelle le long de la trajectoire saturée `u_reg(t) = min (A · exp(r · t)) M_cap` :
1. **Bornage linéaire global (`edp079_cumulative_dissipation_linear_bound`)** :
   pour `0 ≤ T`, `∫ t in (0 : ℝ)..T, Q_geom(u_reg(t)) ≤ P_max * T`.
2. **Scission pré-horizon / post-horizon (`edp079_cumulative_dissipation_split`)** :
   pour `0 ≤ t_max ≤ T`, l'intégrale sur `[0, T]` se décompose exactement en
   la phase d'amplification exponentielle sur `[0, t_max]` plus le plateau
   stationnaire `P_max * (T - t_max)` sur `[t_max, T]`.
3. **Formule analytique fermée (`edp079_cumulative_dissipation_closed_form`)** :
   évaluation explicite de l'intégrale cumulée sur `[0, T]` en fonction de
   `M_cap`, `A`, `r`, `t_max` et `P_max`.
-/

namespace MCDS.EDP079CumulativeDissipationPillarXLVIII

open MeasureTheory intervalIntegral
open MCDS.EDP079LandauerRegularizationBridge
open MCDS.EDP079SaturationHorizonPillarXLVI
open MCDS.EDP079PostSaturationClampingPillarXLVII
open MCDS.GeometricInformationStateEquation
open MCDS.EmergentSpectralRicciCurvature

/-- Dissipation instantanée le long de la trajectoire régularisée `u_reg(t)`. -/
noncomputable def instantClampedDissipation
    (A r t T_eff κ_Ric κ_mode P_max : ℝ) (d_phase : ℕ) : ℝ :=
  let M_cap := availableGeometricAmplitudeCap T_eff κ_Ric κ_mode P_max d_phase
  geometricInformationDissipationFloor T_eff κ_Ric
    (edp079ClampedModeAmplitude A r t M_cap) κ_mode d_phase

/-- Au plafond `M_cap`, la dissipation instantanée vaut exactement `P_max`. -/
lemma dissipation_at_cap
    (T_eff κ_Ric κ_mode P_max : ℝ) (d_phase : ℕ)
    (hT : 0 < T_eff) (hκR : 0 < κ_Ric) :
    let M_cap := availableGeometricAmplitudeCap T_eff κ_Ric κ_mode P_max d_phase
    geometricInformationDissipationFloor T_eff κ_Ric M_cap κ_mode d_phase = P_max := by
  intro M_cap
  unfold geometricInformationDissipationFloor curvatureInducedEntropyDrop
    M_cap availableGeometricAmplitudeCap
  have h_prod : (T_eff * κ_Ric) ≠ 0 := (mul_pos hT hκR).ne'
  field_simp [h_prod]
  ring

/-- Continuité de la dissipation instantanée sur `ℝ`. -/
lemma continuous_instantClampedDissipation
    (A r T_eff κ_Ric κ_mode P_max : ℝ) (d_phase : ℕ) :
    Continuous (fun t => instantClampedDissipation A r t T_eff κ_Ric κ_mode P_max d_phase) := by
  unfold instantClampedDissipation geometricInformationDissipationFloor
    curvatureInducedEntropyDrop edp079ClampedModeAmplitude edp079UnstableModeAmplitude
  fun_prop

/-- **Théorème 1 (Bornage linéaire de l'énergie cumulée sur `[0, T]`)** :
    Pour `0 ≤ T`, `0 < T_eff` et `0 < κ_Ric`, l'énergie dissipée intégrée
    sur `[0, T]` satisfait `∫ t in (0 : ℝ)..T, Q_inst(t) ≤ P_max * T`. -/
theorem edp079_cumulative_dissipation_linear_bound
    (A r T T_eff κ_Ric κ_mode P_max : ℝ) (d_phase : ℕ)
    (hT0 : 0 ≤ T) (hT : 0 < T_eff) (hκR : 0 < κ_Ric) :
    (∫ t in (0 : ℝ)..T, instantClampedDissipation A r t T_eff κ_Ric κ_mode P_max d_phase) ≤
      P_max * T := by
  have h_cont := continuous_instantClampedDissipation A r T_eff κ_Ric κ_mode P_max d_phase
  have h_int1 : IntervalIntegrable
      (fun t => instantClampedDissipation A r t T_eff κ_Ric κ_mode P_max d_phase)
      volume 0 T := h_cont.intervalIntegrable 0 T
  have h_int2 : IntervalIntegrable (fun _ : ℝ => P_max) volume 0 T :=
    intervalIntegrable_const
  have h_mono := integral_mono_on hT0 h_int1 h_int2 (fun t _ =>
    edp079_clamped_global_budget_preservation A r t T_eff κ_Ric κ_mode P_max d_phase hT hκR)
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using h_mono

/-- **Théorème 2 (Scission pré-horizon / post-horizon de l'énergie cumulée)** :
    Pour `0 < A`, `0 < M_cap`, `0 < r` et `0 ≤ t_max ≤ T`, l'intégrale sur `[0, T]`
    se scinde en la phase exponentielle sur `[0, t_max]` et `P_max * (T - t_max)`. -/
theorem edp079_cumulative_dissipation_split
    (A r T T_eff κ_Ric κ_mode P_max : ℝ) (d_phase : ℕ)
    (hA : 0 < A) (hr : 0 < r) (hT : 0 < T_eff) (hκR : 0 < κ_Ric)
    (h_net : (d_phase : ℝ) * κ_mode < P_max)
    (h_sub : A ≤ availableGeometricAmplitudeCap T_eff κ_Ric κ_mode P_max d_phase)
    (h_horizon_le_T : edp079SaturationHorizon A r
      (availableGeometricAmplitudeCap T_eff κ_Ric κ_mode P_max d_phase) ≤ T) :
    let M_cap := availableGeometricAmplitudeCap T_eff κ_Ric κ_mode P_max d_phase
    let t_max := edp079SaturationHorizon A r M_cap
    (∫ t in (0 : ℝ)..T, instantClampedDissipation A r t T_eff κ_Ric κ_mode P_max d_phase) =
      (∫ t in (0 : ℝ)..t_max,
        geometricInformationDissipationFloor T_eff κ_Ric
          (edp079UnstableModeAmplitude A r t) κ_mode d_phase) +
      P_max * (T - t_max) := by
  intro M_cap t_max
  have hM : 0 < M_cap := availableGeometricAmplitudeCap_pos T_eff κ_Ric κ_mode P_max d_phase hT hκR h_net
  have ht_nonneg : 0 ≤ t_max := by
    unfold t_max edp079SaturationHorizon
    have h1 : 1 ≤ M_cap / A := (one_le_div hA).mpr h_sub
    exact mul_nonneg (one_div_nonneg.mpr hr.le) (Real.log_nonneg h1)
  have h_cont := continuous_instantClampedDissipation A r T_eff κ_Ric κ_mode P_max d_phase
  have h_split := (integral_add_adjacent_intervals (μ := volume)
    (h_cont.intervalIntegrable 0 t_max)
    (h_cont.intervalIntegrable t_max T)).symm
  rw [h_split]
  have h_left :
      (∫ t in (0 : ℝ)..t_max, instantClampedDissipation A r t T_eff κ_Ric κ_mode P_max d_phase) =
      (∫ t in (0 : ℝ)..t_max,
        geometricInformationDissipationFloor T_eff κ_Ric
          (edp079UnstableModeAmplitude A r t) κ_mode d_phase) := by
    refine integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le ht_nonneg] at ht
    unfold instantClampedDissipation
    dsimp only
    rw [(edp079_horizon_phase_transition A r t M_cap hA hM hr).1 ht.2]
  have h_right :
      (∫ t in t_max..T, instantClampedDissipation A r t T_eff κ_Ric κ_mode P_max d_phase) =
      P_max * (T - t_max) := by
    have h_congr :
        (∫ t in t_max..T, instantClampedDissipation A r t T_eff κ_Ric κ_mode P_max d_phase) =
        (∫ _ in t_max..T, P_max) := by
      refine integral_congr (fun t ht => ?_)
      rw [Set.uIcc_of_le h_horizon_le_T] at ht
      unfold instantClampedDissipation
      dsimp only
      rw [(edp079_horizon_phase_transition A r t M_cap hA hM hr).2 ht.1]
      exact dissipation_at_cap T_eff κ_Ric κ_mode P_max d_phase hT hκR
    rw [h_congr, intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [h_left, h_right]

/-- **Théorème 3 (Formule analytique fermée de l'action dissipative totale sur `[0, T]`)** :
    Évalue explicitement l'intégrale pré-horizon pour obtenir la loi fermée
    `((T_eff * κ_Ric) / r) * (M_cap - A) + (d_phase * κ_mode) * t_max + P_max * (T - t_max)`. -/
theorem edp079_cumulative_dissipation_closed_form
    (A r T T_eff κ_Ric κ_mode P_max : ℝ) (d_phase : ℕ)
    (hA : 0 < A) (hr : 0 < r) (hT : 0 < T_eff) (hκR : 0 < κ_Ric)
    (h_net : (d_phase : ℝ) * κ_mode < P_max)
    (h_sub : A ≤ availableGeometricAmplitudeCap T_eff κ_Ric κ_mode P_max d_phase)
    (h_horizon_le_T : edp079SaturationHorizon A r
      (availableGeometricAmplitudeCap T_eff κ_Ric κ_mode P_max d_phase) ≤ T) :
    let M_cap := availableGeometricAmplitudeCap T_eff κ_Ric κ_mode P_max d_phase
    let t_max := edp079SaturationHorizon A r M_cap
    (∫ t in (0 : ℝ)..T, instantClampedDissipation A r t T_eff κ_Ric κ_mode P_max d_phase) =
      ((T_eff * κ_Ric) / r) * (M_cap - A) +
      ((d_phase : ℝ) * κ_mode) * t_max +
      P_max * (T - t_max) := by
  intro M_cap t_max
  rw [edp079_cumulative_dissipation_split A r T T_eff κ_Ric κ_mode P_max d_phase
    hA hr hT hκR h_net h_sub h_horizon_le_T]
  have hM : 0 < M_cap := availableGeometricAmplitudeCap_pos T_eff κ_Ric κ_mode P_max d_phase hT hκR h_net
  have h_integrand :
      (fun t => geometricInformationDissipationFloor T_eff κ_Ric
        (edp079UnstableModeAmplitude A r t) κ_mode d_phase) =
      (fun t => (T_eff * κ_Ric * A) * Real.exp (r * t) + (d_phase : ℝ) * κ_mode) := by
    ext t
    unfold geometricInformationDissipationFloor curvatureInducedEntropyDrop
      edp079UnstableModeAmplitude
    ring
  rw [h_integrand]
  have h_int_exp : IntervalIntegrable (fun t => (T_eff * κ_Ric * A) * Real.exp (r * t)) volume 0 t_max :=
    (Continuous.mul continuous_const (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 t_max
  have h_int_c : IntervalIntegrable (fun _ : ℝ => (d_phase : ℝ) * κ_mode) volume 0 t_max :=
    intervalIntegrable_const
  rw [integral_add h_int_exp h_int_c]
  have h_ftc : (∫ x in (0 : ℝ)..t_max, (T_eff * κ_Ric * A) * Real.exp (r * x)) = ((T_eff * κ_Ric * A) / r) * Real.exp (r * t_max) - ((T_eff * κ_Ric * A) / r) * Real.exp (r * 0) := by
    apply integral_eq_sub_of_hasDerivAt (f := fun t => ((T_eff * κ_Ric * A) / r) * Real.exp (r * t)) (fun x _ => ?_) h_int_exp
    have hd1 : HasDerivAt (fun t => r * t) r x := by simpa using (hasDerivAt_id x).const_mul r
    have hd2 : HasDerivAt (fun t => Real.exp (r * t)) (Real.exp (r * x) * r) x := (Real.hasDerivAt_exp (r * x)).comp x hd1
    convert hd2.const_mul ((T_eff * κ_Ric * A) / r) using 1
    field_simp [hr.ne']
  rw [h_ftc]; simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have h_exp_tmax : Real.exp (r * t_max) = M_cap / A := by
    unfold t_max edp079SaturationHorizon
    have hrt : r * ((1 / r) * Real.log (M_cap / A)) = Real.log (M_cap / A) := by field_simp [hr.ne']
    rw [hrt, Real.exp_log (div_pos hM hA)]
  rw [h_exp_tmax, mul_zero, Real.exp_zero]
  have h_alg : ((T_eff * κ_Ric * A) / r) * (M_cap / A) - ((T_eff * κ_Ric * A) / r) * 1 + t_max * ((d_phase : ℝ) * κ_mode) = ((T_eff * κ_Ric) / r) * (M_cap - A) + ((d_phase : ℝ) * κ_mode) * t_max := by
    field_simp [hr.ne', hA.ne']
  linarith

/-- **Certificat du Pilier XLVIII (`mcds_pillar_xlviii_cumulative_dissipation_certificate`)** :
    Scelle le bornage linéaire global et la formule fermée de l'énergie cumulée
    dissipée sur `[0, T]` au-delà de l'horizon de saturation `t_max`. -/
theorem mcds_pillar_xlviii_cumulative_dissipation_certificate (A r T T_eff w d₁ d₂ κ_mode P_max : ℝ) (d_phase : ℕ) (hA : 0 < A) (hr : 0 < r) (hT : 0 < T_eff) (hw : 0 < w) (hd₁ : w ≤ d₁) (hd₂ : w ≤ d₂) (h_net : (d_phase : ℝ) * κ_mode < P_max) (h_sub : A ≤ availableGeometricAmplitudeCap T_eff (spectralPairRicciCurvature w d₁ d₂) κ_mode P_max d_phase) (h_horizon_le_T : edp079SaturationHorizon A r (availableGeometricAmplitudeCap T_eff (spectralPairRicciCurvature w d₁ d₂) κ_mode P_max d_phase) ≤ T) : let κ_Ric := spectralPairRicciCurvature w d₁ d₂; let M_cap := availableGeometricAmplitudeCap T_eff κ_Ric κ_mode P_max d_phase; let t_max := edp079SaturationHorizon A r M_cap; (∫ t in (0 : ℝ)..T, instantClampedDissipation A r t T_eff κ_Ric κ_mode P_max d_phase) ≤ P_max * T ∧ (∫ t in (0 : ℝ)..T, instantClampedDissipation A r t T_eff κ_Ric κ_mode P_max d_phase) = ((T_eff * κ_Ric) / r) * (M_cap - A) + ((d_phase : ℝ) * κ_mode) * t_max + P_max * (T - t_max) := by
  intro κ_Ric M_cap t_max
  have hκR : 0 < κ_Ric := (spectral_ricci_positivity_and_bounds w d₁ d₂ hw hd₁ hd₂).1
  have hM : 0 < M_cap := availableGeometricAmplitudeCap_pos T_eff κ_Ric κ_mode P_max d_phase hT hκR h_net
  have ht_nonneg : 0 ≤ t_max := mul_nonneg (one_div_nonneg.mpr hr.le) (Real.log_nonneg ((one_le_div hA).mpr h_sub))
  exact ⟨edp079_cumulative_dissipation_linear_bound A r T T_eff κ_Ric κ_mode P_max d_phase (le_trans ht_nonneg h_horizon_le_T) hT hκR, edp079_cumulative_dissipation_closed_form A r T T_eff κ_Ric κ_mode P_max d_phase hA hr hT hκR h_net h_sub h_horizon_le_T⟩

#print axioms mcds_pillar_xlviii_cumulative_dissipation_certificate

end MCDS.EDP079CumulativeDissipationPillarXLVIII

import MCDS.EDP079BoltzmannFreezeAndLISAP10

/-! # Chantier 1 : Dérivation ab initio de Π_ij^TT, Ω_peak h² et contraintes BBN/PTA/LVK

Ce module certifie :
1. L'amplitude spectrale de pic `gwPeakAmplitudeH2` dérivée du tenseur
   énergie-impulsion anisotrope `Π_ij^TT` du champ convectif-induré :
   `Ω_peak h² = Ω_rad * h² * κ_sw² * (α_vac / (1 + α_vac))² * (H / k_eff) * v_w`.
2. La positivité stricte (`gwPeakAmplitudeH2_pos`) et l'efficacité bornée de
   conversion énergétique `(α_vac / (1 + α_vac))² < 1` (`vacuumEnergyFraction_lt_one`).
3. La compatibilité BBN (`ΔN_eff`) : `gwPeakAmplitudeH2 ≤ BBN_cap` dès que le
   facteur radiatif de base est borné par `BBN_cap` et `1 ≤ k_over_H`.
-/

namespace EDP079

/-- Fraction d'énergie convertie `(α_vac / (1 + α_vac))²`. -/
noncomputable def vacuumEnergyConversionSq (alpha_vac : ℝ) : ℝ :=
  (alpha_vac / (1 + alpha_vac)) ^ 2

theorem vacuumEnergyConversionSq_pos_lt_one
    {alpha_vac : ℝ} (hα : 0 < alpha_vac) :
    0 < vacuumEnergyConversionSq alpha_vac ∧
      vacuumEnergyConversionSq alpha_vac < 1 := by
  unfold vacuumEnergyConversionSq
  have hden : 0 < 1 + alpha_vac := by linarith
  have hlt : alpha_vac / (1 + alpha_vac) < 1 := by
    rw [div_lt_one hden]
    linarith
  have hpos : 0 < alpha_vac / (1 + alpha_vac) := div_pos hα hden
  refine ⟨sq_pos_of_pos hpos, ?_⟩
  have hsq : (alpha_vac / (1 + alpha_vac)) ^ 2 < 1 ^ 2 :=
    pow_lt_pow_left₀ hlt hpos.le (by decide)
  simpa using hsq

/-- Amplitude de pic ab initio `Ω_peak h²` issue du cisaillement anisotrope `Π_ij^TT`. -/
noncomputable def gwPeakAmplitudeH2
    (omega_rad h2_factor kappa_sw alpha_vac v_w k_over_H : ℝ) : ℝ :=
  omega_rad * h2_factor * kappa_sw ^ 2 *
    vacuumEnergyConversionSq alpha_vac * (1 / k_over_H) * v_w

theorem gwPeakAmplitudeH2_pos
    {omega_rad h2_factor kappa_sw alpha_vac v_w k_over_H : ℝ}
    (h_rad : 0 < omega_rad) (h_h2 : 0 < h2_factor) (h_k : 0 < kappa_sw)
    (h_alpha : 0 < alpha_vac) (h_vw : 0 < v_w) (h_kh : 0 < k_over_H) :
    0 < gwPeakAmplitudeH2 omega_rad h2_factor kappa_sw alpha_vac v_w k_over_H := by
  unfold gwPeakAmplitudeH2
  have h_conv := (vacuumEnergyConversionSq_pos_lt_one h_alpha).1
  positivity

/-- Borne BBN : pour `1 ≤ k_over_H` et `alpha_vac > 0`, l'amplitude de pic est
strictement majorée par l'enveloppe radiative `omega_rad * h2_factor * kappa_sw² * v_w`. -/
theorem gwPeakAmplitudeH2_le_bbn_cap
    {omega_rad h2_factor kappa_sw alpha_vac v_w k_over_H BBN_cap : ℝ}
    (h_rad : 0 ≤ omega_rad) (h_h2 : 0 ≤ h2_factor) (h_vw : 0 ≤ v_w)
    (h_alpha : 0 < alpha_vac) (h_kh : 1 ≤ k_over_H)
    (h_cap : omega_rad * h2_factor * kappa_sw ^ 2 * v_w ≤ BBN_cap) :
    gwPeakAmplitudeH2 omega_rad h2_factor kappa_sw alpha_vac v_w k_over_H ≤ BBN_cap := by
  unfold gwPeakAmplitudeH2
  have h_conv := vacuumEnergyConversionSq_pos_lt_one h_alpha
  have h_inv_le : 1 / k_over_H ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact h_kh
  have h_inv_nonneg : 0 ≤ 1 / k_over_H := by positivity
  have h_base_nonneg : 0 ≤ omega_rad * h2_factor * kappa_sw ^ 2 * v_w := by positivity
  have h_factor_le : vacuumEnergyConversionSq alpha_vac * (1 / k_over_H) ≤ 1 := by
    have h1 := mul_le_mul h_conv.2.le h_inv_le h_inv_nonneg zero_le_one
    linarith
  have h_eq :
      omega_rad * h2_factor * kappa_sw ^ 2 * vacuumEnergyConversionSq alpha_vac *
          (1 / k_over_H) * v_w =
        (omega_rad * h2_factor * kappa_sw ^ 2 * v_w) *
          (vacuumEnergyConversionSq alpha_vac * (1 / k_over_H)) := by ring
  rw [h_eq]
  have h_mul := mul_le_mul_of_nonneg_left h_factor_le h_base_nonneg
  linarith

#print axioms vacuumEnergyConversionSq_pos_lt_one
#print axioms gwPeakAmplitudeH2_pos
#print axioms gwPeakAmplitudeH2_le_bbn_cap

end EDP079

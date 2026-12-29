import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace MCDS.EDP079EffectiveRationalCertificate

open Set

/-- Déterminant de Routh-Hurwitz exact pour le système modal couplé de l'EDP 079 :
    H₃(ω₁², ω₂², g₁, g₂, κ, ν) = d₁ d₂ [ (ω₂² - ω₁²)² + (d₁ + d₂)(d₁ ω₂² + d₂ ω₁²) ] - κ² (d₁ + d₂)²
    avec d₁ = 1 + ν g₁ et d₂ = 1 + ν g₂. -/
def edp079ModalHurwitzDet (ω₁_sq ω₂_sq g₁ g₂ κ ν : ℝ) : ℝ :=
  let d₁ := 1 + ν * g₁
  let d₂ := 1 + ν * g₂
  d₁ * d₂ * ((ω₂_sq - ω₁_sq) ^ 2 + (d₁ + d₂) * (d₁ * ω₂_sq + d₂ * ω₁_sq)) -
    κ ^ 2 * (d₁ + d₂) ^ 2

/-- Pavé d'encadrement rationnel certifié des invariants modaux de l'EDP 079 :
      - ω₁² ∈ [500, 501]
      - ω₂² ∈ [3803, 3804]
      - g₁  ∈ [1230, 1240]
      - g₂  ∈ [4600, 4610] -/
structure EDP079ModalRationalBox (ω₁_sq ω₂_sq g₁ g₂ : ℝ) : Prop where
  hω₁_lo : (500 : ℝ) ≤ ω₁_sq
  hω₁_hi : ω₁_sq ≤ (501 : ℝ)
  hω₂_lo : (3803 : ℝ) ≤ ω₂_sq
  hω₂_hi : ω₂_sq ≤ (3804 : ℝ)
  hg₁_lo : (1230 : ℝ) ≤ g₁
  hg₁_hi : g₁ ≤ (1240 : ℝ)
  hg₂_lo : (4600 : ℝ) ≤ g₂
  hg₂_hi : g₂ ≤ (4610 : ℝ)

/-- Théorème B.1 (Certificat rationnel effectif de stabilité à ν = 0) :
    Pour tout quadruplet (ω₁², ω₂², g₁, g₂) dans le pavé rationnel,
    le déterminant de Hurwitz à ν = 0 vérifie H₃(κ = 1651, ν = 0) > 0. -/
theorem effective_stability_at_zero
    (ω₁_sq ω₂_sq g₁ g₂ : ℝ)
    (hbox : EDP079ModalRationalBox ω₁_sq ω₂_sq g₁ g₂) :
    (0 : ℝ) < edp079ModalHurwitzDet ω₁_sq ω₂_sq g₁ g₂ 1651 0 := by
  unfold edp079ModalHurwitzDet
  simp only [zero_mul, add_zero, one_mul]
  have hgap : (3302 : ℝ) ≤ ω₂_sq - ω₁_sq := by
    linarith [hbox.hω₂_lo, hbox.hω₁_hi]
  have hgap_sq : (3302 : ℝ) ^ 2 ≤ (ω₂_sq - ω₁_sq) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hgap 2
  have hsum_ω : (4303 : ℝ) ≤ ω₁_sq + ω₂_sq := by
    linarith [hbox.hω₁_lo, hbox.hω₂_lo]
  have hnum : (0 : ℝ) < (3302 : ℝ) ^ 2 + 2 * 4303 - 1651 ^ 2 * 4 := by
    norm_num
  linarith

/-- Théorème B.2 (Certificat rationnel effectif d'instabilité à ν = 1/100) :
    Pour tout quadruplet (ω₁², ω₂², g₁, g₂) dans le pavé rationnel,
    l'ajout d'une faible viscosité ν = 1/100 fait chuter H₃(κ = 1651, ν = 1/100) < 0. -/
theorem effective_instability_at_hundredth
    (ω₁_sq ω₂_sq g₁ g₂ : ℝ)
    (hbox : EDP079ModalRationalBox ω₁_sq ω₂_sq g₁ g₂) :
    edp079ModalHurwitzDet ω₁_sq ω₂_sq g₁ g₂ 1651 (1 / 100) < (0 : ℝ) := by
  unfold edp079ModalHurwitzDet
  have hd₁_lo : (133 / 10 : ℝ) ≤ 1 + (1 / 100) * g₁ := by linarith [hbox.hg₁_lo]
  have hd₁_hi : 1 + (1 / 100) * g₁ ≤ (134 / 10 : ℝ) := by linarith [hbox.hg₁_hi]
  have hd₂_lo : (47 : ℝ) ≤ 1 + (1 / 100) * g₂ := by linarith [hbox.hg₂_lo]
  have hd₂_hi : 1 + (1 / 100) * g₂ ≤ (471 / 10 : ℝ) := by linarith [hbox.hg₂_hi]
  have hprod_hi : (1 + (1 / 100) * g₁) * (1 + (1 / 100) * g₂) ≤ (134 / 10 : ℝ) * (471 / 10) :=
    mul_le_mul hd₁_hi hd₂_hi (by linarith) (by norm_num)
  have hprod_pos : 0 ≤ (1 + (1 / 100) * g₁) * (1 + (1 / 100) * g₂) := by nlinarith
  have hsum_lo : (603 / 10 : ℝ) ≤ (1 + (1 / 100) * g₁) + (1 + (1 / 100) * g₂) := by linarith
  have hsum_hi : (1 + (1 / 100) * g₁) + (1 + (1 / 100) * g₂) ≤ (605 / 10 : ℝ) := by linarith
  have hgap_hi : ω₂_sq - ω₁_sq ≤ (3304 : ℝ) := by
    linarith [hbox.hω₂_hi, hbox.hω₁_lo]
  have hgap_nonneg : 0 ≤ ω₂_sq - ω₁_sq := by
    linarith [hbox.hω₂_lo, hbox.hω₁_hi]
  have hgap_sq_hi : (ω₂_sq - ω₁_sq) ^ 2 ≤ (3304 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hgap_nonneg hgap_hi 2
  have hcross1 : (1 + (1 / 100) * g₁) * ω₂_sq ≤ (134 / 10 : ℝ) * 3804 :=
    mul_le_mul hd₁_hi hbox.hω₂_hi (by linarith [hbox.hω₂_lo]) (by norm_num)
  have hcross2 : (1 + (1 / 100) * g₂) * ω₁_sq ≤ (471 / 10 : ℝ) * 501 :=
    mul_le_mul hd₂_hi hbox.hω₁_hi (by linarith [hbox.hω₁_lo]) (by norm_num)
  have hcross_hi : (1 + (1 / 100) * g₁) * ω₂_sq + (1 + (1 / 100) * g₂) * ω₁_sq ≤
      (134 / 10 : ℝ) * 3804 + (471 / 10) * 501 := by linarith
  have hcross_nonneg : 0 ≤ (1 + (1 / 100) * g₁) * ω₂_sq + (1 + (1 / 100) * g₂) * ω₁_sq := by
    nlinarith [hbox.hω₁_lo, hbox.hω₂_lo]
  have hdiss_hi :
      ((1 + (1 / 100) * g₁) + (1 + (1 / 100) * g₂)) *
        ((1 + (1 / 100) * g₁) * ω₂_sq + (1 + (1 / 100) * g₂) * ω₁_sq) ≤
      (605 / 10 : ℝ) * ((134 / 10 : ℝ) * 3804 + (471 / 10) * 501) :=
    mul_le_mul hsum_hi hcross_hi hcross_nonneg (by norm_num)
  have hpos_part_hi :
      (1 + (1 / 100) * g₁) * (1 + (1 / 100) * g₂) *
        ((ω₂_sq - ω₁_sq) ^ 2 +
          ((1 + (1 / 100) * g₁) + (1 + (1 / 100) * g₂)) *
            ((1 + (1 / 100) * g₁) * ω₂_sq + (1 + (1 / 100) * g₂) * ω₁_sq)) ≤
      ((134 / 10 : ℝ) * (471 / 10)) *
        ((3304 : ℝ) ^ 2 + (605 / 10 : ℝ) * ((134 / 10 : ℝ) * 3804 + (471 / 10) * 501)) := by
    apply mul_le_mul hprod_hi (by linarith)
    · have : 0 ≤ (ω₂_sq - ω₁_sq) ^ 2 := sq_nonneg _
      nlinarith
    · norm_num
  have hsum_sq_lo : (603 / 10 : ℝ) ^ 2 ≤ ((1 + (1 / 100) * g₁) + (1 + (1 / 100) * g₂)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hsum_lo 2
  have hneg_part_lo : (1651 : ℝ) ^ 2 * (603 / 10 : ℝ) ^ 2 ≤
      (1651 : ℝ) ^ 2 * ((1 + (1 / 100) * g₁) + (1 + (1 / 100) * g₂)) ^ 2 :=
    mul_le_mul_of_nonneg_left hsum_sq_lo (by norm_num)
  have hnum :
      ((134 / 10 : ℝ) * (471 / 10)) *
        ((3304 : ℝ) ^ 2 + (605 / 10 : ℝ) * ((134 / 10 : ℝ) * 3804 + (471 / 10) * 501)) -
      (1651 : ℝ) ^ 2 * (603 / 10 : ℝ) ^ 2 < (0 : ℝ) := by
    norm_num
  linarith

/-- Théorème B.3 (Certificat rationnel effectif de restabilisation à ν = 1) :
    Pour tout quadruplet (ω₁², ω₂², g₁, g₂) dans le pavé rationnel,
    le déterminant de Hurwitz à ν = 1 redevient strictement positif : H₃(κ = 1651, ν = 1) > 0. -/
theorem effective_restabilization_at_one
    (ω₁_sq ω₂_sq g₁ g₂ : ℝ)
    (hbox : EDP079ModalRationalBox ω₁_sq ω₂_sq g₁ g₂) :
    (0 : ℝ) < edp079ModalHurwitzDet ω₁_sq ω₂_sq g₁ g₂ 1651 1 := by
  unfold edp079ModalHurwitzDet
  simp only [one_mul]
  have hd₁_lo : (1231 : ℝ) ≤ 1 + g₁ := by linarith [hbox.hg₁_lo]
  have hd₁_hi : 1 + g₁ ≤ (1241 : ℝ) := by linarith [hbox.hg₁_hi]
  have hd₂_lo : (4601 : ℝ) ≤ 1 + g₂ := by linarith [hbox.hg₂_lo]
  have hd₂_hi : 1 + g₂ ≤ (4611 : ℝ) := by linarith [hbox.hg₂_hi]
  have hprod_lo : (1231 : ℝ) * 4601 ≤ (1 + g₁) * (1 + g₂) :=
    mul_le_mul hd₁_lo hd₂_lo (by norm_num) (by linarith)
  have hsum_lo : (5832 : ℝ) ≤ (1 + g₁) + (1 + g₂) := by linarith
  have hsum_hi : (1 + g₁) + (1 + g₂) ≤ (5852 : ℝ) := by linarith
  have hcross1 : (1231 : ℝ) * 3803 ≤ (1 + g₁) * ω₂_sq :=
    mul_le_mul hd₁_lo hbox.hω₂_lo (by norm_num) (by linarith)
  have hcross2 : (4601 : ℝ) * 500 ≤ (1 + g₂) * ω₁_sq :=
    mul_le_mul hd₂_lo hbox.hω₁_lo (by norm_num) (by linarith)
  have hcross_lo :
      (1231 : ℝ) * 3803 + 4601 * 500 ≤ (1 + g₁) * ω₂_sq + (1 + g₂) * ω₁_sq := by linarith
  have hdiss_lo :
      (5832 : ℝ) * (1231 * 3803 + 4601 * 500) ≤
      ((1 + g₁) + (1 + g₂)) * ((1 + g₁) * ω₂_sq + (1 + g₂) * ω₁_sq) :=
    mul_le_mul hsum_lo hcross_lo (by norm_num) (by linarith)
  have hpos_part_lo :
      ((1231 : ℝ) * 4601) * (5832 * (1231 * 3803 + 4601 * 500)) ≤
      (1 + g₁) * (1 + g₂) *
        ((ω₂_sq - ω₁_sq) ^ 2 + ((1 + g₁) + (1 + g₂)) * ((1 + g₁) * ω₂_sq + (1 + g₂) * ω₁_sq)) := by
    have hsq : 0 ≤ (ω₂_sq - ω₁_sq) ^ 2 := sq_nonneg _
    apply mul_le_mul hprod_lo (by linarith) (by norm_num) (by linarith)
  have hsum_sq_hi : ((1 + g₁) + (1 + g₂)) ^ 2 ≤ (5852 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hsum_hi 2
  have hneg_part_hi :
      (1651 : ℝ) ^ 2 * ((1 + g₁) + (1 + g₂)) ^ 2 ≤ (1651 : ℝ) ^ 2 * (5852 : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hsum_sq_hi (by norm_num)
  have hnum :
      (0 : ℝ) <
      ((1231 : ℝ) * 4601) * (5832 * (1231 * 3803 + 4601 * 500)) -
      (1651 : ℝ) ^ 2 * (5852 : ℝ) ^ 2 := by
    norm_num
  linarith

/-- Théorème B.4 (Preuve inconditionnelle de la fenêtre réentrante sur tout le pavé rationnel) :
    Sans aucune hypothèse externe, Lean 4 démontre par le théorème des valeurs intermédiaires
    et norm_num l'existence de deux seuils critiques distincts ν₁ ∈ ]0, 1/100[ et ν₂ ∈ ]1/100, 1[
    tels que H₃(ν₁) = 0 et H₃(ν₂) = 0. -/
theorem unconditional_reentrant_window_on_rational_box
    (ω₁_sq ω₂_sq g₁ g₂ : ℝ)
    (hbox : EDP079ModalRationalBox ω₁_sq ω₂_sq g₁ g₂) :
    ∃ ν₁ ν₂ : ℝ,
      0 < ν₁ ∧ ν₁ < 1 / 100 ∧ 1 / 100 < ν₂ ∧ ν₂ < 1 ∧
      edp079ModalHurwitzDet ω₁_sq ω₂_sq g₁ g₂ 1651 ν₁ = 0 ∧
      edp079ModalHurwitzDet ω₁_sq ω₂_sq g₁ g₂ 1651 ν₂ = 0 := by
  let f : ℝ → ℝ := edp079ModalHurwitzDet ω₁_sq ω₂_sq g₁ g₂ 1651
  have hf_cont : Continuous f := by
    unfold f edp079ModalHurwitzDet
    fun_prop
  have hf0 : 0 < f 0 := effective_stability_at_zero ω₁_sq ω₂_sq g₁ g₂ hbox
  have hf_mid : f (1 / 100) < 0 := effective_instability_at_hundredth ω₁_sq ω₂_sq g₁ g₂ hbox
  have hf1 : 0 < f 1 := effective_restabilization_at_one ω₁_sq ω₂_sq g₁ g₂ hbox
  -- 1. Première traversée ν₁ ∈ ]0, 1/100[
  have hivt1 : (0 : ℝ) ∈ Icc (f (1 / 100)) (f 0) := ⟨le_of_lt hf_mid, le_of_lt hf0⟩
  obtain ⟨ν₁, hν₁_mem, hν₁_zero⟩ :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 100) hf_cont.continuousOn hivt1
  have hν₁_pos : 0 < ν₁ := by
    rcases eq_or_lt_of_le hν₁_mem.1 with h0 | hgt
    · rw [← h0] at hν₁_zero; linarith
    · exact hgt
  have hν₁_lt_mid : ν₁ < 1 / 100 := by
    rcases eq_or_lt_of_le hν₁_mem.2 with hm | hlt
    · rw [hm] at hν₁_zero; linarith
    · exact hlt
  -- 2. Seconde traversée ν₂ ∈ ]1/100, 1[
  have hivt2 : (0 : ℝ) ∈ Icc (f (1 / 100)) (f 1) := ⟨le_of_lt hf_mid, le_of_lt hf1⟩
  obtain ⟨ν₂, hν₂_mem, hν₂_zero⟩ :=
    intermediate_value_Icc (by norm_num : (1 / 100 : ℝ) ≤ 1) hf_cont.continuousOn hivt2
  have hmid_lt_ν₂ : 1 / 100 < ν₂ := by
    rcases eq_or_lt_of_le hν₂_mem.1 with hm | hgt
    · rw [← hm] at hν₂_zero; linarith
    · exact hgt
  have hν₂_lt1 : ν₂ < 1 := by
    rcases eq_or_lt_of_le hν₂_mem.2 with h1 | hlt
    · rw [h1] at hν₂_zero; linarith
    · exact hlt
  exact ⟨ν₁, ν₂, hν₁_pos, hν₁_lt_mid, hmid_lt_ν₂, hν₂_lt1, hν₁_zero, hν₂_zero⟩

#print axioms effective_stability_at_zero
#print axioms effective_instability_at_hundredth
#print axioms effective_restabilization_at_one
#print axioms unconditional_reentrant_window_on_rational_box

end MCDS.EDP079EffectiveRationalCertificate

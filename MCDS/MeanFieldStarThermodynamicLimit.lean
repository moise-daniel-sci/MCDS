import MCDS.MultiResonatorStarNetwork
import MCDS.HiddenModeEntropyBounce
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section

namespace MCDS.MeanFieldStarThermodynamicLimit

open MCDS.CoupledModalGenerator
open MCDS.HiddenModeEntropyBounce
open MCDS.MultiResonatorStarNetwork
open SpectralEvolutionSystem
open Filter Topology

def uniformBusIter (a theta : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => Real.sin theta * a + Real.cos theta * uniformBusIter a theta k

lemma uniformBusIter_eq_geom_sum (a theta : ℝ) (k : ℕ) :
    uniformBusIter a theta k =
    a * Real.sin theta * ∑ j ∈ Finset.range k, (Real.cos theta) ^ j := by
  induction k with
  | zero => simp [uniformBusIter]
  | succ n ih =>
    simp only [uniformBusIter, ih, Finset.sum_range_succ', pow_zero, pow_succ', ← Finset.mul_sum]
    ring

lemma uniformBusIter_closed_form (a theta : ℝ) (M : ℕ) (hcos : Real.cos theta ≠ 1) :
    uniformBusIter a theta M =
    a * Real.sin theta * (1 - (Real.cos theta) ^ M) / (1 - Real.cos theta) := by
  rw [uniformBusIter_eq_geom_sum]
  have h_sub_ne : 1 - Real.cos theta ≠ 0 := sub_ne_zero.mpr hcos.symm
  have h_geom : (∑ j ∈ Finset.range M, (Real.cos theta) ^ j) * (1 - Real.cos theta) =
      1 - (Real.cos theta) ^ M := by
    induction M with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      ring
  calc
    a * Real.sin theta * ∑ j ∈ Finset.range M, (Real.cos theta) ^ j
      = (a * Real.sin theta * ((∑ j ∈ Finset.range M, (Real.cos theta) ^ j) *
          (1 - Real.cos theta))) / (1 - Real.cos theta) := by
          field_simp [h_sub_ne]
    _ = a * Real.sin theta * (1 - (Real.cos theta) ^ M) / (1 - Real.cos theta) := by
          rw [h_geom]

def meanFieldBusAmplitude (E0 alpha : ℝ) (M : ℕ) : ℝ :=
  let s := alpha / Real.sqrt (M : ℝ)
  let c := Real.sqrt (1 - alpha ^ 2 / (M : ℝ))
  let a := Real.sqrt (E0 / (M : ℝ))
  a * s * (1 - c ^ M) / (1 - c)

def collectiveAdvenanceEfficiency (alpha : ℝ) : ℝ :=
  (4 / alpha ^ 2) * (1 - Real.exp (- (alpha ^ 2 / 2))) ^ 2

lemma meanField_cos_pow_tendsto_exp (alpha : ℝ) :
    Tendsto (fun M : ℕ => (Real.sqrt (1 - alpha ^ 2 / (M : ℝ))) ^ M)
      atTop (nhds (Real.exp (- (alpha ^ 2 / 2)))) := by
  have h_one_sub :
      Tendsto (fun M : ℕ => (1 + (- alpha ^ 2) / (M : ℝ)) ^ M)
        atTop (nhds (Real.exp (- alpha ^ 2))) := by
    have h_deriv : HasDerivAt Real.log 1 1 := by simpa using Real.hasDerivAt_log one_ne_zero
    have h_slope : Tendsto (fun t : ℝ => t⁻¹ * (Real.log (1 + t) - Real.log 1)) (𝓝[≠] 0) (nhds 1) := by
      simpa [hasDerivAt_iff_tendsto_slope_zero] using h_deriv
    have h_tend0 : Tendsto (fun M : ℕ => (- alpha ^ 2) / (M : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h_mul : Tendsto (fun M : ℕ => (M : ℝ) * Real.log (1 + (- alpha ^ 2) / (M : ℝ)))
        atTop (nhds (- alpha ^ 2)) := by
      by_cases ha0 : alpha = 0
      · simp [ha0]
      · have h_ne : ∀ᶠ M : ℕ in atTop, (- alpha ^ 2) / (M : ℝ) ≠ 0 := by
          filter_upwards [eventually_gt_atTop 0] with M hM
          exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 ha0)) (Nat.cast_ne_zero.mpr (by omega))
        have h_nhds_ne : Tendsto (fun M : ℕ => (- alpha ^ 2) / (M : ℝ)) atTop (𝓝[≠] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h_tend0 h_ne
        have h_comp := (h_slope.comp h_nhds_ne).const_mul (- alpha ^ 2)
        rw [mul_one] at h_comp
        refine h_comp.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with M hM
        have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp only [Function.comp_apply, Real.log_one, sub_zero]
        field_simp [hM_ne]
    have h_exp := (Real.continuous_exp.tendsto _).comp h_mul
    refine h_exp.congr' ?_
    filter_upwards [eventually_gt_atTop (Nat.ceil (alpha ^ 2) + 1)] with M hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have h_pos1 : 0 < 1 + (- alpha ^ 2) / (M : ℝ) := by
      have h1 : alpha ^ 2 ≤ (Nat.ceil (alpha ^ 2) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (alpha ^ 2) : ℝ) < (M : ℝ) := Nat.cast_lt.mpr (by omega)
      have h3 : alpha ^ 2 / (M : ℝ) < 1 := (div_lt_one hM_pos).mpr (by linarith)
      rw [neg_div]; linarith
    simp only [Function.comp_apply]
    rw [Real.exp_nat_mul, Real.exp_log h_pos1]
  have h_ev :
      ∀ᶠ M : ℕ in atTop,
        ((Real.sqrt (1 - alpha ^ 2 / (M : ℝ))) ^ M) ^ 2 =
        (1 + (- alpha ^ 2) / (M : ℝ)) ^ M := by
    filter_upwards [eventually_gt_atTop (Nat.ceil (alpha ^ 2) + 1)] with M hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have h_le : alpha ^ 2 ≤ (M : ℝ) := by
      have h1 : alpha ^ 2 ≤ (Nat.ceil (alpha ^ 2) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (alpha ^ 2) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (by omega)
      linarith
    have h_nonneg : 0 ≤ 1 - alpha ^ 2 / (M : ℝ) := by
      rw [sub_nonneg, div_le_one hM_pos]
      exact h_le
    calc
      ((Real.sqrt (1 - alpha ^ 2 / (M : ℝ))) ^ M) ^ 2
        = ((Real.sqrt (1 - alpha ^ 2 / (M : ℝ))) ^ 2) ^ M := by ring
      _ = (1 - alpha ^ 2 / (M : ℝ)) ^ M := by rw [Real.sq_sqrt h_nonneg]
      _ = (1 + (- alpha ^ 2) / (M : ℝ)) ^ M := by ring
  have h_sq_tendsto :
      Tendsto (fun M : ℕ => ((Real.sqrt (1 - alpha ^ 2 / (M : ℝ))) ^ M) ^ 2)
        atTop (nhds ((Real.exp (- (alpha ^ 2 / 2))) ^ 2)) := by
    have h_exp_eq : (Real.exp (- (alpha ^ 2 / 2))) ^ 2 = Real.exp (- alpha ^ 2) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [h_exp_eq]
    exact h_one_sub.congr' (h_ev.mono fun _ h => h.symm)
  have h_sqrt := (Real.continuous_sqrt.tendsto _).comp h_sq_tendsto
  have h_rhs : Real.sqrt ((Real.exp (- (alpha ^ 2 / 2))) ^ 2) = Real.exp (- (alpha ^ 2 / 2)) :=
    Real.sqrt_sq (Real.exp_pos _).le
  rw [h_rhs] at h_sqrt
  refine h_sqrt.congr' ?_
  filter_upwards with M
  exact Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) M)

theorem mean_field_star_bus_energy_tendsto
    (E0 alpha : ℝ) (hE0 : 0 ≤ E0) (halpha : 0 < alpha) :
    Tendsto (fun M : ℕ => (meanFieldBusAmplitude E0 alpha M) ^ 2)
      atTop (nhds (E0 * collectiveAdvenanceEfficiency alpha)) := by
  have h_c_tendsto :
      Tendsto (fun M : ℕ => Real.sqrt (1 - alpha ^ 2 / (M : ℝ))) atTop (nhds 1) := by
    have h0 : Tendsto (fun M : ℕ => 1 - alpha ^ 2 / (M : ℝ)) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at h0
    have h1 := (Real.continuous_sqrt.tendsto 1).comp h0
    rw [Real.sqrt_one] at h1
    exact h1
  have h_pow_tendsto := meanField_cos_pow_tendsto_exp alpha
  have h_ev_eq :
      ∀ᶠ M : ℕ in atTop,
        (meanFieldBusAmplitude E0 alpha M) ^ 2 =
        (E0 * (1 + Real.sqrt (1 - alpha ^ 2 / (M : ℝ))) ^ 2 / alpha ^ 2) *
        (1 - (Real.sqrt (1 - alpha ^ 2 / (M : ℝ))) ^ M) ^ 2 := by
    filter_upwards [eventually_gt_atTop (Nat.ceil (alpha ^ 2) + 1)] with M hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have h_lt : alpha ^ 2 < (M : ℝ) := by
      have h1 : alpha ^ 2 ≤ (Nat.ceil (alpha ^ 2) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (alpha ^ 2) : ℝ) < (M : ℝ) := Nat.cast_lt.mpr (by omega)
      linarith
    have h_pos_rad : 0 < 1 - alpha ^ 2 / (M : ℝ) := by
      rw [sub_pos, div_lt_one hM_pos]
      exact h_lt
    set c := Real.sqrt (1 - alpha ^ 2 / (M : ℝ))
    have hc_lt1 : c < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]
      simp only [one_pow]
      linarith [div_pos (sq_pos_of_pos halpha) hM_pos]
    have h1mc_ne : 1 - c ≠ 0 := sub_ne_zero.mpr (ne_of_gt hc_lt1)
    have h1pc_ne : 1 + c ≠ 0 := ne_of_gt (by linarith [Real.sqrt_nonneg (1 - alpha ^ 2 / (M : ℝ))])
    have hc_sq : c ^ 2 = 1 - alpha ^ 2 / (M : ℝ) := Real.sq_sqrt h_pos_rad.le
    have h_diff_sq : (1 - c) * (1 + c) = alpha ^ 2 / (M : ℝ) := by
      calc
        (1 - c) * (1 + c) = 1 - c ^ 2 := by ring
        _ = 1 - (1 - alpha ^ 2 / (M : ℝ)) := by rw [hc_sq]
        _ = alpha ^ 2 / (M : ℝ) := by ring
    have ha_sq : (Real.sqrt (E0 / (M : ℝ))) ^ 2 = E0 / (M : ℝ) :=
      Real.sq_sqrt (div_nonneg hE0 hM_pos.le)
    have hs_sq : (alpha / Real.sqrt (M : ℝ)) ^ 2 = alpha ^ 2 / (M : ℝ) := by
      rw [div_pow, Real.sq_sqrt hM_pos.le]
    have halpha_ne : alpha ≠ 0 := ne_of_gt halpha
    have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
    unfold meanFieldBusAmplitude
    dsimp only
    have h_alg :
        ((E0 / (M : ℝ)) * (alpha ^ 2 / (M : ℝ)) * (1 - c ^ M) ^ 2) / (1 - c) ^ 2 =
        (E0 * (1 + c) ^ 2 / alpha ^ 2) * (1 - c ^ M) ^ 2 := by
      rw [← h_diff_sq]
      have h_lhs_num :
          ((E0 / (M : ℝ)) * ((1 - c) * (1 + c)) * (1 - c ^ M) ^ 2) / (1 - c) ^ 2 =
          (E0 * ((1 - c) * (1 + c)) * (1 - c ^ M) ^ 2) / ((M : ℝ) * (1 - c) ^ 2) := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_div]
      have h_rhs_num :
          (E0 * (1 + c) ^ 2 / ((1 - c) * (1 + c) * (M : ℝ))) * (1 - c ^ M) ^ 2 =
          (E0 * (1 + c) ^ 2 * (1 - c ^ M) ^ 2) / ((M : ℝ) * ((1 - c) * (1 + c))) := by
        rw [div_mul_eq_mul_div]
        ring_nf
      have h_den1 : (M : ℝ) * (1 - c) ^ 2 ≠ 0 := mul_ne_zero hM_ne (pow_ne_zero 2 h1mc_ne)
      have h_den2 : (M : ℝ) * ((1 - c) * (1 + c)) ≠ 0 :=
        mul_ne_zero hM_ne (mul_ne_zero h1mc_ne h1pc_ne)
      have h_mid :
          (E0 * ((1 - c) * (1 + c)) * (1 - c ^ M) ^ 2) / ((M : ℝ) * (1 - c) ^ 2) =
          (E0 * (1 + c) ^ 2 * (1 - c ^ M) ^ 2) / ((M : ℝ) * ((1 - c) * (1 + c))) := by
        rw [div_eq_div_iff h_den1 h_den2]
        ring
      have h_alpha_eq : (1 - c) * (1 + c) * (M : ℝ) = alpha ^ 2 := by
        rw [h_diff_sq]
        field_simp [hM_ne]
      calc
        ((E0 / (M : ℝ)) * ((1 - c) * (1 + c)) * (1 - c ^ M) ^ 2) / (1 - c) ^ 2
          = (E0 * ((1 - c) * (1 + c)) * (1 - c ^ M) ^ 2) / ((M : ℝ) * (1 - c) ^ 2) := h_lhs_num
        _ = (E0 * (1 + c) ^ 2 * (1 - c ^ M) ^ 2) / ((M : ℝ) * ((1 - c) * (1 + c))) := h_mid
        _ = (E0 * (1 + c) ^ 2 / ((1 - c) * (1 + c) * (M : ℝ))) * (1 - c ^ M) ^ 2 := h_rhs_num.symm
        _ = (E0 * (1 + c) ^ 2 / alpha ^ 2) * (1 - c ^ M) ^ 2 := by rw [h_alpha_eq]
    calc
      (Real.sqrt (E0 / (M : ℝ)) * (alpha / Real.sqrt (M : ℝ)) * (1 - c ^ M) / (1 - c)) ^ 2
        = ((Real.sqrt (E0 / (M : ℝ))) ^ 2 * (alpha / Real.sqrt (M : ℝ)) ^ 2 * (1 - c ^ M) ^ 2) /
          (1 - c) ^ 2 := by rw [div_pow, mul_pow, mul_pow]
      _ = ((E0 / (M : ℝ)) * (alpha ^ 2 / (M : ℝ)) * (1 - c ^ M) ^ 2) / (1 - c) ^ 2 := by
          rw [ha_sq, hs_sq]
      _ = (E0 * (1 + c) ^ 2 / alpha ^ 2) * (1 - c ^ M) ^ 2 := h_alg
  have h_prefactor :
      Tendsto (fun M : ℕ => E0 * (1 + Real.sqrt (1 - alpha ^ 2 / (M : ℝ))) ^ 2 / alpha ^ 2)
        atTop (nhds (E0 * (1 + 1) ^ 2 / alpha ^ 2)) := by
    exact ((tendsto_const_nhds.mul ((tendsto_const_nhds.add h_c_tendsto).pow 2)).div_const _)
  have h_factor2 :
      Tendsto (fun M : ℕ => (1 - (Real.sqrt (1 - alpha ^ 2 / (M : ℝ))) ^ M) ^ 2)
        atTop (nhds ((1 - Real.exp (- (alpha ^ 2 / 2))) ^ 2)) :=
    (tendsto_const_nhds.sub h_pow_tendsto).pow 2
  have h_prod := h_prefactor.mul h_factor2
  have h_limit_eq :
      (E0 * (1 + 1) ^ 2 / alpha ^ 2) * (1 - Real.exp (- (alpha ^ 2 / 2))) ^ 2 =
      E0 * collectiveAdvenanceEfficiency alpha := by
    unfold collectiveAdvenanceEfficiency
    ring
  rw [h_limit_eq] at h_prod
  exact h_prod.congr' (h_ev_eq.mono fun _ h => h.symm)

theorem mcds_pillar_xxxvii_thermodynamic_limit_certificate
    (E0 alpha κ_mode : ℝ) (hE0 : 0 ≤ E0) (halpha : 0 < alpha) (hκ_mode : 0 < κ_mode)
    {S : SpectralEvolutionSystem}
    [NormedAddCommGroup S.State] [NormedSpace ℝ S.State] [Fintype S.Mode]
    {G : AbstractSpectralGenerator S} {sig : AdmissibleDissipativeSignature}
    (R : FiniteHiddenEntropyRegister G sig)
    (h_norm : E0 ≤ hiddenModeEntropy R.d_hidden κ_mode) :
    (∀ (a theta : ℝ) (M : ℕ), Real.cos theta ≠ 1 →
      uniformBusIter a theta M =
      a * Real.sin theta * (1 - (Real.cos theta) ^ M) / (1 - Real.cos theta)) ∧
    Tendsto (fun M : ℕ => (meanFieldBusAmplitude E0 alpha M) ^ 2)
      atTop (nhds (E0 * collectiveAdvenanceEfficiency alpha)) ∧
    (E0 ≤ phaseObstructionEntropyCeiling R.d_phase κ_mode) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a theta M hcos
    exact uniformBusIter_closed_form a theta M hcos
  · exact mean_field_star_bus_energy_tendsto E0 alpha hE0 halpha
  · have h_ent := (hidden_entropy_bounded_by_phase_obstruction R hκ_mode).2.1
    linarith

#print axioms mcds_pillar_xxxvii_thermodynamic_limit_certificate

end MCDS.MeanFieldStarThermodynamicLimit
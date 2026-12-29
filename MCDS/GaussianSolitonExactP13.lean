import MCDS.DynamicClosuresP12
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus

namespace MCDS.GaussianSolitonExactP13

open Real MeasureTheory MCDS.DynamicDerivationP11 MCDS.DynamicClosuresP12

/-!
# Pilier XIII : Calcul Exact de la Constante Biharmonique Gaussienne `κ₂ = 3 / 4`
Pour le profil fondamental normalisé `φ(y) = π^(-1/4) * exp(-y² / 2)` (`‖φ‖²_{L²} = 1`),
nous prouvons :
1. `φ''(y) = π^(-1/4) * (y² - 1) * exp(-y² / 2)` et `Measurable φ''`,
2. Les moments gaussiens pairs par intégration par parties sur `ℝ` :
   `∫ y, y² * exp(-y²) = √π / 2` et `∫ y, y⁴ * exp(-y²) = 3 * √π / 4`,
3. La valeur fermée exacte `κ₂ = ∫ y : ℝ, (φ'' y)² = 3 / 4`,
4. Le théorème de non-effondrement explicite sans aucune constante inconnue :
   `R(t) ≥ (3 * β * ε / (8 * I_EDP(0)))^(1/4) > 0`.
-/

noncomputable def normalizedGaussianProfile (y : ℝ) : ℝ :=
  Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-(y ^ 2) / 2)

noncomputable def normalizedGaussianFirstDeriv (y : ℝ) : ℝ :=
  -y * normalizedGaussianProfile y

noncomputable def normalizedGaussianSecondDeriv (y : ℝ) : ℝ :=
  (y ^ 2 - 1) * normalizedGaussianProfile y

/-- Théorème 1 (Dérivation exacte de la gaussienne normalisée et mesurabilité de `φ''`) -/
theorem normalized_gaussian_derivs_and_measurable :
    (∀ y : ℝ, HasDerivAt normalizedGaussianProfile (normalizedGaussianFirstDeriv y) y) ∧
    (∀ y : ℝ, HasDerivAt normalizedGaussianFirstDeriv (normalizedGaussianSecondDeriv y) y) ∧
    Measurable normalizedGaussianSecondDeriv := by
  have h_phi_deriv : ∀ y : ℝ, HasDerivAt normalizedGaussianProfile (normalizedGaussianFirstDeriv y) y := by
    intro y
    unfold normalizedGaussianProfile normalizedGaussianFirstDeriv
    have h1 : HasDerivAt (fun z : ℝ => -(z ^ 2) / 2) (-y) y := by
      have hsq : HasDerivAt (fun z : ℝ => z ^ 2) (2 * y) y := by
        simpa using hasDerivAt_pow 2 y
      convert (hsq.neg.div_const 2) using 1
      ring
    have hexp := ((Real.hasDerivAt_exp (-(y ^ 2) / 2)).comp y h1).const_mul (Real.pi ^ (-(1 / 4 : ℝ)))
    have hfn : (fun z : ℝ => Real.pi ^ (-(1 / 4 : ℝ)) * (Real.exp ∘ fun w => -(w ^ 2) / 2) z) =
        (fun z : ℝ => Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-(z ^ 2) / 2)) := rfl
    have hval : Real.pi ^ (-(1 / 4 : ℝ)) * (Real.exp (-(y ^ 2) / 2) * -y) =
        -y * (Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-(y ^ 2) / 2)) := by ring
    rw [hfn, hval] at hexp
    exact hexp
  refine ⟨h_phi_deriv, ?_, ?_⟩
  · intro y
    unfold normalizedGaussianFirstDeriv normalizedGaussianSecondDeriv
    have h_neg_id : HasDerivAt (fun z : ℝ => -z) (-1) y := (hasDerivAt_id y).neg
    have hprod := h_neg_id.mul (h_phi_deriv y)
    have hfn : ((fun z : ℝ => -z) * normalizedGaussianProfile) =
        (fun z : ℝ => -z * normalizedGaussianProfile z) := rfl
    have hval : -1 * normalizedGaussianProfile y + -y * normalizedGaussianFirstDeriv y =
        (y ^ 2 - 1) * normalizedGaussianProfile y := by
      unfold normalizedGaussianFirstDeriv
      ring
    rw [hfn, hval] at hprod
    exact hprod
  · unfold normalizedGaussianSecondDeriv normalizedGaussianProfile
    fun_prop

/-- Lemme auxiliaire : intégrabilité de `y ^ n * exp(-y²)` sur `ℝ` -/
lemma integrable_pow_mul_exp_neg_sq (n : ℕ) :
    Integrable (fun y : ℝ => y ^ n * Real.exp (-(y ^ 2))) := by
  have hn : (-1 : ℝ) < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h := integrable_rpow_mul_exp_neg_mul_sq zero_lt_one hn
  have heq : (fun y : ℝ => y ^ (n : ℝ) * Real.exp (-1 * y ^ 2)) =
      (fun y : ℝ => y ^ n * Real.exp (-(y ^ 2))) := by
    ext y
    rw [Real.rpow_natCast]
    ring_nf
  rwa [heq] at h

/-- Théorème 2A (Moment gaussien d'ordre 2 : `∫ y, y² * exp(-y²) = √π / 2`) -/
theorem gaussian_second_moment :
    (∫ y : ℝ, y ^ 2 * Real.exp (-(y ^ 2))) = Real.sqrt Real.pi / 2 := by
  have h_deriv : ∀ y : ℝ,
      HasDerivAt (fun z : ℝ => z * Real.exp (-(z ^ 2)))
        ((1 - 2 * y ^ 2) * Real.exp (-(y ^ 2))) y := by
    intro y
    have hsq : HasDerivAt (fun z : ℝ => -(z ^ 2)) (-2 * y) y := by
      have := hasDerivAt_pow 2 y
      convert this.neg using 1
      ring
    have hexp := (Real.hasDerivAt_exp (-(y ^ 2))).comp y hsq
    have hprod := (hasDerivAt_id y).mul hexp
    have hfn : (id * (Real.exp ∘ fun z : ℝ => -(z ^ 2))) =
        (fun z : ℝ => z * Real.exp (-(z ^ 2))) := rfl
    have hval : 1 * (Real.exp ∘ fun z : ℝ => -(z ^ 2)) y + id y * (Real.exp (-(y ^ 2)) * (-2 * y)) =
        (1 - 2 * y ^ 2) * Real.exp (-(y ^ 2)) := by
      simp only [Function.comp_apply, id_eq]
      ring
    rw [hfn, hval] at hprod
    exact hprod
  have h_int_deriv :
      Integrable (fun y : ℝ => (1 - 2 * y ^ 2) * Real.exp (-(y ^ 2))) := by
    have h0 : Integrable (fun y : ℝ => Real.exp (-(y ^ 2))) := by
      simpa using integrable_pow_mul_exp_neg_sq 0
    have h2 := (integrable_pow_mul_exp_neg_sq 2).const_mul 2
    have hsub := h0.sub h2
    have hfn : ((fun y : ℝ => Real.exp (-(y ^ 2))) - fun y : ℝ => 2 * (y ^ 2 * Real.exp (-(y ^ 2)))) =
        (fun y : ℝ => (1 - 2 * y ^ 2) * Real.exp (-(y ^ 2))) := by
      ext y; simp only [Pi.sub_apply]; ring
    rwa [hfn] at hsub
  have h_lim_top : Filter.Tendsto (fun y : ℝ => y * Real.exp (-(y ^ 2))) Filter.atTop (nhds 0) := by
    have h_quad : Filter.Tendsto (fun y : ℝ => y ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_pow_atTop (by norm_num)
    have h_z : Filter.Tendsto (fun z : ℝ => z * Real.exp (-z)) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h_comp : Filter.Tendsto (fun y : ℝ => y ^ 2 * Real.exp (-(y ^ 2))) Filter.atTop (nhds 0) :=
      h_z.comp h_quad
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_comp ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with y hy
      positivity
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
      have hy2 : y ≤ y ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right hy2 (Real.exp_pos _).le
  have h_lim_bot : Filter.Tendsto (fun y : ℝ => y * Real.exp (-(y ^ 2))) Filter.atBot (nhds 0) := by
    have h_odd : (fun y : ℝ => y * Real.exp (-(y ^ 2))) =
        (fun y : ℝ => -((-y) * Real.exp (-((-y) ^ 2)))) := by
      ext y; simp only [neg_sq]; ring
    rw [h_odd]
    simpa using (h_lim_top.comp Filter.tendsto_neg_atBot_atTop).neg
  have h_ftc := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ)) (fun y _ => h_deriv y) h_int_deriv.integrableOn h_lim_top
  have h_ftc_Iic := integral_Iic_of_hasDerivAt_of_tendsto' (a := (0 : ℝ)) (fun y _ => h_deriv y) h_int_deriv.integrableOn h_lim_bot
  have h_split := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) h_int_deriv
  have h_compl : (Set.Iic (0 : ℝ))ᶜ = Set.Ioi 0 := Set.compl_Iic
  rw [h_compl] at h_split
  have h_tot_zero : (∫ y : ℝ, (1 - 2 * y ^ 2) * Real.exp (-(y ^ 2))) = 0 := by
    linarith [h_ftc, h_ftc_Iic, h_split]
  have h0 : (∫ y : ℝ, Real.exp (-(y ^ 2))) = Real.sqrt Real.pi := by
    simpa using integral_gaussian (1 : ℝ)
  have h_int0 : Integrable (fun y : ℝ => Real.exp (-(y ^ 2))) := by
    simpa using integrable_pow_mul_exp_neg_sq 0
  have h_int2 : Integrable (fun y : ℝ => y ^ 2 * Real.exp (-(y ^ 2))) :=
    integrable_pow_mul_exp_neg_sq 2
  have h_lin : (∫ y : ℝ, (1 - 2 * y ^ 2) * Real.exp (-(y ^ 2))) =
      (∫ y : ℝ, Real.exp (-(y ^ 2))) - 2 * (∫ y : ℝ, y ^ 2 * Real.exp (-(y ^ 2))) := by
    have h_eq_fn : (fun y : ℝ => (1 - 2 * y ^ 2) * Real.exp (-(y ^ 2))) =
        (fun y : ℝ => Real.exp (-(y ^ 2)) - 2 * (y ^ 2 * Real.exp (-(y ^ 2)))) := by
      ext y; ring
    rw [h_eq_fn, integral_sub h_int0 (h_int2.const_mul 2), integral_const_mul]
  linarith

/-- Théorème 2B (Moment gaussien d'ordre 4 : `∫ y, y⁴ * exp(-y²) = 3 * √π / 4`) -/
theorem gaussian_fourth_moment :
    (∫ y : ℝ, y ^ 4 * Real.exp (-(y ^ 2))) = 3 * Real.sqrt Real.pi / 4 := by
  have h_deriv : ∀ y : ℝ,
      HasDerivAt (fun z : ℝ => z ^ 3 * Real.exp (-(z ^ 2)))
        ((3 * y ^ 2 - 2 * y ^ 4) * Real.exp (-(y ^ 2))) y := by
    intro y
    have h1 : HasDerivAt (fun z : ℝ => z ^ 3) (3 * y ^ 2) y := by
      simpa using hasDerivAt_pow 3 y
    have hsq : HasDerivAt (fun z : ℝ => -(z ^ 2)) (-2 * y) y := by
      have := hasDerivAt_pow 2 y
      convert this.neg using 1
      ring
    have hexp := (Real.hasDerivAt_exp (-(y ^ 2))).comp y hsq
    have hprod := h1.mul hexp
    have hfn : ((fun z : ℝ => z ^ 3) * (Real.exp ∘ fun z : ℝ => -(z ^ 2))) =
        (fun z : ℝ => z ^ 3 * Real.exp (-(z ^ 2))) := rfl
    have hval : 3 * y ^ 2 * (Real.exp ∘ fun z : ℝ => -(z ^ 2)) y + y ^ 3 * (Real.exp (-(y ^ 2)) * (-2 * y)) =
        (3 * y ^ 2 - 2 * y ^ 4) * Real.exp (-(y ^ 2)) := by
      simp only [Function.comp_apply]
      ring
    rw [hfn, hval] at hprod
    exact hprod
  have h_int_deriv :
      Integrable (fun y : ℝ => (3 * y ^ 2 - 2 * y ^ 4) * Real.exp (-(y ^ 2))) := by
    have h2 := (integrable_pow_mul_exp_neg_sq 2).const_mul 3
    have h4 := (integrable_pow_mul_exp_neg_sq 4).const_mul 2
    have hsub := h2.sub h4
    have hfn : ((fun y : ℝ => 3 * (y ^ 2 * Real.exp (-(y ^ 2)))) -
        fun y : ℝ => 2 * (y ^ 4 * Real.exp (-(y ^ 2)))) =
        (fun y : ℝ => (3 * y ^ 2 - 2 * y ^ 4) * Real.exp (-(y ^ 2))) := by
      ext y; simp only [Pi.sub_apply]; ring
    rwa [hfn] at hsub
  have h_lim_top : Filter.Tendsto (fun y : ℝ => y ^ 3 * Real.exp (-(y ^ 2))) Filter.atTop (nhds 0) := by
    have h_quad : Filter.Tendsto (fun y : ℝ => y ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_pow_atTop (by norm_num)
    have h_z : Filter.Tendsto (fun z : ℝ => z ^ 2 * Real.exp (-z)) Filter.atTop (nhds 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have h_comp : Filter.Tendsto (fun y : ℝ => y ^ 4 * Real.exp (-(y ^ 2))) Filter.atTop (nhds 0) := by
      have : (fun y : ℝ => (y ^ 2) ^ 2 * Real.exp (-(y ^ 2))) =
          (fun y : ℝ => y ^ 4 * Real.exp (-(y ^ 2))) := by ext y; ring
      rw [← this]
      exact h_z.comp h_quad
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_comp ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with y hy
      positivity
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
      have hy2 : 1 ≤ y ^ 2 := by nlinarith
      have hy34 : y ^ 3 ≤ y ^ 4 := by
        nlinarith [show y ^ 3 = y ^ 2 * y by ring, show y ^ 4 = y ^ 2 * y ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right hy34 (Real.exp_pos _).le
  have h_lim_bot : Filter.Tendsto (fun y : ℝ => y ^ 3 * Real.exp (-(y ^ 2))) Filter.atBot (nhds 0) := by
    have h_odd : (fun y : ℝ => y ^ 3 * Real.exp (-(y ^ 2))) =
        (fun y : ℝ => -((-y) ^ 3 * Real.exp (-((-y) ^ 2)))) := by
      ext y; simp only [neg_sq]; ring
    rw [h_odd]
    simpa using (h_lim_top.comp Filter.tendsto_neg_atBot_atTop).neg
  have h_ftc := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ)) (fun y _ => h_deriv y) h_int_deriv.integrableOn h_lim_top
  have h_ftc_Iic := integral_Iic_of_hasDerivAt_of_tendsto' (a := (0 : ℝ)) (fun y _ => h_deriv y) h_int_deriv.integrableOn h_lim_bot
  have h_split := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) h_int_deriv
  have h_compl : (Set.Iic (0 : ℝ))ᶜ = Set.Ioi 0 := Set.compl_Iic
  rw [h_compl] at h_split
  have h_tot_zero : (∫ y : ℝ, (3 * y ^ 2 - 2 * y ^ 4) * Real.exp (-(y ^ 2))) = 0 := by
    linarith [h_ftc, h_ftc_Iic, h_split]
  have h_int2 := integrable_pow_mul_exp_neg_sq 2
  have h_int4 := integrable_pow_mul_exp_neg_sq 4
  have h_lin : (∫ y : ℝ, (3 * y ^ 2 - 2 * y ^ 4) * Real.exp (-(y ^ 2))) =
      3 * (∫ y : ℝ, y ^ 2 * Real.exp (-(y ^ 2))) -
      2 * (∫ y : ℝ, y ^ 4 * Real.exp (-(y ^ 2))) := by
    have h_eq_fn : (fun y : ℝ => (3 * y ^ 2 - 2 * y ^ 4) * Real.exp (-(y ^ 2))) =
        (fun y : ℝ => 3 * (y ^ 2 * Real.exp (-(y ^ 2))) -
          2 * (y ^ 4 * Real.exp (-(y ^ 2)))) := by
      ext y; ring
    rw [h_eq_fn, integral_sub (h_int2.const_mul 3) (h_int4.const_mul 2),
      integral_const_mul, integral_const_mul]
  linarith [gaussian_second_moment]

/-- Théorème 3 (Valeur fermée exacte `κ₂ = ∫ y, (φ'' y)² = 3 / 4` pour le profil gaussien) -/
theorem gaussian_biharmonic_constant_exact :
    (∫ y : ℝ, (normalizedGaussianSecondDeriv y) ^ 2) = 3 / 4 := by
  have h_sq_fn : ∀ y : ℝ,
      (normalizedGaussianSecondDeriv y) ^ 2 =
      (Real.pi ^ (-(1 / 2 : ℝ))) *
      (y ^ 4 * Real.exp (-(y ^ 2)) - 2 * (y ^ 2 * Real.exp (-(y ^ 2))) + Real.exp (-(y ^ 2))) := by
    intro y
    unfold normalizedGaussianSecondDeriv normalizedGaussianProfile
    have h_pi_pow : (Real.pi ^ (-(1 / 4 : ℝ))) ^ 2 = Real.pi ^ (-(1 / 2 : ℝ)) := by
      calc (Real.pi ^ (-(1 / 4 : ℝ))) ^ 2
          = (Real.pi ^ (-(1 / 4 : ℝ))) ^ (2 : ℝ) := by norm_cast
        _ = Real.pi ^ ((-(1 / 4 : ℝ)) * 2) := (Real.rpow_mul Real.pi_pos.le _ _).symm
        _ = Real.pi ^ (-(1 / 2 : ℝ)) := by norm_num
    have h_exp_sq : (Real.exp (-(y ^ 2) / 2)) ^ 2 = Real.exp (-(y ^ 2)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    calc ((y ^ 2 - 1) * (Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-(y ^ 2) / 2))) ^ 2
        = (Real.pi ^ (-(1 / 4 : ℝ))) ^ 2 * (y ^ 2 - 1) ^ 2 * (Real.exp (-(y ^ 2) / 2)) ^ 2 := by
            ring
      _ = Real.pi ^ (-(1 / 2 : ℝ)) * (y ^ 2 - 1) ^ 2 * Real.exp (-(y ^ 2)) := by
            rw [h_pi_pow, h_exp_sq]
      _ = Real.pi ^ (-(1 / 2 : ℝ)) *
          (y ^ 4 * Real.exp (-(y ^ 2)) - 2 * (y ^ 2 * Real.exp (-(y ^ 2))) + Real.exp (-(y ^ 2))) := by
            ring
  simp_rw [h_sq_fn]
  rw [integral_const_mul]
  have h0 := integrable_pow_mul_exp_neg_sq 0
  have h0' : Integrable (fun y : ℝ => Real.exp (-(y ^ 2))) := by simpa using h0
  have h2 := integrable_pow_mul_exp_neg_sq 2
  have h4 := integrable_pow_mul_exp_neg_sq 4
  have h_split_int :
      (∫ y : ℝ, y ^ 4 * Real.exp (-(y ^ 2)) - 2 * (y ^ 2 * Real.exp (-(y ^ 2))) + Real.exp (-(y ^ 2))) =
      (∫ y : ℝ, y ^ 4 * Real.exp (-(y ^ 2))) - 2 * (∫ y : ℝ, y ^ 2 * Real.exp (-(y ^ 2))) +
      (∫ y : ℝ, Real.exp (-(y ^ 2))) := by
    have h1 := integral_add (h4.sub (h2.const_mul 2)) h0'
    simp only [Pi.sub_apply] at h1
    rw [h1, integral_sub h4 (h2.const_mul 2), integral_const_mul]
  rw [h_split_int]
  have hm0 : (∫ y : ℝ, Real.exp (-(y ^ 2))) = Real.sqrt Real.pi := by
    simpa using integral_gaussian (1 : ℝ)
  rw [gaussian_fourth_moment, gaussian_second_moment, hm0]
  have h_pi_cancel : Real.pi ^ (-(1 / 2 : ℝ)) * Real.sqrt Real.pi = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
    norm_num
  calc Real.pi ^ (-(1 / 2 : ℝ)) * (3 * Real.sqrt Real.pi / 4 - 2 * (Real.sqrt Real.pi / 2) + Real.sqrt Real.pi)
      = (3 / 4 : ℝ) * (Real.pi ^ (-(1 / 2 : ℝ)) * Real.sqrt Real.pi) := by ring
    _ = 3 / 4 := by rw [h_pi_cancel, mul_one]

/-- Théorème 4 (Non-effondrement explicite du soliton gaussien EDP 079 : `κ₂ = 3 / 4`) :
    Sans aucune constante `κ₂` inconnue ni hypothèse de positivité d'intégrale,
    tout soliton gaussien rescalé `u_R(x) = R^(-1/2) π^(-1/4) exp(-x² / (2 R²))`
    vérifie la borne inférieure universelle fermée :
      `R(t) ≥ (3 * β * ε / (8 * I_EDP(0)))^(1/4) > 0`
    pour tout `t ≥ 0`. -/
theorem gaussian_soliton_explicit_non_collapse
    (α β ε w : ℝ) (R I_EDP : ℝ → ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) (hw : 1 ≤ w)
    (hR_pos : ∀ t : ℝ, 0 < R t)
    (hI_anti : Antitone I_EDP)
    (h_lebesgue_dom : ∀ t : ℝ,
      (1 / 2 : ℝ) * α * w ^ 2 * (R t) ^ 2 +
      (1 / 2 : ℝ) * β * ε *
        (∫ x : ℝ, (rescaledModalSecondDeriv normalizedGaussianSecondDeriv (R t) x) ^ 2) ≤ I_EDP t) :
    0 < I_EDP 0 ∧
    ∀ t : ℝ, 0 ≤ t →
      ((3 * β * ε) / (8 * I_EDP 0)) ^ ((1 / 4 : ℝ)) ≤ R t ∧
      R t ≤ (1 / w) * Real.sqrt ((2 * I_EDP 0) / α) := by
  have hκ : (∫ y : ℝ, (normalizedGaussianSecondDeriv y) ^ 2) = 3 / 4 :=
    gaussian_biharmonic_constant_exact
  have hκ_pos : 0 < ∫ y : ℝ, (normalizedGaussianSecondDeriv y) ^ 2 := by
    rw [hκ]; norm_num
  have h_meas := normalized_gaussian_derivs_and_measurable.2.2
  have h_res := lebesgue_biharmonic_integral_prevents_collapse
    α β ε w normalizedGaussianSecondDeriv h_meas R I_EDP hα hβ hε hw hR_pos hκ_pos hI_anti h_lebesgue_dom
  dsimp only at h_res
  rw [hκ] at h_res
  have h_arith : (β * ε * (3 / 4 : ℝ)) / (2 * I_EDP 0) = (3 * β * ε) / (8 * I_EDP 0) := by ring
  rw [h_arith] at h_res
  exact h_res

#print axioms normalized_gaussian_derivs_and_measurable
#print axioms gaussian_second_moment
#print axioms gaussian_fourth_moment
#print axioms gaussian_biharmonic_constant_exact
#print axioms gaussian_soliton_explicit_non_collapse

end MCDS.GaussianSolitonExactP13

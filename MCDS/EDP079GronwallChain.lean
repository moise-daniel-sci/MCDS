module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

open MeasureTheory

section EDP079GronwallChain

/-- Lemme 0 : Cauchy–Schwarz sur `[a, b]` par trinôme quadratique positif. -/
theorem edp079_intervalIntegral_abs_le_sqrt_sq
    {a b : ℝ} {g : ℝ → ℝ} (hab : a ≤ b) (hg_cont : ContinuousOn g (Set.Icc a b)) :

    |∫ y in a..b, g y| ≤ Real.sqrt ((b - a) * ∫ y in a..b, (g y) ^ 2) := by
  by_cases hab_eq : a = b
  · subst hab_eq
    simp
  · have hab_lt : a < b := lt_of_le_of_ne hab hab_eq
    have hlen_pos : 0 < b - a := sub_pos.mpr hab_lt
    have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
    have hint_g2 : IntervalIntegrable (fun y => (g y) ^ 2) volume a b := by
      have h : ContinuousOn (fun y => (g y) ^ 2) (Set.uIcc a b) := by
        rw [huIcc]
        exact hg_cont.pow 2
      exact h.intervalIntegrable
    have hint_abs : IntervalIntegrable (fun y => |g y|) volume a b := by
      have h : ContinuousOn (fun y => |g y|) (Set.uIcc a b) := by
        rw [huIcc]
        exact hg_cont.abs
      exact h.intervalIntegrable
    set I1 := ∫ y in a..b, |g y|
    set I2 := ∫ y in a..b, (g y) ^ 2
    set t := I1 / (b - a)
    have hquad_nonneg : 0 ≤ ∫ y in a..b, (t - |g y|) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)
    have hexpand : (∫ y in a..b, (t - |g y|) ^ 2) = (b - a) * t ^ 2 - 2 * t * I1 + I2 := by
      have h_eq : (fun y => (t - |g y|) ^ 2) = (fun y => (t ^ 2 - 2 * t * |g y|) + (g y) ^ 2) := by
        ext y
        rw [← sq_abs (g y)]
        ring
      rw [h_eq]
      have h1 : IntervalIntegrable (fun _ : ℝ => t ^ 2) volume a b := intervalIntegrable_const
      have h2 : IntervalIntegrable (fun y => 2 * t * |g y|) volume a b := hint_abs.const_mul _
      rw [intervalIntegral.integral_add (h1.sub h2) hint_g2,
          intervalIntegral.integral_sub h1 h2,
          intervalIntegral.integral_const,
          intervalIntegral.integral_const_mul,
          smul_eq_mul]
    have hsq_bound : I1 ^ 2 ≤ (b - a) * I2 := by
      have h0 : 0 ≤ (b - a) * t ^ 2 - 2 * t * I1 + I2 := by linarith
      have ht_eq : (b - a) * t = I1 := mul_div_cancel₀ I1 (ne_of_gt hlen_pos)
      have h_alg : (b - a) * ((b - a) * t ^ 2 - 2 * t * I1 + I2) = (b - a) * I2 - I1 ^ 2 := by
        calc (b - a) * ((b - a) * t ^ 2 - 2 * t * I1 + I2)
            = ((b - a) * t) ^ 2 - 2 * ((b - a) * t) * I1 + (b - a) * I2 := by ring
          _ = I1 ^ 2 - 2 * I1 * I1 + (b - a) * I2 := by rw [ht_eq]
          _ = (b - a) * I2 - I1 ^ 2 := by ring
      have hmul_nonneg : 0 ≤ (b - a) * I2 - I1 ^ 2 := by
        rw [← h_alg]
        exact mul_nonneg (le_of_lt hlen_pos) h0
      linarith
    have hI1_nonneg : 0 ≤ I1 := intervalIntegral.integral_nonneg hab (fun _ _ => abs_nonneg _)
    calc |∫ y in a..b, g y|
        ≤ I1 := intervalIntegral.abs_integral_le_integral_abs hab
      _ = Real.sqrt (I1 ^ 2) := (Real.sqrt_sq hI1_nonneg).symm
      _ ≤ Real.sqrt ((b - a) * I2) := Real.sqrt_le_sqrt hsq_bound

/-- Densité d'énergie totale exacte de l'EDP 079. -/
noncomputable def edp079ExactEnergyDensity
    (ρ₀ ε c : ℝ) (P : ℝ → ℝ) (u ux uxx ut : ℝ → ℝ) (x : ℝ) : ℝ :=
  (ρ₀ / 2) * (ut x) ^ 2 +
  (ε / 2) * (uxx x) ^ 2 +
  (c / 2) * (ux x) ^ 2 * (uxx x) ^ 2 +
  P (u x)

/-- Énergie totale intégrée sur `[0, L]`. -/
noncomputable def edp079ExactTotalEnergy
    (L ρ₀ ε c : ℝ) (P : ℝ → ℝ) (u ux uxx ut : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, edp079ExactEnergyDensity ρ₀ ε c P u ux uxx ut x

/-- Lemme 1 : Contrôle de l'intégrale de transport `|∫₀ᴸ u_x u_t|` par la vraie énergie totale `E`. -/
theorem edp079_clamped_transportIntegral_abs_le_of_energy
    {L ρ₀ ε c : ℝ} {P : ℝ → ℝ} {u ux uxx ut : ℝ → ℝ}
    (hL : 0 ≤ L) (hρ : 0 < ρ₀) (hε : 0 < ε) (hc : 0 ≤ c)
    (hP : ∀ x ∈ Set.Icc (0 : ℝ) L, 0 ≤ P (u x))
    (hux_cont : ContinuousOn ux (Set.Icc (0 : ℝ) L))
    (huxx_cont : ContinuousOn uxx (Set.Icc (0 : ℝ) L))
    (hut_cont : ContinuousOn ut (Set.Icc (0 : ℝ) L))
    (hP_cont : ContinuousOn (fun x => P (u x)) (Set.Icc (0 : ℝ) L))
    (hderiv_ux : ∀ x ∈ Set.Ioo (0 : ℝ) L, HasDerivAt ux (uxx x) x)
    (htrace : ux 0 = 0) :

    |∫ x in (0 : ℝ)..L, ux x * ut x| ≤
      ((2 * L) / Real.sqrt (ρ₀ * ε)) * edp079ExactTotalEnergy L ρ₀ ε c P u ux uxx ut := by
  set E := edp079ExactTotalEnergy L ρ₀ ε c P u ux uxx ut
  have huIcc : Set.uIcc (0 : ℝ) L = Set.Icc 0 L := Set.uIcc_of_le hL
  have hint_ut2 : IntervalIntegrable (fun x => (ut x) ^ 2) volume 0 L := by
    have h : ContinuousOn (fun x => (ut x) ^ 2) (Set.uIcc 0 L) := by
      rw [huIcc]; exact hut_cont.pow 2
    exact h.intervalIntegrable
  have hint_uxx2 : IntervalIntegrable (fun x => (uxx x) ^ 2) volume 0 L := by
    have h : ContinuousOn (fun x => (uxx x) ^ 2) (Set.uIcc 0 L) := by
      rw [huIcc]; exact huxx_cont.pow 2
    exact h.intervalIntegrable
  have hint_ind : IntervalIntegrable (fun x => (ux x) ^ 2 * (uxx x) ^ 2) volume 0 L := by
    have h : ContinuousOn (fun x => (ux x) ^ 2 * (uxx x) ^ 2) (Set.uIcc 0 L) := by
      rw [huIcc]; exact (hux_cont.pow 2).mul (huxx_cont.pow 2)
    exact h.intervalIntegrable
  have hint_P : IntervalIntegrable (fun x => P (u x)) volume 0 L := by
    have h : ContinuousOn (fun x => P (u x)) (Set.uIcc 0 L) := by
      rw [huIcc]; exact hP_cont
    exact h.intervalIntegrable
  have hint_E : IntervalIntegrable (edp079ExactEnergyDensity ρ₀ ε c P u ux uxx ut) volume 0 L := by
    unfold edp079ExactEnergyDensity
    simp only [mul_assoc]
    exact (((hint_ut2.const_mul (ρ₀ / 2)).add (hint_uxx2.const_mul (ε / 2))).add
      (hint_ind.const_mul (c / 2))).add hint_P
  have hE_nonneg : 0 ≤ E := by
    refine intervalIntegral.integral_nonneg hL (fun x hx => ?_)
    unfold edp079ExactEnergyDensity
    have h1 : 0 ≤ (ρ₀ / 2) * (ut x) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h2 : 0 ≤ (ε / 2) * (uxx x) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h3 : 0 ≤ (c / 2) * (ux x) ^ 2 * (uxx x) ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _)
    have h4 : 0 ≤ P (u x) := hP x hx
    linarith
  have h_ut2_le : (∫ x in (0 : ℝ)..L, (ut x) ^ 2) ≤ (2 / ρ₀) * E := by
    have hmono : (∫ x in (0 : ℝ)..L, (ρ₀ / 2) * (ut x) ^ 2) ≤ E := by
      refine intervalIntegral.integral_mono_on hL (hint_ut2.const_mul _) hint_E (fun x hx => ?_)
      unfold edp079ExactEnergyDensity
      have h2 : 0 ≤ (ε / 2) * (uxx x) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      have h3 : 0 ≤ (c / 2) * (ux x) ^ 2 * (uxx x) ^ 2 :=
        mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _)
      have h4 : 0 ≤ P (u x) := hP x hx
      linarith
    rw [intervalIntegral.integral_const_mul] at hmono
    have hpos : 0 < 2 / ρ₀ := div_pos zero_lt_two hρ
    calc (∫ x in (0 : ℝ)..L, (ut x) ^ 2)
        = (2 / ρ₀) * ((ρ₀ / 2) * ∫ x in (0 : ℝ)..L, (ut x) ^ 2) := by
          field_simp [ne_of_gt hρ]
      _ ≤ (2 / ρ₀) * E := mul_le_mul_of_nonneg_left hmono (le_of_lt hpos)
  have h_uxx2_le : (∫ x in (0 : ℝ)..L, (uxx x) ^ 2) ≤ (2 / ε) * E := by
    have hmono : (∫ x in (0 : ℝ)..L, (ε / 2) * (uxx x) ^ 2) ≤ E := by
      refine intervalIntegral.integral_mono_on hL (hint_uxx2.const_mul _) hint_E (fun x hx => ?_)
      unfold edp079ExactEnergyDensity
      have h1 : 0 ≤ (ρ₀ / 2) * (ut x) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      have h3 : 0 ≤ (c / 2) * (ux x) ^ 2 * (uxx x) ^ 2 :=
        mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _)
      have h4 : 0 ≤ P (u x) := hP x hx
      linarith
    rw [intervalIntegral.integral_const_mul] at hmono
    have hpos : 0 < 2 / ε := div_pos zero_lt_two hε
    calc (∫ x in (0 : ℝ)..L, (uxx x) ^ 2)
        = (2 / ε) * ((ε / 2) * ∫ x in (0 : ℝ)..L, (uxx x) ^ 2) := by
          field_simp [ne_of_gt hε]
      _ ≤ (2 / ε) * E := mul_le_mul_of_nonneg_left hmono (le_of_lt hpos)
  have hux_pt : ∀ x ∈ Set.Icc (0 : ℝ) L, |ux x| ≤ Real.sqrt (L * ((2 / ε) * E)) := by
    intro x hx
    have hsub : Set.Icc (0 : ℝ) x ⊆ Set.Icc 0 L := fun y hy => ⟨hy.1, le_trans hy.2 hx.2⟩
    have huxx_cont_x : ContinuousOn uxx (Set.Icc 0 x) := huxx_cont.mono hsub
    have hint_uxx_x : IntervalIntegrable uxx volume 0 x := by
      have h : ContinuousOn uxx (Set.uIcc 0 x) := by
        rw [Set.uIcc_of_le hx.1]; exact huxx_cont_x
      exact h.intervalIntegrable
    have hint_uxx2_x : IntervalIntegrable (fun y => (uxx y) ^ 2) volume 0 x := by
      have h : ContinuousOn (fun y => (uxx y) ^ 2) (Set.uIcc 0 x) := by
        rw [Set.uIcc_of_le hx.1]; exact huxx_cont_x.pow 2
      exact h.intervalIntegrable
    have hftc : (∫ y in (0 : ℝ)..x, uxx y) = ux x := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 (hux_cont.mono hsub)
        (fun y hy => hderiv_ux y ⟨hy.1, lt_of_lt_of_le hy.2 hx.2⟩) hint_uxx_x
      rw [htrace, sub_zero] at h
      exact h
    have hS_nonneg : 0 ≤ ∫ y in (0 : ℝ)..x, (uxx y) ^ 2 :=
      intervalIntegral.integral_nonneg hx.1 (fun _ _ => sq_nonneg _)
    have hS_le_full : (∫ y in (0 : ℝ)..x, (uxx y) ^ 2) ≤ ∫ y in (0 : ℝ)..L, (uxx y) ^ 2 := by
      have hsub_xL : Set.Icc x L ⊆ Set.Icc 0 L := fun y hy => ⟨le_trans hx.1 hy.1, hy.2⟩
      have hcont_xL : ContinuousOn (fun y => (uxx y) ^ 2) (Set.uIcc x L) := by
        rw [Set.uIcc_of_le hx.2]
        exact (huxx_cont.mono hsub_xL).pow 2
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_uxx2_x hcont_xL.intervalIntegrable
      have htail : 0 ≤ ∫ y in x..L, (uxx y) ^ 2 :=
        intervalIntegral.integral_nonneg hx.2 (fun _ _ => sq_nonneg _)
      linarith
    calc |ux x|
        = |∫ y in (0 : ℝ)..x, uxx y| := by rw [hftc]
      _ ≤ Real.sqrt ((x - 0) * ∫ y in (0 : ℝ)..x, (uxx y) ^ 2) :=
          edp079_intervalIntegral_abs_le_sqrt_sq hx.1 huxx_cont_x
      _ ≤ Real.sqrt (L * ((2 / ε) * E)) := by
          rw [sub_zero]
          apply Real.sqrt_le_sqrt
          exact mul_le_mul hx.2 (le_trans hS_le_full h_uxx2_le) hS_nonneg hL
  have h_ut_L1 : (∫ x in (0 : ℝ)..L, |ut x|) ≤ Real.sqrt (L * ((2 / ρ₀) * E)) := by
    have h_nonneg : 0 ≤ ∫ x in (0 : ℝ)..L, |ut x| :=
      intervalIntegral.integral_nonneg hL (fun _ _ => abs_nonneg _)
    have hcs := edp079_intervalIntegral_abs_le_sqrt_sq hL hut_cont.abs
    rw [abs_of_nonneg h_nonneg, sub_zero] at hcs
    simp only [sq_abs] at hcs
    calc (∫ x in (0 : ℝ)..L, |ut x|)
        ≤ Real.sqrt (L * ∫ x in (0 : ℝ)..L, (ut x) ^ 2) := hcs
      _ ≤ Real.sqrt (L * ((2 / ρ₀) * E)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h_ut2_le hL)
  set K := Real.sqrt (L * ((2 / ε) * E))
  have hint_prod : IntervalIntegrable (fun x => |ux x * ut x|) volume 0 L := by
    have h : ContinuousOn (fun x => |ux x * ut x|) (Set.uIcc 0 L) := by
      rw [huIcc]; exact (hux_cont.mul hut_cont).abs
    exact h.intervalIntegrable
  have hint_ut_abs : IntervalIntegrable (fun x => |ut x|) volume 0 L := by
    have h : ContinuousOn (fun x => |ut x|) (Set.uIcc 0 L) := by
      rw [huIcc]; exact hut_cont.abs
    exact h.intervalIntegrable
  calc |∫ x in (0 : ℝ)..L, ux x * ut x|
      ≤ ∫ x in (0 : ℝ)..L, |ux x * ut x| := intervalIntegral.abs_integral_le_integral_abs hL
    _ ≤ ∫ x in (0 : ℝ)..L, K * |ut x| := by
        refine intervalIntegral.integral_mono_on hL hint_prod (hint_ut_abs.const_mul K) (fun x hx => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hux_pt x hx) (abs_nonneg _)
    _ = K * (∫ x in (0 : ℝ)..L, |ut x|) := intervalIntegral.integral_const_mul K _
    _ ≤ Real.sqrt (L * ((2 / ε) * E)) * Real.sqrt (L * ((2 / ρ₀) * E)) :=
        mul_le_mul_of_nonneg_left h_ut_L1 (Real.sqrt_nonneg _)
    _ = ((2 * L) / Real.sqrt (ρ₀ * ε)) * E := by
        have hpos1 : 0 ≤ L * ((2 / ε) * E) := by positivity
        rw [← Real.sqrt_mul hpos1]
        have halg : (L * ((2 / ε) * E)) * (L * ((2 / ρ₀) * E)) =
            (((2 * L) / Real.sqrt (ρ₀ * ε)) * E) ^ 2 := by
          have hsq : Real.sqrt (ρ₀ * ε) ^ 2 = ρ₀ * ε := Real.sq_sqrt (by positivity)
          rw [mul_pow, div_pow, hsq]
          have h_cross : ((L * ((2 / ε) * E)) * (L * ((2 / ρ₀) * E))) * (ρ₀ * ε) =
              ((2 * L) ^ 2 * E ^ 2) := by
            field_simp [ne_of_gt hρ, ne_of_gt hε]
          rw [(eq_div_iff (ne_of_gt (mul_pos hρ hε))).mpr h_cross]
          ring
        rw [halg, Real.sqrt_sq (by positivity)]

/-- Lemme 2 : Inégalité différentielle E'(t) ≤ ((2 * |κ| * L) / √(ρ₀ ε)) E(t). -/
theorem edp079_energy_deriv_le_of_balance
    {E E' : ℝ → ℝ} {L ρ₀ ε ν γ κ : ℝ}
    {ux ut uxt : ℝ → ℝ → ℝ}
    (hL : 0 ≤ L) (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (t : ℝ)
    (hbalance : E' t =
      -ν * (∫ x in (0 : ℝ)..L, (uxt t x) ^ 2) -
       γ * (∫ x in (0 : ℝ)..L, (ut t x) ^ 2) -
       κ * (∫ x in (0 : ℝ)..L, ux t x * ut t x))
    (htransport : |∫ x in (0 : ℝ)..L, ux t x * ut t x| ≤
      ((2 * L) / Real.sqrt (ρ₀ * ε)) * E t) :
    E' t ≤ ((2 * |κ| * L) / Real.sqrt (ρ₀ * ε)) * E t := by
  have hdiss1 : 0 ≤ ν * (∫ x in (0 : ℝ)..L, (uxt t x) ^ 2) :=
    mul_nonneg hν (intervalIntegral.integral_nonneg hL (fun _ _ => sq_nonneg _))
  have hdiss2 : 0 ≤ γ * (∫ x in (0 : ℝ)..L, (ut t x) ^ 2) :=
    mul_nonneg hγ (intervalIntegral.integral_nonneg hL (fun _ _ => sq_nonneg _))
  have hkappa_term : -κ * (∫ x in (0 : ℝ)..L, ux t x * ut t x) ≤

      |κ| * (((2 * L) / Real.sqrt (ρ₀ * ε)) * E t) := by
    calc -κ * (∫ x in (0 : ℝ)..L, ux t x * ut t x)
        ≤ |-κ * (∫ x in (0 : ℝ)..L, ux t x * ut t x)| := le_abs_self _
      _ = |κ| * |∫ x in (0 : ℝ)..L, ux t x * ut t x| := by rw [abs_mul, abs_neg]
      _ ≤ |κ| * (((2 * L) / Real.sqrt (ρ₀ * ε)) * E t) :=
          mul_le_mul_of_nonneg_left htransport (abs_nonneg κ)
  calc E' t
      = -ν * (∫ x in (0 : ℝ)..L, (uxt t x) ^ 2) -
         γ * (∫ x in (0 : ℝ)..L, (ut t x) ^ 2) -
         κ * (∫ x in (0 : ℝ)..L, ux t x * ut t x) := hbalance
    _ ≤ 0 - 0 + |κ| * (((2 * L) / Real.sqrt (ρ₀ * ε)) * E t) := by linarith
    _ = ((2 * |κ| * L) / Real.sqrt (ρ₀ * ε)) * E t := by ring

/-- Théorème 3 : Fermeture complète de Grönwall sur `[0, T]` par facteur intégrant. -/
theorem edp079_energy_groenwall_closed
    {E E' : ℝ → ℝ} {C T : ℝ}
    (hT : 0 ≤ T)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt E (E' t) t)
    (hineq : ∀ t ∈ Set.Icc (0 : ℝ) T, E' t ≤ C * E t)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    E t ≤ E 0 * Real.exp (C * t) := by
  let φ : ℝ → ℝ := fun s => E s * Real.exp (-C * s)
  have hφ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) T,
      HasDerivAt φ ((E' s - C * E s) * Real.exp (-C * s)) s := by
    intro s hs
    have hlin : HasDerivAt (fun r : ℝ => -C * r) (-C) s := by
      simpa using (hasDerivAt_id s).const_mul (-C)
    have hexp : HasDerivAt (fun r : ℝ => Real.exp (-C * r)) (Real.exp (-C * s) * (-C)) s :=
      (Real.hasDerivAt_exp (-C * s)).comp s hlin
    convert (hderiv s hs).mul hexp using 1
    ring
  have hφ_anti : AntitoneOn φ (Set.Icc (0 : ℝ) T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun s hs => (hφ_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hφ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => ?_)
    rw [(hφ_deriv s (interior_subset hs)).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hineq s (interior_subset hs))) (Real.exp_pos _).le
  have hle0 : φ t ≤ φ 0 := hφ_anti ⟨le_rfl, hT⟩ ht ht.1
  dsimp [φ] at hle0
  simp only [mul_zero, Real.exp_zero, mul_one] at hle0
  calc E t = (E t * Real.exp (-C * t)) * Real.exp (C * t) := by
        rw [mul_assoc, ← Real.exp_add]
        simp
    _ ≤ E 0 * Real.exp (C * t) :=
        mul_le_mul_of_nonneg_right hle0 (Real.exp_pos _).le

/-- Bloc A : Nullité de ∫₀ᴸ u_x u sous conditions au bord de Dirichlet. -/
theorem edp079_blockA_integral_ux_u_eq_zero
    {L : ℝ} {u ux : ℝ → ℝ}
    (hL : 0 ≤ L)
    (hu_cont : ContinuousOn u (Set.Icc (0 : ℝ) L))
    (hux_cont : ContinuousOn ux (Set.Icc (0 : ℝ) L))
    (hderiv_u : ∀ x ∈ Set.Ioo (0 : ℝ) L, HasDerivAt u (ux x) x)
    (hu0 : u 0 = 0) (huL : u L = 0) :
    (∫ x in (0 : ℝ)..L, ux x * u x) = 0 := by
  have huIcc : Set.uIcc (0 : ℝ) L = Set.Icc 0 L := Set.uIcc_of_le hL
  have hint : IntervalIntegrable (fun x => ux x * u x) volume 0 L := by
    have h : ContinuousOn (fun x => ux x * u x) (Set.uIcc 0 L) := by
      rw [huIcc]; exact hux_cont.mul hu_cont
    exact h.intervalIntegrable
  have hcont_sq : ContinuousOn (fun y => (1 / 2 : ℝ) * (u y) ^ 2) (Set.Icc (0 : ℝ) L) :=
    continuousOn_const.mul (hu_cont.pow 2)
  have hderiv_sq : ∀ x ∈ Set.Ioo (0 : ℝ) L,
      HasDerivAt (fun y => (1 / 2 : ℝ) * (u y) ^ 2) (ux x * u x) x := by
    intro x hx
    have hmul : HasDerivAt (fun y => u y * u y) (ux x * u x + u x * ux x) x :=
      (hderiv_u x hx).mul (hderiv_u x hx)
    have hsq : HasDerivAt (fun y => (u y) ^ 2) (ux x * u x + u x * ux x) x := by
      simpa only [sq] using hmul
    convert hsq.const_mul (1 / 2 : ℝ) using 1
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL hcont_sq hderiv_sq hint
  rw [hftc, hu0, huL]
  ring

/-- Bloc B : réduction algébrique du couplage non linéaire. L'identification
du couplage avec la formulation faible reste une hypothèse explicite. -/
theorem edp079_blockB_nonlin_pairing
    {L c pairing : ℝ} {ux uxx : ℝ → ℝ}
    (hweak :
      pairing = c * (∫ x in (0 : ℝ)..L, ux x * (uxx x) ^ 2 * ux x) +
                  c * (∫ x in (0 : ℝ)..L, (ux x) ^ 2 * uxx x * uxx x)) :
    pairing = 2 * c * (∫ x in (0 : ℝ)..L, (ux x) ^ 2 * (uxx x) ^ 2) := by
  rw [hweak]
  have h_eq1 : (fun x => ux x * (uxx x) ^ 2 * ux x) = (fun x => (ux x) ^ 2 * (uxx x) ^ 2) := by
    ext x; ring
  have h_eq2 : (fun x => (ux x) ^ 2 * uxx x * uxx x) = (fun x => (ux x) ^ 2 * (uxx x) ^ 2) := by
    ext x; ring
  rw [h_eq1, h_eq2]
  ring

/-- Bloc C : Identité exacte de Φ'(t) après élimination du terme de transport via Bloc A. -/
theorem edp079_blockC_phi_deriv_exact
    {Φ' : ℝ → ℝ} {L ρ₀ ε c κ : ℝ}
    {P' : ℝ → ℝ} {u ux uxx ut : ℝ → ℝ → ℝ}
    (t : ℝ)
    (hvirial : Φ' t =
      ρ₀ * (∫ x in (0 : ℝ)..L, (ut t x) ^ 2) -
      ε * (∫ x in (0 : ℝ)..L, (uxx t x) ^ 2) -
      2 * c * (∫ x in (0 : ℝ)..L, (ux t x) ^ 2 * (uxx t x) ^ 2) -
      (∫ x in (0 : ℝ)..L, P' (u t x) * u t x) -
      κ * (∫ x in (0 : ℝ)..L, ux t x * u t x))
    (hblockA : (∫ x in (0 : ℝ)..L, ux t x * u t x) = 0) :
    Φ' t =
      ρ₀ * (∫ x in (0 : ℝ)..L, (ut t x) ^ 2) -
      ε * (∫ x in (0 : ℝ)..L, (uxx t x) ^ 2) -
      2 * c * (∫ x in (0 : ℝ)..L, (ux t x) ^ 2 * (uxx t x) ^ 2) -
      (∫ x in (0 : ℝ)..L, P' (u t x) * u t x) := by
  rw [hvirial, hblockA]
  ring

/-- Bloc D : Identité exacte de E_α'(t) = E'(t) + α Φ'(t). -/
theorem edp079_blockD_lyapunov_deriv_exact
    {E' Φ' Eα' : ℝ → ℝ} {L ρ₀ ε γ ν c κ α : ℝ}
    {P' : ℝ → ℝ} {u ux uxx ut uxt : ℝ → ℝ → ℝ}
    (t : ℝ)
    (hEα_deriv : Eα' t = E' t + α * Φ' t)
    (hE_bal : E' t =
      -ν * (∫ x in (0 : ℝ)..L, (uxt t x) ^ 2) -
       γ * (∫ x in (0 : ℝ)..L, (ut t x) ^ 2) -
       κ * (∫ x in (0 : ℝ)..L, ux t x * ut t x))
    (hΦ_bal : Φ' t =
      ρ₀ * (∫ x in (0 : ℝ)..L, (ut t x) ^ 2) -
      ε * (∫ x in (0 : ℝ)..L, (uxx t x) ^ 2) -
      2 * c * (∫ x in (0 : ℝ)..L, (ux t x) ^ 2 * (uxx t x) ^ 2) -
      (∫ x in (0 : ℝ)..L, P' (u t x) * u t x)) :
    Eα' t =
      -ν * (∫ x in (0 : ℝ)..L, (uxt t x) ^ 2) -
      (γ - α * ρ₀) * (∫ x in (0 : ℝ)..L, (ut t x) ^ 2) -
      (α * ε) * (∫ x in (0 : ℝ)..L, (uxx t x) ^ 2) -
      (2 * α * c) * (∫ x in (0 : ℝ)..L, (ux t x) ^ 2 * (uxx t x) ^ 2) -
      α * (∫ x in (0 : ℝ)..L, P' (u t x) * u t x) -
      κ * (∫ x in (0 : ℝ)..L, ux t x * ut t x) := by
  rw [hEα_deriv, hE_bal, hΦ_bal]
  ring

/-- Étape 3a : Absorption du terme de transport par Poincaré + Cauchy–Schwarz + Young. -/
theorem edp079_transport_absorption
    {L ε α κ : ℝ} {ux uxx ut : ℝ → ℝ}
    (hL : 0 ≤ L) (hε : 0 < ε) (hα : 0 < α)
    (hux_cont : ContinuousOn ux (Set.Icc (0 : ℝ) L))
    (huxx_cont : ContinuousOn uxx (Set.Icc (0 : ℝ) L))
    (hut_cont : ContinuousOn ut (Set.Icc (0 : ℝ) L))
    (hderiv_ux : ∀ x ∈ Set.Ioo (0 : ℝ) L, HasDerivAt ux (uxx x) x)
    (htrace : ux 0 = 0) :

    |κ * ∫ x in (0 : ℝ)..L, ux x * ut x| ≤
      (α * ε / 2) * (∫ x in (0 : ℝ)..L, (uxx x) ^ 2) +
      (κ ^ 2 * L ^ 2 / (2 * α * ε)) * (∫ x in (0 : ℝ)..L, (ut x) ^ 2) := by
  set I_uxx2 := ∫ x in (0 : ℝ)..L, (uxx x) ^ 2
  set I_ut2 := ∫ x in (0 : ℝ)..L, (ut x) ^ 2
  have hI_uxx2_nonneg : 0 ≤ I_uxx2 :=
    intervalIntegral.integral_nonneg hL (fun _ _ => sq_nonneg _)
  have hI_ut2_nonneg : 0 ≤ I_ut2 :=
    intervalIntegral.integral_nonneg hL (fun _ _ => sq_nonneg _)
  have huIcc : Set.uIcc (0 : ℝ) L = Set.Icc 0 L := Set.uIcc_of_le hL
  -- 1. Borne ponctuelle |ux x| ≤ √(L * I_uxx2) via FTC + Lemme 0
  have hux_pt : ∀ x ∈ Set.Icc (0 : ℝ) L, |ux x| ≤ Real.sqrt (L * I_uxx2) := by
    intro x hx
    have hsub : Set.Icc (0 : ℝ) x ⊆ Set.Icc 0 L := fun y hy => ⟨hy.1, le_trans hy.2 hx.2⟩
    have huxx_cont_x : ContinuousOn uxx (Set.Icc 0 x) := huxx_cont.mono hsub
    have hint_uxx_x : IntervalIntegrable uxx volume 0 x := by
      have h : ContinuousOn uxx (Set.uIcc 0 x) := by rw [Set.uIcc_of_le hx.1]; exact huxx_cont_x
      exact h.intervalIntegrable
    have hint_uxx2_x : IntervalIntegrable (fun y => (uxx y) ^ 2) volume 0 x := by
      have h : ContinuousOn (fun y => (uxx y) ^ 2) (Set.uIcc 0 x) := by
        rw [Set.uIcc_of_le hx.1]; exact huxx_cont_x.pow 2
      exact h.intervalIntegrable
    have hftc : (∫ y in (0 : ℝ)..x, uxx y) = ux x := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 (hux_cont.mono hsub)
        (fun y hy => hderiv_ux y ⟨hy.1, lt_of_lt_of_le hy.2 hx.2⟩) hint_uxx_x
      rw [htrace, sub_zero] at h
      exact h
    have hS_nonneg : 0 ≤ ∫ y in (0 : ℝ)..x, (uxx y) ^ 2 :=
      intervalIntegral.integral_nonneg hx.1 (fun _ _ => sq_nonneg _)
    have hS_le_full : (∫ y in (0 : ℝ)..x, (uxx y) ^ 2) ≤ I_uxx2 := by
      have hsub_xL : Set.Icc x L ⊆ Set.Icc 0 L := fun y hy => ⟨le_trans hx.1 hy.1, hy.2⟩
      have hcont_xL : ContinuousOn (fun y => (uxx y) ^ 2) (Set.uIcc x L) := by
        rw [Set.uIcc_of_le hx.2]; exact (huxx_cont.mono hsub_xL).pow 2
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_uxx2_x hcont_xL.intervalIntegrable
      have htail : 0 ≤ ∫ y in x..L, (uxx y) ^ 2 :=
        intervalIntegral.integral_nonneg hx.2 (fun _ _ => sq_nonneg _)
      linarith
    calc |ux x|
        = |∫ y in (0 : ℝ)..x, uxx y| := by rw [hftc]
      _ ≤ Real.sqrt ((x - 0) * ∫ y in (0 : ℝ)..x, (uxx y) ^ 2) :=
          edp079_intervalIntegral_abs_le_sqrt_sq hx.1 huxx_cont_x
      _ ≤ Real.sqrt (L * I_uxx2) := by
          rw [sub_zero]
          exact Real.sqrt_le_sqrt (mul_le_mul hx.2 hS_le_full hS_nonneg hL)
  -- 2. Borne L¹ de ut via Lemme 0
  have h_ut_L1 : (∫ x in (0 : ℝ)..L, |ut x|) ≤ Real.sqrt (L * I_ut2) := by
    have h_nonneg : 0 ≤ ∫ x in (0 : ℝ)..L, |ut x| :=
      intervalIntegral.integral_nonneg hL (fun _ _ => abs_nonneg _)
    have hcs := edp079_intervalIntegral_abs_le_sqrt_sq hL hut_cont.abs
    rw [abs_of_nonneg h_nonneg, sub_zero] at hcs
    simpa only [sq_abs] using hcs
  -- 3. Majoration produit : |∫ ux * ut| ≤ L * √I_uxx2 * √I_ut2
  set K := Real.sqrt (L * I_uxx2)
  have hint_prod : IntervalIntegrable (fun x => |ux x * ut x|) volume 0 L := by
    have h : ContinuousOn (fun x => |ux x * ut x|) (Set.uIcc 0 L) := by
      rw [huIcc]; exact (hux_cont.mul hut_cont).abs
    exact h.intervalIntegrable
  have hint_ut_abs : IntervalIntegrable (fun x => |ut x|) volume 0 L := by
    have h : ContinuousOn (fun x => |ut x|) (Set.uIcc 0 L) := by
      rw [huIcc]; exact hut_cont.abs
    exact h.intervalIntegrable
  have h_int_bound : |∫ x in (0 : ℝ)..L, ux x * ut x| ≤ L * (Real.sqrt I_uxx2 * Real.sqrt I_ut2) := by
    calc |∫ x in (0 : ℝ)..L, ux x * ut x|
        ≤ ∫ x in (0 : ℝ)..L, |ux x * ut x| := intervalIntegral.abs_integral_le_integral_abs hL
      _ ≤ ∫ x in (0 : ℝ)..L, K * |ut x| := by
          refine intervalIntegral.integral_mono_on hL hint_prod (hint_ut_abs.const_mul K) (fun x hx => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hux_pt x hx) (abs_nonneg _)
      _ = K * (∫ x in (0 : ℝ)..L, |ut x|) := intervalIntegral.integral_const_mul K _
      _ ≤ Real.sqrt (L * I_uxx2) * Real.sqrt (L * I_ut2) :=
          mul_le_mul_of_nonneg_left h_ut_L1 (Real.sqrt_nonneg _)
      _ = (Real.sqrt L * Real.sqrt I_uxx2) * (Real.sqrt L * Real.sqrt I_ut2) := by
          rw [Real.sqrt_mul hL, Real.sqrt_mul hL]
      _ = (Real.sqrt L * Real.sqrt L) * (Real.sqrt I_uxx2 * Real.sqrt I_ut2) := by ring
      _ = L * (Real.sqrt I_uxx2 * Real.sqrt I_ut2) := by
          rw [Real.mul_self_sqrt hL]
  -- 4. Inégalité de Young : A * B ≤ (A² + B²) / 2
  set A := Real.sqrt (α * ε) * Real.sqrt I_uxx2
  set B := (|κ| * L / Real.sqrt (α * ε)) * Real.sqrt I_ut2
  have hαε_pos : 0 < α * ε := mul_pos hα hε
  have hsqrt_pos : 0 < Real.sqrt (α * ε) := Real.sqrt_pos.mpr hαε_pos
  have hsqrt_ne : Real.sqrt (α * ε) ≠ 0 := ne_of_gt hsqrt_pos
  have hA2 : A ^ 2 = (α * ε) * I_uxx2 := by
    dsimp [A]
    rw [mul_pow, Real.sq_sqrt (le_of_lt hαε_pos), Real.sq_sqrt hI_uxx2_nonneg]
  have hB2 : B ^ 2 = (κ ^ 2 * L ^ 2 / (α * ε)) * I_ut2 := by
    dsimp [B]
    rw [mul_pow, div_pow, mul_pow, sq_abs, Real.sq_sqrt (le_of_lt hαε_pos),
        Real.sq_sqrt hI_ut2_nonneg]
  have hYoung : A * B ≤ (A ^ 2 + B ^ 2) / 2 := by
    have hsq : 0 ≤ (A - B) ^ 2 := sq_nonneg (A - B)
    linarith [show (A - B) ^ 2 = A ^ 2 - 2 * (A * B) + B ^ 2 by ring]
  have hAB_eq : |κ| * (L * (Real.sqrt I_uxx2 * Real.sqrt I_ut2)) = A * B := by
    dsimp [A, B]
    field_simp [hsqrt_ne]
  calc |κ * ∫ x in (0 : ℝ)..L, ux x * ut x|
      = |κ| * |∫ x in (0 : ℝ)..L, ux x * ut x| := abs_mul κ _
    _ ≤ |κ| * (L * (Real.sqrt I_uxx2 * Real.sqrt I_ut2)) :=
        mul_le_mul_of_nonneg_left h_int_bound (abs_nonneg κ)
    _ = A * B := hAB_eq
    _ ≤ (A ^ 2 + B ^ 2) / 2 := hYoung
    _ = (α * ε / 2) * I_uxx2 + (κ ^ 2 * L ^ 2 / (2 * α * ε)) * I_ut2 := by
        rw [hA2, hB2]
        ring

/-- Étape 3b : Équivalence exacte du seuil sous-critique pour κ. -/
theorem edp079_subcritical_kappa_condition
    {L ρ₀ ε γ κ : ℝ}
    (hL : 0 < L) (hρ : 0 < ρ₀) (hε : 0 < ε) (hγ : 0 < γ) :
    (∃ α : ℝ, 0 < α ∧ α * ρ₀ + (κ ^ 2 * L ^ 2) / (2 * α * ε) < γ) ↔

      |κ| < (γ / L) * Real.sqrt (ε / (2 * ρ₀)) := by
  have h2ρ_pos : 0 < 2 * ρ₀ := by positivity
  constructor
  · -- Sens direct (→) : AM-GM (a + b)² ≥ 4ab éliminant α
    rintro ⟨α, hα, hlt⟩
    set a := α * ρ₀
    set b := (κ ^ 2 * L ^ 2) / (2 * α * ε)
    have ha_pos : 0 < a := mul_pos hα hρ
    have hb_nonneg : 0 ≤ b := by positivity
    have hab_nonneg : 0 ≤ a + b := by linarith
    have hamgm : 4 * (a * b) ≤ (a + b) ^ 2 := by
      have h0 : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
      linarith [show (a - b) ^ 2 = (a + b) ^ 2 - 4 * (a * b) by ring]
    have hab_lt_sq : (a + b) ^ 2 < γ ^ 2 := by nlinarith
    have hab_prod : 4 * (a * b) = (2 * ρ₀ * κ ^ 2 * L ^ 2) / ε := by
      dsimp [a, b]
      field_simp [ne_of_gt hα, ne_of_gt hε]
      ring
    have h_ineq1 : (2 * ρ₀ * κ ^ 2 * L ^ 2) / ε < γ ^ 2 := by
      rw [← hab_prod]; linarith
    have h_ineq2 : 2 * ρ₀ * κ ^ 2 * L ^ 2 < γ ^ 2 * ε :=
      (div_lt_iff₀ hε).mp h_ineq1
    have hrhs_pos : 0 < (γ / L) * Real.sqrt (ε / (2 * ρ₀)) := by positivity
    have h_sq_abs : |κ| ^ 2 < ((γ / L) * Real.sqrt (ε / (2 * ρ₀))) ^ 2 := by
      rw [sq_abs, mul_pow, div_pow, Real.sq_sqrt (le_of_lt (div_pos hε h2ρ_pos))]
      have h_rhs_eq : γ ^ 2 / L ^ 2 * (ε / (2 * ρ₀)) = (γ ^ 2 * ε) / (2 * ρ₀ * L ^ 2) := by
        field_simp [ne_of_gt hL, ne_of_gt hρ]
      rw [h_rhs_eq, lt_div_iff₀ (by positivity : 0 < 2 * ρ₀ * L ^ 2)]
      linarith [show κ ^ 2 * (2 * ρ₀ * L ^ 2) = 2 * ρ₀ * κ ^ 2 * L ^ 2 by ring]
    exact lt_of_pow_lt_pow_left₀ 2 (le_of_lt hrhs_pos) h_sq_abs
  · -- Sens réciproque (←) : choix optimal α = γ / (2 * ρ₀)
    intro hκ
    refine ⟨γ / (2 * ρ₀), by positivity, ?_⟩
    have hrhs_pos : 0 < (γ / L) * Real.sqrt (ε / (2 * ρ₀)) := by positivity
    have hκ_sq : κ ^ 2 < ((γ / L) * Real.sqrt (ε / (2 * ρ₀))) ^ 2 := by
      rw [← sq_abs]
      exact sq_lt_sq.mpr (by rw [abs_of_pos hrhs_pos, abs_abs]; exact hκ)
    rw [mul_pow, div_pow, Real.sq_sqrt (le_of_lt (div_pos hε h2ρ_pos))] at hκ_sq
    have hκL_sq : κ ^ 2 * L ^ 2 < γ ^ 2 * (ε / (2 * ρ₀)) := by
      have hL2_ne : L ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hL)
      calc κ ^ 2 * L ^ 2
          < (γ ^ 2 / L ^ 2 * (ε / (2 * ρ₀))) * L ^ 2 :=
            mul_lt_mul_of_pos_right hκ_sq (sq_pos_of_pos hL)
        _ = γ ^ 2 * (ε / (2 * ρ₀)) := by field_simp [hL2_ne]
    have h_eval : (γ / (2 * ρ₀)) * ρ₀ + (κ ^ 2 * L ^ 2) / (2 * (γ / (2 * ρ₀)) * ε) =
        γ / 2 + (ρ₀ / (γ * ε)) * (κ ^ 2 * L ^ 2) := by
      field_simp [ne_of_gt hρ, ne_of_gt hγ, ne_of_gt hε]
    rw [h_eval]
    have h_term2 : (ρ₀ / (γ * ε)) * (κ ^ 2 * L ^ 2) < γ / 2 := by
      have hpos_coeff : 0 < ρ₀ / (γ * ε) := by positivity
      calc (ρ₀ / (γ * ε)) * (κ ^ 2 * L ^ 2)
          < (ρ₀ / (γ * ε)) * (γ ^ 2 * (ε / (2 * ρ₀))) :=
            mul_lt_mul_of_pos_left hκL_sq hpos_coeff
        _ = γ / 2 := by field_simp [ne_of_gt hρ, ne_of_gt hγ, ne_of_gt hε]
    linarith

/-- A single positive parameter satisfies both the dissipation and
coercivity bounds under an explicit, compatible transport restriction. -/
theorem edp079_lyapunov_compatible_alpha
    {L ρ₀ ε γ ν κ : ℝ}
    (hρ : 0 < ρ₀) (hε : 0 < ε) (hγ : 0 < γ) :
    let M := max 1 (((ρ₀ + γ) * L ^ 4 + ν * L ^ 2) / ε)
    let a := min (γ / (2 * ρ₀)) (1 / (2 * M))
    κ ^ 2 * L ^ 2 < a * ε * γ →
    ∃ α : ℝ, 0 < α ∧ α * M < 1 ∧
      α * ρ₀ + (κ ^ 2 * L ^ 2) / (2 * α * ε) < γ := by
  intro M a hκ
  have hM : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have haρ : a * ρ₀ ≤ γ / 2 := by
    have h := mul_le_mul_of_nonneg_right
      (min_le_left (γ / (2 * ρ₀)) (1 / (2 * M))) (le_of_lt hρ)
    have heq : γ / (2 * ρ₀) * ρ₀ = γ / 2 := by
      field_simp
    exact h.trans_eq heq
  have haM : a * M ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_right
      (min_le_right (γ / (2 * ρ₀)) (1 / (2 * M))) (le_of_lt hM)
    have heq : 1 / (2 * M) * M = (1 : ℝ) / 2 := by
      field_simp
    exact h.trans_eq heq
  have hquot :
      (κ ^ 2 * L ^ 2) / (2 * a * ε) < γ / 2 := by
    apply (div_lt_iff₀ (by positivity : 0 < 2 * a * ε)).2
    nlinarith
  exact ⟨a, ha, by linarith, by linarith⟩

/-- The dissipation threshold alone does not ensure the coercivity bound for
the same parameter. -/
theorem edp079_lyapunov_subcritical_not_sufficient :
    (∃ α : ℝ, 0 < α ∧
      α * 1 + ((2 / 5 : ℝ) ^ 2 * 1 ^ 2) / (2 * α * 1) < 1) ∧
    ¬ ∃ α : ℝ, 0 < α ∧
      α * max 1 (((1 + 1) * (1 : ℝ) ^ 4 + 10 * 1 ^ 2) / 1) < 1 ∧
      α * 1 + ((2 / 5 : ℝ) ^ 2 * 1 ^ 2) / (2 * α * 1) < 1 := by
  constructor
  · refine ⟨1 / 2, by norm_num, ?_⟩
    norm_num
  · rintro ⟨α, hα, hsmall, hsub⟩
    norm_num at hsmall hsub
    have hαbound : α < 1 / 12 := by linarith
    have hproduct : 0 ≤ (1 / 12 - α) * (11 / 12 - α) := by
      apply mul_nonneg <;> linarith
    have hsub' : (2 : ℝ) / 25 < α * (1 - α) := by
      have hq : (4 / 25 : ℝ) / (2 * α) < 1 - α := by linarith
      have h := (div_lt_iff₀ (by positivity : 0 < 2 * α)).mp hq
      nlinarith
    nlinarith

/-- Étape 3c : Inégalité de dissipation stricte E_α'(t) ≤ -c_diss * E(t) dans le régime sous-critique. -/
theorem edp079_lyapunov_strict_dissipation
    {E Eα' : ℝ} {L ρ₀ ε γ ν c κ α μP : ℝ}
    {P P' : ℝ → ℝ} {u ux uxx ut uxt : ℝ → ℝ}
    (hL : 0 ≤ L) (hρ : 0 < ρ₀) (hε : 0 < ε) (hν : 0 ≤ ν) (hc : 0 ≤ c)
    (hα : 0 < α) (hμP : 0 < μP)
    (hsub : α * ρ₀ + (κ ^ 2 * L ^ 2) / (2 * α * ε) < γ)
    (hP : ∀ x ∈ Set.Icc (0 : ℝ) L, 0 ≤ P (u x))
    (hP_virial : ∀ x ∈ Set.Icc (0 : ℝ) L, μP * P (u x) ≤ P' (u x) * u x)
    (hut_cont : ContinuousOn ut (Set.Icc (0 : ℝ) L))
    (hux_cont : ContinuousOn ux (Set.Icc (0 : ℝ) L))
    (huxx_cont : ContinuousOn uxx (Set.Icc (0 : ℝ) L))
    (hP_cont : ContinuousOn (fun x => P (u x)) (Set.Icc (0 : ℝ) L))
    (hP'_cont : ContinuousOn (fun x => P' (u x) * u x) (Set.Icc (0 : ℝ) L))
    (hE_def : E =
      ∫ x in (0 : ℝ)..L, edp079ExactEnergyDensity ρ₀ ε c P u ux uxx ut x)
    (hD : Eα' =
      -ν * (∫ x in (0 : ℝ)..L, (uxt x) ^ 2) -
      (γ - α * ρ₀) * (∫ x in (0 : ℝ)..L, (ut x) ^ 2) -
      (α * ε) * (∫ x in (0 : ℝ)..L, (uxx x) ^ 2) -
      (2 * α * c) * (∫ x in (0 : ℝ)..L, (ux x) ^ 2 * (uxx x) ^ 2) -
      α * (∫ x in (0 : ℝ)..L, P' (u x) * u x) -
      κ * (∫ x in (0 : ℝ)..L, ux x * ut x))
    (habsorb : |κ * ∫ x in (0 : ℝ)..L, ux x * ut x| ≤
      (α * ε / 2) * (∫ x in (0 : ℝ)..L, (uxx x) ^ 2) +
      (κ ^ 2 * L ^ 2 / (2 * α * ε)) * (∫ x in (0 : ℝ)..L, (ut x) ^ 2)) :
    let d_ut := γ - α * ρ₀ - (κ ^ 2 * L ^ 2) / (2 * α * ε)
    let c_diss := min ((2 / ρ₀) * d_ut) (min α (α * μP))
    0 < c_diss ∧ Eα' ≤ -c_diss * E := by
  intro d_ut c_diss
  have hd_ut_pos : 0 < d_ut := by dsimp [d_ut]; linarith
  have hc1_pos : 0 < (2 / ρ₀) * d_ut := by positivity
  have hc2_pos : 0 < α * μP := mul_pos hα hμP
  have hc_diss_pos : 0 < c_diss := lt_min hc1_pos (lt_min hα hc2_pos)
  refine ⟨hc_diss_pos, ?_⟩
  have huIcc : Set.uIcc (0 : ℝ) L = Set.Icc 0 L := Set.uIcc_of_le hL
  have hint_ut2 : IntervalIntegrable (fun x => (ut x) ^ 2) volume 0 L := by
    have h : ContinuousOn (fun x => (ut x) ^ 2) (Set.uIcc 0 L) := by rw [huIcc]; exact hut_cont.pow 2
    exact h.intervalIntegrable
  have hint_uxx2 : IntervalIntegrable (fun x => (uxx x) ^ 2) volume 0 L := by
    have h : ContinuousOn (fun x => (uxx x) ^ 2) (Set.uIcc 0 L) := by rw [huIcc]; exact huxx_cont.pow 2
    exact h.intervalIntegrable
  have hint_ind : IntervalIntegrable (fun x => (ux x) ^ 2 * (uxx x) ^ 2) volume 0 L := by
    have h : ContinuousOn (fun x => (ux x) ^ 2 * (uxx x) ^ 2) (Set.uIcc 0 L) := by
      rw [huIcc]; exact (hux_cont.pow 2).mul (huxx_cont.pow 2)
    exact h.intervalIntegrable
  have hint_P : IntervalIntegrable (fun x => P (u x)) volume 0 L := by
    have h : ContinuousOn (fun x => P (u x)) (Set.uIcc 0 L) := by rw [huIcc]; exact hP_cont
    exact h.intervalIntegrable
  have hint_P' : IntervalIntegrable (fun x => P' (u x) * u x) volume 0 L := by
    have h : ContinuousOn (fun x => P' (u x) * u x) (Set.uIcc 0 L) := by rw [huIcc]; exact hP'_cont
    exact h.intervalIntegrable
  have hE_expand : E =
      (ρ₀ / 2) * (∫ x in (0 : ℝ)..L, (ut x) ^ 2) +
      (ε / 2) * (∫ x in (0 : ℝ)..L, (uxx x) ^ 2) +
      (c / 2) * (∫ x in (0 : ℝ)..L, (ux x) ^ 2 * (uxx x) ^ 2) +
      (∫ x in (0 : ℝ)..L, P (u x)) := by
    rw [hE_def]
    unfold edp079ExactEnergyDensity
    simp only [mul_assoc]
    have h1 := hint_ut2.const_mul (ρ₀ / 2)
    have h2 := hint_uxx2.const_mul (ε / 2)
    have h3 := hint_ind.const_mul (c / 2)
    rw [intervalIntegral.integral_add ((h1.add h2).add h3) hint_P,
        intervalIntegral.integral_add (h1.add h2) h3,
        intervalIntegral.integral_add h1 h2,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
  have hdiss_uxt : 0 ≤ ν * (∫ x in (0 : ℝ)..L, (uxt x) ^ 2) :=
    mul_nonneg hν (intervalIntegral.integral_nonneg hL (fun _ _ => sq_nonneg _))
  have h_neg_trans : -κ * (∫ x in (0 : ℝ)..L, ux x * ut x) ≤
      (α * ε / 2) * (∫ x in (0 : ℝ)..L, (uxx x) ^ 2) +
      (κ ^ 2 * L ^ 2 / (2 * α * ε)) * (∫ x in (0 : ℝ)..L, (ut x) ^ 2) := by
    have h1 : -κ * (∫ x in (0 : ℝ)..L, ux x * ut x) ≤ |κ * ∫ x in (0 : ℝ)..L, ux x * ut x| := by
      have h_eq : -κ * (∫ x in (0 : ℝ)..L, ux x * ut x) = -(κ * ∫ x in (0 : ℝ)..L, ux x * ut x) := by ring
      rw [h_eq]
      exact neg_le_abs _
    linarith
  have hP_int_bound : (α * μP) * (∫ x in (0 : ℝ)..L, P (u x)) ≤
      α * (∫ x in (0 : ℝ)..L, P' (u x) * u x) := by
    have hmono := intervalIntegral.integral_mono_on hL (hint_P.const_mul μP) hint_P' hP_virial
    rw [intervalIntegral.integral_const_mul] at hmono
    calc (α * μP) * (∫ x in (0 : ℝ)..L, P (u x))
        = α * (μP * ∫ x in (0 : ℝ)..L, P (u x)) := by ring
      _ ≤ α * (∫ x in (0 : ℝ)..L, P' (u x) * u x) :=
          mul_le_mul_of_nonneg_left hmono (le_of_lt hα)
  have h_step1 : Eα' ≤
      -d_ut * (∫ x in (0 : ℝ)..L, (ut x) ^ 2) -
      (α * ε / 2) * (∫ x in (0 : ℝ)..L, (uxx x) ^ 2) -
      (2 * α * c) * (∫ x in (0 : ℝ)..L, (ux x) ^ 2 * (uxx x) ^ 2) -
      (α * μP) * (∫ x in (0 : ℝ)..L, P (u x)) := by
    dsimp [d_ut]
    linarith
  have hI_ut2_nonneg : 0 ≤ ∫ x in (0 : ℝ)..L, (ut x) ^ 2 :=
    intervalIntegral.integral_nonneg hL (fun _ _ => sq_nonneg _)
  have hI_uxx2_nonneg : 0 ≤ ∫ x in (0 : ℝ)..L, (uxx x) ^ 2 :=
    intervalIntegral.integral_nonneg hL (fun _ _ => sq_nonneg _)
  have hI_ind_nonneg : 0 ≤ ∫ x in (0 : ℝ)..L, (ux x) ^ 2 * (uxx x) ^ 2 :=
    intervalIntegral.integral_nonneg hL (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hI_P_nonneg : 0 ≤ ∫ x in (0 : ℝ)..L, P (u x) :=
    intervalIntegral.integral_nonneg hL hP
  have hc_le1 : c_diss ≤ (2 / ρ₀) * d_ut := min_le_left _ _
  have hc_le2 : c_diss ≤ α := le_trans (min_le_right _ _) (min_le_left _ _)
  have hc_le3 : c_diss ≤ α * μP := le_trans (min_le_right _ _) (min_le_right _ _)
  have ht1 : c_diss * ((ρ₀ / 2) * (∫ x in (0 : ℝ)..L, (ut x) ^ 2)) ≤
      d_ut * (∫ x in (0 : ℝ)..L, (ut x) ^ 2) := by
    have hcoeff : c_diss * (ρ₀ / 2) ≤ d_ut := by
      calc c_diss * (ρ₀ / 2)
          ≤ ((2 / ρ₀) * d_ut) * (ρ₀ / 2) :=
            mul_le_mul_of_nonneg_right hc_le1 (by positivity)
        _ = d_ut := by field_simp [ne_of_gt hρ]
    calc c_diss * ((ρ₀ / 2) * (∫ x in (0 : ℝ)..L, (ut x) ^ 2))
        = (c_diss * (ρ₀ / 2)) * (∫ x in (0 : ℝ)..L, (ut x) ^ 2) := by ring
      _ ≤ d_ut * (∫ x in (0 : ℝ)..L, (ut x) ^ 2) :=
          mul_le_mul_of_nonneg_right hcoeff hI_ut2_nonneg
  have ht2 : c_diss * ((ε / 2) * (∫ x in (0 : ℝ)..L, (uxx x) ^ 2)) ≤
      (α * ε / 2) * (∫ x in (0 : ℝ)..L, (uxx x) ^ 2) := by
    have hcoeff : c_diss * (ε / 2) ≤ α * ε / 2 := by
      calc c_diss * (ε / 2) ≤ α * (ε / 2) := mul_le_mul_of_nonneg_right hc_le2 (by positivity)
        _ = α * ε / 2 := by ring
    calc c_diss * ((ε / 2) * (∫ x in (0 : ℝ)..L, (uxx x) ^ 2))
        = (c_diss * (ε / 2)) * (∫ x in (0 : ℝ)..L, (uxx x) ^ 2) := by ring
      _ ≤ (α * ε / 2) * (∫ x in (0 : ℝ)..L, (uxx x) ^ 2) :=
          mul_le_mul_of_nonneg_right hcoeff hI_uxx2_nonneg
  have ht3 : c_diss * ((c / 2) * (∫ x in (0 : ℝ)..L, (ux x) ^ 2 * (uxx x) ^ 2)) ≤
      (2 * α * c) * (∫ x in (0 : ℝ)..L, (ux x) ^ 2 * (uxx x) ^ 2) := by
    have hcoeff : c_diss * (c / 2) ≤ 2 * α * c := by
      have hc_half : c / 2 ≤ 2 * c := by linarith
      calc c_diss * (c / 2) ≤ α * (c / 2) := mul_le_mul_of_nonneg_right hc_le2 (by positivity)
        _ ≤ α * (2 * c) := mul_le_mul_of_nonneg_left hc_half (le_of_lt hα)
        _ = 2 * α * c := by ring
    calc c_diss * ((c / 2) * (∫ x in (0 : ℝ)..L, (ux x) ^ 2 * (uxx x) ^ 2))
        = (c_diss * (c / 2)) * (∫ x in (0 : ℝ)..L, (ux x) ^ 2 * (uxx x) ^ 2) := by ring
      _ ≤ (2 * α * c) * (∫ x in (0 : ℝ)..L, (ux x) ^ 2 * (uxx x) ^ 2) :=
          mul_le_mul_of_nonneg_right hcoeff hI_ind_nonneg
  have ht4 : c_diss * (∫ x in (0 : ℝ)..L, P (u x)) ≤
      (α * μP) * (∫ x in (0 : ℝ)..L, P (u x)) :=
    mul_le_mul_of_nonneg_right hc_le3 hI_P_nonneg
  rw [hE_expand]
  linarith


/-- Étape 4a : Inégalité de Poincaré 1D sur [0, L] avec condition de Dirichlet en 0. -/
theorem edp079_poincare_1d
    {L : ℝ} {f fp : ℝ → ℝ}
    (hL : 0 ≤ L)
    (hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) L))
    (hfp_cont : ContinuousOn fp (Set.Icc (0 : ℝ) L))
    (hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) L, HasDerivAt f (fp x) x)
    (hf0 : f 0 = 0) :
    (∫ x in (0 : ℝ)..L, (f x) ^ 2) ≤ L ^ 2 * (∫ x in (0 : ℝ)..L, (fp x) ^ 2) := by
  set I_fp2 := ∫ x in (0 : ℝ)..L, (fp x) ^ 2
  have hI_fp2_nonneg : 0 ≤ I_fp2 :=
    intervalIntegral.integral_nonneg hL (fun _ _ => sq_nonneg _)
  have hpt : ∀ x ∈ Set.Icc (0 : ℝ) L, (f x) ^ 2 ≤ L * I_fp2 := by
    intro x hx
    have hsub : Set.Icc (0 : ℝ) x ⊆ Set.Icc 0 L := fun y hy => ⟨hy.1, le_trans hy.2 hx.2⟩
    have hfp_cont_x : ContinuousOn fp (Set.Icc 0 x) := hfp_cont.mono hsub
    have hint_fp_x : IntervalIntegrable fp volume 0 x := by
      have h : ContinuousOn fp (Set.uIcc 0 x) := by rw [Set.uIcc_of_le hx.1]; exact hfp_cont_x
      exact h.intervalIntegrable
    have hint_fp2_x : IntervalIntegrable (fun y => (fp y) ^ 2) volume 0 x := by
      have h : ContinuousOn (fun y => (fp y) ^ 2) (Set.uIcc 0 x) := by
        rw [Set.uIcc_of_le hx.1]; exact hfp_cont_x.pow 2
      exact h.intervalIntegrable
    have hftc : (∫ y in (0 : ℝ)..x, fp y) = f x := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 (hf_cont.mono hsub)
        (fun y hy => hderiv y ⟨hy.1, lt_of_lt_of_le hy.2 hx.2⟩) hint_fp_x
      rw [hf0, sub_zero] at h
      exact h
    have hS_nonneg : 0 ≤ ∫ y in (0 : ℝ)..x, (fp y) ^ 2 :=
      intervalIntegral.integral_nonneg hx.1 (fun _ _ => sq_nonneg _)
    have hS_le_full : (∫ y in (0 : ℝ)..x, (fp y) ^ 2) ≤ I_fp2 := by
      have hsub_xL : Set.Icc x L ⊆ Set.Icc 0 L := fun y hy => ⟨le_trans hx.1 hy.1, hy.2⟩
      have hcont_xL : ContinuousOn (fun y => (fp y) ^ 2) (Set.uIcc x L) := by
        rw [Set.uIcc_of_le hx.2]; exact (hfp_cont.mono hsub_xL).pow 2
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_fp2_x hcont_xL.intervalIntegrable
      have htail : 0 ≤ ∫ y in x..L, (fp y) ^ 2 :=
        intervalIntegral.integral_nonneg hx.2 (fun _ _ => sq_nonneg _)
      linarith
    have habs : |f x| ≤ Real.sqrt (L * I_fp2) := by
      calc |f x|
          = |∫ y in (0 : ℝ)..x, fp y| := by rw [hftc]
        _ ≤ Real.sqrt ((x - 0) * ∫ y in (0 : ℝ)..x, (fp y) ^ 2) :=
            edp079_intervalIntegral_abs_le_sqrt_sq hx.1 hfp_cont_x
        _ ≤ Real.sqrt (L * I_fp2) := by
            rw [sub_zero]
            exact Real.sqrt_le_sqrt (mul_le_mul hx.2 hS_le_full hS_nonneg hL)
    calc (f x) ^ 2
        = |f x| ^ 2 := (sq_abs (f x)).symm
      _ ≤ (Real.sqrt (L * I_fp2)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = L * I_fp2 := Real.sq_sqrt (mul_nonneg hL hI_fp2_nonneg)
  have huIcc : Set.uIcc (0 : ℝ) L = Set.Icc 0 L := Set.uIcc_of_le hL
  have hint_f2 : IntervalIntegrable (fun x => (f x) ^ 2) volume 0 L := by
    have h : ContinuousOn (fun x => (f x) ^ 2) (Set.uIcc 0 L) := by rw [huIcc]; exact hf_cont.pow 2
    exact h.intervalIntegrable
  have hint_const : IntervalIntegrable (fun _ : ℝ => L * I_fp2) volume 0 L := intervalIntegrable_const
  calc (∫ x in (0 : ℝ)..L, (f x) ^ 2)
      ≤ ∫ x in (0 : ℝ)..L, L * I_fp2 :=
        intervalIntegral.integral_mono_on hL hint_f2 hint_const hpt
    _ = (L - 0) * (L * I_fp2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
    _ = L ^ 2 * I_fp2 := by ring

/-- Étape 4b : Équivalence coercitive c₁ * E ≤ E_α ≤ c₂ * E pour α suffisamment petit. -/
theorem edp079_lyapunov_coercive_equivalence
    {E Φ Eα : ℝ} {L ρ₀ ε γ ν c α : ℝ}
    {P : ℝ → ℝ} {u ux uxx ut : ℝ → ℝ}
    (hL : 0 ≤ L) (hρ : 0 < ρ₀) (hε : 0 < ε) (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hc : 0 ≤ c)
    (hα : 0 < α)
    (hP : ∀ x ∈ Set.Icc (0 : ℝ) L, 0 ≤ P (u x))
    (hu_cont : ContinuousOn u (Set.Icc (0 : ℝ) L))
    (hux_cont : ContinuousOn ux (Set.Icc (0 : ℝ) L))
    (huxx_cont : ContinuousOn uxx (Set.Icc (0 : ℝ) L))
    (hut_cont : ContinuousOn ut (Set.Icc (0 : ℝ) L))
    (hP_cont : ContinuousOn (fun x => P (u x)) (Set.Icc (0 : ℝ) L))
    (hderiv_u : ∀ x ∈ Set.Ioo (0 : ℝ) L, HasDerivAt u (ux x) x)
    (hderiv_ux : ∀ x ∈ Set.Ioo (0 : ℝ) L, HasDerivAt ux (uxx x) x)
    (hu0 : u 0 = 0) (hux0 : ux 0 = 0)
    (hE_def : E = ∫ x in (0 : ℝ)..L, edp079ExactEnergyDensity ρ₀ ε c P u ux uxx ut x)
    (hΦ_def : Φ = ∫ x in (0 : ℝ)..L,
      (ρ₀ * (u x * ut x) + (γ / 2) * (u x) ^ 2 + (ν / 2) * (ux x) ^ 2))
    (hEα_def : Eα = E + α * Φ)
    (hα_small : α * max 1 (((ρ₀ + γ) * L ^ 4 + ν * L ^ 2) / ε) < 1) :
    let M_Φ := max 1 (((ρ₀ + γ) * L ^ 4 + ν * L ^ 2) / ε)
    let c₁ := 1 - α * M_Φ
    let c₂ := 1 + α * M_Φ
    0 < c₁ ∧ c₁ * E ≤ Eα ∧ Eα ≤ c₂ * E := by
  intro M_Φ c₁ c₂
  have hc1_pos : 0 < c₁ := by dsimp [c₁, M_Φ]; linarith
  have hpoinc_ux : (∫ x in (0 : ℝ)..L, (ux x) ^ 2) ≤ L ^ 2 * (∫ x in (0 : ℝ)..L, (uxx x) ^ 2) :=
    edp079_poincare_1d hL hux_cont huxx_cont hderiv_ux hux0
  have hpoinc_u0 : (∫ x in (0 : ℝ)..L, (u x) ^ 2) ≤ L ^ 2 * (∫ x in (0 : ℝ)..L, (ux x) ^ 2) :=
    edp079_poincare_1d hL hu_cont hux_cont hderiv_u hu0
  have hpoinc_u : (∫ x in (0 : ℝ)..L, (u x) ^ 2) ≤ L ^ 4 * (∫ x in (0 : ℝ)..L, (uxx x) ^ 2) := by
    calc (∫ x in (0 : ℝ)..L, (u x) ^ 2)
        ≤ L ^ 2 * (∫ x in (0 : ℝ)..L, (ux x) ^ 2) := hpoinc_u0
      _ ≤ L ^ 2 * (L ^ 2 * (∫ x in (0 : ℝ)..L, (uxx x) ^ 2)) :=
          mul_le_mul_of_nonneg_left hpoinc_ux (sq_nonneg L)
      _ = L ^ 4 * (∫ x in (0 : ℝ)..L, (uxx x) ^ 2) := by ring
  have huIcc : Set.uIcc (0 : ℝ) L = Set.Icc 0 L := Set.uIcc_of_le hL
  have hint_u2 : IntervalIntegrable (fun x => (u x) ^ 2) volume 0 L := by
    have h : ContinuousOn (fun x => (u x) ^ 2) (Set.uIcc 0 L) := by rw [huIcc]; exact hu_cont.pow 2
    exact h.intervalIntegrable
  have hint_ux2 : IntervalIntegrable (fun x => (ux x) ^ 2) volume 0 L := by
    have h : ContinuousOn (fun x => (ux x) ^ 2) (Set.uIcc 0 L) := by rw [huIcc]; exact hux_cont.pow 2
    exact h.intervalIntegrable
  have hint_uxx2 : IntervalIntegrable (fun x => (uxx x) ^ 2) volume 0 L := by
    have h : ContinuousOn (fun x => (uxx x) ^ 2) (Set.uIcc 0 L) := by rw [huIcc]; exact huxx_cont.pow 2
    exact h.intervalIntegrable
  have hint_ut2 : IntervalIntegrable (fun x => (ut x) ^ 2) volume 0 L := by
    have h : ContinuousOn (fun x => (ut x) ^ 2) (Set.uIcc 0 L) := by rw [huIcc]; exact hut_cont.pow 2
    exact h.intervalIntegrable
  have hint_ind : IntervalIntegrable (fun x => (ux x) ^ 2 * (uxx x) ^ 2) volume 0 L := by
    have h : ContinuousOn (fun x => (ux x) ^ 2 * (uxx x) ^ 2) (Set.uIcc 0 L) := by
      rw [huIcc]; exact (hux_cont.pow 2).mul (huxx_cont.pow 2)
    exact h.intervalIntegrable
  have hint_P : IntervalIntegrable (fun x => P (u x)) volume 0 L := by
    have h : ContinuousOn (fun x => P (u x)) (Set.uIcc 0 L) := by rw [huIcc]; exact hP_cont
    exact h.intervalIntegrable
  have hE_expand : E =
      (ρ₀ / 2) * (∫ x in (0 : ℝ)..L, (ut x) ^ 2) +
      (ε / 2) * (∫ x in (0 : ℝ)..L, (uxx x) ^ 2) +
      (c / 2) * (∫ x in (0 : ℝ)..L, (ux x) ^ 2 * (uxx x) ^ 2) +
      (∫ x in (0 : ℝ)..L, P (u x)) := by
    rw [hE_def]; unfold edp079ExactEnergyDensity; simp only [mul_assoc]
    have h1 := hint_ut2.const_mul (ρ₀ / 2)
    have h2 := hint_uxx2.const_mul (ε / 2)
    have h3 := hint_ind.const_mul (c / 2)
    rw [intervalIntegral.integral_add ((h1.add h2).add h3) hint_P,
        intervalIntegral.integral_add (h1.add h2) h3,
        intervalIntegral.integral_add h1 h2,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
  have hΦ_abs : |Φ| ≤
      (ρ₀ / 2) * (∫ x in (0 : ℝ)..L, (ut x) ^ 2) +
      ((ρ₀ + γ) / 2) * (∫ x in (0 : ℝ)..L, (u x) ^ 2) +
      (ν / 2) * (∫ x in (0 : ℝ)..L, (ux x) ^ 2) := by
    have hpt : ∀ x ∈ Set.Icc (0 : ℝ) L,

        |ρ₀ * (u x * ut x) + (γ / 2) * (u x) ^ 2 + (ν / 2) * (ux x) ^ 2| ≤
        (ρ₀ / 2) * (ut x) ^ 2 + ((ρ₀ + γ) / 2) * (u x) ^ 2 + (ν / 2) * (ux x) ^ 2 := by
      intro x _
      have hyoung : |u x * ut x| ≤ ((u x) ^ 2 + (ut x) ^ 2) / 2 := by
        rw [abs_mul]
        have hsq : 0 ≤ (|u x| - |ut x|) ^ 2 := sq_nonneg _
        have habs_sq : (|u x| - |ut x|) ^ 2 = (u x) ^ 2 - 2 * (|u x| * |ut x|) + (ut x) ^ 2 := by
          simp only [sub_sq, sq_abs]; ring
        linarith
      have htri1 := abs_add_le (ρ₀ * (u x * ut x) + (γ / 2) * (u x) ^ 2) ((ν / 2) * (ux x) ^ 2)
      have htri2 := abs_add_le (ρ₀ * (u x * ut x)) ((γ / 2) * (u x) ^ 2)
      have habs_v : |(ν / 2) * (ux x) ^ 2| = (ν / 2) * (ux x) ^ 2 :=
        abs_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
      have habs_g : |(γ / 2) * (u x) ^ 2| = (γ / 2) * (u x) ^ 2 :=
        abs_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
      have habs_r : |ρ₀ * (u x * ut x)| = ρ₀ * |u x * ut x| := by
        rw [abs_mul, abs_of_pos hρ]
      calc |ρ₀ * (u x * ut x) + (γ / 2) * (u x) ^ 2 + (ν / 2) * (ux x) ^ 2|
          ≤ |ρ₀ * (u x * ut x) + (γ / 2) * (u x) ^ 2| + |(ν / 2) * (ux x) ^ 2| := htri1
        _ ≤ (|ρ₀ * (u x * ut x)| + |(γ / 2) * (u x) ^ 2|) + |(ν / 2) * (ux x) ^ 2| :=
            add_le_add_left htri2 _
        _ = ρ₀ * |u x * ut x| + (γ / 2) * (u x) ^ 2 + (ν / 2) * (ux x) ^ 2 := by
            rw [habs_r, habs_g, habs_v]
        _ ≤ ρ₀ * (((u x) ^ 2 + (ut x) ^ 2) / 2) + (γ / 2) * (u x) ^ 2 + (ν / 2) * (ux x) ^ 2 := by
            have hmul := mul_le_mul_of_nonneg_left hyoung (le_of_lt hρ)
            linarith
        _ = (ρ₀ / 2) * (ut x) ^ 2 + ((ρ₀ + γ) / 2) * (u x) ^ 2 + (ν / 2) * (ux x) ^ 2 := by ring
    have hint_rhs : IntervalIntegrable
        (fun x => (ρ₀ / 2) * (ut x) ^ 2 + ((ρ₀ + γ) / 2) * (u x) ^ 2 + (ν / 2) * (ux x) ^ 2) volume 0 L :=
      ((hint_ut2.const_mul (ρ₀ / 2)).add (hint_u2.const_mul ((ρ₀ + γ) / 2))).add (hint_ux2.const_mul (ν / 2))
    have hint_lhs : IntervalIntegrable
        (fun x => |ρ₀ * (u x * ut x) + (γ / 2) * (u x) ^ 2 + (ν / 2) * (ux x) ^ 2|) volume 0 L := by
      have h : ContinuousOn (fun x => |ρ₀ * (u x * ut x) + (γ / 2) * (u x) ^ 2 + (ν / 2) * (ux x) ^ 2|) (Set.uIcc 0 L) := by
        rw [huIcc]
        exact (((continuousOn_const.mul (hu_cont.mul hut_cont)).add (continuousOn_const.mul (hu_cont.pow 2))).add
          (continuousOn_const.mul (hux_cont.pow 2))).abs
      exact h.intervalIntegrable
    rw [hΦ_def]
    calc |∫ x in (0 : ℝ)..L, (ρ₀ * (u x * ut x) + (γ / 2) * (u x) ^ 2 + (ν / 2) * (ux x) ^ 2)|
        ≤ ∫ x in (0 : ℝ)..L, |ρ₀ * (u x * ut x) + (γ / 2) * (u x) ^ 2 + (ν / 2) * (ux x) ^ 2| :=
          intervalIntegral.abs_integral_le_integral_abs hL
      _ ≤ ∫ x in (0 : ℝ)..L, ((ρ₀ / 2) * (ut x) ^ 2 + ((ρ₀ + γ) / 2) * (u x) ^ 2 + (ν / 2) * (ux x) ^ 2) :=
          intervalIntegral.integral_mono_on hL hint_lhs hint_rhs hpt
      _ = (ρ₀ / 2) * (∫ x in (0 : ℝ)..L, (ut x) ^ 2) +
          ((ρ₀ + γ) / 2) * (∫ x in (0 : ℝ)..L, (u x) ^ 2) +
          (ν / 2) * (∫ x in (0 : ℝ)..L, (ux x) ^ 2) := by
          have h1 := hint_ut2.const_mul (ρ₀ / 2)
          have h2 := hint_u2.const_mul ((ρ₀ + γ) / 2)
          have h3 := hint_ux2.const_mul (ν / 2)
          rw [intervalIntegral.integral_add (h1.add h2) h3,
              intervalIntegral.integral_add h1 h2,
              intervalIntegral.integral_const_mul,
              intervalIntegral.integral_const_mul,
              intervalIntegral.integral_const_mul]
  have hΦ_le_ME : |Φ| ≤ M_Φ * E := by
    have h_uxx_coeff : (((ρ₀ + γ) * L ^ 4 + ν * L ^ 2) / 2) ≤ M_Φ * (ε / 2) := by
      have hM2 : (((ρ₀ + γ) * L ^ 4 + ν * L ^ 2) / ε) ≤ M_Φ := le_max_right _ _
      calc (((ρ₀ + γ) * L ^ 4 + ν * L ^ 2) / 2)
          = (((ρ₀ + γ) * L ^ 4 + ν * L ^ 2) / ε) * (ε / 2) := by field_simp [ne_of_gt hε]
        _ ≤ M_Φ * (ε / 2) := mul_le_mul_of_nonneg_right hM2 (by positivity)
    have hM1 : 1 ≤ M_Φ := le_max_left _ _
    have hI_ut2_nonneg : 0 ≤ ∫ x in (0 : ℝ)..L, (ut x) ^ 2 :=
      intervalIntegral.integral_nonneg hL (fun _ _ => sq_nonneg _)
    have hI_uxx2_nonneg : 0 ≤ ∫ x in (0 : ℝ)..L, (uxx x) ^ 2 :=
      intervalIntegral.integral_nonneg hL (fun _ _ => sq_nonneg _)
    have hI_ind_nonneg : 0 ≤ ∫ x in (0 : ℝ)..L, (ux x) ^ 2 * (uxx x) ^ 2 :=
      intervalIntegral.integral_nonneg hL (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have hI_P_nonneg : 0 ≤ ∫ x in (0 : ℝ)..L, P (u x) := intervalIntegral.integral_nonneg hL hP
    have h1 : (ρ₀ / 2) * (∫ x in (0 : ℝ)..L, (ut x) ^ 2) ≤
        M_Φ * ((ρ₀ / 2) * (∫ x in (0 : ℝ)..L, (ut x) ^ 2)) := by
      have hterm1_nonneg : 0 ≤ (ρ₀ / 2) * (∫ x in (0 : ℝ)..L, (ut x) ^ 2) := by positivity
      calc (ρ₀ / 2) * (∫ x in (0 : ℝ)..L, (ut x) ^ 2)
          = 1 * ((ρ₀ / 2) * (∫ x in (0 : ℝ)..L, (ut x) ^ 2)) := (one_mul _).symm
        _ ≤ M_Φ * ((ρ₀ / 2) * (∫ x in (0 : ℝ)..L, (ut x) ^ 2)) :=
            mul_le_mul_of_nonneg_right hM1 hterm1_nonneg
    have h2 : ((ρ₀ + γ) / 2) * (∫ x in (0 : ℝ)..L, (u x) ^ 2) +
        (ν / 2) * (∫ x in (0 : ℝ)..L, (ux x) ^ 2) ≤
        M_Φ * ((ε / 2) * (∫ x in (0 : ℝ)..L, (uxx x) ^ 2)) := by
      have hp1 : ((ρ₀ + γ) / 2) * (∫ x in (0 : ℝ)..L, (u x) ^ 2) ≤
          ((ρ₀ + γ) / 2) * (L ^ 4 * (∫ x in (0 : ℝ)..L, (uxx x) ^ 2)) :=
        mul_le_mul_of_nonneg_left hpoinc_u (by positivity)
      have hp2 : (ν / 2) * (∫ x in (0 : ℝ)..L, (ux x) ^ 2) ≤
          (ν / 2) * (L ^ 2 * (∫ x in (0 : ℝ)..L, (uxx x) ^ 2)) :=
        mul_le_mul_of_nonneg_left hpoinc_ux (by positivity)
      have hsum : ((ρ₀ + γ) / 2) * (L ^ 4 * (∫ x in (0 : ℝ)..L, (uxx x) ^ 2)) +
          (ν / 2) * (L ^ 2 * (∫ x in (0 : ℝ)..L, (uxx x) ^ 2)) =
          (((ρ₀ + γ) * L ^ 4 + ν * L ^ 2) / 2) * (∫ x in (0 : ℝ)..L, (uxx x) ^ 2) := by ring
      calc ((ρ₀ + γ) / 2) * (∫ x in (0 : ℝ)..L, (u x) ^ 2) +
            (ν / 2) * (∫ x in (0 : ℝ)..L, (ux x) ^ 2)
          ≤ (((ρ₀ + γ) * L ^ 4 + ν * L ^ 2) / 2) * (∫ x in (0 : ℝ)..L, (uxx x) ^ 2) := by linarith
        _ ≤ (M_Φ * (ε / 2)) * (∫ x in (0 : ℝ)..L, (uxx x) ^ 2) :=
            mul_le_mul_of_nonneg_right h_uxx_coeff hI_uxx2_nonneg
        _ = M_Φ * ((ε / 2) * (∫ x in (0 : ℝ)..L, (uxx x) ^ 2)) := by ring
    rw [hE_expand]
    have h_rest_nonneg : 0 ≤ (c / 2) * (∫ x in (0 : ℝ)..L, (ux x) ^ 2 * (uxx x) ^ 2) +
        (∫ x in (0 : ℝ)..L, P (u x)) := by positivity
    have hM_nonneg : 0 ≤ M_Φ := le_trans zero_le_one hM1
    have h3 : 0 ≤ M_Φ * ((c / 2) * (∫ x in (0 : ℝ)..L, (ux x) ^ 2 * (uxx x) ^ 2) +
        (∫ x in (0 : ℝ)..L, P (u x))) := mul_nonneg hM_nonneg h_rest_nonneg
    linarith
  have hΦ_bounds := abs_le.mp hΦ_le_ME
  have hαΦ_bounds : -(α * (M_Φ * E)) ≤ α * Φ ∧ α * Φ ≤ α * (M_Φ * E) :=
    ⟨by nlinarith [le_of_lt hα], by nlinarith [le_of_lt hα]⟩
  refine ⟨hc1_pos, ?_, ?_⟩
  · dsimp [c₁]
    linarith [hEα_def]
  · dsimp [c₂]
    linarith [hEα_def]

/-- Étape 4c : Fermeture exponentielle globale de la vraie énergie totale E(t). -/
theorem edp079_exponential_decay_closed
    {E Eα Eα' : ℝ → ℝ} {c₁ c₂ c_diss T : ℝ}
    (hT : 0 ≤ T) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hcdiss : 0 < c_diss)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt Eα (Eα' t) t)
    (hcoercive : ∀ t ∈ Set.Icc (0 : ℝ) T, c₁ * E t ≤ Eα t ∧ Eα t ≤ c₂ * E t)
    (hdiss : ∀ t ∈ Set.Icc (0 : ℝ) T, Eα' t ≤ -c_diss * E t)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    E t ≤ (c₂ / c₁) * E 0 * Real.exp (-(c_diss / c₂) * t) := by
  set δ := c_diss / c₂
  have hEα_ineq : ∀ s ∈ Set.Icc (0 : ℝ) T, Eα' s ≤ (-δ) * Eα s := by
    intro s hs
    have hE_ge : Eα s / c₂ ≤ E s := (div_le_iff₀ hc₂).mpr (by linarith [(hcoercive s hs).2])
    have h1 : Eα' s ≤ -c_diss * E s := hdiss s hs
    have h2 : -c_diss * E s ≤ -c_diss * (Eα s / c₂) :=
      mul_le_mul_of_nonpos_left hE_ge (by linarith)
    have h3 : -c_diss * (Eα s / c₂) = (-δ) * Eα s := by
      dsimp [δ]; ring
    linarith
  have hgronwall := edp079_energy_groenwall_closed hT hderiv hEα_ineq t ht
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hEα0_le : Eα 0 ≤ c₂ * E 0 := (hcoercive 0 h0_mem).2
  have hEt_le : E t ≤ Eα t / c₁ := (le_div_iff₀ hc₁).mpr (by linarith [(hcoercive t ht).1])
  calc E t
      ≤ Eα t / c₁ := hEt_le
    _ ≤ (Eα 0 * Real.exp ((-δ) * t)) / c₁ :=
        div_le_div_of_nonneg_right hgronwall (le_of_lt hc₁)
    _ ≤ ((c₂ * E 0) * Real.exp ((-δ) * t)) / c₁ :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hEα0_le (Real.exp_pos _).le) (le_of_lt hc₁)
    _ = (c₂ / c₁) * E 0 * Real.exp (-(c_diss / c₂) * t) := by
        dsimp [δ]; ring


/-!
## Étape 5 : Loi spectrale et taux de décroissance asymptotique optimal
Relation de dispersion modale : ρ₀ λ² + (γ + ν μ) λ + (ε μ² + k) = 0
-/

/-- Discriminant modal Δ(μ) = (γ + ν μ)² - 4 ρ₀ (ε μ² + k). -/
noncomputable def edp079ModalDiscriminant (ρ₀ ε γ ν k μ : ℝ) : ℝ :=
  (γ + ν * μ) ^ 2 - 4 * ρ₀ * (ε * μ ^ 2 + k)

/-- Taux de décroissance spectral σ(μ) = -Re(λ⁺(μ)) > 0 pour le mode d'onde μ ≥ 0.
    - Si Δ(μ) ≤ 0 (régime sous-amorti / oscillatoire) : σ(μ) = (γ + ν μ) / (2 ρ₀).
    - Si Δ(μ) > 0 (régime sur-amorti) : σ(μ) = ((γ + ν μ) - √Δ(μ)) / (2 ρ₀). -/
noncomputable def edp079SpectralDecayRate (ρ₀ ε γ ν k μ : ℝ) : ℝ :=
  let Δ := edp079ModalDiscriminant ρ₀ ε γ ν k μ
  if Δ ≤ 0 then
    (γ + ν * μ) / (2 * ρ₀)
  else
    ((γ + ν * μ) - Real.sqrt Δ) / (2 * ρ₀)

/-- Étape 5a : Relation de dispersion exacte dans le régime sur-amorti (Δ(μ) > 0) :
    λ = -edp079SpectralDecayRate est racine exacte de ρ₀ λ² + (γ + ν μ) λ + (ε μ² + k) = 0. -/
theorem edp079_spectral_dispersion_overdamped
    {ρ₀ ε γ ν k μ : ℝ}
    (hρ : 0 < ρ₀)
    (hΔ : 0 < edp079ModalDiscriminant ρ₀ ε γ ν k μ) :
    let σ := edp079SpectralDecayRate ρ₀ ε γ ν k μ
    let lam := -σ
    ρ₀ * lam ^ 2 + (γ + ν * μ) * lam + (ε * μ ^ 2 + k) = 0 := by
  intro σ lam
  have hnot : ¬ (edp079ModalDiscriminant ρ₀ ε γ ν k μ ≤ 0) := not_le.mpr hΔ
  have hσ_eq : σ = ((γ + ν * μ) - Real.sqrt (edp079ModalDiscriminant ρ₀ ε γ ν k μ)) / (2 * ρ₀) := by
    dsimp [σ, edp079SpectralDecayRate]
    exact ite_eq_right hnot
  have hsq : (Real.sqrt (edp079ModalDiscriminant ρ₀ ε γ ν k μ)) ^ 2 =
      (γ + ν * μ) ^ 2 - 4 * ρ₀ * (ε * μ ^ 2 + k) := by
    rw [Real.sq_sqrt (le_of_lt hΔ)]
    rfl
  dsimp [lam]
  rw [hσ_eq]
  have hρ_ne : ρ₀ ≠ 0 := ne_of_gt hρ
  calc ρ₀ * (-(((γ + ν * μ) - Real.sqrt (edp079ModalDiscriminant ρ₀ ε γ ν k μ)) / (2 * ρ₀))) ^ 2 +
        (γ + ν * μ) * (-(((γ + ν * μ) - Real.sqrt (edp079ModalDiscriminant ρ₀ ε γ ν k μ)) / (2 * ρ₀))) +
        (ε * μ ^ 2 + k)
      = ((Real.sqrt (edp079ModalDiscriminant ρ₀ ε γ ν k μ)) ^ 2 -
          ((γ + ν * μ) ^ 2 - 4 * ρ₀ * (ε * μ ^ 2 + k))) / (4 * ρ₀) := by
          field_simp [hρ_ne]
          ring
    _ = 0 := by
          rw [hsq, sub_self, zero_div]

/-- Étape 5b : Stricte positivité du taux spectral σ(μ) > 0 pour tout mode μ ≥ 0
    dès que l'amortissement total (γ + ν μ) et la raideur (ε μ² + k) sont strictement positifs. -/
theorem edp079_spectral_decay_rate_pos
    {ρ₀ ε γ ν k μ : ℝ}
    (hρ : 0 < ρ₀)
    (hdamp : 0 < γ + ν * μ)
    (hstiff : 0 < ε * μ ^ 2 + k) :
    0 < edp079SpectralDecayRate ρ₀ ε γ ν k μ := by
  dsimp [edp079SpectralDecayRate]
  split_ifs with hΔ
  · positivity
  · replace hΔ : 0 < edp079ModalDiscriminant ρ₀ ε γ ν k μ := lt_of_not_ge hΔ
    have hΔ_lt : edp079ModalDiscriminant ρ₀ ε γ ν k μ < (γ + ν * μ) ^ 2 := by
      dsimp [edp079ModalDiscriminant]
      nlinarith
    have hsqrt_lt : Real.sqrt (edp079ModalDiscriminant ρ₀ ε γ ν k μ) < γ + ν * μ := by
      have hsq_lt : (Real.sqrt (edp079ModalDiscriminant ρ₀ ε γ ν k μ)) ^ 2 < (γ + ν * μ) ^ 2 := by
        rw [Real.sq_sqrt (le_of_lt hΔ)]
        exact hΔ_lt
      exact lt_of_pow_lt_pow_left₀ 2 (le_of_lt hdamp) hsq_lt
    have hnum_pos : 0 < (γ + ν * μ) - Real.sqrt (edp079ModalDiscriminant ρ₀ ε γ ν k μ) := by
      linarith
    positivity

/-- Étape 5c : Loi spectrale fondamentale (régime sous-amorti) :
    Le taux de décroissance σ(μ) = (γ + ν μ) / (2 ρ₀) est croissant en μ,
    donc le mode fondamental μ₁ > 0 fixe la borne inférieure asymptotique :
    ∀ μ ≥ μ₁, σ(μ₁) ≤ σ(μ). -/
theorem edp079_spectral_fundamental_mode_bound
    {ρ₀ ε γ ν k μ₁ μ : ℝ}
    (hρ : 0 < ρ₀) (hν : 0 ≤ ν)
    (hμ_ord : μ₁ ≤ μ)
    (hΔ₁ : edp079ModalDiscriminant ρ₀ ε γ ν k μ₁ ≤ 0)
    (hΔ : edp079ModalDiscriminant ρ₀ ε γ ν k μ ≤ 0) :
    edp079SpectralDecayRate ρ₀ ε γ ν k μ₁ ≤ edp079SpectralDecayRate ρ₀ ε γ ν k μ := by
  have hσ₁ : edp079SpectralDecayRate ρ₀ ε γ ν k μ₁ = (γ + ν * μ₁) / (2 * ρ₀) := by
    dsimp [edp079SpectralDecayRate]; exact ite_eq_left hΔ₁
  have hσ : edp079SpectralDecayRate ρ₀ ε γ ν k μ = (γ + ν * μ) / (2 * ρ₀) := by
    dsimp [edp079SpectralDecayRate]; exact ite_eq_left hΔ
  rw [hσ₁, hσ]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hν_mul : ν * μ₁ ≤ ν * μ := mul_le_mul_of_nonneg_left hμ_ord hν
  linarith

/-- Étape 5d : Hiérarchie Lyapunov vs Spectre :
    Le taux de décroissance énergétique obtenu par Lyapunov δ = c_diss / c₂ (pour 0 < α < γ / (2 ρ₀))
    est strictement inférieur au taux spectral énergétique 2 σ(μ₁) = (γ + ν μ₁) / ρ₀. -/
theorem edp079_lyapunov_rate_lt_spectral_energy_rate
    {ρ₀ ε γ ν k α c₂ c_diss μ₁ : ℝ}
    (hρ : 0 < ρ₀) (hν : 0 ≤ ν) (hμ₁ : 0 ≤ μ₁) (hα : 0 < α) (hcdiss : 0 < c_diss)
    (hc₂ : 1 < c₂)
    (hα_sub : α < γ / (2 * ρ₀))
    (hcdiss_le : c_diss ≤ α)
    (hΔ₁ : edp079ModalDiscriminant ρ₀ ε γ ν k μ₁ ≤ 0) :
    c_diss / c₂ < 2 * edp079SpectralDecayRate ρ₀ ε γ ν k μ₁ := by
  have hσ₁ : edp079SpectralDecayRate ρ₀ ε γ ν k μ₁ = (γ + ν * μ₁) / (2 * ρ₀) := by
    dsimp [edp079SpectralDecayRate]
    split_ifs
    rfl
  rw [hσ₁]
  have h2σ : 2 * ((γ + ν * μ₁) / (2 * ρ₀)) = (γ + ν * μ₁) / ρ₀ := by
    field_simp [ne_of_gt hρ]
  rw [h2σ]
  have hγ_div_pos : 0 < γ / (2 * ρ₀) := lt_trans hα hα_sub
  have hγ_pos : 0 < γ := (div_pos_iff_of_pos_right (by positivity)).mp hγ_div_pos
  have hc₂_pos : 0 < c₂ := by linarith
  have hstep1 : c_diss / c₂ ≤ c_diss := by
    rw [div_le_iff₀ hc₂_pos]
    nlinarith
  have hstep2 : γ / (2 * ρ₀) < (γ + ν * μ₁) / ρ₀ := by
    have h1 : γ / (2 * ρ₀) < γ / ρ₀ := by
      rw [div_lt_div_iff₀ (by positivity) hρ]
      nlinarith
    have h2 : γ / ρ₀ ≤ (γ + ν * μ₁) / ρ₀ := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hρ)
      have hνμ : 0 ≤ ν * μ₁ := mul_nonneg hν hμ₁
      linarith
    linarith
  linarith [lt_of_le_of_lt hcdiss_le hα_sub]

/-!
## Étape 5e-5g : Régime sur-amorti (Δ(μ) > 0) et inversion spectrale haute fréquence
Saturation du taux lent : σ(μ) → ε / ν lorsque μ → +∞ (pour ν > 0 et ν² > 4 ρ₀ ε).
-/

/-- Étape 5e : Identité conjuguée exacte du taux spectral dans le régime sur-amorti (Δ(μ) > 0) :
    σ(μ) = 2 (ε μ² + k) / ((γ + ν μ) + √Δ(μ)). -/
theorem edp079_overdamped_conjugate_identity
    {ρ₀ ε γ ν k μ : ℝ}
    (hρ : 0 < ρ₀)
    (hdamp : 0 < γ + ν * μ)
    (hΔ : 0 < edp079ModalDiscriminant ρ₀ ε γ ν k μ) :
    edp079SpectralDecayRate ρ₀ ε γ ν k μ =
      (2 * (ε * μ ^ 2 + k)) / ((γ + ν * μ) + Real.sqrt (edp079ModalDiscriminant ρ₀ ε γ ν k μ)) := by
  set Δ := edp079ModalDiscriminant ρ₀ ε γ ν k μ
  have hnot : ¬ (Δ ≤ 0) := not_le.mpr hΔ
  have hσ_def : edp079SpectralDecayRate ρ₀ ε γ ν k μ = ((γ + ν * μ) - Real.sqrt Δ) / (2 * ρ₀) := by
    dsimp [edp079SpectralDecayRate, Δ]
    split_ifs with h
    · exact False.elim (hnot h)
    · rfl
  have hsqrt_nonneg : 0 ≤ Real.sqrt Δ := Real.sqrt_nonneg Δ
  have hdenom_pos : 0 < (γ + ν * μ) + Real.sqrt Δ := by linarith
  have hsq : (Real.sqrt Δ) ^ 2 = (γ + ν * μ) ^ 2 - 4 * ρ₀ * (ε * μ ^ 2 + k) := by
    rw [Real.sq_sqrt (le_of_lt hΔ)]
    rfl
  rw [hσ_def]
  field_simp [ne_of_gt hρ, ne_of_gt hdenom_pos]
  calc ((γ + ν * μ) - Real.sqrt Δ) * ((γ + ν * μ) + Real.sqrt Δ)
      = (γ + ν * μ) ^ 2 - (Real.sqrt Δ) ^ 2 := by ring
    _ = 4 * ρ₀ * (ε * μ ^ 2 + k) := by rw [hsq]; ring
    _ = 2 ^ 2 * ρ₀ * (μ ^ 2 * ε + k) := by ring

/-- Étape 5f : Bande universelle d'inversion spectrale (γ = 0, k = 0, ν² > 4 ρ₀ ε) :
    Pour tout mode μ > 0, la vitesse de relaxation σ(μ) est piégée dans le cône linéaire
    (ε / ν) * μ < σ(μ) < ((2 * ε) / ν) * μ (sans diverger lorsque ρ₀ → 0). -/
theorem edp079_overdamped_spectral_band
    {ρ₀ ε ν μ : ℝ}
    (hρ : 0 < ρ₀) (hε : 0 < ε) (hν : 0 < ν) (hμ : 0 < μ)
    (hvisc_dom : 4 * ρ₀ * ε < ν ^ 2) :
    (ε / ν) * μ < edp079SpectralDecayRate ρ₀ ε 0 ν 0 μ ∧
    edp079SpectralDecayRate ρ₀ ε 0 ν 0 μ < ((2 * ε) / ν) * μ := by
  have hΔ : 0 < edp079ModalDiscriminant ρ₀ ε 0 ν 0 μ := by
    dsimp [edp079ModalDiscriminant]
    have h_eq : (0 + ν * μ) ^ 2 - 4 * ρ₀ * (ε * μ ^ 2 + 0) = (ν ^ 2 - 4 * ρ₀ * ε) * μ ^ 2 := by ring
    rw [h_eq]
    exact mul_pos (by linarith) (sq_pos_of_pos hμ)
  have hdamp : 0 < 0 + ν * μ := by positivity
  rw [edp079_overdamped_conjugate_identity hρ hdamp hΔ]
  set Δ := edp079ModalDiscriminant ρ₀ ε 0 ν 0 μ
  have hsqrt_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ
  have hΔ_lt : Δ < (ν * μ) ^ 2 := by
    dsimp [Δ, edp079ModalDiscriminant]
    have h_eq : (0 + ν * μ) ^ 2 - 4 * ρ₀ * (ε * μ ^ 2 + 0) = (ν * μ) ^ 2 - 4 * ρ₀ * ε * μ ^ 2 := by ring
    have hpos : 0 < 4 * ρ₀ * ε * μ ^ 2 := by positivity
    linarith
  have hsqrt_lt : Real.sqrt Δ < ν * μ := by
    have hsq : (Real.sqrt Δ) ^ 2 < (ν * μ) ^ 2 := by rw [Real.sq_sqrt (le_of_lt hΔ)]; exact hΔ_lt
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hdenom_pos : 0 < (0 + ν * μ) + Real.sqrt Δ := by linarith
  refine ⟨?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_lt_div_iff₀ hν hdenom_pos]
    have hmul : ε * μ * Real.sqrt Δ < ε * μ * (ν * μ) :=
      mul_lt_mul_of_pos_left hsqrt_lt (by positivity)
    linarith
  · rw [div_mul_eq_mul_div, div_lt_div_iff₀ hdenom_pos hν]
    have hpos : 0 < 2 * ε * μ * Real.sqrt Δ := by positivity
    linarith

/-- Étape 5g : Écart visco-élastique exact : 0 < σ(μ) - (ε / ν) * μ ≤ ((4 * ρ₀ * ε²) / ν³) * μ,
    soit σ(μ) / μ → ε / ν dans la limite visco-élastique (ρ₀ → 0). -/
theorem edp079_overdamped_viscoelastic_deviation
    {ρ₀ ε ν μ : ℝ}
    (hρ : 0 < ρ₀) (hε : 0 < ε) (hν : 0 < ν) (hμ : 0 < μ)
    (hvisc_dom : 4 * ρ₀ * ε < ν ^ 2) :
    0 < edp079SpectralDecayRate ρ₀ ε 0 ν 0 μ - (ε / ν) * μ ∧
    edp079SpectralDecayRate ρ₀ ε 0 ν 0 μ - (ε / ν) * μ ≤ ((4 * ρ₀ * ε ^ 2) / ν ^ 3) * μ := by
  have hband := edp079_overdamped_spectral_band hρ hε hν hμ hvisc_dom
  refine ⟨by linarith [hband.1], ?_⟩
  have hΔ : 0 < edp079ModalDiscriminant ρ₀ ε 0 ν 0 μ := by
    dsimp [edp079ModalDiscriminant]
    have h_eq : (0 + ν * μ) ^ 2 - 4 * ρ₀ * (ε * μ ^ 2 + 0) = (ν ^ 2 - 4 * ρ₀ * ε) * μ ^ 2 := by ring
    rw [h_eq]
    exact mul_pos (by linarith) (sq_pos_of_pos hμ)
  have hdamp : 0 < 0 + ν * μ := by positivity
  rw [edp079_overdamped_conjugate_identity hρ hdamp hΔ]
  set Δ := edp079ModalDiscriminant ρ₀ ε 0 ν 0 μ
  have hsqrt_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ
  have hdenom_ge : ν * μ ≤ (0 + ν * μ) + Real.sqrt Δ := by linarith
  have hdenom_pos : 0 < (0 + ν * μ) + Real.sqrt Δ := by linarith
  have hsq : (Real.sqrt Δ) ^ 2 = (ν * μ) ^ 2 - 4 * ρ₀ * ε * μ ^ 2 := by
    rw [Real.sq_sqrt (le_of_lt hΔ)]
    dsimp [Δ, edp079ModalDiscriminant]
    ring
  have h_gap_sqrt : ν * μ - Real.sqrt Δ ≤ ((4 * ρ₀ * ε) / ν) * μ := by
    have h_id : (ν * μ - Real.sqrt Δ) * (ν * μ + Real.sqrt Δ) = 4 * ρ₀ * ε * μ ^ 2 := by
      calc (ν * μ - Real.sqrt Δ) * (ν * μ + Real.sqrt Δ)
          = (ν * μ) ^ 2 - (Real.sqrt Δ) ^ 2 := by ring
        _ = 4 * ρ₀ * ε * μ ^ 2 := by rw [hsq]; ring
    have h_prod_pos : 0 < ν * μ + Real.sqrt Δ := by linarith
    have h_diff_nonneg : 0 ≤ ν * μ - Real.sqrt Δ := by
      have h_mul_nonneg : 0 ≤ (ν * μ - Real.sqrt Δ) * (ν * μ + Real.sqrt Δ) := by
        rw [h_id]; positivity
      exact nonneg_of_mul_nonneg_left h_mul_nonneg h_prod_pos
    have h1 : (ν * μ - Real.sqrt Δ) * (ν * μ) ≤ 4 * ρ₀ * ε * μ ^ 2 := by
      calc (ν * μ - Real.sqrt Δ) * (ν * μ)
          ≤ (ν * μ - Real.sqrt Δ) * (ν * μ + Real.sqrt Δ) :=
            mul_le_mul_of_nonneg_left (by linarith) h_diff_nonneg
        _ = 4 * ρ₀ * ε * μ ^ 2 := h_id
    rw [div_mul_eq_mul_div, le_div_iff₀ hν]
    nlinarith
  have h_diff_eq : (2 * (ε * μ ^ 2 + 0)) / ((0 + ν * μ) + Real.sqrt Δ) - (ε / ν) * μ =
      (ε * μ * (ν * μ - Real.sqrt Δ)) / (ν * ((0 + ν * μ) + Real.sqrt Δ)) := by
    field_simp [ne_of_gt hν, ne_of_gt hdenom_pos]
    ring
  rw [h_diff_eq]
  have h_num_le : ε * μ * (ν * μ - Real.sqrt Δ) ≤ ε * μ * (((4 * ρ₀ * ε) / ν) * μ) :=
    mul_le_mul_of_nonneg_left h_gap_sqrt (by positivity)
  have h_den_ge : ν * (ν * μ) ≤ ν * ((0 + ν * μ) + Real.sqrt Δ) :=
    mul_le_mul_of_nonneg_left hdenom_ge (le_of_lt hν)
  calc (ε * μ * (ν * μ - Real.sqrt Δ)) / (ν * ((0 + ν * μ) + Real.sqrt Δ))
      ≤ (ε * μ * (((4 * ρ₀ * ε) / ν) * μ)) / (ν * (ν * μ)) :=
        div_le_div₀ (by positivity) h_num_le (by positivity) h_den_ge
    _ = ((4 * ρ₀ * ε ^ 2) / ν ^ 3) * μ := by
        field_simp [ne_of_gt hν, ne_of_gt hμ]

/-!
## Étape 6 : Spectre avec transport non nul (κ ≠ 0) et critère de Routh–Hurwitz complexe
Relation de dispersion pour u(t, x) = exp((-σ + i ω) t + i ξ x) :
  Re : ρ₀ (σ² - ω²) - (γ + ν ξ²) σ + (ε ξ⁴ + k) = 0
  Im : ω (γ + ν ξ² - 2 ρ₀ σ) + κ ξ = 0
-/

/-- Étape 6a : Identité exacte de dérive convective et d'énergie spectrale
    pour un mode de Fourier (-σ + i ω, ξ) de l'EDP linéarisée avec transport κ ≠ 0. -/
theorem edp079_transport_spectral_mode_identity
    {ρ₀ ε γ ν k κ ξ σ ω : ℝ}
    (h_re : ρ₀ * (σ ^ 2 - ω ^ 2) - (γ + ν * ξ ^ 2) * σ + (ε * ξ ^ 4 + k) = 0)
    (h_im : ω * (γ + ν * ξ ^ 2 - 2 * ρ₀ * σ) + κ * ξ = 0) :
    ((γ + ν * ξ ^ 2 - 2 * ρ₀ * σ) ^ 2) *
      (ρ₀ * σ ^ 2 - (γ + ν * ξ ^ 2) * σ + (ε * ξ ^ 4 + k)) =
      ρ₀ * κ ^ 2 * ξ ^ 2 := by
  have h_w : ω * (γ + ν * ξ ^ 2 - 2 * ρ₀ * σ) = -(κ * ξ) := by linarith
  have h_re_w : ρ₀ * ω ^ 2 = ρ₀ * σ ^ 2 - (γ + ν * ξ ^ 2) * σ + (ε * ξ ^ 4 + k) := by linarith
  calc ((γ + ν * ξ ^ 2 - 2 * ρ₀ * σ) ^ 2) *
        (ρ₀ * σ ^ 2 - (γ + ν * ξ ^ 2) * σ + (ε * ξ ^ 4 + k))
      = ((γ + ν * ξ ^ 2 - 2 * ρ₀ * σ) ^ 2) * (ρ₀ * ω ^ 2) := by rw [h_re_w]
    _ = ρ₀ * (ω * (γ + ν * ξ ^ 2 - 2 * ρ₀ * σ)) ^ 2 := by ring
    _ = ρ₀ * (-(κ * ξ)) ^ 2 := by rw [h_w]
    _ = ρ₀ * κ ^ 2 * ξ ^ 2 := by ring

/-- Étape 6b : Condition nécessaire de stabilité spectrale (Routh–Hurwitz complexe) :
    Sur la branche lente physique 0  0) :
    Sur le mode fondamental ξ₁ = π / L, le seuil global de Lyapunov
    κ_c = (γ / L) √(ε / (2 ρ₀)) est toujours strictement inférieur
    au seuil spectral avec transport ((γ + ν ξ₁²) / ξ₁) √((ε ξ₁⁴ + k) / ρ₀). -/
theorem edp079_lyapunov_kappa_lt_spectral_kappa
    {L ρ₀ ε γ ν k : ℝ}
    (hL : 0 < L) (hρ : 0 < ρ₀) (hε : 0 < ε) (hγ : 0 < γ) (hν : 0 ≤ ν) (hk : 0 ≤ k)
    (hpi : 1 ≤ Real.pi) :
    let ξ₁ := Real.pi / L
    (γ / L) * Real.sqrt (ε / (2 * ρ₀)) <
      ((γ + ν * ξ₁ ^ 2) / ξ₁) * Real.sqrt ((ε * ξ₁ ^ 4 + k) / ρ₀) := by
  intro ξ₁
  have hpi_pos : 0 < Real.pi := by linarith
  have hξ₁_pos : 0 < ξ₁ := div_pos hpi_pos hL
  have hL_ne : L ≠ 0 := ne_of_gt hL
  have hξ₁_ne : ξ₁ ≠ 0 := ne_of_gt hξ₁_pos
  have hρ_ne : ρ₀ ≠ 0 := ne_of_gt hρ
  have h_rhs_pos : 0 < ((γ + ν * ξ₁ ^ 2) / ξ₁) * Real.sqrt ((ε * ξ₁ ^ 4 + k) / ρ₀) := by positivity
  have h_sq_lt : ((γ / L) * Real.sqrt (ε / (2 * ρ₀))) ^ 2 <
      (((γ + ν * ξ₁ ^ 2) / ξ₁) * Real.sqrt ((ε * ξ₁ ^ 4 + k) / ρ₀)) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity),
        mul_pow, div_pow, Real.sq_sqrt (by positivity)]
    have h_lhs_eq : γ ^ 2 / L ^ 2 * (ε / (2 * ρ₀)) = (γ ^ 2 * ε) / (2 * ρ₀ * L ^ 2) := by
      field_simp [hL_ne, hρ_ne]
    have h_rhs_ge : (γ ^ 2 * Real.pi ^ 2 * ε) / (ρ₀ * L ^ 2) ≤
        (γ + ν * ξ₁ ^ 2) ^ 2 / ξ₁ ^ 2 * ((ε * ξ₁ ^ 4 + k) / ρ₀) := by
      have h_num1 : γ ^ 2 ≤ (γ + ν * ξ₁ ^ 2) ^ 2 := by
        have h1 : γ ≤ γ + ν * ξ₁ ^ 2 := by linarith [show 0 ≤ ν * ξ₁ ^ 2 by positivity]
        exact pow_le_pow_left₀ (le_of_lt hγ) h1 2
      have h_num2 : ε * ξ₁ ^ 4 ≤ ε * ξ₁ ^ 4 + k := by linarith
      have h_prod : γ ^ 2 * (ε * ξ₁ ^ 4) ≤ (γ + ν * ξ₁ ^ 2) ^ 2 * (ε * ξ₁ ^ 4 + k) :=
        mul_le_mul h_num1 h_num2 (by positivity) (by positivity)
      have h_div : (γ ^ 2 * (ε * ξ₁ ^ 4)) / (ρ₀ * ξ₁ ^ 2) ≤
          (γ + ν * ξ₁ ^ 2) ^ 2 / ξ₁ ^ 2 * ((ε * ξ₁ ^ 4 + k) / ρ₀) := by
        have h_eq_rhs : (γ + ν * ξ₁ ^ 2) ^ 2 / ξ₁ ^ 2 * ((ε * ξ₁ ^ 4 + k) / ρ₀) =
            ((γ + ν * ξ₁ ^ 2) ^ 2 * (ε * ξ₁ ^ 4 + k)) / (ρ₀ * ξ₁ ^ 2) := by
          field_simp [hξ₁_ne, hρ_ne]
        rw [h_eq_rhs]
        exact div_le_div_of_nonneg_right h_prod (by positivity)
      have h_simp : (γ ^ 2 * (ε * ξ₁ ^ 4)) / (ρ₀ * ξ₁ ^ 2) =
          (γ ^ 2 * Real.pi ^ 2 * ε) / (ρ₀ * L ^ 2) := by
        dsimp [ξ₁]
        field_simp [hL_ne, hρ_ne, ne_of_gt hpi_pos]
      linarith
    have h_strict : (γ ^ 2 * ε) / (2 * ρ₀ * L ^ 2) < (γ ^ 2 * Real.pi ^ 2 * ε) / (ρ₀ * L ^ 2) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hpi2 : 1 ≤ Real.pi ^ 2 := one_le_pow₀ hpi
      have h_pos_fac : 0 < γ ^ 2 * ε * (ρ₀ * L ^ 2) := by positivity
      nlinarith
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 (le_of_lt h_rhs_pos) h_sq_lt

/-!
## Étape 7 : Loi Universelle Géométrique des Systèmes Spectraux
- Masse spectrale : M(t) = ∑ k ∈ Finset.range N, (a k t)²
- Invariant spectral pondéré : Q(t) = ∑ k ∈ Finset.range N, μ k * (a k t)²
- Vitesse spectrale : V_spec(t) = ∑ k ∈ Finset.range N, (a' k t)²
- Complexité spectrale effective : Λ_eff(t) = Q(t) / M(t)
-/

/-- Masse spectrale totale (norme L² modale) à l'ordre N. -/
def edp079SpectralMass (N : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, (a k) ^ 2

/-- Invariant spectral pondéré Q = ∑ μ_k a_k². -/
def edp079SpectralInvariant (N : ℕ) (μ a : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, μ k * (a k) ^ 2

/-- Vitesse spectrale V_spec = ∑ (a'_k)² mesurant le déplacement dans l'espace des modes. -/
def edp079SpectralVelocity (N : ℕ) (a' : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, (a' k) ^ 2

/-- Dissipation modale D = ∑ σ_k a_k². -/
def edp079ModalDissipation (N : ℕ) (σ a : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, σ k * (a k) ^ 2

/-- Étape 7a : Loi géométrique vitesse–dissipation :
    Pour tout flot spectral dissipatif a'_k = -σ_k a_k avec 0 ≤ σ_k ≤ σ_max,
    la vitesse spectrale est gouvernée par la dissipation :
    V_spec ≤ σ_max * D. -/
theorem edp079_spectral_velocity_dissipation_law
    {N : ℕ} {σ a a' : ℕ → ℝ} {σ_max : ℝ}
    (h_flow : ∀ k ∈ Finset.range N, a' k = -σ k * a k)
    (hσ_nonneg : ∀ k ∈ Finset.range N, 0 ≤ σ k)
    (hσ_le : ∀ k ∈ Finset.range N, σ k ≤ σ_max) :
    edp079SpectralVelocity N a' ≤ σ_max * edp079ModalDissipation N σ a := by
  unfold edp079SpectralVelocity edp079ModalDissipation
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun k hk => ?_)
  have h1 : (a' k) ^ 2 = σ k * (σ k * (a k) ^ 2) := by
    rw [h_flow k hk]; ring
  rw [h1]
  have h_term_nonneg : 0 ≤ σ k * (a k) ^ 2 :=
    mul_nonneg (hσ_nonneg k hk) (sq_nonneg (a k))
  exact mul_le_mul_of_nonneg_right (hσ_le k hk) h_term_nonneg

/-- Étape 7b : Contraction monotone de l'invariant spectral Q(t) :
    Q' = -2 ∑ μ_k σ_k a_k² ≤ -2 σ_min Q. -/
theorem edp079_spectral_invariant_contraction
    {N : ℕ} {μ σ a : ℕ → ℝ} {σ_min : ℝ}
    (hμ_nonneg : ∀ k ∈ Finset.range N, 0 ≤ μ k)
    (hσ_ge : ∀ k ∈ Finset.range N, σ_min ≤ σ k) :
    -2 * (∑ k ∈ Finset.range N, μ k * σ k * (a k) ^ 2) ≤
      -2 * σ_min * edp079SpectralInvariant N μ a := by
  unfold edp079SpectralInvariant
  have h_sum : σ_min * (∑ k ∈ Finset.range N, μ k * (a k) ^ 2) ≤
      ∑ k ∈ Finset.range N, μ k * σ k * (a k) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun k hk => ?_)
    have h_nonneg : 0 ≤ μ k * (a k) ^ 2 :=
      mul_nonneg (hμ_nonneg k hk) (sq_nonneg (a k))
    calc σ_min * (μ k * (a k) ^ 2)
        ≤ σ k * (μ k * (a k) ^ 2) := mul_le_mul_of_nonneg_right (hσ_ge k hk) h_nonneg
      _ = μ k * σ k * (a k) ^ 2 := by ring
  linarith

/-- Étape 7c : Identité bilinéaire exacte de réduction de complexité spectrale (Chebyshev) :
    Le numérateur de d/dt (Q / M) s'écrit comme une forme quadratique négative sur les paires de modes :
    (∑ a_j²) * (∑ μ_k σ_k a_k²) - (∑ μ_j a_j²) * (∑ σ_k a_k²)
      = (1/2) * ∑_j ∑_k (μ_j - μ_k) * (σ_j - σ_k) * a_j² * a_k² ≥ 0. -/
theorem edp079_spectral_complexity_chebyshev_identity
    (N : ℕ) (μ σ a : ℕ → ℝ) :
    2 * ((∑ j ∈ Finset.range N, (a j) ^ 2) * (∑ k ∈ Finset.range N, μ k * σ k * (a k) ^ 2) -
         (∑ j ∈ Finset.range N, μ j * (a j) ^ 2) * (∑ k ∈ Finset.range N, σ k * (a k) ^ 2)) =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        (μ j - μ k) * (σ j - σ k) * (a j) ^ 2 * (a k) ^ 2 := by
  have h_expand : ∀ j k : ℕ,
      (μ j - μ k) * (σ j - σ k) * (a j) ^ 2 * (a k) ^ 2 =
        (a j) ^ 2 * (μ k * σ k * (a k) ^ 2) +
        (μ j * σ j * (a j) ^ 2) * (a k) ^ 2 -
        (μ j * (a j) ^ 2) * (σ k * (a k) ^ 2) -
        (σ j * (a j) ^ 2) * (μ k * (a k) ^ 2) := by
    intro j k; ring
  simp_rw [h_expand, Finset.sum_sub_distrib, Finset.sum_add_distrib,
           ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- Étape 7d : Principe universel de réduction de complexité spectrale :
    Dès que le spectre dissipatif σ_k est monotone croissant avec le niveau spectral μ_k
    ((μ_j - μ_k)(σ_j - σ_k) ≥ 0), la dérivée temporelle du centroïde spectral Λ_eff = Q / M
    est toujours négative ou nulle :
    d/dt (Q / M) ≤ 0. -/
theorem edp079_spectral_complexity_reduction
    {N : ℕ} {μ σ a : ℕ → ℝ}
    (h_monotone : ∀ j ∈ Finset.range N, ∀ k ∈ Finset.range N,
      0 ≤ (μ j - μ k) * (σ j - σ k)) :
    let M := edp079SpectralMass N a
    let Q := edp079SpectralInvariant N μ a
    let M' := -2 * edp079ModalDissipation N σ a
    let Q' := -2 * (∑ k ∈ Finset.range N, μ k * σ k * (a k) ^ 2)
    (Q' * M - Q * M') / (M ^ 2) ≤ 0 := by
  intro M Q M' Q'
  have h_cheb := edp079_spectral_complexity_chebyshev_identity N μ σ a
  have h_sum_nonneg : 0 ≤ ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
      (μ j - μ k) * (σ j - σ k) * (a j) ^ 2 * (a k) ^ 2 := by
    refine Finset.sum_nonneg (fun j hj => Finset.sum_nonneg (fun k hk => ?_))
    have h1 := h_monotone j hj k hk
    have h2 : 0 ≤ (a j) ^ 2 * (a k) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    calc 0 ≤ ((μ j - μ k) * (σ j - σ k)) * ((a j) ^ 2 * (a k) ^ 2) := mul_nonneg h1 h2
      _ = (μ j - μ k) * (σ j - σ k) * (a j) ^ 2 * (a k) ^ 2 := by ring
  have h_num_nonpos : Q' * M - Q * M' ≤ 0 := by
    dsimp [M, Q, M', Q', edp079SpectralMass, edp079SpectralInvariant, edp079ModalDissipation]
    linarith
  exact div_nonpos_of_nonpos_of_nonneg h_num_nonpos (sq_nonneg M)

/-!
## Étape 8 : Théorème d'Universalité Spectrale
1. Universalité structurelle de la monotonie σ(μ₁) ≤ σ(μ₂) (sous-amorti et sur-amorti)
2. Indice de complexité spectrale sans dimension : C_spec = Q² / (M * R) ∈ [0, 1]
3. Convergence asymptotique vers le niveau spectral minimal admissible : Λ_eff(t) → μ_{k*}
-/

/-- Moment spectral d'ordre 2 : R = ∑ μ_k² a_k². -/
def edp079SpectralSecondMoment (N : ℕ) (μ a : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, (μ k) ^ 2 * (a k) ^ 2

/-- Indice de complexité spectrale sans dimension : C_spec = Q² / (M * R) ∈.
    C_spec = 1 correspond à un mode pur (concentration spectrale maximale),
    C_spec < 1 mesure l'étalement multimodal indépendamment de toute échelle. -/
noncomputable def edp079DimensionlessSpectralComplexity (N : ℕ) (μ a : ℕ → ℝ) : ℝ :=
  let M := edp079SpectralMass N a
  let Q := edp079SpectralInvariant N μ a
  let R := edp079SpectralSecondMoment N μ a
  (Q ^ 2) / (M * R)

/-- Étape 8a : Universalité structurelle de la monotonie spectrale :
    Dans tout système dissipatif où la fonction de dissipation modale D_mod(μ) = γ + ν μ
    est croissante avec ν ≥ 0 (Chaleur, Navier–Stokes, Cahn–Hilliard, Onde amortie, EDP 079),
    le taux spectral σ(μ) est automatiquement croissant dans le régime sous-amorti. -/
theorem edp079_universal_underdamped_spectral_monotonicity
    {ρ₀ ε γ ν k μ₁ μ₂ : ℝ}
    (hρ : 0 < ρ₀) (hν : 0 ≤ ν)
    (hμ : μ₁ ≤ μ₂)
    (hΔ₁ : edp079ModalDiscriminant ρ₀ ε γ ν k μ₁ ≤ 0)
    (hΔ₂ : edp079ModalDiscriminant ρ₀ ε γ ν k μ₂ ≤ 0) :
    edp079SpectralDecayRate ρ₀ ε γ ν k μ₁ ≤ edp079SpectralDecayRate ρ₀ ε γ ν k μ₂ :=
  edp079_spectral_fundamental_mode_bound hρ hν hμ hΔ₁ hΔ₂

/-- Étape 8a' : Universalité structurelle dans le régime sur-amorti purement visco-élastique (γ = 0, k = 0) :
    Même après l'inversion spectrale (Δ > 0, ν² > 4 ρ₀ ε), le taux lent σ(μ) reste
    strictement croissant en μ : μ₁ ≤ μ₂ → σ(μ₁) ≤ σ(μ₂). -/

theorem edp079_dimensionless_spectral_complexity_bounds
    (N : ℕ) (μ a : ℕ → ℝ) :
    0 ≤ edp079DimensionlessSpectralComplexity N μ a ∧
    edp079DimensionlessSpectralComplexity N μ a ≤ 1 := by
  unfold edp079DimensionlessSpectralComplexity
  set M := edp079SpectralMass N a
  set Q := edp079SpectralInvariant N μ a
  set R := edp079SpectralSecondMoment N μ a
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hR_nonneg : 0 ≤ R := Finset.sum_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hMR_nonneg : 0 ≤ M * R := mul_nonneg hM_nonneg hR_nonneg
  refine ⟨div_nonneg (sq_nonneg Q) hMR_nonneg, ?_⟩
  have h_cs : Q ^ 2 ≤ M * R := by
    have h_sum_sq : 0 ≤ ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        (μ j - μ k) ^ 2 * (a j) ^ 2 * (a k) ^ 2 := by
      refine Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun k _ => ?_))
      positivity
    have h_expand : ∀ j k : ℕ,
        (μ j - μ k) ^ 2 * (a j) ^ 2 * (a k) ^ 2 =
          ((μ j) ^ 2 * (a j) ^ 2) * (a k) ^ 2 +
          (a j) ^ 2 * ((μ k) ^ 2 * (a k) ^ 2) -
          2 * (μ j * (a j) ^ 2) * (μ k * (a k) ^ 2) := by
      intro j k; ring
    simp_rw [h_expand, Finset.sum_sub_distrib, Finset.sum_add_distrib,
             ← Finset.mul_sum, ← Finset.sum_mul] at h_sum_sq
    simp_rw [← Finset.mul_sum] at h_sum_sq
    dsimp [M, Q, R, edp079SpectralMass, edp079SpectralInvariant, edp079SpectralSecondMoment] at h_sum_sq ⊢
    linarith
  rcases eq_or_lt_of_le hMR_nonneg with h0 | hpos
  · dsimp only; rw [← h0, div_zero]; exact zero_le_one
  · dsimp only; exact (div_le_one hpos).mpr h_cs

/-- Étape 8c : Théorème Universel d'Attracteur Spectral Minimal :
    Si k* < N est le mode fondamental actif initialement (a_{k*} ≠ 0, et ∀ k < k*, a_k = 0),
    et que pour tout k > k*, μ_{k*} ≤ μ_k et σ_{k*} + δ_gap ≤ σ_k (avec δ_gap > 0),
    alors sous l'évolution modale a_k(t) = a_k(0) exp(-σ_k t), le centroïde spectral
    Λ_eff(t) = Q(t) / M(t) converge exponentiellement vers le niveau minimal admissible μ_{k*} :
    0 ≤ Λ_eff(t) - μ_{k*} ≤ C_0 * exp(-2 * δ_gap * t). -/
theorem edp079_universal_spectral_attractor_convergence
    {N k_star : ℕ} {μ σ a₀ : ℕ → ℝ} {δ_gap t : ℝ}
    (hk_star : k_star ∈ Finset.range N)
    (ht : 0 ≤ t) (_hgap : 0 < δ_gap)
    (ha_star_ne : a₀ k_star ≠ 0)
    (ha_below_zero : ∀ k ∈ Finset.range N, k < k_star → a₀ k = 0)
    (hμ_min : ∀ k ∈ Finset.range N, k_star ≤ k → μ k_star ≤ μ k)
    (hσ_gap : ∀ k ∈ Finset.range N, k_star < k → σ k_star + δ_gap ≤ σ k) :
    let a_t : ℕ → ℝ := fun k => a₀ k * Real.exp (-σ k * t)
    let M_t := edp079SpectralMass N a_t
    let Q_t := edp079SpectralInvariant N μ a_t
    let C₀ := (∑ k ∈ Finset.range N, (μ k - μ k_star) * (a₀ k) ^ 2) / ((a₀ k_star) ^ 2)
    0 ≤ Q_t / M_t - μ k_star ∧
    Q_t / M_t - μ k_star ≤ C₀ * Real.exp (-2 * δ_gap * t) := by
  intro a_t M_t Q_t C₀
  have ha_star_sq_pos : 0 < (a₀ k_star) ^ 2 := sq_pos_of_ne_zero ha_star_ne
  have hat_star_sq_pos : 0 < (a_t k_star) ^ 2 := by
    dsimp [a_t]; positivity
  have hM_ge_star : (a_t k_star) ^ 2 ≤ M_t := by
    dsimp [M_t, edp079SpectralMass]
    exact Finset.single_le_sum (fun k _ => sq_nonneg (a_t k)) hk_star
  have hM_pos : 0 < M_t := lt_of_lt_of_le hat_star_sq_pos hM_ge_star
  -- Identité exacte : Q_t - μ_{k*} M_t = ∑ (μ_k - μ_{k*}) a_t(k)²
  have h_num_eq : Q_t - μ k_star * M_t =
      ∑ k ∈ Finset.range N, (μ k - μ k_star) * (a_t k) ^ 2 := by
    dsimp [Q_t, M_t, edp079SpectralInvariant, edp079SpectralMass]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k _ => by ring)
  have h_num_nonneg : 0 ≤ Q_t - μ k_star * M_t := by
    rw [h_num_eq]
    refine Finset.sum_nonneg (fun k hk => ?_)
    rcases lt_or_ge k k_star with hlt | hge
    · have h0 : a_t k = 0 := by dsimp [a_t]; rw [ha_below_zero k hk hlt, zero_mul]
      rw [h0]; norm_num
    · have h1 : 0 ≤ μ k - μ k_star := sub_nonneg.mpr (hμ_min k hk hge)
      exact mul_nonneg h1 (sq_nonneg (a_t k))
  have h_quot_eq : Q_t / M_t - μ k_star = (Q_t - μ k_star * M_t) / M_t := by
    field_simp [ne_of_gt hM_pos]
  refine ⟨?_, ?_⟩
  · rw [h_quot_eq]
    exact div_nonneg h_num_nonneg (le_of_lt hM_pos)
  · -- Borne exponentielle terme à terme :
    -- (μ_k - μ_{k*}) a_t(k)² ≤ (μ_k - μ_{k*}) a₀(k)² * exp(-2 (σ_{k*} + δ_gap) t)
    have h_num_le : Q_t - μ k_star * M_t ≤
        (∑ k ∈ Finset.range N, (μ k - μ k_star) * (a₀ k) ^ 2) *
          Real.exp (-2 * (σ k_star + δ_gap) * t) := by
      rw [h_num_eq, Finset.sum_mul]
      refine Finset.sum_le_sum (fun k hk => ?_)
      rcases lt_trichotomy k k_star with hlt | heq | hgt
      · have h0 : a₀ k = 0 := ha_below_zero k hk hlt
        dsimp [a_t]; rw [h0]; norm_num
      · subst heq
        norm_num
      · have hμ_diff : 0 ≤ μ k - μ k_star := sub_nonneg.mpr (hμ_min k hk (le_of_lt hgt))
        have h_exp_le : (a_t k) ^ 2 ≤ (a₀ k) ^ 2 * Real.exp (-2 * (σ k_star + δ_gap) * t) := by
          dsimp [a_t]
          have h_sq : (a₀ k * Real.exp (-σ k * t)) ^ 2 = (a₀ k) ^ 2 * Real.exp (-2 * σ k * t) := by
            rw [mul_pow, ← Real.exp_nat_mul]
            ring_nf
          rw [h_sq]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
          have hσ_le : σ k_star + δ_gap ≤ σ k := hσ_gap k hk hgt
          nlinarith
        calc (μ k - μ k_star) * (a_t k) ^ 2
            ≤ (μ k - μ k_star) * ((a₀ k) ^ 2 * Real.exp (-2 * (σ k_star + δ_gap) * t)) :=
              mul_le_mul_of_nonneg_left h_exp_le hμ_diff
          _ = (μ k - μ k_star) * (a₀ k) ^ 2 * Real.exp (-2 * (σ k_star + δ_gap) * t) := by ring
    have h_star_sq_eq : (a_t k_star) ^ 2 = (a₀ k_star) ^ 2 * Real.exp (-2 * σ k_star * t) := by
      dsimp [a_t]
      rw [mul_pow, ← Real.exp_nat_mul]
      ring_nf
    rw [h_quot_eq]
    calc (Q_t - μ k_star * M_t) / M_t
        ≤ ((∑ k ∈ Finset.range N, (μ k - μ k_star) * (a₀ k) ^ 2) *
            Real.exp (-2 * (σ k_star + δ_gap) * t)) / ((a_t k_star) ^ 2) :=
       div_le_div₀ (le_trans h_num_nonneg h_num_le) h_num_le hat_star_sq_pos hM_ge_star
      _ = C₀ * Real.exp (-2 * δ_gap * t) := by
          dsimp [C₀]
          rw [h_star_sq_eq]
          have h_exp_split : Real.exp (-2 * (σ k_star + δ_gap) * t) =
              Real.exp (-2 * σ k_star * t) * Real.exp (-2 * δ_gap * t) := by
            rw [← Real.exp_add]; ring_nf
          rw [h_exp_split]
          field_simp [ne_of_gt ha_star_sq_pos, Real.exp_ne_zero _]

/-!
## Étape 9 : Universal Spectral Monotonicity Theorem
Preuve que la monotonie (μ_j - μ_k)(σ_j - σ_k) ≥ 0 est une propriété structurelle
automatiquement satisfaite par :
1. Toute classe d'opérateurs dissipatifs polynomiaux coercitifs σ(μ) = ∑_{r=0}^m d_r μ^r (d_r ≥ 0)
   (Chaleur, Cahn–Hilliard, Navier–Stokes linéarisé, diffusion d'ordre supérieur) ;
2. Toute dynamique visco-élastique amortie (Onde amortie, EDP 079) ;
3. Corollaire inconditionnel : réduction automatique de complexité spectrale d/dt (Q / M) ≤ 0.
-/

/-- Symbole dissipatif polynomial coercitif d'ordre m : D(μ) = ∑_{r ∈ range (m+1)} d_r μ^r. -/
def edp079CoerciveDissipativeSymbol (m : ℕ) (d : ℕ → ℝ) (μ : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (m + 1), d r * μ ^ r

/-- Étape 9a : Universal Spectral Monotonicity Theorem (Classe Parabolique / Gradient) :
    Pour tout opérateur dissipatif dont le symbole σ(μ) = ∑_{r=0}^m d_r μ^r a des coefficients
    de dissipation positifs ou nuls (d_r ≥ 0), la monotonie spectrale
    0 ≤ (μ_j - μ_k) * (σ(μ_j) - σ(μ_k)) est automatiquement satisfaite pour tous μ_j, μ_k ≥ 0. -/
theorem edp079_universal_parabolic_spectral_monotonicity
    {m : ℕ} {d : ℕ → ℝ} {μ₁ μ₂ : ℝ}
    (hd_nonneg : ∀ r ∈ Finset.range (m + 1), 0 ≤ d r)
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) :
    0 ≤ (μ₁ - μ₂) *
      (edp079CoerciveDissipativeSymbol m d μ₁ - edp079CoerciveDissipativeSymbol m d μ₂) := by
  have h_mono : ∀ x y : ℝ, 0 ≤ x → x ≤ y →
      edp079CoerciveDissipativeSymbol m d x ≤ edp079CoerciveDissipativeSymbol m d y := by
    intro x y hx hxy
    unfold edp079CoerciveDissipativeSymbol
    refine Finset.sum_le_sum (fun r hr => ?_)
    have hpow : x ^ r ≤ y ^ r := pow_le_pow_left₀ hx hxy r
    exact mul_le_mul_of_nonneg_left hpow (hd_nonneg r hr)
  rcases le_total μ₁ μ₂ with hle | hge
  · have h1 : μ₁ - μ₂ ≤ 0 := sub_nonpos.mpr hle
    have h2 : edp079CoerciveDissipativeSymbol m d μ₁ - edp079CoerciveDissipativeSymbol m d μ₂ ≤ 0 :=
      sub_nonpos.mpr (h_mono μ₁ μ₂ hμ₁ hle)
    exact mul_nonneg_of_nonpos_of_nonpos h1 h2
  · have h1 : 0 ≤ μ₁ - μ₂ := sub_nonneg.mpr hge
    have h2 : 0 ≤ edp079CoerciveDissipativeSymbol m d μ₁ - edp079CoerciveDissipativeSymbol m d μ₂ :=
      sub_nonneg.mpr (h_mono μ₂ μ₁ hμ₂ hge)
    exact mul_nonneg h1 h2

/-- Étape 9b : Universal Spectral Monotonicity Theorem (Classe Hyperbolique Amortie / EDP 079) :
    Pour tout système inertiel-dissipatif sous-amorti (γ ≥ 0, ν ≥ 0, ρ₀ > 0),
    la bilinéarité (μ_j - μ_k) * (σ(μ_j) - σ(μ_k)) ≥ 0 est automatiquement satisfaite. -/
theorem edp079_universal_hyperbolic_underdamped_monotonicity
    {ρ₀ ε γ ν k μ₁ μ₂ : ℝ}
    (hρ : 0 < ρ₀) (hν : 0 ≤ ν)
    (hΔ₁ : edp079ModalDiscriminant ρ₀ ε γ ν k μ₁ ≤ 0)
    (hΔ₂ : edp079ModalDiscriminant ρ₀ ε γ ν k μ₂ ≤ 0) :
    0 ≤ (μ₁ - μ₂) *
      (edp079SpectralDecayRate ρ₀ ε γ ν k μ₁ - edp079SpectralDecayRate ρ₀ ε γ ν k μ₂) := by
  rcases le_total μ₁ μ₂ with hle | hge
  · have h1 : μ₁ - μ₂ ≤ 0 := sub_nonpos.mpr hle
    have h2 : edp079SpectralDecayRate ρ₀ ε γ ν k μ₁ -
        edp079SpectralDecayRate ρ₀ ε γ ν k μ₂ ≤ 0 :=
      sub_nonpos.mpr (edp079_spectral_fundamental_mode_bound hρ hν hle hΔ₁ hΔ₂)
    exact mul_nonneg_of_nonpos_of_nonpos h1 h2
  · have h1 : 0 ≤ μ₁ - μ₂ := sub_nonneg.mpr hge
    have h2 : 0 ≤ edp079SpectralDecayRate ρ₀ ε γ ν k μ₁ -
        edp079SpectralDecayRate ρ₀ ε γ ν k μ₂ :=
      sub_nonneg.mpr (edp079_spectral_fundamental_mode_bound hρ hν hge hΔ₂ hΔ₁)
    exact mul_nonneg h1 h2

/-- Étape 9c : Théorème Inconditionnel d'Universalité Spectrale :
    Tout système dissipatif généré par un opérateur elliptique coercif σ(μ) = ∑_{r=0}^m d_r μ^r
    (d_r ≥ 0) sur un spectre positif μ_k ≥ 0 évolue automatiquement par réduction monotone
    de sa complexité spectrale : d/dt (Q / M) ≤ 0, sans aucune hypothèse ad hoc de monotonie. -/
theorem edp079_unconditional_spectral_complexity_reduction
    {N m : ℕ} {d μ a : ℕ → ℝ}
    (hd_nonneg : ∀ r ∈ Finset.range (m + 1), 0 ≤ d r)
    (hμ_nonneg : ∀ k ∈ Finset.range N, 0 ≤ μ k) :
    let σ : ℕ → ℝ := fun k => edp079CoerciveDissipativeSymbol m d (μ k)
    let M := edp079SpectralMass N a
    let Q := edp079SpectralInvariant N μ a
    let M' := -2 * edp079ModalDissipation N σ a
    let Q' := -2 * (∑ k ∈ Finset.range N, μ k * σ k * (a k) ^ 2)
    (Q' * M - Q * M') / (M ^ 2) ≤ 0 := by
  intro σ
  refine edp079_spectral_complexity_reduction (fun j hj k hk => ?_)
  exact edp079_universal_parabolic_spectral_monotonicity hd_nonneg (hμ_nonneg j hj) (hμ_nonneg k hk)

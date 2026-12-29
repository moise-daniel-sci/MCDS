module

public import MCDS.EDP079SingleModeVirialP10

@[expose] public section

open MeasureTheory

namespace EDP079

/-- A zero anywhere in the unit interval yields the unit-constant L²
Poincare inequality, without requiring an endpoint trace. -/
theorem edp079_interior_zero_poincare
    (f f' : ℝ → ℝ) (hf' : Continuous f')
    (hderiv : ∀ x, HasDerivAt f (f' x) x)
    (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) (hzero : f z = 0) :
    (∫ x in (0 : ℝ)..1, (f x) ^ 2) ≤ ∫ x in (0 : ℝ)..1, (f' x) ^ 2 := by
  let E : ℝ := ∫ x in (0 : ℝ)..1, (f' x) ^ 2
  have hE : 0 ≤ E := intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hderiv x).continuousAt
  have hglobal : IntervalIntegrable (fun x => (f' x) ^ 2) volume 0 1 :=
    (hf'.pow 2).intervalIntegrable 0 1
  have hsegment (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      |f b - f a| ≤ Real.sqrt E := by
    have hsub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := by
      intro x hx
      exact ⟨le_trans ha hx.1, le_trans hx.2 hb⟩
    have hlocal :
        (∫ x in a..b, (f' x) ^ 2) ≤ E := by
      exact intervalIntegral.integral_mono_interval ha hab hb
        (Filter.Eventually.of_forall fun x => sq_nonneg (f' x)) hglobal
    have hlocalpos : 0 ≤ ∫ x in a..b, (f' x) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)
    have hprod : (b - a) * (∫ x in a..b, (f' x) ^ 2) ≤ E := by
      nlinarith
    have hcs := edp079_intervalIntegral_abs_le_sqrt_integral_sq f' hab
      (hf'.continuousOn.mono hsub)
    have hftc : (∫ x in a..b, f' x) = f b - f a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
        (hf.continuousOn.mono hsub) (fun x _ => hderiv x)
        (hf'.intervalIntegrable a b)
    rw [hftc] at hcs
    exact hcs.trans (Real.sqrt_le_sqrt hprod)
  have hpoint (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : |f x| ≤ Real.sqrt E := by
    by_cases hxz : x ≤ z
    · have h := hsegment x z hx.1 hxz hz.2
      simpa [hzero] using h
    · have h := hsegment z x hz.1 (le_of_not_ge hxz) hx.2
      simpa [hzero] using h
  have hsquare (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : (f x) ^ 2 ≤ E := by
    have h := pow_le_pow_left₀ (abs_nonneg (f x)) (hpoint x hx) 2
    simpa [sq_abs, Real.sq_sqrt hE] using h
  have h : (∫ x in (0 : ℝ)..1, (f x) ^ 2) ≤ ∫ _ in (0 : ℝ)..1, E :=
    intervalIntegral.integral_mono_on (by norm_num)
      ((hf.pow 2).intervalIntegrable 0 1) intervalIntegrable_const hsquare
  simpa [E] using h

/-- Every real smooth clamped profile has an interior zero of its third
derivative. This supplies the trace needed for a third-derivative Poincare
estimate without imposing a false boundary condition on that derivative. -/
theorem edp079_clamped_third_derivative_has_zero
    (u ux uxx uxxx : ℝ → ℝ)
    (h₁ : ∀ x, HasDerivAt u (ux x) x)
    (h₂ : ∀ x, HasDerivAt ux (uxx x) x)
    (h₃ : ∀ x, HasDerivAt uxx (uxxx x) x)
    (hu₀ : u 0 = 0) (hu₁ : u 1 = 0)
    (hx₀ : ux 0 = 0) (hx₁ : ux 1 = 0) :
    ∃ z ∈ Set.Ioo (0 : ℝ) 1, uxxx z = 0 := by
  have hu : Continuous u := continuous_iff_continuousAt.mpr fun x => (h₁ x).continuousAt
  have hx : Continuous ux := continuous_iff_continuousAt.mpr fun x => (h₂ x).continuousAt
  have hxx : Continuous uxx := continuous_iff_continuousAt.mpr fun x => (h₃ x).continuousAt
  obtain ⟨m, hm, hmzero⟩ := exists_hasDerivAt_eq_zero (by norm_num : (0 : ℝ) < 1)
    hu.continuousOn (hu₀.trans hu₁.symm) (fun x _ => h₁ x)
  obtain ⟨a, ha, hazero⟩ := exists_hasDerivAt_eq_zero hm.1
    hx.continuousOn (hx₀.trans hmzero.symm) (fun x _ => h₂ x)
  obtain ⟨b, hb, hbzero⟩ := exists_hasDerivAt_eq_zero hm.2
    hx.continuousOn (hmzero.trans hx₁.symm) (fun x _ => h₂ x)
  obtain ⟨z, hz, hzero⟩ := exists_hasDerivAt_eq_zero (lt_trans ha.2 hb.1)
    hxx.continuousOn (hazero.trans hbzero.symm) (fun x _ => h₃ x)
  exact ⟨z, ⟨lt_trans ha.1 hz.1, lt_trans hz.2 hb.2⟩, hzero⟩

/-- Smooth clamped functions satisfy the derivative estimate needed for
fourth-order graph-norm absorption. -/
theorem edp079_clamped_third_le_fourth
    (u ux uxx uxxx uxxxx : ℝ → ℝ)
    (h₁ : ∀ x, HasDerivAt u (ux x) x)
    (h₂ : ∀ x, HasDerivAt ux (uxx x) x)
    (h₃ : ∀ x, HasDerivAt uxx (uxxx x) x)
    (h₄ : ∀ x, HasDerivAt uxxx (uxxxx x) x)
    (hcont : Continuous uxxxx)
    (hu₀ : u 0 = 0) (hu₁ : u 1 = 0)
    (hx₀ : ux 0 = 0) (hx₁ : ux 1 = 0) :
    (∫ x in (0 : ℝ)..1, (uxxx x) ^ 2) ≤
      ∫ x in (0 : ℝ)..1, (uxxxx x) ^ 2 := by
  obtain ⟨z, hz, hzero⟩ :=
    edp079_clamped_third_derivative_has_zero u ux uxx uxxx h₁ h₂ h₃ hu₀ hu₁ hx₀ hx₁
  exact edp079_interior_zero_poincare uxxx uxxxx hcont h₄ z ⟨hz.1.le, hz.2.le⟩ hzero

/-- The squared H4 graph norm is controlled by curvature and the fourth
derivative for smooth clamped real profiles on the unit interval. -/
theorem edp079_clamped_h4_graph_bound
    (u ux uxx uxxx uxxxx : ℝ → ℝ)
    (h₁ : ∀ x, HasDerivAt u (ux x) x)
    (h₂ : ∀ x, HasDerivAt ux (uxx x) x)
    (h₃ : ∀ x, HasDerivAt uxx (uxxx x) x)
    (h₄ : ∀ x, HasDerivAt uxxx (uxxxx x) x)
    (hcont : Continuous uxxxx)
    (hu₀ : u 0 = 0) (hu₁ : u 1 = 0)
    (hx₀ : ux 0 = 0) (hx₁ : ux 1 = 0) :
    (∫ x in (0 : ℝ)..1, (u x) ^ 2) +
      (∫ x in (0 : ℝ)..1, (ux x) ^ 2) +
      (∫ x in (0 : ℝ)..1, (uxx x) ^ 2) +
      (∫ x in (0 : ℝ)..1, (uxxx x) ^ 2) +
      (∫ x in (0 : ℝ)..1, (uxxxx x) ^ 2) ≤
      3 * (∫ x in (0 : ℝ)..1, (uxx x) ^ 2) +
      2 * (∫ x in (0 : ℝ)..1, (uxxxx x) ^ 2) := by
  have hux : Continuous ux := continuous_iff_continuousAt.mpr fun x => (h₂ x).continuousAt
  have huxx : Continuous uxx := continuous_iff_continuousAt.mpr fun x => (h₃ x).continuousAt
  have h₀ := edp079_interior_zero_poincare u ux hux h₁ 0 (by norm_num) hu₀
  have hx := edp079_interior_zero_poincare ux uxx huxx h₂ 0 (by norm_num) hx₀
  have hxxx := edp079_clamped_third_le_fourth u ux uxx uxxx uxxxx
    h₁ h₂ h₃ h₄ hcont hu₀ hu₁ hx₀ hx₁
  linarith

#print axioms edp079_interior_zero_poincare
#print axioms edp079_clamped_third_derivative_has_zero
#print axioms edp079_clamped_third_le_fourth
#print axioms edp079_clamped_h4_graph_bound

end EDP079

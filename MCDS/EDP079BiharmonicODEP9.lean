module

public import MCDS.EDP079ConcreteBiharmonicP9
public import Mathlib.Analysis.ODE.Gronwall

@[expose] public section

open Set Real
namespace EDP079

/-- Uniqueness for the fourth-order linear equation with vanishing initial data. -/
theorem edp079P9_fourth_order_zero {L a : ℝ}
    {u u₁ u₂ u₃ : ℝ → ℝ}
    (h₀ : ∀ x ∈ Set.Icc 0 L, HasDerivAt u (u₁ x) x)
    (h₁ : ∀ x ∈ Set.Icc 0 L, HasDerivAt u₁ (u₂ x) x)
    (h₂ : ∀ x ∈ Set.Icc 0 L, HasDerivAt u₂ (u₃ x) x)
    (h₃ : ∀ x ∈ Set.Icc 0 L, HasDerivAt u₃ (a * u x) x)
    (hu : u 0 = 0) (hu₁ : u₁ 0 = 0) (hu₂ : u₂ 0 = 0) (hu₃ : u₃ 0 = 0) :
    ∀ x ∈ Set.Icc 0 L, u x = 0 ∧ u₁ x = 0 ∧ u₂ x = 0 ∧ u₃ x = 0 := by
  let e : ℝ → ℝ := fun x => (u x)^2 + (u₁ x)^2 + (u₂ x)^2 + (u₃ x)^2
  let e' : ℝ → ℝ := fun x =>
    2 * (u x * u₁ x + u₁ x * u₂ x + u₂ x * u₃ x + a * u₃ x * u x)
  have hederiv (x : ℝ) (hx : x ∈ Set.Icc 0 L) :
      HasDerivAt e (e' x) x := by
    have hd := (((h₀ x hx).pow 2).add ((h₁ x hx).pow 2)).add
      (((h₂ x hx).pow 2).add ((h₃ x hx).pow 2))
    convert hd using 1
    · funext t
      dsimp [e]
      ring
    · dsimp [e']
      ring
  have hecont : ContinuousOn e (Set.Icc 0 L) :=
    fun x hx => (hederiv x hx).continuousAt.continuousWithinAt
  have hezero : e 0 = 0 := by simp [e, hu, hu₁, hu₂, hu₃]
  have hbound (x : ℝ) (_hx : x ∈ Set.Ico 0 L) :
      ‖e' x‖ ≤ (2 + |a|) * ‖e x‖ := by
    have hepos : 0 ≤ e x := by dsimp [e]; positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hepos]
    apply abs_le.mpr
    have hcross : |2 * u₃ x * u x| ≤ (u x)^2 + (u₃ x)^2 := by
      apply abs_le.mpr
      constructor <;> nlinarith [sq_nonneg (u x - u₃ x), sq_nonneg (u x + u₃ x)]
    have hcrossa : |a * (2 * u₃ x * u x)| ≤ |a| * ((u x)^2 + (u₃ x)^2) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hcross (abs_nonneg a)
    have hcrossbound := abs_le.mp hcrossa
    have hnonneg : 0 ≤ |a| * ((u₁ x)^2 + (u₂ x)^2) := by positivity
    dsimp [e, e']
    constructor <;> nlinarith [sq_nonneg (u x - u₁ x), sq_nonneg (u x + u₁ x),
      sq_nonneg (u₁ x - u₂ x), sq_nonneg (u₁ x + u₂ x),
      sq_nonneg (u₂ x - u₃ x), sq_nonneg (u₂ x + u₃ x),
      sq_nonneg (u x), sq_nonneg (u₁ x), sq_nonneg (u₂ x), sq_nonneg (u₃ x),
      hcrossbound.1, hcrossbound.2]
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hecont
    (fun x hx => (hederiv x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt)
    hezero hbound
  intro x hx
  have he := hzero x hx
  dsimp [e] at he
  have hsquares : (u x)^2 = 0 ∧ (u₁ x)^2 = 0 ∧ (u₂ x)^2 = 0 ∧ (u₃ x)^2 = 0 := by
    repeat' constructor
    all_goals nlinarith [sq_nonneg (u x), sq_nonneg (u₁ x), sq_nonneg (u₂ x), sq_nonneg (u₃ x)]
  exact ⟨sq_eq_zero_iff.mp hsquares.1, sq_eq_zero_iff.mp hsquares.2.1,
    sq_eq_zero_iff.mp hsquares.2.2.1, sq_eq_zero_iff.mp hsquares.2.2.2⟩

/-- Every classical solution clamped at the left endpoint is a combination of
    the two standard left-clamped profiles. -/
theorem edp079P9_fourth_order_representation {L β : ℝ} (hβ : 0 < β)
    {u u₁ u₂ u₃ : ℝ → ℝ}
    (h₀ : ∀ x ∈ Set.Icc 0 L, HasDerivAt u (u₁ x) x)
    (h₁ : ∀ x ∈ Set.Icc 0 L, HasDerivAt u₁ (u₂ x) x)
    (h₂ : ∀ x ∈ Set.Icc 0 L, HasDerivAt u₂ (u₃ x) x)
    (h₃ : ∀ x ∈ Set.Icc 0 L, HasDerivAt u₃ (β^4 * u x) x)
    (hu : u 0 = 0) (hu₁ : u₁ 0 = 0) :
    ∃ A B : ℝ, ∀ x ∈ Set.Icc 0 L,
      u x = A * (Real.cosh (β * x) - Real.cos (β * x)) +
        B * (Real.sinh (β * x) - Real.sin (β * x)) ∧
      u₁ x = β * (A * (Real.sinh (β * x) + Real.sin (β * x)) +
        B * (Real.cosh (β * x) - Real.cos (β * x))) := by
  let A : ℝ := u₂ 0 / (2 * β^2)
  let B : ℝ := u₃ 0 / (2 * β^3)
  let p : ℝ → ℝ := fun x => A * (Real.cosh (β*x) - Real.cos (β*x)) +
    B * (Real.sinh (β*x) - Real.sin (β*x))
  let p₁ : ℝ → ℝ := fun x => β * (A * (Real.sinh (β*x) + Real.sin (β*x)) +
    B * (Real.cosh (β*x) - Real.cos (β*x)))
  let p₂ : ℝ → ℝ := fun x => β^2 * (A * (Real.cosh (β*x) + Real.cos (β*x)) +
    B * (Real.sinh (β*x) + Real.sin (β*x)))
  let p₃ : ℝ → ℝ := fun x => β^3 * (A * (Real.sinh (β*x) - Real.sin (β*x)) +
    B * (Real.cosh (β*x) + Real.cos (β*x)))
  have hp₀ (x : ℝ) : HasDerivAt p (p₁ x) x := by
    have h := (hasDerivAt_id x).const_mul β
    have hd := (h.cosh.sub h.cos).const_mul A |>.add ((h.sinh.sub h.sin).const_mul B)
    convert hd using 1
    · funext t
      rfl
    · dsimp [p₁]
      ring
  have hp₁ (x : ℝ) : HasDerivAt p₁ (p₂ x) x := by
    have h := (hasDerivAt_id x).const_mul β
    have hd := ((h.sinh.add h.sin).const_mul A |>.add
      ((h.cosh.sub h.cos).const_mul B)).const_mul β
    convert hd using 1
    · rfl
    · dsimp [p₂]
      ring
  have hp₂ (x : ℝ) : HasDerivAt p₂ (p₃ x) x := by
    have h := (hasDerivAt_id x).const_mul β
    have hd := ((h.cosh.add h.cos).const_mul A |>.add
      ((h.sinh.add h.sin).const_mul B)).const_mul (β^2)
    convert hd using 1
    · rfl
    · dsimp [p₃]
      ring
  have hp₃ (x : ℝ) : HasDerivAt p₃ (β^4 * p x) x := by
    have h := (hasDerivAt_id x).const_mul β
    have hd := ((h.sinh.sub h.sin).const_mul A |>.add
      ((h.cosh.add h.cos).const_mul B)).const_mul (β^3)
    convert hd using 1
    · rfl
    · dsimp [p]
      ring
  have hp0 : p 0 = 0 := by simp [p]
  have hp10 : p₁ 0 = 0 := by simp [p₁]
  have hp20 : p₂ 0 = u₂ 0 := by
    dsimp [p₂, A]
    simp only [mul_zero, Real.cosh_zero, Real.cos_zero, Real.sinh_zero, Real.sin_zero]
    field_simp
    ring
  have hp30 : p₃ 0 = u₃ 0 := by
    dsimp [p₃, B]
    simp only [mul_zero, Real.cosh_zero, Real.cos_zero, Real.sinh_zero, Real.sin_zero]
    field_simp
    ring
  have hw : ∀ x ∈ Set.Icc 0 L,
      (u - p) x = 0 ∧ (u₁ - p₁) x = 0 ∧
        (u₂ - p₂) x = 0 ∧ (u₃ - p₃) x = 0 := by
    apply edp079P9_fourth_order_zero (a := β^4)
      (u₁ := u₁ - p₁) (u₂ := u₂ - p₂) (u₃ := u₃ - p₃)
    · intro x hx; exact (h₀ x hx).sub (hp₀ x)
    · intro x hx; exact (h₁ x hx).sub (hp₁ x)
    · intro x hx; exact (h₂ x hx).sub (hp₂ x)
    · intro x hx
      have hd := (h₃ x hx).sub (hp₃ x)
      convert hd using 1
      simp only [Pi.sub_apply]
      ring
    · simp [hu, hp0]
    · simp [hu₁, hp10]
    · simp [hp20]
    · simp [hp30]
  refine ⟨A, B, fun x hx => ⟨?_, ?_⟩⟩
  · have := (hw x hx).1
    simpa [p, sub_eq_zero] using this
  · have := (hw x hx).2.1
    simpa [p₁, sub_eq_zero] using this

/-- Every nonzero classical clamped solution with positive wavenumber is a
    scalar multiple of one of the enumerated biharmonic modes. -/
theorem edp079P9_classical_clamped_classification {L β : ℝ} (hL : 0 < L) (hβ : 0 < β)
    {u u₁ u₂ u₃ : ℝ → ℝ}
    (h₀ : ∀ x ∈ Set.Icc 0 L, HasDerivAt u (u₁ x) x)
    (h₁ : ∀ x ∈ Set.Icc 0 L, HasDerivAt u₁ (u₂ x) x)
    (h₂ : ∀ x ∈ Set.Icc 0 L, HasDerivAt u₂ (u₃ x) x)
    (h₃ : ∀ x ∈ Set.Icc 0 L, HasDerivAt u₃ (β^4 * u x) x)
    (hu0 : u 0 = 0) (hu₁0 : u₁ 0 = 0) (huL : u L = 0) (hu₁L : u₁ L = 0)
    (hnonzero : ∃ x ∈ Set.Icc 0 L, u x ≠ 0) :
    ∃ k : ℕ, ∃ A : ℝ, β = clampedBeta L k ∧
      ∀ x ∈ Set.Icc 0 L, u x = A * clampedRawPhi L k x := by
  obtain ⟨A, B, hrepr⟩ :=
    edp079P9_fourth_order_representation hβ h₀ h₁ h₂ h₃ hu0 hu₁0
  have hab : A ≠ 0 ∨ B ≠ 0 := by
    by_contra hn
    push Not at hn
    obtain ⟨x, hx, hux⟩ := hnonzero
    have h := (hrepr x hx).1
    rw [hn.1, hn.2] at h
    simp at h
    exact hux h
  have hvalue : A * (Real.cosh (β * L) - Real.cos (β * L)) +
      B * (Real.sinh (β * L) - Real.sin (β * L)) = 0 := by
    simpa [huL] using (hrepr L ⟨hL.le, le_rfl⟩).1.symm
  have hslope : A * (Real.sinh (β * L) + Real.sin (β * L)) +
      B * (Real.cosh (β * L) - Real.cos (β * L)) = 0 := by
    have h := (hrepr L ⟨hL.le, le_rfl⟩).2
    rw [hu₁L] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hβ.ne'
  obtain ⟨k, hk, hB⟩ :=
    clamped_boundary_coefficients_classification (mul_pos hβ hL) hab hvalue hslope
  have hbeta : β = clampedBeta L k := by
    dsimp [clampedBeta]
    rw [← hk, mul_div_cancel_right₀ _ hL.ne']
  refine ⟨k, A, hbeta, ?_⟩
  intro x hx
  have hr := (hrepr x hx).1
  rw [hB, hbeta] at hr
  dsimp [clampedRawPhi]
  rw [hr]
  ring

#print axioms edp079P9_fourth_order_zero
#print axioms edp079P9_fourth_order_representation
#print axioms edp079P9_classical_clamped_classification

end EDP079

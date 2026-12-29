module

public import MCDS.EDP079EffectiveLinearizationP10
public import MCDS.EDP079BiharmonicModesP9
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.ODE.Gronwall

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace EDP079

/-- Coefficients of the linearized bending–induration weak form. -/
def edp079AcousticA (c w : ℝ) : ℝ := c * w ^ 2
def edp079AcousticB (c p w : ℝ) : ℝ := 2 * c * p * w
def edp079AcousticD (ε c p : ℝ) : ℝ := ε + c * p ^ 2

/-- The weak form is expressed by the three background-dependent flux
coefficients, with the mixed terms retained. -/
theorem edp079_acoustic_weak_flux
    (ε c : ℝ) (ux uxx hx hxx phix phixx : ℝ → ℝ) (x : ℝ) :
    ε * hxx x * phixx x +
        edp079IndurationTangentDensity c ux uxx hx hxx phix phixx x =
      (edp079AcousticA c (uxx x) * hx x +
        edp079AcousticB c (ux x) (uxx x) * hxx x) * phix x +
      (edp079AcousticB c (ux x) (uxx x) * hx x +
        edp079AcousticD ε c (ux x) * hxx x) * phixx x := by
  simp only [edp079AcousticA, edp079AcousticB, edp079AcousticD,
    edp079IndurationTangentDensity]
  ring

/-- Integration by parts identifies the two weak spatial fluxes with the
strong spatial operator against a smooth clamped test. -/
theorem edp079_acoustic_weak_strong_flux
    (L : ℝ) (F F₁ G G₁ G₂ φ φ₁ φ₂ : ℝ → ℝ)
    (hF : ∀ x, HasDerivAt F (F₁ x) x)
    (hG : ∀ x, HasDerivAt G (G₁ x) x)
    (hG₁ : ∀ x, HasDerivAt G₁ (G₂ x) x)
    (hφ : ∀ x, HasDerivAt φ (φ₁ x) x)
    (hφ₁ : ∀ x, HasDerivAt φ₁ (φ₂ x) x)
    (hF₁ : Continuous F₁) (hG₂ : Continuous G₂) (hφ₂ : Continuous φ₂)
    (hφ0 : φ 0 = 0) (hφL : φ L = 0)
    (hφ₁0 : φ₁ 0 = 0) (hφ₁L : φ₁ L = 0) :
    (∫ x in (0 : ℝ)..L, F x * φ₁ x + G x * φ₂ x) =
      ∫ x in (0 : ℝ)..L, φ x * (-F₁ x + G₂ x) := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x => (hF x).continuousAt
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun x => (hG x).continuousAt
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun x => (hφ x).continuousAt
  have hφ₁c : Continuous φ₁ := continuous_iff_continuousAt.2 fun x => (hφ₁ x).continuousAt
  have hp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := L)
    (fun x _ => hφ x) (fun x _ => hF x)
    (hφ₁c.intervalIntegrable _ _) (hF₁.intervalIntegrable _ _)
  have hfirst :
      (∫ x in (0 : ℝ)..L, φ₁ x * F x) =
        -(∫ x in (0 : ℝ)..L, φ x * F₁ x) := by
    rw [hφ0, hφL] at hp
    simp only [zero_mul, sub_self, zero_sub] at hp
    linarith
  have hsecond := edp079P9_integral_by_parts_twice
    hG hG₁ hφ hφ₁ hG₂ hφ₂ hφ0 hφL hφ₁0 hφ₁L
  have hi₁ : IntervalIntegrable (fun x => φ₁ x * F x) volume 0 L :=
    (hφ₁c.mul hFc).intervalIntegrable 0 L
  have hi₂ : IntervalIntegrable (fun x => φ₂ x * G x) volume 0 L :=
    (hφ₂.mul hGc).intervalIntegrable 0 L
  have hi₃ : IntervalIntegrable (fun x => φ x * F₁ x) volume 0 L :=
    (hφc.mul hF₁).intervalIntegrable 0 L
  have hi₄ : IntervalIntegrable (fun x => φ x * G₂ x) volume 0 L :=
    (hφc.mul hG₂).intervalIntegrable 0 L
  have hleft : (fun x => F x * φ₁ x + G x * φ₂ x) =
      fun x => φ₁ x * F x + φ₂ x * G x := by
    funext x
    ring
  have hright : (fun x => φ x * (-F₁ x + G₂ x)) =
      fun x => φ x * G₂ x - φ x * F₁ x := by
    funext x
    ring
  rw [hleft, intervalIntegral.integral_add hi₁ hi₂, hfirst, ← hsecond,
    hright, intervalIntegral.integral_sub hi₄ hi₃]
  ring

/-- Exact strong spatial operator obtained from the two weak fluxes.
Coefficient derivatives are not discarded when extracting the second-order
term. -/
theorem edp079_acoustic_strong_flux
    (A A₁ B B₁ B₂ D D₁ D₂ h₁ h₂ h₃ h₄ : ℝ → ℝ)
    (hA : ∀ x, HasDerivAt A (A₁ x) x)
    (hB : ∀ x, HasDerivAt B (B₁ x) x)
    (hB₁ : ∀ x, HasDerivAt B₁ (B₂ x) x)
    (hD : ∀ x, HasDerivAt D (D₁ x) x)
    (hD₁ : ∀ x, HasDerivAt D₁ (D₂ x) x)
    (hh₁ : ∀ x, HasDerivAt h₁ (h₂ x) x)
    (hh₂ : ∀ x, HasDerivAt h₂ (h₃ x) x)
    (hh₃ : ∀ x, HasDerivAt h₃ (h₄ x) x)
    (x : ℝ) :
    -deriv (fun y => A y * h₁ y + B y * h₂ y) x +
      deriv (deriv (fun y => B y * h₁ y + D y * h₂ y)) x =
      D x * h₄ x + 2 * D₁ x * h₃ x +
        (B₁ x + D₂ x - A x) * h₂ x +
        (B₂ x - A₁ x) * h₁ x := by
  have hflux₁ := ((hA x).mul (hh₁ x)).add ((hB x).mul (hh₂ x))
  change HasDerivAt (fun y => A y * h₁ y + B y * h₂ y)
    (A₁ x * h₁ x + A x * h₂ x + (B₁ x * h₂ x + B x * h₃ x)) x at hflux₁
  have hflux₂ (y : ℝ) :
      HasDerivAt (fun z => B z * h₁ z + D z * h₂ z)
        (B₁ y * h₁ y + B y * h₂ y + (D₁ y * h₂ y + D y * h₃ y)) y :=
    ((hB y).mul (hh₁ y)).add ((hD y).mul (hh₂ y))
  have hflux₂' : deriv (fun z => B z * h₁ z + D z * h₂ z) =
      fun y => B₁ y * h₁ y + B y * h₂ y + (D₁ y * h₂ y + D y * h₃ y) := by
    funext y
    exact (hflux₂ y).deriv
  have hflux₂'' :
      HasDerivAt
        (fun y => B₁ y * h₁ y + B y * h₂ y + (D₁ y * h₂ y + D y * h₃ y))
        ((B₂ x * h₁ x + B₁ x * h₂ x) + (B₁ x * h₂ x + B x * h₃ x) +
          ((D₂ x * h₂ x + D₁ x * h₃ x) + (D₁ x * h₃ x + D x * h₄ x))) x :=
    (((hB₁ x).mul (hh₁ x)).add ((hB x).mul (hh₂ x))).add
      (((hD₁ x).mul (hh₂ x)).add ((hD x).mul (hh₃ x)))
  rw [hflux₁.deriv, hflux₂', hflux₂''.deriv]
  ring

/-- If the background jets satisfy p' = w, w' = r and r' = s, the
variable-coefficient spatial linearization has these exact coefficients. -/
theorem edp079_acoustic_strong_background
    (ε c : ℝ) (p w r s h₁ h₂ h₃ h₄ : ℝ → ℝ)
    (hp : ∀ x, HasDerivAt p (w x) x)
    (hw : ∀ x, HasDerivAt w (r x) x)
    (hr : ∀ x, HasDerivAt r (s x) x)
    (hh₁ : ∀ x, HasDerivAt h₁ (h₂ x) x)
    (hh₂ : ∀ x, HasDerivAt h₂ (h₃ x) x)
    (hh₃ : ∀ x, HasDerivAt h₃ (h₄ x) x)
    (x : ℝ) :
    -deriv (fun y => edp079AcousticA c (w y) * h₁ y +
        edp079AcousticB c (p y) (w y) * h₂ y) x +
      deriv (deriv (fun y => edp079AcousticB c (p y) (w y) * h₁ y +
        edp079AcousticD ε c (p y) * h₂ y)) x =
      (ε + c * (p x) ^ 2) * h₄ x + 4 * c * p x * w x * h₃ x +
        c * (3 * (w x) ^ 2 + 4 * p x * r x) * h₂ x +
        2 * c * (2 * w x * r x + p x * s x) * h₁ x := by
  have hA (y : ℝ) : HasDerivAt (fun z => edp079AcousticA c (w z))
      (2 * c * w y * r y) y := by
    convert ((hw y).pow 2).const_mul c using 1
    · rfl
    · simp
      ring
  have hB (y : ℝ) : HasDerivAt (fun z => edp079AcousticB c (p z) (w z))
      (2 * c * ((w y) ^ 2 + p y * r y)) y := by
    convert ((hp y).mul (hw y)).const_mul (2 * c) using 1
    · funext z
      simp [edp079AcousticB]
      ring
    · ring
  have hB₁ (y : ℝ) : HasDerivAt (fun z => 2 * c * ((w z) ^ 2 + p z * r z))
      (2 * c * (3 * w y * r y + p y * s y)) y := by
    convert (((hw y).pow 2).add ((hp y).mul (hr y))).const_mul (2 * c) using 1
    simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by decide, pow_one]
    ring
  have hD (y : ℝ) : HasDerivAt (fun z => edp079AcousticD ε c (p z))
      (2 * c * p y * w y) y := by
    convert (hasDerivAt_const y ε).add (((hp y).pow 2).const_mul c) using 1
    · rfl
    · simp
      ring
  have hD₁ (y : ℝ) : HasDerivAt (fun z => 2 * c * p z * w z)
      (2 * c * ((w y) ^ 2 + p y * r y)) y := by
    convert ((hp y).mul (hw y)).const_mul (2 * c) using 1
    · funext z
      simp only [Pi.mul_apply]
      ring
    · ring
  have hh := edp079_acoustic_strong_flux
    (fun z => edp079AcousticA c (w z)) (fun z => 2 * c * w z * r z)
    (fun z => edp079AcousticB c (p z) (w z))
    (fun z => 2 * c * ((w z) ^ 2 + p z * r z))
    (fun z => 2 * c * (3 * w z * r z + p z * s z))
    (fun z => edp079AcousticD ε c (p z)) (fun z => 2 * c * p z * w z)
    (fun z => 2 * c * ((w z) ^ 2 + p z * r z))
    h₁ h₂ h₃ h₄ hA hB hB₁ hD hD₁ hh₁ hh₂ hh₃ x
  convert hh using 1
  simp only [edp079AcousticA, edp079AcousticD]
  ring

/-- The true second-order coefficient in the variable-coefficient strong
operator; it need not equal the coefficient A of the frozen weak form. -/
def edp079AcousticStiffness (A B₁ D₂ : ℝ) : ℝ := A - B₁ - D₂

/-- For compatible background jets, the second-order coefficient includes
the derivatives of both mixed and bending coefficients. -/
theorem edp079_acoustic_background_stiffness (c p w r : ℝ) :
    edp079AcousticStiffness (edp079AcousticA c w)
        (2 * c * (w ^ 2 + p * r)) (2 * c * (w ^ 2 + p * r)) =
      -c * (3 * w ^ 2 + 4 * p * r) := by
  simp only [edp079AcousticStiffness, edp079AcousticA]
  ring

/-- Positive density and stiffness determine a positive speed whose square
matches the second-order coefficient. -/
theorem edp079_acoustic_speed_exists {ρ C : ℝ} (hρ : 0 < ρ) (hC : 0 < C) :
    ∃ v : ℝ, 0 < v ∧ ρ * v ^ 2 = C := by
  refine ⟨Real.sqrt (C / ρ), Real.sqrt_pos.2 (div_pos hC hρ), ?_⟩
  rw [Real.sq_sqrt (div_nonneg hC.le hρ.le)]
  field_simp

/-- The extracted speed is differentiable on the positive-stiffness
region when the stiffness is differentiable. -/
theorem edp079_acoustic_speed_hasDerivAt
    {ρ t C' : ℝ} {C : ℝ → ℝ} (hρ : 0 < ρ) (hC : 0 < C t)
    (hder : HasDerivAt C C' t) :
    HasDerivAt (fun s => Real.sqrt (C s / ρ))
      ((C' / ρ) / (2 * Real.sqrt (C t / ρ))) t :=
  (hder.div_const ρ).sqrt (ne_of_gt (div_pos hC hρ))

/-- A zero-slope background with nonzero curvature and positive induration
has negative, not positive, second-order acoustic stiffness. -/
theorem edp079_acoustic_stiffness_negative_at_zero_slope
    {c w : ℝ} (hc : 0 < c) (hw : w ≠ 0) :
    edp079AcousticStiffness (edp079AcousticA c w)
      (2 * c * w ^ 2) (2 * c * w ^ 2) < 0 := by
  have hs := edp079_acoustic_background_stiffness c 0 w 0
  simp only [zero_mul, add_zero] at hs
  rw [hs]
  have hw2 : 0 < w ^ 2 := sq_pos_of_ne_zero hw
  nlinarith

/-- Equal endpoint displacements force a nonpositive acoustic stiffness at
an interior point, for any nonnegative induration coefficient. -/
theorem edp079_acoustic_equal_endpoints_nonpositive
    {a b c : ℝ} {u p w r : ℝ → ℝ}
    (hab : a < b) (hc : 0 ≤ c) (hu : ContinuousOn u (Set.Icc a b))
    (heq : u a = u b) (hup : ∀ x ∈ Set.Ioo a b, HasDerivAt u (p x) x) :
    ∃ x ∈ Set.Ioo a b, p x = 0 ∧
      -c * (3 * (w x) ^ 2 + 4 * p x * r x) ≤ 0 := by
  obtain ⟨x, hx, hp⟩ := exists_hasDerivAt_eq_zero hab hu heq hup
  refine ⟨x, hx, hp, ?_⟩
  rw [hp]
  have hw : 0 ≤ (w x) ^ 2 := sq_nonneg (w x)
  nlinarith

/-- In particular, no strictly positive acoustic speed can match this
stiffness throughout an interval with equal endpoint displacements. -/
theorem edp079_acoustic_no_global_positive_speed
    {a b c ρ : ℝ} {u p w r v : ℝ → ℝ}
    (hab : a < b) (hc : 0 ≤ c) (hρ : 0 < ρ)
    (hu : ContinuousOn u (Set.Icc a b)) (heq : u a = u b)
    (hup : ∀ x ∈ Set.Ioo a b, HasDerivAt u (p x) x) :
    ¬ (∀ x ∈ Set.Ioo a b, 0 < v x ∧
      ρ * (v x) ^ 2 = -c * (3 * (w x) ^ 2 + 4 * p x * r x)) := by
  intro hv
  obtain ⟨x, hx, _, hC⟩ :=
    edp079_acoustic_equal_endpoints_nonpositive (w := w) (r := r) hab hc hu heq hup
  obtain ⟨hvx, hmatch⟩ := hv x hx
  have hpositive : 0 < ρ * (v x) ^ 2 := mul_pos hρ (sq_pos_of_pos hvx)
  linarith

/-- If the continuous stiffness is positive somewhere, equal endpoint
displacements force a zero of that stiffness in the interior. -/
theorem edp079_acoustic_equal_endpoints_degeneracy
    {a b c : ℝ} {u p w r : ℝ → ℝ}
    (hab : a < b) (hc : 0 ≤ c) (hu : ContinuousOn u (Set.Icc a b))
    (heq : u a = u b) (hup : ∀ x ∈ Set.Ioo a b, HasDerivAt u (p x) x)
    (hC : ContinuousOn (fun x => -c * (3 * (w x) ^ 2 + 4 * p x * r x))
      (Set.Ioo a b))
    (hpos : ∃ y ∈ Set.Ioo a b, 0 < -c * (3 * (w y) ^ 2 + 4 * p y * r y)) :
    ∃ x ∈ Set.Ioo a b, -c * (3 * (w x) ^ 2 + 4 * p x * r x) = 0 := by
  obtain ⟨x, hx, _, hxC⟩ :=
    edp079_acoustic_equal_endpoints_nonpositive (w := w) (r := r) hab hc hu heq hup
  obtain ⟨y, hy, hyC⟩ := hpos
  exact isPreconnected_Ioo.intermediate_value₂ hx hy hC continuousOn_const hxC hyC.le

example : 0 < edp079AcousticStiffness (edp079AcousticA 1 1)
    (2 * 1 * (1 ^ 2 + 1 * (-1))) (2 * 1 * (1 ^ 2 + 1 * (-1))) := by
  norm_num [edp079AcousticStiffness, edp079AcousticA]

/-- A smooth clamped polynomial background has a point with positive
acoustic stiffness for c = 1; this is a geometric example, not a stationary
solution of the nonlinear PDE. -/
theorem edp079_acoustic_clamped_background_example :
    ∃ u p w r s : ℝ → ℝ,
      u 0 = 0 ∧ u 1 = 0 ∧ p 0 = 0 ∧ p 1 = 0 ∧
      (∀ x, HasDerivAt u (p x) x ∧ HasDerivAt p (w x) x ∧
        HasDerivAt w (r x) x ∧ HasDerivAt r (s x) x) ∧
      -(3 * (w (1 / 4)) ^ 2 + 4 * p (1 / 4) * r (1 / 4)) = 69 / 64 := by
  let u : ℝ → ℝ := fun x => x ^ 2 / 2 - x ^ 3 + x ^ 4 / 2
  let p : ℝ → ℝ := fun x => x - 3 * x ^ 2 + 2 * x ^ 3
  let w : ℝ → ℝ := fun x => 1 - 6 * x + 6 * x ^ 2
  let r : ℝ → ℝ := fun x => -6 + 12 * x
  let s : ℝ → ℝ := fun _ => 12
  refine ⟨u, p, w, r, s, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [u]
  · norm_num [u]
  · norm_num [p]
  · norm_num [p]
  · intro x
    have hu := ((((hasDerivAt_id x).pow 2).div_const 2).sub
      ((hasDerivAt_id x).pow 3)).add (((hasDerivAt_id x).pow 4).div_const 2)
    have hp := (((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 2).const_mul 3)).add
      (((hasDerivAt_id x).pow 3).const_mul 2))
    have hw := ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul 6)).add
      (((hasDerivAt_id x).pow 2).const_mul 6)
    have hr := (hasDerivAt_const x (-6 : ℝ)).add ((hasDerivAt_id x).const_mul 12)
    constructor
    · convert hu using 1
      · funext z
        rfl
      · simp [p]
        ring
    constructor
    · convert hp using 1
      · funext z
        rfl
      · simp [w]
        ring
    constructor
    · convert hw using 1
      · funext z
        rfl
      · simp [r]
        ring
    · convert hr using 1
      · funext z
        rfl
      · simp [s]
  · norm_num [p, w, r]

/-- The clamped polynomial example has a nonempty open interior region
with positive acoustic stiffness, not merely one positive point. -/
theorem edp079_acoustic_clamped_positive_region :
    ∃ (u p w r s : ℝ → ℝ) (δ : ℝ),
      0 < δ ∧ 0 < (1 / 4 : ℝ) - δ ∧ (1 / 4 : ℝ) + δ < 1 ∧
      u 0 = 0 ∧ u 1 = 0 ∧ p 0 = 0 ∧ p 1 = 0 ∧
      (∀ x, HasDerivAt u (p x) x ∧ HasDerivAt p (w x) x ∧
        HasDerivAt w (r x) x ∧ HasDerivAt r (s x) x) ∧
      ∀ x ∈ Set.Ioo ((1 / 4 : ℝ) - δ) ((1 / 4 : ℝ) + δ),
        0 < -(3 * (w x) ^ 2 + 4 * p x * r x) := by
  obtain ⟨u, p, w, r, s, hu0, hu1, hp0, hp1, hjets, hvalue⟩ :=
    edp079_acoustic_clamped_background_example
  have hp : Continuous p :=
    continuous_iff_continuousAt.2 fun x => (hjets x).2.1.continuousAt
  have hw : Continuous w :=
    continuous_iff_continuousAt.2 fun x => (hjets x).2.2.1.continuousAt
  have hr : Continuous r :=
    continuous_iff_continuousAt.2 fun x => (hjets x).2.2.2.continuousAt
  let C : ℝ → ℝ := fun x => -(3 * (w x) ^ 2 + 4 * p x * r x)
  have hC : Continuous C := by
    dsimp [C]
    fun_prop
  have hpositive : 0 < C (1 / 4) := by
    change 0 < -(3 * (w (1 / 4)) ^ 2 + 4 * p (1 / 4) * r (1 / 4))
    rw [hvalue]
    norm_num
  have hopen : IsOpen (C ⁻¹' Set.Ioi (0 : ℝ)) := isOpen_Ioi.preimage hC
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.1 (hopen.mem_nhds hpositive)
  let δ : ℝ := min δ₀ (1 / 8)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδsmall : δ ≤ (1 / 8 : ℝ) := min_le_right _ _
  have hδle : δ ≤ δ₀ := min_le_left _ _
  refine ⟨u, p, w, r, s, δ, hδ, ?_, ?_, hu0, hu1, hp0, hp1, hjets, ?_⟩
  · linarith
  · linarith
  · intro x hx
    apply hball
    rw [Metric.mem_ball, Real.dist_eq]
    have habs : |x - (1 / 4 : ℝ)| < δ :=
      abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact lt_of_lt_of_le habs hδle

/-- For the same clamped background, the acoustic stiffness vanishes
somewhere before the positive region; the metric cannot be extended through
that point by the same nondegenerate formula. -/
theorem edp079_acoustic_clamped_metric_degeneracy :
    ∃ x ∈ Set.Ioo (0 : ℝ) (1 / 4),
      -(3 * (1 - 6 * x + 6 * x ^ 2) ^ 2 +
        4 * (x - 3 * x ^ 2 + 2 * x ^ 3) * (-6 + 12 * x)) = 0 := by
  let C : ℝ → ℝ := fun x =>
    -(3 * (1 - 6 * x + 6 * x ^ 2) ^ 2 +
      4 * (x - 3 * x ^ 2 + 2 * x ^ 3) * (-6 + 12 * x))
  have hC : Continuous C := by
    dsimp [C]
    fun_prop
  have h0 : C 0 < 0 := by norm_num [C]
  have h1 : 0 < C (1 / 4) := by norm_num [C]
  obtain ⟨x, hx, hxC⟩ := intermediate_value_Icc
    (by norm_num : (0 : ℝ) ≤ 1 / 4) hC.continuousOn ⟨h0.le, h1.le⟩
  have hx0 : x ≠ 0 := by
    intro heq
    rw [heq] at hxC
    linarith
  have hx1 : x ≠ 1 / 4 := by
    intro heq
    rw [heq] at hxC
    linarith
  exact ⟨x, ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), lt_of_le_of_ne hx.2 hx1⟩, hxC⟩

/-- Candidate covariant and contravariant metrics for positive stiffness and
mass density. The speed squared is stiffness / density. -/
noncomputable def edp079AcousticMetric (ρ C : ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![![-1, 0], ![0, ρ / C]]

noncomputable def edp079AcousticInverseMetric (ρ C : ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![![-1, 0], ![0, C / ρ]]

/-- The two matrices are inverses under the nondegeneracy hypotheses. -/
theorem edp079_acoustic_metric_inverse {ρ C : ℝ} (hρ : ρ ≠ 0) (hC : C ≠ 0) :
    ∀ i j : Fin 2,
      (∑ k : Fin 2, edp079AcousticMetric ρ C i k *
        edp079AcousticInverseMetric ρ C k j) = if i = j then 1 else 0 := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [edp079AcousticMetric, edp079AcousticInverseMetric, Fin.sum_univ_two, hρ, hC]

/-- Positive density and stiffness give the candidate metric Lorentzian
signature in one time and one space dimension. -/
theorem edp079_acoustic_metric_signature {ρ C : ℝ} (hρ : 0 < ρ) (hC : 0 < C) :
    edp079AcousticMetric ρ C 0 0 < 0 ∧
      0 < edp079AcousticMetric ρ C 1 1 ∧
      edp079AcousticMetric ρ C 0 1 = 0 ∧
      edp079AcousticMetric ρ C 1 0 = 0 := by
  simp [edp079AcousticMetric, div_pos hρ hC]

/-- For C = ρv² and v > 0, the metric's spatial component and volume
density are v⁻² and v⁻¹, respectively. -/
theorem edp079_acoustic_metric_volume {ρ v : ℝ} (hρ : ρ ≠ 0) (hv : 0 < v) :
    edp079AcousticMetric ρ (ρ * v ^ 2) 1 1 = (v ^ 2)⁻¹ ∧
      Real.sqrt ((v ^ 2)⁻¹) = v⁻¹ := by
  constructor
  · simp only [edp079AcousticMetric, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp
  · rw [Real.sqrt_inv, Real.sqrt_sq_eq_abs, abs_of_pos hv]

/-- The quadratic form of the inverse metric is the acoustic symbol. -/
theorem edp079_acoustic_metric_quadratic {ρ C ω ξ : ℝ} (hρ : ρ ≠ 0) :
    ρ * (∑ i : Fin 2, ∑ j : Fin 2,
      edp079AcousticInverseMetric ρ C i j * (![ω, ξ] : Fin 2 → ℝ) i *
        (![ω, ξ] : Fin 2 → ℝ) j) = -ρ * ω ^ 2 + C * ξ ^ 2 := by
  simp [edp079AcousticInverseMetric, Fin.sum_univ_two]
  field_simp

/-- The second-order characteristic polynomial is the inverse-metric cone,
scaled by the positive mass density. -/
theorem edp079_acoustic_symbol_metric {ρ C ω ξ : ℝ} (hρ : ρ ≠ 0) :
    -ρ * ω ^ 2 + C * ξ ^ 2 = ρ * (-ω ^ 2 + (C / ρ) * ξ ^ 2) := by
  field_simp

/-- A positive stiffness yields a real, nondegenerate acoustic cone. -/
theorem edp079_acoustic_cone {ρ C ω ξ : ℝ} (hρ : 0 < ρ) (_hC : 0 < C) :
    (-ρ * ω ^ 2 + C * ξ ^ 2 = 0) ↔
      ω ^ 2 = (C / ρ) * ξ ^ 2 := by
  have h := edp079_acoustic_symbol_metric (ρ := ρ) (C := C) (ω := ω) (ξ := ξ) hρ.ne'
  constructor
  · intro hs
    have : -ω ^ 2 + (C / ρ) * ξ ^ 2 = 0 := by
      apply (mul_eq_zero.mp (h.symm.trans hs)).resolve_left hρ.ne'
    linarith
  · intro hs
    rw [h, hs]
    ring

/-- Coordinate form of the wave operator for the metric
diag(-1, v⁻²), with v > 0. -/
noncomputable def edp079AcousticWaveBox
    (v vt vx ut utt ux uxx : ℝ) : ℝ :=
  -utt + (vt / v) * ut + v ^ 2 * uxx + v * vx * ux

/-- The coordinate formula agrees with the divergence expression for the
metric volume density 1/v. The two slices share the same local speed. -/
theorem edp079_acoustic_wave_box_divergence
    (vT vX ut ux : ℝ → ℝ) (t x vt vx utt uxx : ℝ)
    (hvt : HasDerivAt vT vt t) (hvx : HasDerivAt vX vx x)
    (hut : HasDerivAt ut utt t) (hux : HasDerivAt ux uxx x)
    (hv : 0 < vT t) (hmatch : vX x = vT t) :
    vT t * (-deriv (fun s => ut s / vT s) t +
      deriv (fun y => vX y * ux y) x) =
        edp079AcousticWaveBox (vT t) vt vx (ut t) utt (ux x) uxx := by
  have hquot := hut.div hvt hv.ne'
  change HasDerivAt (fun s => ut s / vT s)
    ((utt * vT t - ut t * vt) / (vT t) ^ 2) t at hquot
  have hprod := hvx.mul hux
  change HasDerivAt (fun y => vX y * ux y)
    (vx * ux x + vX x * uxx) x at hprod
  rw [hquot.deriv, hprod.deriv, hmatch]
  simp only [edp079AcousticWaveBox]
  field_simp
  ring

/-- The variable-speed wave operator differs from the non-divergence
second-order part by explicit first-order coefficient-gradient terms. -/
theorem edp079_acoustic_wave_box_correction
    (ρ v vt vx ut utt ux uxx : ℝ) :
    ρ * utt - (ρ * v ^ 2) * uxx =
      -ρ * edp079AcousticWaveBox v vt vx ut utt ux uxx +
        ρ * (vt / v) * ut + ρ * v * vx * ux := by
  simp only [edp079AcousticWaveBox]
  ring

/-- Exact local split of the linearized strong residual into a variable
metric wave operator and explicit higher- and lower-order corrections.
The coefficient matching is an assumption on the actual background jets. -/
theorem edp079_acoustic_residual_metric_split
    (ρ ν γ ε κ c p w r s v vt vx u ut utt ux uxx uxxx uxxxx uxxt Vsecond : ℝ)
    (hmatch : ρ * v ^ 2 = -c * (3 * w ^ 2 + 4 * p * r)) :
    ρ * utt - ν * uxxt + γ * ut + κ * ux - Vsecond * u +
        (ε + c * p ^ 2) * uxxxx + 4 * c * p * w * uxxx +
        c * (3 * w ^ 2 + 4 * p * r) * uxx +
        2 * c * (2 * w * r + p * s) * ux =
      -ρ * edp079AcousticWaveBox v vt vx ut utt ux uxx +
        (ε + c * p ^ 2) * uxxxx + 4 * c * p * w * uxxx +
        (κ + 2 * c * (2 * w * r + p * s) + ρ * v * vx) * ux +
        (γ + ρ * (vt / v)) * ut - ν * uxxt - Vsecond * u := by
  have hb := edp079_acoustic_wave_box_correction ρ v vt vx ut utt ux uxx
  rw [hmatch] at hb
  linarith

/-- Explicit pointwise bound on all terms left after the metric split. -/
theorem edp079_acoustic_correction_bound
    (D J H G ν V u ut ux uxxx uxxxx uxxt : ℝ) :
    |D * uxxxx + J * uxxx + H * ux + G * ut - ν * uxxt - V * u| ≤
      |D| * |uxxxx| + |J| * |uxxx| + |H| * |ux| + |G| * |ut| +
        |ν| * |uxxt| + |V| * |u| := by
  have h1 := abs_add_le (D * uxxxx) (J * uxxx)
  have h2 := abs_add_le (D * uxxxx + J * uxxx) (H * ux)
  have h3 := abs_add_le (D * uxxxx + J * uxxx + H * ux) (G * ut)
  have h4 := abs_sub (D * uxxxx + J * uxxx + H * ux + G * ut) (ν * uxxt)
  have h5 := abs_sub (D * uxxxx + J * uxxx + H * ux + G * ut - ν * uxxt) (V * u)
  simp only [abs_mul] at *
  linarith

/-- Quantitative error of replacing the complete local residual by its
metric wave part, with all dissipative and gradient corrections retained. -/
theorem edp079_acoustic_residual_metric_error_bound
    (ρ ν γ ε κ c p w r s v vt vx u ut utt ux uxx uxxx uxxxx uxxt Vsecond : ℝ)
    (hmatch : ρ * v ^ 2 = -c * (3 * w ^ 2 + 4 * p * r)) :
    |ρ * utt - ν * uxxt + γ * ut + κ * ux - Vsecond * u +
        (ε + c * p ^ 2) * uxxxx + 4 * c * p * w * uxxx +
        c * (3 * w ^ 2 + 4 * p * r) * uxx +
        2 * c * (2 * w * r + p * s) * ux +
        ρ * edp079AcousticWaveBox v vt vx ut utt ux uxx| ≤
      |ε + c * p ^ 2| * |uxxxx| + |4 * c * p * w| * |uxxx| +
        |κ + 2 * c * (2 * w * r + p * s) + ρ * v * vx| * |ux| +
        |γ + ρ * (vt / v)| * |ut| + |ν| * |uxxt| + |Vsecond| * |u| := by
  have hs := edp079_acoustic_residual_metric_split ρ ν γ ε κ c p w r s v vt vx
    u ut utt ux uxx uxxx uxxxx uxxt Vsecond hmatch
  have heq :
      ρ * utt - ν * uxxt + γ * ut + κ * ux - Vsecond * u +
        (ε + c * p ^ 2) * uxxxx + 4 * c * p * w * uxxx +
        c * (3 * w ^ 2 + 4 * p * r) * uxx +
        2 * c * (2 * w * r + p * s) * ux +
        ρ * edp079AcousticWaveBox v vt vx ut utt ux uxx =
      (ε + c * p ^ 2) * uxxxx + (4 * c * p * w) * uxxx +
        (κ + 2 * c * (2 * w * r + p * s) + ρ * v * vx) * ux +
        (γ + ρ * (vt / v)) * ut - ν * uxxt - Vsecond * u := by
    linarith
  rw [heq]
  exact edp079_acoustic_correction_bound (ε + c * p ^ 2) (4 * c * p * w)
    (κ + 2 * c * (2 * w * r + p * s) + ρ * v * vx)
    (γ + ρ * (vt / v)) ν Vsecond u ut ux uxxx uxxxx uxxt

/-- The quadratic acoustic energy and its spatial flux. Positivity of this
energy requires positive density and stiffness. -/
noncomputable def edp079AcousticEnergyDensity (ρ C ut ux : ℝ) : ℝ :=
  (ρ * ut ^ 2 + C * ux ^ 2) / 2

def edp079AcousticEnergyFlux (C ut ux : ℝ) : ℝ := -C * ut * ux

/-- Local energy balance for the second-order part, including the spatial
and temporal variations of the stiffness. The mixed derivatives of the
perturbation are required to agree. -/
theorem edp079_acoustic_local_energy_identity
    (ρ t x Ct Cx utt uxt uxx : ℝ) (C ut ux : ℝ × ℝ → ℝ)
    (hCt : HasDerivAt (fun s => C (s, x)) Ct t)
    (hCx : HasDerivAt (fun y => C (t, y)) Cx x)
    (hutt : HasDerivAt (fun s => ut (s, x)) utt t)
    (huxt : HasDerivAt (fun s => ux (s, x)) uxt t)
    (hutx : HasDerivAt (fun y => ut (t, y)) uxt x)
    (huxx : HasDerivAt (fun y => ux (t, y)) uxx x) :
    deriv (fun s => edp079AcousticEnergyDensity ρ (C (s, x)) (ut (s, x))
        (ux (s, x))) t +
      deriv (fun y => edp079AcousticEnergyFlux (C (t, y)) (ut (t, y))
        (ux (t, y))) x =
      ut (t, x) * (ρ * utt - C (t, x) * uxx) +
        Ct / 2 * (ux (t, x)) ^ 2 - Cx * ut (t, x) * ux (t, x) := by
  have henergy := (((hutt.pow 2).const_mul ρ).add (hCt.mul (huxt.pow 2))).div_const 2
  have hflux := (hCx.neg.mul hutx).mul huxx
  simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by decide, pow_one, Pi.pow_apply] at henergy
  change HasDerivAt
    (fun s => edp079AcousticEnergyDensity ρ (C (s, x)) (ut (s, x)) (ux (s, x)))
    ((ρ * (2 * ut (t, x) * utt) +
      (Ct * (ux (t, x)) ^ 2 + C (t, x) * (2 * ux (t, x) * uxt))) / 2) t at henergy
  change HasDerivAt
    (fun y => edp079AcousticEnergyFlux (C (t, y)) (ut (t, y)) (ux (t, y)))
    ((-Cx * ut (t, x) + -C (t, x) * uxt) * ux (t, x) +
      (-C (t, x) * ut (t, x)) * uxx) x at hflux
  rw [henergy.deriv, hflux.deriv]
  ring

/-- The full linearized equation gives an acoustic energy balance with
explicit fourth- and third-order, damping, potential and forcing work. -/
theorem edp079_acoustic_local_energy_full
    (ρ ν γ κ V D J E f u uxxt uxxx uxxxx t x Ct Cx utt uxt uxx : ℝ)
    (C ut ux : ℝ × ℝ → ℝ)
    (hCt : HasDerivAt (fun s => C (s, x)) Ct t)
    (hCx : HasDerivAt (fun y => C (t, y)) Cx x)
    (hutt : HasDerivAt (fun s => ut (s, x)) utt t)
    (huxt : HasDerivAt (fun s => ux (s, x)) uxt t)
    (hutx : HasDerivAt (fun y => ut (t, y)) uxt x)
    (huxx : HasDerivAt (fun y => ux (t, y)) uxx x)
    (hres : ρ * utt - ν * uxxt + γ * ut (t, x) + κ * ux (t, x) -
        V * u + D * uxxxx + J * uxxx - C (t, x) * uxx + E * ux (t, x) = f) :
    deriv (fun s => edp079AcousticEnergyDensity ρ (C (s, x)) (ut (s, x))
        (ux (s, x))) t +
      deriv (fun y => edp079AcousticEnergyFlux (C (t, y)) (ut (t, y))
        (ux (t, y))) x =
      ut (t, x) * (f + ν * uxxt - γ * ut (t, x) -
        (κ + E) * ux (t, x) + V * u - D * uxxxx - J * uxxx) +
        Ct / 2 * (ux (t, x)) ^ 2 - Cx * ut (t, x) * ux (t, x) := by
  rw [edp079_acoustic_local_energy_identity ρ t x Ct Cx utt uxt uxx C ut ux
    hCt hCx hutt huxt hutx huxx]
  have heq : ρ * utt - C (t, x) * uxx =
      f + ν * uxxt - γ * ut (t, x) - (κ + E) * ux (t, x) +
        V * u - D * uxxxx - J * uxxx := by
    linarith
  rw [heq]

/-- A local energy-production bound. The effective source is left explicit:
it can include higher derivatives that the acoustic energy does not control. -/
theorem edp079_acoustic_energy_production_bound
    {ρ C Ct Cx ut ux source m A B : ℝ}
    (hm : 0 < m) (hρ : m ≤ ρ) (hC : m ≤ C)
    (hA : 0 ≤ A) (hCt : Ct ≤ A) (hCx : |Cx| ≤ B) :
    ut * source + Ct / 2 * ux ^ 2 - Cx * ut * ux ≤
      ((1 + A + B) / m) * edp079AcousticEnergyDensity ρ C ut ux +
        source ^ 2 / 2 := by
  have hB : 0 ≤ B := (abs_nonneg Cx).trans hCx
  have hlower : m * (ut ^ 2 + ux ^ 2) ≤ ρ * ut ^ 2 + C * ux ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hρ) (sq_nonneg ut),
      mul_nonneg (sub_nonneg.mpr hC) (sq_nonneg ux)]
  have hnorm : ut ^ 2 + ux ^ 2 ≤
      2 * edp079AcousticEnergyDensity ρ C ut ux / m := by
    apply (le_div_iff₀ hm).2
    dsimp [edp079AcousticEnergyDensity]
    nlinarith [hlower]
  have hcross : -Cx * ut * ux ≤ B * |ut * ux| := by
    calc
      -Cx * ut * ux = -(Cx * (ut * ux)) := by ring
      _ ≤ |-(Cx * (ut * ux))| := le_abs_self _
      _ = |Cx| * |ut * ux| := by rw [abs_neg, abs_mul]
      _ ≤ B * |ut * ux| := mul_le_mul_of_nonneg_right hCx (abs_nonneg _)
  have habs : 2 * |ut * ux| ≤ ut ^ 2 + ux ^ 2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|ut| - |ux|), sq_abs ut, sq_abs ux]
  have hsum : ut * source + Ct / 2 * ux ^ 2 - Cx * ut * ux ≤
      (1 + A + B) / 2 * (ut ^ 2 + ux ^ 2) + source ^ 2 / 2 := by
    nlinarith [sq_nonneg (ut - source),
      mul_nonneg (sub_nonneg.mpr hCt) (sq_nonneg ux),
      mul_nonneg hA (sq_nonneg ut),
      mul_nonneg hB (sub_nonneg.mpr habs)]
  calc
    _ ≤ (1 + A + B) / 2 * (ut ^ 2 + ux ^ 2) + source ^ 2 / 2 := hsum
    _ ≤ (1 + A + B) / 2 *
        (2 * edp079AcousticEnergyDensity ρ C ut ux / m) + source ^ 2 / 2 := by
      simpa only [add_comm] using add_le_add_right
        (mul_le_mul_of_nonneg_left hnorm (show 0 ≤ (1 + A + B) / 2 by positivity))
        (source ^ 2 / 2)
    _ = _ := by ring

/-- Quantitative acoustic energy production for the full forced linearized
equation. The source term retains the uncontrolled higher-order jets. -/
theorem edp079_acoustic_local_energy_full_bound
    (ρ ν γ κ V D J E f u uxxt uxxx uxxxx t x Ct Cx utt uxt uxx m A B : ℝ)
    (C ut ux : ℝ × ℝ → ℝ)
    (hCt : HasDerivAt (fun s => C (s, x)) Ct t)
    (hCx : HasDerivAt (fun y => C (t, y)) Cx x)
    (hutt : HasDerivAt (fun s => ut (s, x)) utt t)
    (huxt : HasDerivAt (fun s => ux (s, x)) uxt t)
    (hutx : HasDerivAt (fun y => ut (t, y)) uxt x)
    (huxx : HasDerivAt (fun y => ux (t, y)) uxx x)
    (hres : ρ * utt - ν * uxxt + γ * ut (t, x) + κ * ux (t, x) -
        V * u + D * uxxxx + J * uxxx - C (t, x) * uxx + E * ux (t, x) = f)
    (hm : 0 < m) (hρ : m ≤ ρ) (hC : m ≤ C (t, x))
    (hA : 0 ≤ A) (hCtBound : Ct ≤ A) (hCxBound : |Cx| ≤ B) :
    deriv (fun s => edp079AcousticEnergyDensity ρ (C (s, x)) (ut (s, x))
        (ux (s, x))) t +
      deriv (fun y => edp079AcousticEnergyFlux (C (t, y)) (ut (t, y))
        (ux (t, y))) x ≤
      ((1 + A + B) / m) * edp079AcousticEnergyDensity ρ (C (t, x))
        (ut (t, x)) (ux (t, x)) +
      (f + ν * uxxt - γ * ut (t, x) - (κ + E) * ux (t, x) +
        V * u - D * uxxxx - J * uxxx) ^ 2 / 2 := by
  rw [edp079_acoustic_local_energy_full ρ ν γ κ V D J E f u uxxt uxxx uxxxx
    t x Ct Cx utt uxt uxx C ut ux hCt hCx hutt huxt hutx huxx hres]
  exact edp079_acoustic_energy_production_bound hm hρ hC hA hCtBound hCxBound

/-- Integrating a pointwise production bound retains the acoustic flux at
both ends of a spatial interval. The integrand `et` is the time derivative
of the energy density when supplied by the preceding local theorem. -/
theorem edp079_acoustic_integrated_production_bound
    (a b K : ℝ) (et flux fluxx energy source : ℝ → ℝ)
    (hab : a ≤ b) (het : Continuous et) (hfluxx : Continuous fluxx)
    (henergy : Continuous energy) (hsource : Continuous source)
    (hflux : ∀ x, HasDerivAt flux (fluxx x) x)
    (hpoint : ∀ x ∈ Set.Icc a b,
      et x + fluxx x ≤ K * energy x + (source x) ^ 2 / 2) :
    (∫ x in a..b, et x) + flux b - flux a ≤
      K * (∫ x in a..b, energy x) + (∫ x in a..b, (source x) ^ 2) / 2 := by
  have hleft := (het.add hfluxx).intervalIntegrable (μ := volume) a b
  have hright :=
    ((henergy.const_mul K).add ((hsource.pow 2).div_const 2)).intervalIntegrable (μ := volume) a b
  have hbound := intervalIntegral.integral_mono_on hab hleft hright hpoint
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hflux x) (hfluxx.intervalIntegrable (μ := volume) a b)
  have hsourceInt : IntervalIntegrable (fun x => (source x) ^ 2 / 2) volume a b := by
    simpa only [Pi.pow_apply] using ((hsource.pow 2).div_const 2).intervalIntegrable
      (μ := volume) a b
  change (∫ x in a..b, et x + fluxx x) ≤
    ∫ x in a..b, K * energy x + (source x) ^ 2 / 2 at hbound
  rw [intervalIntegral.integral_add (het.intervalIntegrable a b) (hfluxx.intervalIntegrable a b),
    hftc,
    intervalIntegral.integral_add ((henergy.const_mul K).intervalIntegrable a b)
      hsourceInt,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_div] at hbound
  linarith

/-- A continuously differentiable energy density may be differentiated
under its spatial integral. The local domination is obtained from continuity
of the rate on a compact space-time rectangle. -/
theorem edp079_acoustic_energy_integral_hasDerivAt
    (a b t : ℝ) (energy rate : ℝ × ℝ → ℝ)
    (hab : a ≤ b) (he : Continuous energy) (hr : Continuous rate)
    (hder : ∀ s x, HasDerivAt (fun z => energy (z, x)) (rate (s, x)) s) :
    HasDerivAt (fun s => ∫ x in a..b, energy (s, x))
      (∫ x in a..b, rate (t, x)) t := by
  let window : Set ℝ := Set.Ioo (t - 1) (t + 1)
  have ht : window ∈ 𝓝 t := by
    apply isOpen_Ioo.mem_nhds
    change t - 1 < t ∧ t < t + 1
    constructor <;> linarith
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := (Set.Icc (t - 1) (t + 1)).prod (Set.Icc a b)) hr.continuousOn
  have heSlice (s : ℝ) : Continuous (fun x => energy (s, x)) :=
    he.comp (continuous_const.prodMk continuous_id)
  have hrSlice (s : ℝ) : Continuous (fun x => rate (s, x)) :=
    hr.comp (continuous_const.prodMk continuous_id)
  have hmeas : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (fun x => energy (s, x)) (volume.restrict (Set.uIoc a b)) :=
    Filter.Eventually.of_forall fun s => (heSlice s).aestronglyMeasurable
  have hrate : AEStronglyMeasurable (fun x => rate (t, x))
      (volume.restrict (Set.uIoc a b)) := (hrSlice t).aestronglyMeasurable
  have hdom : ∀ᵐ x ∂volume, x ∈ Set.uIoc a b →
      ∀ s ∈ window, ‖rate (s, x)‖ ≤ (fun _ : ℝ => B) x := by
    filter_upwards with x
    intro hx s hs
    have hxi : x ∈ Set.Icc a b := by
      rw [Set.uIoc_of_le hab] at hx
      exact ⟨hx.1.le, hx.2⟩
    exact hB (s, x) ⟨⟨hs.1.le, hs.2.le⟩, hxi⟩
  have hdiff : ∀ᵐ x ∂volume, x ∈ Set.uIoc a b →
      ∀ s ∈ window, HasDerivAt (fun z => energy (z, x)) (rate (s, x)) s := by
    filter_upwards with x
    intro _ s _
    exact hder s x
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    ht hmeas ((heSlice t).intervalIntegrable (μ := volume) a b) hrate hdom
    (intervalIntegrable_const) hdiff).2

/-- Conditional finite-time acoustic energy estimate with source and
incoming boundary flux. No bound on those terms is inferred from acoustic
energy alone. -/
theorem edp079_acoustic_energy_gronwall
    (a b T K Q : ℝ) (energy rate flux fluxx source : ℝ × ℝ → ℝ)
    (hab : a ≤ b) (he : Continuous energy) (hr : Continuous rate)
    (hfluxx : Continuous fluxx) (hsource : Continuous source)
    (hder : ∀ t x, HasDerivAt (fun s => energy (s, x)) (rate (t, x)) t)
    (hflux : ∀ t x, HasDerivAt (fun y => flux (t, y)) (fluxx (t, x)) x)
    (hpoint : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x ∈ Set.Icc a b,
      rate (t, x) + fluxx (t, x) ≤ K * energy (t, x) + (source (t, x)) ^ 2 / 2)
    (hpower : ∀ t ∈ Set.Ico (0 : ℝ) T,
      (∫ x in a..b, (source (t, x)) ^ 2) / 2 + flux (t, a) - flux (t, b) ≤ Q)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    (∫ x in a..b, energy (t, x)) ≤
      gronwallBound (∫ x in a..b, energy (0, x)) K Q t := by
  let E : ℝ → ℝ := fun s => ∫ x in a..b, energy (s, x)
  let E' : ℝ → ℝ := fun s => ∫ x in a..b, rate (s, x)
  have hE (s : ℝ) : HasDerivAt E (E' s) s :=
    edp079_acoustic_energy_integral_hasDerivAt a b s energy rate hab he hr hder
  have hbound : ∀ s ∈ Set.Ico (0 : ℝ) T, E' s ≤ K * E s + Q := by
    intro s hs
    have hrSlice : Continuous (fun x => rate (s, x)) :=
      hr.comp (continuous_const.prodMk continuous_id)
    have hxSlice : Continuous (fun x => fluxx (s, x)) :=
      hfluxx.comp (continuous_const.prodMk continuous_id)
    have heSlice : Continuous (fun x => energy (s, x)) :=
      he.comp (continuous_const.prodMk continuous_id)
    have hsSlice : Continuous (fun x => source (s, x)) :=
      hsource.comp (continuous_const.prodMk continuous_id)
    have hspatial := edp079_acoustic_integrated_production_bound a b K
      (fun x => rate (s, x)) (fun x => flux (s, x)) (fun x => fluxx (s, x))
      (fun x => energy (s, x)) (fun x => source (s, x))
      hab hrSlice hxSlice heSlice hsSlice (hflux s) (hpoint s hs)
    have hp := hpower s hs
    dsimp [E, E']
    linarith
  have hg := le_gronwallBound_of_liminf_deriv_right_le
    (f := E) (f' := E') (δ := E 0) (K := K) (ε := Q) (a := 0) (b := T)
    (fun s _ => (hE s).continuousAt.continuousWithinAt)
    (fun s _ r hr' => (hE s).hasDerivWithinAt.liminf_right_slope_le hr')
    (le_refl _) hbound t ht
  simpa only [E, sub_zero] using hg

/-- Finite-time estimate for the actual acoustic energy of regular fields.
The effective source must include all non-acoustic terms of the full
linearized equation, and its work together with the incoming boundary flux
must be bounded independently. -/
theorem edp079_acoustic_fields_energy_gronwall
    (a b T ρ m A B Q : ℝ)
    (C Ct Cx ut ux utt uxt uxx source : ℝ × ℝ → ℝ)
    (hab : a ≤ b) (hm : 0 < m) (hρ : m ≤ ρ) (hA : 0 ≤ A)
    (hCcont : Continuous C) (hCtcont : Continuous Ct) (hCxcont : Continuous Cx)
    (hutcont : Continuous ut) (huxcont : Continuous ux)
    (huttcont : Continuous utt) (huxtcont : Continuous uxt)
    (huxxcont : Continuous uxx) (hsource : Continuous source)
    (hCt : ∀ t x, HasDerivAt (fun s => C (s, x)) (Ct (t, x)) t)
    (hCx : ∀ t x, HasDerivAt (fun y => C (t, y)) (Cx (t, x)) x)
    (hutt : ∀ t x, HasDerivAt (fun s => ut (s, x)) (utt (t, x)) t)
    (huxt : ∀ t x, HasDerivAt (fun s => ux (s, x)) (uxt (t, x)) t)
    (hutx : ∀ t x, HasDerivAt (fun y => ut (t, y)) (uxt (t, x)) x)
    (huxx : ∀ t x, HasDerivAt (fun y => ux (t, y)) (uxx (t, x)) x)
    (hC : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x ∈ Set.Icc a b, m ≤ C (t, x))
    (hCtBound : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x ∈ Set.Icc a b, Ct (t, x) ≤ A)
    (hCxBound : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x ∈ Set.Icc a b, |Cx (t, x)| ≤ B)
    (heq : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x ∈ Set.Icc a b,
      ρ * utt (t, x) - C (t, x) * uxx (t, x) = source (t, x))
    (hpower : ∀ t ∈ Set.Ico (0 : ℝ) T,
      (∫ x in a..b, (source (t, x)) ^ 2) / 2 +
        edp079AcousticEnergyFlux (C (t, a)) (ut (t, a)) (ux (t, a)) -
        edp079AcousticEnergyFlux (C (t, b)) (ut (t, b)) (ux (t, b)) ≤ Q)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    (∫ x in a..b, edp079AcousticEnergyDensity ρ (C (t, x)) (ut (t, x)) (ux (t, x))) ≤
      gronwallBound
        (∫ x in a..b, edp079AcousticEnergyDensity ρ (C (0, x)) (ut (0, x)) (ux (0, x)))
        ((1 + A + B) / m) Q t := by
  let energy : ℝ × ℝ → ℝ := fun z =>
    edp079AcousticEnergyDensity ρ (C z) (ut z) (ux z)
  let rate : ℝ × ℝ → ℝ := fun z =>
    (ρ * (2 * ut z * utt z) + Ct z * (ux z) ^ 2 + C z * (2 * ux z * uxt z)) / 2
  let flux : ℝ × ℝ → ℝ := fun z => edp079AcousticEnergyFlux (C z) (ut z) (ux z)
  let fluxx : ℝ × ℝ → ℝ := fun z =>
    -Cx z * ut z * ux z - C z * uxt z * ux z - C z * ut z * uxx z
  have he : Continuous energy := by
    dsimp [energy, edp079AcousticEnergyDensity]
    fun_prop
  have hr : Continuous rate := by
    dsimp [rate]
    fun_prop
  have hj : Continuous fluxx := by
    dsimp [fluxx]
    fun_prop
  have henergyDeriv (s x : ℝ) :
      HasDerivAt (fun z => energy (z, x)) (rate (s, x)) s := by
    have hd := ((((hutt s x).pow 2).const_mul ρ).add
      ((hCt s x).mul ((huxt s x).pow 2))).div_const 2
    simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by decide, pow_one, Pi.pow_apply] at hd
    convert hd using 1
    · rfl
    · dsimp [rate]
      ring
  have hfluxDeriv (s x : ℝ) :
      HasDerivAt (fun y => flux (s, y)) (fluxx (s, x)) x := by
    have hd := (((hCx s x).neg).mul (hutx s x)).mul (huxx s x)
    convert hd using 1
    · rfl
    · dsimp [fluxx]
      ring
  have hproduction : ∀ s ∈ Set.Ico (0 : ℝ) T, ∀ x ∈ Set.Icc a b,
      rate (s, x) + fluxx (s, x) ≤
        ((1 + A + B) / m) * energy (s, x) + (source (s, x)) ^ 2 / 2 := by
    intro s hs x hx
    have hidentity :
        rate (s, x) + fluxx (s, x) =
          ut (s, x) * source (s, x) + Ct (s, x) / 2 * (ux (s, x)) ^ 2 -
            Cx (s, x) * ut (s, x) * ux (s, x) := by
      rw [← heq s hs x hx]
      dsimp [rate, fluxx]
      ring
    rw [hidentity]
    exact edp079_acoustic_energy_production_bound hm hρ (hC s hs x hx) hA
      (hCtBound s hs x hx) (hCxBound s hs x hx)
  exact edp079_acoustic_energy_gronwall a b T ((1 + A + B) / m) Q
    energy rate flux fluxx source hab he hr hj hsource henergyDeriv hfluxDeriv
    hproduction hpower t ht

/-- A nonzero constant source drives a regular field with zero boundary
flux, illustrating that the conditional estimate has nontrivial inputs. -/
example (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t ^ 2 / 2 ≤ gronwallBound 0 1 (1 / 2) t := by
  have h := edp079_acoustic_fields_energy_gronwall
    0 1 1 1 1 0 0 (1 / 2)
    (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun z => z.1) (fun _ => 0)
    (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by intro s x; simpa using hasDerivAt_const s (1 : ℝ))
    (by intro s x; simpa using hasDerivAt_const x (1 : ℝ))
    (by intro s x; exact hasDerivAt_id s)
    (by intro s x; simpa using hasDerivAt_const s (0 : ℝ))
    (by intro s x; simpa using hasDerivAt_const x s)
    (by intro s x; simpa using hasDerivAt_const x (0 : ℝ))
    (by intro s _ x _; norm_num)
    (by intro s _ x _; norm_num)
    (by intro s _ x _; norm_num)
    (by intro s _ x _; norm_num)
    (by intro s _; norm_num [edp079AcousticEnergyFlux])
    t ht
  simpa [edp079AcousticEnergyDensity] using h

/-- On a bounded wave-number window the fourth-order symbol is controlled
by the second-order spatial stiffness, including at zero wave number. -/
theorem edp079_acoustic_biharmonic_bound
    (D K ξ : ℝ) (hξ : |ξ| ≤ K) :
    |D * ξ ^ 4| ≤ |D| * K ^ 2 * ξ ^ 2 := by
  have hk : ξ ^ 2 ≤ K ^ 2 := by
    have hs := mul_self_le_mul_self (abs_nonneg ξ) hξ
    nlinarith [sq_abs ξ]
  have hx : 0 ≤ ξ ^ 2 := sq_nonneg ξ
  have hfour : 0 ≤ ξ ^ 4 := by positivity
  rw [abs_mul, abs_of_nonneg hfour]
  have ht : ξ ^ 4 = ξ ^ 2 * ξ ^ 2 := by ring
  rw [ht]
  calc
    |D| * (ξ ^ 2 * ξ ^ 2) ≤ |D| * (K ^ 2 * ξ ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk hx) (abs_nonneg D)
    _ = |D| * K ^ 2 * ξ ^ 2 := by ring

/-- The third-order coefficient-gradient symbol is also controlled on a
bounded wave-number window. -/
theorem edp079_acoustic_cubic_bound
    (J K ξ : ℝ) (hξ : |ξ| ≤ K) :
    |J * ξ ^ 3| ≤ |J| * K * ξ ^ 2 := by
  have hpow : ξ ^ 3 = ξ * ξ ^ 2 := by ring
  rw [hpow, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ξ)]
  calc
    |J| * (|ξ| * ξ ^ 2) ≤ |J| * (K * ξ ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hξ (sq_nonneg ξ)) (abs_nonneg J)
    _ = |J| * K * ξ ^ 2 := by ring

/-- Relative bound against the positive spatial part of the acoustic symbol.
No relative estimate against the full symbol is claimed on its cone. -/
theorem edp079_acoustic_biharmonic_relative_bound
    (D C K ξ η : ℝ) (hξ : |ξ| ≤ K) (hsmall : |D| * K ^ 2 ≤ η * C) :
    |D * ξ ^ 4| ≤ η * C * ξ ^ 2 :=
  (edp079_acoustic_biharmonic_bound D K ξ hξ).trans
    (mul_le_mul_of_nonneg_right hsmall (sq_nonneg ξ))

#print axioms edp079_acoustic_weak_flux
#print axioms edp079_acoustic_weak_strong_flux
#print axioms edp079_acoustic_strong_flux
#print axioms edp079_acoustic_strong_background
#print axioms edp079_acoustic_background_stiffness
#print axioms edp079_acoustic_speed_exists
#print axioms edp079_acoustic_speed_hasDerivAt
#print axioms edp079_acoustic_stiffness_negative_at_zero_slope
#print axioms edp079_acoustic_equal_endpoints_nonpositive
#print axioms edp079_acoustic_no_global_positive_speed
#print axioms edp079_acoustic_equal_endpoints_degeneracy
#print axioms edp079_acoustic_clamped_background_example
#print axioms edp079_acoustic_clamped_positive_region
#print axioms edp079_acoustic_clamped_metric_degeneracy
#print axioms edp079_acoustic_metric_inverse
#print axioms edp079_acoustic_metric_signature
#print axioms edp079_acoustic_metric_volume
#print axioms edp079_acoustic_metric_quadratic
#print axioms edp079_acoustic_symbol_metric
#print axioms edp079_acoustic_cone
#print axioms edp079_acoustic_wave_box_divergence
#print axioms edp079_acoustic_wave_box_correction
#print axioms edp079_acoustic_residual_metric_split
#print axioms edp079_acoustic_correction_bound
#print axioms edp079_acoustic_residual_metric_error_bound
#print axioms edp079_acoustic_local_energy_identity
#print axioms edp079_acoustic_local_energy_full
#print axioms edp079_acoustic_energy_production_bound
#print axioms edp079_acoustic_local_energy_full_bound
#print axioms edp079_acoustic_integrated_production_bound
#print axioms edp079_acoustic_energy_integral_hasDerivAt
#print axioms edp079_acoustic_energy_gronwall
#print axioms edp079_acoustic_fields_energy_gronwall
#print axioms edp079_acoustic_biharmonic_bound
#print axioms edp079_acoustic_cubic_bound
#print axioms edp079_acoustic_biharmonic_relative_bound

end EDP079

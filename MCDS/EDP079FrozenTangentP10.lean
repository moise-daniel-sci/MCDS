module

public import MCDS.EDP079AcousticMetricP10

@[expose] public section

namespace EDP079

/-- Sum of the weak tangent densities for two quadrature jets.  The mixed
terms cancel; this is a frozen-coefficient calculation, not a spectral
statement for a bounded domain. -/
theorem edp079_frozen_tangent_quadratures
    (ε c ξ s t : ℝ) (p w : ℝ → ℝ) (x : ℝ)
    (hst : s ^ 2 + t ^ 2 = 1) :
    (ε * (-ξ ^ 2 * t) ^ 2 +
      edp079IndurationTangentDensity c p w
        (fun _ => -ξ * s) (fun _ => -ξ ^ 2 * t)
        (fun _ => -ξ * s) (fun _ => -ξ ^ 2 * t) x) +
    (ε * (-ξ ^ 2 * s) ^ 2 +
      edp079IndurationTangentDensity c p w
        (fun _ => ξ * t) (fun _ => -ξ ^ 2 * s)
        (fun _ => ξ * t) (fun _ => -ξ ^ 2 * s) x) =
      edp079AcousticA c (w x) * ξ ^ 2 +
        edp079AcousticD ε c (p x) * ξ ^ 4 := by
  simp only [edp079IndurationTangentDensity, edp079AcousticA, edp079AcousticD]
  calc
    _ = (c * (w x) ^ 2 * ξ ^ 2 +
        (ε + c * (p x) ^ 2) * ξ ^ 4) * (s ^ 2 + t ^ 2) := by ring
    _ = _ := by rw [hst]; ring

/-- At any point with nonzero curvature, positive bending and induration
give a strictly positive frozen spatial symbol at every nonzero frequency.
The constant depends on the background at that point. -/
theorem edp079_frozen_tangent_symbol_coercive
    (ε c : ℝ) (p w : ℝ → ℝ) (x : ℝ)
    (hε : 0 < ε) (hc : 0 < c) (hw : w x ≠ 0) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ ξ : ℝ,
      μ * (ξ ^ 2 + ξ ^ 4) ≤
        edp079AcousticA c (w x) * ξ ^ 2 +
          edp079AcousticD ε c (p x) * ξ ^ 4 := by
  have hA : 0 < edp079AcousticA c (w x) := by
    exact mul_pos hc (sq_pos_of_ne_zero hw)
  have hD : 0 < edp079AcousticD ε c (p x) := by
    exact add_pos_of_pos_of_nonneg hε (mul_nonneg hc.le (sq_nonneg _))
  let μ := min (edp079AcousticA c (w x)) (edp079AcousticD ε c (p x))
  refine ⟨μ, lt_min hA hD, ?_⟩
  intro ξ
  have h2 := mul_le_mul_of_nonneg_right
    (min_le_left (edp079AcousticA c (w x)) (edp079AcousticD ε c (p x)))
    (sq_nonneg ξ)
  have h4 := mul_le_mul_of_nonneg_right
    (min_le_right (edp079AcousticA c (w x)) (edp079AcousticD ε c (p x)))
    (show 0 ≤ ξ ^ 4 by positivity)
  dsimp [μ]
  nlinarith

/-- The pointwise weak-density calculation inherits the frozen symbol
coercivity. It does not assert coercivity for arbitrary unrelated jets. -/
theorem edp079_frozen_tangent_quadratures_coercive
    (ε c : ℝ) (p w : ℝ → ℝ) (x : ℝ)
    (hε : 0 < ε) (hc : 0 < c) (hw : w x ≠ 0) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ ξ s t : ℝ, s ^ 2 + t ^ 2 = 1 →
      μ * (ξ ^ 2 + ξ ^ 4) ≤
        (ε * (-ξ ^ 2 * t) ^ 2 +
          edp079IndurationTangentDensity c p w
            (fun _ => -ξ * s) (fun _ => -ξ ^ 2 * t)
            (fun _ => -ξ * s) (fun _ => -ξ ^ 2 * t) x) +
        (ε * (-ξ ^ 2 * s) ^ 2 +
          edp079IndurationTangentDensity c p w
            (fun _ => ξ * t) (fun _ => -ξ ^ 2 * s)
            (fun _ => ξ * t) (fun _ => -ξ ^ 2 * s) x) := by
  obtain ⟨μ, hμ, hbound⟩ :=
    edp079_frozen_tangent_symbol_coercive ε c p w x hε hc hw
  refine ⟨μ, hμ, ?_⟩
  intro ξ s t hst
  rw [edp079_frozen_tangent_quadratures ε c ξ s t p w x hst]
  exact hbound ξ

/-- The earlier clamped polynomial has both positive acoustic stiffness and
nonzero curvature at one interior point.  Its jets are compatible, but no
stationary PDE or boundary spectrum is claimed. -/
theorem edp079_frozen_tangent_clamped_example :
    ∃ u p w r : ℝ → ℝ,
      u 0 = 0 ∧ u 1 = 0 ∧ p 0 = 0 ∧ p 1 = 0 ∧
      (∀ x, HasDerivAt u (p x) x ∧ HasDerivAt p (w x) x ∧
        HasDerivAt w (r x) x) ∧
      w (1 / 4) ≠ 0 ∧
      0 < edp079AcousticStiffness (edp079AcousticA 1 (w (1 / 4)))
        (2 * (w (1 / 4) ^ 2 + p (1 / 4) * r (1 / 4)))
        (2 * (w (1 / 4) ^ 2 + p (1 / 4) * r (1 / 4))) ∧
      ∃ μ : ℝ, 0 < μ ∧ ∀ ξ : ℝ,
        μ * (ξ ^ 2 + ξ ^ 4) ≤
          edp079AcousticA 1 (w (1 / 4)) * ξ ^ 2 +
            edp079AcousticD 1 1 (p (1 / 4)) * ξ ^ 4 := by
  let u : ℝ → ℝ := fun x => x ^ 2 / 2 - x ^ 3 + x ^ 4 / 2
  let p : ℝ → ℝ := fun x => x - 3 * x ^ 2 + 2 * x ^ 3
  let w : ℝ → ℝ := fun x => 1 - 6 * x + 6 * x ^ 2
  let r : ℝ → ℝ := fun x => -6 + 12 * x
  have hw : w (1 / 4) ≠ 0 := by norm_num [w]
  refine ⟨u, p, w, r, ?_, ?_, ?_, ?_, ?_, hw, ?_, ?_⟩
  · norm_num [u]
  · norm_num [u]
  · norm_num [p]
  · norm_num [p]
  · intro x
    have hu := ((((hasDerivAt_id x).pow 2).div_const 2).sub
      ((hasDerivAt_id x).pow 3)).add (((hasDerivAt_id x).pow 4).div_const 2)
    have hp := (((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 2).const_mul 3)).add
      (((hasDerivAt_id x).pow 3).const_mul 2))
    have hw' := ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul 6)).add
      (((hasDerivAt_id x).pow 2).const_mul 6)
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
    · convert hw' using 1
      · funext z
        rfl
      · simp [r]
        ring
  · norm_num [edp079AcousticStiffness, edp079AcousticA, p, w, r]
  · exact edp079_frozen_tangent_symbol_coercive 1 1 p w (1 / 4)
      (by norm_num) (by norm_num) hw

#print axioms edp079_frozen_tangent_quadratures
#print axioms edp079_frozen_tangent_symbol_coercive
#print axioms edp079_frozen_tangent_quadratures_coercive
#print axioms edp079_frozen_tangent_clamped_example

end EDP079

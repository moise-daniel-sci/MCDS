module

public import MCDS.EDP079StationaryForcedP10

@[expose] public section

open MeasureTheory

namespace EDP079

/-- Spatially integrated, source-subtracted residual for a perturbation of
the stationary background and an affine potential force. -/
noncomputable def edp079ForcedPerturbationResidual
    (L a ρ ν γ ε κ c v₀ v₁ : ℝ)
    (h ht htt hx hxx hxt φ φx φxx : ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L,
    edp079ContinuousWeakResidualDensity ρ ν γ ε κ c (fun z => v₀ + v₁ * z)
      (fun y => edp079StationaryU L a y + τ * h y)
      (fun y => τ * ht y) (fun y => τ * htt y)
      (fun y => edp079StationaryP L a y + τ * hx y)
      (fun y => edp079StationaryW L a y + τ * hxx y)
      (fun y => τ * hxt y) φ φx φxx x -
      edp079StationarySource L a ε κ c (fun z => v₀ + v₁ * z) x * φ x

/-- Weak tangent density about the stationary background. -/
def edp079ForcedPerturbationTangent
    (L a ρ ν γ ε κ c v₁ : ℝ)
    (h ht htt hx hxx hxt φ φx φxx : ℝ → ℝ) (x : ℝ) : ℝ :=
  ρ * htt x * φ x + ν * hxt x * φx x + γ * ht x * φ x +
    ε * hxx x * φxx x + κ * hx x * φ x - v₁ * h x * φ x +
    edp079IndurationTangentDensity c (edp079StationaryP L a)
      (edp079StationaryW L a) hx hxx φx φxx x

/-- For continuous perturbation jets and tests, the full integrated
source-subtracted residual is an exact cubic polynomial in the perturbation
parameter. The potential force is explicitly restricted to affine forces. -/
theorem edp079_forced_perturbation_integral_expansion
    (L a ρ ν γ ε κ c v₀ v₁ : ℝ)
    (h ht htt hx hxx hxt φ φx φxx : ℝ → ℝ)
    (hh : Continuous h) (hht : Continuous ht) (hhtt : Continuous htt)
    (hhx : Continuous hx) (hhxx : Continuous hxx) (hhxt : Continuous hxt)
    (hφ : Continuous φ) (hφx : Continuous φx) (hφxx : Continuous φxx) :
    ∀ τ : ℝ,
      edp079ForcedPerturbationResidual L a ρ ν γ ε κ c v₀ v₁
          h ht htt hx hxx hxt φ φx φxx τ =
        edp079ForcedPerturbationResidual L a ρ ν γ ε κ c v₀ v₁
          h ht htt hx hxx hxt φ φx φxx 0 +
        τ * (∫ x in (0 : ℝ)..L,
          edp079ForcedPerturbationTangent L a ρ ν γ ε κ c v₁
            h ht htt hx hxx hxt φ φx φxx x) +
        τ ^ 2 * (∫ x in (0 : ℝ)..L,
          edp079IndurationTangentRemainder c 0 (edp079StationaryP L a)
            (edp079StationaryW L a) hx hxx φx φxx x) +
        τ ^ 3 * (∫ x in (0 : ℝ)..L,
          (edp079IndurationTangentRemainder c 1 (edp079StationaryP L a)
            (edp079StationaryW L a) hx hxx φx φxx x -
           edp079IndurationTangentRemainder c 0 (edp079StationaryP L a)
            (edp079StationaryW L a) hx hxx φx φxx x)) := by
  let base : ℝ → ℝ := fun x =>
    edp079ContinuousWeakResidualDensity ρ ν γ ε κ c (fun z => v₀ + v₁ * z)
      (edp079StationaryU L a) (fun _ => 0) (fun _ => 0)
      (edp079StationaryP L a) (edp079StationaryW L a) (fun _ => 0) φ φx φxx x -
      edp079StationarySource L a ε κ c (fun z => v₀ + v₁ * z) x * φ x
  let tangent := edp079ForcedPerturbationTangent L a ρ ν γ ε κ c v₁
    h ht htt hx hxx hxt φ φx φxx
  let rem0 := edp079IndurationTangentRemainder c 0 (edp079StationaryP L a)
    (edp079StationaryW L a) hx hxx φx φxx
  let rem1 : ℝ → ℝ := fun x =>
    edp079IndurationTangentRemainder c 1 (edp079StationaryP L a)
      (edp079StationaryW L a) hx hxx φx φxx x - rem0 x
  have hb : IntervalIntegrable base volume 0 L := by
    apply Continuous.intervalIntegrable
    dsimp [base, edp079ContinuousWeakResidualDensity,
      edp079ContinuousIndurationFirstVariationDensity, edp079StationarySource,
      edp079StationaryU, edp079StationaryP, edp079StationaryW,
      edp079StationaryR, edp079StationaryS]
    fun_prop
  have hd : IntervalIntegrable tangent volume 0 L := by
    apply Continuous.intervalIntegrable
    unfold tangent edp079ForcedPerturbationTangent edp079IndurationTangentDensity
      edp079StationaryP edp079StationaryW
    fun_prop
  have hr0 : IntervalIntegrable rem0 volume 0 L := by
    apply Continuous.intervalIntegrable
    unfold rem0 edp079IndurationTangentRemainder edp079StationaryP edp079StationaryW
    fun_prop
  have hr1 : IntervalIntegrable rem1 volume 0 L := by
    apply Continuous.intervalIntegrable
    dsimp [rem1, rem0, edp079IndurationTangentRemainder,
      edp079StationaryP, edp079StationaryW]
    fun_prop
  have hex (τ x : ℝ) :
      edp079ContinuousWeakResidualDensity ρ ν γ ε κ c (fun z => v₀ + v₁ * z)
        (fun y => edp079StationaryU L a y + τ * h y)
        (fun y => τ * ht y) (fun y => τ * htt y)
        (fun y => edp079StationaryP L a y + τ * hx y)
        (fun y => edp079StationaryW L a y + τ * hxx y)
        (fun y => τ * hxt y) φ φx φxx x -
        edp079StationarySource L a ε κ c (fun z => v₀ + v₁ * z) x * φ x =
      base x + τ * tangent x + τ ^ 2 * rem0 x + τ ^ 3 * rem1 x := by
    simp only [base, tangent, rem0, rem1, edp079ContinuousWeakResidualDensity_apply,
      edp079ForcedPerturbationTangent, edp079IndurationTangentDensity,
      edp079IndurationTangentRemainder]
    ring
  intro τ
  unfold edp079ForcedPerturbationResidual
  simp_rw [hex]
  rw [intervalIntegral.integral_add
      ((hb.add (hd.const_mul τ)).add (hr0.const_mul (τ ^ 2)))
      (hr1.const_mul (τ ^ 3)),
    intervalIntegral.integral_add (hb.add (hd.const_mul τ)) (hr0.const_mul (τ ^ 2)),
    intervalIntegral.integral_add hb (hd.const_mul τ)]
  simp [tangent, rem0, rem1]

/-- The complete source-subtracted integrated residual is differentiable at
the forced background. The tangent includes inertia, damping, transport,
bending, affine potential and induration. -/
theorem edp079_forced_perturbation_integral_hasDerivAt
    (L a ρ ν γ ε κ c v₀ v₁ : ℝ)
    (h ht htt hx hxx hxt φ φx φxx : ℝ → ℝ)
    (hh : Continuous h) (hht : Continuous ht) (hhtt : Continuous htt)
    (hhx : Continuous hx) (hhxx : Continuous hxx) (hhxt : Continuous hxt)
    (hφ : Continuous φ) (hφx : Continuous φx) (hφxx : Continuous φxx) :
    HasDerivAt
      (edp079ForcedPerturbationResidual L a ρ ν γ ε κ c v₀ v₁
        h ht htt hx hxx hxt φ φx φxx)
      (∫ x in (0 : ℝ)..L,
        edp079ForcedPerturbationTangent L a ρ ν γ ε κ c v₁
          h ht htt hx hxx hxt φ φx φxx x) 0 := by
  let R := edp079ForcedPerturbationResidual L a ρ ν γ ε κ c v₀ v₁
    h ht htt hx hxx hxt φ φx φxx
  let D := ∫ x in (0 : ℝ)..L,
    edp079ForcedPerturbationTangent L a ρ ν γ ε κ c v₁
      h ht htt hx hxx hxt φ φx φxx x
  let R₀ := ∫ x in (0 : ℝ)..L,
    edp079IndurationTangentRemainder c 0 (edp079StationaryP L a)
      (edp079StationaryW L a) hx hxx φx φxx x
  let R₁ := ∫ x in (0 : ℝ)..L,
    (edp079IndurationTangentRemainder c 1 (edp079StationaryP L a)
      (edp079StationaryW L a) hx hxx φx φxx x -
     edp079IndurationTangentRemainder c 0 (edp079StationaryP L a)
      (edp079StationaryW L a) hx hxx φx φxx x)
  have heq : R = fun τ => R 0 + τ * D + τ ^ 2 * R₀ + τ ^ 3 * R₁ := by
    funext τ
    exact edp079_forced_perturbation_integral_expansion L a ρ ν γ ε κ c v₀ v₁
      h ht htt hx hxx hxt φ φx φxx hh hht hhtt hhx hhxx hhxt hφ hφx hφxx τ
  change HasDerivAt R D 0
  rw [heq]
  have hd := ((((hasDerivAt_const 0 (R 0)).add ((hasDerivAt_id 0).mul_const D)).add
    (((hasDerivAt_id 0).pow 2).mul_const R₀)).add
    (((hasDerivAt_id 0).pow 3).mul_const R₁))
  convert hd using 1
  · funext τ
    rfl
  · simp

/-- The source-subtracted residual vanishes at the stationary background
for smooth clamped tests. -/
theorem edp079_forced_perturbation_residual_zero
    (L a ρ ν γ ε κ c v₀ v₁ : ℝ)
    (h ht htt hx hxx hxt φ φx φxx : ℝ → ℝ)
    (hφ : ∀ x, HasDerivAt φ (φx x) x)
    (hφx : ∀ x, HasDerivAt φx (φxx x) x)
    (hφxx : Continuous φxx)
    (hφ0 : φ 0 = 0) (hφL : φ L = 0)
    (hφx0 : φx 0 = 0) (hφxL : φx L = 0) :
    edp079ForcedPerturbationResidual L a ρ ν γ ε κ c v₀ v₁
      h ht htt hx hxx hxt φ φx φxx 0 = 0 := by
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun x => (hφ x).continuousAt
  have hφxc : Continuous φx := continuous_iff_continuousAt.2 fun x => (hφx x).continuousAt
  have hV : Continuous (fun z : ℝ => v₀ + v₁ * z) := by fun_prop
  have hb : IntervalIntegrable
      (edp079ContinuousWeakResidualDensity ρ ν γ ε κ c (fun z => v₀ + v₁ * z)
        (edp079StationaryU L a) (fun _ => 0) (fun _ => 0)
        (edp079StationaryP L a) (edp079StationaryW L a) (fun _ => 0) φ φx φxx)
      volume 0 L := by
    apply Continuous.intervalIntegrable
    unfold edp079ContinuousWeakResidualDensity edp079ContinuousIndurationFirstVariationDensity
      edp079StationaryU edp079StationaryP edp079StationaryW
    fun_prop
  have hs : IntervalIntegrable
      (fun x => edp079StationarySource L a ε κ c (fun z => v₀ + v₁ * z) x * φ x)
      volume 0 L :=
    ((edp079_stationary_source_continuous L a ε κ c _ hV).mul hφc).intervalIntegrable 0 L
  unfold edp079ForcedPerturbationResidual
  simp only [zero_mul, add_zero]
  rw [intervalIntegral.integral_sub hb hs,
    edp079_stationary_forced_weak_equation L a ρ ν γ ε κ c _ hV φ φx φxx
      hφ hφx hφxx hφ0 hφL hφx0 hφxL, sub_self]

/-- Along each fixed continuous perturbation direction, the integrated
nonlinear remainder is bounded quadratically for small parameter values. -/
theorem edp079_forced_perturbation_remainder_bound
    (L a ρ ν γ ε κ c v₀ v₁ : ℝ)
    (h ht htt hx hxx hxt φ φx φxx : ℝ → ℝ)
    (hh : Continuous h) (hht : Continuous ht) (hhtt : Continuous htt)
    (hhx : Continuous hx) (hhxx : Continuous hxx) (hhxt : Continuous hxt)
    (hφ : Continuous φ) (hφx : Continuous φx) (hφxx : Continuous φxx) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, |τ| ≤ 1 →
      |edp079ForcedPerturbationResidual L a ρ ν γ ε κ c v₀ v₁
          h ht htt hx hxx hxt φ φx φxx τ -
        (edp079ForcedPerturbationResidual L a ρ ν γ ε κ c v₀ v₁
          h ht htt hx hxx hxt φ φx φxx 0 +
          τ * (∫ x in (0 : ℝ)..L,
            edp079ForcedPerturbationTangent L a ρ ν γ ε κ c v₁
              h ht htt hx hxx hxt φ φx φxx x))| ≤ C * τ ^ 2 := by
  let R := edp079ForcedPerturbationResidual L a ρ ν γ ε κ c v₀ v₁
    h ht htt hx hxx hxt φ φx φxx
  let D := ∫ x in (0 : ℝ)..L,
    edp079ForcedPerturbationTangent L a ρ ν γ ε κ c v₁
      h ht htt hx hxx hxt φ φx φxx x
  let R₀ := ∫ x in (0 : ℝ)..L,
    edp079IndurationTangentRemainder c 0 (edp079StationaryP L a)
      (edp079StationaryW L a) hx hxx φx φxx x
  let R₁ := ∫ x in (0 : ℝ)..L,
    (edp079IndurationTangentRemainder c 1 (edp079StationaryP L a)
      (edp079StationaryW L a) hx hxx φx φxx x -
     edp079IndurationTangentRemainder c 0 (edp079StationaryP L a)
      (edp079StationaryW L a) hx hxx φx φxx x)
  refine ⟨|R₀| + |R₁|, add_nonneg (abs_nonneg _) (abs_nonneg _), ?_⟩
  intro τ hτ
  change |R τ - (R 0 + τ * D)| ≤ (|R₀| + |R₁|) * τ ^ 2
  have heq : R τ = R 0 + τ * D + τ ^ 2 * R₀ + τ ^ 3 * R₁ :=
    edp079_forced_perturbation_integral_expansion L a ρ ν γ ε κ c v₀ v₁
      h ht htt hx hxx hxt φ φx φxx hh hht hhtt hhx hhxx hhxt hφ hφx hφxx τ
  have hdiff : R τ - (R 0 + τ * D) = τ ^ 2 * R₀ + τ ^ 3 * R₁ := by
    rw [heq]
    ring
  have hpow : |τ| ^ 3 ≤ |τ| ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg |τ|) (sub_nonneg.mpr hτ)]
  have hmul := mul_le_mul_of_nonneg_right hpow (abs_nonneg R₁)
  rw [hdiff]
  calc
    |τ ^ 2 * R₀ + τ ^ 3 * R₁| ≤ |τ ^ 2 * R₀| + |τ ^ 3 * R₁| := abs_add_le _ _
    _ = |τ| ^ 2 * |R₀| + |τ| ^ 3 * |R₁| := by rw [abs_mul, abs_mul, abs_pow, abs_pow]
    _ ≤ (|R₀| + |R₁|) * τ ^ 2 := by
      rw [sq_abs] at hmul ⊢
      nlinarith

/-- A uniform, deliberately conservative slope bound for the unit-interval
clamped polynomial background. -/
theorem edp079_stationary_unit_slope_bound (a x : ℝ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    edp079StationaryP 1 a x ^ 2 ≤ 4 * a ^ 2 := by
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ 1 := hx.2
  have hp0 : 0 ≤ x * (1 - x) := mul_nonneg hx0 (sub_nonneg.mpr hx1)
  have hp1 : x * (1 - x) ≤ 1 := by nlinarith [sq_nonneg (x - 1 / 2)]
  have hz : |1 - 2 * x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hpz : x * (1 - x) * |1 - 2 * x| ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hz hp0
    nlinarith
  have habs : |edp079StationaryP 1 a x| ≤ 2 * |a| := by
    have hm := mul_le_mul_of_nonneg_left hpz (show 0 ≤ 2 * |a| by positivity)
    have heq : |edp079StationaryP 1 a x| =
        (2 * |a|) * (x * (1 - x) * |1 - 2 * x|) := by
      simp [edp079StationaryP, abs_mul, abs_of_nonneg hx0,
        abs_of_nonneg (sub_nonneg.mpr hx1)]
      ring
    rw [heq]
    nlinarith
  nlinarith [abs_nonneg a, abs_nonneg (edp079StationaryP 1 a x),
    sq_abs a, sq_abs (edp079StationaryP 1 a x)]

/-- Small enough background amplitude gives a uniform positive lower
bound for the bending–induration tangent density on the entire interval.
This pointwise estimate alone is not a dynamical stability theorem. -/
theorem edp079_stationary_unit_tangent_coercive
    (a ε c : ℝ) (hx hxx : ℝ → ℝ) (hc : 0 ≤ c)
    (hsmall : 12 * c * a ^ 2 < ε) :
    0 < ε - 12 * c * a ^ 2 ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        (ε - 12 * c * a ^ 2) * (hxx x) ^ 2 ≤
          ε * (hxx x) ^ 2 +
            edp079IndurationTangentDensity c (edp079StationaryP 1 a)
              (edp079StationaryW 1 a) hx hxx hx hxx x := by
  refine ⟨sub_pos.mpr hsmall, ?_⟩
  intro x hxi
  rw [edp079_bending_induration_tangent_square]
  have hp := edp079_stationary_unit_slope_bound a x hxi
  have hp' := mul_le_mul_of_nonneg_left hp hc
  have hdiff : 0 ≤ (12 * c * a ^ 2 -
      3 * c * (edp079StationaryP 1 a x) ^ 2) * (hxx x) ^ 2 :=
    mul_nonneg (by nlinarith) (sq_nonneg _)
  have hsquare : 0 ≤ c *
      (edp079StationaryW 1 a x * hx x +
        2 * edp079StationaryP 1 a x * hxx x) ^ 2 :=
    mul_nonneg hc (sq_nonneg _)
  nlinarith

/-- Integrated coercivity of the bending–induration form for continuous
spatial jets on the unit interval. -/
theorem edp079_stationary_unit_integrated_tangent_coercive
    (a ε c : ℝ) (hx hxx : ℝ → ℝ) (hhx : Continuous hx)
    (hhxx : Continuous hxx) (hc : 0 ≤ c) (hsmall : 12 * c * a ^ 2 < ε) :
    (ε - 12 * c * a ^ 2) * (∫ x in (0 : ℝ)..1, (hxx x) ^ 2) ≤
      ∫ x in (0 : ℝ)..1,
        ε * (hxx x) ^ 2 +
          edp079IndurationTangentDensity c (edp079StationaryP 1 a)
            (edp079StationaryW 1 a) hx hxx hx hxx x := by
  have hl : IntervalIntegrable
      (fun x => (ε - 12 * c * a ^ 2) * (hxx x) ^ 2) volume 0 1 :=
    ((hhxx.pow 2).const_mul _).intervalIntegrable 0 1
  have hr : IntervalIntegrable
      (fun x => ε * (hxx x) ^ 2 +
        edp079IndurationTangentDensity c (edp079StationaryP 1 a)
          (edp079StationaryW 1 a) hx hxx hx hxx x) volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold edp079IndurationTangentDensity edp079StationaryP edp079StationaryW
    fun_prop
  have hi := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hl hr
    (edp079_stationary_unit_tangent_coercive a ε c hx hxx hc hsmall).2
  simpa only [intervalIntegral.integral_const_mul] using hi

/-- A nonzero stationary forcing and a globally coercive tangent occur
simultaneously for explicit parameters. -/
theorem edp079_stationary_forced_coercive_example :
    edp079StationaryU 1 1 (1 / 2) ≠ 0 ∧
    edp079StationarySource 1 1 13 0 1 (fun _ => 0) 0 = 320 ∧
    ∀ (hx hxx : ℝ → ℝ) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      (hxx x) ^ 2 ≤ 13 * (hxx x) ^ 2 +
        edp079IndurationTangentDensity 1 (edp079StationaryP 1 1)
          (edp079StationaryW 1 1) hx hxx hx hxx x := by
  refine ⟨edp079_stationary_nontrivial (by norm_num) (by norm_num), ?_, ?_⟩
  · norm_num [edp079StationarySource, edp079StationaryU, edp079StationaryP,
      edp079StationaryW, edp079StationaryR, edp079StationaryS]
  · intro hx hxx x hxi
    have h := (edp079_stationary_unit_tangent_coercive 1 13 1 hx hxx
      (by norm_num) (by norm_num)).2 x hxi
    norm_num at h
    exact h

#print axioms edp079_forced_perturbation_integral_expansion
#print axioms edp079_forced_perturbation_integral_hasDerivAt
#print axioms edp079_forced_perturbation_residual_zero
#print axioms edp079_forced_perturbation_remainder_bound
#print axioms edp079_stationary_unit_slope_bound
#print axioms edp079_stationary_unit_tangent_coercive
#print axioms edp079_stationary_unit_integrated_tangent_coercive
#print axioms edp079_stationary_forced_coercive_example

end EDP079

module

public import MCDS.EDP079GalerkinLimit

@[expose] public section

open MeasureTheory

namespace EDP079

/-- Variation of the induration residual about a prescribed background. -/
def edp079IndurationTangentDensity
    (c : ℝ) (ux uxx hx hxx phix phixx : ℝ → ℝ) (x : ℝ) : ℝ :=
  c * ((uxx x) ^ 2 * hx x + 2 * ux x * uxx x * hxx x) * phix x +
    c * (2 * ux x * uxx x * hx x + (ux x) ^ 2 * hxx x) * phixx x

/-- Exact quadratic remainder of the induration residual. -/
def edp079IndurationTangentRemainder
    (c τ : ℝ) (ux uxx hx hxx phix phixx : ℝ → ℝ) (x : ℝ) : ℝ :=
  c * (ux x * (hxx x) ^ 2 + 2 * hx x * uxx x * hxx x +
      τ * hx x * (hxx x) ^ 2) * phix x +
    c * (uxx x * (hx x) ^ 2 + 2 * ux x * hx x * hxx x +
      τ * (hx x) ^ 2 * hxx x) * phixx x

/-- The residual increment is its linearization plus an exact quadratic
remainder, without any regularity assumption on the functions. -/
theorem edp079_induration_tangent_exact
    (c τ : ℝ) (ux uxx hx hxx phix phixx : ℝ → ℝ) (x : ℝ) :
    edp079ContinuousIndurationFirstVariationDensity c
        (fun y => ux y + τ * hx y) (fun y => uxx y + τ * hxx y) phix phixx x =
      edp079ContinuousIndurationFirstVariationDensity c ux uxx phix phixx x +
        τ * edp079IndurationTangentDensity c ux uxx hx hxx phix phixx x +
        τ ^ 2 * edp079IndurationTangentRemainder c τ ux uxx hx hxx phix phixx x := by
  simp only [edp079ContinuousIndurationFirstVariationDensity_apply,
    edp079IndurationTangentDensity, edp079IndurationTangentRemainder]
  ring

/-- The exact tangent is the directional derivative of the existing
induration residual density. -/
theorem edp079_induration_tangent_hasDerivAt
    (c : ℝ) (ux uxx hx hxx phix phixx : ℝ → ℝ) (x : ℝ) :
    HasDerivAt
      (fun τ => edp079ContinuousIndurationFirstVariationDensity c
        (fun y => ux y + τ * hx y) (fun y => uxx y + τ * hxx y) phix phixx x)
      (edp079IndurationTangentDensity c ux uxx hx hxx phix phixx x) 0 := by
  have hp := (hasDerivAt_const 0 (ux x)).add ((hasDerivAt_id 0).mul_const (hx x))
  have hw := (hasDerivAt_const 0 (uxx x)).add ((hasDerivAt_id 0).mul_const (hxx x))
  have h := (((((hasDerivAt_const 0 c).mul hp).mul (hw.pow 2)).mul_const (phix x)).add
    ((((hasDerivAt_const 0 c).mul (hp.pow 2)).mul hw).mul_const (phixx x)))
  convert h using 1
  · funext τ
    simp [edp079ContinuousIndurationFirstVariationDensity, Pi.add_apply,
      Pi.mul_apply, Pi.pow_apply]
  · simp [edp079IndurationTangentDensity, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
    ring

/-- The integrated induration residual has the same directional derivative
when the finitely many polynomial coefficients are integrable. -/
theorem edp079_induration_integral_tangent_hasDerivAt
    (L c : ℝ) (ux uxx hx hxx phix phixx : ℝ → ℝ)
    (hbase : IntervalIntegrable
      (edp079ContinuousIndurationFirstVariationDensity c ux uxx phix phixx) volume 0 L)
    (htangent : IntervalIntegrable
      (edp079IndurationTangentDensity c ux uxx hx hxx phix phixx) volume 0 L)
    (hrem0 : IntervalIntegrable
      (edp079IndurationTangentRemainder c 0 ux uxx hx hxx phix phixx) volume 0 L)
    (hrem1 : IntervalIntegrable
      (fun x => edp079IndurationTangentRemainder c 1 ux uxx hx hxx phix phixx x -
        edp079IndurationTangentRemainder c 0 ux uxx hx hxx phix phixx x) volume 0 L) :
    HasDerivAt
      (fun τ => ∫ x in (0 : ℝ)..L,
        edp079ContinuousIndurationFirstVariationDensity c
          (fun y => ux y + τ * hx y) (fun y => uxx y + τ * hxx y) phix phixx x)
      (∫ x in (0 : ℝ)..L, edp079IndurationTangentDensity c ux uxx hx hxx phix phixx x) 0 := by
  let base : ℝ → ℝ := edp079ContinuousIndurationFirstVariationDensity c ux uxx phix phixx
  let tangent : ℝ → ℝ := edp079IndurationTangentDensity c ux uxx hx hxx phix phixx
  let rem0 : ℝ → ℝ := edp079IndurationTangentRemainder c 0 ux uxx hx hxx phix phixx
  let rem1 : ℝ → ℝ := fun x => edp079IndurationTangentRemainder c 1 ux uxx hx hxx phix phixx x -
    edp079IndurationTangentRemainder c 0 ux uxx hx hxx phix phixx x
  have hex (τ x : ℝ) :
      edp079ContinuousIndurationFirstVariationDensity c
          (fun y => ux y + τ * hx y) (fun y => uxx y + τ * hxx y) phix phixx x =
        base x + τ * tangent x + τ ^ 2 * rem0 x + τ ^ 3 * rem1 x := by
    rw [edp079_induration_tangent_exact]
    simp only [base, tangent, rem0, rem1, edp079IndurationTangentRemainder]
    ring
  have hpoly (τ : ℝ) :
      (∫ x in (0 : ℝ)..L, edp079ContinuousIndurationFirstVariationDensity c
        (fun y => ux y + τ * hx y) (fun y => uxx y + τ * hxx y) phix phixx x) =
        (∫ x in (0 : ℝ)..L, base x) + τ * (∫ x in (0 : ℝ)..L, tangent x) +
          τ ^ 2 * (∫ x in (0 : ℝ)..L, rem0 x) +
          τ ^ 3 * (∫ x in (0 : ℝ)..L, rem1 x) := by
    simp_rw [hex]
    rw [intervalIntegral.integral_add
        ((hbase.add (htangent.const_mul τ)).add (hrem0.const_mul (τ ^ 2)))
        (hrem1.const_mul (τ ^ 3)),
      intervalIntegral.integral_add (hbase.add (htangent.const_mul τ))
        (hrem0.const_mul (τ ^ 2)),
      intervalIntegral.integral_add hbase (htangent.const_mul τ)]
    simp only [intervalIntegral.integral_const_mul]
    rfl
  have hd :=
    ((((hasDerivAt_const 0 (∫ x in (0 : ℝ)..L, base x)).add
      ((hasDerivAt_id 0).mul_const (∫ x in (0 : ℝ)..L, tangent x))).add
      (((hasDerivAt_id 0).pow 2).mul_const (∫ x in (0 : ℝ)..L, rem0 x))).add
      (((hasDerivAt_id 0).pow 3).mul_const (∫ x in (0 : ℝ)..L, rem1 x)))
  convert hd using 1
  · funext τ
    simpa [Pi.add_apply, Pi.pow_apply] using hpoly τ
  · simp [tangent]

/-- The linearized induration form is symmetric in perturbation and test. -/
theorem edp079_induration_tangent_symmetric
    (c : ℝ) (ux uxx hx hxx phix phixx : ℝ → ℝ) (x : ℝ) :
    edp079IndurationTangentDensity c ux uxx hx hxx phix phixx x =
      edp079IndurationTangentDensity c ux uxx phix phixx hx hxx x := by
  simp only [edp079IndurationTangentDensity]
  ring

/-- Directional linearization of the full existing weak residual density.
The potential force is assumed differentiable at the background value. -/
theorem edp079_weak_residual_tangent_hasDerivAt
    (ρ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (u ut utt ux uxx uxt h ht htt hx hxx hxt phi phix phixx : ℝ → ℝ)
    (x Vsecond : ℝ) (hV : HasDerivAt Vprime Vsecond (u x)) :
    HasDerivAt
      (fun τ => edp079ContinuousWeakResidualDensity ρ ν γ ε κ c Vprime
        (fun y => u y + τ * h y) (fun y => ut y + τ * ht y)
        (fun y => utt y + τ * htt y) (fun y => ux y + τ * hx y)
        (fun y => uxx y + τ * hxx y) (fun y => uxt y + τ * hxt y)
        phi phix phixx x)
      (ρ * htt x * phi x + ν * hxt x * phix x + γ * ht x * phi x +
        ε * hxx x * phixx x + κ * hx x * phi x - Vsecond * h x * phi x +
        edp079IndurationTangentDensity c ux uxx hx hxx phix phixx x) 0 := by
  have hl (a b : ℝ) : HasDerivAt (fun τ : ℝ => a + τ * b) b 0 := by
    convert (hasDerivAt_const 0 a).add ((hasDerivAt_id 0).mul_const b) using 1
    · rfl
    · simp
  have hVp : HasDerivAt Vprime Vsecond ((fun τ : ℝ => u x + τ * h x) 0) := by
    simpa using hV
  have hpot := (hVp.comp 0 (hl (u x) (h x))).mul_const (phi x)
  have hi := edp079_induration_tangent_hasDerivAt c ux uxx hx hxx phix phixx x
  have h1 := ((hl (utt x) (htt x)).const_mul ρ).mul_const (phi x)
  have h2 := ((hl (uxt x) (hxt x)).const_mul ν).mul_const (phix x)
  have h3 := ((hl (ut x) (ht x)).const_mul γ).mul_const (phi x)
  have h4 := ((hl (uxx x) (hxx x)).const_mul ε).mul_const (phixx x)
  have h5 := ((hl (ux x) (hx x)).const_mul κ).mul_const (phi x)
  have hr := (((((h1.add h2).add h3).add h4).add h5).sub hpot).add hi
  convert hr using 1
  · funext τ
    simp [edp079ContinuousWeakResidualDensity, Pi.add_apply]

/-- Square completion for the pointwise bending and induration tangent. -/
theorem edp079_bending_induration_tangent_square
    (ε c : ℝ) (ux uxx hx hxx : ℝ → ℝ) (x : ℝ) :
    ε * (hxx x) ^ 2 +
        edp079IndurationTangentDensity c ux uxx hx hxx hx hxx x =
      c * (uxx x * hx x + 2 * ux x * hxx x) ^ 2 +
        (ε - 3 * c * (ux x) ^ 2) * (hxx x) ^ 2 := by
  simp only [edp079IndurationTangentDensity]
  ring

/-- A quantitative background bound ensures nonnegativity of the
pointwise bending–induration tangent form. -/
theorem edp079_bending_induration_tangent_nonneg
    (ε c : ℝ) (ux uxx hx hxx : ℝ → ℝ) (x : ℝ)
    (hc : 0 ≤ c) (hε : 3 * c * (ux x) ^ 2 ≤ ε) :
    0 ≤ ε * (hxx x) ^ 2 +
      edp079IndurationTangentDensity c ux uxx hx hxx hx hxx x := by
  rw [edp079_bending_induration_tangent_square]
  exact add_nonneg (mul_nonneg hc (sq_nonneg _))
    (mul_nonneg (sub_nonneg.mpr hε) (sq_nonneg _))

/-- Positive quartic energy does not make the pointwise tangent form positive
at every background, even after including bending. -/
theorem edp079_induration_tangent_negative_direction
    (ε c p w : ℝ) (hw : w ≠ 0) (h : ε < 3 * c * p ^ 2) :
    ε * (-w) ^ 2 + c * (w ^ 2 * (2 * p) ^ 2 +
      4 * p * w * (2 * p) * (-w) + p ^ 2 * (-w) ^ 2) < 0 := by
  have hsq : 0 < w ^ 2 := sq_pos_of_ne_zero hw
  have hn : (ε - 3 * c * p ^ 2) * w ^ 2 < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.mpr h) hsq
  nlinarith

/-- For a background with nonzero curvature and nonnegative induration,
the pointwise positivity threshold is sharp. -/
theorem edp079_bending_induration_tangent_nonneg_iff
    (ε c p w : ℝ) (hc : 0 ≤ c) (hw : w ≠ 0) :
    (∀ a b : ℝ, 0 ≤ ε * b ^ 2 +
      c * (w ^ 2 * a ^ 2 + 4 * p * w * a * b + p ^ 2 * b ^ 2)) ↔
      3 * c * p ^ 2 ≤ ε := by
  constructor
  · intro h
    by_contra hn
    have hneg := edp079_induration_tangent_negative_direction ε c p w hw (lt_of_not_ge hn)
    exact (not_lt_of_ge (h (2 * p) (-w))) hneg
  · intro h a b
    have hs : 0 ≤ c * (w * a + 2 * p * b) ^ 2 +
        (ε - 3 * c * p ^ 2) * b ^ 2 :=
      add_nonneg (mul_nonneg hc (sq_nonneg _))
        (mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _))
    nlinarith

#print axioms edp079_induration_tangent_exact
#print axioms edp079_induration_tangent_hasDerivAt
#print axioms edp079_induration_integral_tangent_hasDerivAt
#print axioms edp079_induration_tangent_symmetric
#print axioms edp079_weak_residual_tangent_hasDerivAt
#print axioms edp079_bending_induration_tangent_square
#print axioms edp079_bending_induration_tangent_nonneg
#print axioms edp079_induration_tangent_negative_direction
#print axioms edp079_bending_induration_tangent_nonneg_iff

end EDP079

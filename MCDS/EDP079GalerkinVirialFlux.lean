module

public import MCDS.EDP079GalerkinP3Physical

@[expose] public section

open MeasureTheory

namespace EDP079

private noncomputable def fluxL2 (L : ℝ) (f : ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ x in (0 : ℝ)..L, f x ^ 2)

private theorem flux_weighted_cauchy_schwarz {L K : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K)
    {k f g : ℝ → ℝ} (hk : ContinuousOn k (Set.uIcc 0 L))
    (hf : ContinuousOn f (Set.uIcc 0 L)) (hg : ContinuousOn g (Set.uIcc 0 L))
    (hbound : ∀ x ∈ Set.Icc 0 L, |k x| ≤ K) :
    |∫ x in (0 : ℝ)..L, k x * f x * g x| ≤ K * fluxL2 L f * fluxL2 L g := by
  have hm : (∫ x in (0 : ℝ)..L, (k x * f x) ^ 2) ≤
      ∫ x in (0 : ℝ)..L, K ^ 2 * f x ^ 2 := by
    apply intervalIntegral.integral_mono_on hL ((hk.mul hf).pow 2).intervalIntegrable
      (((hf.pow 2).const_mul (K ^ 2)).intervalIntegrable)
    intro x hx
    change (k x * f x) ^ 2 ≤ K ^ 2 * f x ^ 2
    rw [mul_pow, ← sq_abs (k x)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hbound x hx) 2)
      (sq_nonneg _)
  rw [intervalIntegral.integral_const_mul] at hm
  have hs := Real.sqrt_le_sqrt hm
  rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK] at hs
  exact (edp079_interval_integral_cauchy_schwarz hL _ _ (hk.mul hf) hg).trans
    (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _))

/-- Integrating `(a b³)'` removes the fourth power without a curvature trace. -/
private theorem flux_curvature_square_norm {L A : ℝ} (hL : 0 ≤ L) (hA : 0 ≤ A)
    {a b q : ℝ → ℝ} (ha : ContinuousOn a (Set.uIcc 0 L))
    (hb : ContinuousOn b (Set.uIcc 0 L)) (hq : ContinuousOn q (Set.uIcc 0 L))
    (ha' : ∀ x, HasDerivAt a (b x) x) (hb' : ∀ x, HasDerivAt b (q x) x)
    (ha0 : a 0 = 0) (haL : a L = 0) (hbound : ∀ x ∈ Set.Icc 0 L, |a x| ≤ A) :
    fluxL2 L (fun x => b x ^ 2) ≤ 3 * A * fluxL2 L q := by
  have hb₃ : ∀ x, HasDerivAt (fun y => b y ^ 3) (3 * b x ^ 2 * q x) x := by
    intro x
    simpa [Pi.pow_def] using (hb' x).pow 3
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (hb.pow 3) ha (fun x _ => hb₃ x) (fun x _ => ha' x)
    ((((hb.pow 2).const_mul 3).mul hq).intervalIntegrable) hb.intervalIntegrable
  have hid : fluxL2 L (fun x => b x ^ 2) ^ 2 =
      -(3 * ∫ x in (0 : ℝ)..L, a x * b x ^ 2 * q x) := by
    calc
      _ = ∫ x in (0 : ℝ)..L, (b x ^ 2) ^ 2 :=
        Real.sq_sqrt (intervalIntegral.integral_nonneg hL (fun _ _ => sq_nonneg _))
      _ = ∫ x in (0 : ℝ)..L, b x ^ 3 * b x := by
        apply intervalIntegral.integral_congr
        intro x _
        ring
      _ = -(∫ x in (0 : ℝ)..L, (3 * b x ^ 2 * q x) * a x) := by
        simpa only [Pi.pow_apply, ha0, haL, mul_zero, sub_self, zero_sub] using hibp
      _ = _ := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1
        apply intervalIntegral.integral_congr
        intro x _
        ring
  have hcs := flux_weighted_cauchy_schwarz hL hA ha (hb.pow 2) hq hbound
  let B := fluxL2 L (fun x => b x ^ 2)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  rcases hB.eq_or_lt with h | h
  · change B ≤ _
    rw [← h]
    exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  · suffices B * B ≤ B * (3 * A * fluxL2 L q) from le_of_mul_le_mul_left this h
    change B ^ 2 = _ at hid
    change |∫ x in (0 : ℝ)..L, a x * b x ^ 2 * q x| ≤ A * B * fluxL2 L q at hcs
    linarith only [hid, hcs,
      neg_abs_le (∫ x in (0 : ℝ)..L, a x * b x ^ 2 * q x)]

/-- The curvature bound and the third derivative control the fourth power
of the curvature, using the clamped slope at both endpoints. -/
theorem edp079Galerkin_curvature_fourth_power_bound {L : ℝ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (trajectory : ∀ N, EDP079GalerkinTrajectory N) (n : ℕ) (t U : ℝ)
    (hU : (∫ x in (0 : ℝ)..L,
      edp079GalerkinApproximationXX (family.finite n).toGalerkinFamily
        ((trajectory n).d t) x ^ 2) ≤ U) :
    (∫ x in (0 : ℝ)..L,
      edp079GalerkinApproximationXX (family.finite n).toGalerkinFamily
        ((trajectory n).d t) x ^ 4) ≤
      9 * L * U * (∫ x in (0 : ℝ)..L,
        edp079SpectralEigenApproximationXXX (family.finite n) ((trajectory n).d t) x ^ 2) := by
  let F := (family.finite n).toGalerkinFamily
  let v := (trajectory n).d t
  let a := edp079GalerkinApproximationX F v
  let b := edp079GalerkinApproximationXX F v
  let q := edp079SpectralEigenApproximationXXX (family.finite n) v
  let A := Real.sqrt (L * U)
  have ha : ContinuousOn a (Set.uIcc 0 L) :=
    edp079GalerkinApproximationX_continuousOn (family.finite n).toEDP079IntervalIndependentGalerkinFamily v
  have hb : ContinuousOn b (Set.uIcc 0 L) :=
    edp079GalerkinApproximationXX_continuousOn (family.finite n).toEDP079IntervalIndependentGalerkinFamily v
  have hq : ContinuousOn q (Set.uIcc 0 L) :=
    edp079SpectralEigenApproximationXXX_continuousOn (family.finite n) v
  have ha' := edp079GalerkinApproximationX_hasDerivAt F v
  have ha0 := edp079GalerkinApproximationX_zero_left F v
  have hab : ∀ x ∈ Set.Icc 0 L, |a x| ≤ A :=
    edp079_clamped_poincare_pointwise_L2 a b U hL.le
      (by simpa only [Set.uIcc_of_le hL.le] using ha)
      (by simpa only [Set.uIcc_of_le hL.le] using hb) (fun x _ => ha' x) hU ha0
  have hU0 : 0 ≤ U :=
    (intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)).trans hU
  have hquartic := flux_curvature_square_norm hL.le (Real.sqrt_nonneg (L * U)) ha hb hq ha'
    (edp079SpectralEigenApproximationXX_hasDerivAt (family.finite n) v)
    ha0 (edp079GalerkinApproximationX_zero_right F v) hab
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) hquartic 2
  dsimp only [fluxL2] at hs
  rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hL.le hU0),
    Real.sq_sqrt (intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)),
    Real.sq_sqrt (intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _))] at hs
  change (∫ x in (0 : ℝ)..L, b x ^ 4) ≤ 9 * L * U * ∫ x in (0 : ℝ)..L, q x ^ 2
  have heq : (∫ x in (0 : ℝ)..L, (b x ^ 2) ^ 2) =
      ∫ x in (0 : ℝ)..L, b x ^ 4 := by
    apply intervalIntegral.integral_congr
    intro x _
    ring
  rw [heq] at hs
  nlinarith

#print axioms edp079Galerkin_curvature_fourth_power_bound

/-- The complete induration force is bounded by the `H¹` seminorm of any
Galerkin test, using one spatial derivative of curvature. -/
theorem edp079_induration_gradient_dual_bound {L : ℝ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (trajectory : ∀ N, EDP079GalerkinTrajectory N) (n : ℕ) (t c U : ℝ)
    (d : EDP079GalerkinCoefficients n)
    (hU : (∫ x in (0 : ℝ)..L,
      edp079GalerkinApproximationXX (family.finite n).toGalerkinFamily
        ((trajectory n).d t) x ^ 2) ≤ U) :
    let F := (family.finite n).toGalerkinFamily
    let v := (trajectory n).d t
    |(∫ x in (0 : ℝ)..L, c * edp079GalerkinApproximationX F v x *
        edp079GalerkinApproximationXX F v x ^ 2 * edp079GalerkinApproximationX F d x) +
      (∫ x in (0 : ℝ)..L, c * edp079GalerkinApproximationX F v x ^ 2 *
        edp079GalerkinApproximationXX F v x * edp079GalerkinApproximationXX F d x)| ≤
      4 * |c| * L * U *
        Real.sqrt (∫ x in (0 : ℝ)..L,
          (edp079SpectralEigenApproximationXXX (family.finite n) v x) ^ 2) *
        Real.sqrt (∫ x in (0 : ℝ)..L, (edp079GalerkinApproximationX F d x) ^ 2) := by
  let F := (family.finite n).toGalerkinFamily
  let v := (trajectory n).d t
  let a := edp079GalerkinApproximationX F v
  let b := edp079GalerkinApproximationXX F v
  let q := edp079SpectralEigenApproximationXXX (family.finite n) v
  let p := edp079GalerkinApproximationX F d
  let r := edp079GalerkinApproximationXX F d
  let A := Real.sqrt (L * U)
  have ha : ContinuousOn a (Set.uIcc 0 L) :=
    edp079GalerkinApproximationX_continuousOn (family.finite n).toEDP079IntervalIndependentGalerkinFamily v
  have hb : ContinuousOn b (Set.uIcc 0 L) :=
    edp079GalerkinApproximationXX_continuousOn (family.finite n).toEDP079IntervalIndependentGalerkinFamily v
  have hq : ContinuousOn q (Set.uIcc 0 L) :=
    edp079SpectralEigenApproximationXXX_continuousOn (family.finite n) v
  have hp : ContinuousOn p (Set.uIcc 0 L) :=
    edp079GalerkinApproximationX_continuousOn (family.finite n).toEDP079IntervalIndependentGalerkinFamily d
  have ha' := edp079GalerkinApproximationX_hasDerivAt F v
  have ha0 := edp079GalerkinApproximationX_zero_left F v
  have hab : ∀ x ∈ Set.Icc 0 L, |a x| ≤ A :=
    edp079_clamped_poincare_pointwise_L2 a b U hL.le
      (by simpa only [Set.uIcc_of_le hL.le] using ha)
      (by simpa only [Set.uIcc_of_le hL.le] using hb) (fun x _ => ha' x) hU ha0
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hA_sq : A ^ 2 = L * U := Real.sq_sqrt (mul_nonneg hL.le
    ((intervalIntegral.integral_nonneg hL.le (fun x _ => sq_nonneg (b x))).trans hU))
  have hquartic := flux_curvature_square_norm hL.le hA ha hb hq ha'
    (edp079SpectralEigenApproximationXX_hasDerivAt (family.finite n) v)
    ha0 (edp079GalerkinApproximationX_zero_right F v) hab
  have hfirst := flux_weighted_cauchy_schwarz hL.le (mul_nonneg (abs_nonneg c) hA)
    (ha.const_mul c) (hb.pow 2) hp (fun x hx => by
      simpa only [abs_mul] using mul_le_mul_of_nonneg_left (hab x hx) (abs_nonneg c))
  have hcrit := flux_weighted_cauchy_schwarz hL.le (mul_nonneg (abs_nonneg c) (sq_nonneg A))
    ((ha.pow 2).const_mul c) hq hp (fun x hx => by
      simpa only [Pi.pow_apply, abs_mul, abs_pow] using mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (hab x hx) 2) (abs_nonneg c))
  have hP₀ : 0 ≤ fluxL2 L p := Real.sqrt_nonneg _
  have hibp := edp079Galerkin_induration_second_flux_integration_by_parts (family.finite n) c v d
  change (∫ x in (0 : ℝ)..L, c * a x ^ 2 * b x * r x) =
    -2 * (∫ x in (0 : ℝ)..L, c * a x * b x ^ 2 * p x) -
      (∫ x in (0 : ℝ)..L, c * a x ^ 2 * q x * p x) at hibp
  change |(∫ x in (0 : ℝ)..L, c * a x * b x ^ 2 * p x) +
    (∫ x in (0 : ℝ)..L, c * a x ^ 2 * b x * r x)| ≤
      4 * |c| * L * U * fluxL2 L q * fluxL2 L p
  rw [hibp]
  calc
    _ = |-( (∫ x in (0 : ℝ)..L, c * a x * b x ^ 2 * p x) +
        (∫ x in (0 : ℝ)..L, c * a x ^ 2 * q x * p x))| := by
      congr 1
      ring
    _ = |(∫ x in (0 : ℝ)..L, c * a x * b x ^ 2 * p x) +
        (∫ x in (0 : ℝ)..L, c * a x ^ 2 * q x * p x)| := abs_neg _
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hfirst hcrit)
    _ ≤ (|c| * A * (3 * A * fluxL2 L q) * fluxL2 L p) +
          (|c| * A ^ 2 * fluxL2 L q * fluxL2 L p) := by
      exact add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hquartic (mul_nonneg (abs_nonneg c) hA)) hP₀) le_rfl
    _ = 4 * |c| * A ^ 2 * fluxL2 L q * fluxL2 L p := by ring
    _ = _ := by rw [hA_sq]; ring

/-- The bending force acts on a clamped Galerkin test through its first
derivative when the displacement has a square-integrable third derivative. -/
theorem edp079_bending_gradient_dual_bound {L : ℝ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L) {n : ℕ}
    (v d : EDP079GalerkinCoefficients n) :
    |∫ x in (0 : ℝ)..L,
      edp079GalerkinApproximationXX (family.finite n).toGalerkinFamily v x *
        edp079GalerkinApproximationXX (family.finite n).toGalerkinFamily d x| ≤
      Real.sqrt (∫ x in (0 : ℝ)..L,
        (edp079SpectralEigenApproximationXXX (family.finite n) v x) ^ 2) *
      Real.sqrt (∫ x in (0 : ℝ)..L,
        (edp079GalerkinApproximationX (family.finite n).toGalerkinFamily d x) ^ 2) := by
  let F := (family.finite n).toGalerkinFamily
  let b := edp079GalerkinApproximationXX F v
  let q := edp079SpectralEigenApproximationXXX (family.finite n) v
  let p := edp079GalerkinApproximationX F d
  let r := edp079GalerkinApproximationXX F d
  have hb : ContinuousOn b (Set.uIcc 0 L) :=
    edp079GalerkinApproximationXX_continuousOn (family.finite n).toEDP079IntervalIndependentGalerkinFamily v
  have hq : ContinuousOn q (Set.uIcc 0 L) :=
    edp079SpectralEigenApproximationXXX_continuousOn (family.finite n) v
  have hp : ContinuousOn p (Set.uIcc 0 L) :=
    edp079GalerkinApproximationX_continuousOn (family.finite n).toEDP079IntervalIndependentGalerkinFamily d
  have hr : ContinuousOn r (Set.uIcc 0 L) :=
    edp079GalerkinApproximationXX_continuousOn (family.finite n).toEDP079IntervalIndependentGalerkinFamily d
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hb hp
    (fun x _ => edp079SpectralEigenApproximationXX_hasDerivAt (family.finite n) v x)
    (fun x _ => edp079GalerkinApproximationX_hasDerivAt F d x)
    hq.intervalIntegrable hr.intervalIntegrable
  change (∫ x in (0 : ℝ)..L, b x * r x) =
    b L * p L - b 0 * p 0 - (∫ x in (0 : ℝ)..L, q x * p x) at hibp
  have hp0 : p 0 = 0 := edp079GalerkinApproximationX_zero_left F d
  have hpL : p L = 0 := edp079GalerkinApproximationX_zero_right F d
  have heq : (∫ x in (0 : ℝ)..L, b x * r x) =
      -(∫ x in (0 : ℝ)..L, q x * p x) := by
    simpa only [hp0, hpL, mul_zero, sub_self, zero_sub] using hibp
  change |∫ x in (0 : ℝ)..L, b x * r x| ≤
    Real.sqrt (∫ x in (0 : ℝ)..L, q x ^ 2) *
      Real.sqrt (∫ x in (0 : ℝ)..L, p x ^ 2)
  rw [heq, abs_neg]
  exact edp079_interval_integral_cauchy_schwarz hL.le q p hq hp

#print axioms edp079_bending_gradient_dual_bound

/-- Bending and cubic induration together are controlled in the dual of
the gradient seminorm, with an explicit curvature-dependent constant. -/
theorem edp079_elastic_gradient_dual_bound {L : ℝ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (trajectory : ∀ N, EDP079GalerkinTrajectory N) (n : ℕ) (t ε c U : ℝ)
    (d : EDP079GalerkinCoefficients n)
    (hU : (∫ x in (0 : ℝ)..L,
      edp079GalerkinApproximationXX (family.finite n).toGalerkinFamily
        ((trajectory n).d t) x ^ 2) ≤ U) :
    let F := (family.finite n).toGalerkinFamily
    let v := (trajectory n).d t
    |ε * (∫ x in (0 : ℝ)..L, edp079GalerkinApproximationXX F v x *
        edp079GalerkinApproximationXX F d x) +
      ((∫ x in (0 : ℝ)..L, c * edp079GalerkinApproximationX F v x *
        edp079GalerkinApproximationXX F v x ^ 2 * edp079GalerkinApproximationX F d x) +
       (∫ x in (0 : ℝ)..L, c * edp079GalerkinApproximationX F v x ^ 2 *
        edp079GalerkinApproximationXX F v x * edp079GalerkinApproximationXX F d x))| ≤
      (|ε| + 4 * |c| * L * U) *
        Real.sqrt (∫ x in (0 : ℝ)..L,
          (edp079SpectralEigenApproximationXXX (family.finite n) v x) ^ 2) *
        Real.sqrt (∫ x in (0 : ℝ)..L, (edp079GalerkinApproximationX F d x) ^ 2) := by
  have hb := edp079_bending_gradient_dual_bound hL family ((trajectory n).d t) d
  have hn := edp079_induration_gradient_dual_bound hL family trajectory n t c U d hU
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ |ε| * (Real.sqrt (∫ x in (0 : ℝ)..L,
          (edp079SpectralEigenApproximationXXX (family.finite n) ((trajectory n).d t) x) ^ 2) *
        Real.sqrt (∫ x in (0 : ℝ)..L,
          (edp079GalerkinApproximationX (family.finite n).toGalerkinFamily d x) ^ 2)) +
        4 * |c| * L * U *
          Real.sqrt (∫ x in (0 : ℝ)..L,
            (edp079SpectralEigenApproximationXXX (family.finite n) ((trajectory n).d t) x) ^ 2) *
          Real.sqrt (∫ x in (0 : ℝ)..L,
            (edp079GalerkinApproximationX (family.finite n).toGalerkinFamily d x) ^ 2) := by
      rw [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hb (abs_nonneg ε)) hn
    _ = _ := by ring

#print axioms edp079_elastic_gradient_dual_bound

/-- Signed upper bound on the two physical induration fluxes for the half-spectral
test. The curvature budget `U` and the A2 norm estimate are only needed at `(n,t)`. -/
theorem edp079_virial_flux_bound {L : ℝ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (trajectory : ∀ N, EDP079GalerkinTrajectory N) (n : ℕ) (t c U C₃ : ℝ)
    (hU : (∫ x in (0 : ℝ)..L,
      edp079GalerkinApproximationXX (family.finite n).toGalerkinFamily
        ((trajectory n).d t) x ^ 2) ≤ U)
    (hA2 : Real.sqrt (∫ x in (0 : ℝ)..L,
      (edp079SpectralEigenApproximationXXX (family.finite n) ((trajectory n).d t) x) ^ 2) ≤
        C₃ * edp079P3SpectralX family trajectory n t) :
    let F := (family.finite n).toGalerkinFamily
    let v := (trajectory n).d t
    let d := edp079SpectralHalfTestCoefficients family v;
    -((∫ x in (0 : ℝ)..L, c * edp079GalerkinApproximationX F v x *
        edp079GalerkinApproximationXX F v x ^ 2 * edp079GalerkinApproximationX F d x) +
      (∫ x in (0 : ℝ)..L, c * edp079GalerkinApproximationX F v x ^ 2 *
        edp079GalerkinApproximationXX F v x * edp079GalerkinApproximationXX F d x)) ≤
      4 * |c| * L * U * C₃ * edp079P3SpectralX family trajectory n t ^ 2 := by
  let v := (trajectory n).d t
  let d := edp079SpectralHalfTestCoefficients family v
  let q := edp079SpectralEigenApproximationXXX (family.finite n) v
  let p := edp079GalerkinApproximationX (family.finite n).toGalerkinFamily d
  let X := edp079P3SpectralX family trajectory n t
  have hU₀ : 0 ≤ U :=
    (intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)).trans hU
  have hC : 0 ≤ 4 * |c| * L * U := by positivity
  have hdual := edp079_induration_gradient_dual_bound hL family trajectory n t c U d hU
  have hP : fluxL2 L p ≤ X := edp079SpectralHalf_test_gradient_norm_le hL family v
  change fluxL2 L q ≤ C₃ * X at hA2
  have hP₀ : 0 ≤ fluxL2 L p := Real.sqrt_nonneg _
  have hQ₀ : 0 ≤ fluxL2 L q := Real.sqrt_nonneg _
  calc
    _ ≤ _ := (neg_le_abs _).trans hdual
    _ ≤ 4 * |c| * L * U * (C₃ * X) * X :=
      mul_le_mul (mul_le_mul_of_nonneg_left hA2 hC) hP hP₀
        (mul_nonneg hC (hQ₀.trans hA2))
    _ = _ := by ring

#print axioms edp079_induration_gradient_dual_bound
#print axioms edp079_virial_flux_bound

end EDP079

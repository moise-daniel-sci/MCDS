module

public import MCDS.EDP079InfiniteSpectrumBridgeP10

@[expose] public section

open MeasureTheory Polynomial

namespace EDP079

/-- Fourier coefficient responsible for the high-mode curvature coupling.
This identity alone does not formalize the clamped-mode asymptotics. -/
theorem edp079_induration_fourier_witness :
    (∫ x in (0 : ℝ)..1,
      (2 * x * (1 - x) * (1 - 2 * x)) ^ 2 * Real.cos (4 * Real.pi * x)) =
      9 * (5 - 2 * Real.pi ^ 2) / (16 * Real.pi ^ 6) := by
  let k : ℝ := 4 * Real.pi
  let p : Polynomial ℝ := 16 * X ^ 6 - 48 * X ^ 5 + 52 * X ^ 4 -
    24 * X ^ 3 + 4 * X ^ 2
  let a : Polynomial ℝ :=
    C (k ^ 5) * p.derivative - C (k ^ 3) * p.derivative.derivative.derivative +
      C k * p.derivative.derivative.derivative.derivative.derivative
  let b : Polynomial ℝ :=
    C (k ^ 6) * p - C (k ^ 4) * p.derivative.derivative +
      C (k ^ 2) * p.derivative.derivative.derivative.derivative -
      p.derivative.derivative.derivative.derivative.derivative.derivative
  let F : ℝ → ℝ := fun x => a.eval x * Real.cos (k*x) + b.eval x * Real.sin (k*x)
  have hF (x : ℝ) : HasDerivAt F
      (k ^ 7 * ((2 * x * (1 - x) * (1 - 2 * x)) ^ 2 *
        Real.cos (4 * Real.pi * x))) x := by
    have ha := a.hasDerivAt x
    have hb := b.hasDerivAt x
    have hc := ((hasDerivAt_id x).const_mul k).cos
    have hs := ((hasDerivAt_id x).const_mul k).sin
    have h := (ha.mul hc).add (hb.mul hs)
    convert h using 1
    · rfl
    · simp [a, b, p, k, Polynomial.derivative_add, Polynomial.derivative_sub,
        Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.eval_add,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow]
      ring
  have hi : IntervalIntegrable
      (fun x : ℝ => k ^ 7 * ((2 * x * (1 - x) * (1 - 2 * x)) ^ 2 *
        Real.cos (4 * Real.pi * x))) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) hi
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  have hs4 : Real.sin (4 * Real.pi) = 0 := by
    simpa using Real.sin_nat_mul_pi 4
  have hc4 : Real.cos (4 * Real.pi) = 1 := by
    convert Real.cos_nat_mul_pi 4 using 1; norm_num
  rw [intervalIntegral.integral_const_mul] at h
  simp [F, a, b, p, k, Polynomial.derivative_add, Polynomial.derivative_sub,
    Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, hs4, hc4] at h
  have h_integrand (x : ℝ) :
      (2 * x * (1 - x) * (1 - 2 * x)) ^ 2 * Real.cos (4 * Real.pi * x) =
        2 ^ 2 * x ^ 2 * (1 - x) ^ 2 * (1 - 2 * x) ^ 2 *
          Real.cos (x * 4 * Real.pi) := by
    have hx : 4 * Real.pi * x = x * 4 * Real.pi := by ring
    rw [hx]
    ring
  simp_rw [h_integrand] at h
  field_simp [hp]
  apply (mul_left_inj' hp).mp
  linear_combination (1 / 1024 : ℝ) * h

#print axioms edp079_induration_fourier_witness

end EDP079

module

public import MCDS.EDP079TwoModeVirialP10

@[expose] public section

open Polynomial MeasureTheory

namespace EDP079

noncomputable def edp079VirialWitnessU : ℝ[X] :=
  17 * X^2 - 218 * X^3 + 2275 * X^4 - 15164 * X^5 +
    62230 * X^6 - 161924 * X^7 + 272636 * X^8 - 296340 * X^9 +
    200838 * X^10 - 77220 * X^11 + 12870 * X^12

noncomputable def edp079VirialWitnessV : ℝ[X] :=
  7323320 * X^2 - 176553570 * X^3 + 1865792892 * X^4 - 11120272534 * X^5 +
    41267578382 * X^6 - 99834935368 * X^7 + 160079250142 * X^8 -
    168745696680 * X^9 + 112414491816 * X^10 - 42908374080 * X^11 +
    7151395680 * X^12

noncomputable def edp079VirialWitnessBasis2 : ℝ[X] :=
  5 * X^2 - 104 * X^3 + 805 * X^4 - 3278 * X^5 + 7822 * X^6 -
    11312 * X^7 + 9758 * X^8 - 4620 * X^9 + 924 * X^10

noncomputable def edp079VirialWitnessBasis3 : ℝ[X] :=
  8 * X^2 - 244 * X^3 + 2846 * X^4 - 18012 * X^5 + 69582 * X^6 -
    172956 * X^7 + 282324 * X^8 - 300960 * X^9 + 201762 * X^10 -
    77220 * X^11 + 12870 * X^12

/-- The rational test belongs to the same explicit polynomial space as the
profile. This does not identify it with the Ritz square-root test. -/
theorem edp079_virial_witness_test_in_span :
    edp079VirialWitnessV = 88607 * edp079VirialWitnessU +
      416109 * edp079VirialWitnessBasis2 + 467057 * edp079VirialWitnessBasis3 := by
  dsimp [edp079VirialWitnessU, edp079VirialWitnessV,
    edp079VirialWitnessBasis2, edp079VirialWitnessBasis3]
  ring

theorem edp079_virial_witness_basis_clamped :
    edp079VirialWitnessBasis2.eval 0 = 0 ∧ edp079VirialWitnessBasis2.eval 1 = 0 ∧
    edp079VirialWitnessBasis2.derivative.eval 0 = 0 ∧
    edp079VirialWitnessBasis2.derivative.eval 1 = 0 ∧
    edp079VirialWitnessBasis3.eval 0 = 0 ∧ edp079VirialWitnessBasis3.eval 1 = 0 ∧
    edp079VirialWitnessBasis3.derivative.eval 0 = 0 ∧
    edp079VirialWitnessBasis3.derivative.eval 1 = 0 := by
  norm_num [edp079VirialWitnessBasis2, edp079VirialWitnessBasis3,
    Polynomial.derivative_add, Polynomial.derivative_sub,
    Polynomial.derivative_mul, Polynomial.derivative_pow]

/-- The three clamped witness functions have independent coefficients. -/
theorem edp079_virial_witness_basis_independent
    (a b c : ℝ)
    (h : C a * edp079VirialWitnessU + C b * edp079VirialWitnessBasis2 +
      C c * edp079VirialWitnessBasis3 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h₁ := congrArg (fun p : ℝ[X] => p.eval (1 / 2)) h
  have h₂ := congrArg (fun p : ℝ[X] => p.eval (1 / 3)) h
  have h₃ := congrArg (fun p : ℝ[X] => p.eval (1 / 4)) h
  norm_num [edp079VirialWitnessU, edp079VirialWitnessBasis2,
    edp079VirialWitnessBasis3] at h₁ h₂ h₃
  constructor
  · linarith
  constructor <;> linarith

def edp079VirialWitnessUSlope (x : ℝ) : ℝ :=
  34*x - 654*x^2 + 9100*x^3 - 75820*x^4 + 373380*x^5 -
    1133468*x^6 + 2181088*x^7 - 2667060*x^8 + 2008380*x^9 -
    849420*x^10 + 154440*x^11

def edp079VirialWitnessUCurve (x : ℝ) : ℝ :=
  34 - 1308*x + 27300*x^2 - 303280*x^3 + 1866900*x^4 -
    6800808*x^5 + 15267616*x^6 - 21336480*x^7 + 18075420*x^8 -
    8494200*x^9 + 1698840*x^10

def edp079VirialWitnessVSlope (x : ℝ) : ℝ :=
  14646640*x - 529660710*x^2 + 7463171568*x^3 - 55601362670*x^4 +
    247605470292*x^5 - 698844547576*x^6 + 1280634001136*x^7 -
    1518711270120*x^8 + 1124144918160*x^9 - 471992114880*x^10 +
    85816748160*x^11

def edp079VirialWitnessVCurve (x : ℝ) : ℝ :=
  14646640 - 1059321420*x + 22389514704*x^2 - 222405450680*x^3 +
    1238027351460*x^4 - 4193067285456*x^5 + 8964438007952*x^6 -
    12149690160960*x^7 + 10117304263440*x^8 - 4719921148800*x^9 +
    943984229760*x^10

theorem edp079_virial_witness_polynomial_derivatives (x : ℝ) :
    edp079VirialWitnessU.derivative.eval x = edp079VirialWitnessUSlope x ∧
    edp079VirialWitnessU.derivative.derivative.eval x = edp079VirialWitnessUCurve x ∧
    edp079VirialWitnessV.derivative.eval x = edp079VirialWitnessVSlope x ∧
    edp079VirialWitnessV.derivative.derivative.eval x = edp079VirialWitnessVCurve x := by
  simp [edp079VirialWitnessU, edp079VirialWitnessV,
    edp079VirialWitnessUSlope, edp079VirialWitnessUCurve,
    edp079VirialWitnessVSlope, edp079VirialWitnessVCurve,
    Polynomial.derivative_add, Polynomial.derivative_sub,
    Polynomial.derivative_mul, Polynomial.derivative_pow]
  all_goals (try ring_nf; simp_all)

theorem edp079_virial_witness_clamped :
    edp079VirialWitnessU.eval 0 = 0 ∧ edp079VirialWitnessU.eval 1 = 0 ∧
    edp079VirialWitnessU.derivative.eval 0 = 0 ∧
    edp079VirialWitnessU.derivative.eval 1 = 0 ∧
    edp079VirialWitnessV.eval 0 = 0 ∧ edp079VirialWitnessV.eval 1 = 0 ∧
    edp079VirialWitnessV.derivative.eval 0 = 0 ∧
    edp079VirialWitnessV.derivative.eval 1 = 0 := by
  simp only [edp079_virial_witness_polynomial_derivatives]
  norm_num [edp079VirialWitnessU, edp079VirialWitnessV,
    edp079VirialWitnessUSlope, edp079VirialWitnessVSlope]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- Exact mass of the profile in the compact rational certificate. -/
theorem edp079_virial_witness_mass :
    (∫ x in (0 : ℝ)..1, (edp079VirialWitnessU.eval x) ^ 2) =
      (369019 : ℝ) / 5624190 := by
  conv_lhs =>
    congr
    ext x
    simp only [edp079VirialWitnessU, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
    ring_nf
  repeat' first
    | rw [intervalIntegral.integral_add]
    | rw [intervalIntegral.integral_sub]
    | rw [intervalIntegral.integral_mul_const]
  all_goals first
    | solve | norm_num [integral_pow]
    | solve | apply Continuous.intervalIntegrable; fun_prop

theorem edp079_virial_witness_mass_bound :
    (∫ x in (0 : ℝ)..1, (edp079VirialWitnessU.eval x) ^ 2) <
      (13 / 50 : ℝ) ^ 2 := by
  rw [edp079_virial_witness_mass]
  norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- Exact squared curvature of the same clamped profile. -/
theorem edp079_virial_witness_curvature :
    (∫ x in (0 : ℝ)..1, (edp079VirialWitnessUCurve x) ^ 2) =
      (3767668 : ℝ) / 74613 := by
  conv_lhs =>
    congr
    ext x
    dsimp [edp079VirialWitnessUCurve]
    ring_nf
  repeat' first
    | rw [intervalIntegral.integral_add]
    | rw [intervalIntegral.integral_sub]
    | rw [intervalIntegral.integral_mul_const]
  all_goals first
    | solve | norm_num [integral_pow]
    | solve | apply Continuous.intervalIntegrable; fun_prop

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- Exact negative induration pairing for two explicit clamped polynomials.
The test polynomial is rational and is not asserted here to be the
half-spectral Ritz test. -/
theorem edp079_virial_witness_exact :
    (∫ x in (0 : ℝ)..1,
      edp079VirialWitnessUSlope x * (edp079VirialWitnessUCurve x)^2 *
        edp079VirialWitnessVSlope x +
      (edp079VirialWitnessUSlope x)^2 * edp079VirialWitnessUCurve x *
        edp079VirialWitnessVCurve x) =
      -(4052850555889930772584 : ℝ) / 9495552579437925 := by
  conv_lhs =>
    congr
    ext x
    dsimp [edp079VirialWitnessUSlope, edp079VirialWitnessUCurve,
      edp079VirialWitnessVSlope, edp079VirialWitnessVCurve]
    ring_nf
  repeat' first
    | rw [intervalIntegral.integral_add]
    | rw [intervalIntegral.integral_sub]
    | rw [intervalIntegral.integral_mul_const]
  all_goals first
    | solve | norm_num [integral_pow]
    | solve | apply Continuous.intervalIntegrable; fun_prop

theorem edp079_virial_witness_negative :
    (∫ x in (0 : ℝ)..1,
      edp079VirialWitnessUSlope x * (edp079VirialWitnessUCurve x)^2 *
        edp079VirialWitnessVSlope x +
      (edp079VirialWitnessUSlope x)^2 * edp079VirialWitnessUCurve x *
        edp079VirialWitnessVCurve x) < 0 := by
  rw [edp079_virial_witness_exact]
  norm_num

#print axioms edp079_virial_witness_polynomial_derivatives
#print axioms edp079_virial_witness_clamped
#print axioms edp079_virial_witness_test_in_span
#print axioms edp079_virial_witness_basis_clamped
#print axioms edp079_virial_witness_basis_independent
#print axioms edp079_virial_witness_mass
#print axioms edp079_virial_witness_mass_bound
#print axioms edp079_virial_witness_curvature
#print axioms edp079_virial_witness_exact
#print axioms edp079_virial_witness_negative

end EDP079

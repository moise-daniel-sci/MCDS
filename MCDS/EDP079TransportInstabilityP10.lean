module

public import MCDS.EDP079TangentGalerkinP10

@[expose] public section

open MeasureTheory

namespace EDP079

def edp079PolyPhi1 (x : ℝ) : ℝ := x ^ 2 * (1 - x) ^ 2
def edp079PolyPhi2 (x : ℝ) : ℝ := (2 * x - 1) * edp079PolyPhi1 x
def edp079PolySlope1 (x : ℝ) : ℝ := 4 * x ^ 3 - 6 * x ^ 2 + 2 * x
def edp079PolySlope2 (x : ℝ) : ℝ := 10 * x ^ 4 - 20 * x ^ 3 + 12 * x ^ 2 - 2 * x
def edp079PolyCurve1 (x : ℝ) : ℝ := 12 * x ^ 2 - 12 * x + 2
def edp079PolyCurve2 (x : ℝ) : ℝ := 40 * x ^ 3 - 60 * x ^ 2 + 24 * x - 2

/-- Polynomial Ritz functions and their first two derivatives. -/
theorem edp079_poly_derivatives (x : ℝ) :
    HasDerivAt edp079PolyPhi1 (edp079PolySlope1 x) x ∧
    HasDerivAt edp079PolyPhi2 (edp079PolySlope2 x) x ∧
    HasDerivAt edp079PolySlope1 (edp079PolyCurve1 x) x ∧
    HasDerivAt edp079PolySlope2 (edp079PolyCurve2 x) x := by
  have hx := hasDerivAt_id x
  have h1 := (hx.pow 2).mul (((hasDerivAt_const x 1).sub hx).pow 2)
  have h2 := ((hx.const_mul 2).sub_const 1).mul h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert h1 using 1
    · funext y; dsimp [edp079PolyPhi1]
    · dsimp [edp079PolySlope1]; ring
  · convert h2 using 1
    · funext y; dsimp [edp079PolyPhi1, edp079PolyPhi2]
    · dsimp [edp079PolySlope2]; ring
  · have h := (((hx.pow 3).const_mul 4).sub ((hx.pow 2).const_mul 6)).add (hx.const_mul 2)
    convert h using 1
    · funext y; dsimp [edp079PolySlope1]
    · dsimp [edp079PolyCurve1]; ring
  · have h := ((((hx.pow 4).const_mul 10).sub ((hx.pow 3).const_mul 20)).add
      ((hx.pow 2).const_mul 12)).sub (hx.const_mul 2)
    convert h using 1
    · funext y; dsimp [edp079PolySlope2]
    · dsimp [edp079PolyCurve2]; ring

theorem edp079_poly_clamped :
    edp079PolyPhi1 0 = 0 ∧ edp079PolyPhi1 1 = 0 ∧
    edp079PolySlope1 0 = 0 ∧ edp079PolySlope1 1 = 0 ∧
    edp079PolyPhi2 0 = 0 ∧ edp079PolyPhi2 1 = 0 ∧
    edp079PolySlope2 0 = 0 ∧ edp079PolySlope2 1 = 0 := by
  norm_num [edp079PolyPhi1, edp079PolyPhi2, edp079PolySlope1, edp079PolySlope2]

/-- Exact mass, transport, Kelvin–Voigt and tangent-stiffness integrals.
The omitted transposed mass, gradient and stiffness entries are equal by
symmetry. -/
theorem edp079_poly_physical_integrals :
    (∫ x in (0 : ℝ)..1, edp079PolyPhi1 x * edp079PolyPhi1 x) = 1 / 630 ∧
    (∫ x in (0 : ℝ)..1, edp079PolyPhi1 x * edp079PolyPhi2 x) = 0 ∧
    (∫ x in (0 : ℝ)..1, edp079PolyPhi2 x * edp079PolyPhi2 x) = 1 / 6930 ∧
    (∫ x in (0 : ℝ)..1, edp079PolyPhi1 x * edp079PolySlope1 x) = 0 ∧
    (∫ x in (0 : ℝ)..1, edp079PolyPhi1 x * edp079PolySlope2 x) = 1 / 630 ∧
    (∫ x in (0 : ℝ)..1, edp079PolyPhi2 x * edp079PolySlope1 x) = -(1 / 630) ∧
    (∫ x in (0 : ℝ)..1, edp079PolyPhi2 x * edp079PolySlope2 x) = 0 ∧
    (∫ x in (0 : ℝ)..1, edp079PolySlope1 x * edp079PolySlope1 x) = 2 / 105 ∧
    (∫ x in (0 : ℝ)..1, edp079PolySlope1 x * edp079PolySlope2 x) = 0 ∧
    (∫ x in (0 : ℝ)..1, edp079PolySlope2 x * edp079PolySlope2 x) = 2 / 315 ∧
    (∫ x in (0 : ℝ)..1, 13 * edp079PolyCurve1 x * edp079PolyCurve1 x +
      edp079IndurationTangentDensity 1 edp079PolySlope1 edp079PolyCurve1
        edp079PolySlope1 edp079PolyCurve1 edp079PolySlope1 edp079PolyCurve1 x) = 804 / 77 ∧
    (∫ x in (0 : ℝ)..1, 13 * edp079PolyCurve1 x * edp079PolyCurve2 x +
      edp079IndurationTangentDensity 1 edp079PolySlope1 edp079PolyCurve1
        edp079PolySlope2 edp079PolyCurve2 edp079PolySlope1 edp079PolyCurve1 x) = 0 ∧
    (∫ x in (0 : ℝ)..1, 13 * edp079PolyCurve2 x * edp079PolyCurve2 x +
      edp079IndurationTangentDensity 1 edp079PolySlope1 edp079PolyCurve1
        edp079PolySlope2 edp079PolyCurve2 edp079PolySlope2 edp079PolyCurve2 x) = 37244 / 5005 := by
  repeat' constructor
  all_goals
    conv_lhs =>
      congr
      ext x
      dsimp [edp079PolyPhi1, edp079PolyPhi2, edp079PolySlope1, edp079PolySlope2,
        edp079PolyCurve1, edp079PolyCurve2, edp079IndurationTangentDensity]
      ring_nf
    repeat' first
      | rw [intervalIntegral.integral_add]
      | rw [intervalIntegral.integral_sub]
      | rw [intervalIntegral.integral_mul_const]
    all_goals first
      | solve | norm_num [integral_pow]
      | solve | apply Continuous.intervalIntegrable; fun_prop

/-! A rational two-dimensional polynomial Ritz pencil. The coefficients below
are the mass, exact tangent stiffness and real transport matrices obtained
with the clamped functions x²(1-x)² and (2x-1)x²(1-x)². -/

noncomputable def edp079PolynomialPencil (z : ℂ) : ℂ :=
  (z ^ 2 / 630 + z / 630 + 804 / 77) *
    (z ^ 2 / 6930 + z / 6930 + 37244 / 5005) +
    (9000 / 630 : ℂ) ^ 2

/-- The rational pencil is exactly the normalized quartic shown here. -/
theorem edp079_polynomial_pencil_identity (z : ℂ) :
    edp079PolynomialPencil z * (630 * 6930) =
      (z ^ 2 + z + 72360 / 11) * (z ^ 2 + z + 670392 / 13) +
        891000000 := by
  unfold edp079PolynomialPencil
  ring

/-- The explicit rational two-mode pencil has a root in the open right
half-plane. This is a finite-dimensional result, not a spectral theorem for
the infinite operator. -/
theorem edp079_polynomial_pencil_unstable :
    ∃ z : ℂ, 0 < z.re ∧ edp079PolynomialPencil z = 0 := by
  let a : ℝ := 72360 / 11
  let b : ℝ := 670392 / 13
  let F : ℝ → ℝ := fun s =>
    (2 * s + 1) ^ 2 * (s ^ 2 + s + (a + b) / 2) + (a - b) ^ 2 / 4
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hF0 : F 0 < 891000000 := by dsimp [F, a, b]; norm_num
  have hF100 : 891000000 < F 100 := by dsimp [F, a, b]; norm_num
  obtain ⟨s, hs, hFs⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 100) hF.continuousOn
      ⟨hF0.le, hF100.le⟩
  have hspos : 0 < s := by
    by_contra h
    have hs0 : s = 0 := by linarith [hs.1]
    rw [hs0] at hFs
    linarith
  let q : ℝ := s ^ 2 + s + (a + b) / 2
  have hq : 0 ≤ q := by dsimp [q, a, b]; positivity
  let y := Real.sqrt q
  have hy : y ^ 2 = q := Real.sq_sqrt hq
  have hterm : (s * y + y * s + y) ^ 2 =
      (2 * s + 1) ^ 2 * q := by
    calc
      _ = (2 * s + 1) ^ 2 * y ^ 2 := by ring
      _ = _ := by rw [hy]
  let z : ℂ := ⟨s, y⟩
  have hz : (z ^ 2 + z + (a : ℂ)) * (z ^ 2 + z + (b : ℂ)) +
      891000000 = 0 := by
    apply Complex.ext
    · simp [z, pow_two, Complex.mul_re, Complex.mul_im]
      simp only [← pow_two, hy]
      rw [hterm]
      dsimp [q]
      dsimp [F, q] at hFs hy
      nlinarith [hFs]
    · simp [z, pow_two, Complex.mul_re, Complex.mul_im]
      simp only [← pow_two, hy]
      dsimp [q] at hy
      ring
  refine ⟨z, hspos, ?_⟩
  have heq := edp079_polynomial_pencil_identity z
  have hz' : (z ^ 2 + z + 72360 / 11) *
      (z ^ 2 + z + 670392 / 13) + 891000000 = 0 := by
    simpa [a, b] using hz
  rw [hz'] at heq
  exact (mul_eq_zero.mp heq).resolve_right (by norm_num)

/-- The root carries a nonzero eigenvector of the rational two-mode pencil. -/
theorem edp079_polynomial_pencil_unstable_mode :
    ∃ z x y : ℂ, 0 < z.re ∧ x ≠ 0 ∧
      (z ^ 2 / 630 + z / 630 + 804 / 77) * x + (9000 / 630 : ℂ) * y = 0 ∧
      -(9000 / 630 : ℂ) * x +
        (z ^ 2 / 6930 + z / 6930 + 37244 / 5005) * y = 0 := by
  obtain ⟨z, hz, hroot⟩ := edp079_polynomial_pencil_unstable
  refine ⟨z, -(9000 / 630 : ℂ), z ^ 2 / 630 + z / 630 + 804 / 77,
    hz, by norm_num, ?_, ?_⟩
  · ring
  · unfold edp079PolynomialPencil at hroot
    linear_combination hroot

/-- An unstable eigenmode of the weak tangent equation, written with the
physical mass, tangent stiffness and transport integrals. -/
theorem edp079_physical_projected_unstable_mode :
    ∃ z a b : ℂ, 0 < z.re ∧ a ≠ 0 ∧
      (z ^ 2 + z) *
          (a * (∫ x in (0 : ℝ)..1, edp079PolyPhi1 x * edp079PolyPhi1 x : ℝ) +
           b * (∫ x in (0 : ℝ)..1, edp079PolyPhi1 x * edp079PolyPhi2 x : ℝ)) +
        a * (∫ x in (0 : ℝ)..1, 13 * edp079PolyCurve1 x * edp079PolyCurve1 x +
          edp079IndurationTangentDensity 1 edp079PolySlope1 edp079PolyCurve1
            edp079PolySlope1 edp079PolyCurve1 edp079PolySlope1 edp079PolyCurve1 x : ℝ) +
        b * (∫ x in (0 : ℝ)..1, 13 * edp079PolyCurve1 x * edp079PolyCurve2 x +
          edp079IndurationTangentDensity 1 edp079PolySlope1 edp079PolyCurve1
            edp079PolySlope2 edp079PolyCurve2 edp079PolySlope1 edp079PolyCurve1 x : ℝ) +
        9000 * (a * (∫ x in (0 : ℝ)..1, edp079PolyPhi1 x * edp079PolySlope1 x : ℝ) +
          b * (∫ x in (0 : ℝ)..1, edp079PolyPhi1 x * edp079PolySlope2 x : ℝ)) = 0 ∧
      (z ^ 2 + z) *
          (a * (∫ x in (0 : ℝ)..1, edp079PolyPhi1 x * edp079PolyPhi2 x : ℝ) +
           b * (∫ x in (0 : ℝ)..1, edp079PolyPhi2 x * edp079PolyPhi2 x : ℝ)) +
        a * (∫ x in (0 : ℝ)..1, 13 * edp079PolyCurve1 x * edp079PolyCurve2 x +
          edp079IndurationTangentDensity 1 edp079PolySlope1 edp079PolyCurve1
            edp079PolySlope2 edp079PolyCurve2 edp079PolySlope1 edp079PolyCurve1 x : ℝ) +
        b * (∫ x in (0 : ℝ)..1, 13 * edp079PolyCurve2 x * edp079PolyCurve2 x +
          edp079IndurationTangentDensity 1 edp079PolySlope1 edp079PolyCurve1
            edp079PolySlope2 edp079PolyCurve2 edp079PolySlope2 edp079PolyCurve2 x : ℝ) +
        9000 * (a * (∫ x in (0 : ℝ)..1, edp079PolyPhi2 x * edp079PolySlope1 x : ℝ) +
          b * (∫ x in (0 : ℝ)..1, edp079PolyPhi2 x * edp079PolySlope2 x : ℝ)) = 0 := by
  obtain ⟨z, a, b, hz, ha, h1, h2⟩ := edp079_polynomial_pencil_unstable_mode
  obtain ⟨m11, m12, m22, g11, g12, g21, g22, _, _, _, k11, k12, k22⟩ :=
    edp079_poly_physical_integrals
  refine ⟨z, a, b, hz, ha, ?_, ?_⟩
  · rw [m11, m12, k11, k12, g11, g12]
    push_cast
    linear_combination h1
  · rw [m12, m22, k12, k22, g21, g22]
    push_cast
    linear_combination h2

/-- A growing exponential solution of the two projected modal equations.
The coefficients are the physical integrals proved above. -/
theorem edp079_physical_projected_exponential_growth :
    ∃ z a b : ℂ, 0 < z.re ∧ a ≠ 0 ∧
      (∀ t : ℝ,
        HasDerivAt (fun s : ℝ => Complex.exp (z * s) * a)
          (z * Complex.exp (z * t) * a) t ∧
        HasDerivAt (fun s : ℝ => z * Complex.exp (z * s) * a)
          (z ^ 2 * Complex.exp (z * t) * a) t ∧
        HasDerivAt (fun s : ℝ => Complex.exp (z * s) * b)
          (z * Complex.exp (z * t) * b) t ∧
        HasDerivAt (fun s : ℝ => z * Complex.exp (z * s) * b)
          (z ^ 2 * Complex.exp (z * t) * b) t ∧
        ((z ^ 2 * Complex.exp (z * t) * a) / 630 +
          (z * Complex.exp (z * t) * a) / 630 +
          (804 / 77 : ℂ) * (Complex.exp (z * t) * a) +
          (9000 / 630 : ℂ) * (Complex.exp (z * t) * b) = 0) ∧
        ((z ^ 2 * Complex.exp (z * t) * b) / 6930 +
          (z * Complex.exp (z * t) * b) / 6930 +
          (37244 / 5005 : ℂ) * (Complex.exp (z * t) * b) -
          (9000 / 630 : ℂ) * (Complex.exp (z * t) * a) = 0)) ∧
      Filter.Tendsto (fun t : ℝ => ‖Complex.exp (z * t) * a‖)
        Filter.atTop Filter.atTop := by
  obtain ⟨z, a, b, hz, ha, h1, h2⟩ := edp079_physical_projected_unstable_mode
  obtain ⟨m11, m12, m22, g11, g12, g21, g22, _, _, _, k11, k12, k22⟩ :=
    edp079_poly_physical_integrals
  rw [m11, m12, k11, k12, g11, g12] at h1
  rw [m12, m22, k12, k22, g21, g22] at h2
  push_cast at h1 h2
  refine ⟨z, a, b, hz, ha, ?_, ?_⟩
  · intro t
    have hd : HasDerivAt (fun s : ℂ => Complex.exp (z * s))
        (z * Complex.exp (z * t)) (t : ℂ) := by
      simpa [mul_comm] using ((hasDerivAt_id (t : ℂ)).const_mul z).cexp
    have hd2 : HasDerivAt (fun s : ℂ => z * Complex.exp (z * s))
        (z ^ 2 * Complex.exp (z * t)) (t : ℂ) := by
      convert hd.const_mul z using 1
      ring
    refine ⟨(hd.mul_const a).comp_ofReal, (hd2.mul_const a).comp_ofReal,
      (hd.mul_const b).comp_ofReal, (hd2.mul_const b).comp_ofReal, ?_, ?_⟩
    · linear_combination Complex.exp (z * t) * h1
    · linear_combination Complex.exp (z * t) * h2
  · have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hexp := Real.tendsto_exp_atTop.comp (Filter.tendsto_id.const_mul_atTop hz)
    have h := hexp.atTop_mul_const hapos
    simpa only [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Function.comp_def, id_eq] using h

#print axioms edp079_poly_derivatives
#print axioms edp079_poly_clamped
#print axioms edp079_poly_physical_integrals
#print axioms edp079_physical_projected_unstable_mode
#print axioms edp079_physical_projected_exponential_growth
#print axioms edp079_polynomial_pencil_unstable
#print axioms edp079_polynomial_pencil_unstable_mode

end EDP079

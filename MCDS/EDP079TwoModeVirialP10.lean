module

public import MCDS.EDP079SingleModeVirialP10
public import MCDS.EDP079TransportInstabilityP10

@[expose] public section

open MeasureTheory

namespace EDP079

private def kernel1 (x : ℝ) : ℝ :=
  2 * edp079PolySlope1 x ^ 2 * edp079PolyCurve1 x ^ 2
private def kernel2 (x : ℝ) : ℝ :=
  edp079PolySlope1 x * edp079PolyCurve1 x *
    (edp079PolySlope1 x * edp079PolyCurve2 x + edp079PolySlope2 x * edp079PolyCurve1 x)
private def kernel3 (x : ℝ) : ℝ :=
  edp079PolySlope1 x ^ 2 * edp079PolyCurve2 x ^ 2 +
    4 * edp079PolySlope1 x * edp079PolySlope2 x * edp079PolyCurve1 x * edp079PolyCurve2 x +
    edp079PolySlope2 x ^ 2 * edp079PolyCurve1 x ^ 2
private def kernel4 (x : ℝ) : ℝ :=
  edp079PolySlope2 x * edp079PolyCurve2 x *
    (edp079PolySlope1 x * edp079PolyCurve2 x + edp079PolySlope2 x * edp079PolyCurve1 x)
private def kernel5 (x : ℝ) : ℝ :=
  2 * edp079PolySlope2 x ^ 2 * edp079PolyCurve2 x ^ 2

private theorem kernel_integrals :
    (∫ x in (0 : ℝ)..1, kernel1 x) = 16 / 1155 ∧
    (∫ x in (0 : ℝ)..1, kernel2 x) = 0 ∧
    (∫ x in (0 : ℝ)..1, kernel3 x) = 64 / 5005 ∧
    (∫ x in (0 : ℝ)..1, kernel4 x) = 0 ∧
    (∫ x in (0 : ℝ)..1, kernel5 x) = 16 / 5005 := by
  repeat' constructor
  all_goals
    conv_lhs =>
      congr
      ext x
      dsimp [kernel1, kernel2, kernel3, kernel4, kernel5,
        edp079PolySlope1, edp079PolySlope2, edp079PolyCurve1, edp079PolyCurve2]
      ring_nf
    repeat' first
      | rw [intervalIntegral.integral_add]
      | rw [intervalIntegral.integral_sub]
      | rw [intervalIntegral.integral_mul_const]
    all_goals first
      | solve | norm_num [integral_pow]
      | solve | apply Continuous.intervalIntegrable; fun_prop

/-- Exact induration virial in the two-dimensional clamped polynomial Ritz
space. The independently weighted modes include its half-spectral test:
their mass and bending matrices are diagonal by parity. -/
theorem edp079_polynomial_two_mode_virial_identity (a b h₁ h₂ : ℝ) :
    (∫ x in (0 : ℝ)..1,
      (a * edp079PolySlope1 x + b * edp079PolySlope2 x) *
        (a * edp079PolyCurve1 x + b * edp079PolyCurve2 x) ^ 2 *
        (h₁ * a * edp079PolySlope1 x + h₂ * b * edp079PolySlope2 x) +
      (a * edp079PolySlope1 x + b * edp079PolySlope2 x) ^ 2 *
        (a * edp079PolyCurve1 x + b * edp079PolyCurve2 x) *
        (h₁ * a * edp079PolyCurve1 x + h₂ * b * edp079PolyCurve2 x)) =
      (16 / 15015 : ℝ) * (13 * a ^ 4 * h₁ + 12 * a ^ 2 * b ^ 2 * h₁ +
        12 * a ^ 2 * b ^ 2 * h₂ + 3 * b ^ 4 * h₂) := by
  have hpoint (x : ℝ) :
      (a * edp079PolySlope1 x + b * edp079PolySlope2 x) *
        (a * edp079PolyCurve1 x + b * edp079PolyCurve2 x) ^ 2 *
        (h₁ * a * edp079PolySlope1 x + h₂ * b * edp079PolySlope2 x) +
      (a * edp079PolySlope1 x + b * edp079PolySlope2 x) ^ 2 *
        (a * edp079PolyCurve1 x + b * edp079PolyCurve2 x) *
        (h₁ * a * edp079PolyCurve1 x + h₂ * b * edp079PolyCurve2 x) =
      (a ^ 4 * h₁) * kernel1 x + (a ^ 3 * b * (3 * h₁ + h₂)) * kernel2 x +
        (a ^ 2 * b ^ 2 * (h₁ + h₂)) * kernel3 x +
        (a * b ^ 3 * (h₁ + 3 * h₂)) * kernel4 x + (b ^ 4 * h₂) * kernel5 x := by
    dsimp [kernel1, kernel2, kernel3, kernel4, kernel5]
    ring
  simp_rw [hpoint]
  repeat' first
    | rw [intervalIntegral.integral_add]
    | rw [intervalIntegral.integral_const_mul]
  all_goals first
    | solve | rw [kernel_integrals.1, kernel_integrals.2.1, kernel_integrals.2.2.1,
        kernel_integrals.2.2.2.1, kernel_integrals.2.2.2.2]; ring
    | solve | apply Continuous.intervalIntegrable
              dsimp [kernel1, kernel2, kernel3, kernel4, kernel5,
                edp079PolySlope1, edp079PolySlope2, edp079PolyCurve1, edp079PolyCurve2]
              fun_prop

theorem edp079_polynomial_two_mode_virial_nonneg
    (a b h₁ h₂ : ℝ) (h₁nonneg : 0 ≤ h₁) (h₂nonneg : 0 ≤ h₂) :
    0 ≤ (∫ x in (0 : ℝ)..1,
      (a * edp079PolySlope1 x + b * edp079PolySlope2 x) *
        (a * edp079PolyCurve1 x + b * edp079PolyCurve2 x) ^ 2 *
        (h₁ * a * edp079PolySlope1 x + h₂ * b * edp079PolySlope2 x) +
      (a * edp079PolySlope1 x + b * edp079PolySlope2 x) ^ 2 *
        (a * edp079PolyCurve1 x + b * edp079PolyCurve2 x) *
        (h₁ * a * edp079PolyCurve1 x + h₂ * b * edp079PolyCurve2 x)) := by
  rw [edp079_polynomial_two_mode_virial_identity]
  positivity

/-- A positive scalar approximation to a square root inherits a residual
bound without division by a small spectral gap. -/
theorem edp079_sqrt_residual_bound
    (a b δ : ℝ) (ha : 0 ≤ a) (hb : 1 ≤ b)
    (hres : |a - b ^ 2| ≤ δ) :
    |Real.sqrt a - b| ≤ δ := by
  have hs : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha
  have hsum : 1 ≤ Real.sqrt a + b := by
    have := Real.sqrt_nonneg a
    linarith
  have hfactor : a - b ^ 2 = (Real.sqrt a - b) * (Real.sqrt a + b) := by
    nlinarith
  rw [hfactor, abs_mul, abs_of_nonneg (by linarith : 0 ≤ Real.sqrt a + b)] at hres
  have hmul : |Real.sqrt a - b| ≤ |Real.sqrt a - b| * (Real.sqrt a + b) := by
    nlinarith [abs_nonneg (Real.sqrt a - b)]
  exact hmul.trans hres

/-- In an orthonormal eigenbasis, rational square-root residual bounds
control the error in a finite virial pairing. -/
theorem edp079_finite_sqrt_virial_transfer
    (indices : Finset ℕ) (a b u g : ℕ → ℝ) (δ U G : ℝ)
    (hU : 0 ≤ U) (hG : 0 ≤ G)
    (ha : ∀ i ∈ indices, 0 ≤ a i)
    (hb : ∀ i ∈ indices, 1 ≤ b i)
    (hres : ∀ i ∈ indices, |a i - (b i) ^ 2| ≤ δ)
    (hu : ∀ i ∈ indices, |u i| ≤ U)
    (hg : ∀ i ∈ indices, |g i| ≤ G) :
    (∑ i ∈ indices, g i * u i * Real.sqrt (a i)) ≤
      (∑ i ∈ indices, g i * u i * b i) +
        (indices.card : ℝ) * (G * U * δ) := by
  have hterm (i : ℕ) (hi : i ∈ indices) :
      g i * u i * (Real.sqrt (a i) - b i) ≤ G * U * δ := by
    have hs := edp079_sqrt_residual_bound (a i) (b i) δ (ha i hi) (hb i hi) (hres i hi)
    calc
      _ ≤ |g i * u i * (Real.sqrt (a i) - b i)| := le_abs_self _
      _ = |g i| * |u i| * |Real.sqrt (a i) - b i| := by rw [abs_mul, abs_mul]
      _ ≤ G * U * δ := by gcongr <;> first | exact hg i hi | exact hu i hi
  have hsum := Finset.sum_le_sum hterm
  simp only [mul_sub, Finset.sum_sub_distrib] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  linarith

/-- A trace-style sum of squared residuals suffices for the finite
square-root transfer, without individual residual assumptions. -/
theorem edp079_finite_trace_virial_transfer
    (indices : Finset ℕ) (a b u g : ℕ → ℝ) (δ U G : ℝ)
    (hδ : 0 ≤ δ) (hU : 0 ≤ U) (hG : 0 ≤ G)
    (ha : ∀ i ∈ indices, 0 ≤ a i)
    (hb : ∀ i ∈ indices, 1 ≤ b i)
    (htrace : (∑ i ∈ indices, (a i - (b i) ^ 2) ^ 2) ≤ δ ^ 2)
    (hu : ∀ i ∈ indices, |u i| ≤ U)
    (hg : ∀ i ∈ indices, |g i| ≤ G) :
    (∑ i ∈ indices, g i * u i * Real.sqrt (a i)) ≤
      (∑ i ∈ indices, g i * u i * b i) +
        (indices.card : ℝ) * (G * U * δ) := by
  apply edp079_finite_sqrt_virial_transfer indices a b u g δ U G hU hG ha hb
  · intro i hi
    have hsingle : (a i - (b i) ^ 2) ^ 2 ≤
        ∑ j ∈ indices, (a j - (b j) ^ 2) ^ 2 :=
      Finset.single_le_sum
        (f := fun j : ℕ => (a j - (b j) ^ 2) ^ 2)
        (fun j _ => sq_nonneg (a j - (b j) ^ 2)) hi
    have hsq : |a i - (b i) ^ 2| ^ 2 ≤ δ ^ 2 := by
      simpa only [sq_abs] using hsingle.trans htrace
    nlinarith [abs_nonneg (a i - (b i) ^ 2)]
  · exact hu
  · exact hg

#print axioms edp079_polynomial_two_mode_virial_identity
#print axioms edp079_polynomial_two_mode_virial_nonneg
#print axioms edp079_sqrt_residual_bound
#print axioms edp079_finite_sqrt_virial_transfer
#print axioms edp079_finite_trace_virial_transfer

end EDP079

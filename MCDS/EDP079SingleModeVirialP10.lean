module

public import MCDS.EDP079GalerkinVirial

@[expose] public section

open MeasureTheory

namespace EDP079

/-- If the test is a nonnegative scalar multiple of the displacement, the
quartic induration flux is a one-square Gram form in `p * w`. -/
theorem edp079_proportional_test_induration_flux_identity
    {L c a : ℝ} (p w : ℝ → ℝ) :
    (∫ x in (0 : ℝ)..L, c * p x * (w x) ^ 2 * (a * p x)) +
      (∫ x in (0 : ℝ)..L, c * (p x) ^ 2 * w x * (a * w x)) =
        (2 * c * a) * ∫ x in (0 : ℝ)..L, (p x * w x) ^ 2 := by
  have hfirst :
      (∫ x in (0 : ℝ)..L, c * p x * (w x) ^ 2 * (a * p x)) =
        (c * a) * ∫ x in (0 : ℝ)..L, (p x * w x) ^ 2 := by
    calc
      _ = ∫ x in (0 : ℝ)..L, (c * a) * (p x * w x) ^ 2 := by
        apply intervalIntegral.integral_congr
        intro x _
        ring
      _ = _ := by rw [intervalIntegral.integral_const_mul]
  have hsecond :
      (∫ x in (0 : ℝ)..L, c * (p x) ^ 2 * w x * (a * w x)) =
        (c * a) * ∫ x in (0 : ℝ)..L, (p x * w x) ^ 2 := by
    calc
      _ = ∫ x in (0 : ℝ)..L, (c * a) * (p x * w x) ^ 2 := by
        apply intervalIntegral.integral_congr
        intro x _
        ring
      _ = _ := by rw [intervalIntegral.integral_const_mul]
  rw [hfirst, hsecond]
  ring

/-- For a test proportional to the displacement, both physical induration
fluxes have a favorable sign at any amplitude. In a one-mode biharmonic
Galerkin space the half-spectral test has this form, with nonnegative factor.
This does not extend the conclusion to mixed modes. -/
theorem edp079_proportional_test_induration_flux_nonneg
    {L c a : ℝ} (hL : 0 ≤ L) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (p w : ℝ → ℝ) :
    0 ≤ (∫ x in (0 : ℝ)..L, c * p x * (w x) ^ 2 * (a * p x)) +
      (∫ x in (0 : ℝ)..L, c * (p x) ^ 2 * w x * (a * w x)) := by
  have hpoint (x : ℝ) :
      0 ≤ (c * a) * (p x) ^ 2 * (w x) ^ 2 := by positivity
  have hfirst : 0 ≤ ∫ x in (0 : ℝ)..L, c * p x * (w x) ^ 2 * (a * p x) := by
    apply intervalIntegral.integral_nonneg hL
    intro x _
    convert hpoint x using 1; ring
  have hsecond : 0 ≤ ∫ x in (0 : ℝ)..L, c * (p x) ^ 2 * w x * (a * w x) := by
    apply intervalIntegral.integral_nonneg hL
    intro x _
    convert hpoint x using 1; ring
  linarith

/-- The actual half-spectral virial flux is nonnegative on a one-mode
Galerkin space, without any restriction on the displacement amplitude. -/
theorem edp079_single_mode_half_virial_induration_nonneg
    {L : ℝ} (hL : 0 ≤ L)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (trajectory : ∀ n, EDP079GalerkinTrajectory n)
    (c t : ℝ) (hc : 0 ≤ c) :
    0 ≤ edp079VirialFlux family trajectory 1 c t := by
  let F := (family.finite 1).toGalerkinFamily
  let d := (trajectory 1).d t
  let s := Real.sqrt (family.eigenvalue 0)
  have hx (x : ℝ) :
      edp079GalerkinApproximationX F (edp079SpectralHalfTestCoefficients family d) x =
        s * edp079GalerkinApproximationX F d x := by
    simp [edp079GalerkinApproximationX, edp079SpectralHalfTestCoefficients, s, mul_assoc]
  have hxx (x : ℝ) :
      edp079GalerkinApproximationXX F (edp079SpectralHalfTestCoefficients family d) x =
        s * edp079GalerkinApproximationXX F d x := by
    simp [edp079GalerkinApproximationXX, edp079SpectralHalfTestCoefficients, s, mul_assoc]
  unfold edp079VirialFlux
  change 0 ≤ (∫ x in (0 : ℝ)..L,
      c * edp079GalerkinApproximationX F d x * (edp079GalerkinApproximationXX F d x) ^ 2 *
        edp079GalerkinApproximationX F (edp079SpectralHalfTestCoefficients family d) x) +
    (∫ x in (0 : ℝ)..L,
      c * (edp079GalerkinApproximationX F d x) ^ 2 * edp079GalerkinApproximationXX F d x *
        edp079GalerkinApproximationXX F (edp079SpectralHalfTestCoefficients family d) x)
  simp_rw [hx, hxx]
  exact edp079_proportional_test_induration_flux_nonneg hL hc
    (Real.sqrt_nonneg _) (edp079GalerkinApproximationX F d)
      (edp079GalerkinApproximationXX F d)

#print axioms edp079_proportional_test_induration_flux_nonneg
#print axioms edp079_single_mode_half_virial_induration_nonneg
#print axioms edp079_proportional_test_induration_flux_identity

end EDP079

module

public import MCDS.EDP079GalerkinP3Physical

@[expose] public section

open MeasureTheory

namespace EDP079

/-- Squared quarter-power comparison constant from the integral dyadic estimate. -/
noncomputable def edp079VirialA2TestConstant : ℝ :=
  (1 + 3 * (4 * (1 + Real.pi ^ 4) / Real.pi ^ 2 +
    (6053 / 105 : ℝ) * (2 * Real.sqrt 2 / (Real.sqrt 2 - 1)))) / (Real.pi / 2)

theorem edp079VirialA2TestConstant_pos : 0 < edp079VirialA2TestConstant := by
  have h := Real.one_lt_sqrt_two
  unfold edp079VirialA2TestConstant
  positivity

/-- Quarter-power estimate for the actual modal moments of any regular `H¹₀` test.
The derivative on the right is that of the test, not of its Galerkin projection. -/
theorem edp079VirialA2_test_coefficients {L : ℝ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L) (N : ℕ) (φ φ' : ℝ → ℝ)
    (hφ : ContinuousOn φ (Set.uIcc 0 L)) (hφ' : ContinuousOn φ' (Set.uIcc 0 L))
    (hd : ∀ x ∈ Set.Ioo 0 L, HasDerivAt φ (φ' x) x) (h0 : φ 0 = 0) (hℓ : φ L = 0) :
    (∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) *
      edp079FractionH1ModeCoefficients family N φ i ^ 2) ≤
      edp079VirialA2TestConstant * ∫ x in (0 : ℝ)..L, φ' x ^ 2 := by
  let b := edp079FractionH1ModeCoefficients family N φ
  let E := ∫ x in (0 : ℝ)..L, φ' x ^ 2
  let C := 4 * (1 + Real.pi ^ 4) / Real.pi ^ 2 +
    (6053 / 105 : ℝ) * (2 * Real.sqrt 2 / (Real.sqrt 2 - 1))
  have hs := edp079FractionH1K_dyadic_sample_series_of_coefficients (N := N)
    L hL family φ φ' hφ hφ' hd h0 hℓ
  have hi := edp079FractionH1K_weighted_integral_dyadic_le hL family b hs.1
  have hm := edp079SpectralEigen_bessel (N := N) hL family φ hφ
  have hp := edp079_poincare_1d hL.le (by simpa [Set.uIcc_of_le hL.le] using hφ)
    (by simpa [Set.uIcc_of_le hL.le] using hφ') hd h0
  have hmass : (∑ i : Fin N, b i ^ 2) / L ^ 2 ≤ E :=
    (div_le_iff₀ (sq_pos_of_pos hL)).2 ((hm.trans hp).trans_eq (mul_comm _ _))
  change _ ≤ (1 + 3 * C) / (Real.pi / 2) * E
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < Real.pi / 2)]
  calc
    _ = (Real.pi / 2) * ∑ i, Real.sqrt (family.eigenvalue i.val) * b i ^ 2 := mul_comm _ _
    _ ≤ _ := hi
    _ ≤ E + 3 * (C * E) := add_le_add hmass (mul_le_mul_of_nonneg_left hs.2 (by norm_num))
    _ = _ := by ring

private theorem weighted_cauchy {N : ℕ} (ell a b : Fin N → ℝ) (hell : ∀ i, 0 ≤ ell i) :
    |∑ i, ell i * a i * b i| ≤
      Real.sqrt (∑ i, (ell i * Real.sqrt (ell i)) * a i ^ 2) *
        Real.sqrt (∑ i, Real.sqrt (ell i) * b i ^ 2) := by
  calc
    _ ≤ ∑ i, |ell i * a i * b i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, Real.sqrt ((ell i * Real.sqrt (ell i)) * a i ^ 2) *
        Real.sqrt (Real.sqrt (ell i) * b i ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      have h := mul_nonneg (mul_nonneg (hell i) (Real.sqrt_nonneg (ell i))) (sq_nonneg (a i))
      rw [← Real.sqrt_mul h, ← Real.sqrt_sq_eq_abs]
      congr 1
      calc
        _ = ell i * (Real.sqrt (ell i)) ^ 2 * a i ^ 2 * b i ^ 2 := by
          rw [Real.sq_sqrt (hell i)]
          ring
        _ = _ := by ring
    _ ≤ _ := Real.sum_sqrt_mul_sqrt_le _
      (fun i => mul_nonneg (mul_nonneg (hell i) (Real.sqrt_nonneg _)) (sq_nonneg _))
      (fun i => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))

/-- Universal third-derivative comparison constant, including the clamped
mean correction in the third-derivative resolvent. -/
noncomputable def edp079VirialA2Constant : ℝ :=
  Real.sqrt (6 / 5 : ℝ) * Real.sqrt edp079VirialA2TestConstant

theorem edp079VirialA2Constant_pos : 0 < edp079VirialA2Constant :=
  mul_pos (Real.sqrt_pos.2 (by norm_num)) (Real.sqrt_pos.2 edp079VirialA2TestConstant_pos)

/-- A2 for every coefficient vector: `‖u'''‖₂ ≤ C₃ ‖A^(3/4)u‖₂`.
The constant is independent of the interval, family, dimension and trajectory. -/
theorem edp079GalerkinVirialA2 {L : ℝ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L) {N : ℕ} (a : EDP079GalerkinCoefficients N) :
    Real.sqrt (∫ x in (0 : ℝ)..L,
      (edp079SpectralEigenApproximationXXX (family.finite N) a x) ^ 2) ≤
      edp079VirialA2Constant * Real.sqrt (∑ i : Fin N,
        (family.eigenvalue i.val * Real.sqrt (family.eigenvalue i.val)) * a i ^ 2) := by
  let X := Real.sqrt (∑ i : Fin N,
    (family.eigenvalue i.val * Real.sqrt (family.eigenvalue i.val)) * a i ^ 2)
  change _ ≤ (Real.sqrt (6 / 5 : ℝ) * Real.sqrt edp079VirialA2TestConstant) * X
  rw [mul_assoc]
  apply edp079SpectralEigen_third_dual_bound hL family a
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  intro φ φ' hφ hφ' hd h0 hℓ
  let b := edp079FractionH1ModeCoefficients family N φ
  let e := fun i : Fin N => ((family.finite N).toGalerkinFamily.mode i).phi
  have hp : (∫ x in (0 : ℝ)..L, edp079GalerkinApproximationXXXX (family.finite N) a x * φ x) =
      ∑ i, family.eigenvalue i.val * a i * b i := by
    have heq : (fun x => edp079GalerkinApproximationXXXX (family.finite N) a x * φ x) =
        fun x => ∑ i, (family.eigenvalue i.val * a i) * (φ x * e i x) := by
      funext x
      rw [← edp079SpectralEigen_test_eq_fourth_derivative]
      simp only [edp079GalerkinApproximation, edp079SpectralEigenTestCoefficients, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [e]
      ring
    have hint : ∀ i ∈ (Finset.univ : Finset (Fin N)), IntervalIntegrable
        (fun x => (family.eigenvalue i.val * a i) * (φ x * e i x)) volume 0 L :=
      fun i _ => ((hφ.mul ((family.finite N).toGalerkinFamily.mode i).phi_continuousOn).const_mul
        (family.eigenvalue i.val * a i)).intervalIntegrable
    rw [heq, intervalIntegral.integral_finsetSum hint]
    simp only [intervalIntegral.integral_const_mul, b, e, edp079FractionH1ModeCoefficients]
  rw [hp]
  have ht := edp079VirialA2_test_coefficients hL family N φ φ' hφ hφ'
    (by simpa [min_eq_left hL.le, max_eq_right hL.le] using hd) h0 hℓ
  have hr := Real.sqrt_le_sqrt ht
  rw [Real.sqrt_mul edp079VirialA2TestConstant_pos.le] at hr
  calc
    _ ≤ X * Real.sqrt (∑ i, Real.sqrt (family.eigenvalue i.val) * b i ^ 2) :=
      weighted_cauchy _ a b (fun i => (family.eigenvalue_pos i.val).le)
    _ ≤ X * _ := mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- A2 in the `edp079P3SpectralX` notation used by the physical virial estimates. -/
theorem edp079GalerkinVirialA2_at {L : ℝ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L) (trajectory : ∀ n, EDP079GalerkinTrajectory n)
    (n : ℕ) (t : ℝ) :
    Real.sqrt (∫ x in (0 : ℝ)..L,
      (edp079SpectralEigenApproximationXXX (family.finite n) ((trajectory n).d t) x) ^ 2) ≤
      edp079VirialA2Constant * edp079P3SpectralX family trajectory n t :=
  edp079GalerkinVirialA2 hL family ((trajectory n).d t)

end EDP079

module

public import MCDS.EDP079PolynomialVirialWitnessP10

@[expose] public section

open Matrix MeasureTheory

namespace EDP079

/-- Three positive leading minors give a positive symmetric quadratic
form, by an exact completion of squares. -/
theorem edp079_symmetric_three_positive
    {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (a b c d e f x y z : 𝕜)
    (ha : 0 < a) (hminor : 0 < a * d - b ^ 2)
    (hdet : 0 < a * d * f + 2 * b * c * e - a * e ^ 2 - d * c ^ 2 - f * b ^ 2)
    (hnonzero : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    0 < a * x ^ 2 + 2 * b * x * y + 2 * c * x * z +
      d * y ^ 2 + 2 * e * y * z + f * z ^ 2 := by
  let D := a * d - b ^ 2
  let T := a * d * f + 2 * b * c * e - a * e ^ 2 - d * c ^ 2 - f * b ^ 2
  have hD : 0 < D := hminor
  have hT : 0 < T := hdet
  have h₁ : 0 ≤ D * (a * x + b * y + c * z) ^ 2 :=
    mul_nonneg hD.le (sq_nonneg _)
  have h₂ : 0 ≤ (D * y + (a * e - b * c) * z) ^ 2 := sq_nonneg _
  have h₃ : 0 ≤ a * T * z ^ 2 :=
    mul_nonneg (mul_nonneg ha.le hT.le) (sq_nonneg _)
  have hsum : 0 < D * (a * x + b * y + c * z) ^ 2 +
      (D * y + (a * e - b * c) * z) ^ 2 + a * T * z ^ 2 := by
    by_cases hz : z = 0
    · by_cases hy : y = 0
      · have hx : x ≠ 0 := by
          rcases hnonzero with hx | hy' | hz'
          · exact hx
          · exact (hy' hy).elim
          · exact (hz' hz).elim
        have hne : a * x + b * y + c * z ≠ 0 := by
          simpa [hy, hz] using mul_ne_zero (ne_of_gt ha) hx
        have hp := mul_pos hD (sq_pos_of_ne_zero hne)
        linarith
      · have hne : D * y + (a * e - b * c) * z ≠ 0 := by
          simpa [hz] using mul_ne_zero (ne_of_gt hD) hy
        have hp := sq_pos_of_ne_zero hne
        linarith
    · have hp := mul_pos (mul_pos ha hT) (sq_pos_of_ne_zero hz)
      linarith
  have hid :
      a * D * (a * x ^ 2 + 2 * b * x * y + 2 * c * x * z +
        d * y ^ 2 + 2 * e * y * z + f * z ^ 2) =
      D * (a * x + b * y + c * z) ^ 2 +
        (D * y + (a * e - b * c) * z) ^ 2 + a * T * z ^ 2 := by
    dsimp [D, T]
    ring
  rw [← hid] at hsum
  exact (mul_pos_iff_of_pos_left (mul_pos ha hD)).mp hsum

/-- An ℓ² version of the square-root transfer does not lose a factor
equal to the dimension. The entries are in a common orthonormal
eigenbasis; constructing that basis is a separate obligation. -/
theorem edp079_finite_l2_sqrt_virial_transfer
    (indices : Finset ℕ) (a b u g : ℕ → ℝ) (δ U G : ℝ)
    (hδ : 0 ≤ δ) (hU : 0 ≤ U) (hG : 0 ≤ G)
    (ha : ∀ i ∈ indices, 0 ≤ a i)
    (hb : ∀ i ∈ indices, 1 ≤ b i)
    (htrace : (∑ i ∈ indices, (a i - (b i) ^ 2) ^ 2) ≤ δ ^ 2)
    (hu : (∑ i ∈ indices, (u i) ^ 2) ≤ U ^ 2)
    (hg : (∑ i ∈ indices, (g i) ^ 2) ≤ G ^ 2) :
    (∑ i ∈ indices, g i * u i * Real.sqrt (a i)) ≤
      (∑ i ∈ indices, g i * u i * b i) + G * (U * δ) := by
  have hroot (i : ℕ) (hi : i ∈ indices) :
      (Real.sqrt (a i) - b i) ^ 2 ≤ δ ^ 2 := by
    have hsingle : (a i - (b i) ^ 2) ^ 2 ≤
        ∑ j ∈ indices, (a j - (b j) ^ 2) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (a j - (b j) ^ 2)) hi
    have hres : |a i - (b i) ^ 2| ≤ δ := by
      have hsquare : |a i - (b i) ^ 2| ^ 2 ≤ δ ^ 2 := by
        simpa only [sq_abs] using hsingle.trans htrace
      nlinarith [abs_nonneg (a i - (b i) ^ 2)]
    have h := edp079_sqrt_residual_bound (a i) (b i) δ (ha i hi) (hb i hi) hres
    have hsquare := pow_le_pow_left₀ (abs_nonneg (Real.sqrt (a i) - b i)) h 2
    simpa only [sq_abs] using hsquare
  have hnorm : (∑ i ∈ indices, (u i * (Real.sqrt (a i) - b i)) ^ 2) ≤
      (U * δ) ^ 2 := by
    calc
      _ ≤ ∑ i ∈ indices, (u i) ^ 2 * δ ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have h := hroot i hi
        nlinarith [mul_nonneg (sq_nonneg (u i)) (sub_nonneg.mpr h)]
      _ = (∑ i ∈ indices, (u i) ^ 2) * δ ^ 2 := by rw [Finset.sum_mul]
      _ ≤ U ^ 2 * δ ^ 2 := mul_le_mul_of_nonneg_right hu (sq_nonneg δ)
      _ = (U * δ) ^ 2 := by ring
  have hgroot : Real.sqrt (∑ i ∈ indices, (g i) ^ 2) ≤ G := by
    calc
      _ ≤ Real.sqrt (G ^ 2) := Real.sqrt_le_sqrt hg
      _ = G := by simp [Real.sqrt_sq_eq_abs, abs_of_nonneg hG]
  have huroot : Real.sqrt (∑ i ∈ indices,
      (u i * (Real.sqrt (a i) - b i)) ^ 2) ≤ U * δ := by
    calc
      _ ≤ Real.sqrt ((U * δ) ^ 2) := Real.sqrt_le_sqrt hnorm
      _ = U * δ := by simp [Real.sqrt_sq_eq_abs, abs_of_nonneg (mul_nonneg hU hδ)]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt indices g
    (fun i => u i * (Real.sqrt (a i) - b i))
  have herr : (∑ i ∈ indices, g i * (u i * (Real.sqrt (a i) - b i))) ≤
      G * (U * δ) := hcs.trans
    (mul_le_mul hgroot huroot (Real.sqrt_nonneg _) hG)
  have heq : (∑ i ∈ indices, g i * (u i * (Real.sqrt (a i) - b i))) =
      (∑ i ∈ indices, g i * u i * Real.sqrt (a i)) -
        (∑ i ∈ indices, g i * u i * b i) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [heq] at herr
  linarith

def edp079CompactMass : Matrix (Fin 3) (Fin 3) ℚ :=
  !![369019 / 5624190, -683483 / 133855722, -71359 / 17160990;
    -683483 / 133855722, 11911 / 29099070, 1010 / 3187041;
    -71359 / 17160990, 1010 / 3187041, 95113 / 334639305]

def edp079CompactBending : Matrix (Fin 3) (Fin 3) ℚ :=
  !![3767668 / 74613, -1022888 / 969969, 2130164 / 969969;
    -1022888 / 969969, 186700 / 51051, 241120 / 88179;
    2130164 / 969969, 241120 / 88179, 10582952 / 1616615]

def edp079CompactMassInverse : Matrix (Fin 3) (Fin 3) ℚ :=
  !![4608370168590188 / 3853075501453, 38673746314943740 / 3853075501453,
      24299502666076638 / 3853075501453;
    38673746314943740 / 3853075501453, 393386719682266310 / 3853075501453,
      127173737678477490 / 3853075501453;
    24299502666076638 / 3853075501453, 127173737678477490 / 3853075501453,
      227260056319464168 / 3853075501453]

def edp079CompactForce : Fin 3 → ℚ :=
  ![737325929897429104 / 22643240766351975,
    -1375549465584808 / 297636127363575,
    -58361915999027072 / 19624141997505045]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- The first coordinate of the rational force is its physical virial
integral for the profile itself. -/
theorem edp079_compact_force_first_integral :
    (∫ x in (0 : ℝ)..1,
      2 * (edp079VirialWitnessUSlope x) ^ 2 *
        (edp079VirialWitnessUCurve x) ^ 2) = (edp079CompactForce 0 : ℝ) := by
  conv_lhs =>
    congr
    ext x
    dsimp [edp079VirialWitnessUSlope, edp079VirialWitnessUCurve]
    ring_nf
  repeat' first
    | rw [intervalIntegral.integral_add]
    | rw [intervalIntegral.integral_sub]
    | rw [intervalIntegral.integral_mul_const]
  all_goals first
    | solve | norm_num [integral_pow, edp079CompactForce]
    | solve | apply Continuous.intervalIntegrable; fun_prop

def edp079CompactA : Matrix (Fin 3) (Fin 3) ℚ :=
  !![245285704377309416 / 3853075501453, 203020499283254864 / 3853075501453,
      1374724435838841152 / 19265377507265;
    1817313992950177960 / 3853075501453, 1745630270274289720 / 3853075501453,
      1993149289719615392 / 3853075501453;
    1592008262495836296 / 3853075501453, 1060893825020187864 / 3853075501453,
      9444202517009674872 / 19265377507265]

def edp079CompactB : Matrix (Fin 3) (Fin 3) ℚ :=
  !![88607 / 1000, 15768919743626135589686066426991262421823 /
        277581721060780648623936084028188635900,
      358489317010107565230823104150330638625641 /
        5204657269889637161698801575528536923125;
    416109 / 1000, 1629777359825044299201546608136765822809599 /
        2775817210607806486239360840281886359000,
      169801887327705186430234798967382546473909 /
        416372581591170972935904126042282953850;
    467057 / 1000, 576410251367179132437419912528632514984197 /
        2775817210607806486239360840281886359000,
      8480594869604548048459340837258857473352511 /
        13879086053039032431196804201409431795000]

def edp079CompactBPolynomial : Matrix (Fin 3) (Fin 3) ℚ :=
  (33669379251131222526748237853033457148967 /
      1387908605303903243119680420140943179500 : ℚ) • 1 +
  (24893045838069342202626101562162483879451 /
      7661255501277545902020635919178006350840000 : ℚ) • edp079CompactA -
  (11218485522287501135192463813173837 /
      4596753300766527541212381551506803810504000 : ℚ) •
        (edp079CompactA * edp079CompactA)

set_option maxHeartbeats 1000000 in
/-- The rational matrices satisfy the generalized Ritz equation. Their
identification with all physical integrals is a separate obligation. -/
theorem edp079_compact_matrix_relation :
    edp079CompactMass * edp079CompactA = edp079CompactBending := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [edp079CompactMass, edp079CompactA, edp079CompactBending,
      Matrix.mul_apply, Fin.sum_univ_three]

set_option maxHeartbeats 1000000 in
theorem edp079_compact_mass_inverse :
    edp079CompactMass * edp079CompactMassInverse = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [edp079CompactMass, edp079CompactMassInverse,
      Matrix.mul_apply, Fin.sum_univ_three]

set_option maxHeartbeats 1000000 in
/-- The exact rational dual-force bound used by the compact certificate. -/
theorem edp079_compact_force_bound :
    edp079CompactForce ⬝ᵥ (edp079CompactMassInverse *ᵥ edp079CompactForce) <
      (798 : ℚ) ^ 2 := by
  norm_num [edp079CompactForce, edp079CompactMassInverse,
    dotProduct, Matrix.mulVec, Fin.sum_univ_three]

theorem edp079_compact_mass_bending_leading_minors :
    0 < edp079CompactMass 0 0 ∧
      0 < edp079CompactMass 0 0 * edp079CompactMass 1 1 -
        edp079CompactMass 0 1 * edp079CompactMass 1 0 ∧
      0 < edp079CompactMass.det ∧
      0 < edp079CompactBending 0 0 ∧
      0 < edp079CompactBending 0 0 * edp079CompactBending 1 1 -
        edp079CompactBending 0 1 * edp079CompactBending 1 0 ∧
      0 < edp079CompactBending.det := by
  norm_num [edp079CompactMass, edp079CompactBending, Matrix.det_fin_three]

def edp079CompactRealForm (M : Matrix (Fin 3) (Fin 3) ℚ) (x y z : ℝ) : ℝ :=
  (M 0 0 : ℝ) * x ^ 2 + 2 * (M 0 1 : ℝ) * x * y +
    2 * (M 0 2 : ℝ) * x * z + (M 1 1 : ℝ) * y ^ 2 +
    2 * (M 1 2 : ℝ) * y * z + (M 2 2 : ℝ) * z ^ 2

/-- Both rational Ritz forms are strictly positive on nonzero real
coordinates. Identification of their remaining entries with physical
integrals is separate. -/
theorem edp079_compact_mass_bending_real_positive (x y z : ℝ)
    (hnonzero : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    0 < edp079CompactRealForm edp079CompactMass x y z ∧
      0 < edp079CompactRealForm edp079CompactBending x y z := by
  constructor
  · unfold edp079CompactRealForm
    apply edp079_symmetric_three_positive
      (edp079CompactMass 0 0 : ℝ) (edp079CompactMass 0 1 : ℝ)
      (edp079CompactMass 0 2 : ℝ) (edp079CompactMass 1 1 : ℝ)
      (edp079CompactMass 1 2 : ℝ) (edp079CompactMass 2 2 : ℝ) x y z
    · norm_num [edp079CompactMass]
    · norm_num [edp079CompactMass]
    · norm_num [edp079CompactMass]
    · exact hnonzero
  · unfold edp079CompactRealForm
    apply edp079_symmetric_three_positive
      (edp079CompactBending 0 0 : ℝ) (edp079CompactBending 0 1 : ℝ)
      (edp079CompactBending 0 2 : ℝ) (edp079CompactBending 1 1 : ℝ)
      (edp079CompactBending 1 2 : ℝ) (edp079CompactBending 2 2 : ℝ) x y z
    · norm_num [edp079CompactBending]
    · norm_num [edp079CompactBending]
    · norm_num [edp079CompactBending]
    · exact hnonzero

set_option maxHeartbeats 1000000 in
/-- The rational approximant is a polynomial in the generalized Ritz matrix. -/
theorem edp079_compact_polynomial_identity :
    edp079CompactB = edp079CompactBPolynomial := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [edp079CompactB, edp079CompactBPolynomial, edp079CompactA,
      Matrix.mul_apply, Fin.sum_univ_three]

/-- The polynomial approximant sends the first Ritz coordinate to the
compact rational test used in the virial witness. -/
theorem edp079_compact_test_coordinates :
    edp079CompactB 0 0 = 88607 / 1000 ∧
      edp079CompactB 1 0 = 416109 / 1000 ∧
      edp079CompactB 2 0 = 467057 / 1000 := by
  norm_num [edp079CompactB]

/-- The physical integral of the compact test leaves a negative margin
even after the rational error allowance used by the certificate. -/
theorem edp079_compact_physical_negative_margin :
    (∫ x in (0 : ℝ)..1,
      edp079VirialWitnessUSlope x * (edp079VirialWitnessUCurve x)^2 *
        edp079VirialWitnessVSlope x +
      (edp079VirialWitnessUSlope x)^2 * edp079VirialWitnessUCurve x *
        edp079VirialWitnessVCurve x) / 1000 +
      798 * (13 / 50) * 2 < 0 := by
  rw [edp079_virial_witness_exact]
  norm_num

def edp079CompactResidual : Matrix (Fin 3) (Fin 3) ℚ :=
  edp079CompactA - edp079CompactB * edp079CompactB

set_option maxHeartbeats 2000000 in
/-- Exact rational trace-residual bound for the square-root approximant. -/
theorem edp079_compact_residual_trace_lt_four :
    (edp079CompactResidual * edp079CompactResidual) 0 0 +
      (edp079CompactResidual * edp079CompactResidual) 1 1 +
      (edp079CompactResidual * edp079CompactResidual) 2 2 < 4 := by
  norm_num [edp079CompactResidual, edp079CompactA, edp079CompactB,
    Matrix.mul_apply, Fin.sum_univ_three]

def edp079CompactPositivePart : Matrix (Fin 3) (Fin 3) ℚ :=
  edp079CompactMass * (edp079CompactB - 1)

set_option maxHeartbeats 1000000 in
theorem edp079_compact_positive_part_symmetric :
    edp079CompactPositivePart.transpose = edp079CompactPositivePart := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [edp079CompactPositivePart, edp079CompactMass, edp079CompactB,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]

set_option maxHeartbeats 2000000 in
/-- Rational leading-minor checks for the compact positive part. -/
theorem edp079_compact_leading_minors :
    0 < edp079CompactPositivePart 0 0 ∧
      0 < edp079CompactPositivePart 0 0 * edp079CompactPositivePart 1 1 -
        edp079CompactPositivePart 0 1 * edp079CompactPositivePart 1 0 ∧
      0 < edp079CompactPositivePart.det := by
  norm_num [edp079CompactPositivePart, edp079CompactMass, edp079CompactB,
    Matrix.det_fin_three, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Fin.sum_univ_three]

/-- The verified compact matrix has a positive quadratic form on every
nonzero real vector. -/
theorem edp079_compact_positive_part_real (x y z : ℝ)
    (hnonzero : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    0 < (edp079CompactPositivePart 0 0 : ℝ) * x ^ 2 +
      2 * (edp079CompactPositivePart 0 1 : ℝ) * x * y +
      2 * (edp079CompactPositivePart 0 2 : ℝ) * x * z +
      (edp079CompactPositivePart 1 1 : ℝ) * y ^ 2 +
      2 * (edp079CompactPositivePart 1 2 : ℝ) * y * z +
      (edp079CompactPositivePart 2 2 : ℝ) * z ^ 2 := by
  have h10 : edp079CompactPositivePart 1 0 = edp079CompactPositivePart 0 1 := by
    simpa only [Matrix.transpose_apply] using
      congrArg (fun m : Matrix (Fin 3) (Fin 3) ℚ => m 0 1)
        edp079_compact_positive_part_symmetric
  have h20 : edp079CompactPositivePart 2 0 = edp079CompactPositivePart 0 2 := by
    simpa only [Matrix.transpose_apply] using
      congrArg (fun m : Matrix (Fin 3) (Fin 3) ℚ => m 0 2)
        edp079_compact_positive_part_symmetric
  have h21 : edp079CompactPositivePart 2 1 = edp079CompactPositivePart 1 2 := by
    simpa only [Matrix.transpose_apply] using
      congrArg (fun m : Matrix (Fin 3) (Fin 3) ℚ => m 1 2)
        edp079_compact_positive_part_symmetric
  have hminor : 0 < edp079CompactPositivePart 0 0 * edp079CompactPositivePart 1 1 -
      (edp079CompactPositivePart 0 1) ^ 2 := by
    have h := edp079_compact_leading_minors.2.1
    rw [h10] at h
    nlinarith
  have hdet : 0 < edp079CompactPositivePart 0 0 * edp079CompactPositivePart 1 1 *
      edp079CompactPositivePart 2 2 +
      2 * edp079CompactPositivePart 0 1 * edp079CompactPositivePart 0 2 *
        edp079CompactPositivePart 1 2 -
      edp079CompactPositivePart 0 0 * (edp079CompactPositivePart 1 2) ^ 2 -
      edp079CompactPositivePart 1 1 * (edp079CompactPositivePart 0 2) ^ 2 -
      edp079CompactPositivePart 2 2 * (edp079CompactPositivePart 0 1) ^ 2 := by
    have heq : edp079CompactPositivePart.det =
        edp079CompactPositivePart 0 0 * edp079CompactPositivePart 1 1 *
          edp079CompactPositivePart 2 2 +
        2 * edp079CompactPositivePart 0 1 * edp079CompactPositivePart 0 2 *
          edp079CompactPositivePart 1 2 -
        edp079CompactPositivePart 0 0 * (edp079CompactPositivePart 1 2) ^ 2 -
        edp079CompactPositivePart 1 1 * (edp079CompactPositivePart 0 2) ^ 2 -
        edp079CompactPositivePart 2 2 * (edp079CompactPositivePart 0 1) ^ 2 := by
      rw [Matrix.det_fin_three, h10, h20, h21]
      ring
    rw [← heq]
    exact edp079_compact_leading_minors.2.2
  apply edp079_symmetric_three_positive
    (edp079CompactPositivePart 0 0 : ℝ) (edp079CompactPositivePart 0 1 : ℝ)
    (edp079CompactPositivePart 0 2 : ℝ) (edp079CompactPositivePart 1 1 : ℝ)
    (edp079CompactPositivePart 1 2 : ℝ) (edp079CompactPositivePart 2 2 : ℝ)
    x y z
  · exact_mod_cast edp079_compact_leading_minors.1
  · exact_mod_cast hminor
  · exact_mod_cast hdet
  · exact hnonzero

/-- Conditional spectral conclusion for the compact witness. The
identification of the concrete matrices with a common eigenbasis and its
coordinates is intentionally explicit in the hypotheses. -/
theorem edp079_compact_conditional_spectral_negative
    (indices : Finset ℕ) (a b u g : ℕ → ℝ)
    (ha : ∀ i ∈ indices, 0 ≤ a i)
    (hb : ∀ i ∈ indices, 1 ≤ b i)
    (htrace : (∑ i ∈ indices, (a i - (b i) ^ 2) ^ 2) ≤ (2 : ℝ) ^ 2)
    (hu : (∑ i ∈ indices, (u i) ^ 2) ≤ (13 / 50 : ℝ) ^ 2)
    (hg : (∑ i ∈ indices, (g i) ^ 2) ≤ (798 : ℝ) ^ 2)
    (hpairing : (∑ i ∈ indices, g i * u i * b i) =
      (∫ x in (0 : ℝ)..1,
        edp079VirialWitnessUSlope x * (edp079VirialWitnessUCurve x)^2 *
          edp079VirialWitnessVSlope x +
        (edp079VirialWitnessUSlope x)^2 * edp079VirialWitnessUCurve x *
          edp079VirialWitnessVCurve x) / 1000) :
    (∑ i ∈ indices, g i * u i * Real.sqrt (a i)) < 0 := by
  have h := edp079_finite_l2_sqrt_virial_transfer indices a b u g
    2 (13 / 50) 798 (by norm_num) (by norm_num) (by norm_num)
    ha hb htrace hu hg
  rw [hpairing] at h
  have hmargin := edp079_compact_physical_negative_margin
  linarith

#print axioms edp079_symmetric_three_positive
#print axioms edp079_finite_l2_sqrt_virial_transfer
#print axioms edp079_compact_matrix_relation
#print axioms edp079_compact_mass_inverse
#print axioms edp079_compact_force_bound
#print axioms edp079_compact_force_first_integral
#print axioms edp079_compact_mass_bending_leading_minors
#print axioms edp079_compact_mass_bending_real_positive
#print axioms edp079_compact_polynomial_identity
#print axioms edp079_compact_test_coordinates
#print axioms edp079_compact_physical_negative_margin
#print axioms edp079_compact_residual_trace_lt_four
#print axioms edp079_compact_positive_part_symmetric
#print axioms edp079_compact_leading_minors
#print axioms edp079_compact_positive_part_real
#print axioms edp079_compact_conditional_spectral_negative

end EDP079

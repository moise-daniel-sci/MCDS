module

public import MCDS.EDP079GalerkinCompactness
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

open Filter MeasureTheory Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace EDP079

/-- Operator monotonicity recovers the order of two positive matrices from
the order of their squares. -/
theorem edp079_positive_matrix_le_of_square_le
    {N : ℕ} (B D : Matrix (Fin N) (Fin N) ℂ)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (h : B ^ 2 ≤ D ^ 2) : B ≤ D := by
  have hs := CFC.sqrt_le_sqrt (B ^ 2) (D ^ 2) h
  simpa only [CFC.sqrt_sq B hB, CFC.sqrt_sq D hD] using hs

private theorem edp079_matrix_posSemidef_complexify
    {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.PosSemidef) :
    (A.map (fun x : ℝ => (x : ℂ))).PosSemidef := by
  have hroot := CFC.sqrt_nonneg A
  have hsq := CFC.sq_sqrt A hA.nonneg
  have hfact : A = (CFC.sqrt A)ᴴ * CFC.sqrt A := by
    rw [hroot.posSemidef.isHermitian.eq]
    simpa only [pow_two] using hsq.symm
  rw [hfact]
  change (((CFC.sqrt A)ᴴ * CFC.sqrt A).map Complex.ofRealHom).PosSemidef
  rw [Matrix.map_mul, Matrix.conjTranspose_map]
  apply Matrix.posSemidef_conjTranspose_mul_self
  intro x
  simp

private theorem edp079_matrix_posSemidef_of_complexify
    {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (hSym : A.IsSymm)
    (hA : (A.map (fun x : ℝ => (x : ℂ))).PosSemidef) : A.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact Matrix.isHermitian_iff_isSymm.mpr hSym
  · intro a
    have h := hA.dotProduct_mulVec_nonneg (fun i => (a i : ℂ))
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
      Matrix.map_apply] at h
    change 0 ≤ ∑ i : Fin N, a i * ∑ j : Fin N, A i j * a j
    exact_mod_cast h

/-- Operator monotonicity of the square root, transferred to real matrices. -/
theorem edp079_real_positive_matrix_le_of_square_le
    {N : ℕ} (B D : Matrix (Fin N) (Fin N) ℝ)
    (hB : B.PosSemidef) (hD : D.PosSemidef) (h : B ^ 2 ≤ D ^ 2) : B ≤ D := by
  let BC := B.map Complex.ofRealHom
  let DC := D.map Complex.ofRealHom
  have hBC : 0 ≤ BC := (edp079_matrix_posSemidef_complexify B hB).nonneg
  have hDC : 0 ≤ DC := (edp079_matrix_posSemidef_complexify D hD).nonneg
  have hsq : BC ^ 2 ≤ DC ^ 2 := by
    apply Matrix.le_iff.mpr
    have hr : (D ^ 2 - B ^ 2).PosSemidef := Matrix.le_iff.mp h
    have hc := edp079_matrix_posSemidef_complexify (D ^ 2 - B ^ 2) hr
    change ((D ^ 2 - B ^ 2).map Complex.ofRealHom).PosSemidef at hc
    rw [Matrix.map_sub, Matrix.map_pow, Matrix.map_pow] at hc
    · exact hc
    · exact Complex.ofReal_sub
  have hl := edp079_positive_matrix_le_of_square_le BC DC hBC hDC hsq
  apply Matrix.le_iff.mpr
  apply edp079_matrix_posSemidef_of_complexify
  · exact hD.isHermitian.isSymm.sub hB.isHermitian.isSymm
  · have hc : (DC - BC).PosSemidef := Matrix.le_iff.mp hl
    change ((D - B).map Complex.ofRealHom).PosSemidef
    rw [Matrix.map_sub]
    · exact hc
    · exact Complex.ofReal_sub

/-- A coherent sequence of finite clamped biharmonic eigenfamilies. The
existence and completeness of such a sequence are not asserted here. -/
structure EDP079SpectralEigenGalerkinFamily (L : ℝ) where
  finite : ∀ N : ℕ, EDP079BiharmonicEigenGalerkinFamily L N
  eigenvalue : ℕ → ℝ
  eigenvalue_pos : ∀ k, 0 < eigenvalue k
  eigenvalue_strictMono : StrictMono eigenvalue
  eigenvalue_tendsto : Tendsto eigenvalue atTop atTop
  finite_eigenvalue : ∀ N (i : Fin N), (finite N).eigenvalue i = eigenvalue i.val
  mode_compatible : ∀ N M (i : Fin N) (j : Fin M), i.val = j.val →
    (finite N).toGalerkinFamily.mode i = (finite M).toGalerkinFamily.mode j
  stiffness_orthogonal : ∀ N (i j : Fin N),
    (∫ x in (0 : ℝ)..L,
      ((finite N).toGalerkinFamily.mode i).phixx x *
        ((finite N).toGalerkinFamily.mode j).phixx x) =
      if i = j then eigenvalue i.val else 0

/-- Modal coefficients of the biharmonic test `A u_N`. -/
def edp079SpectralEigenTestCoefficients
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (a : EDP079GalerkinCoefficients N) : EDP079GalerkinCoefficients N :=
  fun i => family.eigenvalue i.val * a i

/-- Finite spectral truncation commutes with the diagonal operator on
coefficient sequences. -/
theorem edp079SpectralEigen_truncation_commutes
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    (N : ℕ) (a : ℕ → ℝ) :
    (fun k => if k < N then family.eigenvalue k * a k else 0) =
      fun k => family.eigenvalue k * (if k < N then a k else 0) := by
  funext k
  split <;> simp_all

/-- The spectral test is exactly the represented fourth derivative. -/
theorem edp079SpectralEigen_test_eq_fourth_derivative
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (a : EDP079GalerkinCoefficients N) (x : ℝ) :
    edp079GalerkinApproximation (family.finite N).toGalerkinFamily
      (edp079SpectralEigenTestCoefficients family a) x =
      edp079GalerkinApproximationXXXX (family.finite N) a x := by
  rw [edp079GalerkinApproximationXXXX_eq_weighted_modes]
  congr 1
  funext i
  simp [edp079SpectralEigenTestCoefficients, family.finite_eigenvalue]

/-- The bending form paired with a single eigenmode diagonalizes. -/
theorem edp079SpectralEigen_bending_mode
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (a : EDP079GalerkinCoefficients N) (i : Fin N) :
    (∫ x in (0 : ℝ)..L,
      edp079GalerkinApproximationXX (family.finite N).toGalerkinFamily a x *
        ((family.finite N).toGalerkinFamily.mode i).phixx x) =
      family.eigenvalue i.val * a i := by
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      IntervalIntegrable
        (fun x => a j *
          (((family.finite N).toGalerkinFamily.mode j).phixx x *
            ((family.finite N).toGalerkinFamily.mode i).phixx x)) volume 0 L := by
    intro j hj
    exact ((((family.finite N).toGalerkinFamily.mode j).phixx_continuousOn.mul
      ((family.finite N).toGalerkinFamily.mode i).phixx_continuousOn).const_mul
        (a j)).intervalIntegrable
  have heq : (fun x => edp079GalerkinApproximationXX
      (family.finite N).toGalerkinFamily a x *
        ((family.finite N).toGalerkinFamily.mode i).phixx x) =
      fun x => ∑ j : Fin N, a j *
        (((family.finite N).toGalerkinFamily.mode j).phixx x *
          ((family.finite N).toGalerkinFamily.mode i).phixx x) := by
    funext x
    simp only [edp079GalerkinApproximationXX, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [heq, intervalIntegral.integral_finsetSum hterm]
  simp only [intervalIntegral.integral_const_mul, family.stiffness_orthogonal]
  simp
  ring

/-- Coefficients of the admissible test `A^(1/2) u_N`. -/
noncomputable def edp079SpectralHalfTestCoefficients
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (a : EDP079GalerkinCoefficients N) : EDP079GalerkinCoefficients N :=
  fun i => Real.sqrt (family.eigenvalue i.val) * a i

theorem edp079SpectralHalf_weight_eq_rpow
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L) (i : ℕ) :
    family.eigenvalue i * Real.sqrt (family.eigenvalue i) =
      family.eigenvalue i ^ ((3 : ℝ) / 2) := by
  calc
    family.eigenvalue i * Real.sqrt (family.eigenvalue i) =
        family.eigenvalue i ^ (1 : ℝ) * family.eigenvalue i ^ ((1 : ℝ) / 2) := by
          rw [Real.rpow_one, Real.sqrt_eq_rpow]
    _ = family.eigenvalue i ^ ((1 : ℝ) + 1 / 2) :=
      (Real.rpow_add (family.eigenvalue_pos i) _ _).symm
    _ = family.eigenvalue i ^ ((3 : ℝ) / 2) := by norm_num

/-- Coefficients of the clamped finite-dimensional solution `A^(-1/2) v`. -/
noncomputable def edp079SpectralHalfInverseCoefficients
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (v : EDP079GalerkinCoefficients N) : EDP079GalerkinCoefficients N :=
  fun i => v i / Real.sqrt (family.eigenvalue i.val)

/-- The finite-dimensional resolvent stays in the clamped Galerkin space and
its fourth derivative is the half-spectral test. -/
theorem edp079SpectralHalfInverse_fourth_derivative
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (v : EDP079GalerkinCoefficients N) (x : ℝ) :
    edp079GalerkinApproximationXXXX (family.finite N)
        (edp079SpectralHalfInverseCoefficients family v) x =
      edp079GalerkinApproximation (family.finite N).toGalerkinFamily
        (edp079SpectralHalfTestCoefficients family v) x := by
  rw [← edp079SpectralEigen_test_eq_fourth_derivative]
  congr 1
  funext i
  dsimp [edp079SpectralEigenTestCoefficients, edp079SpectralHalfInverseCoefficients,
    edp079SpectralHalfTestCoefficients]
  have hr : 0 < Real.sqrt (family.eigenvalue i.val) :=
    Real.sqrt_pos.2 (family.eigenvalue_pos i.val)
  have hs := Real.sq_sqrt (family.eigenvalue_pos i.val).le
  field_simp
  rw [← hs, Real.sqrt_sq (le_of_lt hr)]
  ring

/-- The resolvent's bending pairing is exactly the half-spectral energy. -/
theorem edp079SpectralHalfInverse_bending_pairing
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (v : EDP079GalerkinCoefficients N) :
    (∫ x in (0 : ℝ)..L,
      edp079GalerkinApproximationXX (family.finite N).toGalerkinFamily
        (edp079SpectralHalfInverseCoefficients family v) x *
      edp079GalerkinApproximationXX (family.finite N).toGalerkinFamily v x) =
      ∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) * v i ^ 2 := by
  let w := edp079SpectralHalfInverseCoefficients family v
  let b := edp079GalerkinApproximationXX (family.finite N).toGalerkinFamily w
  have hb : ContinuousOn b (Set.uIcc 0 L) :=
    edp079GalerkinApproximationXX_continuousOn
      (family.finite N).toEDP079IntervalIndependentGalerkinFamily w
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      IntervalIntegrable (fun x => v i * (b x *
        ((family.finite N).toGalerkinFamily.mode i).phixx x)) volume 0 L := by
    intro i hi
    exact ((hb.mul ((family.finite N).toGalerkinFamily.mode i).phixx_continuousOn).const_mul
      (v i)).intervalIntegrable
  have heq : (fun x => b x *
      edp079GalerkinApproximationXX (family.finite N).toGalerkinFamily v x) =
      fun x => ∑ i : Fin N, v i * (b x *
        ((family.finite N).toGalerkinFamily.mode i).phixx x) := by
    funext x
    simp only [edp079GalerkinApproximationXX, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  change (∫ x in (0 : ℝ)..L, b x *
    edp079GalerkinApproximationXX (family.finite N).toGalerkinFamily v x) = _
  rw [heq, intervalIntegral.integral_finsetSum hterm]
  simp only [intervalIntegral.integral_const_mul]
  change (∑ i : Fin N, v i * (∫ x in (0 : ℝ)..L,
    edp079GalerkinApproximationXX (family.finite N).toGalerkinFamily w x *
      ((family.finite N).toGalerkinFamily.mode i).phixx x)) = _
  simp only [edp079SpectralEigen_bending_mode]
  apply Finset.sum_congr rfl
  intro i hi
  dsimp [w, edp079SpectralHalfInverseCoefficients]
  have hr : 0 < Real.sqrt (family.eigenvalue i.val) :=
    Real.sqrt_pos.2 (family.eigenvalue_pos i.val)
  have hs := Real.sq_sqrt (family.eigenvalue_pos i.val).le
  field_simp
  rw [← hs, Real.sqrt_sq (le_of_lt hr)]

/-- Mass orthonormality identifies the test mass with the curvature energy. -/
theorem edp079SpectralHalf_test_mass
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (a : EDP079GalerkinCoefficients N) :
    (∫ x in (0 : ℝ)..L,
      (edp079GalerkinApproximation (family.finite N).toGalerkinFamily
        (edp079SpectralHalfTestCoefficients family a) x) ^ 2) =
      ∑ i : Fin N, family.eigenvalue i.val * a i ^ 2 := by
  have hmass : edp079GalerkinMassQuadraticForm (family.finite N).toGalerkinFamily
      (edp079SpectralHalfTestCoefficients family a) =
      ∑ i : Fin N, (edp079SpectralHalfTestCoefficients family a i) ^ 2 := by
    unfold edp079GalerkinMassQuadraticForm
    rw [(family.finite N).mass_orthonormal]
    simp [Matrix.one_apply, mul_ite, ite_mul, pow_two]
  rw [edp079GalerkinApproximation_integral_sq_eq_massQuadraticForm, hmass]
  apply Finset.sum_congr rfl
  intro i hi
  dsimp [edp079SpectralHalfTestCoefficients]
  rw [mul_pow, Real.sq_sqrt (family.eigenvalue_pos i.val).le]

/-- The stiffness normalization identifies curvature energy with modal energy. -/
theorem edp079SpectralEigen_curvature_energy
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (a : EDP079GalerkinCoefficients N) :
    (∫ x in (0 : ℝ)..L,
      (edp079GalerkinApproximationXX (family.finite N).toGalerkinFamily a x) ^ 2) =
      ∑ i : Fin N, family.eigenvalue i.val * a i ^ 2 := by
  let b := edp079GalerkinApproximationXX (family.finite N).toGalerkinFamily a
  have hb : ContinuousOn b (Set.uIcc 0 L) :=
    edp079GalerkinApproximationXX_continuousOn
      (family.finite N).toEDP079IntervalIndependentGalerkinFamily a
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      IntervalIntegrable (fun x => a i * (b x *
        ((family.finite N).toGalerkinFamily.mode i).phixx x)) volume 0 L := by
    intro i hi
    exact ((hb.mul ((family.finite N).toGalerkinFamily.mode i).phixx_continuousOn).const_mul
      (a i)).intervalIntegrable
  have heq : (fun x => b x ^ 2) =
      fun x => ∑ i : Fin N, a i * (b x *
        ((family.finite N).toGalerkinFamily.mode i).phixx x) := by
    funext x
    calc
      b x ^ 2 = (∑ i : Fin N, a i *
          ((family.finite N).toGalerkinFamily.mode i).phixx x) * b x := by
        simp [pow_two, b]
      _ = ∑ i : Fin N, a i * (b x *
          ((family.finite N).toGalerkinFamily.mode i).phixx x) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        ring
  change (∫ x in (0 : ℝ)..L, b x ^ 2) = _
  rw [heq, intervalIntegral.integral_finsetSum hterm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [intervalIntegral.integral_const_mul, edp079SpectralEigen_bending_mode]
  ring

/-- Energy estimate for the finite clamped biharmonic resolvent. The premise
is the dual `H⁻¹` bound on the forcing paired with the solution. -/
theorem edp079SpectralEigen_resolvent_Hminus1_to_H1
    {L : ℝ} (hL : 0 ≤ L)
    (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (a : EDP079GalerkinCoefficients N) {F : ℝ} (hF : 0 ≤ F)
    (hforcing :
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinApproximationXX (family.finite N).toGalerkinFamily a x) ^ 2) ≤
      F * Real.sqrt (∫ x in (0 : ℝ)..L,
        (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily a x) ^ 2)) :
    Real.sqrt (∫ x in (0 : ℝ)..L,
      (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily a x) ^ 2) ≤
        L ^ 2 * F := by
  let basis := (family.finite N).toEDP079IntervalIndependentGalerkinFamily
  let W := Real.sqrt (∫ x in (0 : ℝ)..L,
    (edp079GalerkinApproximationX basis.toGalerkinFamily a x) ^ 2)
  let E := ∫ x in (0 : ℝ)..L,
    (edp079GalerkinApproximationXX basis.toGalerkinFamily a x) ^ 2
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hWsq : W ^ 2 = ∫ x in (0 : ℝ)..L,
      (edp079GalerkinApproximationX basis.toGalerkinFamily a x) ^ 2 := by
    apply Real.sq_sqrt
    exact intervalIntegral.integral_nonneg hL (fun _ _ => sq_nonneg _)
  have hp := edp079_poincare_1d hL
    (by simpa [Set.uIcc_of_le hL] using edp079GalerkinApproximationX_continuousOn basis a)
    (by simpa [Set.uIcc_of_le hL] using edp079GalerkinApproximationXX_continuousOn basis a)
    (fun x _ => edp079GalerkinApproximationX_hasDerivAt basis.toGalerkinFamily a x)
    (edp079GalerkinApproximationX_zero_left basis.toGalerkinFamily a)
  rw [← hWsq] at hp
  change W ^ 2 ≤ L ^ 2 * E at hp
  change E ≤ F * W at hforcing
  change W ≤ L ^ 2 * F
  by_cases hz : W = 0
  · rw [hz]
    exact mul_nonneg (sq_nonneg L) hF
  · have hpos : 0 < W := lt_of_le_of_ne hW (Ne.symm hz)
    have hmul := mul_nonneg (sq_nonneg L) (sub_nonneg.mpr hforcing)
    nlinarith

/-- Bessel's inequality for the finite mass-orthonormal eigenfamily. -/
theorem edp079SpectralEigen_bessel
    {L : ℝ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (f : ℝ → ℝ) (hf : ContinuousOn f (Set.uIcc 0 L)) :
    (∑ i : Fin N,
      (∫ x in (0 : ℝ)..L, f x * ((family.finite N).toGalerkinFamily.mode i).phi x) ^ 2) ≤
      ∫ x in (0 : ℝ)..L, (f x) ^ 2 := by
  let basis := (family.finite N).toEDP079IntervalIndependentGalerkinFamily
  let d := edp079GalerkinL2ProjectionCoefficients basis hL f
  have hmode : ∀ i : Fin N, d i =
      ∫ x in (0 : ℝ)..L, f x * (basis.toGalerkinFamily.mode i).phi x := by
    intro i
    have h1 := edp079GalerkinL2Projection_mode_integral basis hL f i
    have h2 := edp079GalerkinInertialModeTerm_integral basis 1 d i
    simp only [basis, one_mul, (family.finite N).mass_orthonormal, Matrix.one_mulVec] at h2
    change (∫ x in (0 : ℝ)..L,
      edp079GalerkinApproximation basis.toGalerkinFamily d x *
        (basis.toGalerkinFamily.mode i).phi x) = _ at h1
    exact h2.symm.trans h1
  have hnorm :
      (∫ x in (0 : ℝ)..L, (edp079GalerkinL2Projection basis hL f x) ^ 2) =
        ∑ i : Fin N, d i ^ 2 := by
    change (∫ x in (0 : ℝ)..L,
      (edp079GalerkinApproximation basis.toGalerkinFamily d x) ^ 2) = _
    rw [edp079GalerkinApproximation_integral_sq_eq_massQuadraticForm]
    unfold edp079GalerkinMassQuadraticForm
    rw [(family.finite N).mass_orthonormal]
    simp [Matrix.one_apply, mul_ite, ite_mul, pow_two]
  have h := edp079GalerkinL2Projection_integral_sq_le basis hL f hf
  rw [hnorm] at h
  simpa only [hmode] using h

/-- The squared norm of the projected negative second derivative is bounded
by the curvature energy, uniformly in the dimension. -/
theorem edp079SpectralEigen_gradient_matrix_sq_le
    {L : ℝ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (a : EDP079GalerkinCoefficients N) :
    (∑ i : Fin N,
      (∫ x in (0 : ℝ)..L,
        edp079GalerkinApproximationX (family.finite N).toGalerkinFamily a x *
          ((family.finite N).toGalerkinFamily.mode i).phix x) ^ 2) ≤
      ∑ i : Fin N, family.eigenvalue i.val * a i ^ 2 := by
  let basis := (family.finite N).toEDP079IntervalIndependentGalerkinFamily
  let ux := edp079GalerkinApproximationX basis.toGalerkinFamily a
  let uxx := edp079GalerkinApproximationXX basis.toGalerkinFamily a
  have hux : ContinuousOn ux (Set.uIcc 0 L) :=
    edp079GalerkinApproximationX_continuousOn basis a
  have huxx : ContinuousOn uxx (Set.uIcc 0 L) :=
    edp079GalerkinApproximationXX_continuousOn basis a
  have hpair : ∀ i : Fin N,
      (∫ x in (0 : ℝ)..L, (-uxx x) * (basis.toGalerkinFamily.mode i).phi x) =
        ∫ x in (0 : ℝ)..L, ux x * (basis.toGalerkinFamily.mode i).phix x := by
    intro i
    let m := basis.toGalerkinFamily.mode i
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      m.phi_continuousOn hux
      (fun x _ => m.hasDerivAt_phi x)
      (fun x _ => edp079GalerkinApproximationX_hasDerivAt basis.toGalerkinFamily a x)
      m.phix_continuousOn.intervalIntegrable huxx.intervalIntegrable
    rw [m.phi_zero_left, m.phi_zero_right] at h
    simp only [zero_mul, sub_self, zero_sub] at h
    have hfun : (fun x => (-uxx x) * m.phi x) = fun x => -(m.phi x * uxx x) := by
      funext x
      ring
    rw [hfun, intervalIntegral.integral_neg]
    have hcomm : (fun x => ux x * m.phix x) = fun x => m.phix x * ux x := by
      funext x
      ring
    rw [hcomm]
    linarith
  have h := edp079SpectralEigen_bessel hL family (N := N) (fun x => -uxx x) huxx.neg
  change (∑ i : Fin N,
      (∫ x in (0 : ℝ)..L, (-uxx x) * (basis.toGalerkinFamily.mode i).phi x) ^ 2) ≤
      ∫ x in (0 : ℝ)..L, (-uxx x) ^ 2 at h
  simp only [neg_sq, hpair] at h
  rw [edp079SpectralEigen_curvature_energy family a] at h
  exact h

/-- Matrix of the gradient form in the mass-orthonormal eigenfamily. -/
noncomputable def edp079SpectralGradientMatrix
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => ∫ x in (0 : ℝ)..L,
    ((family.finite N).toGalerkinFamily.mode i).phix x *
      ((family.finite N).toGalerkinFamily.mode j).phix x

/-- Matrix multiplication is the collection of gradient-mode pairings. -/
theorem edp079SpectralGradientMatrix_mulVec
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (a : EDP079GalerkinCoefficients N) (i : Fin N) :
    Matrix.mulVec (edp079SpectralGradientMatrix family N) a i =
      ∫ x in (0 : ℝ)..L,
        edp079GalerkinApproximationX (family.finite N).toGalerkinFamily a x *
          ((family.finite N).toGalerkinFamily.mode i).phix x := by
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin N)), IntervalIntegrable
      (fun x => a j *
        (((family.finite N).toGalerkinFamily.mode i).phix x *
          ((family.finite N).toGalerkinFamily.mode j).phix x)) volume 0 L := by
    intro j hj
    exact ((((family.finite N).toGalerkinFamily.mode i).phix_continuousOn.mul
      ((family.finite N).toGalerkinFamily.mode j).phix_continuousOn).const_mul
        (a j)).intervalIntegrable
  have heq : (fun x =>
      edp079GalerkinApproximationX (family.finite N).toGalerkinFamily a x *
        ((family.finite N).toGalerkinFamily.mode i).phix x) =
      fun x => ∑ j : Fin N, a j *
        (((family.finite N).toGalerkinFamily.mode i).phix x *
          ((family.finite N).toGalerkinFamily.mode j).phix x) := by
    funext x
    simp only [edp079GalerkinApproximationX, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [heq, intervalIntegral.integral_finsetSum hint]
  simp only [intervalIntegral.integral_const_mul, Matrix.mulVec, dotProduct,
    edp079SpectralGradientMatrix, mul_comm]

/-- The gradient matrix has the exact nonnegative gradient quadratic form. -/
theorem edp079SpectralGradientMatrix_quadratic_form
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (a : EDP079GalerkinCoefficients N) :
    (∑ i : Fin N, a i * Matrix.mulVec (edp079SpectralGradientMatrix family N) a i) =
      ∫ x in (0 : ℝ)..L,
        (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily a x) ^ 2 := by
  let basis := (family.finite N).toEDP079IntervalIndependentGalerkinFamily
  let ux := edp079GalerkinApproximationX basis.toGalerkinFamily a
  have hux : ContinuousOn ux (Set.uIcc 0 L) :=
    edp079GalerkinApproximationX_continuousOn basis a
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      IntervalIntegrable (fun x => a i * (ux x * (basis.toGalerkinFamily.mode i).phix x))
        volume 0 L := by
    intro i hi
    exact ((hux.mul (basis.toGalerkinFamily.mode i).phix_continuousOn).const_mul
      (a i)).intervalIntegrable
  have heq : (fun x => ux x ^ 2) = fun x => ∑ i : Fin N,
      a i * (ux x * (basis.toGalerkinFamily.mode i).phix x) := by
    funext x
    calc
      ux x ^ 2 = (∑ i : Fin N, a i * (basis.toGalerkinFamily.mode i).phix x) *
          ux x := by simp [ux, pow_two]
      _ = ∑ i : Fin N, a i * (ux x * (basis.toGalerkinFamily.mode i).phix x) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        ring
  change (∑ i : Fin N, a i * Matrix.mulVec (edp079SpectralGradientMatrix family N) a i) =
    ∫ x in (0 : ℝ)..L, ux x ^ 2
  rw [heq, intervalIntegral.integral_finsetSum hint]
  simp only [intervalIntegral.integral_const_mul, edp079SpectralGradientMatrix_mulVec]
  rfl

/-- The gradient matrix is symmetric. -/
theorem edp079SpectralGradientMatrix_symmetric
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L) (N : ℕ) :
    (edp079SpectralGradientMatrix family N).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [edp079SpectralGradientMatrix, mul_comm]

/-- The gradient matrix is positive semidefinite. -/
theorem edp079SpectralGradientMatrix_posSemidef
    {L : ℝ} (hL : 0 ≤ L)
    (family : EDP079SpectralEigenGalerkinFamily L) (N : ℕ) :
    (edp079SpectralGradientMatrix family N).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact Matrix.isHermitian_iff_isSymm.mpr
      (edp079SpectralGradientMatrix_symmetric family N)
  · intro a
    have h : 0 ≤ ∫ x in (0 : ℝ)..L,
        (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily a x) ^ 2 :=
      intervalIntegral.integral_nonneg hL (fun x _ => sq_nonneg _)
    rw [← edp079SpectralGradientMatrix_quadratic_form family a] at h
    simpa [dotProduct] using h

/-- The coordinate form of `G_N² ≤ diag(λ)` derived from Bessel. -/
theorem edp079SpectralGradientMatrix_squared_bound
    {L : ℝ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (a : EDP079GalerkinCoefficients N) :
    (∑ i : Fin N, (Matrix.mulVec (edp079SpectralGradientMatrix family N) a i) ^ 2) ≤
      ∑ i : Fin N, family.eigenvalue i.val * a i ^ 2 := by
  simpa only [edp079SpectralGradientMatrix_mulVec] using
    edp079SpectralEigen_gradient_matrix_sq_le hL family a

/-- Bessel gives the Loewner-order estimate `G_N² ≤ diag(λ)` over the reals. -/
theorem edp079SpectralGradientMatrix_sq_le_diagonal
    {L : ℝ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L) (N : ℕ) :
    edp079SpectralGradientMatrix family N ^ 2 ≤
      Matrix.diagonal (fun i : Fin N => family.eigenvalue i.val) := by
  let G := edp079SpectralGradientMatrix family N
  let D : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.diagonal (fun i : Fin N => family.eigenvalue i.val)
  have hG := edp079SpectralGradientMatrix_posSemidef hL.le family N
  have hD : D.PosSemidef := Matrix.PosSemidef.diagonal (fun i => (family.eigenvalue_pos i.val).le)
  have hsym : G.IsSymm := edp079SpectralGradientMatrix_symmetric family N
  change G ^ 2 ≤ D
  apply Matrix.le_iff.mpr
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact hD.isHermitian.sub (hG.isHermitian.pow 2)
  · intro a
    have hB := edp079SpectralGradientMatrix_squared_bound hL family a
    change (∑ i : Fin N, (Matrix.mulVec G a i) ^ 2) ≤
      ∑ i : Fin N, family.eigenvalue i.val * a i ^ 2 at hB
    have hdot : dotProduct a (Matrix.mulVec (G ^ 2) a) =
        ∑ i : Fin N, (Matrix.mulVec G a i) ^ 2 := by
      rw [pow_two, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hsym.eq]
      simp [dotProduct, pow_two]
    have hdiag : dotProduct a (Matrix.mulVec D a) =
        ∑ i : Fin N, family.eigenvalue i.val * a i ^ 2 := by
      simp [D, Matrix.mulVec_diagonal, dotProduct, pow_two, mul_assoc, mul_comm]
    simpa [Matrix.sub_mulVec, dotProduct_sub, hdot, hdiag] using sub_nonneg.mpr hB

/-- The upper half of the spectral `H¹` comparison holds with constant one. -/
theorem edp079SpectralEigen_gradient_le_half_spectral
    {L : ℝ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (v : EDP079GalerkinCoefficients N) :
    (∫ x in (0 : ℝ)..L,
      (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily v x) ^ 2) ≤
      ∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) * v i ^ 2 := by
  let G := edp079SpectralGradientMatrix family N
  let D : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.diagonal (fun i => Real.sqrt (family.eigenvalue i.val))
  have hG : G.PosSemidef := edp079SpectralGradientMatrix_posSemidef hL.le family N
  have hD : D.PosSemidef := Matrix.PosSemidef.diagonal (fun i => Real.sqrt_nonneg _)
  have hDsq : D ^ 2 = Matrix.diagonal (fun i : Fin N => family.eigenvalue i.val) := by
    rw [show D = Matrix.diagonal (fun i => Real.sqrt (family.eigenvalue i.val)) from rfl,
      pow_two, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simp [← pow_two, Real.sq_sqrt (family.eigenvalue_pos i.val).le]
  have hsq : G ^ 2 ≤ D ^ 2 := by
    rw [hDsq]
    exact edp079SpectralGradientMatrix_sq_le_diagonal hL family N
  have hm := edp079_real_positive_matrix_le_of_square_le G D hG hD hsq
  have h := (Matrix.le_iff.mp hm).dotProduct_mulVec_nonneg v
  have hGform : dotProduct (star v) (G *ᵥ v) =
      ∫ x in (0 : ℝ)..L,
        (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily v x) ^ 2 := by
    simpa [G, dotProduct] using edp079SpectralGradientMatrix_quadratic_form family v
  have hDform : dotProduct (star v) (D *ᵥ v) =
      ∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) * v i ^ 2 := by
    simp [D, Matrix.mulVec_diagonal, dotProduct, pow_two, mul_assoc, mul_comm]
  rw [Matrix.sub_mulVec, dotProduct_sub, hGform, hDform] at h
  linarith

/-- The `H²` norm of the half-spectral test has the stronger `λ²` weight. -/
theorem edp079SpectralHalf_test_curvature_energy
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (a : EDP079GalerkinCoefficients N) :
    (∫ x in (0 : ℝ)..L,
      (edp079GalerkinApproximationXX (family.finite N).toGalerkinFamily
        (edp079SpectralHalfTestCoefficients family a) x) ^ 2) =
      ∑ i : Fin N, family.eigenvalue i.val ^ 2 * a i ^ 2 := by
  rw [edp079SpectralEigen_curvature_energy]
  apply Finset.sum_congr rfl
  intro i hi
  dsimp [edp079SpectralHalfTestCoefficients]
  rw [mul_pow, Real.sq_sqrt (family.eigenvalue_pos i.val).le]
  ring

/-- In dimension `N+1` the direct `H²` bound loses at most
`sqrt(λ_N)` relative to the half-spectral energy. -/
theorem edp079SpectralHalf_test_curvature_dimension_bound
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    (N : ℕ) (a : EDP079GalerkinCoefficients (N + 1)) :
    (∑ i : Fin (N + 1), family.eigenvalue i.val ^ 2 * a i ^ 2) ≤
      Real.sqrt (family.eigenvalue N) *
        ∑ i : Fin (N + 1),
          (family.eigenvalue i.val * Real.sqrt (family.eigenvalue i.val)) * a i ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hiN : i.val ≤ N := Nat.lt_succ_iff.mp i.isLt
  have hroot := Real.sqrt_le_sqrt (family.eigenvalue_strictMono.monotone hiN)
  have hsquare := Real.sq_sqrt (family.eigenvalue_pos i.val).le
  have hpos : 0 ≤ family.eigenvalue i.val *
      Real.sqrt (family.eigenvalue i.val) * a i ^ 2 :=
    mul_nonneg (mul_nonneg (family.eigenvalue_pos i.val).le (Real.sqrt_nonneg _))
      (sq_nonneg _)
  have hmul := mul_le_mul_of_nonneg_right hroot hpos
  have heq : Real.sqrt (family.eigenvalue i.val) *
      (family.eigenvalue i.val * Real.sqrt (family.eigenvalue i.val) * a i ^ 2) =
      family.eigenvalue i.val ^ 2 * a i ^ 2 := by
    calc
      _ = family.eigenvalue i.val * Real.sqrt (family.eigenvalue i.val) ^ 2 *
          a i ^ 2 := by ring
      _ = _ := by rw [hsquare]; ring
  rw [heq] at hmul
  exact hmul

/-- A single highest-frequency mode attains the loss of the finite-dimensional
bound. This concerns the `H²` test norm, not the `H¹` comparison. -/
theorem edp079SpectralHalf_single_mode_ratio
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L) (N : ℕ) :
    family.eigenvalue N ^ 2 =
      Real.sqrt (family.eigenvalue N) *
        (family.eigenvalue N * Real.sqrt (family.eigenvalue N)) := by
  have h := Real.sq_sqrt (family.eigenvalue_pos N).le
  nlinarith

/-- The `λ²` test-curvature weight cannot be bounded uniformly by the
`λ^(3/2)` weight over all modes. This does not rule out an `H¹` bound. -/
theorem edp079SpectralHalf_no_uniform_curvature_weight
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L) (C : ℝ) :
    ∃ k : ℕ, C * (family.eigenvalue k * Real.sqrt (family.eigenvalue k)) <
      family.eigenvalue k ^ 2 := by
  have hevent := (tendsto_atTop.1 family.eigenvalue_tendsto) ((|C| + 1) ^ 2 + 1)
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.1 hevent
  have hlarge := hk k (le_refl k)
  have hsquare := Real.sq_sqrt (family.eigenvalue_pos k).le
  have hroot : C < Real.sqrt (family.eigenvalue k) := by
    have hnonneg := Real.sqrt_nonneg (family.eigenvalue k)
    have hC := le_abs_self C
    nlinarith [sq_nonneg (Real.sqrt (family.eigenvalue k) - (|C| + 1))]
  have hpositive : 0 < family.eigenvalue k * Real.sqrt (family.eigenvalue k) :=
    mul_pos (family.eigenvalue_pos k) (Real.sqrt_pos.2 (family.eigenvalue_pos k))
  have h := mul_lt_mul_of_pos_right hroot hpositive
  refine ⟨k, ?_⟩
  have heq : Real.sqrt (family.eigenvalue k) *
      (family.eigenvalue k * Real.sqrt (family.eigenvalue k)) =
      family.eigenvalue k ^ 2 := by
    calc
      _ = family.eigenvalue k * Real.sqrt (family.eigenvalue k) ^ 2 := by ring
      _ = _ := by rw [hsquare]; ring
  rwa [heq] at h

/-- Poincaré on the clamped test derivative gives an `H²` estimate. -/
theorem edp079SpectralHalf_test_poincare
    {L : ℝ} (hL : 0 ≤ L)
    (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (a : EDP079GalerkinCoefficients N) :
    (∫ x in (0 : ℝ)..L,
      (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily
        (edp079SpectralHalfTestCoefficients family a) x) ^ 2) ≤
      L ^ 2 * ∑ i : Fin N, family.eigenvalue i.val ^ 2 * a i ^ 2 := by
  let d := edp079SpectralHalfTestCoefficients family a
  let basis := (family.finite N).toEDP079IntervalIndependentGalerkinFamily
  have h := edp079_poincare_1d hL
    (by simpa [Set.uIcc_of_le hL] using edp079GalerkinApproximationX_continuousOn basis d)
    (by simpa [Set.uIcc_of_le hL] using edp079GalerkinApproximationXX_continuousOn basis d)
    (fun x hx => edp079GalerkinApproximationX_hasDerivAt basis.toGalerkinFamily d x)
    (edp079GalerkinApproximationX_zero_left basis.toGalerkinFamily d)
  rw [edp079SpectralHalf_test_curvature_energy] at h
  exact h

/-- Norm form of Poincaré for the half-spectral test. -/
theorem edp079SpectralHalf_test_poincare_sqrt
    {L : ℝ} (hL : 0 ≤ L)
    (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (a : EDP079GalerkinCoefficients N) :
    Real.sqrt (∫ x in (0 : ℝ)..L,
      (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily
        (edp079SpectralHalfTestCoefficients family a) x) ^ 2) ≤
      L * Real.sqrt (∑ i : Fin N, family.eigenvalue i.val ^ 2 * a i ^ 2) := by
  have h := Real.sqrt_le_sqrt (edp079SpectralHalf_test_poincare hL family a)
  rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq_eq_abs, abs_of_nonneg hL] at h
  exact h

/-- Cauchy--Schwarz for continuous real fields on a finite interval. -/
theorem edp079_interval_integral_cauchy_schwarz
    {L : ℝ} (hL : 0 ≤ L) (f g : ℝ → ℝ)
    (hf : ContinuousOn f (Set.uIcc 0 L))
    (hg : ContinuousOn g (Set.uIcc 0 L)) :
    |∫ x in (0 : ℝ)..L, f x * g x| ≤
      Real.sqrt (∫ x in (0 : ℝ)..L, (f x) ^ 2) *
        Real.sqrt (∫ x in (0 : ℝ)..L, (g x) ^ 2) := by
  let A := ∫ x in (0 : ℝ)..L, (f x) ^ 2
  let B := ∫ x in (0 : ℝ)..L, (g x) ^ 2
  let C := ∫ x in (0 : ℝ)..L, f x * g x
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hL (fun _ _ => sq_nonneg _)
  have hff : IntervalIntegrable (fun x => (f x) ^ 2) volume 0 L :=
    (hf.pow 2).intervalIntegrable
  have hgg : IntervalIntegrable (fun x => (g x) ^ 2) volume 0 L :=
    (hg.pow 2).intervalIntegrable
  have hfg : IntervalIntegrable (fun x => f x * g x) volume 0 L :=
    (hf.mul hg).intervalIntegrable
  have hquad : ∀ t : ℝ, 0 ≤ B * (t * t) + (-2 * C) * t + A := by
    intro t
    have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..L, (f x - t * g x) ^ 2 :=
      intervalIntegral.integral_nonneg hL (fun _ _ => sq_nonneg _)
    have heq : (fun x => (f x - t * g x) ^ 2) =
        fun x => (f x ^ 2 + (-2 * t) * (f x * g x)) + t ^ 2 * g x ^ 2 := by
      funext x
      ring
    rw [heq, intervalIntegral.integral_add (hff.add (hfg.const_mul _)) (hgg.const_mul _),
      intervalIntegral.integral_add hff (hfg.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnonneg
    change 0 ≤ A + (-2 * t) * C + t ^ 2 * B at hnonneg
    nlinarith
  have hdisc := discrim_le_zero hquad
  have hsq : C ^ 2 ≤ A * B := by
    dsimp [discrim] at hdisc
    nlinarith
  calc
    |C| = Real.sqrt (C ^ 2) := (Real.sqrt_sq_eq_abs C).symm
    _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA B

private noncomputable def edp079CenteredQuadratic (L x : ℝ) : ℝ :=
  x * (L - x) - L ^ 2 / 6

private theorem edp079CenteredQuadratic_integral (L : ℝ) :
    (∫ x in (0 : ℝ)..L, edp079CenteredQuadratic L x) = 0 := by
  have heq : edp079CenteredQuadratic L = fun x => L * x - x ^ 2 - L ^ 2 / 6 := by
    funext x
    dsimp [edp079CenteredQuadratic]
    ring
  rw [heq]
  have h1 : IntervalIntegrable (fun x : ℝ => L * x - x ^ 2) volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    fun_prop
  have h2 : IntervalIntegrable (fun x : ℝ => L * x) volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    fun_prop
  have h3 : IntervalIntegrable (fun x : ℝ => x ^ 2) volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_sub h1 intervalIntegrable_const,
    intervalIntegral.integral_sub h2 h3, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const]
  have h := @integral_pow 0 L 1
  have h' := @integral_pow 0 L 2
  simp only [pow_one] at h
  rw [h, h']
  norm_num
  ring

private theorem edp079CenteredQuadratic_sq_integral (L : ℝ) :
    (∫ x in (0 : ℝ)..L, (edp079CenteredQuadratic L x) ^ 2) = L ^ 5 / 180 := by
  have heq : (fun x => (edp079CenteredQuadratic L x) ^ 2) =
      fun x => x ^ 4 - 2 * L * x ^ 3 + (4 * L ^ 2 / 3) * x ^ 2 -
        (L ^ 3 / 3) * x + L ^ 4 / 36 := by
    funext x
    dsimp [edp079CenteredQuadratic]
    ring
  rw [heq]
  have h1 : IntervalIntegrable (fun x : ℝ => x ^ 4 - 2 * L * x ^ 3 +
      (4 * L ^ 2 / 3) * x ^ 2 - (L ^ 3 / 3) * x) volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    fun_prop
  have h2 : IntervalIntegrable (fun x : ℝ => x ^ 4 - 2 * L * x ^ 3 +
      (4 * L ^ 2 / 3) * x ^ 2) volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    fun_prop
  have h3 : IntervalIntegrable (fun x : ℝ => (L ^ 3 / 3) * x) volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    fun_prop
  have h4 : IntervalIntegrable (fun x : ℝ => x ^ 4 - (2 * L) * x ^ 3) volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    fun_prop
  have h5 : IntervalIntegrable (fun x : ℝ => (4 * L ^ 2 / 3) * x ^ 2) volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    fun_prop
  have h6 : IntervalIntegrable (fun x : ℝ => x ^ 4) volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    fun_prop
  have h7 : IntervalIntegrable (fun x : ℝ => (2 * L) * x ^ 3) volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_add h1 intervalIntegrable_const,
    intervalIntegral.integral_sub h2 h3,
    intervalIntegral.integral_add h4 h5,
    intervalIntegral.integral_sub h6 h7]
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
  rw [show (∫ x in (0 : ℝ)..L, (L ^ 3 / 3) * x) =
      (L ^ 3 / 3) * ∫ x in (0 : ℝ)..L, x from
      intervalIntegral.integral_const_mul _ _]
  have h := @integral_pow 0 L 1
  have h' := @integral_pow 0 L 2
  have h'' := @integral_pow 0 L 3
  have h''' := @integral_pow 0 L 4
  simp only [pow_one] at h
  rw [h, h', h'', h''']
  norm_num
  ring

private theorem edp079_interval_integral_cauchy_schwarz_sq
    {L : ℝ} (hL : 0 ≤ L) (f g : ℝ → ℝ)
    (hf : ContinuousOn f (Set.uIcc 0 L))
    (hg : ContinuousOn g (Set.uIcc 0 L)) :
    (∫ x in (0 : ℝ)..L, f x * g x) ^ 2 ≤
      (∫ x in (0 : ℝ)..L, f x ^ 2) * (∫ x in (0 : ℝ)..L, g x ^ 2) := by
  have h := edp079_interval_integral_cauchy_schwarz hL f g hf hg
  have hf0 : 0 ≤ ∫ x in (0 : ℝ)..L, f x ^ 2 :=
    intervalIntegral.integral_nonneg hL (fun _ _ => sq_nonneg _)
  have hg0 : 0 ≤ ∫ x in (0 : ℝ)..L, g x ^ 2 :=
    intervalIntegral.integral_nonneg hL (fun _ _ => sq_nonneg _)
  calc
    (∫ x in (0 : ℝ)..L, f x * g x) ^ 2 =
        |∫ x in (0 : ℝ)..L, f x * g x| ^ 2 := (sq_abs _).symm
    _ ≤ (Real.sqrt (∫ x in (0 : ℝ)..L, f x ^ 2) *
        Real.sqrt (∫ x in (0 : ℝ)..L, g x ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = (∫ x in (0 : ℝ)..L, f x ^ 2) * (∫ x in (0 : ℝ)..L, g x ^ 2) := by
      rw [mul_pow, Real.sq_sqrt hf0, Real.sq_sqrt hg0]

/-- A function orthogonal to the clamped quadratic is controlled by its
mean-zero part, with the dimensionless constant `6/5`. -/
theorem edp079_centered_primitive_bound
    {L : ℝ} (hL : 0 < L) (g : ℝ → ℝ)
    (hg : ContinuousOn g (Set.uIcc 0 L))
    (hmoment : (∫ x in (0 : ℝ)..L, (x * (L - x)) * g x) = 0) :
    (∫ x in (0 : ℝ)..L, (g x) ^ 2) ≤ (6 / 5 : ℝ) *
      ∫ x in (0 : ℝ)..L, (g x - (∫ y in (0 : ℝ)..L, g y) / L) ^ 2 := by
  let m := (∫ x in (0 : ℝ)..L, g x) / L
  let d : ℝ → ℝ := fun x => g x - m
  have hd : ContinuousOn d (Set.uIcc 0 L) := hg.sub continuousOn_const
  have hp : ContinuousOn (edp079CenteredQuadratic L) (Set.uIcc 0 L) := by
    change ContinuousOn (fun x : ℝ => x * (L - x) - L ^ 2 / 6) _
    fun_prop
  have hgint : (∫ x in (0 : ℝ)..L, g x) = L * m := by
    dsimp [m]
    field_simp [ne_of_gt hL]
  have hdpair : (∫ x in (0 : ℝ)..L, edp079CenteredQuadratic L x * d x) =
      -(m * L ^ 3 / 6) := by
    have heq : (fun x => edp079CenteredQuadratic L x * d x) =
        fun x => (x * (L - x)) * g x - (L ^ 2 / 6) * g x -
          m * edp079CenteredQuadratic L x := by
      funext x
      dsimp [edp079CenteredQuadratic, d]
      ring
    have hi1 : IntervalIntegrable (fun x => (x * (L - x)) * g x) volume 0 L := by
      apply ContinuousOn.intervalIntegrable
      exact (by fun_prop : ContinuousOn (fun x : ℝ => x * (L - x)) _).mul hg
    have hi2 : IntervalIntegrable (fun x => (L ^ 2 / 6) * g x) volume 0 L :=
      (hg.const_mul _).intervalIntegrable
    have hi3 : IntervalIntegrable (fun x => m * edp079CenteredQuadratic L x) volume 0 L :=
      (hp.const_mul _).intervalIntegrable
    rw [heq, intervalIntegral.integral_sub (hi1.sub hi2) hi3,
      intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hmoment, edp079CenteredQuadratic_integral, hgint]
    ring
  have hvariance : (∫ x in (0 : ℝ)..L, (g x) ^ 2) =
      (∫ x in (0 : ℝ)..L, (d x) ^ 2) + L * m ^ 2 := by
    have heq : (fun x => g x ^ 2) =
        fun x => d x ^ 2 + (2 * m) * g x - m ^ 2 := by
      funext x
      dsimp [d]
      ring
    have hi1 : IntervalIntegrable (fun x => d x ^ 2) volume 0 L :=
      (hd.pow 2).intervalIntegrable
    have hi2 : IntervalIntegrable (fun x => (2 * m) * g x) volume 0 L :=
      (hg.const_mul _).intervalIntegrable
    rw [heq, intervalIntegral.integral_sub (hi1.add hi2) intervalIntegrable_const,
      intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, hgint]
    simp only [sub_zero, smul_eq_mul]
    ring
  have hCS := edp079_interval_integral_cauchy_schwarz_sq hL.le
    (edp079CenteredQuadratic L) d hp hd
  rw [hdpair, edp079CenteredQuadratic_sq_integral] at hCS
  have hfac : L ^ 5 * (5 * L * m ^ 2 - ∫ x in (0 : ℝ)..L, d x ^ 2) ≤ 0 := by
    nlinarith
  have hratio : 5 * L * m ^ 2 - (∫ x in (0 : ℝ)..L, d x ^ 2) ≤ 0 :=
    nonpos_of_mul_nonpos_right hfac (pow_pos hL 5)
  change (∫ x in (0 : ℝ)..L, g x ^ 2) ≤
    (6 / 5 : ℝ) * (∫ x in (0 : ℝ)..L, d x ^ 2)
  rw [hvariance]
  linarith

/-- The constant `6/5` is optimal for the quadratic-moment estimate,
already on the unit interval. -/
theorem edp079_centered_primitive_constant_sharp {C : ℝ}
    (hC : ∀ (g : ℝ → ℝ), ContinuousOn g (Set.uIcc (0 : ℝ) 1) →
      (∫ x in (0 : ℝ)..1, x * (1 - x) * g x) = 0 →
      (∫ x in (0 : ℝ)..1, g x ^ 2) ≤ C *
        ∫ x in (0 : ℝ)..1, (g x - (∫ y in (0 : ℝ)..1, g y)) ^ 2) :
    (6 / 5 : ℝ) ≤ C := by
  let p := edp079CenteredQuadratic 1
  let g : ℝ → ℝ := fun x => 1 / 6 - 5 * p x
  have hp : ContinuousOn p (Set.uIcc (0 : ℝ) 1) := by
    change ContinuousOn (fun x : ℝ => x * (1 - x) - 1 ^ 2 / 6) _
    fun_prop
  have hpoly (a b c : ℝ) :
      (∫ x in (0 : ℝ)..1, a * p x ^ 2 + b * p x + c) = a / 180 + c := by
    have h1 : IntervalIntegrable (fun x => a * p x ^ 2) volume 0 1 :=
      ((hp.pow 2).const_mul a).intervalIntegrable
    have h2 : IntervalIntegrable (fun x => b * p x) volume 0 1 :=
      (hp.const_mul b).intervalIntegrable
    rw [intervalIntegral.integral_add (h1.add h2) intervalIntegrable_const,
      intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    change a * (∫ x in (0 : ℝ)..1, (edp079CenteredQuadratic 1 x) ^ 2) +
      b * (∫ x in (0 : ℝ)..1, edp079CenteredQuadratic 1 x) + (1 - 0) * c =
      a / 180 + c
    rw [edp079CenteredQuadratic_integral, edp079CenteredQuadratic_sq_integral]
    norm_num
    ring
  have hg : ContinuousOn g (Set.uIcc (0 : ℝ) 1) :=
    continuousOn_const.sub (hp.const_mul 5)
  have hmoment : (∫ x in (0 : ℝ)..1, x * (1 - x) * g x) = 0 := by
    have heq : (fun x : ℝ => x * (1 - x) * g x) =
        fun x => -5 * p x ^ 2 + (-2 / 3) * p x + 1 / 36 := by
      funext x
      dsimp [g, p, edp079CenteredQuadratic]
      ring
    rw [heq, hpoly]
    norm_num
  have hmean : (∫ x in (0 : ℝ)..1, g x) = 1 / 6 := by
    have heq : g = fun x => 0 * p x ^ 2 + (-5) * p x + 1 / 6 := by
      funext x
      dsimp [g]
      ring
    rw [heq, hpoly]
    norm_num
  have hsquare : (∫ x in (0 : ℝ)..1, g x ^ 2) = 1 / 6 := by
    have heq : (fun x => g x ^ 2) =
        fun x => 25 * p x ^ 2 + (-5 / 3) * p x + 1 / 36 := by
      funext x
      dsimp [g]
      ring
    rw [heq, hpoly]
    norm_num
  have hcentered : (∫ x in (0 : ℝ)..1, (g x - 1 / 6) ^ 2) = 5 / 36 := by
    have heq : (fun x => (g x - 1 / 6) ^ 2) =
        fun x => 25 * p x ^ 2 + 0 * p x + 0 := by
      funext x
      dsimp [g]
      ring
    rw [heq, hpoly]
    norm_num
  have h := hC g hg hmoment
  rw [hmean, hsquare, hcentered] at h
  linarith

/-- The polynomial attaining the moment estimate is the third derivative
of a field satisfying both clamped boundary conditions. -/
theorem edp079_centered_primitive_sharp_clamped_witness :
    ∃ (w d1 d2 : ℝ → ℝ),
      w 0 = 0 ∧ w 1 = 0 ∧ d1 0 = 0 ∧ d1 1 = 0 ∧
      (∀ x, HasDerivAt w (d1 x) x) ∧
      (∀ x, HasDerivAt d1 (d2 x) x) ∧
      (∀ x, HasDerivAt d2 (5 * x ^ 2 - 5 * x + 1) x) := by
  let w : ℝ → ℝ := fun x => x ^ 5 / 12 - 5 * x ^ 4 / 24 + x ^ 3 / 6 - x ^ 2 / 24
  let d1 : ℝ → ℝ := fun x => 5 * x ^ 4 / 12 - 5 * x ^ 3 / 6 + x ^ 2 / 2 - x / 12
  let d2 : ℝ → ℝ := fun x => 5 * x ^ 3 / 3 - 5 * x ^ 2 / 2 + x - 1 / 12
  refine ⟨w, d1, d2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [w]
  · norm_num [w]
  · norm_num [d1]
  · norm_num [d1]
  · intro x
    dsimp [w, d1]
    convert (((((hasDerivAt_id x).pow 5).div_const 12).sub
      ((((hasDerivAt_id x).pow 4).const_mul 5).div_const 24)).add
      (((hasDerivAt_id x).pow 3).div_const 6)).sub
      (((hasDerivAt_id x).pow 2).div_const 24) using 1
    · funext y
      simp only [Pi.sub_apply, Pi.add_apply, Pi.pow_apply, id_eq]
    · simp only [id_eq]
      ring
  · intro x
    dsimp [d1, d2]
    convert (((((((hasDerivAt_id x).pow 4).const_mul 5).div_const 12).sub
      ((((hasDerivAt_id x).pow 3).const_mul 5).div_const 6)).add
      (((hasDerivAt_id x).pow 2).div_const 2)).sub
      ((hasDerivAt_id x).div_const 12)) using 1
    · funext y
      simp only [Pi.sub_apply, Pi.add_apply, Pi.pow_apply, id_eq]
    · simp only [id_eq]
      ring
  · intro x
    dsimp [d2]
    convert (((((((hasDerivAt_id x).pow 3).const_mul 5).div_const 3).sub
      ((((hasDerivAt_id x).pow 2).const_mul 5).div_const 2)).add
      (hasDerivAt_id x)).sub (hasDerivAt_const x (1 / 12))) using 1
    · funext y
      simp only [Pi.sub_apply, Pi.add_apply, Pi.pow_apply, id_eq]
    · simp only [id_eq]
      ring

/-- Integration by parts for an arbitrary clamped Galerkin combination. -/
theorem edp079SpectralEigen_gradient_identity
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (d : EDP079GalerkinCoefficients N) :
    (∫ x in (0 : ℝ)..L,
      (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily d x) ^ 2) =
      -(∫ x in (0 : ℝ)..L,
        edp079GalerkinApproximation (family.finite N).toGalerkinFamily d x *
          edp079GalerkinApproximationXX (family.finite N).toGalerkinFamily d x) := by
  let basis := (family.finite N).toEDP079IntervalIndependentGalerkinFamily
  let f := edp079GalerkinApproximation basis.toGalerkinFamily d
  let fp := edp079GalerkinApproximationX basis.toGalerkinFamily d
  let fpp := edp079GalerkinApproximationXX basis.toGalerkinFamily d
  have hf : ContinuousOn f (Set.uIcc 0 L) :=
    edp079GalerkinApproximation_continuousOn basis d
  have hfp : ContinuousOn fp (Set.uIcc 0 L) :=
    edp079GalerkinApproximationX_continuousOn basis d
  have hfpp : ContinuousOn fpp (Set.uIcc 0 L) :=
    edp079GalerkinApproximationXX_continuousOn basis d
  have hderiv : ∀ x ∈ Set.Ioo (min 0 L) (max 0 L), HasDerivAt f (fp x) x := by
    intro x hx
    change HasDerivAt
      (fun y => ∑ i : Fin N, d i * (basis.toGalerkinFamily.mode i).phi y)
      (∑ i : Fin N, d i * (basis.toGalerkinFamily.mode i).phix x) x
    simpa using HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun i y => d i * (basis.toGalerkinFamily.mode i).phi y)
      (A' := fun i => d i * (basis.toGalerkinFamily.mode i).phix x)
      (fun i _ => ((basis.toGalerkinFamily.mode i).hasDerivAt_phi x).const_mul (d i))
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hf hfp hderiv
    (fun x hx => edp079GalerkinApproximationX_hasDerivAt basis.toGalerkinFamily d x)
    hfp.intervalIntegrable hfpp.intervalIntegrable
  have hf0 : f 0 = 0 := edp079GalerkinApproximation_zero_left basis.toGalerkinFamily d
  have hfL : f L = 0 := edp079GalerkinApproximation_zero_right basis.toGalerkinFamily d
  rw [hf0, hfL] at h
  simp only [zero_mul, sub_self, zero_sub, ← pow_two] at h
  dsimp [f, fp, fpp, basis] at h
  linarith

/-- The exact integration-by-parts identity and Cauchy--Schwarz give
`||ψ_x||² ≤ ||ψ|| ||ψ_xx||` without a spectral hypothesis. -/
theorem edp079SpectralHalf_gradient_cauchy_schwarz
    {L : ℝ} (hL : 0 ≤ L)
    (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (a : EDP079GalerkinCoefficients N) :
    (∫ x in (0 : ℝ)..L,
      (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily
        (edp079SpectralHalfTestCoefficients family a) x) ^ 2) ≤
      Real.sqrt (∑ i : Fin N, family.eigenvalue i.val * a i ^ 2) *
        Real.sqrt (∑ i : Fin N, family.eigenvalue i.val ^ 2 * a i ^ 2) := by
  let d := edp079SpectralHalfTestCoefficients family a
  let basis := (family.finite N).toEDP079IntervalIndependentGalerkinFamily
  have hcs := edp079_interval_integral_cauchy_schwarz hL
    (edp079GalerkinApproximation basis.toGalerkinFamily d)
    (edp079GalerkinApproximationXX basis.toGalerkinFamily d)
    (edp079GalerkinApproximation_continuousOn basis d)
    (edp079GalerkinApproximationXX_continuousOn basis d)
  have hid := edp079SpectralEigen_gradient_identity family d
  rw [edp079SpectralHalf_test_mass, edp079SpectralHalf_test_curvature_energy] at hcs
  rw [hid]
  exact (neg_le_abs _).trans hcs

/-- The least bound for the dual pairing on regular zero-trace tests is
the `L²` norm of the mean-zero part of the primitive. -/
theorem edp079_primitive_regular_dual_exact
    {L : ℝ} (hL : 0 < L) (g f : ℝ → ℝ)
    (hg : Continuous g) (hf : ContinuousOn f (Set.uIcc 0 L))
    (hderiv : ∀ x ∈ Set.Ioo (min 0 L) (max 0 L), HasDerivAt g (f x) x)
    {F : ℝ} (hF : 0 ≤ F) :
    (∀ (φ φ' : ℝ → ℝ),
      ContinuousOn φ (Set.uIcc 0 L) → ContinuousOn φ' (Set.uIcc 0 L) →
      (∀ x ∈ Set.Ioo (min 0 L) (max 0 L), HasDerivAt φ (φ' x) x) →
      φ 0 = 0 → φ L = 0 →
      |∫ x in (0 : ℝ)..L, f x * φ x| ≤
        F * Real.sqrt (∫ x in (0 : ℝ)..L, (φ' x) ^ 2)) ↔
    Real.sqrt (∫ x in (0 : ℝ)..L,
      (g x - (∫ y in (0 : ℝ)..L, g y) / L) ^ 2) ≤ F := by
  let m := (∫ x in (0 : ℝ)..L, g x) / L
  let d : ℝ → ℝ := fun x => g x - m
  have hd : Continuous d := hg.sub continuous_const
  have hd0 : (∫ x in (0 : ℝ)..L, d x) = 0 := by
    dsimp [d]
    rw [intervalIntegral.integral_sub hg.continuousOn.intervalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    dsimp [m]
    field_simp [ne_of_gt hL]
    ring
  have hR : 0 ≤ ∫ x in (0 : ℝ)..L, d x ^ 2 :=
    intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)
  constructor
  · intro hdual
    let φ : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, d x
    have hφ' : ∀ x : ℝ, HasDerivAt φ (d x) x := by
      intro x
      exact intervalIntegral.integral_hasDerivAt_right (hd.intervalIntegrable _ _)
        hd.aestronglyMeasurable.stronglyMeasurableAtFilter hd.continuousAt
    have hφ : ContinuousOn φ (Set.uIcc 0 L) := by
      intro x hx
      exact (hφ' x).continuousAt.continuousWithinAt
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hφL : φ L = 0 := hd0
    have hpair : (∫ x in (0 : ℝ)..L, g x * d x) =
        ∫ x in (0 : ℝ)..L, (d x) ^ 2 := by
      have heq : (fun x => g x * d x) = fun x => d x ^ 2 + m * d x := by
        funext x
        dsimp [d]
        ring
      have hi1 : IntervalIntegrable (fun x => d x ^ 2) volume 0 L :=
        (hd.continuousOn.pow 2).intervalIntegrable
      rw [heq, intervalIntegral.integral_add hi1
        (hd.const_mul m).continuousOn.intervalIntegrable, intervalIntegral.integral_const_mul, hd0]
      ring
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hg.continuousOn hφ hderiv (fun x _ => hφ' x)
      hf.intervalIntegrable hd.continuousOn.intervalIntegrable
    rw [hφ0, hφL] at hibp
    simp only [mul_zero, sub_self, zero_sub, hpair] at hibp
    have ht := hdual φ d hφ hd.continuousOn (fun x _ => hφ' x) hφ0 hφL
    have hI : (∫ x in (0 : ℝ)..L, f x * φ x) =
        -(∫ x in (0 : ℝ)..L, d x ^ 2) := by linarith
    rw [hI, abs_neg, abs_of_nonneg hR] at ht
    change Real.sqrt (∫ x in (0 : ℝ)..L, d x ^ 2) ≤ F
    have hs0 := Real.sqrt_nonneg (∫ x in (0 : ℝ)..L, d x ^ 2)
    have hs2 := Real.sq_sqrt hR
    by_cases hz : Real.sqrt (∫ x in (0 : ℝ)..L, d x ^ 2) = 0
    · simpa only [hz] using hF
    · have hpos := lt_of_le_of_ne hs0 (Ne.symm hz)
      nlinarith
  · intro hbound φ φ' hφ hφc hφd hφ0 hφL
    have hInt : (∫ x in (0 : ℝ)..L, φ' x) = 0 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le
        (by simpa only [Set.uIcc_of_le hL.le] using hφ)
        (by simpa only [min_eq_left hL.le, max_eq_right hL.le] using hφd)
        hφc.intervalIntegrable
      simpa only [hφ0, hφL, sub_self] using h
    have hpair : (∫ x in (0 : ℝ)..L, g x * φ' x) =
        ∫ x in (0 : ℝ)..L, d x * φ' x := by
      have heq : (fun x => g x * φ' x) = fun x => d x * φ' x + m * φ' x := by
        funext x
        dsimp [d]
        ring
      have hi1 : IntervalIntegrable (fun x => d x * φ' x) volume 0 L :=
        (hd.continuousOn.mul hφc).intervalIntegrable
      rw [heq, intervalIntegral.integral_add hi1
        (hφc.const_mul m).intervalIntegrable, intervalIntegral.integral_const_mul, hInt]
      ring
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hg.continuousOn hφ hderiv hφd hf.intervalIntegrable hφc.intervalIntegrable
    rw [hφ0, hφL] at hibp
    simp only [mul_zero, sub_self, zero_sub, hpair] at hibp
    have hI : (∫ x in (0 : ℝ)..L, f x * φ x) =
        -(∫ x in (0 : ℝ)..L, d x * φ' x) := by linarith
    rw [hI, abs_neg]
    have hc := edp079_interval_integral_cauchy_schwarz hL.le d φ'
      hd.continuousOn hφc
    exact hc.trans (mul_le_mul_of_nonneg_right hbound (Real.sqrt_nonneg _))

/-- A dual bound against continuously differentiable zero-trace tests
controls a primitive with vanishing clamped quadratic moment. -/
theorem edp079_primitive_dual_bound
    {L : ℝ} (hL : 0 < L) (g f : ℝ → ℝ)
    (hg : Continuous g) (hf : ContinuousOn f (Set.uIcc 0 L))
    (hderiv : ∀ x ∈ Set.Ioo (min 0 L) (max 0 L), HasDerivAt g (f x) x)
    (hmoment : (∫ x in (0 : ℝ)..L, (x * (L - x)) * g x) = 0)
    {F : ℝ} (hF : 0 ≤ F)
    (hdual : ∀ (φ φ' : ℝ → ℝ),
      ContinuousOn φ (Set.uIcc 0 L) → ContinuousOn φ' (Set.uIcc 0 L) →
      (∀ x ∈ Set.Ioo (min 0 L) (max 0 L), HasDerivAt φ (φ' x) x) →
      φ 0 = 0 → φ L = 0 →
      |∫ x in (0 : ℝ)..L, f x * φ x| ≤
        F * Real.sqrt (∫ x in (0 : ℝ)..L, (φ' x) ^ 2)) :
    Real.sqrt (∫ x in (0 : ℝ)..L, (g x) ^ 2) ≤ Real.sqrt (6 / 5 : ℝ) * F := by
  have hs := (edp079_primitive_regular_dual_exact hL g f hg hf hderiv hF).mp hdual
  have hc := edp079_centered_primitive_bound hL g hg.continuousOn hmoment
  have hn := Real.sqrt_le_sqrt hc
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6 / 5)] at hn
  exact hn.trans (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _))

/-- The represented third spatial derivative of a biharmonic Galerkin field. -/
def edp079SpectralEigenApproximationXXX
    {L : ℝ} {N : ℕ} (family : EDP079BiharmonicEigenGalerkinFamily L N)
    (a : EDP079GalerkinCoefficients N) (x : ℝ) : ℝ :=
  ∑ i : Fin N, a i * family.mode_xxx i x

theorem edp079SpectralEigenApproximationXXX_continuousOn
    {L : ℝ} {N : ℕ} (family : EDP079BiharmonicEigenGalerkinFamily L N)
    (a : EDP079GalerkinCoefficients N) :
    ContinuousOn (edp079SpectralEigenApproximationXXX family a) (Set.uIcc 0 L) := by
  apply continuousOn_finsetSum Finset.univ
  intro i hi
  have hmode : ContinuousOn (family.mode_xxx i) (Set.uIcc 0 L) := by
    intro x hx
    exact (family.hasDerivAt_phixxx i x).continuousAt.continuousWithinAt
  exact hmode.const_mul _

theorem edp079SpectralEigenApproximationXX_hasDerivAt
    {L : ℝ} {N : ℕ} (family : EDP079BiharmonicEigenGalerkinFamily L N)
    (a : EDP079GalerkinCoefficients N) (x : ℝ) :
    HasDerivAt (edp079GalerkinApproximationXX family.toGalerkinFamily a)
      (edp079SpectralEigenApproximationXXX family a x) x := by
  change HasDerivAt
    (fun y => ∑ i : Fin N, a i * (family.toGalerkinFamily.mode i).phixx y)
    (∑ i : Fin N, a i * family.mode_xxx i x) x
  simpa using HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun i y => a i * (family.toGalerkinFamily.mode i).phixx y)
    (A' := fun i => a i * family.mode_xxx i x)
    (fun i _ => (family.hasDerivAt_phixx i x).const_mul (a i))

/-- Exact third-derivative identity, including the boundary term. -/
theorem edp079SpectralEigen_third_derivative_identity
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (a : EDP079GalerkinCoefficients N) :
    (∫ x in (0 : ℝ)..L,
      (edp079SpectralEigenApproximationXXX (family.finite N) a x) ^ 2) =
      (edp079GalerkinApproximationXX (family.finite N).toGalerkinFamily a L *
          edp079SpectralEigenApproximationXXX (family.finite N) a L -
        edp079GalerkinApproximationXX (family.finite N).toGalerkinFamily a 0 *
          edp079SpectralEigenApproximationXXX (family.finite N) a 0) -
      (∫ x in (0 : ℝ)..L,
        edp079GalerkinApproximationXX (family.finite N).toGalerkinFamily a x *
          edp079GalerkinApproximationXXXX (family.finite N) a x) := by
  let basis := family.finite N
  let b := edp079GalerkinApproximationXX basis.toGalerkinFamily a
  let q := edp079SpectralEigenApproximationXXX basis a
  let r := edp079GalerkinApproximationXXXX basis a
  have hb : ContinuousOn b (Set.uIcc 0 L) :=
    edp079GalerkinApproximationXX_continuousOn basis.toEDP079IntervalIndependentGalerkinFamily a
  have hq : ContinuousOn q (Set.uIcc 0 L) :=
    edp079SpectralEigenApproximationXXX_continuousOn basis a
  have hr : ContinuousOn r (Set.uIcc 0 L) := by
    have heq : r = edp079GalerkinApproximation basis.toGalerkinFamily
        (fun i => basis.eigenvalue i * a i) := by
      funext x
      exact edp079GalerkinApproximationXXXX_eq_weighted_modes basis a x
    rw [heq]
    exact edp079GalerkinApproximation_continuousOn basis.toEDP079IntervalIndependentGalerkinFamily _
  have hb' : ∀ x ∈ Set.Ioo (min 0 L) (max 0 L), HasDerivAt b (q x) x :=
    fun x _ => edp079SpectralEigenApproximationXX_hasDerivAt basis a x
  have hq' : ∀ x ∈ Set.Ioo (min 0 L) (max 0 L), HasDerivAt q (r x) x := by
    intro x hx
    change HasDerivAt
      (fun y => ∑ i : Fin N, a i * basis.mode_xxx i y)
      (∑ i : Fin N, a i * basis.mode_xxxx i x) x
    simpa using HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun i y => a i * basis.mode_xxx i y)
      (A' := fun i => a i * basis.mode_xxxx i x)
      (fun i _ => (basis.hasDerivAt_phixxx i x).const_mul (a i))
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hb hq hb' hq' hq.intervalIntegrable hr.intervalIntegrable
  change (∫ x in (0 : ℝ)..L, q x ^ 2) =
    (b L * q L - b 0 * q 0) - (∫ x in (0 : ℝ)..L, b x * r x)
  simp only [← pow_two] at h
  linarith

/-- The third derivative is orthogonal to `x * (L - x)` for clamped fields. -/
theorem edp079SpectralEigen_third_quadratic_moment_zero
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (a : EDP079GalerkinCoefficients N) :
    (∫ x in (0 : ℝ)..L,
      (x * (L - x)) * edp079SpectralEigenApproximationXXX (family.finite N) a x) = 0 := by
  let basis := family.finite N
  let u := edp079GalerkinApproximation basis.toGalerkinFamily a
  let ux := edp079GalerkinApproximationX basis.toGalerkinFamily a
  let uxx := edp079GalerkinApproximationXX basis.toGalerkinFamily a
  let uxxx := edp079SpectralEigenApproximationXXX basis a
  let q : ℝ → ℝ := fun x => x * (L - x)
  let q' : ℝ → ℝ := fun x => L - 2 * x
  have hux : ContinuousOn ux (Set.uIcc 0 L) :=
    edp079GalerkinApproximationX_continuousOn basis.toEDP079IntervalIndependentGalerkinFamily a
  have huxx : ContinuousOn uxx (Set.uIcc 0 L) :=
    edp079GalerkinApproximationXX_continuousOn basis.toEDP079IntervalIndependentGalerkinFamily a
  have huxxx : ContinuousOn uxxx (Set.uIcc 0 L) :=
    edp079SpectralEigenApproximationXXX_continuousOn basis a
  have hu' : ∀ x ∈ Set.uIcc 0 L, HasDerivAt u (ux x) x := by
    intro x hx
    change HasDerivAt (fun y => ∑ i : Fin N, a i * (basis.toGalerkinFamily.mode i).phi y)
      (∑ i : Fin N, a i * (basis.toGalerkinFamily.mode i).phix x) x
    simpa using HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun i y => a i * (basis.toGalerkinFamily.mode i).phi y)
      (A' := fun i => a i * (basis.toGalerkinFamily.mode i).phix x)
      (fun i _ => ((basis.toGalerkinFamily.mode i).hasDerivAt_phi x).const_mul (a i))
  have huxx' : ∀ x ∈ Set.Ioo (min 0 L) (max 0 L), HasDerivAt uxx (uxxx x) x :=
    fun x _ => edp079SpectralEigenApproximationXX_hasDerivAt basis a x
  have hq : ContinuousOn q (Set.uIcc 0 L) := by fun_prop
  have hq' : ContinuousOn q' (Set.uIcc 0 L) := by fun_prop
  have hqderiv : ∀ x ∈ Set.Ioo (min 0 L) (max 0 L), HasDerivAt q (q' x) x := by
    intro x hx
    have h := (hasDerivAt_id x).mul ((hasDerivAt_const x L).sub (hasDerivAt_id x))
    convert h using 1
    · funext y
      rfl
    · dsimp [q']
      ring
  have hq'deriv : ∀ x ∈ Set.Ioo (min 0 L) (max 0 L), HasDerivAt q' (-2) x := by
    intro x hx
    have h := (hasDerivAt_const x L).sub ((hasDerivAt_id x).const_mul 2)
    convert h using 1
    · funext y
      rfl
    · norm_num
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hq huxx hqderiv huxx' hq'.intervalIntegrable huxxx.intervalIntegrable
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hq' hux hq'deriv
    (fun x _ => edp079GalerkinApproximationX_hasDerivAt basis.toGalerkinFamily a x)
    intervalIntegrable_const huxx.intervalIntegrable
  have hIu := intervalIntegral.integral_eq_sub_of_hasDerivAt hu' hux.intervalIntegrable
  have hu0 : u 0 = 0 := edp079GalerkinApproximation_zero_left basis.toGalerkinFamily a
  have huL : u L = 0 := edp079GalerkinApproximation_zero_right basis.toGalerkinFamily a
  have hux0 : ux 0 = 0 := edp079GalerkinApproximationX_zero_left basis.toGalerkinFamily a
  have huxL : ux L = 0 := edp079GalerkinApproximationX_zero_right basis.toGalerkinFamily a
  rw [hu0, huL] at hIu
  simp only [sub_self] at hIu
  rw [hux0, huxL] at hibp2
  simp only [mul_zero, sub_self, intervalIntegral.integral_const_mul, hIu,
    mul_zero] at hibp2
  dsimp [q] at hibp1
  simp only [sub_self, mul_zero, zero_mul, sub_zero, zero_sub] at hibp1
  change (∫ x in (0 : ℝ)..L, q x * uxxx x) = 0
  dsimp [q]
  linarith

/-- The clamped third derivative is controlled by its mean-zero part, with
the exact universal squared constant `6/5`. -/
theorem edp079SpectralEigen_third_centered_bound
    {L : ℝ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (a : EDP079GalerkinCoefficients N) :
    (∫ x in (0 : ℝ)..L,
      (edp079SpectralEigenApproximationXXX (family.finite N) a x) ^ 2) ≤
      (6 / 5 : ℝ) * ∫ x in (0 : ℝ)..L,
        (edp079SpectralEigenApproximationXXX (family.finite N) a x -
          (∫ y in (0 : ℝ)..L,
            edp079SpectralEigenApproximationXXX (family.finite N) a y) / L) ^ 2 :=
  edp079_centered_primitive_bound hL _
    (edp079SpectralEigenApproximationXXX_continuousOn (family.finite N) a)
    (edp079SpectralEigen_third_quadratic_moment_zero family a)

/-- The clamped resolvent estimate for a dual bound on its fourth derivative.
The dual hypothesis is stated on zero-trace continuously differentiable tests. -/
theorem edp079SpectralEigen_third_dual_bound
    {L : ℝ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (a : EDP079GalerkinCoefficients N) {F : ℝ} (hF : 0 ≤ F)
    (hdual : ∀ (φ φ' : ℝ → ℝ),
      ContinuousOn φ (Set.uIcc 0 L) → ContinuousOn φ' (Set.uIcc 0 L) →
      (∀ x ∈ Set.Ioo (min 0 L) (max 0 L), HasDerivAt φ (φ' x) x) →
      φ 0 = 0 → φ L = 0 →
      |∫ x in (0 : ℝ)..L,
        edp079GalerkinApproximationXXXX (family.finite N) a x * φ x| ≤
        F * Real.sqrt (∫ x in (0 : ℝ)..L, (φ' x) ^ 2)) :
    Real.sqrt (∫ x in (0 : ℝ)..L,
      (edp079SpectralEigenApproximationXXX (family.finite N) a x) ^ 2) ≤
      Real.sqrt (6 / 5 : ℝ) * F := by
  let basis := family.finite N
  let g := edp079SpectralEigenApproximationXXX basis a
  let f := edp079GalerkinApproximationXXXX basis a
  have hg' : ∀ x : ℝ, HasDerivAt g (f x) x := by
    intro x
    change HasDerivAt
      (fun y => ∑ i : Fin N, a i * basis.mode_xxx i y)
      (∑ i : Fin N, a i * basis.mode_xxxx i x) x
    simpa using HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun i y => a i * basis.mode_xxx i y)
      (A' := fun i => a i * basis.mode_xxxx i x)
      (fun i _ => (basis.hasDerivAt_phixxx i x).const_mul (a i))
  have hg : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg' x).continuousAt
  have hf : ContinuousOn f (Set.uIcc 0 L) := by
    have heq : f = edp079GalerkinApproximation basis.toGalerkinFamily
        (fun i => basis.eigenvalue i * a i) := by
      funext x
      exact edp079GalerkinApproximationXXXX_eq_weighted_modes basis a x
    rw [heq]
    exact edp079GalerkinApproximation_continuousOn basis.toEDP079IntervalIndependentGalerkinFamily _
  exact edp079_primitive_dual_bound hL g f hg hf (fun x _ => hg' x)
    (edp079SpectralEigen_third_quadratic_moment_zero family a) hF hdual

/-- The half-spectral form is the signed pairing of the third derivative of
`A^(-1/2) v` with `v_x`; the clamped trace removes the boundary term. -/
theorem edp079SpectralHalfInverse_gradient_pairing
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (v : EDP079GalerkinCoefficients N) :
    (∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) * v i ^ 2) =
      -(∫ x in (0 : ℝ)..L,
        edp079SpectralEigenApproximationXXX (family.finite N)
          (edp079SpectralHalfInverseCoefficients family v) x *
        edp079GalerkinApproximationX (family.finite N).toGalerkinFamily v x) := by
  let basis := family.finite N
  let w := edp079SpectralHalfInverseCoefficients family v
  let wxx := edp079GalerkinApproximationXX basis.toGalerkinFamily w
  let wxxx := edp079SpectralEigenApproximationXXX basis w
  let vx := edp079GalerkinApproximationX basis.toGalerkinFamily v
  let vxx := edp079GalerkinApproximationXX basis.toGalerkinFamily v
  have hwxx : ContinuousOn wxx (Set.uIcc 0 L) :=
    edp079GalerkinApproximationXX_continuousOn basis.toEDP079IntervalIndependentGalerkinFamily w
  have hvx : ContinuousOn vx (Set.uIcc 0 L) :=
    edp079GalerkinApproximationX_continuousOn basis.toEDP079IntervalIndependentGalerkinFamily v
  have hvxx : ContinuousOn vxx (Set.uIcc 0 L) :=
    edp079GalerkinApproximationXX_continuousOn basis.toEDP079IntervalIndependentGalerkinFamily v
  have hwxxx : ContinuousOn wxxx (Set.uIcc 0 L) :=
    edp079SpectralEigenApproximationXXX_continuousOn basis w
  have hwxx' : ∀ x ∈ Set.Ioo (min 0 L) (max 0 L), HasDerivAt wxx (wxxx x) x :=
    fun x _ => edp079SpectralEigenApproximationXX_hasDerivAt basis w x
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hwxx hvx hwxx'
    (fun x _ => edp079GalerkinApproximationX_hasDerivAt basis.toGalerkinFamily v x)
    hwxxx.intervalIntegrable hvxx.intervalIntegrable
  have hv0 : vx 0 = 0 := edp079GalerkinApproximationX_zero_left basis.toGalerkinFamily v
  have hvL : vx L = 0 := edp079GalerkinApproximationX_zero_right basis.toGalerkinFamily v
  rw [hv0, hvL] at h
  simp only [mul_zero, sub_self, zero_sub] at h
  have hpair := edp079SpectralHalfInverse_bending_pairing family v
  change (∫ x in (0 : ℝ)..L, wxx x * vxx x) =
    ∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) * v i ^ 2 at hpair
  change (∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) * v i ^ 2) =
    -(∫ x in (0 : ℝ)..L, wxxx x * vx x)
  linarith

/-- A third-derivative resolvent estimate implies the lower spectral form
comparison, with its constant and hypotheses explicit. -/
theorem edp079SpectralHalf_lower_of_third_resolvent
    {L : ℝ} (hL : 0 ≤ L)
    (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (v : EDP079GalerkinCoefficients N) {C : ℝ} (hC : 0 ≤ C)
    (hres :
      (∫ x in (0 : ℝ)..L,
        (edp079SpectralEigenApproximationXXX (family.finite N)
          (edp079SpectralHalfInverseCoefficients family v) x) ^ 2) ≤
      C ^ 2 * ∫ x in (0 : ℝ)..L,
        (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily v x) ^ 2) :
    (∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) * v i ^ 2) ≤
      C * ∫ x in (0 : ℝ)..L,
        (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily v x) ^ 2 := by
  let basis := family.finite N
  let w := edp079SpectralHalfInverseCoefficients family v
  let g := edp079SpectralEigenApproximationXXX basis w
  let vx := edp079GalerkinApproximationX basis.toGalerkinFamily v
  have hg : ContinuousOn g (Set.uIcc 0 L) :=
    edp079SpectralEigenApproximationXXX_continuousOn basis w
  have hvx : ContinuousOn vx (Set.uIcc 0 L) :=
    edp079GalerkinApproximationX_continuousOn basis.toEDP079IntervalIndependentGalerkinFamily v
  have hH : 0 ≤ ∫ x in (0 : ℝ)..L, (vx x) ^ 2 :=
    intervalIntegral.integral_nonneg hL (fun _ _ => sq_nonneg _)
  have hsqrt := Real.sqrt_le_sqrt hres
  rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC] at hsqrt
  have hCS := edp079_interval_integral_cauchy_schwarz hL g vx hg hvx
  have hpair := edp079SpectralHalfInverse_gradient_pairing family v
  change (∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) * v i ^ 2) =
    -(∫ x in (0 : ℝ)..L, g x * vx x) at hpair
  change Real.sqrt (∫ x in (0 : ℝ)..L, (g x) ^ 2) ≤
    C * Real.sqrt (∫ x in (0 : ℝ)..L, (vx x) ^ 2) at hsqrt
  calc
    (∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) * v i ^ 2) =
        -(∫ x in (0 : ℝ)..L, g x * vx x) := hpair
    _ ≤ |∫ x in (0 : ℝ)..L, g x * vx x| := neg_le_abs _
    _ ≤ Real.sqrt (∫ x in (0 : ℝ)..L, (g x) ^ 2) *
        Real.sqrt (∫ x in (0 : ℝ)..L, (vx x) ^ 2) := hCS
    _ ≤ (C * Real.sqrt (∫ x in (0 : ℝ)..L, (vx x) ^ 2)) *
        Real.sqrt (∫ x in (0 : ℝ)..L, (vx x) ^ 2) :=
      mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _)
    _ = C * ∫ x in (0 : ℝ)..L, (vx x) ^ 2 := by
      rw [mul_assoc, ← pow_two, Real.sq_sqrt hH]
    _ = C * ∫ x in (0 : ℝ)..L,
        (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily v x) ^ 2 := by
      rfl

/-- Separate bounds on the boundary contribution and the bulk pairing
yield a third-derivative comparison. Both bounds are explicit hypotheses. -/
theorem edp079SpectralEigen_third_bound_of_boundary_and_bulk
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (a : EDP079GalerkinCoefficients N) (Cboundary Cbulk : ℝ)
    (hboundary :
      edp079GalerkinApproximationXX (family.finite N).toGalerkinFamily a L *
          edp079SpectralEigenApproximationXXX (family.finite N) a L -
        edp079GalerkinApproximationXX (family.finite N).toGalerkinFamily a 0 *
          edp079SpectralEigenApproximationXXX (family.finite N) a 0 ≤
      Cboundary * ∑ i : Fin N,
        (family.eigenvalue i.val * Real.sqrt (family.eigenvalue i.val)) * a i ^ 2)
    (hbulk :
      -(∫ x in (0 : ℝ)..L,
        edp079GalerkinApproximationXX (family.finite N).toGalerkinFamily a x *
          edp079GalerkinApproximationXXXX (family.finite N) a x) ≤
      Cbulk * ∑ i : Fin N,
        (family.eigenvalue i.val * Real.sqrt (family.eigenvalue i.val)) * a i ^ 2) :
    (∫ x in (0 : ℝ)..L,
      (edp079SpectralEigenApproximationXXX (family.finite N) a x) ^ 2) ≤
      (Cboundary + Cbulk) * ∑ i : Fin N,
        (family.eigenvalue i.val * Real.sqrt (family.eigenvalue i.val)) * a i ^ 2 := by
  rw [edp079SpectralEigen_third_derivative_identity]
  nlinarith

/-- Uniform coupling of the square-root spectral form to the actual
`H¹` damping form. It is an assumption, not simultaneous diagonalization. -/
def EDP079SpectralHalfH1Coupling
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ N (v : EDP079GalerkinCoefficients N),
    (∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) * v i ^ 2) ≤
      C * ∫ x in (0 : ℝ)..L,
        (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily v x) ^ 2

/-- A uniform third-derivative resolvent estimate supplies the velocity
coupling. Its uniform estimate is an explicit hypothesis. -/
theorem edp079SpectralHalfH1Coupling_of_third_resolvent
    {L : ℝ} (hL : 0 ≤ L)
    (family : EDP079SpectralEigenGalerkinFamily L) {C : ℝ} (hC : 0 ≤ C)
    (hres : ∀ N (v : EDP079GalerkinCoefficients N),
      (∫ x in (0 : ℝ)..L,
       (edp079SpectralEigenApproximationXXX (family.finite N)
         (edp079SpectralHalfInverseCoefficients family v) x) ^ 2) ≤
      C ^ 2 * ∫ x in (0 : ℝ)..L,
       (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily v x) ^ 2) :
    EDP079SpectralHalfH1Coupling family C :=
  ⟨hC, fun N v => edp079SpectralHalf_lower_of_third_resolvent hL family v hC (hres N v)⟩

/-- A uniform dual estimate for `A^(1/2) v` yields the velocity coupling.
The dual estimate remains an explicit, uniform-in-dimension hypothesis. -/
theorem edp079SpectralHalfH1Coupling_of_uniform_dual_bound
    {L : ℝ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L) {C : ℝ} (hC : 0 ≤ C)
    (hdual : ∀ N (v : EDP079GalerkinCoefficients N) (φ φ' : ℝ → ℝ),
      ContinuousOn φ (Set.uIcc 0 L) → ContinuousOn φ' (Set.uIcc 0 L) →
      (∀ x ∈ Set.Ioo (min 0 L) (max 0 L), HasDerivAt φ (φ' x) x) →
      φ 0 = 0 → φ L = 0 →
      |∫ x in (0 : ℝ)..L,
        edp079GalerkinApproximationXXXX (family.finite N)
          (edp079SpectralHalfInverseCoefficients family v) x * φ x| ≤
        (C * Real.sqrt (∫ x in (0 : ℝ)..L,
          (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily v x) ^ 2)) *
          Real.sqrt (∫ x in (0 : ℝ)..L, (φ' x) ^ 2)) :
    EDP079SpectralHalfH1Coupling family (Real.sqrt (6 / 5 : ℝ) * C) := by
  have hK : 0 ≤ Real.sqrt (6 / 5 : ℝ) * C := mul_nonneg (Real.sqrt_nonneg _) hC
  apply edp079SpectralHalfH1Coupling_of_third_resolvent hL.le family hK
  intro N v
  have hv : 0 ≤ ∫ x in (0 : ℝ)..L,
      (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily v x) ^ 2 :=
    intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)
  have hb := edp079SpectralEigen_third_dual_bound hL family
    (edp079SpectralHalfInverseCoefficients family v)
    (mul_nonneg hC (Real.sqrt_nonneg _)) (hdual N v)
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) hb 2
  rw [Real.sq_sqrt (intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)),
    mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6 / 5),
    Real.sq_sqrt hv] at hs
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6 / 5)]
  simpa only [mul_assoc] using hs

/-- A dimension-dependent lower comparison follows from Poincaré and
monotonicity of the eigenvalues; it does not yield a uniform constant. -/
theorem edp079SpectralHalf_velocity_control_finite
    {L : ℝ} (hL : 0 ≤ L)
    (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (v : EDP079GalerkinCoefficients N) :
    (∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) * v i ^ 2) ≤
      (L ^ 2 * Real.sqrt (family.eigenvalue N)) *
       ∫ x in (0 : ℝ)..L,
         (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily v x) ^ 2 := by
  let basis := (family.finite N).toEDP079IntervalIndependentGalerkinFamily
  let u := edp079GalerkinApproximation basis.toGalerkinFamily v
  let ux := edp079GalerkinApproximationX basis.toGalerkinFamily v
  have hu : ContinuousOn u (Set.uIcc 0 L) :=
    edp079GalerkinApproximation_continuousOn basis v
  have hux : ContinuousOn ux (Set.uIcc 0 L) :=
    edp079GalerkinApproximationX_continuousOn basis v
  have hu' : ∀ x ∈ Set.Ioo 0 L, HasDerivAt u (ux x) x := by
    intro x hx
    change HasDerivAt (fun y => ∑ i : Fin N, v i * (basis.toGalerkinFamily.mode i).phi y)
      (∑ i : Fin N, v i * (basis.toGalerkinFamily.mode i).phix x) x
    simpa using HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun i y => v i * (basis.toGalerkinFamily.mode i).phi y)
      (A' := fun i => v i * (basis.toGalerkinFamily.mode i).phix x)
      (fun i _ => ((basis.toGalerkinFamily.mode i).hasDerivAt_phi x).const_mul (v i))
  have hm : (∫ x in (0 : ℝ)..L, (u x) ^ 2) = ∑ i : Fin N, v i ^ 2 := by
    dsimp [u]
    rw [edp079GalerkinApproximation_integral_sq_eq_massQuadraticForm]
    unfold edp079GalerkinMassQuadraticForm
    rw [(family.finite N).mass_orthonormal]
    simp [Matrix.one_apply, mul_ite, ite_mul, pow_two]
  have hp := edp079_poincare_1d hL
    (by simpa [Set.uIcc_of_le hL] using hu)
    (by simpa [Set.uIcc_of_le hL] using hux) hu'
    (edp079GalerkinApproximation_zero_left basis.toGalerkinFamily v)
  rw [hm] at hp
  have hsum : (∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) * v i ^ 2) ≤
      Real.sqrt (family.eigenvalue N) * ∑ i : Fin N, v i ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (family.eigenvalue_strictMono.monotone (Nat.le_of_lt i.isLt)))
      (sq_nonneg _)
  calc
    (∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) * v i ^ 2) ≤
       Real.sqrt (family.eigenvalue N) * ∑ i : Fin N, v i ^ 2 := hsum
    _ ≤ Real.sqrt (family.eigenvalue N) *
       (L ^ 2 * ∫ x in (0 : ℝ)..L, (ux x) ^ 2) :=
      mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _)
    _ = (L ^ 2 * Real.sqrt (family.eigenvalue N)) *
       ∫ x in (0 : ℝ)..L,
         (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily v x) ^ 2 := by
      dsimp [ux, basis]
      ring

/-- The Poincaré-based comparison constant diverges with the dimension. -/
theorem edp079SpectralHalf_finite_velocity_constant_tendsto
    {L : ℝ} (hL : 0 < L) (family : EDP079SpectralEigenGalerkinFamily L) :
    Tendsto (fun N => L ^ 2 * Real.sqrt (family.eigenvalue N)) atTop atTop :=
  (Real.tendsto_sqrt_atTop.comp family.eigenvalue_tendsto).const_mul_atTop (sq_pos_of_pos hL)

/-- Explicit positive lower form comparison for each fixed dimension. -/
theorem edp079SpectralHalf_lower_form_finite
    {L : ℝ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (v : EDP079GalerkinCoefficients N) :
    (1 / (L ^ 2 * Real.sqrt (family.eigenvalue N))) *
      (∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) * v i ^ 2) ≤
      ∫ x in (0 : ℝ)..L,
        (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily v x) ^ 2 := by
  have hC : 0 < L ^ 2 * Real.sqrt (family.eigenvalue N) :=
    mul_pos (sq_pos_of_pos hL) (Real.sqrt_pos.2 (family.eigenvalue_pos N))
  have h := edp079SpectralHalf_velocity_control_finite hL.le family v
  calc
    (1 / (L ^ 2 * Real.sqrt (family.eigenvalue N))) *
        (∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) * v i ^ 2) ≤
      (1 / (L ^ 2 * Real.sqrt (family.eigenvalue N))) *
        ((L ^ 2 * Real.sqrt (family.eigenvalue N)) *
          ∫ x in (0 : ℝ)..L,
            (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily v x) ^ 2) :=
      mul_le_mul_of_nonneg_left h (le_of_lt (one_div_pos.mpr hC))
    _ = ∫ x in (0 : ℝ)..L,
        (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily v x) ^ 2 := by
      field_simp [ne_of_gt hL, ne_of_gt (Real.sqrt_pos.2 (family.eigenvalue_pos N))]

/-- The explicit lower constant from Poincaré tends to zero. -/
theorem edp079SpectralHalf_finite_lower_constant_tendsto_zero
    {L : ℝ} (hL : 0 < L) (family : EDP079SpectralEigenGalerkinFamily L) :
    Tendsto (fun N => (L ^ 2 * Real.sqrt (family.eigenvalue N))⁻¹) atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp (edp079SpectralHalf_finite_velocity_constant_tendsto hL family)

/-- Coefficients of `A^(-1/4) y` in the finite eigenfamily. -/
noncomputable def edp079SpectralQuarterInverseCoefficients
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (y : EDP079GalerkinCoefficients N) : EDP079GalerkinCoefficients N :=
  fun i => y i / Real.sqrt (Real.sqrt (family.eigenvalue i.val))

/-- Entries of the normalized gradient matrix `A^(-1/4) G A^(-1/4)`. -/
noncomputable def edp079SpectralNormalizedGradientMatrix
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j =>
    (Real.sqrt (Real.sqrt (family.eigenvalue i.val)))⁻¹ *
      (Real.sqrt (Real.sqrt (family.eigenvalue j.val)))⁻¹ *
        ∫ x in (0 : ℝ)..L,
          ((family.finite N).toGalerkinFamily.mode i).phix x *
            ((family.finite N).toGalerkinFamily.mode j).phix x

/-- Quadratic form of `A^(-1/4) G A^(-1/4)` without assuming a lower bound. -/
noncomputable def edp079SpectralNormalizedGradientForm
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (y : EDP079GalerkinCoefficients N) : ℝ :=
  ∫ x in (0 : ℝ)..L,
    (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily
      (edp079SpectralQuarterInverseCoefficients family y) x) ^ 2

/-- The normalized form is the quadratic form of the explicitly defined matrix. -/
theorem edp079SpectralNormalizedGradientForm_eq_matrix
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (y : EDP079GalerkinCoefficients N) :
    edp079SpectralNormalizedGradientForm family y =
      ∑ i : Fin N, ∑ j : Fin N,
        y i * edp079SpectralNormalizedGradientMatrix family N i j * y j := by
  let d := edp079SpectralQuarterInverseCoefficients family y
  let mode := (family.finite N).toGalerkinFamily.mode
  have hint : ∀ i j : Fin N, IntervalIntegrable
      (fun x => (d i * d j) * ((mode i).phix x * (mode j).phix x)) volume 0 L := by
    intro i j
    exact (((mode i).phix_continuousOn.mul (mode j).phix_continuousOn).const_mul
      (d i * d j)).intervalIntegrable
  have heq : (fun x =>
      (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily d x) ^ 2) =
      fun x => ∑ i : Fin N, ∑ j : Fin N,
        (d i * d j) * ((mode i).phix x * (mode j).phix x) := by
    funext x
    simp only [edp079GalerkinApproximationX, pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  unfold edp079SpectralNormalizedGradientForm
  change (∫ x in (0 : ℝ)..L,
    (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily d x) ^ 2) = _
  rw [heq, intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [intervalIntegral.integral_const_mul]
      dsimp [d, edp079SpectralQuarterInverseCoefficients,
        edp079SpectralNormalizedGradientMatrix, mode]
      ring
    · exact fun j _ => hint i j
  · intro i hi
    convert IntervalIntegrable.sum Finset.univ (fun j _ => hint i j) using 1
    funext x
    simp only [Finset.sum_apply]

/-- The uniform lower bound for the normalized form is exactly the lower
spectral form comparison. -/
theorem edp079SpectralNormalized_lower_iff
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L) (c : ℝ) :
    (∀ N (y : EDP079GalerkinCoefficients N),
      c * (∑ i : Fin N, y i ^ 2) ≤ edp079SpectralNormalizedGradientForm family y) ↔
    (∀ N (v : EDP079GalerkinCoefficients N),
      c * (∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) * v i ^ 2) ≤
       ∫ x in (0 : ℝ)..L,
         (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily v x) ^ 2) := by
  have hroot : ∀ i : ℕ, 0 < Real.sqrt (Real.sqrt (family.eigenvalue i)) := by
    intro i
    exact Real.sqrt_pos.2 (Real.sqrt_pos.2 (family.eigenvalue_pos i))
  constructor
  · intro h N v
    let y : EDP079GalerkinCoefficients N :=
      fun i => Real.sqrt (Real.sqrt (family.eigenvalue i.val)) * v i
    have hcoeff : edp079SpectralQuarterInverseCoefficients family y = v := by
      funext i
      dsimp [edp079SpectralQuarterInverseCoefficients, y]
      field_simp [ne_of_gt (hroot i.val)]
    have hsum : (∑ i : Fin N, y i ^ 2) =
       ∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) * v i ^ 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      dsimp [y]
      rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
    have hv := h N y
    unfold edp079SpectralNormalizedGradientForm at hv
    rw [hcoeff, hsum] at hv
    exact hv
  · intro h N y
    let v := edp079SpectralQuarterInverseCoefficients family y
    have hsum : (∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) * v i ^ 2) =
       ∑ i : Fin N, y i ^ 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      dsimp [v, edp079SpectralQuarterInverseCoefficients]
      rw [div_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
      have hn : Real.sqrt (family.eigenvalue i.val) ≠ 0 :=
       ne_of_gt (Real.sqrt_pos.2 (family.eigenvalue_pos i.val))
      field_simp
    have hv := h N v
    rw [hsum] at hv
    exact hv

/-- A uniform third-derivative resolvent estimate yields the normalized
matrix lower bound with constant `1/C`. -/
theorem edp079SpectralNormalized_lower_of_third_resolvent
    {L : ℝ} (hL : 0 ≤ L)
    (family : EDP079SpectralEigenGalerkinFamily L) {C : ℝ} (hC : 0 < C)
    (hres : ∀ N (v : EDP079GalerkinCoefficients N),
      (∫ x in (0 : ℝ)..L,
        (edp079SpectralEigenApproximationXXX (family.finite N)
          (edp079SpectralHalfInverseCoefficients family v) x) ^ 2) ≤
      C ^ 2 * ∫ x in (0 : ℝ)..L,
        (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily v x) ^ 2) :
    ∀ N (y : EDP079GalerkinCoefficients N),
      (1 / C) * (∑ i : Fin N, y i ^ 2) ≤
        edp079SpectralNormalizedGradientForm family y := by
  apply (edp079SpectralNormalized_lower_iff family (1 / C)).mpr
  intro N v
  have hv := (edp079SpectralHalfH1Coupling_of_third_resolvent hL family hC.le hres).2 N v
  calc
    (1 / C) * (∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) * v i ^ 2) ≤
        (1 / C) * (C * ∫ x in (0 : ℝ)..L,
          (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily v x) ^ 2) :=
      mul_le_mul_of_nonneg_left hv (le_of_lt (one_div_pos.mpr hC))
    _ = ∫ x in (0 : ℝ)..L,
        (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily v x) ^ 2 := by
      field_simp

/-- A positive lower bound supplies the velocity coupling with constant `1/c`. -/
theorem edp079SpectralHalfH1Coupling_of_normalized_lower
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L) {c : ℝ}
    (hc : 0 < c)
    (h : ∀ N (y : EDP079GalerkinCoefficients N),
      c * (∑ i : Fin N, y i ^ 2) ≤ edp079SpectralNormalizedGradientForm family y) :
    EDP079SpectralHalfH1Coupling family (1 / c) := by
  refine ⟨le_of_lt (one_div_pos.mpr hc), ?_⟩
  intro N v
  have hv := (edp079SpectralNormalized_lower_iff family c).mp h N v
  calc
    (∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) * v i ^ 2) =
        (1 / c) * (c * ∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) * v i ^ 2) := by
          field_simp
    _ ≤ (1 / c) * ∫ x in (0 : ℝ)..L,
        (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily v x) ^ 2 :=
      mul_le_mul_of_nonneg_left hv (le_of_lt (one_div_pos.mpr hc))

/-- The assumed uniform form comparison controls the inertial velocity term. -/
theorem edp079SpectralHalf_velocity_control
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (trajectory : EDP079GalerkinTrajectory N) (C t : ℝ)
    (hCoupling : EDP079SpectralHalfH1Coupling family C) :
    (∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) *
      trajectory.dVelocity t i ^ 2) ≤
      C * ∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXT (family.finite N).toGalerkinFamily trajectory t x) ^ 2 := by
  exact hCoupling.2 N (trajectory.dVelocity t)

/-- Reverse form comparison needed to control the derivative of the
half-spectral test. The constant is uniform in the dimension. -/
def EDP079SpectralHalfH1UpperCoupling
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ N (v : EDP079GalerkinCoefficients N),
    (∫ x in (0 : ℝ)..L,
      (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily v x) ^ 2) ≤
      C * ∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) * v i ^ 2

/-- The upper form comparison follows from the eigenfamily assumptions, with
no additional spectral hypothesis and constant one. -/
theorem edp079SpectralHalfH1UpperCoupling_one
    {L : ℝ} (hL : 0 < L) (family : EDP079SpectralEigenGalerkinFamily L) :
    EDP079SpectralHalfH1UpperCoupling family 1 := by
  refine ⟨zero_le_one, ?_⟩
  intro N v
  simpa only [one_mul] using edp079SpectralEigen_gradient_le_half_spectral hL family v

/-- The reverse form comparison gives the required `ψ_x` estimate, with the
spectral weight `λ^(3/2)` and no extra factor depending on `N`. -/
theorem edp079SpectralHalf_test_gradient_of_upper_coupling
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (a : EDP079GalerkinCoefficients N) (C : ℝ)
    (hCoupling : EDP079SpectralHalfH1UpperCoupling family C) :
    (∫ x in (0 : ℝ)..L,
      (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily
        (edp079SpectralHalfTestCoefficients family a) x) ^ 2) ≤
      C * ∑ i : Fin N,
        (family.eigenvalue i.val * Real.sqrt (family.eigenvalue i.val)) * a i ^ 2 := by
  have h := hCoupling.2 N (edp079SpectralHalfTestCoefficients family a)
  convert h using 1
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  dsimp [edp079SpectralHalfTestCoefficients]
  rw [mul_pow, Real.sq_sqrt (family.eigenvalue_pos i.val).le]
  ring

/-- The half-spectral test has gradient energy at most `X²`, uniformly in `N`. -/
theorem edp079SpectralHalf_test_gradient_le
    {L : ℝ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (a : EDP079GalerkinCoefficients N) :
    (∫ x in (0 : ℝ)..L,
      (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily
        (edp079SpectralHalfTestCoefficients family a) x) ^ 2) ≤
      ∑ i : Fin N,
        (family.eigenvalue i.val * Real.sqrt (family.eigenvalue i.val)) * a i ^ 2 := by
  simpa only [one_mul] using edp079SpectralHalf_test_gradient_of_upper_coupling
    family a 1 (edp079SpectralHalfH1UpperCoupling_one hL family)

/-- Norm form of the unconditional half-spectral test estimate. -/
theorem edp079SpectralHalf_test_gradient_norm_le
    {L : ℝ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (a : EDP079GalerkinCoefficients N) :
    Real.sqrt (∫ x in (0 : ℝ)..L,
      (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily
        (edp079SpectralHalfTestCoefficients family a) x) ^ 2) ≤
      Real.sqrt (∑ i : Fin N,
        (family.eigenvalue i.val * Real.sqrt (family.eigenvalue i.val)) * a i ^ 2) :=
  Real.sqrt_le_sqrt (edp079SpectralHalf_test_gradient_le hL family a)

/-- The square-root multiplier gives exactly the spectral weight
`λ * sqrt λ`, i.e. `λ^(3/2)`. -/
theorem edp079SpectralHalf_bending_coercivity
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (a : EDP079GalerkinCoefficients N) (ε : ℝ) :
    (∫ x in (0 : ℝ)..L,
      ε * edp079GalerkinApproximationXX (family.finite N).toGalerkinFamily a x *
        edp079GalerkinApproximationXX (family.finite N).toGalerkinFamily
          (edp079SpectralHalfTestCoefficients family a) x) =
      ε * ∑ i : Fin N,
        (family.eigenvalue i.val * Real.sqrt (family.eigenvalue i.val)) * a i ^ 2 := by
  let b := edp079GalerkinApproximationXX (family.finite N).toGalerkinFamily a
  let d := edp079SpectralHalfTestCoefficients family a
  have hb : ContinuousOn b (Set.uIcc 0 L) :=
    edp079GalerkinApproximationXX_continuousOn
      (family.finite N).toEDP079IntervalIndependentGalerkinFamily a
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      IntervalIntegrable
        (fun x => d i * (b x *
          ((family.finite N).toGalerkinFamily.mode i).phixx x)) volume 0 L := by
    intro i hi
    exact ((hb.mul ((family.finite N).toGalerkinFamily.mode i).phixx_continuousOn).const_mul
      (d i)).intervalIntegrable
  have heq : (fun x => b x *
      edp079GalerkinApproximationXX (family.finite N).toGalerkinFamily d x) =
      fun x => ∑ i : Fin N, d i * (b x *
        ((family.finite N).toGalerkinFamily.mode i).phixx x) := by
    funext x
    simp only [edp079GalerkinApproximationXX, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  change (∫ x in (0 : ℝ)..L, ε * b x *
    edp079GalerkinApproximationXX (family.finite N).toGalerkinFamily d x) = _
  have hε : (fun x => ε * b x *
      edp079GalerkinApproximationXX (family.finite N).toGalerkinFamily d x) =
      fun x => ε * (b x *
        edp079GalerkinApproximationXX (family.finite N).toGalerkinFamily d x) := by
    funext x
    ring
  rw [hε, intervalIntegral.integral_const_mul, heq,
    intervalIntegral.integral_finsetSum hterm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [intervalIntegral.integral_const_mul, edp079SpectralEigen_bending_mode]
  dsimp [d, edp079SpectralHalfTestCoefficients]
  ring

/-- The Galerkin equations admit the square-root spectral test. -/
theorem edp079SpectralHalf_weighted_residual_zero
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (trajectory : EDP079GalerkinTrajectory N)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (hSystem : EDP079GalerkinTrajectorySystem (family.finite N).toGalerkinFamily
      trajectory ρ₀ ν γ ε κ c Vprime) (t : ℝ) :
    ∑ i : Fin N, edp079SpectralHalfTestCoefficients family (trajectory.d t) i *
      edp079GalerkinTrajectoryModeResidual (family.finite N).toGalerkinFamily
        trajectory ρ₀ ν γ ε κ c Vprime t i = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rw [hSystem t i]
  simp

/-- The inertial cross term for the square-root spectral multiplier. -/
noncomputable def edp079SpectralHalfVirial
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (trajectory : EDP079GalerkinTrajectory N) (ρ₀ t : ℝ) : ℝ :=
  ρ₀ * ∑ i : Fin N,
    Real.sqrt (family.eigenvalue i.val) * trajectory.dVelocity t i * trajectory.d t i

theorem edp079SpectralHalfVirial_hasDerivAt
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (trajectory : EDP079GalerkinTrajectory N) (ρ₀ t : ℝ) :
    HasDerivAt (edp079SpectralHalfVirial family trajectory ρ₀)
      (ρ₀ * ∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) *
        (trajectory.dAcceleration t i * trajectory.d t i +
          trajectory.dVelocity t i ^ 2)) t := by
  unfold edp079SpectralHalfVirial
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun i s => Real.sqrt (family.eigenvalue i.val) *
      trajectory.dVelocity s i * trajectory.d s i)
    (A' := fun i => Real.sqrt (family.eigenvalue i.val) *
      (trajectory.dAcceleration t i * trajectory.d t i +
        trajectory.dVelocity t i ^ 2))
    (fun i _ => by
      have hd := ((trajectory.hasDerivAt_dVelocity t i).const_mul
        (Real.sqrt (family.eigenvalue i.val))).mul (trajectory.hasDerivAt_d t i)
      convert hd using 1
      ring)
  exact h.const_mul ρ₀

/-- The physical modal remainder: viscosity, damping, transport, potential,
and both induration fluxes, with inertia and bending set to zero. -/
noncomputable def edp079SpectralHalfModalRemainder
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (trajectory : EDP079GalerkinTrajectory N)
    (ν γ κ c : ℝ) (Vprime : ℝ → ℝ) (t : ℝ) (i : Fin N) : ℝ :=
  edp079GalerkinTrajectoryModeResidual (family.finite N).toGalerkinFamily
    trajectory 0 ν γ 0 κ c Vprime t i

/-- Modal decomposition of the actual weak residual. The remaining density
is assumed integrable; the inertial and bending densities are continuous. -/
theorem edp079SpectralHalf_modal_decomposition
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (trajectory : EDP079GalerkinTrajectory N)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ) (t : ℝ) (i : Fin N)
    (hRest : IntervalIntegrable
      (fun x => edp079ContinuousWeakResidualDensity 0 ν γ 0 κ c Vprime
        (edp079GalerkinField (family.finite N).toGalerkinFamily trajectory t)
        (edp079GalerkinFieldT (family.finite N).toGalerkinFamily trajectory t)
        (edp079GalerkinFieldTT (family.finite N).toGalerkinFamily trajectory t)
        (edp079GalerkinFieldX (family.finite N).toGalerkinFamily trajectory t)
        (edp079GalerkinFieldXX (family.finite N).toGalerkinFamily trajectory t)
        (edp079GalerkinFieldXT (family.finite N).toGalerkinFamily trajectory t)
        ((family.finite N).toGalerkinFamily.mode i).phi
        ((family.finite N).toGalerkinFamily.mode i).phix
        ((family.finite N).toGalerkinFamily.mode i).phixx x) volume 0 L) :
    edp079GalerkinTrajectoryModeResidual (family.finite N).toGalerkinFamily
      trajectory ρ₀ ν γ ε κ c Vprime t i =
      ρ₀ * trajectory.dAcceleration t i +
        ε * family.eigenvalue i.val * trajectory.d t i +
        edp079SpectralHalfModalRemainder family trajectory ν γ κ c Vprime t i := by
  let basis := (family.finite N).toGalerkinFamily
  let kin : ℝ → ℝ := fun x =>
    ρ₀ * edp079GalerkinFieldTT basis trajectory t x * (basis.mode i).phi x
  let bend : ℝ → ℝ := fun x =>
    ε * edp079GalerkinFieldXX basis trajectory t x * (basis.mode i).phixx x
  let rest : ℝ → ℝ := fun x => edp079ContinuousWeakResidualDensity 0 ν γ 0 κ c Vprime
    (edp079GalerkinField basis trajectory t)
    (edp079GalerkinFieldT basis trajectory t)
    (edp079GalerkinFieldTT basis trajectory t)
    (edp079GalerkinFieldX basis trajectory t)
    (edp079GalerkinFieldXX basis trajectory t)
    (edp079GalerkinFieldXT basis trajectory t)
    (basis.mode i).phi (basis.mode i).phix (basis.mode i).phixx x
  have hkin : IntervalIntegrable kin volume 0 L := by
    exact edp079GalerkinInertialModeTerm_intervalIntegrable
      (family.finite N).toEDP079IntervalIndependentGalerkinFamily ρ₀
      (trajectory.dAcceleration t) i
  have hbend : IntervalIntegrable bend volume 0 L := by
    exact (((edp079GalerkinApproximationXX_continuousOn
      (family.finite N).toEDP079IntervalIndependentGalerkinFamily (trajectory.d t)).const_mul ε).mul
      (basis.mode i).phixx_continuousOn).intervalIntegrable
  have hsplit : (fun x => edp079ContinuousWeakResidualDensity ρ₀ ν γ ε κ c Vprime
      (edp079GalerkinField basis trajectory t)
      (edp079GalerkinFieldT basis trajectory t)
      (edp079GalerkinFieldTT basis trajectory t)
      (edp079GalerkinFieldX basis trajectory t)
      (edp079GalerkinFieldXX basis trajectory t)
      (edp079GalerkinFieldXT basis trajectory t)
      (basis.mode i).phi (basis.mode i).phix (basis.mode i).phixx x) =
      fun x => kin x + bend x + rest x := by
    funext x
    simp only [kin, bend, rest, edp079ContinuousWeakResidualDensity_apply]
    ring
  have hki : (∫ x in (0 : ℝ)..L, kin x) = ρ₀ * trajectory.dAcceleration t i := by
    have h := edp079GalerkinInertialModeTerm_integral
      (family.finite N).toEDP079IntervalIndependentGalerkinFamily ρ₀
      (trajectory.dAcceleration t) i
    simpa [kin, basis, edp079GalerkinFieldTT, (family.finite N).mass_orthonormal] using h
  have hbe : (∫ x in (0 : ℝ)..L, bend x) =
      ε * family.eigenvalue i.val * trajectory.d t i := by
    dsimp [bend, edp079GalerkinFieldXX]
    simp_rw [mul_assoc]
    rw [intervalIntegral.integral_const_mul, edp079SpectralEigen_bending_mode]
  change (∫ x in (0 : ℝ)..L, edp079ContinuousWeakResidualDensity ρ₀ ν γ ε κ c Vprime
      (edp079GalerkinField basis trajectory t)
      (edp079GalerkinFieldT basis trajectory t)
      (edp079GalerkinFieldTT basis trajectory t)
      (edp079GalerkinFieldX basis trajectory t)
      (edp079GalerkinFieldXX basis trajectory t)
      (edp079GalerkinFieldXT basis trajectory t)
      (basis.mode i).phi (basis.mode i).phix (basis.mode i).phixx x) =
    ρ₀ * trajectory.dAcceleration t i +
      ε * family.eigenvalue i.val * trajectory.d t i + ∫ x in (0 : ℝ)..L, rest x
  rw [hsplit, intervalIntegral.integral_add (hkin.add hbend) hRest,
    intervalIntegral.integral_add hkin hbend, hki, hbe]

/-- Exact differential identity for any explicitly supplied modal remainder.
The remainder equality records the viscosity, damping, transport, potential,
and both induration fluxes without assuming their sign or absorption. -/
theorem edp079SpectralHalf_balance_at
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (trajectory : EDP079GalerkinTrajectory N)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ) (t : ℝ)
    (hSystem : ∀ i : Fin N, edp079GalerkinTrajectoryModeResidual
      (family.finite N).toGalerkinFamily trajectory ρ₀ ν γ ε κ c Vprime t i = 0)
    (remainder : Fin N → ℝ)
    (hRemainder : ∀ i,
      edp079GalerkinTrajectoryModeResidual (family.finite N).toGalerkinFamily
        trajectory ρ₀ ν γ ε κ c Vprime t i =
        ρ₀ * trajectory.dAcceleration t i +
          ε * family.eigenvalue i.val * trajectory.d t i + remainder i) :
    HasDerivAt (edp079SpectralHalfVirial family trajectory ρ₀)
      (ρ₀ * (∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) *
          trajectory.dVelocity t i ^ 2) -
        ε * (∑ i : Fin N, (family.eigenvalue i.val *
          Real.sqrt (family.eigenvalue i.val)) * trajectory.d t i ^ 2) -
        ∑ i : Fin N, edp079SpectralHalfTestCoefficients family (trajectory.d t) i *
          remainder i) t := by
  have hzero :
      ∑ i : Fin N, edp079SpectralHalfTestCoefficients family (trajectory.d t) i *
        edp079GalerkinTrajectoryModeResidual (family.finite N).toGalerkinFamily
          trajectory ρ₀ ν γ ε κ c Vprime t i = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [hSystem i, mul_zero]
  simp_rw [hRemainder] at hzero
  have hsum : (∑ i : Fin N,
      edp079SpectralHalfTestCoefficients family (trajectory.d t) i *
        (ρ₀ * trajectory.dAcceleration t i +
          ε * family.eigenvalue i.val * trajectory.d t i + remainder i)) =
      ρ₀ * (∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) *
        trajectory.dAcceleration t i * trajectory.d t i) +
      ε * (∑ i : Fin N, (family.eigenvalue i.val *
        Real.sqrt (family.eigenvalue i.val)) * trajectory.d t i ^ 2) +
      ∑ i : Fin N, edp079SpectralHalfTestCoefficients family (trajectory.d t) i *
        remainder i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [edp079SpectralHalfTestCoefficients]
    ring
  rw [hsum] at hzero
  have h := edp079SpectralHalfVirial_hasDerivAt family trajectory ρ₀ t
  convert h using 1
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, mul_add]
  have hadd : (∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) *
      (trajectory.dAcceleration t i * trajectory.d t i)) =
      ∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) *
        trajectory.dAcceleration t i * trajectory.d t i := by
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hadd]
  linarith

/-- The square-root balance under the global Galerkin system. -/
theorem edp079SpectralHalf_balance
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (trajectory : EDP079GalerkinTrajectory N)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ) (t : ℝ)
    (hSystem : EDP079GalerkinTrajectorySystem (family.finite N).toGalerkinFamily
      trajectory ρ₀ ν γ ε κ c Vprime)
    (remainder : Fin N → ℝ)
    (hRemainder : ∀ i,
      edp079GalerkinTrajectoryModeResidual (family.finite N).toGalerkinFamily
        trajectory ρ₀ ν γ ε κ c Vprime t i =
        ρ₀ * trajectory.dAcceleration t i +
          ε * family.eigenvalue i.val * trajectory.d t i + remainder i) :
    HasDerivAt (edp079SpectralHalfVirial family trajectory ρ₀)
      (ρ₀ * (∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) *
          trajectory.dVelocity t i ^ 2) -
        ε * (∑ i : Fin N, (family.eigenvalue i.val *
          Real.sqrt (family.eigenvalue i.val)) * trajectory.d t i ^ 2) -
        ∑ i : Fin N, edp079SpectralHalfTestCoefficients family (trajectory.d t) i *
          remainder i) t :=
  edp079SpectralHalf_balance_at family trajectory ρ₀ ν γ ε κ c Vprime t
    (hSystem t) remainder hRemainder

/-- The complete square-root balance for the physical Galerkin residual. -/
theorem edp079SpectralHalf_physical_balance_at
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (trajectory : EDP079GalerkinTrajectory N)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ) (t : ℝ)
    (hSystem : ∀ i : Fin N, edp079GalerkinTrajectoryModeResidual
      (family.finite N).toGalerkinFamily trajectory ρ₀ ν γ ε κ c Vprime t i = 0)
    (hRest : ∀ i : Fin N, IntervalIntegrable
      (fun x => edp079ContinuousWeakResidualDensity 0 ν γ 0 κ c Vprime
        (edp079GalerkinField (family.finite N).toGalerkinFamily trajectory t)
        (edp079GalerkinFieldT (family.finite N).toGalerkinFamily trajectory t)
        (edp079GalerkinFieldTT (family.finite N).toGalerkinFamily trajectory t)
        (edp079GalerkinFieldX (family.finite N).toGalerkinFamily trajectory t)
        (edp079GalerkinFieldXX (family.finite N).toGalerkinFamily trajectory t)
        (edp079GalerkinFieldXT (family.finite N).toGalerkinFamily trajectory t)
        ((family.finite N).toGalerkinFamily.mode i).phi
        ((family.finite N).toGalerkinFamily.mode i).phix
        ((family.finite N).toGalerkinFamily.mode i).phixx x) volume 0 L) :
    HasDerivAt (edp079SpectralHalfVirial family trajectory ρ₀)
      (ρ₀ * (∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) *
          trajectory.dVelocity t i ^ 2) -
        ε * (∑ i : Fin N, (family.eigenvalue i.val *
          Real.sqrt (family.eigenvalue i.val)) * trajectory.d t i ^ 2) -
        ∑ i : Fin N, edp079SpectralHalfTestCoefficients family (trajectory.d t) i *
          edp079SpectralHalfModalRemainder family trajectory ν γ κ c Vprime t i) t := by
  apply edp079SpectralHalf_balance_at family trajectory ρ₀ ν γ ε κ c Vprime t hSystem
  intro i
  exact edp079SpectralHalf_modal_decomposition family trajectory
    ρ₀ ν γ ε κ c Vprime t i (hRest i)

/-- The physical square-root balance under the global Galerkin system. -/
theorem edp079SpectralHalf_physical_balance
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (trajectory : EDP079GalerkinTrajectory N)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ) (t : ℝ)
    (hSystem : EDP079GalerkinTrajectorySystem (family.finite N).toGalerkinFamily
      trajectory ρ₀ ν γ ε κ c Vprime)
    (hRest : ∀ i : Fin N, IntervalIntegrable
      (fun x => edp079ContinuousWeakResidualDensity 0 ν γ 0 κ c Vprime
        (edp079GalerkinField (family.finite N).toGalerkinFamily trajectory t)
        (edp079GalerkinFieldT (family.finite N).toGalerkinFamily trajectory t)
        (edp079GalerkinFieldTT (family.finite N).toGalerkinFamily trajectory t)
        (edp079GalerkinFieldX (family.finite N).toGalerkinFamily trajectory t)
        (edp079GalerkinFieldXX (family.finite N).toGalerkinFamily trajectory t)
        (edp079GalerkinFieldXT (family.finite N).toGalerkinFamily trajectory t)
        ((family.finite N).toGalerkinFamily.mode i).phi
        ((family.finite N).toGalerkinFamily.mode i).phix
        ((family.finite N).toGalerkinFamily.mode i).phixx x) volume 0 L) :
    HasDerivAt (edp079SpectralHalfVirial family trajectory ρ₀)
      (ρ₀ * (∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) *
          trajectory.dVelocity t i ^ 2) -
        ε * (∑ i : Fin N, (family.eigenvalue i.val *
          Real.sqrt (family.eigenvalue i.val)) * trajectory.d t i ^ 2) -
        ∑ i : Fin N, edp079SpectralHalfTestCoefficients family (trajectory.d t) i *
          edp079SpectralHalfModalRemainder family trajectory ν γ κ c Vprime t i) t :=
  edp079SpectralHalf_physical_balance_at family trajectory ρ₀ ν γ ε κ c Vprime t
    (hSystem t) hRest

/-- The modal remainder is exactly the weak residual with inertia and bending
removed, tested by the square-root Galerkin combination. -/
theorem edp079SpectralHalf_remainder_eq_weak_residual
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (trajectory : EDP079GalerkinTrajectory N)
    (ν γ κ c : ℝ) (Vprime : ℝ → ℝ) (t : ℝ)
    (hRest : ∀ i : Fin N, IntervalIntegrable
      (fun x => edp079ContinuousWeakResidualDensity 0 ν γ 0 κ c Vprime
        (edp079GalerkinField (family.finite N).toGalerkinFamily trajectory t)
        (edp079GalerkinFieldT (family.finite N).toGalerkinFamily trajectory t)
        (edp079GalerkinFieldTT (family.finite N).toGalerkinFamily trajectory t)
        (edp079GalerkinFieldX (family.finite N).toGalerkinFamily trajectory t)
        (edp079GalerkinFieldXX (family.finite N).toGalerkinFamily trajectory t)
        (edp079GalerkinFieldXT (family.finite N).toGalerkinFamily trajectory t)
        ((family.finite N).toGalerkinFamily.mode i).phi
        ((family.finite N).toGalerkinFamily.mode i).phix
        ((family.finite N).toGalerkinFamily.mode i).phixx x) volume 0 L) :
    let d := edp079SpectralHalfTestCoefficients family (trajectory.d t)
    edp079ContinuousWeakResidual L 0 ν γ 0 κ c Vprime
      (edp079GalerkinField (family.finite N).toGalerkinFamily trajectory t)
      (edp079GalerkinFieldT (family.finite N).toGalerkinFamily trajectory t)
      (edp079GalerkinFieldTT (family.finite N).toGalerkinFamily trajectory t)
      (edp079GalerkinFieldX (family.finite N).toGalerkinFamily trajectory t)
      (edp079GalerkinFieldXX (family.finite N).toGalerkinFamily trajectory t)
      (edp079GalerkinFieldXT (family.finite N).toGalerkinFamily trajectory t)
      (edp079GalerkinApproximation (family.finite N).toGalerkinFamily d)
      (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily d)
      (edp079GalerkinApproximationXX (family.finite N).toGalerkinFamily d) =
    ∑ i : Fin N, d i *
      edp079SpectralHalfModalRemainder family trajectory ν γ κ c Vprime t i := by
  exact edp079GalerkinTrajectory_weighted_residual_eq_at
    (family.finite N).toGalerkinFamily trajectory 0 ν γ 0 κ c Vprime t
    (edp079SpectralHalfTestCoefficients family (trajectory.d t)) hRest

/-- The `λ^(3/2)` bound gives the finite curvature-tail estimate with
denominator `sqrt λ_K`. -/
theorem edp079SpectralHalf_curvature_tail_bound
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    (indices : Finset ℕ) (a : ℕ → ℝ) (K : ℕ) (B : ℝ)
    (hcut : ∀ i ∈ indices, K ≤ i)
    (hbound : (∑ i ∈ indices, family.eigenvalue i *
      Real.sqrt (family.eigenvalue i) * a i ^ 2) ≤ B) :
    (∑ i ∈ indices, family.eigenvalue i * a i ^ 2) ≤
      B / Real.sqrt (family.eigenvalue K) := by
  apply (le_div_iff₀ (Real.sqrt_pos.2 (family.eigenvalue_pos K))).2
  calc
    (∑ i ∈ indices, family.eigenvalue i * a i ^ 2) *
        Real.sqrt (family.eigenvalue K) =
        ∑ i ∈ indices, Real.sqrt (family.eigenvalue K) *
          (family.eigenvalue i * a i ^ 2) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ ≤ ∑ i ∈ indices, family.eigenvalue i *
        Real.sqrt (family.eigenvalue i) * a i ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hSpectral := Real.sqrt_le_sqrt
        (family.eigenvalue_strictMono.monotone (hcut i hi))
      have hnonneg : 0 ≤ family.eigenvalue i * a i ^ 2 :=
        mul_nonneg (family.eigenvalue_pos i).le (sq_nonneg _)
      nlinarith
    _ ≤ B := hbound

/-- Integration by parts for the second induration flux, retaining its
boundary term and the sign of the critical contribution. -/
theorem edp079_induration_second_flux_integration_by_parts
    (L c : ℝ) (a b q p r : ℝ → ℝ)
    (ha : ContinuousOn a (Set.uIcc 0 L))
    (hb : ContinuousOn b (Set.uIcc 0 L))
    (hq : ContinuousOn q (Set.uIcc 0 L))
    (hp : ContinuousOn p (Set.uIcc 0 L))
    (hr : ContinuousOn r (Set.uIcc 0 L))
    (ha' : ∀ x ∈ Set.Ioo (min 0 L) (max 0 L), HasDerivAt a (b x) x)
    (hb' : ∀ x ∈ Set.Ioo (min 0 L) (max 0 L), HasDerivAt b (q x) x)
    (hp' : ∀ x ∈ Set.Ioo (min 0 L) (max 0 L), HasDerivAt p (r x) x) :
    (∫ x in (0 : ℝ)..L, c * a x ^ 2 * b x * r x) =
      c * (a L ^ 2 * b L * p L - a 0 ^ 2 * b 0 * p 0) -
        2 * (∫ x in (0 : ℝ)..L, c * a x * b x ^ 2 * p x) -
        (∫ x in (0 : ℝ)..L, c * a x ^ 2 * q x * p x) := by
  let f : ℝ → ℝ := fun x => a x ^ 2 * b x
  let f' : ℝ → ℝ := fun x => 2 * a x * b x ^ 2 + a x ^ 2 * q x
  have hf : ContinuousOn f (Set.uIcc 0 L) := (ha.pow 2).mul hb
  have hf' : ContinuousOn f' (Set.uIcc 0 L) := by
    have h := ((ha.mul (hb.pow 2)).const_mul 2).add ((ha.pow 2).mul hq)
    convert h using 1
    ext x
    dsimp [f']
    ring
  have hderiv : ∀ x ∈ Set.Ioo (min 0 L) (max 0 L), HasDerivAt f (f' x) x := by
    intro x hx
    have h := ((ha' x hx).pow 2).mul (hb' x hx)
    convert h using 1
    dsimp [f']
    ring
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hf hp hderiv hp' hf'.intervalIntegrable hr.intervalIntegrable
  have h1 : IntervalIntegrable (fun x => a x * b x ^ 2 * p x) volume 0 L :=
    ((ha.mul (hb.pow 2)).mul hp).intervalIntegrable
  have h2 : IntervalIntegrable (fun x => a x ^ 2 * q x * p x) volume 0 L :=
    (((ha.pow 2).mul hq).mul hp).intervalIntegrable
  have hsum : (fun x => f' x * p x) =
      fun x => 2 * (a x * b x ^ 2 * p x) + a x ^ 2 * q x * p x := by
    funext x
    dsimp [f']
    ring
  rw [hsum, intervalIntegral.integral_add (h1.const_mul 2) h2,
    intervalIntegral.integral_const_mul] at hibp
  have hleft : (fun x => c * a x ^ 2 * b x * r x) =
      fun x => c * (f x * r x) := by
    funext x
    dsimp [f]
    ring
  have hfirst : (fun x => c * a x * b x ^ 2 * p x) =
      fun x => c * (a x * b x ^ 2 * p x) := by
    funext x
    ring
  have hsecond : (fun x => c * a x ^ 2 * q x * p x) =
      fun x => c * (a x ^ 2 * q x * p x) := by
    funext x
    ring
  rw [hleft, hfirst, hsecond, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hibp]
  dsimp [f]
  ring

/-- The boundary-free identity for two clamped Galerkin combinations. -/
theorem edp079Galerkin_induration_second_flux_integration_by_parts
    {L : ℝ} {N : ℕ} (family : EDP079BiharmonicEigenGalerkinFamily L N)
    (c : ℝ) (a d : EDP079GalerkinCoefficients N) :
    (∫ x in (0 : ℝ)..L,
      c * (edp079GalerkinApproximationX family.toGalerkinFamily a x) ^ 2 *
        edp079GalerkinApproximationXX family.toGalerkinFamily a x *
        edp079GalerkinApproximationXX family.toGalerkinFamily d x) =
      -2 * (∫ x in (0 : ℝ)..L,
        c * edp079GalerkinApproximationX family.toGalerkinFamily a x *
          (edp079GalerkinApproximationXX family.toGalerkinFamily a x) ^ 2 *
          edp079GalerkinApproximationX family.toGalerkinFamily d x) -
      (∫ x in (0 : ℝ)..L,
        c * (edp079GalerkinApproximationX family.toGalerkinFamily a x) ^ 2 *
          (∑ k : Fin N, a k * family.mode_xxx k x) *
          edp079GalerkinApproximationX family.toGalerkinFamily d x) := by
  let u := edp079GalerkinApproximationX family.toGalerkinFamily a
  let b := edp079GalerkinApproximationXX family.toGalerkinFamily a
  let q : ℝ → ℝ := fun x => ∑ k : Fin N, a k * family.mode_xxx k x
  let p := edp079GalerkinApproximationX family.toGalerkinFamily d
  let r := edp079GalerkinApproximationXX family.toGalerkinFamily d
  have hu : ContinuousOn u (Set.uIcc 0 L) :=
    edp079GalerkinApproximationX_continuousOn family.toEDP079IntervalIndependentGalerkinFamily a
  have hb : ContinuousOn b (Set.uIcc 0 L) :=
    edp079GalerkinApproximationXX_continuousOn family.toEDP079IntervalIndependentGalerkinFamily a
  have hp : ContinuousOn p (Set.uIcc 0 L) :=
    edp079GalerkinApproximationX_continuousOn family.toEDP079IntervalIndependentGalerkinFamily d
  have hr : ContinuousOn r (Set.uIcc 0 L) :=
    edp079GalerkinApproximationXX_continuousOn family.toEDP079IntervalIndependentGalerkinFamily d
  have hq : ContinuousOn q (Set.uIcc 0 L) := by
    apply continuousOn_finsetSum Finset.univ
    intro k hk
    have hqk : ContinuousOn (family.mode_xxx k) (Set.uIcc 0 L) := by
      intro x hx
      exact (family.hasDerivAt_phixxx k x).continuousAt.continuousWithinAt
    exact hqk.const_mul _
  have hb' : ∀ x ∈ Set.Ioo (min 0 L) (max 0 L), HasDerivAt b (q x) x := by
    intro x hx
    change HasDerivAt
      (fun y => ∑ k : Fin N, a k * (family.toGalerkinFamily.mode k).phixx y)
      (∑ k : Fin N, a k * family.mode_xxx k x) x
    simpa using
      (HasDerivAt.fun_sum (u := Finset.univ)
        (A := fun k y => a k * (family.toGalerkinFamily.mode k).phixx y)
        (A' := fun k => a k * family.mode_xxx k x)
        (fun k _ => (family.hasDerivAt_phixx k x).const_mul (a k)))
  have h := edp079_induration_second_flux_integration_by_parts L c u b q p r
    hu hb hq hp hr
    (fun x hx => edp079GalerkinApproximationX_hasDerivAt family.toGalerkinFamily a x)
    hb'
    (fun x hx => edp079GalerkinApproximationX_hasDerivAt family.toGalerkinFamily d x)
  have hu0 : u 0 = 0 := edp079GalerkinApproximationX_zero_left family.toGalerkinFamily a
  have huL : u L = 0 := edp079GalerkinApproximationX_zero_right family.toGalerkinFamily a
  rw [hu0, huL] at h
  simpa [u, b, q, p, r] using h

/-- Four indices are required for the critical cubic field paired with a
Galerkin test. The first, second, and fourth slots contain first derivatives. -/
noncomputable def edp079IndurationCriticalTensor
    {L : ℝ} {N : ℕ} (family : EDP079BiharmonicEigenGalerkinFamily L N)
    (i j k l : Fin N) : ℝ :=
  ∫ x in (0 : ℝ)..L,
    (family.toGalerkinFamily.mode i).phix x *
      (family.toGalerkinFamily.mode j).phix x *
      family.mode_xxx k x * (family.toGalerkinFamily.mode l).phix x

/-- Tensor associated with the first induration flux. -/
noncomputable def edp079IndurationFirstTensor
    {L : ℝ} {N : ℕ} (family : EDP079BiharmonicEigenGalerkinFamily L N)
    (i j k l : Fin N) : ℝ :=
  ∫ x in (0 : ℝ)..L,
    (family.toGalerkinFamily.mode i).phix x *
      (family.toGalerkinFamily.mode j).phixx x *
      (family.toGalerkinFamily.mode k).phixx x *
      (family.toGalerkinFamily.mode l).phix x

theorem edp079IndurationCriticalTensor_swap_first
    {L : ℝ} {N : ℕ} (family : EDP079BiharmonicEigenGalerkinFamily L N)
    (i j k l : Fin N) :
    edp079IndurationCriticalTensor family i j k l =
      edp079IndurationCriticalTensor family j i k l := by
  unfold edp079IndurationCriticalTensor
  apply intervalIntegral.integral_congr
  intro x hx
  ring

theorem edp079IndurationCriticalTensor_swap_test
    {L : ℝ} {N : ℕ} (family : EDP079BiharmonicEigenGalerkinFamily L N)
    (i j k l : Fin N) :
    edp079IndurationCriticalTensor family i j k l =
      edp079IndurationCriticalTensor family l j k i := by
  unfold edp079IndurationCriticalTensor
  apply intervalIntegral.integral_congr
  intro x hx
  ring

theorem edp079IndurationFirstTensor_swap_curvatures
    {L : ℝ} {N : ℕ} (family : EDP079BiharmonicEigenGalerkinFamily L N)
    (i j k l : Fin N) :
    edp079IndurationFirstTensor family i j k l =
      edp079IndurationFirstTensor family i k j l := by
  unfold edp079IndurationFirstTensor
  apply intervalIntegral.integral_congr
  intro x hx
  ring

/-- Integration by parts expresses every critical tensor entry as the
negative sum of three first-flux tensor entries. -/
theorem edp079IndurationCriticalTensor_integration_by_parts
    {L : ℝ} {N : ℕ} (family : EDP079BiharmonicEigenGalerkinFamily L N)
    (i j k l : Fin N) :
    edp079IndurationCriticalTensor family i j k l =
      -edp079IndurationFirstTensor family j i k l -
        edp079IndurationFirstTensor family i j k l -
        edp079IndurationFirstTensor family i l k j := by
  let a := (family.toGalerkinFamily.mode i).phix
  let b := (family.toGalerkinFamily.mode j).phix
  let p := (family.toGalerkinFamily.mode l).phix
  let a' := (family.toGalerkinFamily.mode i).phixx
  let b' := (family.toGalerkinFamily.mode j).phixx
  let p' := (family.toGalerkinFamily.mode l).phixx
  let g := (family.toGalerkinFamily.mode k).phixx
  let g' := family.mode_xxx k
  let f : ℝ → ℝ := fun x => a x * b x * p x
  let f' : ℝ → ℝ := fun x =>
    a' x * b x * p x + a x * b' x * p x + a x * b x * p' x
  have ha : ContinuousOn a (Set.uIcc 0 L) :=
    (family.toGalerkinFamily.mode i).phix_continuousOn
  have hb : ContinuousOn b (Set.uIcc 0 L) :=
    (family.toGalerkinFamily.mode j).phix_continuousOn
  have hp : ContinuousOn p (Set.uIcc 0 L) :=
    (family.toGalerkinFamily.mode l).phix_continuousOn
  have ha' : ContinuousOn a' (Set.uIcc 0 L) :=
    (family.toGalerkinFamily.mode i).phixx_continuousOn
  have hb' : ContinuousOn b' (Set.uIcc 0 L) :=
    (family.toGalerkinFamily.mode j).phixx_continuousOn
  have hp' : ContinuousOn p' (Set.uIcc 0 L) :=
    (family.toGalerkinFamily.mode l).phixx_continuousOn
  have hg : ContinuousOn g (Set.uIcc 0 L) :=
    (family.toGalerkinFamily.mode k).phixx_continuousOn
  have hg' : ContinuousOn g' (Set.uIcc 0 L) := by
    intro x hx
    exact (family.hasDerivAt_phixxx k x).continuousAt.continuousWithinAt
  have hf : ContinuousOn f (Set.uIcc 0 L) := (ha.mul hb).mul hp
  have hf' : ContinuousOn f' (Set.uIcc 0 L) :=
    ((ha'.mul hb).mul hp).add ((ha.mul hb').mul hp) |>.add ((ha.mul hb).mul hp')
  have hderiv : ∀ x ∈ Set.Ioo (min 0 L) (max 0 L), HasDerivAt f (f' x) x := by
    intro x hx
    have h := (((family.toGalerkinFamily.mode i).hasDerivAt_phix x).mul
      ((family.toGalerkinFamily.mode j).hasDerivAt_phix x)).mul
        ((family.toGalerkinFamily.mode l).hasDerivAt_phix x)
    convert h using 1
    dsimp [f', a, b, p, a', b', p']
    ring
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hf hg hderiv (fun x hx => family.hasDerivAt_phixx k x)
    hf'.intervalIntegrable hg'.intervalIntegrable
  have h1 : IntervalIntegrable (fun x => a' x * b x * p x * g x) volume 0 L :=
    (((ha'.mul hb).mul hp).mul hg).intervalIntegrable
  have h2 : IntervalIntegrable (fun x => a x * b' x * p x * g x) volume 0 L :=
    (((ha.mul hb').mul hp).mul hg).intervalIntegrable
  have h3 : IntervalIntegrable (fun x => a x * b x * p' x * g x) volume 0 L :=
    (((ha.mul hb).mul hp').mul hg).intervalIntegrable
  have hsplit : (fun x => f' x * g x) = fun x =>
      (a' x * b x * p x * g x + a x * b' x * p x * g x) +
        a x * b x * p' x * g x := by
    funext x
    dsimp [f']
    ring
  rw [hsplit, intervalIntegral.integral_add (h1.add h2) h3,
    intervalIntegral.integral_add h1 h2] at h
  have hleft : (∫ x in (0 : ℝ)..L, f x * g' x) =
      edp079IndurationCriticalTensor family i j k l := by
    unfold edp079IndurationCriticalTensor
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp [f, a, b, p, g']
    ring
  have ht1 : (∫ x in (0 : ℝ)..L, a' x * b x * p x * g x) =
      edp079IndurationFirstTensor family j i k l := by
    unfold edp079IndurationFirstTensor
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp [a', b, p, g]
    ring
  have ht2 : (∫ x in (0 : ℝ)..L, a x * b' x * p x * g x) =
      edp079IndurationFirstTensor family i j k l := by
    unfold edp079IndurationFirstTensor
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp [a, b', p, g]
    ring
  have ht3 : (∫ x in (0 : ℝ)..L, a x * b x * p' x * g x) =
      edp079IndurationFirstTensor family i l k j := by
    unfold edp079IndurationFirstTensor
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp [a, b, p', g]
    ring
  have ha0 : a 0 = 0 := (family.toGalerkinFamily.mode i).phix_zero_left
  have haL : a L = 0 := (family.toGalerkinFamily.mode i).phix_zero_right
  rw [hleft, ht1, ht2, ht3] at h
  dsimp [f] at h
  rw [ha0, haL] at h
  simp only [zero_mul, sub_self, zero_sub] at h
  linarith

/-- On one mode the critical coefficient is exactly minus three times the
first-flux coefficient. -/
theorem edp079IndurationCriticalTensor_diagonal
    {L : ℝ} {N : ℕ} (family : EDP079BiharmonicEigenGalerkinFamily L N)
    (i : Fin N) :
    edp079IndurationCriticalTensor family i i i i =
      -3 * edp079IndurationFirstTensor family i i i i := by
  let a := (family.toGalerkinFamily.mode i).phix
  let b := (family.toGalerkinFamily.mode i).phixx
  let q := family.mode_xxx i
  have ha : ContinuousOn a (Set.uIcc 0 L) :=
    (family.toGalerkinFamily.mode i).phix_continuousOn
  have hb : ContinuousOn b (Set.uIcc 0 L) :=
    (family.toGalerkinFamily.mode i).phixx_continuousOn
  have hq : ContinuousOn q (Set.uIcc 0 L) := by
    intro x hx
    exact (family.hasDerivAt_phixxx i x).continuousAt.continuousWithinAt
  have h := edp079_induration_second_flux_integration_by_parts L 1 a b q a b
    ha hb hq ha hb
    (fun x hx => (family.toGalerkinFamily.mode i).hasDerivAt_phix x)
    (fun x hx => family.hasDerivAt_phixx i x)
    (fun x hx => (family.toGalerkinFamily.mode i).hasDerivAt_phix x)
  have ha0 : a 0 = 0 := (family.toGalerkinFamily.mode i).phix_zero_left
  have haL : a L = 0 := (family.toGalerkinFamily.mode i).phix_zero_right
  have hfirst : (∫ x in (0 : ℝ)..L, (1 : ℝ) * a x * b x ^ 2 * a x) =
      edp079IndurationFirstTensor family i i i i := by
    unfold edp079IndurationFirstTensor
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp [a, b]
    ring
  have hsecond : (∫ x in (0 : ℝ)..L, (1 : ℝ) * a x ^ 2 * b x * b x) =
      edp079IndurationFirstTensor family i i i i := by
    unfold edp079IndurationFirstTensor
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp [a, b]
    ring
  have hcritical : (∫ x in (0 : ℝ)..L, (1 : ℝ) * a x ^ 2 * q x * a x) =
      edp079IndurationCriticalTensor family i i i i := by
    unfold edp079IndurationCriticalTensor
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp [a, q]
    ring
  rw [hfirst, hsecond, hcritical, ha0, haL] at h
  simp only [mul_zero, sub_self] at h
  linarith

theorem edp079IndurationFirstTensor_diagonal_nonneg
    {L : ℝ} {N : ℕ} (family : EDP079BiharmonicEigenGalerkinFamily L N)
    (hL : 0 ≤ L) (i : Fin N) :
    0 ≤ edp079IndurationFirstTensor family i i i i := by
  unfold edp079IndurationFirstTensor
  apply intervalIntegral.integral_nonneg hL
  intro x hx
  have h := mul_nonneg (sq_nonneg ((family.toGalerkinFamily.mode i).phix x))
    (sq_nonneg ((family.toGalerkinFamily.mode i).phixx x))
  nlinarith

/-- The second flux is nonnegative on a single eigenmode for the
square-root test when `c ≥ 0`; this does not assert a sign for mixed modes. -/
theorem edp079IndurationSecondFlux_single_mode_nonneg
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (hL : 0 ≤ L) (i : Fin N) (c amplitude : ℝ) (hc : 0 ≤ c) :
    0 ≤ c * Real.sqrt (family.eigenvalue i.val) * amplitude ^ 4 *
      edp079IndurationFirstTensor (family.finite N) i i i i := by
  exact mul_nonneg (mul_nonneg (mul_nonneg hc (Real.sqrt_nonneg _))
    (by positivity))
    (edp079IndurationFirstTensor_diagonal_nonneg (family.finite N) hL i)

/-- The diagonal coefficient is the actual second-flux integral for a
single-mode square-root spectral test. -/
theorem edp079IndurationSecondFlux_single_mode_integral
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (i : Fin N) (c amplitude : ℝ) :
    (∫ x in (0 : ℝ)..L,
      c * (amplitude * ((family.finite N).toGalerkinFamily.mode i).phix x) ^ 2 *
        (amplitude * ((family.finite N).toGalerkinFamily.mode i).phixx x) *
        (Real.sqrt (family.eigenvalue i.val) * amplitude *
          ((family.finite N).toGalerkinFamily.mode i).phixx x)) =
      c * Real.sqrt (family.eigenvalue i.val) * amplitude ^ 4 *
        edp079IndurationFirstTensor (family.finite N) i i i i := by
  have heq : (fun x =>
      c * (amplitude * ((family.finite N).toGalerkinFamily.mode i).phix x) ^ 2 *
        (amplitude * ((family.finite N).toGalerkinFamily.mode i).phixx x) *
        (Real.sqrt (family.eigenvalue i.val) * amplitude *
          ((family.finite N).toGalerkinFamily.mode i).phixx x)) =
      fun x => (c * Real.sqrt (family.eigenvalue i.val) * amplitude ^ 4) *
        (((family.finite N).toGalerkinFamily.mode i).phix x *
          ((family.finite N).toGalerkinFamily.mode i).phixx x *
          ((family.finite N).toGalerkinFamily.mode i).phixx x *
          ((family.finite N).toGalerkinFamily.mode i).phix x) := by
    funext x
    ring
  rw [heq, intervalIntegral.integral_const_mul]
  rfl

/-- Pointwise four-mode expansion of `u_x² u_xxx ψ_x`. -/
theorem edp079IndurationCritical_pointwise_modal_expansion
    {L : ℝ} {N : ℕ} (family : EDP079BiharmonicEigenGalerkinFamily L N)
    (a d : EDP079GalerkinCoefficients N) (x : ℝ) :
    (edp079GalerkinApproximationX family.toGalerkinFamily a x) ^ 2 *
        (∑ k : Fin N, a k * family.mode_xxx k x) *
        edp079GalerkinApproximationX family.toGalerkinFamily d x =
      ∑ l : Fin N, ∑ k : Fin N, ∑ j : Fin N, ∑ i : Fin N,
        (a i * a j * a k * d l) *
          ((family.toGalerkinFamily.mode i).phix x *
            (family.toGalerkinFamily.mode j).phix x *
            family.mode_xxx k x * (family.toGalerkinFamily.mode l).phix x) := by
  simp only [edp079GalerkinApproximationX, pow_two, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Exact signed modal expansion of the critical integral. -/
theorem edp079IndurationCritical_integral_modal_expansion
    {L : ℝ} {N : ℕ} (family : EDP079BiharmonicEigenGalerkinFamily L N)
    (a d : EDP079GalerkinCoefficients N) :
    (∫ x in (0 : ℝ)..L,
      (edp079GalerkinApproximationX family.toGalerkinFamily a x) ^ 2 *
        (∑ k : Fin N, a k * family.mode_xxx k x) *
        edp079GalerkinApproximationX family.toGalerkinFamily d x) =
      ∑ l : Fin N, ∑ k : Fin N, ∑ j : Fin N, ∑ i : Fin N,
        (a i * a j * a k * d l) *
          edp079IndurationCriticalTensor family i j k l := by
  let F : Fin N → Fin N → Fin N → Fin N → ℝ → ℝ := fun l k j i x =>
    (a i * a j * a k * d l) *
      ((family.toGalerkinFamily.mode i).phix x *
        (family.toGalerkinFamily.mode j).phix x *
        family.mode_xxx k x * (family.toGalerkinFamily.mode l).phix x)
  have hc : ∀ l k j i, ContinuousOn (F l k j i) (Set.uIcc 0 L) := by
    intro l k j i
    have hq : ContinuousOn (family.mode_xxx k) (Set.uIcc 0 L) := by
      intro x hx
      exact (family.hasDerivAt_phixxx k x).continuousAt.continuousWithinAt
    exact ((((family.toGalerkinFamily.mode i).phix_continuousOn.mul
      (family.toGalerkinFamily.mode j).phix_continuousOn).mul hq).mul
      (family.toGalerkinFamily.mode l).phix_continuousOn).const_mul _
  have hc3 : ∀ l k j, ContinuousOn (fun x => ∑ i : Fin N, F l k j i x)
      (Set.uIcc 0 L) := by
    intro l k j
    apply continuousOn_finsetSum Finset.univ
    intro i hi
    exact hc l k j i
  have hc2 : ∀ l k, ContinuousOn (fun x => ∑ j : Fin N, ∑ i : Fin N, F l k j i x)
      (Set.uIcc 0 L) := by
    intro l k
    apply continuousOn_finsetSum Finset.univ
    intro j hj
    exact hc3 l k j
  have hc1 : ∀ l, ContinuousOn
      (fun x => ∑ k : Fin N, ∑ j : Fin N, ∑ i : Fin N, F l k j i x)
      (Set.uIcc 0 L) := by
    intro l
    apply continuousOn_finsetSum Finset.univ
    intro k hk
    exact hc2 l k
  have heq : (fun x => (edp079GalerkinApproximationX family.toGalerkinFamily a x) ^ 2 *
      (∑ k : Fin N, a k * family.mode_xxx k x) *
      edp079GalerkinApproximationX family.toGalerkinFamily d x) =
      fun x => ∑ l : Fin N, ∑ k : Fin N, ∑ j : Fin N, ∑ i : Fin N, F l k j i x := by
    funext x
    exact edp079IndurationCritical_pointwise_modal_expansion family a d x
  rw [heq, intervalIntegral.integral_finsetSum (fun l _ => (hc1 l).intervalIntegrable)]
  apply Finset.sum_congr rfl
  intro l hl
  rw [intervalIntegral.integral_finsetSum (fun k _ => (hc2 l k).intervalIntegrable)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hc3 l k j).intervalIntegrable)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hc l k j i).intervalIntegrable)]
  apply Finset.sum_congr rfl
  intro i hi
  change (∫ x in (0 : ℝ)..L, (a i * a j * a k * d l) *
    ((family.toGalerkinFamily.mode i).phix x *
      (family.toGalerkinFamily.mode j).phix x *
      family.mode_xxx k x * (family.toGalerkinFamily.mode l).phix x)) = _
  rw [intervalIntegral.integral_const_mul]
  rfl

/-- A subcritical `X^(3/2)` term can be absorbed into `η X²`. -/
theorem edp079_induration_young_three_halves
    (A X η : ℝ) (hX : 0 ≤ X) (hη : 0 < η) :
    A * X * Real.sqrt X ≤ η * X ^ 2 + A ^ 4 / (8 * η ^ 3) := by
  have hsqrt : Real.sqrt X ^ 2 = X := Real.sq_sqrt hX
  have hden : 0 < 2 * η := by positivity
  have hηne : η ≠ 0 := ne_of_gt hη
  have haux1 : 2 * η * (A * X * Real.sqrt X) ≤ η ^ 2 * X ^ 2 + A ^ 2 * X := by
    nlinarith [sq_nonneg (η * X - A * Real.sqrt X)]
  have h1 : A * X * Real.sqrt X ≤ η / 2 * X ^ 2 + (A ^ 2 / (2 * η)) * X := by
    calc
      A * X * Real.sqrt X ≤ (η ^ 2 * X ^ 2 + A ^ 2 * X) / (2 * η) :=
        (le_div_iff₀ hden).2 (by nlinarith [haux1])
      _ = η / 2 * X ^ 2 + (A ^ 2 / (2 * η)) * X := by
        field_simp
  let B := A ^ 2 / (2 * η)
  have haux2 : 2 * η * (B * X) ≤ η ^ 2 * X ^ 2 + B ^ 2 := by
    nlinarith [sq_nonneg (η * X - B)]
  have h2 : B * X ≤ η / 2 * X ^ 2 + B ^ 2 / (2 * η) := by
    calc
      B * X ≤ (η ^ 2 * X ^ 2 + B ^ 2) / (2 * η) :=
        (le_div_iff₀ hden).2 (by nlinarith [haux2])
      _ = η / 2 * X ^ 2 + B ^ 2 / (2 * η) := by
        field_simp
  have hsum : A * X * Real.sqrt X ≤ η * X ^ 2 + B ^ 2 / (2 * η) := by
    dsimp [B] at h2
    linarith
  convert hsum using 1
  dsimp [B]
  field_simp
  ring

/-- Conditional spatial absorption. The signed flux bound is an explicit
analytic hypothesis, and the critical coefficient must be strictly smaller
than the bending coefficient. -/
theorem edp079_induration_absorption_of_spatial_bound
    (ε D A X I η : ℝ) (hX : 0 ≤ X) (hη : 0 < η)
    (hsmall : D + η < ε)
    (hflux : -I ≤ A * X * Real.sqrt X + D * X ^ 2) :
    0 < ε - D - η ∧
      (ε - D - η) * X ^ 2 ≤ ε * X ^ 2 + I + A ^ 4 / (8 * η ^ 3) := by
  constructor
  · linarith
  · have hyoung := edp079_induration_young_three_halves A X η hX hη
    nlinarith

/-- Energy-uniform version of the conditional absorption criterion. -/
theorem edp079_induration_small_energy_absorption
    (ε c C E M A X I η : ℝ) (hC : 0 ≤ C) (hM : M ^ 2 ≤ E)
    (hX : 0 ≤ X) (hη : 0 < η) (hsmall : |c| * C * E + η < ε)
    (hflux : -I ≤ A * X * Real.sqrt X + (|c| * C * M ^ 2) * X ^ 2) :
    0 < ε - |c| * C * E - η ∧
      (ε - |c| * C * E - η) * X ^ 2 ≤
        ε * X ^ 2 + I + A ^ 4 / (8 * η ^ 3) := by
  have hD : |c| * C * M ^ 2 ≤ |c| * C * E :=
    mul_le_mul_of_nonneg_left hM (mul_nonneg (abs_nonneg c) hC)
  have hflux' : -I ≤ A * X * Real.sqrt X + (|c| * C * E) * X ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hD (sq_nonneg X)
    linarith
  exact edp079_induration_absorption_of_spatial_bound
    ε (|c| * C * E) A X I η hX hη hsmall hflux'

/-- The signed integration-by-parts identity combines the separate
subcritical and critical spatial estimates before absorption. -/
theorem edp079_induration_small_energy_absorption_from_fluxes
    (ε c C E M A X I1 I2 J η : ℝ)
    (hC : 0 ≤ C) (hM : M ^ 2 ≤ E) (hX : 0 ≤ X) (hη : 0 < η)
    (hsmall : |c| * C * E + η < ε)
    (hidentity : I1 + I2 = -I1 - J)
    (hfirst : I1 ≤ A * X * Real.sqrt X)
    (hcritical : J ≤ (|c| * C * M ^ 2) * X ^ 2) :
    0 < ε - |c| * C * E - η ∧
      (ε - |c| * C * E - η) * X ^ 2 ≤
        ε * X ^ 2 + (I1 + I2) + A ^ 4 / (8 * η ^ 3) := by
  have hflux : -(I1 + I2) ≤
      A * X * Real.sqrt X + (|c| * C * M ^ 2) * X ^ 2 := by
    linarith
  exact edp079_induration_small_energy_absorption
    ε c C E M A X (I1 + I2) η hC hM hX hη hsmall hflux

/-- Integrating the conditional small-energy absorption yields a uniform
spectral estimate whenever the remaining integrated balance is uniformly
bounded. No compactness or spatial estimate is assumed implicitly. -/
theorem edp079_induration_small_energy_integral_bound
    (T ε c C E A η B : ℝ) (X M I : ℝ → ℝ)
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hη : 0 < η)
    (hsmall : |c| * C * E + η < ε)
    (hX : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ X t)
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) T, M t ^ 2 ≤ E)
    (hflux : ∀ t ∈ Set.Icc (0 : ℝ) T,
      -I t ≤ A * X t * Real.sqrt (X t) + (|c| * C * M t ^ 2) * X t ^ 2)
    (hXint : IntervalIntegrable (fun t => X t ^ 2) volume 0 T)
    (hIint : IntervalIntegrable I volume 0 T)
    (hbalance : (∫ t in (0 : ℝ)..T, ε * X t ^ 2 + I t) ≤ B) :
    0 < ε - |c| * C * E - η ∧
      (ε - |c| * C * E - η) * (∫ t in (0 : ℝ)..T, X t ^ 2) ≤
        B + T * (A ^ 4 / (8 * η ^ 3)) := by
  have hleft := hXint.const_mul (ε - |c| * C * E - η)
  have hright := ((hXint.const_mul ε).add hIint).add
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => A ^ 4 / (8 * η ^ 3))
      volume 0 T)
  have hmono := intervalIntegral.integral_mono_on hT hleft hright (by
    intro t ht
    exact (edp079_induration_small_energy_absorption ε c C E (M t) A (X t) (I t) η
      hC (hM t ht) (hX t ht) hη hsmall (hflux t ht)).2)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((hXint.const_mul ε).add hIint) intervalIntegrable_const,
    intervalIntegral.integral_const] at hmono
  simp only [sub_zero, smul_eq_mul] at hmono
  constructor
  · linarith
  · linarith

/-- Integration of the differential virial balance. `V` is the weighted
velocity term and `G` collects the remaining non-induration terms. -/
theorem edp079SpectralHalf_integrated_virial_balance
    (T ε : ℝ) (J Jdot X I V G : ℝ → ℝ)
    (hT : 0 ≤ T)
    (hJcont : ContinuousOn J (Set.Icc (0 : ℝ) T))
    (hJderiv : ∀ t ∈ Set.Ioo (0 : ℝ) T, HasDerivAt J (Jdot t) t)
    (hJint : IntervalIntegrable Jdot volume 0 T)
    (hXint : IntervalIntegrable (fun t => X t ^ 2) volume 0 T)
    (hIint : IntervalIntegrable I volume 0 T)
    (hVint : IntervalIntegrable V volume 0 T)
    (hGint : IntervalIntegrable G volume 0 T)
    (hbalance : ∀ t ∈ Set.Icc (0 : ℝ) T,
      Jdot t = V t - (ε * X t ^ 2 + I t) - G t) :
    (∫ t in (0 : ℝ)..T, ε * X t ^ 2 + I t) =
      (∫ t in (0 : ℝ)..T, V t) -
        (∫ t in (0 : ℝ)..T, G t) + J 0 - J T := by
  have hQint : IntervalIntegrable (fun t => ε * X t ^ 2 + I t) volume 0 T :=
    (hXint.const_mul ε).add hIint
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hT hJcont hJderiv hJint
  have hIntegral : (∫ t in (0 : ℝ)..T, Jdot t) =
      (∫ t in (0 : ℝ)..T, V t) -
        (∫ t in (0 : ℝ)..T, ε * X t ^ 2 + I t) -
        (∫ t in (0 : ℝ)..T, G t) := by
    calc
      (∫ t in (0 : ℝ)..T, Jdot t) =
          ∫ t in (0 : ℝ)..T, V t - (ε * X t ^ 2 + I t) - G t := by
        apply intervalIntegral.integral_congr
        intro t ht
        exact hbalance t (by simpa [Set.uIcc_of_le hT] using ht)
      _ = _ := by
        rw [intervalIntegral.integral_sub (hVint.sub hQint) hGint,
          intervalIntegral.integral_sub hVint hQint]
  linarith

/-- Conditional assembly of the virial balance and small-energy absorption.
`hcontrol` must include the viscosity and all other non-induration terms. -/
theorem edp079SpectralHalf_integrated_small_energy_bound
    (T ε c C E A η B : ℝ) (J Jdot X M I V G : ℝ → ℝ)
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hη : 0 < η)
    (hsmall : |c| * C * E + η < ε)
    (hJcont : ContinuousOn J (Set.Icc (0 : ℝ) T))
    (hJderiv : ∀ t ∈ Set.Ioo (0 : ℝ) T, HasDerivAt J (Jdot t) t)
    (hJint : IntervalIntegrable Jdot volume 0 T)
    (hXint : IntervalIntegrable (fun t => X t ^ 2) volume 0 T)
    (hIint : IntervalIntegrable I volume 0 T)
    (hVint : IntervalIntegrable V volume 0 T)
    (hGint : IntervalIntegrable G volume 0 T)
    (hbalance : ∀ t ∈ Set.Icc (0 : ℝ) T,
      Jdot t = V t - (ε * X t ^ 2 + I t) - G t)
    (hX : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ X t)
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) T, M t ^ 2 ≤ E)
    (hflux : ∀ t ∈ Set.Icc (0 : ℝ) T,
      -I t ≤ A * X t * Real.sqrt (X t) + (|c| * C * M t ^ 2) * X t ^ 2)
    (hcontrol :
      (∫ t in (0 : ℝ)..T, V t) - (∫ t in (0 : ℝ)..T, G t) + J 0 - J T ≤ B) :
    0 < ε - |c| * C * E - η ∧
      (ε - |c| * C * E - η) * (∫ t in (0 : ℝ)..T, X t ^ 2) ≤
        B + T * (A ^ 4 / (8 * η ^ 3)) := by
  have h := edp079SpectralHalf_integrated_virial_balance T ε J Jdot X I V G
    hT hJcont hJderiv hJint hXint hIint hVint hGint hbalance
  have hbound : (∫ t in (0 : ℝ)..T, ε * X t ^ 2 + I t) ≤ B := by
    rw [h]
    exact hcontrol
  exact edp079_induration_small_energy_integral_bound T ε c C E A η B X M I
    hT hC hη hsmall hX hM hflux hXint hIint hbound

/-- Testing the bending form with `A u_N` yields the full modal
`∑ λ_i² a_i²`, without a projection-loss factor. -/
theorem edp079SpectralEigen_bending_coercivity
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (a : EDP079GalerkinCoefficients N) (ε : ℝ) :
    (∫ x in (0 : ℝ)..L,
      ε * edp079GalerkinApproximationXX (family.finite N).toGalerkinFamily a x *
        edp079GalerkinApproximationXX (family.finite N).toGalerkinFamily
          (edp079SpectralEigenTestCoefficients family a) x) =
      ε * ∑ i : Fin N, family.eigenvalue i.val ^ 2 * a i ^ 2 := by
  let b := edp079GalerkinApproximationXX (family.finite N).toGalerkinFamily a
  let d := edp079SpectralEigenTestCoefficients family a
  have hb : ContinuousOn b (Set.uIcc 0 L) :=
    edp079GalerkinApproximationXX_continuousOn (family.finite N).toEDP079IntervalIndependentGalerkinFamily a
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      IntervalIntegrable
        (fun x => d i * (b x *
          ((family.finite N).toGalerkinFamily.mode i).phixx x)) volume 0 L := by
    intro i hi
    exact ((hb.mul ((family.finite N).toGalerkinFamily.mode i).phixx_continuousOn).const_mul
      (d i)).intervalIntegrable
  have heq : (fun x => b x *
      edp079GalerkinApproximationXX (family.finite N).toGalerkinFamily d x) =
      fun x => ∑ i : Fin N, d i * (b x *
        ((family.finite N).toGalerkinFamily.mode i).phixx x) := by
    funext x
    simp only [edp079GalerkinApproximationXX, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  change (∫ x in (0 : ℝ)..L, ε * b x *
    edp079GalerkinApproximationXX (family.finite N).toGalerkinFamily d x) = _
  have hε : (fun x => ε * b x *
      edp079GalerkinApproximationXX (family.finite N).toGalerkinFamily d x) =
      fun x => ε * (b x *
        edp079GalerkinApproximationXX (family.finite N).toGalerkinFamily d x) := by
    funext x
    ring
  rw [hε]
  rw [intervalIntegral.integral_const_mul, heq, intervalIntegral.integral_finsetSum hterm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [intervalIntegral.integral_const_mul, edp079SpectralEigen_bending_mode]
  dsimp [d, edp079SpectralEigenTestCoefficients]
  ring

/-- A bound for the squared biharmonic eigenvalues controls a finite
curvature tail. The bound itself remains a separate hypothesis. -/
theorem edp079SpectralEigen_curvature_tail_bound
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    (indices : Finset ℕ) (a : ℕ → ℝ) (K : ℕ) (B : ℝ)
    (hcut : ∀ i ∈ indices, K ≤ i)
    (hbound : (∑ i ∈ indices, family.eigenvalue i ^ 2 * a i ^ 2) ≤ B) :
    (∑ i ∈ indices, family.eigenvalue i * a i ^ 2) ≤ B / family.eigenvalue K := by
  apply (le_div_iff₀ (family.eigenvalue_pos K)).2
  calc
    (∑ i ∈ indices, family.eigenvalue i * a i ^ 2) * family.eigenvalue K =
        ∑ i ∈ indices, family.eigenvalue K * (family.eigenvalue i * a i ^ 2) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ ≤ ∑ i ∈ indices, family.eigenvalue i ^ 2 * a i ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hSpectral := family.eigenvalue_strictMono.monotone (hcut i hi)
      have hnonneg : 0 ≤ family.eigenvalue i * a i ^ 2 :=
        mul_nonneg (family.eigenvalue_pos i).le (sq_nonneg _)
      nlinarith
    _ ≤ B := hbound

/-- The spectral test annihilates the finite Galerkin residual. -/
theorem edp079SpectralEigen_weighted_residual_zero
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (trajectory : EDP079GalerkinTrajectory N)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (hSystem : EDP079GalerkinTrajectorySystem (family.finite N).toGalerkinFamily
      trajectory ρ₀ ν γ ε κ c Vprime) (t : ℝ) :
    ∑ i : Fin N, edp079SpectralEigenTestCoefficients family (trajectory.d t) i *
      edp079GalerkinTrajectoryModeResidual (family.finite N).toGalerkinFamily
        trajectory ρ₀ ν γ ε κ c Vprime t i = 0 := by
  simpa [edp079SpectralEigenTestCoefficients, family.finite_eigenvalue] using
    edp079BiharmonicEigen_weighted_residual_zero (family.finite N) trajectory
      ρ₀ ν γ ε κ c Vprime hSystem t

/-- The spectral modal combination is an admissible test of the weak residual. -/
theorem edp079SpectralEigen_continuous_residual_zero
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (trajectory : EDP079GalerkinTrajectory N)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (hSystem : EDP079GalerkinTrajectorySystem (family.finite N).toGalerkinFamily
      trajectory ρ₀ ν γ ε κ c Vprime) (t : ℝ)
    (hModeIntegrable : ∀ i : Fin N,
      IntervalIntegrable
        (fun x => edp079ContinuousWeakResidualDensity ρ₀ ν γ ε κ c Vprime
          (edp079GalerkinField (family.finite N).toGalerkinFamily trajectory t)
          (edp079GalerkinFieldT (family.finite N).toGalerkinFamily trajectory t)
          (edp079GalerkinFieldTT (family.finite N).toGalerkinFamily trajectory t)
          (edp079GalerkinFieldX (family.finite N).toGalerkinFamily trajectory t)
          (edp079GalerkinFieldXX (family.finite N).toGalerkinFamily trajectory t)
          (edp079GalerkinFieldXT (family.finite N).toGalerkinFamily trajectory t)
          ((family.finite N).toGalerkinFamily.mode i).phi
          ((family.finite N).toGalerkinFamily.mode i).phix
          ((family.finite N).toGalerkinFamily.mode i).phixx x) volume 0 L) :
    let d := edp079SpectralEigenTestCoefficients family (trajectory.d t)
    edp079ContinuousWeakResidual L ρ₀ ν γ ε κ c Vprime
      (edp079GalerkinField (family.finite N).toGalerkinFamily trajectory t)
      (edp079GalerkinFieldT (family.finite N).toGalerkinFamily trajectory t)
      (edp079GalerkinFieldTT (family.finite N).toGalerkinFamily trajectory t)
      (edp079GalerkinFieldX (family.finite N).toGalerkinFamily trajectory t)
      (edp079GalerkinFieldXX (family.finite N).toGalerkinFamily trajectory t)
      (edp079GalerkinFieldXT (family.finite N).toGalerkinFamily trajectory t)
      (edp079GalerkinApproximation (family.finite N).toGalerkinFamily d)
      (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily d)
      (edp079GalerkinApproximationXX (family.finite N).toGalerkinFamily d) = 0 := by
  dsimp only
  have h := edp079GalerkinTrajectory_weighted_residual_eq_at
    (family.finite N).toGalerkinFamily trajectory ρ₀ ν γ ε κ c Vprime t
    (edp079SpectralEigenTestCoefficients family (trajectory.d t)) hModeIntegrable
  rw [edp079SpectralEigen_weighted_residual_zero family trajectory
    ρ₀ ν γ ε κ c Vprime hSystem t] at h
  exact h

/-- A damped diagonal mode with bounded initial energy and positive damping. -/
noncomputable def edp079DampedSpectralMode (r t : ℝ) : ℝ :=
  Real.exp (-(r ^ 2) * t) / r ^ 2

noncomputable def edp079DampedSpectralVelocity (r t : ℝ) : ℝ :=
  -Real.exp (-(r ^ 2) * t)

theorem edp079DampedSpectralMode_hasDerivAt (r t : ℝ) (hr : r ≠ 0) :
    HasDerivAt (edp079DampedSpectralMode r)
      (edp079DampedSpectralVelocity r t) t := by
  have h := (((hasDerivAt_id t).const_mul (-(r ^ 2))).exp).div_const (r ^ 2)
  simp only [id_eq, mul_one] at h
  convert h using 1
  · funext x
    simp [edp079DampedSpectralMode]
  · dsimp [edp079DampedSpectralVelocity]
    field_simp

theorem edp079DampedSpectralVelocity_hasDerivAt (r t : ℝ) :
    HasDerivAt (edp079DampedSpectralVelocity r)
      (r ^ 2 * Real.exp (-(r ^ 2) * t)) t := by
  have h := (((hasDerivAt_id t).const_mul (-(r ^ 2))).exp).neg
  simp only [id_eq, mul_one] at h
  convert h using 1
  · funext x
    simp [edp079DampedSpectralVelocity]
  · ring

/-- This mode solves `a'' + 2 r² a' + r⁴ a = 0`, so `ν = 2 > 0`. -/
theorem edp079DampedSpectralMode_equation (r t : ℝ) :
    r ^ 2 * Real.exp (-(r ^ 2) * t) +
      2 * r ^ 2 * edp079DampedSpectralVelocity r t +
      r ^ 4 * edp079DampedSpectralMode r t = 0 := by
  dsimp [edp079DampedSpectralMode, edp079DampedSpectralVelocity]
  field_simp
  ring

/-- The modal energy is uniformly bounded in the frequency for `t ≥ 0`. -/
theorem edp079DampedSpectralMode_energy_bound
    (r t : ℝ) (hr : r ≠ 0) (ht : 0 ≤ t) :
    edp079DampedSpectralVelocity r t ^ 2 +
      r ^ 4 * edp079DampedSpectralMode r t ^ 2 ≤ 2 := by
  have he : Real.exp (-(r ^ 2) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])
  have he0 : 0 ≤ Real.exp (-(r ^ 2) * t) := (Real.exp_pos _).le
  have heq : edp079DampedSpectralVelocity r t ^ 2 +
      r ^ 4 * edp079DampedSpectralMode r t ^ 2 =
      2 * Real.exp (-(r ^ 2) * t) ^ 2 := by
    dsimp [edp079DampedSpectralVelocity, edp079DampedSpectralMode]
    field_simp
    ring
  rw [heq]
  nlinarith [sq_nonneg (Real.exp (-(r ^ 2) * t) - 1)]

/-- The `λ² a²` integral for `λ = r⁴` grows like `r²`, despite the
uniform energy bound and strictly positive damping. -/
theorem edp079DampedSpectralMode_weighted_integral (r : ℝ) (hr : r ≠ 0) :
    (∫ t in (0 : ℝ)..1, r ^ 8 * edp079DampedSpectralMode r t ^ 2) =
      r ^ 2 / 2 * (1 - Real.exp (-(2 * r ^ 2))) := by
  have hscale : -(2 * r ^ 2) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 2 hr))
  have heq : (fun t => r ^ 8 * edp079DampedSpectralMode r t ^ 2) =
      fun t => r ^ 4 * Real.exp (-(2 * r ^ 2) * t) := by
    funext t
    have hexp : Real.exp (-(r ^ 2) * t) ^ 2 =
        Real.exp (-(2 * r ^ 2) * t) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    dsimp [edp079DampedSpectralMode]
    rw [div_pow, hexp]
    field_simp
  rw [heq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left Real.exp hscale, integral_exp]
  simp only [mul_zero, mul_one, Real.exp_zero, smul_eq_mul]
  field_simp
  ring

/-- The viscous dissipation integral is bounded independently of the frequency. -/
theorem edp079DampedSpectralMode_dissipation_integral (r : ℝ) (hr : r ≠ 0) :
    (∫ t in (0 : ℝ)..1, 2 * r ^ 2 * edp079DampedSpectralVelocity r t ^ 2) =
      1 - Real.exp (-(2 * r ^ 2)) := by
  have heq : (fun t => 2 * r ^ 2 * edp079DampedSpectralVelocity r t ^ 2) =
      fun t => (2 / r ^ 2) * (r ^ 8 * edp079DampedSpectralMode r t ^ 2) := by
    funext t
    dsimp [edp079DampedSpectralMode, edp079DampedSpectralVelocity]
    field_simp
  rw [heq, intervalIntegral.integral_const_mul,
    edp079DampedSpectralMode_weighted_integral r hr]
  field_simp

/-- The dissipation of the diagonal example is at most one. -/
theorem edp079DampedSpectralMode_dissipation_bound (r : ℝ) (hr : r ≠ 0) :
    (∫ t in (0 : ℝ)..1, 2 * r ^ 2 * edp079DampedSpectralVelocity r t ^ 2) ≤ 1 := by
  rw [edp079DampedSpectralMode_dissipation_integral r hr]
  have h := Real.exp_pos (-(2 * r ^ 2))
  linarith

/-- Energy and viscous dissipation bounds do not control the stronger
`λ² a²` integral in this diagonal damped model. -/
theorem edp079DampedSpectralMode_weighted_integral_unbounded :
    ∀ B : ℝ, ∃ r : ℝ, 0 < r ∧
      B < ∫ t in (0 : ℝ)..1, r ^ 8 * edp079DampedSpectralMode r t ^ 2 := by
  intro B
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * B)
  let r : ℝ := n + 1
  have hr1 : 1 ≤ r := by
    dsimp [r]
    have h : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hr : r ≠ 0 := by linarith
  have hexp : 2 ≤ Real.exp (2 * r ^ 2) := by
    have h := Real.add_one_le_exp (2 * r ^ 2)
    nlinarith [sq_nonneg (r - 1)]
  have hprod : Real.exp (2 * r ^ 2) * Real.exp (-(2 * r ^ 2)) = 1 := by
    rw [← Real.exp_add]
    simp
  have hhalf : Real.exp (-(2 * r ^ 2)) ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-(2 * r ^ 2))).le
    nlinarith
  have hmain : r ^ 2 / 4 ≤ r ^ 2 / 2 * (1 - Real.exp (-(2 * r ^ 2))) := by
    have h := mul_nonneg (sq_nonneg r)
      (show 0 ≤ 1 / 2 - Real.exp (-(2 * r ^ 2)) by linarith)
    nlinarith
  have hrn : 4 * B < r := by
    dsimp [r]
    linarith
  have hrsq : r ≤ r ^ 2 := by
    have h := mul_nonneg (show 0 ≤ r by linarith) (show 0 ≤ r - 1 by linarith)
    nlinarith
  refine ⟨r, by linarith, ?_⟩
  rw [edp079DampedSpectralMode_weighted_integral r hr]
  linarith

end EDP079

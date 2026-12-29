module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Tactic
public import MCDS.EDP079SpectralEigenGalerkin

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace EDP079

/-- Tonelli on the triangle `0 < s ≤ δ ≤ R`, with the nonnegative
kernel appearing after the substitution `t = δ²`. Both sides may be infinite. -/
theorem edp079_fractionH1_tonelli_triangle
    (R : ℝ) (F : ℝ → ENNReal) (hF : Measurable F) :
    (∫⁻ δ in (Set.Ioc (0 : ℝ) R), ∫⁻ s in (Set.Ioc (0 : ℝ) R),
      if s ≤ δ then ENNReal.ofReal (1 / (2 * δ ^ 4)) * F s else 0) =
    ∫⁻ s in (Set.Ioc (0 : ℝ) R), ∫⁻ δ in (Set.Ioc (0 : ℝ) R),
      if s ≤ δ then ENNReal.ofReal (1 / (2 * δ ^ 4)) * F s else 0 := by
  apply lintegral_lintegral_swap
  apply Measurable.aemeasurable
  have hcond : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
    measurableSet_le measurable_snd measurable_fst
  have hterm : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (1 / (2 * p.1 ^ 4)) * F p.2) := by
    fun_prop
  exact Measurable.ite hcond hterm measurable_const

/-- The `L²` projection is the best approximation among the Galerkin
fields, independently of the dimension. -/
theorem edp079_fractionH1_projection_error_le
    {L : ℝ} {N : ℕ} (hL : 0 < L)
    (basis : EDP079IntervalIndependentGalerkinFamily L N)
    (u : ℝ → ℝ) (hu : ContinuousOn u (Set.uIcc 0 L))
    (v : EDP079GalerkinCoefficients N) :
    (∫ x in (0 : ℝ)..L,
      (edp079GalerkinApproximation basis.toGalerkinFamily v x -
        edp079GalerkinL2Projection basis hL u x) ^ 2) ≤
      ∫ x in (0 : ℝ)..L,
        (edp079GalerkinApproximation basis.toGalerkinFamily v x - u x) ^ 2 := by
  let p := edp079GalerkinL2Projection basis hL u
  let d := edp079GalerkinL2ProjectionCoefficients basis hL u
  let q := edp079GalerkinApproximation basis.toGalerkinFamily v
  have hp : ContinuousOn p (Set.uIcc 0 L) :=
    edp079GalerkinApproximation_continuousOn basis d
  have hq : ContinuousOn q (Set.uIcc 0 L) :=
    edp079GalerkinApproximation_continuousOn basis v
  have hlin : (fun x => q x - p x) =
      edp079GalerkinApproximation basis.toGalerkinFamily (fun i => v i - d i) := by
    funext x
    simp only [q, p, edp079GalerkinL2Projection, d,
      edp079GalerkinApproximation, sub_mul, Finset.sum_sub_distrib]
  have horth : (∫ x in (0 : ℝ)..L, (u x - p x) * (q x - p x)) = 0 := by
    convert edp079GalerkinL2Projection_error_orthogonal_approximation
      basis hL u hu (fun i => v i - d i) using 1
    apply intervalIntegral.integral_congr
    intro x hx
    rw [← hlin]
  have he : IntervalIntegrable (fun x => (u x - p x) ^ 2) volume 0 L :=
    ((hu.sub hp).pow 2).intervalIntegrable
  have hqp : IntervalIntegrable (fun x => (q x - p x) ^ 2) volume 0 L :=
    ((hq.sub hp).pow 2).intervalIntegrable
  have hcross : IntervalIntegrable (fun x => (u x - p x) * (q x - p x))
      volume 0 L := ((hu.sub hp).mul (hq.sub hp)).intervalIntegrable
  have heq : (fun x => (q x - u x) ^ 2) = fun x =>
      (q x - p x) ^ 2 + (u x - p x) ^ 2 -
        2 * ((u x - p x) * (q x - p x)) := by
    funext x
    ring
  have hpyth : (∫ x in (0 : ℝ)..L, (q x - u x) ^ 2) =
      (∫ x in (0 : ℝ)..L, (q x - p x) ^ 2) +
        (∫ x in (0 : ℝ)..L, (u x - p x) ^ 2) := by
    rw [heq, intervalIntegral.integral_sub (hqp.add he) (hcross.const_mul 2),
      intervalIntegral.integral_add hqp he, intervalIntegral.integral_const_mul, horth]
    ring
  have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..L, (u x - p x) ^ 2 :=
    intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)
  change (∫ x in (0 : ℝ)..L, (q x - p x) ^ 2) ≤
    ∫ x in (0 : ℝ)..L, (q x - u x) ^ 2
  linarith

/-- The weak eigenvalue equation for a clamped, twice differentiable test.
The test need only have derivatives in the open interval. -/
theorem edp079_fractionH1_weak_eigenmode
    {L : ℝ} {N : ℕ} (hL : 0 < L)
    (basis : EDP079BiharmonicEigenGalerkinFamily L N)
    (u ux uxx : ℝ → ℝ)
    (hu : ContinuousOn u (Set.uIcc 0 L))
    (hux : ContinuousOn ux (Set.uIcc 0 L))
    (huxx : ContinuousOn uxx (Set.uIcc 0 L))
    (hu' : ∀ x ∈ Set.Ioo 0 L, HasDerivAt u (ux x) x)
    (hux' : ∀ x ∈ Set.Ioo 0 L, HasDerivAt ux (uxx x) x)
    (hu0 : u 0 = 0) (huL : u L = 0)
    (hux0 : ux 0 = 0) (huxL : ux L = 0) (i : Fin N) :
    (∫ x in (0 : ℝ)..L, uxx x * (basis.toGalerkinFamily.mode i).phixx x) =
      basis.eigenvalue i *
        ∫ x in (0 : ℝ)..L, u x * (basis.toGalerkinFamily.mode i).phi x := by
  have hxxx : ContinuousOn (basis.mode_xxx i) (Set.uIcc 0 L) := by
    intro x hx
    exact (basis.hasDerivAt_phixxx i x).continuousAt.continuousWithinAt
  have hxxxx : ContinuousOn (basis.mode_xxxx i) (Set.uIcc 0 L) := by
    have heq : basis.mode_xxxx i =
        fun x => basis.eigenvalue i * (basis.toGalerkinFamily.mode i).phi x := by
      funext x
      exact basis.biharmonic_eigen_eq i x
    rw [heq]
    exact ((basis.toGalerkinFamily.mode i).phi_continuousOn).const_mul _
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu hxxx
    (fun x hx => hu' x (by simpa [min_eq_left hL.le, max_eq_right hL.le] using hx))
    (fun x hx => basis.hasDerivAt_phixxx i x)
    hux.intervalIntegrable hxxxx.intervalIntegrable
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hux (basis.toGalerkinFamily.mode i).phixx_continuousOn
    (fun x hx => hux' x (by simpa [min_eq_left hL.le, max_eq_right hL.le] using hx))
    (fun x hx => basis.hasDerivAt_phixx i x)
    huxx.intervalIntegrable hxxx.intervalIntegrable
  rw [hu0, huL] at h1
  rw [hux0, huxL] at h2
  simp only [zero_mul, sub_self] at h1 h2
  have heq : (∫ x in (0 : ℝ)..L, u x * basis.mode_xxxx i x) =
      basis.eigenvalue i *
        ∫ x in (0 : ℝ)..L, u x * (basis.toGalerkinFamily.mode i).phi x := by
    calc
      _ = ∫ x in (0 : ℝ)..L, basis.eigenvalue i *
          (u x * (basis.toGalerkinFamily.mode i).phi x) := by
            apply intervalIntegral.integral_congr
            intro x hx
            dsimp only
            rw [basis.biharmonic_eigen_eq]
            simp only [EDP079IntervalIndependentGalerkinFamily_mode]
            ring
      _ = _ := intervalIntegral.integral_const_mul _ _
  linarith

/-- The `L²` projection onto the clamped eigenmodes is contractive in the
bending energy for a clamped, twice differentiable test. -/
theorem edp079_fractionH1_projection_bending_le
    {L : ℝ} {N : ℕ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (u ux uxx : ℝ → ℝ)
    (hu : ContinuousOn u (Set.uIcc 0 L))
    (hux : ContinuousOn ux (Set.uIcc 0 L))
    (huxx : ContinuousOn uxx (Set.uIcc 0 L))
    (hu' : ∀ x ∈ Set.Ioo 0 L, HasDerivAt u (ux x) x)
    (hux' : ∀ x ∈ Set.Ioo 0 L, HasDerivAt ux (uxx x) x)
    (hu0 : u 0 = 0) (huL : u L = 0)
    (hux0 : ux 0 = 0) (huxL : ux L = 0) :
    (∫ x in (0 : ℝ)..L,
      (edp079GalerkinApproximationXX (family.finite N).toGalerkinFamily
        (edp079GalerkinL2ProjectionCoefficients
          (family.finite N).toEDP079IntervalIndependentGalerkinFamily hL u) x) ^ 2) ≤
      ∫ x in (0 : ℝ)..L, (uxx x) ^ 2 := by
  let basis := (family.finite N).toEDP079IntervalIndependentGalerkinFamily
  let d := edp079GalerkinL2ProjectionCoefficients basis hL u
  let pxx := edp079GalerkinApproximationXX basis.toGalerkinFamily d
  have hpxx : ContinuousOn pxx (Set.uIcc 0 L) :=
    edp079GalerkinApproximationXX_continuousOn basis d
  have hcoeff : ∀ i : Fin N, d i =
      ∫ x in (0 : ℝ)..L, u x * (basis.toGalerkinFamily.mode i).phi x := by
    intro i
    have h1 := edp079GalerkinL2Projection_mode_integral basis hL u i
    have h2 := edp079GalerkinInertialModeTerm_integral basis 1 d i
    simp only [basis, one_mul, (family.finite N).mass_orthonormal, Matrix.one_mulVec] at h2
    change (∫ x in (0 : ℝ)..L,
      edp079GalerkinApproximation basis.toGalerkinFamily d x *
        (basis.toGalerkinFamily.mode i).phi x) = _ at h1
    exact h2.symm.trans h1
  have hmode : ∀ i : Fin N,
      (∫ x in (0 : ℝ)..L, uxx x * (basis.toGalerkinFamily.mode i).phixx x) =
      ∫ x in (0 : ℝ)..L, pxx x * (basis.toGalerkinFamily.mode i).phixx x := by
    intro i
    have hweak := edp079_fractionH1_weak_eigenmode hL (family.finite N)
      u ux uxx hu hux huxx hu' hux' hu0 huL hux0 huxL i
    have hbend := edp079SpectralEigen_bending_mode family d i
    change (∫ x in (0 : ℝ)..L,
      pxx x * (basis.toGalerkinFamily.mode i).phixx x) =
      family.eigenvalue i.val * d i at hbend
    rw [hbend, hcoeff, ← family.finite_eigenvalue]
    exact hweak
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      IntervalIntegrable (fun x => d i * ((uxx x - pxx x) *
        (basis.toGalerkinFamily.mode i).phixx x)) volume 0 L := by
    intro i hi
    exact (((huxx.sub hpxx).mul
      (basis.toGalerkinFamily.mode i).phixx_continuousOn).const_mul _).intervalIntegrable
  have heq : (fun x => (uxx x - pxx x) * pxx x) =
      fun x => ∑ i : Fin N, d i * ((uxx x - pxx x) *
        (basis.toGalerkinFamily.mode i).phixx x) := by
    funext x
    simp only [pxx, edp079GalerkinApproximationXX, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have horth : (∫ x in (0 : ℝ)..L, (uxx x - pxx x) * pxx x) = 0 := by
    rw [heq, intervalIntegral.integral_finsetSum hterm]
    apply Finset.sum_eq_zero
    intro i hi
    rw [intervalIntegral.integral_const_mul]
    have hleft : IntervalIntegrable
        (fun x => uxx x * (basis.toGalerkinFamily.mode i).phixx x) volume 0 L :=
      (huxx.mul (basis.toGalerkinFamily.mode i).phixx_continuousOn).intervalIntegrable
    have hright : IntervalIntegrable
        (fun x => pxx x * (basis.toGalerkinFamily.mode i).phixx x) volume 0 L :=
      (hpxx.mul (basis.toGalerkinFamily.mode i).phixx_continuousOn).intervalIntegrable
    have hsub : (fun x => (uxx x - pxx x) *
        (basis.toGalerkinFamily.mode i).phixx x) = fun x =>
        uxx x * (basis.toGalerkinFamily.mode i).phixx x -
          pxx x * (basis.toGalerkinFamily.mode i).phixx x := by
      funext x
      ring
    rw [hsub, intervalIntegral.integral_sub hleft hright, hmode i]
    ring
  have he : IntervalIntegrable (fun x => (uxx x - pxx x) ^ 2) volume 0 L :=
    ((huxx.sub hpxx).pow 2).intervalIntegrable
  have hp : IntervalIntegrable (fun x => pxx x ^ 2) volume 0 L :=
    (hpxx.pow 2).intervalIntegrable
  have hc : IntervalIntegrable (fun x => (uxx x - pxx x) * pxx x)
      volume 0 L := ((huxx.sub hpxx).mul hpxx).intervalIntegrable
  have hsquare : (fun x => uxx x ^ 2) = fun x =>
      (uxx x - pxx x) ^ 2 + pxx x ^ 2 + 2 * ((uxx x - pxx x) * pxx x) := by
    funext x
    ring
  have hpyth : (∫ x in (0 : ℝ)..L, uxx x ^ 2) =
      (∫ x in (0 : ℝ)..L, (uxx x - pxx x) ^ 2) +
        (∫ x in (0 : ℝ)..L, pxx x ^ 2) := by
    rw [hsquare, intervalIntegral.integral_add (he.add hp) (hc.const_mul 2),
      intervalIntegral.integral_add he hp, intervalIntegral.integral_const_mul, horth]
    ring
  have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..L, (uxx x - pxx x) ^ 2 :=
    intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)
  change (∫ x in (0 : ℝ)..L, pxx x ^ 2) ≤ ∫ x in (0 : ℝ)..L, uxx x ^ 2
  linarith

/-- Projecting a clamped test onto the eigenfamily does not increase either
part of its quadratic `K`-functional relative to a Galerkin field. -/
theorem edp079_fractionH1_projection_K_le
    {L : ℝ} {N : ℕ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (u ux uxx : ℝ → ℝ)
    (hu : ContinuousOn u (Set.uIcc 0 L))
    (hux : ContinuousOn ux (Set.uIcc 0 L))
    (huxx : ContinuousOn uxx (Set.uIcc 0 L))
    (hu' : ∀ x ∈ Set.Ioo 0 L, HasDerivAt u (ux x) x)
    (hux' : ∀ x ∈ Set.Ioo 0 L, HasDerivAt ux (uxx x) x)
    (hu0 : u 0 = 0) (huL : u L = 0)
    (hux0 : ux 0 = 0) (huxL : ux L = 0)
    (v : EDP079GalerkinCoefficients N) (t : ℝ) :
    (∫ x in (0 : ℝ)..L,
      (edp079GalerkinApproximation (family.finite N).toGalerkinFamily v x -
        edp079GalerkinL2Projection
          (family.finite N).toEDP079IntervalIndependentGalerkinFamily hL u x) ^ 2) +
      t ^ 2 * (∫ x in (0 : ℝ)..L,
        (edp079GalerkinApproximationXX (family.finite N).toGalerkinFamily
          (edp079GalerkinL2ProjectionCoefficients
            (family.finite N).toEDP079IntervalIndependentGalerkinFamily hL u) x) ^ 2) ≤
    (∫ x in (0 : ℝ)..L,
      (edp079GalerkinApproximation (family.finite N).toGalerkinFamily v x - u x) ^ 2) +
      t ^ 2 * ∫ x in (0 : ℝ)..L, (uxx x) ^ 2 := by
  have hmass := edp079_fractionH1_projection_error_le hL
    (family.finite N).toEDP079IntervalIndependentGalerkinFamily u hu v
  have hbend := edp079_fractionH1_projection_bending_le (N := N) hL family u ux uxx
    hu hux huxx hu' hux' hu0 huL hux0 huxL
  exact add_le_add hmass (mul_le_mul_of_nonneg_left hbend (sq_nonneg t))

/-- The unique coefficientwise minimizer of the finite quadratic K-functional. -/
noncomputable def edp079FractionH1KMinimizer
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (a : EDP079GalerkinCoefficients N) (t : ℝ) :
    EDP079GalerkinCoefficients N :=
  fun i => a i / (1 + t ^ 2 * family.eigenvalue i.val)

theorem edp079FractionH1K_scalar_identity (a z q : ℝ) (hq : 0 ≤ q) :
    (a - z) ^ 2 + q * z ^ 2 =
      (q / (1 + q)) * a ^ 2 + (1 + q) * (z - a / (1 + q)) ^ 2 := by
  have hd : 1 + q ≠ 0 := by linarith
  field_simp
  ring

/-- Completing the square gives the exact finite-dimensional K-functional. -/
theorem edp079FractionH1K_modal_identity
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (a z : EDP079GalerkinCoefficients N) (t : ℝ) :
    (∑ i : Fin N, ((a i - z i) ^ 2 + t ^ 2 * family.eigenvalue i.val * z i ^ 2)) =
      (∑ i : Fin N, (t ^ 2 * family.eigenvalue i.val /
        (1 + t ^ 2 * family.eigenvalue i.val)) * a i ^ 2) +
      ∑ i : Fin N, (1 + t ^ 2 * family.eigenvalue i.val) *
        (z i - edp079FractionH1KMinimizer family a t i) ^ 2 := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  dsimp [edp079FractionH1KMinimizer]
  exact edp079FractionH1K_scalar_identity _ _ _ (mul_nonneg (sq_nonneg t)
    (family.eigenvalue_pos i.val).le)

theorem edp079FractionH1K_modal_le
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (a z : EDP079GalerkinCoefficients N) (t : ℝ) :
    (∑ i : Fin N, (t ^ 2 * family.eigenvalue i.val /
      (1 + t ^ 2 * family.eigenvalue i.val)) * a i ^ 2) ≤
      ∑ i : Fin N, ((a i - z i) ^ 2 + t ^ 2 * family.eigenvalue i.val * z i ^ 2) := by
  rw [edp079FractionH1K_modal_identity]
  have hn : 0 ≤ ∑ i : Fin N, (1 + t ^ 2 * family.eigenvalue i.val) *
      (z i - edp079FractionH1KMinimizer family a t i) ^ 2 := by
    apply Finset.sum_nonneg
    intro i hi
    have he := (family.eigenvalue_pos i.val).le
    positivity
  linarith

theorem edp079FractionH1K_modal_minimum
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (a : EDP079GalerkinCoefficients N) (t : ℝ) :
    (∑ i : Fin N, ((a i - edp079FractionH1KMinimizer family a t i) ^ 2 +
      t ^ 2 * family.eigenvalue i.val * (edp079FractionH1KMinimizer family a t i) ^ 2)) =
      ∑ i : Fin N, (t ^ 2 * family.eigenvalue i.val /
        (1 + t ^ 2 * family.eigenvalue i.val)) * a i ^ 2 := by
  rw [edp079FractionH1K_modal_identity]
  simp

/-- The modal completion of squares equals the physical mass and bending cost. -/
theorem edp079FractionH1K_physical_identity
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (a z : EDP079GalerkinCoefficients N) (t : ℝ) :
    (∫ x in (0 : ℝ)..L,
      (edp079GalerkinApproximation (family.finite N).toGalerkinFamily a x -
       edp079GalerkinApproximation (family.finite N).toGalerkinFamily z x) ^ 2) +
      t ^ 2 * (∫ x in (0 : ℝ)..L,
        (edp079GalerkinApproximationXX (family.finite N).toGalerkinFamily z x) ^ 2) =
    (∑ i : Fin N, (t ^ 2 * family.eigenvalue i.val /
      (1 + t ^ 2 * family.eigenvalue i.val)) * a i ^ 2) +
      ∑ i : Fin N, (1 + t ^ 2 * family.eigenvalue i.val) *
        (z i - edp079FractionH1KMinimizer family a t i) ^ 2 := by
  have hlin : (fun x => edp079GalerkinApproximation (family.finite N).toGalerkinFamily a x -
      edp079GalerkinApproximation (family.finite N).toGalerkinFamily z x) =
      edp079GalerkinApproximation (family.finite N).toGalerkinFamily (fun i => a i - z i) := by
    funext x
    simp [edp079GalerkinApproximation, sub_mul, Finset.sum_sub_distrib]
  have hmass : edp079GalerkinMassQuadraticForm (family.finite N).toGalerkinFamily
      (fun i => a i - z i) = ∑ i : Fin N, (a i - z i) ^ 2 := by
    unfold edp079GalerkinMassQuadraticForm
    rw [(family.finite N).mass_orthonormal]
    simp [Matrix.one_apply, mul_ite, ite_mul, pow_two]
  have hsquare : (fun x =>
      (edp079GalerkinApproximation (family.finite N).toGalerkinFamily a x -
       edp079GalerkinApproximation (family.finite N).toGalerkinFamily z x) ^ 2) =
      fun x => (edp079GalerkinApproximation (family.finite N).toGalerkinFamily
        (fun i => a i - z i) x) ^ 2 := by
    funext x
    exact congrArg (fun r : ℝ => r ^ 2) (congrFun hlin x)
  rw [hsquare, edp079GalerkinApproximation_integral_sq_eq_massQuadraticForm, hmass,
    edp079SpectralEigen_curvature_energy, Finset.mul_sum, ← Finset.sum_add_distrib]
  simpa only [mul_assoc] using edp079FractionH1K_modal_identity family a z t

/-- Every regular clamped test bounds the exact spectral K-functional. -/
theorem edp079FractionH1K_clamped_test_lower
    {L : ℝ} {N : ℕ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (u ux uxx : ℝ → ℝ)
    (hu : ContinuousOn u (Set.uIcc 0 L))
    (hux : ContinuousOn ux (Set.uIcc 0 L))
    (huxx : ContinuousOn uxx (Set.uIcc 0 L))
    (hu' : ∀ x ∈ Set.Ioo 0 L, HasDerivAt u (ux x) x)
    (hux' : ∀ x ∈ Set.Ioo 0 L, HasDerivAt ux (uxx x) x)
    (hu0 : u 0 = 0) (huL : u L = 0)
    (hux0 : ux 0 = 0) (huxL : ux L = 0)
    (a : EDP079GalerkinCoefficients N) (t : ℝ) :
    (∑ i : Fin N, (t ^ 2 * family.eigenvalue i.val /
      (1 + t ^ 2 * family.eigenvalue i.val)) * a i ^ 2) ≤
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinApproximation (family.finite N).toGalerkinFamily a x - u x) ^ 2) +
      t ^ 2 * ∫ x in (0 : ℝ)..L, (uxx x) ^ 2 := by
  let d := edp079GalerkinL2ProjectionCoefficients
    (family.finite N).toEDP079IntervalIndependentGalerkinFamily hL u
  have hp := edp079_fractionH1_projection_K_le hL family u ux uxx hu hux huxx
    hu' hux' hu0 huL hux0 huxL a t
  change (∫ x in (0 : ℝ)..L,
      (edp079GalerkinApproximation (family.finite N).toGalerkinFamily a x -
       edp079GalerkinApproximation (family.finite N).toGalerkinFamily d x) ^ 2) +
      t ^ 2 * (∫ x in (0 : ℝ)..L,
        (edp079GalerkinApproximationXX (family.finite N).toGalerkinFamily d x) ^ 2) ≤ _ at hp
  rw [edp079FractionH1K_physical_identity] at hp
  have hn : 0 ≤ ∑ i : Fin N, (1 + t ^ 2 * family.eigenvalue i.val) *
      (d i - edp079FractionH1KMinimizer family a t i) ^ 2 := by
    apply Finset.sum_nonneg
    intro i hi
    have he := (family.eigenvalue_pos i.val).le
    positivity
  linarith

/-- The K-functional kernel integrates to the half-spectral weight. -/
theorem edp079FractionH1K_kernel_integral (ell : ℝ) (hell : 0 < ell) :
    (∫ t in Set.Ioi (0 : ℝ), ell / (1 + t ^ 2 * ell)) =
      (Real.pi / 2) * Real.sqrt ell := by
  have hr : 0 < Real.sqrt ell := Real.sqrt_pos.2 hell
  have hsq : (Real.sqrt ell) ^ 2 = ell := Real.sq_sqrt hell.le
  have hscale := integral_comp_mul_left_Ioi
    (fun x : ℝ => (1 + x ^ 2)⁻¹) 0 hr
  simp only [mul_zero, smul_eq_mul, integral_Ioi_inv_one_add_sq,
    Real.arctan_zero, sub_zero] at hscale
  have heq : (fun t : ℝ => ell / (1 + t ^ 2 * ell)) =
      fun t => ell * (1 + (Real.sqrt ell * t) ^ 2)⁻¹ := by
    funext t
    rw [mul_pow, hsq]
    ring
  rw [heq, integral_const_mul, hscale]
  field_simp
  nlinarith

theorem edp079FractionH1K_kernel_integrable (ell a : ℝ) (hell : 0 < ell) :
    IntegrableOn (fun t : ℝ => ell / (1 + t ^ 2 * ell) * a ^ 2) (Set.Ioi 0) := by
  have hr : 0 < Real.sqrt ell := Real.sqrt_pos.2 hell
  have hsq : (Real.sqrt ell) ^ 2 = ell := Real.sq_sqrt hell.le
  have hi : IntegrableOn (fun t : ℝ => (1 + (Real.sqrt ell * t) ^ 2)⁻¹) (Set.Ioi 0) :=
    (integrable_inv_one_add_mul_sq (ne_of_gt hr)).integrableOn
  have hi := hi.const_mul ell
  have hi := hi.mul_const (a ^ 2)
  have heq : (fun t : ℝ => ell / (1 + t ^ 2 * ell) * a ^ 2) =
      fun t => ell * (1 + (Real.sqrt ell * t) ^ 2)⁻¹ * a ^ 2 := by
    funext t
    rw [mul_pow, hsq]
    ring
  rw [heq]
  exact hi

/-- Integrating the finite K-functional against `dt / t²` yields exactly
`π/2` times the quarter-domain energy, with no dimension-dependent constant. -/
theorem edp079FractionH1K_integrated_spectral_energy
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (a : EDP079GalerkinCoefficients N) :
    (∫ t in Set.Ioi (0 : ℝ), ∑ i : Fin N,
      family.eigenvalue i.val / (1 + t ^ 2 * family.eigenvalue i.val) * a i ^ 2) =
      (Real.pi / 2) * ∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) * a i ^ 2 := by
  rw [integral_finsetSum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [integral_mul_const, edp079FractionH1K_kernel_integral
      _ (family.eigenvalue_pos i.val)]
    ring
  · intro i hi
    exact edp079FractionH1K_kernel_integrable _ _ (family.eigenvalue_pos i.val)

theorem edp079FractionH1K_weight_cancel (ell a t : ℝ) (ht : t ≠ 0) :
    (t ^ 2)⁻¹ * ((t ^ 2 * ell / (1 + t ^ 2 * ell)) * a ^ 2) =
      ell / (1 + t ^ 2 * ell) * a ^ 2 := by
  field_simp

/-- Exact `dt / t²` representation of the finite spectral K-functional. -/
theorem edp079FractionH1K_weighted_integral
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (a : EDP079GalerkinCoefficients N) :
    (∫ t in Set.Ioi (0 : ℝ), (t ^ 2)⁻¹ * ∑ i : Fin N,
      (t ^ 2 * family.eigenvalue i.val /
        (1 + t ^ 2 * family.eigenvalue i.val)) * a i ^ 2) =
      (Real.pi / 2) * ∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) * a i ^ 2 := by
  have heq : (∫ t in Set.Ioi (0 : ℝ), (t ^ 2)⁻¹ * ∑ i : Fin N,
      (t ^ 2 * family.eigenvalue i.val /
        (1 + t ^ 2 * family.eigenvalue i.val)) * a i ^ 2) =
    ∫ t in Set.Ioi (0 : ℝ), ∑ i : Fin N,
      family.eigenvalue i.val / (1 + t ^ 2 * family.eigenvalue i.val) * a i ^ 2 := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    exact edp079FractionH1K_weight_cancel _ _ _ (ne_of_gt ht)
  rw [heq]
  exact edp079FractionH1K_integrated_spectral_energy family a

/-- An integrable upper bound for the weighted K-cost controls the
quarter-spectral energy. Constructing such a bound is a separate premise. -/
theorem edp079FractionH1K_energy_le_integrable_cost
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (a : EDP079GalerkinCoefficients N) (g : ℝ → ℝ)
    (hg : IntegrableOn g (Set.Ioi 0))
    (hcost : ∀ t ∈ Set.Ioi (0 : ℝ),
      (∑ i : Fin N, (t ^ 2 * family.eigenvalue i.val /
        (1 + t ^ 2 * family.eigenvalue i.val)) * a i ^ 2) ≤ t ^ 2 * g t) :
    (∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) * a i ^ 2) ≤
      (2 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), g t := by
  have hs : IntegrableOn (fun t : ℝ => ∑ i : Fin N,
      family.eigenvalue i.val / (1 + t ^ 2 * family.eigenvalue i.val) * a i ^ 2)
      (Set.Ioi 0) := by
    apply integrable_finsetSum
    intro i hi
    exact edp079FractionH1K_kernel_integrable _ _ (family.eigenvalue_pos i.val)
  have hp : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
      (∑ i : Fin N, family.eigenvalue i.val /
        (1 + t ^ 2 * family.eigenvalue i.val) * a i ^ 2) ≤ g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htne : t ≠ 0 := ne_of_gt ht
    have h := mul_le_mul_of_nonneg_left (hcost t ht) (inv_nonneg.mpr (sq_nonneg t))
    rw [Finset.mul_sum] at h
    simp only [edp079FractionH1K_weight_cancel _ _ _ htne] at h
    have hid : (t ^ 2)⁻¹ * (t ^ 2 * g t) = g t := by
      field_simp
    rw [hid] at h
    exact h
  have h := integral_mono_ae hs hg hp
  rw [edp079FractionH1K_integrated_spectral_energy] at h
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [show 2 / Real.pi * (∫ t in Set.Ioi (0 : ℝ), g t) =
    (2 * ∫ t in Set.Ioi (0 : ℝ), g t) / Real.pi by ring]
  apply (le_div_iff₀ hpi).2
  nlinarith

/-- A nonzero integer cosine frequency has zero mean on the interval. -/
theorem edp079FractionH1_cos_integer_integral
    (L : ℝ) (hL : 0 < L) (n : ℤ) (hn : n ≠ 0) :
    (∫ x in (0 : ℝ)..L, Real.cos (((n : ℝ) * Real.pi / L) * x)) = 0 := by
  have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hc : ((n : ℝ) * Real.pi / L) ≠ 0 :=
    div_ne_zero (mul_ne_zero hnreal Real.pi_ne_zero) (ne_of_gt hL)
  rw [intervalIntegral.integral_comp_mul_left _ hc, integral_cos]
  have hend : ((n : ℝ) * Real.pi / L) * L = (n : ℝ) * Real.pi := by
    field_simp
  simp [hend, Real.sin_int_mul_pi]

theorem edp079FractionH1_sin_orthogonal
    (L : ℝ) (hL : 0 < L) (m n : ℕ) (hmn : m ≠ n) :
    (∫ x in (0 : ℝ)..L,
      Real.sin ((((m + 1 : ℕ) : ℝ) * Real.pi / L) * x) *
      Real.sin ((((n + 1 : ℕ) : ℝ) * Real.pi / L) * x)) = 0 := by
  let a : ℝ := ((m + 1 : ℕ) : ℝ) * Real.pi / L
  let b : ℝ := ((n + 1 : ℕ) : ℝ) * Real.pi / L
  have hminus : ((m : ℤ) - (n : ℤ)) ≠ 0 := by omega
  have hplus : ((m : ℤ) + (n : ℤ) + 2) ≠ 0 := by omega
  have hfreq1 : a - b = (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * Real.pi / L := by
    dsimp [a, b]
    push_cast
    ring
  have hfreq2 : a + b = (((m : ℤ) + (n : ℤ) + 2 : ℤ) : ℝ) * Real.pi / L := by
    dsimp [a, b]
    push_cast
    ring
  have hprod : (fun x : ℝ => Real.sin (a * x) * Real.sin (b * x)) =
      fun x => (Real.cos ((a - b) * x) - Real.cos ((a + b) * x)) / 2 := by
    funext x
    have h1 := Real.cos_sub (a * x) (b * x)
    have h2 := Real.cos_add (a * x) (b * x)
    have hsub : (a - b) * x = a * x - b * x := by ring
    have hadd : (a + b) * x = a * x + b * x := by ring
    rw [hsub, hadd, h1, h2]
    ring
  change (∫ x in (0 : ℝ)..L, Real.sin (a * x) * Real.sin (b * x)) = 0
  rw [hprod, intervalIntegral.integral_div, intervalIntegral.integral_sub]
  · rw [hfreq1, hfreq2, edp079FractionH1_cos_integer_integral L hL _ hminus,
      edp079FractionH1_cos_integer_integral L hL _ hplus]
    norm_num
  · have hc : Continuous (fun x : ℝ => Real.cos ((a - b) * x)) := by fun_prop
    exact hc.intervalIntegrable _ _
  · have hc : Continuous (fun x : ℝ => Real.cos ((a + b) * x)) := by fun_prop
    exact hc.intervalIntegrable _ _

theorem edp079FractionH1_sin_norm (L : ℝ) (hL : 0 < L) (m : ℕ) :
    (∫ x in (0 : ℝ)..L,
      Real.sin ((((m + 1 : ℕ) : ℝ) * Real.pi / L) * x) ^ 2) = L / 2 := by
  let k : ℝ := ((m + 1 : ℕ) : ℝ) * Real.pi / L
  have hk : k ≠ 0 := by
    dsimp [k]
    positivity
  have hend : k * L = ((m + 1 : ℕ) : ℝ) * Real.pi := by
    dsimp [k]
    field_simp
  change (∫ x in (0 : ℝ)..L, Real.sin (k * x) ^ 2) = L / 2
  rw [intervalIntegral.integral_comp_mul_left (fun x : ℝ => Real.sin x ^ 2) hk,
    integral_sin_sq]
  simp only [hend, mul_zero, Real.sin_zero, Real.cos_zero, zero_mul,
    sub_zero, Real.sin_nat_mul_pi, smul_eq_mul]
  dsimp [k]
  field_simp
  ring

/-- The `m`th normalized Dirichlet sine mode, indexed from zero. -/
noncomputable def edp079FractionH1Sine (L : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 / L) * Real.sin ((((m + 1 : ℕ) : ℝ) * Real.pi / L) * x)

/-- The normalized sine family is orthonormal; completeness is separate. -/
theorem edp079FractionH1_sine_orthonormal
    (L : ℝ) (hL : 0 < L) (m n : ℕ) :
    (∫ x in (0 : ℝ)..L, edp079FractionH1Sine L m x * edp079FractionH1Sine L n x) =
      if m = n then 1 else 0 := by
  have hs : (Real.sqrt (2 / L)) ^ 2 = 2 / L := Real.sq_sqrt (by positivity)
  have heq : (fun x : ℝ => edp079FractionH1Sine L m x * edp079FractionH1Sine L n x) =
      fun x => (2 / L) *
        (Real.sin ((((m + 1 : ℕ) : ℝ) * Real.pi / L) * x) *
         Real.sin ((((n + 1 : ℕ) : ℝ) * Real.pi / L) * x)) := by
    funext x
    dsimp [edp079FractionH1Sine]
    calc
      _ = (Real.sqrt (2 / L)) ^ 2 *
        (Real.sin ((((m + 1 : ℕ) : ℝ) * Real.pi / L) * x) *
         Real.sin ((((n + 1 : ℕ) : ℝ) * Real.pi / L) * x)) := by ring
      _ = _ := by rw [hs]
  rw [heq, intervalIntegral.integral_const_mul]
  by_cases h : m = n
  · subst n
    simp only [↓reduceIte, ← pow_two, edp079FractionH1_sin_norm L hL]
    field_simp
  · rw [ite_eq_right h, edp079FractionH1_sin_orthogonal L hL m n h]
    ring

/-- Integration by parts identifies the cosine coefficients of `uₓ` with
the frequency-weighted sine coefficients of a Dirichlet function. -/
theorem edp079FractionH1_sine_derivative_coefficient
    (L : ℝ) (hL : 0 < L) (m : ℕ)
    (u ux : ℝ → ℝ)
    (hu : ContinuousOn u (Set.uIcc 0 L))
    (hux : ContinuousOn ux (Set.uIcc 0 L))
    (hu' : ∀ x ∈ Set.Ioo 0 L, HasDerivAt u (ux x) x)
    (hu0 : u 0 = 0) (huL : u L = 0) :
    (∫ x in (0 : ℝ)..L, ux x *
      Real.cos ((((m + 1 : ℕ) : ℝ) * Real.pi / L) * x)) =
      (((m + 1 : ℕ) : ℝ) * Real.pi / L) *
        ∫ x in (0 : ℝ)..L, u x *
          Real.sin ((((m + 1 : ℕ) : ℝ) * Real.pi / L) * x) := by
  let k : ℝ := ((m + 1 : ℕ) : ℝ) * Real.pi / L
  have hc : ContinuousOn (fun x : ℝ => Real.cos (k * x)) (Set.uIcc 0 L) :=
    (show Continuous (fun x : ℝ => Real.cos (k * x)) by fun_prop).continuousOn
  have hd : ContinuousOn (fun x : ℝ => -k * Real.sin (k * x)) (Set.uIcc 0 L) :=
    (show Continuous (fun x : ℝ => -k * Real.sin (k * x)) by fun_prop).continuousOn
  have hderiv : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Real.cos (k * x))
      (-k * Real.sin (k * x)) x := by
    intro x
    convert ((hasDerivAt_id x).const_mul k).cos using 1
    · rfl
    · simp only [id_eq, mul_one]
      ring
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu hc
    (fun x hx => hu' x (by simpa [min_eq_left hL.le, max_eq_right hL.le] using hx))
    (fun x hx => hderiv x) hux.intervalIntegrable hd.intervalIntegrable
  rw [hu0, huL] at h
  simp only [zero_mul, sub_self] at h
  have heq : (∫ x in (0 : ℝ)..L, u x * (-k * Real.sin (k * x))) =
      -k * ∫ x in (0 : ℝ)..L, u x * Real.sin (k * x) := by
    calc
      _ = ∫ x in (0 : ℝ)..L, (-k) * (u x * Real.sin (k * x)) := by
        apply intervalIntegral.integral_congr
        intro x hx
        ring
      _ = _ := intervalIntegral.integral_const_mul _ _
  change (∫ x in (0 : ℝ)..L, ux x * Real.cos (k * x)) =
    k * ∫ x in (0 : ℝ)..L, u x * Real.sin (k * x)
  rw [heq] at h
  linarith

/-- Finite linear combination of interval modes. -/
noncomputable def edp079FractionH1Truncation
    (e : ℕ → ℝ → ℝ) (M : ℕ) (b : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range M, b m * e m x

theorem edp079FractionH1_truncation_mode
    (L : ℝ) (e : ℕ → ℝ → ℝ) (he : ∀ m, Continuous (e m))
    (hortho : ∀ m n, (∫ x in (0 : ℝ)..L, e m x * e n x) = if m = n then 1 else 0)
    (M : ℕ) (b : ℕ → ℝ) (n : ℕ) :
    (∫ x in (0 : ℝ)..L, edp079FractionH1Truncation e M b x * e n x) =
      if n < M then b n else 0 := by
  have hterm : ∀ m ∈ Finset.range M, IntervalIntegrable
      (fun x => b m * (e m x * e n x)) volume 0 L := by
    intro m hm
    exact (((he m).mul (he n)).const_mul _).intervalIntegrable _ _
  have heq : (fun x => edp079FractionH1Truncation e M b x * e n x) =
      fun x => ∑ m ∈ Finset.range M, b m * (e m x * e n x) := by
    funext x
    simp only [edp079FractionH1Truncation, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m hm
    ring
  rw [heq, intervalIntegral.integral_finsetSum hterm]
  simp only [intervalIntegral.integral_const_mul, hortho]
  simp

theorem edp079FractionH1_truncation_sq
    (L : ℝ) (e : ℕ → ℝ → ℝ) (he : ∀ m, Continuous (e m))
    (hortho : ∀ m n, (∫ x in (0 : ℝ)..L, e m x * e n x) = if m = n then 1 else 0)
    (M : ℕ) (b : ℕ → ℝ) :
    (∫ x in (0 : ℝ)..L, (edp079FractionH1Truncation e M b x) ^ 2) =
      ∑ m ∈ Finset.range M, b m ^ 2 := by
  have hc : Continuous (edp079FractionH1Truncation e M b) := by
    unfold edp079FractionH1Truncation
    exact continuous_finsetSum _ (fun m hm => (he m).const_mul _)
  have hterm : ∀ m ∈ Finset.range M, IntervalIntegrable
      (fun x => b m * (edp079FractionH1Truncation e M b x * e m x)) volume 0 L := by
    intro m hm
    exact ((hc.mul (he m)).const_mul _).intervalIntegrable _ _
  have heq : (fun x => (edp079FractionH1Truncation e M b x) ^ 2) =
      fun x => ∑ m ∈ Finset.range M,
        b m * (edp079FractionH1Truncation e M b x * e m x) := by
    funext x
    conv_lhs => rw [pow_two]
    nth_rw 1 [edp079FractionH1Truncation]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m hm
    ring
  rw [heq, intervalIntegral.integral_finsetSum hterm]
  apply Finset.sum_congr rfl
  intro m hm
  rw [intervalIntegral.integral_const_mul,
    edp079FractionH1_truncation_mode L e he hortho M b m,
    ite_eq_left (Finset.mem_range.mp hm)]
  ring

noncomputable def edp079FractionH1Coefficient
    (L : ℝ) (e : ℕ → ℝ → ℝ) (u : ℝ → ℝ) (m : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..L, u x * e m x

theorem edp079FractionH1_bessel_finite
    (L : ℝ) (hL : 0 < L) (e : ℕ → ℝ → ℝ) (he : ∀ m, Continuous (e m))
    (hortho : ∀ m n, (∫ x in (0 : ℝ)..L, e m x * e n x) = if m = n then 1 else 0)
    (u : ℝ → ℝ) (hu : ContinuousOn u (Set.uIcc 0 L)) (M : ℕ) :
    (∑ m ∈ Finset.range M, edp079FractionH1Coefficient L e u m ^ 2) ≤
      ∫ x in (0 : ℝ)..L, u x ^ 2 := by
  let b := edp079FractionH1Coefficient L e u
  let p := edp079FractionH1Truncation e M b
  have hp : Continuous p := by
    dsimp [p]
    unfold edp079FractionH1Truncation
    exact continuous_finsetSum _ (fun m hm => (he m).const_mul _)
  have hi : ∀ m ∈ Finset.range M, IntervalIntegrable
      (fun x => b m * (u x * e m x)) volume 0 L := by
    intro m hm
    exact ((hu.mul (he m).continuousOn).const_mul _).intervalIntegrable
  have heq : (fun x => u x * p x) = fun x =>
      ∑ m ∈ Finset.range M, b m * (u x * e m x) := by
    funext x
    simp only [p, edp079FractionH1Truncation, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    ring
  have hcross : (∫ x in (0 : ℝ)..L, u x * p x) =
      ∑ m ∈ Finset.range M, b m ^ 2 := by
    rw [heq, intervalIntegral.integral_finsetSum hi]
    apply Finset.sum_congr rfl
    intro m hm
    rw [intervalIntegral.integral_const_mul]
    change b m * b m = b m ^ 2
    ring
  have hp2 := edp079FractionH1_truncation_sq L e he hortho M b
  change (∫ x in (0 : ℝ)..L, p x ^ 2) = _ at hp2
  have hu2 : IntervalIntegrable (fun x => u x ^ 2) volume 0 L :=
    (hu.pow 2).intervalIntegrable
  have hp2i : IntervalIntegrable (fun x => p x ^ 2) volume 0 L :=
    (hp.continuousOn.pow 2).intervalIntegrable
  have hcrossi : IntervalIntegrable (fun x => u x * p x) volume 0 L :=
    (hu.mul hp.continuousOn).intervalIntegrable
  have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..L, (u x - p x) ^ 2 :=
    intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)
  have hsquare : (fun x => (u x - p x) ^ 2) =
      fun x => u x ^ 2 + p x ^ 2 - 2 * (u x * p x) := by
    funext x
    ring
  rw [hsquare, intervalIntegral.integral_sub (hu2.add hp2i) (hcrossi.const_mul 2),
    intervalIntegral.integral_add hu2 hp2i, intervalIntegral.integral_const_mul,
    hcross, hp2] at hnonneg
  change (∑ m ∈ Finset.range M, b m ^ 2) ≤ _
  linarith

theorem edp079FractionH1_bessel
    (L : ℝ) (hL : 0 < L) (e : ℕ → ℝ → ℝ) (he : ∀ m, Continuous (e m))
    (hortho : ∀ m n, (∫ x in (0 : ℝ)..L, e m x * e n x) = if m = n then 1 else 0)
    (u : ℝ → ℝ) (hu : ContinuousOn u (Set.uIcc 0 L)) :
    Summable (fun m => edp079FractionH1Coefficient L e u m ^ 2) ∧
      (∑' m, edp079FractionH1Coefficient L e u m ^ 2) ≤
        ∫ x in (0 : ℝ)..L, u x ^ 2 := by
  have hn : ∀ m : ℕ, 0 ≤ edp079FractionH1Coefficient L e u m ^ 2 :=
    fun _ => sq_nonneg _
  have hb : ∀ M : ℕ, ∑ m ∈ Finset.range M,
      edp079FractionH1Coefficient L e u m ^ 2 ≤
      ∫ x in (0 : ℝ)..L, u x ^ 2 :=
    edp079FractionH1_bessel_finite L hL e he hortho u hu
  exact ⟨summable_of_sum_range_le hn hb, Real.tsum_le_of_sum_range_le hn hb⟩

/-- A finite sine truncation, using zero-based coefficient indices. -/
noncomputable def edp079FractionH1SineTruncation
    (L : ℝ) (M : ℕ) (b : ℕ → ℝ) (x : ℝ) : ℝ :=
  edp079FractionH1Truncation (edp079FractionH1Sine L) M b x

theorem edp079FractionH1_sine_truncation_mode
    (L : ℝ) (hL : 0 < L) (M : ℕ) (b : ℕ → ℝ) (n : ℕ) :
    (∫ x in (0 : ℝ)..L,
      edp079FractionH1SineTruncation L M b x * edp079FractionH1Sine L n x) =
      if n < M then b n else 0 := by
  apply edp079FractionH1_truncation_mode L (edp079FractionH1Sine L)
  · intro m
    unfold edp079FractionH1Sine
    fun_prop
  · exact edp079FractionH1_sine_orthonormal L hL

/-- Parseval for a finite sine truncation, without asserting completeness. -/
theorem edp079FractionH1_sine_truncation_sq
    (L : ℝ) (hL : 0 < L) (M : ℕ) (b : ℕ → ℝ) :
    (∫ x in (0 : ℝ)..L, (edp079FractionH1SineTruncation L M b x) ^ 2) =
      ∑ m ∈ Finset.range M, b m ^ 2 := by
  apply edp079FractionH1_truncation_sq L (edp079FractionH1Sine L)
  · intro m
    unfold edp079FractionH1Sine
    fun_prop
  · exact edp079FractionH1_sine_orthonormal L hL

/-- Sine coefficient of an interval function. -/
noncomputable def edp079FractionH1SineCoefficient (L : ℝ) (u : ℝ → ℝ) (m : ℕ) : ℝ :=
  edp079FractionH1Coefficient L (edp079FractionH1Sine L) u m

theorem edp079FractionH1_sine_bessel_finite
    (L : ℝ) (hL : 0 < L) (u : ℝ → ℝ)
    (hu : ContinuousOn u (Set.uIcc 0 L)) (M : ℕ) :
    (∑ m ∈ Finset.range M, edp079FractionH1SineCoefficient L u m ^ 2) ≤
      ∫ x in (0 : ℝ)..L, u x ^ 2 := by
  apply edp079FractionH1_bessel_finite L hL (edp079FractionH1Sine L)
  · intro m
    unfold edp079FractionH1Sine
    fun_prop
  · exact edp079FractionH1_sine_orthonormal L hL
  · exact hu

/-- Bessel's inequality and square summability, without assuming completeness. -/
theorem edp079FractionH1_sine_bessel
    (L : ℝ) (hL : 0 < L) (u : ℝ → ℝ)
    (hu : ContinuousOn u (Set.uIcc 0 L)) :
    Summable (fun m => edp079FractionH1SineCoefficient L u m ^ 2) ∧
      (∑' m, edp079FractionH1SineCoefficient L u m ^ 2) ≤
        ∫ x in (0 : ℝ)..L, u x ^ 2 := by
  apply edp079FractionH1_bessel L hL (edp079FractionH1Sine L)
  · intro m
    unfold edp079FractionH1Sine
    fun_prop
  · exact edp079FractionH1_sine_orthonormal L hL
  · exact hu

theorem edp079FractionH1_cos_orthogonal
    (L : ℝ) (hL : 0 < L) (m n : ℕ) (hmn : m ≠ n) :
    (∫ x in (0 : ℝ)..L,
      Real.cos ((((m + 1 : ℕ) : ℝ) * Real.pi / L) * x) *
      Real.cos ((((n + 1 : ℕ) : ℝ) * Real.pi / L) * x)) = 0 := by
  let a : ℝ := ((m + 1 : ℕ) : ℝ) * Real.pi / L
  let b : ℝ := ((n + 1 : ℕ) : ℝ) * Real.pi / L
  have hminus : ((m : ℤ) - (n : ℤ)) ≠ 0 := by omega
  have hplus : ((m : ℤ) + (n : ℤ) + 2) ≠ 0 := by omega
  have hfreq1 : a - b = (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * Real.pi / L := by
    dsimp [a, b]
    push_cast
    ring
  have hfreq2 : a + b = (((m : ℤ) + (n : ℤ) + 2 : ℤ) : ℝ) * Real.pi / L := by
    dsimp [a, b]
    push_cast
    ring
  have hprod : (fun x : ℝ => Real.cos (a * x) * Real.cos (b * x)) =
      fun x => (Real.cos ((a - b) * x) + Real.cos ((a + b) * x)) / 2 := by
    funext x
    have h1 := Real.cos_sub (a * x) (b * x)
    have h2 := Real.cos_add (a * x) (b * x)
    have hsub : (a - b) * x = a * x - b * x := by ring
    have hadd : (a + b) * x = a * x + b * x := by ring
    rw [hsub, hadd, h1, h2]
    ring
  change (∫ x in (0 : ℝ)..L, Real.cos (a * x) * Real.cos (b * x)) = 0
  rw [hprod, intervalIntegral.integral_div, intervalIntegral.integral_add]
  · rw [hfreq1, hfreq2, edp079FractionH1_cos_integer_integral L hL _ hminus,
      edp079FractionH1_cos_integer_integral L hL _ hplus]
    norm_num
  · have hc : Continuous (fun x : ℝ => Real.cos ((a - b) * x)) := by fun_prop
    exact hc.intervalIntegrable _ _
  · have hc : Continuous (fun x : ℝ => Real.cos ((a + b) * x)) := by fun_prop
    exact hc.intervalIntegrable _ _

theorem edp079FractionH1_cos_norm (L : ℝ) (hL : 0 < L) (m : ℕ) :
    (∫ x in (0 : ℝ)..L,
      Real.cos ((((m + 1 : ℕ) : ℝ) * Real.pi / L) * x) ^ 2) = L / 2 := by
  let k : ℝ := ((m + 1 : ℕ) : ℝ) * Real.pi / L
  have hk : k ≠ 0 := by dsimp [k]; positivity
  have hend : k * L = ((m + 1 : ℕ) : ℝ) * Real.pi := by dsimp [k]; field_simp
  change (∫ x in (0 : ℝ)..L, Real.cos (k * x) ^ 2) = L / 2
  rw [intervalIntegral.integral_comp_mul_left (fun x : ℝ => Real.cos x ^ 2) hk,
    integral_cos_sq]
  simp only [hend, mul_zero, Real.sin_zero, Real.cos_zero, mul_zero,
    sub_zero, Real.sin_nat_mul_pi, smul_eq_mul, zero_add]
  dsimp [k]
  field_simp

/-- Normalized nonconstant cosine modes. -/
noncomputable def edp079FractionH1Cosine (L : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 / L) * Real.cos ((((m + 1 : ℕ) : ℝ) * Real.pi / L) * x)

theorem edp079FractionH1_cosine_orthonormal
    (L : ℝ) (hL : 0 < L) (m n : ℕ) :
    (∫ x in (0 : ℝ)..L, edp079FractionH1Cosine L m x * edp079FractionH1Cosine L n x) =
      if m = n then 1 else 0 := by
  have hs : (Real.sqrt (2 / L)) ^ 2 = 2 / L := Real.sq_sqrt (by positivity)
  have heq : (fun x : ℝ => edp079FractionH1Cosine L m x * edp079FractionH1Cosine L n x) =
      fun x => (2 / L) *
        (Real.cos ((((m + 1 : ℕ) : ℝ) * Real.pi / L) * x) *
         Real.cos ((((n + 1 : ℕ) : ℝ) * Real.pi / L) * x)) := by
    funext x
    dsimp [edp079FractionH1Cosine]
    calc
      _ = (Real.sqrt (2 / L)) ^ 2 *
        (Real.cos ((((m + 1 : ℕ) : ℝ) * Real.pi / L) * x) *
         Real.cos ((((n + 1 : ℕ) : ℝ) * Real.pi / L) * x)) := by ring
      _ = _ := by rw [hs]
  rw [heq, intervalIntegral.integral_const_mul]
  by_cases h : m = n
  · subst n
    simp only [↓reduceIte, ← pow_two, edp079FractionH1_cos_norm L hL]
    field_simp
  · rw [ite_eq_right h, edp079FractionH1_cos_orthogonal L hL m n h]
    ring

/-- The cosine coefficient of `uₓ` is the frequency times the sine
coefficient of a function with zero endpoint traces. -/
theorem edp079FractionH1_normalized_derivative_coefficient
    (L : ℝ) (hL : 0 < L) (m : ℕ)
    (u ux : ℝ → ℝ)
    (hu : ContinuousOn u (Set.uIcc 0 L))
    (hux : ContinuousOn ux (Set.uIcc 0 L))
    (hu' : ∀ x ∈ Set.Ioo 0 L, HasDerivAt u (ux x) x)
    (hu0 : u 0 = 0) (huL : u L = 0) :
    edp079FractionH1Coefficient L (edp079FractionH1Cosine L) ux m =
      (((m + 1 : ℕ) : ℝ) * Real.pi / L) *
        edp079FractionH1SineCoefficient L u m := by
  have h := edp079FractionH1_sine_derivative_coefficient L hL m u ux hu hux hu' hu0 huL
  dsimp only [edp079FractionH1Coefficient, edp079FractionH1Cosine,
    edp079FractionH1SineCoefficient, edp079FractionH1Sine]
  have hcos : (∫ x in (0 : ℝ)..L, ux x *
      (Real.sqrt (2 / L) *
        Real.cos ((((m + 1 : ℕ) : ℝ) * Real.pi / L) * x))) =
      Real.sqrt (2 / L) * ∫ x in (0 : ℝ)..L, ux x *
        Real.cos ((((m + 1 : ℕ) : ℝ) * Real.pi / L) * x) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    ring
  have hsin : (∫ x in (0 : ℝ)..L, u x *
      (Real.sqrt (2 / L) *
        Real.sin ((((m + 1 : ℕ) : ℝ) * Real.pi / L) * x))) =
      Real.sqrt (2 / L) * ∫ x in (0 : ℝ)..L, u x *
        Real.sin ((((m + 1 : ℕ) : ℝ) * Real.pi / L) * x) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    ring
  rw [hcos, hsin, h]
  ring

/-- Frequency-weighted sine coefficients are square summable and bounded
by the `L²` norm of `uₓ`, without assuming completeness or Parseval. -/
theorem edp079FractionH1_sine_weighted_bessel
    (L : ℝ) (hL : 0 < L)
    (u ux : ℝ → ℝ)
    (hu : ContinuousOn u (Set.uIcc 0 L))
    (hux : ContinuousOn ux (Set.uIcc 0 L))
    (hu' : ∀ x ∈ Set.Ioo 0 L, HasDerivAt u (ux x) x)
    (hu0 : u 0 = 0) (huL : u L = 0) :
    Summable (fun m => (((m + 1 : ℕ) : ℝ) * Real.pi / L) ^ 2 *
      edp079FractionH1SineCoefficient L u m ^ 2) ∧
      (∑' m, (((m + 1 : ℕ) : ℝ) * Real.pi / L) ^ 2 *
        edp079FractionH1SineCoefficient L u m ^ 2) ≤
      ∫ x in (0 : ℝ)..L, ux x ^ 2 := by
  have hc : ∀ m, Continuous (edp079FractionH1Cosine L m) := by
    intro m
    unfold edp079FractionH1Cosine
    fun_prop
  have hb := edp079FractionH1_bessel L hL (edp079FractionH1Cosine L)
    hc (edp079FractionH1_cosine_orthonormal L hL) ux hux
  simp only [edp079FractionH1_normalized_derivative_coefficient L hL _ u ux
    hu hux hu' hu0 huL, mul_pow] at hb
  exact hb

/-- The same weighted estimate in the integer-frequency normalization used
by the dyadic series. -/
theorem edp079FractionH1_sine_index_weighted_bessel
    (L : ℝ) (hL : 0 < L)
    (u ux : ℝ → ℝ)
    (hu : ContinuousOn u (Set.uIcc 0 L))
    (hux : ContinuousOn ux (Set.uIcc 0 L))
    (hu' : ∀ x ∈ Set.Ioo 0 L, HasDerivAt u (ux x) x)
    (hu0 : u 0 = 0) (huL : u L = 0) :
    Summable (fun m => (((m + 1 : ℕ) : ℝ)) ^ 2 *
      edp079FractionH1SineCoefficient L u m ^ 2) ∧
      (∑' m, (((m + 1 : ℕ) : ℝ)) ^ 2 *
        edp079FractionH1SineCoefficient L u m ^ 2) ≤
      (L / Real.pi) ^ 2 * ∫ x in (0 : ℝ)..L, ux x ^ 2 := by
  have hw := edp079FractionH1_sine_weighted_bessel L hL u ux hu hux hu' hu0 huL
  let r := (L / Real.pi) ^ 2
  have hr : 0 ≤ r := sq_nonneg _
  have heq : ∀ m : ℕ, (((m + 1 : ℕ) : ℝ)) ^ 2 *
      edp079FractionH1SineCoefficient L u m ^ 2 =
      r * ((((m + 1 : ℕ) : ℝ) * Real.pi / L) ^ 2 *
      edp079FractionH1SineCoefficient L u m ^ 2) := by
    intro m
    dsimp [r]
    field_simp
  have hs : Summable (fun m => (((m + 1 : ℕ) : ℝ)) ^ 2 *
      edp079FractionH1SineCoefficient L u m ^ 2) := by
    convert hw.1.mul_left r using 1
    funext m
    exact heq m
  refine ⟨hs, ?_⟩
  simp_rw [heq, tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hw.2 hr

theorem edp079FractionH1_sine_hasDerivAt (L : ℝ) (m : ℕ) (x : ℝ) :
    HasDerivAt (edp079FractionH1Sine L m)
      (Real.sqrt (2 / L) * ((((m + 1 : ℕ) : ℝ) * Real.pi / L) *
        Real.cos ((((m + 1 : ℕ) : ℝ) * Real.pi / L) * x))) x := by
  have h := (((hasDerivAt_id x).const_mul
    (((m + 1 : ℕ) : ℝ) * Real.pi / L)).sin).const_mul (Real.sqrt (2 / L))
  convert h using 1
  · rfl
  · simp only [id_eq, mul_one]
    ring

theorem edp079FractionH1_sine_truncation_hasDerivAt
    (L : ℝ) (M : ℕ) (b : ℕ → ℝ) (x : ℝ) :
    HasDerivAt (edp079FractionH1SineTruncation L M b)
      (∑ m ∈ Finset.range M, b m * (Real.sqrt (2 / L) *
        ((((m + 1 : ℕ) : ℝ) * Real.pi / L) *
          Real.cos ((((m + 1 : ℕ) : ℝ) * Real.pi / L) * x)))) x := by
  unfold edp079FractionH1SineTruncation edp079FractionH1Truncation
  exact HasDerivAt.fun_sum (u := Finset.range M)
    fun m hm => (edp079FractionH1_sine_hasDerivAt L m x).const_mul (b m)

theorem edp079FractionH1_sine_truncation_left_slope
    (L : ℝ) (M : ℕ) (b : ℕ → ℝ) :
    deriv (edp079FractionH1SineTruncation L M b) 0 =
      ∑ m ∈ Finset.range M, Real.sqrt (2 / L) *
        ((((m + 1 : ℕ) : ℝ) * Real.pi / L) * b m) := by
  rw [(edp079FractionH1_sine_truncation_hasDerivAt L M b 0).deriv]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [mul_zero, Real.cos_zero, mul_one]
  ring

theorem edp079FractionH1_sine_truncation_right_slope
    (L : ℝ) (hL : 0 < L) (M : ℕ) (b : ℕ → ℝ) :
    deriv (edp079FractionH1SineTruncation L M b) L =
      ∑ m ∈ Finset.range M, (-1 : ℝ) ^ (m + 1) * Real.sqrt (2 / L) *
        ((((m + 1 : ℕ) : ℝ) * Real.pi / L) * b m) := by
  rw [(edp079FractionH1_sine_truncation_hasDerivAt L M b L).deriv]
  apply Finset.sum_congr rfl
  intro m hm
  have heq : (((m + 1 : ℕ) : ℝ) * Real.pi / L) * L =
      ((m + 1 : ℕ) : ℝ) * Real.pi := by field_simp
  rw [heq, Real.cos_nat_mul_pi]
  ring

/-- The unscaled quartic used to construct the clamped boundary lifting. -/
def edp079FractionH1Quartic (r : ℝ) : ℝ := r * (1 - r) ^ 3

def edp079FractionH1QuarticDeriv (r : ℝ) : ℝ := (1 - r) ^ 2 * (1 - 4 * r)

def edp079FractionH1QuarticSecond (r : ℝ) : ℝ := 6 * (1 - r) * (2 * r - 1)

theorem edp079FractionH1Quartic_hasDerivAt (r : ℝ) :
    HasDerivAt edp079FractionH1Quartic (edp079FractionH1QuarticDeriv r) r := by
  have h := (hasDerivAt_id r).mul
    (((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).pow 3)
  convert h using 1
  · funext x
    rfl
  · simp only [edp079FractionH1QuarticDeriv, Pi.pow_apply, Pi.sub_apply, id_eq]
    ring

theorem edp079FractionH1QuarticDeriv_hasDerivAt (r : ℝ) :
    HasDerivAt edp079FractionH1QuarticDeriv (edp079FractionH1QuarticSecond r) r := by
  have h := (((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).pow 2).mul
    ((hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id r).const_mul 4))
  convert h using 1
  · funext x
    rfl
  · simp only [edp079FractionH1QuarticSecond, Pi.pow_apply, Pi.sub_apply, id_eq]
    ring

theorem edp079FractionH1Quartic_traces :
    edp079FractionH1Quartic 0 = 0 ∧ edp079FractionH1QuarticDeriv 0 = 1 ∧
      edp079FractionH1Quartic 1 = 0 ∧ edp079FractionH1QuarticDeriv 1 = 0 ∧
        edp079FractionH1QuarticSecond 1 = 0 := by
  norm_num [edp079FractionH1Quartic, edp079FractionH1QuarticDeriv,
    edp079FractionH1QuarticSecond]

/-- The exact squared `L²` moment of the unit quartic profile. -/
theorem edp079FractionH1Quartic_sq_integral :
    (∫ r in (0 : ℝ)..1, (edp079FractionH1Quartic r) ^ 2) = 1 / 252 := by
  let F : ℝ → ℝ := fun r =>
    (1 / 3 : ℝ) * r ^ 3 - (3 / 2 : ℝ) * r ^ 4 + 3 * r ^ 5 -
      (10 / 3 : ℝ) * r ^ 6 + (15 / 7 : ℝ) * r ^ 7 -
        (3 / 4 : ℝ) * r ^ 8 + (1 / 9 : ℝ) * r ^ 9
  have hder : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((edp079FractionH1Quartic x) ^ 2) x := by
    intro x hx
    have h1 := (((hasDerivAt_id x).pow 3).const_mul (1 / 3 : ℝ)).sub
      (((hasDerivAt_id x).pow 4).const_mul (3 / 2 : ℝ))
    have h2 := h1.add (((hasDerivAt_id x).pow 5).const_mul 3)
    have h3 := h2.sub (((hasDerivAt_id x).pow 6).const_mul (10 / 3 : ℝ))
    have h4 := h3.add (((hasDerivAt_id x).pow 7).const_mul (15 / 7 : ℝ))
    have h5 := h4.sub (((hasDerivAt_id x).pow 8).const_mul (3 / 4 : ℝ))
    have h := h5.add (((hasDerivAt_id x).pow 9).const_mul (1 / 9 : ℝ))
    convert h using 1
    · funext y
      rfl
    · simp only [edp079FractionH1Quartic, id_eq]
      norm_num
      ring
  have hint : IntervalIntegrable (fun r => (edp079FractionH1Quartic r) ^ 2)
      volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    unfold edp079FractionH1Quartic
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
  norm_num [F] at h
  exact h

/-- The squared second-derivative moment is `24/5`, not `36/5`. -/
theorem edp079FractionH1QuarticSecond_sq_integral :
    (∫ r in (0 : ℝ)..1, (edp079FractionH1QuarticSecond r) ^ 2) = 24 / 5 := by
  let F : ℝ → ℝ := fun r =>
    36 * r - 108 * r ^ 2 + 156 * r ^ 3 - 108 * r ^ 4 + (144 / 5 : ℝ) * r ^ 5
  have hder : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((edp079FractionH1QuarticSecond x) ^ 2) x := by
    intro x hx
    have h := (((((hasDerivAt_id x).const_mul 36).sub
      (((hasDerivAt_id x).pow 2).const_mul 108)).add
      (((hasDerivAt_id x).pow 3).const_mul 156)).sub
      (((hasDerivAt_id x).pow 4).const_mul 108)).add
      (((hasDerivAt_id x).pow 5).const_mul (144 / 5 : ℝ))
    convert h using 1
    · funext y
      rfl
    · simp only [edp079FractionH1QuarticSecond, id_eq]
      norm_num
      ring
  have hint : IntervalIntegrable (fun r => (edp079FractionH1QuarticSecond r) ^ 2)
      volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    unfold edp079FractionH1QuarticSecond
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
  norm_num [F] at h
  exact h

/-- Polynomial branch of the boundary lifting before truncation at `δ`. -/
noncomputable def edp079FractionH1QuarticLayer (δ x : ℝ) : ℝ :=
  δ * edp079FractionH1Quartic (x / δ)

theorem edp079FractionH1QuarticLayer_hasDerivAt
    {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (edp079FractionH1QuarticLayer δ)
      (edp079FractionH1QuarticDeriv (x / δ)) x := by
  have h := ((edp079FractionH1Quartic_hasDerivAt (x / δ)).comp x
    ((hasDerivAt_id x).div_const δ)).const_mul δ
  convert h using 1
  · funext y
    rfl
  · field_simp

theorem edp079FractionH1QuarticLayerDeriv_hasDerivAt
    (δ x : ℝ) :
    HasDerivAt (fun y => edp079FractionH1QuarticDeriv (y / δ))
      (edp079FractionH1QuarticSecond (x / δ) / δ) x := by
  have h := (edp079FractionH1QuarticDeriv_hasDerivAt (x / δ)).comp x
    ((hasDerivAt_id x).div_const δ)
  convert h using 1
  · funext y
    rfl
  · simp [div_eq_mul_inv]

theorem edp079FractionH1QuarticLayer_traces {δ : ℝ} (hδ : 0 < δ) :
    edp079FractionH1QuarticLayer δ 0 = 0 ∧
      edp079FractionH1QuarticDeriv (0 / δ) = 1 ∧
      edp079FractionH1QuarticLayer δ δ = 0 ∧
      edp079FractionH1QuarticDeriv (δ / δ) = 0 ∧
      edp079FractionH1QuarticSecond (δ / δ) / δ = 0 := by
  simp [edp079FractionH1QuarticLayer, edp079FractionH1Quartic,
    edp079FractionH1QuarticDeriv, edp079FractionH1QuarticSecond, hδ.ne']

/-- Gluing a differentiable branch to zero at a matching value and slope. -/
private theorem edp079_fractionH1_glue_hasDerivAt
    (δ : ℝ) (f f' : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (hvalue : f δ = 0) (hslope : f' δ = 0) (x : ℝ) :
    HasDerivAt (fun y => if y ≤ δ then f y else 0)
      (if x ≤ δ then f' x else 0) x := by
  by_cases hx : x < δ
  · simp only [hx.le, ↓reduceIte]
    apply (hf x).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hx] with y hy
    simp [hy.le]
  · by_cases hx' : δ < x
    · simp only [not_le_of_gt hx', ↓reduceIte]
      apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [eventually_gt_nhds hx'] with y hy
      simp [not_le_of_gt hy]
    · have heq : x = δ := le_antisymm (le_of_not_gt hx') (le_of_not_gt hx)
      subst x
      simp only [le_refl, ↓reduceIte, hslope]
      have hleft : HasDerivWithinAt (fun y => if y ≤ δ then f y else 0)
          0 (Set.Iic δ) δ := by
        have h : HasDerivWithinAt f (f' δ) (Set.Iic δ) δ :=
          (hf δ).hasDerivWithinAt
        rw [hslope] at h
        apply h.congr_of_mem
        · intro y hy
          change y ≤ δ at hy
          simp [hy]
        · exact le_rfl
      have hright : HasDerivWithinAt (fun y => if y ≤ δ then f y else 0)
          0 (Set.Ici δ) δ := by
        apply (hasDerivAt_const δ (0 : ℝ)).hasDerivWithinAt.congr_of_mem
        · intro y hy
          by_cases h : y ≤ δ
          · have : y = δ := le_antisymm h hy
            subst y
            simp [hvalue]
          · simp [h]
        · exact le_rfl
      have h := hleft.union hright
      simpa only [Set.Iic_union_Ici, hasDerivWithinAt_univ] using h

/-- Quartic boundary lifting, extended by zero to the right of the layer. -/
noncomputable def edp079FractionH1Boundary (δ x : ℝ) : ℝ :=
  if x ≤ δ then edp079FractionH1QuarticLayer δ x else 0

noncomputable def edp079FractionH1BoundaryDeriv (δ x : ℝ) : ℝ :=
  if x ≤ δ then edp079FractionH1QuarticDeriv (x / δ) else 0

noncomputable def edp079FractionH1BoundarySecond (δ x : ℝ) : ℝ :=
  if x ≤ δ then edp079FractionH1QuarticSecond (x / δ) / δ else 0

theorem edp079FractionH1Boundary_hasDerivAt
    {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (edp079FractionH1Boundary δ) (edp079FractionH1BoundaryDeriv δ x) x := by
  exact edp079_fractionH1_glue_hasDerivAt δ _ _
    (edp079FractionH1QuarticLayer_hasDerivAt hδ)
    (edp079FractionH1QuarticLayer_traces hδ).2.2.1
    (edp079FractionH1QuarticLayer_traces hδ).2.2.2.1 x

theorem edp079FractionH1BoundaryDeriv_hasDerivAt
    {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (edp079FractionH1BoundaryDeriv δ) (edp079FractionH1BoundarySecond δ x) x := by
  exact edp079_fractionH1_glue_hasDerivAt δ _ _
    (edp079FractionH1QuarticLayerDeriv_hasDerivAt δ)
    (edp079FractionH1QuarticLayer_traces hδ).2.2.2.1
    (edp079FractionH1QuarticLayer_traces hδ).2.2.2.2 x

theorem edp079FractionH1BoundarySecond_continuous
    {δ : ℝ} (hδ : 0 < δ) :
    Continuous (edp079FractionH1BoundarySecond δ) := by
  have hc : Continuous (fun x : ℝ => edp079FractionH1QuarticSecond (x / δ) / δ) := by
    unfold edp079FractionH1QuarticSecond
    fun_prop
  unfold edp079FractionH1BoundarySecond
  apply continuous_if
  · intro x hx
    have heq : x = δ := Set.mem_singleton_iff.mp (frontier_Iic_subset δ hx)
    subst x
    exact (edp079FractionH1QuarticLayer_traces hδ).2.2.2.2
  · exact hc.continuousOn
  · exact continuousOn_const

theorem edp079FractionH1Boundary_contDiff
    {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ 2 (edp079FractionH1Boundary δ) := by
  have hderiv : deriv (edp079FractionH1Boundary δ) = edp079FractionH1BoundaryDeriv δ := by
    funext x
    exact (edp079FractionH1Boundary_hasDerivAt hδ x).deriv
  have hsecond : deriv (edp079FractionH1BoundaryDeriv δ) =
      edp079FractionH1BoundarySecond δ := by
    funext x
    exact (edp079FractionH1BoundaryDeriv_hasDerivAt hδ x).deriv
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x => (edp079FractionH1Boundary_hasDerivAt hδ x).differentiableAt, ?_, ?_⟩
  · simp
  · rw [hderiv, contDiff_one_iff_deriv]
    refine ⟨fun x => (edp079FractionH1BoundaryDeriv_hasDerivAt hδ x).differentiableAt, ?_⟩
    rw [hsecond]
    exact edp079FractionH1BoundarySecond_continuous hδ

theorem edp079FractionH1Boundary_traces
    {δ L : ℝ} (hδ : 0 < δ) (hδL : δ ≤ L) :
    edp079FractionH1Boundary δ 0 = 0 ∧
      edp079FractionH1BoundaryDeriv δ 0 = 1 ∧
      edp079FractionH1Boundary δ L = 0 ∧
      edp079FractionH1BoundaryDeriv δ L = 0 := by
  have htrace := edp079FractionH1QuarticLayer_traces hδ
  have h0 : edp079FractionH1Boundary δ 0 = 0 := by
    simp [edp079FractionH1Boundary, hδ.le, htrace.1]
  have hd0 : edp079FractionH1BoundaryDeriv δ 0 = 1 := by
    simpa [edp079FractionH1BoundaryDeriv, hδ.le] using htrace.2.1
  refine ⟨h0, hd0, ?_, ?_⟩
  by_cases heq : L = δ
  · subst L
    simpa [edp079FractionH1Boundary] using htrace.2.2.1
  · have hnot : ¬L ≤ δ := not_le_of_gt (lt_of_le_of_ne hδL (Ne.symm heq))
    simp [edp079FractionH1Boundary, hnot]
  by_cases heq : L = δ
  · subst L
    simpa [edp079FractionH1BoundaryDeriv] using htrace.2.2.2.1
  · have hnot : ¬L ≤ δ := not_le_of_gt (lt_of_le_of_ne hδL (Ne.symm heq))
    simp [edp079FractionH1BoundaryDeriv, hnot]

/-- Exact scaling of the squared profile on its active boundary layer. -/
theorem edp079FractionH1Quartic_scaled_sq_integral {δ : ℝ} (hδ : 0 < δ) :
    (∫ x in (0 : ℝ)..δ, (δ * edp079FractionH1Quartic (x / δ)) ^ 2) =
      δ ^ 3 / 252 := by
  have hscale := intervalIntegral.integral_comp_div
    (fun r : ℝ => (edp079FractionH1Quartic r) ^ 2) (a := 0) (b := δ) hδ.ne'
  simp only [zero_div, div_self hδ.ne', smul_eq_mul] at hscale
  calc
    _ = δ ^ 2 * ∫ x in (0 : ℝ)..δ, (edp079FractionH1Quartic (x / δ)) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x hx
      dsimp only
      ring
    _ = δ ^ 2 * (δ * (1 / 252)) := by rw [hscale, edp079FractionH1Quartic_sq_integral]
    _ = _ := by ring

/-- Exact scaling of the squared curvature on the active boundary layer. -/
theorem edp079FractionH1Quartic_scaled_second_sq_integral {δ : ℝ} (hδ : 0 < δ) :
    (∫ x in (0 : ℝ)..δ, (edp079FractionH1QuarticSecond (x / δ) / δ) ^ 2) =
      24 / (5 * δ) := by
  have hscale := intervalIntegral.integral_comp_div
    (fun r : ℝ => (edp079FractionH1QuarticSecond r) ^ 2) (a := 0) (b := δ) hδ.ne'
  simp only [zero_div, div_self hδ.ne', smul_eq_mul] at hscale
  calc
    _ = (1 / δ ^ 2) * ∫ x in (0 : ℝ)..δ,
        (edp079FractionH1QuarticSecond (x / δ)) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x hx
      dsimp only
      ring
    _ = (1 / δ ^ 2) * (δ * (24 / 5)) := by
      rw [hscale, edp079FractionH1QuarticSecond_sq_integral]
    _ = _ := by field_simp

/-- Exact `L²` norm of the glued boundary lifting on the full interval. -/
theorem edp079FractionH1Boundary_sq_integral
    {δ L : ℝ} (hδ : 0 < δ) (hδL : δ ≤ L) :
    (∫ x in (0 : ℝ)..L, (edp079FractionH1Boundary δ x) ^ 2) = δ ^ 3 / 252 := by
  have hc : Continuous (edp079FractionH1Boundary δ) :=
    continuous_iff_continuousAt.mpr fun x =>
      (edp079FractionH1Boundary_hasDerivAt hδ x).continuousAt
  have hleft : IntervalIntegrable (fun x => (edp079FractionH1Boundary δ x) ^ 2)
      volume 0 δ := (hc.pow 2).continuousOn.intervalIntegrable
  have hright : IntervalIntegrable (fun x => (edp079FractionH1Boundary δ x) ^ 2)
      volume δ L := (hc.pow 2).continuousOn.intervalIntegrable
  have hfirst : (∫ x in (0 : ℝ)..δ, (edp079FractionH1Boundary δ x) ^ 2) =
      ∫ x in (0 : ℝ)..δ, (δ * edp079FractionH1Quartic (x / δ)) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hxδ : x ≤ δ := (Set.uIcc_of_le hδ.le ▸ hx).2
    simp [edp079FractionH1Boundary, edp079FractionH1QuarticLayer, hxδ]
  have hlast : (∫ x in δ..L, (edp079FractionH1Boundary δ x) ^ 2) = 0 := by
    calc
      _ = ∫ _ in δ..L, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        have hδx : δ ≤ x := (Set.uIcc_of_le hδL ▸ hx).1
        rcases eq_or_lt_of_le hδx with heq | hlt
        · subst x
          simp [edp079FractionH1Boundary, (edp079FractionH1QuarticLayer_traces hδ).2.2.1]
        · simp [edp079FractionH1Boundary, not_le_of_gt hlt]
      _ = 0 := by simp
  rw [← intervalIntegral.integral_add_adjacent_intervals hleft hright, hfirst, hlast, add_zero]
  exact edp079FractionH1Quartic_scaled_sq_integral hδ

/-- Exact `L²` norm of the second derivative of the glued lifting. -/
theorem edp079FractionH1BoundarySecond_sq_integral
    {δ L : ℝ} (hδ : 0 < δ) (hδL : δ ≤ L) :
    (∫ x in (0 : ℝ)..L, (edp079FractionH1BoundarySecond δ x) ^ 2) = 24 / (5 * δ) := by
  have hc := edp079FractionH1BoundarySecond_continuous hδ
  have hleft : IntervalIntegrable (fun x => (edp079FractionH1BoundarySecond δ x) ^ 2)
      volume 0 δ := (hc.pow 2).continuousOn.intervalIntegrable
  have hright : IntervalIntegrable (fun x => (edp079FractionH1BoundarySecond δ x) ^ 2)
      volume δ L := (hc.pow 2).continuousOn.intervalIntegrable
  have hfirst : (∫ x in (0 : ℝ)..δ, (edp079FractionH1BoundarySecond δ x) ^ 2) =
      ∫ x in (0 : ℝ)..δ, (edp079FractionH1QuarticSecond (x / δ) / δ) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hxδ : x ≤ δ := (Set.uIcc_of_le hδ.le ▸ hx).2
    simp [edp079FractionH1BoundarySecond, hxδ]
  have hlast : (∫ x in δ..L, (edp079FractionH1BoundarySecond δ x) ^ 2) = 0 := by
    calc
      _ = ∫ _ in δ..L, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        have hδx : δ ≤ x := (Set.uIcc_of_le hδL ▸ hx).1
        rcases eq_or_lt_of_le hδx with heq | hlt
        · subst x
          simp [edp079FractionH1BoundarySecond,
            (edp079FractionH1QuarticLayer_traces hδ).2.2.2.2]
        · simp [edp079FractionH1BoundarySecond, not_le_of_gt hlt]
      _ = 0 := by simp
  rw [← intervalIntegral.integral_add_adjacent_intervals hleft hright, hfirst, hlast, add_zero]
  exact edp079FractionH1Quartic_scaled_second_sq_integral hδ

/-- Reflection gives the corresponding right endpoint lifting. -/
noncomputable def edp079FractionH1BoundaryRight (δ L x : ℝ) : ℝ :=
  -edp079FractionH1Boundary δ (L - x)

theorem edp079FractionH1BoundaryRight_contDiff
    {δ : ℝ} (hδ : 0 < δ) (L : ℝ) :
    ContDiff ℝ 2 (edp079FractionH1BoundaryRight δ L) := by
  unfold edp079FractionH1BoundaryRight
  exact ((edp079FractionH1Boundary_contDiff hδ).comp
    (contDiff_const.sub contDiff_id)).neg

theorem edp079FractionH1BoundaryRight_hasDerivAt
    {δ : ℝ} (hδ : 0 < δ) (L x : ℝ) :
    HasDerivAt (edp079FractionH1BoundaryRight δ L)
      (edp079FractionH1BoundaryDeriv δ (L - x)) x := by
  have h := ((edp079FractionH1Boundary_hasDerivAt hδ (L - x)).comp x
    ((hasDerivAt_const x L).sub (hasDerivAt_id x))).neg
  convert h using 1
  · funext y
    rfl
  · simp

theorem edp079FractionH1BoundaryRightDeriv_hasDerivAt
    {δ : ℝ} (hδ : 0 < δ) (L x : ℝ) :
    HasDerivAt (fun y => edp079FractionH1BoundaryDeriv δ (L - y))
      (-edp079FractionH1BoundarySecond δ (L - x)) x := by
  have h := (edp079FractionH1BoundaryDeriv_hasDerivAt hδ (L - x)).comp x
    ((hasDerivAt_const x L).sub (hasDerivAt_id x))
  convert h using 1
  · funext y
    rfl
  · simp

theorem edp079FractionH1BoundaryRight_traces
    {δ L : ℝ} (hδ : 0 < δ) (hδL : δ ≤ L) :
    edp079FractionH1BoundaryRight δ L 0 = 0 ∧
      edp079FractionH1BoundaryDeriv δ (L - 0) = 0 ∧
      edp079FractionH1BoundaryRight δ L L = 0 ∧
      edp079FractionH1BoundaryDeriv δ (L - L) = 1 := by
  have h := edp079FractionH1Boundary_traces hδ hδL
  simp [edp079FractionH1BoundaryRight, h.1, h.2.1, h.2.2.1, h.2.2.2]

theorem edp079FractionH1BoundaryRight_sq_integral
    {δ L : ℝ} (hδ : 0 < δ) (hδL : δ ≤ L) :
    (∫ x in (0 : ℝ)..L, (edp079FractionH1BoundaryRight δ L x) ^ 2) = δ ^ 3 / 252 := by
  simp only [edp079FractionH1BoundaryRight, neg_sq]
  have h := intervalIntegral.integral_comp_sub_left
    (fun x => (edp079FractionH1Boundary δ x) ^ 2) (a := 0) (b := L) L
  simp only [sub_self, sub_zero] at h
  exact h.trans (edp079FractionH1Boundary_sq_integral hδ hδL)

theorem edp079FractionH1BoundaryRightSecond_sq_integral
    {δ L : ℝ} (hδ : 0 < δ) (hδL : δ ≤ L) :
    (∫ x in (0 : ℝ)..L, (-edp079FractionH1BoundarySecond δ (L - x)) ^ 2) =
      24 / (5 * δ) := by
  simp only [neg_sq]
  have h := intervalIntegral.integral_comp_sub_left
    (fun x => (edp079FractionH1BoundarySecond δ x) ^ 2) (a := 0) (b := L) L
  simp only [sub_self, sub_zero] at h
  exact h.trans (edp079FractionH1BoundarySecond_sq_integral hδ hδL)

/-- Remove both endpoint slopes of a twice continuously differentiable field. -/
noncomputable def edp079FractionH1ClampedLift (δ L : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f x - deriv f 0 * edp079FractionH1Boundary δ x -
    deriv f L * edp079FractionH1BoundaryRight δ L x

theorem edp079FractionH1ClampedLift_contDiff
    {δ : ℝ} (hδ : 0 < δ) (L : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (edp079FractionH1ClampedLift δ L f) := by
  unfold edp079FractionH1ClampedLift
  exact (hf.sub (contDiff_const.mul (edp079FractionH1Boundary_contDiff hδ))).sub
    (contDiff_const.mul (edp079FractionH1BoundaryRight_contDiff hδ L))

theorem edp079FractionH1ClampedLift_hasDerivAt
    {δ : ℝ} (hδ : 0 < δ) (L : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (x : ℝ) :
    HasDerivAt (edp079FractionH1ClampedLift δ L f)
      (deriv f x - deriv f 0 * edp079FractionH1BoundaryDeriv δ x -
        deriv f L * edp079FractionH1BoundaryDeriv δ (L - x)) x := by
  have h := (((hf.differentiable (by norm_num) x).hasDerivAt).sub
    ((edp079FractionH1Boundary_hasDerivAt hδ x).const_mul (deriv f 0))).sub
    ((edp079FractionH1BoundaryRight_hasDerivAt hδ L x).const_mul (deriv f L))
  convert h using 1
  funext y
  rfl

theorem edp079FractionH1ClampedLift_traces
    {δ L : ℝ} (hδ : 0 < δ) (hδL : δ ≤ L)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hf0 : f 0 = 0) (hfL : f L = 0) :
    edp079FractionH1ClampedLift δ L f 0 = 0 ∧
      deriv (edp079FractionH1ClampedLift δ L f) 0 = 0 ∧
      edp079FractionH1ClampedLift δ L f L = 0 ∧
      deriv (edp079FractionH1ClampedLift δ L f) L = 0 := by
  have hl := edp079FractionH1Boundary_traces hδ hδL
  have hr := edp079FractionH1BoundaryRight_traces hδ hδL
  have hderiv0 := (edp079FractionH1ClampedLift_hasDerivAt hδ L f hf 0).deriv
  have hderivL := (edp079FractionH1ClampedLift_hasDerivAt hδ L f hf L).deriv
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [edp079FractionH1ClampedLift, hf0, hl.1, hr.1]
  · simpa only [sub_zero, hl.2.1, hl.2.2.2, mul_one, mul_zero, sub_self] using hderiv0
  · simp [edp079FractionH1ClampedLift, hfL, hl.2.2.1, hr.2.2.1]
  · simpa only [sub_self, hl.2.1, hl.2.2.2, mul_one, mul_zero, sub_zero] using hderivL

/-- The constructed clamped lift is an admissible test for the finite
spectral `K`-functional projection estimate. -/
theorem edp079FractionH1ClampedLift_projection_K_le
    {L : ℝ} {N : ℕ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L)
    {δ : ℝ} (hδ : 0 < δ) (hδL : δ ≤ L)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hf0 : f 0 = 0) (hfL : f L = 0)
    (v : EDP079GalerkinCoefficients N) (t : ℝ) :
    (∫ x in (0 : ℝ)..L,
      (edp079GalerkinApproximation (family.finite N).toGalerkinFamily v x -
        edp079GalerkinL2Projection
          (family.finite N).toEDP079IntervalIndependentGalerkinFamily hL
          (edp079FractionH1ClampedLift δ L f) x) ^ 2) +
      t ^ 2 * (∫ x in (0 : ℝ)..L,
        (edp079GalerkinApproximationXX (family.finite N).toGalerkinFamily
          (edp079GalerkinL2ProjectionCoefficients
            (family.finite N).toEDP079IntervalIndependentGalerkinFamily hL
            (edp079FractionH1ClampedLift δ L f)) x) ^ 2) ≤
    (∫ x in (0 : ℝ)..L,
      (edp079GalerkinApproximation (family.finite N).toGalerkinFamily v x -
        edp079FractionH1ClampedLift δ L f x) ^ 2) +
      t ^ 2 * ∫ x in (0 : ℝ)..L,
        (deriv (deriv (edp079FractionH1ClampedLift δ L f)) x) ^ 2 := by
  let u := edp079FractionH1ClampedLift δ L f
  have hu : ContDiff ℝ 2 u := edp079FractionH1ClampedLift_contDiff hδ L f hf
  have hu' : ContDiff ℝ 1 (deriv u) := hu.deriv'
  have htrace := edp079FractionH1ClampedLift_traces hδ hδL f hf hf0 hfL
  exact edp079_fractionH1_projection_K_le hL family u (deriv u) (deriv (deriv u))
    hu.continuous.continuousOn (hu.continuous_deriv (by norm_num)).continuousOn
    (hu'.continuous_deriv (by norm_num)).continuousOn
    (fun x hx => (hu.differentiable (by norm_num) x).hasDerivAt)
    (fun x hx => (hu.differentiable_deriv_two x).hasDerivAt)
    htrace.1 htrace.2.2.1 htrace.2.1 htrace.2.2.2 v t

/-- The reciprocal square-root weights have the sharp elementary growth
needed for the weighted dyadic Cauchy--Schwarz estimate. -/
theorem edp079FractionH1_inv_sqrt_sum_le (M : ℕ) :
    (∑ k ∈ Finset.range M, (Real.sqrt ((k : ℝ) + 1))⁻¹) ≤
      2 * Real.sqrt (M : ℝ) := by
  have hpoint : ∀ k : ℕ,
      (Real.sqrt ((k : ℝ) + 1))⁻¹ ≤
        2 * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) := by
    intro k
    have ha : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have hb : 0 ≤ Real.sqrt (k : ℝ) := Real.sqrt_nonneg _
    have ha2 : (Real.sqrt ((k : ℝ) + 1)) ^ 2 = (k : ℝ) + 1 :=
      Real.sq_sqrt (by positivity)
    have hb2 : (Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) :=
      Real.sq_sqrt (by positivity)
    have hsq := sq_nonneg (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ))
    rw [← one_div, div_le_iff₀ ha]
    nlinarith
  calc
    _ ≤ ∑ k ∈ Finset.range M,
        2 * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) := by
      exact Finset.sum_le_sum (fun k hk => hpoint k)
    _ = 2 * Real.sqrt (M : ℝ) := by
      rw [← Finset.mul_sum]
      have h := Finset.sum_range_sub (fun k : ℕ => Real.sqrt (k : ℝ)) M
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, Real.sqrt_zero, sub_zero] using
        congrArg (fun r : ℝ => 2 * r) h

/-- Weighted Cauchy--Schwarz for the boundary slope of a sine truncation. -/
theorem edp079FractionH1_weighted_slope_le (c : ℕ → ℝ) (M : ℕ) :
    (∑ k ∈ Finset.range M, c (k + 1)) ^ 2 ≤
      2 * Real.sqrt (M : ℝ) *
        ∑ k ∈ Finset.range M, Real.sqrt ((k : ℝ) + 1) * c (k + 1) ^ 2 := by
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range M)
    (r := fun k => c (k + 1))
    (f := fun k => (Real.sqrt ((k : ℝ) + 1))⁻¹)
    (g := fun k => Real.sqrt ((k : ℝ) + 1) * c (k + 1) ^ 2)
    (fun k hk => inv_nonneg.mpr (Real.sqrt_nonneg _))
    (fun k hk => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
    (by
      intro k hk
      have hpos : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
      field_simp
      rfl)
  exact hcs.trans (mul_le_mul_of_nonneg_right
    (edp079FractionH1_inv_sqrt_sum_le M)
    (Finset.sum_nonneg fun k hk => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)))

/-- Exact tail of a nonnegative geometric series, including its initial
dyadic scale. -/
theorem edp079FractionH1_geometric_tail
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    (∑' j : ℕ, if n ≤ j then q ^ j else 0) = q ^ n / (1 - q) := by
  have hbase : Summable (fun j : ℕ => q ^ j) :=
    summable_geometric_of_lt_one hq0 hq1
  have hs : Summable (fun j : ℕ => if n ≤ j then q ^ j else 0) := by
    convert hbase.indicator {j | n ≤ j} using 1
    funext j
    by_cases hj : n ≤ j
    · simp [hj]
    · simp [hj]
  have hz : (∑ j ∈ Finset.range n, if n ≤ j then q ^ j else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [Nat.not_le_of_lt (Finset.mem_range.mp hj)]
  simp only [← hs.sum_add_tsum_nat_add n, hz, zero_add]
  simp only [Nat.le_add_left, ↓reduceIte, pow_add, tsum_mul_right,
    tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]
  ring

/-- The high-scale geometric tail for a fixed positive Fourier mode. -/
theorem edp079FractionH1_dyadic_low_frequency_weight
    (m : ℕ) (hm : 0 < m) :
    (∑' j : ℕ, if m ≤ 2 ^ j then (1 / 4 : ℝ) ^ j else 0) ≤
      (4 / 3 : ℝ) / (m : ℝ) ^ 2 := by
  let k := Nat.clog 2 m
  have hidx : (fun j : ℕ => if m ≤ 2 ^ j then (1 / 4 : ℝ) ^ j else 0) =
      fun j : ℕ => if k ≤ j then (1 / 4 : ℝ) ^ j else 0 := by
    funext j
    have h : (m ≤ 2 ^ j) ↔ k ≤ j :=
      (Nat.clog_le_iff_le_pow Nat.one_lt_two).symm
    by_cases hj : m ≤ 2 ^ j
    · have hk : k ≤ j := h.mp hj
      simp [hj, hk]
    · have hk : ¬k ≤ j := fun hk => hj (h.mpr hk)
      simp [hj, hk]
  rw [hidx, edp079FractionH1_geometric_tail (by norm_num) (by norm_num)]
  have hmreal : 0 < (m : ℝ) := by exact_mod_cast hm
  have hmle : (m : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast Nat.le_pow_clog Nat.one_lt_two m
  have hpow : 0 < (2 : ℝ) ^ k := by positivity
  have hprod : (1 / 4 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm k 2, pow_mul, ← mul_pow]
    norm_num
  have hsq : (m : ℝ) ^ 2 ≤ ((2 : ℝ) ^ k) ^ 2 := by nlinarith
  have hpowq : 0 ≤ (1 / 4 : ℝ) ^ k := by positivity
  have hmul : (1 / 4 : ℝ) ^ k * (m : ℝ) ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left hsq hpowq).trans_eq hprod
  apply (le_div_iff₀ (sq_pos_of_pos hmreal)).2
  norm_num
  nlinarith

/-- The complementary finite-scale geometric weight for a positive mode. -/
theorem edp079FractionH1_dyadic_high_frequency_weight
    (m : ℕ) (hm : 0 < m) :
    (∑' j : ℕ, if 2 ^ j < m then (4 : ℝ) ^ j else 0) ≤
      (4 / 3 : ℝ) * (m : ℝ) ^ 2 := by
  let k := Nat.clog 2 m
  have hidx : (fun j : ℕ => if 2 ^ j < m then (4 : ℝ) ^ j else 0) =
      fun j : ℕ => if j < k then (4 : ℝ) ^ j else 0 := by
    funext j
    have h : (2 ^ j < m) ↔ j < k :=
      (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).symm
    by_cases hj : 2 ^ j < m
    · have hk : j < k := h.mp hj
      simp [hj, hk]
    · have hk : ¬j < k := fun hk => hj (h.mpr hk)
      simp [hj, hk]
  have hsum : (∑' j : ℕ, if j < k then (4 : ℝ) ^ j else 0) =
      ∑ j ∈ Finset.range k, (4 : ℝ) ^ j := by
    rw [tsum_eq_sum (s := Finset.range k)]
    · apply Finset.sum_congr rfl
      intro j hj
      simp [Finset.mem_range.mp hj]
    · intro j hj
      simp [Finset.mem_range] at hj
      simp [hj]
  rw [hidx, hsum, geom_sum_eq (by norm_num : (4 : ℝ) ≠ 1)]
  have hpow_nat : 2 ^ k ≤ 2 * m := by
    by_cases hone : m = 1
    · subst m
      simp [k]
    · have hm2 : 1 < m := by omega
      have hkpos : 0 < k := Nat.clog_pos Nat.one_lt_two hm2
      have hpred : 2 ^ k.pred < m :=
        Nat.pow_pred_clog_lt_self Nat.one_lt_two hm2
      have hks : k.pred + 1 = k := Nat.succ_pred_eq_of_pos hkpos
      calc
        2 ^ k = 2 ^ (k.pred + 1) := by rw [hks]
        _ = 2 * 2 ^ k.pred := by rw [pow_succ]; omega
        _ ≤ 2 * m := Nat.mul_le_mul_left 2 hpred.le
  have hpow : (2 : ℝ) ^ k ≤ 2 * (m : ℝ) := by exact_mod_cast hpow_nat
  have hmreal : 0 < (m : ℝ) := by exact_mod_cast hm
  have hp : 0 ≤ (2 : ℝ) ^ k := by positivity
  have hsq : ((2 : ℝ) ^ k) ^ 2 ≤ (2 * (m : ℝ)) ^ 2 := by nlinarith
  have heq : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm k 2, pow_mul]
    norm_num
  norm_num
  rw [heq]
  nlinarith

/-- Nonnegative discrete Tonelli transfers a per-frequency weight bound to
the whole double series, even before finiteness is known. -/
theorem edp079FractionH1_dyadic_tonelli_bound
    (kernel : ℕ → ℕ → ENNReal) (amplitude weight : ℕ → ENNReal)
    (hweight : ∀ m, (∑' j, kernel j m) ≤ weight m) :
    (∑' j, ∑' m, kernel j m * amplitude m) ≤
      ∑' m, weight m * amplitude m := by
  rw [tsum_comm]
  apply tsum_le_tsum
  intro m
  dsimp only
  rw [ENNReal.tsum_mul_right]
  gcongr
  exact hweight m

/-- High-frequency geometric kernel in extended nonnegative reals. -/
noncomputable def edp079FractionH1HighKernel (j m : ℕ) : ENNReal :=
  ENNReal.ofReal (if 2 ^ j < m + 1 then (4 : ℝ) ^ j else 0)

/-- Low-frequency geometric kernel in extended nonnegative reals. -/
noncomputable def edp079FractionH1LowKernel (j m : ℕ) : ENNReal :=
  ENNReal.ofReal (if m + 1 ≤ 2 ^ j then (1 / 4 : ℝ) ^ j else 0)

theorem edp079FractionH1HighKernel_weight (m : ℕ) :
    (∑' j, edp079FractionH1HighKernel j m) ≤
      ENNReal.ofReal ((4 / 3 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2) := by
  let f : ℕ → ℝ := fun j => if 2 ^ j < m + 1 then (4 : ℝ) ^ j else 0
  have hf0 : ∀ j, 0 ≤ f j := by
    intro j
    dsimp [f]
    split <;> positivity
  have hs : Summable f := by
    apply summable_of_ne_finset_zero (s := Finset.range (Nat.clog 2 (m + 1)))
    intro j hj
    have hnot : ¬2 ^ j < m + 1 := by
      intro hlt
      have h := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr hlt
      exact hj (Finset.mem_range.mpr h)
    change (if 2 ^ j < m + 1 then (4 : ℝ) ^ j else 0) = 0
    rw [ite_eq_right hnot]
  change (∑' j, ENNReal.ofReal (f j)) ≤ _
  rw [← ENNReal.ofReal_tsum_of_nonneg hf0 hs]
  exact ENNReal.ofReal_le_ofReal
    (edp079FractionH1_dyadic_high_frequency_weight (m + 1) (by omega))

theorem edp079FractionH1LowKernel_weight (m : ℕ) :
    (∑' j, edp079FractionH1LowKernel j m) ≤
      ENNReal.ofReal ((4 / 3 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) := by
  let f : ℕ → ℝ := fun j => if m + 1 ≤ 2 ^ j then (1 / 4 : ℝ) ^ j else 0
  have hf0 : ∀ j, 0 ≤ f j := by
    intro j
    dsimp [f]
    split <;> positivity
  have hbase : Summable (fun j : ℕ => (1 / 4 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hs : Summable f := by
    convert hbase.indicator {j | m + 1 ≤ 2 ^ j} using 1
    funext j
    change (if m + 1 ≤ 2 ^ j then (1 / 4 : ℝ) ^ j else 0) =
      ({j | m + 1 ≤ 2 ^ j}.indicator (fun j => (1 / 4 : ℝ) ^ j)) j
    by_cases hj : m + 1 ≤ 2 ^ j
    · rw [ite_eq_left hj, Set.indicator_of_mem hj]
    · rw [ite_eq_right hj, Set.indicator_of_notMem hj]
  change (∑' j, ENNReal.ofReal (f j)) ≤ _
  rw [← ENNReal.ofReal_tsum_of_nonneg hf0 hs]
  exact ENNReal.ofReal_le_ofReal
    (edp079FractionH1_dyadic_low_frequency_weight (m + 1) (by omega))

/-- The high-frequency dyadic sum is controlled by the weighted mode energy. -/
theorem edp079FractionH1_high_frequency_series (b : ℕ → ℝ) :
    (∑' j, ∑' m, edp079FractionH1HighKernel j m *
      ENNReal.ofReal (b (m + 1) ^ 2)) ≤
      ENNReal.ofReal (4 / 3 : ℝ) *
        ∑' m, ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ 2 * b (m + 1) ^ 2) := by
  have h := edp079FractionH1_dyadic_tonelli_bound edp079FractionH1HighKernel
    (fun m => ENNReal.ofReal (b (m + 1) ^ 2))
    (fun m => ENNReal.ofReal ((4 / 3 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2))
    edp079FractionH1HighKernel_weight
  refine h.trans_eq ?_
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro m
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- The low-frequency bending sum has the same energy bound. -/
theorem edp079FractionH1_low_frequency_series (b : ℕ → ℝ) :
    (∑' j, ∑' m, edp079FractionH1LowKernel j m *
      ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ 4 * b (m + 1) ^ 2)) ≤
      ENNReal.ofReal (4 / 3 : ℝ) *
        ∑' m, ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ 2 * b (m + 1) ^ 2) := by
  have h := edp079FractionH1_dyadic_tonelli_bound edp079FractionH1LowKernel
    (fun m => ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ 4 * b (m + 1) ^ 2))
    (fun m => ENNReal.ofReal ((4 / 3 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2))
    edp079FractionH1LowKernel_weight
  refine h.trans_eq ?_
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro m
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hm : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
  field_simp

/-- Geometric weight for the dyadic boundary-slope estimate. -/
theorem edp079FractionH1_dyadic_slope_weight (m : ℕ) (hm : 0 < m) :
    (∑' j : ℕ, if m ≤ 2 ^ j then (Real.sqrt 2)⁻¹ ^ j else 0) ≤
      (1 / (1 - (Real.sqrt 2)⁻¹)) * ((m : ℝ)⁻¹ * Real.sqrt m) := by
  let q : ℝ := (Real.sqrt 2)⁻¹
  have hs : 1 < Real.sqrt 2 := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hp := Real.sqrt_nonneg 2
    nlinarith
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := by dsimp [q]; exact inv_lt_one_of_one_lt₀ hs
  let k := Nat.clog 2 m
  have hidx : (fun j : ℕ => if m ≤ 2 ^ j then q ^ j else 0) =
      fun j : ℕ => if k ≤ j then q ^ j else 0 := by
    funext j
    have h : (m ≤ 2 ^ j) ↔ k ≤ j :=
      (Nat.clog_le_iff_le_pow Nat.one_lt_two).symm
    by_cases hj : m ≤ 2 ^ j
    · simp [hj, h.mp hj]
    · have hk : ¬k ≤ j := fun hk => hj (h.mpr hk)
      simp [hj, hk]
  change (∑' j, if m ≤ 2 ^ j then q ^ j else 0) ≤
    (1 / (1 - q)) * ((m : ℝ)⁻¹ * Real.sqrt m)
  rw [hidx, edp079FractionH1_geometric_tail hq0 hq1]
  have hmreal : 0 < (m : ℝ) := by exact_mod_cast hm
  have hmle : (m : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast Nat.le_pow_clog Nat.one_lt_two m
  have hpow : 0 < (2 : ℝ) ^ k := by positivity
  have hqpow : 0 < q ^ k := pow_pos (by dsimp [q]; positivity) _
  have hr2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hprod : (q ^ k) ^ 2 * (2 : ℝ) ^ k = 1 := by
    rw [← pow_mul, Nat.mul_comm k 2, pow_mul, ← mul_pow]
    have h : q ^ 2 * 2 = 1 := by dsimp [q]; field_simp; nlinarith
    rw [h, one_pow]
  have hroot : (Real.sqrt m) ^ 2 = m := Real.sq_sqrt (by positivity)
  have hrootpos : 0 < Real.sqrt m := Real.sqrt_pos.2 hmreal
  have hbound : q ^ k * Real.sqrt m ≤ 1 := by
    have hsq : (q ^ k * Real.sqrt m) ^ 2 ≤ 1 := by
      calc
        _ = (q ^ k) ^ 2 * (m : ℝ) := by rw [mul_pow, hroot]
        _ ≤ (q ^ k) ^ 2 * (2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left hmle (sq_nonneg _)
        _ = 1 := hprod
    nlinarith
  have hden : 0 < 1 - q := by linarith
  have hrem : (m : ℝ)⁻¹ * Real.sqrt m = (Real.sqrt m)⁻¹ := by
    field_simp
    nlinarith
  rw [hrem]
  rw [show 1 / (1 - q) * (Real.sqrt m)⁻¹ =
    (Real.sqrt m)⁻¹ / (1 - q) by ring]
  apply (div_le_div_iff_of_pos_right hden).2
  rw [← one_div]
  exact (le_div_iff₀ hrootpos).2 hbound

/-- Kernel for the dyadic boundary-slope estimate. -/
noncomputable def edp079FractionH1SlopeKernel (j m : ℕ) : ENNReal :=
  ENNReal.ofReal (if m + 1 ≤ 2 ^ j then (Real.sqrt 2)⁻¹ ^ j else 0)

theorem edp079FractionH1SlopeKernel_weight (m : ℕ) :
    (∑' j, edp079FractionH1SlopeKernel j m) ≤
      ENNReal.ofReal ((1 / (1 - (Real.sqrt 2)⁻¹)) *
        (((m + 1 : ℕ) : ℝ)⁻¹ * Real.sqrt (m + 1))) := by
  let q : ℝ := (Real.sqrt 2)⁻¹
  have hs : 1 < Real.sqrt 2 := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hp := Real.sqrt_nonneg 2
    nlinarith
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := by dsimp [q]; exact inv_lt_one_of_one_lt₀ hs
  let f : ℕ → ℝ := fun j => if m + 1 ≤ 2 ^ j then q ^ j else 0
  have hf0 : ∀ j, 0 ≤ f j := by
    intro j
    dsimp [f]
    split
    · exact pow_nonneg hq0 _
    · exact le_refl 0
  have hbase : Summable (fun j : ℕ => q ^ j) :=
    summable_geometric_of_lt_one hq0 hq1
  have hf : Summable f := by
    convert hbase.indicator {j | m + 1 ≤ 2 ^ j} using 1
    funext j
    change (if m + 1 ≤ 2 ^ j then q ^ j else 0) =
      ({j | m + 1 ≤ 2 ^ j}.indicator (fun j => q ^ j)) j
    by_cases hj : m + 1 ≤ 2 ^ j
    · rw [ite_eq_left hj, Set.indicator_of_mem hj]
    · rw [ite_eq_right hj, Set.indicator_of_notMem hj]
  change (∑' j, ENNReal.ofReal (f j)) ≤ _
  rw [← ENNReal.ofReal_tsum_of_nonneg hf0 hf]
  apply ENNReal.ofReal_le_ofReal
  simpa only [f, q, Nat.cast_add, Nat.cast_one] using
    edp079FractionH1_dyadic_slope_weight (m + 1) (by omega)

theorem edp079FractionH1SlopeKernel_series (c : ℕ → ℝ) :
    (∑' j, ∑' m, edp079FractionH1SlopeKernel j m *
      ENNReal.ofReal (Real.sqrt (m + 1) * c (m + 1) ^ 2)) ≤
      ENNReal.ofReal (1 / (1 - (Real.sqrt 2)⁻¹)) *
        ∑' m, ENNReal.ofReal (c (m + 1) ^ 2) := by
  have h := edp079FractionH1_dyadic_tonelli_bound edp079FractionH1SlopeKernel
    (fun m => ENNReal.ofReal (Real.sqrt (m + 1) * c (m + 1) ^ 2))
    (fun m => ENNReal.ofReal ((1 / (1 - (Real.sqrt 2)⁻¹)) *
      (((m + 1 : ℕ) : ℝ)⁻¹ * Real.sqrt (m + 1))))
    edp079FractionH1SlopeKernel_weight
  refine h.trans_eq ?_
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro m
  have hm : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
  have hr : (Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 = (m + 1 : ℕ) := by
    exact Real.sq_sqrt (le_of_lt hm)
  have hc : 0 ≤ 1 / (1 - (Real.sqrt 2)⁻¹) := by
    have hs : 1 < Real.sqrt 2 := by
      have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      have hp := Real.sqrt_nonneg 2
      nlinarith
    have hq := inv_lt_one_of_one_lt₀ hs
    positivity
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc]
  congr 1
  push_cast
  push_cast at hr
  field_simp
  rw [hr]

theorem edp079FractionH1_dyadic_slope_point (c : ℕ → ℝ) (j : ℕ) :
    ENNReal.ofReal ((1 / 2 : ℝ) ^ j *
      (∑ k ∈ Finset.range (2 ^ j), c (k + 1)) ^ 2) ≤
      ENNReal.ofReal 2 * ∑' m, edp079FractionH1SlopeKernel j m *
        ENNReal.ofReal (Real.sqrt (m + 1) * c (m + 1) ^ 2) := by
  let q : ℝ := (Real.sqrt 2)⁻¹
  have hr2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hq : 0 < q := by dsimp [q]; positivity
  have hpow : (q ^ j) ^ 2 * (2 : ℝ) ^ j = 1 := by
    rw [← pow_mul, Nat.mul_comm j 2, pow_mul, ← mul_pow]
    have h : q ^ 2 * 2 = 1 := by dsimp [q]; field_simp; nlinarith
    rw [h, one_pow]
  have hsqrt : (Real.sqrt ((2 : ℝ) ^ j)) ^ 2 = (2 : ℝ) ^ j :=
    Real.sq_sqrt (by positivity)
  have hroot : q ^ j * Real.sqrt ((2 : ℝ) ^ j) = 1 := by
    have hp : 0 < q ^ j := pow_pos hq _
    have hp2 := Real.sqrt_nonneg ((2 : ℝ) ^ j)
    have hs : (q ^ j * Real.sqrt ((2 : ℝ) ^ j)) ^ 2 = 1 := by
      rw [mul_pow, hsqrt, hpow]
    have hn : 0 ≤ q ^ j * Real.sqrt ((2 : ℝ) ^ j) :=
      mul_nonneg hp.le hp2
    nlinarith
  have hq2 : (q ^ j) ^ 2 = (1 / 2 : ℝ) ^ j := by
    rw [← pow_mul, Nat.mul_comm j 2, pow_mul]
    congr 1
    dsimp [q]
    field_simp
    nlinarith
  have hcs := edp079FractionH1_weighted_slope_le c (2 ^ j)
  have hreal : (1 / 2 : ℝ) ^ j *
      (∑ k ∈ Finset.range (2 ^ j), c (k + 1)) ^ 2 ≤
      2 * q ^ j *
        ∑ k ∈ Finset.range (2 ^ j), Real.sqrt ((k : ℝ) + 1) * c (k + 1) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hcs (sq_nonneg (q ^ j))
    push_cast at h
    rw [← hq2]
    calc
      _ ≤ (q ^ j) ^ 2 * (2 * Real.sqrt ((2 : ℝ) ^ j) *
          ∑ k ∈ Finset.range (2 ^ j), Real.sqrt ((k : ℝ) + 1) * c (k + 1) ^ 2) := h
      _ = 2 * q ^ j * (q ^ j * Real.sqrt ((2 : ℝ) ^ j)) *
          ∑ k ∈ Finset.range (2 ^ j), Real.sqrt ((k : ℝ) + 1) * c (k + 1) ^ 2 := by ring
      _ = _ := by rw [hroot]; ring
  have hfinite : (∑' m, edp079FractionH1SlopeKernel j m *
      ENNReal.ofReal (Real.sqrt (m + 1) * c (m + 1) ^ 2)) =
      ENNReal.ofReal (q ^ j *
        ∑ k ∈ Finset.range (2 ^ j), Real.sqrt ((k : ℝ) + 1) * c (k + 1) ^ 2) := by
    rw [tsum_eq_sum (s := Finset.range (2 ^ j))]
    · rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
      · apply Finset.sum_congr rfl
        intro m hm
        have hidx : m + 1 ≤ 2 ^ j := by
          have := Finset.mem_range.mp hm
          omega
        simp only [edp079FractionH1SlopeKernel, hidx, ↓reduceIte]
        rw [ENNReal.ofReal_mul (le_of_lt (pow_pos hq _))]
      · intro m hm
        positivity
    · intro m hm
      have hidx : ¬m + 1 ≤ 2 ^ j := by
        have h : ¬m < 2 ^ j := fun h => hm (Finset.mem_range.mpr h)
        omega
      simp [edp079FractionH1SlopeKernel, hidx]
  rw [hfinite, ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  convert hreal using 1; ring

/-- Dyadic Hardy estimate, valid even when either nonnegative series diverges. -/
theorem edp079FractionH1_dyadic_slope_series (c : ℕ → ℝ) :
    (∑' j, ENNReal.ofReal ((1 / 2 : ℝ) ^ j *
      (∑ k ∈ Finset.range (2 ^ j), c (k + 1)) ^ 2)) ≤
      ENNReal.ofReal (2 * Real.sqrt 2 / (Real.sqrt 2 - 1)) *
        ∑' m, ENNReal.ofReal (c (m + 1) ^ 2) := by
  have h := tsum_le_tsum (edp079FractionH1_dyadic_slope_point c)
  rw [ENNReal.tsum_mul_left] at h
  refine h.trans ?_
  calc
    _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal (1 / (1 - (Real.sqrt 2)⁻¹)) *
        ∑' m, ENNReal.ofReal (c (m + 1) ^ 2)) := by
          gcongr
          exact edp079FractionH1SlopeKernel_series c
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      have hs : 1 < Real.sqrt 2 := by
        have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
        have hp := Real.sqrt_nonneg 2
        nlinarith
      field_simp

/-- The boundary-slope series converges and satisfies Hardy's estimate for ℓ² data. -/
theorem edp079FractionH1_dyadic_slope_series_real
    (c : ℕ → ℝ) (hc : Summable (fun m => c (m + 1) ^ 2)) :
    Summable (fun j => (1 / 2 : ℝ) ^ j *
      (∑ k ∈ Finset.range (2 ^ j), c (k + 1)) ^ 2) ∧
    (∑' j, (1 / 2 : ℝ) ^ j *
      (∑ k ∈ Finset.range (2 ^ j), c (k + 1)) ^ 2) ≤
      (2 * Real.sqrt 2 / (Real.sqrt 2 - 1)) *
        ∑' m, c (m + 1) ^ 2 := by
  let f : ℕ → ℝ := fun j => (1 / 2 : ℝ) ^ j *
    (∑ k ∈ Finset.range (2 ^ j), c (k + 1)) ^ 2
  let g : ℕ → ℝ := fun m => c (m + 1) ^ 2
  let C : ℝ := 2 * Real.sqrt 2 / (Real.sqrt 2 - 1)
  have hf0 : ∀ j, 0 ≤ f j := by intro j; dsimp [f]; positivity
  have hg0 : ∀ m, 0 ≤ g m := by intro m; dsimp [g]; positivity
  have hC0 : 0 ≤ C := by
    dsimp [C]
    have hs : 1 < Real.sqrt 2 := by
      have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      have hp := Real.sqrt_nonneg 2
      nlinarith
    positivity
  have h := edp079FractionH1_dyadic_slope_series c
  change (∑' j, ENNReal.ofReal (f j)) ≤ ENNReal.ofReal C *
    ∑' m, ENNReal.ofReal (g m) at h
  have hgfin : (∑' m, ENNReal.ofReal (g m)) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hg0 hc]
    exact ENNReal.ofReal_ne_top
  have hfin : (∑' j, ENNReal.ofReal (f j)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgfin) h
  have hf : Summable f := by
    have hsum := ENNReal.summable_toReal hfin
    simpa only [ENNReal.toReal_ofReal (hf0 _)] using hsum
  constructor
  · exact hf
  · have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgfin) h
    rw [← ENNReal.ofReal_tsum_of_nonneg hf0 hf,
      ← ENNReal.ofReal_tsum_of_nonneg hg0 hc, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hC0,
      ENNReal.toReal_ofReal (tsum_nonneg hf0),
      ENNReal.toReal_ofReal (tsum_nonneg hg0)] at hreal
    exact hreal

/-- Both frequency kernels applied to the sine coefficients are controlled
by the physical gradient energy. No sine completeness is used here. -/
theorem edp079FractionH1_sine_frequency_series
    (L : ℝ) (hL : 0 < L)
    (u ux : ℝ → ℝ)
    (hu : ContinuousOn u (Set.uIcc 0 L))
    (hux : ContinuousOn ux (Set.uIcc 0 L))
    (hu' : ∀ x ∈ Set.Ioo 0 L, HasDerivAt u (ux x) x)
    (hu0 : u 0 = 0) (huL : u L = 0) :
    (∑' j, ∑' m, edp079FractionH1HighKernel j m *
      ENNReal.ofReal (edp079FractionH1SineCoefficient L u m ^ 2)) ≤
      ENNReal.ofReal ((4 / 3 : ℝ) * (L / Real.pi) ^ 2 *
        ∫ x in (0 : ℝ)..L, ux x ^ 2) ∧
    (∑' j, ∑' m, edp079FractionH1LowKernel j m *
      ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ 4 *
        edp079FractionH1SineCoefficient L u m ^ 2)) ≤
      ENNReal.ofReal ((4 / 3 : ℝ) * (L / Real.pi) ^ 2 *
        ∫ x in (0 : ℝ)..L, ux x ^ 2) := by
  let b : ℕ → ℝ := fun k => edp079FractionH1SineCoefficient L u (k - 1)
  have hb : ∀ m : ℕ, b (m + 1) = edp079FractionH1SineCoefficient L u m := by
    intro m
    simp [b]
  have hw := edp079FractionH1_sine_index_weighted_bessel L hL u ux hu hux hu' hu0 huL
  have hnonneg : ∀ m : ℕ, 0 ≤ (((m + 1 : ℕ) : ℝ)) ^ 2 *
      edp079FractionH1SineCoefficient L u m ^ 2 := by
    intro m
    positivity
  have henergy : (∑' m, ENNReal.ofReal ((((m + 1 : ℕ) : ℝ)) ^ 2 *
      edp079FractionH1SineCoefficient L u m ^ 2)) ≤
      ENNReal.ofReal ((L / Real.pi) ^ 2 * ∫ x in (0 : ℝ)..L, ux x ^ 2) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hw.1]
    exact ENNReal.ofReal_le_ofReal hw.2
  have hmul : ENNReal.ofReal (4 / 3 : ℝ) *
      (∑' m, ENNReal.ofReal ((((m + 1 : ℕ) : ℝ)) ^ 2 *
        edp079FractionH1SineCoefficient L u m ^ 2)) ≤
      ENNReal.ofReal (4 / 3 : ℝ) *
        ENNReal.ofReal ((L / Real.pi) ^ 2 * ∫ x in (0 : ℝ)..L, ux x ^ 2) := by
    gcongr
  rw [← ENNReal.ofReal_mul (by norm_num)] at hmul
  have hh := edp079FractionH1_high_frequency_series b
  have hl := edp079FractionH1_low_frequency_series b
  simp only [hb] at hh hl
  constructor
  · simpa only [mul_assoc] using hh.trans hmul
  · simpa only [mul_assoc] using hl.trans hmul

/-- Hardy's dyadic estimate for signed normalized sine-slope coefficients. -/
theorem edp079FractionH1_sine_signed_slope_series
    (L : ℝ) (hL : 0 < L)
    (u ux : ℝ → ℝ)
    (hu : ContinuousOn u (Set.uIcc 0 L))
    (hux : ContinuousOn ux (Set.uIcc 0 L))
    (hu' : ∀ x ∈ Set.Ioo 0 L, HasDerivAt u (ux x) x)
    (hu0 : u 0 = 0) (huL : u L = 0)
    (sgn : ℕ → ℝ) (hsgn : ∀ m : ℕ, (sgn (m + 1)) ^ 2 = 1) :
    let c : ℕ → ℝ := fun k => sgn k * Real.sqrt (2 / L) *
      ((k : ℝ) * Real.pi / L) * edp079FractionH1SineCoefficient L u (k - 1)
    Summable (fun j => (1 / 2 : ℝ) ^ j *
      (∑ k ∈ Finset.range (2 ^ j), c (k + 1)) ^ 2) ∧
    (∑' j, (1 / 2 : ℝ) ^ j *
      (∑ k ∈ Finset.range (2 ^ j), c (k + 1)) ^ 2) ≤
      (2 * Real.sqrt 2 / (Real.sqrt 2 - 1)) * (2 / L) *
        ∫ x in (0 : ℝ)..L, ux x ^ 2 := by
  dsimp only
  let c : ℕ → ℝ := fun k => sgn k * Real.sqrt (2 / L) *
      ((k : ℝ) * Real.pi / L) * edp079FractionH1SineCoefficient L u (k - 1)
  let f : ℕ → ℝ := fun m => (((m + 1 : ℕ) : ℝ) * Real.pi / L) ^ 2 *
      edp079FractionH1SineCoefficient L u m ^ 2
  have hw := edp079FractionH1_sine_weighted_bessel L hL u ux hu hux hu' hu0 huL
  change Summable f ∧ (∑' m, f m) ≤ _ at hw
  have hsqrt : (Real.sqrt (2 / L)) ^ 2 = 2 / L := Real.sq_sqrt (by positivity)
  have heq : ∀ m, c (m + 1) ^ 2 = (2 / L) * f m := by
    intro m
    dsimp [c, f]
    rw [mul_pow, mul_pow, mul_pow, hsgn, hsqrt]
    simp
    ring
  have hc : Summable (fun m => c (m + 1) ^ 2) := by
    convert hw.1.mul_left (2 / L) using 1
    funext m
    exact heq m
  have henergy : (∑' m, c (m + 1) ^ 2) ≤
      (2 / L) * ∫ x in (0 : ℝ)..L, ux x ^ 2 := by
    simp_rw [heq, tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hw.2 (by positivity)
  have hh := edp079FractionH1_dyadic_slope_series_real c hc
  constructor
  · exact hh.1
  · apply hh.2.trans
    have hcpos : 0 ≤ 2 * Real.sqrt 2 / (Real.sqrt 2 - 1) := by
      have hs : 1 < Real.sqrt 2 := by
        have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
        have hp := Real.sqrt_nonneg 2
        nlinarith
      positivity
    have h := mul_le_mul_of_nonneg_left henergy hcpos
    simpa only [mul_assoc] using h

/-- The left and right slopes of the sine truncations have summable dyadic
boundary costs, both controlled by the gradient energy. -/
theorem edp079FractionH1_sine_boundary_slope_series
    (L : ℝ) (hL : 0 < L)
    (u ux : ℝ → ℝ)
    (hu : ContinuousOn u (Set.uIcc 0 L))
    (hux : ContinuousOn ux (Set.uIcc 0 L))
    (hu' : ∀ x ∈ Set.Ioo 0 L, HasDerivAt u (ux x) x)
    (hu0 : u 0 = 0) (huL : u L = 0) :
    let b := edp079FractionH1SineCoefficient L u
    Summable (fun j => (1 / 2 : ℝ) ^ j *
      (deriv (edp079FractionH1SineTruncation L (2 ^ j) b) 0) ^ 2) ∧
    (∑' j, (1 / 2 : ℝ) ^ j *
      (deriv (edp079FractionH1SineTruncation L (2 ^ j) b) 0) ^ 2) ≤
      (2 * Real.sqrt 2 / (Real.sqrt 2 - 1)) * (2 / L) *
        ∫ x in (0 : ℝ)..L, ux x ^ 2 ∧
    Summable (fun j => (1 / 2 : ℝ) ^ j *
      (deriv (edp079FractionH1SineTruncation L (2 ^ j) b) L) ^ 2) ∧
    (∑' j, (1 / 2 : ℝ) ^ j *
      (deriv (edp079FractionH1SineTruncation L (2 ^ j) b) L) ^ 2) ≤
      (2 * Real.sqrt 2 / (Real.sqrt 2 - 1)) * (2 / L) *
        ∫ x in (0 : ℝ)..L, ux x ^ 2 := by
  dsimp only
  let b := edp079FractionH1SineCoefficient L u
  let cl : ℕ → ℝ := fun k => (1 : ℝ) * Real.sqrt (2 / L) *
    ((k : ℝ) * Real.pi / L) * b (k - 1)
  let cr : ℕ → ℝ := fun k => (-1 : ℝ) ^ k * Real.sqrt (2 / L) *
    ((k : ℝ) * Real.pi / L) * b (k - 1)
  have hl := edp079FractionH1_sine_signed_slope_series L hL u ux hu hux hu' hu0 huL
    (fun _ => 1) (by simp)
  have hr := edp079FractionH1_sine_signed_slope_series L hL u ux hu hux hu' hu0 huL
    (fun k => (-1 : ℝ) ^ k) (by
      intro m
      rw [← pow_mul]
      simp)
  change Summable (fun j => (1 / 2 : ℝ) ^ j *
    (∑ k ∈ Finset.range (2 ^ j), cl (k + 1)) ^ 2) ∧
    (∑' j, (1 / 2 : ℝ) ^ j *
      (∑ k ∈ Finset.range (2 ^ j), cl (k + 1)) ^ 2) ≤ _ at hl
  change Summable (fun j => (1 / 2 : ℝ) ^ j *
    (∑ k ∈ Finset.range (2 ^ j), cr (k + 1)) ^ 2) ∧
    (∑' j, (1 / 2 : ℝ) ^ j *
      (∑ k ∈ Finset.range (2 ^ j), cr (k + 1)) ^ 2) ≤ _ at hr
  have hel : ∀ j, (∑ k ∈ Finset.range (2 ^ j), cl (k + 1)) =
      deriv (edp079FractionH1SineTruncation L (2 ^ j) b) 0 := by
    intro j
    rw [edp079FractionH1_sine_truncation_left_slope]
    apply Finset.sum_congr rfl
    intro m hm
    simp only [cl, Nat.add_sub_cancel]
    ring
  have her : ∀ j, (∑ k ∈ Finset.range (2 ^ j), cr (k + 1)) =
      deriv (edp079FractionH1SineTruncation L (2 ^ j) b) L := by
    intro j
    rw [edp079FractionH1_sine_truncation_right_slope L hL]
    apply Finset.sum_congr rfl
    intro m hm
    simp only [cr, Nat.add_sub_cancel]
    ring
  simp_rw [hel] at hl
  simp_rw [her] at hr
  exact ⟨hl.1, hl.2, hr.1, hr.2⟩

/-- Odd extension, used to connect sine coefficients to Fourier coefficients. -/
noncomputable def edp079FractionH1OddExtension (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 0 then -u (-x) else u x

theorem edp079FractionH1_oddExtension_continuous
    (u : ℝ → ℝ) (hu : Continuous u) (hu0 : u 0 = 0) :
    Continuous (edp079FractionH1OddExtension u) := by
  unfold edp079FractionH1OddExtension
  apply Continuous.if_le (hu.comp continuous_neg).neg hu continuous_id continuous_const
  intro x hx
  have : x = 0 := by simpa using hx
  simp [this, hu0]

theorem edp079FractionH1_oddExtension_neg (u : ℝ → ℝ) (hu0 : u 0 = 0) (x : ℝ) :
    edp079FractionH1OddExtension u (-x) = -edp079FractionH1OddExtension u x := by
  unfold edp079FractionH1OddExtension
  by_cases hx : x < 0
  · have hn : ¬-x ≤ 0 := by linarith
    have hp : x ≤ 0 := by linarith
    simp [hn, hp]
  · by_cases hx0 : x = 0
    · simp [hx0, hu0]
    · have hx' : 0 < x := lt_of_le_of_ne (le_of_not_gt hx) (Ne.symm hx0)
      have hp : ¬x ≤ 0 := by linarith
      have hn : -x ≤ 0 := by linarith
      simp [hn, hp]

theorem edp079FractionH1_oddExtension_sq_integral
    (u : ℝ → ℝ) (hu : Continuous u) (hu0 : u 0 = 0)
    (L : ℝ) (hL : 0 < L) :
    (∫ x in -L..L, (edp079FractionH1OddExtension u x) ^ 2) =
      2 * ∫ x in (0 : ℝ)..L, (u x) ^ 2 := by
  have ho : Continuous (edp079FractionH1OddExtension u) :=
    edp079FractionH1_oddExtension_continuous u hu hu0
  have hi1 : IntervalIntegrable (fun x => edp079FractionH1OddExtension u x ^ 2)
      volume (-L) 0 := (ho.pow 2).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x => edp079FractionH1OddExtension u x ^ 2)
      volume 0 L := (ho.pow 2).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hpos : (∫ x in (0 : ℝ)..L, edp079FractionH1OddExtension u x ^ 2) =
      ∫ x in (0 : ℝ)..L, u x ^ 2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (le_of_lt hL)] at hx
    have hx0 : 0 ≤ x := hx.1
    by_cases h : x = 0
    · simp [h, edp079FractionH1OddExtension, hu0]
    · have hx' : 0 < x := lt_of_le_of_ne hx0 (Ne.symm h)
      have hp : ¬x ≤ 0 := by linarith
      simp [edp079FractionH1OddExtension, hp]
  have hneg : (∫ x in -L..(0 : ℝ), edp079FractionH1OddExtension u x ^ 2) =
      ∫ x in (0 : ℝ)..L, edp079FractionH1OddExtension u x ^ 2 := by
    have he := intervalIntegral.integral_comp_neg
      (fun x : ℝ => edp079FractionH1OddExtension u x ^ 2) (a := 0) (b := L)
    simp only [neg_zero] at he
    have hf : (fun x : ℝ => edp079FractionH1OddExtension u (-x) ^ 2) =
        fun x => edp079FractionH1OddExtension u x ^ 2 := by
      funext x
      rw [edp079FractionH1_oddExtension_neg u hu0 x, neg_sq]
    rw [hf] at he
    exact he.symm
  rw [hneg, hpos]
  ring

/-- Parseval for the odd extension on `[-L,L]`; identifying its Fourier
coefficients with the sine coefficients is a separate step. -/
theorem edp079FractionH1_oddExtension_fourier_parseval
    (u : ℝ → ℝ) (hu : Continuous u) (hu0 : u 0 = 0)
    (L : ℝ) (hL : 0 < L) :
    HasSum (fun i : ℤ =>
      ‖fourierCoeffOn (show -L < L by linarith)
        (fun x => (edp079FractionH1OddExtension u x : ℂ)) i‖ ^ 2)
      ((1 / L) * ∫ x in (0 : ℝ)..L, (u x) ^ 2) := by
  have ho : Continuous (edp079FractionH1OddExtension u) :=
    edp079FractionH1_oddExtension_continuous u hu hu0
  have hc : Continuous (fun x => (edp079FractionH1OddExtension u x : ℂ)) :=
    Complex.continuous_ofReal.comp ho
  have hab : -L < L := by linarith
  have hm : MemLp (fun x => (edp079FractionH1OddExtension u x : ℂ)) 2
      (volume.restrict (Set.Ioc (-L) L)) := by
    rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
    have hcont : Continuous (fun x : ℝ => ‖(edp079FractionH1OddExtension u x : ℂ)‖ ^ 2) :=
      hc.norm.pow 2
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hs := hasSum_sq_fourierCoeffOn hab hm
  have hnorm : (fun x : ℝ => ‖(edp079FractionH1OddExtension u x : ℂ)‖ ^ 2) =
      fun x => edp079FractionH1OddExtension u x ^ 2 := by
    funext x
    simp [Complex.norm_real, sq_abs]
  rw [hnorm, edp079FractionH1_oddExtension_sq_integral u hu hu0 L hL] at hs
  have hL0 : L ≠ 0 := ne_of_gt hL
  convert hs using 1
  simp only [smul_eq_mul]
  field_simp
  ring

/-- A function continuous on the closed interval has a continuous extension
obtained by clamping the argument to the interval. -/
theorem edp079FractionH1_interval_continuous_extension
    (u : ℝ → ℝ) (L : ℝ) (hL : 0 < L)
    (hu : ContinuousOn u (Set.uIcc 0 L)) :
    ∃ v : ℝ → ℝ, Continuous v ∧ ∀ x ∈ Set.Icc (0 : ℝ) L, v x = u x := by
  let r : ℝ → ℝ := fun x => min L (max 0 x)
  have hr : Continuous r := continuous_const.min (continuous_const.max continuous_id)
  have hm : Set.MapsTo r Set.univ (Set.uIcc 0 L) := by
    intro x hx
    rw [Set.uIcc_of_le hL.le]
    constructor
    · dsimp [r]
      exact le_min hL.le (le_max_left _ _)
    · exact min_le_left _ _
  refine ⟨u ∘ r, hu.comp_continuous hr (fun x => hm (Set.mem_univ x)), ?_⟩
  intro x hx
  dsimp [r]
  rw [max_eq_right hx.1, min_eq_right hx.2]

/-- The complex Parseval identity is available for interval-continuous
functions via a continuous extension. -/
theorem edp079FractionH1_interval_odd_fourier_parseval
    (u : ℝ → ℝ) (L : ℝ) (hL : 0 < L)
    (hu : ContinuousOn u (Set.uIcc 0 L)) (hu0 : u 0 = 0) :
    ∃ v : ℝ → ℝ, Continuous v ∧
      (∀ x ∈ Set.Icc (0 : ℝ) L, v x = u x) ∧
      HasSum (fun i : ℤ =>
        ‖fourierCoeffOn (show -L < L by linarith)
          (fun x => (edp079FractionH1OddExtension v x : ℂ)) i‖ ^ 2)
        ((1 / L) * ∫ x in (0 : ℝ)..L, (u x) ^ 2) := by
  obtain ⟨v, hv, heq⟩ := edp079FractionH1_interval_continuous_extension u L hL hu
  have hv0 : v 0 = 0 := by
    rw [heq 0 ⟨le_rfl, hL.le⟩, hu0]
  have hi : (∫ x in (0 : ℝ)..L, v x ^ 2) =
      ∫ x in (0 : ℝ)..L, u x ^ 2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hL.le] at hx
    change v x ^ 2 = u x ^ 2
    rw [heq x hx]
  refine ⟨v, hv, heq, ?_⟩
  simpa only [hi] using edp079FractionH1_oddExtension_fourier_parseval v hv hv0 L hL

theorem edp079FractionH1_odd_integral_zero
    (f : ℝ → ℝ) (hf : Continuous f) (hodd : ∀ x, f (-x) = -f x) (L : ℝ) :
    (∫ x in -L..L, f x) = 0 := by
  have hl : IntervalIntegrable f volume (-L) 0 := hf.intervalIntegrable _ _
  have hr : IntervalIntegrable f volume 0 L := hf.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hl hr]
  have h := intervalIntegral.integral_comp_neg f (a := 0) (b := L)
  simp only [neg_zero] at h
  have heq : (fun x => f (-x)) = fun x => -f x := funext hodd
  rw [heq, intervalIntegral.integral_neg] at h
  linarith

theorem edp079FractionH1_even_integral_double
    (f : ℝ → ℝ) (hf : Continuous f) (heven : ∀ x, f (-x) = f x) (L : ℝ) :
    (∫ x in -L..L, f x) = 2 * ∫ x in (0 : ℝ)..L, f x := by
  have hl : IntervalIntegrable f volume (-L) 0 := hf.intervalIntegrable _ _
  have hr : IntervalIntegrable f volume 0 L := hf.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hl hr]
  have h := intervalIntegral.integral_comp_neg f (a := 0) (b := L)
  simp only [neg_zero] at h
  have heq : (fun x => f (-x)) = f := funext heven
  rw [heq] at h
  linarith

/-- The cosine part of the Fourier integral of an odd extension vanishes. -/
theorem edp079FractionH1_oddExtension_cos_integral
    (u : ℝ → ℝ) (hu : Continuous u) (hu0 : u 0 = 0) (L freq : ℝ) :
    (∫ x in -L..L, edp079FractionH1OddExtension u x * Real.cos (freq * x)) = 0 := by
  apply edp079FractionH1_odd_integral_zero
  · exact (edp079FractionH1_oddExtension_continuous u hu hu0).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  · intro x
    rw [edp079FractionH1_oddExtension_neg u hu0 x]
    simp

/-- The sine part reduces to twice the integral on the original interval. -/
theorem edp079FractionH1_oddExtension_sin_integral
    (u : ℝ → ℝ) (hu : Continuous u) (hu0 : u 0 = 0)
    (L freq : ℝ) (hL : 0 ≤ L) :
    (∫ x in -L..L, edp079FractionH1OddExtension u x * Real.sin (freq * x)) =
      2 * ∫ x in (0 : ℝ)..L, u x * Real.sin (freq * x) := by
  have h := edp079FractionH1_even_integral_double
    (fun x => edp079FractionH1OddExtension u x * Real.sin (freq * x))
    ((edp079FractionH1_oddExtension_continuous u hu hu0).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))) (by
        intro x
        rw [edp079FractionH1_oddExtension_neg u hu0 x]
        simp) L
  have hp : (∫ x in (0 : ℝ)..L,
      edp079FractionH1OddExtension u x * Real.sin (freq * x)) =
      ∫ x in (0 : ℝ)..L, u x * Real.sin (freq * x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hL] at hx
    by_cases h : x ≤ 0
    · have hx' : x = 0 := by linarith [hx.1]
      simp [hx', edp079FractionH1OddExtension, hu0]
    · simp [edp079FractionH1OddExtension, h]
  rw [hp] at h
  exact h

theorem edp079FractionH1_oddExtension_fourier_zero
    (u : ℝ → ℝ) (hu : Continuous u) (hu0 : u 0 = 0) (L : ℝ) (hL : 0 < L) :
    fourierCoeffOn (show -L < L by linarith)
      (fun x => (edp079FractionH1OddExtension u x : ℂ)) 0 = 0 := by
  have ho : Continuous (edp079FractionH1OddExtension u) :=
    edp079FractionH1_oddExtension_continuous u hu hu0
  have hz : (∫ x in -L..L, edp079FractionH1OddExtension u x) = 0 :=
    edp079FractionH1_odd_integral_zero _ ho (edp079FractionH1_oddExtension_neg u hu0) L
  rw [fourierCoeffOn_eq_integral]
  simp only [neg_zero, fourier_zero, one_smul]
  rw [intervalIntegral.integral_ofReal, hz]
  simp

/-- Exact Fourier coefficients of the odd extension at every integer frequency. -/
theorem edp079FractionH1_oddExtension_fourier_coefficient
    (u : ℝ → ℝ) (hu : Continuous u) (hu0 : u 0 = 0)
    (L : ℝ) (hL : 0 < L) (n : ℤ) :
    fourierCoeffOn (show -L < L by linarith)
      (fun x => (edp079FractionH1OddExtension u x : ℂ)) n =
      -Complex.I * ((∫ x in (0 : ℝ)..L,
        u x * Real.sin (((n : ℝ) * Real.pi / L) * x) : ℝ) : ℂ) / (L : ℂ) := by
  have hL0 : L ≠ 0 := ne_of_gt hL
  let F := edp079FractionH1OddExtension u
  let freq : ℝ := (n : ℝ) * Real.pi / L
  have hF : Continuous F := edp079FractionH1_oddExtension_continuous u hu hu0
  have hc : Continuous (fun x : ℝ => F x * Real.cos (freq * x)) :=
    hF.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hs : Continuous (fun x : ℝ => F x * Real.sin (freq * x)) :=
    hF.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hcos : (∫ x in -L..L, F x * Real.cos (freq * x)) = 0 :=
    edp079FractionH1_oddExtension_cos_integral u hu hu0 L freq
  have hsin : (∫ x in -L..L, F x * Real.sin (freq * x)) =
      2 * ∫ x in (0 : ℝ)..L, u x * Real.sin (freq * x) :=
    edp079FractionH1_oddExtension_sin_integral u hu hu0 L freq hL.le
  rw [fourierCoeffOn_eq_integral]
  have hpoint : ∀ x : ℝ,
      fourier (-n) (x : AddCircle (L - -L)) • ((F x : ℝ) : ℂ) =
        ((F x * Real.cos (freq * x) : ℝ) : ℂ) -
        Complex.I * ((F x * Real.sin (freq * x) : ℝ) : ℂ) := by
    intro x
    rw [fourier_coe_apply]
    have hexp : 2 * ↑Real.pi * Complex.I * ↑(-n) * ↑x / ↑(L - -L) =
        ((-(freq * x) : ℝ) : ℂ) * Complex.I := by
      dsimp [freq]
      push_cast
      field_simp
      ring
    rw [hexp, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, smul_eq_mul]
    push_cast
    ring
  change ((1 / (L - -L) : ℝ) • ∫ x in -L..L,
    fourier (-n) (x : AddCircle (L - -L)) • ((F x : ℝ) : ℂ)) =
      -Complex.I * ((∫ x in (0 : ℝ)..L, u x * Real.sin (freq * x) : ℝ) : ℂ) / L
  simp_rw [hpoint]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, hcos, hsin]
  · simp only [Complex.ofReal_zero, Complex.ofReal_mul, Complex.ofReal_ofNat, zero_sub,
      Complex.real_smul]
    push_cast
    field_simp
    ring
  · exact (Complex.continuous_ofReal.comp hc).intervalIntegrable _ _
  · exact (continuous_const.mul (Complex.continuous_ofReal.comp hs)).intervalIntegrable _ _

theorem edp079FractionH1_oddExtension_fourier_neg
    (u : ℝ → ℝ) (hu : Continuous u) (hu0 : u 0 = 0)
    (L : ℝ) (hL : 0 < L) (n : ℤ) :
    fourierCoeffOn (show -L < L by linarith)
      (fun x => (edp079FractionH1OddExtension u x : ℂ)) (-n) =
    -fourierCoeffOn (show -L < L by linarith)
      (fun x => (edp079FractionH1OddExtension u x : ℂ)) n := by
  rw [edp079FractionH1_oddExtension_fourier_coefficient u hu hu0 L hL (-n),
    edp079FractionH1_oddExtension_fourier_coefficient u hu hu0 L hL n]
  simp only [Int.cast_neg, neg_mul, neg_div, Real.sin_neg, mul_neg,
    intervalIntegral.integral_neg, Complex.ofReal_neg]

theorem edp079FractionH1_oddExtension_fourier_sq
    (u : ℝ → ℝ) (hu : Continuous u) (hu0 : u 0 = 0)
    (L : ℝ) (hL : 0 < L) (m : ℕ) :
    ‖fourierCoeffOn (show -L < L by linarith)
      (fun x => (edp079FractionH1OddExtension u x : ℂ)) (m + 1 : ℤ)‖ ^ 2 =
    (edp079FractionH1SineCoefficient L u m) ^ 2 / (2 * L) := by
  have hL0 : L ≠ 0 := ne_of_gt hL
  let a : ℝ := ∫ x in (0 : ℝ)..L,
    u x * Real.sin (((((m + 1 : ℕ) : ℝ)) * Real.pi / L) * x)
  have ha : edp079FractionH1SineCoefficient L u m = Real.sqrt (2 / L) * a := by
    unfold edp079FractionH1SineCoefficient edp079FractionH1Coefficient
      edp079FractionH1Sine
    have heq : (fun x : ℝ => u x * (Real.sqrt (2 / L) *
        Real.sin (((((m + 1 : ℕ) : ℝ)) * Real.pi / L) * x))) =
        fun x => Real.sqrt (2 / L) * (u x *
          Real.sin (((((m + 1 : ℕ) : ℝ)) * Real.pi / L) * x)) := by
      funext x
      ring
    rw [heq, intervalIntegral.integral_const_mul]
  rw [edp079FractionH1_oddExtension_fourier_coefficient u hu hu0 L hL, ha]
  have hs : (Real.sqrt (2 / L)) ^ 2 = 2 / L := Real.sq_sqrt (by positivity)
  have hint : (∫ x in (0 : ℝ)..L,
      u x * Real.sin (((((m + 1 : ℤ) : ℝ) * Real.pi / L) * x))) = a := by
    simp [a]
  rw [hint]
  simp only [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, div_pow, sq_abs, mul_pow, hs]
  field_simp

theorem edp079FractionH1_sine_parseval_global
    (u : ℝ → ℝ) (hu : Continuous u) (hu0 : u 0 = 0)
    (L : ℝ) (hL : 0 < L) :
    HasSum (fun m => edp079FractionH1SineCoefficient L u m ^ 2)
      (∫ x in (0 : ℝ)..L, u x ^ 2) := by
  let z : ℤ → ℝ := fun n =>
    ‖fourierCoeffOn (show -L < L by linarith)
      (fun x => (edp079FractionH1OddExtension u x : ℂ)) n‖ ^ 2
  have hz0 : z 0 = 0 := by
    simp [z, edp079FractionH1_oddExtension_fourier_zero u hu hu0 L hL]
  have hzneg : ∀ n : ℤ, z (-n) = z n := by
    intro n
    simp [z, edp079FractionH1_oddExtension_fourier_neg u hu hu0 L hL n]
  have hs := (edp079FractionH1_oddExtension_fourier_parseval u hu hu0 L hL).nat_add_neg
  change HasSum (fun n : ℕ => z n + z (-n))
    ((1 / L) * (∫ x in (0 : ℝ)..L, u x ^ 2) + z 0) at hs
  simp only [hz0, add_zero, hzneg, ← two_mul] at hs
  have hshift := (hasSum_nat_add_iff' 1).2 hs
  simp only [Finset.sum_range_one] at hshift
  have hshift' : HasSum (fun n : ℕ => 2 * z (↑(n + 1)))
      ((1 / L) * ∫ x in (0 : ℝ)..L, u x ^ 2) := by
    simpa [hz0] using hshift
  have hpoint : ∀ m : ℕ, 2 * z (↑(m + 1)) =
      (1 / L) * (edp079FractionH1SineCoefficient L u m ^ 2) := by
    intro m
    dsimp [z]
    rw [edp079FractionH1_oddExtension_fourier_sq u hu hu0 L hL m]
    have hL0 : L ≠ 0 := ne_of_gt hL
    field_simp
  have hscaled : HasSum
      (fun m => (1 / L) * (edp079FractionH1SineCoefficient L u m ^ 2))
      ((1 / L) * ∫ x in (0 : ℝ)..L, u x ^ 2) := by
    convert hshift' using 1
    funext m
    simpa using (hpoint m).symm
  have h := hscaled.mul_left L
  have hL0 : L ≠ 0 := ne_of_gt hL
  simpa [mul_assoc, hL0] using h

/-- Parseval for normalized sine coefficients of an interval-continuous function. -/
theorem edp079FractionH1_sine_parseval
    (u : ℝ → ℝ) (L : ℝ) (hL : 0 < L)
    (hu : ContinuousOn u (Set.uIcc 0 L)) (hu0 : u 0 = 0) :
    HasSum (fun m => edp079FractionH1SineCoefficient L u m ^ 2)
      (∫ x in (0 : ℝ)..L, u x ^ 2) := by
  obtain ⟨v, hv, heq⟩ := edp079FractionH1_interval_continuous_extension u L hL hu
  have hv0 : v 0 = 0 := by rw [heq 0 ⟨le_rfl, hL.le⟩, hu0]
  have hi : (∫ x in (0 : ℝ)..L, v x ^ 2) =
      ∫ x in (0 : ℝ)..L, u x ^ 2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hL.le] at hx
    change v x ^ 2 = u x ^ 2
    rw [heq x hx]
  have hc : ∀ m, edp079FractionH1SineCoefficient L v m =
      edp079FractionH1SineCoefficient L u m := by
    intro m
    unfold edp079FractionH1SineCoefficient edp079FractionH1Coefficient
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hL.le] at hx
    change v x * edp079FractionH1Sine L m x =
      u x * edp079FractionH1Sine L m x
    rw [heq x hx]
  have hs := edp079FractionH1_sine_parseval_global v hv hv0 L hL
  simpa only [hc, hi] using hs

/-- The physical `L²` truncation error is exactly the sine coefficient tail. -/
theorem edp079FractionH1_sine_truncation_residual
    (L : ℝ) (hL : 0 < L)
    (u : ℝ → ℝ) (hu : ContinuousOn u (Set.uIcc 0 L)) (hu0 : u 0 = 0)
    (M : ℕ) :
    (∫ x in (0 : ℝ)..L,
      (u x - edp079FractionH1SineTruncation L M
        (edp079FractionH1SineCoefficient L u) x) ^ 2) =
      ∑' m, edp079FractionH1SineCoefficient L u (m + M) ^ 2 := by
  let e := edp079FractionH1Sine L
  let b := edp079FractionH1SineCoefficient L u
  let p := edp079FractionH1SineTruncation L M b
  have he : ∀ m, Continuous (e m) := by
    intro m
    change Continuous (edp079FractionH1Sine L m)
    unfold edp079FractionH1Sine
    fun_prop
  have hp : Continuous p := by
    change Continuous (fun x => ∑ m ∈ Finset.range M, b m * e m x)
    exact continuous_finsetSum _ (fun m hm => (he m).const_mul _)
  have hi : ∀ m ∈ Finset.range M, IntervalIntegrable
      (fun x => b m * (u x * e m x)) volume 0 L := by
    intro m hm
    exact ((hu.mul (he m).continuousOn).const_mul _).intervalIntegrable
  have heq : (fun x => u x * p x) = fun x =>
      ∑ m ∈ Finset.range M, b m * (u x * e m x) := by
    funext x
    simp only [p, edp079FractionH1SineTruncation, edp079FractionH1Truncation, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    ring
  have hcross : (∫ x in (0 : ℝ)..L, u x * p x) =
      ∑ m ∈ Finset.range M, b m ^ 2 := by
    rw [heq, intervalIntegral.integral_finsetSum hi]
    apply Finset.sum_congr rfl
    intro m hm
    rw [intervalIntegral.integral_const_mul]
    change b m * b m = b m ^ 2
    ring
  have hp2 := edp079FractionH1_sine_truncation_sq L hL M b
  change (∫ x in (0 : ℝ)..L, p x ^ 2) = _ at hp2
  have hu2 : IntervalIntegrable (fun x => u x ^ 2) volume 0 L :=
    (hu.pow 2).intervalIntegrable
  have hp2i : IntervalIntegrable (fun x => p x ^ 2) volume 0 L :=
    (hp.continuousOn.pow 2).intervalIntegrable
  have hcrossi : IntervalIntegrable (fun x => u x * p x) volume 0 L :=
    (hu.mul hp.continuousOn).intervalIntegrable
  have hsquare : (fun x => (u x - p x) ^ 2) =
      fun x => u x ^ 2 + p x ^ 2 - 2 * (u x * p x) := by
    funext x
    ring
  have hs := edp079FractionH1_sine_parseval u L hL hu hu0
  have ht := hs.summable.sum_add_tsum_nat_add M
  rw [hs.tsum_eq] at ht
  change (∫ x in (0 : ℝ)..L, (u x - p x) ^ 2) =
    ∑' m, b (m + M) ^ 2
  rw [hsquare, intervalIntegral.integral_sub (hu2.add hp2i) (hcrossi.const_mul 2),
    intervalIntegral.integral_add hu2 hp2i, intervalIntegral.integral_const_mul,
    hcross, hp2]
  change _ = _ at ht
  linarith

theorem edp079FractionH1_sine_truncation_second
    (L : ℝ) (M : ℕ) (b : ℕ → ℝ) (x : ℝ) :
    deriv (deriv (edp079FractionH1SineTruncation L M b)) x =
      ∑ m ∈ Finset.range M,
        (-(((((m + 1 : ℕ) : ℝ) * Real.pi / L)) ^ 2) * b m) *
          edp079FractionH1Sine L m x := by
  have hfirst : deriv (edp079FractionH1SineTruncation L M b) =
      fun x => ∑ m ∈ Finset.range M, b m * (Real.sqrt (2 / L) *
        ((((m + 1 : ℕ) : ℝ) * Real.pi / L) *
          Real.cos ((((m + 1 : ℕ) : ℝ) * Real.pi / L) * x))) := by
    funext y
    exact (edp079FractionH1_sine_truncation_hasDerivAt L M b y).deriv
  rw [hfirst]
  have hd : HasDerivAt
      (fun x => ∑ m ∈ Finset.range M, b m * (Real.sqrt (2 / L) *
        ((((m + 1 : ℕ) : ℝ) * Real.pi / L) *
          Real.cos ((((m + 1 : ℕ) : ℝ) * Real.pi / L) * x))))
      (∑ m ∈ Finset.range M,
        (-(((((m + 1 : ℕ) : ℝ) * Real.pi / L)) ^ 2) * b m) *
          edp079FractionH1Sine L m x) x := by
    apply HasDerivAt.fun_sum
    intro m hm
    have h := (((hasDerivAt_id x).const_mul
      (((m + 1 : ℕ) : ℝ) * Real.pi / L)).cos).const_mul
      (b m * Real.sqrt (2 / L) * (((m + 1 : ℕ) : ℝ) * Real.pi / L))
    convert h using 1
    · funext y
      simp only [id_eq]
      ring
    · simp only [id_eq, mul_one, edp079FractionH1Sine]
      ring
  rw [hd.deriv]

/-- Exact bending energy of a finite sine truncation. -/
theorem edp079FractionH1_sine_truncation_second_sq
    (L : ℝ) (hL : 0 < L) (M : ℕ) (b : ℕ → ℝ) :
    (∫ x in (0 : ℝ)..L,
      (deriv (deriv (edp079FractionH1SineTruncation L M b)) x) ^ 2) =
      ∑ m ∈ Finset.range M,
        (((m + 1 : ℕ) : ℝ) * Real.pi / L) ^ 4 * b m ^ 2 := by
  let c : ℕ → ℝ := fun m => -((((m + 1 : ℕ) : ℝ) * Real.pi / L) ^ 2) * b m
  have hfun : deriv (deriv (edp079FractionH1SineTruncation L M b)) =
      edp079FractionH1SineTruncation L M c := by
    funext x
    rw [edp079FractionH1_sine_truncation_second]
    rfl
  rw [hfun, edp079FractionH1_sine_truncation_sq L hL]
  apply Finset.sum_congr rfl
  intro m hm
  dsimp [c]
  ring

theorem edp079FractionH1_integral_three_square
    (L : ℝ) (hL : 0 ≤ L)
    (a b c : ℝ → ℝ) (ha : ContinuousOn a (Set.uIcc 0 L))
    (hb : ContinuousOn b (Set.uIcc 0 L)) (hc : ContinuousOn c (Set.uIcc 0 L)) :
    (∫ x in (0 : ℝ)..L, (a x + b x + c x) ^ 2) ≤
      3 * ((∫ x in (0 : ℝ)..L, a x ^ 2) +
        (∫ x in (0 : ℝ)..L, b x ^ 2) +
        (∫ x in (0 : ℝ)..L, c x ^ 2)) := by
  have hl : IntervalIntegrable (fun x => (a x + b x + c x) ^ 2) volume 0 L :=
    ((ha.add hb |>.add hc).pow 2).intervalIntegrable
  have ha2 : IntervalIntegrable (fun x => a x ^ 2) volume 0 L := (ha.pow 2).intervalIntegrable
  have hb2 : IntervalIntegrable (fun x => b x ^ 2) volume 0 L := (hb.pow 2).intervalIntegrable
  have hc2 : IntervalIntegrable (fun x => c x ^ 2) volume 0 L := (hc.pow 2).intervalIntegrable
  have hr : IntervalIntegrable (fun x => 3 * (a x ^ 2 + b x ^ 2 + c x ^ 2))
      volume 0 L := ((ha2.add hb2).add hc2).const_mul 3
  have h := intervalIntegral.integral_mono_on hL hl hr (by
    intro x hx
    nlinarith [sq_nonneg (a x - b x), sq_nonneg (a x - c x), sq_nonneg (b x - c x)])
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (ha2.add hb2) hc2,
    intervalIntegral.integral_add ha2 hb2] at h
  exact h

theorem edp079FractionH1ClampedLift_second
    (δ L : ℝ) (hδ : 0 < δ) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (x : ℝ) :
    deriv (deriv (edp079FractionH1ClampedLift δ L f)) x =
      deriv (deriv f) x - deriv f 0 * edp079FractionH1BoundarySecond δ x -
        deriv f L * (-edp079FractionH1BoundarySecond δ (L - x)) := by
  have hfirst : deriv (edp079FractionH1ClampedLift δ L f) =
      fun x => deriv f x - deriv f 0 * edp079FractionH1BoundaryDeriv δ x -
        deriv f L * edp079FractionH1BoundaryDeriv δ (L - x) := by
    funext y
    exact (edp079FractionH1ClampedLift_hasDerivAt hδ L f hf y).deriv
  rw [hfirst]
  have h := (((hf.differentiable_deriv_two x).hasDerivAt).sub
    ((edp079FractionH1BoundaryDeriv_hasDerivAt hδ x).const_mul (deriv f 0))).sub
    ((edp079FractionH1BoundaryRightDeriv_hasDerivAt hδ L x).const_mul (deriv f L))
  exact h.deriv

/-- Cost of correcting both boundary slopes in the displacement error. -/
theorem edp079FractionH1ClampedLift_error_bound
    (δ L : ℝ) (hδ : 0 < δ) (hδL : δ ≤ L)
    (u f : ℝ → ℝ) (hu : ContinuousOn u (Set.uIcc 0 L)) (hf : ContDiff ℝ 2 f) :
    (∫ x in (0 : ℝ)..L, (u x - edp079FractionH1ClampedLift δ L f x) ^ 2) ≤
      3 * (∫ x in (0 : ℝ)..L, (u x - f x) ^ 2) +
        (δ ^ 3 / 84) * ((deriv f 0) ^ 2 + (deriv f L) ^ 2) := by
  have hL : 0 ≤ L := le_trans hδ.le hδL
  have hleft := (edp079FractionH1Boundary_contDiff hδ).continuous
  have hright := (edp079FractionH1BoundaryRight_contDiff hδ L).continuous
  have h := edp079FractionH1_integral_three_square L hL (fun x => u x - f x)
    (fun x => deriv f 0 * edp079FractionH1Boundary δ x)
    (fun x => deriv f L * edp079FractionH1BoundaryRight δ L x)
    (hu.sub hf.continuous.continuousOn)
    (hleft.const_mul _).continuousOn (hright.const_mul _).continuousOn
  have hl : (∫ x in (0 : ℝ)..L,
      (deriv f 0 * edp079FractionH1Boundary δ x) ^ 2) =
      (deriv f 0) ^ 2 * (δ ^ 3 / 252) := by
    simp only [mul_pow, intervalIntegral.integral_const_mul,
      edp079FractionH1Boundary_sq_integral hδ hδL]
  have hr : (∫ x in (0 : ℝ)..L,
      (deriv f L * edp079FractionH1BoundaryRight δ L x) ^ 2) =
      (deriv f L) ^ 2 * (δ ^ 3 / 252) := by
    simp only [mul_pow, intervalIntegral.integral_const_mul,
      edp079FractionH1BoundaryRight_sq_integral hδ hδL]
  rw [hl, hr] at h
  have heq : (fun x => (u x - edp079FractionH1ClampedLift δ L f x) ^ 2) =
      fun x => ((u x - f x) + deriv f 0 * edp079FractionH1Boundary δ x +
        deriv f L * edp079FractionH1BoundaryRight δ L x) ^ 2 := by
    funext x
    dsimp [edp079FractionH1ClampedLift]
    ring
  rw [heq]
  nlinarith

/-- Cost of correcting both boundary slopes in the bending energy. -/
theorem edp079FractionH1ClampedLift_bending_bound
    (δ L : ℝ) (hδ : 0 < δ) (hδL : δ ≤ L)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) :
    (∫ x in (0 : ℝ)..L, deriv (deriv (edp079FractionH1ClampedLift δ L f)) x ^ 2) ≤
      3 * (∫ x in (0 : ℝ)..L, deriv (deriv f) x ^ 2) +
        (72 / (5 * δ)) * ((deriv f 0) ^ 2 + (deriv f L) ^ 2) := by
  have hL : 0 ≤ L := le_trans hδ.le hδL
  have hleft := edp079FractionH1BoundarySecond_continuous hδ
  have hright : Continuous (fun x => -edp079FractionH1BoundarySecond δ (L - x)) :=
    (hleft.comp (continuous_const.sub continuous_id)).neg
  have hf' : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hsecond : Continuous (deriv (deriv f)) :=
    hf'.continuous_deriv (by norm_num)
  have h := edp079FractionH1_integral_three_square L hL (deriv (deriv f))
    (fun x => -(deriv f 0 * edp079FractionH1BoundarySecond δ x))
    (fun x => -(deriv f L * (-edp079FractionH1BoundarySecond δ (L - x))))
    hsecond.continuousOn (hleft.const_mul _).neg.continuousOn
    (hright.const_mul _).neg.continuousOn
  have hl : (∫ x in (0 : ℝ)..L,
      (-(deriv f 0 * edp079FractionH1BoundarySecond δ x)) ^ 2) =
      (deriv f 0) ^ 2 * (24 / (5 * δ)) := by
    simp only [neg_sq, mul_pow, intervalIntegral.integral_const_mul,
      edp079FractionH1BoundarySecond_sq_integral hδ hδL]
  have hr : (∫ x in (0 : ℝ)..L,
      (-(deriv f L * (-edp079FractionH1BoundarySecond δ (L - x)))) ^ 2) =
      (deriv f L) ^ 2 * (24 / (5 * δ)) := by
    have hh := edp079FractionH1BoundaryRightSecond_sq_integral hδ hδL
    simp only [neg_sq] at hh
    simp only [neg_sq, mul_pow, intervalIntegral.integral_const_mul, hh]
  rw [hl, hr] at h
  have heq : (fun x => deriv (deriv (edp079FractionH1ClampedLift δ L f)) x ^ 2) =
      fun x => (deriv (deriv f) x + -(deriv f 0 * edp079FractionH1BoundarySecond δ x) +
        -(deriv f L * (-edp079FractionH1BoundarySecond δ (L - x)))) ^ 2 := by
    funext x
    rw [edp079FractionH1ClampedLift_second δ L hδ f hf x]
    ring
  rw [heq]
  calc
    _ ≤ 3 * ((∫ x in (0 : ℝ)..L, deriv (deriv f) x ^ 2) +
        (deriv f 0) ^ 2 * (24 / (5 * δ)) +
        (deriv f L) ^ 2 * (24 / (5 * δ))) := h
    _ = _ := by ring

theorem edp079FractionH1_sine_truncation_contDiff
    (L : ℝ) (M : ℕ) (b : ℕ → ℝ) :
    ContDiff ℝ 2 (edp079FractionH1SineTruncation L M b) := by
  unfold edp079FractionH1SineTruncation edp079FractionH1Truncation
  apply ContDiff.sum
  intro m hm
  unfold edp079FractionH1Sine
  fun_prop

theorem edp079FractionH1_sine_truncation_traces
    (L : ℝ) (hL : 0 < L) (M : ℕ) (b : ℕ → ℝ) :
    edp079FractionH1SineTruncation L M b 0 = 0 ∧
      edp079FractionH1SineTruncation L M b L = 0 := by
  constructor
  · simp [edp079FractionH1SineTruncation, edp079FractionH1Truncation,
      edp079FractionH1Sine]
  · unfold edp079FractionH1SineTruncation edp079FractionH1Truncation
    apply Finset.sum_eq_zero
    intro m hm
    have heq : (((m + 1 : ℕ) : ℝ) * Real.pi / L) * L =
        ((m + 1 : ℕ) : ℝ) * Real.pi := by field_simp
    change b m * (Real.sqrt (2 / L) *
      Real.sin (((((m + 1 : ℕ) : ℝ) * Real.pi / L)) * L)) = 0
    rw [heq, Real.sin_nat_mul_pi]
    ring

/-- Finite mass-orthonormal coefficients of an arbitrary physical test. -/
noncomputable def edp079FractionH1ModeCoefficients {L : ℝ}
    (family : EDP079SpectralEigenGalerkinFamily L) (N : ℕ) (u : ℝ → ℝ) :
    EDP079GalerkinCoefficients N :=
  fun i => ∫ x in (0 : ℝ)..L, u x * ((family.finite N).toGalerkinFamily.mode i).phi x

theorem edp079FractionH1ModeCoefficients_approximation {L : ℝ} {N : ℕ}
    (family : EDP079SpectralEigenGalerkinFamily L) (a : EDP079GalerkinCoefficients N) :
    edp079FractionH1ModeCoefficients family N
      (edp079GalerkinApproximation (family.finite N).toGalerkinFamily a) = a := by
  funext i
  simpa only [edp079FractionH1ModeCoefficients, EDP079IntervalIndependentGalerkinFamily_mode,
    one_mul, (family.finite N).mass_orthonormal, Matrix.one_mulVec] using
    edp079GalerkinInertialModeTerm_integral
      (family.finite N).toEDP079IntervalIndependentGalerkinFamily 1 a i

/-- In the modal K-functional for `u`, insert the projection of a clamped competitor `w`.
Bessel for `u-w` controls its mass cost; only the competitor needs clamped slopes. -/
private theorem edp079FractionH1K_lower_for_test
    {L : ℝ} (hL : 0 < L) (family : EDP079SpectralEigenGalerkinFamily L) (N : ℕ)
    (u w : ℝ → ℝ) (hu : ContinuousOn u (Set.uIcc 0 L)) (hw : ContDiff ℝ 2 w)
    (hw0 : w 0 = 0) (hwL : w L = 0) (hd0 : deriv w 0 = 0) (hdL : deriv w L = 0)
    (t : ℝ) :
    (∑ i : Fin N, (t ^ 2 * family.eigenvalue i.val / (1 + t ^ 2 * family.eigenvalue i.val)) *
        edp079FractionH1ModeCoefficients family N u i ^ 2) ≤
      (∫ x in (0 : ℝ)..L, (u x - w x) ^ 2) +
        t ^ 2 * ∫ x in (0 : ℝ)..L, deriv (deriv w) x ^ 2 := by
  let basis := (family.finite N).toEDP079IntervalIndependentGalerkinFamily
  let d := edp079GalerkinL2ProjectionCoefficients basis hL w
  let a := edp079FractionH1ModeCoefficients family N u
  have hd : ∀ i, d i = edp079FractionH1ModeCoefficients family N w i := by
    intro i
    calc
      d i = edp079FractionH1ModeCoefficients family N
          (edp079GalerkinApproximation basis.toGalerkinFamily d) i :=
        congrFun (edp079FractionH1ModeCoefficients_approximation family d).symm i
      _ = _ := edp079GalerkinL2Projection_mode_integral basis hL w i
  have hdiff : ∀ i, (∫ x in (0 : ℝ)..L,
        (u x - w x) * (basis.toGalerkinFamily.mode i).phi x) = a i - d i := by
    intro i
    rw [hd]
    simp only [a, edp079FractionH1ModeCoefficients, sub_mul]
    exact intervalIntegral.integral_sub
      (hu.mul (basis.toGalerkinFamily.mode i).phi_continuousOn).intervalIntegrable
      (hw.continuous.continuousOn.mul
        (basis.toGalerkinFamily.mode i).phi_continuousOn).intervalIntegrable
  have hm := edp079SpectralEigen_bessel (N := N) hL family (fun x => u x - w x)
    (hu.sub hw.continuous.continuousOn)
  change (∑ i : Fin N, (∫ x in (0 : ℝ)..L,
    (u x - w x) * (basis.toGalerkinFamily.mode i).phi x) ^ 2) ≤ _ at hm
  simp_rw [hdiff] at hm
  have hw' : ContDiff ℝ 1 (deriv w) := hw.deriv'
  have hb := edp079_fractionH1_projection_bending_le (N := N) hL family w (deriv w)
    (deriv (deriv w)) hw.continuous.continuousOn (hw.continuous_deriv (by norm_num)).continuousOn
    (hw'.continuous_deriv (by norm_num)).continuousOn
    (fun x _ => (hw.differentiable (by norm_num) x).hasDerivAt)
    (fun x _ => (hw.differentiable_deriv_two x).hasDerivAt) hw0 hwL hd0 hdL
  rw [edp079SpectralEigen_curvature_energy] at hb
  refine (edp079FractionH1K_modal_le family a d t).trans ?_
  rw [Finset.sum_add_distrib]
  simp_rw [mul_assoc (t ^ 2), ← Finset.mul_sum]
  exact add_le_add hm (mul_le_mul_of_nonneg_left hb (sq_nonneg t))

/-- Pointwise `K`-bound for the coefficients of a physical test, using a
slope-corrected sine truncation of the test itself (not of its projection). -/
theorem edp079FractionH1K_sine_test_bound_of_coefficients
    (L : ℝ) (hL : 0 < L) {N : ℕ}
    (family : EDP079SpectralEigenGalerkinFamily L)
    (u : ℝ → ℝ) (hu : ContinuousOn u (Set.uIcc 0 L)) (hu0 : u 0 = 0)
    (δ : ℝ) (hδ : 0 < δ) (hδL : δ ≤ L)
    (t : ℝ) (M : ℕ) :
    let a := edp079FractionH1ModeCoefficients family N u
    let b := edp079FractionH1SineCoefficient L u
    let f := edp079FractionH1SineTruncation L M b
    (∑ i : Fin N, (t ^ 2 * family.eigenvalue i.val /
       (1 + t ^ 2 * family.eigenvalue i.val)) * a i ^ 2) ≤
      3 * (∑' m, b (m + M) ^ 2) +
      (δ ^ 3 / 84 + t ^ 2 * (72 / (5 * δ))) *
        ((deriv f 0) ^ 2 + (deriv f L) ^ 2) +
      3 * t ^ 2 * ∑ m ∈ Finset.range M,
        (((m + 1 : ℕ) : ℝ) * Real.pi / L) ^ 4 * b m ^ 2 := by
  dsimp only
  let b := edp079FractionH1SineCoefficient L u
  let f := edp079FractionH1SineTruncation L M b
  let w := edp079FractionH1ClampedLift δ L f
  have hf : ContDiff ℝ 2 f := edp079FractionH1_sine_truncation_contDiff L M b
  have htrace := edp079FractionH1_sine_truncation_traces L hL M b
  have hw : ContDiff ℝ 2 w := edp079FractionH1ClampedLift_contDiff hδ L f hf
  have hwtrace := edp079FractionH1ClampedLift_traces hδ hδL f hf htrace.1 htrace.2
  have hk := edp079FractionH1K_lower_for_test hL family N u w hu hw
    hwtrace.1 hwtrace.2.2.1 hwtrace.2.1 hwtrace.2.2.2 t
  have he := edp079FractionH1ClampedLift_error_bound δ L hδ hδL u f hu hf
  have hb := edp079FractionH1ClampedLift_bending_bound δ L hδ hδL f hf
  have htail := edp079FractionH1_sine_truncation_residual L hL u hu hu0 M
  have hbend := edp079FractionH1_sine_truncation_second_sq L hL M b
  have hmult := mul_le_mul_of_nonneg_left hb (sq_nonneg t)
  change _ ≤ (∫ x in (0 : ℝ)..L, (u x - w x) ^ 2) +
    t ^ 2 * (∫ x in (0 : ℝ)..L, (deriv (deriv w) x) ^ 2) at hk
  change (∫ x in (0 : ℝ)..L, (u x - w x) ^ 2) ≤ _ at he
  change _ ≤ 3 * (∫ x in (0 : ℝ)..L, (u x - f x) ^ 2) + _ at he
  change (∫ x in (0 : ℝ)..L, (u x - f x) ^ 2) = ∑' m, b (m + M) ^ 2 at htail
  change (∫ x in (0 : ℝ)..L, deriv (deriv f) x ^ 2) = _ at hbend
  rw [htail] at he
  rw [hbend] at hmult
  linarith

/-- Galerkin-field specialization of the physical sine-test bound. -/
theorem edp079FractionH1K_sine_test_bound
    (L : ℝ) (hL : 0 < L) {N : ℕ}
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : EDP079GalerkinCoefficients N) (δ : ℝ) (hδ : 0 < δ) (hδL : δ ≤ L)
    (t : ℝ) (M : ℕ) :
    let u := edp079GalerkinApproximation (family.finite N).toGalerkinFamily a
    let b := edp079FractionH1SineCoefficient L u
    let f := edp079FractionH1SineTruncation L M b
    (∑ i : Fin N, (t ^ 2 * family.eigenvalue i.val /
       (1 + t ^ 2 * family.eigenvalue i.val)) * a i ^ 2) ≤
      3 * (∑' m, b (m + M) ^ 2) +
      (δ ^ 3 / 84 + t ^ 2 * (72 / (5 * δ))) *
        ((deriv f 0) ^ 2 + (deriv f L) ^ 2) +
      3 * t ^ 2 * ∑ m ∈ Finset.range M,
        (((m + 1 : ℕ) : ℝ) * Real.pi / L) ^ 4 * b m ^ 2 := by
  simpa only [edp079FractionH1ModeCoefficients_approximation] using
    edp079FractionH1K_sine_test_bound_of_coefficients (N := N) L hL family _
      (edp079GalerkinApproximation_continuousOn
        (family.finite N).toEDP079IntervalIndependentGalerkinFamily a)
      (edp079GalerkinApproximation_zero_left _ a) δ hδ hδL t M

/-- A positive half-spectral weight is either low frequency or detected,
within a fixed factor, at one of the dyadic K-functional scales. -/
theorem edp079FractionH1K_dyadic_scalar
    (L s : ℝ) (hL : 0 < L) (hs : 0 < s) :
    s ≤ 1 / L ^ 2 ∨
      ∃ j : ℕ, s ≤ 5 * ((L ^ 2 / (4 : ℝ) ^ j) * s ^ 2 /
        (1 + (L ^ 2 / (4 : ℝ) ^ j) ^ 2 * s ^ 2)) := by
  have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
  by_cases hsmall : s * L ^ 2 ≤ 1
  · left
    rw [le_div_iff₀ hL2]
    nlinarith
  · right
    have hlarge : 1 ≤ s * L ^ 2 := le_of_lt (lt_of_not_ge hsmall)
    obtain ⟨j, hj1, hj2⟩ :=
      exists_nat_pow_near hlarge (show (1 : ℝ) < 4 by norm_num)
    refine ⟨j, ?_⟩
    let q : ℝ := (4 : ℝ) ^ j
    have hq : 0 < q := by dsimp [q]; positivity
    have hq1 : q ≤ s * L ^ 2 := hj1
    have hq2 : s * L ^ 2 ≤ 4 * q := by
      have h := hj2.le
      simpa [pow_succ, q, mul_comm] using h
    let r : ℝ := L ^ 2 / q
    have hr : 0 < r := div_pos hL2 hq
    have hr1 : 1 ≤ r * s := by
      dsimp [r]
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hq).2
      nlinarith
    have hr2 : r * s ≤ 4 := by
      dsimp [r]
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hq).2
      nlinarith
    have hd : 0 < 1 + r ^ 2 * s ^ 2 := by positivity
    change s ≤ 5 * (r * s ^ 2 / (1 + r ^ 2 * s ^ 2))
    rw [← mul_div_assoc, le_div_iff₀ hd]
    have hquad : 0 ≤ 5 * r * s - (1 + r ^ 2 * s ^ 2) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hr1) (sub_nonneg.mpr hr2)]
    nlinarith [mul_nonneg hquad (le_of_lt hs)]

theorem edp079FractionH1_high_kernel_shift
    (j : ℕ) (b : ℕ → ℝ) (hb : Summable (fun m => b m ^ 2)) :
    (∑' m, edp079FractionH1HighKernel j m * ENNReal.ofReal (b m ^ 2)) =
      ENNReal.ofReal ((4 : ℝ) ^ j * ∑' m, b (m + 2 ^ j) ^ 2) := by
  let M := 2 ^ j
  let f : ℕ → ENNReal := fun m => edp079FractionH1HighKernel j m *
    ENNReal.ofReal (b m ^ 2)
  let S : Set ℕ := {m | m ∉ Finset.range M}
  have hsup : Function.support f ⊆ S := by
    intro m hm
    by_contra hn
    have hmM : m < M := Finset.mem_range.mp (by simpa [S] using hn)
    have : f m = 0 := by
      change ENNReal.ofReal (if 2 ^ j < m + 1 then (4 : ℝ) ^ j else 0) *
        ENNReal.ofReal (b m ^ 2) = 0
      rw [ite_eq_right (by dsimp [M] at hmM; omega)]
      simp
    exact hm this
  rw [← tsum_subtype_eq_of_support_subset hsup]
  have heq : (∑' m : S, f m) =
      ∑' m : ℕ, ENNReal.ofReal ((4 : ℝ) ^ j) *
        ENNReal.ofReal (b (m + M) ^ 2) := by
    have he := ((notMemRangeEquiv M).symm).tsum_eq (fun m : S => f m)
    simp only [coe_notMemRangeEquiv_symm] at he
    change (∑' m : ℕ, f (m + M)) = (∑' m : S, f m) at he
    rw [← he]
    apply tsum_congr
    intro m
    change ENNReal.ofReal (if 2 ^ j < m + M + 1 then (4 : ℝ) ^ j else 0) *
      ENNReal.ofReal (b (m + M) ^ 2) = _
    rw [ite_eq_left (by dsimp [M]; omega)]
  rw [heq, ENNReal.tsum_mul_left]
  have hb' : Summable (fun m => b (m + M) ^ 2) :=
    (summable_nat_add_iff M).2 hb
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hb']
  rw [← ENNReal.ofReal_mul (by positivity)]

theorem edp079FractionH1_low_kernel_range (j : ℕ) (b : ℕ → ℝ) :
    (∑' m, edp079FractionH1LowKernel j m *
      ENNReal.ofReal ((((m + 1 : ℕ) : ℝ)) ^ 4 * b m ^ 2)) =
      ENNReal.ofReal ((1 / 4 : ℝ) ^ j *
        ∑ m ∈ Finset.range (2 ^ j), ((((m + 1 : ℕ) : ℝ)) ^ 4 * b m ^ 2)) := by
  let M := 2 ^ j
  let f : ℕ → ENNReal := fun m => edp079FractionH1LowKernel j m *
    ENNReal.ofReal ((((m + 1 : ℕ) : ℝ)) ^ 4 * b m ^ 2)
  have heq : (∑' m, f m) = ∑ m ∈ Finset.range M, f m := by
    apply tsum_eq_sum
    intro m hm
    have hM : ¬m < M := by simpa using hm
    change ENNReal.ofReal (if m + 1 ≤ 2 ^ j then (1 / 4 : ℝ) ^ j else 0) *
      ENNReal.ofReal ((((m + 1 : ℕ) : ℝ)) ^ 4 * b m ^ 2) = 0
    rw [ite_eq_right (by dsimp [M] at hM; omega)]
    simp
  change (∑' m, f m) = _
  rw [heq]
  have hterm : ∀ m ∈ Finset.range M, f m =
      ENNReal.ofReal ((1 / 4 : ℝ) ^ j *
        ((((m + 1 : ℕ) : ℝ)) ^ 4 * b m ^ 2)) := by
    intro m hm
    have hmM := Finset.mem_range.mp hm
    change ENNReal.ofReal (if m + 1 ≤ 2 ^ j then (1 / 4 : ℝ) ^ j else 0) *
      ENNReal.ofReal ((((m + 1 : ℕ) : ℝ)) ^ 4 * b m ^ 2) = _
    rw [ite_eq_left (by dsimp [M] at hmM; omega),
      ← ENNReal.ofReal_mul (by positivity)]
  rw [Finset.sum_congr rfl hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg]
  · congr 1
    rw [Finset.mul_sum]
  · intro m hm
    positivity

theorem edp079FractionH1_real_series_of_ennreal_bound
    (f : ℕ → ℝ) (B : ℝ) (hf0 : ∀ j, 0 ≤ f j) (hB : 0 ≤ B)
    (h : (∑' j, ENNReal.ofReal (f j)) ≤ ENNReal.ofReal B) :
    Summable f ∧ (∑' j, f j) ≤ B := by
  have hfin : (∑' j, ENNReal.ofReal (f j)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hf : Summable f := by
    have hsum := ENNReal.summable_toReal hfin
    simpa only [ENNReal.toReal_ofReal (hf0 _)] using hsum
  refine ⟨hf, ?_⟩
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [← ENNReal.ofReal_tsum_of_nonneg hf0 hf,
    ENNReal.toReal_ofReal (tsum_nonneg hf0), ENNReal.toReal_ofReal hB] at hr
  exact hr

/-- Dyadic physical truncation and bending costs are summable and controlled
by the gradient energy, uniformly in the truncation level. -/
theorem edp079FractionH1_sine_physical_series
    (L : ℝ) (hL : 0 < L)
    (u ux : ℝ → ℝ)
    (hu : ContinuousOn u (Set.uIcc 0 L))
    (hux : ContinuousOn ux (Set.uIcc 0 L))
    (hu' : ∀ x ∈ Set.Ioo 0 L, HasDerivAt u (ux x) x)
    (hu0 : u 0 = 0) (huL : u L = 0) :
    let b := edp079FractionH1SineCoefficient L u
    let B := (4 / 3 : ℝ) * (L / Real.pi) ^ 2 * ∫ x in (0 : ℝ)..L, ux x ^ 2
    Summable (fun j => (4 : ℝ) ^ j * ∑' m, b (m + 2 ^ j) ^ 2) ∧
    (∑' j, (4 : ℝ) ^ j * ∑' m, b (m + 2 ^ j) ^ 2) ≤ B ∧
    Summable (fun j => (1 / 4 : ℝ) ^ j *
      ∑ m ∈ Finset.range (2 ^ j), ((((m + 1 : ℕ) : ℝ)) ^ 4 * b m ^ 2)) ∧
    (∑' j, (1 / 4 : ℝ) ^ j *
      ∑ m ∈ Finset.range (2 ^ j), ((((m + 1 : ℕ) : ℝ)) ^ 4 * b m ^ 2)) ≤ B := by
  dsimp only
  let b := edp079FractionH1SineCoefficient L u
  let B := (4 / 3 : ℝ) * (L / Real.pi) ^ 2 * ∫ x in (0 : ℝ)..L, ux x ^ 2
  have hb := (edp079FractionH1_sine_parseval u L hL hu hu0).summable
  change Summable (fun m => b m ^ 2) at hb
  have hB : 0 ≤ B := by
    dsimp [B]
    have he : 0 ≤ ∫ x in (0 : ℝ)..L, ux x ^ 2 :=
      intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)
    positivity
  have hfreq := edp079FractionH1_sine_frequency_series L hL u ux hu hux hu' hu0 huL
  change (∑' j, ∑' m, edp079FractionH1HighKernel j m *
      ENNReal.ofReal (b m ^ 2)) ≤ ENNReal.ofReal B ∧
    (∑' j, ∑' m, edp079FractionH1LowKernel j m *
      ENNReal.ofReal ((((m + 1 : ℕ) : ℝ)) ^ 4 * b m ^ 2)) ≤ ENNReal.ofReal B at hfreq
  simp_rw [edp079FractionH1_high_kernel_shift _ b hb] at hfreq
  simp_rw [edp079FractionH1_low_kernel_range _ b] at hfreq
  have hh := edp079FractionH1_real_series_of_ennreal_bound
    (fun j => (4 : ℝ) ^ j * ∑' m, b (m + 2 ^ j) ^ 2) B
    (fun j => mul_nonneg (by positivity) (tsum_nonneg fun _ => sq_nonneg _)) hB hfreq.1
  have hl := edp079FractionH1_real_series_of_ennreal_bound
    (fun j => (1 / 4 : ℝ) ^ j *
      ∑ m ∈ Finset.range (2 ^ j), ((((m + 1 : ℕ) : ℝ)) ^ 4 * b m ^ 2)) B
    (fun j => by positivity) hB hfreq.2
  exact ⟨hh.1, hh.2, hl.1, hl.2⟩

/-- Bound a sampled spectral K-cost by the sine tail, boundary slopes and bending cost. -/
theorem edp079FractionH1K_dyadic_sample_bound_of_coefficients (L : ℝ) (hL : 0 < L) {N : ℕ}
    (family : EDP079SpectralEigenGalerkinFamily L)
    (u : ℝ → ℝ) (hu : ContinuousOn u (Set.uIcc 0 L)) (hu0 : u 0 = 0) (j : ℕ) :
    let a := edp079FractionH1ModeCoefficients family N u
    let b := edp079FractionH1SineCoefficient L u
    let f := edp079FractionH1SineTruncation L (2 ^ j) b
    let d := L / (2 : ℝ) ^ j
    (∑ i : Fin N, (d ^ 2 * family.eigenvalue i.val /
       (1 + d ^ 4 * family.eigenvalue i.val)) * a i ^ 2) ≤
      (3 / L ^ 2) * ((4 : ℝ) ^ j * ∑' m, b (m + 2 ^ j) ^ 2) +
      (6053 / 420 : ℝ) * L * ((1 / 2 : ℝ) ^ j *
        ((deriv f 0) ^ 2 + (deriv f L) ^ 2)) +
      (3 * Real.pi ^ 4 / L ^ 2) * ((1 / 4 : ℝ) ^ j *
        ∑ m ∈ Finset.range (2 ^ j), ((((m + 1 : ℕ) : ℝ)) ^ 4 * b m ^ 2)) := by
  dsimp only
  let a := edp079FractionH1ModeCoefficients family N u
  let b := edp079FractionH1SineCoefficient L u
  let f := edp079FractionH1SineTruncation L (2 ^ j) b
  let d := L / (2 : ℝ) ^ j
  have hd : 0 < d := by dsimp [d]; positivity
  have hdL : d ≤ L := by
    dsimp [d]
    apply (div_le_self hL.le)
    exact one_le_pow₀ (by norm_num)
  have hk := edp079FractionH1K_sine_test_bound_of_coefficients (N := N)
    L hL family u hu hu0 d hd hdL (d ^ 2) (2 ^ j)
  have hp : ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j := by
    rw [pow_two, ← mul_pow]
    norm_num
  have hp1 : (1 / 2 : ℝ) ^ j = ((2 : ℝ) ^ j)⁻¹ := by
    rw [div_pow]
    simp
  have hp2 : (1 / 4 : ℝ) ^ j = ((4 : ℝ) ^ j)⁻¹ := by
    rw [div_pow]
    simp
  have hd0 : d ≠ 0 := ne_of_gt hd
  have hL0 : L ≠ 0 := ne_of_gt hL
  have hpow0 : (2 : ℝ) ^ j ≠ 0 := by positivity
  have hsum : ∑ m ∈ Finset.range (2 ^ j),
      (((m + 1 : ℕ) : ℝ) * Real.pi / L) ^ 4 * b m ^ 2 =
      (Real.pi / L) ^ 4 *
        ∑ m ∈ Finset.range (2 ^ j), (((m + 1 : ℕ) : ℝ) ^ 4 * b m ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    ring
  change _ ≤ 3 * (∑' m, b (m + 2 ^ j) ^ 2) +
      (d ^ 3 / 84 + (d ^ 2) ^ 2 * (72 / (5 * d))) *
        ((deriv f 0) ^ 2 + (deriv f L) ^ 2) +
      3 * (d ^ 2) ^ 2 * ∑ m ∈ Finset.range (2 ^ j),
        (((m + 1 : ℕ) : ℝ) * Real.pi / L) ^ 4 * b m ^ 2 at hk
  have hdiv := mul_le_mul_of_nonneg_left hk (inv_nonneg.mpr (sq_nonneg d))
  rw [hsum] at hdiv
  have hcalc :
      (d ^ 2)⁻¹ *
        (3 * (∑' m, b (m + 2 ^ j) ^ 2) +
        (d ^ 3 / 84 + (d ^ 2) ^ 2 * (72 / (5 * d))) *
          ((deriv f 0) ^ 2 + (deriv f L) ^ 2) +
        3 * (d ^ 2) ^ 2 * ((Real.pi / L) ^ 4 *
          ∑ m ∈ Finset.range (2 ^ j), (((m + 1 : ℕ) : ℝ) ^ 4 * b m ^ 2))) =
      (3 / L ^ 2) * ((4 : ℝ) ^ j * ∑' m, b (m + 2 ^ j) ^ 2) +
      (6053 / 420 : ℝ) * L * ((1 / 2 : ℝ) ^ j *
        ((deriv f 0) ^ 2 + (deriv f L) ^ 2)) +
      (3 * Real.pi ^ 4 / L ^ 2) * ((1 / 4 : ℝ) ^ j *
        ∑ m ∈ Finset.range (2 ^ j), (((m + 1 : ℕ) : ℝ) ^ 4 * b m ^ 2)) := by
    rw [hp1, hp2, ← hp]
    dsimp [d]
    field_simp
    ring
  rw [hcalc] at hdiv
  have hleft :
      (d ^ 2)⁻¹ * (∑ i : Fin N, ((d ^ 2) ^ 2 * family.eigenvalue i.val /
        (1 + (d ^ 2) ^ 2 * family.eigenvalue i.val)) * a i ^ 2) =
      ∑ i : Fin N, (d ^ 2 * family.eigenvalue i.val /
        (1 + d ^ 4 * family.eigenvalue i.val)) * a i ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    field_simp
  rw [hleft] at hdiv
  exact hdiv

/-- Galerkin-field specialization of the dyadic sample bound. -/
theorem edp079FractionH1K_dyadic_sample_bound (L : ℝ) (hL : 0 < L) {N : ℕ}
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : EDP079GalerkinCoefficients N) (j : ℕ) :
    let u := edp079GalerkinApproximation (family.finite N).toGalerkinFamily a
    let b := edp079FractionH1SineCoefficient L u
    let f := edp079FractionH1SineTruncation L (2 ^ j) b
    let d := L / (2 : ℝ) ^ j
    (∑ i : Fin N, (d ^ 2 * family.eigenvalue i.val /
       (1 + d ^ 4 * family.eigenvalue i.val)) * a i ^ 2) ≤
      (3 / L ^ 2) * ((4 : ℝ) ^ j * ∑' m, b (m + 2 ^ j) ^ 2) +
      (6053 / 420 : ℝ) * L * ((1 / 2 : ℝ) ^ j *
        ((deriv f 0) ^ 2 + (deriv f L) ^ 2)) +
      (3 * Real.pi ^ 4 / L ^ 2) * ((1 / 4 : ℝ) ^ j *
        ∑ m ∈ Finset.range (2 ^ j), ((((m + 1 : ℕ) : ℝ)) ^ 4 * b m ^ 2)) := by
  simpa only [edp079FractionH1ModeCoefficients_approximation] using
    edp079FractionH1K_dyadic_sample_bound_of_coefficients (N := N) L hL family _
      (edp079GalerkinApproximation_continuousOn
        (family.finite N).toEDP079IntervalIndependentGalerkinFamily a)
      (edp079GalerkinApproximation_zero_left _ a) j

/-- Dyadic K-costs of the coefficients of a regular zero-trace test are controlled
by the physical gradient of the original test, uniformly in dimension. -/
theorem edp079FractionH1K_dyadic_sample_series_of_coefficients (L : ℝ) (hL : 0 < L) {N : ℕ}
    (family : EDP079SpectralEigenGalerkinFamily L) (u ux : ℝ → ℝ)
    (hu : ContinuousOn u (Set.uIcc 0 L)) (hux : ContinuousOn ux (Set.uIcc 0 L))
    (hud : ∀ x ∈ Set.Ioo 0 L, HasDerivAt u (ux x) x)
    (hu0 : u 0 = 0) (huL : u L = 0) :
    let a := edp079FractionH1ModeCoefficients family N u
    let D : ℕ → ℝ := fun j =>
      let d := L / (2 : ℝ) ^ j
      ∑ i : Fin N, (d ^ 2 * family.eigenvalue i.val /
        (1 + d ^ 4 * family.eigenvalue i.val)) * a i ^ 2
    let C : ℝ := 4 * (1 + Real.pi ^ 4) / Real.pi ^ 2 +
      (6053 / 105 : ℝ) * (2 * Real.sqrt 2 / (Real.sqrt 2 - 1))
    Summable D ∧ (∑' j, D j) ≤ C * ∫ x in (0 : ℝ)..L, ux x ^ 2 := by
  dsimp only
  let a := edp079FractionH1ModeCoefficients family N u
  let b := edp079FractionH1SineCoefficient L u
  let p := fun j => edp079FractionH1SineTruncation L (2 ^ j) b
  let E := ∫ x in (0 : ℝ)..L, ux x ^ 2
  let B := (4 / 3 : ℝ) * (L / Real.pi) ^ 2 * E
  let H : ℕ → ℝ := fun j => (4 : ℝ) ^ j * ∑' m, b (m + 2 ^ j) ^ 2
  let Q : ℕ → ℝ := fun j => (1 / 4 : ℝ) ^ j *
    ∑ m ∈ Finset.range (2 ^ j), ((((m + 1 : ℕ) : ℝ)) ^ 4 * b m ^ 2)
  let P0 : ℕ → ℝ := fun j => (1 / 2 : ℝ) ^ j * deriv (p j) 0 ^ 2
  let PL : ℕ → ℝ := fun j => (1 / 2 : ℝ) ^ j * deriv (p j) L ^ 2
  let C0 := 2 * Real.sqrt 2 / (Real.sqrt 2 - 1)
  let D : ℕ → ℝ := fun j =>
    let d := L / (2 : ℝ) ^ j
    ∑ i : Fin N, (d ^ 2 * family.eigenvalue i.val /
      (1 + d ^ 4 * family.eigenvalue i.val)) * a i ^ 2
  let R : ℕ → ℝ := fun j =>
    (3 / L ^ 2) * H j + ((6053 / 420 : ℝ) * L) * (P0 j + PL j) +
      (3 * Real.pi ^ 4 / L ^ 2) * Q j
  have hf := edp079FractionH1_sine_physical_series L hL u ux hu hux hud hu0 huL
  change Summable H ∧ (∑' j, H j) ≤ B ∧ Summable Q ∧ (∑' j, Q j) ≤ B at hf
  have hs := edp079FractionH1_sine_boundary_slope_series L hL u ux hu hux hud hu0 huL
  change Summable P0 ∧ (∑' j, P0 j) ≤ C0 * (2 / L) * E ∧
    Summable PL ∧ (∑' j, PL j) ≤ C0 * (2 / L) * E at hs
  have hR : Summable R :=
    ((hf.1.mul_left (3 / L ^ 2)).add
      ((hs.1.add hs.2.2.1).mul_left ((6053 / 420 : ℝ) * L))).add
      (hf.2.2.1.mul_left (3 * Real.pi ^ 4 / L ^ 2))
  have hD0 : ∀ j, 0 ≤ D j := by
    intro j
    dsimp [D]
    apply Finset.sum_nonneg
    intro i hi
    have he := (family.eigenvalue_pos i.val).le
    positivity
  have hDR : ∀ j, D j ≤ R j := by
    intro j
    have h := edp079FractionH1K_dyadic_sample_bound_of_coefficients (N := N) L hL family u hu hu0 j
    change D j ≤ (3 / L ^ 2) * H j +
      (6053 / 420 : ℝ) * L * ((1 / 2 : ℝ) ^ j *
        (deriv (p j) 0 ^ 2 + deriv (p j) L ^ 2)) +
      (3 * Real.pi ^ 4 / L ^ 2) * Q j at h
    calc
      D j ≤ _ := h
      _ = R j := by dsimp [R, P0, PL]; ring
  have hD : Summable D := Summable.of_nonneg_of_le hD0 hDR hR
  have hsum : (∑' j, D j) ≤ ∑' j, R j := Summable.tsum_le_tsum hDR hD hR
  have hsR :
      (∑' j, R j) =
        (3 / L ^ 2) * (∑' j, H j) +
        ((6053 / 420 : ℝ) * L) * ((∑' j, P0 j) + (∑' j, PL j)) +
        (3 * Real.pi ^ 4 / L ^ 2) * (∑' j, Q j) := by
    dsimp [R]
    rw [Summable.tsum_add (hf.1.mul_left _ |>.add ((hs.1.add hs.2.2.1).mul_left _))
      (hf.2.2.1.mul_left _),
      Summable.tsum_add (hf.1.mul_left _) ((hs.1.add hs.2.2.1).mul_left _)]
    simp only [tsum_mul_left, Summable.tsum_add hs.1 hs.2.2.1]
  have hE : 0 ≤ E := intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)
  have hC0 : 0 ≤ C0 := by
    dsimp [C0]
    have hs2 : 1 < Real.sqrt 2 := by
      have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      have hp := Real.sqrt_nonneg 2
      nlinarith
    positivity
  have hRbound :
      (∑' j, R j) ≤
      (4 * (1 + Real.pi ^ 4) / Real.pi ^ 2 + (6053 / 105 : ℝ) * C0) * E := by
    rw [hsR]
    have h1 := mul_le_mul_of_nonneg_left hf.2.1 (show 0 ≤ 3 / L ^ 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hf.2.2.2
      (show 0 ≤ 3 * Real.pi ^ 4 / L ^ 2 by positivity)
    have h3 := add_le_add hs.2.1 hs.2.2.2
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (6053 / 420 : ℝ) * L by positivity)
    have heq : (3 / L ^ 2) * B + ((6053 / 420 : ℝ) * L) *
        (C0 * (2 / L) * E + C0 * (2 / L) * E) +
        (3 * Real.pi ^ 4 / L ^ 2) * B =
      (4 * (1 + Real.pi ^ 4) / Real.pi ^ 2 + (6053 / 105 : ℝ) * C0) * E := by
      dsimp [B]
      have hL0 : L ≠ 0 := ne_of_gt hL
      have hp0 : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
      ring
    linarith
  change Summable D ∧ (∑' j, D j) ≤
    (4 * (1 + Real.pi ^ 4) / Real.pi ^ 2 + (6053 / 105 : ℝ) * C0) * E
  exact ⟨hD, hsum.trans hRbound⟩

/-- The sampled K-costs are summable uniformly in the Galerkin dimension. -/
theorem edp079FractionH1K_dyadic_sample_series (L : ℝ) (hL : 0 < L) {N : ℕ}
    (family : EDP079SpectralEigenGalerkinFamily L) (a : EDP079GalerkinCoefficients N) :
    let ux := edp079GalerkinApproximationX (family.finite N).toGalerkinFamily a
    let D : ℕ → ℝ := fun j =>
      let d := L / (2 : ℝ) ^ j
      ∑ i : Fin N, (d ^ 2 * family.eigenvalue i.val /
        (1 + d ^ 4 * family.eigenvalue i.val)) * a i ^ 2
    let C : ℝ := 4 * (1 + Real.pi ^ 4) / Real.pi ^ 2 +
      (6053 / 105 : ℝ) * (2 * Real.sqrt 2 / (Real.sqrt 2 - 1))
    Summable D ∧ (∑' j, D j) ≤ C * ∫ x in (0 : ℝ)..L, ux x ^ 2 := by
  let basis := (family.finite N).toEDP079IntervalIndependentGalerkinFamily
  have hud : ∀ x ∈ Set.Ioo 0 L, HasDerivAt
      (edp079GalerkinApproximation basis.toGalerkinFamily a)
      (edp079GalerkinApproximationX basis.toGalerkinFamily a x) x := by
    intro x _
    exact HasDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => ((basis.toGalerkinFamily.mode i).hasDerivAt_phi x).const_mul (a i))
  simpa only [basis, edp079FractionH1ModeCoefficients_approximation] using
    edp079FractionH1K_dyadic_sample_series_of_coefficients (N := N) L hL family _ _
      (edp079GalerkinApproximation_continuousOn basis a)
      (edp079GalerkinApproximationX_continuousOn basis a) hud
      (edp079GalerkinApproximation_zero_left _ a) (edp079GalerkinApproximation_zero_right _ a)

/-- Uniform quarter-spectral energy bound by the physical gradient energy. -/
theorem edp079FractionH1_quarter_spectral_le_gradient (L : ℝ) (hL : 0 < L) {N : ℕ}
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : EDP079GalerkinCoefficients N) :
    (∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) * a i ^ 2) ≤
      (1 + 5 * (4 * (1 + Real.pi ^ 4) / Real.pi ^ 2 +
        (6053 / 105 : ℝ) * (2 * Real.sqrt 2 / (Real.sqrt 2 - 1)))) *
        ∫ x in (0 : ℝ)..L,
          edp079GalerkinApproximationX (family.finite N).toGalerkinFamily a x ^ 2 := by
  let basis := (family.finite N).toEDP079IntervalIndependentGalerkinFamily
  let u := edp079GalerkinApproximation basis.toGalerkinFamily a
  let ux := edp079GalerkinApproximationX basis.toGalerkinFamily a
  let E := ∫ x in (0 : ℝ)..L, ux x ^ 2
  let C := 4 * (1 + Real.pi ^ 4) / Real.pi ^ 2 +
    (6053 / 105 : ℝ) * (2 * Real.sqrt 2 / (Real.sqrt 2 - 1))
  let F : Fin N → ℕ → ℝ := fun i j =>
    let d := L / (2 : ℝ) ^ j
    (d ^ 2 * family.eigenvalue i.val / (1 + d ^ 4 * family.eigenvalue i.val)) * a i ^ 2
  let D : ℕ → ℝ := fun j => ∑ i : Fin N, F i j
  have hD := edp079FractionH1K_dyadic_sample_series L hL family a
  change Summable D ∧ (∑' j, D j) ≤ C * E at hD
  have hF0 : ∀ i j, 0 ≤ F i j := by
    intro i j
    dsimp [F]
    have he := (family.eigenvalue_pos i.val).le
    positivity
  have hFD : ∀ i j, F i j ≤ D j := by
    intro i j
    dsimp [D]
    exact Finset.single_le_sum (fun k hk => hF0 k j) (Finset.mem_univ i)
  have hF : ∀ i, Summable (F i) := by
    intro i
    exact Summable.of_nonneg_of_le (hF0 i) (hFD i) hD.1
  have hsample : ∀ i : Fin N,
      Real.sqrt (family.eigenvalue i.val) * a i ^ 2 ≤
        (1 / L ^ 2) * a i ^ 2 + 5 * ∑' j, F i j := by
    intro i
    let s := Real.sqrt (family.eigenvalue i.val)
    have hs : 0 < s := Real.sqrt_pos.2 (family.eigenvalue_pos i.val)
    have hs2 : s ^ 2 = family.eigenvalue i.val :=
      Real.sq_sqrt (family.eigenvalue_pos i.val).le
    rcases edp079FractionH1K_dyadic_scalar L s hL hs with hlow | ⟨j, hj⟩
    · have hsmall := mul_le_mul_of_nonneg_right hlow (sq_nonneg (a i))
      have hsum : 0 ≤ ∑' j, F i j := tsum_nonneg (hF0 i)
      dsimp [s] at hsmall
      linarith
    · have hle : F i j ≤ ∑' k, F i k := (hF i).le_tsum j (fun k hk => hF0 i k)
      have hj' := mul_le_mul_of_nonneg_right hj (sq_nonneg (a i))
      have hp : ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j := by
        rw [pow_two, ← mul_pow]
        norm_num
      have heq : L ^ 2 / (4 : ℝ) ^ j = (L / (2 : ℝ) ^ j) ^ 2 := by
        rw [← hp, div_pow]
      rw [heq, hs2] at hj'
      have hLj : 0 ≤ (1 / L ^ 2) * a i ^ 2 := by positivity
      dsimp [s] at hj'
      have hpow : ((L / (2 : ℝ) ^ j) ^ 2) ^ 2 = (L / (2 : ℝ) ^ j) ^ 4 := by
        ring
      rw [hpow] at hj'
      have hj'' : Real.sqrt (family.eigenvalue i.val) * a i ^ 2 ≤ 5 * F i j := by
        simpa [F, mul_assoc] using hj'
      linarith
  have hsumsum :
      (∑ i : Fin N, ∑' j, F i j) = ∑' j, D j := by
    symm
    exact Summable.tsum_finsetSum (fun i hi => hF i)
  have htotal := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hsample i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at htotal
  rw [hsumsum] at htotal
  have hu : ContinuousOn u (Set.uIcc 0 L) :=
    edp079GalerkinApproximation_continuousOn basis a
  have hux : ContinuousOn ux (Set.uIcc 0 L) :=
    edp079GalerkinApproximationX_continuousOn basis a
  have hud : ∀ x ∈ Set.Ioo 0 L, HasDerivAt u (ux x) x := by
    intro x hx
    change HasDerivAt (fun y => ∑ i : Fin N, a i * (basis.toGalerkinFamily.mode i).phi y)
      (∑ i : Fin N, a i * (basis.toGalerkinFamily.mode i).phix x) x
    exact HasDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => ((basis.toGalerkinFamily.mode i).hasDerivAt_phi x).const_mul (a i))
  have hm : (∫ x in (0 : ℝ)..L, u x ^ 2) = ∑ i : Fin N, a i ^ 2 := by
    dsimp [u]
    rw [edp079GalerkinApproximation_integral_sq_eq_massQuadraticForm]
    unfold edp079GalerkinMassQuadraticForm
    rw [(family.finite N).mass_orthonormal]
    simp [Matrix.one_apply, mul_ite, ite_mul, pow_two]
  have hp := edp079_poincare_1d hL.le
    (by simpa [Set.uIcc_of_le hL.le] using hu)
    (by simpa [Set.uIcc_of_le hL.le] using hux) hud
    (edp079GalerkinApproximation_zero_left basis.toGalerkinFamily a)
  rw [hm] at hp
  have hp' := mul_le_mul_of_nonneg_left hp (show 0 ≤ 1 / L ^ 2 by positivity)
  have hL0 : L ≠ 0 := ne_of_gt hL
  have hone : (1 / L ^ 2) * L ^ 2 = 1 := by field_simp
  rw [← mul_assoc, hone, one_mul] at hp'
  change _ ≤ (1 + 5 * C) * E
  linarith [hD.2]

/-- Real form of the high-frequency dyadic estimate: for every real sequence
with `Σ (m+1)² bₘ² < ∞`, `Σⱼ 4ʲ Σ_{m ≥ 2ʲ} bₘ² ≤ (4/3) Σ (m+1)² bₘ²`. -/
theorem edp079FractionH1_high_frequency_series_real (b : ℕ → ℝ)
    (hb : Summable (fun m => ((m + 1 : ℕ) : ℝ) ^ 2 * b m ^ 2)) :
    Summable (fun j => (4 : ℝ) ^ j * ∑' m, b (m + 2 ^ j) ^ 2) ∧
    (∑' j, (4 : ℝ) ^ j * ∑' m, b (m + 2 ^ j) ^ 2) ≤
      (4 / 3 : ℝ) * ∑' m, ((m + 1 : ℕ) : ℝ) ^ 2 * b m ^ 2 := by
  have hb2 : Summable (fun m => b m ^ 2) := by
    refine Summable.of_nonneg_of_le (fun m => sq_nonneg (b m)) (fun m => ?_) hb
    have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
      nlinarith
    nlinarith [sq_nonneg (b m)]
  let b' : ℕ → ℝ := fun k => b (k - 1)
  have hb' : ∀ m : ℕ, b' (m + 1) = b m := by
    intro m
    simp [b']
  have h := edp079FractionH1_high_frequency_series b'
  simp only [hb'] at h
  simp_rw [edp079FractionH1_high_kernel_shift _ b hb2] at h
  have hw0 : ∀ m : ℕ, 0 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * b m ^ 2 := fun m => by positivity
  rw [← ENNReal.ofReal_tsum_of_nonneg hw0 hb,
    ← ENNReal.ofReal_mul (by norm_num)] at h
  exact edp079FractionH1_real_series_of_ennreal_bound _ _
    (fun j => mul_nonneg (by positivity) (tsum_nonneg fun _ => sq_nonneg _))
    (mul_nonneg (by norm_num) (tsum_nonneg hw0)) h

/-- Real form of the low-frequency dyadic estimate:
`Σⱼ 4⁻ʲ Σ_{m < 2ʲ} (m+1)⁴ bₘ² ≤ (4/3) Σ (m+1)² bₘ²`. -/
theorem edp079FractionH1_low_frequency_series_real (b : ℕ → ℝ)
    (hb : Summable (fun m => ((m + 1 : ℕ) : ℝ) ^ 2 * b m ^ 2)) :
    Summable (fun j => (1 / 4 : ℝ) ^ j *
      ∑ m ∈ Finset.range (2 ^ j), ((((m + 1 : ℕ) : ℝ)) ^ 4 * b m ^ 2)) ∧
    (∑' j, (1 / 4 : ℝ) ^ j *
      ∑ m ∈ Finset.range (2 ^ j), ((((m + 1 : ℕ) : ℝ)) ^ 4 * b m ^ 2)) ≤
      (4 / 3 : ℝ) * ∑' m, ((m + 1 : ℕ) : ℝ) ^ 2 * b m ^ 2 := by
  let b' : ℕ → ℝ := fun k => b (k - 1)
  have hb' : ∀ m : ℕ, b' (m + 1) = b m := by
    intro m
    simp [b']
  have h := edp079FractionH1_low_frequency_series b'
  simp only [hb'] at h
  simp_rw [edp079FractionH1_low_kernel_range _ b] at h
  have hw0 : ∀ m : ℕ, 0 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * b m ^ 2 := fun m => by positivity
  rw [← ENNReal.ofReal_tsum_of_nonneg hw0 hb,
    ← ENNReal.ofReal_mul (by norm_num)] at h
  exact edp079FractionH1_real_series_of_ennreal_bound _ _
    (fun j => by positivity)
    (mul_nonneg (by norm_num) (tsum_nonneg hw0)) h

/-- Even extension, used to connect cosine coefficients to Fourier coefficients. -/
noncomputable def edp079FractionH1EvenExtension (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 0 then g (-x) else g x

theorem edp079FractionH1_evenExtension_continuous
    (g : ℝ → ℝ) (hg : Continuous g) :
    Continuous (edp079FractionH1EvenExtension g) := by
  unfold edp079FractionH1EvenExtension
  apply Continuous.if_le (hg.comp continuous_neg) hg continuous_id continuous_const
  intro x hx
  have : x = 0 := by simpa using hx
  simp [this]

theorem edp079FractionH1_evenExtension_neg (g : ℝ → ℝ) (x : ℝ) :
    edp079FractionH1EvenExtension g (-x) = edp079FractionH1EvenExtension g x := by
  unfold edp079FractionH1EvenExtension
  by_cases hx : x < 0
  · have hn : ¬-x ≤ 0 := by linarith
    have hp : x ≤ 0 := by linarith
    simp [hn, hp]
  · by_cases hx0 : x = 0
    · simp [hx0]
    · have hx' : 0 < x := lt_of_le_of_ne (le_of_not_gt hx) (Ne.symm hx0)
      have hp : ¬x ≤ 0 := by linarith
      have hn : -x ≤ 0 := by linarith
      simp [hn, hp]

theorem edp079FractionH1_evenExtension_eq_on
    (g : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L) (x : ℝ) (hx : x ∈ Set.uIcc 0 L) :
    edp079FractionH1EvenExtension g x = g x := by
  rw [Set.uIcc_of_le hL] at hx
  by_cases h : x ≤ 0
  · have hx' : x = 0 := le_antisymm h hx.1
    simp [hx', edp079FractionH1EvenExtension]
  · simp [edp079FractionH1EvenExtension, h]

theorem edp079FractionH1_evenExtension_sq_integral
    (g : ℝ → ℝ) (hg : Continuous g) (L : ℝ) (hL : 0 ≤ L) :
    (∫ x in -L..L, (edp079FractionH1EvenExtension g x) ^ 2) =
      2 * ∫ x in (0 : ℝ)..L, (g x) ^ 2 := by
  have h := edp079FractionH1_even_integral_double
    (fun x => edp079FractionH1EvenExtension g x ^ 2)
    ((edp079FractionH1_evenExtension_continuous g hg).pow 2)
    (fun x => by simp only [edp079FractionH1_evenExtension_neg]) L
  rw [h]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  simp only [edp079FractionH1_evenExtension_eq_on g L hL x hx]

/-- Parseval for the even extension on `[-L,L]`. -/
theorem edp079FractionH1_evenExtension_fourier_parseval
    (g : ℝ → ℝ) (hg : Continuous g) (L : ℝ) (hL : 0 < L) :
    HasSum (fun i : ℤ =>
      ‖fourierCoeffOn (show -L < L by linarith)
        (fun x => (edp079FractionH1EvenExtension g x : ℂ)) i‖ ^ 2)
      ((1 / L) * ∫ x in (0 : ℝ)..L, (g x) ^ 2) := by
  have ho : Continuous (edp079FractionH1EvenExtension g) :=
    edp079FractionH1_evenExtension_continuous g hg
  have hc : Continuous (fun x => (edp079FractionH1EvenExtension g x : ℂ)) :=
    Complex.continuous_ofReal.comp ho
  have hab : -L < L := by linarith
  have hm : MemLp (fun x => (edp079FractionH1EvenExtension g x : ℂ)) 2
      (volume.restrict (Set.Ioc (-L) L)) := by
    rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
    have hcont : Continuous
        (fun x : ℝ => ‖(edp079FractionH1EvenExtension g x : ℂ)‖ ^ 2) :=
      hc.norm.pow 2
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hs := hasSum_sq_fourierCoeffOn hab hm
  have hnorm : (fun x : ℝ => ‖(edp079FractionH1EvenExtension g x : ℂ)‖ ^ 2) =
      fun x => edp079FractionH1EvenExtension g x ^ 2 := by
    funext x
    simp [Complex.norm_real, sq_abs]
  rw [hnorm, edp079FractionH1_evenExtension_sq_integral g hg L hL.le] at hs
  have hL0 : L ≠ 0 := ne_of_gt hL
  convert hs using 1
  simp only [smul_eq_mul]
  field_simp
  ring

/-- Exact Fourier coefficients of the even extension at every integer frequency. -/
theorem edp079FractionH1_evenExtension_fourier_coefficient
    (g : ℝ → ℝ) (hg : Continuous g) (L : ℝ) (hL : 0 < L) (n : ℤ) :
    fourierCoeffOn (show -L < L by linarith)
      (fun x => (edp079FractionH1EvenExtension g x : ℂ)) n =
      ((∫ x in (0 : ℝ)..L,
        g x * Real.cos (((n : ℝ) * Real.pi / L) * x) : ℝ) : ℂ) / (L : ℂ) := by
  have hL0 : L ≠ 0 := ne_of_gt hL
  let F := edp079FractionH1EvenExtension g
  let freq : ℝ := (n : ℝ) * Real.pi / L
  have hF : Continuous F := edp079FractionH1_evenExtension_continuous g hg
  have hc : Continuous (fun x : ℝ => F x * Real.cos (freq * x)) :=
    hF.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hs : Continuous (fun x : ℝ => F x * Real.sin (freq * x)) :=
    hF.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hsin : (∫ x in -L..L, F x * Real.sin (freq * x)) = 0 := by
    apply edp079FractionH1_odd_integral_zero _ hs
    intro x
    have hn : F (-x) = F x := edp079FractionH1_evenExtension_neg g x
    rw [hn]
    simp
  have hcos : (∫ x in -L..L, F x * Real.cos (freq * x)) =
      2 * ∫ x in (0 : ℝ)..L, g x * Real.cos (freq * x) := by
    rw [edp079FractionH1_even_integral_double _ hc (by
      intro x
      have hn : F (-x) = F x := edp079FractionH1_evenExtension_neg g x
      rw [hn]
      simp) L]
    congr 1
    apply intervalIntegral.integral_congr
    intro x hx
    change F x * Real.cos (freq * x) = g x * Real.cos (freq * x)
    have he : F x = g x := edp079FractionH1_evenExtension_eq_on g L hL.le x hx
    rw [he]
  rw [fourierCoeffOn_eq_integral]
  have hpoint : ∀ x : ℝ,
      fourier (-n) (x : AddCircle (L - -L)) • ((F x : ℝ) : ℂ) =
        ((F x * Real.cos (freq * x) : ℝ) : ℂ) -
        Complex.I * ((F x * Real.sin (freq * x) : ℝ) : ℂ) := by
    intro x
    rw [fourier_coe_apply]
    have hexp : 2 * ↑Real.pi * Complex.I * ↑(-n) * ↑x / ↑(L - -L) =
        ((-(freq * x) : ℝ) : ℂ) * Complex.I := by
      dsimp [freq]
      push_cast
      field_simp
      ring
    rw [hexp, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, smul_eq_mul]
    push_cast
    ring
  change ((1 / (L - -L) : ℝ) • ∫ x in -L..L,
    fourier (-n) (x : AddCircle (L - -L)) • ((F x : ℝ) : ℂ)) =
      ((∫ x in (0 : ℝ)..L, g x * Real.cos (freq * x) : ℝ) : ℂ) / L
  simp_rw [hpoint]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, hcos, hsin]
  · simp only [Complex.ofReal_zero, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_zero,
      sub_zero, Complex.real_smul]
    push_cast
    field_simp
    ring
  · exact (Complex.continuous_ofReal.comp hc).intervalIntegrable _ _
  · exact (continuous_const.mul (Complex.continuous_ofReal.comp hs)).intervalIntegrable _ _

theorem edp079FractionH1_evenExtension_fourier_neg
    (g : ℝ → ℝ) (hg : Continuous g) (L : ℝ) (hL : 0 < L) (n : ℤ) :
    fourierCoeffOn (show -L < L by linarith)
      (fun x => (edp079FractionH1EvenExtension g x : ℂ)) (-n) =
    fourierCoeffOn (show -L < L by linarith)
      (fun x => (edp079FractionH1EvenExtension g x : ℂ)) n := by
  rw [edp079FractionH1_evenExtension_fourier_coefficient g hg L hL (-n),
    edp079FractionH1_evenExtension_fourier_coefficient g hg L hL n]
  simp only [Int.cast_neg, neg_mul, neg_div, Real.cos_neg]

theorem edp079FractionH1_evenExtension_fourier_zero
    (g : ℝ → ℝ) (hg : Continuous g) (L : ℝ) (hL : 0 < L)
    (hmean : (∫ x in (0 : ℝ)..L, g x) = 0) :
    fourierCoeffOn (show -L < L by linarith)
      (fun x => (edp079FractionH1EvenExtension g x : ℂ)) 0 = 0 := by
  rw [edp079FractionH1_evenExtension_fourier_coefficient g hg L hL 0]
  simp [hmean]

theorem edp079FractionH1_evenExtension_fourier_sq
    (g : ℝ → ℝ) (hg : Continuous g) (L : ℝ) (hL : 0 < L) (m : ℕ) :
    ‖fourierCoeffOn (show -L < L by linarith)
      (fun x => (edp079FractionH1EvenExtension g x : ℂ)) (m + 1 : ℤ)‖ ^ 2 =
    (edp079FractionH1Coefficient L (edp079FractionH1Cosine L) g m) ^ 2 / (2 * L) := by
  have hL0 : L ≠ 0 := ne_of_gt hL
  let a : ℝ := ∫ x in (0 : ℝ)..L,
    g x * Real.cos (((((m + 1 : ℕ) : ℝ)) * Real.pi / L) * x)
  have ha : edp079FractionH1Coefficient L (edp079FractionH1Cosine L) g m =
      Real.sqrt (2 / L) * a := by
    unfold edp079FractionH1Coefficient edp079FractionH1Cosine
    have heq : (fun x : ℝ => g x * (Real.sqrt (2 / L) *
        Real.cos (((((m + 1 : ℕ) : ℝ)) * Real.pi / L) * x))) =
        fun x => Real.sqrt (2 / L) * (g x *
          Real.cos (((((m + 1 : ℕ) : ℝ)) * Real.pi / L) * x)) := by
      funext x
      ring
    rw [heq, intervalIntegral.integral_const_mul]
  rw [edp079FractionH1_evenExtension_fourier_coefficient g hg L hL, ha]
  have hs : (Real.sqrt (2 / L)) ^ 2 = 2 / L := Real.sq_sqrt (by positivity)
  have hint : (∫ x in (0 : ℝ)..L,
      g x * Real.cos (((((m + 1 : ℤ) : ℝ) * Real.pi / L) * x))) = a := by
    simp [a]
  rw [hint]
  simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs, mul_pow, hs]
  field_simp

/-- Parseval for normalized cosine coefficients of a continuous function with
zero mean on `[0,L]`. -/
theorem edp079FractionH1_cosine_parseval_global
    (g : ℝ → ℝ) (hg : Continuous g) (L : ℝ) (hL : 0 < L)
    (hmean : (∫ x in (0 : ℝ)..L, g x) = 0) :
    HasSum (fun m => edp079FractionH1Coefficient L (edp079FractionH1Cosine L) g m ^ 2)
      (∫ x in (0 : ℝ)..L, g x ^ 2) := by
  let z : ℤ → ℝ := fun n =>
    ‖fourierCoeffOn (show -L < L by linarith)
      (fun x => (edp079FractionH1EvenExtension g x : ℂ)) n‖ ^ 2
  have hz0 : z 0 = 0 := by
    simp [z, edp079FractionH1_evenExtension_fourier_zero g hg L hL hmean]
  have hzneg : ∀ n : ℤ, z (-n) = z n := by
    intro n
    simp [z, edp079FractionH1_evenExtension_fourier_neg g hg L hL n]
  have hs := (edp079FractionH1_evenExtension_fourier_parseval g hg L hL).nat_add_neg
  change HasSum (fun n : ℕ => z n + z (-n))
    ((1 / L) * (∫ x in (0 : ℝ)..L, g x ^ 2) + z 0) at hs
  simp only [hz0, add_zero, hzneg, ← two_mul] at hs
  have hshift := (hasSum_nat_add_iff' 1).2 hs
  simp only [Finset.sum_range_one] at hshift
  have hshift' : HasSum (fun n : ℕ => 2 * z (↑(n + 1)))
      ((1 / L) * ∫ x in (0 : ℝ)..L, g x ^ 2) := by
    simpa [hz0] using hshift
  have hpoint : ∀ m : ℕ, 2 * z (↑(m + 1)) =
      (1 / L) * (edp079FractionH1Coefficient L (edp079FractionH1Cosine L) g m ^ 2) := by
    intro m
    dsimp [z]
    rw [edp079FractionH1_evenExtension_fourier_sq g hg L hL m]
    have hL0 : L ≠ 0 := ne_of_gt hL
    field_simp
  have hscaled : HasSum
      (fun m => (1 / L) *
        (edp079FractionH1Coefficient L (edp079FractionH1Cosine L) g m ^ 2))
      ((1 / L) * ∫ x in (0 : ℝ)..L, g x ^ 2) := by
    convert hshift' using 1
    funext m
    simpa using (hpoint m).symm
  have h := hscaled.mul_left L
  have hL0 : L ≠ 0 := ne_of_gt hL
  simpa [mul_assoc, hL0] using h

/-- Parseval for normalized cosine coefficients of an interval-continuous
function with zero mean. -/
theorem edp079FractionH1_cosine_parseval
    (g : ℝ → ℝ) (L : ℝ) (hL : 0 < L)
    (hg : ContinuousOn g (Set.uIcc 0 L))
    (hmean : (∫ x in (0 : ℝ)..L, g x) = 0) :
    HasSum (fun m => edp079FractionH1Coefficient L (edp079FractionH1Cosine L) g m ^ 2)
      (∫ x in (0 : ℝ)..L, g x ^ 2) := by
  obtain ⟨v, hv, heq⟩ := edp079FractionH1_interval_continuous_extension g L hL hg
  have hcongr : ∀ (F : ℝ → ℝ → ℝ),
      (∫ x in (0 : ℝ)..L, F x (v x)) = ∫ x in (0 : ℝ)..L, F x (g x) := by
    intro F
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hL.le] at hx
    change F x (v x) = F x (g x)
    rw [heq x hx]
  have hvmean : (∫ x in (0 : ℝ)..L, v x) = 0 := by
    simpa using (hcongr (fun _ y => y)).trans hmean
  have hc : ∀ m, edp079FractionH1Coefficient L (edp079FractionH1Cosine L) v m =
      edp079FractionH1Coefficient L (edp079FractionH1Cosine L) g m := by
    intro m
    exact hcongr (fun x y => y * edp079FractionH1Cosine L m x)
  have hi : (∫ x in (0 : ℝ)..L, v x ^ 2) = ∫ x in (0 : ℝ)..L, g x ^ 2 :=
    hcongr (fun _ y => y ^ 2)
  have hs := edp079FractionH1_cosine_parseval_global v hv L hL hvmean
  simpa only [hc, hi] using hs

/-- Exact Parseval identity for the gradient of a Dirichlet function:
`‖uₓ‖² = Σ ((m+1)π/L)² bₘ²`, where `bₘ` are its sine coefficients. -/
theorem edp079FractionH1_derivative_sine_parseval
    (L : ℝ) (hL : 0 < L)
    (u ux : ℝ → ℝ)
    (hu : ContinuousOn u (Set.uIcc 0 L))
    (hux : ContinuousOn ux (Set.uIcc 0 L))
    (hu' : ∀ x ∈ Set.Ioo 0 L, HasDerivAt u (ux x) x)
    (hu0 : u 0 = 0) (huL : u L = 0) :
    HasSum (fun m => (((m + 1 : ℕ) : ℝ) * Real.pi / L) ^ 2 *
      edp079FractionH1SineCoefficient L u m ^ 2)
      (∫ x in (0 : ℝ)..L, ux x ^ 2) := by
  have hmean : (∫ x in (0 : ℝ)..L, ux x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le
      (by simpa [Set.uIcc_of_le hL.le] using hu) hu' hux.intervalIntegrable, hu0, huL]
    ring
  have h := edp079FractionH1_cosine_parseval ux L hL hux hmean
  simp only [edp079FractionH1_normalized_derivative_coefficient L hL _ u ux
    hu hux hu' hu0 huL, mul_pow] at h
  exact h

/-- Both Parseval identities for an element of a spectral Galerkin space. -/
theorem edp079FractionH1_galerkin_sine_parseval (L : ℝ) (hL : 0 < L) {N : ℕ}
    (family : EDP079SpectralEigenGalerkinFamily L) (a : EDP079GalerkinCoefficients N) :
    let u := edp079GalerkinApproximation (family.finite N).toGalerkinFamily a
    let ux := edp079GalerkinApproximationX (family.finite N).toGalerkinFamily a
    HasSum (fun m => edp079FractionH1SineCoefficient L u m ^ 2)
      (∫ x in (0 : ℝ)..L, u x ^ 2) ∧
    HasSum (fun m => (((m + 1 : ℕ) : ℝ) * Real.pi / L) ^ 2 *
      edp079FractionH1SineCoefficient L u m ^ 2)
      (∫ x in (0 : ℝ)..L, ux x ^ 2) := by
  dsimp only
  let basis := (family.finite N).toEDP079IntervalIndependentGalerkinFamily
  let u := edp079GalerkinApproximation basis.toGalerkinFamily a
  let ux := edp079GalerkinApproximationX basis.toGalerkinFamily a
  have hu : ContinuousOn u (Set.uIcc 0 L) :=
    edp079GalerkinApproximation_continuousOn basis a
  have hux : ContinuousOn ux (Set.uIcc 0 L) :=
    edp079GalerkinApproximationX_continuousOn basis a
  have hud : ∀ x ∈ Set.Ioo 0 L, HasDerivAt u (ux x) x := by
    intro x hx
    change HasDerivAt (fun y => ∑ i : Fin N, a i * (basis.toGalerkinFamily.mode i).phi y)
      (∑ i : Fin N, a i * (basis.toGalerkinFamily.mode i).phix x) x
    exact HasDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => ((basis.toGalerkinFamily.mode i).hasDerivAt_phi x).const_mul (a i))
  have hu0 : u 0 = 0 := edp079GalerkinApproximation_zero_left basis.toGalerkinFamily a
  have huL : u L = 0 := edp079GalerkinApproximation_zero_right basis.toGalerkinFamily a
  exact ⟨edp079FractionH1_sine_parseval u L hL hu hu0,
    edp079FractionH1_derivative_sine_parseval L hL u ux hu hux hud hu0 huL⟩

section DyadicIntegralDiscretization

open Filter Topology

/-- The finite spectral K-functional is the infimum of the physical
mass-plus-bending cost over all competitors of the same Galerkin space. -/
theorem edp079FractionH1K_physical_iInf
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (a : EDP079GalerkinCoefficients N) (t : ℝ) :
    (⨅ z : EDP079GalerkinCoefficients N,
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinApproximation (family.finite N).toGalerkinFamily a x -
         edp079GalerkinApproximation (family.finite N).toGalerkinFamily z x) ^ 2) +
      t ^ 2 * (∫ x in (0 : ℝ)..L,
        (edp079GalerkinApproximationXX (family.finite N).toGalerkinFamily z x) ^ 2)) =
    ∑ i : Fin N, (t ^ 2 * family.eigenvalue i.val /
      (1 + t ^ 2 * family.eigenvalue i.val)) * a i ^ 2 := by
  let P : EDP079GalerkinCoefficients N → ℝ := fun z =>
    (∫ x in (0 : ℝ)..L,
      (edp079GalerkinApproximation (family.finite N).toGalerkinFamily a x -
       edp079GalerkinApproximation (family.finite N).toGalerkinFamily z x) ^ 2) +
    t ^ 2 * (∫ x in (0 : ℝ)..L,
      (edp079GalerkinApproximationXX (family.finite N).toGalerkinFamily z x) ^ 2)
  let K := ∑ i : Fin N, (t ^ 2 * family.eigenvalue i.val /
    (1 + t ^ 2 * family.eigenvalue i.val)) * a i ^ 2
  have hlow : ∀ z, K ≤ P z := by
    intro z
    dsimp only [P, K]
    rw [edp079FractionH1K_physical_identity]
    have hn : 0 ≤ ∑ i : Fin N, (1 + t ^ 2 * family.eigenvalue i.val) *
        (z i - edp079FractionH1KMinimizer family a t i) ^ 2 := by
      apply Finset.sum_nonneg
      intro i hi
      have he := (family.eigenvalue_pos i.val).le
      positivity
    linarith
  have hmin : P (edp079FractionH1KMinimizer family a t) = K := by
    dsimp only [P, K]
    rw [edp079FractionH1K_physical_identity]
    simp
  change (⨅ z, P z) = K
  apply le_antisymm
  · calc
      (⨅ z, P z) ≤ P (edp079FractionH1KMinimizer family a t) :=
        ciInf_le ⟨K, by rintro _ ⟨z, rfl⟩; exact hlow z⟩ _
      _ = K := hmin
  · exact le_ciInf hlow

/-- Exact `dt / t²` representation of the quarter-spectral energy by the
physical infimum over the Galerkin space. -/
theorem edp079FractionH1K_physical_iInf_integral
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (a : EDP079GalerkinCoefficients N) :
    (∫ t in Set.Ioi (0 : ℝ), (t ^ 2)⁻¹ *
      ⨅ z : EDP079GalerkinCoefficients N,
        ((∫ x in (0 : ℝ)..L,
          (edp079GalerkinApproximation (family.finite N).toGalerkinFamily a x -
           edp079GalerkinApproximation (family.finite N).toGalerkinFamily z x) ^ 2) +
        t ^ 2 * (∫ x in (0 : ℝ)..L,
          (edp079GalerkinApproximationXX (family.finite N).toGalerkinFamily z x) ^ 2))) =
      (Real.pi / 2) * ∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) * a i ^ 2 := by
  simp_rw [edp079FractionH1K_physical_iInf family a]
  exact edp079FractionH1K_weighted_integral family a

/-- On one dyadic interval `[(d/2)², d²]`, the K-kernel integrates to at most
three times its sampled value at `t = d²`. -/
theorem edp079FractionH1K_kernel_dyadic_interval
    (ell d : ℝ) (hell : 0 ≤ ell) (hd : 0 < d) :
    (∫ s in (d / 2) ^ 2..d ^ 2, ell / (1 + s ^ 2 * ell)) ≤
      3 * (d ^ 2 * ell / (1 + d ^ 4 * ell)) := by
  let c : ℝ := d ^ 4 * ell / (1 + d ^ 4 * ell)
  have ha : 0 < (d / 2) ^ 2 := by positivity
  have hab : (d / 2) ^ 2 ≤ d ^ 2 := by nlinarith [sq_nonneg d]
  have hsub : ∀ s ∈ Set.uIcc ((d / 2) ^ 2) (d ^ 2), 0 < s := by
    intro s hs
    rw [Set.uIcc_of_le hab] at hs
    exact lt_of_lt_of_le ha hs.1
  have hcont_inv : ContinuousOn (fun s : ℝ => (s ^ 2)⁻¹)
      (Set.uIcc ((d / 2) ^ 2) (d ^ 2)) := by
    apply ContinuousOn.inv₀ (continuous_pow 2).continuousOn
    intro s hs
    exact pow_ne_zero 2 (ne_of_gt (hsub s hs))
  have hker : Continuous (fun s : ℝ => ell / (1 + s ^ 2 * ell)) :=
    continuous_const.div (by fun_prop) (fun s => by positivity)
  have hpoint : ∀ s ∈ Set.Icc ((d / 2) ^ 2) (d ^ 2),
      ell / (1 + s ^ 2 * ell) ≤ c * (s ^ 2)⁻¹ := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le ha hs.1
    have hs2 : s ^ 2 ≤ d ^ 4 := by
      have h := pow_le_pow_left₀ hs0.le hs.2 2
      calc
        s ^ 2 ≤ (d ^ 2) ^ 2 := h
        _ = d ^ 4 := by ring
    have hrw : c * (s ^ 2)⁻¹ = d ^ 4 * ell / ((1 + d ^ 4 * ell) * s ^ 2) := by
      dsimp [c]
      field_simp
    rw [hrw, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hs2 hell]
  have hmono := intervalIntegral.integral_mono_on hab (hker.intervalIntegrable (μ := volume) _ _)
    ((hcont_inv.intervalIntegrable).const_mul c) hpoint
  have hderiv : ∀ s ∈ Set.uIcc ((d / 2) ^ 2) (d ^ 2),
      HasDerivAt (fun y : ℝ => -y⁻¹) ((s ^ 2)⁻¹) s := by
    intro s hs
    have h := (hasDerivAt_inv (ne_of_gt (hsub s hs))).neg
    rw [neg_neg] at h
    exact h
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    hcont_inv.intervalIntegrable
  rw [intervalIntegral.integral_const_mul, hint] at hmono
  have hd0 : d ≠ 0 := ne_of_gt hd
  have hval : c * (-(d ^ 2)⁻¹ - -((d / 2) ^ 2)⁻¹) =
      3 * (d ^ 2 * ell / (1 + d ^ 4 * ell)) := by
    dsimp [c]
    have hden : 1 + d ^ 4 * ell ≠ 0 := by positivity
    field_simp
    ring
  linarith

/-- Beyond `t = c`, the K-kernel integrates to at most `1/c`. -/
theorem edp079FractionH1K_kernel_tail
    (ell c : ℝ) (hell : 0 < ell) (hc : 0 < c) :
    (∫ s in Set.Ioi c, ell / (1 + s ^ 2 * ell)) ≤ c⁻¹ := by
  have hf : IntegrableOn (fun s : ℝ => ell / (1 + s ^ 2 * ell)) (Set.Ioi c) := by
    have h := (edp079FractionH1K_kernel_integrable ell 1 hell).mono_set
      (Set.Ioi_subset_Ioi hc.le)
    simpa using h
  have hg : IntegrableOn (fun s : ℝ => s ^ (-2 : ℝ)) (Set.Ioi c) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hc
  have hmono := setIntegral_mono_on hf hg measurableSet_Ioi (by
    intro s hs
    have hs0 : 0 < s := lt_trans hc hs
    rw [Real.rpow_neg hs0.le, Real.rpow_two, div_le_iff₀ (by positivity),
      inv_mul_eq_div, le_div_iff₀ (by positivity)]
    nlinarith)
  rw [integral_Ioi_rpow_of_lt (by norm_num) hc] at hmono
  have hval : -c ^ ((-2 : ℝ) + 1) / ((-2 : ℝ) + 1) = c⁻¹ := by
    norm_num [Real.rpow_neg_one]
  linarith

/-- Splitting an integral over `(a, ∞)` at `b ≥ a`. -/
theorem edp079FractionH1_integral_Ioi_split
    (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) (hf : IntegrableOn f (Set.Ioi a)) :
    (∫ t in Set.Ioi a, f t) = (∫ t in a..b, f t) + ∫ t in Set.Ioi b, f t := by
  have h := setIntegral_union (Set.Ioc_disjoint_Ioi_same (a := a) (b := b))
    measurableSet_Ioi (hf.mono_set Set.Ioc_subset_Ioi_self)
    (hf.mono_set (Set.Ioi_subset_Ioi hab))
  rw [Set.Ioc_union_Ioi_eq_Ioi hab] at h
  rw [h, intervalIntegral.integral_of_le hab]

/-- The modal kernel `Σ λ/(1+t²λ) a²`, i.e. `K(t)/t²`. -/
noncomputable def edp079FractionH1KKernel
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (a : EDP079GalerkinCoefficients N) (t : ℝ) : ℝ :=
  ∑ i : Fin N, family.eigenvalue i.val / (1 + t ^ 2 * family.eigenvalue i.val) * a i ^ 2

theorem edp079FractionH1KKernel_continuous
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (a : EDP079GalerkinCoefficients N) :
    Continuous (edp079FractionH1KKernel family a) := by
  unfold edp079FractionH1KKernel
  apply continuous_finsetSum
  intro i hi
  have he := (family.eigenvalue_pos i.val).le
  exact (continuous_const.div (by fun_prop) (fun s => by positivity)).mul continuous_const

theorem edp079FractionH1KKernel_integrable
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (a : EDP079GalerkinCoefficients N) :
    IntegrableOn (edp079FractionH1KKernel family a) (Set.Ioi 0) := by
  unfold edp079FractionH1KKernel
  apply integrable_finsetSum
  intro i hi
  exact edp079FractionH1K_kernel_integrable _ _ (family.eigenvalue_pos i.val)

/-- Telescoping over the first `J` dyadic intervals and the tail beyond `L²`. -/
theorem edp079FractionH1KKernel_dyadic_partial
    {L : ℝ} (hL : 0 < L) (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (a : EDP079GalerkinCoefficients N) (J : ℕ) :
    (∫ t in Set.Ioi ((L / (2 : ℝ) ^ J) ^ 2), edp079FractionH1KKernel family a t) ≤
      (∑ i : Fin N, a i ^ 2) / L ^ 2 +
        3 * ∑ j ∈ Finset.range J,
          (let d := L / (2 : ℝ) ^ j
           ∑ i : Fin N, (d ^ 2 * family.eigenvalue i.val /
             (1 + d ^ 4 * family.eigenvalue i.val)) * a i ^ 2) := by
  have hG := edp079FractionH1KKernel_integrable family a
  have hGc := edp079FractionH1KKernel_continuous family a
  induction J with
  | zero =>
    simp only [pow_zero, div_one, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    have hL2 : 0 < L ^ 2 := by positivity
    unfold edp079FractionH1KKernel
    rw [integral_finsetSum]
    · rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro i hi
      rw [integral_mul_const, div_eq_mul_inv, mul_comm (a i ^ 2)]
      exact mul_le_mul_of_nonneg_right
        (edp079FractionH1K_kernel_tail _ _ (family.eigenvalue_pos i.val) hL2)
        (sq_nonneg _)
    · intro i hi
      exact (edp079FractionH1K_kernel_integrable _ _ (family.eigenvalue_pos i.val)).mono_set
        (Set.Ioi_subset_Ioi hL2.le)
  | succ J ih =>
    let d := L / (2 : ℝ) ^ J
    have hd : 0 < d := by positivity
    have hnext : L / (2 : ℝ) ^ (J + 1) = d / 2 := by
      dsimp [d]
      rw [pow_succ]
      ring
    rw [hnext]
    have hsplit := edp079FractionH1_integral_Ioi_split (edp079FractionH1KKernel family a)
      ((d / 2) ^ 2) (d ^ 2) (by nlinarith [sq_nonneg d])
      (hG.mono_set (Set.Ioi_subset_Ioi (by positivity)))
    rw [hsplit]
    have hstep : (∫ t in (d / 2) ^ 2..d ^ 2, edp079FractionH1KKernel family a t) ≤
        3 * ∑ i : Fin N, (d ^ 2 * family.eigenvalue i.val /
          (1 + d ^ 4 * family.eigenvalue i.val)) * a i ^ 2 := by
      unfold edp079FractionH1KKernel
      rw [intervalIntegral.integral_finsetSum, Finset.mul_sum]
      · apply Finset.sum_le_sum
        intro i hi
        rw [intervalIntegral.integral_mul_const, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (edp079FractionH1K_kernel_dyadic_interval _ _
            (family.eigenvalue_pos i.val).le hd) (sq_nonneg _)
      · intro i hi
        have he := (family.eigenvalue_pos i.val).le
        exact ((continuous_const.div (by fun_prop) (fun s => by positivity)).mul
          continuous_const).intervalIntegrable _ _
    rw [Finset.sum_range_succ]
    change _ ≤ _ + 3 * (_ + ∑ i : Fin N, (d ^ 2 * family.eigenvalue i.val /
      (1 + d ^ 4 * family.eigenvalue i.val)) * a i ^ 2)
    change (∫ t in Set.Ioi (d ^ 2), edp079FractionH1KKernel family a t) ≤ _ at ih
    linarith

/-- Integral discretization: the full `dt/t²` integral of the K-functional
is bounded by the low-frequency mass plus three times the dyadic samples. -/
theorem edp079FractionH1K_weighted_integral_dyadic_le
    {L : ℝ} (hL : 0 < L) (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (a : EDP079GalerkinCoefficients N) :
    let D : ℕ → ℝ := fun j =>
      let d := L / (2 : ℝ) ^ j
      ∑ i : Fin N, (d ^ 2 * family.eigenvalue i.val /
        (1 + d ^ 4 * family.eigenvalue i.val)) * a i ^ 2
    Summable D →
    (Real.pi / 2) * ∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) * a i ^ 2 ≤
      (∑ i : Fin N, a i ^ 2) / L ^ 2 + 3 * ∑' j, D j := by
  intro D hD
  have hG := edp079FractionH1KKernel_integrable family a
  have hGc := edp079FractionH1KKernel_continuous family a
  let Λ : ℝ := ∑ i : Fin N, family.eigenvalue i.val * a i ^ 2
  have hD0 : ∀ j, 0 ≤ D j := by
    intro j
    dsimp [D]
    apply Finset.sum_nonneg
    intro i hi
    have he := (family.eigenvalue_pos i.val).le
    positivity
  have htotal : (∫ t in Set.Ioi (0 : ℝ), edp079FractionH1KKernel family a t) =
      (Real.pi / 2) * ∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) * a i ^ 2 :=
    edp079FractionH1K_integrated_spectral_energy family a
  have hbound : ∀ J : ℕ,
      (Real.pi / 2) * ∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) * a i ^ 2 ≤
        (L / (2 : ℝ) ^ J) ^ 2 * Λ +
          ((∑ i : Fin N, a i ^ 2) / L ^ 2 + 3 * ∑' j, D j) := by
    intro J
    let tJ := (L / (2 : ℝ) ^ J) ^ 2
    have htJ : 0 ≤ tJ := sq_nonneg _
    rw [← htotal, edp079FractionH1_integral_Ioi_split _ 0 tJ htJ hG]
    have hlow : (∫ t in (0 : ℝ)..tJ, edp079FractionH1KKernel family a t) ≤ tJ * Λ := by
      have hmono := intervalIntegral.integral_mono_on htJ (hGc.intervalIntegrable _ _)
        (show IntervalIntegrable (fun _ : ℝ => Λ) volume 0 tJ from
          continuous_const.intervalIntegrable _ _) (by
          intro s hs
          unfold edp079FractionH1KKernel
          apply Finset.sum_le_sum
          intro i hi
          have he := family.eigenvalue_pos i.val
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          rw [div_le_iff₀ (by positivity)]
          nlinarith [mul_nonneg (sq_nonneg s) he.le])
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
      exact hmono
    have hpart := edp079FractionH1KKernel_dyadic_partial hL family a J
    have hsum : (∑ j ∈ Finset.range J, D j) ≤ ∑' j, D j :=
      hD.sum_le_tsum _ (fun j _ => hD0 j)
    change _ ≤ _ + 3 * ∑ j ∈ Finset.range J, D j at hpart
    change _ + _ ≤ tJ * Λ + _
    linarith
  have hlim : Tendsto (fun J : ℕ => (L / (2 : ℝ) ^ J) ^ 2 * Λ +
      ((∑ i : Fin N, a i ^ 2) / L ^ 2 + 3 * ∑' j, D j)) atTop
      (𝓝 ((∑ i : Fin N, a i ^ 2) / L ^ 2 + 3 * ∑' j, D j)) := by
    have hq := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 1 / 4 by norm_num) (show (1 / 4 : ℝ) < 1 by norm_num)
    have heq : (fun J : ℕ => (L / (2 : ℝ) ^ J) ^ 2 * Λ) =
        fun J : ℕ => (L ^ 2 * Λ) * (1 / 4 : ℝ) ^ J := by
      funext J
      have hp : ((2 : ℝ) ^ J) ^ 2 = (4 : ℝ) ^ J := by
        rw [pow_two, ← mul_pow]
        norm_num
      rw [div_pow, hp, one_div_pow]
      ring
    have h0 := (hq.const_mul (L ^ 2 * Λ)).add_const
      ((∑ i : Fin N, a i ^ 2) / L ^ 2 + 3 * ∑' j, D j)
    rw [mul_zero, zero_add] at h0
    exact h0.congr (fun J => by rw [congrFun heq J])
  exact ge_of_tendsto' hlim hbound

/-- Integral form of the uniform quarter-spectral bound:
`(π/2) Σ √λ v² ≤ (1 + 3C) ‖vₓ‖²`. -/
theorem edp079FractionH1_quarter_spectral_integral_le_gradient
    (L : ℝ) (hL : 0 < L) {N : ℕ}
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : EDP079GalerkinCoefficients N) :
    (Real.pi / 2) * ∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) * a i ^ 2 ≤
      (1 + 3 * (4 * (1 + Real.pi ^ 4) / Real.pi ^ 2 +
        (6053 / 105 : ℝ) * (2 * Real.sqrt 2 / (Real.sqrt 2 - 1)))) *
        ∫ x in (0 : ℝ)..L,
          edp079GalerkinApproximationX (family.finite N).toGalerkinFamily a x ^ 2 := by
  let basis := (family.finite N).toEDP079IntervalIndependentGalerkinFamily
  let u := edp079GalerkinApproximation basis.toGalerkinFamily a
  let ux := edp079GalerkinApproximationX basis.toGalerkinFamily a
  let E := ∫ x in (0 : ℝ)..L, ux x ^ 2
  let C := 4 * (1 + Real.pi ^ 4) / Real.pi ^ 2 +
    (6053 / 105 : ℝ) * (2 * Real.sqrt 2 / (Real.sqrt 2 - 1))
  let D : ℕ → ℝ := fun j =>
    let d := L / (2 : ℝ) ^ j
    ∑ i : Fin N, (d ^ 2 * family.eigenvalue i.val /
      (1 + d ^ 4 * family.eigenvalue i.val)) * a i ^ 2
  have hD := edp079FractionH1K_dyadic_sample_series L hL family a
  change Summable D ∧ (∑' j, D j) ≤ C * E at hD
  have hI := edp079FractionH1K_weighted_integral_dyadic_le hL family a hD.1
  change _ ≤ _ + 3 * ∑' j, D j at hI
  have hu : ContinuousOn u (Set.uIcc 0 L) :=
    edp079GalerkinApproximation_continuousOn basis a
  have hux : ContinuousOn ux (Set.uIcc 0 L) :=
    edp079GalerkinApproximationX_continuousOn basis a
  have hud : ∀ x ∈ Set.Ioo 0 L, HasDerivAt u (ux x) x := by
    intro x hx
    change HasDerivAt (fun y => ∑ i : Fin N, a i * (basis.toGalerkinFamily.mode i).phi y)
      (∑ i : Fin N, a i * (basis.toGalerkinFamily.mode i).phix x) x
    exact HasDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => ((basis.toGalerkinFamily.mode i).hasDerivAt_phi x).const_mul (a i))
  have hm : (∫ x in (0 : ℝ)..L, u x ^ 2) = ∑ i : Fin N, a i ^ 2 := by
    dsimp [u]
    rw [edp079GalerkinApproximation_integral_sq_eq_massQuadraticForm]
    unfold edp079GalerkinMassQuadraticForm
    rw [(family.finite N).mass_orthonormal]
    simp [Matrix.one_apply, mul_ite, ite_mul, pow_two]
  have hp := edp079_poincare_1d hL.le
    (by simpa [Set.uIcc_of_le hL.le] using hu)
    (by simpa [Set.uIcc_of_le hL.le] using hux) hud
    (edp079GalerkinApproximation_zero_left basis.toGalerkinFamily a)
  rw [hm] at hp
  have hL2 : 0 < L ^ 2 := by positivity
  have hp' : (∑ i : Fin N, a i ^ 2) / L ^ 2 ≤ E := by
    rw [div_le_iff₀ hL2]
    change _ ≤ L ^ 2 * E at hp
    linarith
  change _ ≤ (1 + 3 * C) * E
  linarith [hD.2]

end DyadicIntegralDiscretization

end EDP079

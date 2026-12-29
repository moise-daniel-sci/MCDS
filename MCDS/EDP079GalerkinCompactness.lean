module

public import MCDS.EDP079GalerkinLyapunov
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

open Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace EDP079

/-- The spatial profile used in the high-frequency Galerkin example. -/
noncomputable def edp079HighFrequencyMode (n : ℕ) :
    EDP079RegularClampedTest (2 * Real.pi) where
  phi x := (1 - Real.cos ((n + 1 : ℝ) * x)) / (n + 1 : ℝ) ^ 2
  phix x := Real.sin ((n + 1 : ℝ) * x) / (n + 1 : ℝ)
  phixx x := Real.cos ((n + 1 : ℝ) * x)
  phi_continuousOn := by fun_prop
  phix_continuousOn := by fun_prop
  phixx_continuousOn := by fun_prop
  hasDerivAt_phi := by
    intro x
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    have hd := ((hasDerivAt_const x (1 : ℝ)).sub
      ((Real.hasDerivAt_cos ((n + 1 : ℝ) * x)).comp x
        ((hasDerivAt_id x).const_mul (n + 1 : ℝ)))).div_const ((n + 1 : ℝ) ^ 2)
    change HasDerivAt (fun y => (1 - Real.cos ((n + 1 : ℝ) * y)) /
      (n + 1 : ℝ) ^ 2) _ x at hd
    convert hd using 1
    field_simp
    ring
  hasDerivAt_phix := by
    intro x
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    have hd := ((Real.hasDerivAt_sin ((n + 1 : ℝ) * x)).comp x
      ((hasDerivAt_id x).const_mul (n + 1 : ℝ))).div_const (n + 1 : ℝ)
    change HasDerivAt (fun y => Real.sin ((n + 1 : ℝ) * y) /
      (n + 1 : ℝ)) _ x at hd
    convert hd using 1
    field_simp
  phi_zero_left := by simp
  phi_zero_right := by
    have hcos : Real.cos ((n + 1 : ℝ) * (2 * Real.pi)) = 1 := by
      simpa using Real.cos_nat_mul_two_pi (n + 1)
    simp [hcos]
  phix_zero_left := by simp
  phix_zero_right := by
    have hsin : Real.sin ((n + 1 : ℝ) * (2 * Real.pi)) = 0 := by
      simpa using Real.sin_add_nat_mul_two_pi 0 (n + 1)
    simp [hsin]

/-- The negative curvature of a clamped mode need not be an admissible
Galerkin test: every linear combination of clamped modes vanishes at zero. -/
theorem edp079HighFrequency_neg_curvature_not_galerkin_test
    {N : ℕ} (basis : EDP079GalerkinFamily (2 * Real.pi) N) (n : ℕ) :
    ¬ ∃ d : EDP079GalerkinCoefficients N,
      edp079GalerkinApproximation basis d =
        fun x => -(edp079HighFrequencyMode n).phixx x := by
  rintro ⟨d, h⟩
  have hzero := edp079GalerkinApproximation_zero_left basis d
  have heval := congrFun h 0
  rw [hzero] at heval
  simp [edp079HighFrequencyMode] at heval

/-- The negative-curvature test follows from the modal equations only when
the test and its two represented derivatives belong to the Galerkin space. -/
theorem edp079GalerkinTrajectorySystem_neg_curvature_test_at
    {L : ℝ} {n : ℕ} (basis : EDP079GalerkinFamily L n)
    (trajectory : EDP079GalerkinTrajectory n)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ) (t : ℝ)
    (hSystem : EDP079GalerkinTrajectorySystem basis trajectory
      ρ₀ ν γ ε κ c Vprime)
    (d : EDP079GalerkinCoefficients n) (q r : ℝ → ℝ)
    (hTest : edp079GalerkinApproximation basis d =
      fun x => -edp079GalerkinFieldXX basis trajectory t x)
    (hTestX : edp079GalerkinApproximationX basis d = fun x => -q x)
    (hTestXX : edp079GalerkinApproximationXX basis d = fun x => -r x)
    (hModeIntegrable : ∀ k : Fin n,
      IntervalIntegrable
        (fun x =>
          edp079ContinuousWeakResidualDensity ρ₀ ν γ ε κ c Vprime
            (edp079GalerkinField basis trajectory t)
            (edp079GalerkinFieldT basis trajectory t)
            (edp079GalerkinFieldTT basis trajectory t)
            (edp079GalerkinFieldX basis trajectory t)
            (edp079GalerkinFieldXX basis trajectory t)
            (edp079GalerkinFieldXT basis trajectory t)
            (basis.mode k).phi (basis.mode k).phix (basis.mode k).phixx x)
        volume 0 L) :
    edp079ContinuousWeakResidual L ρ₀ ν γ ε κ c Vprime
      (edp079GalerkinField basis trajectory t)
      (edp079GalerkinFieldT basis trajectory t)
      (edp079GalerkinFieldTT basis trajectory t)
      (edp079GalerkinFieldX basis trajectory t)
      (edp079GalerkinFieldXX basis trajectory t)
      (edp079GalerkinFieldXT basis trajectory t)
      (fun x => -edp079GalerkinFieldXX basis trajectory t x)
      (fun x => -q x) (fun x => -r x) = 0 := by
  have h := edp079GalerkinTrajectory_weighted_residual_eq_at
    basis trajectory ρ₀ ν γ ε κ c Vprime t d hModeIntegrable
  have hzero : (∑ k : Fin n, d k *
      edp079GalerkinTrajectoryModeResidual basis trajectory
        ρ₀ ν γ ε κ c Vprime t k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [edp079GalerkinTrajectorySystem_mode
      basis trajectory ρ₀ ν γ ε κ c Vprime hSystem t k]
    simp
  rw [hzero] at h
  change edp079ContinuousWeakResidual L ρ₀ ν γ ε κ c Vprime
    (edp079GalerkinField basis trajectory t)
    (edp079GalerkinFieldT basis trajectory t)
    (edp079GalerkinFieldTT basis trajectory t)
    (edp079GalerkinFieldX basis trajectory t)
    (edp079GalerkinFieldXX basis trajectory t)
    (edp079GalerkinFieldXT basis trajectory t)
    (edp079GalerkinApproximation basis d)
    (edp079GalerkinApproximationX basis d)
    (edp079GalerkinApproximationXX basis d) = 0 at h
  rwa [hTest, hTestX, hTestXX] at h

/-- The bending contribution of the negative-curvature test, including the
boundary term needed for an encastré approximation. -/
theorem edp079_bending_neg_curvature_test
    (L ε : ℝ) (b q r : ℝ → ℝ)
    (hb : ContinuousOn b (Set.uIcc 0 L))
    (hq : ContinuousOn q (Set.uIcc 0 L))
    (hb' : ∀ x ∈ Set.Ioo (min 0 L) (max 0 L), HasDerivAt b (q x) x)
    (hq' : ∀ x ∈ Set.Ioo (min 0 L) (max 0 L), HasDerivAt q (r x) x)
    (hqi : IntervalIntegrable q volume 0 L)
    (hri : IntervalIntegrable r volume 0 L) :
    (∫ x in (0 : ℝ)..L, ε * b x * (-r x)) =
      ε * (∫ x in (0 : ℝ)..L, q x ^ 2) -
        ε * (b L * q L - b 0 * q 0) := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hb hq hb' hq' hqi hri
  have hfun : (fun x => ε * b x * (-r x)) = fun x => (-ε) * (b x * r x) := by
    funext x
    ring
  rw [hfun, intervalIntegral.integral_const_mul, h]
  simp only [pow_two]
  ring

/-- The projected bending test equals the ideal third-derivative term plus
the boundary contribution and the exact second-derivative projection defect. -/
theorem edp079_bending_projected_test
    (L ε : ℝ) (b q r ψ : ℝ → ℝ)
    (hb : ContinuousOn b (Set.uIcc 0 L))
    (hq : ContinuousOn q (Set.uIcc 0 L))
    (hr : ContinuousOn r (Set.uIcc 0 L))
    (hψ : ContinuousOn ψ (Set.uIcc 0 L))
    (hb' : ∀ x ∈ Set.Ioo (min 0 L) (max 0 L), HasDerivAt b (q x) x)
    (hq' : ∀ x ∈ Set.Ioo (min 0 L) (max 0 L), HasDerivAt q (r x) x) :
    (∫ x in (0 : ℝ)..L, ε * b x * ψ x) =
      ε * (∫ x in (0 : ℝ)..L, q x ^ 2) -
        ε * (b L * q L - b 0 * q 0) +
        (∫ x in (0 : ℝ)..L, ε * b x * (ψ x + r x)) := by
  have hmain : IntervalIntegrable (fun x => ε * b x * (-r x)) volume 0 L :=
    ((hb.const_mul ε).mul hr.neg).intervalIntegrable
  have herror : IntervalIntegrable (fun x => ε * b x * (ψ x + r x)) volume 0 L :=
    ((hb.const_mul ε).mul (hψ.add hr)).intervalIntegrable
  calc
    (∫ x in (0 : ℝ)..L, ε * b x * ψ x) =
        (∫ x in (0 : ℝ)..L, ε * b x * (-r x)) +
          (∫ x in (0 : ℝ)..L, ε * b x * (ψ x + r x)) := by
      rw [← intervalIntegral.integral_add hmain herror]
      apply intervalIntegral.integral_congr
      intro x hx
      ring
    _ = _ := by
      rw [edp079_bending_neg_curvature_test L ε b q r hb hq hb' hq'
        hq.intervalIntegrable hr.intervalIntegrable]

/-- Coefficients of the spatial `L²` projection onto an independent
Galerkin family, obtained by solving its mass-matrix system. -/
noncomputable def edp079GalerkinL2ProjectionCoefficients
    {L : ℝ} {n : ℕ} (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (hL : 0 < L) (f : ℝ → ℝ) : EDP079GalerkinCoefficients n :=
  edp079GalerkinAcceleration basis hL
    (fun i => ∫ x in (0 : ℝ)..L, f x * (basis.mode i).phi x)

noncomputable def edp079GalerkinL2Projection
    {L : ℝ} {n : ℕ} (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (hL : 0 < L) (f : ℝ → ℝ) : ℝ → ℝ :=
  edp079GalerkinApproximation basis.toGalerkinFamily
    (edp079GalerkinL2ProjectionCoefficients basis hL f)

/-- Every projected coefficient satisfies its mass-matrix equation. -/
theorem edp079GalerkinL2Projection_mode_integral
    {L : ℝ} {n : ℕ} (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (hL : 0 < L) (f : ℝ → ℝ) (i : Fin n) :
    (∫ x in (0 : ℝ)..L,
      edp079GalerkinL2Projection basis hL f x * (basis.mode i).phi x) =
    (∫ x in (0 : ℝ)..L, f x * (basis.mode i).phi x) := by
  have h := edp079GalerkinInertialModeTerm_integral basis 1
    (edp079GalerkinL2ProjectionCoefficients basis hL f) i
  simpa only [one_mul, edp079GalerkinL2Projection,
    edp079GalerkinL2ProjectionCoefficients,
    edp079GalerkinMassMatrix_mulVec_acceleration] using h

/-- The projection error is orthogonal to each Galerkin mode. -/
theorem edp079GalerkinL2Projection_error_orthogonal
    {L : ℝ} {n : ℕ} (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (hL : 0 < L) (f : ℝ → ℝ) (hf : ContinuousOn f (Set.uIcc 0 L))
    (i : Fin n) :
    (∫ x in (0 : ℝ)..L,
      (f x - edp079GalerkinL2Projection basis hL f x) *
        (basis.mode i).phi x) = 0 := by
  have hfint : IntervalIntegrable (fun x => f x * (basis.mode i).phi x)
      volume 0 L := (hf.mul (basis.mode i).phi_continuousOn).intervalIntegrable
  have hpint : IntervalIntegrable
      (fun x => edp079GalerkinL2Projection basis hL f x * (basis.mode i).phi x)
      volume 0 L := by
    simpa only [edp079GalerkinL2Projection, one_mul] using
      edp079GalerkinInertialModeTerm_intervalIntegrable basis 1
        (edp079GalerkinL2ProjectionCoefficients basis hL f) i
  have heq : (fun x => (f x - edp079GalerkinL2Projection basis hL f x) *
      (basis.mode i).phi x) =
      fun x => f x * (basis.mode i).phi x -
        edp079GalerkinL2Projection basis hL f x * (basis.mode i).phi x := by
    funext x
    ring
  rw [heq, intervalIntegral.integral_sub hfint hpint,
    edp079GalerkinL2Projection_mode_integral]
  ring

/-- The projection error is orthogonal to every finite Galerkin test. -/
theorem edp079GalerkinL2Projection_error_orthogonal_approximation
    {L : ℝ} {n : ℕ} (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (hL : 0 < L) (f : ℝ → ℝ) (hf : ContinuousOn f (Set.uIcc 0 L))
    (d : EDP079GalerkinCoefficients n) :
    (∫ x in (0 : ℝ)..L,
      (f x - edp079GalerkinL2Projection basis hL f x) *
        edp079GalerkinApproximation basis.toGalerkinFamily d x) = 0 := by
  have hp : ContinuousOn (edp079GalerkinL2Projection basis hL f)
      (Set.uIcc 0 L) :=
    edp079GalerkinApproximation_continuousOn basis _
  have he := hf.sub hp
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      IntervalIntegrable
        (fun x => d i * ((f x - edp079GalerkinL2Projection basis hL f x) *
          (basis.mode i).phi x)) volume 0 L := by
    intro i hi
    exact ((he.mul (basis.mode i).phi_continuousOn).const_mul (d i)).intervalIntegrable
  have heq : (fun x => (f x - edp079GalerkinL2Projection basis hL f x) *
      edp079GalerkinApproximation basis.toGalerkinFamily d x) =
      fun x => ∑ i : Fin n,
        d i * ((f x - edp079GalerkinL2Projection basis hL f x) *
          (basis.mode i).phi x) := by
    funext x
    simp only [edp079GalerkinApproximation, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [EDP079IntervalIndependentGalerkinFamily_mode]
    ring
  rw [heq, intervalIntegral.integral_finsetSum hterm]
  apply Finset.sum_eq_zero
  intro i hi
  rw [intervalIntegral.integral_const_mul,
    edp079GalerkinL2Projection_error_orthogonal basis hL f hf i]
  ring

/-- Pythagoras for the finite-dimensional spatial projection. -/
theorem edp079GalerkinL2Projection_pythagoras
    {L : ℝ} {n : ℕ} (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (hL : 0 < L) (f : ℝ → ℝ) (hf : ContinuousOn f (Set.uIcc 0 L)) :
    (∫ x in (0 : ℝ)..L, (f x) ^ 2) =
      (∫ x in (0 : ℝ)..L, (f x - edp079GalerkinL2Projection basis hL f x) ^ 2) +
      (∫ x in (0 : ℝ)..L, (edp079GalerkinL2Projection basis hL f x) ^ 2) := by
  have hp : ContinuousOn (edp079GalerkinL2Projection basis hL f)
      (Set.uIcc 0 L) :=
    edp079GalerkinApproximation_continuousOn basis _
  have he := hf.sub hp
  have he2 : IntervalIntegrable
      (fun x => (f x - edp079GalerkinL2Projection basis hL f x) ^ 2)
      volume 0 L := (he.pow 2).intervalIntegrable
  have hp2 : IntervalIntegrable
      (fun x => edp079GalerkinL2Projection basis hL f x ^ 2)
      volume 0 L := (hp.pow 2).intervalIntegrable
  have hep : IntervalIntegrable
      (fun x => (f x - edp079GalerkinL2Projection basis hL f x) *
        edp079GalerkinL2Projection basis hL f x)
      volume 0 L := (he.mul hp).intervalIntegrable
  have horth := edp079GalerkinL2Projection_error_orthogonal_approximation
    basis hL f hf (edp079GalerkinL2ProjectionCoefficients basis hL f)
  have heq : (fun x => f x ^ 2) = fun x =>
      ((f x - edp079GalerkinL2Projection basis hL f x) ^ 2 +
        edp079GalerkinL2Projection basis hL f x ^ 2) +
      2 * ((f x - edp079GalerkinL2Projection basis hL f x) *
        edp079GalerkinL2Projection basis hL f x) := by
    funext x
    ring
  rw [heq, intervalIntegral.integral_add (he2.add hp2) (hep.const_mul 2),
    intervalIntegral.integral_add he2 hp2, intervalIntegral.integral_const_mul]
  change (∫ x in (0 : ℝ)..L,
    (f x - edp079GalerkinL2Projection basis hL f x) *
      edp079GalerkinL2Projection basis hL f x) = 0 at horth
  rw [horth]
  ring

/-- The spatial `L²` projection is contractive, independently of dimension. -/
theorem edp079GalerkinL2Projection_integral_sq_le
    {L : ℝ} {n : ℕ} (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (hL : 0 < L) (f : ℝ → ℝ) (hf : ContinuousOn f (Set.uIcc 0 L)) :
    (∫ x in (0 : ℝ)..L, (edp079GalerkinL2Projection basis hL f x) ^ 2) ≤
      (∫ x in (0 : ℝ)..L, (f x) ^ 2) := by
  have hnonneg : 0 ≤
      ∫ x in (0 : ℝ)..L, (f x - edp079GalerkinL2Projection basis hL f x) ^ 2 :=
    intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)
  linarith [edp079GalerkinL2Projection_pythagoras basis hL f hf]

/-- Projection fixes every function already represented by the family. -/
theorem edp079GalerkinL2Projection_coefficients_of_approximation
    {L : ℝ} {n : ℕ} (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (hL : 0 < L) (d : EDP079GalerkinCoefficients n) :
    edp079GalerkinL2ProjectionCoefficients basis hL
      (edp079GalerkinApproximation basis.toGalerkinFamily d) = d := by
  apply edp079GalerkinMassMatrix_mulVec_injective basis hL
  rw [edp079GalerkinL2ProjectionCoefficients,
    edp079GalerkinMassMatrix_mulVec_acceleration]
  funext i
  have h := edp079GalerkinInertialModeTerm_integral basis 1 d i
  simpa only [one_mul] using h

theorem edp079GalerkinL2Projection_approximation
    {L : ℝ} {n : ℕ} (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (hL : 0 < L) (d : EDP079GalerkinCoefficients n) :
    edp079GalerkinL2Projection basis hL
      (edp079GalerkinApproximation basis.toGalerkinFamily d) =
        edp079GalerkinApproximation basis.toGalerkinFamily d := by
  simp only [edp079GalerkinL2Projection,
    edp079GalerkinL2Projection_coefficients_of_approximation]

/-- The projected negative curvature is an admissible test of the Galerkin
system. No estimate for its projection error is asserted here. -/
theorem edp079GalerkinTrajectorySystem_projected_neg_curvature_test_at
    {L : ℝ} {n : ℕ} (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (hL : 0 < L) (trajectory : EDP079GalerkinTrajectory n)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ) (t : ℝ)
    (hSystem : EDP079GalerkinTrajectorySystem basis.toGalerkinFamily trajectory
      ρ₀ ν γ ε κ c Vprime)
    (hModeIntegrable : ∀ k : Fin n,
      IntervalIntegrable
        (fun x =>
          edp079ContinuousWeakResidualDensity ρ₀ ν γ ε κ c Vprime
            (edp079GalerkinField basis.toGalerkinFamily trajectory t)
            (edp079GalerkinFieldT basis.toGalerkinFamily trajectory t)
            (edp079GalerkinFieldTT basis.toGalerkinFamily trajectory t)
            (edp079GalerkinFieldX basis.toGalerkinFamily trajectory t)
            (edp079GalerkinFieldXX basis.toGalerkinFamily trajectory t)
            (edp079GalerkinFieldXT basis.toGalerkinFamily trajectory t)
            (basis.mode k).phi (basis.mode k).phix (basis.mode k).phixx x)
        volume 0 L) :
    let f := fun x => -edp079GalerkinFieldXX basis.toGalerkinFamily trajectory t x
    let d := edp079GalerkinL2ProjectionCoefficients basis hL f
    edp079ContinuousWeakResidual L ρ₀ ν γ ε κ c Vprime
      (edp079GalerkinField basis.toGalerkinFamily trajectory t)
      (edp079GalerkinFieldT basis.toGalerkinFamily trajectory t)
      (edp079GalerkinFieldTT basis.toGalerkinFamily trajectory t)
      (edp079GalerkinFieldX basis.toGalerkinFamily trajectory t)
      (edp079GalerkinFieldXX basis.toGalerkinFamily trajectory t)
      (edp079GalerkinFieldXT basis.toGalerkinFamily trajectory t)
      (edp079GalerkinL2Projection basis hL f)
      (edp079GalerkinApproximationX basis.toGalerkinFamily d)
      (edp079GalerkinApproximationXX basis.toGalerkinFamily d) = 0 := by
  dsimp only
  let d := edp079GalerkinL2ProjectionCoefficients basis hL
    (fun x => -edp079GalerkinFieldXX basis.toGalerkinFamily trajectory t x)
  have h := edp079GalerkinTrajectory_weighted_residual_eq_at
    basis.toGalerkinFamily trajectory ρ₀ ν γ ε κ c Vprime t d hModeIntegrable
  have hzero : (∑ k : Fin n, d k *
      edp079GalerkinTrajectoryModeResidual basis.toGalerkinFamily trajectory
        ρ₀ ν γ ε κ c Vprime t k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [edp079GalerkinTrajectorySystem_mode
      basis.toGalerkinFamily trajectory ρ₀ ν γ ε κ c Vprime hSystem t k]
    simp
  rw [hzero] at h
  exact h

/-- The bending part of the actual projected Galerkin test, with its exact
boundary term and projection defect. -/
theorem edp079Galerkin_projected_neg_curvature_bending_at
    {L : ℝ} {n : ℕ} (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (hL : 0 < L) (trajectory : EDP079GalerkinTrajectory n) (t ε : ℝ)
    (q r : ℝ → ℝ)
    (hq : ContinuousOn q (Set.uIcc 0 L))
    (hr : ContinuousOn r (Set.uIcc 0 L))
    (hb' : ∀ x ∈ Set.Ioo (min 0 L) (max 0 L),
      HasDerivAt (edp079GalerkinFieldXX basis.toGalerkinFamily trajectory t) (q x) x)
    (hq' : ∀ x ∈ Set.Ioo (min 0 L) (max 0 L), HasDerivAt q (r x) x) :
    let b := edp079GalerkinFieldXX basis.toGalerkinFamily trajectory t
    let d := edp079GalerkinL2ProjectionCoefficients basis hL (fun x => -b x)
    let ψ := edp079GalerkinApproximationXX basis.toGalerkinFamily d
    (∫ x in (0 : ℝ)..L, ε * b x * ψ x) =
      ε * (∫ x in (0 : ℝ)..L, q x ^ 2) -
        ε * (b L * q L - b 0 * q 0) +
        (∫ x in (0 : ℝ)..L, ε * b x * (ψ x + r x)) := by
  dsimp only
  apply edp079_bending_projected_test
  · exact edp079GalerkinApproximationXX_continuousOn basis (trajectory.d t)
  · exact hq
  · exact hr
  · exact edp079GalerkinApproximationXX_continuousOn basis _
  · exact hb'
  · exact hq'

/-- Damped oscillator used by the high-frequency Galerkin construction. -/
noncomputable def edp079HighFrequencyAmplitude (ω t : ℝ) : ℝ :=
  Real.exp (-t / 2) * (Real.cos (ω * t) + Real.sin (ω * t) / (2 * ω))

noncomputable def edp079HighFrequencyVelocity (ω t : ℝ) : ℝ :=
  -((ω ^ 2 + 1 / 4) / ω) * Real.exp (-t / 2) * Real.sin (ω * t)

noncomputable def edp079HighFrequencyAcceleration (ω t : ℝ) : ℝ :=
  (ω ^ 2 + 1 / 4) * Real.exp (-t / 2) *
    (Real.sin (ω * t) / (2 * ω) - Real.cos (ω * t))

theorem edp079HighFrequencyAmplitude_hasDerivAt
    (ω t : ℝ) (hω : ω ≠ 0) :
    HasDerivAt (edp079HighFrequencyAmplitude ω)
      (edp079HighFrequencyVelocity ω t) t := by
  have he := ((hasDerivAt_id t).neg.div_const 2).exp
  have hs := (Real.hasDerivAt_sin (ω * t)).comp t
    ((hasDerivAt_id t).const_mul ω)
  have hc := (Real.hasDerivAt_cos (ω * t)).comp t
    ((hasDerivAt_id t).const_mul ω)
  have hd := he.mul (hc.add (hs.div_const (2 * ω)))
  change HasDerivAt (edp079HighFrequencyAmplitude ω) _ t at hd
  convert hd using 1
  dsimp [edp079HighFrequencyVelocity]
  field_simp
  ring

theorem edp079HighFrequencyVelocity_hasDerivAt
    (ω t : ℝ) (hω : ω ≠ 0) :
    HasDerivAt (edp079HighFrequencyVelocity ω)
      (edp079HighFrequencyAcceleration ω t) t := by
  have he := ((hasDerivAt_id t).neg.div_const 2).exp
  have hs := (Real.hasDerivAt_sin (ω * t)).comp t
    ((hasDerivAt_id t).const_mul ω)
  have hd := ((he.const_mul (-((ω ^ 2 + 1 / 4) / ω))).mul hs)
  change HasDerivAt (edp079HighFrequencyVelocity ω) _ t at hd
  convert hd using 1
  dsimp [edp079HighFrequencyAcceleration]
  field_simp
  ring

theorem edp079HighFrequency_oscillator
    (ω t : ℝ) (hω : ω ≠ 0) :
    edp079HighFrequencyAcceleration ω t + edp079HighFrequencyVelocity ω t +
      (ω ^ 2 + 1 / 4) * edp079HighFrequencyAmplitude ω t = 0 := by
  dsimp [edp079HighFrequencyAcceleration, edp079HighFrequencyVelocity,
    edp079HighFrequencyAmplitude]
  field_simp
  ring

theorem edp079HighFrequency_initial (ω : ℝ) :
    edp079HighFrequencyAmplitude ω 0 = 1 ∧
      edp079HighFrequencyVelocity ω 0 = 0 := by
  simp [edp079HighFrequencyAmplitude, edp079HighFrequencyVelocity]

/-- The high-frequency curvature has constant spatial `L²` energy. -/
theorem edp079HighFrequency_curvature_integral (n : ℕ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
      (edp079HighFrequencyMode n).phixx x ^ 2) = Real.pi := by
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have hs : Real.sin ((n + 1 : ℝ) * (2 * Real.pi)) = 0 := by
    simpa using Real.sin_add_nat_mul_two_pi 0 (n + 1)
  have hc : Real.cos ((n + 1 : ℝ) * (2 * Real.pi)) = 1 := by
    simpa using Real.cos_nat_mul_two_pi (n + 1)
  change (∫ x in (0 : ℝ)..(2 * Real.pi),
    (Real.cos ((n + 1 : ℝ) * x)) ^ 2) = Real.pi
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x ^ 2) hn]
  rw [integral_cos_sq]
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, sub_zero, hs, hc,
    zero_add, smul_eq_mul]
  field_simp

theorem edp079HighFrequency_cos_integral (n : ℕ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos ((n + 1 : ℝ) * x)) = 0 := by
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have hs : Real.sin ((n + 1 : ℝ) * (2 * Real.pi)) = 0 := by
    simpa using Real.sin_add_nat_mul_two_pi 0 (n + 1)
  rw [intervalIntegral.integral_comp_mul_left Real.cos hn, integral_cos]
  simp [hs]

theorem edp079_integer_cos_integral (k : ℤ) (hk : k ≠ 0) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * x)) = 0 := by
  have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hs : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
    simpa using Real.sin_add_int_mul_two_pi 0 k
  rw [intervalIntegral.integral_comp_mul_left Real.cos hkr, integral_cos]
  simp [hs]

/-- Curvatures of distinct high-frequency modes are orthogonal. -/
theorem edp079HighFrequency_curvature_orthogonal (n m : ℕ) (hnm : n ≠ m) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
      (edp079HighFrequencyMode n).phixx x *
        (edp079HighFrequencyMode m).phixx x) = 0 := by
  have hm : (n : ℤ) - (m : ℤ) ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast hnm
  have hp : (n : ℤ) + (m : ℤ) + 2 ≠ 0 := by omega
  have h1 := edp079_integer_cos_integral ((n : ℤ) - (m : ℤ)) hm
  have h2 := edp079_integer_cos_integral ((n : ℤ) + (m : ℤ) + 2) hp
  have hexpand :
      (fun x : ℝ => (edp079HighFrequencyMode n).phixx x *
        (edp079HighFrequencyMode m).phixx x) =
      fun x => (Real.cos (((n : ℤ) - (m : ℤ) : ℤ) * x) +
        Real.cos (((n : ℤ) + (m : ℤ) + 2 : ℤ) * x)) / 2 := by
    funext x
    dsimp [edp079HighFrequencyMode]
    push_cast
    have hsub : ((n : ℝ) - (m : ℝ)) * x = (n + 1 : ℝ) * x - (m + 1 : ℝ) * x := by ring
    have hadd : ((n : ℝ) + (m : ℝ) + 2) * x =
        (n + 1 : ℝ) * x + (m + 1 : ℝ) * x := by ring
    rw [hsub, hadd, Real.cos_sub, Real.cos_add]
    ring
  have hcont1 : IntervalIntegrable
      (fun x : ℝ => Real.cos (((n : ℤ) - (m : ℤ) : ℤ) * x))
      volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hcont2 : IntervalIntegrable
      (fun x : ℝ => Real.cos (((n : ℤ) + (m : ℤ) + 2 : ℤ) * x))
      volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [hexpand, intervalIntegral.integral_div, intervalIntegral.integral_add hcont1 hcont2, h1, h2]
  norm_num

/-- Distinct initial curvatures have a fixed positive squared `L²` distance. -/
theorem edp079HighFrequency_initial_curvature_separation (n m : ℕ) (hnm : n ≠ m) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
      ((edp079HighFrequencyMode n).phixx x -
        (edp079HighFrequencyMode m).phixx x) ^ 2) = 2 * Real.pi := by
  have hn := (edp079HighFrequencyMode n).phixx_continuousOn
  have hm := (edp079HighFrequencyMode m).phixx_continuousOn
  have hn2 : IntervalIntegrable (fun x => (edp079HighFrequencyMode n).phixx x ^ 2)
      volume 0 (2 * Real.pi) := (hn.pow 2).intervalIntegrable
  have hm2 : IntervalIntegrable (fun x => (edp079HighFrequencyMode m).phixx x ^ 2)
      volume 0 (2 * Real.pi) := (hm.pow 2).intervalIntegrable
  have hnmul : IntervalIntegrable (fun x => (edp079HighFrequencyMode n).phixx x *
      (edp079HighFrequencyMode m).phixx x) volume 0 (2 * Real.pi) :=
    (hn.mul hm).intervalIntegrable
  have hexpand :
      (fun x : ℝ => ((edp079HighFrequencyMode n).phixx x -
        (edp079HighFrequencyMode m).phixx x) ^ 2) =
      fun x => ((edp079HighFrequencyMode n).phixx x ^ 2 +
        (edp079HighFrequencyMode m).phixx x ^ 2) -
        2 * ((edp079HighFrequencyMode n).phixx x *
          (edp079HighFrequencyMode m).phixx x) := by
    funext x
    ring
  rw [hexpand, intervalIntegral.integral_sub (hn2.add hm2) (hnmul.const_mul 2),
    intervalIntegral.integral_add hn2 hm2, intervalIntegral.integral_const_mul,
    edp079HighFrequency_curvature_integral, edp079HighFrequency_curvature_integral,
    edp079HighFrequency_curvature_orthogonal n m hnm]
  ring

/-- The third spatial derivative of the high-frequency mode. -/
theorem edp079HighFrequency_curvature_hasDerivAt (n : ℕ) (x : ℝ) :
    HasDerivAt (edp079HighFrequencyMode n).phixx
      (-((n + 1 : ℝ) * Real.sin ((n + 1 : ℝ) * x))) x := by
  have h := (Real.hasDerivAt_cos ((n + 1 : ℝ) * x)).comp x
    ((hasDerivAt_id x).const_mul (n + 1 : ℝ))
  change HasDerivAt (fun y => Real.cos ((n + 1 : ℝ) * y)) _ x at h
  change HasDerivAt (fun y => Real.cos ((n + 1 : ℝ) * y)) _ x
  convert h using 1
  ring

/-- The initial third-derivative energy grows quadratically with frequency. -/
theorem edp079HighFrequency_third_derivative_integral (n : ℕ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
      (-((n + 1 : ℝ) * Real.sin ((n + 1 : ℝ) * x))) ^ 2) =
      (n + 1 : ℝ) ^ 2 * Real.pi := by
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have hs : Real.sin ((n + 1 : ℝ) * (2 * Real.pi)) = 0 := by
    simpa using Real.sin_add_nat_mul_two_pi 0 (n + 1)
  have hsin : (∫ x in (0 : ℝ)..(2 * Real.pi),
      Real.sin ((n + 1 : ℝ) * x) ^ 2) = Real.pi := by
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x ^ 2) hn,
      integral_sin_sq]
    simp only [mul_zero, Real.sin_zero, Real.cos_zero, sub_zero, hs,
      zero_mul, zero_add, smul_eq_mul]
    field_simp
  have heq : (fun x : ℝ => (-((n + 1 : ℝ) * Real.sin ((n + 1 : ℝ) * x))) ^ 2) =
      fun x => (n + 1 : ℝ) ^ 2 * Real.sin ((n + 1 : ℝ) * x) ^ 2 := by
    funext x
    ring
  rw [heq, intervalIntegral.integral_const_mul, hsin]

/-- No common initial `H³`-type bound follows from this family's energy. -/
theorem edp079HighFrequency_third_derivative_unbounded (R : ℝ) :
    ∃ n : ℕ, R <
      (∫ x in (0 : ℝ)..(2 * Real.pi),
        (-((n + 1 : ℝ) * Real.sin ((n + 1 : ℝ) * x))) ^ 2) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (R / Real.pi)
  refine ⟨n, ?_⟩
  rw [edp079HighFrequency_third_derivative_integral]
  have hR : R < (n : ℝ) * Real.pi := (div_lt_iff₀ Real.pi_pos).mp hn
  have hcoeff : (n : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith [sq_nonneg (n : ℝ)]
  exact lt_of_lt_of_le hR (mul_le_mul_of_nonneg_right hcoeff Real.pi_pos.le)

/-- The spatial mass of the encastrated high-frequency mode. -/
theorem edp079HighFrequency_mass_integral (n : ℕ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
      (edp079HighFrequencyMode n).phi x ^ 2) =
        3 * Real.pi / (n + 1 : ℝ) ^ 4 := by
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have hcos : IntervalIntegrable (fun x : ℝ => Real.cos ((n + 1 : ℝ) * x))
      volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hcos2 : IntervalIntegrable (fun x : ℝ => Real.cos ((n + 1 : ℝ) * x) ^ 2)
      volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hcurv : (∫ x in (0 : ℝ)..(2 * Real.pi),
      Real.cos ((n + 1 : ℝ) * x) ^ 2) = Real.pi :=
    edp079HighFrequency_curvature_integral n
  have hexpand : (fun x : ℝ => (edp079HighFrequencyMode n).phi x ^ 2) =
      fun x => (1 - 2 * Real.cos ((n + 1 : ℝ) * x) +
        Real.cos ((n + 1 : ℝ) * x) ^ 2) / (n + 1 : ℝ) ^ 4 := by
    funext x
    dsimp [edp079HighFrequencyMode]
    field_simp
    ring
  rw [hexpand, intervalIntegral.integral_div,
    intervalIntegral.integral_add (intervalIntegrable_const.sub (hcos.const_mul 2)) hcos2,
    intervalIntegral.integral_sub intervalIntegrable_const (hcos.const_mul 2),
    intervalIntegral.integral_const_mul, edp079HighFrequency_cos_integral n, hcurv]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, mul_zero]
  ring

/-- The curvature and displacement of a high-frequency clamped mode are
not orthogonal in spatial `L²`. -/
theorem edp079HighFrequency_curvature_displacement_integral (n : ℕ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
      (edp079HighFrequencyMode n).phixx x * (edp079HighFrequencyMode n).phi x) =
        -Real.pi / (n + 1 : ℝ) ^ 2 := by
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have hcos : IntervalIntegrable (fun x : ℝ => Real.cos ((n + 1 : ℝ) * x))
      volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hcos2 : IntervalIntegrable (fun x : ℝ => Real.cos ((n + 1 : ℝ) * x) ^ 2)
      volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have heq : (fun x : ℝ => (edp079HighFrequencyMode n).phixx x *
      (edp079HighFrequencyMode n).phi x) =
      fun x => (Real.cos ((n + 1 : ℝ) * x) -
        Real.cos ((n + 1 : ℝ) * x) ^ 2) / (n + 1 : ℝ) ^ 2 := by
    funext x
    dsimp [edp079HighFrequencyMode]
    field_simp
  rw [heq, intervalIntegral.integral_div, intervalIntegral.integral_sub hcos hcos2,
    edp079HighFrequency_cos_integral]
  change (0 - (∫ x in (0 : ℝ)..(2 * Real.pi),
    (edp079HighFrequencyMode n).phixx x ^ 2)) / (n + 1 : ℝ) ^ 2 = _
  rw [edp079HighFrequency_curvature_integral]
  ring

/-- The one-mode orthogonality residual has this explicit integral. -/
theorem edp079HighFrequency_projected_curvature_orthogonality_integral
    (n : ℕ) (d : ℝ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
      (-(edp079HighFrequencyMode n).phixx x -
        d * (edp079HighFrequencyMode n).phi x) *
          (edp079HighFrequencyMode n).phi x) =
      Real.pi / (n + 1 : ℝ) ^ 2 - d * (3 * Real.pi / (n + 1 : ℝ) ^ 4) := by
  have hmass : IntervalIntegrable (fun x => (edp079HighFrequencyMode n).phi x ^ 2)
      volume 0 (2 * Real.pi) :=
    ((edp079HighFrequencyMode n).phi_continuousOn.pow 2).intervalIntegrable
  have hneg : IntervalIntegrable
      (fun x => -((edp079HighFrequencyMode n).phixx x *
        (edp079HighFrequencyMode n).phi x)) volume 0 (2 * Real.pi) :=
    ((edp079HighFrequencyMode n).phixx_continuousOn.mul
      (edp079HighFrequencyMode n).phi_continuousOn).neg.intervalIntegrable
  have heq : (fun x => (-(edp079HighFrequencyMode n).phixx x -
      d * (edp079HighFrequencyMode n).phi x) * (edp079HighFrequencyMode n).phi x) =
      fun x => -((edp079HighFrequencyMode n).phixx x *
        (edp079HighFrequencyMode n).phi x) -
          d * (edp079HighFrequencyMode n).phi x ^ 2 := by
    funext x
    ring
  rw [heq, intervalIntegral.integral_sub hneg (hmass.const_mul d),
    intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
    edp079HighFrequency_curvature_displacement_integral,
    edp079HighFrequency_mass_integral]
  ring

/-- In the one-mode space, orthogonal projection of negative curvature has
coefficient `(n+1)²/3`, not `(n+1)²`. -/
theorem edp079HighFrequency_projected_curvature_coefficient
    (n : ℕ) (d : ℝ)
    (horth : (∫ x in (0 : ℝ)..(2 * Real.pi),
      (-(edp079HighFrequencyMode n).phixx x -
        d * (edp079HighFrequencyMode n).phi x) *
          (edp079HighFrequencyMode n).phi x) = 0) :
    d = (n + 1 : ℝ) ^ 2 / 3 := by
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  rw [edp079HighFrequency_projected_curvature_orthogonality_integral] at horth
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp at horth ⊢
  have hmul : Real.pi * ((n + 1 : ℝ) ^ 2 - d * 3) = 0 := by
    simpa using horth
  have hzero := (mul_eq_zero.mp hmul).resolve_left hpi
  linarith

/-- The one-mode projection coefficient exists and is explicit. -/
theorem edp079HighFrequency_projected_curvature_orthogonal (n : ℕ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
      (-(edp079HighFrequencyMode n).phixx x -
        ((n + 1 : ℝ) ^ 2 / 3) * (edp079HighFrequencyMode n).phi x) *
          (edp079HighFrequencyMode n).phi x) = 0 := by
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  rw [edp079HighFrequency_projected_curvature_orthogonality_integral]
  field_simp
  ring

/-- For this admissible one-mode projection, bending controls exactly one
third of the ideal third-derivative energy; the remaining defect is not zero. -/
theorem edp079HighFrequency_projected_bending_fraction
    (n : ℕ) (d : ℝ)
    (horth : (∫ x in (0 : ℝ)..(2 * Real.pi),
      (-(edp079HighFrequencyMode n).phixx x -
        d * (edp079HighFrequencyMode n).phi x) *
          (edp079HighFrequencyMode n).phi x) = 0) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
      (edp079HighFrequencyMode n).phixx x *
        (d * (edp079HighFrequencyMode n).phixx x)) =
      (1 / 3 : ℝ) * (∫ x in (0 : ℝ)..(2 * Real.pi),
        (-((n + 1 : ℝ) * Real.sin ((n + 1 : ℝ) * x))) ^ 2) := by
  rw [edp079HighFrequency_projected_curvature_coefficient n d horth]
  have heq : (fun x => (edp079HighFrequencyMode n).phixx x *
      (((n + 1 : ℝ) ^ 2 / 3) * (edp079HighFrequencyMode n).phixx x)) =
      fun x => ((n + 1 : ℝ) ^ 2 / 3) *
        (edp079HighFrequencyMode n).phixx x ^ 2 := by
    funext x
    ring
  rw [heq, intervalIntegral.integral_const_mul,
    edp079HighFrequency_curvature_integral,
    edp079HighFrequency_third_derivative_integral]
  ring

/-- Explicit, non-vacuous one-mode instance of the projected bending loss. -/
theorem edp079HighFrequency_explicit_projected_bending_fraction (n : ℕ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
      (edp079HighFrequencyMode n).phixx x *
        (((n + 1 : ℝ) ^ 2 / 3) * (edp079HighFrequencyMode n).phixx x)) =
      (1 / 3 : ℝ) * (∫ x in (0 : ℝ)..(2 * Real.pi),
        (-((n + 1 : ℝ) * Real.sin ((n + 1 : ℝ) * x))) ^ 2) :=
  edp079HighFrequency_projected_bending_fraction n _
    (edp079HighFrequency_projected_curvature_orthogonal n)

/-- Frequency selected by the ratio of bending stiffness to mass. -/
noncomputable def edp079HighFrequencyOmega (n : ℕ) : ℝ :=
  Real.sqrt ((n + 1 : ℝ) ^ 4 / 3 - 1 / 4)

theorem edp079HighFrequencyOmega_pos (n : ℕ) :
    0 < edp079HighFrequencyOmega n := by
  have hbase : 1 ≤ (n + 1 : ℝ) := by exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hpow : 1 ≤ (n + 1 : ℝ) ^ 4 := one_le_pow₀ hbase
  apply Real.sqrt_pos.2
  linarith

theorem edp079HighFrequencyOmega_sq (n : ℕ) :
    edp079HighFrequencyOmega n ^ 2 + 1 / 4 = (n + 1 : ℝ) ^ 4 / 3 := by
  have hbase : 1 ≤ (n + 1 : ℝ) := by exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hpow : 1 ≤ (n + 1 : ℝ) ^ 4 := one_le_pow₀ hbase
  have harg : 0 ≤ (n + 1 : ℝ) ^ 4 / 3 - 1 / 4 := by linarith
  dsimp [edp079HighFrequencyOmega]
  rw [Real.sq_sqrt harg]
  ring

/-- The one-mode Galerkin space for each frequency. -/
noncomputable def edp079HighFrequencyBasis (n : ℕ) :
    EDP079GalerkinFamily (2 * Real.pi) 1 :=
  ⟨fun _ => edp079HighFrequencyMode n⟩

/-- The corresponding Galerkin trajectory. -/
noncomputable def edp079HighFrequencyTrajectory (n : ℕ) :
    EDP079GalerkinTrajectory 1 where
  d t _ := edp079HighFrequencyAmplitude (edp079HighFrequencyOmega n) t
  dVelocity t _ := edp079HighFrequencyVelocity (edp079HighFrequencyOmega n) t
  dAcceleration t _ := edp079HighFrequencyAcceleration (edp079HighFrequencyOmega n) t
  hasDerivAt_d t _ :=
    edp079HighFrequencyAmplitude_hasDerivAt _ t (ne_of_gt (edp079HighFrequencyOmega_pos n))
  hasDerivAt_dVelocity t _ :=
    edp079HighFrequencyVelocity_hasDerivAt _ t (ne_of_gt (edp079HighFrequencyOmega_pos n))

/-- The modal coefficient solves the precise Galerkin stiffness equation. -/
theorem edp079HighFrequency_modal_equation (n : ℕ) (t : ℝ) :
    (edp079HighFrequencyTrajectory n).dAcceleration t 0 +
      (edp079HighFrequencyTrajectory n).dVelocity t 0 +
      ((n + 1 : ℝ) ^ 4 / 3) * (edp079HighFrequencyTrajectory n).d t 0 = 0 := by
  have h := edp079HighFrequency_oscillator (edp079HighFrequencyOmega n) t
    (ne_of_gt (edp079HighFrequencyOmega_pos n))
  rw [edp079HighFrequencyOmega_sq n] at h
  exact h

/-- Each high-frequency trajectory satisfies the actual one-mode weak
Galerkin system for the linear damped beam parameters. -/
theorem edp079HighFrequency_galerkin_system (n : ℕ) :
    EDP079GalerkinTrajectorySystem (edp079HighFrequencyBasis n)
      (edp079HighFrequencyTrajectory n) 1 0 1 1 0 0 (fun _ => 0) := by
  intro t k
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have hp : IntervalIntegrable
      (fun x => (edp079HighFrequencyMode n).phi x ^ 2)
      volume 0 (2 * Real.pi) :=
    ((edp079HighFrequencyMode n).phi_continuousOn.pow 2).intervalIntegrable
  have hpp : IntervalIntegrable
      (fun x => (edp079HighFrequencyMode n).phixx x ^ 2)
      volume 0 (2 * Real.pi) :=
    ((edp079HighFrequencyMode n).phixx_continuousOn.pow 2).intervalIntegrable
  have hmass :
      ((n + 1 : ℝ) ^ 4 / 3) * (3 * Real.pi / (n + 1 : ℝ) ^ 4) = Real.pi := by
    field_simp
  have hmodal := edp079HighFrequency_modal_equation n t
  have hintegral :
      (∫ x in (0 : ℝ)..(2 * Real.pi),
        (((edp079HighFrequencyTrajectory n).dAcceleration t 0 +
          (edp079HighFrequencyTrajectory n).dVelocity t 0) *
            (edp079HighFrequencyMode n).phi x ^ 2 +
          (edp079HighFrequencyTrajectory n).d t 0 *
            (edp079HighFrequencyMode n).phixx x ^ 2)) = 0 := by
    rw [intervalIntegral.integral_add (hp.const_mul _) (hpp.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      edp079HighFrequency_mass_integral, edp079HighFrequency_curvature_integral]
    calc
      _ = ((edp079HighFrequencyTrajectory n).dAcceleration t 0 +
          (edp079HighFrequencyTrajectory n).dVelocity t 0) *
            (3 * Real.pi / (n + 1 : ℝ) ^ 4) +
          (edp079HighFrequencyTrajectory n).d t 0 *
            (((n + 1 : ℝ) ^ 4 / 3) * (3 * Real.pi / (n + 1 : ℝ) ^ 4)) := by
              rw [hmass]
      _ = ((edp079HighFrequencyTrajectory n).dAcceleration t 0 +
          (edp079HighFrequencyTrajectory n).dVelocity t 0 +
          ((n + 1 : ℝ) ^ 4 / 3) * (edp079HighFrequencyTrajectory n).d t 0) *
          (3 * Real.pi / (n + 1 : ℝ) ^ 4) := by ring
      _ = 0 := by rw [hmodal]; ring
  have heq :
      edp079GalerkinTrajectoryModeResidual (edp079HighFrequencyBasis n)
        (edp079HighFrequencyTrajectory n) 1 0 1 1 0 0 (fun _ => 0) t k =
      (∫ x in (0 : ℝ)..(2 * Real.pi),
        (((edp079HighFrequencyTrajectory n).dAcceleration t 0 +
          (edp079HighFrequencyTrajectory n).dVelocity t 0) *
            (edp079HighFrequencyMode n).phi x ^ 2 +
          (edp079HighFrequencyTrajectory n).d t 0 *
            (edp079HighFrequencyMode n).phixx x ^ 2)) := by
    simp only [edp079GalerkinTrajectoryModeResidual, edp079GalerkinModeResidual,
      edp079ContinuousWeakResidual, edp079ContinuousWeakResidualDensity,
      edp079ContinuousIndurationFirstVariationDensity, edp079GalerkinFieldTT,
      edp079GalerkinFieldT, edp079GalerkinFieldXX, edp079GalerkinApproximation,
      edp079GalerkinApproximationXX, edp079HighFrequencyBasis, Fin.sum_univ_one,
      one_mul, zero_mul, sub_zero, add_zero]
    apply intervalIntegral.integral_congr
    intro x hx
    ring
  exact heq.trans hintegral

/-- The initial curvature of the Galerkin trajectory is the mode curvature. -/
theorem edp079HighFrequency_initial_fieldXX (n : ℕ) (x : ℝ) :
    edp079GalerkinFieldXX (edp079HighFrequencyBasis n)
      (edp079HighFrequencyTrajectory n) 0 x =
    (edp079HighFrequencyMode n).phixx x := by
  simp [edp079GalerkinFieldXX, edp079GalerkinApproximationXX,
    edp079HighFrequencyBasis, edp079HighFrequencyTrajectory,
    (edp079HighFrequency_initial (edp079HighFrequencyOmega n)).1]

/-- Initial Galerkin curvatures are pairwise separated in squared `L²`
distance despite the common energy bound. -/
theorem edp079HighFrequency_initial_fieldXX_separation (n m : ℕ) (hnm : n ≠ m) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
      (edp079GalerkinFieldXX (edp079HighFrequencyBasis n)
          (edp079HighFrequencyTrajectory n) 0 x -
        edp079GalerkinFieldXX (edp079HighFrequencyBasis m)
          (edp079HighFrequencyTrajectory m) 0 x) ^ 2) = 2 * Real.pi := by
  simpa only [edp079HighFrequency_initial_fieldXX] using
    edp079HighFrequency_initial_curvature_separation n m hnm

/-- All the explicit Galerkin trajectories have the same initial energy. -/
theorem edp079HighFrequency_initial_energy (n : ℕ) :
    edp079GalerkinEnergy (edp079HighFrequencyBasis n)
      (edp079HighFrequencyTrajectory n) 1 1 0 (fun _ => 0) 0 = Real.pi / 2 := by
  have hvelocity : ∀ x,
      edp079GalerkinFieldT (edp079HighFrequencyBasis n)
        (edp079HighFrequencyTrajectory n) 0 x = 0 := by
    intro x
    simp [edp079GalerkinFieldT, edp079GalerkinApproximation,
      edp079HighFrequencyBasis, edp079HighFrequencyTrajectory,
      (edp079HighFrequency_initial (edp079HighFrequencyOmega n)).2]
  have hcurvature : ∀ x,
      edp079GalerkinFieldXX (edp079HighFrequencyBasis n)
        (edp079HighFrequencyTrajectory n) 0 x =
      (edp079HighFrequencyMode n).phixx x :=
    edp079HighFrequency_initial_fieldXX n
  have hdensity : (fun x => edp079ExactEnergyDensity 1 1 0 (fun _ => 0)
      (edp079GalerkinField (edp079HighFrequencyBasis n) (edp079HighFrequencyTrajectory n) 0)
      (edp079GalerkinFieldX (edp079HighFrequencyBasis n) (edp079HighFrequencyTrajectory n) 0)
      (edp079GalerkinFieldXX (edp079HighFrequencyBasis n) (edp079HighFrequencyTrajectory n) 0)
      (edp079GalerkinFieldT (edp079HighFrequencyBasis n) (edp079HighFrequencyTrajectory n) 0) x) =
      fun x => (1 / 2 : ℝ) * (edp079HighFrequencyMode n).phixx x ^ 2 := by
    funext x
    change (1 / 2 : ℝ) *
        (edp079GalerkinFieldT (edp079HighFrequencyBasis n)
          (edp079HighFrequencyTrajectory n) 0 x) ^ 2 +
      (1 / 2 : ℝ) *
        (edp079GalerkinFieldXX (edp079HighFrequencyBasis n)
          (edp079HighFrequencyTrajectory n) 0 x) ^ 2 +
      (0 / 2 : ℝ) *
        (edp079GalerkinFieldX (edp079HighFrequencyBasis n)
          (edp079HighFrequencyTrajectory n) 0 x) ^ 2 *
        (edp079GalerkinFieldXX (edp079HighFrequencyBasis n)
          (edp079HighFrequencyTrajectory n) 0 x) ^ 2 + 0 = _
    rw [hvelocity x, hcurvature x]
    norm_num
  rw [edp079GalerkinEnergy, hdensity, intervalIntegral.integral_const_mul,
    edp079HighFrequency_curvature_integral]
  ring

/-- A uniform time-integral bound for sufficiently high frequencies. -/
theorem edp079_cosine_sq_time_lower (ω : ℝ) (hω : 4 ≤ ω) :
    3 / 8 ≤ ∫ t in (0 : ℝ)..1, Real.cos (ω * t) ^ 2 := by
  have hw : ω ≠ 0 := by linarith
  have hc : |Real.cos ω * Real.sin ω| ≤ 1 := by
    rw [abs_mul]
    calc
      _ ≤ 1 * |Real.sin ω| :=
        mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
      _ ≤ 1 := by simpa using Real.abs_sin_le_one ω
  have hl := (abs_le.mp hc).1
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x ^ 2) hw,
    integral_cos_sq]
  simp only [mul_zero, mul_one, Real.cos_zero, Real.sin_zero, sub_zero, smul_eq_mul]
  have heq : ω⁻¹ * ((Real.cos ω * Real.sin ω + ω) / 2) =
      (Real.cos ω * Real.sin ω + ω) / (2 * ω) := by field_simp
  rw [heq]
  apply (le_div_iff₀ (by linarith : 0 < 2 * ω)).2
  nlinarith

theorem edp079HighFrequency_amplitude_time_lower (ω : ℝ) (hω : 4 ≤ ω) :
    Real.exp (-1) / 8 ≤
      ∫ t in (0 : ℝ)..1, edp079HighFrequencyAmplitude ω t ^ 2 := by
  have hpos : 0 < 2 * ω := by linarith
  have hpoint : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Real.exp (-1) * ((1 / 2 : ℝ) * Real.cos (ω * t) ^ 2 - 1 / 64) ≤
        edp079HighFrequencyAmplitude ω t ^ 2 := by
    intro t ht
    have hexp : Real.exp (-1) ≤ Real.exp (-t / 2) ^ 2 := by
      rw [pow_two, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith [ht.2]
    have hs : Real.sin (ω * t) ^ 2 ≤ 1 := by
      have h := Real.abs_sin_le_one (ω * t)
      nlinarith [sq_abs (Real.sin (ω * t)), abs_nonneg (Real.sin (ω * t))]
    have hb : (Real.sin (ω * t) / (2 * ω)) ^ 2 ≤ 1 / 64 := by
      rw [div_pow]
      apply (div_le_iff₀ (sq_pos_of_pos hpos)).2
      nlinarith [sq_nonneg (2 * ω - 8)]
    have halg : (1 / 2 : ℝ) * Real.cos (ω * t) ^ 2 - 1 / 64 ≤
        (Real.cos (ω * t) + Real.sin (ω * t) / (2 * ω)) ^ 2 := by
      nlinarith [sq_nonneg
        (Real.cos (ω * t) + 2 * (Real.sin (ω * t) / (2 * ω)))]
    have h1 := mul_le_mul_of_nonneg_right hexp
      (sq_nonneg (Real.cos (ω * t) + Real.sin (ω * t) / (2 * ω)))
    have h2 := mul_le_mul_of_nonneg_left halg (Real.exp_pos (-1)).le
    dsimp [edp079HighFrequencyAmplitude]
    nlinarith
  have hlow : IntervalIntegrable (fun t : ℝ =>
      Real.exp (-1) * ((1 / 2 : ℝ) * Real.cos (ω * t) ^ 2 - 1 / 64))
      volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hamp : IntervalIntegrable (fun t : ℝ =>
      edp079HighFrequencyAmplitude ω t ^ 2) volume 0 1 := by
    apply Continuous.intervalIntegrable
    dsimp [edp079HighFrequencyAmplitude]
    fun_prop
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    hlow hamp hpoint
  have hcosint : IntervalIntegrable (fun t : ℝ => Real.cos (ω * t) ^ 2)
      volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hcos := edp079_cosine_sq_time_lower ω hω
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hcosint.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hmono
  simp only [sub_zero, one_smul] at hmono
  have he := (Real.exp_pos (-1)).le
  nlinarith

theorem edp079HighFrequencyOmega_large (n : ℕ) (hn : 2 ≤ n) :
    4 ≤ edp079HighFrequencyOmega n := by
  have hbase : 3 ≤ (n + 1 : ℝ) := by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hpow : (3 : ℝ) ^ 4 ≤ (n + 1 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) hbase 4
  have hs := edp079HighFrequencyOmega_sq n
  have hp := edp079HighFrequencyOmega_pos n
  nlinarith

theorem edp079HighFrequency_fieldXX (n : ℕ) (t x : ℝ) :
    edp079GalerkinFieldXX (edp079HighFrequencyBasis n)
      (edp079HighFrequencyTrajectory n) t x =
      edp079HighFrequencyAmplitude (edp079HighFrequencyOmega n) t *
        (edp079HighFrequencyMode n).phixx x := by
  simp [edp079GalerkinFieldXX, edp079GalerkinApproximationXX,
    edp079HighFrequencyBasis, edp079HighFrequencyTrajectory]

theorem edp079HighFrequency_spatial_difference (n m : ℕ) (hnm : n ≠ m) (t : ℝ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
      (edp079GalerkinFieldXX (edp079HighFrequencyBasis n)
          (edp079HighFrequencyTrajectory n) t x -
       edp079GalerkinFieldXX (edp079HighFrequencyBasis m)
          (edp079HighFrequencyTrajectory m) t x) ^ 2) =
      Real.pi * (edp079HighFrequencyAmplitude (edp079HighFrequencyOmega n) t ^ 2 +
        edp079HighFrequencyAmplitude (edp079HighFrequencyOmega m) t ^ 2) := by
  let a := edp079HighFrequencyAmplitude (edp079HighFrequencyOmega n) t
  let b := edp079HighFrequencyAmplitude (edp079HighFrequencyOmega m) t
  let f := (edp079HighFrequencyMode n).phixx
  let g := (edp079HighFrequencyMode m).phixx
  have hf : ContinuousOn f (Set.uIcc (0 : ℝ) (2 * Real.pi)) :=
    (edp079HighFrequencyMode n).phixx_continuousOn
  have hg : ContinuousOn g (Set.uIcc (0 : ℝ) (2 * Real.pi)) :=
    (edp079HighFrequencyMode m).phixx_continuousOn
  have hf2 : IntervalIntegrable (fun x => f x ^ 2) volume 0 (2 * Real.pi) :=
    (hf.pow 2).intervalIntegrable
  have hg2 : IntervalIntegrable (fun x => g x ^ 2) volume 0 (2 * Real.pi) :=
    (hg.pow 2).intervalIntegrable
  have hfg : IntervalIntegrable (fun x => f x * g x) volume 0 (2 * Real.pi) :=
    (hf.mul hg).intervalIntegrable
  have hexpand :
      (fun x : ℝ => (edp079GalerkinFieldXX (edp079HighFrequencyBasis n)
          (edp079HighFrequencyTrajectory n) t x -
        edp079GalerkinFieldXX (edp079HighFrequencyBasis m)
          (edp079HighFrequencyTrajectory m) t x) ^ 2) =
      fun x => (a ^ 2 * f x ^ 2 + b ^ 2 * g x ^ 2) - 2 * a * b * (f x * g x) := by
    funext x
    rw [edp079HighFrequency_fieldXX, edp079HighFrequency_fieldXX]
    dsimp [a, b, f, g]
    ring
  rw [hexpand, intervalIntegral.integral_sub
    ((hf2.const_mul _).add (hg2.const_mul _)) (hfg.const_mul _),
    intervalIntegral.integral_add (hf2.const_mul _) (hg2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  change a ^ 2 * (∫ x in (0 : ℝ)..(2 * Real.pi), (edp079HighFrequencyMode n).phixx x ^ 2) +
    b ^ 2 * (∫ x in (0 : ℝ)..(2 * Real.pi), (edp079HighFrequencyMode m).phixx x ^ 2) -
    2 * a * b * (∫ x in (0 : ℝ)..(2 * Real.pi),
      (edp079HighFrequencyMode n).phixx x * (edp079HighFrequencyMode m).phixx x) =
    Real.pi * (a ^ 2 + b ^ 2)
  rw [edp079HighFrequency_curvature_integral, edp079HighFrequency_curvature_integral,
    edp079HighFrequency_curvature_orthogonal n m hnm]
  ring

/-- Distinct high-frequency Galerkin curvatures have a uniformly positive
squared distance on the time-space rectangle `(0,1) × (0,2π)`. -/
theorem edp079HighFrequency_spacetime_separation (n m : ℕ)
    (hn : 2 ≤ n) (hm : 2 ≤ m) (hnm : n ≠ m) :
    Real.pi * Real.exp (-1) / 4 ≤
      ∫ t in (0 : ℝ)..1, ∫ x in (0 : ℝ)..(2 * Real.pi),
        (edp079GalerkinFieldXX (edp079HighFrequencyBasis n)
            (edp079HighFrequencyTrajectory n) t x -
         edp079GalerkinFieldXX (edp079HighFrequencyBasis m)
            (edp079HighFrequencyTrajectory m) t x) ^ 2 := by
  have hfun :
      (fun t : ℝ => ∫ x in (0 : ℝ)..(2 * Real.pi),
        (edp079GalerkinFieldXX (edp079HighFrequencyBasis n)
            (edp079HighFrequencyTrajectory n) t x -
         edp079GalerkinFieldXX (edp079HighFrequencyBasis m)
            (edp079HighFrequencyTrajectory m) t x) ^ 2) =
      fun t => Real.pi *
        (edp079HighFrequencyAmplitude (edp079HighFrequencyOmega n) t ^ 2 +
         edp079HighFrequencyAmplitude (edp079HighFrequencyOmega m) t ^ 2) := by
    funext t
    exact edp079HighFrequency_spatial_difference n m hnm t
  have hf : IntervalIntegrable (fun t : ℝ =>
      edp079HighFrequencyAmplitude (edp079HighFrequencyOmega n) t ^ 2) volume 0 1 := by
    apply Continuous.intervalIntegrable
    dsimp [edp079HighFrequencyAmplitude]
    fun_prop
  have hg : IntervalIntegrable (fun t : ℝ =>
      edp079HighFrequencyAmplitude (edp079HighFrequencyOmega m) t ^ 2) volume 0 1 := by
    apply Continuous.intervalIntegrable
    dsimp [edp079HighFrequencyAmplitude]
    fun_prop
  rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hf hg]
  have h1 := edp079HighFrequency_amplitude_time_lower
    (edp079HighFrequencyOmega n) (edp079HighFrequencyOmega_large n hn)
  have h2 := edp079HighFrequency_amplitude_time_lower
    (edp079HighFrequencyOmega m) (edp079HighFrequencyOmega_large m hm)
  have hp := Real.pi_pos
  nlinarith

/-- The explicit one-mode Galerkin family has no Cauchy subsequence in the
space-time squared-distance criterion, despite common initial energy. -/
theorem edp079HighFrequency_no_spacetime_cauchy_subsequence :
    ¬ ∃ s : ℕ → ℕ, StrictMono s ∧
      ∀ ε > 0, ∃ N, ∀ i ≥ N, ∀ j ≥ N,
        (∫ t in (0 : ℝ)..1, ∫ x in (0 : ℝ)..(2 * Real.pi),
          (edp079GalerkinFieldXX (edp079HighFrequencyBasis (s i))
              (edp079HighFrequencyTrajectory (s i)) t x -
           edp079GalerkinFieldXX (edp079HighFrequencyBasis (s j))
              (edp079HighFrequencyTrajectory (s j)) t x) ^ 2) < ε := by
  rintro ⟨s, hs, hcauchy⟩
  have hpos : 0 < Real.pi * Real.exp (-1) / 4 := by positivity
  obtain ⟨N, hN⟩ := hcauchy (Real.pi * Real.exp (-1) / 4) hpos
  have hi : 2 ≤ s (N + 2) := by
    have h : N + 2 ≤ s (N + 2) := hs.id_le _
    omega
  have hj : 2 ≤ s (N + 3) := by
    have h : N + 3 ≤ s (N + 3) := hs.id_le _
    omega
  have hij : s (N + 2) ≠ s (N + 3) := ne_of_lt (hs (by omega))
  have hsep := edp079HighFrequency_spacetime_separation (s (N + 2)) (s (N + 3)) hi hj hij
  have hsmall := hN (N + 2) (by omega) (N + 3) (by omega)
  linarith

/-- Pairwise orthogonal fields whose norms stay bounded away from zero have
no strongly convergent subsequence. -/
theorem edp079_orthogonal_fields_no_strong_subsequence
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : ℕ → H) (r : ℝ) (hr : 0 < r)
    (horth : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ = 0)
    (hnorm : ∀ i, r ≤ ‖v i‖) :
    ¬ ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ w : H,
      Tendsto (fun k => v (s k)) atTop (𝓝 w) := by
  rintro ⟨s, hs, w, hw⟩
  obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hw.cauchySeq) r hr
  have hdistinct : s N ≠ s (N + 1) := ne_of_lt (hs (Nat.lt_succ_self N))
  have hsq := norm_sub_sq_eq_norm_sq_add_norm_sq_real
    (horth (s N) (s (N + 1)) hdistinct)
  have hd := hN N (le_refl N) (N + 1) (Nat.le_succ N)
  rw [dist_eq_norm] at hd
  have hv := hnorm (s N)
  have hnonneg : 0 ≤ ‖v (s N) - v (s (N + 1))‖ := norm_nonneg _
  nlinarith [sq_nonneg ‖v (s (N + 1))‖]

/-- A weighted higher-order estimate controls every finite spectral tail.
The weights and their relation to the spatial operator remain hypotheses. -/
theorem edp079_weighted_spectral_tail_bound
    (indices : Finset ℕ) (coefficient weight : ℕ → ℝ) (threshold bound : ℝ)
    (hthreshold : 0 < threshold)
    (hweight : ∀ k ∈ indices, threshold ≤ weight k)
    (hbound : (∑ k ∈ indices, weight k * coefficient k ^ 2) ≤ bound) :
    (∑ k ∈ indices, coefficient k ^ 2) ≤ bound / threshold := by
  apply (le_div_iff₀ hthreshold).2
  calc
    (∑ k ∈ indices, coefficient k ^ 2) * threshold =
        ∑ k ∈ indices, threshold * coefficient k ^ 2 := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro k hk
          ring
    _ ≤ ∑ k ∈ indices, weight k * coefficient k ^ 2 := by
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_right (hweight k hk) (sq_nonneg _)
    _ ≤ bound := hbound

/-- A precise spectral-tail criterion: convergence of every fixed
low-frequency component plus uniform smallness of the high-frequency tails
implies strong convergence. The projections and the tail bound must be
established separately for the Galerkin curvature. -/
theorem edp079_strong_of_low_modes_and_uniform_tail
    {H : Type*} [NormedAddCommGroup H]
    (v : ℕ → H) (limit : H) (projection : ℕ → H → H)
    (hLow : ∀ k, Tendsto (fun n => projection k (v n)) atTop
      (𝓝 (projection k limit)))
    (hTail : ∀ ε > 0, ∃ k, (∀ n, dist (v n) (projection k (v n)) < ε) ∧
      dist limit (projection k limit) < ε) :
    Tendsto v atTop (𝓝 limit) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨k, hk, hklim⟩ := hTail (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hLow k) (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hmid := hN n hn
  have hsum := dist_triangle (v n) (projection k (v n)) limit
  have hlast := dist_triangle (projection k (v n)) (projection k limit) limit
  have hlim : dist (projection k limit) limit < ε / 3 := by
    simpa [dist_comm] using hklim
  linarith [hk n]

/-- Product Lebesgue measure on the space-time rectangle. -/
noncomputable def edp079HighFrequencySpacetimeMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).prod
    (volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi)))

noncomputable def edp079HighFrequencySpacetimeField (n : ℕ) (z : ℝ × ℝ) : ℝ :=
  edp079HighFrequencyAmplitude (edp079HighFrequencyOmega n) z.1 *
    Real.cos ((n + 1 : ℝ) * z.2)

theorem edp079HighFrequencySpacetimeField_continuous (n : ℕ) :
    Continuous (edp079HighFrequencySpacetimeField n) := by
  unfold edp079HighFrequencySpacetimeField edp079HighFrequencyAmplitude
  fun_prop

theorem edp079HighFrequencySpacetimeField_memLp (n : ℕ) :
    MemLp (edp079HighFrequencySpacetimeField n) 2
      edp079HighFrequencySpacetimeMeasure := by
  apply (memLp_two_iff_integrable_sq
    (edp079HighFrequencySpacetimeField_continuous n).aestronglyMeasurable).2
  have hi := ((edp079HighFrequencySpacetimeField_continuous n).pow 2).continuousOn
    |>.integrableOn_compact (μ := volume.prod volume)
      ((isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).prod
        (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi))))
  have hfun : edp079HighFrequencySpacetimeField n ^ 2 =
      (fun z => edp079HighFrequencySpacetimeField n z ^ 2) := by
    funext z
    rfl
  rw [hfun] at hi
  simpa only [edp079HighFrequencySpacetimeMeasure, Measure.prod_restrict, IntegrableOn] using hi

noncomputable def edp079HighFrequencySpacetimeLp (n : ℕ) :
    Lp ℝ 2 edp079HighFrequencySpacetimeMeasure :=
  (edp079HighFrequencySpacetimeField_memLp n).toLp (edp079HighFrequencySpacetimeField n)

theorem edp079_memLp_norm_sq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  simp [hx, pow_two]

/-- The `Lp` distance is exactly the iterated squared-distance integral. -/
theorem edp079HighFrequencySpacetimeLp_norm_sub_sq (n m : ℕ) :
    ‖edp079HighFrequencySpacetimeLp n - edp079HighFrequencySpacetimeLp m‖ ^ 2 =
      ∫ t in (0 : ℝ)..1, ∫ x in (0 : ℝ)..(2 * Real.pi),
        (edp079GalerkinFieldXX (edp079HighFrequencyBasis n)
            (edp079HighFrequencyTrajectory n) t x -
         edp079GalerkinFieldXX (edp079HighFrequencyBasis m)
            (edp079HighFrequencyTrajectory m) t x) ^ 2 := by
  have heq : edp079HighFrequencySpacetimeLp n - edp079HighFrequencySpacetimeLp m =
      ((edp079HighFrequencySpacetimeField_memLp n).sub
        (edp079HighFrequencySpacetimeField_memLp m)).toLp
          (edp079HighFrequencySpacetimeField n - edp079HighFrequencySpacetimeField m) := by
    symm
    exact MemLp.toLp_sub _ _
  rw [heq, edp079_memLp_norm_sq_integral]
  have hint := ((edp079HighFrequencySpacetimeField_memLp n).sub
    (edp079HighFrequencySpacetimeField_memLp m)).integrable_sq
  rw [edp079HighFrequencySpacetimeMeasure, MeasureTheory.integral_prod _ hint]
  simp only [Pi.sub_apply, edp079HighFrequencySpacetimeField]
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards with t
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    ← integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards with x
  simp [edp079GalerkinFieldXX, edp079GalerkinApproximationXX,
    edp079HighFrequencyBasis, edp079HighFrequencyTrajectory, edp079HighFrequencyMode]

/-- The Galerkin curvatures have no Cauchy subsequence in space-time `L²`. -/
theorem edp079HighFrequencySpacetimeLp_no_cauchy_subsequence :
    ¬ ∃ s : ℕ → ℕ, StrictMono s ∧
      CauchySeq (fun k => edp079HighFrequencySpacetimeLp (s k)) := by
  rintro ⟨s, hs, hc⟩
  let d := Real.pi * Real.exp (-1) / 4
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc (min 1 d) (lt_min (by norm_num) hd)
  have hi : 2 ≤ s (N + 2) := by
    have h : N + 2 ≤ s (N + 2) := hs.id_le _
    omega
  have hj : 2 ≤ s (N + 3) := by
    have h : N + 3 ≤ s (N + 3) := hs.id_le _
    omega
  have hne : s (N + 2) ≠ s (N + 3) := ne_of_lt (hs (by omega))
  have hsep := edp079HighFrequency_spacetime_separation _ _ hi hj hne
  rw [← edp079HighFrequencySpacetimeLp_norm_sub_sq] at hsep
  have hsmall := hN (N + 2) (by omega) (N + 3) (by omega)
  rw [dist_eq_norm] at hsmall
  have hsmall1 := lt_of_lt_of_le hsmall (min_le_left 1 d)
  have hsmalld := lt_of_lt_of_le hsmall (min_le_right 1 d)
  have hn := norm_nonneg
    (edp079HighFrequencySpacetimeLp (s (N + 2)) -
      edp079HighFrequencySpacetimeLp (s (N + 3)))
  change d ≤ _ at hsep
  nlinarith

noncomputable def edp079HighFrequencySpatialMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))

theorem edp079HighFrequencyMode_memLp (n : ℕ) :
    MemLp (edp079HighFrequencyMode n).phixx 2 edp079HighFrequencySpatialMeasure := by
  have hc : Continuous (edp079HighFrequencyMode n).phixx := by
    change Continuous (fun x : ℝ => Real.cos ((n + 1 : ℝ) * x))
    fun_prop
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
  have hi := (hc.pow 2).continuousOn.integrableOn_Icc (μ := volume)
    (a := (0 : ℝ)) (b := 2 * Real.pi)
  have heq : (edp079HighFrequencyMode n).phixx ^ 2 =
      fun x => ((edp079HighFrequencyMode n).phixx x) ^ 2 := by funext x; rfl
  rw [heq] at hi
  exact hi

noncomputable def edp079HighFrequencyModeLp (n : ℕ) :
    Lp ℝ 2 edp079HighFrequencySpatialMeasure :=
  (edp079HighFrequencyMode_memLp n).toLp (edp079HighFrequencyMode n).phixx

/-- The distinct cosine curvature modes are orthogonal as `L²` elements. -/
theorem edp079HighFrequencyModeLp_orthogonal (n m : ℕ) (hne : n ≠ m) :
    ⟪edp079HighFrequencyModeLp n, edp079HighFrequencyModeLp m⟫_ℝ = 0 := by
  rw [L2.inner_def]
  have heq :
      (∫ x, ⟪edp079HighFrequencyModeLp n x, edp079HighFrequencyModeLp m x⟫_ℝ
          ∂edp079HighFrequencySpatialMeasure) =
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          (edp079HighFrequencyMode n).phixx x *
            (edp079HighFrequencyMode m).phixx x := by
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      ← integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    filter_upwards [(edp079HighFrequencyMode_memLp n).coeFn_toLp,
      (edp079HighFrequencyMode_memLp m).coeFn_toLp] with x hn hm
    change ⟪(edp079HighFrequencyMode_memLp n).toLp _ x,
      (edp079HighFrequencyMode_memLp m).toLp _ x⟫_ℝ = _
    simp [hn, hm, mul_comm]
  exact heq.trans (edp079HighFrequency_curvature_orthogonal n m hne)

/-- Linear low-mode convergence plus uniform tails implies strong convergence. -/
theorem edp079_strong_of_projected_difference_and_uniform_tail
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (v : ℕ → H) (w : H) (P : ℕ → H →L[ℝ] H)
    (hlow : ∀ k, Tendsto (fun n => P k (v n - w)) atTop (𝓝 0))
    (htail : ∀ ε > 0, ∃ k, (∀ n, ‖v n - P k (v n)‖ < ε) ∧
      ‖w - P k w‖ < ε) :
    Tendsto v atTop (𝓝 w) := by
  apply edp079_strong_of_low_modes_and_uniform_tail v w (fun k => P k)
  · intro k
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hlow k) ε hε
    refine ⟨N, fun n hn => ?_⟩
    simpa [dist_eq_norm, map_sub] using hN n hn
  · intro ε hε
    obtain ⟨k, hv, hw⟩ := htail ε hε
    exact ⟨k, fun n => by simpa [dist_eq_norm] using hv n,
      by simpa [dist_eq_norm] using hw⟩

/-- A weighted modal estimate and a tail representation bound give a
dimension-independent `O((k+1)⁻²)` bound on squared tail norms. -/
theorem edp079_uniform_weighted_spectral_tail_bound
    {H : Type*} [NormedAddCommGroup H]
    (v : ℕ → H) (projection : ℕ → H → H)
    (tail : ℕ → ℕ → Finset ℕ) (coefficient : ℕ → ℕ → ℝ)
    (weight : ℕ → ℝ) (C : ℝ)
    (hweight : ∀ n k j, j ∈ tail n k → (k + 1 : ℝ) ^ 2 ≤ weight j)
    (henergy : ∀ n k, (∑ j ∈ tail n k, weight j * coefficient n j ^ 2) ≤ C)
    (htail : ∀ n k, ‖v n - projection k (v n)‖ ^ 2 ≤
      ∑ j ∈ tail n k, coefficient n j ^ 2) :
    ∀ n k, ‖v n - projection k (v n)‖ ^ 2 ≤ C / (k + 1 : ℝ) ^ 2 := by
  intro n k
  exact (htail n k).trans (edp079_weighted_spectral_tail_bound
    (tail n k) (coefficient n) weight ((k + 1 : ℝ) ^ 2) C
    (by positivity) (hweight n k) (henergy n k))

theorem edp079_spectral_tail_bound_implies_uniform_tail
    {H : Type*} [NormedAddCommGroup H]
    (v : ℕ → H) (projection : ℕ → H → H) (C : ℝ)
    (hbound : ∀ n k, ‖v n - projection k (v n)‖ ^ 2 ≤ C / (k + 1 : ℝ) ^ 2) :
    ∀ ε > 0, ∃ K, ∀ k ≥ K, ∀ n, ‖v n - projection k (v n)‖ < ε := by
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (C / ε ^ 2)
  refine ⟨K, fun k hkK n => ?_⟩
  have hk : C / ε ^ 2 < (k : ℝ) :=
    lt_of_lt_of_le hK (by exact_mod_cast hkK)
  have he2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hk' : C < (k : ℝ) * ε ^ 2 := (div_lt_iff₀ he2).mp hk
  have hkpos : 0 < (k + 1 : ℝ) ^ 2 := by positivity
  have hkcomp : (k : ℝ) ≤ (k + 1 : ℝ) ^ 2 := by
    have hnat : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith [sq_nonneg (k : ℝ)]
  have hC : C < (k + 1 : ℝ) ^ 2 * ε ^ 2 :=
    lt_of_lt_of_le hk' (mul_le_mul_of_nonneg_right hkcomp (le_of_lt he2))
  have hsq := (le_div_iff₀ hkpos).mp (hbound n k)
  have hsq' : ‖v n - projection k (v n)‖ ^ 2 < ε ^ 2 :=
    lt_of_mul_lt_mul_right (lt_of_le_of_lt hsq (by simpa [mul_comm] using hC)) hkpos.le
  have hn := norm_nonneg (v n - projection k (v n))
  nlinarith

/-- A bound on the full weighted modal sum suffices for the tail estimate. -/
theorem edp079_uniform_weighted_tail_of_total_bound
    {H : Type*} [NormedAddCommGroup H]
    (v : ℕ → H) (projection : ℕ → H → H)
    (modes : ℕ → Finset ℕ) (tail : ℕ → ℕ → Finset ℕ)
    (coefficient : ℕ → ℕ → ℝ) (weight : ℕ → ℝ) (C : ℝ)
    (hsubset : ∀ n k, tail n k ⊆ modes n)
    (hweight : ∀ n k j, j ∈ tail n k → (k + 1 : ℝ) ^ 2 ≤ weight j)
    (hweight_nonneg : ∀ j, 0 ≤ weight j)
    (henergy : ∀ n, (∑ j ∈ modes n, weight j * coefficient n j ^ 2) ≤ C)
    (htail : ∀ n k, ‖v n - projection k (v n)‖ ^ 2 ≤
      ∑ j ∈ tail n k, coefficient n j ^ 2) :
    ∀ n k, ‖v n - projection k (v n)‖ ^ 2 ≤ C / (k + 1 : ℝ) ^ 2 := by
  apply edp079_uniform_weighted_spectral_tail_bound v projection tail coefficient weight C
    hweight _ htail
  intro n k
  exact (Finset.sum_le_sum_of_subset_of_nonneg (hsubset n k)
    (fun j _ _ => mul_nonneg (hweight_nonneg j) (sq_nonneg _))).trans (henergy n)

theorem edp079HighFrequency_fieldXX_hasDerivAt (n : ℕ) (t x : ℝ) :
    HasDerivAt (fun y => edp079GalerkinFieldXX (edp079HighFrequencyBasis n)
      (edp079HighFrequencyTrajectory n) t y)
      (edp079HighFrequencyAmplitude (edp079HighFrequencyOmega n) t *
        (-((n + 1 : ℝ) * Real.sin ((n + 1 : ℝ) * x)))) x := by
  have h := (edp079HighFrequency_curvature_hasDerivAt n x).const_mul
    (edp079HighFrequencyAmplitude (edp079HighFrequencyOmega n) t)
  convert h using 1
  funext y
  exact edp079HighFrequency_fieldXX n t y

/-- The integrated third-derivative energy grows quadratically with frequency. -/
theorem edp079HighFrequency_third_derivative_spacetime_lower (n : ℕ) (hn : 2 ≤ n) :
    (n + 1 : ℝ) ^ 2 * Real.pi * (Real.exp (-1) / 8) ≤
      ∫ t in (0 : ℝ)..1, ∫ x in (0 : ℝ)..(2 * Real.pi),
        (edp079HighFrequencyAmplitude (edp079HighFrequencyOmega n) t *
          (-((n + 1 : ℝ) * Real.sin ((n + 1 : ℝ) * x)))) ^ 2 := by
  have heq : (fun t : ℝ => ∫ x in (0 : ℝ)..(2 * Real.pi),
        (edp079HighFrequencyAmplitude (edp079HighFrequencyOmega n) t *
          (-((n + 1 : ℝ) * Real.sin ((n + 1 : ℝ) * x)))) ^ 2) =
      fun t => (n + 1 : ℝ) ^ 2 * Real.pi *
        edp079HighFrequencyAmplitude (edp079HighFrequencyOmega n) t ^ 2 := by
    funext t
    have hfun : (fun x : ℝ =>
        (edp079HighFrequencyAmplitude (edp079HighFrequencyOmega n) t *
          (-((n + 1 : ℝ) * Real.sin ((n + 1 : ℝ) * x)))) ^ 2) =
        fun x => edp079HighFrequencyAmplitude (edp079HighFrequencyOmega n) t ^ 2 *
          (-((n + 1 : ℝ) * Real.sin ((n + 1 : ℝ) * x))) ^ 2 := by
      funext x
      ring
    rw [hfun, intervalIntegral.integral_const_mul,
      edp079HighFrequency_third_derivative_integral]
    ring
  rw [heq, intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (edp079HighFrequency_amplitude_time_lower _
      (edp079HighFrequencyOmega_large n hn)) (by positivity)

theorem edp079HighFrequency_third_derivative_spacetime_unbounded (R : ℝ) :
    ∃ n : ℕ, R <
      ∫ t in (0 : ℝ)..1, ∫ x in (0 : ℝ)..(2 * Real.pi),
        (edp079HighFrequencyAmplitude (edp079HighFrequencyOmega n) t *
          (-((n + 1 : ℝ) * Real.sin ((n + 1 : ℝ) * x)))) ^ 2 := by
  let c := Real.pi * (Real.exp (-1) / 8)
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (R / c)
  refine ⟨k + 2, ?_⟩
  have hR : R < (k : ℝ) * c := (div_lt_iff₀ hc).mp hk
  have hbound := edp079HighFrequency_third_derivative_spacetime_lower (k + 2) (by omega)
  have hcmp : (k : ℝ) ≤ ((k + 2 : ℕ) + 1 : ℝ) ^ 2 := by
    push_cast
    have hnat : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith [sq_nonneg (k : ℝ)]
  have hmul := mul_le_mul_of_nonneg_right hcmp hc.le
  have hmul' : (k : ℝ) * c ≤ ((k + 2 : ℕ) + 1 : ℝ) ^ 2 *
      Real.pi * (Real.exp (-1) / 8) := by
    simpa [c, mul_assoc] using hmul
  exact lt_of_lt_of_le hR (hmul'.trans hbound)

end EDP079

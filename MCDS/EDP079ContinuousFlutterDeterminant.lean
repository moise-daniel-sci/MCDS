import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace MCDS.EDP079ContinuousFlutterDeterminant

open Complex Matrix

def charPoly (κ μ r : ℂ) : ℂ :=
  r ^ 4 + κ * r + μ

noncomputable def clampedBoundaryMatrix (r : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ
  | 0, _j => 1
  | 1, j => r j
  | 2, j => Complex.exp (r j)
  | 3, j => r j * Complex.exp (r j)

noncomputable def continuousCharacteristicDet (r : Fin 4 → ℂ) : ℂ :=
  (clampedBoundaryMatrix r).det

lemma clamped_bc_iff_mulVec_eq_zero (r c : Fin 4 → ℂ) :
    ((∑ i : Fin 4, c i) = 0 ∧
     (∑ i : Fin 4, c i * r i) = 0 ∧
     (∑ i : Fin 4, c i * Complex.exp (r i)) = 0 ∧
     (∑ i : Fin 4, c i * r i * Complex.exp (r i)) = 0) ↔
    clampedBoundaryMatrix r *ᵥ c = 0 := by
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    ext i
    fin_cases i
    · dsimp [clampedBoundaryMatrix, mulVec, dotProduct]
      rw [Fin.sum_univ_four] at h0 ⊢
      linear_combination h0
    · dsimp [clampedBoundaryMatrix, mulVec, dotProduct]
      rw [Fin.sum_univ_four] at h1 ⊢
      linear_combination h1
    · dsimp [clampedBoundaryMatrix, mulVec, dotProduct]
      rw [Fin.sum_univ_four] at h2 ⊢
      linear_combination h2
    · dsimp [clampedBoundaryMatrix, mulVec, dotProduct]
      rw [Fin.sum_univ_four] at h3 ⊢
      linear_combination h3
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h0 := congr_fun h 0
      dsimp [clampedBoundaryMatrix, mulVec, dotProduct] at h0
      rw [Fin.sum_univ_four] at h0 ⊢
      linear_combination h0
    · have h1 := congr_fun h 1
      dsimp [clampedBoundaryMatrix, mulVec, dotProduct] at h1
      rw [Fin.sum_univ_four] at h1 ⊢
      linear_combination h1
    · have h2 := congr_fun h 2
      dsimp [clampedBoundaryMatrix, mulVec, dotProduct] at h2
      rw [Fin.sum_univ_four] at h2 ⊢
      linear_combination h2
    · have h3 := congr_fun h 3
      dsimp [clampedBoundaryMatrix, mulVec, dotProduct] at h3
      rw [Fin.sum_univ_four] at h3 ⊢
      linear_combination h3

theorem nontrivial_clamped_mode_implies_det_eq_zero
    (r c : Fin 4 → ℂ) (hc : c ≠ 0)
    (h0 : (∑ i : Fin 4, c i) = 0)
    (h1 : (∑ i : Fin 4, c i * r i) = 0)
    (h2 : (∑ i : Fin 4, c i * Complex.exp (r i)) = 0)
    (h3 : (∑ i : Fin 4, c i * r i * Complex.exp (r i)) = 0) :
    continuousCharacteristicDet r = 0 := by
  have hmul : clampedBoundaryMatrix r *ᵥ c = 0 :=
    (clamped_bc_iff_mulVec_eq_zero r c).mp ⟨h0, h1, h2, h3⟩
  generalize hM : clampedBoundaryMatrix r = M at hmul ⊢
  unfold continuousCharacteristicDet
  rw [hM]
  by_contra hdet
  have hunit : IsUnit M.det := Ne.isUnit hdet
  have hc0 : c = 0 := by
    calc c = (1 : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ c := (Matrix.one_mulVec c).symm
      _ = (M⁻¹ * M) *ᵥ c := by rw [Matrix.nonsing_inv_mul M hunit]
      _ = M⁻¹ *ᵥ (M *ᵥ c) := (Matrix.mulVec_mulVec c M⁻¹ M).symm
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  exact hc hc0

theorem continuous_stiffness_scaling_law
    (ε κ μ r : ℂ) (hroot : charPoly κ μ r = 0) :
    ε * r ^ 4 + (ε * κ) * r + (ε * μ) = 0 := by
  unfold charPoly at hroot
  linear_combination ε * hroot

#print axioms nontrivial_clamped_mode_implies_det_eq_zero
#print axioms continuous_stiffness_scaling_law

theorem det_eq_zero_implies_nontrivial_clamped_mode
    (r : Fin 4 → ℂ)
    (hdet : continuousCharacteristicDet r = 0) :
    ∃ c : Fin 4 → ℂ,
      c ≠ 0 ∧
      (∑ i : Fin 4, c i) = 0 ∧
      (∑ i : Fin 4, c i * r i) = 0 ∧
      (∑ i : Fin 4, c i * Complex.exp (r i)) = 0 ∧
      (∑ i : Fin 4, c i * r i * Complex.exp (r i)) = 0 := by
  let M := clampedBoundaryMatrix r
  have hMdet : M.det = 0 := hdet
  have hnoninj : ¬ Function.Injective
      (fun c : Fin 4 → ℂ => M *ᵥ c) := by
    intro hinj
    have hunit : IsUnit M.det :=
      (isUnit_iff_isUnit_det M).mp
        (Matrix.mulVec_injective_iff_isUnit.mp hinj)
    rw [hMdet] at hunit
    exact not_isUnit_zero hunit
  rw [Function.Injective] at hnoninj
  push Not at hnoninj
  obtain ⟨x, y, hxy, hne⟩ := hnoninj
  refine ⟨x - y, sub_ne_zero.mpr hne, ?_⟩
  apply (clamped_bc_iff_mulVec_eq_zero r (x - y)).mpr
  rw [Matrix.mulVec_sub, sub_eq_zero]
  exact hxy

theorem continuous_characteristic_det_iff_clamped_mode
    (r : Fin 4 → ℂ) :
    continuousCharacteristicDet r = 0 ↔
    ∃ c : Fin 4 → ℂ,
      c ≠ 0 ∧
      (∑ i : Fin 4, c i) = 0 ∧
      (∑ i : Fin 4, c i * r i) = 0 ∧
      (∑ i : Fin 4, c i * Complex.exp (r i)) = 0 ∧
      (∑ i : Fin 4, c i * r i * Complex.exp (r i)) = 0 := by
  constructor
  · exact det_eq_zero_implies_nontrivial_clamped_mode r
  · rintro ⟨c, hc, h0, h1, h2, h3⟩
    exact nontrivial_clamped_mode_implies_det_eq_zero
      r c hc h0 h1 h2 h3

#print axioms det_eq_zero_implies_nontrivial_clamped_mode
#print axioms continuous_characteristic_det_iff_clamped_mode

theorem tangent_stiffness_pointwise_nonneg
    (p w a b : ℝ)
    (hp : p ^ 2 ≤ 1)
    (_hw : w ^ 2 ≤ 4) :
    0 ≤
      (13 + p ^ 2) * b ^ 2 +
      4 * p * w * a * b +
      w ^ 2 * a ^ 2 := by
  have hsq : 0 ≤ (w * a + 2 * p * b) ^ 2 := sq_nonneg _
  have hb : 0 ≤ b ^ 2 := sq_nonneg _
  have hc : 0 ≤ 13 - 3 * p ^ 2 := by linarith
  have hprod : 0 ≤ (13 - 3 * p ^ 2) * b ^ 2 :=
    mul_nonneg hc hb
  have hid :
      (13 + p ^ 2) * b ^ 2 +
        4 * p * w * a * b +
        w ^ 2 * a ^ 2 =
      (w * a + 2 * p * b) ^ 2 +
        (13 - 3 * p ^ 2) * b ^ 2 := by ring
  rw [hid]
  exact add_nonneg hsq hprod

theorem tangent_stiffness_pointwise_coercive
    (p w a b : ℝ)
    (hp : p ^ 2 ≤ 1)
    (_hw : w ^ 2 ≤ 4) :
    10 * b ^ 2 ≤
      (13 + p ^ 2) * b ^ 2 +
      4 * p * w * a * b +
      w ^ 2 * a ^ 2 := by
  have hsq : 0 ≤ (w * a + 2 * p * b) ^ 2 := sq_nonneg _
  have hb : 0 ≤ b ^ 2 := sq_nonneg _
  have hc : 10 ≤ 13 - 3 * p ^ 2 := by linarith
  have hprod : 10 * b ^ 2 ≤
      (13 - 3 * p ^ 2) * b ^ 2 :=
    mul_le_mul_of_nonneg_right hc hb
  have hid :
      (13 + p ^ 2) * b ^ 2 +
        4 * p * w * a * b +
        w ^ 2 * a ^ 2 =
      (w * a + 2 * p * b) ^ 2 +
        (13 - 3 * p ^ 2) * b ^ 2 := by ring
  rw [hid]
  linarith

#print axioms tangent_stiffness_pointwise_nonneg
#print axioms tangent_stiffness_pointwise_coercive

noncomputable def tangentStiffnessDensity
    (p w a b : ℝ) : ℝ :=
  (13 + p ^ 2) * b ^ 2 +
  4 * p * w * a * b +
  w ^ 2 * a ^ 2

noncomputable def tangentStiffnessEnergy
    (p w du ddu : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1,
    tangentStiffnessDensity
      (p x) (w x) (du x) (ddu x)

noncomputable def curvatureEnergy
    (ddu : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (ddu x) ^ 2

theorem tangent_stiffness_energy_coercive
    (p w du ddu : ℝ → ℝ)
    (hp : ∀ x ∈ Set.Icc (0 : ℝ) 1, (p x) ^ 2 ≤ 1)
    (hw : ∀ x ∈ Set.Icc (0 : ℝ) 1, (w x) ^ 2 ≤ 4)
    (hint :
      IntervalIntegrable
        (fun x => tangentStiffnessDensity
          (p x) (w x) (du x) (ddu x))
        MeasureTheory.volume 0 1)
    (hcurv :
      IntervalIntegrable
        (fun x => (ddu x) ^ 2)
        MeasureTheory.volume 0 1) :
    10 * curvatureEnergy ddu ≤
      tangentStiffnessEnergy p w du ddu := by
  unfold tangentStiffnessEnergy curvatureEnergy
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on
  · norm_num
  · exact hcurv.const_mul 10
  · exact hint
  · intro x hx
    exact tangent_stiffness_pointwise_coercive
      (p x) (w x) (du x) (ddu x)
      (hp x hx) (hw x hx)

noncomputable def spectralPencilWeak
    (rho gamma nu kappa : ℝ)
    (z : ℂ)
    (mass damping stiffness transport : ℂ) : ℂ :=
  ((rho : ℂ) * z ^ 2 + (gamma : ℂ) * z) * mass +
  ((nu : ℂ) * z) * damping +
  stiffness +
  (kappa : ℂ) * transport

theorem spectral_pencil_weak_at_imaginary
    (rho gamma nu kappa omega : ℝ)
    (mass damping stiffness transport : ℂ) :
    spectralPencilWeak rho gamma nu kappa
      (Complex.I * (omega : ℂ))
      mass damping stiffness transport =
    ((rho : ℂ) * (Complex.I * (omega : ℂ)) ^ 2 +
      (gamma : ℂ) * (Complex.I * (omega : ℂ))) * mass +
    ((nu : ℂ) * (Complex.I * (omega : ℂ))) * damping +
    stiffness +
    (kappa : ℂ) * transport := by
  rfl

#print axioms tangent_stiffness_energy_coercive
#print axioms spectral_pencil_weak_at_imaginary

theorem spectral_pencil_imaginary_decomposition
    (rho gamma nu kappa omega : ℝ)
    (mass damping stiffness transport : ℝ) :
    spectralPencilWeak rho gamma nu kappa
      (Complex.I * (omega : ℂ))
      (mass : ℂ) (damping : ℂ)
      (stiffness : ℂ) (transport : ℂ) =
    (((stiffness + kappa * transport -
        rho * omega ^ 2 * mass : ℝ) : ℂ) +
      ((gamma * omega * mass +
        nu * omega * damping : ℝ) : ℂ) * Complex.I) := by
  unfold spectralPencilWeak
  push_cast
  rw [mul_pow, Complex.I_sq]
  ring

#print axioms spectral_pencil_imaginary_decomposition

noncomputable def continuousMassForm
    (u v : ℝ → ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..1, u x * v x

noncomputable def continuousDampingForm
    (du dv : ℝ → ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..1, du x * dv x

noncomputable def continuousTransportForm
    (u dv : ℝ → ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..1, u x * dv x

noncomputable def continuousStiffnessForm
    (p w : ℝ → ℝ)
    (du ddu dv ddv : ℝ → ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..1,
    ((13 + (p x) ^ 2 : ℝ) : ℂ) * ddu x * ddv x +
    ((2 * p x * w x : ℝ) : ℂ) *
      (du x * ddv x + ddu x * dv x) +
    (((w x) ^ 2 : ℝ) : ℂ) * du x * dv x

noncomputable def continuousSpectralPencil
    (rho gamma nu kappa : ℝ)
    (z : ℂ)
    (p w : ℝ → ℝ)
    (u du ddu v dv ddv : ℝ → ℂ) : ℂ :=
  spectralPencilWeak rho gamma nu kappa z
    (continuousMassForm u v)
    (continuousDampingForm du dv)
    (continuousStiffnessForm p w du ddu dv ddv)
    (continuousTransportForm u dv)

theorem continuous_spectral_pencil_at_imaginary
    (rho gamma nu kappa omega : ℝ)
    (p w : ℝ → ℝ)
    (u du ddu v dv ddv : ℝ → ℂ) :
    continuousSpectralPencil rho gamma nu kappa
      (Complex.I * (omega : ℂ))
      p w u du ddu v dv ddv =
    (((rho : ℂ) * (Complex.I * (omega : ℂ)) ^ 2 +
      (gamma : ℂ) * (Complex.I * (omega : ℂ))) *
        continuousMassForm u v +
      ((nu : ℂ) * (Complex.I * (omega : ℂ))) *
        continuousDampingForm du dv +
      continuousStiffnessForm p w du ddu dv ddv +
      (kappa : ℂ) * continuousTransportForm u dv) := by
  rfl

#print axioms continuous_spectral_pencil_at_imaginary

def ClampedDifferentiableField (u : ℝ → ℂ) : Prop :=
  Differentiable ℝ u ∧
  Differentiable ℝ (deriv u) ∧
  u 0 = 0 ∧
  deriv u 0 = 0 ∧
  u 1 = 0 ∧
  deriv u 1 = 0

noncomputable def continuousSesquilinearPencil
    (rho gamma nu kappa : ℝ)
    (z : ℂ)
    (p w : ℝ → ℝ)
    (u v : ℝ → ℂ) : ℂ :=
  continuousSpectralPencil rho gamma nu kappa z p w
    u (deriv u) (deriv (deriv u))
    (fun x => star (v x))
    (fun x => star (deriv v x))
    (fun x => star (deriv (deriv v) x))

theorem continuous_sesquilinear_pencil_eq_variational
    (rho gamma nu kappa : ℝ)
    (z : ℂ)
    (p w : ℝ → ℝ)
    (u v : ℝ → ℂ)
    (_hu : ClampedDifferentiableField u)
    (_hv : ClampedDifferentiableField v) :
    continuousSesquilinearPencil rho gamma nu kappa z p w u v =
    continuousSpectralPencil rho gamma nu kappa z p w
      u (deriv u) (deriv (deriv u))
      (fun x => star (v x))
      (fun x => star (deriv v x))
      (fun x => star (deriv (deriv v) x)) := by
  rfl

#print axioms continuous_sesquilinear_pencil_eq_variational

theorem continuous_transport_integration_by_parts
    (u v : ℝ → ℂ)
    (hu : ClampedDifferentiableField u)
    (hv : ClampedDifferentiableField v)
    (hu_int :
      IntervalIntegrable (deriv u)
        MeasureTheory.volume 0 1)
    (hv_int :
      IntervalIntegrable (deriv v)
        MeasureTheory.volume 0 1) :
    continuousTransportForm u (deriv v) =
      -continuousTransportForm v (deriv u) := by
  unfold continuousTransportForm
  have hu_diff :
      ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt u (deriv u x) x := by
    intro x hx
    exact (hu.1 x).hasDerivAt
  have hv_diff :
      ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt v (deriv v x) x := by
    intro x hx
    exact (hv.1 x).hasDerivAt
  have h :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := u) (v := v)
      hu_diff hv_diff hu_int hv_int
  rcases hu with ⟨_, _, hu0, _, hu1, _⟩
  rcases hv with ⟨_, _, hv0, _, hv1, _⟩
  have hboundary : u 1 * v 1 - u 0 * v 0 = 0 := by
    simp [hu0, hu1, hv0, hv1]
  rw [hboundary] at h
  have hswap :
      (∫ x in (0 : ℝ)..1, u x * deriv v x) =
      -(∫ x in (0 : ℝ)..1, deriv u x * v x) := by
    have hsum :
        (∫ x in (0 : ℝ)..1, u x * deriv v x) +
        (∫ x in (0 : ℝ)..1, deriv u x * v x) = 0 := by
      linear_combination h
    exact eq_neg_of_add_eq_zero_left hsum
  simpa only [mul_comm] using hswap

#print axioms continuous_transport_integration_by_parts

theorem continuous_transport_sesquilinear_skew
    (u v : ℝ → ℂ)
    (hu : ClampedDifferentiableField u)
    (_hv : ClampedDifferentiableField v)
    (hconj :
      ClampedDifferentiableField (fun x => star (v x)))
    (hderiv :
      deriv (fun x => star (v x)) =
        fun x => star (deriv v x))
    (hu_int :
      IntervalIntegrable (deriv u)
        MeasureTheory.volume 0 1)
    (hv_int :
      IntervalIntegrable
        (deriv (fun x => star (v x)))
        MeasureTheory.volume 0 1)
    (hstar :
      star (continuousTransportForm v
        (fun x => star (deriv u x))) =
      continuousTransportForm
        (fun x => star (v x)) (deriv u)) :
    continuousTransportForm u
      (fun x => star (deriv v x)) =
    -star (continuousTransportForm v
      (fun x => star (deriv u x))) := by
  rw [← hderiv]
  rw [hstar]
  exact continuous_transport_integration_by_parts
    u (fun x => star (v x))
    hu hconj hu_int hv_int

#print axioms continuous_transport_sesquilinear_skew


end MCDS.EDP079ContinuousFlutterDeterminant

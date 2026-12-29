import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import MCDS.WhiteheadHelicityConservation
import MCDS.SpatialHopfionField3D

namespace MCDS.WhiteheadAsymptoticFlux

open Real Filter Topology MCDS.WhiteheadHelicityConservation MCDS.SpatialHopfionField3D

/-- Norme euclidienne au carré dans `ℝ³` -/
def normSqVec3 (v : Vec3) : ℝ :=
  v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2

/-- Courant d'hélicité topologique `J_Hopf = 2 φ B - A × ∂_t A` -/
def helicityCurrent (φ : ℝ) (A B A_t : Vec3) : Vec3 :=
  let c := cross3 A A_t
  ( 2 * φ * B.1 - c.1,
    2 * φ * B.2.1 - c.2.1,
    2 * φ * B.2.2 - c.2.2 )

/-- Lemme 1 (Identité de Lagrange dans `ℝ³` : `‖u × v‖² ≤ ‖u‖² ‖v‖²`) -/
lemma normSq_cross3_le (u v : Vec3) :
    normSqVec3 (cross3 u v) ≤ normSqVec3 u * normSqVec3 v := by
  dsimp only [normSqVec3, cross3]
  have h_lagrange :
      (u.2.1 * v.2.2 - u.2.2 * v.2.1) ^ 2 +
      (u.2.2 * v.1 - u.1 * v.2.2) ^ 2 +
      (u.1 * v.2.1 - u.2.1 * v.1) ^ 2 +
      (u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2) ^ 2 =
      (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2) * (v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2) := by
    ring
  nlinarith [sq_nonneg (u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2)]

/-- Lemme 2 (Borne algébrique de décroissance radiale `2 R₀ r / (R₀² + r²) ≤ 2 R₀ / r`
    pour le champ de Hopf fondamental `Ψ₁(x; R₀)` à grande distance `r > 0`) -/
theorem hopfion_transverse_component_decay (R₀ r : ℝ) (hR₀ : 0 < R₀) (hr : 0 < r) :
    (2 * R₀ * r) / (R₀ ^ 2 + r ^ 2) ≤ (2 * R₀) / r := by
  have hden1 : 0 < R₀ ^ 2 + r ^ 2 := by positivity
  rw [div_le_div_iff₀ hden1 hr]
  nlinarith [sq_nonneg R₀]

/-- Théorème 1 (Borne uniforme `O(R⁻³)` sur le courant d'hélicité `J_Hopf` sur `∂B_R`) -/
theorem helicityCurrent_sphere_decay_bound
    (R C_φ C_B C_A C_At φ : ℝ) (A B A_t : Vec3)
    (hR : 0 < R) (hC_φ : 0 ≤ C_φ) (hC_B : 0 ≤ C_B) (hC_A : 0 ≤ C_A) (hC_At : 0 ≤ C_At)
    (hφ : |φ| ≤ C_φ / R)
    (hB : normSqVec3 B ≤ (C_B / R ^ 2) ^ 2)
    (hA : normSqVec3 A ≤ (C_A / R) ^ 2)
    (hAt : normSqVec3 A_t ≤ (C_At / R ^ 2) ^ 2) :
    let K := 2 * C_φ * C_B + C_A * C_At
    normSqVec3 (helicityCurrent φ A B A_t) ≤ (K / R ^ 3) ^ 2 := by
  dsimp only [helicityCurrent]
  set c := cross3 A A_t
  have hφ_sq : φ ^ 2 ≤ (C_φ / R) ^ 2 := by
    nlinarith [sq_abs φ, abs_nonneg φ]
  have h_term1 : normSqVec3 (2 * φ * B.1, 2 * φ * B.2.1, 2 * φ * B.2.2) ≤
      (2 * C_φ * C_B / R ^ 3) ^ 2 := by
    have h_eq : normSqVec3 (2 * φ * B.1, 2 * φ * B.2.1, 2 * φ * B.2.2) =
        4 * φ ^ 2 * normSqVec3 B := by
      dsimp only [normSqVec3]; ring
    rw [h_eq]
    have h_prod : 4 * φ ^ 2 * normSqVec3 B ≤ 4 * (C_φ / R) ^ 2 * (C_B / R ^ 2) ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hφ_sq (by norm_num)) hB
        (by dsimp only [normSqVec3]; positivity) (by positivity)
    have h_alg : 4 * (C_φ / R) ^ 2 * (C_B / R ^ 2) ^ 2 = (2 * C_φ * C_B / R ^ 3) ^ 2 := by
      field_simp [hR.ne']; ring
    linarith
  have h_term2 : normSqVec3 c ≤ (C_A * C_At / R ^ 3) ^ 2 := by
    have h_lag := normSq_cross3_le A A_t
    have h_prod : normSqVec3 A * normSqVec3 A_t ≤ (C_A / R) ^ 2 * (C_At / R ^ 2) ^ 2 :=
      mul_le_mul hA hAt (by dsimp only [normSqVec3]; positivity) (by positivity)
    have h_alg : (C_A / R) ^ 2 * (C_At / R ^ 2) ^ 2 = (C_A * C_At / R ^ 3) ^ 2 := by
      field_simp [hR.ne']
    linarith
  set u : Vec3 := (2 * φ * B.1, 2 * φ * B.2.1, 2 * φ * B.2.2)
  have h_dot_sq : (dot3 u c) ^ 2 ≤ normSqVec3 u * normSqVec3 c := by
    dsimp only [dot3, normSqVec3]
    nlinarith [sq_nonneg (u.1 * c.2.1 - u.2.1 * c.1),
               sq_nonneg (u.1 * c.2.2 - u.2.2 * c.1),
               sq_nonneg (u.2.1 * c.2.2 - u.2.2 * c.2.1)]
  set α := 2 * C_φ * C_B / R ^ 3
  set β := C_A * C_At / R ^ 3
  have hα : 0 ≤ α := by positivity
  have hβ : 0 ≤ β := by positivity
  have h_dot_le : -dot3 u c ≤ α * β := by
    have h1 : (-dot3 u c) ^ 2 ≤ (α * β) ^ 2 := by
      have : (-dot3 u c) ^ 2 = (dot3 u c) ^ 2 := by ring
      rw [this]
      have h_mul : normSqVec3 u * normSqVec3 c ≤ α ^ 2 * β ^ 2 :=
        mul_le_mul h_term1 h_term2 (by dsimp only [normSqVec3]; positivity) (sq_nonneg α)
      nlinarith
    exact (abs_le_of_sq_le_sq' h1 (mul_nonneg hα hβ)).2
  have h_expand : normSqVec3 (u.1 - c.1, u.2.1 - c.2.1, u.2.2 - c.2.2) =
      normSqVec3 u + normSqVec3 c - 2 * dot3 u c := by
    dsimp only [normSqVec3, dot3]; ring
  have h_sum_eq : (2 * C_φ * C_B + C_A * C_At) / R ^ 3 = α + β := by
    dsimp only [α, β]; ring
  rw [h_expand, h_sum_eq]
  nlinarith

/-- Théorème 2 (Bilan de flux sphérique `|Φ_Hopf(R)| ≤ 4π K / R` et convergence asymptotique
    `lim_{R → +∞} Φ_Hopf(R) = 0`) -/
theorem hopf_surface_flux_tendsto_zero
    (K : ℝ) (_hK : 0 ≤ K) (flux : ℝ → ℝ)
    (h_flux_bound : ∀ R : ℝ, 0 < R → |flux R| ≤ (4 * Real.pi * R ^ 2) * (K / R ^ 3)) :
    (∀ R : ℝ, 0 < R → |flux R| ≤ (4 * Real.pi * K) / R) ∧
    Tendsto flux atTop (nhds 0) := by
  have h_O_inv_R : ∀ R : ℝ, 0 < R → |flux R| ≤ (4 * Real.pi * K) / R := by
    intro R hR
    have h1 := h_flux_bound R hR
    have h_alg : (4 * Real.pi * R ^ 2) * (K / R ^ 3) = (4 * Real.pi * K) / R := by
      field_simp [hR.ne']
    rwa [h_alg] at h1
  refine ⟨h_O_inv_R, ?_⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h_upper_tendsto : Tendsto (fun R : ℝ => (4 * Real.pi * K) / R) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  refine squeeze_zero_norm' ?_ h_upper_tendsto
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  simpa [Real.norm_eq_abs] using h_O_inv_R R hR

#print axioms hopfion_transverse_component_decay
#print axioms helicityCurrent_sphere_decay_bound
#print axioms hopf_surface_flux_tendsto_zero

end MCDS.WhiteheadAsymptoticFlux

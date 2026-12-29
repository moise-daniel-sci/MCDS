import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import MCDS.HopfDegreeFactorization
import MCDS.WhiteheadIntegralDegreeProof

namespace MCDS.HopfParametrizationBridge

open Real MCDS.SpinorialEDP079Unification MCDS.SpatialHopfionField3D
open MCDS.HopfDegreeFactorization MCDS.WhiteheadIntegralDegreeProof

/-- Paramétrisation toroïdale standard de la sphère unité `S³ ⊂ ℂ²` :
    `Z(η, φ₁, φ₂) = (cos η · e^{i φ₁}, sin η · e^{i φ₂})` -/
noncomputable def toroidalSpinorS3 (η φ₁ φ₂ : ℝ) : WeylSpinor :=
  { x₁ := Real.cos η * Real.cos φ₁
    y₁ := Real.cos η * Real.sin φ₁
    x₂ := Real.sin η * Real.cos φ₂
    y₂ := Real.sin η * Real.sin φ₂ }

/-- Lemme 1 (`Z(η, φ₁, φ₂) ∈ S³` pour tout `(η, φ₁, φ₂) ∈ ℝ³`) -/
theorem toroidalSpinorS3_on_S3 (η φ₁ φ₂ : ℝ) :
    (toroidalSpinorS3 η φ₁ φ₂).normSq = 1 := by
  dsimp only [toroidalSpinorS3, WeylSpinor.normSq]
  calc (Real.cos η * Real.cos φ₁) ^ 2 + (Real.cos η * Real.sin φ₁) ^ 2 +
       (Real.sin η * Real.cos φ₂) ^ 2 + (Real.sin η * Real.sin φ₂) ^ 2
      = Real.cos η ^ 2 * (Real.cos φ₁ ^ 2 + Real.sin φ₁ ^ 2) +
        Real.sin η ^ 2 * (Real.cos φ₂ ^ 2 + Real.sin φ₂ ^ 2) := by ring
    _ = Real.cos η ^ 2 * 1 + Real.sin η ^ 2 * 1 := by
        rw [Real.cos_sq_add_sin_sq φ₁, Real.cos_sq_add_sin_sq φ₂]
    _ = Real.cos η ^ 2 + Real.sin η ^ 2 := by ring
    _ = 1 := Real.cos_sq_add_sin_sq η

/-- Lemme 2 (Norme au carré de l'endomorphisme d'enroulement `F_w(Z(η, φ₁, φ₂))` :
    `‖F_w(Z)‖² = cos²(η) + sin^(2w)(η)`) -/
theorem windingEndoRaw_toroidal_normSq (w : ℕ) (η φ₁ φ₂ : ℝ) :
    (windingEndoRaw w (toroidalSpinorS3 η φ₁ φ₂)).normSq =
      (Real.cos η) ^ 2 + (Real.sin η) ^ (2 * w) := by
  dsimp only [windingEndoRaw, toroidalSpinorS3, WeylSpinor.normSq]
  rw [complexPowReIm_polar, pow_mul]
  calc (Real.cos η * Real.cos φ₁) ^ 2 + (Real.cos η * Real.sin φ₁) ^ 2 +
       ((Real.sin η) ^ w * Real.cos ((w : ℝ) * φ₂)) ^ 2 +
       ((Real.sin η) ^ w * Real.sin ((w : ℝ) * φ₂)) ^ 2
      = Real.cos η ^ 2 * (Real.cos φ₁ ^ 2 + Real.sin φ₁ ^ 2) +
        ((Real.sin η) ^ w) ^ 2 * (Real.cos ((w : ℝ) * φ₂) ^ 2 + Real.sin ((w : ℝ) * φ₂) ^ 2) := by
          ring
    _ = Real.cos η ^ 2 * 1 + ((Real.sin η) ^ w) ^ 2 * 1 := by
          rw [Real.cos_sq_add_sin_sq φ₁, Real.cos_sq_add_sin_sq ((w : ℝ) * φ₂)]
    _ = (Real.cos η) ^ 2 + ((Real.sin η) ^ 2) ^ w := by ring

/-- Théorème 1 (Identification exacte des composantes normalisées de `F_w(Z(η, φ₁, φ₂))`
    avec le profil radial `u_w(η) = hopfRadialProfile w η` sur `[0, π/2]`) :
    Pour tout `η ∈ [0, π/2]` (`0 ≤ cos η` et `0 ≤ sin η`), le spineur normalisé
    `F_w(Z) / ‖F_w(Z)‖` coïncide **composante par composante** avec
    `(√(1 - u_w(η)) e^{i φ₁}, √(u_w(η)) e^{i w φ₂})`. -/
theorem windingEndoRaw_normalized_eq_whitehead_ansatz
    (w : ℕ) (η φ₁ φ₂ : ℝ) (hcos : 0 ≤ Real.cos η) (hsin : 0 ≤ Real.sin η) :
    let F := windingEndoRaw w (toroidalSpinorS3 η φ₁ φ₂)
    let N := Real.sqrt F.normSq
    let u := hopfRadialProfile w η
    F.x₁ / N = Real.sqrt (1 - u) * Real.cos φ₁ ∧
    F.y₁ / N = Real.sqrt (1 - u) * Real.sin φ₁ ∧
    F.x₂ / N = Real.sqrt u * Real.cos ((w : ℝ) * φ₂) ∧
    F.y₂ / N = Real.sqrt u * Real.sin ((w : ℝ) * φ₂) := by
  dsimp only
  have hF_norm := windingEndoRaw_toroidal_normSq w η φ₁ φ₂
  have hD_pos : 0 < (Real.cos η) ^ 2 + (Real.sin η) ^ (2 * w) :=
    hopfRadialProfile_denom_pos w η
  have hD_ne : (Real.cos η) ^ 2 + (Real.sin η) ^ (2 * w) ≠ 0 := hD_pos.ne'
  have h_one_sub_u : 1 - hopfRadialProfile w η =
      (Real.cos η) ^ 2 / ((Real.cos η) ^ 2 + (Real.sin η) ^ (2 * w)) := by
    unfold hopfRadialProfile
    field_simp [hD_ne]
    ring
  have h_sqrt_1u : Real.sqrt (1 - hopfRadialProfile w η) =
      Real.cos η / Real.sqrt ((Real.cos η) ^ 2 + (Real.sin η) ^ (2 * w)) := by
    rw [h_one_sub_u, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hcos]
  have h_sqrt_u : Real.sqrt (hopfRadialProfile w η) =
      (Real.sin η) ^ w / Real.sqrt ((Real.cos η) ^ 2 + (Real.sin η) ^ (2 * w)) := by
    unfold hopfRadialProfile
    have hpow : (Real.sin η) ^ (2 * w) = ((Real.sin η) ^ w) ^ 2 := by ring
    rw [hpow, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (pow_nonneg hsin w)]
  rw [hF_norm]
  dsimp only [windingEndoRaw, toroidalSpinorS3]
  rw [complexPowReIm_polar, h_sqrt_1u, h_sqrt_u]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- Théorème 2 (Identification exacte du vecteur de Hopf `n_w(Z(η, φ₁, φ₂)) ∈ S²`) :
    La projection de Hopf normalisée `hopfVectorNormalized (windingEndoRaw w (toroidalSpinorS3 η φ₁ φ₂))`
    s'exprime uniquement en fonction de `u_w(η) = hopfRadialProfile w η` et de la phase relative
    `w φ₂ - φ₁`, identifiant la 3e composante `n₃` à `1 - 2 u_w(η)`. -/
theorem hopfVectorNormalized_toroidal_eq_profile (w : ℕ) (η φ₁ φ₂ : ℝ) :
    let n := hopfVectorNormalized (windingEndoRaw w (toroidalSpinorS3 η φ₁ φ₂))
    let u := hopfRadialProfile w η
    n.2.2 = 1 - 2 * u := by
  dsimp only [hopfVectorNormalized, hopfVectorRaw, windingEndoRaw,
    toroidalSpinorS3, WeylSpinor.normSq, hopfRadialProfile]
  rw [complexPowReIm_polar]
  have hD_pos : 0 < (Real.cos η) ^ 2 + (Real.sin η) ^ (2 * w) :=
    hopfRadialProfile_denom_pos w η
  have hD_ne : (Real.cos η) ^ 2 + (Real.sin η) ^ (2 * w) ≠ 0 := hD_pos.ne'
  have h_num :
      ((Real.cos η * Real.cos φ₁) ^ 2 + (Real.cos η * Real.sin φ₁) ^ 2) -
      (((Real.sin η) ^ w * Real.cos ((w : ℝ) * φ₂)) ^ 2 +
       ((Real.sin η) ^ w * Real.sin ((w : ℝ) * φ₂)) ^ 2) =
      (Real.cos η) ^ 2 - (Real.sin η) ^ (2 * w) := by
    calc ((Real.cos η * Real.cos φ₁) ^ 2 + (Real.cos η * Real.sin φ₁) ^ 2) -
         (((Real.sin η) ^ w * Real.cos ((w : ℝ) * φ₂)) ^ 2 +
          ((Real.sin η) ^ w * Real.sin ((w : ℝ) * φ₂)) ^ 2)
        = Real.cos η ^ 2 * (Real.cos φ₁ ^ 2 + Real.sin φ₁ ^ 2) -
          ((Real.sin η) ^ w) ^ 2 * (Real.cos ((w : ℝ) * φ₂) ^ 2 + Real.sin ((w : ℝ) * φ₂) ^ 2) := by
            ring
      _ = Real.cos η ^ 2 * 1 - ((Real.sin η) ^ w) ^ 2 * 1 := by
            rw [Real.cos_sq_add_sin_sq φ₁, Real.cos_sq_add_sin_sq ((w : ℝ) * φ₂)]
      _ = (Real.cos η) ^ 2 - (Real.sin η) ^ (2 * w) := by ring
  have h_den :
      (Real.cos η * Real.cos φ₁) ^ 2 + (Real.cos η * Real.sin φ₁) ^ 2 +
      ((Real.sin η) ^ w * Real.cos ((w : ℝ) * φ₂)) ^ 2 +
      ((Real.sin η) ^ w * Real.sin ((w : ℝ) * φ₂)) ^ 2 =
      (Real.cos η) ^ 2 + (Real.sin η) ^ (2 * w) := by
    calc (Real.cos η * Real.cos φ₁) ^ 2 + (Real.cos η * Real.sin φ₁) ^ 2 +
         ((Real.sin η) ^ w * Real.cos ((w : ℝ) * φ₂)) ^ 2 +
         ((Real.sin η) ^ w * Real.sin ((w : ℝ) * φ₂)) ^ 2
        = Real.cos η ^ 2 * (Real.cos φ₁ ^ 2 + Real.sin φ₁ ^ 2) +
          ((Real.sin η) ^ w) ^ 2 * (Real.cos ((w : ℝ) * φ₂) ^ 2 + Real.sin ((w : ℝ) * φ₂) ^ 2) := by
            ring
      _ = Real.cos η ^ 2 * 1 + ((Real.sin η) ^ w) ^ 2 * 1 := by
            rw [Real.cos_sq_add_sin_sq φ₁, Real.cos_sq_add_sin_sq ((w : ℝ) * φ₂)]
      _ = (Real.cos η) ^ 2 + (Real.sin η) ^ (2 * w) := by ring
  rw [h_num, h_den]
  field_simp [hD_ne]
  ring

#print axioms toroidalSpinorS3_on_S3
#print axioms windingEndoRaw_toroidal_normSq
#print axioms windingEndoRaw_normalized_eq_whitehead_ansatz
#print axioms hopfVectorNormalized_toroidal_eq_profile

end MCDS.HopfParametrizationBridge

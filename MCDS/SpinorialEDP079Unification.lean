import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

namespace MCDS.SpinorialEDP079Unification

/-- Spineur de Weyl à deux composantes complexes représenté par ses 4 composantes réelles
    `ψ = (x₁ + i y₁, x₂ + i y₂) ∈ ℂ² ≅ ℝ⁴` -/
structure WeylSpinor where
  x₁ : ℝ
  y₁ : ℝ
  x₂ : ℝ
  y₂ : ℝ

/-- Norme euclidienne au carré `ψ† ψ = |ψ₁|² + |ψ₂|²` -/
def WeylSpinor.normSq (ψ : WeylSpinor) : ℝ :=
  ψ.x₁ ^ 2 + ψ.y₁ ^ 2 + ψ.x₂ ^ 2 + ψ.y₂ ^ 2

/-- Projection de Hopf non normalisée `H(ψ) = (2 Re(ψ₁* ψ₂), 2 Im(ψ₁* ψ₂), |ψ₁|² - |ψ₂|²)` -/
def hopfVectorRaw (ψ : WeylSpinor) : ℝ × ℝ × ℝ :=
  ( 2 * (ψ.x₁ * ψ.x₂ + ψ.y₁ * ψ.y₂),
    2 * (ψ.x₁ * ψ.y₂ - ψ.y₁ * ψ.x₂),
    (ψ.x₁ ^ 2 + ψ.y₁ ^ 2) - (ψ.x₂ ^ 2 + ψ.y₂ ^ 2) )

/-- Projection de Hopf normalisée `n(ψ) = H(ψ) / (ψ† ψ) ∈ S²` -/
noncomputable def hopfVectorNormalized (ψ : WeylSpinor) : ℝ × ℝ × ℝ :=
  let N := ψ.normSq
  let H := hopfVectorRaw ψ
  (H.1 / N, H.2.1 / N, H.2.2 / N)

/-- Théorème 1 (Identité fondamentale de la fibration de Hopf : `‖H(ψ)‖² = (ψ† ψ)²`,
    donc `n(ψ) ∈ S²` dès que `ψ ≠ 0`) -/
theorem hopf_sphere_constraint (ψ : WeylSpinor) (hψ : ψ.normSq ≠ 0) :
    let n := hopfVectorNormalized ψ
    n.1 ^ 2 + n.2.1 ^ 2 + n.2.2 ^ 2 = 1 := by
  dsimp only [hopfVectorNormalized, hopfVectorRaw, WeylSpinor.normSq]
  have h_id :
      (2 * (ψ.x₁ * ψ.x₂ + ψ.y₁ * ψ.y₂)) ^ 2 +
      (2 * (ψ.x₁ * ψ.y₂ - ψ.y₁ * ψ.x₂)) ^ 2 +
      ((ψ.x₁ ^ 2 + ψ.y₁ ^ 2) - (ψ.x₂ ^ 2 + ψ.y₂ ^ 2)) ^ 2 =
      (ψ.x₁ ^ 2 + ψ.y₁ ^ 2 + ψ.x₂ ^ 2 + ψ.y₂ ^ 2) ^ 2 := by
    ring
  have hN2 : (ψ.x₁ ^ 2 + ψ.y₁ ^ 2 + ψ.x₂ ^ 2 + ψ.y₂ ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hψ
  calc (2 * (ψ.x₁ * ψ.x₂ + ψ.y₁ * ψ.y₂) / (ψ.x₁ ^ 2 + ψ.y₁ ^ 2 + ψ.x₂ ^ 2 + ψ.y₂ ^ 2)) ^ 2 +
       (2 * (ψ.x₁ * ψ.y₂ - ψ.y₁ * ψ.x₂) / (ψ.x₁ ^ 2 + ψ.y₁ ^ 2 + ψ.x₂ ^ 2 + ψ.y₂ ^ 2)) ^ 2 +
       (((ψ.x₁ ^ 2 + ψ.y₁ ^ 2) - (ψ.x₂ ^ 2 + ψ.y₂ ^ 2)) /
         (ψ.x₁ ^ 2 + ψ.y₁ ^ 2 + ψ.x₂ ^ 2 + ψ.y₂ ^ 2)) ^ 2
      = (2 * (ψ.x₁ * ψ.x₂ + ψ.y₁ * ψ.y₂)) ^ 2 / (ψ.x₁ ^ 2 + ψ.y₁ ^ 2 + ψ.x₂ ^ 2 + ψ.y₂ ^ 2) ^ 2 +
        (2 * (ψ.x₁ * ψ.y₂ - ψ.y₁ * ψ.x₂)) ^ 2 / (ψ.x₁ ^ 2 + ψ.y₁ ^ 2 + ψ.x₂ ^ 2 + ψ.y₂ ^ 2) ^ 2 +
        ((ψ.x₁ ^ 2 + ψ.y₁ ^ 2) - (ψ.x₂ ^ 2 + ψ.y₂ ^ 2)) ^ 2 /
        (ψ.x₁ ^ 2 + ψ.y₁ ^ 2 + ψ.x₂ ^ 2 + ψ.y₂ ^ 2) ^ 2 := by
          simp only [div_pow]
    _ = ((2 * (ψ.x₁ * ψ.x₂ + ψ.y₁ * ψ.y₂)) ^ 2 +
         (2 * (ψ.x₁ * ψ.y₂ - ψ.y₁ * ψ.x₂)) ^ 2 +
         ((ψ.x₁ ^ 2 + ψ.y₁ ^ 2) - (ψ.x₂ ^ 2 + ψ.y₂ ^ 2)) ^ 2) /
        (ψ.x₁ ^ 2 + ψ.y₁ ^ 2 + ψ.x₂ ^ 2 + ψ.y₂ ^ 2) ^ 2 := by
          simp only [add_div]
    _ = (ψ.x₁ ^ 2 + ψ.y₁ ^ 2 + ψ.x₂ ^ 2 + ψ.y₂ ^ 2) ^ 2 /
        (ψ.x₁ ^ 2 + ψ.y₁ ^ 2 + ψ.x₂ ^ 2 + ψ.y₂ ^ 2) ^ 2 := by rw [h_id]
    _ = 1 := div_self hN2

/-- Action de la dynamique dissipative adaptée `J_D` sur un spineur :
    multiplication complexe `ψ ↦ z • ψ` où `z = c + i s ∈ ℂ` -/
def evolveSpinorAdapted (c s : ℝ) (ψ : WeylSpinor) : WeylSpinor :=
  { x₁ := c * ψ.x₁ - s * ψ.y₁
    y₁ := s * ψ.x₁ + c * ψ.y₁
    x₂ := c * ψ.x₂ - s * ψ.y₂
    y₂ := s * ψ.x₂ + c * ψ.y₂ }

/-- Théorème 2 (Invariance exacte du vecteur de Hopf `n(ψ) ∈ S²` sous évolution dissipative
    adaptée à `J_D`) :
    Tant que l'amplitude dissipative reste non nulle (`c² + s² ≠ 0`),
    la projection de Hopf est un **invariant exact du flot**. -/
theorem hopf_vector_invariant_under_dissipative_flow
    (c s : ℝ) (hcs : c ^ 2 + s ^ 2 ≠ 0) (ψ : WeylSpinor) (_hψ : ψ.normSq ≠ 0) :
    hopfVectorNormalized (evolveSpinorAdapted c s ψ) = hopfVectorNormalized ψ := by
  dsimp only [hopfVectorNormalized, hopfVectorRaw, evolveSpinorAdapted, WeylSpinor.normSq]
  have h_norm :
      (c * ψ.x₁ - s * ψ.y₁) ^ 2 + (s * ψ.x₁ + c * ψ.y₁) ^ 2 +
      (c * ψ.x₂ - s * ψ.y₂) ^ 2 + (s * ψ.x₂ + c * ψ.y₂) ^ 2 =
      (c ^ 2 + s ^ 2) * (ψ.x₁ ^ 2 + ψ.y₁ ^ 2 + ψ.x₂ ^ 2 + ψ.y₂ ^ 2) := by
    ring
  have h_h1 :
      2 * ((c * ψ.x₁ - s * ψ.y₁) * (c * ψ.x₂ - s * ψ.y₂) +
           (s * ψ.x₁ + c * ψ.y₁) * (s * ψ.x₂ + c * ψ.y₂)) =
      (c ^ 2 + s ^ 2) * (2 * (ψ.x₁ * ψ.x₂ + ψ.y₁ * ψ.y₂)) := by
    ring
  have h_h2 :
      2 * ((c * ψ.x₁ - s * ψ.y₁) * (s * ψ.x₂ + c * ψ.y₂) -
           (s * ψ.x₁ + c * ψ.y₁) * (c * ψ.x₂ - s * ψ.y₂)) =
      (c ^ 2 + s ^ 2) * (2 * (ψ.x₁ * ψ.y₂ - ψ.y₁ * ψ.x₂)) := by
    ring
  have h_h3 :
      ((c * ψ.x₁ - s * ψ.y₁) ^ 2 + (s * ψ.x₁ + c * ψ.y₁) ^ 2) -
      ((c * ψ.x₂ - s * ψ.y₂) ^ 2 + (s * ψ.x₂ + c * ψ.y₂) ^ 2) =
      (c ^ 2 + s ^ 2) * ((ψ.x₁ ^ 2 + ψ.y₁ ^ 2) - (ψ.x₂ ^ 2 + ψ.y₂ ^ 2)) := by
    ring
  rw [h_norm, h_h1, h_h2, h_h3]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact mul_div_mul_left _ _ hcs
  · exact mul_div_mul_left _ _ hcs
  · exact mul_div_mul_left _ _ hcs

/-- Action gauche du groupe `SU(2)` sur un spineur de Weyl `ψ ↦ U ψ` -/
def actSU2 (u₀ u₁ u₂ u₃ : ℝ) (ψ : WeylSpinor) : WeylSpinor :=
  { x₁ := u₀ * ψ.x₁ - u₃ * ψ.y₁ - u₂ * ψ.x₂ - u₁ * ψ.y₂
    y₁ := u₀ * ψ.y₁ + u₃ * ψ.x₁ - u₂ * ψ.y₂ + u₁ * ψ.x₂
    x₂ := u₂ * ψ.x₁ - u₁ * ψ.y₁ + u₀ * ψ.x₂ + u₃ * ψ.y₂
    y₂ := u₂ * ψ.y₁ + u₁ * ψ.x₁ + u₀ * ψ.y₂ - u₃ * ψ.x₂ }

/-- Théorème 3 (Invariance `SU(2)` exacte de la norme spinorielle `ψ† ψ` et du potentiel
    quartique `(ψ† ψ)²` de l'EDP 079) -/
theorem su2_preserves_spinor_normSq
    (u₀ u₁ u₂ u₃ : ℝ) (hSU2 : u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 = 1) (ψ : WeylSpinor) :
    (actSU2 u₀ u₁ u₂ u₃ ψ).normSq = ψ.normSq := by
  dsimp only [actSU2, WeylSpinor.normSq]
  calc (u₀ * ψ.x₁ - u₃ * ψ.y₁ - u₂ * ψ.x₂ - u₁ * ψ.y₂) ^ 2 +
       (u₀ * ψ.y₁ + u₃ * ψ.x₁ - u₂ * ψ.y₂ + u₁ * ψ.x₂) ^ 2 +
       (u₂ * ψ.x₁ - u₁ * ψ.y₁ + u₀ * ψ.x₂ + u₃ * ψ.y₂) ^ 2 +
       (u₂ * ψ.y₁ + u₁ * ψ.x₁ + u₀ * ψ.y₂ - u₃ * ψ.x₂) ^ 2
      = (u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2) *
        (ψ.x₁ ^ 2 + ψ.y₁ ^ 2 + ψ.x₂ ^ 2 + ψ.y₂ ^ 2) := by ring
    _ = 1 * (ψ.x₁ ^ 2 + ψ.y₁ ^ 2 + ψ.x₂ ^ 2 + ψ.y₂ ^ 2) := by rw [hSU2]
    _ = ψ.x₁ ^ 2 + ψ.y₁ ^ 2 + ψ.x₂ ^ 2 + ψ.y₂ ^ 2 := one_mul _

/-- Théorème 4 (Commutation entre l'action interne `SU(2)` et l'évolution dissipative `J_D`) -/
theorem su2_commutes_with_dissipative_flow
    (u₀ u₁ u₂ u₃ c s : ℝ) (ψ : WeylSpinor) :
    actSU2 u₀ u₁ u₂ u₃ (evolveSpinorAdapted c s ψ) =
      evolveSpinorAdapted c s (actSU2 u₀ u₁ u₂ u₃ ψ) := by
  dsimp only [actSU2, evolveSpinorAdapted]
  simp only [WeylSpinor.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

#print axioms hopf_sphere_constraint
#print axioms hopf_vector_invariant_under_dissipative_flow
#print axioms su2_preserves_spinor_normSq
#print axioms su2_commutes_with_dissipative_flow

end MCDS.SpinorialEDP079Unification

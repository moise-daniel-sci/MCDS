module

public import Mathlib

@[expose] public section

open Matrix
open scoped BigOperators

namespace EDP079

/-! # Extension 3D+1 covariante de l'EDP 079 (première brique)

Ce module formalise en signature `(+, -, -, -)` :
1. Le tenseur métrique de Minkowski 4D `η = diag(1, -1, -1, -1)` et le produit
   scalaire lorentzien `⟨v, w⟩_η = v₀ w₀ - v₁ w₁ - v₂ w₂ - v₃ w₃`.
2. L'invariance de Lorentz exacte du symbole principal hyperbolique-biharmonique
   `P(k) = -⟨k, k⟩_η + ℓ_UV² ⟨k, k⟩_η²` sous toute transformation de Lorentz `Λ`.
3. La transparence radiative du vide actif (Quatrième Loi 3D+1) : sur la couche
   de masse libre `⟨k, k⟩_η = 0`, le symbole dissipatif covariant
   `τ_rel ⟨u_flow, k⟩_η ⟨k, k⟩_η` (et le symbole principal `P(k)`) s'annule
   identiquement.
4. L'annulation stricte de la traînée sur tout état uniforme (`k = 0`) et la
   positivité du travail de cisaillement hors couche de masse.
-/

/-- Tenseur métrique de Minkowski 4D `η = diag(1, -1, -1, -1)`. -/
def minkowskiMetric : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, -1, -1, -1]

/-- Produit scalaire lorentzien `⟨v, w⟩_η = v₀ w₀ - v₁ w₁ - v₂ w₂ - v₃ w₃`. -/
def lorentzDot (v w : Fin 4 → ℝ) : ℝ :=
  v 0 * w 0 - v 1 * w 1 - v 2 * w 2 - v 3 * w 3

theorem lorentzDot_comm (v w : Fin 4 → ℝ) :
    lorentzDot v w = lorentzDot w v := by
  unfold lorentzDot
  ring

theorem lorentzDot_zero_left (w : Fin 4 → ℝ) :
    lorentzDot 0 w = 0 := by
  unfold lorentzDot
  simp

theorem lorentzDot_zero_right (v : Fin 4 → ℝ) :
    lorentzDot v 0 = 0 := by
  unfold lorentzDot
  simp

theorem lorentzDot_eq_dotProduct_minkowskiMetric (v w : Fin 4 → ℝ) :
    lorentzDot v w = dotProduct v (minkowskiMetric.mulVec w) := by
  unfold lorentzDot minkowskiMetric
  have h0 : (![1, -1, -1, -1] : Fin 4 → ℝ) 0 = 1 := rfl
  have h1 : (![1, -1, -1, -1] : Fin 4 → ℝ) 1 = -1 := rfl
  have h2 : (![1, -1, -1, -1] : Fin 4 → ℝ) 2 = -1 := rfl
  have h3 : (![1, -1, -1, -1] : Fin 4 → ℝ) 3 = -1 := rfl
  simp only [dotProduct, Fin.sum_univ_four, Matrix.mulVec_diagonal, Fin.isValue,
    h0, h1, h2, h3]
  ring

/-- Une matrice `Λ ∈ M₄(ℝ)` est une transformation orthogonale de Lorentz si
`Λᵀ η Λ = η`. -/
def IsLorentzTransform (Λ : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  Λᵀ * minkowskiMetric * Λ = minkowskiMetric

theorem lorentzDot_map_eq_of_isLorentzTransform
    {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsLorentzTransform Λ)
    (v w : Fin 4 → ℝ) :
    lorentzDot (Λ.mulVec v) (Λ.mulVec w) = lorentzDot v w := by
  rw [lorentzDot_eq_dotProduct_minkowskiMetric, lorentzDot_eq_dotProduct_minkowskiMetric]
  calc
    dotProduct (Λ.mulVec v) (minkowskiMetric.mulVec (Λ.mulVec w))
        = dotProduct (v ᵥ* Λᵀ) (minkowskiMetric.mulVec (Λ.mulVec w)) := by
          rw [Matrix.vecMul_transpose]
    _ = dotProduct v (Λᵀ.mulVec (minkowskiMetric.mulVec (Λ.mulVec w))) := by
          rw [← Matrix.dotProduct_mulVec]
    _ = dotProduct v ((Λᵀ * minkowskiMetric * Λ).mulVec w) := by
          simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    _ = dotProduct v (minkowskiMetric.mulVec w) := by
          rw [hΛ]

theorem lorentzNormSq_invariant_of_isLorentzTransform
    {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsLorentzTransform Λ)
    (k : Fin 4 → ℝ) :
    lorentzDot (Λ.mulVec k) (Λ.mulVec k) = lorentzDot k k :=
  lorentzDot_map_eq_of_isLorentzTransform hΛ k k

/-- Symbole principal hyperbolique-biharmonique covariant :
`P(k) = -⟨k, k⟩_η + ℓ_UV² ⟨k, k⟩_η²`. -/
def covariantPrincipalSymbol (ℓ_UV : ℝ) (k : Fin 4 → ℝ) : ℝ :=
  -(lorentzDot k k) + ℓ_UV ^ 2 * (lorentzDot k k) ^ 2

/-- Invariance de Lorentz exacte du symbole principal hyperbolique-biharmonique
sous toute transformation orthogonale de Lorentz `Λ`. -/
theorem covariantPrincipalSymbol_lorentz_invariant
    (ℓ_UV : ℝ) {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsLorentzTransform Λ)
    (k : Fin 4 → ℝ) :
    covariantPrincipalSymbol ℓ_UV (Λ.mulVec k) = covariantPrincipalSymbol ℓ_UV k := by
  unfold covariantPrincipalSymbol
  rw [lorentzNormSq_invariant_of_isLorentzTransform hΛ k]

/-- Invariance directe sous toute application préservant `⟨k, k⟩_η`. -/
theorem covariantPrincipalSymbol_invariant_of_normSq_eq
    (ℓ_UV : ℝ) {k k' : Fin 4 → ℝ} (hk : lorentzDot k' k' = lorentzDot k k) :
    covariantPrincipalSymbol ℓ_UV k' = covariantPrincipalSymbol ℓ_UV k := by
  unfold covariantPrincipalSymbol
  rw [hk]

/-- Symbole dissipatif covariant de l'EDP 079 :
`D(k) = τ_rel ⟨u_flow, k⟩_η ⟨k, k⟩_η`. -/
def covariantDissipativeSymbol (τ_rel : ℝ) (u_flow k : Fin 4 → ℝ) : ℝ :=
  τ_rel * lorentzDot u_flow k * lorentzDot k k

/-- **Quatrième Loi 3D+1 (Transparence radiative du vide actif)** :
pour toute onde sur la couche de masse libre `⟨k, k⟩_η = 0`, le symbole
dissipatif covariant et le symbole principal s'annulent identiquement
(zéro dispersion ni atténuation des photons). -/
theorem active_vacuum_radiative_transparency
    (ℓ_UV τ_rel : ℝ) (u_flow k : Fin 4 → ℝ) (hk : lorentzDot k k = 0) :
    covariantDissipativeSymbol τ_rel u_flow k = 0 ∧
      covariantPrincipalSymbol ℓ_UV k = 0 := by
  unfold covariantDissipativeSymbol covariantPrincipalSymbol
  rw [hk]
  exact ⟨by ring, by ring⟩

/-- Annulation stricte de la traînée et du symbole principal sur tout état
uniforme (`k = 0`). -/
theorem uniform_state_zero_drag
    (ℓ_UV τ_rel : ℝ) (u_flow : Fin 4 → ℝ) :
    covariantDissipativeSymbol τ_rel u_flow 0 = 0 ∧
      covariantPrincipalSymbol ℓ_UV 0 = 0 := by
  apply active_vacuum_radiative_transparency
  exact lorentzDot_zero_left 0

/-- Travail de cisaillement covariant associé au flux `u_flow` :
`W_shear(k) = ⟨u_flow, k⟩_η · D(k) = τ_rel ⟨u_flow, k⟩_η² ⟨k, k⟩_η`. -/
def covariantShearWork (τ_rel : ℝ) (u_flow k : Fin 4 → ℝ) : ℝ :=
  lorentzDot u_flow k * covariantDissipativeSymbol τ_rel u_flow k

theorem covariantShearWork_eq
    (τ_rel : ℝ) (u_flow k : Fin 4 → ℝ) :
    covariantShearWork τ_rel u_flow k =
      τ_rel * (lorentzDot u_flow k) ^ 2 * lorentzDot k k := by
  unfold covariantShearWork covariantDissipativeSymbol
  ring

theorem covariantShearWork_zero_uniform
    (τ_rel : ℝ) (u_flow : Fin 4 → ℝ) :
    covariantShearWork τ_rel u_flow 0 = 0 := by
  rw [covariantShearWork_eq, lorentzDot_zero_right]
  ring

/-- Positivité stricte du travail de cisaillement dans le secteur timelike
hors couche de masse (`⟨k, k⟩_η > 0`, `⟨u_flow, k⟩_η ≠ 0`, `τ_rel > 0`). -/
theorem covariantShearWork_pos_timelike
    {τ_rel : ℝ} (hτ : 0 < τ_rel) (u_flow k : Fin 4 → ℝ)
    (hu : lorentzDot u_flow k ≠ 0) (hk : 0 < lorentzDot k k) :
    0 < covariantShearWork τ_rel u_flow k := by
  rw [covariantShearWork_eq]
  have hu2 : 0 < (lorentzDot u_flow k) ^ 2 := sq_pos_of_ne_zero hu
  positivity

/-- Positivité de l'intensité dissipative quadratique `τ_rel ⟨u_flow, k⟩_η² ⟨k, k⟩_η²`
pour tout quadri-vecteur `k` hors couche de masse (`⟨k, k⟩_η ≠ 0`, `⟨u_flow, k⟩_η ≠ 0`). -/
theorem covariantDissipativeIntensity_pos_off_shell
    {τ_rel : ℝ} (hτ : 0 < τ_rel) (u_flow k : Fin 4 → ℝ)
    (hu : lorentzDot u_flow k ≠ 0) (hk : lorentzDot k k ≠ 0) :
    0 < τ_rel * (lorentzDot u_flow k) ^ 2 * (lorentzDot k k) ^ 2 := by
  have hu2 : 0 < (lorentzDot u_flow k) ^ 2 := sq_pos_of_ne_zero hu
  have hk2 : 0 < (lorentzDot k k) ^ 2 := sq_pos_of_ne_zero hk
  positivity

#print axioms minkowskiMetric
#print axioms lorentzDot_eq_dotProduct_minkowskiMetric
#print axioms covariantPrincipalSymbol_lorentz_invariant
#print axioms active_vacuum_radiative_transparency
#print axioms uniform_state_zero_drag
#print axioms covariantShearWork_pos_timelike
#print axioms covariantDissipativeIntensity_pos_off_shell

end EDP079

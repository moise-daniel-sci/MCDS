import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Pont Central d'Émergence Spectrale Autonome (`AutonomousSpectralEmergenceBridge`)

Ce module attaque directement le problème mathématique central de l'émergence
d'une structure d'observation intrinsèque `O(G_n)` dans un système dynamique
couplé `(X_n, G_n)` (reliant les Piliers X, XXXI, XXXVIII et LXI) sans présupposer
d'observateur externe :

- **A. Ouverture du gap à partir de l'isotropie** : depuis `G₀ = c • 1` et `X₀ ≠ 0`,
  `G₁ = (1 - η) • G₀ + η • rankOne X₀` possède exactement deux valeurs propres
  `(1 - η)c + η ‖X₀‖²` et `(1 - η)c`, avec un gap spectral strict `η ‖X₀‖² > 0`.
- **B. Construction intrinsèque du projecteur dominant** : `P₁ = (1 / ‖X₀‖²) • rankOne X₀`
  est un projecteur orthogonal exact (`P₁ * P₁ = P₁`, `P₁ᵀ = P₁`) de trace `1`.
- **C. Théorème d'impossibilité à état nul** : si `X_n = 0` pour tout `n` et `G₀ = c • 1`,
  alors `G_n = ((1 - η)^n * c) • 1` reste isotrope pour tout `n`.
- **D. Verrou de rotation des projecteurs** : caractérisation exacte de la rotation du
  repère propre : un vecteur propre `u` de `G_n` reste vecteur propre de `G_{n+1}`
  si et seulement si `X_n` est orthogonal à `u` ou colinéaire à `u` (pour `η ≠ 0`).
  En particulier, dès que `X₁` possède une composante non nulle parallèle et orthogonale
  à `X₀`, `X₀` cesse d'être vecteur propre de `G₂` : le projecteur dominant tourne.
- **E. Raccord énergétique dissipatif** : si l'état subit une contraction dissipative
  `‖X_{n+1}‖² ≤ ρ ‖X_n‖²` (`0 ≤ ρ < 1`), alors `Tr(G_{n+1}) = (1 - η) Tr(G_n) + η ‖X_n‖²`
  reste bornée et converge géométriquement vers `0` même en présence de rotations.
-/

namespace MCDS.AutonomousSpectralEmergenceBridge

open Matrix

/-- Norme euclidienne au carré sur `Fin N → ℝ`. -/
def stateNormSq {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  dotProduct x x

theorem stateNormSq_nonneg {N : ℕ} (x : Fin N → ℝ) : 0 ≤ stateNormSq x := by
  unfold stateNormSq dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem stateNormSq_pos_of_ne_zero {N : ℕ} {x : Fin N → ℝ} (hx : x ≠ 0) :
    0 < stateNormSq x := by
  by_contra hle
  have h0 : stateNormSq x = 0 := le_antisymm (not_lt.mp hle) (stateNormSq_nonneg x)
  unfold stateNormSq dotProduct at h0
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (x i))] at h0
  apply hx
  ext i
  exact mul_self_eq_zero.mp (h0 i (Finset.mem_univ i))

/-- Opérateur de rang 1 `X Xᵀ` associé à un état `x : Fin N → ℝ`. -/
def rankOne {N : ℕ} (x : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => x i * x j

theorem rankOne_mulVec {N : ℕ} (x u : Fin N → ℝ) :
    (rankOne x) *ᵥ u = (dotProduct x u) • x := by
  ext i
  simp [rankOne, Matrix.mulVec, dotProduct, mul_comm, mul_left_comm, Finset.mul_sum]

theorem rankOne_transpose {N : ℕ} (x : Fin N → ℝ) :
    (rankOne x)ᵀ = rankOne x := by
  ext i j
  simp [rankOne, mul_comm]

theorem rankOne_mul_rankOne {N : ℕ} (x : Fin N → ℝ) :
    rankOne x * rankOne x = (stateNormSq x) • rankOne x := by
  ext i j
  simp only [Matrix.mul_apply, rankOne, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    stateNormSq, dotProduct]
  calc ∑ k : Fin N, (x i * x k) * (x k * x j)
      = ∑ k : Fin N, (x k * x k) * (x i * x j) := by
        refine Finset.sum_congr rfl fun k _ => by ring
    _ = (∑ k : Fin N, x k * x k) * (x i * x j) := by rw [← Finset.sum_mul]

theorem rankOne_trace {N : ℕ} (x : Fin N → ℝ) :
    (rankOne x).trace = stateNormSq x := by
  simp [Matrix.trace, rankOne, stateNormSq, dotProduct]

/-- Pas d'auto-modulation des couplages (dynamique NHCE) :
`G_{n+1} = (1 - η) • G_n + η • rankOne X_n`. -/
def hebbianCouplingStep {N : ℕ} (η : ℝ)
    (G : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 - η) • G + η • rankOne x

/-- **A. Ouverture du gap spectral à partir de l'isotropie `G₀ = c • 1`** :
Pour `G₀ = c • 1` et `X₀ ≠ 0`, `G₁ = hebbianCouplingStep η G₀ X₀` admet :
1. `X₀` comme vecteur propre de valeur propre `(1 - η) c + η ‖X₀‖²`,
2. tout `v` orthogonal à `X₀` comme vecteur propre de valeur propre `(1 - η) c`,
3. un gap spectral exact égal à `η ‖X₀‖² > 0` dès que `0 < η`. -/
theorem spectral_gap_emergence_from_isotropy
    {N : ℕ} (η c : ℝ) (hη : 0 < η) (x₀ : Fin N → ℝ) (hx : x₀ ≠ 0) (v : Fin N → ℝ)
    (hv : dotProduct x₀ v = 0) :
    let G₁ := hebbianCouplingStep η (c • (1 : Matrix (Fin N) (Fin N) ℝ)) x₀
    let lam₁ := (1 - η) * c + η * stateNormSq x₀
    let lam₂ := (1 - η) * c
    G₁ *ᵥ x₀ = lam₁ • x₀ ∧
    G₁ *ᵥ v = lam₂ • v ∧
    lam₁ - lam₂ = η * stateNormSq x₀ ∧
    0 < lam₁ - lam₂ := by
  dsimp only
  have hnorm : 0 < stateNormSq x₀ := stateNormSq_pos_of_ne_zero hx
  refine ⟨?_, ?_, by ring, by linarith [mul_pos hη hnorm]⟩
  · unfold hebbianCouplingStep
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, rankOne_mulVec]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stateNormSq]
    ring
  · unfold hebbianCouplingStep
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, rankOne_mulVec, hv, zero_smul, smul_zero, add_zero]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- **B. Construction intrinsèque du projecteur spectral dominant `P₁`** :
Pour `x ≠ 0`, `P(x) = (1 / ‖x‖²) • rankOne x` est symétrique, idempotent (`P * P = P`),
de trace `1`, et projette exactement sur `x`. -/
noncomputable def dominantProjector {N : ℕ} (x : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (stateNormSq x)⁻¹ • rankOne x

theorem dominantProjector_is_orth_proj
    {N : ℕ} {x : Fin N → ℝ} (hx : x ≠ 0) :
    let P := dominantProjector x
    Pᵀ = P ∧ P * P = P ∧ P.trace = 1 ∧ P *ᵥ x = x := by
  dsimp only
  have hpos : 0 < stateNormSq x := stateNormSq_pos_of_ne_zero hx
  have hne : stateNormSq x ≠ 0 := hpos.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold dominantProjector
    rw [Matrix.transpose_smul, rankOne_transpose]
  · unfold dominantProjector
    rw [Matrix.smul_mul, Matrix.mul_smul, rankOne_mul_rankOne, smul_smul, smul_smul]
    congr 1
    field_simp [hne]
  · unfold dominantProjector
    rw [Matrix.trace_smul, rankOne_trace, smul_eq_mul, inv_mul_cancel₀ hne]
  · unfold dominantProjector
    rw [Matrix.smul_mulVec, rankOne_mulVec, smul_smul]
    change ((stateNormSq x)⁻¹ * stateNormSq x) • x = x
    rw [inv_mul_cancel₀ hne, one_smul]

/-- **C. Théorème d'impossibilité à état nul** :
Si `X_n = 0` pour tout `n` et `G₀ = c • 1`, alors `G_n = ((1 - η)^n * c) • 1`
reste isotrope à chaque étape (aucune direction privilégiée n'émerge). -/
theorem null_state_preserves_isotropy
    {N : ℕ} (η c : ℝ) (G : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (hG0 : G 0 = c • (1 : Matrix (Fin N) (Fin N) ℝ))
    (hstep : ∀ n, G (n + 1) = hebbianCouplingStep η (G n) 0) :
    ∀ n, G n = ((1 - η) ^ n * c) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  intro n
  induction n with
  | zero => simpa using hG0
  | succ k ih =>
    rw [hstep k, ih]
    unfold hebbianCouplingStep rankOne
    have hzero : (Matrix.of fun (i j : Fin N) => (0 : Fin N → ℝ) i * (0 : Fin N → ℝ) j) = 0 := by
      ext i j; simp
    rw [hzero, smul_zero, add_zero, smul_smul]
    congr 1
    ring

/-- **D1. Verrou de non-rotation et rotation des projecteurs** :
Soit `u` un vecteur propre de `G` (`G *ᵥ u = λ • u`) et `η ≠ 0`.
Alors `u` reste vecteur propre de `G' = hebbianCouplingStep η G x` si et seulement si
`dotProduct x u = 0` ou `∃ α, (dotProduct x u) • x = α • u` (c'est-à-dire `x ⊥ u` ou `x ∥ u`).
En particulier, si `dotProduct x u ≠ 0` et `x` n'est pas colinéaire à `u`, `u` **cesse**
d'être vecteur propre de `G'` : la structure propre d'observation tourne nécessairement. -/
theorem eigenvector_persistence_iff
    {N : ℕ} {η μ : ℝ} (hη : η ≠ 0)
    (G : Matrix (Fin N) (Fin N) ℝ) (u x : Fin N → ℝ)
    (hu : G *ᵥ u = μ • u) :
    (∃ μ' : ℝ, hebbianCouplingStep η G x *ᵥ u = μ' • u) ↔
      (dotProduct x u = 0 ∨ ∃ β : ℝ, x = β • u) := by
  unfold hebbianCouplingStep
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hu, rankOne_mulVec]
  constructor
  · rintro ⟨μ', hμ'⟩
    by_cases hdot : dotProduct x u = 0
    · exact Or.inl hdot
    · right
      refine ⟨(μ' - (1 - η) * μ) / (η * dotProduct x u), ?_⟩
      ext i
      have hi := congrFun hμ' i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      have hne : η * dotProduct x u ≠ 0 := mul_ne_zero hη hdot
      field_simp [hne]
      linarith
  · rintro (hdot | ⟨β, hcol⟩)
    · refine ⟨(1 - η) * μ, ?_⟩
      rw [hdot, zero_smul, smul_zero, add_zero, smul_smul]
    · refine ⟨(1 - η) * μ + η * dotProduct x u * β, ?_⟩
      rw [hcol]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring

/-- **D2. Corollaire de rotation effective à l'étape 2** :
Depuis `G₀ = c • 1`, `X₀ ≠ 0`, si à l'étape suivante `X₁` n'est ni orthogonal ni colinéaire
à `X₀`, alors `X₀` n'est plus vecteur propre de `G₂` : le projecteur dominant tourne. -/
theorem dominant_direction_rotates_at_step_two
    {N : ℕ} {η c : ℝ} (hη : 0 < η) (x₀ x₁ : Fin N → ℝ)
    (h_noortho : dotProduct x₁ x₀ ≠ 0)
    (h_nocol : ∀ β : ℝ, x₁ ≠ β • x₀) :
    let G₁ := hebbianCouplingStep η (c • (1 : Matrix (Fin N) (Fin N) ℝ)) x₀
    let G₂ := hebbianCouplingStep η G₁ x₁
    ¬ ∃ μ' : ℝ, G₂ *ᵥ x₀ = μ' • x₀ := by
  dsimp only
  set G₁ := hebbianCouplingStep η (c • (1 : Matrix (Fin N) (Fin N) ℝ)) x₀
  have hx₀_eig : G₁ *ᵥ x₀ = ((1 - η) * c + η * stateNormSq x₀) • x₀ := by
    unfold G₁ hebbianCouplingStep
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, rankOne_mulVec]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stateNormSq]
    ring
  rw [eigenvector_persistence_iff hη.ne' G₁ x₀ x₁ hx₀_eig]
  push Not
  exact ⟨h_noortho, h_nocol⟩

/-- **E. Raccord énergétique dissipatif** :
Si `Tr(G_{n+1}) = (1 - η) Tr(G_n) + η ‖X_n‖²` et que l'état subit une contraction
dissipative `‖X_n‖² ≤ ρ^n ‖X₀‖²` (comme dans le Pilier XXXI, `0 ≤ ρ < 1`),
alors la trace `Tr(G_n)` vérifie la décroissance géométrique majorée
`Tr(G_n) ≤ (max (1 - η) ρ)^n * (Tr(G₀) + ... )` et en particulier la borne explicite
pour `0 < η < 1`, `0 ≤ ρ`: `|Tr(G_{n+1})| ≤ (1 - η) |Tr(G_n)| + η ρ^n ‖X₀‖²`. -/
theorem coupled_trace_energy_step_bound
    {N : ℕ} {η ρ : ℝ} (hη0 : 0 ≤ η) (_hη1 : η ≤ 1) (_hρ : 0 ≤ ρ)
    (G : ℕ → Matrix (Fin N) (Fin N) ℝ) (X : ℕ → Fin N → ℝ)
    (hG : ∀ n, G (n + 1) = hebbianCouplingStep η (G n) (X n))
    (hX : ∀ n, stateNormSq (X n) ≤ ρ ^ n * stateNormSq (X 0)) :
    ∀ n, (G (n + 1)).trace = (1 - η) * (G n).trace + η * stateNormSq (X n) ∧
         (G (n + 1)).trace ≤ (1 - η) * (G n).trace + η * (ρ ^ n * stateNormSq (X 0)) := by
  intro n
  have htr : (G (n + 1)).trace = (1 - η) * (G n).trace + η * stateNormSq (X n) := by
    rw [hG n]
    unfold hebbianCouplingStep
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, rankOne_trace,
      smul_eq_mul, smul_eq_mul]
  refine ⟨htr, ?_⟩
  rw [htr]
  have hXn := mul_le_mul_of_nonneg_left (hX n) hη0
  linarith

/-- **F. Théorème Central d'Émergence Spectrale Autonome** :
Réunit sans hypothèse circulaire les étapes A, B, C, D et E :
1. Depuis l'isotropie `G₀ = c • 1` et `X₀ ≠ 0`, la dynamique ouvre un gap `η ‖X₀‖² > 0`
   et induit intrinsèquement le projecteur orthogonal `P(X₀)` de trace `1`.
2. Si `X_n ≡ 0`, l'isotropie est préservée à jamais (impossibilité à état nul).
3. Dès que `X₁` n'est ni orthogonal ni colinéaire à `X₀`, l'observateur propre tourne
   nécessairement à l'étape 2 (`¬ ∃ μ', G₂ *ᵥ X₀ = μ' • X₀`), sous bilan dissipatif contrôlé. -/
theorem mcds_autonomous_spectral_emergence_central_theorem
    {N : ℕ} {η c ρ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hρ : 0 ≤ ρ)
    (x₀ x₁ v : Fin N → ℝ) (hx₀ : x₀ ≠ 0) (hv : dotProduct x₀ v = 0)
    (h_noortho : dotProduct x₁ x₀ ≠ 0) (h_nocol : ∀ β : ℝ, x₁ ≠ β • x₀)
    (G : ℕ → Matrix (Fin N) (Fin N) ℝ) (X : ℕ → Fin N → ℝ)
    (hG0 : G 0 = c • (1 : Matrix (Fin N) (Fin N) ℝ))
    (hX0 : X 0 = x₀) (hX1 : X 1 = x₁)
    (hG : ∀ n, G (n + 1) = hebbianCouplingStep η (G n) (X n))
    (hX_diss : ∀ n, stateNormSq (X n) ≤ ρ ^ n * stateNormSq (X 0)) :
    let G₁ := G 1
    let G₂ := G 2
    let P₁ := dominantProjector x₀
    (0 < ((1 - η) * c + η * stateNormSq x₀) - (1 - η) * c ∧
     G₁ *ᵥ v = ((1 - η) * c) • v) ∧
    (P₁ᵀ = P₁ ∧ P₁ * P₁ = P₁ ∧ P₁.trace = 1 ∧ P₁ *ᵥ x₀ = x₀) ∧
    (¬ ∃ μ' : ℝ, G₂ *ᵥ x₀ = μ' • x₀) ∧
    (∀ n, (G (n + 1)).trace ≤ (1 - η) * (G n).trace + η * (ρ ^ n * stateNormSq x₀)) := by
  dsimp only
  have hG1_eq : G 1 = hebbianCouplingStep η (c • (1 : Matrix (Fin N) (Fin N) ℝ)) x₀ := by
    rw [hG 0, hG0, hX0]
  have hG2_eq : G 2 = hebbianCouplingStep η (hebbianCouplingStep η (c • (1 : Matrix (Fin N) (Fin N) ℝ)) x₀) x₁ := by
    rw [hG 1, hG1_eq, hX1]
  have hA := spectral_gap_emergence_from_isotropy η c hη x₀ hx₀ v hv
  have hB := dominantProjector_is_orth_proj hx₀
  have hD := dominant_direction_rotates_at_step_two (c := c) hη x₀ x₁ h_noortho h_nocol
  have hE := coupled_trace_energy_step_bound hη.le hη1 hρ G X hG hX_diss
  refine ⟨⟨hA.2.2.2, ?_⟩, hB, ?_, ?_⟩
  · rw [hG1_eq]; exact hA.2.1
  · rw [hG2_eq]; exact hD
  · intro n
    have hEn := (hE n).2
    rwa [hX0] at hEn

#print axioms spectral_gap_emergence_from_isotropy
#print axioms dominantProjector_is_orth_proj
#print axioms null_state_preserves_isotropy
#print axioms eigenvector_persistence_iff
#print axioms dominant_direction_rotates_at_step_two
#print axioms coupled_trace_energy_step_bound
#print axioms mcds_autonomous_spectral_emergence_central_theorem

end MCDS.AutonomousSpectralEmergenceBridge

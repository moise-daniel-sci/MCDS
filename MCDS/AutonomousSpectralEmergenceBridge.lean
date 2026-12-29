import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import MCDS.CoupledModalGenerator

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

-- ============================================================================
-- G. RACCORD DIRECT AU GENERATEUR EFFECTIF DU PILIER XXXI (CoupledModalGenerator)
-- ============================================================================

section CoupledModalConnection

open MCDS.GenerativeReduction
open MCDS.CoupledModalGenerator

/-- Coïncidence exacte entre `stateNormSq` et `CoupledModalGenerator.totalEnergy`. -/
theorem stateNormSq_eq_totalEnergy {N : ℕ} (u : ModalState N) :
    stateNormSq u = totalEnergy u := by
  unfold stateNormSq dotProduct totalEnergy modalEnergy
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **G1. Positivité automatique de `⟨X₁, X₀⟩` sous la dynamique du Pilier XXXI** :
Si `X₀ ≠ 0` et `X₁ = stepAmplitudes (stateDependentPhi Ψ γ κ dt N) X₀`, alors
`0 < dotProduct X₁ X₀` (sans hypothèse externe). -/
theorem coupled_modal_inner_product_pos
    (Psi : PrimitiveSpinorWaveField) {gamma kappa dt : Real} (N : Nat)
    (hgamma : 0 < gamma) (hkappa : 0 < kappa) (hdt : 0 < dt)
    (X₀ : ModalState N) (hX₀ : X₀ ≠ 0) :
    let phi := stateDependentPhi Psi gamma kappa dt N
    let X₁ := stepAmplitudes phi X₀
    0 < dotProduct X₁ X₀ := by
  dsimp only
  have hne : ∃ k0 : Fin (N + 1), X₀ k0 ≠ 0 := by
    by_contra h
    push Not at h
    apply hX₀
    ext k
    exact h k
  obtain ⟨k0, hk0⟩ := hne
  unfold dotProduct stepAmplitudes
  refine Finset.sum_pos' (fun k _ => ?_) ⟨k0, Finset.mem_univ k0, ?_⟩
  · have hphi := (state_dependent_phi_contractive Psi gamma kappa dt N hgamma hkappa hdt X₀ k).1
    have hsq : 0 ≤ X₀ k * X₀ k := mul_self_nonneg (X₀ k)
    calc 0 ≤ stateDependentPhi Psi gamma kappa dt N X₀ k * (X₀ k * X₀ k) :=
          mul_nonneg hphi.le hsq
      _ = stateDependentPhi Psi gamma kappa dt N X₀ k * X₀ k * X₀ k := by ring
  · have hphi := (state_dependent_phi_contractive Psi gamma kappa dt N hgamma hkappa hdt X₀ k0).1
    have hsq : 0 < X₀ k0 * X₀ k0 := mul_self_pos.mpr hk0
    calc 0 < stateDependentPhi Psi gamma kappa dt N X₀ k0 * (X₀ k0 * X₀ k0) :=
          mul_pos hphi hsq
      _ = stateDependentPhi Psi gamma kappa dt N X₀ k0 * X₀ k0 * X₀ k0 := by ring

/-- **G2. Non-colinéarité automatique dès que deux modes actifs ont des taux distincts** :
Si `X₀ i ≠ 0`, `X₀ j ≠ 0` et `coupledModalRate Ψ γ κ N X₀ i ≠ coupledModalRate Ψ γ κ N X₀ j`,
alors `X₁ = stepAmplitudes (stateDependentPhi Ψ γ κ dt N) X₀` n'est pas colinéaire à `X₀`. -/
theorem coupled_modal_noncollinear_of_distinct_rates
    (Psi : PrimitiveSpinorWaveField) {gamma kappa dt : Real} (N : Nat)
    (hgamma : 0 < gamma) (hkappa : 0 < kappa) (hdt : 0 < dt)
    (X₀ : ModalState N) (i j : Fin (N + 1))
    (hi : X₀ i ≠ 0) (hj : X₀ j ≠ 0)
    (hrate : coupledModalRate Psi gamma kappa N X₀ i ≠ coupledModalRate Psi gamma kappa N X₀ j) :
    let phi := stateDependentPhi Psi gamma kappa dt N
    let X₁ := stepAmplitudes phi X₀
    ∀ β : ℝ, X₁ ≠ β • X₀ := by
  dsimp only
  intro β hcol
  have hi_eq := congrFun hcol i
  have hj_eq := congrFun hcol j
  simp only [stepAmplitudes, Pi.smul_apply, smul_eq_mul] at hi_eq hj_eq
  have hphi_i : stateDependentPhi Psi gamma kappa dt N X₀ i = β :=
    mul_right_cancel₀ hi hi_eq
  have hphi_j : stateDependentPhi Psi gamma kappa dt N X₀ j = β :=
    mul_right_cancel₀ hj hj_eq
  have hphi_eq : stateDependentPhi Psi gamma kappa dt N X₀ i =
      stateDependentPhi Psi gamma kappa dt N X₀ j := by
    rw [hphi_i, hphi_j]
  unfold stateDependentPhi at hphi_eq
  have hri : 0 < 1 + dt * coupledModalRate Psi gamma kappa N X₀ i := by
    have := coupled_modal_rate_pos Psi gamma kappa N hgamma hkappa X₀ i
    positivity
  have hrj : 0 < 1 + dt * coupledModalRate Psi gamma kappa N X₀ j := by
    have := coupled_modal_rate_pos Psi gamma kappa N hgamma hkappa X₀ j
    positivity
  have hsqrt_eq : Real.sqrt (1 + dt * coupledModalRate Psi gamma kappa N X₀ i) =
      Real.sqrt (1 + dt * coupledModalRate Psi gamma kappa N X₀ j) := by
    exact inv_inj.mp (by simpa [one_div] using hphi_eq)
  have hden_eq : 1 + dt * coupledModalRate Psi gamma kappa N X₀ i =
      1 + dt * coupledModalRate Psi gamma kappa N X₀ j := by
    have := congrArg (· ^ 2) hsqrt_eq
    rwa [Real.sq_sqrt hri.le, Real.sq_sqrt hrj.le] at this
  have h_rate_eq : coupledModalRate Psi gamma kappa N X₀ i =
      coupledModalRate Psi gamma kappa N X₀ j :=
    mul_left_cancel₀ hdt.ne' (by linarith)
  exact hrate h_rate_eq

/-- **G3. Impossibilité de rotation pour un état unimodal** :
Si `X₀` n'active qu'un seul mode `k₀` (`∀ k ≠ k₀, X₀ k = 0`), alors `X₁` est
colinéaire à `X₀`, donc `X₀` reste vecteur propre exact de `G₂` (aucune rotation). -/
theorem coupled_modal_unimodal_blocks_rotation
    (Psi : PrimitiveSpinorWaveField) {gamma kappa dt c η : Real} (N : Nat)
    (X₀ : ModalState N) (k₀ : Fin (N + 1))
    (h_uni : ∀ k : Fin (N + 1), k ≠ k₀ → X₀ k = 0) :
    let phi := stateDependentPhi Psi gamma kappa dt N
    let X₁ := stepAmplitudes phi X₀
    let G₁ := hebbianCouplingStep η (c • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) X₀
    let G₂ := hebbianCouplingStep η G₁ X₁
    X₁ = (phi X₀ k₀) • X₀ ∧
    ∃ μ' : ℝ, G₂ *ᵥ X₀ = μ' • X₀ := by
  dsimp only
  have hcol : stepAmplitudes (stateDependentPhi Psi gamma kappa dt N) X₀ =
      (stateDependentPhi Psi gamma kappa dt N X₀ k₀) • X₀ := by
    ext k
    simp only [stepAmplitudes, Pi.smul_apply, smul_eq_mul]
    by_cases hk : k = k₀
    · rw [hk]
    · rw [h_uni k hk, mul_zero, mul_zero]
  refine ⟨hcol, ?_⟩
  set G₁ := hebbianCouplingStep η (c • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) X₀
  have hG₁ : G₁ *ᵥ X₀ = ((1 - η) * c + η * stateNormSq X₀) • X₀ := by
    unfold G₁ hebbianCouplingStep
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, rankOne_mulVec]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stateNormSq]
    ring
  refine ⟨(1 - η) * ((1 - η) * c + η * stateNormSq X₀) +
      η * dotProduct (stepAmplitudes (stateDependentPhi Psi gamma kappa dt N) X₀) X₀ *
        stateDependentPhi Psi gamma kappa dt N X₀ k₀, ?_⟩
  unfold hebbianCouplingStep
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hG₁, rankOne_mulVec, hcol]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **G4. Théorème Central Raccordé au Pilier XXXI (Émergence Autonome sans Hypothèse Circulaire)** :
Sous la dynamique effective réelle de `CoupledModalGenerator` (`X n = amplitudeTraj phi X₀ n`),
pour tout champ `Psi`, `γ, κ, dt > 0`, `0 < η ≤ 1`, dès que `X₀` active deux modes
distincts `i, j` de taux `coupledModalRate` distincts (et pour tout `v ⊥ X₀`) :
1. `G₁` ouvre le gap spectral `η · totalEnergy X₀ > 0` avec projecteur intrinsèque `P₁`,
2. **Nécessité dynamique de rotation** : `X₁` vérifie automatiquement `⟨X₁, X₀⟩ > 0`
   et `X₁ ∉ ℝ X₀`, forçant `X₀` à cesser d'être vecteur propre de `G₂`,
3. **Contrôle énergétique dissipatif** : il existe `0 < ρ < 1` issu de
   `state_dependent_energy_geometric_rate` tel que `Tr(G_{n+1}) ≤ (1 - η) Tr(G_n) + η ρ^n totalEnergy X₀`. -/
theorem mcds_coupled_modal_autonomous_emergence_theorem
    (Psi : PrimitiveSpinorWaveField) {gamma kappa dt c η : Real} (N : Nat)
    (hgamma : 0 < gamma) (hkappa : 0 < kappa) (hdt : 0 < dt)
    (hη : 0 < η) (hη1 : η ≤ 1)
    (X₀ v : ModalState N) (hv : dotProduct X₀ v = 0)
    (i j : Fin (N + 1)) (hi : X₀ i ≠ 0) (hj : X₀ j ≠ 0)
    (hrate : coupledModalRate Psi gamma kappa N X₀ i ≠ coupledModalRate Psi gamma kappa N X₀ j)
    (G : ℕ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (hG0 : G 0 = c • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ))
    (hG : ∀ n, G (n + 1) = hebbianCouplingStep η (G n)
      (amplitudeTraj (stateDependentPhi Psi gamma kappa dt N) X₀ n)) :
    let X := amplitudeTraj (stateDependentPhi Psi gamma kappa dt N) X₀
    let P₁ := dominantProjector X₀
    (0 < ((1 - η) * c + η * totalEnergy X₀) - (1 - η) * c ∧
     G 1 *ᵥ v = ((1 - η) * c) • v) ∧
    (P₁ᵀ = P₁ ∧ P₁ * P₁ = P₁ ∧ P₁.trace = 1 ∧ P₁ *ᵥ X₀ = X₀) ∧
    (0 < dotProduct (X 1) X₀ ∧ ¬ ∃ μ' : ℝ, G 2 *ᵥ X₀ = μ' • X₀) ∧
    (∃ ρ : Real, 0 < ρ ∧ ρ < 1 ∧
      ∀ n, (G (n + 1)).trace ≤ (1 - η) * (G n).trace + η * (ρ ^ n * totalEnergy X₀)) := by
  dsimp only
  have hX₀ : X₀ ≠ 0 := fun h0 => hi (congrFun h0 i)
  have hdot : 0 < dotProduct (stepAmplitudes (stateDependentPhi Psi gamma kappa dt N) X₀) X₀ :=
    coupled_modal_inner_product_pos Psi N hgamma hkappa hdt X₀ hX₀
  have hnoncol : ∀ β : ℝ, stepAmplitudes (stateDependentPhi Psi gamma kappa dt N) X₀ ≠ β • X₀ :=
    coupled_modal_noncollinear_of_distinct_rates Psi N hgamma hkappa hdt X₀ i j hi hj hrate
  obtain ⟨ρ, hρ_pos, hρ_lt, hρ_bound⟩ :=
    state_dependent_energy_geometric_rate Psi gamma kappa dt N hgamma hkappa hdt X₀
  have h_diss : ∀ n, stateNormSq (amplitudeTraj (stateDependentPhi Psi gamma kappa dt N) X₀ n) ≤
      ρ ^ n * stateNormSq (amplitudeTraj (stateDependentPhi Psi gamma kappa dt N) X₀ 0) := by
    intro n
    rw [stateNormSq_eq_totalEnergy, stateNormSq_eq_totalEnergy]
    exact hρ_bound n
  have hmain := mcds_autonomous_spectral_emergence_central_theorem
    hη hη1 hρ_pos.le X₀ (stepAmplitudes (stateDependentPhi Psi gamma kappa dt N) X₀) v
    hX₀ hv hdot.ne' hnoncol G
    (amplitudeTraj (stateDependentPhi Psi gamma kappa dt N) X₀)
    hG0 rfl rfl hG h_diss
  refine ⟨?_, hmain.2.1, ⟨hdot, hmain.2.2.1⟩, ⟨ρ, hρ_pos, hρ_lt, ?_⟩⟩
  · rw [← stateNormSq_eq_totalEnergy X₀]
    exact hmain.1
  · intro n
    rw [← stateNormSq_eq_totalEnergy X₀]
    exact hmain.2.2.2 n

#print axioms coupled_modal_inner_product_pos
#print axioms coupled_modal_noncollinear_of_distinct_rates
#print axioms coupled_modal_unimodal_blocks_rotation
#print axioms mcds_coupled_modal_autonomous_emergence_theorem

-- ============================================================================
-- H. LOI QUANTITATIVE UNIVERSELLE DE REORGANISATION SPECTRALE DISSIPATIVE
-- ============================================================================

/-- Distance de Frobenius au carré entre deux matrices `N × N` :
`‖P - Q‖_F² = ∑ i j, (P i j - Q i j)²`. -/
def matrixFrobDistSq {N : ℕ} (P Q : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, (P i j - Q i j) ^ 2

theorem matrixFrobDistSq_nonneg {N : ℕ} (P Q : Matrix (Fin N) (Fin N) ℝ) :
    0 ≤ matrixFrobDistSq P Q := by
  unfold matrixFrobDistSq
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Identité géométrique exacte pour deux projecteurs de rang 1 (`x ≠ 0`, `y ≠ 0`) :
`‖P(y) - P(x)‖_F² = 2 - 2 · ⟨y, x⟩² / (‖y‖² · ‖x‖²)`. -/
theorem dominantProjector_frobDistSq_eq
    {N : ℕ} {x y : Fin N → ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    matrixFrobDistSq (dominantProjector y) (dominantProjector x) =
      2 - 2 * (dotProduct y x) ^ 2 / (stateNormSq y * stateNormSq x) := by
  have hx_pos : 0 < stateNormSq x := stateNormSq_pos_of_ne_zero hx
  have hy_pos : 0 < stateNormSq y := stateNormSq_pos_of_ne_zero hy
  have hx_ne : stateNormSq x ≠ 0 := hx_pos.ne'
  have hy_ne : stateNormSq y ≠ 0 := hy_pos.ne'
  unfold matrixFrobDistSq dominantProjector rankOne
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  have hexpand : ∀ i j : Fin N,
      ((stateNormSq y)⁻¹ * (y i * y j) - (stateNormSq x)⁻¹ * (x i * x j)) ^ 2 =
        (stateNormSq y)⁻¹ ^ 2 * ((y i * y i) * (y j * y j)) +
        (stateNormSq x)⁻¹ ^ 2 * ((x i * x i) * (x j * x j)) -
        2 * ((stateNormSq y)⁻¹ * (stateNormSq x)⁻¹) * ((y i * x i) * (y j * x j)) := by
    intro i j
    ring
  simp_rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hterm : ∀ (a b : Fin N → ℝ) (c : ℝ),
      (∑ i : Fin N, ∑ j : Fin N, c * ((a i * b i) * (a j * b j))) =
        c * (dotProduct a b * dotProduct a b) := by
    intro a b c
    simp_rw [← Finset.mul_sum]
    unfold dotProduct
    rw [← Finset.sum_mul]
  rw [hterm y y ((stateNormSq y)⁻¹ ^ 2),
      hterm x x ((stateNormSq x)⁻¹ ^ 2),
      hterm y x (2 * ((stateNormSq y)⁻¹ * (stateNormSq x)⁻¹))]
  change (stateNormSq y)⁻¹ ^ 2 * (stateNormSq y * stateNormSq y) +
      (stateNormSq x)⁻¹ ^ 2 * (stateNormSq x * stateNormSq x) -
      2 * ((stateNormSq y)⁻¹ * (stateNormSq x)⁻¹) * (dotProduct y x * dotProduct y x) =
    2 - 2 * dotProduct y x ^ 2 / (stateNormSq y * stateNormSq x)
  field_simp [hx_ne, hy_ne]
  ring

/-- **Loi Quantitative Universelle (forme sans paramètre libre)** :
Pour tout état `x ≠ 0` évoluant par contraction modale `y k = φ k * x k` avec
`0 ≤ φ k ≤ 1` et `y ≠ 0`, on a l'inégalité exacte universelle :
`‖x‖² · ‖P(y) - P(x)‖_F² ≤ 2 · (‖x‖² - ‖y‖²)`. -/
theorem universal_dissipative_reorganization_bound
    {N : ℕ} (x φ : Fin N → ℝ) (hx : x ≠ 0)
    (hφ0 : ∀ k, 0 ≤ φ k) (hφ1 : ∀ k, φ k ≤ 1)
    (hy : (fun k => φ k * x k) ≠ 0) :
    let y := fun k => φ k * x k
    stateNormSq x * matrixFrobDistSq (dominantProjector y) (dominantProjector x) ≤
      2 * (stateNormSq x - stateNormSq y) := by
  dsimp only
  set y : Fin N → ℝ := fun k => φ k * x k
  have hx_pos : 0 < stateNormSq x := stateNormSq_pos_of_ne_zero hx
  have hy_pos : 0 < stateNormSq y := stateNormSq_pos_of_ne_zero hy
  have hy_le_dot : stateNormSq y ≤ dotProduct y x := by
    unfold stateNormSq dotProduct y
    refine Finset.sum_le_sum fun k _ => ?_
    have hsq : φ k * φ k ≤ φ k := by nlinarith [hφ0 k, hφ1 k]
    have hxx : 0 ≤ x k * x k := mul_self_nonneg (x k)
    calc (φ k * x k) * (φ k * x k)
        = (φ k * φ k) * (x k * x k) := by ring
      _ ≤ φ k * (x k * x k) := mul_le_mul_of_nonneg_right hsq hxx
      _ = φ k * x k * x k := by ring
  have hsq_le : stateNormSq y * stateNormSq y ≤ (dotProduct y x) ^ 2 := by
    rw [sq]
    exact mul_self_le_mul_self hy_pos.le hy_le_dot
  have hdiv_le : stateNormSq y ≤ (dotProduct y x) ^ 2 / stateNormSq y :=
    (le_div_iff₀ hy_pos).mpr hsq_le
  rw [dominantProjector_frobDistSq_eq hx hy]
  have h_eq : stateNormSq x * (2 - 2 * (dotProduct y x) ^ 2 / (stateNormSq y * stateNormSq x)) =
      2 * (stateNormSq x - (dotProduct y x) ^ 2 / stateNormSq y) := by
    field_simp [hx_pos.ne', hy_pos.ne']
  rw [h_eq]
  linarith

/-- **Loi Quantitative Universelle Raccordée au Pilier XXXI** :
Sous la dynamique effective de `CoupledModalGenerator` (`X n = amplitudeTraj phi X₀ n`),
avec gap spectral `Δₙ = η · totalEnergy (X n)` (`η > 0`) et dissipation exacte
`Dₙ = totalDissipation phi (X n)` :
`Δₙ · ‖P(X_{n+1}) - P(X_n)‖_F² ≤ (2 η) · Dₙ` pour tout `n : ℕ` (avec `C = 2η` universel). -/
theorem coupled_modal_reorganization_speed_limit
    (Psi : PrimitiveSpinorWaveField) {gamma kappa dt η : Real} (N : Nat)
    (hgamma : 0 < gamma) (hkappa : 0 < kappa) (hdt : 0 < dt) (hη : 0 ≤ η)
    (X₀ : ModalState N) (hX₀ : X₀ ≠ 0) (n : Nat) :
    let phi := stateDependentPhi Psi gamma kappa dt N
    let X := amplitudeTraj phi X₀
    let Δn := η * totalEnergy (X n)
    let Dn := totalDissipation phi (X n)
    Δn * matrixFrobDistSq (dominantProjector (X (n + 1))) (dominantProjector (X n)) ≤
      (2 * η) * Dn := by
  dsimp only
  set phi := stateDependentPhi Psi gamma kappa dt N
  set X := amplitudeTraj phi X₀
  have hX₀_nz : ∃ k0 : Fin (N + 1), X₀ k0 ≠ 0 := by
    by_contra h
    push Not at h
    apply hX₀
    ext k
    exact h k
  obtain ⟨k0, hk0⟩ := hX₀_nz
  have hXn_ne : X n ≠ 0 := by
    intro h0
    have hk := congrFun h0 k0
    exact state_dependent_mode_nonzero Psi gamma kappa dt N hgamma hkappa hdt X₀ k0 hk0 n hk
  have hXn1_ne : X (n + 1) ≠ 0 := by
    intro h0
    have hk := congrFun h0 k0
    exact state_dependent_mode_nonzero Psi gamma kappa dt N hgamma hkappa hdt X₀ k0 hk0 (n + 1) hk
  have hφ0 : ∀ k, 0 ≤ phi (X n) k := fun k =>
    (state_dependent_phi_contractive Psi gamma kappa dt N hgamma hkappa hdt (X n) k).1.le
  have hφ1 : ∀ k, phi (X n) k ≤ 1 := fun k =>
    (state_dependent_phi_contractive Psi gamma kappa dt N hgamma hkappa hdt (X n) k).2.1.le
  have h_univ := universal_dissipative_reorganization_bound (X n) (phi (X n)) hXn_ne hφ0 hφ1 hXn1_ne
  have h_bal := coupled_energy_balance_step phi X₀ n
  have h_Dn_eq : totalDissipation phi (X n) = stateNormSq (X n) - stateNormSq (X (n + 1)) := by
    rw [stateNormSq_eq_totalEnergy, stateNormSq_eq_totalEnergy]
    linarith
  rw [← stateNormSq_eq_totalEnergy (X n), h_Dn_eq]
  have hmul := mul_le_mul_of_nonneg_left h_univ hη
  calc (η * stateNormSq (X n)) *
        matrixFrobDistSq (dominantProjector (X (n + 1))) (dominantProjector (X n))
      = η * (stateNormSq (X n) *
          matrixFrobDistSq (dominantProjector (X (n + 1))) (dominantProjector (X n))) := by ring
    _ ≤ η * (2 * (stateNormSq (X n) - stateNormSq (X (n + 1)))) := hmul
    _ = (2 * η) * (stateNormSq (X n) - stateNormSq (X (n + 1))) := by ring

#print axioms matrixFrobDistSq_nonneg
#print axioms dominantProjector_frobDistSq_eq
#print axioms universal_dissipative_reorganization_bound
#print axioms coupled_modal_reorganization_speed_limit

-- ============================================================================
-- I. CLASSIFICATION DES OPERATEURS NON-DIAGONAUX & THEOREME D'IMPOSSIBILITE
-- ============================================================================

/-- **I1. Théorème d'impossibilité pour les isométries / rotations non triviales** :
Si `y` préserve la norme (`stateNormSq y = stateNormSq x`, donc dissipation nulle `D = 0`)
mais n'est pas colinéaire à `x` (`∀ β, y ≠ β • x`), alors `‖P(y) - P(x)‖_F² > 0`.
Par conséquent, aucune borne `‖x‖² ‖P(y) - P(x)‖_F² ≤ C · (‖x‖² - ‖y‖²)` ne peut
valoir pour toutes les contractions linéaires générales (telles que les rotations). -/
theorem isometry_rotation_violates_dissipative_bound
    {N : ℕ} (x y : Fin N → ℝ) (hx : x ≠ 0)
    (h_iso : stateNormSq y = stateNormSq x)
    (h_nocol : ∀ β : ℝ, y ≠ β • x) :
    stateNormSq x - stateNormSq y = 0 ∧
    0 < matrixFrobDistSq (dominantProjector y) (dominantProjector x) := by
  have hx_pos : 0 < stateNormSq x := stateNormSq_pos_of_ne_zero hx
  have hy_pos : 0 < stateNormSq y := by linarith
  have hy : y ≠ 0 := by
    intro h0
    rw [h0] at hy_pos
    have hz : stateNormSq (0 : Fin N → ℝ) = 0 := by
      unfold stateNormSq dotProduct; simp
    linarith
  refine ⟨by linarith, ?_⟩
  rw [dominantProjector_frobDistSq_eq hx hy]
  -- Par Cauchy-Schwarz strict (y non colinéaire à x), ⟨y, x⟩² < ‖y‖² ‖x‖²
  have hcs_strict : (dotProduct y x) ^ 2 < stateNormSq y * stateNormSq x := by
    let α := dotProduct y x / stateNormSq x
    let r : Fin N → ℝ := fun k => y k - α * x k
    have hr_ne : r ≠ 0 := by
      intro hr0
      apply h_nocol α
      ext k
      have hk := congrFun hr0 k
      simp only [r, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
      linarith
    have hr_pos : 0 < stateNormSq r := stateNormSq_pos_of_ne_zero hr_ne
    have h_ident : stateNormSq r =
        stateNormSq y - (dotProduct y x) ^ 2 / stateNormSq x := by
      unfold stateNormSq dotProduct r α
      have hexp : ∀ k : Fin N, (y k - dotProduct y x / stateNormSq x * x k) *
          (y k - dotProduct y x / stateNormSq x * x k) =
          y k * y k - 2 * (dotProduct y x / stateNormSq x) * (y k * x k) +
          (dotProduct y x / stateNormSq x) ^ 2 * (x k * x k) := fun k => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change stateNormSq y - 2 * (dotProduct y x / stateNormSq x) * dotProduct y x +
          (dotProduct y x / stateNormSq x) ^ 2 * stateNormSq x =
        stateNormSq y - dotProduct y x ^ 2 / stateNormSq x
      field_simp [hx_pos.ne']
      ring
    rw [h_ident] at hr_pos
    have hdiv_lt : (dotProduct y x) ^ 2 / stateNormSq x < stateNormSq y := by linarith
    calc (dotProduct y x) ^ 2
        = ((dotProduct y x) ^ 2 / stateNormSq x) * stateNormSq x := by
          field_simp [hx_pos.ne']
      _ < stateNormSq y * stateNormSq x :=
          mul_lt_mul_of_pos_right hdiv_lt hx_pos
  have h_ratio_lt : (dotProduct y x) ^ 2 / (stateNormSq y * stateNormSq x) < 1 :=
    (div_lt_one (mul_pos hy_pos hx_pos)).mpr hcs_strict
  have h_assoc : 2 * (dotProduct y x) ^ 2 / (stateNormSq y * stateNormSq x) =
      2 * ((dotProduct y x) ^ 2 / (stateNormSq y * stateNormSq x)) := by ring
  linarith

/-- **I2. Condition générale pour tout opérateur linéaire (même non diagonal et non symétrique)** :
Soit `T` un opérateur linéaire quelconque sur `Fin N → ℝ` (non nécessairement diagonal)
et `y = T *ᵥ x ≠ 0` (`x ≠ 0`). Dès que le déplacement dissipatif `x - y` fait un angle
aigu avec `y` (`0 ≤ dotProduct (x - y) y`, i.e. `‖y‖² ≤ ⟨y, x⟩`, ce qui vaut pour tout
opérateur positif contractif `0 ≤ T ≤ I` sans diagonalité requise),
l'inégalité exacte `‖x‖² · ‖P(y) - P(x)‖_F² ≤ 2 · (‖x‖² - ‖y‖²)` reste vraie. -/
theorem non_diagonal_acute_dissipative_reorganization_bound
    {N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ)
    (hx : x ≠ 0) (hy : T *ᵥ x ≠ 0)
    (h_acute : 0 ≤ dotProduct (x - T *ᵥ x) (T *ᵥ x)) :
    let y := T *ᵥ x
    stateNormSq x * matrixFrobDistSq (dominantProjector y) (dominantProjector x) ≤
      2 * (stateNormSq x - stateNormSq y) := by
  dsimp only
  set y : Fin N → ℝ := T *ᵥ x
  have hx_pos : 0 < stateNormSq x := stateNormSq_pos_of_ne_zero hx
  have hy_pos : 0 < stateNormSq y := stateNormSq_pos_of_ne_zero hy
  have hy_le_dot : stateNormSq y ≤ dotProduct y x := by
    have h_split : dotProduct (x - y) y = dotProduct y x - stateNormSq y := by
      unfold dotProduct stateNormSq
      have hsub : ∀ k : Fin N, (x k - y k) * y k = y k * x k - y k * y k := fun k => by ring
      simp_rw [Pi.sub_apply, hsub, Finset.sum_sub_distrib]
      rfl
    linarith
  have hsq_le : stateNormSq y * stateNormSq y ≤ (dotProduct y x) ^ 2 := by
    rw [sq]
    exact mul_self_le_mul_self hy_pos.le hy_le_dot
  have hdiv_le : stateNormSq y ≤ (dotProduct y x) ^ 2 / stateNormSq y :=
    (le_div_iff₀ hy_pos).mpr hsq_le
  rw [dominantProjector_frobDistSq_eq hx hy]
  have h_eq : stateNormSq x * (2 - 2 * (dotProduct y x) ^ 2 / (stateNormSq y * stateNormSq x)) =
      2 * (stateNormSq x - (dotProduct y x) ^ 2 / stateNormSq y) := by
    field_simp [hx_pos.ne', hy_pos.ne']
  rw [h_eq]
  linarith

#print axioms isometry_rotation_violates_dissipative_bound
#print axioms non_diagonal_acute_dissipative_reorganization_bound

/-- **I3. Borne universelle pour toute contraction stricte uniforme (`‖Tx‖² ≤ q² ‖x‖²`, `q² < 1`)** :
Pour *tout* opérateur linéaire `T` (même non symétrique et non diagonal) vérifiant
`stateNormSq (T *ᵥ x) ≤ q2 * stateNormSq x` avec `q2 < 1` et `T *ᵥ x ≠ 0` (`x ≠ 0`),
on a `‖x‖² · ‖P(Tx) - P(x)‖_F² ≤ (2 / (1 - q2)) · (‖x‖² - ‖Tx‖²)`. -/
theorem strict_contraction_universal_reorganization_bound
    {N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ)
    {q2 : ℝ} (hq2 : q2 < 1) (hx : x ≠ 0) (hy : T *ᵥ x ≠ 0)
    (h_strict : stateNormSq (T *ᵥ x) ≤ q2 * stateNormSq x) :
    let y := T *ᵥ x
    stateNormSq x * matrixFrobDistSq (dominantProjector y) (dominantProjector x) ≤
      (2 / (1 - q2)) * (stateNormSq x - stateNormSq y) := by
  dsimp only
  set y : Fin N → ℝ := T *ᵥ x
  have hx_pos : 0 < stateNormSq x := stateNormSq_pos_of_ne_zero hx
  have hy_pos : 0 < stateNormSq y := stateNormSq_pos_of_ne_zero hy
  have h1q : 0 < 1 - q2 := by linarith
  have h_proj_le_two : matrixFrobDistSq (dominantProjector y) (dominantProjector x) ≤ 2 := by
    rw [dominantProjector_frobDistSq_eq hx hy]
    have hnonneg : 0 ≤ 2 * (dotProduct y x) ^ 2 / (stateNormSq y * stateNormSq x) := by
      positivity
    linarith
  have h_lhs : stateNormSq x * matrixFrobDistSq (dominantProjector y) (dominantProjector x) ≤
      2 * stateNormSq x := by
    calc stateNormSq x * matrixFrobDistSq (dominantProjector y) (dominantProjector x)
        ≤ stateNormSq x * 2 := mul_le_mul_of_nonneg_left h_proj_le_two hx_pos.le
      _ = 2 * stateNormSq x := by ring
  have hD : (1 - q2) * stateNormSq x ≤ stateNormSq x - stateNormSq y := by
    calc (1 - q2) * stateNormSq x
        = stateNormSq x - q2 * stateNormSq x := by ring
      _ ≤ stateNormSq x - stateNormSq y := sub_le_sub_left h_strict (stateNormSq x)
  have h_rhs : 2 * stateNormSq x ≤ (2 / (1 - q2)) * (stateNormSq x - stateNormSq y) := by
    calc 2 * stateNormSq x
        = (2 / (1 - q2)) * ((1 - q2) * stateNormSq x) := by
          rw [← mul_assoc, div_mul_cancel₀ (2 : ℝ) h1q.ne']
      _ ≤ (2 / (1 - q2)) * (stateNormSq x - stateNormSq y) :=
          mul_le_mul_of_nonneg_left hD (div_nonneg (by norm_num) h1q.le)
  exact le_trans h_lhs h_rhs

/-- **I4. Condition nécessaire exacte à la frontière (`‖T‖ = 1`)** :
Si un opérateur `T` admet une borne dissipative uniforme `‖x‖² ‖P(Tx) - P(x)‖_F² ≤ C · D(x)`
pour tout `x ≠ 0` (`Tx ≠ 0`), alors **tout** vecteur isométrique `u ≠ 0`
(`stateNormSq (T *ᵥ u) = stateNormSq u`) est nécessairement vecteur propre de `T`
(`∃ β : ℝ, T *ᵥ u = β • u`). -/
theorem unit_norm_contraction_necessary_condition
    {N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ) (C : ℝ)
    (h_bound : ∀ x : Fin N → ℝ, x ≠ 0 → T *ᵥ x ≠ 0 →
      stateNormSq x * matrixFrobDistSq (dominantProjector (T *ᵥ x)) (dominantProjector x) ≤
        C * (stateNormSq x - stateNormSq (T *ᵥ x)))
    (u : Fin N → ℝ) (hu : u ≠ 0) (h_iso : stateNormSq (T *ᵥ u) = stateNormSq u) :
    ∃ β : ℝ, T *ᵥ u = β • u := by
  by_contra h_nocol
  push Not at h_nocol
  have hu_pos : 0 < stateNormSq u := stateNormSq_pos_of_ne_zero hu
  have hTu_ne : T *ᵥ u ≠ 0 := by
    intro h0
    rw [h0] at h_iso
    have hz : stateNormSq (0 : Fin N → ℝ) = 0 := by
      unfold stateNormSq dotProduct; simp
    linarith
  have h_viol := isometry_rotation_violates_dissipative_bound u (T *ᵥ u) hu h_iso h_nocol
  have h_le := h_bound u hu hTu_ne
  rw [h_viol.1, mul_zero] at h_le
  have h_pos : 0 < stateNormSq u * matrixFrobDistSq (dominantProjector (T *ᵥ u)) (dominantProjector u) :=
    mul_pos hu_pos h_viol.2
  linarith

#print axioms strict_contraction_universal_reorganization_bound
#print axioms unit_norm_contraction_necessary_condition

-- ============================================================================
-- J. CLASSIFICATION A LA FRONTIERE DISSIPATIVE (||T|| = 1 : RECIPROQUE)
-- ============================================================================

/-- **J1. Orthogonalité induite par la contraction sur le sous-espace isométrique** :
Si `T` est une contraction (`∀ z, ‖Tz‖² ≤ ‖z‖²`) et que `u` vérifie `T u = σ • u`
avec `σ ^ 2 = 1` (donc `u ∈ ker(I - TᵀT)`), alors pour tout `w` orthogonal à `u`
(`dotProduct u w = 0`), on a `dotProduct u (T *ᵥ w) = 0`.
Preuve par le discriminant du trinôme quadratique `t ↦ ‖u + t w‖² - ‖T(u + t w)‖² ≥ 0`. -/
theorem contraction_isometric_orth_preserve
    {N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ)
    (h_contr : ∀ z : Fin N → ℝ, stateNormSq (T *ᵥ z) ≤ stateNormSq z)
    (u w : Fin N → ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hTu : T *ᵥ u = σ • u) (huw : dotProduct u w = 0) :
    dotProduct u (T *ᵥ w) = 0 := by
  have h_quad : ∀ t : ℝ, 0 ≤ 2 * t * (-(σ * dotProduct u (T *ᵥ w))) +
      t ^ 2 * (stateNormSq w - stateNormSq (T *ᵥ w)) := by
    intro t
    have hle := h_contr (u + t • w)
    have hT_lin : T *ᵥ (u + t • w) = σ • u + t • (T *ᵥ w) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hTu]
    have h_lhs : stateNormSq (u + t • w) =
        stateNormSq u + 2 * t * dotProduct u w + t ^ 2 * stateNormSq w := by
      unfold stateNormSq dotProduct
      have hexp : ∀ k : Fin N, (u k + t * w k) * (u k + t * w k) =
          u k * u k + 2 * t * (u k * w k) + t ^ 2 * (w k * w k) := fun k => by ring
      simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hexp,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    have h_rhs : stateNormSq (T *ᵥ (u + t • w)) =
        σ ^ 2 * stateNormSq u + 2 * t * (σ * dotProduct u (T *ᵥ w)) +
        t ^ 2 * stateNormSq (T *ᵥ w) := by
      rw [hT_lin]
      unfold stateNormSq dotProduct
      have hexp : ∀ k : Fin N, (σ * u k + t * (T *ᵥ w) k) * (σ * u k + t * (T *ᵥ w) k) =
          σ ^ 2 * (u k * u k) + 2 * t * (σ * (u k * (T *ᵥ w) k)) +
          t ^ 2 * ((T *ᵥ w) k * (T *ᵥ w) k) := fun k => by ring
      simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hexp,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h_lhs, h_rhs, hσ, one_mul, huw, mul_zero, add_zero] at hle
    linarith
  set b : ℝ := -(σ * dotProduct u (T *ᵥ w))
  set a : ℝ := stateNormSq w - stateNormSq (T *ᵥ w)
  have ha : 0 ≤ a := by
    have := h_contr w
    unfold a; linarith
  by_cases ha0 : a = 0
  · have h_lin : ∀ t : ℝ, 0 ≤ 2 * t * b := by
      intro t
      have := h_quad t
      rw [ha0, mul_zero, add_zero] at this
      exact this
    have h1 := h_lin 1
    have h2 := h_lin (-1)
    have hb0 : b = 0 := by linarith
    have hσ_ne : σ ≠ 0 := by
      intro h0; rw [h0] at hσ; norm_num at hσ
    unfold b at hb0
    exact (mul_eq_zero.mp (neg_eq_zero.mp hb0)).resolve_left hσ_ne
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h_disc := h_quad (-b / a)
    have h_calc : 2 * (-b / a) * b + (-b / a) ^ 2 * a = -(b ^ 2 / a) := by
      field_simp [ha_pos.ne']
      ring
    rw [h_calc] at h_disc
    have hb2_le : b ^ 2 / a ≤ 0 := by linarith
    have hb2_nonneg : 0 ≤ b ^ 2 / a := div_nonneg (sq_nonneg b) ha_pos.le
    have hb2_zero : b ^ 2 / a = 0 := le_antisymm hb2_le hb2_nonneg
    have hb0 : b = 0 := sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hb2_zero).resolve_right ha_pos.ne')
    have hσ_ne : σ ≠ 0 := by
      intro h0; rw [h0] at hσ; norm_num at hσ
    unfold b at hb0
    exact (mul_eq_zero.mp (neg_eq_zero.mp hb0)).resolve_left hσ_ne

/-- **J2. Réciproque de classification à la frontière (`‖T‖ = 1`)** :
Soit `T` une contraction agissant sur la décomposition orthogonale `x = u + w` (`u ⊥ w`)
avec `T u = σ • u` (`σ ^ 2 = 1`) sur le sous-espace isométrique `K`, et une contraction
stricte sur le complémentaire orthogonal `K⊥` (`‖Tw‖² ≤ q² ‖w‖²`, `q² < 1`).
Alors **les termes croisés s'annulent** (`D(u + w) = D(w)`), et pour tout `x ≠ 0` (`Tx ≠ 0`) :
`‖x‖² · ‖P(Tx) - P(x)‖_F² ≤ (10 / (1 - q²)) · (‖x‖² - ‖Tx‖²)`. -/
theorem boundary_reorganization_bound_of_coercivity
    {N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ)
    (h_contr : ∀ z : Fin N → ℝ, stateNormSq (T *ᵥ z) ≤ stateNormSq z)
    (u w : Fin N → ℝ) {σ q2 : ℝ} (hσ : σ ^ 2 = 1) (hq2 : q2 < 1)
    (hTu : T *ᵥ u = σ • u) (huw : dotProduct u w = 0)
    (hw_coerc : stateNormSq (T *ᵥ w) ≤ q2 * stateNormSq w)
    (hx : u + w ≠ 0) (hy : T *ᵥ (u + w) ≠ 0) :
    let x := u + w
    let y := T *ᵥ x
    stateNormSq x - stateNormSq y = stateNormSq w - stateNormSq (T *ᵥ w) ∧
    stateNormSq x * matrixFrobDistSq (dominantProjector y) (dominantProjector x) ≤
      (10 / (1 - q2)) * (stateNormSq x - stateNormSq y) := by
  dsimp only
  set x := u + w
  set y := T *ᵥ x
  have huTw : dotProduct u (T *ᵥ w) = 0 :=
    contraction_isometric_orth_preserve T h_contr u w hσ hTu huw
  have hy_eq : y = σ • u + T *ᵥ w := by
    unfold y x
    rw [Matrix.mulVec_add, hTu]
  have hx_norm : stateNormSq x = stateNormSq u + stateNormSq w := by
    unfold x stateNormSq dotProduct
    have hexp : ∀ k : Fin N, (u k + w k) * (u k + w k) =
        u k * u k + 2 * (u k * w k) + w k * w k := fun k => by ring
    simp_rw [Pi.add_apply, hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    change stateNormSq u + 2 * dotProduct u w + stateNormSq w = stateNormSq u + stateNormSq w
    rw [huw]; ring
  have hy_norm : stateNormSq y = stateNormSq u + stateNormSq (T *ᵥ w) := by
    rw [hy_eq]
    unfold stateNormSq dotProduct
    have hexp : ∀ k : Fin N, (σ * u k + (T *ᵥ w) k) * (σ * u k + (T *ᵥ w) k) =
        σ ^ 2 * (u k * u k) + 2 * σ * (u k * (T *ᵥ w) k) + (T *ᵥ w) k * (T *ᵥ w) k :=
      fun k => by ring
    simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hexp,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    change σ ^ 2 * stateNormSq u + 2 * σ * dotProduct u (T *ᵥ w) + stateNormSq (T *ᵥ w) =
      stateNormSq u + stateNormSq (T *ᵥ w)
    rw [hσ, huTw]; ring
  have hD_eq : stateNormSq x - stateNormSq y = stateNormSq w - stateNormSq (T *ᵥ w) := by
    linarith
  refine ⟨hD_eq, ?_⟩
  have hx_pos : 0 < stateNormSq x := stateNormSq_pos_of_ne_zero hx
  have hy_pos : 0 < stateNormSq y := stateNormSq_pos_of_ne_zero hy
  have hu_nonneg : 0 ≤ stateNormSq u := stateNormSq_nonneg u
  have hw_nonneg : 0 ≤ stateNormSq w := stateNormSq_nonneg w
  have hTw_nonneg : 0 ≤ stateNormSq (T *ᵥ w) := stateNormSq_nonneg (T *ᵥ w)
  have hdot_yx : dotProduct y x = σ * stateNormSq u + dotProduct (T *ᵥ w) w := by
    rw [hy_eq]
    unfold x dotProduct stateNormSq
    have hexp : ∀ k : Fin N, (σ * u k + (T *ᵥ w) k) * (u k + w k) =
        σ * (u k * u k) + σ * (u k * w k) + (T *ᵥ w) k * u k + (T *ᵥ w) k * w k :=
      fun k => by ring
    simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hexp,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    have hTwu : dotProduct (T *ᵥ w) u = 0 := by
      unfold dotProduct at huTw ⊢
      calc ∑ k : Fin N, (T *ᵥ w) k * u k
          = ∑ k : Fin N, u k * (T *ᵥ w) k := Finset.sum_congr rfl fun k _ => mul_comm _ _
        _ = 0 := huTw
    change σ * stateNormSq u + σ * dotProduct u w + dotProduct (T *ᵥ w) u +
        dotProduct (T *ᵥ w) w = σ * stateNormSq u + dotProduct (T *ᵥ w) w
    rw [huw, hTwu]; ring
  -- Majoration clé : ‖x‖² ‖y‖² - ⟨y, x⟩² ≤ 5 ‖y‖² ‖w‖²
  have h_cs_w : (dotProduct (T *ᵥ w) w) ^ 2 ≤ stateNormSq (T *ᵥ w) * stateNormSq w := by
    by_cases hw0 : w = 0
    · rw [hw0]; unfold dotProduct stateNormSq; simp
    · have hw_pos : 0 < stateNormSq w := stateNormSq_pos_of_ne_zero hw0
      let α := dotProduct (T *ᵥ w) w / stateNormSq w
      have hr : 0 ≤ stateNormSq (fun k => (T *ᵥ w) k - α * w k) := stateNormSq_nonneg _
      have h_id : stateNormSq (fun k => (T *ᵥ w) k - α * w k) =
          stateNormSq (T *ᵥ w) - (dotProduct (T *ᵥ w) w) ^ 2 / stateNormSq w := by
        unfold stateNormSq dotProduct α
        have hexp : ∀ k : Fin N, ((T *ᵥ w) k - dotProduct (T *ᵥ w) w / stateNormSq w * w k) *
            ((T *ᵥ w) k - dotProduct (T *ᵥ w) w / stateNormSq w * w k) =
            (T *ᵥ w) k * (T *ᵥ w) k -
            2 * (dotProduct (T *ᵥ w) w / stateNormSq w) * ((T *ᵥ w) k * w k) +
            (dotProduct (T *ᵥ w) w / stateNormSq w) ^ 2 * (w k * w k) := fun k => by ring
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        change stateNormSq (T *ᵥ w) -
            2 * (dotProduct (T *ᵥ w) w / stateNormSq w) * dotProduct (T *ᵥ w) w +
            (dotProduct (T *ᵥ w) w / stateNormSq w) ^ 2 * stateNormSq w =
          stateNormSq (T *ᵥ w) - dotProduct (T *ᵥ w) w ^ 2 / stateNormSq w
        field_simp [hw_pos.ne']
        ring
      rw [h_id] at hr
      have hdiv : (dotProduct (T *ᵥ w) w) ^ 2 / stateNormSq w ≤ stateNormSq (T *ᵥ w) := by linarith
      calc (dotProduct (T *ᵥ w) w) ^ 2
          = ((dotProduct (T *ᵥ w) w) ^ 2 / stateNormSq w) * stateNormSq w := by
            field_simp [hw_pos.ne']
        _ ≤ stateNormSq (T *ᵥ w) * stateNormSq w := mul_le_mul_of_nonneg_right hdiv hw_pos.le
  have h_Tw_le_w : stateNormSq (T *ᵥ w) ≤ stateNormSq w := h_contr w
  have h_cross_le : stateNormSq u * (stateNormSq w + stateNormSq (T *ᵥ w) -
      2 * σ * dotProduct (T *ᵥ w) w) ≤ 4 * stateNormSq u * stateNormSq w := by
    have h_sq_diff : 0 ≤ stateNormSq (fun k => w k - σ * (T *ᵥ w) k) := stateNormSq_nonneg _
    have h_diff_id : stateNormSq (fun k => w k - σ * (T *ᵥ w) k) =
        stateNormSq w - 2 * σ * dotProduct (T *ᵥ w) w + stateNormSq (T *ᵥ w) := by
      unfold stateNormSq dotProduct
      have hexp : ∀ k : Fin N, (w k - σ * (T *ᵥ w) k) * (w k - σ * (T *ᵥ w) k) =
          w k * w k - 2 * σ * ((T *ᵥ w) k * w k) + σ ^ 2 * ((T *ᵥ w) k * (T *ᵥ w) k) :=
        fun k => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change stateNormSq w - 2 * σ * dotProduct (T *ᵥ w) w + σ ^ 2 * stateNormSq (T *ᵥ w) =
        stateNormSq w - 2 * σ * dotProduct (T *ᵥ w) w + stateNormSq (T *ᵥ w)
      rw [hσ, one_mul]
    have h_bnd : stateNormSq w + stateNormSq (T *ᵥ w) - 2 * σ * dotProduct (T *ᵥ w) w ≤
        4 * stateNormSq w := by
      have h_abs : -2 * σ * dotProduct (T *ᵥ w) w ≤ 2 * stateNormSq w := by
        have h_cauchy : (2 * σ * dotProduct (T *ᵥ w) w) ^ 2 ≤ (2 * stateNormSq w) ^ 2 := by
          calc (2 * σ * dotProduct (T *ᵥ w) w) ^ 2
              = 4 * σ ^ 2 * (dotProduct (T *ᵥ w) w) ^ 2 := by ring
            _ = 4 * (dotProduct (T *ᵥ w) w) ^ 2 := by rw [hσ]; ring
            _ ≤ 4 * (stateNormSq (T *ᵥ w) * stateNormSq w) := by linarith
            _ ≤ 4 * (stateNormSq w * stateNormSq w) := by
                nlinarith [h_Tw_le_w, hw_nonneg]
            _ = (2 * stateNormSq w) ^ 2 := by ring
        have h_le_abs := abs_le_of_sq_le_sq' h_cauchy (by positivity)
        linarith [h_le_abs.1]
      linarith
    nlinarith [hu_nonneg]
  have h_main_num : stateNormSq x * stateNormSq y - (dotProduct y x) ^ 2 ≤
      5 * stateNormSq y * stateNormSq w := by
    have h_alg : stateNormSq x * stateNormSq y - (dotProduct y x) ^ 2 =
        stateNormSq u * (stateNormSq w + stateNormSq (T *ᵥ w) - 2 * σ * dotProduct (T *ᵥ w) w) +
        (stateNormSq w * stateNormSq (T *ᵥ w) - (dotProduct (T *ᵥ w) w) ^ 2) := by
      rw [hx_norm, hy_norm, hdot_yx]
      calc (stateNormSq u + stateNormSq w) * (stateNormSq u + stateNormSq (T *ᵥ w)) -
            (σ * stateNormSq u + dotProduct (T *ᵥ w) w) ^ 2
          = stateNormSq u * stateNormSq u - σ ^ 2 * (stateNormSq u * stateNormSq u) +
            stateNormSq u * (stateNormSq w + stateNormSq (T *ᵥ w) - 2 * σ * dotProduct (T *ᵥ w) w) +
            (stateNormSq w * stateNormSq (T *ᵥ w) - (dotProduct (T *ᵥ w) w) ^ 2) := by ring
        _ = stateNormSq u * (stateNormSq w + stateNormSq (T *ᵥ w) - 2 * σ * dotProduct (T *ᵥ w) w) +
            (stateNormSq w * stateNormSq (T *ᵥ w) - (dotProduct (T *ᵥ w) w) ^ 2) := by
            rw [hσ]; ring
    have h_rem : stateNormSq w * stateNormSq (T *ᵥ w) - (dotProduct (T *ᵥ w) w) ^ 2 ≤
        5 * stateNormSq (T *ᵥ w) * stateNormSq w := by
      have hdot2 : 0 ≤ (dotProduct (T *ᵥ w) w) ^ 2 := sq_nonneg _
      nlinarith [hw_nonneg, hTw_nonneg]
    have h_u_le_y : 4 * stateNormSq u * stateNormSq w ≤ 5 * stateNormSq u * stateNormSq w := by
      nlinarith [hu_nonneg, hw_nonneg]
    rw [h_alg, hy_norm]
    linarith
  rw [dominantProjector_frobDistSq_eq hx hy]
  have h_frob_le : stateNormSq x * (2 - 2 * (dotProduct y x) ^ 2 / (stateNormSq y * stateNormSq x)) ≤
      10 * stateNormSq w := by
    have h_eq : stateNormSq x * (2 - 2 * (dotProduct y x) ^ 2 / (stateNormSq y * stateNormSq x)) =
        2 * (stateNormSq x * stateNormSq y - (dotProduct y x) ^ 2) / stateNormSq y := by
      field_simp [hx_pos.ne', hy_pos.ne']
    rw [h_eq, div_le_iff₀ hy_pos]
    linarith
  have h1q : 0 < 1 - q2 := by linarith
  have hD_coerc : (1 - q2) * stateNormSq w ≤ stateNormSq w - stateNormSq (T *ᵥ w) := by
    calc (1 - q2) * stateNormSq w
        = stateNormSq w - q2 * stateNormSq w := by ring
      _ ≤ stateNormSq w - stateNormSq (T *ᵥ w) := sub_le_sub_left hw_coerc (stateNormSq w)
  have h_rhs : 10 * stateNormSq w ≤ (10 / (1 - q2)) * (stateNormSq w - stateNormSq (T *ᵥ w)) := by
    calc 10 * stateNormSq w
        = (10 / (1 - q2)) * ((1 - q2) * stateNormSq w) := by
          rw [← mul_assoc, div_mul_cancel₀ (10 : ℝ) h1q.ne']
      _ ≤ (10 / (1 - q2)) * (stateNormSq w - stateNormSq (T *ᵥ w)) :=
          mul_le_mul_of_nonneg_left hD_coerc (div_nonneg (by norm_num) h1q.le)
  rw [hD_eq]
  exact le_trans h_frob_le h_rhs

#print axioms contraction_isometric_orth_preserve
#print axioms boundary_reorganization_bound_of_coercivity

-- ============================================================================
-- K. RIGIDITE SCALAIRE SUR K ET OBSTRUCTION EN DIMENSION INFINIE SANS GAP
-- ============================================================================

/-- **K1. Rigidité scalaire sur le sous-espace isométrique `K`** :
Si `K` est un sous-espace vectoriel sur lequel tout vecteur `w ∈ K` est vecteur propre
de `T` (`∃ β, T *ᵥ w = β • w`) et préserve sa norme (`stateNormSq (T *ᵥ w) = stateNormSq w`),
alors il existe un signe uniforme `σ : ℝ` (`σ ^ 2 = 1`) tel que `T *ᵥ w = σ • w` pour tout `w ∈ K`. -/
theorem isometric_eigenspace_scalar_pm_one
    {N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ)
    (K : Submodule ℝ (Fin N → ℝ))
    (h_eig : ∀ w ∈ K, ∃ β : ℝ, T *ᵥ w = β • w)
    (h_iso : ∀ w ∈ K, stateNormSq (T *ᵥ w) = stateNormSq w) :
    ∃ σ : ℝ, σ ^ 2 = 1 ∧ ∀ w ∈ K, T *ᵥ w = σ • w := by
  by_cases hK0 : ∀ w ∈ K, w = 0
  · refine ⟨1, by norm_num, fun w hw => ?_⟩
    rw [hK0 w hw, Matrix.mulVec_zero, smul_zero]
  · push Not at hK0
    obtain ⟨u, huK, hu_ne⟩ := hK0
    obtain ⟨σ, hTu⟩ := h_eig u huK
    have hu_pos : 0 < stateNormSq u := stateNormSq_pos_of_ne_zero hu_ne
    have hσ : σ ^ 2 = 1 := by
      have h1 := h_iso u huK
      rw [hTu] at h1
      have h_scale : stateNormSq (σ • u) = σ ^ 2 * stateNormSq u := by
        unfold stateNormSq dotProduct
        have hexp : ∀ k : Fin N, (σ * u k) * (σ * u k) = σ ^ 2 * (u k * u k) := fun k => by ring
        simp_rw [Pi.smul_apply, smul_eq_mul, hexp, ← Finset.mul_sum]
      rw [h_scale] at h1
      nlinarith
    refine ⟨σ, hσ, fun w hwK => ?_⟩
    by_cases hcol : ∃ α : ℝ, w = α • u
    · obtain ⟨α, rfl⟩ := hcol
      rw [Matrix.mulVec_smul, hTu, smul_comm]
    · obtain ⟨β, hTw⟩ := h_eig w hwK
      obtain ⟨γ, hTuv⟩ := h_eig (u + w) (K.add_mem huK hwK)
      have h_lin : T *ᵥ (u + w) = T *ᵥ u + T *ᵥ w := Matrix.mulVec_add T u w
      rw [hTuv, hTu, hTw] at h_lin
      -- γ • (u + w) = σ • u + β • w  ⇒  (σ - γ) • u = (γ - β) • w
      have h_eq : (σ - γ) • u = (γ - β) • w := by
        ext k
        have hk := congrFun h_lin k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
        linarith
      by_cases hγβ : γ - β = 0
      · have h_su : (σ - γ) • u = 0 := by rw [h_eq, hγβ, zero_smul]
        have hσγ : σ - γ = 0 := by
          by_contra hne
          apply hu_ne
          ext k
          have hk := congrFun h_su k
          simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
          exact (mul_eq_zero.mp hk).resolve_left hne
        have hβσ : β = σ := by linarith
        rw [hTw, hβσ]
      · exfalso
        apply hcol
        refine ⟨(σ - γ) / (γ - β), ?_⟩
        ext k
        have hk := congrFun h_eq k
        simp only [Pi.smul_apply, smul_eq_mul] at hk ⊢
        field_simp [hγβ]
        linarith

/-- Paramètres rationnels du bloc `2 × 2` d'indice `n` pour le contre-exemple en dimension infinie :
`c_n = ((n+2)² - 1)/((n+2)² + 1)`, `s_n = 2(n+2)/((n+2)² + 1)` (`c_n² + s_n² = 1`),
et facteur contractif `r_n = 1 - 1/(n+2)³ ∈ (0, 1)`. -/
noncomputable def infBlockCos (n : ℕ) : ℝ :=
  (((n : ℝ) + 2) ^ 2 - 1) / (((n : ℝ) + 2) ^ 2 + 1)

noncomputable def infBlockSin (n : ℕ) : ℝ :=
  (2 * ((n : ℝ) + 2)) / (((n : ℝ) + 2) ^ 2 + 1)

noncomputable def infBlockRadius (n : ℕ) : ℝ :=
  1 - 1 / ((n : ℝ) + 2) ^ 3

theorem infBlock_unit_circle (n : ℕ) :
    (infBlockCos n) ^ 2 + (infBlockSin n) ^ 2 = 1 := by
  unfold infBlockCos infBlockSin
  have hd : ((n : ℝ) + 2) ^ 2 + 1 ≠ 0 := by positivity
  field_simp [hd]
  ring

theorem infBlockRadius_bounds (n : ℕ) :
    0 < infBlockRadius n ∧ infBlockRadius n < 1 := by
  unfold infBlockRadius
  have hm : (2 : ℝ) ≤ (n : ℝ) + 2 := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hm2 : (4 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
  have hm3 : (8 : ℝ) ≤ ((n : ℝ) + 2) ^ 3 := by nlinarith
  have h1 : 1 / ((n : ℝ) + 2) ^ 3 < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have h2 : 0 < 1 / ((n : ℝ) + 2) ^ 3 := by positivity
  exact ⟨by linarith, by linarith⟩

/-- Opérateur bloc-diagonal `T_n` sur `Fin 2 → ℝ` pour le bloc `n` :
rotation rationnelle `(c_n, s_n)` suivie d'une contraction `r_n < 1`. -/
noncomputable def infBlockOp (n : ℕ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![infBlockRadius n * (infBlockCos n * x 0 - infBlockSin n * x 1),
    infBlockRadius n * (infBlockSin n * x 0 + infBlockCos n * x 1)]

/-- **K2. Contre-exemple en dimension infinie sans gap spectral (`K = {0}` ne suffit pas)** :
1. Sur chaque bloc `n`, `T_n` est strictement contractif : pour tout `x ≠ 0`,
   `‖T_n x‖² = r_n² ‖x‖² < ‖x‖²` (donc aucun vecteur isométrique non nul : `K = {0}`).
2. Pourtant, sur le vecteur unitaire `e₀ = ![1, 0]` du bloc `n`, pour toute constante `C : ℝ`,
   il existe un bloc `n` tel que :
   `‖e₀‖² · ‖P(T_n e₀) - P(e₀)‖_F² > C · (‖e₀‖² - ‖T_n e₀‖²)`.
Ainsi, en dimension infinie, sans trou spectral de `I - T*T` en `0`, aucune borne
dissipative uniforme `C < ∞` n'existe même lorsque `K = {0}`. -/
theorem infinite_dim_no_gap_counterexample :
    (∀ (n : ℕ) (x : Fin 2 → ℝ), x ≠ 0 →
      stateNormSq (infBlockOp n x) = (infBlockRadius n) ^ 2 * stateNormSq x ∧
      stateNormSq (infBlockOp n x) < stateNormSq x) ∧
    (∀ C : ℝ, ∃ n : ℕ,
      let e₀ : Fin 2 → ℝ := ![1, 0]
      let y := infBlockOp n e₀
      C * (stateNormSq e₀ - stateNormSq y) <
        stateNormSq e₀ * matrixFrobDistSq (dominantProjector y) (dominantProjector e₀)) := by
  constructor
  · intro n x hx
    have hx_pos : 0 < stateNormSq x := stateNormSq_pos_of_ne_zero hx
    have h_norm : stateNormSq (infBlockOp n x) = (infBlockRadius n) ^ 2 * stateNormSq x := by
      unfold stateNormSq dotProduct infBlockOp
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hcs := infBlock_unit_circle n
      calc (infBlockRadius n * (infBlockCos n * x 0 - infBlockSin n * x 1)) *
            (infBlockRadius n * (infBlockCos n * x 0 - infBlockSin n * x 1)) +
            (infBlockRadius n * (infBlockSin n * x 0 + infBlockCos n * x 1)) *
            (infBlockRadius n * (infBlockSin n * x 0 + infBlockCos n * x 1))
          = (infBlockRadius n) ^ 2 * ((infBlockCos n) ^ 2 + (infBlockSin n) ^ 2) *
            (x 0 * x 0 + x 1 * x 1) := by ring
        _ = (infBlockRadius n) ^ 2 * (x 0 * x 0 + x 1 * x 1) := by rw [hcs, mul_one]
    have hr := infBlockRadius_bounds n
    have hr2 : (infBlockRadius n) ^ 2 < 1 := by nlinarith
    refine ⟨h_norm, ?_⟩
    rw [h_norm]
    nlinarith
  · intro C
    obtain ⟨N, hN⟩ := exists_nat_gt C
    use N
    dsimp only
    set e₀ : Fin 2 → ℝ := ![1, 0]
    set y := infBlockOp N e₀
    have he₀_norm : stateNormSq e₀ = 1 := by
      unfold stateNormSq dotProduct e₀
      simp [Fin.sum_univ_two]
    have hy_norm : stateNormSq y = (infBlockRadius N) ^ 2 := by
      have he₀_ne : e₀ ≠ 0 := by
        intro h0
        have := congrFun h0 0
        simp [e₀] at this
      unfold y
      have h_eq : stateNormSq (infBlockOp N e₀) = (infBlockRadius N) ^ 2 * stateNormSq e₀ := by
        unfold stateNormSq dotProduct infBlockOp
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, e₀]
        have hcs := infBlock_unit_circle N
        nlinarith
      rw [h_eq, he₀_norm, mul_one]
    have he₀_ne : e₀ ≠ 0 := by
      intro h0; have := congrFun h0 0; simp [e₀] at this
    have hy_ne : y ≠ 0 := by
      intro h0
      rw [h0] at hy_norm
      have hz : stateNormSq (0 : Fin 2 → ℝ) = 0 := by unfold stateNormSq dotProduct; simp
      have hr := (infBlockRadius_bounds N).1
      nlinarith
    have hdot_yx : dotProduct y e₀ = infBlockRadius N * infBlockCos N := by
      unfold y dotProduct infBlockOp e₀
      simp [Fin.sum_univ_two]
    have h_frob : matrixFrobDistSq (dominantProjector y) (dominantProjector e₀) =
        2 * (infBlockSin N) ^ 2 := by
      rw [dominantProjector_frobDistSq_eq he₀_ne hy_ne, he₀_norm, hy_norm, hdot_yx]
      have hr := (infBlockRadius_bounds N).1
      have hcs := infBlock_unit_circle N
      field_simp [hr.ne']
      nlinarith
    rw [he₀_norm, hy_norm, h_frob, one_mul]
    set m : ℝ := (N : ℝ) + 2
    have hm2 : 2 ≤ m := by
      unfold m
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      linarith
    have hm_pos : 0 < m := by linarith
    -- Dissipation D = 1 - r_N^2 ≤ 2 / m^3
    have hD_le : 1 - (infBlockRadius N) ^ 2 ≤ 2 / m ^ 3 := by
      unfold infBlockRadius
      change 1 - (1 - 1 / m ^ 3) ^ 2 ≤ 2 / m ^ 3
      have h_sq : 0 ≤ (1 / m ^ 3) ^ 2 := sq_nonneg _
      linarith [show 1 - (1 - 1 / m ^ 3) ^ 2 = 2 / m ^ 3 - (1 / m ^ 3) ^ 2 by ring]
    -- Variation projective 2 * s_N^2 = 8 m^2 / (m^2 + 1)^2 ≥ 2 / m^2
    have hF_ge : 2 / m ^ 2 ≤ 2 * (infBlockSin N) ^ 2 := by
      unfold infBlockSin
      change 2 / m ^ 2 ≤ 2 * (2 * m / (m ^ 2 + 1)) ^ 2
      have hd_pos : 0 < m ^ 2 + 1 := by positivity
      rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      -- 2 * (m^2 + 1)^2 ≤ 2 * (2*m)^2 * m^2  ↔  (m^2 + 1)^2 ≤ 4 m^4 (vrai pour m ≥ 2)
      nlinarith [sq_nonneg (m ^ 2 - 1), show (4 : ℝ) ≤ m ^ 2 by nlinarith]
    -- Comparaison finale : C * (2 / m^3) < 2 / m^2 car C < N < m
    by_cases hC_le : C ≤ 0
    · have hD_pos : 0 ≤ 1 - (infBlockRadius N) ^ 2 := by
        have hr := infBlockRadius_bounds N
        nlinarith
      have h_lhs : C * (1 - (infBlockRadius N) ^ 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hC_le hD_pos
      have h_rhs : 0 < 2 / m ^ 2 := by positivity
      linarith
    · have hC_pos : 0 < C := not_le.mp hC_le
      have hCm : C < m := by unfold m; linarith
      have h_lhs : C * (1 - (infBlockRadius N) ^ 2) ≤ C * (2 / m ^ 3) :=
        mul_le_mul_of_nonneg_left hD_le hC_pos.le
      have h_strict : C * (2 / m ^ 3) < 2 / m ^ 2 := by
        have h1 : C * (2 / m ^ 3) = (2 * C) / m ^ 3 := by ring
        have h2 : 2 / m ^ 2 = (2 * m) / m ^ 3 := by
          field_simp [hm_pos.ne']
        rw [h1, h2]
        exact div_lt_div_of_pos_right (by linarith) (by positivity)
      linarith

#print axioms isometric_eigenspace_scalar_pm_one
#print axioms infinite_dim_no_gap_counterexample

-- ============================================================================
-- L. DOMINATION ANTISYMETRIQUE SANS GAP SPECTRAL (DECOMPOSITION T = S + A)
-- ============================================================================

/-- **L1. Orthogonalité de `Sx` et `Ax` pour tout opérateur normal (`S A = A S`)** :
Si `Sᵀ = S`, `Aᵀ = -A` et `S * A = A * S`, alors `S * A` est antisymétrique, donc
`dotProduct (S *ᵥ x) (A *ᵥ x) = 0` pour tout `x`. -/
theorem normal_symm_skew_orthogonal
    {N : ℕ} (S A : Matrix (Fin N) (Fin N) ℝ)
    (hS : Sᵀ = S) (hA : Aᵀ = -A) (hSA : S * A = A * S) (x : Fin N → ℝ) :
    dotProduct (S *ᵥ x) (A *ᵥ x) = 0 := by
  have h1 : dotProduct (S *ᵥ x) (A *ᵥ x) = dotProduct x ((Sᵀ * A) *ᵥ x) := by
    unfold dotProduct
    simp only [Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, dotProduct]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have h2 : dotProduct (S *ᵥ x) (A *ᵥ x) = -dotProduct x ((S * A) *ᵥ x) := by
    have h_comm : dotProduct (S *ᵥ x) (A *ᵥ x) = dotProduct (A *ᵥ x) (S *ᵥ x) :=
      dotProduct_comm _ _
    have hA_adj : dotProduct (A *ᵥ x) (S *ᵥ x) = dotProduct x ((Aᵀ * S) *ᵥ x) := by
      unfold dotProduct
      simp only [Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, dotProduct]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [h_comm, hA_adj, hA, Matrix.neg_mul, hSA, Matrix.neg_mulVec, dotProduct_neg]
  rw [hS] at h1
  linarith

/-- **L2. Théorème de domination antisymétrique sans gap spectral** :
Soit `T = S + A` un opérateur normal (`Sᵀ = S`, `Aᵀ = -A`, `S * A = A * S`)
sans aucune hypothèse de gap spectral uniforme (`‖T‖` peut atteindre `1` asymptotiquement).
Si `S` satisfait la positivité contractante `stateNormSq (S *ᵥ x) ≤ dotProduct (S *ᵥ x) x`
(ex. `0 ≤ S ≤ I`, y compris `S eₙ = rₙ eₙ` avec `rₙ → 1`) et si la partie antisymétrique
est dominée par la dissipation (`stateNormSq (A *ᵥ x) ≤ C_A * (stateNormSq x - stateNormSq (T *ᵥ x))`,
`0 ≤ C_A`), alors pour tout `x ≠ 0` avec `T *ᵥ x ≠ 0` :
`‖x‖² · ‖P(Tx) - P(x)‖_F² ≤ (4 + 6 * C_A) · (‖x‖² - ‖Tx‖²)`. -/
theorem normal_antisymmetric_domination_reorganization_bound
    {N : ℕ} (S A : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) {C_A : ℝ}
    (hS : Sᵀ = S) (hA : Aᵀ = -A) (hSA : S * A = A * S)
    (hCA : 0 ≤ C_A) (hx : x ≠ 0) (hy : (S + A) *ᵥ x ≠ 0)
    (h_contr : stateNormSq ((S + A) *ᵥ x) ≤ stateNormSq x)
    (hS_pos_contr : stateNormSq (S *ᵥ x) ≤ dotProduct (S *ᵥ x) x)
    (hA_dom : stateNormSq (A *ᵥ x) ≤
      C_A * (stateNormSq x - stateNormSq ((S + A) *ᵥ x))) :
    let T := S + A
    let y := T *ᵥ x
    stateNormSq x * matrixFrobDistSq (dominantProjector y) (dominantProjector x) ≤
      (4 + 6 * C_A) * (stateNormSq x - stateNormSq y) := by
  dsimp only
  set T := S + A
  set y := T *ᵥ x
  have hx_pos : 0 < stateNormSq x := stateNormSq_pos_of_ne_zero hx
  have hy_pos : 0 < stateNormSq y := stateNormSq_pos_of_ne_zero hy
  have hy_eq : y = S *ᵥ x + A *ᵥ x := by
    unfold y T; rw [Matrix.add_mulVec]
  have hSA_orth : dotProduct (S *ᵥ x) (A *ᵥ x) = 0 :=
    normal_symm_skew_orthogonal S A hS hA hSA x
  have hy_norm : stateNormSq y = stateNormSq (S *ᵥ x) + stateNormSq (A *ᵥ x) := by
    rw [hy_eq]
    unfold stateNormSq dotProduct
    have hexp : ∀ k : Fin N, ((S *ᵥ x) k + (A *ᵥ x) k) * ((S *ᵥ x) k + (A *ᵥ x) k) =
        (S *ᵥ x) k * (S *ᵥ x) k + 2 * ((S *ᵥ x) k * (A *ᵥ x) k) + (A *ᵥ x) k * (A *ᵥ x) k :=
      fun k => by ring
    simp_rw [Pi.add_apply, hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    change stateNormSq (S *ᵥ x) + 2 * dotProduct (S *ᵥ x) (A *ᵥ x) + stateNormSq (A *ᵥ x) =
      stateNormSq (S *ᵥ x) + stateNormSq (A *ᵥ x)
    rw [hSA_orth]; ring
  have hAx_orth : dotProduct (A *ᵥ x) x = 0 := by
    have h1 : dotProduct (A *ᵥ x) x = dotProduct x (Aᵀ *ᵥ x) := by
      unfold dotProduct
      simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hA, Matrix.neg_mulVec, dotProduct_neg] at h1
    rw [dotProduct_comm x (A *ᵥ x)] at h1
    linarith
  have hdot_yx : dotProduct y x = dotProduct (S *ᵥ x) x := by
    rw [hy_eq]
    unfold dotProduct
    simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    change dotProduct (S *ᵥ x) x + dotProduct (A *ᵥ x) x = dotProduct (S *ᵥ x) x
    rw [hAx_orth, add_zero]
  have hD_nonneg : 0 ≤ stateNormSq x - stateNormSq y := by
    exact sub_nonneg.mpr h_contr
  by_cases h_half : stateNormSq y ≤ (1 / 2 : ℝ) * stateNormSq x
  · have h_strict := strict_contraction_universal_reorganization_bound T x (q2 := (1 / 2 : ℝ))
      (by norm_num) hx hy h_half
    have h_const : (2 / (1 - (1 / 2 : ℝ))) = 4 := by norm_num
    rw [h_const] at h_strict
    have h_le : 4 * (stateNormSq x - stateNormSq y) ≤
        (4 + 6 * C_A) * (stateNormSq x - stateNormSq y) := by
      nlinarith [hD_nonneg, hCA]
    exact le_trans h_strict h_le
  · have h_gt : (1 / 2 : ℝ) * stateNormSq x < stateNormSq y := not_le.mp h_half
    have hS_nonneg : 0 ≤ stateNormSq (S *ᵥ x) := stateNormSq_nonneg _
    have hA_nonneg : 0 ≤ stateNormSq (A *ᵥ x) := stateNormSq_nonneg _
    have hS_sq_le : stateNormSq (S *ᵥ x) ^ 2 ≤ (dotProduct (S *ᵥ x) x) ^ 2 := by
      rw [sq, sq]
      exact mul_self_le_mul_self hS_nonneg hS_pos_contr
    have h_num_le : stateNormSq x * stateNormSq y - (dotProduct y x) ^ 2 ≤
        stateNormSq (S *ᵥ x) * (stateNormSq x - stateNormSq (S *ᵥ x)) +
          stateNormSq x * stateNormSq (A *ᵥ x) := by
      rw [hy_norm, hdot_yx]
      nlinarith [hS_sq_le]
    have h_frob_le : stateNormSq x * matrixFrobDistSq (dominantProjector y) (dominantProjector x) ≤
        2 * ((stateNormSq x - stateNormSq (S *ᵥ x)) + 2 * stateNormSq (A *ᵥ x)) := by
      rw [dominantProjector_frobDistSq_eq hx hy]
      have h_eq : stateNormSq x * (2 - 2 * (dotProduct y x) ^ 2 / (stateNormSq y * stateNormSq x)) =
          2 * (stateNormSq x * stateNormSq y - (dotProduct y x) ^ 2) / stateNormSq y := by
        field_simp [hx_pos.ne', hy_pos.ne']
      rw [h_eq, div_le_iff₀ hy_pos]
      have h1 : stateNormSq (S *ᵥ x) * (stateNormSq x - stateNormSq (S *ᵥ x)) ≤
          stateNormSq y * (stateNormSq x - stateNormSq (S *ᵥ x)) := by
        have hSy : stateNormSq (S *ᵥ x) ≤ stateNormSq y := by linarith
        have hSx : 0 ≤ stateNormSq x - stateNormSq (S *ᵥ x) := by
          have h_cs : stateNormSq (S *ᵥ x) ≤ stateNormSq x := by
            have h_r : 0 ≤ stateNormSq (fun k => x k - (S *ᵥ x) k) := stateNormSq_nonneg _
            -- ||Sx||^2 <= <Sx, x> <= ||Sx|| ||x|| => ||Sx|| <= ||x||
            nlinarith [sq_nonneg (stateNormSq x - stateNormSq (S *ᵥ x)),
              show (dotProduct (S *ᵥ x) x) ^ 2 ≤ stateNormSq (S *ᵥ x) * stateNormSq x by
                by_cases hS0 : S *ᵥ x = 0
                · rw [hS0]; unfold dotProduct stateNormSq; simp
                · have hS_pos : 0 < stateNormSq (S *ᵥ x) := stateNormSq_pos_of_ne_zero hS0
                  let α := dotProduct (S *ᵥ x) x / stateNormSq (S *ᵥ x)
                  have hr : 0 ≤ stateNormSq (fun k => x k - α * (S *ᵥ x) k) := stateNormSq_nonneg _
                  have h_id : stateNormSq (fun k => x k - α * (S *ᵥ x) k) =
                      stateNormSq x - (dotProduct (S *ᵥ x) x) ^ 2 / stateNormSq (S *ᵥ x) := by
                    unfold stateNormSq dotProduct α
                    have hexp : ∀ k : Fin N, (x k - dotProduct (S *ᵥ x) x / stateNormSq (S *ᵥ x) * (S *ᵥ x) k) *
                        (x k - dotProduct (S *ᵥ x) x / stateNormSq (S *ᵥ x) * (S *ᵥ x) k) =
                        x k * x k - 2 * (dotProduct (S *ᵥ x) x / stateNormSq (S *ᵥ x)) * ((S *ᵥ x) k * x k) +
                        (dotProduct (S *ᵥ x) x / stateNormSq (S *ᵥ x)) ^ 2 * ((S *ᵥ x) k * (S *ᵥ x) k) :=
                      fun k => by ring
                    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
                    change stateNormSq x -
                        2 * (dotProduct (S *ᵥ x) x / stateNormSq (S *ᵥ x)) * dotProduct (S *ᵥ x) x +
                        (dotProduct (S *ᵥ x) x / stateNormSq (S *ᵥ x)) ^ 2 * stateNormSq (S *ᵥ x) =
                      stateNormSq x - dotProduct (S *ᵥ x) x ^ 2 / stateNormSq (S *ᵥ x)
                    field_simp [hS_pos.ne']
                    ring
                  rw [h_id] at hr
                  have hdiv : (dotProduct (S *ᵥ x) x) ^ 2 / stateNormSq (S *ᵥ x) ≤ stateNormSq x := by linarith
                  calc (dotProduct (S *ᵥ x) x) ^ 2
                      = ((dotProduct (S *ᵥ x) x) ^ 2 / stateNormSq (S *ᵥ x)) * stateNormSq (S *ᵥ x) := by
                        field_simp [hS_pos.ne']
                    _ ≤ stateNormSq x * stateNormSq (S *ᵥ x) := mul_le_mul_of_nonneg_right hdiv hS_pos.le
                    _ = stateNormSq (S *ᵥ x) * stateNormSq x := mul_comm _ _]
          linarith
        exact mul_le_mul_of_nonneg_right hSy hSx
      have h2 : stateNormSq x * stateNormSq (A *ᵥ x) ≤ 2 * stateNormSq y * stateNormSq (A *ᵥ x) := by
        nlinarith [h_gt, hA_nonneg]
      linarith
    have h_step2 : (stateNormSq x - stateNormSq (S *ᵥ x)) + 2 * stateNormSq (A *ᵥ x) =
        (stateNormSq x - stateNormSq y) + 3 * stateNormSq (A *ᵥ x) := by
      rw [hy_norm]; ring
    rw [h_step2] at h_frob_le
    have h_final : 2 * ((stateNormSq x - stateNormSq y) + 3 * stateNormSq (A *ᵥ x)) ≤
        (4 + 6 * C_A) * (stateNormSq x - stateNormSq y) := by
      linarith [hA_dom, hD_nonneg]
    exact le_trans h_frob_le h_final

#print axioms normal_symm_skew_orthogonal
#print axioms normal_antisymmetric_domination_reorganization_bound


/-! ### Section M — Désalignement mémoriel $M_n$ et estimation de type Davis–Kahan sur $\Pi(G_n)$ -/

/-- Défaut d'adaptation mémorielle : $M_n := G_n - X_n X_n^\top$. -/
noncomputable def memoryMisalignment {N : Nat} (G X : ℕ → Matrix (Fin N) (Fin N) ℝ) (n : ℕ) :
    Matrix (Fin N) (Fin N) ℝ :=
  G n - X n

/-- Identité exacte de l'incrément métrique sous récurrence hebbienne :
    $G_{n+1} - G_n = -\eta \cdot M_n$. -/
theorem metric_increment_eq_neg_eta_misalignment
    {N : Nat} (η : ℝ) (G R : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (hstep : ∀ n, G (n + 1) = (1 - η) • G n + η • R n) (n : ℕ) :
    G (n + 1) - G n = (-η) • memoryMisalignment G R n := by
  unfold memoryMisalignment
  rw [hstep n]
  ext i j
  simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Récurrence exacte du défaut mémoriel :
    $M_{n+1} = (1 - \eta) \cdot M_n + (R_n - R_{n+1})$. -/
theorem memory_misalignment_recurrence
    {N : Nat} (η : ℝ) (G R : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (hstep : ∀ n, G (n + 1) = (1 - η) • G n + η • R n) (n : ℕ) :
    memoryMisalignment G R (n + 1) = (1 - η) • memoryMisalignment G R n + (R n - R (n + 1)) := by
  unfold memoryMisalignment
  rw [hstep n]
  ext i j
  simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Estimation quantitative de type Davis–Kahan sur le projecteur spectral dominant $\Pi(G_n)$** :
    Soient $v_n$ un vecteur propre dominant unitaire de $G_n$ ($G_n v_n = \lambda_n v_n$, $\|v_n\|^2 = 1$)
    séparé du reste du spectre sur $\{v_n\}^\perp$ par un gap spectral $\delta_n > 0$, et $v_{n+1}$ un
    vecteur propre dominant unitaire de $G_{n+1}$ ($G_{n+1} v_{n+1} = \lambda_{n+1} v_{n+1}$, $\|v_{n+1}\|^2 = 1$)
    vérifiant la stabilité de valeur propre $\lambda_n - \lambda_{n+1} \le \varepsilon_n$ et le défaut de
    commutation / résidu spectral $\langle v_{n+1}, (\lambda_{n+1} I - G_n) v_{n+1} \rangle \le \varepsilon_n$.
    Alors le projecteur spectral dominant $\Pi(v_{n+1}) = v_{n+1} v_{n+1}^\top$ tourne par rapport à
    $\Pi(v_n) = v_n v_n^\top$ selon la borne quantitative exacte :
    $\delta_n \cdot \|\Pi(v_{n+1}) - \Pi(v_n)\|_F^2 \le 4 \, \varepsilon_n$. -/
theorem davis_kahan_dominant_spectral_projector_bound
    {N : Nat} (G_n : Matrix (Fin N) (Fin N) ℝ)
    (v_n v_next : Fin N → ℝ) (eig_n δ_n ε_n : ℝ)
    (hv_n_norm : dotProduct v_n v_n = 1)
    (hv_next_norm : dotProduct v_next v_next = 1)
    (_hδ_pos : 0 < δ_n)
    (heig_n : ∀ w : Fin N → ℝ, dotProduct v_n w = 0 →
      dotProduct w (G_n *ᵥ w) ≤ (eig_n - δ_n) * dotProduct w w)
    (hquad_decomp : dotProduct v_next (G_n *ᵥ v_next) =
      eig_n * (dotProduct v_n v_next) ^ 2 +
      dotProduct (v_next - (dotProduct v_n v_next) • v_n)
        (G_n *ᵥ (v_next - (dotProduct v_n v_next) • v_n)))
    (hres : eig_n - dotProduct v_next (G_n *ᵥ v_next) ≤ 2 * ε_n) :
    δ_n * matrixFrobDistSq (dominantProjector v_next) (dominantProjector v_n) ≤ 4 * ε_n := by
  have hv_n_ne : v_n ≠ 0 := by
    intro h; rw [h, dotProduct_zero] at hv_n_norm; norm_num at hv_n_norm
  have hv_next_ne : v_next ≠ 0 := by
    intro h; rw [h, dotProduct_zero] at hv_next_norm; norm_num at hv_next_norm
  set c := dotProduct v_n v_next
  set w := v_next - c • v_n
  have hw_orth : dotProduct v_n w = 0 := by
    simp [w, c, dotProduct_sub, dotProduct_smul, hv_n_norm, smul_eq_mul]
  have hw_norm : dotProduct w w = 1 - c ^ 2 := by
    have h1 : dotProduct w w = dotProduct v_next v_next - 2 * c * dotProduct v_n v_next + c ^ 2 * dotProduct v_n v_n := by
      simp only [w, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      rw [dotProduct_comm v_next v_n]
      ring
    rw [hv_next_norm, hv_n_norm] at h1
    dsimp [c] at h1 ⊢
    linarith
  have hw_bound := heig_n w hw_orth
  have h_gap_sin : δ_n * (1 - c ^ 2) ≤ 2 * ε_n := by
    have hcalc : eig_n - dotProduct v_next (G_n *ᵥ v_next) =
        eig_n * (1 - c ^ 2) - dotProduct w (G_n *ᵥ w) := by
      rw [hquad_decomp]; dsimp [c, w]; ring
    rw [hw_norm] at hw_bound
    nlinarith
  have hfrob : matrixFrobDistSq (dominantProjector v_next) (dominantProjector v_n) = 2 * (1 - c ^ 2) := by
    rw [dominantProjector_frobDistSq_eq hv_n_ne hv_next_ne]
    unfold stateNormSq
    rw [hv_next_norm, hv_n_norm, dotProduct_comm v_next v_n]
    dsimp [c]
    ring
  rw [hfrob]
  nlinarith

/-! ### Section N — Raccord dynamique du défaut mémoriel $M_n$ à la trajectoire effective `CoupledModalGenerator` -/

/-- Norme de Frobenius d'une matrice `N × N` : `‖M‖_F = √(∑ i j, (M i j)²)`. -/
noncomputable def matrixFrobNorm {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  Real.sqrt (matrixFrobDistSq M 0)

theorem matrixFrobNorm_nonneg {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    0 ≤ matrixFrobNorm M :=
  Real.sqrt_nonneg _

theorem matrixFrobDistSq_zero_eq {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    matrixFrobDistSq M 0 = ∑ i : Fin N, ∑ j : Fin N, (M i j) ^ 2 := by
  unfold matrixFrobDistSq
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp

theorem matrixFrobNorm_smul_nonneg {N : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (M : Matrix (Fin N) (Fin N) ℝ) :
    matrixFrobNorm (c • M) = c * matrixFrobNorm M := by
  unfold matrixFrobNorm
  rw [matrixFrobDistSq_zero_eq, matrixFrobDistSq_zero_eq]
  have hsum : (∑ i : Fin N, ∑ j : Fin N, ((c • M) i j) ^ 2) =
      c ^ 2 * ∑ i : Fin N, ∑ j : Fin N, (M i j) ^ 2 := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem matrixFrobNorm_add_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) :
    matrixFrobNorm (A + B) ≤ matrixFrobNorm A + matrixFrobNorm B := by
  unfold matrixFrobNorm
  rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (matrixFrobDistSq A 0) +
    Real.sqrt (matrixFrobDistSq B 0))]
  apply Real.sqrt_le_sqrt
  have hA0 : 0 ≤ matrixFrobDistSq A 0 := matrixFrobDistSq_nonneg A 0
  have hB0 : 0 ≤ matrixFrobDistSq B 0 := matrixFrobDistSq_nonneg B 0
  have h_cs : (∑ i : Fin N, ∑ j : Fin N, A i j * B i j) ^ 2 ≤
      matrixFrobDistSq A 0 * matrixFrobDistSq B 0 := by
    rw [matrixFrobDistSq_zero_eq, matrixFrobDistSq_zero_eq]
    have h_flat := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin N × Fin N))
      (fun p => A p.1 p.2) (fun p => B p.1 p.2)
    simpa only [Fintype.sum_prod_type] using h_flat
  have h_dot_le : ∑ i : Fin N, ∑ j : Fin N, A i j * B i j ≤
      Real.sqrt (matrixFrobDistSq A 0) * Real.sqrt (matrixFrobDistSq B 0) := by
    rw [← Real.sqrt_mul hA0]
    exact Real.le_sqrt_of_sq_le h_cs
  rw [matrixFrobDistSq_zero_eq (A + B)]
  have hexp : (∑ i : Fin N, ∑ j : Fin N, ((A + B) i j) ^ 2) =
      matrixFrobDistSq A 0 +
      2 * (∑ i : Fin N, ∑ j : Fin N, A i j * B i j) +
      matrixFrobDistSq B 0 := by
    rw [matrixFrobDistSq_zero_eq A, matrixFrobDistSq_zero_eq B]
    have hpt : ∀ i j : Fin N, ((A + B) i j) ^ 2 = (A i j) ^ 2 + 2 * (A i j * B i j) + (B i j) ^ 2 :=
      fun i j => by simp [Matrix.add_apply]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, add_sq, Real.sq_sqrt hA0, Real.sq_sqrt hB0]
  linarith

/-- **N1. Identités exactes du défaut mémoriel sur la trajectoire effective du Pilier XXXI** :
Pour `X n = amplitudeTraj (stateDependentPhi Ψ γ κ dt N) X₀ n` et
`G (n + 1) = hebbianCouplingStep η (G n) (X n)`, en posant `M n = memoryMisalignment G (fun k => rankOne (X k)) n`,
on a exactement pour tout `n` :
1. `G (n + 1) - G n = (-η) • M n`,
2. `M (n + 1) = (1 - η) • M n + (rankOne (X n) - rankOne (X (n + 1)))`. -/
theorem coupled_modal_memory_identities
    (Psi : PrimitiveSpinorWaveField) {gamma kappa dt η : Real} (N : Nat)
    (X₀ : ModalState N)
    (G : ℕ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (hG : ∀ n, G (n + 1) = hebbianCouplingStep η (G n)
      (amplitudeTraj (stateDependentPhi Psi gamma kappa dt N) X₀ n))
    (n : ℕ) :
    let X := amplitudeTraj (stateDependentPhi Psi gamma kappa dt N) X₀
    let R := fun k => rankOne (X k)
    G (n + 1) - G n = (-η) • memoryMisalignment G R n ∧
    memoryMisalignment G R (n + 1) =
      (1 - η) • memoryMisalignment G R n + (R n - R (n + 1)) := by
  have hstep : ∀ k, G (k + 1) =
      (1 - η) • G k + η • rankOne (amplitudeTraj (stateDependentPhi Psi gamma kappa dt N) X₀ k) := by
    intro k
    simpa [hebbianCouplingStep] using hG k
  exact ⟨metric_increment_eq_neg_eta_misalignment η G _ hstep n,
         memory_misalignment_recurrence η G _ hstep n⟩

/-- **N2. Contrôle de l'injection mémorielle par la dissipation à un pas** :
Pour `x` évoluant vers `y = stepAmplitudes phi x` sous contraction modale `0 ≤ phi x k ≤ 1`
et `D = totalEnergy x - totalEnergy y`, on a :
`‖rankOne x - rankOne y‖_F² ≤ 2 * D² + 4 * totalEnergy x * D`. -/
theorem rankOne_diff_frobNormSq_le
    {N : ℕ} (x : ModalState N) (phi : ModalState N → Fin (N + 1) → ℝ)
    (hφ0 : ∀ k, 0 ≤ phi x k) (hφ1 : ∀ k, phi x k ≤ 1) :
    let y := stepAmplitudes phi x
    let D := totalEnergy x - totalEnergy y
    matrixFrobDistSq (rankOne x - rankOne y) 0 ≤ 2 * D ^ 2 + 4 * totalEnergy x * D := by
  dsimp only
  set y := stepAmplitudes phi x
  set D := totalEnergy x - totalEnergy y
  have hx_nonneg : 0 ≤ stateNormSq x := stateNormSq_nonneg x
  have hy_nonneg : 0 ≤ stateNormSq y := stateNormSq_nonneg y
  have hy_le_dot : stateNormSq y ≤ dotProduct y x := by
    unfold stateNormSq dotProduct y stepAmplitudes
    refine Finset.sum_le_sum fun k _ => ?_
    have hsq : phi x k * phi x k ≤ phi x k := by nlinarith [hφ0 k, hφ1 k]
    have hxx : 0 ≤ x k * x k := mul_self_nonneg (x k)
    calc (phi x k * x k) * (phi x k * x k)
        = (phi x k * phi x k) * (x k * x k) := by ring
      _ ≤ phi x k * (x k * x k) := mul_le_mul_of_nonneg_right hsq hxx
      _ = phi x k * x k * x k := by ring
  have hdot_le_x : dotProduct y x ≤ stateNormSq x := by
    unfold stateNormSq dotProduct y stepAmplitudes
    refine Finset.sum_le_sum fun k _ => ?_
    have hxx : 0 ≤ x k * x k := mul_self_nonneg (x k)
    calc phi x k * x k * x k = phi x k * (x k * x k) := by ring
      _ ≤ 1 * (x k * x k) := mul_le_mul_of_nonneg_right (hφ1 k) hxx
      _ = x k * x k := one_mul _
  have hy_le_x : stateNormSq y ≤ stateNormSq x := le_trans hy_le_dot hdot_le_x
  have h_id : matrixFrobDistSq (rankOne x - rankOne y) 0 =
      stateNormSq x ^ 2 + stateNormSq y ^ 2 - 2 * (dotProduct y x) ^ 2 := by
    rw [matrixFrobDistSq_zero_eq]
    have hexp : ∀ i j : Fin (N + 1), ((rankOne x - rankOne y) i j) ^ 2 =
        (x i * x i) * (x j * x j) + (y i * y i) * (y j * y j) -
        2 * ((y i * x i) * (y j * x j)) := by
      intro i j
      simp [Matrix.sub_apply, rankOne]
      ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [stateNormSq, dotProduct, sq, Finset.sum_mul]
  have hy2_le_dot2 : stateNormSq y ^ 2 ≤ (dotProduct y x) ^ 2 := by
    rw [sq, sq]
    exact mul_self_le_mul_self hy_nonneg hy_le_dot
  rw [h_id, ← stateNormSq_eq_totalEnergy x]
  have hD_eq : D = stateNormSq x - stateNormSq y := by
    rw [stateNormSq_eq_totalEnergy x, stateNormSq_eq_totalEnergy y]
  have hD_nonneg : 0 ≤ D := by linarith
  have h1 : stateNormSq x ^ 2 + stateNormSq y ^ 2 - 2 * (dotProduct y x) ^ 2 ≤
      stateNormSq x ^ 2 - stateNormSq y ^ 2 := by linarith
  have h2 : stateNormSq x ^ 2 - stateNormSq y ^ 2 ≤ 2 * stateNormSq x * D := by
    rw [hD_eq]
    nlinarith [hy_nonneg, hy_le_x]
  nlinarith [sq_nonneg D]

/-- **N3. Borne à un pas du défaut mémoriel `‖M_{n+1}‖_F`** :
Sous `0 ≤ η ≤ 1`, pour la trajectoire effective `X` de `CoupledModalGenerator` et la mémoire
hebbienne `G`, le défaut mémoriel `M_n = G_n - rankOne (X n)` satisfait :
`‖M_{n+1}‖_F ≤ (1 - η) * ‖M_n‖_F + √(2 D_n² + 4 totalEnergy (X n) D_n)`. -/
theorem coupled_modal_memory_misalignment_step_bound
    (Psi : PrimitiveSpinorWaveField) {gamma kappa dt η : Real} (N : Nat)
    (hgamma : 0 < gamma) (hkappa : 0 < kappa) (hdt : 0 < dt)
    (_hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (X₀ : ModalState N)
    (G : ℕ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (hG : ∀ n, G (n + 1) = hebbianCouplingStep η (G n)
      (amplitudeTraj (stateDependentPhi Psi gamma kappa dt N) X₀ n))
    (n : ℕ) :
    let phi := stateDependentPhi Psi gamma kappa dt N
    let X := amplitudeTraj phi X₀
    let M := memoryMisalignment G (fun k => rankOne (X k))
    let Dn := totalDissipation phi (X n)
    matrixFrobNorm (M (n + 1)) ≤
      (1 - η) * matrixFrobNorm (M n) + Real.sqrt (2 * Dn ^ 2 + 4 * totalEnergy (X n) * Dn) := by
  dsimp only
  set phi := stateDependentPhi Psi gamma kappa dt N
  set X := amplitudeTraj phi X₀
  set M := memoryMisalignment G (fun k => rankOne (X k))
  set Dn := totalDissipation phi (X n)
  have h_id := (coupled_modal_memory_identities Psi N X₀ G hG n).2
  have h1η : 0 ≤ 1 - η := sub_nonneg.mpr hη1
  have h_tri : matrixFrobNorm (M (n + 1)) ≤
      matrixFrobNorm ((1 - η) • M n) + matrixFrobNorm (rankOne (X n) - rankOne (X (n + 1))) := by
    dsimp [M]
    rw [h_id]
    exact matrixFrobNorm_add_le _ _
  rw [matrixFrobNorm_smul_nonneg h1η] at h_tri
  have hφ0 : ∀ k, 0 ≤ phi (X n) k := fun k =>
    (state_dependent_phi_contractive Psi gamma kappa dt N hgamma hkappa hdt (X n) k).1.le
  have hφ1 : ∀ k, phi (X n) k ≤ 1 := fun k =>
    (state_dependent_phi_contractive Psi gamma kappa dt N hgamma hkappa hdt (X n) k).2.1.le
  have h_bal := coupled_energy_balance_step phi X₀ n
  have hDn_eq : Dn = totalEnergy (X n) - totalEnergy (X (n + 1)) := by
    dsimp [Dn, X]
    linarith
  have h_inj_sq : matrixFrobDistSq (rankOne (X n) - rankOne (X (n + 1))) 0 ≤
      2 * Dn ^ 2 + 4 * totalEnergy (X n) * Dn := by
    have h0 := rankOne_diff_frobNormSq_le (X n) phi hφ0 hφ1
    dsimp only at h0
    change matrixFrobDistSq (rankOne (X n) - rankOne (X (n + 1))) 0 ≤
      2 * (totalEnergy (X n) - totalEnergy (X (n + 1))) ^ 2 +
      4 * totalEnergy (X n) * (totalEnergy (X n) - totalEnergy (X (n + 1))) at h0
    rwa [← hDn_eq] at h0
  have h_inj : matrixFrobNorm (rankOne (X n) - rankOne (X (n + 1))) ≤
      Real.sqrt (2 * Dn ^ 2 + 4 * totalEnergy (X n) * Dn) := by
    unfold matrixFrobNorm
    exact Real.sqrt_le_sqrt h_inj_sq
  linarith

/-- **N4. Borne cumulative du défaut mémoriel `‖M_n‖_F` (Relaxation + Injection dissipative)** :
Pour tout `n : ℕ`, sous `0 ≤ η ≤ 1` et la dynamique de `CoupledModalGenerator` :
`‖M_n‖_F ≤ (1 - η)^n * ‖M_0‖_F + ∑ k ∈ Finset.range n, (1 - η)^(n - 1 - k) * √(2 D_k² + 4 totalEnergy (X k) D_k)`. -/
theorem coupled_modal_memory_misalignment_cumulative_bound
    (Psi : PrimitiveSpinorWaveField) {gamma kappa dt η : Real} (N : Nat)
    (hgamma : 0 < gamma) (hkappa : 0 < kappa) (hdt : 0 < dt)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (X₀ : ModalState N)
    (G : ℕ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (hG : ∀ n, G (n + 1) = hebbianCouplingStep η (G n)
      (amplitudeTraj (stateDependentPhi Psi gamma kappa dt N) X₀ n))
    (n : ℕ) :
    let phi := stateDependentPhi Psi gamma kappa dt N
    let X := amplitudeTraj phi X₀
    let M := memoryMisalignment G (fun k => rankOne (X k))
    let g := fun k => Real.sqrt (2 * totalDissipation phi (X k) ^ 2 +
      4 * totalEnergy (X k) * totalDissipation phi (X k))
    matrixFrobNorm (M n) ≤
      (1 - η) ^ n * matrixFrobNorm (M 0) +
      ∑ k ∈ Finset.range n, (1 - η) ^ (n - 1 - k) * g k := by
  dsimp only
  set phi := stateDependentPhi Psi gamma kappa dt N
  set X := amplitudeTraj phi X₀
  set M := memoryMisalignment G (fun k => rankOne (X k))
  set g := fun k => Real.sqrt (2 * totalDissipation phi (X k) ^ 2 +
    4 * totalEnergy (X k) * totalDissipation phi (X k))
  have h1η : 0 ≤ 1 - η := sub_nonneg.mpr hη1
  induction n with
  | zero =>
    simp
  | succ m ih =>
    have hstep := coupled_modal_memory_misalignment_step_bound Psi N hgamma hkappa hdt hη0 hη1 X₀ G hG m
    have hmul : (1 - η) * matrixFrobNorm (M m) ≤
        (1 - η) ^ (m + 1) * matrixFrobNorm (M 0) +
        ∑ k ∈ Finset.range m, (1 - η) ^ (m - k) * g k := by
      calc (1 - η) * matrixFrobNorm (M m)
          ≤ (1 - η) * ((1 - η) ^ m * matrixFrobNorm (M 0) +
              ∑ k ∈ Finset.range m, (1 - η) ^ (m - 1 - k) * g k) :=
            mul_le_mul_of_nonneg_left ih h1η
        _ = (1 - η) ^ (m + 1) * matrixFrobNorm (M 0) +
            ∑ k ∈ Finset.range m, (1 - η) * ((1 - η) ^ (m - 1 - k) * g k) := by
            rw [mul_add, Finset.mul_sum]; ring_nf
        _ = (1 - η) ^ (m + 1) * matrixFrobNorm (M 0) +
            ∑ k ∈ Finset.range m, (1 - η) ^ (m - k) * g k := by
            congr 1
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk_lt : k < m := Finset.mem_range.mp hk
            have hexp : m - k = (m - 1 - k) + 1 := by omega
            rw [hexp, pow_succ']
            ring
    have hsum_succ : ∑ k ∈ Finset.range (m + 1), (1 - η) ^ (m - k) * g k =
        (∑ k ∈ Finset.range m, (1 - η) ^ (m - k) * g k) + g m := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
    simp only [Nat.add_sub_cancel]
    linarith

#print axioms matrixFrobNorm_nonneg
#print axioms matrixFrobNorm_add_le
#print axioms coupled_modal_memory_identities
#print axioms rankOne_diff_frobNormSq_le
#print axioms coupled_modal_memory_misalignment_step_bound
#print axioms coupled_modal_memory_misalignment_cumulative_bound

/-! ### Section O — Raccord spectral dominant $\Pi(G_n)$ de la géométrie hebbienne -/

/-- **O1. Borne de Cauchy–Schwarz pour une forme quadratique matricielle** :
`|dotProduct u (A *ᵥ u)| ≤ dotProduct u u * matrixFrobNorm A`. -/
theorem abs_quadForm_le_normSq_mul_frobNorm
    {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (u : Fin N → ℝ) :
    |dotProduct u (A *ᵥ u)| ≤ dotProduct u u * matrixFrobNorm A := by
  have hu_nonneg : 0 ≤ dotProduct u u := stateNormSq_nonneg u
  have hA_nonneg : 0 ≤ matrixFrobDistSq A 0 := matrixFrobDistSq_nonneg A 0
  have h_id : dotProduct u (A *ᵥ u) =
      ∑ p : Fin N × Fin N, (u p.1 * u p.2) * A p.1 p.2 := by
    rw [Fintype.sum_prod_type]
    unfold dotProduct
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have h_u2 : (∑ p : Fin N × Fin N, (u p.1 * u p.2) ^ 2) = (dotProduct u u) ^ 2 := by
    rw [Fintype.sum_prod_type]
    unfold dotProduct
    have hpt : ∀ i j : Fin N, (u i * u j) ^ 2 = (u i * u i) * (u j * u j) := fun i j => by ring
    simp_rw [hpt, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  have h_cs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin N × Fin N))
    (fun p => u p.1 * u p.2) (fun p => A p.1 p.2)
  rw [← h_id, h_u2] at h_cs
  have hA_eq : (∑ p : Fin N × Fin N, (A p.1 p.2) ^ 2) = matrixFrobDistSq A 0 := by
    rw [Fintype.sum_prod_type, matrixFrobDistSq_zero_eq]
  rw [hA_eq] at h_cs
  have h_sq : (dotProduct u (A *ᵥ u)) ^ 2 ≤ (dotProduct u u * matrixFrobNorm A) ^ 2 := by
    rw [mul_pow]
    unfold matrixFrobNorm
    rw [Real.sq_sqrt hA_nonneg]
    exact h_cs
  exact abs_le.mpr (abs_le_of_sq_le_sq' h_sq (mul_nonneg hu_nonneg (matrixFrobNorm_nonneg A)))

/-- **O2. Préservation de la symétrie de `G_n` le long de la dynamique hebbienne** :
Si `G₀ᵀ = G₀`, alors `(G n)ᵀ = G n` pour tout `n`. -/
theorem hebbian_symm_preserved
    {N : ℕ} (η : ℝ) (G : ℕ → Matrix (Fin N) (Fin N) ℝ) (X : ℕ → Fin N → ℝ)
    (hG0 : (G 0)ᵀ = G 0)
    (hG : ∀ n, G (n + 1) = hebbianCouplingStep η (G n) (X n)) :
    ∀ n, (G n)ᵀ = G n := by
  intro n
  induction n with
  | zero => exact hG0
  | succ k ih =>
    rw [hG k]
    unfold hebbianCouplingStep
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, ih, rankOne_transpose]

/-- **O3. Décomposition quadratique automatique pour une matrice symétrique** :
Si `Gᵀ = G` et `G *ᵥ v = eig • v` (`dotProduct v v = 1`), alors pour tout `u` :
`⟨u, G u⟩ = eig · ⟨v, u⟩² + ⟨u - ⟨v, u⟩ v, G (u - ⟨v, u⟩ v)⟩`. -/
theorem symm_eigenvector_quad_decomp
    {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (v u : Fin N → ℝ) (eig : ℝ)
    (hG : Gᵀ = G) (hv_norm : dotProduct v v = 1) (hGv : G *ᵥ v = eig • v) :
    dotProduct u (G *ᵥ u) =
      eig * (dotProduct v u) ^ 2 +
      dotProduct (u - (dotProduct v u) • v)
        (G *ᵥ (u - (dotProduct v u) • v)) := by
  set c := dotProduct v u
  set w := u - c • v
  have hu_eq : u = c • v + w := by
    ext i; simp [w]
  have hw_orth : dotProduct v w = 0 := by
    simp [w, c, dotProduct_sub, dotProduct_smul, hv_norm, smul_eq_mul]
  have hGw_orth : dotProduct v (G *ᵥ w) = 0 := by
    have h_adj : dotProduct v (G *ᵥ w) = dotProduct (Gᵀ *ᵥ v) w := by
      unfold dotProduct
      simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h_adj, hG, hGv, smul_dotProduct, smul_eq_mul, hw_orth, mul_zero]
  have hwGv : dotProduct w (G *ᵥ v) = 0 := by
    rw [hGv, dotProduct_smul, smul_eq_mul, dotProduct_comm w v, hw_orth, mul_zero]
  have hvGv : dotProduct v (G *ᵥ v) = eig := by
    rw [hGv, dotProduct_smul, smul_eq_mul, hv_norm, mul_one]
  conv_lhs => rw [hu_eq]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      dotProduct_add, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
      hvGv, hGw_orth, hwGv]
  simp only [smul_eq_mul, mul_zero, add_zero, zero_add]
  ring

/-- **O4. Borne quantitative de rotation du projecteur spectral dominant `Π(G_n)` par `‖M_n‖_F`** :
Sous `0 ≤ η`, si `G_n` est symétrique (`(G n)ᵀ = G n`), `v_n` est un vecteur propre unitaire
dominant de `G_n` (`G_n v_n = λ_n v_n`, gap `δ_n > 0` sur `{v_n}⊥`), et `v_{n+1}` est un
vecteur unitaire maximisant le quotient de Rayleigh de `G_{n+1}` (`⟨v_n, G_{n+1} v_n⟩ ≤ ⟨v_{n+1}, G_{n+1} v_{n+1}⟩`),
alors la rotation du projecteur spectral dominant vérifie :
`δ_n · ‖Π(v_{n+1}) - Π(v_n)‖_F² ≤ 4 · η · ‖M_n‖_F`. -/
theorem hebbian_dominant_projector_rotation_of_misalignment
    {N : ℕ} (η : ℝ) (hη : 0 ≤ η)
    (G : ℕ → Matrix (Fin N) (Fin N) ℝ) (R : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (hstep : ∀ n, G (n + 1) = (1 - η) • G n + η • R n)
    (n : ℕ) (hGn_symm : (G n)ᵀ = G n)
    (v_n v_next : Fin N → ℝ) (eig_n δ_n : ℝ)
    (hv_n_norm : dotProduct v_n v_n = 1)
    (hv_next_norm : dotProduct v_next v_next = 1)
    (hδ_pos : 0 < δ_n)
    (hGv_n : G n *ᵥ v_n = eig_n • v_n)
    (hgap_n : ∀ w : Fin N → ℝ, dotProduct v_n w = 0 →
      dotProduct w (G n *ᵥ w) ≤ (eig_n - δ_n) * dotProduct w w)
    (hmax_next : dotProduct v_n (G (n + 1) *ᵥ v_n) ≤
      dotProduct v_next (G (n + 1) *ᵥ v_next)) :
    δ_n * matrixFrobDistSq (dominantProjector v_next) (dominantProjector v_n) ≤
      4 * η * matrixFrobNorm (memoryMisalignment G R n) := by
  have hinc := metric_increment_eq_neg_eta_misalignment η G R hstep n
  have h_inc_norm : matrixFrobNorm (G (n + 1) - G n) =
      η * matrixFrobNorm (memoryMisalignment G R n) := by
    rw [hinc]
    unfold matrixFrobNorm
    rw [matrixFrobDistSq_zero_eq, matrixFrobDistSq_zero_eq]
    have hsum : (∑ i : Fin N, ∑ j : Fin N, (((-η) • memoryMisalignment G R n) i j) ^ 2) =
        η ^ 2 * ∑ i : Fin N, ∑ j : Fin N, (memoryMisalignment G R n i j) ^ 2 := by
      have hpt : ∀ i j : Fin N, (((-η) • memoryMisalignment G R n) i j) ^ 2 =
          η ^ 2 * (memoryMisalignment G R n i j) ^ 2 := fun i j => by
        simp [Matrix.smul_apply, smul_eq_mul]; ring
      simp_rw [hpt, ← Finset.mul_sum]
    rw [hsum, Real.sqrt_mul (sq_nonneg η), Real.sqrt_sq hη]
  have h1 : eig_n - dotProduct v_n (G (n + 1) *ᵥ v_n) ≤
      η * matrixFrobNorm (memoryMisalignment G R n) := by
    have heig_eq : eig_n = dotProduct v_n (G n *ᵥ v_n) := by
      rw [hGv_n, dotProduct_smul, smul_eq_mul, hv_n_norm, mul_one]
    have h_diff : dotProduct v_n (G n *ᵥ v_n) - dotProduct v_n (G (n + 1) *ᵥ v_n) =
        -dotProduct v_n ((G (n + 1) - G n) *ᵥ v_n) := by
      rw [Matrix.sub_mulVec, dotProduct_sub]; ring
    have h_cs := abs_quadForm_le_normSq_mul_frobNorm (G (n + 1) - G n) v_n
    rw [hv_n_norm, one_mul, h_inc_norm] at h_cs
    have h_abs := (abs_le.mp h_cs).1
    linarith
  have h2 : dotProduct v_next (G (n + 1) *ᵥ v_next) - dotProduct v_next (G n *ᵥ v_next) ≤
      η * matrixFrobNorm (memoryMisalignment G R n) := by
    have h_diff : dotProduct v_next (G (n + 1) *ᵥ v_next) - dotProduct v_next (G n *ᵥ v_next) =
        dotProduct v_next ((G (n + 1) - G n) *ᵥ v_next) := by
      rw [Matrix.sub_mulVec, dotProduct_sub]
    have h_cs := abs_quadForm_le_normSq_mul_frobNorm (G (n + 1) - G n) v_next
    rw [hv_next_norm, one_mul, h_inc_norm] at h_cs
    have h_abs := (abs_le.mp h_cs).2
    linarith
  have hres : eig_n - dotProduct v_next (G n *ᵥ v_next) ≤
      2 * (η * matrixFrobNorm (memoryMisalignment G R n)) := by
    linarith
  have hquad := symm_eigenvector_quad_decomp (G n) v_n v_next eig_n hGn_symm hv_n_norm hGv_n
  have hdk := davis_kahan_dominant_spectral_projector_bound (G n) v_n v_next eig_n δ_n
    (η * matrixFrobNorm (memoryMisalignment G R n))
    hv_n_norm hv_next_norm hδ_pos hgap_n hquad hres
  linarith

/-- **O5. Loi Quantitative Complète de Rotation de la Géométrie Hebbienne (Raccord Final)** :
En combinant la borne Davis–Kahan sur `Π(G_n)` (Théorème O4) et la borne cumulative du
défaut mémoriel `‖M_n‖_F` sur la trajectoire effective `X` de `CoupledModalGenerator` (Théorème N4),
pour `0 ≤ η ≤ 1`, `γ, κ, dt > 0` et `G₀ᵀ = G₀` :
`δ_n · ‖Π(v_{n+1}) - Π(v_n)‖_F² ≤ 4η · ((1 - η)^n ‖M₀‖_F + ∑_{k<n} (1 - η)^{n-1-k} √(2 D_k² + 4 ‖X_k‖² D_k))`. -/
theorem coupled_modal_dominant_projector_rotation_law
    (Psi : PrimitiveSpinorWaveField) {gamma kappa dt η : Real} (N : Nat)
    (hgamma : 0 < gamma) (hkappa : 0 < kappa) (hdt : 0 < dt)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (X₀ : ModalState N)
    (G : ℕ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (hG0 : (G 0)ᵀ = G 0)
    (hG : ∀ n, G (n + 1) = hebbianCouplingStep η (G n)
      (amplitudeTraj (stateDependentPhi Psi gamma kappa dt N) X₀ n))
    (n : ℕ) (v_n v_next : Fin (N + 1) → ℝ) (eig_n δ_n : ℝ)
    (hv_n_norm : dotProduct v_n v_n = 1)
    (hv_next_norm : dotProduct v_next v_next = 1)
    (hδ_pos : 0 < δ_n)
    (hGv_n : G n *ᵥ v_n = eig_n • v_n)
    (hgap_n : ∀ w : Fin (N + 1) → ℝ, dotProduct v_n w = 0 →
      dotProduct w (G n *ᵥ w) ≤ (eig_n - δ_n) * dotProduct w w)
    (hmax_next : dotProduct v_n (G (n + 1) *ᵥ v_n) ≤
      dotProduct v_next (G (n + 1) *ᵥ v_next)) :
    let phi := stateDependentPhi Psi gamma kappa dt N
    let X := amplitudeTraj phi X₀
    let M := memoryMisalignment G (fun k => rankOne (X k))
    let g := fun k => Real.sqrt (2 * totalDissipation phi (X k) ^ 2 +
      4 * totalEnergy (X k) * totalDissipation phi (X k))
    δ_n * matrixFrobDistSq (dominantProjector v_next) (dominantProjector v_n) ≤
      4 * η * ((1 - η) ^ n * matrixFrobNorm (M 0) +
        ∑ k ∈ Finset.range n, (1 - η) ^ (n - 1 - k) * g k) := by
  dsimp only
  set phi := stateDependentPhi Psi gamma kappa dt N
  set X := amplitudeTraj phi X₀
  have hstep : ∀ k, G (k + 1) = (1 - η) • G k + η • rankOne (X k) := fun k => by
    simpa [hebbianCouplingStep] using hG k
  have hGn_symm : (G n)ᵀ = G n := hebbian_symm_preserved η G X hG0 hG n
  have hrot := hebbian_dominant_projector_rotation_of_misalignment η hη0 G (fun k => rankOne (X k))
    hstep n hGn_symm v_n v_next eig_n δ_n hv_n_norm hv_next_norm hδ_pos hGv_n hgap_n hmax_next
  have hcum := coupled_modal_memory_misalignment_cumulative_bound Psi N
    hgamma hkappa hdt hη0 hη1 X₀ G hG n
  have h4η : 0 ≤ 4 * η := by linarith
  have hmul := mul_le_mul_of_nonneg_left hcum h4η
  linarith

#print axioms abs_quadForm_le_normSq_mul_frobNorm
#print axioms hebbian_symm_preserved
#print axioms symm_eigenvector_quad_decomp
#print axioms hebbian_dominant_projector_rotation_of_misalignment
#print axioms coupled_modal_dominant_projector_rotation_law

end CoupledModalConnection

end MCDS.AutonomousSpectralEmergenceBridge

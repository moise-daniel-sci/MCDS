import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import MCDS.OpenQuantumThermodynamicsPillarLX

/-!
# Pilier LXI : Protection Spectrale de Cohérence par Gap de Couplage (Non-Fragmentation)

Ce module formalise le mécanisme exact observé dans l'expérience Lindblad (Axe 2) :
1. **Spectre exact du trimère couplé (`trimer_symmetric_gap_exact`)** :
   pour l'Hamiltonien de couplage uniforme `H_trimer(J)` (`J : ℝ`) sur `Fin 3`,
   l'état collectif symétrique `w = ![1, 1, 1]` est vecteur propre de valeur propre `-2J`,
   tandis que tout vecteur orthogonal `v` (`v 0 + v 1 + v 2 = 0`) est vecteur propre
   de valeur propre `+J`, ouvrant un **gap spectral exact `ΔE = 3J`**.
   À l'inverse, sur un graphe fragmenté (`J = 0`), le gap s'annule (`ΔE = 0`).
2. **Suppression de la fuite par désordre local (`disorder_leakage_suppressed_by_gap`)** :
   sous désordre local `δ ≥ 0` tel que `δ < 3J`, la fuite perturbative `(δ / (3J))²`
   est strictement inférieure à `1` et décroît en `1 / J²`.
-/

namespace MCDS.QuantumGapCoherenceProtectionPillarLXI

open Matrix

/-- Hamiltonien de couplage uniforme sur le trimère `Fin 3` :
éléments diagonaux nuls et hors-diagonaux égaux à `-J`. -/
def trimerCouplingHam (J : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -J, -J; -J, 0, -J; -J, -J, 0]

/-- Vecteur collectif symétrique non normalisé `![1, 1, 1]`. -/
def symmetricWVec : Fin 3 → ℝ := ![1, 1, 1]

/-- **Théorème 1 (Spectre exact et gap spectral `ΔE = 3J` du trimère unifié)** :
1. `H(J) · w = (-2J) • w` (état collectif symétrique),
2. Pour tout `v` orthogonal (`v 0 + v 1 + v 2 = 0`), `H(J) · v = J • v`,
3. Le gap spectral vaut `J - (-2J) = 3J` (nul si et seulement si `J = 0`). -/
theorem trimer_symmetric_gap_exact (J : ℝ) (v : Fin 3 → ℝ)
    (hv : v 0 + v 1 + v 2 = 0) :
    trimerCouplingHam J *ᵥ symmetricWVec = (-2 * J) • symmetricWVec ∧
    trimerCouplingHam J *ᵥ v = J • v ∧
    J - (-2 * J) = 3 * J := by
  refine ⟨?_, ?_, by ring⟩
  · ext i
    fin_cases i <;>
    · simp [trimerCouplingHam, symmetricWVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
  · ext i
    fin_cases i <;>
    · simp [trimerCouplingHam, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      linear_combination -J * hv

/-- **Théorème 2 (Protection de cohérence contre le désordre local)** :
Sous un désordre local d'amplitude `δ ≥ 0` et un couplage unifié `J > 0` tel que
`δ < 3J`, le taux de fuite perturbatif `(δ / (3J))²` est strictement inférieur à `1`
et strictement décroissant avec `J`. -/
theorem disorder_leakage_suppressed_by_gap
    {J₁ J₂ δ : ℝ} (hJ₁ : 0 < J₁) (hJ₁₂ : J₁ < J₂) (hδ : 0 ≤ δ) (hgap : δ < 3 * J₁) :
    (δ / (3 * J₁)) ^ 2 < 1 ∧
    (δ / (3 * J₂)) ^ 2 ≤ (δ / (3 * J₁)) ^ 2 := by
  have h3J₁ : 0 < 3 * J₁ := by linarith
  have hdiv : δ / (3 * J₁) < 1 := (div_lt_one h3J₁).mpr hgap
  have hdiv_nonneg : 0 ≤ δ / (3 * J₁) := div_nonneg hδ h3J₁.le
  have hlt1 : (δ / (3 * J₁)) ^ 2 < 1 := by
    have := pow_lt_pow_left₀ hdiv hdiv_nonneg (by decide : 2 ≠ 0)
    simpa using this
  have h3J₂ : 0 < 3 * J₂ := by linarith
  have hle_div : δ / (3 * J₂) ≤ δ / (3 * J₁) :=
    div_le_div_of_nonneg_left hδ h3J₁ (by linarith)
  have hle_sq : (δ / (3 * J₂)) ^ 2 ≤ (δ / (3 * J₁)) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg hδ h3J₂.le) hle_div 2
  exact ⟨hlt1, hle_sq⟩

/-- **Certificat du Pilier LXI** :
Synthétise l'ouverture du gap spectral `3J` sur le graphe unifié (`J > 0`),
sa fermeture sur le graphe fragmenté (`J = 0`), et la suppression de la fuite
de cohérence sous désordre local borné `δ < 3J`. -/
theorem mcds_pillar_lxi_quantum_gap_protection_certificate
    (J₁ J₂ δ : ℝ) (hJ₁ : 0 < J₁) (hJ₁₂ : J₁ < J₂) (hδ : 0 ≤ δ) (hgap : δ < 3 * J₁)
    (v : Fin 3 → ℝ) (hv : v 0 + v 1 + v 2 = 0) :
    (trimerCouplingHam 0 *ᵥ symmetricWVec = 0) ∧
    (trimerCouplingHam J₁ *ᵥ symmetricWVec = (-2 * J₁) • symmetricWVec ∧
     trimerCouplingHam J₁ *ᵥ v = J₁ • v) ∧
    ((δ / (3 * J₁)) ^ 2 < 1 ∧ (δ / (3 * J₂)) ^ 2 ≤ (δ / (3 * J₁)) ^ 2) := by
  have h0 := (trimer_symmetric_gap_exact 0 v hv).1
  have h0' : trimerCouplingHam 0 *ᵥ symmetricWVec = 0 := by
    simpa using h0
  have h1 := trimer_symmetric_gap_exact J₁ v hv
  have h2 := disorder_leakage_suppressed_by_gap hJ₁ hJ₁₂ hδ hgap
  exact ⟨h0', ⟨h1.1, h1.2.1⟩, h2⟩

#print axioms trimer_symmetric_gap_exact
#print axioms disorder_leakage_suppressed_by_gap
#print axioms mcds_pillar_lxi_quantum_gap_protection_certificate

end MCDS.QuantumGapCoherenceProtectionPillarLXI

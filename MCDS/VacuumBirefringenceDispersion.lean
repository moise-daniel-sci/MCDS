import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import MCDS.BerryMaxwellInhomogeneous

namespace MCDS.VacuumBirefringenceDispersion

open Real
open MCDS.BerryMaxwellInhomogeneous

/-!
# Pilier XXV : Biréfringence du Vide Actif & Contraintes Multi-Messagers (GW170817)

Ce module prolonge `MCDS.BerryMaxwellInhomogeneous` (action électromagnétique effective
d'ordre 4 paramétrée par `(α₄, β₄)`) en dérivant :
1. **Les indices de réfraction polarisés du vide actif** `n_par(B₀) = √(1 + 2 α₄ B₀²)`
   et `n_perp(B₀) = √(1 + 2 β₄ B₀²)` dans un champ magnétique de fond `B₀`,
2. **La sous-luminalité causale (`v_phase ≤ c`)** pour tous couplages positifs `α₄, β₄ ≥ 0`
   et la **biréfringence stricte** `n_par ≠ n_perp` dès que `α₄ ≠ β₄` et `B₀ ≠ 0`,
3. **La borne expérimentale multi-messagers (type GW170817)** :
   `n_par(B₀) - 1 ≤ δ_GW → α₄ ≤ δ_GW (2 + δ_GW) / (2 B₀²)`.
-/

-- ============================================================================
-- 1. INDICES DE RÉFRACTION POLARISÉS & CAUSALITÉ SOUS-LUMINALE
-- ============================================================================

/-- Carré de l'indice de réfraction effectif pour le mode parallèle (`E_onde ∥ B₀`) :
      `n_par²(α₄, B₀) = 1 + 2 α₄ B₀²`. -/
def parallelRefractiveIndexSq (α₄ B₀ : ℝ) : ℝ :=
  1 + 2 * α₄ * B₀ ^ 2

/-- Carré de l'indice de réfraction effectif pour le mode perpendiculaire (`E_onde ⊥ B₀`) :
      `n_perp²(β₄, B₀) = 1 + 2 β₄ B₀²`. -/
def perpRefractiveIndexSq (β₄ B₀ : ℝ) : ℝ :=
  1 + 2 * β₄ * B₀ ^ 2

/-- Indice de réfraction effectif parallèle `n_par = √(1 + 2 α₄ B₀²)`. -/
noncomputable def parallelRefractiveIndex (α₄ B₀ : ℝ) : ℝ :=
  Real.sqrt (parallelRefractiveIndexSq α₄ B₀)

/-- Indice de réfraction effectif perpendiculaire `n_perp = √(1 + 2 β₄ B₀²)`. -/
noncomputable def perpRefractiveIndex (β₄ B₀ : ℝ) : ℝ :=
  Real.sqrt (perpRefractiveIndexSq β₄ B₀)

/-- Vitesse de phase normalisée `v_phase / c = 1 / n`. -/
noncomputable def normalizedPhaseVelocity (n : ℝ) : ℝ :=
  1 / n

/-- **Théorème 1 (Causalité sous-luminale et biréfringence du vide actif)** :
    Pour tous couplages quartiques `α₄ ≥ 0`, `β₄ ≥ 0` et tout champ de fond `B₀ : ℝ` :
      1. **Causalité relativiste :** `1 ≤ n_par(B₀)` et `1 ≤ n_perp(B₀)`, d'où
         `0 < v_phase ≤ 1` (aucune propagation supraluminique),
      2. **Écart biréfringent quadratique :**
         `n_par(B₀)² - n_perp(B₀)² = 2 * (α₄ - β₄) * B₀²`,
      3. **Biréfringence stricte :** Si `B₀ ≠ 0` et `α₄ < β₄`, alors
         `n_par(B₀) < n_perp(B₀)` (décalage de phase entre polarisations orthogonales). -/
theorem vacuum_birefringence_and_causality
    (α₄ β₄ B₀ : ℝ) (hα : 0 ≤ α₄) (hβ : 0 ≤ β₄) :
    (1 ≤ parallelRefractiveIndex α₄ B₀ ∧
     1 ≤ perpRefractiveIndex β₄ B₀ ∧
     0 < normalizedPhaseVelocity (parallelRefractiveIndex α₄ B₀) ∧
     normalizedPhaseVelocity (parallelRefractiveIndex α₄ B₀) ≤ 1) ∧
    (parallelRefractiveIndex α₄ B₀) ^ 2 - (perpRefractiveIndex β₄ B₀) ^ 2 =
      2 * (α₄ - β₄) * B₀ ^ 2 ∧
    (B₀ ≠ 0 → α₄ < β₄ → parallelRefractiveIndex α₄ B₀ < perpRefractiveIndex β₄ B₀) := by
  have h_sq_par_ge : 1 ≤ parallelRefractiveIndexSq α₄ B₀ := by
    unfold parallelRefractiveIndexSq
    have h1 : 0 ≤ 2 * α₄ * B₀ ^ 2 := by positivity
    linarith
  have h_sq_perp_ge : 1 ≤ perpRefractiveIndexSq β₄ B₀ := by
    unfold perpRefractiveIndexSq
    have h1 : 0 ≤ 2 * β₄ * B₀ ^ 2 := by positivity
    linarith
  have hn_par_ge1 : 1 ≤ parallelRefractiveIndex α₄ B₀ := by
    unfold parallelRefractiveIndex
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt h_sq_par_ge
  have hn_perp_ge1 : 1 ≤ perpRefractiveIndex β₄ B₀ := by
    unfold perpRefractiveIndex
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt h_sq_perp_ge
  have h_sq_par : (parallelRefractiveIndex α₄ B₀) ^ 2 = parallelRefractiveIndexSq α₄ B₀ :=
    Real.sq_sqrt (by linarith)
  have h_sq_perp : (perpRefractiveIndex β₄ B₀) ^ 2 = perpRefractiveIndexSq β₄ B₀ :=
    Real.sq_sqrt (by linarith)
  refine ⟨⟨hn_par_ge1, hn_perp_ge1, ?_, ?_⟩, ?_, ?_⟩
  · unfold normalizedPhaseVelocity
    positivity
  · unfold normalizedPhaseVelocity
    exact (div_le_one (by linarith)).mpr hn_par_ge1
  · rw [h_sq_par, h_sq_perp]
    unfold parallelRefractiveIndexSq perpRefractiveIndexSq
    ring
  · intro hB0 hlt
    unfold parallelRefractiveIndex perpRefractiveIndex
    apply Real.sqrt_lt_sqrt (by linarith)
    unfold parallelRefractiveIndexSq perpRefractiveIndexSq
    have hB0_sq_pos : 0 < B₀ ^ 2 := sq_pos_of_ne_zero hB0
    nlinarith

-- ============================================================================
-- 2. BORNE EXPÉRIMENTALE MULTI-MESSAGERS (TYPE GW170817) SUR LE COUPLAGE α₄
-- ============================================================================

/-- **Théorème 2 (Contrainte multi-messagers sur le couplage quartique `α₄`)** :
    Si le retard relatif entre photons et ondes gravitationnelles sur un trajet de champ
    magnétique moyen `B₀ ≠ 0` satisfait `n_par(α₄, B₀) - 1 ≤ δ_GW` (`δ_GW ≥ 0`), alors
    le couplage quartique du vide actif est strictement borné par :
      `0 ≤ α₄ ≤ δ_GW * (2 + δ_GW) / (2 * B₀²)`. -/
theorem multimessenger_gw170817_coupling_bound
    (α₄ B₀ δ_GW : ℝ) (hα : 0 ≤ α₄) (hB0 : B₀ ≠ 0) (hδ : 0 ≤ δ_GW)
    (h_obs : parallelRefractiveIndex α₄ B₀ - 1 ≤ δ_GW) :
    0 ≤ α₄ ∧ α₄ ≤ (δ_GW * (2 + δ_GW)) / (2 * B₀ ^ 2) := by
  refine ⟨hα, ?_⟩
  have h_n_le : parallelRefractiveIndex α₄ B₀ ≤ 1 + δ_GW := by linarith
  have h_n_nonneg : 0 ≤ parallelRefractiveIndex α₄ B₀ := by
    unfold parallelRefractiveIndex
    exact Real.sqrt_nonneg _
  have h_nsq_le : (parallelRefractiveIndex α₄ B₀) ^ 2 ≤ (1 + δ_GW) ^ 2 := by
    nlinarith
  have h_sq_par_ge : 0 ≤ parallelRefractiveIndexSq α₄ B₀ := by
    unfold parallelRefractiveIndexSq
    positivity
  have h_nsq_eq : (parallelRefractiveIndex α₄ B₀) ^ 2 = parallelRefractiveIndexSq α₄ B₀ :=
    Real.sq_sqrt h_sq_par_ge
  rw [h_nsq_eq] at h_nsq_le
  unfold parallelRefractiveIndexSq at h_nsq_le
  have h_alg : 2 * α₄ * B₀ ^ 2 ≤ δ_GW * (2 + δ_GW) := by
    linarith [show (1 + δ_GW) ^ 2 = 1 + δ_GW * (2 + δ_GW) by ring]
  have hden_pos : 0 < 2 * B₀ ^ 2 := by
    have : 0 < B₀ ^ 2 := sq_pos_of_ne_zero hB0
    positivity
  rw [le_div_iff₀ hden_pos]
  linarith

#print axioms vacuum_birefringence_and_causality
#print axioms multimessenger_gw170817_coupling_bound

end MCDS.VacuumBirefringenceDispersion

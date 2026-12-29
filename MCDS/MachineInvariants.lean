import MCDS.MachineMorphisms

/-!
# MachineInvariants.lean
## Théorie des Invariants d'Isomorphisme des Machines Réalisatrices Minimales

Ce module établit que la géométrie dynamique (`MachineClassA0`, `MachineClassA1`,
`MachineClassA2`, `MachineClassA3`), la finitude de l'automate minimal, les
invariants de mémoire cachée (`hiddenModeDimension`, `hiddenClockComplexity`,
`dynamicInformationDimension`), la profondeur architecturale (`architecturalDepth`)
et l'action dissipative sont tous des **invariants intrinsèques** sous `MachineIso`.

### Architecture du module (4 sections, preuves complètes)
1. **Invariance de la Finitude de l'Automate Minimal** :
   `machineIso_preserves_finiteness : Finite (MinimalMachineState Sig₁) ↔ Finite (MinimalMachineState Sig₂)`.
2. **Invariance des Quatre Classes Géométriques (`A0`, `A1`, `A2`, `A3`)** :
   - `machineIso_preserves_A0` (point fixe absorbant),
   - `machineIso_preserves_A1` (cycle pur),
   - `machineIso_preserves_A2` (automate prépériodique),
   - `machineIso_preserves_A3` (machine apériodique infinie).
3. **Invariance de l'Action Dissipative & de l'Action Totale d'Architecture** :
   - `machineIso_preserves_dissipativeAction`,
   - `machineIso_preserves_totalArchitecturalAction`.
4. **Grand Théorème d'Invariance des Machines Minimales (`machineIso_invariance_grand_theorem`)** :
   Synthèse unifiant les 9 invariants fondamentaux sous `MachineIso`.
-/

namespace MachineInvariants

open SpectralEvolutionSystem
open MachineClassification
open MachineMorphisms

-- ============================================================================
-- 1. INVARIANCE DE LA FINITUDE DE L'ESPACE D'ÉTATS MINIMAL
-- ============================================================================

-- THÉORÈME 1.1 (La Finitude de la Machine Minimale est un Invariant d'Isomorphisme) :
theorem machineIso_preserves_finiteness
    {Sig₁ Sig₂ : AdmissibleDissipativeSignature}
    (iso : MachineIso Sig₁ Sig₂) :
    Finite (MinimalMachineState Sig₁) ↔ Finite (MinimalMachineState Sig₂) :=
  Equiv.finite_iff iso.equiv

-- ============================================================================
-- 2. INVARIANCE DES QUATRE CLASSES GÉOMÉTRIQUES (A0, A1, A2, A3)
-- ============================================================================

-- LEMME DE COMMUTATION SUR LES ÉTATS `⟦n⟧` :
theorem machineIso_map_mk
    {Sig₁ Sig₂ : AdmissibleDissipativeSignature}
    (iso : MachineIso Sig₁ Sig₂) (n : ℕ) :
    iso.equiv (⟦n⟧ : MinimalMachineState Sig₁) = (⟦n⟧ : MinimalMachineState Sig₂) := by
  induction n with
  | zero => exact iso.map_init
  | succ m ih =>
    have h1 : (⟦m + 1⟧ : MinimalMachineState Sig₁) =
        minimalStep Sig₁ (⟦m⟧ : MinimalMachineState Sig₁) := rfl
    have h2 : (⟦m + 1⟧ : MinimalMachineState Sig₂) =
        minimalStep Sig₂ (⟦m⟧ : MinimalMachineState Sig₂) := rfl
    exact (iso.map_step (⟦m⟧ : MinimalMachineState Sig₁)).trans (congrArg (minimalStep Sig₂) ih)

-- THÉORÈME 2.1 (Invariance de la Classe A0 — Point Fixe Absorbant) :
theorem machineIso_preserves_A0
    {Sig₁ Sig₂ : AdmissibleDissipativeSignature}
    (iso : MachineIso Sig₁ Sig₂) :
    MachineClassA0 Sig₁ ↔ MachineClassA0 Sig₂ := by
  have h1 : (⟦1⟧ : MinimalMachineState Sig₁) =
      minimalStep Sig₁ (⟦0⟧ : MinimalMachineState Sig₁) := rfl
  have h2 : (⟦1⟧ : MinimalMachineState Sig₂) =
      minimalStep Sig₂ (⟦0⟧ : MinimalMachineState Sig₂) := rfl
  constructor
  · intro h_a0
    change (⟦1⟧ : MinimalMachineState Sig₂) = (⟦0⟧ : MinimalMachineState Sig₂)
    rw [← machineIso_map_mk iso 1, ← machineIso_map_mk iso 0]
    exact congrArg iso.equiv h_a0
  · intro h_a0
    change (⟦1⟧ : MinimalMachineState Sig₁) = (⟦0⟧ : MinimalMachineState Sig₁)
    apply iso.equiv.injective
    rw [machineIso_map_mk iso 1, machineIso_map_mk iso 0]
    exact h_a0

-- THÉORÈME 2.2 (Invariance de la Classe A1 — Cycle Périodique Pur) :
theorem machineIso_preserves_A1
    {Sig₁ Sig₂ : AdmissibleDissipativeSignature}
    (iso : MachineIso Sig₁ Sig₂) :
    MachineClassA1 Sig₁ ↔ MachineClassA1 Sig₂ := by
  constructor
  · rintro ⟨p, hp_pos, hp_eq⟩
    refine ⟨p, hp_pos, ?_⟩
    rw [minimalStep_iter_zero_eq] at hp_eq ⊢
    rw [← machineIso_map_mk iso p, ← machineIso_map_mk iso 0]
    exact congrArg iso.equiv hp_eq
  · rintro ⟨p, hp_pos, hp_eq⟩
    refine ⟨p, hp_pos, ?_⟩
    rw [minimalStep_iter_zero_eq] at hp_eq ⊢
    apply iso.equiv.injective
    rw [machineIso_map_mk iso p, machineIso_map_mk iso 0]
    exact hp_eq

-- THÉORÈME 2.3 (Invariance de la Classe A2 — Machine Prépériodique / Automate Fini) :
theorem machineIso_preserves_A2
    {Sig₁ Sig₂ : AdmissibleDissipativeSignature}
    (iso : MachineIso Sig₁ Sig₂) :
    MachineClassA2 Sig₁ ↔ MachineClassA2 Sig₂ :=
  machineIso_preserves_eventuallyPeriodic iso

-- THÉORÈME 2.4 (Invariance de la Classe A3 — Machine Apériodique Infinie) :
theorem machineIso_preserves_A3
    {Sig₁ Sig₂ : AdmissibleDissipativeSignature}
    (iso : MachineIso Sig₁ Sig₂) :
    MachineClassA3 Sig₁ ↔ MachineClassA3 Sig₂ := by
  constructor
  · intro h_a3 n m hnm h_eq
    apply h_a3 n m hnm
    rw [minimalStep_iter_zero_eq, minimalStep_iter_zero_eq] at h_eq ⊢
    apply iso.equiv.injective
    rw [machineIso_map_mk iso n, machineIso_map_mk iso m]
    exact h_eq
  · intro h_a3 n m hnm h_eq
    apply h_a3 n m hnm
    rw [minimalStep_iter_zero_eq, minimalStep_iter_zero_eq] at h_eq ⊢
    rw [← machineIso_map_mk iso n, ← machineIso_map_mk iso m]
    exact congrArg iso.equiv h_eq

-- ============================================================================
-- 3. INVARIANCE DE L'ACTION DISSIPATIVE & DE L'ACTION TOTALE D'ARCHITECTURE
-- ============================================================================

-- THÉORÈME 3.1 (Invariance de l'Action Dissipative Discrète) :
theorem machineIso_preserves_dissipativeAction
    {Sig₁ Sig₂ : AdmissibleDissipativeSignature}
    (iso : MachineIso Sig₁ Sig₂) (N : ℕ) :
    discreteDissipativeAction Sig₁ N = discreteDissipativeAction Sig₂ N := by
  unfold discreteDissipativeAction
  exact Finset.sum_congr rfl (fun n _ => iso.preserves_D n)

-- THÉORÈME 3.2 (Invariance de l'Action Totale d'Architecture) :
theorem machineIso_preserves_totalArchitecturalAction
    {Sig₁ Sig₂ : AdmissibleDissipativeSignature}
    (iso : MachineIso Sig₁ Sig₂) (N : ℕ) :
    totalArchitecturalAction Sig₁ N = totalArchitecturalAction Sig₂ N := by
  unfold totalArchitecturalAction
  have h_act := machineIso_preserves_dissipativeAction iso N
  have h_hid := (machineIso_implies_architecturallyEquivalent iso).1.1
  rw [h_act, h_hid]

-- ============================================================================
-- 4. GRAND THÉORÈME D'INVARIANCE DES MACHINES RÉALISATRICES MINIMALES
-- ============================================================================

-- THÉORÈME 4.1 (Synthèse Complète des Invariants d'Isomorphisme) :
-- Si `iso : MachineIso Sig₁ Sig₂`, alors les deux systèmes partagent exactement :
--   1. Les 4 classes géométriques (`A0`, `A1`, `A2`, `A3`),
--   2. La finitude de l'automate minimal (`Finite (MinimalMachineState)`),
--   3. L'équivalence architecturale (`H`, `C`, `I`) et la profondeur (`architecturalDepth`),
--   4. L'action dissipative discrète et l'action totale d'architecture sur tout horizon `N`.
theorem machineIso_invariance_grand_theorem
    {Sig₁ Sig₂ : AdmissibleDissipativeSignature}
    (iso : MachineIso Sig₁ Sig₂) :
    (MachineClassA0 Sig₁ ↔ MachineClassA0 Sig₂) ∧
    (MachineClassA1 Sig₁ ↔ MachineClassA1 Sig₂) ∧
    (MachineClassA2 Sig₁ ↔ MachineClassA2 Sig₂) ∧
    (MachineClassA3 Sig₁ ↔ MachineClassA3 Sig₂) ∧
    (Finite (MinimalMachineState Sig₁) ↔ Finite (MinimalMachineState Sig₂)) ∧
    ArchitecturallyEquivalent Sig₁ Sig₂ ∧
    architecturalDepth Sig₁ = architecturalDepth Sig₂ ∧
    (∀ N : ℕ, discreteDissipativeAction Sig₁ N = discreteDissipativeAction Sig₂ N) ∧
    (∀ N : ℕ, totalArchitecturalAction Sig₁ N = totalArchitecturalAction Sig₂ N) :=
  ⟨machineIso_preserves_A0 iso,
   machineIso_preserves_A1 iso,
   machineIso_preserves_A2 iso,
   machineIso_preserves_A3 iso,
   machineIso_preserves_finiteness iso,
   (machineIso_implies_architecturallyEquivalent iso).1,
   (machineIso_implies_architecturallyEquivalent iso).2,
   machineIso_preserves_dissipativeAction iso,
   machineIso_preserves_totalArchitecturalAction iso⟩

#print axioms machineIso_preserves_finiteness
#print axioms machineIso_preserves_A0
#print axioms machineIso_preserves_A1
#print axioms machineIso_preserves_A2
#print axioms machineIso_preserves_A3
#print axioms machineIso_preserves_dissipativeAction
#print axioms machineIso_preserves_totalArchitecturalAction
#print axioms machineIso_invariance_grand_theorem

end MachineInvariants

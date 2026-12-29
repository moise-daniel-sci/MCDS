import MCDS.MachineInvariants

/-!
# MachineEntropy.lean
## Phase A2 : Croissance des États Visités & Entropie de la Machine Minimale

Ce module formalise la complexité combinatoire temporelle de la machine
réalisatrice minimale canonique `(MinimalMachineState Sig, minimalStep Sig)`
et établit la dichotomie entropique entre automates finis (`A0`, `A1`, `A2`)
et machines apériodiques infinies (`A3`).

### Architecture du module (4 sections, preuves complètes)
1. **États Visités `visitedStatesCount Sig T`** :
   - Cardinal `V(Sig, T)` de l'ensemble fini des états minimaux atteints sur `[0, T]`,
   - Encadrement universel `1 ≤ V(Sig, T) ≤ T + 1`.
2. **Entropie Topologique Nulle des Classes `A0`, `A1`, `A2`** :
   - `eventually_periodic_visitedStates_bounded` : `V(Sig, T) ≤ n₀ + p` pour tout `T`,
   - `classA0_A1_A2_have_zero_entropy` : entropie nulle sur toute machine finie.
3. **Croissance Maximale sur la Classe `A3` (Apériodique Infinie)** :
   - `strictly_aperiodic_visitedStates_eq` : `V(Sig, T) = T + 1` pour tout `T`,
   - `classA3_not_zero_entropy`.
4. **Invariance sous `MachineIso` & Dichotomie Entropique Globale** :
   - `machineIso_preserves_visitedStatesCount`,
   - `machine_entropy_dichotomy_theorem` (extinction en temps fini ⇒ entropie nulle ;
     décroissance stricte ⇒ croissance linéaire maximale).
-/

namespace MachineEntropy

open SpectralEvolutionSystem
open MachineClassification
open MachineMorphisms
open MachineInvariants

-- ============================================================================
-- 1. ÉTATS VISITÉS SUR L'HORIZON [0, T] & BORNES UNIVERSELLES
-- ============================================================================

/-- Nombre d'états minimaux distincts visités par l'orbite de `Sig` sur l'horizon `[0, T]` :
    `V(Sig, T) := #(Finset.image (fun t : ℕ => (⟦t⟧ : MinimalMachineState Sig)) (Finset.range (T + 1)))`. -/
noncomputable def visitedStatesCount
    (Sig : AdmissibleDissipativeSignature) (T : ℕ) : ℕ :=
  by
    classical
    exact ((Finset.range (T + 1)).image (fun t : ℕ => (⟦t⟧ : MinimalMachineState Sig))).card

-- THÉORÈME 1.1 (Encadrement Universel `1 ≤ V(Sig, T) ≤ T + 1`) :
theorem visitedStatesCount_bounds
    (Sig : AdmissibleDissipativeSignature) (T : ℕ) :
    1 ≤ visitedStatesCount Sig T ∧ visitedStatesCount Sig T ≤ T + 1 := by
  classical
  unfold visitedStatesCount
  refine ⟨?_, ?_⟩
  · have h_mem : (⟦0⟧ : MinimalMachineState Sig) ∈
        (Finset.range (T + 1)).image (fun t : ℕ => (⟦t⟧ : MinimalMachineState Sig)) :=
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ T), rfl⟩
    exact Finset.card_pos.mpr ⟨⟦0⟧, h_mem⟩
  · calc ((Finset.range (T + 1)).image (fun t : ℕ => (⟦t⟧ : MinimalMachineState Sig))).card
        ≤ (Finset.range (T + 1)).card := Finset.card_image_le
      _ = T + 1 := Finset.card_range (T + 1)

-- ============================================================================
-- 2. ENTROPIE TOPOLOGIQUE NULLE DES AUTOMATES FINIS (CLASSES A0, A1, A2)
-- ============================================================================

/-- Une machine minimale a une ENTROPIE TOPOLOGIQUE NULLE (`HasZeroMachineEntropy Sig`)
    si le nombre d'états visités `visitedStatesCount Sig T` reste uniformément borné
    par une constante `B : ℕ` indépendante de l'horizon `T : ℕ` (croissance sous-linéaire
    `V(Sig, T) / (T + 1) → 0`). -/
def HasZeroMachineEntropy (Sig : AdmissibleDissipativeSignature) : Prop :=
  ∃ B : ℕ, ∀ T : ℕ, visitedStatesCount Sig T ≤ B

-- THÉORÈME 2.1 (Borne Uniforme sur les Orbites Ultimement Périodiques) :
-- Si `IsEventuallyPeriodic Sig` avec transitoire `n₀` et période `p > 0`, alors
-- pour tout horizon `T : ℕ`, `visitedStatesCount Sig T ≤ n₀ + p`.
theorem eventually_periodic_visitedStates_bounded
    (Sig : AdmissibleDissipativeSignature)
    (h_ep : IsEventuallyPeriodic Sig) :
    HasZeroMachineEntropy Sig := by
  classical
  obtain ⟨n₀, p, hp_pos, h_loop⟩ := h_ep
  rw [minimalStep_iter_zero_eq, minimalStep_iter_zero_eq] at h_loop
  have h_mult : ∀ k : ℕ,
      (⟦n₀ + k * p⟧ : MinimalMachineState Sig) = ⟦n₀⟧ := by
    intro k
    induction k with
    | zero => simp
    | succ r ih =>
      have h_ner_loop : NerodeIndiscernible Sig (n₀ + p) n₀ := Quotient.exact h_loop
      have h_step : (⟦n₀ + (r + 1) * p⟧ : MinimalMachineState Sig) =
          (⟦n₀ + r * p⟧ : MinimalMachineState Sig) := by
        apply Quotient.sound
        intro t
        have h1 := h_ner_loop (r * p + t)
        have ha : n₀ + (r + 1) * p + t = n₀ + p + (r * p + t) := by ring
        have hb : n₀ + r * p + t = n₀ + (r * p + t) := by ring
        rw [ha, hb]
        exact h1
      exact h_step.trans ih
  have h_in_prefix : ∀ t : ℕ, (⟦t⟧ : MinimalMachineState Sig) ∈
      (Finset.range (n₀ + p)).image (fun i : ℕ => (⟦i⟧ : MinimalMachineState Sig)) := by
    intro t
    rw [Finset.mem_image]
    by_cases ht : t < n₀ + p
    · exact ⟨t, Finset.mem_range.mpr ht, rfl⟩
    · push Not at ht
      let rem := (t - n₀) % p
      let q := (t - n₀) / p
      have hrem_lt : rem < p := Nat.mod_lt _ hp_pos
      refine ⟨n₀ + rem, Finset.mem_range.mpr (by omega), ?_⟩
      have ht_decomp : t = (n₀ + q * p) + rem := by
        have hdiv : p * q + rem = t - n₀ := Nat.div_add_mod (t - n₀) p
        rw [Nat.mul_comm p q] at hdiv
        omega
      rw [ht_decomp]
      apply Quotient.sound
      intro s
      have h_q_ner : NerodeIndiscernible Sig (n₀ + q * p) n₀ := Quotient.exact (h_mult q)
      have h1 := h_q_ner (rem + s)
      have ha : n₀ + rem + s = n₀ + (rem + s) := by ring
      have hb : n₀ + q * p + rem + s = n₀ + q * p + (rem + s) := by ring
      rw [ha, hb]
      exact ⟨h1.1.symm, h1.2.1.symm, fun k => (h1.2.2 k).symm⟩
  refine ⟨n₀ + p, fun T => ?_⟩
  unfold visitedStatesCount
  have h_sub : (Finset.range (T + 1)).image (fun t : ℕ => (⟦t⟧ : MinimalMachineState Sig)) ⊆
      (Finset.range (n₀ + p)).image (fun i : ℕ => (⟦i⟧ : MinimalMachineState Sig)) := by
    intro q hq
    rw [Finset.mem_image] at hq
    obtain ⟨t, _, rfl⟩ := hq
    exact h_in_prefix t
  calc ((Finset.range (T + 1)).image (fun t : ℕ => (⟦t⟧ : MinimalMachineState Sig))).card
      ≤ ((Finset.range (n₀ + p)).image (fun i : ℕ => (⟦i⟧ : MinimalMachineState Sig))).card :=
        Finset.card_le_card h_sub
    _ ≤ (Finset.range (n₀ + p)).card := Finset.card_image_le
    _ = n₀ + p := Finset.card_range (n₀ + p)

-- THÉORÈME 2.2 (Entropie Nulle sur Toute la Hiérarchie Finie `A0 ⊆ A1 ⊆ A2`) :
theorem classA0_A1_A2_have_zero_entropy
    (Sig : AdmissibleDissipativeSignature) :
    (MachineClassA0 Sig → HasZeroMachineEntropy Sig) ∧
    (MachineClassA1 Sig → HasZeroMachineEntropy Sig) ∧
    (MachineClassA2 Sig → HasZeroMachineEntropy Sig) := by
  have h_rel := machine_geometry_hierarchy_relations Sig
  refine ⟨?_, ?_, ?_⟩
  · intro h_a0
    exact eventually_periodic_visitedStates_bounded Sig (h_rel.2.1 (h_rel.1 h_a0))
  · intro h_a1
    exact eventually_periodic_visitedStates_bounded Sig (h_rel.2.1 h_a1)
  · intro h_a2
    exact eventually_periodic_visitedStates_bounded Sig h_a2

-- ============================================================================
-- 3. CROISSANCE MAXIMALE SUR LA CLASSE A3 (APÉRIODIQUE INFINIE)
-- ============================================================================

-- THÉORÈME 3.1 (Classe A3 ⇒ Croissance Linéaire Maximale `V(Sig, T) = T + 1`) :
-- Si `MachineClassA3 Sig` (`IsStrictlyAperiodic Sig`), alors tous les instants `0, ..., T`
-- visitent des états minimaux distincts : `visitedStatesCount Sig T = T + 1` pour tout `T`.
theorem strictly_aperiodic_visitedStates_eq
    {Sig : AdmissibleDissipativeSignature}
    (h_a3 : MachineClassA3 Sig) (T : ℕ) :
    visitedStatesCount Sig T = T + 1 := by
  classical
  unfold visitedStatesCount
  have h_inj : Set.InjOn (fun t : ℕ => (⟦t⟧ : MinimalMachineState Sig))
      (Finset.range (T + 1)) := by
    intro a _ b _ hab
    by_contra h_ne
    have h_step_ne := h_a3 a b h_ne
    rw [minimalStep_iter_zero_eq, minimalStep_iter_zero_eq] at h_step_ne
    exact h_step_ne hab
  rw [Finset.card_image_of_injOn h_inj, Finset.card_range]

-- THÉORÈME 3.2 (La Classe A3 n'a Jamais une Entropie Nulle) :
theorem classA3_not_zero_entropy
    {Sig : AdmissibleDissipativeSignature}
    (h_a3 : MachineClassA3 Sig) :
    ¬ HasZeroMachineEntropy Sig := by
  rintro ⟨B, hB⟩
  have h_eq := strictly_aperiodic_visitedStates_eq h_a3 B
  have h_le := hB B
  omega

-- ============================================================================
-- 4. INVARIANCE SOUS `MachineIso` & DICHOTOMIE ENTROPIQUE GLOBALE
-- ============================================================================

-- THÉORÈME 4.1 (Invariance de `visitedStatesCount` et `HasZeroMachineEntropy` sous `MachineIso`) :
theorem machineIso_preserves_visitedStatesCount
    {Sig₁ Sig₂ : AdmissibleDissipativeSignature}
    (iso : MachineIso Sig₁ Sig₂) (T : ℕ) :
    visitedStatesCount Sig₁ T = visitedStatesCount Sig₂ T := by
  classical
  unfold visitedStatesCount
  refine Finset.card_bij (fun q _ => iso.equiv q) ?_ ?_ ?_
  · intro q hq
    rcases Finset.mem_image.mp hq with ⟨t, ht, rfl⟩
    exact Finset.mem_image.mpr ⟨t, ht, (machineIso_map_mk iso t).symm⟩
  · intro q₁ _ q₂ _ h_eq
    exact iso.equiv.injective h_eq
  · intro q' hq'
    rcases Finset.mem_image.mp hq' with ⟨t, ht, rfl⟩
    exact ⟨(⟦t⟧ : MinimalMachineState Sig₁),
      Finset.mem_image.mpr ⟨t, ht, rfl⟩,
      machineIso_map_mk iso t⟩

-- THÉORÈME 4.2 (Dichotomie Entropique Globale des Machines Minimales) :
--   - Extinction en temps fini (`E_traj n₀ = 0`) ⇒ verrouillage dans un automate fini
--     à entropie topologique nulle (`HasZeroMachineEntropy`),
--   - Décroissance énergétique stricte (`StrictAnti E_traj`) ⇒ exploration apériodique
--     maximale (`visitedStatesCount Sig T = T + 1` pour tout `T`).
theorem machine_entropy_dichotomy_theorem
    (Sig : AdmissibleDissipativeSignature) :
    ((∃ n₀ : ℕ, Sig.E_traj n₀ = 0) → HasZeroMachineEntropy Sig) ∧
    (StrictAnti Sig.E_traj → ∀ T : ℕ, visitedStatesCount Sig T = T + 1) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n₀, h_ext⟩
    have h_ep : IsEventuallyPeriodic Sig :=
      ⟨n₀, 1, Nat.zero_lt_one, (extinction_implies_period_one Sig h_ext).2.2⟩
    exact eventually_periodic_visitedStates_bounded Sig h_ep
  · intro h_anti T
    exact strictly_aperiodic_visitedStates_eq
      (strictly_decreasing_energy_implies_strictly_aperiodic Sig h_anti).1 T

#print axioms visitedStatesCount_bounds
#print axioms eventually_periodic_visitedStates_bounded
#print axioms classA0_A1_A2_have_zero_entropy
#print axioms strictly_aperiodic_visitedStates_eq
#print axioms classA3_not_zero_entropy
#print axioms machineIso_preserves_visitedStatesCount
#print axioms machine_entropy_dichotomy_theorem

end MachineEntropy

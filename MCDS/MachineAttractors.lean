import MCDS.MachineComplexity

/-!
# MachineAttractors.lean
## Phase B : Géométrie Complète des Attracteurs des Machines Minimales

Ce module formalise la théorie des attracteurs, bassins d'attraction et ensembles
limites ω sur l'espace d'états minimal `MinimalMachineState Sig`.

### Architecture du module (4 sections, preuves complètes)
1. **États Attracteurs (`IsAttractorState`) & Équivalence avec la Périodicité** :
   - `attractorState_iff_periodicState` : un état minimal est récurrent asymptotique
     (visité une infinité de fois) si et seulement s'il appartient à un cycle périodique.
2. **Bassins d'Attraction & Invariance Dynamique (`AttractorBasin`)** :
   - `attractorBasin_forward_invariant` : stabilité du bassin sous `minimalStep Sig`.
3. **Unicité de l'Attracteur Absorbant sous Extinction (`UniqueAttractor`)** :
   - `extinction_creates_unique_absorbing_attractor` : toute extinction `E_traj n₀ = 0`
     engendre un unique état attracteur absorbant `⟦n₀⟧` et exclut tout état actif.
4. **Dichotomie des Attracteurs & Invariance sous `MachineIso`** :
   - `eventually_periodic_has_attractor` (tout automate fini possède au moins un attracteur),
   - `strictly_decreasing_has_empty_attractor_set` (aucun attracteur discret sous décroissance stricte),
   - `machineIso_preserves_attractorStates`.
-/

namespace MachineAttractors

open SpectralEvolutionSystem
open MachineClassification
open MachineMorphisms
open MachineInvariants
open MachineEntropy
open MachineComplexity

-- ============================================================================
-- 1. ÉTATS ATTRACTEURS (ENSEMBLE ω-LIMITE) & CARACTÉRISATION PÉRIODIQUE
-- ============================================================================

/-- Un état `q : MinimalMachineState Sig` est un ÉTAT ATTRACTEUR (point ω-limite)
    s'il est visité une infinité de fois par l'orbite issue de `⟦0⟧` :
      `∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ((minimalStep Sig)^[n]) ⟦0⟧ = q`. -/
def IsAttractorState
    (Sig : AdmissibleDissipativeSignature) (q : MinimalMachineState Sig) : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ((minimalStep Sig)^[n]) (⟦0⟧ : MinimalMachineState Sig) = q

-- THÉORÈME 1.1 (Caractérisation Exacte : État Attracteur ⇔ État Périodique Atteint) :
-- Dans la machine minimale canonique, un état `q` est un état attracteur
-- (`IsAttractorState Sig q`) SI ET SEULEMENT SI `q` est atteint par l'orbite
-- (`∃ n₀, ((minimalStep Sig)^[n₀]) ⟦0⟧ = q`) ET `q` est périodique (`IsPeriodicState Sig q`).
theorem attractorState_iff_reached_periodic
    (Sig : AdmissibleDissipativeSignature) (q : MinimalMachineState Sig) :
    IsAttractorState Sig q ↔
      (∃ n₀ : ℕ, ((minimalStep Sig)^[n₀]) (⟦0⟧ : MinimalMachineState Sig) = q) ∧
      IsPeriodicState Sig q := by
  constructor
  · intro h_att
    obtain ⟨n₀, _, hn₀⟩ := h_att 0
    obtain ⟨n₁, hn₁_ge, hn₁⟩ := h_att (n₀ + 1)
    refine ⟨⟨n₀, hn₀⟩, n₁ - n₀, by omega, ?_⟩
    have h_add : n₀ + (n₁ - n₀) = n₁ := Nat.add_sub_of_le (by omega)
    have h_iter : ((minimalStep Sig)^[n₁ - n₀]) (((minimalStep Sig)^[n₀]) (⟦0⟧ : MinimalMachineState Sig)) =
        ((minimalStep Sig)^[(n₁ - n₀) + n₀]) (⟦0⟧ : MinimalMachineState Sig) :=
      (Function.iterate_add_apply (minimalStep Sig) (n₁ - n₀) n₀ ⟦0⟧).symm
    rw [← hn₀, h_iter, add_comm (n₁ - n₀) n₀, h_add]
    exact hn₁.trans hn₀.symm
  · rintro ⟨⟨n₀, hn₀⟩, p, hp_pos, hp_eq⟩ N
    have h_mult : ∀ k : ℕ,
        ((minimalStep Sig)^[n₀ + k * p]) (⟦0⟧ : MinimalMachineState Sig) = q := by
      intro k
      induction k with
      | zero => simpa using hn₀
      | succ r ih =>
        have h_add : n₀ + (r + 1) * p = p + (n₀ + r * p) := by ring
        have h_iter : ((minimalStep Sig)^[p + (n₀ + r * p)]) (⟦0⟧ : MinimalMachineState Sig) =
            ((minimalStep Sig)^[p]) (((minimalStep Sig)^[n₀ + r * p]) (⟦0⟧ : MinimalMachineState Sig)) :=
          Function.iterate_add_apply (minimalStep Sig) p (n₀ + r * p) ⟦0⟧
        rw [h_add, h_iter, ih, hp_eq]
    refine ⟨n₀ + N * p, ?_, h_mult N⟩
    have : N ≤ N * p := Nat.le_mul_of_pos_right N hp_pos
    omega

-- ============================================================================
-- 2. BASSINS D'ATTRACTION & INVARIANCE SOUS LA DYNAMIQUE MINIMALE
-- ============================================================================

/-- Bassin d'attraction d'un ensemble cible `A : Set (MinimalMachineState Sig)` :
    ensemble des états minimaux dont la trajectoire future pénètre dans `A`. -/
def AttractorBasin
    (Sig : AdmissibleDissipativeSignature)
    (A : Set (MinimalMachineState Sig)) : Set (MinimalMachineState Sig) :=
  { q | ∃ t : ℕ, ((minimalStep Sig)^[t]) q ∈ A }

-- THÉORÈME 2.1 (Tout Ensemble Attracteur est Inclus dans son Bassin) :
theorem subset_attractorBasin
    (Sig : AdmissibleDissipativeSignature)
    (A : Set (MinimalMachineState Sig)) :
    A ⊆ AttractorBasin Sig A :=
  fun q hq => ⟨0, by simpa using hq⟩

-- THÉORÈME 2.2 (Invariance Avant du Bassin lorsque l'Attracteur est Invariant) :
-- Si `A` est forward-invariant (`∀ q ∈ A, minimalStep Sig q ∈ A`), alors son bassin
-- `AttractorBasin Sig A` est également forward-invariant sous `minimalStep Sig`.
theorem attractorBasin_forward_invariant
    (Sig : AdmissibleDissipativeSignature)
    {A : Set (MinimalMachineState Sig)}
    (hA_inv : ∀ q ∈ A, minimalStep Sig q ∈ A) :
    ∀ q ∈ AttractorBasin Sig A, minimalStep Sig q ∈ AttractorBasin Sig A := by
  rintro q ⟨t, ht⟩
  refine ⟨t, ?_⟩
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
  exact hA_inv _ ht

-- ============================================================================
-- 3. UNICITÉ DE L'ATTRACTEUR ABSORBANT SOUS EXTINCTION EN TEMPS FINI
-- ============================================================================

/-- Prédicat d'Attracteur Ponctuel Unique (`UniqueAttractor Sig q_*`) :
    `q_*` est un état attracteur et tout état attracteur de `Sig` est égal à `q_*`. -/
def UniqueAttractor
    (Sig : AdmissibleDissipativeSignature) (q_star : MinimalMachineState Sig) : Prop :=
  IsAttractorState Sig q_star ∧
  ∀ q : MinimalMachineState Sig, IsAttractorState Sig q → q = q_star

-- THÉORÈME 3.1 (Extinction en Temps Fini ⇒ Unicité de l'Attracteur Absorbant) :
-- Dès que `Sig.E_traj n₀ = 0`, l'état d'équilibre `⟦n₀⟧` est l'UNIQUE état attracteur
-- de la machine minimale (`UniqueAttractor Sig ⟦n₀⟧`), et son bassin contient l'état initial `⟦0⟧`.
theorem extinction_creates_unique_absorbing_attractor
    (Sig : AdmissibleDissipativeSignature) {n₀ : ℕ}
    (h_ext : Sig.E_traj n₀ = 0) :
    UniqueAttractor Sig (⟦n₀⟧ : MinimalMachineState Sig) ∧
    (⟦0⟧ : MinimalMachineState Sig) ∈ AttractorBasin Sig {(⟦n₀⟧ : MinimalMachineState Sig)} := by
  have h_p1 := extinction_implies_period_one Sig h_ext
  have h_att_n0 : IsAttractorState Sig (⟦n₀⟧ : MinimalMachineState Sig) :=
    (attractorState_iff_reached_periodic Sig (⟦n₀⟧ : MinimalMachineState Sig)).mpr
      ⟨⟨n₀, minimalStep_iter_zero_eq Sig n₀⟩, h_p1.2.1⟩
  refine ⟨⟨h_att_n0, fun q hq => ?_⟩, ⟨n₀, minimalStep_iter_zero_eq Sig n₀⟩⟩
  obtain ⟨m, hm_ge, hm_eq⟩ := hq n₀
  rw [minimalStep_iter_zero_eq] at hm_eq
  have h_col := (finite_time_extinction_implies_finite_minimal_machine Sig h_ext).1 m hm_ge
  exact hm_eq.symm.trans h_col

-- ============================================================================
-- 4. DICHOTOMIE DES ATTRACTEURS & INVARIANCE SOUS `MachineIso`
-- ============================================================================

-- THÉORÈME 4.1 (Dichotomie : Automate Fini ⇒ Existence d'un Attracteur ;
-- Décroissance Stricte ⇒ Ensemble Attracteur Discret Vide) :
theorem attractor_existence_dichotomy
    (Sig : AdmissibleDissipativeSignature) :
    (IsEventuallyPeriodic Sig → ∃ q : MinimalMachineState Sig, IsAttractorState Sig q) ∧
    (StrictAnti Sig.E_traj → ∀ q : MinimalMachineState Sig, ¬ IsAttractorState Sig q) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n, p, hp_pos, h_loop⟩
    refine ⟨((minimalStep Sig)^[n]) (⟦0⟧ : MinimalMachineState Sig), ?_⟩
    rw [attractorState_iff_reached_periodic]
    refine ⟨⟨n, rfl⟩, p, hp_pos, ?_⟩
    have h_add : ((minimalStep Sig)^[p + n]) (⟦0⟧ : MinimalMachineState Sig) =
        ((minimalStep Sig)^[p]) (((minimalStep Sig)^[n]) (⟦0⟧ : MinimalMachineState Sig)) :=
      Function.iterate_add_apply (minimalStep Sig) p n ⟦0⟧
    rw [← h_add, add_comm p n]
    exact h_loop
  · intro h_anti q hq
    rw [attractorState_iff_reached_periodic] at hq
    obtain ⟨⟨n, rfl⟩, p, hp_pos, hp_eq⟩ := hq
    have h_aper := (strictly_decreasing_energy_implies_strictly_aperiodic Sig h_anti).1
    apply h_aper (n + p) n (by omega)
    have h_add : ((minimalStep Sig)^[p + n]) (⟦0⟧ : MinimalMachineState Sig) =
        ((minimalStep Sig)^[p]) (((minimalStep Sig)^[n]) (⟦0⟧ : MinimalMachineState Sig)) :=
      Function.iterate_add_apply (minimalStep Sig) p n ⟦0⟧
    rw [add_comm n p, h_add]
    exact hp_eq

-- THÉORÈME 4.2 (Invariance des États Attracteurs sous `MachineIso`) :
theorem machineIso_preserves_attractorStates
    {Sig₁ Sig₂ : AdmissibleDissipativeSignature}
    (iso : MachineIso Sig₁ Sig₂) (q : MinimalMachineState Sig₁) :
    IsAttractorState Sig₁ q ↔ IsAttractorState Sig₂ (iso.equiv q) := by
  constructor
  · intro h_att N
    obtain ⟨n, hn_ge, hn_eq⟩ := h_att N
    refine ⟨n, hn_ge, ?_⟩
    rw [minimalStep_iter_zero_eq] at hn_eq ⊢
    rw [← machineIso_map_mk iso n, hn_eq]
  · intro h_att N
    obtain ⟨n, hn_ge, hn_eq⟩ := h_att N
    refine ⟨n, hn_ge, ?_⟩
    rw [minimalStep_iter_zero_eq] at hn_eq ⊢
    apply iso.equiv.injective
    rw [machineIso_map_mk iso n]
    exact hn_eq

#print axioms attractorState_iff_reached_periodic
#print axioms attractorBasin_forward_invariant
#print axioms extinction_creates_unique_absorbing_attractor
#print axioms attractor_existence_dichotomy
#print axioms machineIso_preserves_attractorStates

end MachineAttractors

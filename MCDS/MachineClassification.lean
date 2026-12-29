import MCDS.SpectralEvolutionSystem


/-!
# MachineClassification.lean
## Géométrie Dynamique des Machines Réalisatrices Minimales de Nerode–Kalman

Ce module formalise la classification géométrique des orbites de la machine
réalisatrice minimale canonique `(MinimalMachineState Sig, minimalStep Sig)`
construite dans `SpectralEvolutionSystem.lean` (Sections 67–70).

### Architecture du module (4 sections, preuves complètes)
1. **Prédicats Géométriques d'Orbite** :
   `IsAbsorbingState`, `IsPeriodicState`, `IsEventuallyPeriodic`, `IsStrictlyAperiodic`.
2. **Théorème Fondamental des Automates Minimaux** :
   - `finite_machine_implies_eventually_periodic` (principe des tiroirs),
   - `eventually_periodic_implies_finite_machine` (réduction modulo `p`),
   - `finite_machine_iff_eventually_periodic` (équivalence exacte).
3. **Extinction (`p = 1`) vs Décroissance Stricte (Apériodique Infinie)** :
   - `extinction_implies_period_one`,
   - `strictly_decreasing_energy_implies_strictly_aperiodic`.
4. **Hiérarchie Géométrique des Machines (`ClassA0 ⊊ ClassA1 ⊊ ClassA2` & `ClassA3`)** :
   - `ClassA0` : point fixe absorbant immédiat,
   - `ClassA1` : cycle périodique pur dès `t = 0`,
   - `ClassA2` : machine prépériodique (automate fini),
   - `ClassA3` : machine apériodique infinie.
-/

namespace MachineClassification

open SpectralEvolutionSystem

-- ============================================================================
-- 1. PRÉDICATS GÉOMÉTRIQUES SUR L'ESPACE D'ÉTATS MINIMAL
-- ============================================================================

/-- Un état `q : MinimalMachineState Sig` est ABSORBANT (point fixe) si `minimalStep Sig q = q`. -/
def IsAbsorbingState
    (Sig : AdmissibleDissipativeSignature) (q : MinimalMachineState Sig) : Prop :=
  minimalStep Sig q = q

/-- Un état `q : MinimalMachineState Sig` est PÉRIODIQUE s'il existe une période `p > 0`
    telle que `((minimalStep Sig)^[p]) q = q`. -/
def IsPeriodicState
    (Sig : AdmissibleDissipativeSignature) (q : MinimalMachineState Sig) : Prop :=
  ∃ p : ℕ, 0 < p ∧ ((minimalStep Sig)^[p]) q = q

/-- Une signature `Sig` engendre une machine ULTIMEMENT PÉRIODIQUE s'il existe un
    transitoire `n : ℕ` et une période `p > 0` tels que l'orbite boucle sur elle-même :
      `((minimalStep Sig)^[n + p]) ⟦0⟧ = ((minimalStep Sig)^[n]) ⟦0⟧`. -/
def IsEventuallyPeriodic (Sig : AdmissibleDissipativeSignature) : Prop :=
  ∃ n p : ℕ, 0 < p ∧
    ((minimalStep Sig)^[n + p]) (⟦0⟧ : MinimalMachineState Sig) =
      ((minimalStep Sig)^[n]) (⟦0⟧ : MinimalMachineState Sig)

/-- Une signature `Sig` engendre une machine STRICTEMENT APÉRIODIQUE si tous les
    instants de son orbite visitent des états minimaux deux à deux distincts. -/
def IsStrictlyAperiodic (Sig : AdmissibleDissipativeSignature) : Prop :=
  ∀ n m : ℕ, n ≠ m →
    ((minimalStep Sig)^[n]) (⟦0⟧ : MinimalMachineState Sig) ≠
      ((minimalStep Sig)^[m]) (⟦0⟧ : MinimalMachineState Sig)

-- ============================================================================
-- 2. THÉORÈME FONDAMENTAL DES AUTOMATES FINIS MINIMAUX
-- ============================================================================

-- LEMME AUXILIAIRE : `((minimalStep Sig)^[n]) ⟦0⟧ = ⟦n⟧` pour tout `n : ℕ`.
theorem minimalStep_iter_zero_eq
    (Sig : AdmissibleDissipativeSignature) (n : ℕ) :
    ((minimalStep Sig)^[n]) (⟦0⟧ : MinimalMachineState Sig) = (⟦n⟧ : MinimalMachineState Sig) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    exact (Function.iterate_succ_apply' (minimalStep Sig) m ⟦0⟧).trans
      (congrArg (minimalStep Sig) ih)

-- THÉORÈME 2.1 (Machine Minimale Finie ⇒ Orbite Ultimement Périodique) :
-- Si l'espace d'états minimal `MinimalMachineState Sig` est fini (`Finite`), alors
-- par le principe des tiroirs l'orbite issue de `⟦0⟧` est ultimement périodique.
theorem finite_machine_implies_eventually_periodic
    (Sig : AdmissibleDissipativeSignature)
    [h_fin : Finite (MinimalMachineState Sig)] :
    IsEventuallyPeriodic Sig := by
  let orb : ℕ → MinimalMachineState Sig :=
    fun n => ((minimalStep Sig)^[n]) (⟦0⟧ : MinimalMachineState Sig)
  obtain ⟨a, b, hab_ne, hab_eq⟩ := Finite.exists_ne_map_eq_of_infinite orb
  rcases lt_or_gt_of_ne hab_ne with h_lt | h_gt
  · refine ⟨a, b - a, Nat.sub_pos_of_lt h_lt, ?_⟩
    have h_add : a + (b - a) = b := Nat.add_sub_of_le (le_of_lt h_lt)
    rw [h_add]
    exact hab_eq.symm
  · refine ⟨b, a - b, Nat.sub_pos_of_lt h_gt, ?_⟩
    have h_add : b + (a - b) = a := Nat.add_sub_of_le (le_of_lt h_gt)
    rw [h_add]
    exact hab_eq

-- THÉORÈME 2.2 (Orbite Ultimement Périodique ⇒ Machine Minimale Finie) :
-- Réciproquement, si l'orbite minimale est ultimement périodique (`n₀` pas transitoires,
-- période `p > 0`), alors tout état `⟦m⟧` s'identifie à l'un des `n₀ + p` premiers états
-- `{⟦0⟧, ..., ⟦n₀ + p - 1⟧}` : la machine minimale est un AUTOMATE FINI.
theorem eventually_periodic_implies_finite_machine
    (Sig : AdmissibleDissipativeSignature)
    (h_ep : IsEventuallyPeriodic Sig) :
    Finite (MinimalMachineState Sig) := by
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
  have h_reduce : ∀ m : ℕ, ∃ i : Fin (n₀ + p),
      (⟦i.1⟧ : MinimalMachineState Sig) = ⟦m⟧ := by
    intro m
    by_cases hm : m < n₀ + p
    · exact ⟨⟨m, hm⟩, rfl⟩
    · push Not at hm
      let rem := (m - n₀) % p
      let q := (m - n₀) / p
      have hrem_lt : rem < p := Nat.mod_lt _ hp_pos
      refine ⟨⟨n₀ + rem, by omega⟩, ?_⟩
      dsimp only
      have hm_decomp : m = (n₀ + q * p) + rem := by
        have hdiv : p * q + rem = m - n₀ := Nat.div_add_mod (m - n₀) p
        rw [Nat.mul_comm p q] at hdiv
        omega
      rw [hm_decomp]
      apply Quotient.sound
      intro t
      have h_q_ner : NerodeIndiscernible Sig (n₀ + q * p) n₀ := Quotient.exact (h_mult q)
      have h1 := h_q_ner (rem + t)
      have ha : n₀ + rem + t = n₀ + (rem + t) := by ring
      have hb : n₀ + q * p + rem + t = n₀ + q * p + (rem + t) := by ring
      rw [ha, hb]
      exact ⟨h1.1.symm, h1.2.1.symm, fun k => (h1.2.2 k).symm⟩
  let f : Fin (n₀ + p) → MinimalMachineState Sig := fun i => ⟦i.1⟧
  have hf_surj : Function.Surjective f := by
    intro q
    induction q using Quotient.inductionOn with
    | h m => exact h_reduce m
  exact Finite.of_surjective f hf_surj

-- THÉORÈME 2.3 (Caractérisation Exacte des Automates Minimaux Finis) :
theorem finite_machine_iff_eventually_periodic
    (Sig : AdmissibleDissipativeSignature) :
    Finite (MinimalMachineState Sig) ↔ IsEventuallyPeriodic Sig :=
  ⟨fun _ => finite_machine_implies_eventually_periodic Sig,
   eventually_periodic_implies_finite_machine Sig⟩

-- ============================================================================
-- 3. EXTINCTION EN TEMPS FINI (PÉRIODE p = 1) VS DÉCROISSANCE STRICTE
-- ============================================================================

-- THÉORÈME 3.1 (Extinction en Temps Fini = Attracteur Périodique de Période p = 1) :
-- Si `Sig.E_traj n₀ = 0`, alors l'état `⟦n₀⟧` est un POINT FIXE ABSORBANT
-- (`IsAbsorbingState Sig ⟦n₀⟧`), donc un cycle de période `p = 1`, et l'orbite
-- minimale vérifie `((minimalStep Sig)^[n₀ + 1]) ⟦0⟧ = ((minimalStep Sig)^[n₀]) ⟦0⟧`.
theorem extinction_implies_period_one
    (Sig : AdmissibleDissipativeSignature) {n₀ : ℕ}
    (h_ext : Sig.E_traj n₀ = 0) :
    IsAbsorbingState Sig (⟦n₀⟧ : MinimalMachineState Sig) ∧
    IsPeriodicState Sig (⟦n₀⟧ : MinimalMachineState Sig) ∧
    ((minimalStep Sig)^[n₀ + 1]) (⟦0⟧ : MinimalMachineState Sig) =
      ((minimalStep Sig)^[n₀]) (⟦0⟧ : MinimalMachineState Sig) := by
  have h_col := (finite_time_extinction_implies_finite_minimal_machine Sig h_ext).1
  have h_abs : IsAbsorbingState Sig (⟦n₀⟧ : MinimalMachineState Sig) :=
    h_col (n₀ + 1) (Nat.le_succ n₀)
  refine ⟨h_abs, ⟨1, Nat.zero_lt_one, h_abs⟩, ?_⟩
  rw [minimalStep_iter_zero_eq, minimalStep_iter_zero_eq]
  exact h_abs

-- THÉORÈME 3.2 (Décroissance Énergétique Stricte ⇒ Orbite Strictement Apériodique) :
-- Si `StrictAnti Sig.E_traj` (comme dans l'équation de la chaleur linéaire non nulle),
-- alors l'orbite minimale ne repasse jamais deux fois par le même état (`IsStrictlyAperiodic`)
-- et n'est jamais ultimement périodique.
theorem strictly_decreasing_energy_implies_strictly_aperiodic
    (Sig : AdmissibleDissipativeSignature)
    (h_anti : StrictAnti Sig.E_traj) :
    IsStrictlyAperiodic Sig ∧ ¬ IsEventuallyPeriodic Sig := by
  have h_aper : IsStrictlyAperiodic Sig := by
    intro n m hnm h_eq
    rw [minimalStep_iter_zero_eq, minimalStep_iter_zero_eq] at h_eq
    have h_ner : NerodeIndiscernible Sig n m := Quotient.exact h_eq
    have hE : Sig.E_traj n = Sig.E_traj m := by simpa using (h_ner 0).1
    exact hnm (h_anti.injective hE)
  refine ⟨h_aper, fun h_ep => ?_⟩
  obtain ⟨n, p, hp_pos, h_loop⟩ := h_ep
  exact h_aper (n + p) n (by omega) h_loop

-- ============================================================================
-- 4. HIÉRARCHIE GÉOMÉTRIQUE DES MACHINES MINIMALES (A0 ⊊ A1 ⊊ A2 & A3)
-- ============================================================================

/-- Classe A0 : Machine minimale réduite à un unique point fixe absorbant dès `t = 0`. -/
def MachineClassA0 (Sig : AdmissibleDissipativeSignature) : Prop :=
  IsAbsorbingState Sig (⟦0⟧ : MinimalMachineState Sig)

/-- Classe A1 : Machine minimale purement périodique dès t = 0 (sans transitoire). -/
def MachineClassA1 (Sig : AdmissibleDissipativeSignature) : Prop :=
IsPeriodicState Sig (⟦0⟧ : MinimalMachineState Sig)

/-- Classe A2 : Machine minimale prépériodique (automate fini à transitoire fini). -/
def MachineClassA2 (Sig : AdmissibleDissipativeSignature) : Prop :=
  IsEventuallyPeriodic Sig

/-- Classe A3 : Machine minimale apériodique infinie (aucune répétition d'état). -/
def MachineClassA3 (Sig : AdmissibleDissipativeSignature) : Prop :=
  IsStrictlyAperiodic Sig

-- THÉORÈME 4.1 (Inclusions Structurelles & Disjonction Fini / Apériodique) :
--   1. `MachineClassA0 Sig → MachineClassA1 Sig` (tout point fixe est périodique de période 1),
--   2. `MachineClassA1 Sig → MachineClassA2 Sig` (tout cycle pur est ultimement périodique),
--   3. `MachineClassA2 Sig → ¬ MachineClassA3 Sig` (aucun automate fini n'est apériodique).
theorem machine_geometry_hierarchy_relations
    (Sig : AdmissibleDissipativeSignature) :
    (MachineClassA0 Sig → MachineClassA1 Sig) ∧
    (MachineClassA1 Sig → MachineClassA2 Sig) ∧
    (MachineClassA2 Sig → ¬ MachineClassA3 Sig) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h_a0
    exact ⟨1, Nat.zero_lt_one, h_a0⟩
  · intro ⟨p, hp_pos, hp_eq⟩
    exact ⟨0, p, hp_pos, by rw [Nat.zero_add]; exact hp_eq⟩
  · intro ⟨n, p, hp_pos, h_loop⟩ h_a3
    exact h_a3 (n + p) n (by omega) h_loop

-- THÉORÈME 4.2 (Séparation Stricte `ClassA1 ⊊ ClassA2` : Témoin Prépériodique à Transitoire) :
-- Le témoin de l'extinction en 1 pas (`E = [1, 0, 0, ...]`, `D = [1, 0, 0, ...]`)
-- appartient à `MachineClassA2` (automate à 2 états : actif puis éteint), mais
-- N'APPARTIENT PAS à `MachineClassA1` (l'état initial actif n'est jamais revisité).
theorem strict_inclusion_A1_in_A2 :
    ∃ Sig : AdmissibleDissipativeSignature,
      MachineClassA2 Sig ∧ ¬ MachineClassA1 Sig := by
  let E_1 : ℕ → ℝ := fun n => if n = 0 then 1 else 0
  let D_1 : ℕ → ℝ := fun n => if n = 0 then 1 else 0
  let S_1 : ℕ → ℕ → ℝ := fun n k => if k = 0 then E_1 n else 0
  let Sig : AdmissibleDissipativeSignature := {
    E_traj := E_1
    D_traj := D_1
    S_traj := S_1
    E_nonneg := fun n => by dsimp [E_1]; split_ifs <;> norm_num
    D_nonneg := fun n => by dsimp [D_1]; split_ifs <;> norm_num
    S_nonneg := fun n k => by dsimp [S_1, E_1]; split_ifs <;> norm_num
    spec_summable := fun n => by
      refine summable_of_ne_finset_zero (s := {0}) (fun k hk => ?_)
      simp only [Finset.mem_singleton] at hk; dsimp [S_1]; simp [hk]
    energy_is_spectrum_sum := fun n => by
      rw [tsum_eq_single 0]
      · dsimp [S_1]
      · intro k hk; dsimp [S_1]; simp [hk]
    balance_step := fun n => by
      dsimp [E_1, D_1]
      rcases n with _ | m <;> norm_num
  }
  refine ⟨Sig, ?_, ?_⟩
  · have h_ext1 : Sig.E_traj 1 = 0 := by dsimp [Sig, E_1]
    exact ⟨1, 1, Nat.zero_lt_one, (extinction_implies_period_one Sig h_ext1).2.2⟩
  · rintro ⟨p, hp_pos, hp_eq⟩
    rw [minimalStep_iter_zero_eq] at hp_eq
    have h_ner : NerodeIndiscernible Sig p 0 := Quotient.exact hp_eq
    have hEp : Sig.E_traj p = Sig.E_traj 0 := by simpa using (h_ner 0).1
    dsimp [Sig, E_1] at hEp
    have hp_ne : p ≠ 0 := Nat.ne_of_gt hp_pos
    simp [hp_ne] at hEp

#print axioms finite_machine_implies_eventually_periodic
#print axioms eventually_periodic_implies_finite_machine
#print axioms finite_machine_iff_eventually_periodic
#print axioms extinction_implies_period_one
#print axioms strictly_decreasing_energy_implies_strictly_aperiodic
#print axioms machine_geometry_hierarchy_relations
#print axioms strict_inclusion_A1_in_A2


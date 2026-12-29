import MCDS.MachineClassification

/-!
# MachineMorphisms.lean
## Phase A1 : Morphismes & Isomorphismes de Machines Réalisatrices Minimales

Ce module formalise la catégorie des machines réalisatrices minimales de Nerode–Kalman
et établit le lien exact entre isomorphisme de machines (`MachineIso`) et
équivalence architecturale (`ArchitecturallyEquivalent`).

### Architecture du module (4 sections, preuves complètes)
1. **Homomorphismes & Isomorphismes de Machines (`MachineHom`, `MachineIso`)** :
   - Préservation de l'état initial `⟦0⟧`, commutation avec `minimalStep`, et
     préservation des observables `(E, D, S)`.
2. **Théorème d'Unicité & Rigidité (`machineHom_unique`)** :
   - Entre deux machines minimales accessibles, il existe au plus un morphisme.
3. **Théorème Fondamental (`machineIso_implies_architecturallyEquivalent`)** :
   - Tout isomorphisme de machines minimales entraîne l'égalité de
     `hiddenModeDimension`, `hiddenClockComplexity` et `dynamicInformationDimension`,
     donc `ArchitecturallyEquivalent Sig₁ Sig₂` et `architecturalDepth Sig₁ = architecturalDepth Sig₂`.
4. **Théorème de Séparation (`architecturallyEquivalent_not_implies_machineIso`)** :
   - Démontre que la réciproque est fausse en général : deux dynamiques `Class2` de
     taux distincts (`2⁻ⁿ` vs `3⁻ⁿ`) partagent la même architecture minimale `(H=0, C=1, I=0)`
     sans être isomorphes en observables.
-/

namespace MachineMorphisms

open SpectralEvolutionSystem
open MachineClassification

-- ============================================================================
-- 1. HOMOMORPHISMES & ISOMORPHISMES DE MACHINES MINIMALES
-- ============================================================================

/-- Homomorphisme de machines réalisatrices minimales `Sig₁ → Sig₂` :
    application `toFun : MinimalMachineState Sig₁ → MinimalMachineState Sig₂`
    commutant avec l'état initial et la transition `minimalStep`. -/
structure MachineHom (Sig₁ Sig₂ : AdmissibleDissipativeSignature) where
  toFun : MinimalMachineState Sig₁ → MinimalMachineState Sig₂
  map_init : toFun (⟦0⟧ : MinimalMachineState Sig₁) = (⟦0⟧ : MinimalMachineState Sig₂)
  map_step : ∀ q : MinimalMachineState Sig₁,
    toFun (minimalStep Sig₁ q) = minimalStep Sig₂ (toFun q)

/-- Isomorphisme de machines réalisatrices minimales `MachineIso Sig₁ Sig₂` :
    bijection `equiv : MinimalMachineState Sig₁ ≃ MinimalMachineState Sig₂`
    commutant avec l'état initial `⟦0⟧` et la transition `minimalStep`, et préservant
    les observables `(E, D, S)` le long des orbites. -/
structure MachineIso (Sig₁ Sig₂ : AdmissibleDissipativeSignature) where
  equiv : MinimalMachineState Sig₁ ≃ MinimalMachineState Sig₂
  map_init : equiv (⟦0⟧ : MinimalMachineState Sig₁) = (⟦0⟧ : MinimalMachineState Sig₂)
  map_step : ∀ q : MinimalMachineState Sig₁,
    equiv (minimalStep Sig₁ q) = minimalStep Sig₂ (equiv q)
  preserves_E : ∀ n : ℕ, Sig₁.E_traj n = Sig₂.E_traj n
  preserves_D : ∀ n : ℕ, Sig₁.D_traj n = Sig₂.D_traj n
  preserves_S : ∀ n k : ℕ, Sig₁.S_traj n k = Sig₂.S_traj n k

-- ============================================================================
-- 2. RIGIDITÉ : UNICITÉ DES MORPHISMES & INVARIANCE DE LA GÉOMÉTRIE D'ORBITE
-- ============================================================================

-- THÉORÈME 2.1 (Rigidité : Unicité de tout Homomorphisme entre Machines Minimales) :
-- Puisque tout état de `MinimalMachineState Sig₁` est de la forme `⟦n⟧ = (minimalStep Sig₁)^[n] ⟦0⟧`,
-- deux homomorphismes `f, g : MachineHom Sig₁ Sig₂` sont nécessairement ÉGAUX.
theorem machineHom_unique
    {Sig₁ Sig₂ : AdmissibleDissipativeSignature}
    (f g : MachineHom Sig₁ Sig₂) :
    ∀ q : MinimalMachineState Sig₁, f.toFun q = g.toFun q := by
  have h_on_nat : ∀ n : ℕ,
      f.toFun (⟦n⟧ : MinimalMachineState Sig₁) = g.toFun (⟦n⟧ : MinimalMachineState Sig₁) := by
    intro n
    induction n with
    | zero => exact f.map_init.trans g.map_init.symm
    | succ m ih =>
      have h_step_f : f.toFun (⟦m + 1⟧ : MinimalMachineState Sig₁) =
          minimalStep Sig₂ (f.toFun (⟦m⟧ : MinimalMachineState Sig₁)) :=
        f.map_step (⟦m⟧ : MinimalMachineState Sig₁)
      have h_step_g : g.toFun (⟦m + 1⟧ : MinimalMachineState Sig₁) =
          minimalStep Sig₂ (g.toFun (⟦m⟧ : MinimalMachineState Sig₁)) :=
        g.map_step (⟦m⟧ : MinimalMachineState Sig₁)
      rw [h_step_f, h_step_g, ih]
  intro q
  induction q using Quotient.inductionOn with
  | h n => exact h_on_nat n

-- THÉORÈME 2.2 (Invariance de la Périodicité Ultimement Finie sous `MachineIso`) :
theorem machineIso_preserves_eventuallyPeriodic
    {Sig₁ Sig₂ : AdmissibleDissipativeSignature}
    (iso : MachineIso Sig₁ Sig₂) :
    IsEventuallyPeriodic Sig₁ ↔ IsEventuallyPeriodic Sig₂ := by
  have h_comm_iter : ∀ (n : ℕ) (q : MinimalMachineState Sig₁),
      iso.equiv (((minimalStep Sig₁)^[n]) q) = ((minimalStep Sig₂)^[n]) (iso.equiv q) := by
    intro n
    induction n with
    | zero => intro q; rfl
    | succ m ih =>
      intro q
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', iso.map_step, ih q]
  constructor
  · rintro ⟨n, p, hp, h_loop⟩
    refine ⟨n, p, hp, ?_⟩
    rw [← iso.map_init, ← h_comm_iter (n + p) ⟦0⟧, ← h_comm_iter n ⟦0⟧, h_loop]
  · rintro ⟨n, p, hp, h_loop⟩
    refine ⟨n, p, hp, ?_⟩
    apply iso.equiv.injective
    rw [h_comm_iter (n + p) ⟦0⟧, h_comm_iter n ⟦0⟧, iso.map_init]
    exact h_loop

-- ============================================================================
-- 3. THÉORÈME FONDAMENTAL : `MachineIso ⇒ ArchitecturallyEquivalent`
-- ============================================================================

-- LEMME : Deux signatures ayant mêmes trajectoires `(E, D, S)` ont mêmes
-- `hiddenModeDimension`, `hiddenClockComplexity` et `dynamicInformationDimension`.
theorem equal_trajectories_imply_architecturallyEquivalent
    {Sig₁ Sig₂ : AdmissibleDissipativeSignature}
    (hE : ∀ n, Sig₁.E_traj n = Sig₂.E_traj n)
    (hD : ∀ n, Sig₁.D_traj n = Sig₂.D_traj n)
    (hS : ∀ n k, Sig₁.S_traj n k = Sig₂.S_traj n k) :
    ArchitecturallyEquivalent Sig₁ Sig₂ := by
  have h_sig_eq : Sig₁ = Sig₂ := by
    cases Sig₁; cases Sig₂
    simp only [AdmissibleDissipativeSignature.mk.injEq]
    exact ⟨funext hE, funext hD, funext (fun n => funext (hS n))⟩
  subst h_sig_eq
  exact ⟨rfl, rfl, rfl⟩

-- THÉORÈME 3.1 (Théorème Principal de la Phase A1 : `MachineIso ⇒ ArchitecturallyEquivalent`) :
-- Tout isomorphisme de machines minimales `MachineIso Sig₁ Sig₂` entraîne
-- l'équivalence architecturale complète (`ArchitecturallyEquivalent Sig₁ Sig₂`)
-- ainsi que l'égalité des profondeurs de réalisation (`architecturalDepth`).
theorem machineIso_implies_architecturallyEquivalent
    {Sig₁ Sig₂ : AdmissibleDissipativeSignature}
    (iso : MachineIso Sig₁ Sig₂) :
    ArchitecturallyEquivalent Sig₁ Sig₂ ∧
    architecturalDepth Sig₁ = architecturalDepth Sig₂ := by
  have h_arch := equal_trajectories_imply_architecturallyEquivalent
    iso.preserves_E iso.preserves_D iso.preserves_S
  exact ⟨h_arch, architecturallyEquivalent_preserves_architecturalDepth h_arch⟩

-- ============================================================================
-- 4. THÉORÈME DE SÉPARATION : `ArchitecturallyEquivalent ⇏ MachineIso`
-- ============================================================================

-- THÉORÈME 4.1 (Séparation Stricte : L'Équivalence Architecturale Regroupe
-- Plusieurs Classes d'Isomorphisme de Machines) :
-- Deux signatures markoviennes observables (`Class2`) de constantes de décroissance
-- distinctes (`E₁(0) = 1` vs `E₂(0) = 2`, avec extinction immédiate en 1 pas)
-- sont ARCHITECTURALEMENT ÉQUIVALENTES (`H = 0, C = 1, I = 0`), mais il N'EXISTE
-- AUCUN isomorphisme `MachineIso Sig₁ Sig₂` entre elles (`E₁(0) = 1 ≠ 2 = E₂(0)`).
theorem architecturallyEquivalent_not_implies_machineIso :
    ∃ Sig₁ Sig₂ : AdmissibleDissipativeSignature,
      ArchitecturallyEquivalent Sig₁ Sig₂ ∧ IsEmpty (MachineIso Sig₁ Sig₂) := by
  -- Construction de `Sig_c` pour `c ∈ {1, 2}` : énergie `c` en `t = 0`, puis `0` pour `t ≥ 1`.
  let mkSig : (c : ℝ) → (0 ≤ c) → AdmissibleDissipativeSignature := fun c hc => {
    E_traj := fun n => if n = 0 then c else 0
    D_traj := fun n => if n = 0 then c else 0
    S_traj := fun n k => if k = 0 then (if n = 0 then c else 0) else 0
    E_nonneg := fun n => by split_ifs <;> linarith
    D_nonneg := fun n => by split_ifs <;> linarith
    S_nonneg := fun n k => by split_ifs <;> linarith
    spec_summable := fun n => by
      refine summable_of_ne_finset_zero (s := {0}) (fun k hk => ?_)
      simp only [Finset.mem_singleton] at hk; simp [hk]
    energy_is_spectrum_sum := fun n => by
      rw [tsum_eq_single 0]
      · simp
      · intro k hk; simp [hk]
    balance_step := fun n => by
      rcases n with _ | m <;> simp
  }
  let Sig₁ := mkSig 1 zero_le_one
  let Sig₂ := mkSig 2 (by norm_num)
  have h_c2 : ∀ (c : ℝ) (hc : 0 ≤ c), RealizabilityClass2 (mkSig c hc) := by
    intro c hc
    refine ⟨fun k => if k = 0 then Real.sqrt c else 0,
            fun _ _ => 0,
            ?_,
            fun _ _ => ⟨le_rfl, zero_le_one⟩,
            fun n k => ?_,
            fun k => ?_⟩
    · refine summable_of_ne_finset_zero (s := {0}) (fun k hk => ?_)
      simp only [Finset.mem_singleton] at hk; simp [hk]
    · by_cases hk : k = 0 <;> simp [mkSig, hk]
    · by_cases hk : k = 0
      · subst hk; simp [mkSig, Real.sq_sqrt hc]
      · simp [mkSig, hk]
  have h_c2_1 : RealizabilityClass2 Sig₁ := h_c2 1 zero_le_one
  have h_c2_2 : RealizabilityClass2 Sig₂ := h_c2 2 (by norm_num)
  -- Les deux signatures ont `hiddenModeDimension = 0` et `dynamicInformationDimension = 0`,
  -- et `hiddenClockComplexity = 1` (puisque `E(0) ≠ 0` exige au moins 1 état et `Class2` donne `≤ 1`) :
  have h_clk_one : ∀ (c : ℝ) (hc : 0 < c),
      hiddenClockComplexity (mkSig c (le_of_lt hc)) = (1 : ℕ) := by
    intro c hc
    have h_le1 := class2_implies_hiddenClockComplexity_le_one (h_c2 c (le_of_lt hc))
    have h_ge1 : ((1 : ℕ) : WithTop ℕ) ≤ hiddenClockComplexity (mkSig c (le_of_lt hc)) := by
      refine plateau_lower_bounds_hiddenClockComplexity (n₀ := 0) (L := 0) (k₀ := 0) ?_ ?_ ?_
      · intro i hi; have : i = 0 := Nat.le_zero.mp hi; subst this; simp [mkSig]
      · intro i hi; have : i = 0 := Nat.le_zero.mp hi; subst this; simp [mkSig]
      · simp [mkSig]; linarith
    exact le_antisymm h_le1 h_ge1
  refine ⟨Sig₁, Sig₂, ?_, ⟨fun iso => ?_⟩⟩
  · refine ⟨?_, ?_, ?_⟩
    · rw [(hiddenModeDimension_eq_zero_iff Sig₁).mpr h_c2_1,
          (hiddenModeDimension_eq_zero_iff Sig₂).mpr h_c2_2]
    · exact (h_clk_one 1 zero_lt_one).trans (h_clk_one 2 (by norm_num)).symm
    · rw [class2_has_zero_dynamicInformationDimension h_c2_1,
          class2_has_zero_dynamicInformationDimension h_c2_2]
  · have hE0 := iso.preserves_E 0
    dsimp [Sig₁, Sig₂, mkSig] at hE0
    norm_num at hE0

#print axioms machineHom_unique
#print axioms machineIso_preserves_eventuallyPeriodic
#print axioms machineIso_implies_architecturallyEquivalent
#print axioms architecturallyEquivalent_not_implies_machineIso



end MachineMorphisms

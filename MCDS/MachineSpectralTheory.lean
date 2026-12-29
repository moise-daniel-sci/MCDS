import MCDS.MachineAttractors

/-!
# MachineSpectralTheory.lean
## Phase C : Théorie Spectrale des Machines Réalisatrices Minimales

Ce module referme la boucle entre la théorie spectrale des EDP et les machines
réalisatrices minimales de Nerode–Kalman.

### Architecture du module (4 sections, preuves complètes)
1. **Relèvement Canonique des Observables Spectrales sur `MinimalMachineState Sig`** :
   - `minimalEnergy`, `minimalDissipation`, `minimalModeEnergy`,
   - Conservation exacte du bilan dissipatif sur la machine quotient.
2. **Support Spectral Global & Dimension Spectrale d'une Machine Minimale** :
   - `GlobalActiveModes Sig : Set ℕ` (ensemble des modes `k` excités au moins une fois),
   - `HasFiniteGlobalSpectralSupport Sig` (`(GlobalActiveModes Sig).Finite`).
3. **Théorème de Finitude Spectrale des Automates Minimaux (`finite_machine_implies_finite_global_spectrum`)** :
   - Si chaque état instantané ne sollicite qu'un nombre fini de modes et que la
     machine minimale est un automate fini (`IsEventuallyPeriodic Sig`), alors
     `GlobalActiveModes Sig` est FINI : un automate fini ne peut exciter qu'un
     nombre fini de degrés de liberté spectraux sur tout l'horizon infini `[0, ∞)`.
4. **Invariance Spectrale sous `MachineIso` & Synthèse Globale** :
   - `machineIso_preserves_globalActiveModes`,
   - `machine_spectral_loop_closure_theorem`.
-/

namespace MachineSpectralTheory

open SpectralEvolutionSystem
open MachineClassification
open MachineMorphisms
open MachineInvariants
open MachineEntropy
open MachineComplexity
open MachineAttractors

-- ============================================================================
-- 1. RELÈVEMENT CANONIQUE DES OBSERVABLES SPECTRALES SUR LA MACHINE MINIMALE
-- ============================================================================

/-- Énergie canonique portée par un état minimal `q : MinimalMachineState Sig`. -/
def minimalEnergy (Sig : AdmissibleDissipativeSignature) :
    MinimalMachineState Sig → ℝ :=
  Quotient.lift (fun n => Sig.E_traj n)
    (fun _ _ hab => by simpa using (hab 0).1)

/-- Dissipation canonique associée à la transition sortant de `q : MinimalMachineState Sig`. -/
def minimalDissipation (Sig : AdmissibleDissipativeSignature) :
    MinimalMachineState Sig → ℝ :=
  Quotient.lift (fun n => Sig.D_traj n)
    (fun _ _ hab => by simpa using (hab 0).2.1)

/-- Énergie modale `k` portée par un état minimal `q : MinimalMachineState Sig`. -/
def minimalModeEnergy (Sig : AdmissibleDissipativeSignature) (k : ℕ) :
    MinimalMachineState Sig → ℝ :=
  Quotient.lift (fun n => Sig.S_traj n k)
    (fun _ _ hab => by simpa using (hab 0).2.2 k)

-- THÉORÈME 1.1 (Bilan Énergétique & Positivité Intrinsèques sur `MinimalMachineState Sig`) :
-- Pour TOUT état minimal `q : MinimalMachineState Sig` :
--   1. `0 ≤ minimalEnergy Sig q` et `0 ≤ minimalDissipation Sig q`,
--   2. `minimalEnergy Sig (minimalStep Sig q) + minimalDissipation Sig q ≤ minimalEnergy Sig q`.
theorem minimal_machine_intrinsic_energy_balance
    (Sig : AdmissibleDissipativeSignature) (q : MinimalMachineState Sig) :
    0 ≤ minimalEnergy Sig q ∧
    0 ≤ minimalDissipation Sig q ∧
    minimalEnergy Sig (minimalStep Sig q) + minimalDissipation Sig q ≤ minimalEnergy Sig q := by
  induction q using Quotient.inductionOn with
  | h n =>
    exact ⟨Sig.E_nonneg n, Sig.D_nonneg n, Sig.balance_step n⟩

-- ============================================================================
-- 2. SUPPORT SPECTRAL GLOBAL D'UNE MACHINE MINIMALE
-- ============================================================================

/-- Ensemble global des modes spectraux `k : ℕ` réellement excités par la machine
    minimale au cours de son évolution (`∃ n : ℕ, Sig.S_traj n k ≠ 0`). -/
def GlobalActiveModes (Sig : AdmissibleDissipativeSignature) : Set ℕ :=
  { k : ℕ | ∃ n : ℕ, Sig.S_traj n k ≠ 0 }

/-- Une machine minimale a un SUPPORT SPECTRAL GLOBAL FINI si l'ensemble de tous les
    modes spectraux excités au cours de l'histoire infinie `[0, ∞)` est fini. -/
def HasFiniteGlobalSpectralSupport (Sig : AdmissibleDissipativeSignature) : Prop :=
  (GlobalActiveModes Sig).Finite

-- ============================================================================
-- 3. THÉORÈME DE FERMETURE : AUTOMATE FINI ⇒ SUPPORT SPECTRAL GLOBAL FINI
-- ============================================================================

-- THÉORÈME 3.1 (Un Automate Minimal Fini ne Peut Exciter qu'un Nombre Fini de Modes) :
-- Supposons que chaque instant `n` n'excite qu'un ensemble fini de modes
-- (`∀ n : ℕ, (Function.support (Sig.S_traj n)).Finite`).
-- Si la machine réalisatrice minimale est FINIE (`IsEventuallyPeriodic Sig` avec
-- transitoire `n₀` et période `p > 0`), alors tout mode excité à un instant quelconque `t : ℕ`
-- est déjà excité durant le préfixe fini `[0, n₀ + p)` :
--   `GlobalActiveModes Sig ⊆ ⋃ i ∈ Finset.range (n₀ + p), Function.support (Sig.S_traj i)`,
-- donc `HasFiniteGlobalSpectralSupport Sig` !
theorem eventually_periodic_implies_finite_global_spectrum
    (Sig : AdmissibleDissipativeSignature)
    (h_step_fin : ∀ n : ℕ, (Function.support (Sig.S_traj n)).Finite)
    (h_ep : IsEventuallyPeriodic Sig) :
    HasFiniteGlobalSpectralSupport Sig := by
  obtain ⟨n₀, p, hp_pos, h_loop⟩ := h_ep
  rw [minimalStep_iter_zero_eq, minimalStep_iter_zero_eq] at h_loop
  -- Réduction modulo `p` : pour tout `t : ℕ`, il existe `i < n₀ + p` tel que `⟦i⟧ = ⟦t⟧` :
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
  have h_prefix_equiv : ∀ t : ℕ, ∃ i < n₀ + p,
      NerodeIndiscernible Sig i t := by
    intro t
    by_cases ht : t < n₀ + p
    · exact ⟨t, ht, fun _ => ⟨rfl, rfl, fun _ => rfl⟩⟩
    · push Not at ht
      let rem := (t - n₀) % p
      let q := (t - n₀) / p
      have hrem_lt : rem < p := Nat.mod_lt _ hp_pos
      refine ⟨n₀ + rem, by omega, ?_⟩
      have ht_decomp : t = (n₀ + q * p) + rem := by
        have hdiv : p * q + rem = t - n₀ := Nat.div_add_mod (t - n₀) p
        rw [Nat.mul_comm p q] at hdiv
        omega
      rw [ht_decomp]
      intro s
      have h_q_ner : NerodeIndiscernible Sig (n₀ + q * p) n₀ := Quotient.exact (h_mult q)
      have h1 := h_q_ner (rem + s)
      have ha : n₀ + rem + s = n₀ + (rem + s) := by ring
      have hb : n₀ + q * p + rem + s = n₀ + q * p + (rem + s) := by ring
      rw [ha, hb]
      exact ⟨h1.1.symm, h1.2.1.symm, fun k => (h1.2.2 k).symm⟩
  -- Inclusion dans l'union finie des supports sur `Finset.range (n₀ + p)` :
  have h_sub : GlobalActiveModes Sig ⊆
      ⋃ i ∈ (Finset.range (n₀ + p) : Set ℕ), Function.support (Sig.S_traj i) := by
    rintro k ⟨t, ht_ne⟩
    obtain ⟨i, hi_lt, hi_ner⟩ := h_prefix_equiv t
    rw [Set.mem_iUnion]
    refine ⟨i, Set.mem_iUnion.mpr ⟨Finset.mem_coe.mpr (Finset.mem_range.mpr hi_lt), ?_⟩⟩
    rw [Function.mem_support]
    have hS0 : Sig.S_traj i k = Sig.S_traj t k := by simpa using (hi_ner 0).2.2 k
    rw [hS0]
    exact ht_ne
  refine Set.Finite.subset ?_ h_sub
  exact (Finset.finite_toSet _).biUnion (fun i _ => h_step_fin i)

-- ============================================================================
-- 4. INVARIANCE SPECTRALE SOUS `MachineIso` & FERMETURE DE LA BOUCLE
-- ============================================================================

-- THÉORÈME 4.1 (Invariance de `GlobalActiveModes` et `HasFiniteGlobalSpectralSupport` sous `MachineIso`) :
theorem machineIso_preserves_global_spectrum
    {Sig₁ Sig₂ : AdmissibleDissipativeSignature}
    (iso : MachineIso Sig₁ Sig₂) :
    GlobalActiveModes Sig₁ = GlobalActiveModes Sig₂ ∧
    (HasFiniteGlobalSpectralSupport Sig₁ ↔ HasFiniteGlobalSpectralSupport Sig₂) := by
  have h_eq : GlobalActiveModes Sig₁ = GlobalActiveModes Sig₂ := by
    ext k
    simp only [GlobalActiveModes, Set.mem_ofPred_eq, iso.preserves_S]
  exact ⟨h_eq, by unfold HasFiniteGlobalSpectralSupport; rw [h_eq]⟩

-- THÉORÈME 4.2 (Théorème de Fermeture de la Boucle `EDP ↔ Spectre ↔ Machine Minimale`) :
-- Réunit en un certificat unique :
--   1. Le bilan énergétique et dissipatif intrinsèque sur la machine quotient ;
--   2. La finitude du support spectral global dès que l'automate minimal est fini
--      (et en particulier sous extinction en temps fini `E_traj n₀ = 0`) ;
--   3. L'invariance du support spectral global sous isomorphisme de machines minimales.
theorem machine_spectral_loop_closure_theorem
    (Sig : AdmissibleDissipativeSignature)
    (h_step_fin : ∀ n : ℕ, (Function.support (Sig.S_traj n)).Finite) :
    (∀ q : MinimalMachineState Sig,
      minimalEnergy Sig (minimalStep Sig q) + minimalDissipation Sig q ≤ minimalEnergy Sig q) ∧
    ((∃ n₀ : ℕ, Sig.E_traj n₀ = 0) → HasFiniteGlobalSpectralSupport Sig) ∧
    (∀ (Sig₂ : AdmissibleDissipativeSignature), Nonempty (MachineIso Sig Sig₂) →
      GlobalActiveModes Sig = GlobalActiveModes Sig₂) := by
  refine ⟨fun q => (minimal_machine_intrinsic_energy_balance Sig q).2.2, ?_, ?_⟩
  · rintro ⟨n₀, h_ext⟩
    have h_ep : IsEventuallyPeriodic Sig :=
      ⟨n₀, 1, Nat.zero_lt_one, (extinction_implies_period_one Sig h_ext).2.2⟩
    exact eventually_periodic_implies_finite_global_spectrum Sig h_step_fin h_ep
  · rintro Sig₂ ⟨iso⟩
    exact (machineIso_preserves_global_spectrum iso).1

#print axioms minimal_machine_intrinsic_energy_balance
#print axioms eventually_periodic_implies_finite_global_spectrum
#print axioms machineIso_preserves_global_spectrum
#print axioms machine_spectral_loop_closure_theorem
end MachineSpectralTheory

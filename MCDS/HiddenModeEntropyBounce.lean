import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import MCDS.PhaseObstructionHiddenModesBridge
import MCDS.CoherentCosmologicalBounce

namespace MCDS.HiddenModeEntropyBounce

open Real
open SpectralEvolutionSystem
open MCDS.PhaseObstructionHiddenModesBridge
open MCDS.CosmologicalBounce

/-!
# Pilier XXI : Thermodynamique de l'Information Cachée `H_{C¹}(G)` & Rebond Cosmologique

Ce module établit le pont formel entre :
1. L'invariant cohomologique d'obstruction de phase différentiable `H_{C¹}(G)`
   (`smoothPhaseObstructionDimension`) et la dimension des modes cachés
   (`hiddenModeDimension`) du Pilier XVIII (`PhaseObstructionHiddenModesBridge`),
2. La capacité entropique cachée `S_hidden = d_hidden · κ_mode ≤ H_{C¹}(G) · κ_mode`,
3. Le transfert réversible et la conservation totale de l'information
   `I_obs(t) + I_hidden(t) = I_tot` lors du passage par le rebond cosmologique cohérent
   `ρ(t) → ρ_max` (`CoherentCosmologicalBounce`).
-/

-- ============================================================================
-- 1. ENTROPIE INFORMATIONNELLE DES MODES CACHÉS & INÉGALITÉ COHOMOLOGIQUE
-- ============================================================================

/-- Registre fini de capacité spectrale couplant un générateur continu `G` (de classe
    cohomologique finie `d_phase : ℕ`) et sa signature dissipative discrète `sig`
    (de dimension cachée finie `d_hidden : ℕ`). -/
structure FiniteHiddenEntropyRegister
    {S : SpectralEvolutionSystem}
    [NormedAddCommGroup S.State] [NormedSpace ℝ S.State] [Fintype S.Mode]
    (G : AbstractSpectralGenerator S)
    (sig : AdmissibleDissipativeSignature) where
  bridge : SpectralPhaseDiscretizationBridge G sig
  d_phase : ℕ
  d_hidden : ℕ
  phase_dim_eq : smoothPhaseObstructionDimension G = (d_phase : ℕ)
  hidden_dim_eq : hiddenModeDimension sig = (d_hidden : ℕ)

/-- Entropie d'information cachée associée aux `d_hidden` modes internes inobservables
    pour une capacité entropique élémentaire `κ_mode > 0` par mode (ex. `κ_mode = log 2`). -/
def hiddenModeEntropy (d_hidden : ℕ) (κ_mode : ℝ) : ℝ :=
  (d_hidden : ℝ) * κ_mode

/-- Plafond entropique cohomologique dicté par l'invariant d'obstruction de phase `H_{C¹}(G)`. -/
def phaseObstructionEntropyCeiling (d_phase : ℕ) (κ_mode : ℝ) : ℝ :=
  (d_phase : ℝ) * κ_mode

/-- **Théorème 1 (Domination entropique par l'invariant cohomologique `H_{C¹}(G)` et
    annulation markovienne)** :
    Pour tout registre fini `R` et toute capacité modale `κ_mode > 0` :
      1. `0 ≤ S_hidden ≤ S_{H_{C¹}(G)}` (`d_hidden · κ_mode ≤ d_phase · κ_mode`),
      2. `S_hidden = 0 ↔ H_{C¹}(G) = 0 ↔ RealizabilityClass2 sig` (absence d'entropie cachée
         si et seulement si la dynamique est spectralement fermée sans mémoire interne). -/
theorem hidden_entropy_bounded_by_phase_obstruction
    {S : SpectralEvolutionSystem}
    [NormedAddCommGroup S.State] [NormedSpace ℝ S.State] [Fintype S.Mode]
    {G : AbstractSpectralGenerator S} {sig : AdmissibleDissipativeSignature}
    (R : FiniteHiddenEntropyRegister G sig) {κ_mode : ℝ} (hκ : 0 < κ_mode) :
    0 ≤ hiddenModeEntropy R.d_hidden κ_mode ∧
    hiddenModeEntropy R.d_hidden κ_mode ≤ phaseObstructionEntropyCeiling R.d_phase κ_mode ∧
    (hiddenModeEntropy R.d_hidden κ_mode = 0 ↔
      smoothPhaseObstructionDimension G = (0 : ℕ) ∧ RealizabilityClass2 sig) := by
  have h_le_top : (R.d_hidden : WithTop ℕ) ≤ (R.d_phase : WithTop ℕ) := by
    rw [← R.hidden_dim_eq, ← R.phase_dim_eq]
    exact hiddenModeDimension_le_smoothPhaseObstructionDimension R.bridge
  have h_le_nat : R.d_hidden ≤ R.d_phase := WithTop.coe_le_coe.mp h_le_top
  have h_le_real : (R.d_hidden : ℝ) ≤ (R.d_phase : ℝ) := Nat.cast_le.mpr h_le_nat
  refine ⟨?_, ?_, ?_⟩
  · unfold hiddenModeEntropy
    positivity
  · unfold hiddenModeEntropy phaseObstructionEntropyCeiling
    exact mul_le_mul_of_nonneg_right h_le_real hκ.le
  · unfold hiddenModeEntropy
    rw [mul_eq_zero]
    have hκ_ne : κ_mode ≠ 0 := hκ.ne'
    simp only [hκ_ne, or_false, Nat.cast_eq_zero]
    constructor
    · intro hd0
      have h_hid0 : hiddenModeDimension sig = (0 : ℕ) := by
        rw [R.hidden_dim_eq, hd0]; 
      have h_ph0 : smoothPhaseObstructionDimension G = (0 : ℕ) :=
        (zero_phaseObstruction_iff_zero_hiddenModeDimension R.bridge).mpr h_hid0
      exact ⟨h_ph0, (hiddenModeDimension_eq_zero_iff sig).mp h_hid0⟩
    · intro ⟨h_ph0, _⟩
      have h_hid0 : hiddenModeDimension sig = (0 : ℕ) :=
        (zero_phaseObstruction_iff_zero_hiddenModeDimension R.bridge).mp h_ph0
      rw [R.hidden_dim_eq] at h_hid0
      exact WithTop.coe_inj.mp h_hid0

-- ============================================================================
-- 2. TRANSFERT D'INFORMATION AU REBOND COSMOLOGIQUE COHÉRENT (ρ → ρ_max)
-- ============================================================================

/-- Fraction d'information macroscopiquement accessible en régime cosmologique
    de densité `ρ` sous le plafond de saturation de cohérence `ρ_max > 0` :
      `I_obs(I_tot, ρ, ρ_max) = I_tot * (1 - ρ / ρ_max)`. -/
noncomputable def observableCosmicInformation (I_tot ρ ρ_max : ℝ) : ℝ :=
  I_tot * (1 - ρ / ρ_max)

/-- Fraction d'information stockée dans le secteur des modes internes cachés :
      `I_hidden(I_tot, ρ, ρ_max) = I_tot * (ρ / ρ_max)`. -/
noncomputable def hiddenCosmicInformation (I_tot ρ ρ_max : ℝ) : ℝ :=
  I_tot * (ρ / ρ_max)

/-- **Théorème 2 (Conservation unitaire de l'information à travers le rebond cosmologique
    et capacité cohomologique suffisante)** :
    Pour toute information totale `I_tot > 0`, toute densité d'énergie sous-critique
    `0 ≤ ρ ≤ ρ_max` (`ρ_max > 0`) et tout registre fini `R` dont la capacité cachée
    couvre `I_tot` (`I_tot ≤ hiddenModeEntropy R.d_hidden κ_mode`) :
      1. **Conservation exacte :** `I_obs(ρ) + I_hidden(ρ) = I_tot` en tout instant,
      2. **Positivité :** `0 ≤ I_obs(ρ)` et `0 ≤ I_hidden(ρ) ≤ I_tot`,
      3. **Verrouillage au point de rebond (`ρ = ρ_max`, où `H_eff = 0`) :**
         toute l'information macroscopique bascule réversiblement dans le registre caché
         (`I_obs(ρ_max) = 0` et `I_hidden(ρ_max) = I_tot`),
      4. **Admissibilité cohomologique :** l'information cachée au rebond reste bornée par
         le plafond entropique de l'obstruction de phase `H_{C¹}(G)` :
         `I_hidden(ρ) ≤ phaseObstructionEntropyCeiling R.d_phase κ_mode`. -/
theorem unitary_information_conservation_across_bounce
    {S : SpectralEvolutionSystem}
    [NormedAddCommGroup S.State] [NormedSpace ℝ S.State] [Fintype S.Mode]
    {G : AbstractSpectralGenerator S} {sig : AdmissibleDissipativeSignature}
    (R : FiniteHiddenEntropyRegister G sig)
    {I_tot ρ ρ_max κ_mode : ℝ}
    (hI : 0 < I_tot) (hρ0 : 0 ≤ ρ) (hρmax : 0 < ρ_max) (h_sub : ρ ≤ ρ_max)
    (hκ : 0 < κ_mode)
    (h_cap : I_tot ≤ hiddenModeEntropy R.d_hidden κ_mode) :
    observableCosmicInformation I_tot ρ ρ_max + hiddenCosmicInformation I_tot ρ ρ_max = I_tot ∧
    (0 ≤ observableCosmicInformation I_tot ρ ρ_max ∧
     0 ≤ hiddenCosmicInformation I_tot ρ ρ_max ∧
     hiddenCosmicInformation I_tot ρ ρ_max ≤ I_tot) ∧
    (ρ = ρ_max →
      observableCosmicInformation I_tot ρ ρ_max = 0 ∧
      hiddenCosmicInformation I_tot ρ ρ_max = I_tot) ∧
    hiddenCosmicInformation I_tot ρ ρ_max ≤ phaseObstructionEntropyCeiling R.d_phase κ_mode := by
  have h_div_nonneg : 0 ≤ ρ / ρ_max := div_nonneg hρ0 hρmax.le
  have h_div_le_one : ρ / ρ_max ≤ 1 := (div_le_one hρmax).mpr h_sub
  have h_hid_le_I : hiddenCosmicInformation I_tot ρ ρ_max ≤ I_tot := by
    unfold hiddenCosmicInformation
    calc I_tot * (ρ / ρ_max) ≤ I_tot * 1 := mul_le_mul_of_nonneg_left h_div_le_one hI.le
      _ = I_tot := mul_one I_tot
  have h_ent := hidden_entropy_bounded_by_phase_obstruction R hκ
  refine ⟨?_, ⟨?_, ?_, h_hid_le_I⟩, ?_, ?_⟩
  · unfold observableCosmicInformation hiddenCosmicInformation
    ring
  · unfold observableCosmicInformation
    exact mul_nonneg hI.le (by linarith)
  · unfold hiddenCosmicInformation
    exact mul_nonneg hI.le h_div_nonneg
  · intro h_bounce
    unfold observableCosmicInformation hiddenCosmicInformation
    rw [h_bounce, div_self hρmax.ne', sub_self, mul_zero, mul_one]
    exact ⟨rfl, rfl⟩
  · linarith [h_ent.2.1]

#print axioms hidden_entropy_bounded_by_phase_obstruction
#print axioms unitary_information_conservation_across_bounce

end MCDS.HiddenModeEntropyBounce

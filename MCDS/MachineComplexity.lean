import MCDS.MachineEntropy

/-!
# MachineComplexity.lean
## Phase A3 : Profil de Complexité Structurelle, Monotonie & Invariance

Ce module unifie les quatre invariants structurels d'une machine réalisatrice minimale
(`hiddenModeDimension`, `dynamicInformationDimension`, `hiddenClockComplexity`,
`architecturalDepth`) en un objet algébrique unique `MachineComplexityProfile`,
et établit ses lois de monotonie, de réduction minimale et d'invariance.

### Architecture du module (4 sections, preuves complètes)
1. **Profil de Complexité Canonique `MachineComplexityProfile` & Préordre** :
   - Définition de `complexityProfile : AdmissibleDissipativeSignature → MachineComplexityProfile`,
   - Préordre naturel `ComplexityLe` composante par composante sur `(WithTop ℕ)⁴`.
2. **Lois de Monotonie & Réduction Minimale (`Class2`)** :
   - `complexity_information_le_hidden_modes` (`I(Sig) ≤ H(Sig)`),
   - `class2_minimal_complexity_profile` (`H = 0, I = 0, C ≤ 1, depth = 0`),
   - `masked_modes_hidden_complexity_monotone` (monotonie sous perte d'observabilité).
3. **Caractérisation de l'Équivalence Architecturale par le Profil** :
   - `complexityProfile_eq_iff_architecturallyEquivalent`.
4. **Invariance du Profil de Complexité sous `MachineIso`** :
   - `machineIso_preserves_complexityProfile`.
-/

namespace MachineComplexity

open SpectralEvolutionSystem
open MachineClassification
open MachineMorphisms
open MachineInvariants
open MachineEntropy

-- ============================================================================
-- 1. PROFIL DE COMPLEXITÉ STRUCTURELLE & PRÉORDRE DE COMPLEXITÉ
-- ============================================================================

/-- Profil complet de complexité structurelle d'une machine réalisatrice minimale,
    regroupant ses quatre invariants fondamentaux dans `(WithTop ℕ)⁴`. -/
structure MachineComplexityProfile where
  hiddenModes : WithTop ℕ
  dynamicInfo : WithTop ℕ
  clockStates : WithTop ℕ
  depth       : WithTop ℕ
  deriving DecidableEq

/-- Extraction du profil canonique `complexityProfile Sig` d'une signature dissipative. -/
noncomputable def complexityProfile
    (Sig : AdmissibleDissipativeSignature) : MachineComplexityProfile where
  hiddenModes := hiddenModeDimension Sig
  dynamicInfo := dynamicInformationDimension Sig
  clockStates := hiddenClockComplexity Sig
  depth       := architecturalDepth Sig

/-- Relation de domination de complexité composante par composante (`P₁ ≤ P₂`). -/
def ComplexityLe (P₁ P₂ : MachineComplexityProfile) : Prop :=
  P₁.hiddenModes ≤ P₂.hiddenModes ∧
  P₁.dynamicInfo ≤ P₂.dynamicInfo ∧
  P₁.clockStates ≤ P₂.clockStates ∧
  P₁.depth ≤ P₂.depth

-- THÉORÈME 1.1 (Structure de Préordre de `ComplexityLe` : Réflexivité & Transitivité) :
theorem complexityLe_refl (P : MachineComplexityProfile) : ComplexityLe P P :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩

theorem complexityLe_trans {P₁ P₂ P₃ : MachineComplexityProfile}
    (h₁₂ : ComplexityLe P₁ P₂) (h₂₃ : ComplexityLe P₂ P₃) :
    ComplexityLe P₁ P₃ :=
  ⟨le_trans h₁₂.1 h₂₃.1,
   le_trans h₁₂.2.1 h₂₃.2.1,
   le_trans h₁₂.2.2.1 h₂₃.2.2.1,
   le_trans h₁₂.2.2.2 h₂₃.2.2.2⟩

theorem complexityLe_antisymm {P₁ P₂ : MachineComplexityProfile}
    (h₁₂ : ComplexityLe P₁ P₂) (h₂₁ : ComplexityLe P₂ P₁) :
    P₁ = P₂ := by
  cases P₁; cases P₂
  simp only [MachineComplexityProfile.mk.injEq]
  exact ⟨le_antisymm h₁₂.1 h₂₁.1,
         le_antisymm h₁₂.2.1 h₂₁.2.1,
         le_antisymm h₁₂.2.2.1 h₂₁.2.2.1,
         le_antisymm h₁₂.2.2.2 h₂₁.2.2.2⟩

-- ============================================================================
-- 2. LOIS DE MONOTONIE & PROFIL MINIMAL SUR LA STRATE MARKOVIENNE
-- ============================================================================

-- THÉORÈME 2.1 (Hiérarchie Interne : Information Dynamique ≤ Modes Cachés) :
theorem profile_dynamicInfo_le_hiddenModes
    (Sig : AdmissibleDissipativeSignature) :
    (complexityProfile Sig).dynamicInfo ≤ (complexityProfile Sig).hiddenModes :=
  dynamicInformationDimension_le_hiddenModeDimension Sig

-- THÉORÈME 2.2 (Profil Minimal sur la Strate Observable `Class2`) :
-- Toute signature de `RealizabilityClass2` possède un profil de complexité minimal :
--   `hiddenModes = 0`, `dynamicInfo = 0`, `clockStates ≤ 1`, `depth = 0`.
theorem class2_minimal_complexity_profile
    {Sig : AdmissibleDissipativeSignature}
    (h_c2 : RealizabilityClass2 Sig) :
    (complexityProfile Sig).hiddenModes = (0 : ℕ) ∧
    (complexityProfile Sig).dynamicInfo = (0 : ℕ) ∧
    (complexityProfile Sig).clockStates ≤ (1 : ℕ) ∧
    (complexityProfile Sig).depth = (0 : ℕ) :=
  ⟨(hiddenModeDimension_eq_zero_iff Sig).mpr h_c2,
   class2_has_zero_dynamicInformationDimension h_c2,
   class2_implies_hiddenClockComplexity_le_one h_c2,
   class2_has_zero_architecturalDepth h_c2⟩

-- THÉORÈME 2.3 (Monotonie de la Complexité Cachée sous Perte d'Observabilité) :
-- Si `Sig_obs` est obtenue en masquant au plus `m` modes actifs de `Sig_full`, alors :
--   `(complexityProfile Sig_obs).hiddenModes ≤ (complexityProfile Sig_full).hiddenModes + m`.
theorem masked_modes_hiddenModes_monotone
    {Sig_full Sig_obs : AdmissibleDissipativeSignature}
    {m : ℕ} (embed : ℕ → ℕ) (h_inj : Function.Injective embed)
    (masked : Fin m → ℕ)
    (h_vis : ∀ (n k : ℕ), Sig_obs.S_traj n k = Sig_full.S_traj n (embed k))
    (h_mask : ∀ (n j : ℕ), (∀ k : ℕ, j ≠ embed k) → (∀ i : Fin m, j ≠ masked i) → Sig_full.S_traj n j = 0) :
    (complexityProfile Sig_obs).hiddenModes ≤
      (complexityProfile Sig_full).hiddenModes + (m : ℕ) :=
  hiddenModeDimension_le_of_masked_modes embed h_inj masked h_vis h_mask

-- ============================================================================
-- 3. CARACTÉRISATION DE L'ÉQUIVALENCE ARCHITECTURALE PAR LE PROFIL
-- ============================================================================

-- THÉORÈME 3.1 (Équivalence Exacte : `complexityProfile Sig₁ = complexityProfile Sig₂ ↔ ArchitecturallyEquivalent Sig₁ Sig₂`) :
theorem complexityProfile_eq_iff_architecturallyEquivalent
    (Sig₁ Sig₂ : AdmissibleDissipativeSignature) :
    complexityProfile Sig₁ = complexityProfile Sig₂ ↔
      ArchitecturallyEquivalent Sig₁ Sig₂ := by
  constructor
  · intro h_eq
    have h_hid : hiddenModeDimension Sig₁ = hiddenModeDimension Sig₂ :=
      congrArg MachineComplexityProfile.hiddenModes h_eq
    have h_clk : hiddenClockComplexity Sig₁ = hiddenClockComplexity Sig₂ :=
      congrArg MachineComplexityProfile.clockStates h_eq
    have h_inf : dynamicInformationDimension Sig₁ = dynamicInformationDimension Sig₂ :=
      congrArg MachineComplexityProfile.dynamicInfo h_eq
    exact ⟨h_hid, h_clk, h_inf⟩
  · intro h_arch
    obtain ⟨h_hid, h_clk, h_inf⟩ := h_arch
    have h_dep := architecturallyEquivalent_preserves_architecturalDepth ⟨h_hid, h_clk, h_inf⟩
    unfold complexityProfile
    simp only [MachineComplexityProfile.mk.injEq]
    exact ⟨h_hid, h_inf, h_clk, h_dep⟩

-- ============================================================================
-- 4. INVARIANCE DU PROFIL DE COMPLEXITÉ SOUS `MachineIso`
-- ============================================================================

-- THÉORÈME 4.1 (Tout Isomorphisme de Machines Minimales Préserve `complexityProfile`) :
theorem machineIso_preserves_complexityProfile
    {Sig₁ Sig₂ : AdmissibleDissipativeSignature}
    (iso : MachineIso Sig₁ Sig₂) :
    complexityProfile Sig₁ = complexityProfile Sig₂ :=
  (complexityProfile_eq_iff_architecturallyEquivalent Sig₁ Sig₂).mpr
    (machineIso_implies_architecturallyEquivalent iso).1

#print axioms complexityLe_antisymm
#print axioms profile_dynamicInfo_le_hiddenModes
#print axioms class2_minimal_complexity_profile
#print axioms masked_modes_hiddenModes_monotone
#print axioms complexityProfile_eq_iff_architecturallyEquivalent
#print axioms machineIso_preserves_complexityProfile

end MachineComplexity

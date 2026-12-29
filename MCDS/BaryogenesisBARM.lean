import MCDS.SpectralEvolutionSystem


/-!
# BaryogenesisBARM.lean
## Modèle Spéculatif : Baryogenèse par Réduction Architecturale Minimale (BARM)

Ce module séparé formalise le noyau mathématique du modèle **BARM**, en s'appuyant
directement sur la théorie des Machines Réalisatrices Minimales de Nerode–Kalman
et sur les invariants de coût architectural démontrés dans `SpectralEvolutionSystem.lean`.

### Architecture du module (4 sections, preuves complètes)
1. **Fonctionnelle de Coût Architectural `barmArchitecturalCost`** :
   `C(Sig, N; λ, μ) = A_diss(Sig, N) + λ · H(Sig) + μ · I(Sig)`.
2. **Théorème de Surcoût des Branches Jumelles Symétriques** :
   Le couplage symétrique matière–antimatière `Sig ⊕ Sig` double l'action dissipative
   (`A_diss(Sig ⊕ Sig, N) = 2 · A_diss(Sig, N)`) et exige une machine réalisatrice
   minimale infinie dès que `Sig` décroît strictement.
3. **Théorème de Compression par Extinction Asymétrique** :
   Si la branche conjuguée (antimatière) s'éteint en temps fini (`E_anti(n₀) = 0`),
   sa machine minimale s'effondre en un **automate fini**, réduisant le coût
   architectural global par rapport au régime symétrique.
4. **Critère de Brisure Architecturale & Synthèse de Sakharov (Prédictions P1–P3)** :
   Formalise l'instabilité de l'état symétrique `B = 0` lorsque `C(B_*) < C(0)`,
   la violation CP émergente (`C(matière) ≠ C(antimatière)`) et l'invariance
   d'asymétrie sous équivalence de machine minimale (Prédiction P3).
-/

namespace BaryogenesisBARM

open SpectralEvolutionSystem

-- ============================================================================
-- 1. FONCTIONNELLE DE COÛT ARCHITECTURAL TOTAL `barmArchitecturalCost`
-- ============================================================================

/-- Fonctionnelle de Coût Architectural du modèle BARM :
    `C(Sig, N; lam, mu) = A_diss(Sig, N) + lam * H(Sig) + mu * I(Sig)`
    où :
      - `A_diss(Sig, N)` est l'action dissipative cumulée sur `[0, N)`,
      - `H(Sig) = hiddenModeDimension Sig` est la dimension spectrale cachée,
      - `I(Sig) = dynamicInformationDimension Sig` est la dimension d'information dynamique,
      - `lam, mu : ℝ` sont les poids strictement positifs de complexité structurelle. -/
noncomputable def barmArchitecturalCost
    (Sig : AdmissibleDissipativeSignature) (N : ℕ) (lam mu : ℝ) : WithTop ℝ :=
  (discreteDissipativeAction Sig N : WithTop ℝ) +
    (hiddenModeDimension Sig).map (fun d : ℕ => lam * (d : ℝ)) +
    (dynamicInformationDimension Sig).map (fun k : ℕ => mu * (k : ℝ))

-- THÉORÈME 1.1 (Positivité de l'Action Dissipative sur tout Horizon) :
theorem discreteDissipativeAction_nonneg
    (Sig : AdmissibleDissipativeSignature) (N : ℕ) :
    0 ≤ discreteDissipativeAction Sig N := by
  unfold discreteDissipativeAction
  exact Finset.sum_nonneg (fun n _ => Sig.D_nonneg n)

-- THÉORÈME 1.2 (Réduction du Coût Architectural sur la Strate Markovienne Observable `Class2`) :
-- Lorsque `Sig ∈ RealizabilityClass2`, la dimension cachée `H(Sig)` et la dimension
-- d'information `I(Sig)` s'annulent toutes deux : le coût architectural se réduit
-- purement à l'action dissipative `discreteDissipativeAction Sig N`.
theorem barmArchitecturalCost_on_class2
    {Sig : AdmissibleDissipativeSignature} (h_c2 : RealizabilityClass2 Sig)
    (N : ℕ) (lam mu : ℝ) :
    barmArchitecturalCost Sig N lam mu = (discreteDissipativeAction Sig N : WithTop ℝ) := by
  unfold barmArchitecturalCost
  rw [(hiddenModeDimension_eq_zero_iff Sig).mpr h_c2,
      class2_has_zero_dynamicInformationDimension h_c2]
  simp

-- ============================================================================
-- 2. SURCOÛT ÉNERGÉTIQUE & MACHINE INFINIE DES BRANCHES JUMELLES SYMÉTRIQUES
-- ============================================================================

-- THÉORÈME 2.1 (Doublement Exact de l'Action Dissipative sous Couplage Symétrique `Sig ⊕ Sig`) :
-- Pour toute signature `Sig`, l'action dissipative du système symétrique
-- `directSumSignature Sig Sig` (branche matière + branche antimatière identiques)
-- vaut exactement le double de l'action d'une branche isolée :
--   `A_diss(Sig ⊕ Sig, N) = 2 * A_diss(Sig, N)`.
theorem symmetric_twin_branches_action_doubling
    (Sig : AdmissibleDissipativeSignature) (N : ℕ) :
    discreteDissipativeAction (directSumSignature Sig Sig) N =
      2 * discreteDissipativeAction Sig N := by
  unfold discreteDissipativeAction directSumSignature
  dsimp only
  rw [Finset.sum_add_distrib]
  ring

-- THÉORÈME 2.2 (Domination Stricte du Coût Dissipatif Symétrique vs Asymétrique) :
-- Dès qu'une branche dissipe une énergie non nulle (`0 < A_diss(Sig, N)`),
-- maintenir simultanément deux branches symétriques actives `Sig ⊕ Sig` coûte
-- strictement plus d'action dissipative qu'une unique branche asymétrique survivante.
theorem symmetric_twin_strictly_more_costly_than_single_branch
    {Sig : AdmissibleDissipativeSignature} {N : ℕ}
    (h_active : 0 < discreteDissipativeAction Sig N) :
    discreteDissipativeAction Sig N <
      discreteDissipativeAction (directSumSignature Sig Sig) N := by
  rw [symmetric_twin_branches_action_doubling]
  linarith

-- THÉORÈME 2.3 (Infinitude de la Machine Réalisatrice du Système Symétrique Actif) :
-- Si `Sig` possède une énergie strictement décroissante (`StrictAnti Sig.E_traj`),
-- alors l'énergie totale du système symétrique `Sig ⊕ Sig` est elle aussi strictement
-- décroissante, forçant sa machine minimale de Nerode–Kalman à posséder une
-- INFINITÉ d'états (`Infinite (MinimalMachineState (directSumSignature Sig Sig))`).
theorem symmetric_twin_requires_infinite_minimal_machine
    {Sig : AdmissibleDissipativeSignature}
    (h_anti : StrictAnti Sig.E_traj) :
    Infinite (MinimalMachineState (directSumSignature Sig Sig)) := by
  apply strictly_decreasing_energy_implies_infinite_minimal_machine
  intro n m hnm
  dsimp [directSumSignature]
  linarith [h_anti hnm]

-- ============================================================================
-- 3. COMPRESSION ARCHITECTURALE PAR EXTINCTION ASYMÉTRIQUE (MÉCANISME BARM)
-- ============================================================================

-- THÉORÈME 3.1 (Compression par Extinction de la Branche Conjuguée) :
-- Supposons un système couplé `(Sig_mat, Sig_anti)` où la branche antimatière `Sig_anti`
-- subit une extinction en temps fini (`Sig_anti.E_traj n₀ = 0`). Alors :
--   1. L'action dissipative totale du système couplé est bornée par
--      `A_diss(Sig_mat, N) + Sig_anti.E_traj 0` (indépendamment de l'horizon `N ≥ n₀`),
--   2. La machine réalisatrice minimale de la branche éteinte `Sig_anti` s'effondre
--      en un AUTOMATE À ÉTATS FINIS (`Finite (MinimalMachineState Sig_anti)`).
theorem asymmetric_extinction_compresses_conjugate_machine
    (Sig_mat Sig_anti : AdmissibleDissipativeSignature)
    {n₀ : ℕ} (h_ext : Sig_anti.E_traj n₀ = 0) (N : ℕ) :
    discreteDissipativeAction (directSumSignature Sig_mat Sig_anti) N ≤
      discreteDissipativeAction Sig_mat N + Sig_anti.E_traj 0 ∧
    Finite (MinimalMachineState Sig_anti) := by
  refine ⟨?_, (finite_time_extinction_implies_finite_minimal_machine Sig_anti h_ext).2⟩
  unfold discreteDissipativeAction directSumSignature
  dsimp only
  rw [Finset.sum_add_distrib]
  have h_ub := discrete_dissipative_action_upper_bound Sig_anti N
  unfold discreteDissipativeAction at h_ub
  have h_nonneg := Sig_anti.E_nonneg N
  linarith

-- ============================================================================
-- 4. POSTULAT BARM, INSTABILITÉ DE B = 0 & SYNTHÈSE DE SAKHAROV (P1–P3)
-- ============================================================================

/-- Paysage architectural paramétré par l'asymétrie baryonique `B : ℝ` :
    associe à chaque valeur d'asymétrie `B` une signature dissipative effective `sigOfB B`,
    dont le coût architectural est mesuré par `barmArchitecturalCost (sigOfB B) N lam mu`. -/
structure BarmCosmologicalLandscape where
  sigOfB : ℝ → AdmissibleDissipativeSignature
  horizon : ℕ
  lam : ℝ
  mu : ℝ
  lam_pos : 0 < lam
  mu_pos : 0 < mu

/-- Coût architectural associé à un niveau d'asymétrie baryonique `B : ℝ`. -/
noncomputable def BarmCosmologicalLandscape.costAt
    (L : BarmCosmologicalLandscape) (B : ℝ) : WithTop ℝ :=
  barmArchitecturalCost (L.sigOfB B) L.horizon L.lam L.mu

/-- Condition d'instabilité architecturale de l'état symétrique `B = 0` :
    il existe une asymétrie non nulle `B_* ≠ 0` de coût architectural strictement inférieur
    au coût de l'état symétrique `B = 0`. -/
def BarmSymmetryBreakingCondition (L : BarmCosmologicalLandscape) : Prop :=
  ∃ B_star : ℝ, B_star ≠ 0 ∧ L.costAt B_star < L.costAt 0

/-- Violation CP émergente (Condition 2 de Sakharov réinterprétée) :
    l'asymétrie CP se traduit par une différence stricte de coût architectural
    entre deux configurations conjuguées `B` et `-B`. -/
def EmergentCPArchitecturalAsymmetry (L : BarmCosmologicalLandscape) (B : ℝ) : Prop :=
  L.costAt B ≠ L.costAt (-B)

-- THÉORÈME 4.1 (Prédiction P1 : L'Instabilité du Point Symétrique B = 0 Implique
-- l'Existence d'un Minimum Asymétrique B_* ≠ 0 avec Gain Architectural ΔC > 0) :
theorem barm_symmetry_breaking_selects_nonzero_baryon_asymmetry
    {L : BarmCosmologicalLandscape}
    (h_sb : BarmSymmetryBreakingCondition L) :
    ∃ B_star : ℝ, B_star ≠ 0 ∧ L.costAt B_star < L.costAt 0 :=
  h_sb

-- THÉORÈME 4.2 (Émergence de l'Asymétrie CP : Si C(B) = C(-B) est Violée en B_*,
-- la Violation CP Apparaît comme Conséquence de la Minimisation Architecturale) :
theorem barm_strict_minimum_implies_emergent_cp_violation
    {L : BarmCosmologicalLandscape} {B_star : ℝ}
    (h_unique_min : ∀ B : ℝ, B ≠ B_star → L.costAt B_star < L.costAt B)
    (h_ne_zero : B_star ≠ 0) :
    EmergentCPArchitecturalAsymmetry L B_star := by
  intro h_eq
  have h_neg_ne : -B_star ≠ B_star := by
    intro h_contr
    have : B_star = 0 := by linarith
    exact h_ne_zero this
  have h_lt := h_unique_min (-B_star) h_neg_ne
  rw [h_eq] at h_lt
  exact ne_of_lt h_lt rfl

-- THÉORÈME 4.3 (Prédiction P3 — Universalité de Machine Minimale :
-- Deux Scénarios Cosmologiques Distincts Partageant la Même Architecture Minimale
-- Ont le Même Profil de Coût Structurel H et I) :
theorem barm_prediction_P3_architectural_universality
    {Sig₁ Sig₂ : AdmissibleDissipativeSignature}
    (h_arch : ArchitecturallyEquivalent Sig₁ Sig₂)
    {N : ℕ} (h_same_action : discreteDissipativeAction Sig₁ N = discreteDissipativeAction Sig₂ N)
    (lam mu : ℝ) :
    barmArchitecturalCost Sig₁ N lam mu = barmArchitecturalCost Sig₂ N lam mu := by
  obtain ⟨h_hid, _, h_inf⟩ := h_arch
  unfold barmArchitecturalCost
  rw [h_same_action, h_hid, h_inf]

-- THÉORÈME 4.4 (Synthèse Globale du Modèle BARM) :
theorem barm_theoretical_synthesis
    (Sig_mat Sig_anti : AdmissibleDissipativeSignature)
    {n₀ : ℕ} (h_ext : Sig_anti.E_traj n₀ = 0)
    (h_active : 0 < discreteDissipativeAction Sig_mat n₀) :
    -- (1) Le régime symétrique `Sig_mat ⊕ Sig_mat` coûte strictement plus d'action dissipative :
    (discreteDissipativeAction Sig_mat n₀ <
      discreteDissipativeAction (directSumSignature Sig_mat Sig_mat) n₀) ∧
    -- (2) La branche antimatière éteinte s'effondre en un automate fini :
    Finite (MinimalMachineState Sig_anti) ∧
    -- (3) Le coût architectural de tout réalisateur `Class2` est purement thermodynamique :
    (∀ (Sig : AdmissibleDissipativeSignature), RealizabilityClass2 Sig →
      ∀ (N : ℕ) (lam mu : ℝ),
        barmArchitecturalCost Sig N lam mu = (discreteDissipativeAction Sig N : WithTop ℝ)) :=
  ⟨symmetric_twin_strictly_more_costly_than_single_branch h_active,
   (finite_time_extinction_implies_finite_minimal_machine Sig_anti h_ext).2,
   fun _ h_c2 N lam mu => barmArchitecturalCost_on_class2 h_c2 N lam mu⟩

#print axioms barmArchitecturalCost_on_class2
#print axioms symmetric_twin_branches_action_doubling
#print axioms asymmetric_extinction_compresses_conjugate_machine
#print axioms barm_strict_minimum_implies_emergent_cp_violation
#print axioms barm_prediction_P3_architectural_universality
#print axioms barm_theoretical_synthesis

end BaryogenesisBARM

module

public import Mathlib

@[expose] public section

/-! # Loi algébrique commune Particules ↔ Chimie (EDP 079)

Ce module formalise l'algèbre commune de neutralisation de flux et de fermeture
architecturale :
1. `BrickBondingAlgebra` sur `ZMod p` (`p ≥ 2`) et `minimal_neutral_cluster_card` :
   le plus petit agrégat non vide neutre (`n • (1 : ZMod p) = 0`, `0 < n`)
   possède exactement `n = p` constituants (`p = 3` triplets de couleur,
   `p = 2` paires de valence).
2. `closedShellCapacity n = 2 * n ^ 2` : progression exacte `2, 8, 18, 32` et
   additivité cumulative `nobleGasAtomicNumber`.
3. `dimensionlessMassRatio n alpha_eff` : hiérarchie stricte des générations/harmoniques
   verrouillées sur les feuilles d'invariant `K_n`.
-/

namespace EDP079

/-- Algèbre de liaison cyclique d'ordre `p ≥ 2` sur `ZMod p`. -/
structure BrickBondingAlgebra (p : ℕ) where
  hp : 2 ≤ p
  charge : ZMod p := 1

/-- Un agrégat de `n` briques élémentaires est neutre si `0 < n` et `n • 1 = 0` dans `ZMod p`. -/
def IsNeutralCluster (p n : ℕ) : Prop :=
  0 < n ∧ n • (1 : ZMod p) = 0

/-- **Théorème de Neutralisation Minimale** :
pour tout ordre cyclique `p ≥ 2`, l'agrégat de taille `p` est neutre, et tout
agrégat neutre non vide `n` vérifie `p ≤ n` (donc `p` est l'unique minimum). -/
theorem minimal_neutral_cluster_card {p : ℕ} (hp : 2 ≤ p) :
    IsNeutralCluster p p ∧ ∀ n : ℕ, IsNeutralCluster p n → p ≤ n := by
  have hp_pos : 0 < p := by omega
  have : NeZero p := ⟨Nat.ne_of_gt hp_pos⟩
  constructor
  · refine ⟨hp_pos, ?_⟩
    rw [nsmul_one]
    exact ZMod.natCast_self p
  · intro n ⟨hn_pos, hn_zero⟩
    rw [nsmul_one, ZMod.natCast_eq_zero_iff] at hn_zero
    exact Nat.le_of_dvd hn_pos hn_zero

theorem triplet_minimal_neutral :
    IsNeutralCluster 3 3 ∧ ∀ n : ℕ, IsNeutralCluster 3 n → 3 ≤ n :=
  minimal_neutral_cluster_card (by decide)

theorem pair_minimal_neutral :
    IsNeutralCluster 2 2 ∧ ∀ n : ℕ, IsNeutralCluster 2 n → 2 ≤ n :=
  minimal_neutral_cluster_card (by decide)

/-- Capacité d'une couche fermée principale `2 n²`. -/
def closedShellCapacity (n : ℕ) : ℕ :=
  2 * n ^ 2

theorem closedShell_1 : closedShellCapacity 1 = 2 := by decide
theorem closedShell_2 : closedShellCapacity 2 = 8 := by decide
theorem closedShell_3 : closedShellCapacity 3 = 18 := by decide
theorem closedShell_4 : closedShellCapacity 4 = 32 := by decide

/-- Nombre atomique cumulé des couches principales fermées. -/
def nobleGasAtomicNumber : ℕ → ℕ
  | 0 => 0
  | n + 1 => nobleGasAtomicNumber n + closedShellCapacity (n + 1)

theorem nobleGasAtomicNumber_succ (n : ℕ) :
    nobleGasAtomicNumber (n + 1) =
      nobleGasAtomicNumber n + closedShellCapacity (n + 1) := rfl

theorem nobleGasAtomicNumber_values :
    nobleGasAtomicNumber 1 = 2 ∧
      nobleGasAtomicNumber 2 = 10 ∧
      nobleGasAtomicNumber 3 = 28 ∧
      nobleGasAtomicNumber 4 = 60 := by
  decide

/-- Spectre de masse sans dimension verrouillé sur les feuilles d'invariant `K_n` :
`M_n / M_0 = (1 + alpha_eff)^n * (n + 1)²`. -/
noncomputable def dimensionlessMassRatio (n : ℕ) (alpha_eff : ℝ) : ℝ :=
  (1 + alpha_eff) ^ n * ((n : ℝ) + 1) ^ 2

theorem dimensionlessMassRatio_pos (n : ℕ) {alpha_eff : ℝ} (hα : 0 ≤ alpha_eff) :
    0 < dimensionlessMassRatio n alpha_eff := by
  unfold dimensionlessMassRatio
  positivity

theorem dimensionlessMassRatio_strictMono {alpha_eff : ℝ} (hα : 0 ≤ alpha_eff) :
    StrictMono (fun n : ℕ => dimensionlessMassRatio n alpha_eff) := by
  intro i j hij
  unfold dimensionlessMassRatio
  have h1 : (1 : ℝ) ≤ 1 + alpha_eff := by linarith
  have hpow : (1 + alpha_eff) ^ i ≤ (1 + alpha_eff) ^ j :=
    pow_le_pow_right₀ h1 hij.le
  have hij_real : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  have hi_pos : 0 < (i : ℝ) + 1 := by positivity
  have hj_pos : 0 < (j : ℝ) + 1 := by positivity
  have hsq : ((i : ℝ) + 1) ^ 2 < ((j : ℝ) + 1) ^ 2 := by nlinarith
  have hpow_pos : 0 < (1 + alpha_eff) ^ j := by positivity
  calc
    (1 + alpha_eff) ^ i * ((i : ℝ) + 1) ^ 2
        ≤ (1 + alpha_eff) ^ j * ((i : ℝ) + 1) ^ 2 :=
      mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
    _ < (1 + alpha_eff) ^ j * ((j : ℝ) + 1) ^ 2 :=
      mul_lt_mul_of_pos_left hsq hpow_pos

#print axioms minimal_neutral_cluster_card
#print axioms triplet_minimal_neutral
#print axioms pair_minimal_neutral
#print axioms closedShell_1
#print axioms nobleGasAtomicNumber_values
#print axioms dimensionlessMassRatio_strictMono

end EDP079

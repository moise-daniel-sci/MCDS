module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import MCDS.RegularBlackHoleDeSitterP10
public import MCDS.Loi19AdvenanceP10
public import MCDS.VacuumCatastropheResolutionP10

@[expose] public section

/-!
# HorizonAdvenanceAcousticBridgeP10.lean
Formalisation Lean 4 du **Chantier 2 & amorce du Chantier 3** :
Unification formelle entre :
1. **Horizon métrique régulier** (`regularMetricF G M r_h r_c = 0`),
2. **Basculement de la raideur acoustique effective** `C(r) = ρ * c² * f(r)`
   (`C > 0` à l'extérieur → vitesse réelle via `edp079_acoustic_speed_exists` ;
    `C = 0` sur l'horizon ; `C < 0` à l'intérieur),
3. **Advenance (Loi 19)** : lorsque la tension fondamentale `T₀` est couplée à la
   raideur acoustique (`T₀ = α * C` avec `α > 0`), le franchissement de l'horizon
   (`C < 0`) déclenche rigoureusement `RegimeTransition` (`CSU → RSU`),
4. **Couplage à paramètre unique `ℓ₀ = √(ε / κ)` (Chantier 3)** : le même `ε`
   contrôle la borne UV du vide (`2 · (ε √ε)⁻¹`) et la géométrie régulière `r_c = √(ε / κ)`.
-/

namespace DanielUnifiedBridge

open DanielRGL DanielLoi19 DanielRegularBH DanielVacuumCatastrophe EDP079

/-- Raideur acoustique effective associée à la métrique régulière `f(r)` :
    `C_eff(r) = ρ * c² * regularMetricF G M r r_c`. -/
noncomputable def acousticEffectiveStiffness (ρ c G M r r_c : ℝ) : ℝ :=
  ρ * c ^ 2 * regularMetricF G M r r_c

-- THÉORÈME 1 (Équivalence exacte Horizon Métrique ↔ Annulation de Raideur Acoustique) :
theorem horizon_iff_acoustic_stiffness_zero
    {ρ c G M r r_c : ℝ} (hρ : 0 < ρ) (hc : 0 < c) :
    regularMetricF G M r r_c = 0 ↔ acousticEffectiveStiffness ρ c G M r r_c = 0 := by
  unfold acousticEffectiveStiffness
  have hrc_ne : ρ * c ^ 2 ≠ 0 := mul_ne_zero (ne_of_gt hρ) (pow_ne_zero 2 (ne_of_gt hc))
  constructor
  · intro hf
    rw [hf, mul_zero]
  · intro hC
    rcases mul_eq_zero.mp hC with h0 | hf
    · exact absurd h0 hrc_ne
    · exact hf

-- THÉORÈME 2 (Régime extérieur `f(r) > 0` ⇒ Vitesse acoustique & Masse de Daniel) :
-- Hors horizon, `C_eff(r) > 0`, donc `edp079_acoustic_speed_exists` fournit `c_loc > 0`
-- tel que `c_loc² = c² * f(r)` et la masse effective de Daniel vaut `E / (c² * f(r))`.
theorem exterior_acoustic_daniel_mass
    {E ρ c G M r r_c : ℝ}
    (hE : 0 < E) (hρ : 0 < ρ) (hc : 0 < c)
    (hG : 0 < G) (hM : 0 < M) (hr : 0 < r) (hrc : 0 < r_c)
    (h_ext : 0 < regularMetricF G M r r_c) :
    let C := acousticEffectiveStiffness ρ c G M r r_c
    ∃ c_loc : ℝ, 0 < c_loc ∧ ρ * c_loc ^ 2 = C ∧
      danielEffectiveMass E c_loc = E / (c ^ 2 * regularMetricF G M r r_c) ∧
      E / c ^ 2 < danielEffectiveMass E c_loc := by
  intro C
  have hC_pos : 0 < C := by
    dsimp [C, acousticEffectiveStiffness]
    exact mul_pos (mul_pos hρ (sq_pos_of_pos hc)) h_ext
  have hf_lt : regularMetricF G M r r_c < 1 :=
    (regularMetricF_deSitter_core_bound hG hM hr hrc).2
  have h_sublum : C < ρ * c ^ 2 := by
    dsimp [C, acousticEffectiveStiffness]
    nlinarith [mul_pos hρ (sq_pos_of_pos hc)]
  obtain ⟨c_loc, hcloc_pos, h_sq, h_mass, h_amp⟩ :=
    danielMass_of_acoustic_stiffness hE hc hρ hC_pos h_sublum
  refine ⟨c_loc, hcloc_pos, h_sq, ?_, h_amp⟩
  rw [h_mass]
  dsimp [C, acousticEffectiveStiffness]
  have hρ_ne : ρ ≠ 0 := ne_of_gt hρ
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hf_ne : regularMetricF G M r r_c ≠ 0 := ne_of_gt h_ext
  field_simp [hρ_ne, hc_ne, hf_ne]

-- THÉORÈME 3 (Régime intérieur `f(r) < 0` ⇒ Raideur négative & Advenance Loi 19) :
-- Sous l'horizon (`f(r) < 0`), la raideur acoustique devient strictement négative (`C < 0`).
-- Si la tension fondamentale `T₀` vérifie `T₀ = α * C` (`α > 0`), et que le champ `φ`
-- est dans le noyau modal de `D`, alors la Loi 19 déclenche la transition `CSU → RSU`.
theorem interior_negative_stiffness_triggers_advenance
    {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] {N : ℕ}
    (sys : AdvenanceSystem V W N)
    (h_exp : sys.phi = ∑ n : Fin N, sys.A n • sys.U n)
    (h_modes : ∀ n : Fin N, sys.D (sys.U n) = 0)
    {ρ c G M r r_c α : ℝ}
    (hρ : 0 < ρ) (hc : 0 < c) (hα : 0 < α)
    (h_int : regularMetricF G M r r_c < 0)
    (h_tension : sys.T0 = α * acousticEffectiveStiffness ρ c G M r r_c) :
    acousticEffectiveStiffness ρ c G M r r_c < 0 ∧
      RegimeTransition sys RegimeKind.CSU RegimeKind.RSU := by
  have hC_neg : acousticEffectiveStiffness ρ c G M r r_c < 0 := by
    unfold acousticEffectiveStiffness
    exact mul_neg_of_pos_of_neg (mul_pos hρ (sq_pos_of_pos hc)) h_int
  have hT0_neg : sys.T0 < 0 := by
    rw [h_tension]
    exact mul_neg_of_pos_of_neg hα hC_neg
  have hD : sys.D sys.phi = 0 := modal_kernel_implies_advenance sys h_exp h_modes
  have h_crit : AdvenanceCriterion sys := ⟨hD, h_exp, hT0_neg⟩
  have h_diff : RegimeKind.CSU ≠ RegimeKind.RSU := by decide
  exact ⟨hC_neg, (advenance_triggers_transition h_crit h_diff).1⟩

-- THÉORÈME 4 (Contrainte croisée à paramètre unique `ℓ₀ = √(ε / κ)` — Chantier 3) :
-- Lorsque `r_c = √(ε / κ)` (échelle tension–flexion), `ℓ₀` contrôle simultanément :
--   (1) la borne UV uniforme du vide pour tout cutoff `N`, et
--   (2) l'encadrement quadratique du cœur de de Sitter `1 - (2GM/ℓ₀³) r² ≤ f(r) < 1`.
theorem single_scale_uv_and_deSitter_core
    {κ ε G M r : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (hG : 0 < G) (hM : 0 < M) (hr : 0 < r)
    (N : ℕ) :
    let ℓ₀ := Real.sqrt (ε / κ)
    vacuumEnergyCutoffSum κ ε N ≤ 2 * (ε * Real.sqrt ε)⁻¹ ∧
      (1 - (2 * G * M / ℓ₀ ^ 3) * r ^ 2 ≤ regularMetricF G M r ℓ₀ ∧
        regularMetricF G M r ℓ₀ < 1) := by
  intro ℓ₀
  have hℓ₀_pos : 0 < ℓ₀ := Real.sqrt_pos.mpr (div_pos hε hκ)
  exact ⟨vacuumEnergyCutoffSum_uniform_bound hκ.le hε N,
         regularMetricF_deSitter_core_bound hG hM hr hℓ₀_pos⟩

#print axioms horizon_iff_acoustic_stiffness_zero
#print axioms exterior_acoustic_daniel_mass
#print axioms interior_negative_stiffness_triggers_advenance
#print axioms single_scale_uv_and_deSitter_core

end DanielUnifiedBridge

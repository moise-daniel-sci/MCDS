module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import MCDS.DanielEquationAndRGLP10

@[expose] public section

/-!
# RegularBlackHoleDeSitterP10.lean
Formalisation Lean 4 de la **métrique régulière à noyau de de Sitter**
(`m(r) = M (1 - exp(-(r/r_c)³))`, `f(r) = 1 - 2 G m(r) / r`), de la suppression
rigoureuse de la singularité en `r → 0⁺`, de l'existence d'horizons `f(r_h) = 0`,
et du raccordement avec l'Équation de Daniel (`MCDS.DanielEquationAndRGLP10`).
-/

namespace DanielRegularBH

open Filter Topology
open DanielRGL

/-- Profil de masse régularisé à cœur de de Sitter :
    `m(r) = M * (1 - exp(-(r / r_c)³))`. -/
noncomputable def kerrRegularizedMass (M r r_c : ℝ) : ℝ :=
  M * (1 - Real.exp (-((r / r_c) ^ 3)))

lemma kerrRegularizedMass_bounds
    {M r r_c : ℝ} (hM : 0 < M) (hr : 0 < r) (hrc : 0 < r_c) :
    0 < kerrRegularizedMass M r r_c ∧ kerrRegularizedMass M r r_c < M := by
  unfold kerrRegularizedMass
  have h_pos_ratio : 0 < (r / r_c) ^ 3 := pow_pos (div_pos hr hrc) 3
  have h_exp_lt : Real.exp (-((r / r_c) ^ 3)) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  have h_exp_pos : 0 < Real.exp (-((r / r_c) ^ 3)) := Real.exp_pos _
  refine ⟨mul_pos hM (sub_pos.mpr h_exp_lt), ?_⟩
  have h_lt_one : 1 - Real.exp (-((r / r_c) ^ 3)) < 1 := by linarith
  nlinarith

/-- Fonction métrique radiale régulière :
    `f(r) = 1 - 2 * G * m(r) / r` où `m(r) = M * (1 - exp(-(r / r_c)³))`. -/
noncomputable def regularMetricF (G M r r_c : ℝ) : ℝ :=
  1 - 2 * G * kerrRegularizedMass M r r_c / r

-- THÉORÈME 1 (Borne du cœur de de Sitter : `1 - (2GM/r_c³) r² ≤ f(r) < 1`) :
-- Loin de diverger en `-∞` comme Schwarzschild (`1 - 2GM/r`), `f(r)` est encadrée
-- quadratiquement près de l'origine, démontrant un cœur régulier de type de Sitter.
theorem regularMetricF_deSitter_core_bound
    {G M r r_c : ℝ} (hG : 0 < G) (hM : 0 < M) (hr : 0 < r) (hrc : 0 < r_c) :
    1 - (2 * G * M / r_c ^ 3) * r ^ 2 ≤ regularMetricF G M r r_c ∧
      regularMetricF G M r r_c < 1 := by
  unfold regularMetricF
  have hm := kerrRegularizedMass_bounds hM hr hrc
  have h_pos_term : 0 < 2 * G * kerrRegularizedMass M r r_c / r :=
    div_pos (mul_pos (mul_pos two_pos hG) hm.1) hr
  refine ⟨?_, by linarith⟩
  have h_exp : 1 - (r / r_c) ^ 3 ≤ Real.exp (-((r / r_c) ^ 3)) := by
    linarith [Real.add_one_le_exp (-((r / r_c) ^ 3))]
  have h_mass_le : kerrRegularizedMass M r r_c ≤ M * (r / r_c) ^ 3 := by
    unfold kerrRegularizedMass
    have h1 : 1 - Real.exp (-((r / r_c) ^ 3)) ≤ (r / r_c) ^ 3 := by linarith
    exact mul_le_mul_of_nonneg_left h1 hM.le
  have h_div_le :
      2 * G * kerrRegularizedMass M r r_c / r ≤
        (2 * G * M / r_c ^ 3) * r ^ 2 := by
    have h2G : 0 ≤ 2 * G := by positivity
    have h_num : 2 * G * kerrRegularizedMass M r r_c ≤ 2 * G * (M * (r / r_c) ^ 3) :=
      mul_le_mul_of_nonneg_left h_mass_le h2G
    have h_step : 2 * G * kerrRegularizedMass M r r_c / r ≤
        (2 * G * (M * (r / r_c) ^ 3)) / r :=
      div_le_div_of_nonneg_right h_num hr.le
    have h_eq : (2 * G * (M * (r / r_c) ^ 3)) / r = (2 * G * M / r_c ^ 3) * r ^ 2 := by
      have hr_ne : r ≠ 0 := ne_of_gt hr
      have hrc_ne : r_c ≠ 0 := ne_of_gt hrc
      field_simp [hr_ne, hrc_ne]
    linarith
  linarith

-- THÉORÈME 2 (Suppression de la singularité centrale : `f(r) → 1` quand `r → 0⁺`) :
theorem regularMetricF_tendsto_one_zero
    {G M r_c : ℝ} (hG : 0 < G) (hM : 0 < M) (hrc : 0 < r_c) :
    Tendsto (fun r => regularMetricF G M r r_c) (𝓝[>] 0) (𝓝 1) := by
  have h_lower : Tendsto (fun r : ℝ => 1 - (2 * G * M / r_c ^ 3) * r ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have h_cont : Continuous (fun r : ℝ => 1 - (2 * G * M / r_c ^ 3) * r ^ 2) := by
      continuity
    have h0 : (1 - (2 * G * M / r_c ^ 3) * (0 : ℝ) ^ 2) = 1 := by ring
    simpa [h0] using (h_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have h_upper : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] 0) (𝓝 1) := tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower h_upper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (regularMetricF_deSitter_core_bound hG hM hr hrc).1
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact le_of_lt (regularMetricF_deSitter_core_bound hG hM hr hrc).2

-- THÉORÈME 3 (Existence d'horizon par transition de signe `f(r₁) > 0 > f(r₂)`) :
theorem regularMetricF_horizon_exists
    {G M r_c r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂)
    (hf₁ : 0 ≤ regularMetricF G M r₁ r_c)
    (hf₂ : regularMetricF G M r₂ r_c ≤ 0) :
    ∃ r_h ∈ Set.Icc r₁ r₂, regularMetricF G M r_h r_c = 0 := by
  have h_cont : ContinuousOn (fun r => regularMetricF G M r r_c) (Set.Icc r₁ r₂) := by
    unfold regularMetricF kerrRegularizedMass
    refine ContinuousOn.sub continuousOn_const ?_
    refine ContinuousOn.div ?_ continuousOn_id ?_
    · refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.sub continuousOn_const ?_
      exact ContinuousOn.rexp (ContinuousOn.neg (ContinuousOn.pow (continuousOn_id.div_const r_c) 3))
    · intro r hr
      exact ne_of_gt (lt_of_lt_of_le hr₁ hr.1)
  exact intermediate_value_Icc' hr₁₂ h_cont ⟨hf₂, hf₁⟩

-- THÉORÈME 4 (Raccord RGL : hors horizon `f(r) > 0`, `n(r)² = f(r)⁻¹ > 1` et
-- identité exacte avec le potentiel de Schwarzschild régularisé) :
theorem regularMetricF_rgl_bridge
    {L0 m0 G M r r_c n_sq : ℝ}
    (hm0 : m0 ≠ 0) (hG : 0 < G) (hM : 0 < M) (hr : 0 < r) (hrc : 0 < r_c)
    (h_outside : 0 < regularMetricF G M r r_c)
    (h_index : n_sq = (regularMetricF G M r r_c)⁻¹) :
    1 < n_sq ∧
      danielRefractivePotential L0 m0 G M r n_sq =
        schwarzschildEffectivePotential L0 m0 G M (2 * G * kerrRegularizedMass M r r_c) r := by
  have hf_lt : regularMetricF G M r r_c < 1 :=
    (regularMetricF_deSitter_core_bound hG hM hr hrc).2
  refine ⟨?_, ?_⟩
  · rw [h_index]
    exact one_lt_inv_iff₀.mpr ⟨h_outside, hf_lt⟩
  · refine daniel_potential_equals_schwarzschild hm0 (ne_of_gt hr) ?_ ?_
    · simpa [regularMetricF] using ne_of_gt h_outside
    · simpa [regularMetricF] using h_index

#print axioms regularMetricF_deSitter_core_bound
#print axioms regularMetricF_tendsto_one_zero
#print axioms regularMetricF_horizon_exists
#print axioms regularMetricF_rgl_bridge

end DanielRegularBH

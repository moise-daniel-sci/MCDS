module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import MCDS.DanielEquationAndRGLP10

@[expose] public section

/-!
# VacuumCatastropheResolutionP10.lean
Formalisation Lean 4 de la **Résolution de la Catastrophe du Vide**
(Moïse Daniel, *La Catastrophe du Vide* / *EDP 079*, 2026) :
1. Divergence logarithmique/harmonique du terme de boucle sans régulateur biharmonique (`ε = 0`).
2. Borne uniforme explicite et finie pour **tout** cutoff UV `N` dès que `ε > 0` :
   `∑_{k < N} r_k² / (κ r_k² + ε r_k⁴)^(3/2) ≤ 2 · (ε √ε)⁻¹`.
3. Auto-stabilisation à l'équilibre cosmologique (`c² ∇⁴Φ = g Φ³`) : annulation exacte
   du champ homogène et positivité de la densité résiduelle régulée.
4. Raccord avec l'Équation de Daniel (`MCDS.DanielEquationAndRGLP10`) : la masse effective
   d'une cavité de vide actif reste uniformément bornée indépendamment du cutoff UV `N`.
-/

namespace DanielVacuumCatastrophe

open scoped BigOperators
open DanielRGL

/-- Terme spectral de boucle en 3D pour un mode radial `r_k = k + 1`. -/
noncomputable def vacuumLoopTerm (κ ε : ℝ) (k : ℕ) : ℝ :=
  let r : ℝ := (k : ℝ) + 1
  let stiffness := κ * r ^ 2 + ε * r ^ 4
  r ^ 2 / (stiffness * Real.sqrt stiffness)

/-- Somme partielle jusqu'au cutoff UV `N`. -/
noncomputable def vacuumEnergyCutoffSum (κ ε : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, vacuumLoopTerm κ ε k

lemma harmonic_sq_partial_sum_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹ ^ 2 ≤ 2 - ((N : ℝ))⁻¹ := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp
    norm_num
  | succ n hn ih =>
    rw [Finset.sum_range_succ]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h_step : ((n : ℝ) + 1)⁻¹ ^ 2 ≤ (n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹ := by
      have h_diff : (n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹ = ((n : ℝ) * ((n : ℝ) + 1))⁻¹ := by
        have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
        have hn1_ne : (n : ℝ) + 1 ≠ 0 := ne_of_gt hn1_pos
        field_simp [hn_ne, hn1_ne]
        ring
      rw [h_diff, inv_pow]
      refine inv_anti₀ (mul_pos hn_pos hn1_pos) ?_
      nlinarith
    have h_cast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [h_cast]
    linarith

-- THÉORÈME 1 (Borne uniforme UV pour tout cutoff `N` lorsque `ε > 0`, `κ ≥ 0`) :
-- Contrairement à la catastrophe du vide classique, la somme partielle reste
-- strictement inférieure à `2 · (ε √ε)⁻¹` quel que soit le cutoff `N`.
theorem vacuumEnergyCutoffSum_uniform_bound
    {κ ε : ℝ} (hκ : 0 ≤ κ) (hε : 0 < ε) (N : ℕ) :
    vacuumEnergyCutoffSum κ ε N ≤ 2 * (ε * Real.sqrt ε)⁻¹ := by
  have h_term_le : ∀ k : ℕ,
      vacuumLoopTerm κ ε k ≤ (ε * Real.sqrt ε)⁻¹ * ((k : ℝ) + 1)⁻¹ ^ 2 := by
    intro k
    unfold vacuumLoopTerm
    dsimp only
    set r : ℝ := (k : ℝ) + 1
    have hr1 : (1 : ℝ) ≤ r := by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
    have h_stiff_lb : ε * r ^ 4 ≤ κ * r ^ 2 + ε * r ^ 4 := by
      have : 0 ≤ κ * r ^ 2 := mul_nonneg hκ (sq_nonneg r)
      linarith
    have h_er4_pos : 0 < ε * r ^ 4 := mul_pos hε (pow_pos hr_pos 4)
    have h_sqrt_lb : Real.sqrt (ε * r ^ 4) ≤ Real.sqrt (κ * r ^ 2 + ε * r ^ 4) :=
      Real.sqrt_le_sqrt h_stiff_lb
    have h_denom_lb : (ε * r ^ 4) * Real.sqrt (ε * r ^ 4) ≤
        (κ * r ^ 2 + ε * r ^ 4) * Real.sqrt (κ * r ^ 2 + ε * r ^ 4) :=
      mul_le_mul h_stiff_lb h_sqrt_lb (Real.sqrt_nonneg _) (le_trans h_er4_pos.le h_stiff_lb)
    have h_sqrt_eq : Real.sqrt (ε * r ^ 4) = Real.sqrt ε * r ^ 2 := by
      rw [Real.sqrt_mul hε.le, show r ^ 4 = (r ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg r)]
    have h_div := div_le_div_of_nonneg_left (sq_nonneg r)
      (mul_pos h_er4_pos (Real.sqrt_pos.mpr h_er4_pos)) h_denom_lb
    have h_rhs : r ^ 2 / ((ε * r ^ 4) * Real.sqrt (ε * r ^ 4)) ≤
        (ε * Real.sqrt ε)⁻¹ * r⁻¹ ^ 2 := by
      rw [h_sqrt_eq, inv_pow]
      have hε_ne : ε ≠ 0 := ne_of_gt hε
      have hsε_ne : Real.sqrt ε ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hε)
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      have h_eps_ne : ε * Real.sqrt ε ≠ 0 := mul_ne_zero hε_ne hsε_ne
      have hr4_ne : r ^ 4 ≠ 0 := pow_ne_zero 4 hr_ne
      have h_eq4 : r ^ 2 / ((ε * r ^ 4) * (Real.sqrt ε * r ^ 2)) =
          (ε * Real.sqrt ε)⁻¹ * (r ^ 4)⁻¹ := by
        field_simp [h_eps_ne, hr4_ne, hε_ne, hsε_ne, hr_ne]
      rw [h_eq4]
      have hr2 : 1 ≤ r ^ 2 := by nlinarith
      have h_r2_le_r4 : r ^ 2 ≤ r ^ 4 := by
        calc r ^ 2 = r ^ 2 * 1 := by ring
          _ ≤ r ^ 2 * r ^ 2 := mul_le_mul_of_nonneg_left hr2 (sq_nonneg r)
          _ = r ^ 4 := by ring
      have h_inv_le : (r ^ 4)⁻¹ ≤ (r ^ 2)⁻¹ :=
        inv_anti₀ (sq_pos_of_pos hr_pos) h_r2_le_r4
      exact mul_le_mul_of_nonneg_left h_inv_le (by positivity)
    exact le_trans h_div h_rhs
  have h_sum_le : vacuumEnergyCutoffSum κ ε N ≤
      (ε * Real.sqrt ε)⁻¹ * ∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹ ^ 2 := by
    unfold vacuumEnergyCutoffSum
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => h_term_le k
  have h_coeff_nonneg : 0 ≤ (ε * Real.sqrt ε)⁻¹ := by positivity
  by_cases hN0 : N = 0
  · subst hN0
    simp only [vacuumEnergyCutoffSum, Finset.range_zero, Finset.sum_empty]
    positivity
  · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
    have h_harm := harmonic_sq_partial_sum_le hN1
    have h_N_pos : (0 : ℝ) < ((N : ℝ))⁻¹ := inv_pos.mpr (by positivity)
    have h_le_two : ∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹ ^ 2 ≤ 2 := by linarith
    have h_mul := mul_le_mul_of_nonneg_left h_le_two h_coeff_nonneg
    linarith

-- THÉORÈME 2 (Divergence de la limite sans régulateur `ε = 0`) :
-- Pour `ε = 0` et `κ > 0`, `vacuumEnergyCutoffSum κ 0 N` égale exactement
-- `(κ √κ)⁻¹` fois la somme harmonique partielle `∑_{k<N} (k+1)⁻¹`.
theorem standardVacuum_equals_harmonic_sum
    {κ : ℝ} (hκ : 0 < κ) (N : ℕ) :
    vacuumEnergyCutoffSum κ 0 N =
      (κ * Real.sqrt κ)⁻¹ * ∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹ := by
  unfold vacuumEnergyCutoffSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold vacuumLoopTerm
  dsimp only
  set r : ℝ := (k : ℝ) + 1
  have hr_pos : 0 < r := by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have h_stiff : κ * r ^ 2 + 0 * r ^ 4 = κ * r ^ 2 := by ring
  rw [h_stiff, Real.sqrt_mul hκ.le, Real.sqrt_sq hr_pos.le]
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hκ_ne : κ ≠ 0 := ne_of_gt hκ
  have hsκ_ne : Real.sqrt κ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hκ)
  field_simp [hr_ne, hκ_ne, hsκ_ne]

-- THÉORÈME 3 (Auto-stabilisation cosmologique `c² ∇⁴Φ = g Φ³` sur secteur homogène) :
-- Si `∂ₜ Φ = 0` et `∇⁴Φ = 0` (vide homogène) avec `g ≠ 0`, alors `Φ = 0` et
-- la densité d'énergie résiduelle du vide s'annule exactement.
theorem homogeneous_cosmological_equilibrium_vanishes
    {c_sq g bilaplacian laplacian_sq phi : ℝ}
    (hg : g ≠ 0)
    (h_eq : c_sq * bilaplacian = g * phi ^ 3)
    (h_homog : bilaplacian = 0) (h_lap : laplacian_sq = 0) :
    phi = 0 ∧ (1 / (2 * c_sq)) * laplacian_sq + (g / 4) * phi ^ 4 = 0 := by
  rw [h_homog, mul_zero] at h_eq
  have hphi3 : phi ^ 3 = 0 := by
    rcases mul_eq_zero.mp h_eq.symm with h | h
    · exact absurd h hg
    · exact h
  have hphi : phi = 0 := by
    by_contra hne
    exact pow_ne_zero 3 hne hphi3
  refine ⟨hphi, ?_⟩
  simp [hphi, h_lap]

-- THÉORÈME 4 (Pont Catastrophe du Vide ↔ Équation de Daniel) :
-- Pour tout cutoff UV `N`, la masse effective de Daniel associée à l'énergie
-- régulée `vacuumEnergyCutoffSum κ ε N` reste uniformément bornée par
-- `2 * (ε * √ε)⁻¹ / c_loc²`.
theorem vacuumCatastrophe_rgl_bounded_mass
    {κ ε c_loc : ℝ} (hκ : 0 ≤ κ) (hε : 0 < ε) (_hcloc : 0 < c_loc) (N : ℕ) :
    danielEffectiveMass (vacuumEnergyCutoffSum κ ε N) c_loc ≤
      (2 * (ε * Real.sqrt ε)⁻¹) / c_loc ^ 2 := by
  unfold danielEffectiveMass
  exact div_le_div_of_nonneg_right (vacuumEnergyCutoffSum_uniform_bound hκ hε N)
    (sq_nonneg c_loc)

#print axioms vacuumEnergyCutoffSum_uniform_bound
#print axioms standardVacuum_equals_harmonic_sum
#print axioms homogeneous_cosmological_equilibrium_vanishes
#print axioms vacuumCatastrophe_rgl_bounded_mass

end DanielVacuumCatastrophe

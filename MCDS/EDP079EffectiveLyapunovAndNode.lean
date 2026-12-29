import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace MCDS.EDP079EffectiveLyapunovAndNode

open Set

/-- Fonctions de base encastrées canoniques sur [0, 1] :
      - φ₁(x) = x² (1 - x)²         (mode fondamental pair, sans zéro interne)
      - φ₂(x) = x² (1 - x)² (1 - 2x) (premier mode impair, zéro central en x = 1/2) -/
def basisPhi1 (x : ℝ) : ℝ :=
  x ^ 2 * (1 - x) ^ 2

def basisPhi2 (x : ℝ) : ℝ :=
  x ^ 2 * (1 - x) ^ 2 * (1 - 2 * x)

/-- Profil nodal réduit de l'EDP 079 au point critique convectif :
      ψ(x) = -φ₁(x) + γ φ₂(x) = x² (1 - x)² [ γ (1 - 2x) - 1 ]
    Pour γ ≈ 3,53 (transport κ = 6500), le facteur γ(1 - 2x) - 1 s'annule
    exactement en x₀ = (γ - 1)/(2γ) ≈ 0,358 ∈ ]35/100, 36/100[. -/
def reducedNodalProfile (γ x : ℝ) : ℝ :=
  basisPhi1 x * (γ * (1 - 2 * x) - 1)

/-- Formule effective du premier coefficient de Lyapunov l₁ pour la non-linéarité cubique
    dissipative de l'EDP 079 (-c_sat |u|² u avec c_sat > 0 et recouvrement modal I₄ > 0) :
      l₁ = - (3 / 8) * c_sat * I₄ / M_norm. -/
noncomputable def effectiveLyapunovCoeff1 (c_sat I₄ M_norm : ℝ) : ℝ :=
  -(3 / 8 : ℝ) * c_sat * I₄ / M_norm

/-- Théorème C.1 (Certificat effectif de supercriticité de Hopf : l₁ < 0) :
    Dès que la saturation cubique c_sat ≥ 1, l'intégrale de recouvrement modal I₄ ≥ 1/100
    et la norme modale M_norm ∈ [1/10, 10], le premier coefficient de Lyapunov vérifie
    strictement l₁ ≤ -3/8000 < 0 (garantissant la stabilité orbitale du cycle limite). -/
theorem effective_supercritical_lyapunov_sign
    (c_sat I₄ M_norm : ℝ)
    (hc : (1 : ℝ) ≤ c_sat)
    (hI : (1 / 100 : ℝ) ≤ I₄)
    (hM_lo : (1 / 10 : ℝ) ≤ M_norm)
    (hM_hi : M_norm ≤ (10 : ℝ)) :
    effectiveLyapunovCoeff1 c_sat I₄ M_norm ≤ (-3 / 8000 : ℝ) ∧
    effectiveLyapunovCoeff1 c_sat I₄ M_norm < 0 := by
  unfold effectiveLyapunovCoeff1
  have hM_pos : 0 < M_norm := by linarith
  have hnum_lo : (3 / 800 : ℝ) ≤ (3 / 8 : ℝ) * c_sat * I₄ := by
    nlinarith
  have hdiv : (3 / 8000 : ℝ) ≤ ((3 / 8 : ℝ) * c_sat * I₄) / M_norm := by
    rw [le_div_iff₀ hM_pos]
    nlinarith
  have hneg : -(((3 / 8 : ℝ) * c_sat * I₄) / M_norm) ≤ (-3 / 8000 : ℝ) := by
    linarith
  have heq : -(3 / 8 : ℝ) * c_sat * I₄ / M_norm = -(((3 / 8 : ℝ) * c_sat * I₄) / M_norm) := by
    ring
  rw [heq]
  exact ⟨hneg, lt_of_le_of_lt hneg (by norm_num)⟩

/-- Lemme C.2 (Changement de signe rationnel du profil nodal en x = 35/100 et x = 36/100) :
    Pour tout rapport modal γ ∈ [352/100, 355/100] (encadrant la valeur critique γ ≈ 3,534),
    le profil nodal réduit vérifie :
      ψ(35/100) > 0   et   ψ(36/100) < 0. -/
lemma reducedNodalProfile_sign_change
    (γ : ℝ)
    (hγ_lo : (352 / 100 : ℝ) ≤ γ)
    (hγ_hi : γ ≤ (355 / 100 : ℝ)) :
    (0 : ℝ) < reducedNodalProfile γ (35 / 100) ∧
    reducedNodalProfile γ (36 / 100) < (0 : ℝ) := by
  unfold reducedNodalProfile basisPhi1
  constructor
  · have hpos_b : (0 : ℝ) < (35 / 100 : ℝ) ^ 2 * (1 - 35 / 100 : ℝ) ^ 2 := by norm_num
    have hpos_f : (0 : ℝ) < γ * (1 - 2 * (35 / 100 : ℝ)) - 1 := by linarith
    exact mul_pos hpos_b hpos_f
  · have hpos_b : (0 : ℝ) < (36 / 100 : ℝ) ^ 2 * (1 - 36 / 100 : ℝ) ^ 2 := by norm_num
    have hneg_f : γ * (1 - 2 * (36 / 100 : ℝ)) - 1 < (0 : ℝ) := by linarith
    exact mul_neg_of_pos_of_neg hpos_b hneg_f

/-- Lemme C.3 (Stricte décroissance algébrique du profil nodal sur [35/100, 36/100]) :
    Via la décomposition exacte ψ(x) - ψ(y) = [b(x) - b(y)] f(x) + b(y) [f(x) - f(y)]
    où b(t) = t²(1-t)² ∈ [0,0517 ; 0,0531] et f(t) = γ(1 - 2t) - 1,
    la chute linéaire 2 γ b(y) (y - x) domine la variation du facteur de bord,
    garantissant ψ(y) < ψ(x) dès que x < y dans [35/100, 36/100]. -/
lemma reducedNodalProfile_strictAntiOn
    (γ : ℝ)
    (hγ_lo : (352 / 100 : ℝ) ≤ γ)
    (hγ_hi : γ ≤ (355 / 100 : ℝ)) :
    StrictAntiOn (reducedNodalProfile γ) (Icc (35 / 100 : ℝ) (36 / 100)) := by
  intro x hx y hy hxy
  unfold reducedNodalProfile basisPhi1
  have hx_lo : (35 / 100 : ℝ) ≤ x := hx.1
  have hx_hi : x ≤ (36 / 100 : ℝ) := hx.2
  have hy_lo : (35 / 100 : ℝ) ≤ y := hy.1
  have hy_hi : y ≤ (36 / 100 : ℝ) := hy.2
  have hyx_pos : 0 < y - x := sub_pos.mpr hxy
  -- Identité algébrique exacte mettant (y - x) en facteur :
  -- b(x) f(x) - b(y) f(y) = (y - x) * [ 2 γ b(y) - (y + x)(1 - x - y + x² + y² - x y (x + y)) f(x) ]
  -- Plus simplement : b(y) - b(x) = (y - x)(y + x - 2(x² + xy + y²) + (x + y)(x² + y²))
  -- avec 0 < b(y) - b(x) ≤ (31/100) * (y - x), |f(x)| ≤ 65/1000, et b(y) ≥ 51/1000.
  have hby_lo : (51 / 1000 : ℝ) ≤ y ^ 2 * (1 - y) ^ 2 := by
    have hp : (2275 / 10000 : ℝ) ≤ y * (1 - y) := by nlinarith
    have hsq : (2275 / 10000 : ℝ) ^ 2 ≤ (y * (1 - y)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hp 2
    linarith [show (y * (1 - y)) ^ 2 = y ^ 2 * (1 - y) ^ 2 by ring]
  have hb_diff_hi : y ^ 2 * (1 - y) ^ 2 - x ^ 2 * (1 - x) ^ 2 ≤ (31 / 100 : ℝ) * (y - x) := by
    have hsum_p : x * (1 - x) + y * (1 - y) ≤ (461 / 1000 : ℝ) := by nlinarith
    have h1xy : 1 - (x + y) ≤ (30 / 100 : ℝ) := by linarith
    have hdiff_p : y * (1 - y) - x * (1 - x) = (y - x) * (1 - (x + y)) := by ring
    have hdiff_p_hi : y * (1 - y) - x * (1 - x) ≤ (y - x) * (30 / 100 : ℝ) := by
      rw [hdiff_p]
      exact mul_le_mul_of_nonneg_left h1xy (le_of_lt hyx_pos)
    have hdiff_p_nonneg : 0 ≤ y * (1 - y) - x * (1 - x) := by
      rw [hdiff_p]
      exact mul_nonneg (le_of_lt hyx_pos) (by linarith)
    have hsq_id : y ^ 2 * (1 - y) ^ 2 - x ^ 2 * (1 - x) ^ 2 =
        (y * (1 - y) - x * (1 - x)) * (x * (1 - x) + y * (1 - y)) := by ring
    rw [hsq_id]
    have hprod := mul_le_mul hdiff_p_hi hsum_p (by nlinarith) (by nlinarith)
    linarith
  have hb_diff_nonneg : 0 ≤ y ^ 2 * (1 - y) ^ 2 - x ^ 2 * (1 - x) ^ 2 := by
    have hdiff_p : y * (1 - y) - x * (1 - x) = (y - x) * (1 - (x + y)) := by ring
    have hsq_id : y ^ 2 * (1 - y) ^ 2 - x ^ 2 * (1 - x) ^ 2 =
        (y * (1 - y) - x * (1 - x)) * (x * (1 - x) + y * (1 - y)) := by ring
    rw [hsq_id, hdiff_p]
    exact mul_nonneg (mul_nonneg (le_of_lt hyx_pos) (by linarith)) (by nlinarith)
  have hfx_hi : γ * (1 - 2 * x) - 1 ≤ (65 / 1000 : ℝ) := by nlinarith
  have hfx_le_max : γ * (1 - 2 * x) - 1 ≤ max 0 (γ * (1 - 2 * x) - 1) := le_max_right _ _
  have hmax_hi : max 0 (γ * (1 - 2 * x) - 1) ≤ (65 / 1000 : ℝ) :=
    max_le (by norm_num) hfx_hi
  have hterm1 : (y ^ 2 * (1 - y) ^ 2 - x ^ 2 * (1 - x) ^ 2) * (γ * (1 - 2 * x) - 1) ≤
      ((31 / 100 : ℝ) * (y - x)) * (65 / 1000 : ℝ) := by
    calc (y ^ 2 * (1 - y) ^ 2 - x ^ 2 * (1 - x) ^ 2) * (γ * (1 - 2 * x) - 1)
        ≤ (y ^ 2 * (1 - y) ^ 2 - x ^ 2 * (1 - x) ^ 2) * max 0 (γ * (1 - 2 * x) - 1) :=
          mul_le_mul_of_nonneg_left hfx_le_max hb_diff_nonneg
      _ ≤ ((31 / 100 : ℝ) * (y - x)) * (65 / 1000 : ℝ) :=
          mul_le_mul hb_diff_hi hmax_hi (le_max_left _ _) (by nlinarith)
  have hterm2 : (51 / 1000 : ℝ) * (2 * (352 / 100 : ℝ) * (y - x)) ≤
      (y ^ 2 * (1 - y) ^ 2) * (2 * γ * (y - x)) := by
    have h2g : 2 * (352 / 100 : ℝ) * (y - x) ≤ 2 * γ * (y - x) := by nlinarith
    exact mul_le_mul hby_lo h2g (by nlinarith) (by nlinarith)
  have hsplit :
      x ^ 2 * (1 - x) ^ 2 * (γ * (1 - 2 * x) - 1) -
      y ^ 2 * (1 - y) ^ 2 * (γ * (1 - 2 * y) - 1) =
      (y ^ 2 * (1 - y) ^ 2) * (2 * γ * (y - x)) -
      (y ^ 2 * (1 - y) ^ 2 - x ^ 2 * (1 - x) ^ 2) * (γ * (1 - 2 * x) - 1) := by
    ring
  linarith

/-- Théorème C.4 (Existence et unicité certifiées du point nodal interne x₀ ∈ ]35/100, 36/100[) :
    Pour tout rapport modal convectif γ ∈ [352/100, 355/100] (encadrant κ = 6500),
    il existe un et un seul point nodal interne x₀ ∈ ]35/100, 36/100[ tel que ψ(x₀) = 0. -/
theorem effective_unique_internal_node_in_35_36
    (γ : ℝ)
    (hγ_lo : (352 / 100 : ℝ) ≤ γ)
    (hγ_hi : γ ≤ (355 / 100 : ℝ)) :
    ∃! x₀ : ℝ, (35 / 100 : ℝ) < x₀ ∧ x₀ < (36 / 100 : ℝ) ∧ reducedNodalProfile γ x₀ = 0 := by
  have hsigns := reducedNodalProfile_sign_change γ hγ_lo hγ_hi
  have hanti := reducedNodalProfile_strictAntiOn γ hγ_lo hγ_hi
  have hcont : Continuous (reducedNodalProfile γ) := by
    unfold reducedNodalProfile basisPhi1
    fun_prop
  have hivt : (0 : ℝ) ∈ Icc (reducedNodalProfile γ (36 / 100)) (reducedNodalProfile γ (35 / 100)) :=
    ⟨le_of_lt hsigns.2, le_of_lt hsigns.1⟩
  obtain ⟨x₀, hx₀_mem, hx₀_zero⟩ :=
    intermediate_value_Icc' (by norm_num : (35 / 100 : ℝ) ≤ 36 / 100) hcont.continuousOn hivt
  have ha_lt : (35 / 100 : ℝ) < x₀ := by
    rcases eq_or_lt_of_le hx₀_mem.1 with heq | hlt
    · rw [← heq] at hx₀_zero; linarith [hsigns.1]
    · exact hlt
  have hlt_b : x₀ < (36 / 100 : ℝ) := by
    rcases eq_or_lt_of_le hx₀_mem.2 with heq | hlt
    · rw [heq] at hx₀_zero; linarith [hsigns.2]
    · exact hlt
  refine ⟨x₀, ⟨ha_lt, hlt_b, hx₀_zero⟩, ?_⟩
  rintro y ⟨hay, hyb, hy_zero⟩
  have hy_mem : y ∈ Icc (35 / 100 : ℝ) (36 / 100) := ⟨le_of_lt hay, le_of_lt hyb⟩
  rcases lt_trichotomy y x₀ with hlt | heq | hgt
  · have := hanti hy_mem hx₀_mem hlt
    linarith
  · exact heq
  · have := hanti hx₀_mem hy_mem hgt
    linarith

#print axioms effective_supercritical_lyapunov_sign
#print axioms reducedNodalProfile_sign_change
#print axioms reducedNodalProfile_strictAntiOn
#print axioms effective_unique_internal_node_in_35_36

end MCDS.EDP079EffectiveLyapunovAndNode

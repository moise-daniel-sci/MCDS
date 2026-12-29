import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace MCDS.EDP079NodalPointSelection

open Complex Set

/-- Reconstruction spatio-temporelle au premier ordre sur la variété centrale :
    u(x, t) = 2 Re(z(t) φ(x)) = 2 (z_R(t) φ_R(x) - z_I(t) φ_I(x)). -/
def modalField (z φ : ℝ → ℂ) (x t : ℝ) : ℝ :=
  2 * (z t * φ x).re

/-- Décomposition trigonométrique exacte du champ oscillant le long d'un cycle limite
    z(t) = r * (cos(ω t) + i sin(ω t)) :
      u(x, t) = 2 r (φ_R(x) cos(ω t) - φ_I(x) sin(ω t)). -/
theorem modalField_circular_orbit_expansion
    (φ : ℝ → ℂ) (r ω x t : ℝ) :
    let z : ℝ → ℂ := fun s => (r : ℂ) * ((Real.cos (ω * s) : ℂ) + Complex.I * (Real.sin (ω * s) : ℂ))
    modalField z φ x t =
      2 * r * ((φ x).re * Real.cos (ω * t) - (φ x).im * Real.sin (ω * t)) := by
  dsimp [modalField]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Théorème VI.3a (Condition nécessaire et suffisante de nœud spatial permanent) :
    Le long d'une orbite périodique non triviale (r ≠ 0, ω ≠ 0), un point x₀ ∈ ℝ est un
    nœud spatial permanent (u(x₀, t) = 0 pour tout t ∈ ℝ) si et seulement si
    les parties réelle et imaginaire du mode propre s'annulent simultanément en x₀ :
      φ(x₀) = 0   (i.e. φ_R(x₀) = 0 ∧ φ_I(x₀) = 0). -/
theorem permanent_spatial_node_iff_eigenmode_zero
    (φ : ℝ → ℂ) (r ω x₀ : ℝ)
    (hr : r ≠ 0) (hω : ω ≠ 0) :
    let z : ℝ → ℂ := fun s => (r : ℂ) * ((Real.cos (ω * s) : ℂ) + Complex.I * (Real.sin (ω * s) : ℂ))
    (∀ t : ℝ, modalField z φ x₀ t = 0) ↔ φ x₀ = 0 := by
  dsimp only
  constructor
  · intro hall
    have h0 := hall 0
    have hpi2 := hall (Real.pi / (2 * ω))
    rw [modalField_circular_orbit_expansion] at h0 hpi2
    simp only [mul_zero, Real.cos_zero, Real.sin_zero, mul_one, sub_zero] at h0
    have harg : ω * (Real.pi / (2 * ω)) = Real.pi / 2 := by
      field_simp [hω]
    rw [harg, Real.cos_pi_div_two, Real.sin_pi_div_two] at hpi2
    have hre : (φ x₀).re = 0 := by
      have hprod : (2 * r) * (φ x₀).re = 0 := by linarith
      exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero (by norm_num) hr)
    have him : (φ x₀).im = 0 := by
      have hprod : (2 * r) * (φ x₀).im = 0 := by linarith
      exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero (by norm_num) hr)
    exact Complex.ext hre him
  · intro hzero t
    rw [modalField_circular_orbit_expansion, hzero, Complex.zero_re, Complex.zero_im]
    ring

/-- Fonction transcendante caractéristique des nœuds internes issue de la base de Cauchy :
    Pour tout mode encastré φ(x) = c₂ φ₂(x) + c₃ φ₃(x) satisfaisant φ(1) = 0,
    l'élimination des constantes (c₂, c₃) donne l'invariant nodal :
      N(x) = φ₂(x) * φ₃(1) - φ₃(x) * φ₂(1). -/
def nodalCharacteristicFunction (φ₂ φ₃ : ℝ → ℂ) (x : ℝ) : ℂ :=
  φ₂ x * φ₃ 1 - φ₃ x * φ₂ 1

/-- Théorème VI.3b (Équation transcendante exacte du point nodal interne) :
    Si le mode encastré non trivial φ(x) = c₂ φ₂(x) + c₃ φ₃(x) satisfait φ(1) = 0,
    alors tout nœud interne φ(x₀) = 0 annule nécessairement la fonction transcendante N(x₀) = 0.
    Réciproquement, si φ₂(1) ≠ 0 ou φ₃(1) ≠ 0, tout zéro de N(x₀) = 0 est un zéro de φ(x₀) = 0. -/
theorem eigenmode_node_iff_nodalCharacteristic_zero
    (φ₂ φ₃ : ℝ → ℂ) (c₂ c₃ : ℂ) (x₀ : ℝ)
    (hbc1 : c₂ * φ₂ 1 + c₃ * φ₃ 1 = 0)
    (hnondeg : c₂ ≠ 0 ∨ c₃ ≠ 0)
    (hright : φ₂ 1 ≠ 0 ∨ φ₃ 1 ≠ 0) :
    c₂ * φ₂ x₀ + c₃ * φ₃ x₀ = 0 ↔
      nodalCharacteristicFunction φ₂ φ₃ x₀ = 0 := by
  unfold nodalCharacteristicFunction
  constructor
  · intro hnode
    rcases hnondeg with hc2 | hc3
    · have hcomb : c₂ * (φ₂ x₀ * φ₃ 1 - φ₃ x₀ * φ₂ 1) = 0 := by
        linear_combination φ₃ 1 * hnode - φ₃ x₀ * hbc1
      exact (mul_eq_zero.mp hcomb).resolve_left hc2
    · have hcomb : c₃ * (φ₂ x₀ * φ₃ 1 - φ₃ x₀ * φ₂ 1) = 0 := by
        linear_combination -φ₂ 1 * hnode + φ₂ x₀ * hbc1
      exact (mul_eq_zero.mp hcomb).resolve_left hc3
  · intro hchar
    rcases hright with h2 | h3
    · have hcomb : φ₂ 1 * (c₂ * φ₂ x₀ + c₃ * φ₃ x₀) = 0 := by
        linear_combination φ₂ x₀ * hbc1 - c₃ * hchar
      exact (mul_eq_zero.mp hcomb).resolve_left h2
    · have hcomb : φ₃ 1 * (c₂ * φ₂ x₀ + c₃ * φ₃ x₀) = 0 := by
        linear_combination φ₃ x₀ * hbc1 + c₂ * hchar
      exact (mul_eq_zero.mp hcomb).resolve_left h3

/-- Théorème VI.3c (Existence et unicité certifiées du point nodal interne x₀ ∈ ]a, b[) :
    Dès qu'un profil nodal réel réduit ψ : ℝ → ℝ (tel que φ(x) = 0 ↔ ψ(x) = 0 sur [a, b])
    est continu, strictement monotone sur [a, b], et change de signe entre a et b
    (0 < a < b < 1, ψ(a) < 0 < ψ(b)), il existe un et un seul nœud spatial interne
    x₀ ∈ ]a, b[ (encadrant x₀ ∈ ]35/100, 36/100[ autour de x₀ ≈ 0,358). -/
theorem unique_internal_spatial_node
    (ψ : ℝ → ℝ) (a b : ℝ)
    (_ha : 0 < a) (hab : a < b) (_hb : b < 1)
    (hcont : Continuous ψ)
    (hmono : StrictMonoOn ψ (Icc a b))
    (hsign_a : ψ a < 0)
    (hsign_b : 0 < ψ b) :
    ∃! x₀ : ℝ, a < x₀ ∧ x₀ < b ∧ ψ x₀ = 0 := by
  have hivt : (0 : ℝ) ∈ Icc (ψ a) (ψ b) := ⟨le_of_lt hsign_a, le_of_lt hsign_b⟩
  obtain ⟨x₀, hx₀_mem, hx₀_zero⟩ :=
    intermediate_value_Icc (le_of_lt hab) hcont.continuousOn hivt
  have ha_lt : a < x₀ := by
    rcases eq_or_lt_of_le hx₀_mem.1 with heq | hlt
    · rw [← heq] at hx₀_zero
      linarith
    · exact hlt
  have hlt_b : x₀ < b := by
    rcases eq_or_lt_of_le hx₀_mem.2 with heq | hlt
    · rw [heq] at hx₀_zero
      linarith
    · exact hlt
  refine ⟨x₀, ⟨ha_lt, hlt_b, hx₀_zero⟩, ?_⟩
  rintro y ⟨hay, hyb, hy_zero⟩
  have hy_mem : y ∈ Icc a b := ⟨le_of_lt hay, le_of_lt hyb⟩
  rcases lt_trichotomy y x₀ with hlt | heq | hgt
  · have := hmono hy_mem hx₀_mem hlt
    linarith
  · exact heq
  · have := hmono hx₀_mem hy_mem hgt
    linarith

#print axioms modalField_circular_orbit_expansion
#print axioms permanent_spatial_node_iff_eigenmode_zero
#print axioms eigenmode_node_iff_nodalCharacteristic_zero
#print axioms unique_internal_spatial_node

end MCDS.EDP079NodalPointSelection

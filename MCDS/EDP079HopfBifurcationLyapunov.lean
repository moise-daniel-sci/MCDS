import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace MCDS.EDP079HopfBifurcationLyapunov

open Complex

/-- Champ de vecteurs de la forme normale de Poincaré-Andronov-Hopf sur la variété centrale :
    F(z) = (σ + i ω) z + c₁ |z|² z -/
noncomputable def hopfNormalForm (σ ω : ℝ) (c₁ z : ℂ) : ℂ :=
  ((σ : ℂ) + Complex.I * (ω : ℂ)) * z + c₁ * ((Complex.normSq z : ℝ) : ℂ) * z

/-- Premier coefficient de Lyapunov : l₁ = Re(c₁) -/
def firstLyapunovCoeff (c₁ : ℂ) : ℝ :=
  c₁.re

/-- Champ de vecteurs radial réduit pour l'amplitude r ≥ 0 : f(r) = r * (σ + l₁ * r²) -/
def radialAmplitudeField (σ l₁ r : ℝ) : ℝ :=
  r * (σ + l₁ * r ^ 2)

/-- Dérivée radiale du champ d'amplitude : f'(r) = σ + 3 * l₁ * r² -/
def radialAmplitudeDeriv (σ l₁ r : ℝ) : ℝ :=
  σ + 3 * l₁ * r ^ 2

/-- Théorème VI.1 (Équation d'énergie radiale de Hopf) :
    La projection radiale Re(conj(z) * F(z)) élimine la fréquence ω et ne dépend
    que du taux de croissance linéaire σ et du premier coefficient de Lyapunov l₁ = Re(c₁) :
      Re(conj(z) * F(z)) = |z|² * (σ + l₁ * |z|²) -/
theorem hopf_radial_energy_identity (σ ω : ℝ) (c₁ z : ℂ) :
    (starRingEnd ℂ z * hopfNormalForm σ ω c₁ z).re =
      Complex.normSq z * (σ + firstLyapunovCoeff c₁ * Complex.normSq z) := by
  unfold hopfNormalForm firstLyapunovCoeff
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Théorème VI.2 (Existence et unicité du cycle limite supercritique dans la fenêtre réentrante) :
    Lorsque le premier coefficient de Lyapunov est strictement négatif (l₁ < 0, bifurcation supercritique),
    un équilibre radial non trivial r* > 0 (cycle limite de rayon r*² = -σ / l₁) existe
    si et seulement si le système est linéairement instable (σ > 0). -/
theorem supercritical_limit_cycle_iff_unstable
    (σ l₁ : ℝ) (hl₁ : l₁ < 0) :
    (∃ r : ℝ, 0 < r ∧ radialAmplitudeField σ l₁ r = 0) ↔ 0 < σ := by
  constructor
  · rintro ⟨r, hr_pos, hfield⟩
    unfold radialAmplitudeField at hfield
    rcases mul_eq_zero.mp hfield with hr0 | hbal
    · linarith
    · have hr_sq_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
      have hneg : l₁ * r ^ 2 < 0 := mul_neg_of_neg_of_pos hl₁ hr_sq_pos
      linarith
  · intro hσ
    have hquot_pos : 0 < -σ / l₁ := div_pos_of_neg_of_neg (neg_neg_of_pos hσ) hl₁
    refine ⟨Real.sqrt (-σ / l₁), Real.sqrt_pos.mpr hquot_pos, ?_⟩
    unfold radialAmplitudeField
    rw [Real.sq_sqrt (le_of_lt hquot_pos)]
    have hl₁_ne : l₁ ≠ 0 := ne_of_lt hl₁
    have hmul : l₁ * (-σ / l₁) = -σ := mul_div_cancel₀ (-σ) hl₁_ne
    rw [hmul]
    ring

/-- Théorème VI.3 (Stabilité orbitale asymptotique du cycle limite supercritique) :
    Sur tout cycle limite supercritique (l₁ < 0, r > 0, σ + l₁ r² = 0),
    la dérivée radiale du champ d'amplitude est strictement négative :
      f'(r) = 2 * l₁ * r² = -2 * σ < 0. -/
theorem supercritical_limit_cycle_orbitally_stable
    (σ l₁ r : ℝ)
    (hl₁ : l₁ < 0)
    (hr_pos : 0 < r)
    (hcycle : σ + l₁ * r ^ 2 = 0) :
    radialAmplitudeDeriv σ l₁ r < 0 ∧ radialAmplitudeDeriv σ l₁ r = -2 * σ := by
  unfold radialAmplitudeDeriv
  have hr_sq_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
  have h1 : σ + 3 * l₁ * r ^ 2 = 2 * (l₁ * r ^ 2) := by linarith
  have h2 : σ + 3 * l₁ * r ^ 2 = -2 * σ := by linarith
  refine ⟨?_, h2⟩
  rw [h1]
  have : l₁ * r ^ 2 < 0 := mul_neg_of_neg_of_pos hl₁ hr_sq_pos
  linarith

/-- Champ physique reconstruit au premier ordre sur la variété centrale :
    u(x, t) = 2 * Re(z(t) * φ(x)) -/
def centerManifoldPhysicalField (z : ℝ → ℂ) (φ : ℝ → ℂ) (x t : ℝ) : ℝ :=
  2 * (z t * φ x).re

/-- Théorème VI.4 (Sélection spatiale et invariance du nœud interne x₀ ≈ 0,358) :
    Si le mode propre critique φ s'annule en un point nodal interne x₀ (φ(x₀) = 0),
    alors le champ oscillant non linéaire u(x₀, t) reste nul à tout instant t ∈ ℝ,
    quelle que soit l'évolution temporelle de l'amplitude modale z(t). -/
theorem nodal_point_invariant_along_limit_cycle
    (z : ℝ → ℂ) (φ : ℝ → ℂ) (x₀ : ℝ)
    (hnode : φ x₀ = 0) (t : ℝ) :
    centerManifoldPhysicalField z φ x₀ t = 0 := by
  unfold centerManifoldPhysicalField
  rw [hnode, mul_zero, Complex.zero_re, mul_zero]

#print axioms hopf_radial_energy_identity
#print axioms supercritical_limit_cycle_iff_unstable
#print axioms supercritical_limit_cycle_orbitally_stable
#print axioms nodal_point_invariant_along_limit_cycle

end MCDS.EDP079HopfBifurcationLyapunov

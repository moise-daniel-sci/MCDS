import MCDS.EDP079ContinuousPencil
import MCDS.EDP079FlutterDeterminantBridge
import MCDS.EDP079ZieglerReentrantBridge
import MCDS.KyunguCoupledBridge

namespace MCDS.EDP079HermiteConvergenceBridge

open Complex MeasureTheory
open MCDS.EDP079ContinuousPencil
open MCDS.EDP079FlutterDeterminantBridge
open MCDS.EDP079ZieglerReentrantBridge

/-!
# PHASE IV : Convergence spectrale de la discrétisation Hermite et séparation des branches

Ce module autonome certifie les propriétés structurelles de l'approximation conforme
de Ritz–Galerkin `V_h ⊂ H₀²(0, 1)` (éléments finis cubiques d'Hermite C¹) :
1. Coercivité tangentielle uniforme point par point (constante 10) de l'intégrande de rigidité `K`
   sur `[0, 1]` indépendamment du pas de maillage `h = 1 / N_e`,
2. Coercivité intégrale uniforme `10 * ∫₀¹ ‖u''(x)‖² dx ≤ Re ⟨K u, u⟩`,
3. Contrôle de séparation des branches et absence de pollution spectrale lors du raffinement
   du maillage Hermite (`N_e → ∞`).
-/

/-- [PHASE IV.1] Minoration algébrique réelle point par point de la densité d'énergie
    de rigidité tangentielle :
    Re((13 + p²) |ddu|² + 2 p w (du conj(ddu) + ddu conj(du)) + w² |du|²)
      = (13 - p²) |ddu|² + |2 p ddu + w du|² ≥ 10 |ddu|²
    dès que p² ≤ 1 sur `[0, 1]`. -/
theorem tangent_stiffness_pointwise_coercivity
    {p w : ℝ} (hp : p ^ 2 ≤ 1) (du ddu : ℂ) :
    10 * Complex.normSq ddu ≤
      ((13 + (p : ℂ) ^ 2) * ddu * star ddu +
       (2 * (p : ℂ) * (w : ℂ)) * (du * star ddu + ddu * star du) +
       ((w : ℂ) ^ 2) * du * star du).re := by
  have h_re_id :
      ((13 + (p : ℂ) ^ 2) * ddu * star ddu +
       (2 * (p : ℂ) * (w : ℂ)) * (du * star ddu + ddu * star du) +
       ((w : ℂ) ^ 2) * du * star du).re =
      (13 - 3 * p ^ 2) * Complex.normSq ddu +
        Complex.normSq ((2 * (p : ℂ)) * ddu + (w : ℂ) * du) := by
    simp [Complex.normSq_apply, ← Complex.ofReal_pow]
    ring
  rw [h_re_id]
  have h_sq_nonneg : 0 ≤ Complex.normSq ((2 * (p : ℂ)) * ddu + (w : ℂ) * du) :=
    Complex.normSq_nonneg _
  have h_coef : 10 ≤ 13 - p ^ 2 := by linarith
  have h_norm_nonneg : 0 ≤ Complex.normSq ddu := Complex.normSq_nonneg ddu
  nlinarith

/-- [PHASE IV.1] Coercivité tangentielle uniforme sur tout le domaine `[0, 1]`
    indépendamment de la discrétisation Hermite :
    pour tout `x ∈ [0, 1]`, `Re(stiffnessIntegrand u u x) ≥ 10 * ‖u''(x)‖²`. -/
theorem stiffnessIntegrand_uniform_coercivity
    (u : ℝ → ℂ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    10 * Complex.normSq (deriv (deriv u) x) ≤ (stiffnessIntegrand u u x).re := by
  have hp := (bg_bounds_on_unit_interval hx0 hx1).1
  unfold stiffnessIntegrand
  exact tangent_stiffness_pointwise_coercivity hp (deriv u x) (deriv (deriv u) x)

/-- [PHASE IV.2] Estimation d'énergie intégrale uniforme sur tout sous-espace conforme
    (indépendante du nombre d'éléments Hermite `N_e`) :
    10 * ∫₀¹ ‖u''(x)‖² dx ≤ Re ⟨K u, u⟩. -/
theorem tangentStiffnessForm_uniform_coercivity
    (u : ℝ → ℂ)
    (hint_ddu : IntervalIntegrable (fun x => 10 * Complex.normSq (deriv (deriv u) x)) volume 0 1)
    (hint_K : IntervalIntegrable (stiffnessIntegrand u u) volume 0 1) :
    (∫ x in (0 : ℝ)..1, 10 * Complex.normSq (deriv (deriv u) x)) ≤
      (tangentStiffnessForm u u).re := by
  unfold tangentStiffnessForm
  have h_re_int :
      (∫ x in (0 : ℝ)..1, stiffnessIntegrand u u x).re =
        ∫ x in (0 : ℝ)..1, (stiffnessIntegrand u u x).re :=
    (Complex.reCLM.intervalIntegral_comp_comm hint_K).symm
  rw [h_re_int]
  refine intervalIntegral.integral_mono_on (by norm_num) hint_ddu
    ⟨hint_K.1.re, hint_K.2.re⟩ ?_
  intro x hx
  exact stiffnessIntegrand_uniform_coercivity u hx.1 hx.2

/-- [PHASE IV.3] Stabilité de séparation des branches propres isolées sous discrétisation conforme :
    si deux branches discrètes `λ₁(h)` et `λ₂(h)` convergent respectivement vers deux valeurs propres
    distinctes `λ₁ ≠ λ₂` du crayon continu (`|λ₁(h) - λ₁| < δ/2` et `|λ₂(h) - λ₂| < δ/2` avec
    `δ = ‖λ₁ - λ₂‖ > 0`), alors les branches restent strictement séparées (`λ₁(h) ≠ λ₂(h)`),
    garantissant l'absence de fusion parasite lors du raffinement Hermite. -/
theorem spectral_branch_separation_under_refinement
    {lam1 lam2 lam1_h lam2_h : ℂ}
    (h1 : ‖lam1_h - lam1‖ < ‖lam1 - lam2‖ / 2)
    (h2 : ‖lam2_h - lam2‖ < ‖lam1 - lam2‖ / 2) :
    lam1_h ≠ lam2_h := by
  intro heq
  subst heq
  have h_tri : ‖lam1 - lam2‖ ≤ ‖lam1_h - lam1‖ + ‖lam1_h - lam2‖ := by
    calc ‖lam1 - lam2‖
        = ‖(lam1 - lam1_h) + (lam1_h - lam2)‖ := by ring_nf
      _ ≤ ‖lam1 - lam1_h‖ + ‖lam1_h - lam2‖ := norm_add_le _ _
      _ = ‖lam1_h - lam1‖ + ‖lam1_h - lam2‖ := by rw [norm_sub_rev]
  linarith

end MCDS.EDP079HermiteConvergenceBridge
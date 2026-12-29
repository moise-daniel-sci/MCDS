import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace MCDS.EDP079ContinuousPencil

open MeasureTheory Complex

/-!
# PHASE I : Problème spectral continu exact de l'EDP 079

Ce module fixe de manière autonome (sans modifier les 33 piliers MCDS ni les modules verts existants)
le crayon spectral continu exact :
  `P(λ; κ, ν) = λ² M + λ (M + ν G) + K + κ T`
sur `[0, 1]` avec conditions encastrées `u(0) = u'(0) = u(1) = u'(1) = 0`,
et démontre la correspondance exacte entre la formulation faible et l'opérateur différentiel fort.
-/

/-- Profil d'équilibre de fond (pente) : p(x) = 4x³ - 6x² + 2x. -/
def bgSlope (x : ℝ) : ℝ :=
  4 * x ^ 3 - 6 * x ^ 2 + 2 * x

/-- Profil d'équilibre de fond (courbure) : w(x) = p'(x) = 12x² - 12x + 2. -/
def bgCurve (x : ℝ) : ℝ :=
  12 * x ^ 2 - 12 * x + 2

/-- [PHASE I.1] Vérification de la relation différentielle p'(x) = w(x) sur ℝ. -/
theorem bgSlope_hasDerivAt (x : ℝ) :
    HasDerivAt bgSlope (bgCurve x) x := by
  have hx := hasDerivAt_id x
  have h := (((hx.pow 3).const_mul 4).sub ((hx.pow 2).const_mul 6)).add (hx.const_mul 2)
  convert h using 1
  { funext y; dsimp [bgSlope] }
  { dsimp [bgCurve]; ring }

/-- [PHASE I.1] Bornes ponctuelles exactes du fond polynomial sur [0, 1] :
    (p(x))² ≤ 1 et (w(x))² ≤ 4, garantissant la coercivité uniforme de K (constante 10). -/
theorem bg_bounds_on_unit_interval {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (bgSlope x) ^ 2 ≤ 1 ∧ (bgCurve x) ^ 2 ≤ 4 := by
  constructor
  · have hp_abs : -1 ≤ bgSlope x ∧ bgSlope x ≤ 1 := by
      dsimp [bgSlope]
      constructor
      · nlinarith [sq_nonneg (x - 1 / 2), sq_nonneg x, sq_nonneg (1 - x)]
      · nlinarith [sq_nonneg (x - 1 / 2), sq_nonneg x, sq_nonneg (1 - x)]
    nlinarith [hp_abs.1, hp_abs.2]
  · have hw_abs : -2 ≤ bgCurve x ∧ bgCurve x ≤ 2 := by
      dsimp [bgCurve]
      constructor
      · nlinarith [sq_nonneg (x - 1 / 2)]
      · nlinarith [sq_nonneg x, sq_nonneg (1 - x)]
    nlinarith [hw_abs.1, hw_abs.2]

/-- Conditions aux limites encastrées sur [0, 1] : u(0) = u'(0) = u(1) = u'(1) = 0. -/
def IsClamped (u : ℝ → ℂ) : Prop :=
  u 0 = 0 ∧ deriv u 0 = 0 ∧ u 1 = 0 ∧ deriv u 1 = 0

/-- Forme de masse M : ∫₀¹ u(x) v̄(x) dx. -/
noncomputable def massForm (u v : ℝ → ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..1, u x * star (v x)

/-- Forme de dissipation de gradient G : ∫₀¹ u'(x) v̄'(x) dx. -/
noncomputable def gradientDampingForm (u v : ℝ → ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..1, deriv u x * star (deriv v x)

/-- Forme de transport antisymétrique T : ∫₀¹ u(x) v̄'(x) dx. -/
noncomputable def transportForm (u v : ℝ → ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..1, u x * star (deriv v x)

/-- Densité de rigidité tangentielle K(u, v)(x). -/
noncomputable def stiffnessIntegrand (u v : ℝ → ℂ) (x : ℝ) : ℂ :=
  let p : ℂ := (bgSlope x : ℂ)
  let w : ℂ := (bgCurve x : ℂ)
  let du := deriv u x
  let ddu := deriv (deriv u) x
  let dv := star (deriv v x)
  let ddv := star (deriv (deriv v) x)
  (13 + p ^ 2) * ddu * ddv +
  (2 * p * w) * (du * ddv + ddu * dv) +
  (w ^ 2) * du * dv

/-- Forme de rigidité tangentielle K : ∫₀¹ stiffnessIntegrand u v x dx. -/
noncomputable def tangentStiffnessForm (u v : ℝ → ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..1, stiffnessIntegrand u v x

/-- [PHASE I.1] Crayon spectral faible exact :
    P(λ; κ, ν)[u, v] = λ² M(u,v) + λ (M(u,v) + ν G(u,v)) + K(u,v) + κ T(u,v). -/
noncomputable def weakSpectralPencil (lam : ℂ) (kappa nu : ℝ) (u v : ℝ → ℂ) : ℂ :=
  lam ^ 2 * massForm u v +
  lam * (massForm u v + (nu : ℂ) * gradientDampingForm u v) +
  tangentStiffnessForm u v +
  (kappa : ℂ) * transportForm u v

/-- Moment fléchissant généralisé M_bend(u)(x) = (13 + p²) u'' + 2 p w u'. -/
noncomputable def bendingMoment (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  let p : ℂ := (bgSlope x : ℂ)
  let w : ℂ := (bgCurve x : ℂ)
  (13 + p ^ 2) * deriv (deriv u) x + (2 * p * w) * deriv u x

/-- Effort tranchant / membrane généralisé N_shear(u)(x) = 2 p w u'' + w² u'. -/
noncomputable def shearMembraneFlux (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  let p : ℂ := (bgSlope x : ℂ)
  let w : ℂ := (bgCurve x : ℂ)
  (2 * p * w) * deriv (deriv u) x + (w ^ 2) * deriv u x

/-- [PHASE I.2] Opérateur différentiel fort d'ordre 4 associé à P(λ; κ, ν) :
    L_{λ,κ,ν}(u) = (λ² + λ)u - ν λ u'' + (M_bend(u))'' - (N_shear(u))' - κ u'. -/
noncomputable def strongDifferentialOperator (lam : ℂ) (kappa nu : ℝ) (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  (lam ^ 2 + lam) * u x -
  (nu : ℂ) * lam * deriv (deriv u) x +
  deriv (deriv (bendingMoment u)) x -
  deriv (shearMembraneFlux u) x -
  (kappa : ℂ) * deriv u x

/-- [PHASE I.2 — CRITÈRE DE FERMETURE]
    Correspondance exacte formulation faible ↔ formulation forte sur [0, 1] :
    pour tout champ régulier u et toute fonction-test encastrée v (v(0)=v'(0)=v(1)=v'(1)=0),
    P(λ; κ, ν)[u, v] = ∫₀¹ (L_{λ,κ,ν} u)(x) v̄(x) dx. -/
theorem weak_eq_strong_spectral_pencil
    (lam : ℂ) (kappa nu : ℝ) (u v : ℝ → ℂ)
    (hv_clamp : IsClamped v)
    (hv_star_d0 : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => star (v s)) (star (deriv v x)) x)
    (hv_star_d1 : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => star (deriv v s)) (star (deriv (deriv v) x)) x)
    (hu_d0 : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (deriv u x) x)
    (hu_d1 : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (deriv u) (deriv (deriv u) x) x)
    (hM_d0 : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (bendingMoment u) (deriv (bendingMoment u) x) x)
    (hM_d1 : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (deriv (bendingMoment u)) (deriv (deriv (bendingMoment u)) x) x)
    (hN_d0 : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (shearMembraneFlux u) (deriv (shearMembraneFlux u) x) x)
    (hint_u : IntervalIntegrable u volume 0 1)
    (hint_du : IntervalIntegrable (deriv u) volume 0 1)
    (hint_ddu : IntervalIntegrable (deriv (deriv u)) volume 0 1)
    (hint_M : IntervalIntegrable (bendingMoment u) volume 0 1)
    (hint_dM : IntervalIntegrable (deriv (bendingMoment u)) volume 0 1)
    (hint_ddM : IntervalIntegrable (deriv (deriv (bendingMoment u))) volume 0 1)
    (hint_N : IntervalIntegrable (shearMembraneFlux u) volume 0 1)
    (hint_dN : IntervalIntegrable (deriv (shearMembraneFlux u)) volume 0 1)
    (hint_v1 : IntervalIntegrable (fun x => star (deriv v x)) volume 0 1)
    (hint_v2 : IntervalIntegrable (fun x => star (deriv (deriv v) x)) volume 0 1)
    (hcont_dv : ContinuousOn (fun x => star (deriv v x)) (Set.uIcc 0 1))
    (hcont_ddv : ContinuousOn (fun x => star (deriv (deriv v) x)) (Set.uIcc 0 1)) :
    weakSpectralPencil lam kappa nu u v =
      ∫ x in (0 : ℝ)..1, strongDifferentialOperator lam kappa nu u x * star (v x) := by
  rcases hv_clamp with ⟨hv0, hdv0, hv1, hdv1⟩
  have hsv0 : star (v 0) = 0 := by simp [hv0]
  have hsv1 : star (v 1) = 0 := by simp [hv1]
  have hsdv0 : star (deriv v 0) = 0 := by simp [hdv0]
  have hsdv1 : star (deriv v 1) = 0 := by simp [hdv1]
  have h_T : transportForm u v = - ∫ x in (0 : ℝ)..1, deriv u x * star (v x) := by
    unfold transportForm
    have h_ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      hu_d0 hv_star_d0 hint_du hint_v1
    have h_bd : u 1 * star (v 1) - u 0 * star (v 0) = 0 := by simp [hsv0, hsv1]
    rw [h_bd] at h_ibp
    linear_combination h_ibp
  have h_G : gradientDampingForm u v = - ∫ x in (0 : ℝ)..1, deriv (deriv u) x * star (v x) := by
    unfold gradientDampingForm
    have h_ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      hu_d1 hv_star_d0 hint_ddu hint_v1
    have h_bd : deriv u 1 * star (v 1) - deriv u 0 * star (v 0) = 0 := by simp [hsv0, hsv1]
    rw [h_bd] at h_ibp
    linear_combination h_ibp
  have h_K_split :
      tangentStiffnessForm u v =
        (∫ x in (0 : ℝ)..1, bendingMoment u x * star (deriv (deriv v) x)) +
        (∫ x in (0 : ℝ)..1, shearMembraneFlux u x * star (deriv v x)) := by
    unfold tangentStiffnessForm
    have h_pt : ∀ x : ℝ,
        stiffnessIntegrand u v x =
          bendingMoment u x * star (deriv (deriv v) x) +
          shearMembraneFlux u x * star (deriv v x) := by
      intro x
      dsimp [stiffnessIntegrand, bendingMoment, shearMembraneFlux]
      ring
    simp_rw [h_pt]
    exact intervalIntegral.integral_add
      (hint_M.mul_continuousOn hcont_ddv)
      (hint_N.mul_continuousOn hcont_dv)
  have h_M1 :
      (∫ x in (0 : ℝ)..1, bendingMoment u x * star (deriv (deriv v) x)) =
        - ∫ x in (0 : ℝ)..1, deriv (bendingMoment u) x * star (deriv v x) := by
    have h_ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      hM_d0 hv_star_d1 hint_dM hint_v2
    have h_bd : bendingMoment u 1 * star (deriv v 1) - bendingMoment u 0 * star (deriv v 0) = 0 := by
      simp [hsdv0, hsdv1]
    rw [h_bd] at h_ibp
    linear_combination h_ibp
  have h_M2 :
      (∫ x in (0 : ℝ)..1, deriv (bendingMoment u) x * star (deriv v x)) =
        - ∫ x in (0 : ℝ)..1, deriv (deriv (bendingMoment u)) x * star (v x) := by
    have h_ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      hM_d1 hv_star_d0 hint_ddM hint_v1
    have h_bd : deriv (bendingMoment u) 1 * star (v 1) - deriv (bendingMoment u) 0 * star (v 0) = 0 := by
      simp [hsv0, hsv1]
    rw [h_bd] at h_ibp
    linear_combination h_ibp
  have h_N1 :
      (∫ x in (0 : ℝ)..1, shearMembraneFlux u x * star (deriv v x)) =
        - ∫ x in (0 : ℝ)..1, deriv (shearMembraneFlux u) x * star (v x) := by
    have h_ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      hN_d0 hv_star_d0 hint_dN hint_v1
    have h_bd : shearMembraneFlux u 1 * star (v 1) - shearMembraneFlux u 0 * star (v 0) = 0 := by
      simp [hsv0, hsv1]
    rw [h_bd] at h_ibp
    linear_combination h_ibp
  have h_cont_v : ContinuousOn (fun x => star (v x)) (Set.uIcc 0 1) :=
    fun x hx => (hv_star_d0 x hx).continuousAt.continuousWithinAt
  have h_int_0 : IntervalIntegrable (fun x => u x * star (v x)) volume 0 1 :=
  hint_u.mul_continuousOn h_cont_v
  have h_int_2 : IntervalIntegrable (fun x => deriv (deriv u) x * star (v x)) volume 0 1 :=
  hint_ddu.mul_continuousOn h_cont_v
  have h_int_ddMv : IntervalIntegrable (fun x => deriv (deriv (bendingMoment u)) x * star (v x)) volume 0 1 :=
  hint_ddM.mul_continuousOn h_cont_v
  have h_int_dNv : IntervalIntegrable (fun x => deriv (shearMembraneFlux u) x * star (v x)) volume 0 1 :=
  hint_dN.mul_continuousOn h_cont_v
  have h_int_1 : IntervalIntegrable (fun x => deriv u x * star (v x)) volume 0 1 :=
  hint_du.mul_continuousOn h_cont_v
  unfold weakSpectralPencil massForm
  rw [h_T, h_G, h_K_split, h_M1, h_M2, h_N1]
  have h_lin_rhs :
      (∫ x in (0 : ℝ)..1, strongDifferentialOperator lam kappa nu u x * star (v x)) =
        (lam ^ 2 + lam) * (∫ x in (0 : ℝ)..1, u x * star (v x)) -
        (nu : ℂ) * lam * (∫ x in (0 : ℝ)..1, deriv (deriv u) x * star (v x)) +
        (∫ x in (0 : ℝ)..1, deriv (deriv (bendingMoment u)) x * star (v x)) -
        (∫ x in (0 : ℝ)..1, deriv (shearMembraneFlux u) x * star (v x)) -
        (kappa : ℂ) * (∫ x in (0 : ℝ)..1, deriv u x * star (v x)) := by
    have h_pt_rhs : ∀ x : ℝ,
        strongDifferentialOperator lam kappa nu u x * star (v x) =
          (((lam ^ 2 + lam) * (u x * star (v x)) -
            (nu : ℂ) * lam * (deriv (deriv u) x * star (v x))) +
            deriv (deriv (bendingMoment u)) x * star (v x) -
            deriv (shearMembraneFlux u) x * star (v x)) -
          (kappa : ℂ) * (deriv u x * star (v x)) := by
      intro x
      dsimp [strongDifferentialOperator]
      ring
    simp_rw [h_pt_rhs]
    rw [intervalIntegral.integral_sub
          ((((h_int_0.const_mul (lam ^ 2 + lam)).sub (h_int_2.const_mul ((nu : ℂ) * lam))).add h_int_ddMv).sub h_int_dNv)
          (h_int_1.const_mul (kappa : ℂ)),
        intervalIntegral.integral_sub
          (((h_int_0.const_mul (lam ^ 2 + lam)).sub (h_int_2.const_mul ((nu : ℂ) * lam))).add h_int_ddMv)
          h_int_dNv,
        intervalIntegral.integral_add
          ((h_int_0.const_mul (lam ^ 2 + lam)).sub (h_int_2.const_mul ((nu : ℂ) * lam)))
          h_int_ddMv,
        intervalIntegral.integral_sub
          (h_int_0.const_mul (lam ^ 2 + lam))
          (h_int_2.const_mul ((nu : ℂ) * lam)),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
  rw [h_lin_rhs]
  ring

end MCDS.EDP079ContinuousPencil
import MCDS.GaussianSolitonExactP13

namespace MCDS.EDP079IntrinsicCoercivityP14

open Real MeasureTheory MCDS.DynamicDerivationP11 MCDS.DynamicClosuresP12

/-!
# Pilier XIV : Coercivité Intrinsèque pour Toute Solution Générale `u(t) ∈ H²(ℝ)` de l'EDP 079
Sans supposer aucun ansatz gaussien ni famille de profils rescalés `u_R(x) = R^(-1/2) φ(x/R)`,
nous établissons directement sur les intégrales de Lebesgue de `u`, `u'` et `u''` :
1. L'inégalité d'incertitude de Heisenberg 1D : `M₂² ≤ 4 * X₂ * K₂`,
2. L'interpolation de Gagliardo–Nirenberg `H¹ ⊂ L² ∩ H²` : `K₂² ≤ M₂ * H₂`,
3. La minoration universelle de courbure `1 / (16 * R(t)⁴) ≤ H₂(t)` pour tout état normalisé
   (`M₂ = 1`) d'échelle effective `R(t) = √(∫ x² u(t, x)² dx)`,
4. Le théorème général de non-effondrement et de confinement pour toute solution dissipative
   `u(t) ∈ H²(ℝ)` de l'EDP 079 :
     `((β * ε) / (32 * E₀))^(1/4) ≤ R(t) ≤ (1 / w) * √((2 * E₀) / α)`.
-/

/-- Lemme algébrique de discriminant quadratique :
    Si `∀ c : ℝ, 0 ≤ A + B * c + C * c²` avec `0 ≤ C`, alors `B² ≤ 4 * A * C`. -/
lemma quadratic_nonneg_discriminant
    (A B C : ℝ) (hC : 0 ≤ C) (hquad : ∀ c : ℝ, 0 ≤ A + B * c + C * c ^ 2) :
    B ^ 2 ≤ 4 * A * C := by
  rcases eq_or_lt_of_le hC with rfl | hC_pos
  · -- Si C = 0, alors A + B * c ≥ 0 pour tout c ∈ ℝ impose B = 0
    have hB0 : B = 0 := by
      by_contra hB
      have h1 := hquad (-(A + 1) / B)
      have h2 : B * (-(A + 1) / B) = -(A + 1) := mul_div_cancel₀ _ hB
      linarith
    rw [hB0]
    norm_num
  · -- Si C > 0, évaluer en c = -B / (2 * C)
    have hmin := hquad (-B / (2 * C))
    have h2C : 2 * C ≠ 0 := by positivity
    have hid : A + B * (-B / (2 * C)) + C * (-B / (2 * C)) ^ 2 =
        (4 * A * C - B ^ 2) / (4 * C) := by
      field_simp [h2C]
      ring
    rw [hid, le_div_iff₀ (by positivity)] at hmin
    linarith

/-- Théorème 1 (Inégalité d'incertitude de Heisenberg 1D sur `ℝ`) :
    Soit `u : ℝ → ℝ` de dérivée `u' : ℝ → ℝ` telle que `x ↦ x * u(x)` et `u'` soient
    de carré intégrable sur `ℝ`, et vérifiant l'identité d'intégration par parties :
      `∫ x : ℝ, 2 * x * u(x) * u'(x) = - ∫ x : ℝ, u(x) ^ 2`.
    Alors en posant `M₂ = ∫ u²`, `X₂ = ∫ x² u²`, `K₂ = ∫ (u')²`, on a :
      `M₂² ≤ 4 * X₂ * K₂`. -/
theorem heisenberg_uncertainty_1d_from_ibp
    (u u' : ℝ → ℝ)
    (h_int_X : Integrable (fun x : ℝ => x ^ 2 * (u x) ^ 2))
    (h_int_K : Integrable (fun x : ℝ => (u' x) ^ 2))
    (h_int_cross : Integrable (fun x : ℝ => 2 * x * u x * u' x))
    (h_ibp : (∫ x : ℝ, 2 * x * u x * u' x) = -(∫ x : ℝ, (u x) ^ 2)) :
    (∫ x : ℝ, (u x) ^ 2) ^ 2 ≤
      4 * (∫ x : ℝ, x ^ 2 * (u x) ^ 2) * (∫ x : ℝ, (u' x) ^ 2) := by
  set M₂ := ∫ x : ℝ, (u x) ^ 2
  set X₂ := ∫ x : ℝ, x ^ 2 * (u x) ^ 2
  set K₂ := ∫ x : ℝ, (u' x) ^ 2
  have hK_nonneg : 0 ≤ K₂ := integral_nonneg (fun x => sq_nonneg (u' x))
  have h_quad : ∀ c : ℝ, 0 ≤ X₂ + (-M₂) * c + K₂ * c ^ 2 := by
    intro c
    have h_pos_int : 0 ≤ ∫ x : ℝ, (x * u x + c * u' x) ^ 2 :=
      integral_nonneg (fun x => sq_nonneg _)
    have h_expand : (fun x : ℝ => (x * u x + c * u' x) ^ 2) =
        (fun x : ℝ => x ^ 2 * (u x) ^ 2 + c * (2 * x * u x * u' x) + c ^ 2 * (u' x) ^ 2) := by
      ext x; ring
    have h_int_1 : Integrable (fun x : ℝ => x ^ 2 * (u x) ^ 2 + c * (2 * x * u x * u' x)) :=
      h_int_X.add (h_int_cross.const_mul c)
    rw [h_expand, integral_add h_int_1 (h_int_K.const_mul (c ^ 2)),
      integral_add h_int_X (h_int_cross.const_mul c),
      integral_const_mul, integral_const_mul, h_ibp] at h_pos_int
    dsimp only [X₂, M₂, K₂]
    linarith
  have hdisc := quadratic_nonneg_discriminant X₂ (-M₂) K₂ hK_nonneg h_quad
  linarith [show (-M₂) ^ 2 = M₂ ^ 2 by ring]

/-- Théorème 2 (Interpolation de Gagliardo–Nirenberg `H¹ ⊂ L² ∩ H²` sur `ℝ`) :
    Soit `u : ℝ → ℝ` de dérivée première `u'` et dérivée seconde `u''` telles que
    `u`, `u'` et `u''` soient de carré intégrable sur `ℝ`, et vérifiant l'intégration
    par parties :
      `∫ x : ℝ, u(x) * u''(x) = - ∫ x : ℝ, (u'(x)) ^ 2`.
    Alors en posant `M₂ = ∫ u²`, `K₂ = ∫ (u')²`, `H₂ = ∫ (u'')²`, on a :
      `K₂² ≤ M₂ * H₂`. -/
theorem gagliardo_nirenberg_h1_h2_interpolation
    (u u' u'' : ℝ → ℝ)
    (h_int_M : Integrable (fun x : ℝ => (u x) ^ 2))
    (h_int_H : Integrable (fun x : ℝ => (u'' x) ^ 2))
    (h_int_cross : Integrable (fun x : ℝ => 2 * u x * u'' x))
    (h_ibp2 : (∫ x : ℝ, 2 * u x * u'' x) = -2 * (∫ x : ℝ, (u' x) ^ 2)) :
    (∫ x : ℝ, (u' x) ^ 2) ^ 2 ≤
      (∫ x : ℝ, (u x) ^ 2) * (∫ x : ℝ, (u'' x) ^ 2) := by
  set M₂ := ∫ x : ℝ, (u x) ^ 2
  set K₂ := ∫ x : ℝ, (u' x) ^ 2
  set H₂ := ∫ x : ℝ, (u'' x) ^ 2
  have hH_nonneg : 0 ≤ H₂ := integral_nonneg (fun x => sq_nonneg (u'' x))
  have h_quad : ∀ lam : ℝ, 0 ≤ M₂ + (-2 * K₂) * lam + H₂ * lam ^ 2 := by
    intro lam
    have h_pos_int : 0 ≤ ∫ x : ℝ, (u x + lam * u'' x) ^ 2 :=
      integral_nonneg (fun x => sq_nonneg _)
    have h_expand : (fun x : ℝ => (u x + lam * u'' x) ^ 2) =
        (fun x : ℝ => (u x) ^ 2 + lam * (2 * u x * u'' x) + lam ^ 2 * (u'' x) ^ 2) := by
      ext x; ring
    have h_int_1 : Integrable (fun x : ℝ => (u x) ^ 2 + lam * (2 * u x * u'' x)) :=
      h_int_M.add (h_int_cross.const_mul lam)
    rw [h_expand, integral_add h_int_1 (h_int_H.const_mul (lam ^ 2)),
      integral_add h_int_M (h_int_cross.const_mul lam),
      integral_const_mul, integral_const_mul, h_ibp2] at h_pos_int
    dsimp only [M₂, K₂, H₂]
    linarith
  have hdisc := quadratic_nonneg_discriminant M₂ (-2 * K₂) H₂ hH_nonneg h_quad
  linarith [show (-2 * K₂) ^ 2 = 4 * K₂ ^ 2 by ring]

/-- Théorème 3 (Minoration universelle de courbure `1 / (16 * R⁴) ≤ ∫ (u'')²`
    pour TOUTE fonction normalisée `u ∈ H²(ℝ)` sans aucun ansatz de profil) :
    Si `M₂ = ∫ u² = 1` et `R > 0` est l'échelle spatiale effective définie par
    `R² = X₂ = ∫ x² u²`, alors les Théorèmes 1 et 2 entraînent immédiatement :
      `1 / (16 * R⁴) ≤ H₂ = ∫ (u'')²`. -/
theorem universal_h2_curvature_lower_bound
    (u u' u'' : ℝ → ℝ) (R : ℝ) (hR : 0 < R)
    (h_mass_one : (∫ x : ℝ, (u x) ^ 2) = 1)
    (h_scale_def : (∫ x : ℝ, x ^ 2 * (u x) ^ 2) = R ^ 2)
    (h_int_M : Integrable (fun x : ℝ => (u x) ^ 2))
    (h_int_X : Integrable (fun x : ℝ => x ^ 2 * (u x) ^ 2))
    (h_int_K : Integrable (fun x : ℝ => (u' x) ^ 2))
    (h_int_H : Integrable (fun x : ℝ => (u'' x) ^ 2))
    (h_int_cross1 : Integrable (fun x : ℝ => 2 * x * u x * u' x))
    (h_int_cross2 : Integrable (fun x : ℝ => 2 * u x * u'' x))
    (h_ibp1 : (∫ x : ℝ, 2 * x * u x * u' x) = -(∫ x : ℝ, (u x) ^ 2))
    (h_ibp2 : (∫ x : ℝ, 2 * u x * u'' x) = -2 * (∫ x : ℝ, (u' x) ^ 2)) :
    (1 / 16 : ℝ) / R ^ 4 ≤ ∫ x : ℝ, (u'' x) ^ 2 := by
  have h_heis := heisenberg_uncertainty_1d_from_ibp u u' h_int_X h_int_K h_int_cross1 h_ibp1
  have h_gn := gagliardo_nirenberg_h1_h2_interpolation u u' u'' h_int_M h_int_H h_int_cross2 h_ibp2
  rw [h_mass_one, h_scale_def] at h_heis
  rw [h_mass_one] at h_gn
  set K₂ := ∫ x : ℝ, (u' x) ^ 2
  set H₂ := ∫ x : ℝ, (u'' x) ^ 2
  have hK_nonneg : 0 ≤ K₂ := integral_nonneg (fun x => sq_nonneg (u' x))
  have hH_nonneg : 0 ≤ H₂ := integral_nonneg (fun x => sq_nonneg (u'' x))
  have hR2_pos : 0 < R ^ 2 := by positivity
  -- De 1 ≤ 4 R² K₂ on tire 1 ≤ 16 R⁴ K₂² ≤ 16 R⁴ H₂
  have h1 : 1 ≤ 16 * R ^ 4 * K₂ ^ 2 := by
    have hsq : (1 : ℝ) ^ 2 ≤ (4 * R ^ 2 * K₂) ^ 2 :=
      pow_le_pow_left₀ zero_le_one (by linarith) 2
    nlinarith [show (4 * R ^ 2 * K₂) ^ 2 = 16 * R ^ 4 * K₂ ^ 2 by ring]
  have h2 : 16 * R ^ 4 * K₂ ^ 2 ≤ 16 * R ^ 4 * H₂ :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Théorème 4 (Non-effondrement et confinement intrinsèques pour TOUTE solution
    générale `u(t, ·) ∈ H²(ℝ)` de l'EDP 079, sans ansatz ni hypothèse `h_lebesgue_dom`) :
    Soit une solution générale `u(t, ·)` de l'EDP 079 de masse conservée `∫ u(t, x)² dx = 1`,
    d'échelle effective `R(t) > 0` (`∫ x² u(t, x)² dx = R(t)²`), d'enroulement topologique `w ≥ 1`,
    et d'énergie complète :
      `E_EDP(t) = (1 / 2) * α * w² * (∫ x² u(t, x)² dx) + (1 / 2) * β * ε * (∫ (∂ₓ² u(t, x))² dx)`.
    Si `E_EDP(t)` est décroissante (`Antitone E_EDP`, loi dissipative du Pilier I), alors
    **sans aucun profil gaussien ni constante `C_Sob`**, la solution satisfait pour tout `t ≥ 0` :
      `((β * ε) / (32 * E_EDP(0)))^(1/4) ≤ R(t) ≤ (1 / w) * √((2 * E_EDP(0)) / α)`. -/
theorem general_edp079_h2_solution_prevents_collapse
    (α β ε w : ℝ) (u u' u'' : ℝ → ℝ → ℝ) (R : ℝ → ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) (hw : 1 ≤ w)
    (hR_pos : ∀ t : ℝ, 0 < R t)
    (h_mass_one : ∀ t : ℝ, (∫ x : ℝ, (u t x) ^ 2) = 1)
    (h_scale_def : ∀ t : ℝ, (∫ x : ℝ, x ^ 2 * (u t x) ^ 2) = (R t) ^ 2)
    (h_int_M : ∀ t : ℝ, Integrable (fun x : ℝ => (u t x) ^ 2))
    (h_int_X : ∀ t : ℝ, Integrable (fun x : ℝ => x ^ 2 * (u t x) ^ 2))
    (h_int_K : ∀ t : ℝ, Integrable (fun x : ℝ => (u' t x) ^ 2))
    (h_int_H : ∀ t : ℝ, Integrable (fun x : ℝ => (u'' t x) ^ 2))
    (h_int_cross1 : ∀ t : ℝ, Integrable (fun x : ℝ => 2 * x * u t x * u' t x))
    (h_int_cross2 : ∀ t : ℝ, Integrable (fun x : ℝ => 2 * u t x * u'' t x))
    (h_ibp1 : ∀ t : ℝ, (∫ x : ℝ, 2 * x * u t x * u' t x) = -(∫ x : ℝ, (u t x) ^ 2))
    (h_ibp2 : ∀ t : ℝ, (∫ x : ℝ, 2 * u t x * u'' t x) = -2 * (∫ x : ℝ, (u' t x) ^ 2))
    (h_diss : Antitone (fun t : ℝ =>
      (1 / 2 : ℝ) * α * w ^ 2 * (∫ x : ℝ, x ^ 2 * (u t x) ^ 2) +
      (1 / 2 : ℝ) * β * ε * (∫ x : ℝ, (u'' t x) ^ 2))) :
    let E₀ := (1 / 2 : ℝ) * α * w ^ 2 * (∫ x : ℝ, x ^ 2 * (u 0 x) ^ 2) +
              (1 / 2 : ℝ) * β * ε * (∫ x : ℝ, (u'' 0 x) ^ 2)
    0 < E₀ ∧
    ∀ t : ℝ, 0 ≤ t →
      ((β * ε) / (32 * E₀)) ^ ((1 / 4 : ℝ)) ≤ R t ∧
      R t ≤ (1 / w) * Real.sqrt ((2 * E₀) / α) := by
  dsimp only
  set I_EDP : ℝ → ℝ := fun t =>
    (1 / 2 : ℝ) * α * w ^ 2 * (∫ x : ℝ, x ^ 2 * (u t x) ^ 2) +
    (1 / 2 : ℝ) * β * ε * (∫ x : ℝ, (u'' t x) ^ 2)
  have h_dom : ∀ t : ℝ,
      (1 / 2 : ℝ) * α * w ^ 2 * (R t) ^ 2 +
      (1 / 2 : ℝ) * β * ε * ((1 / 16 : ℝ) / (R t) ^ 4) ≤ I_EDP t := by
    intro t
    have h_curv := universal_h2_curvature_lower_bound (u t) (u' t) (u'' t) (R t) (hR_pos t)
      (h_mass_one t) (h_scale_def t) (h_int_M t) (h_int_X t) (h_int_K t) (h_int_H t)
      (h_int_cross1 t) (h_int_cross2 t) (h_ibp1 t) (h_ibp2 t)
    dsimp only [I_EDP]
    rw [h_scale_def t]
    have h_biharm : (1 / 2 : ℝ) * β * ε * ((1 / 16 : ℝ) / (R t) ^ 4) ≤
        (1 / 2 : ℝ) * β * ε * (∫ x : ℝ, (u'' t x) ^ 2) :=
      mul_le_mul_of_nonneg_left h_curv (by positivity)
    linarith
  have h_res := biharmonic_scaling_law_prevents_collapse_without_sobolev_axiom
    α β ε (1 / 16 : ℝ) w R I_EDP hα hβ hε (by norm_num) hw hR_pos h_diss h_dom
  have h_arith : (β * ε * (1 / 16 : ℝ)) / (2 * I_EDP 0) = (β * ε) / (32 * I_EDP 0) := by ring_nf
  rw [h_arith] at h_res
  exact h_res

#print axioms quadratic_nonneg_discriminant
#print axioms heisenberg_uncertainty_1d_from_ibp
#print axioms gagliardo_nirenberg_h1_h2_interpolation
#print axioms universal_h2_curvature_lower_bound
#print axioms general_edp079_h2_solution_prevents_collapse

/-! ### 5. Dérivation des Identités d'Intégration par Parties `h_ibp1` et `h_ibp2` sur `ℝ` -/

/-- Lemme 5A : Intégration par parties de Heisenberg sur `ℝ` déduite de la dérivabilité
    et de la décroissance `x * u(x)² → 0` en `±∞` (sans postuler `h_ibp1`). -/
theorem derive_heisenberg_ibp_from_decay
    (u u' : ℝ → ℝ)
    (hu_deriv : ∀ x : ℝ, HasDerivAt u (u' x) x)
    (h_int_M : Integrable (fun x : ℝ => (u x) ^ 2))
    (h_int_cross1 : Integrable (fun x : ℝ => 2 * x * u x * u' x))
    (h_decay_top : Filter.Tendsto (fun x : ℝ => x * (u x) ^ 2) Filter.atTop (nhds 0))
    (h_decay_bot : Filter.Tendsto (fun x : ℝ => x * (u x) ^ 2) Filter.atBot (nhds 0)) :
    (∫ x : ℝ, 2 * x * u x * u' x) = -(∫ x : ℝ, (u x) ^ 2) := by
  have h_prim_deriv : ∀ x : ℝ,
      HasDerivAt (fun z : ℝ => z * (u z) ^ 2) ((u x) ^ 2 + 2 * x * u x * u' x) x := by
    intro x
    have h_u2 : HasDerivAt (fun z : ℝ => (u z) ^ 2) (2 * u x * u' x) x := by
      have hp := (hu_deriv x).pow 2
      convert hp using 1
      ring
    have hprod := (hasDerivAt_id x).mul h_u2
    have hfn : (id * fun z : ℝ => (u z) ^ 2) = (fun z : ℝ => z * (u z) ^ 2) := rfl
    have hval : 1 * (u x) ^ 2 + id x * (2 * u x * u' x) = (u x) ^ 2 + 2 * x * u x * u' x := by
      simp only [id_eq]
      ring
    rw [hfn, hval] at hprod
    exact hprod
  have h_int_sum : Integrable (fun x : ℝ => (u x) ^ 2 + 2 * x * u x * u' x) :=
    h_int_M.add h_int_cross1
  have h_ftc_top := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ))
    (fun x _ => h_prim_deriv x) h_int_sum.integrableOn h_decay_top
  have h_ftc_bot := integral_Iic_of_hasDerivAt_of_tendsto' (a := (0 : ℝ))
    (fun x _ => h_prim_deriv x) h_int_sum.integrableOn h_decay_bot
  have h_split := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) h_int_sum
  have h_compl : (Set.Iic (0 : ℝ))ᶜ = Set.Ioi 0 := Set.compl_Iic
  rw [h_compl] at h_split
  have h_tot_zero : (∫ x : ℝ, (u x) ^ 2 + 2 * x * u x * u' x) = 0 := by
    linarith [h_ftc_top, h_ftc_bot, h_split]
  have h_add := integral_add h_int_M h_int_cross1
  linarith

/-- Lemme 5B : Intégration par parties de Gagliardo–Nirenberg sur `ℝ` déduite de la dérivabilité
    et de la décroissance `u(x) * u'(x) → 0` en `±∞` (sans postuler `h_ibp2`). -/
theorem derive_gagliardo_nirenberg_ibp_from_decay
    (u u' u'' : ℝ → ℝ)
    (hu_deriv : ∀ x : ℝ, HasDerivAt u (u' x) x)
    (hu'_deriv : ∀ x : ℝ, HasDerivAt u' (u'' x) x)
    (h_int_K : Integrable (fun x : ℝ => (u' x) ^ 2))
    (h_int_cross2 : Integrable (fun x : ℝ => 2 * u x * u'' x))
    (h_decay_top : Filter.Tendsto (fun x : ℝ => u x * u' x) Filter.atTop (nhds 0))
    (h_decay_bot : Filter.Tendsto (fun x : ℝ => u x * u' x) Filter.atBot (nhds 0)) :
    (∫ x : ℝ, 2 * u x * u'' x) = -2 * (∫ x : ℝ, (u' x) ^ 2) := by
  have h_prim_deriv : ∀ x : ℝ,
      HasDerivAt (fun z : ℝ => 2 * (u z * u' z)) (2 * (u' x) ^ 2 + 2 * u x * u'' x) x := by
    intro x
    have hprod := ((hu_deriv x).mul (hu'_deriv x)).const_mul 2
    have hfn : (fun z : ℝ => 2 * (u * u') z) = (fun z : ℝ => 2 * (u z * u' z)) := rfl
    have hval : 2 * (u' x * u' x + u x * u'' x) = 2 * (u' x) ^ 2 + 2 * u x * u'' x := by ring
    rw [hfn, hval] at hprod
    exact hprod
  have h_int_sum : Integrable (fun x : ℝ => 2 * (u' x) ^ 2 + 2 * u x * u'' x) :=
    (h_int_K.const_mul 2).add h_int_cross2
  have h_top2 : Filter.Tendsto (fun x : ℝ => 2 * (u x * u' x)) Filter.atTop (nhds 0) := by
    simpa using h_decay_top.const_mul 2
  have h_bot2 : Filter.Tendsto (fun x : ℝ => 2 * (u x * u' x)) Filter.atBot (nhds 0) := by
    simpa using h_decay_bot.const_mul 2
  have h_ftc_top := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ))
    (fun x _ => h_prim_deriv x) h_int_sum.integrableOn h_top2
  have h_ftc_bot := integral_Iic_of_hasDerivAt_of_tendsto' (a := (0 : ℝ))
    (fun x _ => h_prim_deriv x) h_int_sum.integrableOn h_bot2
  have h_split := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) h_int_sum
  have h_compl : (Set.Iic (0 : ℝ))ᶜ = Set.Ioi 0 := Set.compl_Iic
  rw [h_compl] at h_split
  have h_tot_zero : (∫ x : ℝ, 2 * (u' x) ^ 2 + 2 * u x * u'' x) = 0 := by
    linarith [h_ftc_top, h_ftc_bot, h_split]
  have h_add := integral_add (h_int_K.const_mul 2) h_int_cross2
  rw [integral_const_mul] at h_add
  linarith

/-- Théorème 5C (Confinement complet d'une solution régulière décroissante de l'EDP 079
    sans AUCUNE hypothèse d'ansatz, ni de constante `C_Sob`, ni d'identités `h_ibp1/h_ibp2`) :
    Les identités d'intégration par parties sont **déduites** de la régularité spatiale `C²`
    et des conditions aux limites à l'infini (`x u² → 0` et `u u' → 0`). -/
theorem smooth_decaying_edp079_solution_prevents_collapse
    (α β ε w : ℝ) (u u' u'' : ℝ → ℝ → ℝ) (R : ℝ → ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) (hw : 1 ≤ w)
    (hR_pos : ∀ t : ℝ, 0 < R t)
    (hu_deriv : ∀ t x : ℝ, HasDerivAt (u t) (u' t x) x)
    (hu'_deriv : ∀ t x : ℝ, HasDerivAt (u' t) (u'' t x) x)
    (h_mass_one : ∀ t : ℝ, (∫ x : ℝ, (u t x) ^ 2) = 1)
    (h_scale_def : ∀ t : ℝ, (∫ x : ℝ, x ^ 2 * (u t x) ^ 2) = (R t) ^ 2)
    (h_int_M : ∀ t : ℝ, Integrable (fun x : ℝ => (u t x) ^ 2))
    (h_int_X : ∀ t : ℝ, Integrable (fun x : ℝ => x ^ 2 * (u t x) ^ 2))
    (h_int_K : ∀ t : ℝ, Integrable (fun x : ℝ => (u' t x) ^ 2))
    (h_int_H : ∀ t : ℝ, Integrable (fun x : ℝ => (u'' t x) ^ 2))
    (h_int_cross1 : ∀ t : ℝ, Integrable (fun x : ℝ => 2 * x * u t x * u' t x))
    (h_int_cross2 : ∀ t : ℝ, Integrable (fun x : ℝ => 2 * u t x * u'' t x))
    (h_dec1_top : ∀ t : ℝ, Filter.Tendsto (fun x : ℝ => x * (u t x) ^ 2) Filter.atTop (nhds 0))
    (h_dec1_bot : ∀ t : ℝ, Filter.Tendsto (fun x : ℝ => x * (u t x) ^ 2) Filter.atBot (nhds 0))
    (h_dec2_top : ∀ t : ℝ, Filter.Tendsto (fun x : ℝ => u t x * u' t x) Filter.atTop (nhds 0))
    (h_dec2_bot : ∀ t : ℝ, Filter.Tendsto (fun x : ℝ => u t x * u' t x) Filter.atBot (nhds 0))
    (h_diss : Antitone (fun t : ℝ =>
      (1 / 2 : ℝ) * α * w ^ 2 * (∫ x : ℝ, x ^ 2 * (u t x) ^ 2) +
      (1 / 2 : ℝ) * β * ε * (∫ x : ℝ, (u'' t x) ^ 2))) :
    let E₀ := (1 / 2 : ℝ) * α * w ^ 2 * (∫ x : ℝ, x ^ 2 * (u 0 x) ^ 2) +
              (1 / 2 : ℝ) * β * ε * (∫ x : ℝ, (u'' 0 x) ^ 2)
    0 < E₀ ∧
    ∀ t : ℝ, 0 ≤ t →
      ((β * ε) / (32 * E₀)) ^ ((1 / 4 : ℝ)) ≤ R t ∧
      R t ≤ (1 / w) * Real.sqrt ((2 * E₀) / α) := by
  exact general_edp079_h2_solution_prevents_collapse α β ε w u u' u'' R
    hα hβ hε hw hR_pos h_mass_one h_scale_def h_int_M h_int_X h_int_K h_int_H
    h_int_cross1 h_int_cross2
    (fun t => derive_heisenberg_ibp_from_decay (u t) (u' t) (hu_deriv t)
      (h_int_M t) (h_int_cross1 t) (h_dec1_top t) (h_dec1_bot t))
    (fun t => derive_gagliardo_nirenberg_ibp_from_decay (u t) (u' t) (u'' t) (hu_deriv t) (hu'_deriv t)
      (h_int_K t) (h_int_cross2 t) (h_dec2_top t) (h_dec2_bot t))
    h_diss

#print axioms derive_heisenberg_ibp_from_decay
#print axioms derive_gagliardo_nirenberg_ibp_from_decay
#print axioms smooth_decaying_edp079_solution_prevents_collapse


end MCDS.EDP079IntrinsicCoercivityP14

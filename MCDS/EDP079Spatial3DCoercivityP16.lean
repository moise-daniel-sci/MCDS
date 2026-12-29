import MCDS.EDP079IntrinsicCoercivityP14

namespace MCDS.EDP079Spatial3DCoercivityP16

open Real MeasureTheory Finset MCDS.DynamicClosuresP12 MCDS.EDP079IntrinsicCoercivityP14

/-!
# Pilier XVI : Extension en Dimension Spatiale `d = 3` (`u(t) ∈ H²(ℝ³)`)
Nous généralisons la coercivité intrinsèque du Pilier XIV à l'espace euclidien 3D
`Space3D := Fin 3 → ℝ` muni de sa mesure de Lebesgue produit :
1. Inégalité d'incertitude de Heisenberg 3D : `9 * M₂² ≤ 4 * X₂ * K₂` (facteur `d² = 9`),
2. Interpolation de Gagliardo–Nirenberg 3D pour `H²(ℝ³) ⊂ H¹(ℝ³) ⊂ L²(ℝ³)` : `K₂² ≤ M₂ * H₂`,
3. Barrière universelle de courbure biharmonique 3D (`d⁴ / 16 = 81 / 16`) :
     `81 / (16 * R⁴) ≤ ∫ x : Fin 3 → ℝ, (Δu x)²`,
4. Compétition d'échelle `R²` vs `R⁻⁴` en 3D :
   - Rayon d'équilibre exact `R_{s,3D} = (81 * β * ε / (8 * α * w²))^(1/6)` annulant la dérivée
     du potentiel effectif `V_3D(R) = (1/2) α w² R² + (81 * β * ε) / (32 * R⁴)`,
   - Confinement uniforme conditionnel pour les champs `u(t) ∈ H²(ℝ³)` vérifiant les
     identités de divergence (`h_div_ibp`), de Green (`h_green`) et la dissipation (`h_diss`) :
     `((81 * β * ε) / (32 * E₀))^(1/4) ≤ R(t) ≤ (1 / w) * √((2 * E₀) / α)`.
-/

/-- Espace spatial euclidien 3D `ℝ³` -/
abbrev Space3D := Fin 3 → ℝ

/-- Norme euclidienne au carré `‖x‖² = x₀² + x₁² + x₂²` sur `ℝ³` -/
def normSq3D (v : Space3D) : ℝ :=
  ∑ i : Fin 3, (v i) ^ 2

/-- Produit scalaire euclidien `⟨x, y⟩ = x₀ y₀ + x₁ y₁ + x₂ y₂` sur `ℝ³` -/
def dot3D (v w : Space3D) : ℝ :=
  ∑ i : Fin 3, v i * w i

/-- Lemme algébrique : identité du carré euclidien 3D
    `‖x u + c ∇u‖² = ‖x‖² u² + 2 c u ⟨x, ∇u⟩ + c² ‖∇u‖²`. -/
lemma normSq3D_linear_comb (x g : Space3D) (u_val c : ℝ) :
    normSq3D (fun i => x i * u_val + c * g i) =
      normSq3D x * u_val ^ 2 + c * (2 * u_val * dot3D x g) + c ^ 2 * normSq3D g := by
  simp only [normSq3D, dot3D, Fin.sum_univ_three]
  ring
lemma normSq3D_nonneg (v : Space3D) : 0 ≤ normSq3D v :=
  Finset.sum_nonneg (fun i _ => sq_nonneg (v i))

/-- Théorème 1 (Inégalité d'incertitude de Heisenberg 3D sur `ℝ³`) :
    Pour tout champ `u : ℝ³ → ℝ` de gradient `∇u : ℝ³ → ℝ³` vérifiant l'identité
    de divergence 3D (`∇ · x = 3`) :
      `∫ x : ℝ³, 2 * u(x) * ⟨x, ∇u(x)⟩ = -3 * ∫ x : ℝ³, u(x)²`,
    les moments `M₂ = ∫ u²`, `X₂ = ∫ ‖x‖² u²`, `K₂ = ∫ ‖∇u‖²` satisfont :
      `9 * M₂² ≤ 4 * X₂ * K₂`. -/
theorem heisenberg_uncertainty_3d_from_div
    (u : Space3D → ℝ) (grad_u : Space3D → Space3D)
    (h_int_X : Integrable (fun x : Space3D => normSq3D x * (u x) ^ 2))
    (h_int_K : Integrable (fun x : Space3D => normSq3D (grad_u x)))
    (h_int_cross : Integrable (fun x : Space3D => 2 * u x * dot3D x (grad_u x)))
    (h_div_ibp : (∫ x : Space3D, 2 * u x * dot3D x (grad_u x)) =
      -3 * (∫ x : Space3D, (u x) ^ 2)) :
    9 * (∫ x : Space3D, (u x) ^ 2) ^ 2 ≤
      4 * (∫ x : Space3D, normSq3D x * (u x) ^ 2) *
        (∫ x : Space3D, normSq3D (grad_u x)) := by
  set M₂ := ∫ x : Space3D, (u x) ^ 2
  set X₂ := ∫ x : Space3D, normSq3D x * (u x) ^ 2
  set K₂ := ∫ x : Space3D, normSq3D (grad_u x)
  have hK_nonneg : 0 ≤ K₂ := integral_nonneg (fun x => normSq3D_nonneg (grad_u x))
  have h_quad : ∀ c : ℝ, 0 ≤ X₂ + (-3 * M₂) * c + K₂ * c ^ 2 := by
    intro c
    have h_pos_int : 0 ≤ ∫ x : Space3D, normSq3D (fun i => x i * u x + c * grad_u x i) :=
      integral_nonneg (fun x => normSq3D_nonneg _)
    have h_expand : (fun x : Space3D => normSq3D (fun i => x i * u x + c * grad_u x i)) =
        (fun x : Space3D =>
          normSq3D x * (u x) ^ 2 + c * (2 * u x * dot3D x (grad_u x)) +
          c ^ 2 * normSq3D (grad_u x)) := by
      ext x; exact normSq3D_linear_comb x (grad_u x) (u x) c
    have h_int_1 : Integrable (fun x : Space3D =>
        normSq3D x * (u x) ^ 2 + c * (2 * u x * dot3D x (grad_u x))) :=
      h_int_X.add (h_int_cross.const_mul c)
    rw [h_expand, integral_add h_int_1 (h_int_K.const_mul (c ^ 2)),
      integral_add h_int_X (h_int_cross.const_mul c),
      integral_const_mul, integral_const_mul, h_div_ibp] at h_pos_int
    dsimp only [X₂, M₂, K₂]
    linarith
  have hdisc := quadratic_nonneg_discriminant X₂ (-3 * M₂) K₂ hK_nonneg h_quad
  linarith [show (-3 * M₂) ^ 2 = 9 * M₂ ^ 2 by ring]

/-- Théorème 2 (Interpolation de Gagliardo–Nirenberg 3D `H¹(ℝ³) ⊂ L²(ℝ³) ∩ H²(ℝ³)`) :
    Pour tout champ `u : ℝ³ → ℝ` de gradient `∇u` et laplacien `Δu : ℝ³ → ℝ` vérifiant
    la formule de Green `∫ 2 u Δu = -2 ∫ ‖∇u‖²`, on a :
      `K₂² ≤ M₂ * H₂` où `H₂ = ∫ (Δu)²`. -/
theorem gagliardo_nirenberg_3d_h1_h2_interpolation
    (u : Space3D → ℝ) (grad_u : Space3D → Space3D) (lap_u : Space3D → ℝ)
    (h_int_M : Integrable (fun x : Space3D => (u x) ^ 2))
    (h_int_H : Integrable (fun x : Space3D => (lap_u x) ^ 2))
    (h_int_cross : Integrable (fun x : Space3D => 2 * u x * lap_u x))
    (h_green : (∫ x : Space3D, 2 * u x * lap_u x) =
      -2 * (∫ x : Space3D, normSq3D (grad_u x))) :
    (∫ x : Space3D, normSq3D (grad_u x)) ^ 2 ≤
      (∫ x : Space3D, (u x) ^ 2) * (∫ x : Space3D, (lap_u x) ^ 2) := by
  set M₂ := ∫ x : Space3D, (u x) ^ 2
  set K₂ := ∫ x : Space3D, normSq3D (grad_u x)
  set H₂ := ∫ x : Space3D, (lap_u x) ^ 2
  have hH_nonneg : 0 ≤ H₂ := integral_nonneg (fun x => sq_nonneg (lap_u x))
  have h_quad : ∀ lam : ℝ, 0 ≤ M₂ + (-2 * K₂) * lam + H₂ * lam ^ 2 := by
    intro lam
    have h_pos_int : 0 ≤ ∫ x : Space3D, (u x + lam * lap_u x) ^ 2 :=
      integral_nonneg (fun x => sq_nonneg _)
    have h_expand : (fun x : Space3D => (u x + lam * lap_u x) ^ 2) =
        (fun x : Space3D => (u x) ^ 2 + lam * (2 * u x * lap_u x) + lam ^ 2 * (lap_u x) ^ 2) := by
      ext x; ring
    have h_int_1 : Integrable (fun x : Space3D => (u x) ^ 2 + lam * (2 * u x * lap_u x)) :=
      h_int_M.add (h_int_cross.const_mul lam)
    rw [h_expand, integral_add h_int_1 (h_int_H.const_mul (lam ^ 2)),
      integral_add h_int_M (h_int_cross.const_mul lam),
      integral_const_mul, integral_const_mul, h_green] at h_pos_int
    dsimp only [M₂, K₂, H₂]
    linarith
  have hdisc := quadratic_nonneg_discriminant M₂ (-2 * K₂) H₂ hH_nonneg h_quad
  linarith [show (-2 * K₂) ^ 2 = 4 * K₂ ^ 2 by ring]

/-- Théorème 3 (Barrière universelle de courbure biharmonique 3D : `81 / (16 * R⁴) ≤ ∫ (Δu)²`) :
    En dimension `d = 3`, pour tout état normalisé (`M₂ = 1`) de rayon quadratique moyen
    `R > 0` (`X₂ = R²`), la combinaison de Heisenberg 3D (`9 ≤ 4 R² K₂`) et de
    Gagliardo–Nirenberg 3D (`K₂² ≤ H₂`) entraîne :
      `81 / (16 * R⁴) ≤ H₂ = ∫ x : ℝ³, (Δu x)²`. -/
theorem universal_3d_h2_curvature_lower_bound
    (u : Space3D → ℝ) (grad_u : Space3D → Space3D) (lap_u : Space3D → ℝ)
    (R : ℝ) (hR : 0 < R)
    (h_mass_one : (∫ x : Space3D, (u x) ^ 2) = 1)
    (h_scale_def : (∫ x : Space3D, normSq3D x * (u x) ^ 2) = R ^ 2)
    (h_int_M : Integrable (fun x : Space3D => (u x) ^ 2))
    (h_int_X : Integrable (fun x : Space3D => normSq3D x * (u x) ^ 2))
    (h_int_K : Integrable (fun x : Space3D => normSq3D (grad_u x)))
    (h_int_H : Integrable (fun x : Space3D => (lap_u x) ^ 2))
    (h_int_cross1 : Integrable (fun x : Space3D => 2 * u x * dot3D x (grad_u x)))
    (h_int_cross2 : Integrable (fun x : Space3D => 2 * u x * lap_u x))
    (h_div_ibp : (∫ x : Space3D, 2 * u x * dot3D x (grad_u x)) =
      -3 * (∫ x : Space3D, (u x) ^ 2))
    (h_green : (∫ x : Space3D, 2 * u x * lap_u x) =
      -2 * (∫ x : Space3D, normSq3D (grad_u x))) :
    (81 / 16 : ℝ) / R ^ 4 ≤ ∫ x : Space3D, (lap_u x) ^ 2 := by
  have h_heis := heisenberg_uncertainty_3d_from_div u grad_u h_int_X h_int_K h_int_cross1 h_div_ibp
  have h_gn := gagliardo_nirenberg_3d_h1_h2_interpolation u grad_u lap_u h_int_M h_int_H h_int_cross2 h_green
  rw [h_mass_one, h_scale_def] at h_heis
  rw [h_mass_one] at h_gn
  set K₂ := ∫ x : Space3D, normSq3D (grad_u x)
  set H₂ := ∫ x : Space3D, (lap_u x) ^ 2
  have hK_nonneg : 0 ≤ K₂ := integral_nonneg (fun x => normSq3D_nonneg (grad_u x))
  have hH_nonneg : 0 ≤ H₂ := integral_nonneg (fun x => sq_nonneg (lap_u x))
  have hR2_pos : 0 < R ^ 2 := by positivity
  -- De 9 ≤ 4 R² K₂ on élève au carré : 81 ≤ 16 R⁴ K₂² ≤ 16 R⁴ H₂
  have h1 : 81 ≤ 16 * R ^ 4 * K₂ ^ 2 := by
    have hsq : (9 : ℝ) ^ 2 ≤ (4 * R ^ 2 * K₂) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    nlinarith [show (4 * R ^ 2 * K₂) ^ 2 = 16 * R ^ 4 * K₂ ^ 2 by ring]
  have h2 : 16 * R ^ 4 * K₂ ^ 2 ≤ 16 * R ^ 4 * H₂ :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Potentiel effectif 3D issu de la compétition `R²` vs `R⁻⁴` :
    `V_3D(R) = (1/2) α w² R² + (81 * β * ε) / (32 * R⁴)`. -/
noncomputable def effectiveScalePotential3D (α β ε w R : ℝ) : ℝ :=
  (1 / 2 : ℝ) * α * w ^ 2 * R ^ 2 + (81 * β * ε) / (32 * R ^ 4)

/-- Rayon d'équilibre 3D exact `R_{s,3D} = (81 * β * ε / (16 * α * w²))^(1/6)` -/
noncomputable def equilibriumScaleRadius3D (α β ε w : ℝ) : ℝ :=
  ((81 * β * ε) / (8 * α * w ^ 2)) ^ ((1 / 6 : ℝ))

theorem equilibrium_scale_radius_3d_stationarity
    (α β ε w : ℝ) (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) (hw : 1 ≤ w) :
    let Rs := equilibriumScaleRadius3D α β ε w
    0 < Rs ∧
    α * w ^ 2 * Rs - (81 * β * ε) / (8 * Rs ^ 5) = 0 := by
  dsimp only
  set Rs := equilibriumScaleRadius3D α β ε w
  have hw_pos : 0 < w := by linarith
  have hbase_pos : 0 < (81 * β * ε) / (8 * α * w ^ 2) := by positivity
  have hRs_pos : 0 < Rs := Real.rpow_pos_of_pos hbase_pos _
  refine ⟨hRs_pos, ?_⟩
  have hRs6 : Rs ^ 6 = (81 * β * ε) / (8 * α * w ^ 2) := by
    calc Rs ^ 6 = (Rs ^ (6 : ℝ)) := by norm_cast
      _ = (((81 * β * ε) / (8 * α * w ^ 2)) ^ ((1 / 6 : ℝ))) ^ (6 : ℝ) := rfl
      _ = ((81 * β * ε) / (8 * α * w ^ 2)) ^ ((1 / 6 : ℝ) * (6 : ℝ)) :=
          (Real.rpow_mul hbase_pos.le (1 / 6 : ℝ) (6 : ℝ)).symm
      _ = ((81 * β * ε) / (8 * α * w ^ 2)) ^ (1 : ℝ) := by norm_num
      _ = (81 * β * ε) / (8 * α * w ^ 2) := Real.rpow_one _
  have hRs5_ne : 8 * Rs ^ 5 ≠ 0 := by positivity
  rw [sub_eq_zero, eq_div_iff hRs5_ne]
  have h_pow6 : α * w ^ 2 * Rs * (8 * Rs ^ 5) = 8 * α * w ^ 2 * Rs ^ 6 := by ring
  rw [h_pow6, hRs6]
  have hden_ne : 8 * α * w ^ 2 ≠ 0 := by positivity
  field_simp [hden_ne]

/-- Théorème 4B (Non-effondrement et confinement intrinsèques en dimension `d = 3`
    pour TOUTE solution générale `u(t) ∈ H²(ℝ³)` de l'EDP 079, sans ansatz de profil) :
      `((81 * β * ε) / (32 * E₀))^(1/4) ≤ R(t) ≤ (1 / w) * √((2 * E₀) / α)`. -/
theorem general_edp079_3d_h2_solution_prevents_collapse
    (α β ε w : ℝ) (u : ℝ → Space3D → ℝ) (grad_u : ℝ → Space3D → Space3D)
    (lap_u : ℝ → Space3D → ℝ) (R : ℝ → ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) (hw : 1 ≤ w)
    (hR_pos : ∀ t : ℝ, 0 < R t)
    (h_mass_one : ∀ t : ℝ, (∫ x : Space3D, (u t x) ^ 2) = 1)
    (h_scale_def : ∀ t : ℝ, (∫ x : Space3D, normSq3D x * (u t x) ^ 2) = (R t) ^ 2)
    (h_int_M : ∀ t : ℝ, Integrable (fun x : Space3D => (u t x) ^ 2))
    (h_int_X : ∀ t : ℝ, Integrable (fun x : Space3D => normSq3D x * (u t x) ^ 2))
    (h_int_K : ∀ t : ℝ, Integrable (fun x : Space3D => normSq3D (grad_u t x)))
    (h_int_H : ∀ t : ℝ, Integrable (fun x : Space3D => (lap_u t x) ^ 2))
    (h_int_cross1 : ∀ t : ℝ, Integrable (fun x : Space3D => 2 * u t x * dot3D x (grad_u t x)))
    (h_int_cross2 : ∀ t : ℝ, Integrable (fun x : Space3D => 2 * u t x * lap_u t x))
    (h_div_ibp : ∀ t : ℝ, (∫ x : Space3D, 2 * u t x * dot3D x (grad_u t x)) =
      -3 * (∫ x : Space3D, (u t x) ^ 2))
    (h_green : ∀ t : ℝ, (∫ x : Space3D, 2 * u t x * lap_u t x) =
      -2 * (∫ x : Space3D, normSq3D (grad_u t x)))
    (h_diss : Antitone (fun t : ℝ =>
      (1 / 2 : ℝ) * α * w ^ 2 * (∫ x : Space3D, normSq3D x * (u t x) ^ 2) +
      (1 / 2 : ℝ) * β * ε * (∫ x : Space3D, (lap_u t x) ^ 2))) :
    let E₀ := (1 / 2 : ℝ) * α * w ^ 2 * (∫ x : Space3D, normSq3D x * (u 0 x) ^ 2) +
              (1 / 2 : ℝ) * β * ε * (∫ x : Space3D, (lap_u 0 x) ^ 2)
    0 < E₀ ∧
    ∀ t : ℝ, 0 ≤ t →
      ((81 * β * ε) / (32 * E₀)) ^ ((1 / 4 : ℝ)) ≤ R t ∧
      R t ≤ (1 / w) * Real.sqrt ((2 * E₀) / α) := by
  dsimp only
  set I_EDP : ℝ → ℝ := fun t =>
    (1 / 2 : ℝ) * α * w ^ 2 * (∫ x : Space3D, normSq3D x * (u t x) ^ 2) +
    (1 / 2 : ℝ) * β * ε * (∫ x : Space3D, (lap_u t x) ^ 2)
  have h_dom : ∀ t : ℝ,
      (1 / 2 : ℝ) * α * w ^ 2 * (R t) ^ 2 +
      (1 / 2 : ℝ) * β * ε * ((81 / 16 : ℝ) / (R t) ^ 4) ≤ I_EDP t := by
    intro t
    have h_curv := universal_3d_h2_curvature_lower_bound (u t) (grad_u t) (lap_u t)
      (R t) (hR_pos t) (h_mass_one t) (h_scale_def t) (h_int_M t) (h_int_X t)
      (h_int_K t) (h_int_H t) (h_int_cross1 t) (h_int_cross2 t) (h_div_ibp t) (h_green t)
    dsimp only [I_EDP]
    rw [h_scale_def t]
    have h_biharm : (1 / 2 : ℝ) * β * ε * ((81 / 16 : ℝ) / (R t) ^ 4) ≤
        (1 / 2 : ℝ) * β * ε * (∫ x : Space3D, (lap_u t x) ^ 2) :=
      mul_le_mul_of_nonneg_left h_curv (by positivity)
    linarith
  have h_res := biharmonic_scaling_law_prevents_collapse_without_sobolev_axiom
    α β ε (81 / 16 : ℝ) w R I_EDP hα hβ hε (by norm_num) hw hR_pos h_diss h_dom
  have h_arith : (β * ε * (81 / 16 : ℝ)) / (2 * I_EDP 0) = (81 * β * ε) / (32 * I_EDP 0) := by ring_nf
  rw [h_arith] at h_res
  exact h_res

#print axioms heisenberg_uncertainty_3d_from_div
#print axioms gagliardo_nirenberg_3d_h1_h2_interpolation
#print axioms universal_3d_h2_curvature_lower_bound
#print axioms equilibrium_scale_radius_3d_stationarity
#print axioms general_edp079_3d_h2_solution_prevents_collapse

end MCDS.EDP079Spatial3DCoercivityP16

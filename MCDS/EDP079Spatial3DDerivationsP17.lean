import Mathlib.MeasureTheory.Constructions.Pi
import MCDS.EDP079Spatial3DCoercivityP16

namespace MCDS.EDP079Spatial3DDerivationsP17

open Real MeasureTheory Finset MCDS.EDP079IntrinsicCoercivityP14 MCDS.EDP079Spatial3DCoercivityP16

/-!
# Pilier XVII : Dérivation des Identités de Divergence (`h_div_ibp`) et de Green (`h_green`) sur `ℝ³`
Pour lever deux des trois hypothèses du Pilier XVI (`h_div_ibp` et `h_green`), nous réduisons
chaque coordonnée `i : Fin 3` de `Space3D := Fin 3 → ℝ` par Fubini (`volume_preserving_finSuccAbove`)
aux lemmes d'intégration par parties 1D du Pilier XIV :
1. `derive_3d_divergence_ibp` : déduit
     `∫ x : ℝ³, 2 * u(x) * ⟨x, ∇u(x)⟩ = -3 * ∫ x : ℝ³, u(x)²`
   de la dérivabilité partielle et de la décroissance `t ↦ t * u(insertNth i t y)² → 0` en `±∞`.
2. `derive_3d_green_ibp` : déduit
     `∫ x : ℝ³, 2 * u(x) * Δu(x) = -2 * ∫ x : ℝ³, ‖∇u(x)‖²`
   de la dérivabilité partielle seconde et de la décroissance `t ↦ u(insertNth i t y) * ∂ᵢu(insertNth i t y) → 0`.
3. `smooth_decaying_3d_dissipative_field_prevents_collapse` : théorème de confinement 3D où
   **seule** la loi de dissipation énergétique `h_diss` de l'EDP 079 demeure en hypothèse dynamique.
-/

/-- Lemme 1A (Identité d'intégration par parties le long de la `i`-ème coordonnée de `ℝ³`) :
    `∫ x : Space3D, 2 * x i * u x * ∂ᵢu x = - ∫ x : Space3D, (u x)²`. -/
theorem derive_3d_coord_heisenberg_ibp
    (i : Fin 3) (u du_i : Space3D → ℝ)
    (h_deriv_i : ∀ (y : Fin 2 → ℝ) (t : ℝ),
      HasDerivAt (fun s : ℝ => u (Fin.insertNth i s y)) (du_i (Fin.insertNth i t y)) t)
    (h_int_M : Integrable (fun x : Space3D => (u x) ^ 2))
    (h_int_cross_i : Integrable (fun x : Space3D => 2 * x i * u x * du_i x))
    (h_decay_top : ∀ y : Fin 2 → ℝ,
      Filter.Tendsto (fun t : ℝ => t * (u (Fin.insertNth i t y)) ^ 2) Filter.atTop (nhds 0))
    (h_decay_bot : ∀ y : Fin 2 → ℝ,
      Filter.Tendsto (fun t : ℝ => t * (u (Fin.insertNth i t y)) ^ 2) Filter.atBot (nhds 0)) :
    (∫ x : Space3D, 2 * x i * u x * du_i x) = -(∫ x : Space3D, (u x) ^ 2) := by
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
  have h_eq1 : (∫ x : Space3D, 2 * x i * u x * du_i x) =
      ∫ p : ℝ × (Fin 2 → ℝ),
        2 * p.1 * u (Fin.insertNth i p.1 p.2) * du_i (Fin.insertNth i p.1 p.2) := by
    rw [← hmp.integral_comp']
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
  have h_eq2 : (∫ x : Space3D, (u x) ^ 2) =
      ∫ p : ℝ × (Fin 2 → ℝ), (u (Fin.insertNth i p.1 p.2)) ^ 2 := by
    rw [← hmp.integral_comp']
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
  have h_int_p1 : Integrable (fun p : ℝ × (Fin 2 → ℝ) =>
      2 * p.1 * u (Fin.insertNth i p.1 p.2) * du_i (Fin.insertNth i p.1 p.2)) := by
    have hcomp := (hmp.integrable_comp_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm.measurableEmbedding).mpr h_int_cross_i
    refine hcomp.congr (Filter.Eventually.of_forall fun p => ?_)
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
  have h_int_p2 : Integrable (fun p : ℝ × (Fin 2 → ℝ) => (u (Fin.insertNth i p.1 p.2)) ^ 2) := by
    have hcomp := (hmp.integrable_comp_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm.measurableEmbedding).mpr h_int_M
    refine hcomp.congr (Filter.Eventually.of_forall fun p => ?_)
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
  rw [h_eq1, h_eq2]
  have h_vol : (volume : Measure (ℝ × (Fin 2 → ℝ))) = volume.prod volume := rfl
  rw [h_vol, integral_prod _ h_int_p1, integral_integral_swap h_int_p1, integral_prod _ h_int_p2, integral_integral_swap (f := fun t y => (u (Fin.insertNth i t y)) ^ 2) h_int_p2, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [h_int_p1.prod_left_ae, h_int_p2.prod_left_ae] with y hy1 hy2
  exact derive_heisenberg_ibp_from_decay
    (fun t => u (Fin.insertNth i t y))
    (fun t => du_i (Fin.insertNth i t y))
    (h_deriv_i y) hy2 hy1 (h_decay_top y) (h_decay_bot y)

/-- Théorème 1 (Dérivation complète de l'identité de divergence 3D `h_div_ibp` sur `ℝ³`) :
    En sommant sur les 3 coordonnées `i ∈ {0, 1, 2}`, on obtient :
      `∫ x : ℝ³, 2 * u(x) * ⟨x, ∇u(x)⟩ = -3 * ∫ x : ℝ³, u(x)²`. -/
theorem derive_3d_divergence_ibp
    (u : Space3D → ℝ) (grad_u : Space3D → Space3D)
    (h_deriv : ∀ (i : Fin 3) (y : Fin 2 → ℝ) (t : ℝ),
      HasDerivAt (fun s : ℝ => u (Fin.insertNth i s y)) (grad_u (Fin.insertNth i t y) i) t)
    (h_int_M : Integrable (fun x : Space3D => (u x) ^ 2))
    (h_int_cross_i : ∀ i : Fin 3, Integrable (fun x : Space3D => 2 * x i * u x * grad_u x i))
    (h_decay_top : ∀ (i : Fin 3) (y : Fin 2 → ℝ),
      Filter.Tendsto (fun t : ℝ => t * (u (Fin.insertNth i t y)) ^ 2) Filter.atTop (nhds 0))
    (h_decay_bot : ∀ (i : Fin 3) (y : Fin 2 → ℝ),
      Filter.Tendsto (fun t : ℝ => t * (u (Fin.insertNth i t y)) ^ 2) Filter.atBot (nhds 0)) :
    (∫ x : Space3D, 2 * u x * dot3D x (grad_u x)) = -3 * (∫ x : Space3D, (u x) ^ 2) := by
  have h_each : ∀ i : Fin 3,
      (∫ x : Space3D, 2 * x i * u x * grad_u x i) = -(∫ x : Space3D, (u x) ^ 2) :=
    fun i => derive_3d_coord_heisenberg_ibp i u (fun x => grad_u x i)
      (h_deriv i) h_int_M (h_int_cross_i i) (h_decay_top i) (h_decay_bot i)
  rw [integral_congr_ae (g := fun x =>
      (2 * x 0 * u x * grad_u x 0 + 2 * x 1 * u x * grad_u x 1) + 2 * x 2 * u x * grad_u x 2)
    (Filter.Eventually.of_forall fun x => by unfold dot3D; rw [Fin.sum_univ_three]; ring)]
  rw [show (∫ x : Space3D, (2 * x 0 * u x * grad_u x 0 + 2 * x 1 * u x * grad_u x 1) + 2 * x 2 * u x * grad_u x 2) =
      ((∫ x : Space3D, 2 * x 0 * u x * grad_u x 0) + (∫ x : Space3D, 2 * x 1 * u x * grad_u x 1)) +
      (∫ x : Space3D, 2 * x 2 * u x * grad_u x 2) by
    simpa only [Pi.add_apply] using
      (integral_add ((h_int_cross_i 0).add (h_int_cross_i 1)) (h_int_cross_i 2)).trans
        (congrArg (· + ∫ x : Space3D, 2 * x 2 * u x * grad_u x 2)
          (integral_add (h_int_cross_i 0) (h_int_cross_i 1)))]
  rw [h_each 0, h_each 1, h_each 2]
  ring

theorem derive_3d_coord_green_ibp
    (i : Fin 3) (u du_i d2u_i : Space3D → ℝ)
    (h_deriv1 : ∀ (y : Fin 2 → ℝ) (t : ℝ),
      HasDerivAt (fun s : ℝ => u (Fin.insertNth i s y)) (du_i (Fin.insertNth i t y)) t)
    (h_deriv2 : ∀ (y : Fin 2 → ℝ) (t : ℝ),
      HasDerivAt (fun s : ℝ => du_i (Fin.insertNth i s y)) (d2u_i (Fin.insertNth i t y)) t)
    (h_int_Ki : Integrable (fun x : Space3D => (du_i x) ^ 2))
    (h_int_cross_i : Integrable (fun x : Space3D => 2 * u x * d2u_i x))
    (h_decay_top : ∀ y : Fin 2 → ℝ,
      Filter.Tendsto (fun t : ℝ => u (Fin.insertNth i t y) * du_i (Fin.insertNth i t y))
        Filter.atTop (nhds 0))
    (h_decay_bot : ∀ y : Fin 2 → ℝ,
      Filter.Tendsto (fun t : ℝ => u (Fin.insertNth i t y) * du_i (Fin.insertNth i t y))
        Filter.atBot (nhds 0)) :
    (∫ x : Space3D, 2 * u x * d2u_i x) = -2 * (∫ x : Space3D, (du_i x) ^ 2) := by
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
  have h_eq1 : (∫ x : Space3D, 2 * u x * d2u_i x) =
      ∫ p : ℝ × (Fin 2 → ℝ),
        2 * u (Fin.insertNth i p.1 p.2) * d2u_i (Fin.insertNth i p.1 p.2) := by
    rw [← hmp.integral_comp']
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
  have h_eq2 : (∫ x : Space3D, (du_i x) ^ 2) =
      ∫ p : ℝ × (Fin 2 → ℝ), (du_i (Fin.insertNth i p.1 p.2)) ^ 2 := by
    rw [← hmp.integral_comp']
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
  have h_int_p1 : Integrable (fun p : ℝ × (Fin 2 → ℝ) =>
      2 * u (Fin.insertNth i p.1 p.2) * d2u_i (Fin.insertNth i p.1 p.2)) := by
    have hcomp := (hmp.integrable_comp_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm.measurableEmbedding).mpr h_int_cross_i
    refine hcomp.congr (Filter.Eventually.of_forall fun p => ?_)
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
  have h_int_p2 : Integrable (fun p : ℝ × (Fin 2 → ℝ) => (du_i (Fin.insertNth i p.1 p.2)) ^ 2) := by
    have hcomp := (hmp.integrable_comp_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm.measurableEmbedding).mpr h_int_Ki
    refine hcomp.congr (Filter.Eventually.of_forall fun p => ?_)
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
  rw [h_eq1, h_eq2]
  have h_vol : (volume : Measure (ℝ × (Fin 2 → ℝ))) = volume.prod volume := rfl
  rw [h_vol, integral_prod _ h_int_p1, integral_integral_swap h_int_p1, integral_prod _ h_int_p2, integral_integral_swap (f := fun t y => (du_i (Fin.insertNth i t y)) ^ 2) h_int_p2, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [h_int_p1.prod_left_ae, h_int_p2.prod_left_ae] with y hy1 hy2
  exact derive_gagliardo_nirenberg_ibp_from_decay
    (fun t => u (Fin.insertNth i t y))
    (fun t => du_i (Fin.insertNth i t y))
    (fun t => d2u_i (Fin.insertNth i t y))
    (h_deriv1 y) (h_deriv2 y) hy2 hy1 (h_decay_top y) (h_decay_bot y)

/-- Théorème 2 (Dérivation complète de la formule de Green `h_green` sur `ℝ³`) :
    En sommant `Δu = ∑ i : Fin 3, ∂ᵢ²u` et `‖∇u‖² = ∑ i : Fin 3, (∂ᵢu)²`, on obtient :
      `∫ x : ℝ³, 2 * u(x) * Δu(x) = -2 * ∫ x : ℝ³, ‖∇u(x)‖²`. -/
theorem derive_3d_green_ibp
    (u : Space3D → ℝ) (grad_u hess_diag : Space3D → Space3D) (lap_u : Space3D → ℝ)
    (h_lap_def : ∀ x : Space3D, lap_u x = ∑ i : Fin 3, hess_diag x i)
    (h_deriv1 : ∀ (i : Fin 3) (y : Fin 2 → ℝ) (t : ℝ),
      HasDerivAt (fun s : ℝ => u (Fin.insertNth i s y)) (grad_u (Fin.insertNth i t y) i) t)
    (h_deriv2 : ∀ (i : Fin 3) (y : Fin 2 → ℝ) (t : ℝ),
      HasDerivAt (fun s : ℝ => grad_u (Fin.insertNth i s y) i) (hess_diag (Fin.insertNth i t y) i) t)
    (h_int_Ki : ∀ i : Fin 3, Integrable (fun x : Space3D => (grad_u x i) ^ 2))
    (h_int_cross_i : ∀ i : Fin 3, Integrable (fun x : Space3D => 2 * u x * hess_diag x i))
    (h_decay_top : ∀ (i : Fin 3) (y : Fin 2 → ℝ),
      Filter.Tendsto (fun t : ℝ => u (Fin.insertNth i t y) * grad_u (Fin.insertNth i t y) i)
        Filter.atTop (nhds 0))
    (h_decay_bot : ∀ (i : Fin 3) (y : Fin 2 → ℝ),
      Filter.Tendsto (fun t : ℝ => u (Fin.insertNth i t y) * grad_u (Fin.insertNth i t y) i)
        Filter.atBot (nhds 0)) :
    (∫ x : Space3D, 2 * u x * lap_u x) = -2 * (∫ x : Space3D, normSq3D (grad_u x)) := by
  have h_each : ∀ i : Fin 3,
      (∫ x : Space3D, 2 * u x * hess_diag x i) = -2 * (∫ x : Space3D, (grad_u x i) ^ 2) :=
    fun i => derive_3d_coord_green_ibp i u (fun x => grad_u x i) (fun x => hess_diag x i)
      (h_deriv1 i) (h_deriv2 i) (h_int_Ki i) (h_int_cross_i i) (h_decay_top i) (h_decay_bot i)
  have h_lhs : (∫ x : Space3D, 2 * u x * lap_u x) =
      (∫ x : Space3D, 2 * u x * hess_diag x 0) +
      (∫ x : Space3D, 2 * u x * hess_diag x 1) +
      (∫ x : Space3D, 2 * u x * hess_diag x 2) := by
    rw [integral_congr_ae (g := fun x =>
        (2 * u x * hess_diag x 0 + 2 * u x * hess_diag x 1) + 2 * u x * hess_diag x 2)
      (Filter.Eventually.of_forall fun x => by rw [h_lap_def x, Fin.sum_univ_three]; ring)]
    simpa only [Pi.add_apply] using
      (integral_add ((h_int_cross_i 0).add (h_int_cross_i 1)) (h_int_cross_i 2)).trans
        (congrArg (· + ∫ x : Space3D, 2 * u x * hess_diag x 2)
          (integral_add (h_int_cross_i 0) (h_int_cross_i 1)))
  have h_rhs : (∫ x : Space3D, normSq3D (grad_u x)) =
      (∫ x : Space3D, (grad_u x 0) ^ 2) +
      (∫ x : Space3D, (grad_u x 1) ^ 2) +
      (∫ x : Space3D, (grad_u x 2) ^ 2) := by
    rw [integral_congr_ae (g := fun x =>
        ((grad_u x 0) ^ 2 + (grad_u x 1) ^ 2) + (grad_u x 2) ^ 2)
      (Filter.Eventually.of_forall fun x => by simp only [normSq3D, Fin.sum_univ_three])]
    simpa only [Pi.add_apply] using
      (integral_add ((h_int_Ki 0).add (h_int_Ki 1)) (h_int_Ki 2)).trans
        (congrArg (· + ∫ x : Space3D, (grad_u x 2) ^ 2)
          (integral_add (h_int_Ki 0) (h_int_Ki 1)))
  rw [h_lhs, h_rhs, h_each 0, h_each 1, h_each 2]
  ring

/-- Théorème 3 : Confinement 3D sous la seule hypothèse dynamique de dissipation `h_diss`
    (les identités `h_div_ibp` et `h_green` étant déduites de la régularité partielle et
    de la décroissance à l'infini sur `ℝ³`). -/
theorem smooth_decaying_3d_dissipative_field_prevents_collapse
    (α β ε w : ℝ) (u : ℝ → Space3D → ℝ) (grad_u hess_diag : ℝ → Space3D → Space3D)
    (lap_u : ℝ → Space3D → ℝ) (R : ℝ → ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) (hw : 1 ≤ w)
    (hR_pos : ∀ t : ℝ, 0 < R t)
    (h_lap_def : ∀ (t : ℝ) (x : Space3D), lap_u t x = ∑ i : Fin 3, hess_diag t x i)
    (h_deriv1 : ∀ (t : ℝ) (i : Fin 3) (y : Fin 2 → ℝ) (s : ℝ),
      HasDerivAt (fun z : ℝ => u t (Fin.insertNth i z y)) (grad_u t (Fin.insertNth i s y) i) s)
    (h_deriv2 : ∀ (t : ℝ) (i : Fin 3) (y : Fin 2 → ℝ) (s : ℝ),
      HasDerivAt (fun z : ℝ => grad_u t (Fin.insertNth i z y) i)
        (hess_diag t (Fin.insertNth i s y) i) s)
    (h_mass_one : ∀ t : ℝ, (∫ x : Space3D, (u t x) ^ 2) = 1)
    (h_scale_def : ∀ t : ℝ, (∫ x : Space3D, normSq3D x * (u t x) ^ 2) = (R t) ^ 2)
    (h_int_M : ∀ t : ℝ, Integrable (fun x : Space3D => (u t x) ^ 2))
    (h_int_X : ∀ t : ℝ, Integrable (fun x : Space3D => normSq3D x * (u t x) ^ 2))
    (h_int_K : ∀ t : ℝ, Integrable (fun x : Space3D => normSq3D (grad_u t x)))
    (h_int_Ki : ∀ (t : ℝ) (i : Fin 3), Integrable (fun x : Space3D => (grad_u t x i) ^ 2))
    (h_int_H : ∀ t : ℝ, Integrable (fun x : Space3D => (lap_u t x) ^ 2))
    (h_int_cross1 : ∀ t : ℝ, Integrable (fun x : Space3D => 2 * u t x * dot3D x (grad_u t x)))
    (h_int_cross1_i : ∀ (t : ℝ) (i : Fin 3),
      Integrable (fun x : Space3D => 2 * x i * u t x * grad_u t x i))
    (h_int_cross2 : ∀ t : ℝ, Integrable (fun x : Space3D => 2 * u t x * lap_u t x))
    (h_int_cross2_i : ∀ (t : ℝ) (i : Fin 3),
      Integrable (fun x : Space3D => 2 * u t x * hess_diag t x i))
    (h_dec1_top : ∀ (t : ℝ) (i : Fin 3) (y : Fin 2 → ℝ),
      Filter.Tendsto (fun s : ℝ => s * (u t (Fin.insertNth i s y)) ^ 2) Filter.atTop (nhds 0))
    (h_dec1_bot : ∀ (t : ℝ) (i : Fin 3) (y : Fin 2 → ℝ),
      Filter.Tendsto (fun s : ℝ => s * (u t (Fin.insertNth i s y)) ^ 2) Filter.atBot (nhds 0))
    (h_dec2_top : ∀ (t : ℝ) (i : Fin 3) (y : Fin 2 → ℝ),
      Filter.Tendsto (fun s : ℝ => u t (Fin.insertNth i s y) * grad_u t (Fin.insertNth i s y) i)
        Filter.atTop (nhds 0))
    (h_dec2_bot : ∀ (t : ℝ) (i : Fin 3) (y : Fin 2 → ℝ),
      Filter.Tendsto (fun s : ℝ => u t (Fin.insertNth i s y) * grad_u t (Fin.insertNth i s y) i)
        Filter.atBot (nhds 0))
    (h_diss : Antitone (fun t : ℝ =>
      (1 / 2 : ℝ) * α * w ^ 2 * (∫ x : Space3D, normSq3D x * (u t x) ^ 2) +
      (1 / 2 : ℝ) * β * ε * (∫ x : Space3D, (lap_u t x) ^ 2))) :
    let E₀ := (1 / 2 : ℝ) * α * w ^ 2 * (∫ x : Space3D, normSq3D x * (u 0 x) ^ 2) +
              (1 / 2 : ℝ) * β * ε * (∫ x : Space3D, (lap_u 0 x) ^ 2)
    0 < E₀ ∧
    ∀ t : ℝ, 0 ≤ t →
      ((81 * β * ε) / (32 * E₀)) ^ ((1 / 4 : ℝ)) ≤ R t ∧
      R t ≤ (1 / w) * Real.sqrt ((2 * E₀) / α) := by
  exact general_edp079_3d_h2_solution_prevents_collapse α β ε w u grad_u lap_u R
    hα hβ hε hw hR_pos h_mass_one h_scale_def h_int_M h_int_X h_int_K h_int_H
    h_int_cross1 h_int_cross2
    (fun t => derive_3d_divergence_ibp (u t) (grad_u t) (h_deriv1 t)
      (h_int_M t) (h_int_cross1_i t) (h_dec1_top t) (h_dec1_bot t))
    (fun t => derive_3d_green_ibp (u t) (grad_u t) (hess_diag t) (lap_u t)
      (h_lap_def t) (h_deriv1 t) (h_deriv2 t) (h_int_Ki t) (h_int_cross2_i t)
      (h_dec2_top t) (h_dec2_bot t))
    h_diss

#print axioms derive_3d_coord_heisenberg_ibp
#print axioms derive_3d_divergence_ibp
#print axioms derive_3d_coord_green_ibp
#print axioms derive_3d_green_ibp
#print axioms smooth_decaying_3d_dissipative_field_prevents_collapse

end MCDS.EDP079Spatial3DDerivationsP17

import MCDS.FusionSynthesisDraft
import MCDS.EDP079Spatial3DDerivationsP17

namespace MCDS.QuantumTopologicalCutoffP18

open Real MCDS.FusionSynthesisDraft MCDS.EDP079Spatial3DCoercivityP16

/-!
# Pilier XVIII : Spectre Discret des Rayons 3D et Coupure Topologique Quantique (w ≤ 14)
En unifiant la dynamique virielle 3D du Pilier XVI (`V_3D(R) = (1/2) α w² R² + (81 β ε) / (32 R⁴)`)
avec la fenêtre de non-localité de Bell–CHSH du Pilier IX (`ν ∈ [√2 - 1, √2 + 1]`), nous prouvons :
1. **Identité virielle 3D exacte :** Au rayon d'équilibre `R_{s,3D}(w) = (81 β ε / (8 α w²))^(1/6)`,
   l'énergie topologique égale exactement le double de l'énergie biharmonique :
     `E_top(R_{s,3D}) = 2 * E_biharm(R_{s,3D})` (invariant viriel 3D `I*_{3D} = 1/2`).
2. **Loi d'échelle universelle sans paramètre libre :** Le rapport entre le rayon du mode `w ≥ 1`
   et le rayon fondamental `R₀ = R_{s,3D}(1)` élimine toutes les constantes physiques `(α, β, ε)` :
     `ν(w) = R_{s,3D}(w) / R_{s,3D}(1) = w^(-1/3)`.
3. **Saturation de Tsirelson et coupure entière `w ≤ 14` :**
   - L'état fondamental `w = 1` sature exactement la borne de Tsirelson (`S = 2√2`),
   - La violation de Bell (`2 ≤ S_EDP079(ν(w))`) équivaut exactement à `1 ≤ w ≤ 14` pour `w : ℕ`.
-/

/-- Énergie topologique 3D `(1/2) α w² R²` -/
noncomputable def topologicalEnergy3D (α w R : ℝ) : ℝ :=
  (1 / 2 : ℝ) * α * w ^ 2 * R ^ 2

/-- Énergie dispersive biharmonique 3D `(81 β ε) / (32 R⁴)` issue de la barrière `d⁴/16 = 81/16` -/
noncomputable def biharmonicEnergy3D (β ε R : ℝ) : ℝ :=
  (81 * β * ε) / (32 * R ^ 4)

/-- Théorème 1 (Identité virielle 3D exacte au rayon d'équilibre `R_{s,3D}`) :
    À l'équilibre stationnaire `R_{s,3D} = (81 β ε / (8 α w²))^(1/6)`, on a :
      1. `E_top(R_{s,3D}) = 2 * E_biharm(R_{s,3D})`,
      2. `V_3D(R_{s,3D}) = (3 / 2) * E_top(R_{s,3D}) = (3 / 4) * α * w² * R_{s,3D}²`. -/
theorem virial_3d_equilibrium_exact_ratio
    (α β ε w : ℝ) (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) (hw : 1 ≤ w) :
    let Rs := equilibriumScaleRadius3D α β ε w
    topologicalEnergy3D α w Rs = 2 * biharmonicEnergy3D β ε Rs ∧
    effectiveScalePotential3D α β ε w Rs = (3 / 4 : ℝ) * α * w ^ 2 * Rs ^ 2 := by
  dsimp only
  set Rs := equilibriumScaleRadius3D α β ε w
  have h_stat := equilibrium_scale_radius_3d_stationarity α β ε w hα hβ hε hw
  have hRs_pos : 0 < Rs := h_stat.1
  have h_eq : α * w ^ 2 * Rs = (81 * β * ε) / (8 * Rs ^ 5) := sub_eq_zero.mp h_stat.2
  have h_rel : α * w ^ 2 * Rs ^ 2 = (81 * β * ε) / (8 * Rs ^ 4) := by
    have hmul : α * w ^ 2 * Rs * Rs = ((81 * β * ε) / (8 * Rs ^ 5)) * Rs :=
      congrArg (· * Rs) h_eq
    have hRs_ne : Rs ≠ 0 := hRs_pos.ne'
    calc α * w ^ 2 * Rs ^ 2 = α * w ^ 2 * Rs * Rs := by ring
      _ = ((81 * β * ε) / (8 * Rs ^ 5)) * Rs := hmul
      _ = (81 * β * ε) / (8 * Rs ^ 4) := by field_simp [hRs_ne]
  have h_vir : topologicalEnergy3D α w Rs = 2 * biharmonicEnergy3D β ε Rs := by
    unfold topologicalEnergy3D biharmonicEnergy3D
    calc (1 / 2 : ℝ) * α * w ^ 2 * Rs ^ 2
        = (1 / 2 : ℝ) * (α * w ^ 2 * Rs ^ 2) := by ring
      _ = (1 / 2 : ℝ) * ((81 * β * ε) / (8 * Rs ^ 4)) := by rw [h_rel]
      _ = 2 * ((81 * β * ε) / (32 * Rs ^ 4)) := by ring
  refine ⟨h_vir, ?_⟩
  have h_pot_decomp : effectiveScalePotential3D α β ε w Rs =
      topologicalEnergy3D α w Rs + biharmonicEnergy3D β ε Rs := by
    unfold effectiveScalePotential3D topologicalEnergy3D biharmonicEnergy3D
    ring
  rw [h_pot_decomp, h_vir]
  unfold biharmonicEnergy3D
  calc 2 * ((81 * β * ε) / (32 * Rs ^ 4)) + (81 * β * ε) / (32 * Rs ^ 4)
      = (3 / 4 : ℝ) * ((81 * β * ε) / (8 * Rs ^ 4)) := by ring
    _ = (3 / 4 : ℝ) * (α * w ^ 2 * Rs ^ 2) := by rw [← h_rel]
    _ = (3 / 4 : ℝ) * α * w ^ 2 * Rs ^ 2 := by ring

/-- Théorème 2 (Loi d'échelle universelle sans paramètre libre : `R_{s,3D}(w) / R_{s,3D}(1) = w^(-1/3)`) :
    Le rapport entre le rayon d'équilibre d'un soliton d'enroulement `w ≥ 1` et le rayon
    fondamental `R₀ = R_{s,3D}(1)` élimine totalement `α, β, ε` et vaut exactement `w^(-1/3)`. -/
theorem equilibrium_radius_3d_universal_scaling
    (α β ε w : ℝ) (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) (hw : 1 ≤ w) :
    equilibriumScaleRadius3D α β ε w / equilibriumScaleRadius3D α β ε 1 =
      w ^ (-(1 / 3 : ℝ)) := by
  unfold equilibriumScaleRadius3D
  have hw_pos : 0 < w := by linarith
  have hC_pos : 0 < (81 * β * ε) / (8 * α) := by positivity
  have h_base_w : (81 * β * ε) / (8 * α * w ^ 2) =
      ((81 * β * ε) / (8 * α)) * (w ^ (-2 : ℝ)) := by
    have hw2_ne : w ^ 2 ≠ 0 := by positivity
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hw_pos.le, Real.rpow_natCast]
    field_simp [hw2_ne]
  have h_base_1 : (81 * β * ε) / (8 * α * (1 : ℝ) ^ 2) = (81 * β * ε) / (8 * α) := by
    norm_num
  rw [h_base_w, h_base_1, Real.mul_rpow hC_pos.le (Real.rpow_nonneg hw_pos.le _)]
  have hR0_ne : ((81 * β * ε) / (8 * α)) ^ ((1 / 6 : ℝ)) ≠ 0 :=
    (Real.rpow_pos_of_pos hC_pos _).ne'
  rw [mul_div_cancel_left₀ _ hR0_ne, ← Real.rpow_mul hw_pos.le]
  norm_num

/-- Lemme 3A (Encadrement arithmétique exact de `(√2 + 1)³ = 7 + 5√2` entre `14` et `15`) -/
lemma sqrt2_add_one_cubed_bounds :
    (14 : ℝ) < (Real.sqrt 2 + 1) ^ 3 ∧ (Real.sqrt 2 + 1) ^ 3 < (15 : ℝ) := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h_expand : (Real.sqrt 2 + 1) ^ 3 = 7 + 5 * Real.sqrt 2 := by
    calc (Real.sqrt 2 + 1) ^ 3
        = Real.sqrt 2 ^ 2 * Real.sqrt 2 + 3 * Real.sqrt 2 ^ 2 + 3 * Real.sqrt 2 + 1 := by ring
      _ = 2 * Real.sqrt 2 + 3 * 2 + 3 * Real.sqrt 2 + 1 := by rw [hsq2]
      _ = 7 + 5 * Real.sqrt 2 := by ring
  rw [h_expand]
  constructor
  · have h49_50 : (7 : ℝ) ^ 2 < (5 * Real.sqrt 2) ^ 2 := by
      calc (7 : ℝ) ^ 2 = 49 := by norm_num
        _ < 50 := by norm_num
        _ = 25 * 2 := by norm_num
        _ = 25 * Real.sqrt 2 ^ 2 := by rw [hsq2]
        _ = (5 * Real.sqrt 2) ^ 2 := by ring
    have h7 : (7 : ℝ) < 5 * Real.sqrt 2 := by nlinarith
    linarith
  · have h50_64 : (5 * Real.sqrt 2) ^ 2 < (8 : ℝ) ^ 2 := by
      calc (5 * Real.sqrt 2) ^ 2 = 25 * Real.sqrt 2 ^ 2 := by ring
        _ = 25 * 2 := by rw [hsq2]
        _ = 50 := by norm_num
        _ < 64 := by norm_num
        _ = (8 : ℝ) ^ 2 := by norm_num
    have h8 : 5 * Real.sqrt 2 < (8 : ℝ) := by nlinarith
    linarith

/-- Lemme 3B (Équivalence entre `√2 - 1 ≤ w^(-1/3) ≤ √2 + 1` et `1 ≤ w ≤ 14` pour `w : ℕ`) -/
lemma nat_winding_in_bell_window_iff (w : ℕ) (hw : 1 ≤ w) :
    (Real.sqrt 2 - 1 ≤ (w : ℝ) ^ (-(1 / 3 : ℝ)) ∧
     (w : ℝ) ^ (-(1 / 3 : ℝ)) ≤ Real.sqrt 2 + 1) ↔
    w ≤ 14 := by
  have hw_ge1 : (1 : ℝ) ≤ (w : ℝ) := Nat.one_le_cast.mpr hw
  have hw_pos : (0 : ℝ) < (w : ℝ) := by linarith
  have h_ub_auto : (w : ℝ) ^ (-(1 / 3 : ℝ)) ≤ Real.sqrt 2 + 1 := by
    have h_le1 : (w : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hw_ge1 (by norm_num)
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h_inv_rel : Real.sqrt 2 - 1 = (Real.sqrt 2 + 1)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    nlinarith
  have h_phi_pos : 0 < Real.sqrt 2 + 1 := by positivity
  have h_cube_equiv :
      Real.sqrt 2 - 1 ≤ (w : ℝ) ^ (-(1 / 3 : ℝ)) ↔ (w : ℝ) ≤ (Real.sqrt 2 + 1) ^ 3 := by
    rw [h_inv_rel, Real.rpow_neg hw_pos.le (1 / 3 : ℝ),
      inv_le_inv₀ h_phi_pos (Real.rpow_pos_of_pos hw_pos _)]
    constructor
    · intro hle
      have h3 := pow_le_pow_left₀ (Real.rpow_nonneg hw_pos.le _) hle 3
      have hw_pow : ((w : ℝ) ^ ((1 / 3 : ℝ))) ^ 3 = (w : ℝ) := by
        calc ((w : ℝ) ^ ((1 / 3 : ℝ))) ^ 3
            = ((w : ℝ) ^ ((1 / 3 : ℝ))) ^ (3 : ℝ) := by norm_cast
          _ = (w : ℝ) ^ ((1 / 3 : ℝ) * 3) := (Real.rpow_mul hw_pos.le _ _).symm
          _ = (w : ℝ) ^ (1 : ℝ) := by norm_num
          _ = (w : ℝ) := Real.rpow_one _
      rwa [hw_pow] at h3
    · intro hw_le
      have hr := Real.rpow_le_rpow hw_pos.le hw_le (by norm_num : (0 : ℝ) ≤ 1 / 3)
      have h_rhs : ((Real.sqrt 2 + 1) ^ 3) ^ ((1 / 3 : ℝ)) = Real.sqrt 2 + 1 := by
        calc ((Real.sqrt 2 + 1) ^ 3) ^ ((1 / 3 : ℝ))
            = ((Real.sqrt 2 + 1) ^ (3 : ℝ)) ^ ((1 / 3 : ℝ)) := by norm_cast
          _ = (Real.sqrt 2 + 1) ^ ((3 : ℝ) * (1 / 3 : ℝ)) :=
              (Real.rpow_mul h_phi_pos.le _ _).symm
          _ = (Real.sqrt 2 + 1) ^ (1 : ℝ) := by norm_num
          _ = Real.sqrt 2 + 1 := Real.rpow_one _
      rwa [h_rhs] at hr
  have h_bounds := sqrt2_add_one_cubed_bounds
  rw [h_cube_equiv]
  constructor
  · intro hw_le
    by_contra h_gt
    have h15_nat : 15 ≤ w := by omega
    have h15_real : (15 : ℝ) ≤ (w : ℝ) := Nat.cast_le.mpr h15_nat
    linarith [h_bounds.2]
  · intro hw14
    have h14_real : (w : ℝ) ≤ (14 : ℝ) := Nat.cast_le.mpr hw14
    exact ⟨le_trans h14_real h_bounds.1.le, h_ub_auto⟩

/-- Théorème 3 (Théorème maître du Pilier XVIII : Saturation de Tsirelson au fondamental
    et coupure entière `1 ≤ w ≤ 14` de la non-localité quantique 3D) :
    Pour tout soliton 3D d'enroulement topologique entier `w ≥ 1` dont le rapport d'échelle
    est fixé par la dynamique virielle `ν(w) = R_{s,3D}(w) / R_{s,3D}(1)` :
      1. **État fondamental (`w = 1`) :** Sature exactement la borne de Tsirelson
         `S_EDP079(ν(1)) = 2√2`,
      2. **Spectre quantique fini :** La violation des inégalités de Bell (`2 ≤ S_EDP079(ν(w))`)
         a lieu **si et seulement si** `1 ≤ w ≤ 14` (exactement 14 modes non-locaux stables). -/
theorem quantum_topological_cutoff_3d_fourteen_modes
    (α β ε : ℝ) (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) :
    let ν_scale : ℕ → ℝ := fun w =>
      equilibriumScaleRadius3D α β ε (w : ℝ) / equilibriumScaleRadius3D α β ε 1
    edp079AspectCHSH (ν_scale 1) = 2 * Real.sqrt 2 ∧
    ∀ w : ℕ, 1 ≤ w →
      (2 ≤ edp079AspectCHSH (ν_scale w) ↔ 1 ≤ w ∧ w ≤ 14) := by
  intro ν_scale
  have h_ν1 : ν_scale 1 = 1 := by
    dsimp only [ν_scale]
    have h1 := equilibrium_radius_3d_universal_scaling α β ε 1 hα hβ hε le_rfl
    simpa using h1
  refine ⟨?_, ?_⟩
  · rw [h_ν1]
    exact (edp079_unique_max_caps_at_tsirelson zero_lt_one).2.2.mpr rfl
  · intro w hw
    have hw_real : (1 : ℝ) ≤ (w : ℝ) := Nat.one_le_cast.mpr hw
    have h_scale_w : ν_scale w = (w : ℝ) ^ (-(1 / 3 : ℝ)) :=
      equilibrium_radius_3d_universal_scaling α β ε (w : ℝ) hα hβ hε hw_real
    rw [edp079_window_violates_bell_iff, h_scale_w, nat_winding_in_bell_window_iff w hw]
    exact ⟨fun h14 => ⟨hw, h14⟩, fun h => h.2⟩


#print axioms virial_3d_equilibrium_exact_ratio
#print axioms equilibrium_radius_3d_universal_scaling
#print axioms quantum_topological_cutoff_3d_fourteen_modes

/-- Théorème 4 (Loi d'échelle universelle de l'énergie 3D et seuil énergétique quantique) :
    Le rapport d'énergie d'équilibre entre le mode `w ≥ 1` et l'état fondamental `w = 1`
    élimine tous les paramètres physiques et vaut exactement `w^(4/3)`.
    Tout état non-local (`2 ≤ S_EDP079(ν(w))`) vérifie ainsi `E(w) / E(1) ≤ 14^(4/3) < 34`. -/
theorem equilibrium_energy_3d_universal_spectrum_and_bound
    (α β ε : ℝ) (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) :
    let E_eq : ℕ → ℝ := fun w =>
      effectiveScalePotential3D α β ε (w : ℝ) (equilibriumScaleRadius3D α β ε (w : ℝ))
    let ν_scale : ℕ → ℝ := fun w =>
      equilibriumScaleRadius3D α β ε (w : ℝ) / equilibriumScaleRadius3D α β ε 1
    (∀ w : ℕ, 1 ≤ w → E_eq w / E_eq 1 = (w : ℝ) ^ ((4 / 3 : ℝ))) ∧
    (∀ w : ℕ, 1 ≤ w → 2 ≤ edp079AspectCHSH (ν_scale w) →
      E_eq w / E_eq 1 ≤ (14 : ℝ) ^ ((4 / 3 : ℝ)) ∧ E_eq w / E_eq 1 < 34) := by
  intro E_eq ν_scale
  have hE1_eq := (virial_3d_equilibrium_exact_ratio α β ε 1 hα hβ hε le_rfl).2
  have hR1_pos := (equilibrium_scale_radius_3d_stationarity α β ε 1 hα hβ hε le_rfl).1
  have hE1_val : E_eq 1 = (3 / 4 : ℝ) * α * (equilibriumScaleRadius3D α β ε 1) ^ 2 := by
    dsimp only [E_eq]
    norm_num
    rw [hE1_eq]
    ring
  have h_spec : ∀ w : ℕ, 1 ≤ w → E_eq w / E_eq 1 = (w : ℝ) ^ ((4 / 3 : ℝ)) := by
    intro w hw
    have hw_real : (1 : ℝ) ≤ (w : ℝ) := Nat.one_le_cast.mpr hw
    have hw_pos : (0 : ℝ) < (w : ℝ) := by linarith
    have hEw_eq := (virial_3d_equilibrium_exact_ratio α β ε (w : ℝ) hα hβ hε hw_real).2
    have h_scale := equilibrium_radius_3d_universal_scaling α β ε (w : ℝ) hα hβ hε hw_real
    have hR1_ne : equilibriumScaleRadius3D α β ε 1 ≠ 0 := hR1_pos.ne'
    have hRw_expr : equilibriumScaleRadius3D α β ε (w : ℝ) =
        equilibriumScaleRadius3D α β ε 1 * (w : ℝ) ^ (-(1 / 3 : ℝ)) := by
      rw [← h_scale, mul_div_cancel₀ _ hR1_ne]
    rw [hE1_val]
    dsimp only [E_eq]
    rw [hEw_eq, hRw_expr]
    have h_ratio : ((3 / 4 : ℝ) * α * (w : ℝ) ^ 2 *
          (equilibriumScaleRadius3D α β ε 1 * (w : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2) /
        ((3 / 4 : ℝ) * α * (equilibriumScaleRadius3D α β ε 1) ^ 2) =
        (w : ℝ) ^ 2 * ((w : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 := by
      field_simp [hα.ne', hR1_ne]
    rw [h_ratio]
    calc (w : ℝ) ^ 2 * ((w : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2
        = (w : ℝ) ^ (2 : ℝ) * ((w : ℝ) ^ (-(1 / 3 : ℝ))) ^ (2 : ℝ) := by norm_cast
      _ = (w : ℝ) ^ (2 : ℝ) * (w : ℝ) ^ ((-(1 / 3 : ℝ)) * (2 : ℝ)) := by
          rw [← Real.rpow_mul hw_pos.le]
      _ = (w : ℝ) ^ ((2 : ℝ) + (-(1 / 3 : ℝ)) * (2 : ℝ)) :=
          (Real.rpow_add hw_pos _ _).symm
      _ = (w : ℝ) ^ ((4 / 3 : ℝ)) := by norm_num
  refine ⟨h_spec, fun w hw hbell => ?_⟩
  have h14 : w ≤ 14 :=
    ((quantum_topological_cutoff_3d_fourteen_modes α β ε hα hβ hε).2 w hw).mp hbell |>.2
  have h14_real : (w : ℝ) ≤ (14 : ℝ) := Nat.cast_le.mpr h14
  rw [h_spec w hw]
  refine ⟨Real.rpow_le_rpow (by positivity) h14_real (by norm_num), ?_⟩
  have h_pow3 : ((14 : ℝ) ^ ((4 / 3 : ℝ))) ^ (3 : ℝ) < (34 : ℝ) ^ (3 : ℝ) := by
    rw [← Real.rpow_mul (by norm_num)]
    norm_num
  have h_le14 : (w : ℝ) ^ ((4 / 3 : ℝ)) ≤ (14 : ℝ) ^ ((4 / 3 : ℝ)) :=
    Real.rpow_le_rpow (by positivity) h14_real (by norm_num)
  have h_lt34 : (14 : ℝ) ^ ((4 / 3 : ℝ)) < 34 := by
    by_contra h_ge
    push Not at h_ge
    have h_mono := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 34) h_ge (by norm_num : (0 : ℝ) ≤ 3)
    linarith
  linarith

#print axioms equilibrium_energy_3d_universal_spectrum_and_bound

end MCDS.QuantumTopologicalCutoffP18

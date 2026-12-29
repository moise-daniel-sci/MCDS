import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import MCDS.SpatialHopfionField3D

namespace MCDS.HopfDegreeFactorization

open Real MCDS.SpinorialEDP079Unification MCDS.SpatialHopfionField3D

/-- Projection stéréographique inverse `σ_R : ℝ³ → S³ \ {(-1, 0)}` de rayon `R > 0` -/
noncomputable def stereoInv3D (R x₁ x₂ x₃ : ℝ) : WeylSpinor :=
  let D := R ^ 2 + normSqR3 x₁ x₂ x₃
  { x₁ := (R ^ 2 - normSqR3 x₁ x₂ x₃) / D
    y₁ := (2 * R * x₃) / D
    x₂ := (2 * R * x₁) / D
    y₂ := (2 * R * x₂) / D }

/-- Projection stéréographique directe (réciproque) `σ_R⁻¹ : S³ \ {(-1, 0)} → ℝ³` -/
noncomputable def stereoFwd3D (R : ℝ) (Z : WeylSpinor) : ℝ × ℝ × ℝ :=
  let denom := 1 + Z.x₁
  (R * Z.x₂ / denom, R * Z.y₂ / denom, R * Z.y₁ / denom)

/-- Théorème 1A (Sphéricité et évitement du pôle d'infini `(-1, 0)`) -/
theorem stereoInv3D_on_S3_and_ne_inf (R x₁ x₂ x₃ : ℝ) (hR : 0 < R) :
    (stereoInv3D R x₁ x₂ x₃).normSq = 1 ∧ 0 < 1 + (stereoInv3D R x₁ x₂ x₃).x₁ := by
  dsimp only [stereoInv3D, WeylSpinor.normSq, normSqR3]
  have hD_pos : 0 < R ^ 2 + (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) := by positivity
  have hD_ne : R ^ 2 + (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) ≠ 0 := hD_pos.ne'
  refine ⟨?_, ?_⟩
  · field_simp [hD_ne]
    ring
  · have h_eq : 1 + (R ^ 2 - (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2)) / (R ^ 2 + (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2)) =
        (2 * R ^ 2) / (R ^ 2 + (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2)) := by
      field_simp [hD_ne]
      ring
    rw [h_eq]
    positivity

/-- Théorème 1B (Inversion exacte de la projection stéréographique sur `ℝ³` et `S³ \ {(-1, 0)}`) -/
theorem stereoInv3D_bijection_identities (R : ℝ) (hR : 0 < R) :
    (∀ x₁ x₂ x₃ : ℝ, stereoFwd3D R (stereoInv3D R x₁ x₂ x₃) = (x₁, x₂, x₃)) ∧
    (∀ Z : WeylSpinor, Z.normSq = 1 → 1 + Z.x₁ ≠ 0 →
      let p := stereoFwd3D R Z
      stereoInv3D R p.1 p.2.1 p.2.2 = Z) := by
  refine ⟨?_, ?_⟩
  · intro x₁ x₂ x₃
    dsimp only [stereoFwd3D, stereoInv3D, normSqR3]
    have hD_pos : 0 < R ^ 2 + (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) := by positivity
    have hD_ne : R ^ 2 + (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) ≠ 0 := hD_pos.ne'
    have h2R2 : 2 * R ^ 2 ≠ 0 := by positivity
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    · field_simp [hD_ne, h2R2]
      ring
  · intro Z hZ_S3 hZ_inf
    dsimp only [stereoFwd3D, stereoInv3D, normSqR3]
    dsimp only [WeylSpinor.normSq] at hZ_S3
    have h_sum_sq : Z.y₁ ^ 2 + Z.x₂ ^ 2 + Z.y₂ ^ 2 = 1 - Z.x₁ ^ 2 := by linarith
    have h_den_id :
        R ^ 2 + ((R * Z.x₂ / (1 + Z.x₁)) ^ 2 + (R * Z.y₂ / (1 + Z.x₁)) ^ 2 +
          (R * Z.y₁ / (1 + Z.x₁)) ^ 2) =
        (2 * R ^ 2) / (1 + Z.x₁) := by
      field_simp [hZ_inf]
      calc _ = (1 + Z.x₁) ^ 2 + (Z.y₁ ^ 2 + Z.x₂ ^ 2 + Z.y₂ ^ 2) := by ring
        _ = (1 + Z.x₁) ^ 2 + (1 - Z.x₁ ^ 2) := by rw [h_sum_sq]
        _ = _ := by ring
    have h_num_id :
        R ^ 2 - ((R * Z.x₂ / (1 + Z.x₁)) ^ 2 + (R * Z.y₂ / (1 + Z.x₁)) ^ 2 +
          (R * Z.y₁ / (1 + Z.x₁)) ^ 2) =
        (2 * R ^ 2 * Z.x₁) / (1 + Z.x₁) := by
      field_simp [hZ_inf]
      calc _ = (1 + Z.x₁) ^ 2 - (Z.y₁ ^ 2 + Z.x₂ ^ 2 + Z.y₂ ^ 2) := by ring
        _ = (1 + Z.x₁) ^ 2 - (1 - Z.x₁ ^ 2) := by rw [h_sum_sq]
        _ = _ := by ring
    have h2R2 : 2 * R ^ 2 ≠ 0 := by positivity
    congr 1
    · rw [h_num_id, h_den_id]
      field_simp [hZ_inf, h2R2]
    · rw [h_den_id]
      field_simp [hZ_inf, h2R2]
    · rw [h_den_id]
      field_simp [hZ_inf, h2R2]
    · rw [h_den_id]
      field_simp [hZ_inf, h2R2]

/-- Endomorphisme polynomial d'enroulement `F_w : ℂ² → ℂ²`, `(Z₁, Z₂) ↦ (Z₁, Z₂^w)` -/
def windingEndoRaw (w : ℕ) (Z : WeylSpinor) : WeylSpinor :=
  let zw := complexPowReIm Z.x₂ Z.y₂ w
  { x₁ := Z.x₁
    y₁ := Z.y₁
    x₂ := zw.1
    y₂ := zw.2 }

/-- Théorème 2 (Caractérisation algébrique exacte de la fibre équatoriale `F_w⁻¹(0, 1)` sur `S³`) -/
theorem winding_fiber_characterization_on_S3
    (w : ℕ) (_hw : 1 ≤ w) (Z : WeylSpinor) (hZ : Z.normSq = 1) :
    let F := windingEndoRaw w Z
    (F.x₁ = 0 ∧ F.y₁ = 0 ∧ F.x₂ = Real.sqrt F.normSq ∧ F.y₂ = 0) ↔
    (Z.x₁ = 0 ∧ Z.y₁ = 0 ∧ complexPowReIm Z.x₂ Z.y₂ w = (1, 0)) := by
  dsimp only [windingEndoRaw]
  constructor
  · rintro ⟨hx1, hy1, hx2, hy2⟩
    refine ⟨hx1, hy1, ?_⟩
    have hZ2_norm : Z.x₂ ^ 2 + Z.y₂ ^ 2 = 1 := by
      dsimp only [WeylSpinor.normSq] at hZ
      rw [hx1, hy1] at hZ
      linarith
    have hF_norm : (WeylSpinor.mk Z.x₁ Z.y₁
        (complexPowReIm Z.x₂ Z.y₂ w).1 (complexPowReIm Z.x₂ Z.y₂ w).2).normSq = 1 := by
      dsimp only [WeylSpinor.normSq]
      rw [hx1, hy1, add_assoc, complexPowReIm_normSq, hZ2_norm]
      ring
    rw [hF_norm, Real.sqrt_one] at hx2
    exact Prod.ext hx2 hy2
  · rintro ⟨hx1, hy1, hzw⟩
    refine ⟨hx1, hy1, ?_, ?_⟩
    · have h1 : (complexPowReIm Z.x₂ Z.y₂ w).1 = 1 := congrArg Prod.fst hzw
      have h2 : (complexPowReIm Z.x₂ Z.y₂ w).2 = 0 := congrArg Prod.snd hzw
      have hF_norm : (WeylSpinor.mk Z.x₁ Z.y₁
          (complexPowReIm Z.x₂ Z.y₂ w).1 (complexPowReIm Z.x₂ Z.y₂ w).2).normSq = 1 := by
        dsimp only [WeylSpinor.normSq]
        rw [hx1, hy1, h1, h2]
        ring
      rw [hF_norm, Real.sqrt_one, h1]
    · exact congrArg Prod.snd hzw

/-- Les `w` racines `w`-ièmes de l'unité dans `S³` : `ζ_k = (0, 0, cos(2π k / w), sin(2π k / w))` -/
noncomputable def fiberRootS3 (w : ℕ) (k : Fin w) : WeylSpinor :=
  { x₁ := 0
    y₁ := 0
    x₂ := Real.cos (2 * Real.pi * (k : ℝ) / (w : ℝ))
    y₂ := Real.sin (2 * Real.pi * (k : ℝ) / (w : ℝ)) }

lemma cos_sin_nat_mul_two_pi (k : ℕ) :
    Real.cos ((k : ℝ) * (2 * Real.pi)) = 1 ∧ Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
  induction k with
  | zero => simp
  | succ n ih =>
      have h_eq : ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) = (n : ℝ) * (2 * Real.pi) + 2 * Real.pi := by
        push_cast; ring
      rw [h_eq, Real.cos_add_two_pi, Real.sin_add_two_pi]
      exact ih

lemma cos_sin_inj_Ico {a b : ℝ} (ha0 : 0 ≤ a) (ha2 : a < 2 * Real.pi)
    (hb0 : 0 ≤ b) (hb2 : b < 2 * Real.pi)
    (hcos : Real.cos a = Real.cos b) (hsin : Real.sin a = Real.sin b) : a = b := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases le_total a Real.pi with ha_le | ha_ge <;> rcases le_total b Real.pi with hb_le | hb_ge
  · exact Real.injOn_cos ⟨ha0, ha_le⟩ ⟨hb0, hb_le⟩ hcos
  · have hb' : 2 * Real.pi - b ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
    have hcos' : Real.cos a = Real.cos (2 * Real.pi - b) := by rw [Real.cos_two_pi_sub, hcos]
    have ha_eq : a = 2 * Real.pi - b := Real.injOn_cos ⟨ha0, ha_le⟩ hb' hcos'
    have hsin' : Real.sin a = -Real.sin b := by rw [ha_eq, Real.sin_two_pi_sub]
    have hsin_b_nonpos : Real.sin b ≤ 0 := by
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
    have hsin_a_nonneg : 0 ≤ Real.sin a := Real.sin_nonneg_of_mem_Icc ⟨ha0, ha_le⟩
    have hsin0 : Real.sin a = 0 := by linarith
    have hcos_sq : Real.cos a ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq a; rw [hsin0] at this; linarith
    rcases sq_eq_one_iff.mp hcos_sq with h1 | hm1
    · have ha0_eq : a = 0 := Real.injOn_cos ⟨ha0, ha_le⟩ ⟨le_rfl, by linarith⟩ (by rw [h1, Real.cos_zero])
      linarith
    · have ha_pi : a = Real.pi := Real.injOn_cos ⟨ha0, ha_le⟩ ⟨by linarith, le_rfl⟩ (by rw [hm1, Real.cos_pi])
      linarith
  · have ha' : 2 * Real.pi - a ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
    have hcos' : Real.cos (2 * Real.pi - a) = Real.cos b := by rw [Real.cos_two_pi_sub, hcos]
    have hb_eq : 2 * Real.pi - a = b := Real.injOn_cos ha' ⟨hb0, hb_le⟩ hcos'
    have hsin' : Real.sin b = -Real.sin a := by rw [← hb_eq, Real.sin_two_pi_sub]
    have hsin_a_nonpos : Real.sin a ≤ 0 := by
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
    have hsin_b_nonneg : 0 ≤ Real.sin b := Real.sin_nonneg_of_mem_Icc ⟨hb0, hb_le⟩
    have hsin0 : Real.sin b = 0 := by linarith
    have hcos_sq : Real.cos b ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq b; rw [hsin0] at this; linarith
    rcases sq_eq_one_iff.mp hcos_sq with h1 | hm1
    · have hb0_eq : b = 0 := Real.injOn_cos ⟨hb0, hb_le⟩ ⟨le_rfl, by linarith⟩ (by rw [h1, Real.cos_zero])
      linarith
    · have hb_pi : b = Real.pi := Real.injOn_cos ⟨hb0, hb_le⟩ ⟨by linarith, le_rfl⟩ (by rw [hm1, Real.cos_pi])
      linarith
  · have ha' : 2 * Real.pi - a ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
    have hb' : 2 * Real.pi - b ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
    have hcos' : Real.cos (2 * Real.pi - a) = Real.cos (2 * Real.pi - b) := by
      rw [Real.cos_two_pi_sub, Real.cos_two_pi_sub, hcos]
    have h_eq := Real.injOn_cos ha' hb' hcos'
    linarith

/-- Théorème 3 (Exactitude et injectivité des `w` points de la fibre `f_w⁻¹(0, 1)`) -/
theorem fiberRootS3_in_fiber_and_injective (w : ℕ) (hw : 1 ≤ w) :
    (∀ k : Fin w, (fiberRootS3 w k).normSq = 1 ∧
      complexPowReIm (fiberRootS3 w k).x₂ (fiberRootS3 w k).y₂ w = (1, 0)) ∧
    Function.Injective (fiberRootS3 w) := by
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw_ne : (w : ℝ) ≠ 0 := hw_pos.ne'
  refine ⟨?_, ?_⟩
  · intro k
    dsimp only [fiberRootS3, WeylSpinor.normSq]
    refine ⟨?_, ?_⟩
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_add]
      exact Real.cos_sq_add_sin_sq _
    · have h1 : (1 : ℝ) * Real.cos (2 * Real.pi * (k : ℝ) / (w : ℝ)) =
          Real.cos (2 * Real.pi * (k : ℝ) / (w : ℝ)) := one_mul _
      have h2 : (1 : ℝ) * Real.sin (2 * Real.pi * (k : ℝ) / (w : ℝ)) =
          Real.sin (2 * Real.pi * (k : ℝ) / (w : ℝ)) := one_mul _
      rw [← h1, ← h2, complexPowReIm_polar]
      have h_angle : (w : ℝ) * (2 * Real.pi * (k : ℝ) / (w : ℝ)) = (k : ℝ) * (2 * Real.pi) := by
        field_simp [hw_ne]
      rw [one_pow, one_mul, one_mul, h_angle,
        (cos_sin_nat_mul_two_pi k).1, (cos_sin_nat_mul_two_pi k).2]
  · intro k₁ k₂ h_eq
    have hcos : Real.cos (2 * Real.pi * (k₁ : ℝ) / (w : ℝ)) =
        Real.cos (2 * Real.pi * (k₂ : ℝ) / (w : ℝ)) := congrArg WeylSpinor.x₂ h_eq
    have hsin : Real.sin (2 * Real.pi * (k₁ : ℝ) / (w : ℝ)) =
        Real.sin (2 * Real.pi * (k₂ : ℝ) / (w : ℝ)) := congrArg WeylSpinor.y₂ h_eq
    have hk1_lt : (k₁ : ℝ) < (w : ℝ) := Nat.cast_lt.mpr k₁.isLt
    have hk2_lt : (k₂ : ℝ) < (w : ℝ) := Nat.cast_lt.mpr k₂.isLt
    have ha1_nonneg : 0 ≤ 2 * Real.pi * (k₁ : ℝ) / (w : ℝ) := by positivity
    have ha2_nonneg : 0 ≤ 2 * Real.pi * (k₂ : ℝ) / (w : ℝ) := by positivity
    have ha1_lt : 2 * Real.pi * (k₁ : ℝ) / (w : ℝ) < 2 * Real.pi := by
      rw [div_lt_iff₀ hw_pos]
      nlinarith [Real.pi_pos]
    have ha2_lt : 2 * Real.pi * (k₂ : ℝ) / (w : ℝ) < 2 * Real.pi := by
      rw [div_lt_iff₀ hw_pos]
      nlinarith [Real.pi_pos]
    have h_ang_eq : 2 * Real.pi * (k₁ : ℝ) / (w : ℝ) = 2 * Real.pi * (k₂ : ℝ) / (w : ℝ) :=
      cos_sin_inj_Ico ha1_nonneg ha1_lt ha2_nonneg ha2_lt hcos hsin
    have h_cast_eq : (k₁ : ℝ) = (k₂ : ℝ) := by
      have h_mul : 2 * Real.pi * (k₁ : ℝ) = 2 * Real.pi * (k₂ : ℝ) := by
        have := congrArg (· * (w : ℝ)) h_ang_eq
        simpa [div_mul_cancel₀ _ hw_ne] using this
      exact mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) h_mul
    exact Fin.ext (Nat.cast_injective h_cast_eq)

#print axioms stereoInv3D_on_S3_and_ne_inf
#print axioms stereoInv3D_bijection_identities
#print axioms winding_fiber_characterization_on_S3
#print axioms fiberRootS3_in_fiber_and_injective

/-- Lemme auxiliaire d'exhaustivité trigonométrique :
    Tout couple `(c, s) ∈ ℝ²` vérifiant `c² + s² = 1` s'écrit `(cos θ, sin θ)`
    pour un unique angle `θ ∈ [0, 2π)`. -/
lemma exists_angle_Ico_of_sq_add_sq_eq_one {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 2 * Real.pi ∧ Real.cos θ = c ∧ Real.sin θ = s := by
  have hc_ge : -1 ≤ c := by nlinarith [sq_nonneg s]
  have hc_le : c ≤ 1 := by nlinarith [sq_nonneg s]
  set α := Real.arccos c
  have hα0 : 0 ≤ α := Real.arccos_nonneg c
  have hαpi : α ≤ Real.pi := Real.arccos_le_pi c
  have hcos_α : Real.cos α = c := Real.cos_arccos hc_ge hc_le
  have hsin_sq : Real.sin α ^ 2 = s ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq α
    rw [hcos_α] at h1
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsin_sq with hs_pos | hs_neg
  · exact ⟨α, hα0, by linarith [Real.pi_pos], hcos_α, hs_pos⟩
  · by_cases hα_zero : α = 0
    · have hs0 : s = 0 := by
        rw [hα_zero, Real.sin_zero] at hs_neg
        linarith
      refine ⟨0, le_rfl, by linarith [Real.pi_pos], ?_, by simp [hs0]⟩
      rw [← hα_zero, hcos_α]
    · have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hα_zero)
      refine ⟨2 * Real.pi - α, by linarith, by linarith, ?_, ?_⟩
      · rw [Real.cos_two_pi_sub, hcos_α]
      · rw [Real.sin_two_pi_sub, hs_neg]
        ring

theorem fiberRootS3_exhaustive
    (w : ℕ) (hw : 1 ≤ w) (Z : WeylSpinor)
    (hZ : Z.normSq = 1)
    (hx1 : Z.x₁ = 0) (hy1 : Z.y₁ = 0)
    (hzw : complexPowReIm Z.x₂ Z.y₂ w = (1, 0)) :
    ∃ k : Fin w, Z = fiberRootS3 w k := by
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw_ne : (w : ℝ) ≠ 0 := hw_pos.ne'
  have h2pi_pos : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  have h2pi_ne : 2 * Real.pi ≠ 0 := h2pi_pos.ne'
  have hZ2_norm : Z.x₂ ^ 2 + Z.y₂ ^ 2 = 1 := by
    dsimp only [WeylSpinor.normSq] at hZ
    rw [hx1, hy1] at hZ
    linarith
  obtain ⟨θ, hθ0, hθ2, hcos_θ, hsin_θ⟩ := exists_angle_Ico_of_sq_add_sq_eq_one hZ2_norm
  have h_pow : complexPowReIm Z.x₂ Z.y₂ w =
      (Real.cos ((w : ℝ) * θ), Real.sin ((w : ℝ) * θ)) := by
    have h1 : (1 : ℝ) * Real.cos θ = Z.x₂ := by rw [one_mul, hcos_θ]
    have h2 : (1 : ℝ) * Real.sin θ = Z.y₂ := by rw [one_mul, hsin_θ]
    rw [← h1, ← h2, complexPowReIm_polar, one_pow, one_mul, one_mul]
  rw [h_pow] at hzw
  have hcos_w : Real.cos ((w : ℝ) * θ) = 1 := congrArg Prod.fst hzw
  set m : ℕ := Nat.floor ((w : ℝ) * θ / (2 * Real.pi))
  have hwθ_nonneg : 0 ≤ (w : ℝ) * θ := mul_nonneg hw_pos.le hθ0
  have hdiv_nonneg : 0 ≤ (w : ℝ) * θ / (2 * Real.pi) := div_nonneg hwθ_nonneg h2pi_pos.le
  have hm_le : (m : ℝ) * (2 * Real.pi) ≤ (w : ℝ) * θ := by
    have := Nat.floor_le hdiv_nonneg
    rwa [le_div_iff₀ h2pi_pos] at this
  have hm_lt : (w : ℝ) * θ < ((m : ℝ) + 1) * (2 * Real.pi) := by
    have := Nat.lt_floor_add_one ((w : ℝ) * θ / (2 * Real.pi))
    rwa [div_lt_iff₀ h2pi_pos] at this
  have h_shift_cos : Real.cos ((w : ℝ) * θ - (m : ℝ) * (2 * Real.pi)) = 1 := by
    have h_rec : ∀ n : ℕ, ∀ α : ℝ, Real.cos (α - (n : ℝ) * (2 * Real.pi)) = Real.cos α := by
      intro n α
      induction n with
      | zero => simp
      | succ k ih =>
          have h_step : α - ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) =
              (α - (k : ℝ) * (2 * Real.pi)) - 2 * Real.pi := by push_cast; ring
          rw [h_step, Real.cos_sub_two_pi, ih]
    rw [h_rec, hcos_w]
  have h_rem_zero : (w : ℝ) * θ - (m : ℝ) * (2 * Real.pi) = 0 :=
    (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).mp h_shift_cos
  have hm_eq : (w : ℝ) * θ = (m : ℝ) * (2 * Real.pi) := sub_eq_zero.mp h_rem_zero
  have hm_lt_w : m < w := by
    have h_prod : (m : ℝ) * (2 * Real.pi) < (w : ℝ) * (2 * Real.pi) := by
      have : (w : ℝ) * θ < (w : ℝ) * (2 * Real.pi) := mul_lt_mul_of_pos_left hθ2 hw_pos
      linarith
    exact Nat.cast_lt.mp (lt_of_mul_lt_mul_right h_prod h2pi_pos.le)
  refine ⟨⟨m, hm_lt_w⟩, ?_⟩
  have hθ_eq : θ = 2 * Real.pi * (m : ℝ) / (w : ℝ) := by
    rw [eq_div_iff hw_ne]
    linarith
  dsimp only [fiberRootS3]
  cases Z
  simp only [WeylSpinor.mk.injEq] at *
  refine ⟨hx1, hy1, ?_, ?_⟩
  · rw [← hcos_θ, hθ_eq]
  · rw [← hsin_θ, hθ_eq]

#print axioms fiberRootS3_exhaustive


end MCDS.HopfDegreeFactorization

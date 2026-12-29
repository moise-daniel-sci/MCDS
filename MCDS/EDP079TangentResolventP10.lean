module

public import MCDS.EDP079CoerciveResolventP10
public import MCDS.EDP079LocalTangentCoercivityP10

@[expose] public section

open InnerProductSpace MeasureTheory
open scoped InnerProductSpace

namespace EDP079

local instance (L : ℝ) (hL : 0 < L) :
    CompleteSpace (edp079H02CurvatureCompletion hL) :=
  edp079H02_curvatureCompletion_complete hL

/-- Multiplication of a curvature coordinate by a bounded background slope. -/
noncomputable def edp079TangentSlopeCurvature {L : ℝ} (hL : 0 < L)
    (p : Lp ℝ ⊤ (edp079P4SpaceMeasure L)) :
    edp079H02CurvatureCompletion hL →L[ℝ] edp079P9SpatialLp L :=
  ((ContinuousLinearMap.mul ℝ ℝ).holderL (edp079P4SpaceMeasure L) ⊤ 2 2 p).comp
    (edp079H02CurvatureCompletion hL).subtypeL

/-- The square-completed mixed derivative `u₀ₓₓ φₓ + 2 u₀ₓ φₓₓ`. -/
noncomputable def edp079TangentMixedSquare {L : ℝ} (hL : 0 < L)
    (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L)) :
    edp079H02CurvatureCompletion hL →L[ℝ] edp079P9SpatialLp L :=
  ((ContinuousLinearMap.mul ℝ ℝ).holderL (edp079P4SpaceMeasure L) ⊤ 2 2 w).comp
    (edp079H02CurvatureCompletionToSlopeLp hL) +
      (2 : ℝ) • edp079TangentSlopeCurvature hL p

/-- Bending and exact induration Hessian in square-completed form. -/
noncomputable def edp079CompletedTangentForm {L : ℝ} (hL : 0 < L)
    (ε c : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L)) :
    edp079H02CurvatureCompletion hL →L[ℝ]
      edp079H02CurvatureCompletion hL →L[ℝ] ℝ :=
  ε • (innerSL ℝ (E := edp079H02CurvatureCompletion hL)) +
    c • ((edp079TangentMixedSquare hL p w).toSesqForm.comp
      (edp079TangentMixedSquare hL p w)) -
    (3 * c) • ((edp079TangentSlopeCurvature hL p).toSesqForm.comp
      (edp079TangentSlopeCurvature hL p))

theorem edp079_tangent_slope_curvature_bound {L : ℝ} (hL : 0 < L)
    (p : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (z : edp079H02CurvatureCompletion hL) :
    ‖edp079TangentSlopeCurvature hL p z‖ ≤ ‖p‖ * ‖z‖ := by
  have h := ((ContinuousLinearMap.mul ℝ ℝ).holderL
    (edp079P4SpaceMeasure L) ⊤ 2 2 p).le_opNorm
      ((z : edp079H02CurvatureCompletion hL) : edp079P9SpatialLp L)
  have hp := ((ContinuousLinearMap.mul ℝ ℝ).holderL
    (edp079P4SpaceMeasure L) ⊤ 2 2).le_opNorm p
  change ‖edp079TangentSlopeCurvature hL p z‖ ≤ _
  exact h.trans (by
    calc
      _ ≤ ‖p‖ * ‖z‖ := by
        have hm : ‖(ContinuousLinearMap.mul ℝ ℝ).holderL
            (edp079P4SpaceMeasure L) ⊤ 2 2‖ ≤ 1 := by
          exact ((ContinuousLinearMap.mul ℝ ℝ).norm_holderL_le
            (μ := edp079P4SpaceMeasure L) (p := ⊤) (q := 2) (r := 2)).trans
              (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)
        have hn : ‖(ContinuousLinearMap.mul ℝ ℝ).holderL
            (edp079P4SpaceMeasure L) ⊤ 2 2 p‖ ≤ ‖p‖ := by
          calc
            _ ≤ ‖(ContinuousLinearMap.mul ℝ ℝ).holderL
                (edp079P4SpaceMeasure L) ⊤ 2 2‖ * ‖p‖ := hp
            _ ≤ 1 * ‖p‖ := mul_le_mul_of_nonneg_right hm (norm_nonneg p)
            _ = ‖p‖ := one_mul _
        exact mul_le_mul_of_nonneg_right hn (norm_nonneg z))

theorem edp079_completed_tangent_form_apply {L : ℝ} (hL : 0 < L)
    (ε c : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (z y : edp079H02CurvatureCompletion hL) :
    edp079CompletedTangentForm hL ε c p w z y =
      ε * ⟪z, y⟫_ℝ +
        c * ⟪edp079TangentMixedSquare hL p w z,
          edp079TangentMixedSquare hL p w y⟫_ℝ -
        3 * c * ⟪edp079TangentSlopeCurvature hL p z,
          edp079TangentSlopeCurvature hL p y⟫_ℝ := by
  change ε * ⟪z, y⟫_ℝ +
      c * ⟪edp079TangentMixedSquare hL p w z, edp079TangentMixedSquare hL p w y⟫_ℝ -
      3 * c * ⟪edp079TangentSlopeCurvature hL p z,
        edp079TangentSlopeCurvature hL p y⟫_ℝ = _
  rfl

/-- The exact square completion is coercive on the full curvature
completion, provided the background slope is subcritical in `L∞`. -/
theorem edp079_completed_tangent_form_lower_bound {L : ℝ} (hL : 0 < L)
    (ε c P : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P)
    (z : edp079H02CurvatureCompletion hL) :
    (ε - 3 * c * P ^ 2) * ‖z‖ * ‖z‖ ≤
      edp079CompletedTangentForm hL ε c p w z z := by
  have hbound : ‖edp079TangentSlopeCurvature hL p z‖ ≤ P * ‖z‖ :=
    (edp079_tangent_slope_curvature_bound hL p z).trans
      (mul_le_mul_of_nonneg_right hp (norm_nonneg z))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hbound 2
  have hdiff : 0 ≤ 3 * c *
      ((P * ‖z‖) ^ 2 - ‖edp079TangentSlopeCurvature hL p z‖ ^ 2) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hsq)
  have hpos : 0 ≤ c * ‖edp079TangentMixedSquare hL p w z‖ ^ 2 :=
    mul_nonneg hc (sq_nonneg _)
  rw [edp079_completed_tangent_form_apply]
  simp only [real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖z‖]

theorem edp079_completed_tangent_form_coercive {L : ℝ} (hL : 0 < L)
    (ε c P : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε) :
    IsCoercive (edp079CompletedTangentForm hL ε c p w) := by
  refine ⟨ε - 3 * c * P ^ 2, sub_pos.mpr hsmall, ?_⟩
  exact edp079_completed_tangent_form_lower_bound hL ε c P p w hc hp

/-- Compact `L²` realization of the inverse of the coercive completed
bending--induration form. The transport term is not included. -/
noncomputable def edp079TangentSpatialResolvent {L : ℝ} (hL : 0 < L)
    (ε c P : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε) :
    edp079P9SpatialLp L →L[ℝ] edp079P9SpatialLp L :=
  edp079CoerciveSpatialResolvent hL (edp079CompletedTangentForm hL ε c p w)
    (edp079_completed_tangent_form_coercive hL ε c P p w hc hp hsmall)

theorem edp079_tangent_spatial_resolvent_compact {L : ℝ} (hL : 0 < L)
    (ε c P : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε) :
    IsCompactOperator
      (edp079TangentSpatialResolvent hL ε c P p w hc hp hsmall).toLinearMap :=
  edp079_coercive_spatial_resolvent_compact hL _ _

theorem edp079_tangent_spatial_resolvent_bound {L : ℝ} (hL : 0 < L)
    (ε c P : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε)
    (f : edp079P9SpatialLp L) :
    ‖edp079TangentSpatialResolvent hL ε c P p w hc hp hsmall f‖ ≤
      ‖edp079H02CurvatureCompletionToValueLp hL‖ ^ 2 * ‖f‖ /
        (ε - 3 * c * P ^ 2) :=
  edp079_coercive_spatial_resolvent_bound hL _ _ _ (sub_pos.mpr hsmall)
    (edp079_completed_tangent_form_lower_bound hL ε c P p w hc hp) f

/-- Polarization of the pointwise square completion matches the complete
induration Hessian, including both mixed terms. -/
theorem edp079_tangent_square_polarization
    (ε c p w a b A B : ℝ) :
    ε * b * B + c * (w * a + 2 * p * b) * (w * A + 2 * p * B) -
        3 * c * (p * b) * (p * B) =
      ε * b * B + c * (w ^ 2 * a + 2 * p * w * b) * A +
        c * (2 * p * w * a + p ^ 2 * b) * B := by
  ring

theorem edp079_tangent_slope_curvature_ae {L : ℝ} (hL : 0 < L)
    (p : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (z : edp079H02CurvatureCompletion hL) :
    ∀ᵐ x ∂edp079P4SpaceMeasure L,
      edp079TangentSlopeCurvature hL p z x =
        p x * (z : edp079P9SpatialLp L) x := by
  exact (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder p (z : edp079P9SpatialLp L)

theorem edp079_tangent_mixed_square_ae {L : ℝ} (hL : 0 < L)
    (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (z : edp079H02CurvatureCompletion hL) :
    ∀ᵐ x ∂edp079P4SpaceMeasure L,
      edp079TangentMixedSquare hL p w z x =
        w x * edp079H02CurvatureCompletionToSlopeLp hL z x +
          2 * p x * (z : edp079P9SpatialLp L) x := by
  let M := (ContinuousLinearMap.mul ℝ ℝ).holderL (edp079P4SpaceMeasure L) ⊤ 2 2 w
  let S := edp079H02CurvatureCompletionToSlopeLp hL
  let P := edp079TangentSlopeCurvature hL p
  have hm : ∀ᵐ x ∂edp079P4SpaceMeasure L,
      (M (S z)) x = w x * (S z) x :=
    (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder w (S z)
  have hp := edp079_tangent_slope_curvature_ae hL p z
  have hadd := Lp.coeFn_add (M (S z)) ((2 : ℝ) • P z)
  have hsmul := Lp.coeFn_smul (2 : ℝ) (P z)
  filter_upwards [hm, hp, hadd, hsmul] with x hmx hpx hax hsx
  change (M (S z) + (2 : ℝ) • P z) x = _
  rw [hax]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsx ⊢
  rw [hsx]
  change (M (S z)) x = w x * (S z) x at hmx
  rw [hmx, hpx]
  ring

/-- The completed bilinear form agrees with the weak bending--induration
Hessian for arbitrary curvature-completion arguments. -/
theorem edp079_completed_tangent_form_integral {L : ℝ} (hL : 0 < L)
    (ε c : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (z y : edp079H02CurvatureCompletion hL) :
    edp079CompletedTangentForm hL ε c p w z y =
      ∫ x, ε * (z : edp079P9SpatialLp L) x * (y : edp079P9SpatialLp L) x +
        edp079IndurationTangentDensity c p w
          (edp079H02CurvatureCompletionToSlopeLp hL z) (z : edp079P9SpatialLp L)
          (edp079H02CurvatureCompletionToSlopeLp hL y) (y : edp079P9SpatialLp L) x
        ∂edp079P4SpaceMeasure L := by
  let Z : edp079P9SpatialLp L := z
  let Y : edp079P9SpatialLp L := y
  let S := edp079H02CurvatureCompletionToSlopeLp hL
  let T := edp079TangentMixedSquare hL p w
  let P := edp079TangentSlopeCurvature hL p
  have hZY : Integrable (fun x => Z x * Y x) (edp079P4SpaceMeasure L) :=
    (Lp.memLp Z).integrable_mul (Lp.memLp Y)
  have hTT : Integrable (fun x => T z x * T y x) (edp079P4SpaceMeasure L) :=
    (Lp.memLp (T z)).integrable_mul (Lp.memLp (T y))
  have hPP : Integrable (fun x => P z x * P y x) (edp079P4SpaceMeasure L) :=
    (Lp.memLp (P z)).integrable_mul (Lp.memLp (P y))
  calc
    _ = ε * (∫ x, Z x * Y x ∂edp079P4SpaceMeasure L) +
        c * (∫ x, T z x * T y x ∂edp079P4SpaceMeasure L) -
        (3 * c) * (∫ x, P z x * P y x ∂edp079P4SpaceMeasure L) := by
      rw [edp079_completed_tangent_form_apply]
      change ε * ⟪Z, Y⟫_ℝ + c * ⟪T z, T y⟫_ℝ -
        3 * c * ⟪P z, P y⟫_ℝ = _
      simp only [L2.inner_def, Real.inner_apply]
    _ = ∫ x, (ε * (Z x * Y x) + c * (T z x * T y x)) -
        (3 * c) * (P z x * P y x) ∂edp079P4SpaceMeasure L := by
      have hsub := integral_sub ((hZY.const_mul ε).add (hTT.const_mul c))
        (hPP.const_mul (3 * c))
      simp only [Pi.add_apply] at hsub
      rw [hsub, integral_add (hZY.const_mul ε) (hTT.const_mul c)]
      simp only [integral_const_mul]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [edp079_tangent_mixed_square_ae hL p w z,
        edp079_tangent_mixed_square_ae hL p w y,
        edp079_tangent_slope_curvature_ae hL p z,
        edp079_tangent_slope_curvature_ae hL p y] with x hTz hTy hPz hPy
      change (ε * (Z x * Y x) + c * (T z x * T y x)) -
          (3 * c) * (P z x * P y x) =
        ε * Z x * Y x + edp079IndurationTangentDensity c p w
          (S z) Z (S y) Y x
      rw [hTz, hTy, hPz, hPy]
      simp only [edp079IndurationTangentDensity]
      ring

/-- Bounded slope and curvature of the unit clamped stationary profile. -/
theorem edp079_unit_stationary_slope_memLp :
    MemLp (edp079StationaryP 1 1) ⊤ (edp079P4SpaceMeasure 1) :=
  edp079P4_interval_memLp (by
    unfold edp079StationaryP
    fun_prop) ⊤

theorem edp079_unit_stationary_curvature_memLp :
    MemLp (edp079StationaryW 1 1) ⊤ (edp079P4SpaceMeasure 1) :=
  edp079P4_interval_memLp (by
    unfold edp079StationaryW
    fun_prop) ⊤

noncomputable def edp079UnitStationarySlope :
    Lp ℝ ⊤ (edp079P4SpaceMeasure 1) :=
  edp079_unit_stationary_slope_memLp.toLp (edp079StationaryP 1 1)

noncomputable def edp079UnitStationaryCurvature :
    Lp ℝ ⊤ (edp079P4SpaceMeasure 1) :=
  edp079_unit_stationary_curvature_memLp.toLp (edp079StationaryW 1 1)

theorem edp079_unit_stationary_slope_norm_le :
    ‖edp079UnitStationarySlope‖ ≤ 2 := by
  have ha : ∀ᵐ x ∂edp079P4SpaceMeasure 1,
      ‖edp079UnitStationarySlope x‖ ≤ (2 : ℝ) := by
    filter_upwards [edp079_unit_stationary_slope_memLp.coeFn_toLp,
      ae_restrict_mem measurableSet_Icc] with x hx hmem
    change ‖(edp079_unit_stationary_slope_memLp.toLp
      (edp079StationaryP 1 1)) x‖ ≤ 2
    rw [hx, Real.norm_eq_abs]
    have h := edp079_stationary_unit_slope_bound 1 x hmem
    have habs : 0 ≤ |edp079StationaryP 1 1 x| := abs_nonneg _
    nlinarith [sq_abs (edp079StationaryP 1 1 x)]
  have hn := Lp.norm_le_of_ae_bound (show (0 : ℝ) ≤ 2 by norm_num) ha
  simpa only [ENNReal.toReal_top, inv_zero, Real.rpow_zero, one_mul] using hn

/-- The concrete completed form has precisely the Hessian of
`u₀ = x²(1-x)²`, for all arguments in the curvature completion. -/
theorem edp079_unit_stationary_tangent_integral
    (z y : edp079H02CurvatureCompletion (show (0 : ℝ) < 1 by norm_num)) :
    edp079CompletedTangentForm (by norm_num) 13 1
        edp079UnitStationarySlope edp079UnitStationaryCurvature z y =
      ∫ x, 13 * (z : edp079P9SpatialLp 1) x * (y : edp079P9SpatialLp 1) x +
        edp079IndurationTangentDensity 1 (edp079StationaryP 1 1)
          (edp079StationaryW 1 1)
          (edp079H02CurvatureCompletionToSlopeLp (by norm_num) z)
          (z : edp079P9SpatialLp 1)
          (edp079H02CurvatureCompletionToSlopeLp (by norm_num) y)
          (y : edp079P9SpatialLp 1) x ∂edp079P4SpaceMeasure 1 := by
  rw [edp079_completed_tangent_form_integral]
  apply integral_congr_ae
  filter_upwards [edp079_unit_stationary_slope_memLp.coeFn_toLp,
    edp079_unit_stationary_curvature_memLp.coeFn_toLp] with x hp hw
  change (edp079UnitStationarySlope x) = _ at hp
  change (edp079UnitStationaryCurvature x) = _ at hw
  simp only [edp079IndurationTangentDensity]
  rw [hp, hw]

/-- The specified nonzero background has a concrete compact spatial
resolvent for its bending--induration tangent, with curvature coercivity 1. -/
theorem edp079_unit_stationary_tangent_resolvent
    (f : edp079P9SpatialLp 1) :
    let hL : (0 : ℝ) < 1 := by norm_num
    let hc : (0 : ℝ) ≤ 1 := by norm_num
    let hs : 3 * (1 : ℝ) * 2 ^ 2 < 13 := by norm_num
    let R := edp079TangentSpatialResolvent hL 13 1 2
      edp079UnitStationarySlope edp079UnitStationaryCurvature
      hc edp079_unit_stationary_slope_norm_le hs
    IsCompactOperator R.toLinearMap ∧
      ‖R f‖ ≤ ‖edp079H02CurvatureCompletionToValueLp hL‖ ^ 2 * ‖f‖ := by
  dsimp only
  constructor
  · exact edp079_tangent_spatial_resolvent_compact _ _ _ _ _ _ _ _ _
  · have h := edp079_tangent_spatial_resolvent_bound (L := 1) (by norm_num)
      13 1 2 edp079UnitStationarySlope edp079UnitStationaryCurvature
      (by norm_num) edp079_unit_stationary_slope_norm_le (by norm_num) f
    norm_num at h ⊢
    exact h

#print axioms edp079_tangent_slope_curvature_bound
#print axioms edp079_completed_tangent_form_apply
#print axioms edp079_completed_tangent_form_lower_bound
#print axioms edp079_completed_tangent_form_coercive
#print axioms edp079_tangent_spatial_resolvent_compact
#print axioms edp079_tangent_spatial_resolvent_bound
#print axioms edp079_tangent_square_polarization
#print axioms edp079_tangent_slope_curvature_ae
#print axioms edp079_tangent_mixed_square_ae
#print axioms edp079_completed_tangent_form_integral
#print axioms edp079_unit_stationary_slope_memLp
#print axioms edp079_unit_stationary_curvature_memLp
#print axioms edp079_unit_stationary_slope_norm_le
#print axioms edp079_unit_stationary_tangent_integral
#print axioms edp079_unit_stationary_tangent_resolvent

end EDP079

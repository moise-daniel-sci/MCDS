module

public import MCDS.EDP079CurvatureDualP10

@[expose] public section

open InnerProductSpace
open scoped InnerProductSpace

namespace EDP079

/-- Weak spatial force in curvature coordinates. The viscous term uses the
gradient of velocity, as in the repository's EDP 079 weak formulation. -/
noncomputable def edp079CurvatureWeakForce {L : ℝ} (hL : 0 < L)
    (ε ν γ κ c : ℝ) (u : edp079H02CurvatureCompletion hL)
    (v vx f : edp079P9SpatialLp L) (φ : edp079H02CurvatureCompletion hL) : ℝ :=
  ε * ⟪u, φ⟫_ℝ +
    ν * ⟪vx, edp079H02CurvatureCompletionToSlopeLp hL φ⟫_ℝ +
    γ * ⟪v, edp079H02CurvatureCompletionToValueLp hL φ⟫_ℝ +
    κ * ⟪edp079H02CurvatureCompletionToSlopeLp hL u,
      edp079H02CurvatureCompletionToValueLp hL φ⟫_ℝ -
    ⟪f, edp079H02CurvatureCompletionToValueLp hL φ⟫_ℝ +
    edp079CurvatureIndurationPairing hL c u φ

/-- Dimension-independent weak spatial estimate. The load `f` includes
any potential or external force; its own integrability is not assumed away. -/
theorem edp079_curvature_weak_force_bound {L : ℝ} (hL : 0 < L)
    (ε ν γ κ c : ℝ) (u : edp079H02CurvatureCompletion hL)
    (v vx f : edp079P9SpatialLp L) (φ : edp079H02CurvatureCompletion hL) :
    let J := edp079H02CurvatureCompletionToValueLp hL
    let S := edp079H02CurvatureCompletionToSlopeLp hL
    |edp079CurvatureWeakForce hL ε ν γ κ c u v vx f φ| ≤
      (|ε| * ‖u‖ + |ν| * ‖S‖ * ‖vx‖ + |γ| * ‖J‖ * ‖v‖ +
        |κ| * ‖S‖ * ‖J‖ * ‖u‖ + ‖J‖ * ‖f‖ +
        2 * |c| * L * ‖u‖ ^ 3) * ‖φ‖ := by
  let J := edp079H02CurvatureCompletionToValueLp hL
  let S := edp079H02CurvatureCompletionToSlopeLp hL
  have hε : |ε * ⟪u, φ⟫_ℝ| ≤ (|ε| * ‖u‖) * ‖φ‖ := by
    rw [abs_mul]
    calc
      _ ≤ |ε| * (‖u‖ * ‖φ‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u φ) (abs_nonneg ε)
      _ = _ := by ring
  have hν : |ν * ⟪vx, S φ⟫_ℝ| ≤ (|ν| * ‖S‖ * ‖vx‖) * ‖φ‖ := by
    rw [abs_mul]
    calc
      _ ≤ |ν| * (‖vx‖ * ‖S φ‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm vx (S φ)) (abs_nonneg ν)
      _ ≤ |ν| * (‖vx‖ * (‖S‖ * ‖φ‖)) := by gcongr; exact S.le_opNorm φ
      _ = _ := by ring
  have hγ : |γ * ⟪v, J φ⟫_ℝ| ≤ (|γ| * ‖J‖ * ‖v‖) * ‖φ‖ := by
    rw [abs_mul]
    calc
      _ ≤ |γ| * (‖v‖ * ‖J φ‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v (J φ)) (abs_nonneg γ)
      _ ≤ |γ| * (‖v‖ * (‖J‖ * ‖φ‖)) := by gcongr; exact J.le_opNorm φ
      _ = _ := by ring
  have hκ : |κ * ⟪S u, J φ⟫_ℝ| ≤
      (|κ| * ‖S‖ * ‖J‖ * ‖u‖) * ‖φ‖ := by
    rw [abs_mul]
    calc
      _ ≤ |κ| * (‖S u‖ * ‖J φ‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (S u) (J φ)) (abs_nonneg κ)
      _ ≤ |κ| * ((‖S‖ * ‖u‖) * (‖J‖ * ‖φ‖)) := by
        gcongr <;> first | exact S.le_opNorm u | exact J.le_opNorm φ
      _ = _ := by ring
  have hf : |⟪f, J φ⟫_ℝ| ≤ (‖J‖ * ‖f‖) * ‖φ‖ := by
    calc
      _ ≤ ‖f‖ * ‖J φ‖ := abs_real_inner_le_norm f (J φ)
      _ ≤ ‖f‖ * (‖J‖ * ‖φ‖) := by gcongr; exact J.le_opNorm φ
      _ = _ := by ring
  have hc := edp079_curvature_induration_pairing_bound hL c u φ
  dsimp only [edp079CurvatureWeakForce]
  change |ε * ⟪u, φ⟫_ℝ + ν * ⟪vx, S φ⟫_ℝ + γ * ⟪v, J φ⟫_ℝ +
    κ * ⟪S u, J φ⟫_ℝ - ⟪f, J φ⟫_ℝ +
    edp079CurvatureIndurationPairing hL c u φ| ≤ _
  apply abs_le.mpr
  constructor <;>
    nlinarith [neg_abs_le (ε * ⟪u, φ⟫_ℝ), le_abs_self (ε * ⟪u, φ⟫_ℝ),
      neg_abs_le (ν * ⟪vx, S φ⟫_ℝ), le_abs_self (ν * ⟪vx, S φ⟫_ℝ),
      neg_abs_le (γ * ⟪v, J φ⟫_ℝ), le_abs_self (γ * ⟪v, J φ⟫_ℝ),
      neg_abs_le (κ * ⟪S u, J φ⟫_ℝ), le_abs_self (κ * ⟪S u, J φ⟫_ℝ),
      neg_abs_le ⟪f, J φ⟫_ℝ, le_abs_self ⟪f, J φ⟫_ℝ,
      neg_abs_le (edp079CurvatureIndurationPairing hL c u φ),
      le_abs_self (edp079CurvatureIndurationPairing hL c u φ)]

/-- The weak force as a continuous functional on the completed curvature
space, whose dual plays the role of the clamped `H⁻²` space. -/
noncomputable def edp079CurvatureWeakForceDual {L : ℝ} (hL : 0 < L)
    (ε ν γ κ c : ℝ) (u : edp079H02CurvatureCompletion hL)
    (v vx f : edp079P9SpatialLp L) :
    edp079H02CurvatureCompletion hL →L[ℝ] ℝ :=
  ε • (innerSL ℝ u) +
    ν • ((innerSL ℝ vx).comp (edp079H02CurvatureCompletionToSlopeLp hL)) +
    γ • ((innerSL ℝ v).comp (edp079H02CurvatureCompletionToValueLp hL)) +
    κ • ((innerSL ℝ (edp079H02CurvatureCompletionToSlopeLp hL u)).comp
      (edp079H02CurvatureCompletionToValueLp hL)) -
    ((innerSL ℝ f).comp (edp079H02CurvatureCompletionToValueLp hL)) +
    edp079CurvatureIndurationForce hL c u

theorem edp079_curvature_weak_force_dual_apply {L : ℝ} (hL : 0 < L)
    (ε ν γ κ c : ℝ) (u : edp079H02CurvatureCompletion hL)
    (v vx f : edp079P9SpatialLp L) (φ : edp079H02CurvatureCompletion hL) :
    edp079CurvatureWeakForceDual hL ε ν γ κ c u v vx f φ =
      edp079CurvatureWeakForce hL ε ν γ κ c u v vx f φ := by
  simp [edp079CurvatureWeakForceDual, edp079CurvatureWeakForce,
    edp079CurvatureIndurationForce, innerSL_apply_apply, smul_eq_mul]

/-- Explicit dual norm bound, with no `H⁴` term and no Galerkin-rank
constant. A time estimate additionally requires bounds and measurability
of the trajectory and the load. -/
theorem edp079_curvature_weak_force_dual_norm {L : ℝ} (hL : 0 < L)
    (ε ν γ κ c : ℝ) (u : edp079H02CurvatureCompletion hL)
    (v vx f : edp079P9SpatialLp L) :
    let J := edp079H02CurvatureCompletionToValueLp hL
    let S := edp079H02CurvatureCompletionToSlopeLp hL
    ‖edp079CurvatureWeakForceDual hL ε ν γ κ c u v vx f‖ ≤
      |ε| * ‖u‖ + |ν| * ‖S‖ * ‖vx‖ + |γ| * ‖J‖ * ‖v‖ +
        |κ| * ‖S‖ * ‖J‖ * ‖u‖ + ‖J‖ * ‖f‖ +
        2 * |c| * L * ‖u‖ ^ 3 := by
  apply ContinuousLinearMap.opNorm_le_bound
  · positivity
  · intro φ
    rw [edp079_curvature_weak_force_dual_apply, Real.norm_eq_abs]
    exact edp079_curvature_weak_force_bound hL ε ν γ κ c u v vx f φ

#print axioms edp079_curvature_weak_force_bound
#print axioms edp079_curvature_weak_force_dual_apply
#print axioms edp079_curvature_weak_force_dual_norm

end EDP079

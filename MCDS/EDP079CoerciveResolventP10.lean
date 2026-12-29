module

public import MCDS.EDP079KelvinVoigtP9

@[expose] public section

open InnerProductSpace
open scoped InnerProductSpace

namespace EDP079

local instance (L : ℝ) (hL : 0 < L) :
    CompleteSpace (edp079H02CurvatureCompletion hL) :=
  edp079H02_curvatureCompletion_complete hL

/-- Lax--Milgram inverse, realized through the Riesz map on the curvature
completion. The caller must provide the actual bounded coercive form. -/
noncomputable def edp079CoerciveSpatialResolvent {L : ℝ} (hL : 0 < L)
    (B : edp079H02CurvatureCompletion hL →L[ℝ]
      edp079H02CurvatureCompletion hL →L[ℝ] ℝ)
    (hB : IsCoercive B) :
    edp079P9SpatialLp L →L[ℝ] edp079P9SpatialLp L :=
  (edp079H02CurvatureCompletionToValueLp hL).comp
    (hB.continuousLinearEquivOfBilin.symm.toContinuousLinearMap.comp
      (edp079H02CurvatureCompletionToValueLp hL).adjoint)

/-- The spatial operator solves the variational problem before embedding. -/
theorem edp079_coercive_spatial_resolvent_equation {L : ℝ} (hL : 0 < L)
    (B : edp079H02CurvatureCompletion hL →L[ℝ]
      edp079H02CurvatureCompletion hL →L[ℝ] ℝ)
    (hB : IsCoercive B) (f : edp079P9SpatialLp L)
    (w : edp079H02CurvatureCompletion hL) :
    B (hB.continuousLinearEquivOfBilin.symm
      ((edp079H02CurvatureCompletionToValueLp hL).adjoint f)) w =
      ⟪f, edp079H02CurvatureCompletionToValueLp hL w⟫_ℝ := by
  rw [← hB.continuousLinearEquivOfBilin_apply]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  exact (edp079H02CurvatureCompletionToValueLp hL).adjoint_inner_left w f

/-- Compactness uses the already constructed, concrete displacement embedding. -/
theorem edp079_coercive_spatial_resolvent_compact {L : ℝ} (hL : 0 < L)
    (B : edp079H02CurvatureCompletion hL →L[ℝ]
      edp079H02CurvatureCompletion hL →L[ℝ] ℝ)
    (hB : IsCoercive B) :
    IsCompactOperator (edp079CoerciveSpatialResolvent hL B hB).toLinearMap := by
  exact (edp079H02_curvatureCompletionToValueLp_compact hL).comp_clm _

/-- Explicit bound for the pre-embedding solution under a specified
curvature coercivity constant. -/
theorem edp079_coercive_spatial_solution_bound {L : ℝ} (hL : 0 < L)
    (B : edp079H02CurvatureCompletion hL →L[ℝ]
      edp079H02CurvatureCompletion hL →L[ℝ] ℝ)
    (hB : IsCoercive B) (α : ℝ) (hα : 0 < α)
    (hco : ∀ z, α * ‖z‖ * ‖z‖ ≤ B z z)
    (f : edp079P9SpatialLp L) :
    ‖hB.continuousLinearEquivOfBilin.symm
      ((edp079H02CurvatureCompletionToValueLp hL).adjoint f)‖ ≤
      ‖edp079H02CurvatureCompletionToValueLp hL‖ * ‖f‖ / α := by
  let J := edp079H02CurvatureCompletionToValueLp hL
  let z := hB.continuousLinearEquivOfBilin.symm (J.adjoint f)
  have heq : B z z = ⟪f, J z⟫_ℝ :=
    edp079_coercive_spatial_resolvent_equation hL B hB f z
  have hc := (hco z).trans (heq.le.trans (real_inner_le_norm f (J z)))
  have hj := J.le_opNorm z
  have hh : α * ‖z‖ * ‖z‖ ≤ ‖f‖ * (‖J‖ * ‖z‖) :=
    hc.trans (mul_le_mul_of_nonneg_left hj (norm_nonneg f))
  change ‖z‖ ≤ ‖J‖ * ‖f‖ / α
  by_cases hz : ‖z‖ = 0
  · rw [hz]
    positivity
  · have hzpos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    have h := le_of_mul_le_mul_right (by nlinarith [hh] :
      (α * ‖z‖) * ‖z‖ ≤ (‖J‖ * ‖f‖) * ‖z‖) hzpos
    exact (le_div_iff₀ hα).2 (by nlinarith)

theorem edp079_coercive_spatial_resolvent_bound {L : ℝ} (hL : 0 < L)
    (B : edp079H02CurvatureCompletion hL →L[ℝ]
      edp079H02CurvatureCompletion hL →L[ℝ] ℝ)
    (hB : IsCoercive B) (α : ℝ) (hα : 0 < α)
    (hco : ∀ z, α * ‖z‖ * ‖z‖ ≤ B z z)
    (f : edp079P9SpatialLp L) :
    ‖edp079CoerciveSpatialResolvent hL B hB f‖ ≤
      ‖edp079H02CurvatureCompletionToValueLp hL‖ ^ 2 * ‖f‖ / α := by
  let J := edp079H02CurvatureCompletionToValueLp hL
  let z := hB.continuousLinearEquivOfBilin.symm (J.adjoint f)
  have hz : ‖z‖ ≤ ‖J‖ * ‖f‖ / α :=
    edp079_coercive_spatial_solution_bound hL B hB α hα hco f
  change ‖J z‖ ≤ ‖J‖ ^ 2 * ‖f‖ / α
  calc
    _ ≤ ‖J‖ * ‖z‖ := J.le_opNorm z
    _ ≤ ‖J‖ * (‖J‖ * ‖f‖ / α) :=
      mul_le_mul_of_nonneg_left hz (norm_nonneg J)
    _ = _ := by ring

/-- Concrete bending form, the zero-induration special case. -/
noncomputable def edp079BendingForm {L : ℝ} (hL : 0 < L) (ε : ℝ) :
    edp079H02CurvatureCompletion hL →L[ℝ]
      edp079H02CurvatureCompletion hL →L[ℝ] ℝ :=
  ε • (innerSL ℝ (E := edp079H02CurvatureCompletion hL))

theorem edp079_bending_form_coercive {L : ℝ} (hL : 0 < L)
    {ε : ℝ} (hε : 0 < ε) : IsCoercive (edp079BendingForm hL ε) := by
  refine ⟨ε, hε, ?_⟩
  intro z
  change ε * ‖z‖ * ‖z‖ ≤ ε * ⟪z, z⟫_ℝ
  rw [real_inner_self_eq_norm_sq]
  ring_nf
  exact le_rfl

#print axioms edp079_coercive_spatial_resolvent_equation
#print axioms edp079_coercive_spatial_resolvent_compact
#print axioms edp079_coercive_spatial_solution_bound
#print axioms edp079_coercive_spatial_resolvent_bound
#print axioms edp079_bending_form_coercive

end EDP079

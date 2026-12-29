module

public import MCDS.EDP079KelvinVoigtIndurationP9

@[expose] public section

namespace EDP079

/-- The nonlinear pairing on the curvature completion, with zero velocity
in both auxiliary spectral states. -/
noncomputable def edp079CurvatureIndurationPairing {L : ℝ} (hL : 0 < L)
    (c : ℝ) (u φ : edp079H02CurvatureCompletion hL) : ℝ :=
  edp079SpectralIndurationPairing (ε := 1) hL c
    (edp079KelvinVoigtIndurationTest hL 1 u)
    (edp079KelvinVoigtIndurationTest hL 1 φ)

/-- The cubic induration force is controlled in the curvature dual without
any fourth derivative or finite-dimensional constant. -/
theorem edp079_curvature_induration_pairing_bound {L : ℝ} (hL : 0 < L)
    (c : ℝ) (u φ : edp079H02CurvatureCompletion hL) :
    |edp079CurvatureIndurationPairing hL c u φ| ≤
      (2 * |c| * L * ‖u‖ ^ 3) * ‖φ‖ := by
  have hn (z : edp079H02CurvatureCompletion hL) :
      ‖edp079KelvinVoigtIndurationTest hL 1 z‖ = ‖z‖ := by
    simp [edp079KelvinVoigtIndurationTest, WithLp.norm_toLp_fst]
  have h := edp079_spectral_induration_pairing_phase_bound (ε := 1) hL c
    (edp079KelvinVoigtIndurationTest hL 1 u)
    (edp079KelvinVoigtIndurationTest hL 1 φ)
  simpa [edp079CurvatureIndurationPairing, hn] using h

/-- The curvature-dual induration force, independent of Galerkin rank. -/
noncomputable def edp079CurvatureIndurationForce {L : ℝ} (hL : 0 < L)
    (c : ℝ) (u : edp079H02CurvatureCompletion hL) :
    edp079H02CurvatureCompletion hL →L[ℝ] ℝ :=
  ({ toFun := edp079CurvatureIndurationPairing hL c u
     map_add' := by
       intro x y
       have heq : edp079KelvinVoigtIndurationTest hL 1 (x + y) =
           edp079KelvinVoigtIndurationTest hL 1 x +
             edp079KelvinVoigtIndurationTest hL 1 y := by
         simp only [edp079KelvinVoigtIndurationTest, one_smul, ← map_add]
         congr 1
         apply WithLp.ofLp_injective 2
         simp
       simp only [edp079CurvatureIndurationPairing, heq,
         edp079_spectral_induration_pairing_add_test]
     map_smul' := by
       intro a x
       have heq : edp079KelvinVoigtIndurationTest hL 1 (a • x) =
           a • edp079KelvinVoigtIndurationTest hL 1 x := by
         simp only [edp079KelvinVoigtIndurationTest, one_smul, ← map_smul]
         congr 1
         apply WithLp.ofLp_injective 2
         simp
       simp only [edp079CurvatureIndurationPairing, heq,
         edp079_spectral_induration_pairing_smul_test, RingHom.id_apply,
         smul_eq_mul] } :
    edp079H02CurvatureCompletion hL →ₗ[ℝ] ℝ).mkContinuous
      (2 * |c| * L * ‖u‖ ^ 3)
      (fun φ => by
        change |edp079CurvatureIndurationPairing hL c u φ| ≤ _
        exact edp079_curvature_induration_pairing_bound hL c u φ)

theorem edp079_curvature_induration_force_norm_le {L : ℝ} (hL : 0 < L)
    (c : ℝ) (u : edp079H02CurvatureCompletion hL) :
    ‖edp079CurvatureIndurationForce hL c u‖ ≤ 2 * |c| * L * ‖u‖ ^ 3 := by
  unfold edp079CurvatureIndurationForce
  apply LinearMap.mkContinuous_norm_le
  positivity

#print axioms edp079_curvature_induration_pairing_bound
#print axioms edp079_curvature_induration_force_norm_le

end EDP079

module

public import MCDS.EDP079StationaryForcedP10
public import MCDS.EDP079IntrinsicIndurationRegularityP9

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace EDP079

/-- The stationary polynomial as a regular clamped spatial test. -/
def edp079StationaryClampedTest (L a : ℝ) : EDP079RegularClampedTest L where
  phi := edp079StationaryU L a
  phix := edp079StationaryP L a
  phixx := edp079StationaryW L a
  phi_continuousOn := (continuous_iff_continuousAt.mpr
    (fun x => (edp079_stationary_derivatives L a x).1.continuousAt)).continuousOn
  phix_continuousOn := (continuous_iff_continuousAt.mpr
    (fun x => (edp079_stationary_derivatives L a x).2.1.continuousAt)).continuousOn
  phixx_continuousOn := (continuous_iff_continuousAt.mpr
    (fun x => (edp079_stationary_derivatives L a x).2.2.1.continuousAt)).continuousOn
  hasDerivAt_phi := fun x => (edp079_stationary_derivatives L a x).1
  hasDerivAt_phix := fun x => (edp079_stationary_derivatives L a x).2.1
  phi_zero_left := (edp079_stationary_clamped L a).1
  phi_zero_right := (edp079_stationary_clamped L a).2.1
  phix_zero_left := (edp079_stationary_clamped L a).2.2.1
  phix_zero_right := (edp079_stationary_clamped L a).2.2.2

/-- The stationary polynomial gives a nonzero quartic-energy spectral state
for every positive length and bending normalization and nonzero `c`. -/
theorem edp079_stationary_spectral_induration_energy_ne_zero
    {L ε c : ℝ} (hL : 0 < L) (hε : 0 < ε) (hc : c ≠ 0) :
    edp079SpectralIndurationEnergy (ε := ε) hL c
      (edp079SpectralRegularTestState (ε := ε) hL (edp079StationaryClampedTest L 1)) ≠ 0 := by
  let φ := edp079StationaryClampedTest L 1
  let X := edp079SpectralRegularTestState (ε := ε) hL φ
  have hproj := edp079_spectral_regular_test_projections_ae hL hε φ
  have hP : Continuous (edp079StationaryP L 1) :=
    continuous_iff_continuousAt.mpr
      (fun x => (edp079_stationary_derivatives L 1 x).2.1.continuousAt)
  have hW : Continuous (edp079StationaryW L 1) :=
    continuous_iff_continuousAt.mpr
      (fun x => (edp079_stationary_derivatives L 1 x).2.2.1.continuousAt)
  have hpos : 0 < ∫ x in (0 : ℝ)..L,
      (edp079StationaryP L 1 x) ^ 2 * (edp079StationaryW L 1 x) ^ 2 := by
    apply intervalIntegral.integral_pos hL ((hP.pow 2).mul (hW.pow 2)).continuousOn
    · intro x _
      change 0 ≤ (edp079StationaryP L 1 x) ^ 2 * (edp079StationaryW L 1 x) ^ 2
      positivity
    · refine ⟨L / 4, ⟨by linarith, by linarith⟩, ?_⟩
      change 0 < (edp079StationaryP L 1 (L / 4)) ^ 2 *
        (edp079StationaryW L 1 (L / 4)) ^ 2
      have hp : edp079StationaryP L 1 (L / 4) = 3 * L ^ 3 / 16 := by
        simp only [edp079StationaryP]
        ring
      have hw : edp079StationaryW L 1 (L / 4) = -(L ^ 2 / 4) := by
        simp only [edp079StationaryW]
        ring
      rw [hp, hw]
      exact mul_pos (sq_pos_of_pos (by positivity))
        (sq_pos_of_neg (by
          have h : 0 < L ^ 2 / 4 := by positivity
          linarith))
  have heq : (∫ x, (edp079SpectralSlopeBounded (ε := ε) hL X x) ^ 2 *
      (((edp079SpectralCurvature (ε := ε) hL X :
        edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x) ^ 2
      ∂edp079P4SpaceMeasure L) =
      ∫ x, (edp079StationaryP L 1 x) ^ 2 * (edp079StationaryW L 1 x) ^ 2
        ∂edp079P4SpaceMeasure L := by
    apply integral_congr_ae
    filter_upwards [hproj] with x hx
    rw [← hx.1, ← hx.2]
    rfl
  have hpos' : 0 < ∫ x, (edp079StationaryP L 1 x) ^ 2 *
      (edp079StationaryW L 1 x) ^ 2 ∂edp079P4SpaceMeasure L := by
    change 0 < ∫ x in Set.Icc (0 : ℝ) L,
      (edp079StationaryP L 1 x) ^ 2 * (edp079StationaryW L 1 x) ^ 2
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le]
    exact hpos
  change c / 2 * (∫ x, (edp079SpectralSlopeBounded (ε := ε) hL X x) ^ 2 *
      (((edp079SpectralCurvature (ε := ε) hL X :
        edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) x) ^ 2
      ∂edp079P4SpaceMeasure L) ≠ 0
  rw [heq]
  exact mul_ne_zero (div_ne_zero hc (by norm_num)) (ne_of_gt hpos')

/-- For every positive length and bending normalization, a nonzero cubic
induration coefficient rules out global Lipschitz continuity of the
intrinsic dual-valued force. -/
theorem edp079_spectral_induration_force_not_globally_lipschitz
    {L ε c : ℝ} (hL : 0 < L) (hε : 0 < ε) (hc : c ≠ 0) :
    ¬ ∃ K : ℝ≥0, LipschitzWith K (edp079SpectralIndurationTestForce (ε := ε) hL c) :=
  edp079_spectral_induration_force_not_globally_lipschitz_of_energy_ne_zero hL c
    (edp079SpectralRegularTestState (ε := ε) hL (edp079StationaryClampedTest L 1))
    (edp079_stationary_spectral_induration_energy_ne_zero hL hε hc)

#print axioms edp079StationaryClampedTest
#print axioms edp079_stationary_spectral_induration_energy_ne_zero
#print axioms edp079_spectral_induration_force_not_globally_lipschitz

end EDP079

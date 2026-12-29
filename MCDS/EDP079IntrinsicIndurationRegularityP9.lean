module

public import MCDS.EDP079IntrinsicIndurationP9
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

open Filter Asymptotics MeasureTheory
open scoped Topology BoundedContinuousFunction NNReal InnerProductSpace Real lp

namespace EDP079

private noncomputable def indurationMixedIntegral {L : ℝ}
    (p q : ℝ →ᵇ ℝ) (w v : Lp ℝ 2 (edp079P4SpaceMeasure L)) : ℝ :=
  ∫ x, (p x * q x) * (w x * v x) ∂edp079P4SpaceMeasure L

private theorem indurationMixed_integrable {L : ℝ}
    (p q : ℝ →ᵇ ℝ) (w v : Lp ℝ 2 (edp079P4SpaceMeasure L)) :
    Integrable (fun x => (p x * q x) * (w x * v x)) (edp079P4SpaceMeasure L) :=
  edp079_integrable_bounded_mul_L2_mul p q w v

private theorem indurationMixed_bound {L : ℝ}
    (p q : ℝ →ᵇ ℝ) (w v : Lp ℝ 2 (edp079P4SpaceMeasure L)) :
    |indurationMixedIntegral p q w v| ≤ ‖p‖ * ‖q‖ * ‖w‖ * ‖v‖ := by
  have h := edp079_integral_bounded_mul_L2_le (p * q) w v
  calc
    _ ≤ ‖p * q‖ * ‖w‖ * ‖v‖ := by
      simpa [indurationMixedIntegral] using h
    _ ≤ _ := by
      gcongr
      exact norm_mul_le p q

private theorem indurationMixed_sub_first {L : ℝ}
    (p q r : ℝ →ᵇ ℝ) (w v : Lp ℝ 2 (edp079P4SpaceMeasure L)) :
    indurationMixedIntegral (p - q) r w v =
      indurationMixedIntegral p r w v - indurationMixedIntegral q r w v := by
  unfold indurationMixedIntegral
  rw [← integral_sub (indurationMixed_integrable p r w v)
    (indurationMixed_integrable q r w v)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [FunLike.coe_sub, Pi.sub_apply]
  ring

private theorem indurationMixed_sub_second {L : ℝ}
    (p q r : ℝ →ᵇ ℝ) (w v : Lp ℝ 2 (edp079P4SpaceMeasure L)) :
    indurationMixedIntegral p (q - r) w v =
      indurationMixedIntegral p q w v - indurationMixedIntegral p r w v := by
  unfold indurationMixedIntegral
  rw [← integral_sub (indurationMixed_integrable p q w v)
    (indurationMixed_integrable p r w v)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [FunLike.coe_sub, Pi.sub_apply]
  ring

private theorem indurationMixed_sub_third {L : ℝ}
    (p q : ℝ →ᵇ ℝ) (w z v : Lp ℝ 2 (edp079P4SpaceMeasure L)) :
    indurationMixedIntegral p q (w - z) v =
      indurationMixedIntegral p q w v - indurationMixedIntegral p q z v := by
  unfold indurationMixedIntegral
  rw [← integral_sub (indurationMixed_integrable p q w v)
    (indurationMixed_integrable p q z v)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub w z] with x hx
  rw [hx]
  simp only [Pi.sub_apply]
  ring

private theorem indurationMixed_sub_fourth {L : ℝ}
    (p q : ℝ →ᵇ ℝ) (w z v : Lp ℝ 2 (edp079P4SpaceMeasure L)) :
    indurationMixedIntegral p q v (w - z) =
      indurationMixedIntegral p q v w - indurationMixedIntegral p q v z := by
  unfold indurationMixedIntegral
  rw [← integral_sub (indurationMixed_integrable p q v w)
    (indurationMixed_integrable p q v z)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub w z] with x hx
  rw [hx]
  simp only [Pi.sub_apply]
  ring

/-- A six-term telescoping estimate for the two quartic-density
variations. -/
private theorem indurationMixed_difference {L : ℝ}
    (p q r : ℝ →ᵇ ℝ) (w z v : Lp ℝ 2 (edp079P4SpaceMeasure L)) :
    |indurationMixedIntegral p r w w + indurationMixedIntegral p p w v -
        indurationMixedIntegral q r z z - indurationMixedIntegral q q z v| ≤
      ‖p - q‖ * ‖r‖ * ‖w‖ * ‖w‖ +
      ‖q‖ * ‖r‖ * ‖w - z‖ * ‖w‖ +
      ‖q‖ * ‖r‖ * ‖z‖ * ‖w - z‖ +
      ‖p - q‖ * ‖p‖ * ‖w‖ * ‖v‖ +
      ‖q‖ * ‖p - q‖ * ‖w‖ * ‖v‖ +
      ‖q‖ * ‖q‖ * ‖w - z‖ * ‖v‖ := by
  have hexp :
      indurationMixedIntegral p r w w + indurationMixedIntegral p p w v -
          indurationMixedIntegral q r z z - indurationMixedIntegral q q z v =
        indurationMixedIntegral (p - q) r w w +
        indurationMixedIntegral q r (w - z) w +
        indurationMixedIntegral q r z (w - z) +
        indurationMixedIntegral (p - q) p w v +
        indurationMixedIntegral q (p - q) w v +
        indurationMixedIntegral q q (w - z) v := by
    rw [indurationMixed_sub_first, indurationMixed_sub_third,
      indurationMixed_sub_fourth, indurationMixed_sub_first,
      indurationMixed_sub_second, indurationMixed_sub_third]
    ring
  rw [hexp]
  have h1 := indurationMixed_bound (p - q) r w w
  have h2 := indurationMixed_bound q r (w - z) w
  have h3 := indurationMixed_bound q r z (w - z)
  have h4 := indurationMixed_bound (p - q) p w v
  have h5 := indurationMixed_bound q (p - q) w v
  have h6 := indurationMixed_bound q q (w - z) v
  calc
    _ ≤ |indurationMixedIntegral (p - q) r w w| +
        |indurationMixedIntegral q r (w - z) w| +
        |indurationMixedIntegral q r z (w - z)| +
        |indurationMixedIntegral (p - q) p w v| +
        |indurationMixedIntegral q (p - q) w v| +
        |indurationMixedIntegral q q (w - z) v| := by
      have ha := abs_add_le (indurationMixedIntegral (p - q) r w w)
        (indurationMixedIntegral q r (w - z) w)
      have hb := abs_add_le
        (indurationMixedIntegral (p - q) r w w + indurationMixedIntegral q r (w - z) w)
        (indurationMixedIntegral q r z (w - z))
      have hc := abs_add_le
        (indurationMixedIntegral (p - q) r w w + indurationMixedIntegral q r (w - z) w +
          indurationMixedIntegral q r z (w - z))
        (indurationMixedIntegral (p - q) p w v)
      have hd := abs_add_le
        (indurationMixedIntegral (p - q) r w w + indurationMixedIntegral q r (w - z) w +
          indurationMixedIntegral q r z (w - z) + indurationMixedIntegral (p - q) p w v)
        (indurationMixedIntegral q (p - q) w v)
      have he := abs_add_le
        (indurationMixedIntegral (p - q) r w w + indurationMixedIntegral q r (w - z) w +
          indurationMixedIntegral q r z (w - z) + indurationMixedIntegral (p - q) p w v +
          indurationMixedIntegral q (p - q) w v)
        (indurationMixedIntegral q q (w - z) v)
      linarith
    _ ≤ _ := by linarith

/-- Uniform Lipschitz estimate for the induration pairing on a phase
ball, without assuming fourth-order spatial regularity. -/
theorem edp079_spectral_induration_pairing_lipschitz_on_ball
    {L ε R : ℝ} (hL : 0 < L) (c : ℝ) (X Z Y : SpectralPhaseSpace)
    (hX : ‖X‖ ≤ R) (hZ : ‖Z‖ ≤ R) :
    |edp079SpectralIndurationPairing (ε := ε) hL c X Y -
        edp079SpectralIndurationPairing (ε := ε) hL c Z Y| ≤
      6 * |c| * L * ((Real.sqrt ε)⁻¹) ^ 4 * R ^ 2 * ‖X - Z‖ * ‖Y‖ := by
  let a := (Real.sqrt ε)⁻¹
  let b := Real.sqrt L
  let p := edp079SpectralSlopeBounded (ε := ε) hL X
  let q := edp079SpectralSlopeBounded (ε := ε) hL Z
  let r := edp079SpectralSlopeBounded (ε := ε) hL Y
  let w : Lp ℝ 2 (edp079P4SpaceMeasure L) :=
    (edp079SpectralCurvature (ε := ε) hL X : edp079H02CurvatureCompletion hL)
  let z : Lp ℝ 2 (edp079P4SpaceMeasure L) :=
    (edp079SpectralCurvature (ε := ε) hL Z : edp079H02CurvatureCompletion hL)
  let v : Lp ℝ 2 (edp079P4SpaceMeasure L) :=
    (edp079SpectralCurvature (ε := ε) hL Y : edp079H02CurvatureCompletion hL)
  have ha : 0 ≤ a := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hR : 0 ≤ R := (norm_nonneg X).trans hX
  have hw : ‖w‖ ≤ a * R := by
    exact (edp079_spectral_curvature_norm_le_phase hL X).trans
      (mul_le_mul_of_nonneg_left hX ha)
  have hz : ‖z‖ ≤ a * R := by
    exact (edp079_spectral_curvature_norm_le_phase hL Z).trans
      (mul_le_mul_of_nonneg_left hZ ha)
  have hv : ‖v‖ ≤ a * ‖Y‖ := edp079_spectral_curvature_norm_le_phase hL Y
  have hp : ‖p‖ ≤ b * a * R := by
    calc
      _ ≤ b * ‖w‖ := edp079_spectral_slope_bounded_norm_le_curvature hL X
      _ ≤ b * (a * R) := mul_le_mul_of_nonneg_left hw hb
      _ = _ := by ring
  have hq : ‖q‖ ≤ b * a * R := by
    calc
      _ ≤ b * ‖z‖ := edp079_spectral_slope_bounded_norm_le_curvature hL Z
      _ ≤ b * (a * R) := mul_le_mul_of_nonneg_left hz hb
      _ = _ := by ring
  have hr : ‖r‖ ≤ b * a * ‖Y‖ := by
    calc
      _ ≤ b * ‖v‖ := edp079_spectral_slope_bounded_norm_le_curvature hL Y
      _ ≤ b * (a * ‖Y‖) := mul_le_mul_of_nonneg_left hv hb
      _ = _ := by ring
  have hdp : ‖p - q‖ ≤ b * a * ‖X - Z‖ :=
    edp079_spectral_slope_bounded_difference_le hL X Z
  have hsub : edp079SpectralCurvature (ε := ε) hL (X - Z) =
      edp079SpectralCurvature (ε := ε) hL X -
        edp079SpectralCurvature (ε := ε) hL Z := by
    have hadd := edp079_spectral_curvature_add (ε := ε) hL (X - Z) Z
    rw [sub_add_cancel] at hadd
    exact eq_sub_iff_add_eq.mpr hadd.symm
  have heq : w - z =
      ((edp079SpectralCurvature (ε := ε) hL (X - Z) :
        edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) := by
    rw [hsub]
    rfl
  have hdw : ‖w - z‖ ≤ a * ‖X - Z‖ := by
    rw [heq]
    exact edp079_spectral_curvature_norm_le_phase hL (X - Z)
  have hbound := indurationMixed_difference p q r w z v
  have hsix :
      ‖p - q‖ * ‖r‖ * ‖w‖ * ‖w‖ +
      ‖q‖ * ‖r‖ * ‖w - z‖ * ‖w‖ +
      ‖q‖ * ‖r‖ * ‖z‖ * ‖w - z‖ +
      ‖p - q‖ * ‖p‖ * ‖w‖ * ‖v‖ +
      ‖q‖ * ‖p - q‖ * ‖w‖ * ‖v‖ +
      ‖q‖ * ‖q‖ * ‖w - z‖ * ‖v‖ ≤
        6 * b ^ 2 * a ^ 4 * R ^ 2 * ‖X - Z‖ * ‖Y‖ := by
    calc
      _ ≤ (b * a * ‖X - Z‖) * (b * a * ‖Y‖) * (a * R) * (a * R) +
          (b * a * R) * (b * a * ‖Y‖) * (a * ‖X - Z‖) * (a * R) +
          (b * a * R) * (b * a * ‖Y‖) * (a * R) * (a * ‖X - Z‖) +
          (b * a * ‖X - Z‖) * (b * a * R) * (a * R) * (a * ‖Y‖) +
          (b * a * R) * (b * a * ‖X - Z‖) * (a * R) * (a * ‖Y‖) +
          (b * a * R) * (b * a * R) * (a * ‖X - Z‖) * (a * ‖Y‖) := by
        gcongr
      _ = _ := by ring
  have hrepr :
      edp079SpectralIndurationPairing (ε := ε) hL c X Y -
          edp079SpectralIndurationPairing (ε := ε) hL c Z Y =
        c * (indurationMixedIntegral p r w w + indurationMixedIntegral p p w v -
          indurationMixedIntegral q r z z - indurationMixedIntegral q q z v) := by
    simp only [edp079SpectralIndurationPairing, indurationMixedIntegral, p, q, r, w, z, v,
      pow_two]
    ring
  have hb2 : b ^ 2 = L := Real.sq_sqrt hL.le
  rw [hrepr, abs_mul]
  calc
    _ ≤ |c| * (6 * b ^ 2 * a ^ 4 * R ^ 2 * ‖X - Z‖ * ‖Y‖) :=
      mul_le_mul_of_nonneg_left (hbound.trans hsix) (abs_nonneg c)
    _ = _ := by rw [hb2]; ring

/-- The phase-to-dual induration force is Lipschitz on every bounded
phase ball, with an explicit constant. -/
theorem edp079_spectral_induration_force_lipschitz_on_ball
    {L ε R : ℝ} (hL : 0 < L) (c : ℝ) (X Z : SpectralPhaseSpace)
    (hX : ‖X‖ ≤ R) (hZ : ‖Z‖ ≤ R) :
    ‖edp079SpectralIndurationTestForce (ε := ε) hL c X -
        edp079SpectralIndurationTestForce (ε := ε) hL c Z‖ ≤
      (6 * |c| * L * ((Real.sqrt ε)⁻¹) ^ 4 * R ^ 2) * ‖X - Z‖ := by
  have hR : 0 ≤ R := (norm_nonneg X).trans hX
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro Y
  simpa only [sub_apply, edp079_spectral_induration_test_force_apply,
    Real.norm_eq_abs, mul_assoc] using
    edp079_spectral_induration_pairing_lipschitz_on_ball hL c X Z Y hX hZ

/-- The Riesz representative inherits the same Lipschitz estimate. -/
theorem edp079_spectral_induration_gradient_lipschitz_on_ball
    {L ε R : ℝ} (hL : 0 < L) (c : ℝ) (X Z : SpectralPhaseSpace)
    (hX : ‖X‖ ≤ R) (hZ : ‖Z‖ ≤ R) :
    ‖edp079SpectralIndurationGradient (ε := ε) hL c X -
        edp079SpectralIndurationGradient (ε := ε) hL c Z‖ ≤
      (6 * |c| * L * ((Real.sqrt ε)⁻¹) ^ 4 * R ^ 2) * ‖X - Z‖ := by
  unfold edp079SpectralIndurationGradient
  rw [← map_sub, LinearIsometryEquiv.norm_map]
  exact edp079_spectral_induration_force_lipschitz_on_ball hL c X Z hX hZ

private theorem locallyLipschitz_of_ball_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f : E → F) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ (R : ℝ) (x y : E), ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖f x - f y‖ ≤ (K * R ^ 2) * ‖x - y‖) :
    LocallyLipschitz f := by
  intro x
  let R := ‖x‖ + 1
  let K' : ℝ≥0 := ⟨K * R ^ 2, mul_nonneg hK (sq_nonneg R)⟩
  refine ⟨K', Metric.ball 0 R, ?_, ?_⟩
  · apply Metric.isOpen_ball.mem_nhds
    simp [Metric.mem_ball, dist_zero_right, R]
  · apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    have hy' : ‖y‖ ≤ R := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hy)
    have hz' : ‖z‖ ≤ R := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hz)
    have hk : (K' : ℝ) = K * R ^ 2 := NNReal.coe_mk _ _
    rw [dist_eq_norm, dist_eq_norm, hk]
    exact h R y z hy' hz'

/-- Local Lipschitz regularity of the nonlinear force on the entire
finite-energy phase space. -/
theorem edp079_spectral_induration_force_locallyLipschitz {L ε : ℝ}
    (hL : 0 < L) (c : ℝ) :
    LocallyLipschitz (edp079SpectralIndurationTestForce (ε := ε) hL c) := by
  apply locallyLipschitz_of_ball_bound _
    (6 * |c| * L * ((Real.sqrt ε)⁻¹) ^ 4) (by positivity)
  intro R X Z hX hZ
  exact edp079_spectral_induration_force_lipschitz_on_ball hL c X Z hX hZ

theorem edp079_spectral_induration_gradient_locallyLipschitz {L ε : ℝ}
    (hL : 0 < L) (c : ℝ) :
    LocallyLipschitz (edp079SpectralIndurationGradient (ε := ε) hL c) := by
  apply locallyLipschitz_of_ball_bound _
    (6 * |c| * L * ((Real.sqrt ε)⁻¹) ^ 4) (by positivity)
  intro R X Z hX hZ
  exact edp079_spectral_induration_gradient_lipschitz_on_ball hL c X Z hX hZ

/-- Quadratic remainder for the quartic energy on the finite-energy phase.
The estimate uses the derivative along lines and the Lipschitz bound on
the force; it does not assume differentiability of a solution. -/
theorem edp079_spectral_induration_energy_remainder
    {L ε : ℝ} (hL : 0 < L) (c : ℝ) (X Y : SpectralPhaseSpace)
    (hY : ‖Y‖ ≤ 1) :
    ‖edp079SpectralIndurationEnergy (ε := ε) hL c (X + Y) -
        edp079SpectralIndurationEnergy (ε := ε) hL c X -
        edp079SpectralIndurationTestForce (ε := ε) hL c X Y‖ ≤
      (6 * |c| * L * ((Real.sqrt ε)⁻¹) ^ 4 * (‖X‖ + 1) ^ 2) * ‖Y‖ ^ 2 := by
  let F := edp079SpectralIndurationTestForce (ε := ε) hL c
  let E := edp079SpectralIndurationEnergy (ε := ε) hL c
  let K := 6 * |c| * L * ((Real.sqrt ε)⁻¹) ^ 4 * (‖X‖ + 1) ^ 2
  let g : ℝ → ℝ := fun t => E (X + t • Y) - t * F X Y
  have hg (t : ℝ) :
      HasDerivAt g (F (X + t • Y) Y - F X Y) t := by
    have hd := edp079_spectral_induration_energy_derivative_on_line (ε := ε) hL c X Y t
    have ht := (hasDerivAt_id t).mul_const (F X Y)
    convert hd.sub ht using 1
    · ext s
      rfl
    · simp [F]
  have hb (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
      ‖F (X + t • Y) Y - F X Y‖ ≤ K * ‖Y‖ ^ 2 := by
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2.le
    have htY : ‖t • Y‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
      nlinarith [norm_nonneg Y]
    have hXY : ‖X + t • Y‖ ≤ ‖X‖ + 1 := by
      calc
        _ ≤ ‖X‖ + ‖t • Y‖ := norm_add_le X (t • Y)
        _ ≤ _ := by gcongr
    have hX : ‖X‖ ≤ ‖X‖ + 1 := by linarith
    have hp := edp079_spectral_induration_pairing_lipschitz_on_ball
      (ε := ε) hL c (X + t • Y) X Y hXY hX
    have hdist : ‖X + t • Y - X‖ ≤ ‖Y‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
      nlinarith [norm_nonneg Y]
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hp' : ‖F (X + t • Y) Y - F X Y‖ ≤ K * ‖X + t • Y - X‖ * ‖Y‖ := by
      simpa only [F, edp079_spectral_induration_test_force_apply, Real.norm_eq_abs, K] using hp
    calc
      _ ≤ K * ‖X + t • Y - X‖ * ‖Y‖ := hp'
      _ ≤ K * ‖Y‖ * ‖Y‖ := by gcongr
      _ = K * ‖Y‖ ^ 2 := by ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hg t).hasDerivWithinAt) hb
  simpa [g, E, F, K, sub_sub, add_comm] using h

/-- The quartic induration energy is Fréchet differentiable at every
finite-energy spectral state, with the established intrinsic test force
as its derivative. -/
theorem edp079_spectral_induration_energy_hasFDerivAt
    {L ε : ℝ} (hL : 0 < L) (c : ℝ) (X : SpectralPhaseSpace) :
    HasFDerivAt (edp079SpectralIndurationEnergy (ε := ε) hL c)
      (edp079SpectralIndurationTestForce (ε := ε) hL c X) X := by
  let K := 6 * |c| * L * ((Real.sqrt ε)⁻¹) ^ 4 * (‖X‖ + 1) ^ 2
  have hb : (fun Y : SpectralPhaseSpace =>
      edp079SpectralIndurationEnergy (ε := ε) hL c (X + Y) -
        edp079SpectralIndurationEnergy (ε := ε) hL c X -
        edp079SpectralIndurationTestForce (ε := ε) hL c X Y)
      =O[𝓝 0] (fun Y : SpectralPhaseSpace => ‖Y‖ ^ 2) := by
    apply IsBigO.of_bound K
    filter_upwards [Metric.ball_mem_nhds (0 : SpectralPhaseSpace) zero_lt_one] with Y hY
    have hY' : ‖Y‖ ≤ 1 := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hY)
    simpa [K, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖Y‖)] using
      edp079_spectral_induration_energy_remainder (ε := ε) hL c X Y hY'
  have ho := hb.trans_isLittleO (isLittleO_norm_pow_id (by norm_num : 1 < 2))
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  exact ho

/-- Quadratic free energy plus quartic induration energy. Potential energy
and external work are not included. -/
noncomputable def edp079SpectralMechanicalEnergy {L ε : ℝ} (hL : 0 < L)
    (c : ℝ) (X : SpectralPhaseSpace) : ℝ :=
  ‖X‖ ^ 2 / 2 + edp079SpectralIndurationEnergy (ε := ε) hL c X

/-- The quadratic-energy power is the convergent sum of all normalized
modal power contributions. -/
theorem edp079_spectral_phase_power_hasSum (X V : SpectralPhaseSpace) :
    HasSum (fun k : ℕ => X.fst k * V.fst k + X.snd k * V.snd k)
      ⟪X, V⟫_ℝ := by
  rw [WithLp.prod_inner_apply]
  convert (lp.hasSum_inner (𝕜 := ℝ) X.fst V.fst).add
      (lp.hasSum_inner (𝕜 := ℝ) X.snd V.snd) using 1
  · funext k
    simp only [Real.inner_apply]
  · simp only [WithLp.ofLp_fst, WithLp.ofLp_snd]

/-- Exact infinite-dimensional chain rule for a strongly differentiable
phase trajectory. No PDE or strong differentiability of a weak solution
is assumed or inferred here. -/
theorem edp079_spectral_mechanical_energy_hasDerivAt
    {L ε : ℝ} (hL : 0 < L) (c : ℝ)
    (X : ℝ → SpectralPhaseSpace) (t : ℝ) (V : SpectralPhaseSpace)
    (hX : HasDerivAt X V t) :
    HasDerivAt (fun s => edp079SpectralMechanicalEnergy (ε := ε) hL c (X s))
      (⟪X t, V⟫_ℝ + edp079SpectralIndurationTestForce (ε := ε) hL c (X t) V) t := by
  have hq := hX.norm_sq.div_const 2
  have hi := (edp079_spectral_induration_energy_hasFDerivAt (ε := ε) hL c (X t)).comp_hasDerivAt t hX
  convert hq.add hi using 1
  · ext s
    rfl
  · ring

/-- The mechanical energy has a locally Lipschitz first derivative. -/
theorem edp079_spectral_mechanical_energy_contDiff
    {L ε : ℝ} (hL : 0 < L) (c : ℝ) :
    ContDiff ℝ 1 (edp079SpectralMechanicalEnergy (ε := ε) hL c) := by
  have hi : ContDiff ℝ 1 (edp079SpectralIndurationEnergy (ε := ε) hL c) :=
    contDiff_one_iff_hasFDerivAt.mpr ⟨_,
      (edp079_spectral_induration_force_locallyLipschitz (ε := ε) hL c).continuous,
      edp079_spectral_induration_energy_hasFDerivAt hL c⟩
  unfold edp079SpectralMechanicalEnergy
  exact ((contDiff_norm_sq ℝ).div_const 2).add hi

/-- Composition with a locally Lipschitz map preserves absolute continuity
on a compact time interval. -/
theorem edp079_absoluteContinuous_comp_locallyLipschitz
    {E F : Type*} [SeminormedAddCommGroup E] [PseudoMetricSpace F]
    {X : ℝ → E} {G : E → F} {a b : ℝ}
    (hX : AbsolutelyContinuousOnInterval X a b) (hG : LocallyLipschitz G) :
    AbsolutelyContinuousOnInterval (G ∘ X) a b := by
  let S := X '' Set.uIcc a b
  have hS : IsCompact S := isCompact_uIcc.image_of_continuousOn hX.continuousOn
  have hGS : LocallyLipschitzOn S G := hG.locallyLipschitzOn
  obtain ⟨K, hK⟩ := hGS.exists_lipschitzOnWith_of_compact hS
  rw [absolutelyContinuousOnInterval_iff] at hX ⊢
  intro η hη
  obtain ⟨δ, hδ, hd⟩ := hX (η / ((K : ℝ) + 1)) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro I hI hsmall
  have hs : (∑ i ∈ Finset.range I.1, dist ((G ∘ X) (I.2 i).1) ((G ∘ X) (I.2 i).2)) ≤
      (K : ℝ) * ∑ i ∈ Finset.range I.1, dist (X (I.2 i).1) (X (I.2 i).2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    exact hK.dist_le_mul _ ⟨_, (hI.1 i hi).1, rfl⟩ _ ⟨_, (hI.1 i hi).2, rfl⟩
  have hx := hd I hI hsmall
  have hk : 0 ≤ (K : ℝ) := K.coe_nonneg
  have hsum : 0 ≤ ∑ i ∈ Finset.range I.1, dist (X (I.2 i).1) (X (I.2 i).2) :=
    Finset.sum_nonneg fun _ _ => dist_nonneg
  have hp := mul_lt_mul_of_pos_left hx (show 0 < (K : ℝ) + 1 by positivity)
  have heq : ((K : ℝ) + 1) * (η / ((K : ℝ) + 1)) = η := by field_simp
  nlinarith

/-- An absolutely continuous phase with an almost-everywhere phase
derivative satisfies the mechanical energy chain rule. This does not
assert that a weak Galerkin limit has this strong phase regularity. -/
theorem edp079_spectral_mechanical_energy_ac_balance
    {L ε : ℝ} (hL : 0 < L) (c : ℝ)
    (X V : ℝ → SpectralPhaseSpace) (a b : ℝ)
    (hX : AbsolutelyContinuousOnInterval X a b)
    (hd : ∀ᵐ t, t ∈ Set.uIcc a b → HasDerivAt X (V t) t) :
    edp079SpectralMechanicalEnergy (ε := ε) hL c (X b) -
        edp079SpectralMechanicalEnergy (ε := ε) hL c (X a) =
      ∫ t in a..b, ⟪X t, V t⟫_ℝ +
        edp079SpectralIndurationTestForce (ε := ε) hL c (X t) (V t) := by
  have he := edp079_absoluteContinuous_comp_locallyLipschitz hX
    (edp079_spectral_mechanical_energy_contDiff (ε := ε) hL c).locallyLipschitz
  have hi := he.integral_deriv_eq_sub
  symm
  calc
    _ = ∫ t in a..b, deriv (fun s =>
        edp079SpectralMechanicalEnergy (ε := ε) hL c (X s)) t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hd] with t ht ht'
      exact (edp079_spectral_mechanical_energy_hasDerivAt hL c X t (V t)
        (ht (Set.uIoc_subset_uIcc ht'))).deriv.symm
    _ = _ := hi

/-- A Bochner-integral phase has an absolutely continuous representative,
including both endpoint traces. -/
theorem edp079_absoluteContinuous_bochner_primitive
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {V : ℝ → E} {a b : ℝ} (hV : IntervalIntegrable V volume a b) :
    AbsolutelyContinuousOnInterval (fun t => ∫ s in a..t, V s) a b := by
  let N : ℝ → ℝ := fun t => ∫ s in a..t, ‖V s‖
  have hN : AbsolutelyContinuousOnInterval N a b :=
    hV.norm.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hdist (s t : ℝ) (hs : s ∈ Set.uIcc a b) (ht : t ∈ Set.uIcc a b) :
      dist (∫ r in a..s, V r) (∫ r in a..t, V r) ≤ dist (N s) (N t) := by
    have hsV := hV.mono_set (Set.uIcc_subset_uIcc_left hs)
    have htV := hV.mono_set (Set.uIcc_subset_uIcc_left ht)
    rw [dist_eq_norm, intervalIntegral.integral_interval_sub_left hsV htV]
    change ‖∫ r in t..s, V r‖ ≤ |N s - N t|
    dsimp [N]
    rw [intervalIntegral.integral_interval_sub_left hsV.norm htV.norm]
    exact intervalIntegral.norm_integral_le_abs_integral_norm
  rw [absolutelyContinuousOnInterval_iff] at hN ⊢
  intro η hη
  obtain ⟨δ, hδ, hd⟩ := hN η hη
  refine ⟨δ, hδ, ?_⟩
  intro I hI hsmall
  exact (Finset.sum_le_sum fun i hi =>
    hdist _ _ (hI.1 i hi).1 (hI.1 i hi).2).trans_lt (hd I hI hsmall)

/-- A phase given by a Bochner primitive has the initial trace and obeys
the mechanical chain rule for an integrable phase rate. -/
theorem edp079_spectral_mechanical_energy_primitive_balance
    {L ε : ℝ} (hL : 0 < L) (c : ℝ)
    (Z : SpectralPhaseSpace) (V : ℝ → SpectralPhaseSpace) (a b : ℝ)
    (hV : IntervalIntegrable V volume a b) :
    let X := fun t => Z + ∫ s in a..t, V s
    X a = Z ∧ ContinuousOn X (Set.uIcc a b) ∧
      edp079SpectralMechanicalEnergy (ε := ε) hL c (X b) -
        edp079SpectralMechanicalEnergy (ε := ε) hL c (X a) =
      ∫ t in a..b, ⟪X t, V t⟫_ℝ +
        edp079SpectralIndurationTestForce (ε := ε) hL c (X t) (V t) := by
  let X := fun t => Z + ∫ s in a..t, V s
  have hX : AbsolutelyContinuousOnInterval X a b :=
    (contDiffOn_const (c := Z)).absolutelyContinuousOnInterval.add
      (edp079_absoluteContinuous_bochner_primitive hV)
  refine ⟨by simp, hX.continuousOn, ?_⟩
  apply edp079_spectral_mechanical_energy_ac_balance hL c X V a b hX
  filter_upwards [hV.ae_hasDerivAt_integral] with t ht ht'
  exact (ht ht' a (by simp)).const_add Z

#print axioms edp079_absoluteContinuous_bochner_primitive
#print axioms edp079_spectral_mechanical_energy_primitive_balance
#print axioms edp079_spectral_mechanical_energy_contDiff
#print axioms edp079_absoluteContinuous_comp_locallyLipschitz
#print axioms edp079_spectral_mechanical_energy_ac_balance

/-- Integrated exact balance under strong phase differentiability and
explicit integrability of the resulting power. Identifying that power
with EDP forcing, transport, potential and dissipation requires further
equations and domain hypotheses. -/
theorem edp079_spectral_mechanical_energy_integrated
    {L ε : ℝ} (hL : 0 < L) (c : ℝ)
    (X V : ℝ → SpectralPhaseSpace) (a b : ℝ)
    (hX : ∀ t ∈ Set.uIcc a b, HasDerivAt X (V t) t)
    (hint : IntervalIntegrable (fun t =>
      ⟪X t, V t⟫_ℝ + edp079SpectralIndurationTestForce (ε := ε) hL c (X t) (V t))
      volume a b) :
    edp079SpectralMechanicalEnergy (ε := ε) hL c (X b) -
        edp079SpectralMechanicalEnergy (ε := ε) hL c (X a) =
      ∫ t in a..b, ⟪X t, V t⟫_ℝ +
        edp079SpectralIndurationTestForce (ε := ε) hL c (X t) (V t) := by
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => edp079_spectral_mechanical_energy_hasDerivAt hL c X t (V t) (hX t ht)) hint

/-- For a continuously differentiable phase trajectory, integrability of
the power follows from the locally Lipschitz induration force. -/
theorem edp079_spectral_mechanical_energy_C1_balance
    {L ε : ℝ} (hL : 0 < L) (c : ℝ)
    (X V : ℝ → SpectralPhaseSpace) (a b : ℝ)
    (hX : ∀ t, HasDerivAt X (V t) t) (hV : Continuous V) :
    edp079SpectralMechanicalEnergy (ε := ε) hL c (X b) -
        edp079SpectralMechanicalEnergy (ε := ε) hL c (X a) =
      ∫ t in a..b, ⟪X t, V t⟫_ℝ +
        edp079SpectralIndurationTestForce (ε := ε) hL c (X t) (V t) := by
  have hXc : Continuous X := continuous_iff_continuousAt.2 fun t => (hX t).continuousAt
  have hFc := (edp079_spectral_induration_force_locallyLipschitz (ε := ε) hL c).continuous
  have hp : Continuous (fun t =>
      ⟪X t, V t⟫_ℝ + edp079SpectralIndurationTestForce (ε := ε) hL c (X t) (V t)) :=
    (hXc.inner hV).add ((hFc.comp hXc).clm_apply hV)
  exact edp079_spectral_mechanical_energy_integrated hL c X V a b
    (fun t _ => hX t) (hp.intervalIntegrable a b)

/-- Affine phase paths witness the non-vacuity of the regularity
assumptions; they are not asserted to solve EDP 079. -/
theorem edp079_spectral_mechanical_energy_affine_balance
    {L ε : ℝ} (hL : 0 < L) (c : ℝ)
    (Z Y : SpectralPhaseSpace) (a b : ℝ) :
    edp079SpectralMechanicalEnergy (ε := ε) hL c (Z + b • Y) -
        edp079SpectralMechanicalEnergy (ε := ε) hL c (Z + a • Y) =
      ∫ t in a..b, ⟪Z + t • Y, Y⟫_ℝ +
        edp079SpectralIndurationTestForce (ε := ε) hL c (Z + t • Y) Y := by
  apply edp079_spectral_mechanical_energy_C1_balance hL c
    (fun t => Z + t • Y) (fun _ => Y) a b
  · intro t
    convert (hasDerivAt_const t Z).add ((hasDerivAt_id t).smul_const Y) using 1
    · ext s
      rfl
    · simp
  · exact continuous_const

private theorem hasFDerivAt_zero_of_cubic_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (K : ℝ) (h : ∀ x, ‖f x‖ ≤ K * ‖x‖ ^ 3) :
    HasFDerivAt f (0 : E →L[ℝ] F) 0 := by
  have hzero : f 0 = 0 := by
    apply norm_eq_zero.mp
    apply le_antisymm
    · simpa using h 0
    · exact norm_nonneg _
  have hb : f =O[𝓝 0] (fun x : E => ‖x‖ ^ 3) := by
    apply IsBigO.of_bound K
    filter_upwards with x
    simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg x) 3)] using h x
  have ho : f =o[𝓝 0] (fun x : E => x) :=
    hb.trans_isLittleO (isLittleO_norm_pow_id (by norm_num : 1 < 3))
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simpa only [zero_add, hzero, sub_zero, zero_apply] using ho

/-- The intrinsic induration force has zero Fréchet derivative at the
zero phase. No regularity away from zero is asserted. -/
theorem edp079_spectral_induration_force_fderiv_zero {L ε : ℝ}
    (hL : 0 < L) (c : ℝ) :
    HasFDerivAt (edp079SpectralIndurationTestForce (ε := ε) hL c)
      (0 : SpectralPhaseSpace →L[ℝ] (SpectralPhaseSpace →L[ℝ] ℝ)) 0 :=
  hasFDerivAt_zero_of_cubic_bound _ _
    (edp079_spectral_induration_test_force_norm_le hL c)

/-- The Riesz representative also has vanishing linearization at the
zero phase. -/
theorem edp079_spectral_induration_gradient_fderiv_zero {L ε : ℝ}
    (hL : 0 < L) (c : ℝ) :
    HasFDerivAt (edp079SpectralIndurationGradient (ε := ε) hL c)
      (0 : SpectralPhaseSpace →L[ℝ] SpectralPhaseSpace) 0 :=
  hasFDerivAt_zero_of_cubic_bound _ _
    (edp079_spectral_induration_gradient_norm_le hL c)

/-- The weak induration pairing is cubic in its background state. -/
theorem edp079_spectral_induration_pairing_smul_state {L ε : ℝ}
    (hL : 0 < L) (c a : ℝ) (X Y : SpectralPhaseSpace) :
    edp079SpectralIndurationPairing (ε := ε) hL c (a • X) Y =
      a ^ 3 * edp079SpectralIndurationPairing (ε := ε) hL c X Y := by
  let w (Z : SpectralPhaseSpace) : Lp ℝ 2 (edp079P4SpaceMeasure L) :=
    (edp079SpectralCurvature (ε := ε) hL Z : edp079H02CurvatureCompletion hL)
  let v : Lp ℝ 2 (edp079P4SpaceMeasure L) :=
    (edp079SpectralCurvature (ε := ε) hL Y : edp079H02CurvatureCompletion hL)
  let A (Z : SpectralPhaseSpace) (x : ℝ) : ℝ :=
    (edp079SpectralSlopeBounded (ε := ε) hL Z x *
      edp079SpectralSlopeBounded (ε := ε) hL Y x) * (w Z x) ^ 2
  let B (Z : SpectralPhaseSpace) (x : ℝ) : ℝ :=
    (edp079SpectralSlopeBounded (ε := ε) hL Z x) ^ 2 * (w Z x * v x)
  have hw : w (a • X) = a • w X := by
    change ((edp079SpectralCurvature (ε := ε) hL (a • X) :
      edp079H02CurvatureCompletion hL) : Lp ℝ 2 (edp079P4SpaceMeasure L)) = _
    rw [edp079_spectral_curvature_smul]
    rfl
  have hwae : ∀ᵐ x ∂edp079P4SpaceMeasure L, w (a • X) x = a * w X x := by
    rw [hw]
    filter_upwards [Lp.coeFn_smul a (w X)] with x hx
    exact hx
  have hA : (∫ x, A (a • X) x ∂edp079P4SpaceMeasure L) =
      a ^ 3 * ∫ x, A X x ∂edp079P4SpaceMeasure L := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [edp079_spectral_slope_smul_ae hL a X, hwae] with x hs hwx
    dsimp only [A]
    rw [hs, hwx]
    ring
  have hB : (∫ x, B (a • X) x ∂edp079P4SpaceMeasure L) =
      a ^ 3 * ∫ x, B X x ∂edp079P4SpaceMeasure L := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [edp079_spectral_slope_smul_ae hL a X, hwae] with x hs hwx
    dsimp only [B]
    rw [hs, hwx]
    ring
  change c * ((∫ x, A (a • X) x ∂edp079P4SpaceMeasure L) +
      ∫ x, B (a • X) x ∂edp079P4SpaceMeasure L) =
    a ^ 3 * (c * ((∫ x, A X x ∂edp079P4SpaceMeasure L) +
      ∫ x, B X x ∂edp079P4SpaceMeasure L))
  rw [hA, hB]
  ring

/-- Cubic homogeneity as an equality in the continuous dual. -/
theorem edp079_spectral_induration_force_smul_state {L ε : ℝ}
    (hL : 0 < L) (c a : ℝ) (X : SpectralPhaseSpace) :
    edp079SpectralIndurationTestForce (ε := ε) hL c (a • X) =
      (a ^ 3) • edp079SpectralIndurationTestForce (ε := ε) hL c X := by
  ext Y
  simp only [smul_apply, smul_eq_mul,
    edp079_spectral_induration_test_force_apply,
    edp079_spectral_induration_pairing_smul_state]

private theorem not_lipschitz_of_nonzero_cubic_homogeneous
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (hscale : ∀ (a : ℝ) (x : E), f (a • x) = (a ^ 3) • f x)
    (x : E) (hx : f x ≠ 0) : ¬ ∃ K : ℝ≥0, LipschitzWith K f := by
  intro ⟨K, hK⟩
  have hf0 : f 0 = 0 := by
    simpa using hscale 0 x
  have hc : 0 < ‖f x‖ := norm_pos_iff.mpr hx
  let a : ℝ := ((K : ℝ) * ‖x‖) / ‖f x‖ + 1
  have ha1 : 1 ≤ a := by
    dsimp [a]
    have h := div_nonneg (mul_nonneg K.coe_nonneg (norm_nonneg x)) hc.le
    linarith
  have ha : 0 < a := by linarith
  have hac : a * ‖f x‖ = (K : ℝ) * ‖x‖ + ‖f x‖ := by
    dsimp [a]
    field_simp
  have hlip := hK.dist_le_mul (a • x) 0
  have hnorm : a ^ 3 * ‖f x‖ ≤ (K : ℝ) * (a * ‖x‖) := by
    simpa only [dist_eq_norm, hf0, sub_zero, hscale, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg ha.le 3), abs_of_pos ha] using hlip
  have hmul : a * (a ^ 2 * ‖f x‖) ≤ a * ((K : ℝ) * ‖x‖) := by
    nlinarith [hnorm]
  have hquad : a ^ 2 * ‖f x‖ ≤ (K : ℝ) * ‖x‖ :=
    le_of_mul_le_mul_left hmul ha
  have ha2 : a ≤ a ^ 2 := by
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha1)]
  have hcomp := mul_le_mul_of_nonneg_right ha2 hc.le
  linarith

/-- Whenever one state has nonzero quartic energy, the intrinsic cubic
dual-valued force cannot be globally Lipschitz on the full phase space. -/
theorem edp079_spectral_induration_force_not_globally_lipschitz_of_energy_ne_zero
    {L ε : ℝ} (hL : 0 < L) (c : ℝ) (X : SpectralPhaseSpace)
    (hE : edp079SpectralIndurationEnergy (ε := ε) hL c X ≠ 0) :
    ¬ ∃ K : ℝ≥0, LipschitzWith K (edp079SpectralIndurationTestForce (ε := ε) hL c) := by
  have hforce : edp079SpectralIndurationTestForce (ε := ε) hL c X ≠ 0 := by
    intro hzero
    have hpair := edp079_spectral_induration_pairing_diagonal (ε := ε) hL c X
    have hz : edp079SpectralIndurationPairing (ε := ε) hL c X X = 0 := by
      rw [← edp079_spectral_induration_test_force_apply, hzero]
      rfl
    apply hE
    linarith
  exact not_lipschitz_of_nonzero_cubic_homogeneous _
    (fun a x => edp079_spectral_induration_force_smul_state hL c a x) X hforce

/-- A globally Lipschitz representative in any normed space cannot produce
the nontrivial intrinsic force through a bounded linear embedding into the
dual. This applies to an `L²` representation only after its embedding and
the representation identity have separately been established. -/
theorem edp079_spectral_induration_representative_not_globally_lipschitz
    {L ε : ℝ} (hL : 0 < L) (c : ℝ) (X : SpectralPhaseSpace)
    (hE : edp079SpectralIndurationEnergy (ε := ε) hL c X ≠ 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] (SpectralPhaseSpace →L[ℝ] ℝ))
    (G : SpectralPhaseSpace → E)
    (hrep : ∀ Z, edp079SpectralIndurationTestForce (ε := ε) hL c Z = B (G Z)) :
    ¬ ∃ K : ℝ≥0, LipschitzWith K G := by
  intro ⟨K, hK⟩
  apply edp079_spectral_induration_force_not_globally_lipschitz_of_energy_ne_zero
    hL c X hE
  refine ⟨‖B‖₊ * K, ?_⟩
  have h := B.lipschitzWith.comp hK
  have heq : edp079SpectralIndurationTestForce (ε := ε) hL c = B ∘ G := by
    funext Z
    exact hrep Z
  rw [heq]
  exact h

/-- A concrete clamped spectral state has an exactly computed quartic
energy. Its displacement profile is `1 - cos x` on `[0, 2π]`. -/
theorem edp079_spectral_induration_energy_high_frequency_mode_zero (c : ℝ) :
    edp079SpectralIndurationEnergy (ε := 1) (by positivity : 0 < 2 * Real.pi) c
      (edp079SpectralRegularTestState (ε := 1) (by positivity : 0 < 2 * Real.pi)
        (edp079HighFrequencyMode 0)) = c * Real.pi / 8 := by
  let hL : 0 < 2 * Real.pi := by positivity
  let φ := edp079HighFrequencyMode 0
  let X := edp079SpectralRegularTestState (ε := 1) hL φ
  have hproj := edp079_spectral_regular_test_projections_ae (ε := 1) hL
    (by norm_num : (0 : ℝ) < 1) φ
  have heq : (∫ x,
      (edp079SpectralSlopeBounded (ε := 1) hL X x) ^ 2 *
        (((edp079SpectralCurvature (ε := 1) hL X :
          edp079H02CurvatureCompletion hL) : Lp ℝ 2
          (edp079P4SpaceMeasure (2 * Real.pi))) x) ^ 2
      ∂edp079P4SpaceMeasure (2 * Real.pi)) =
      ∫ x, Real.sin x ^ 2 * Real.cos x ^ 2
        ∂edp079P4SpaceMeasure (2 * Real.pi) := by
    apply integral_congr_ae
    filter_upwards [hproj] with x hx
    rw [← hx.1, ← hx.2]
    simp [φ, edp079HighFrequencyMode]
  have hint : (∫ x, Real.sin x ^ 2 * Real.cos x ^ 2
      ∂edp079P4SpaceMeasure (2 * Real.pi)) = Real.pi / 4 := by
    change (∫ x in Set.Icc (0 : ℝ) (2 * Real.pi),
      Real.sin x ^ 2 * Real.cos x ^ 2) = Real.pi / 4
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 2 * Real.pi by positivity),
      integral_sin_sq_mul_cos_sq]
    have hs : Real.sin (4 * (2 * Real.pi)) = 0 := by
      have harg : 4 * (2 * Real.pi) = 8 * Real.pi := by ring
      rw [harg]
      simpa using Real.sin_nat_mul_pi 8
    rw [hs]
    simp only [mul_zero, Real.sin_zero, sub_zero]
    ring
  change c / 2 * (∫ x,
      (edp079SpectralSlopeBounded (ε := 1) hL X x) ^ 2 *
        (((edp079SpectralCurvature (ε := 1) hL X :
          edp079H02CurvatureCompletion hL) : Lp ℝ 2
          (edp079P4SpaceMeasure (2 * Real.pi))) x) ^ 2
      ∂edp079P4SpaceMeasure (2 * Real.pi)) = _
  rw [heq, hint]
  ring

/-- In the explicit clamped example, every nonzero induration coefficient
precludes global Lipschitz continuity of the intrinsic dual force. -/
theorem edp079_spectral_induration_force_not_globally_lipschitz_example
    {c : ℝ} (hc : c ≠ 0) :
    ¬ ∃ K : ℝ≥0, LipschitzWith K
      (edp079SpectralIndurationTestForce (ε := 1) (by positivity : 0 < 2 * Real.pi) c) := by
  apply edp079_spectral_induration_force_not_globally_lipschitz_of_energy_ne_zero
    (X := edp079SpectralRegularTestState (ε := 1) (by positivity : 0 < 2 * Real.pi)
      (edp079HighFrequencyMode 0))
  rw [edp079_spectral_induration_energy_high_frequency_mode_zero]
  exact div_ne_zero (mul_ne_zero hc (ne_of_gt Real.pi_pos)) (by norm_num)

#print axioms edp079_spectral_induration_force_fderiv_zero
#print axioms edp079_spectral_induration_gradient_fderiv_zero
#print axioms edp079_spectral_induration_pairing_smul_state
#print axioms edp079_spectral_induration_force_smul_state
#print axioms edp079_spectral_induration_force_not_globally_lipschitz_of_energy_ne_zero
#print axioms edp079_spectral_induration_representative_not_globally_lipschitz
#print axioms edp079_spectral_induration_energy_high_frequency_mode_zero
#print axioms edp079_spectral_induration_force_not_globally_lipschitz_example
#print axioms edp079_spectral_induration_pairing_lipschitz_on_ball
#print axioms edp079_spectral_induration_force_lipschitz_on_ball
#print axioms edp079_spectral_induration_gradient_lipschitz_on_ball
#print axioms edp079_spectral_induration_force_locallyLipschitz
#print axioms edp079_spectral_induration_gradient_locallyLipschitz
#print axioms edp079_spectral_induration_energy_remainder
#print axioms edp079_spectral_induration_energy_hasFDerivAt
#print axioms edp079_spectral_phase_power_hasSum
#print axioms edp079_spectral_mechanical_energy_hasDerivAt
#print axioms edp079_spectral_mechanical_energy_integrated
#print axioms edp079_spectral_mechanical_energy_C1_balance
#print axioms edp079_spectral_mechanical_energy_affine_balance

end EDP079

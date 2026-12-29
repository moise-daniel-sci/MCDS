module

public import MCDS.EDP079ForcedLinearizationP10
public import MCDS.EDP079GronwallChain
public import MCDS.EDP079H02CurvatureP9

@[expose] public section

open MeasureTheory

namespace EDP079

/-- For a clamped perturbation, constant transport is skew in the
displacement test and the affine potential is nonnegative when its slope
is nonpositive. This is coercivity of the spatial form, not stability. -/
theorem edp079_stationary_full_spatial_tangent_coercive
    (a ε κ c v₁ : ℝ) (h hx hxx : ℝ → ℝ)
    (hh : Continuous h) (hhx : Continuous hx) (hhxx : Continuous hxx)
    (hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt h (hx x) x)
    (h0 : h 0 = 0) (h1 : h 1 = 0)
    (hc : 0 ≤ c) (hsmall : 12 * c * a ^ 2 < ε) (hv : v₁ ≤ 0) :
    (ε - 12 * c * a ^ 2) * (∫ x in (0 : ℝ)..1, (hxx x) ^ 2) ≤
      ∫ x in (0 : ℝ)..1,
        ε * (hxx x) ^ 2 +
          edp079IndurationTangentDensity c (edp079StationaryP 1 a)
            (edp079StationaryW 1 a) hx hxx hx hxx x +
          κ * hx x * h x - v₁ * (h x) ^ 2 := by
  let bend : ℝ → ℝ := fun x => ε * (hxx x) ^ 2 +
    edp079IndurationTangentDensity c (edp079StationaryP 1 a)
      (edp079StationaryW 1 a) hx hxx hx hxx x
  let trans : ℝ → ℝ := fun x => κ * (hx x * h x)
  let pot : ℝ → ℝ := fun x => -v₁ * (h x) ^ 2
  have hb : IntervalIntegrable bend volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold bend edp079IndurationTangentDensity edp079StationaryP edp079StationaryW
    fun_prop
  have ht : IntervalIntegrable trans volume 0 1 :=
    ((hhx.mul hh).const_mul κ).intervalIntegrable 0 1
  have hp : IntervalIntegrable pot volume 0 1 :=
    ((hh.pow 2).const_mul (-v₁)).intervalIntegrable 0 1
  have hz : (∫ x in (0 : ℝ)..1, trans x) = 0 := by
    dsimp [trans]
    rw [intervalIntegral.integral_const_mul,
      edp079_blockA_integral_ux_u_eq_zero (by norm_num) hh.continuousOn
        hhx.continuousOn hderiv h0 h1, mul_zero]
  have hp0 : 0 ≤ ∫ x in (0 : ℝ)..1, pot x :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ =>
      mul_nonneg (neg_nonneg.mpr hv) (sq_nonneg _)
  have hco := edp079_stationary_unit_integrated_tangent_coercive
    a ε c hx hxx hhx hhxx hc hsmall
  have heq : (∫ x in (0 : ℝ)..1,
      ε * (hxx x) ^ 2 +
        edp079IndurationTangentDensity c (edp079StationaryP 1 a)
          (edp079StationaryW 1 a) hx hxx hx hxx x +
        κ * hx x * h x - v₁ * (h x) ^ 2) =
      ∫ x in (0 : ℝ)..1, bend x + trans x + pot x := by
    apply intervalIntegral.integral_congr
    intro x _
    dsimp [bend, trans, pot]
    ring
  rw [heq, intervalIntegral.integral_add (hb.add ht) hp,
    intervalIntegral.integral_add hb ht, hz, add_zero]
  exact le_trans hco (le_add_of_nonneg_right hp0)

/-- On clamped regular tests, a positive affine potential slope can also
be absorbed by curvature using the established Poincaré estimate. -/
theorem edp079_stationary_full_spatial_tangent_coercive_positive_slope
    (a ε κ c v₁ : ℝ) (φ : EDP079RegularClampedTest 1)
    (hc : 0 ≤ c) (hv : 0 ≤ v₁) (hsmall : 12 * c * a ^ 2 + v₁ < ε) :
    0 < ε - 12 * c * a ^ 2 - v₁ ∧
      (ε - 12 * c * a ^ 2 - v₁) *
          (∫ x in (0 : ℝ)..1, (φ.phixx x) ^ 2) ≤
        ∫ x in (0 : ℝ)..1,
          ε * (φ.phixx x) ^ 2 +
            edp079IndurationTangentDensity c (edp079StationaryP 1 a)
              (edp079StationaryW 1 a) φ.phix φ.phixx φ.phix φ.phixx x +
            κ * φ.phix x * φ.phi x - v₁ * (φ.phi x) ^ 2 := by
  have hsmall' : 12 * c * a ^ 2 < ε := by linarith
  refine ⟨by linarith, ?_⟩
  let bend : ℝ → ℝ := fun x => ε * (φ.phixx x) ^ 2 +
    edp079IndurationTangentDensity c (edp079StationaryP 1 a)
      (edp079StationaryW 1 a) φ.phix φ.phixx φ.phix φ.phixx x
  let trans : ℝ → ℝ := fun x => κ * (φ.phix x * φ.phi x)
  let pot : ℝ → ℝ := fun x => -v₁ * (φ.phi x) ^ 2
  have hhx := φ.phix_continuousOn
  have hhxx := φ.phixx_continuousOn
  have hb : IntervalIntegrable bend volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    unfold bend edp079IndurationTangentDensity edp079StationaryP edp079StationaryW
    fun_prop (disch := assumption)
  have ht : IntervalIntegrable trans volume 0 1 :=
    ((φ.phix_continuousOn.mul φ.phi_continuousOn).const_mul κ).intervalIntegrable
  have hp : IntervalIntegrable pot volume 0 1 :=
    ((φ.phi_continuousOn.pow 2).const_mul (-v₁)).intervalIntegrable
  have hsq : IntervalIntegrable (fun x => (φ.phixx x) ^ 2) volume 0 1 :=
    (φ.phixx_continuousOn.pow 2).intervalIntegrable
  have hco : (ε - 12 * c * a ^ 2) *
      (∫ x in (0 : ℝ)..1, (φ.phixx x) ^ 2) ≤ ∫ x in (0 : ℝ)..1, bend x := by
    have h := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (hsq.const_mul _) hb
      (edp079_stationary_unit_tangent_coercive a ε c φ.phix φ.phixx hc hsmall').2
    simpa only [intervalIntegral.integral_const_mul] using h
  have hz : (∫ x in (0 : ℝ)..1, trans x) = 0 := by
    dsimp [trans]
    rw [intervalIntegral.integral_const_mul]
    have h := edp079_blockA_integral_ux_u_eq_zero (by norm_num : (0 : ℝ) ≤ 1)
      (by simpa using φ.phi_continuousOn) (by simpa using φ.phix_continuousOn)
      (fun x _ => φ.hasDerivAt_phi x) φ.phi_zero_left φ.phi_zero_right
    rw [h, mul_zero]
  have hP := (edp079H02_regular_test_curvature_controls_lower_orders
    (by norm_num : (0 : ℝ) < 1) φ).2
  norm_num only [one_pow, one_mul] at hP
  have hpot : -v₁ * (∫ x in (0 : ℝ)..1, (φ.phixx x) ^ 2) ≤
      ∫ x in (0 : ℝ)..1, pot x := by
    dsimp [pot]
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonpos_left hP (neg_nonpos.mpr hv)
  have heq : (∫ x in (0 : ℝ)..1,
      ε * (φ.phixx x) ^ 2 +
        edp079IndurationTangentDensity c (edp079StationaryP 1 a)
          (edp079StationaryW 1 a) φ.phix φ.phixx φ.phix φ.phixx x +
        κ * φ.phix x * φ.phi x - v₁ * (φ.phi x) ^ 2) =
      ∫ x in (0 : ℝ)..1, bend x + trans x + pot x := by
    apply intervalIntegral.integral_congr
    intro x _
    dsimp [bend, trans, pot]
    ring
  rw [heq, intervalIntegral.integral_add (hb.add ht) hp,
    intervalIntegral.integral_add hb ht, hz, add_zero]
  nlinarith

/-- A large positive potential slope can destroy the spatial positivity,
even for a nonzero clamped polynomial. -/
theorem edp079_stationary_large_potential_negative_direction :
    edp079StationaryU 1 1 (1 / 2) ≠ 0 ∧
    edp079StationaryU 1 1 0 = 0 ∧ edp079StationaryU 1 1 1 = 0 ∧
    edp079StationaryP 1 1 0 = 0 ∧ edp079StationaryP 1 1 1 = 0 ∧
    (∫ x in (0 : ℝ)..1,
      (edp079StationaryW 1 1 x) ^ 2 -
        505 * (edp079StationaryU 1 1 x) ^ 2) = -(1 / 630 : ℝ) := by
  let F : ℝ → ℝ := fun x => -505 / 9 * x ^ 9 + 505 / 2 * x ^ 8 -
    3030 / 7 * x ^ 7 + 1010 / 3 * x ^ 6 - 361 / 5 * x ^ 5 -
    72 * x ^ 4 + 64 * x ^ 3 - 24 * x ^ 2 + 4 * x
  have hF (x : ℝ) : HasDerivAt F
      ((edp079StationaryW 1 1 x) ^ 2 - 505 * (edp079StationaryU 1 1 x) ^ 2) x := by
    have hid := hasDerivAt_id x
    have hd := ((((((((hid.pow 9 |>.const_mul (-505 / 9)).add
      ((hid.pow 8).const_mul (505 / 2))).sub
      ((hid.pow 7).const_mul (3030 / 7))).add
      ((hid.pow 6).const_mul (1010 / 3))).sub
      ((hid.pow 5).const_mul (361 / 5))).sub
      ((hid.pow 4).const_mul 72)).add
      ((hid.pow 3).const_mul 64)).sub
      ((hid.pow 2).const_mul 24)).add (hid.const_mul 4)
    convert hd using 1
    · funext y
      rfl
    · dsimp [edp079StationaryU, edp079StationaryW]
      ring
  have hi : IntervalIntegrable
      (fun x => (edp079StationaryW 1 1 x) ^ 2 -
        505 * (edp079StationaryU 1 1 x) ^ 2) volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold edp079StationaryW edp079StationaryU
    fun_prop
  obtain ⟨hu0, hu1, hp0, hp1⟩ := edp079_stationary_clamped 1 1
  refine ⟨edp079_stationary_nontrivial (by norm_num) (by norm_num),
    hu0, hu1, hp0, hp1, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) hi]
  norm_num [F]

#print axioms edp079_stationary_full_spatial_tangent_coercive
#print axioms edp079_stationary_full_spatial_tangent_coercive_positive_slope
#print axioms edp079_stationary_large_potential_negative_direction

end EDP079

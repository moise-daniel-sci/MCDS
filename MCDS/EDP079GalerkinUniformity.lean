module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import MCDS.loi_079

@[expose] public section

open MeasureTheory

namespace EDP079

/-- A bound on the continuous Galerkin energy controls the velocity and
curvature in `L²`, with constants independent of the number of modes. -/
theorem edp079Galerkin_coercive_L2_bounds
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (ρ₀ ε c E : ℝ) (P : ℝ → ℝ)
    (d v : EDP079GalerkinCoefficients n)
    (hL : 0 ≤ L) (hρ₀ : 0 < ρ₀) (hε : 0 < ε) (hc : 0 ≤ c)
    (hPcont :
      ContinuousOn
        (fun x => P (edp079GalerkinDisplacementField basis d x))
        (Set.uIcc 0 L))
    (hP :
      ∀ x, 0 ≤ P (edp079GalerkinDisplacementField basis d x))
    (hEnergy :
      edp079GalerkinDiscreteEnergy basis ρ₀ ε c P d v ≤ E) :
    (∫ x : ℝ in 0..L,
      (edp079GalerkinVelocityField basis v x) ^ 2) ≤ 2 * E / ρ₀ ∧
    (∫ x : ℝ in 0..L,
      (edp079GalerkinDisplacementFieldXX basis d x) ^ 2) ≤ 2 * E / ε := by
  have hu :
      ContinuousOn (edp079GalerkinDisplacementField basis d) (Set.uIcc 0 L) :=
    edp079GalerkinDisplacementField_continuousOn basis d
  have hv :
      ContinuousOn (edp079GalerkinVelocityField basis v) (Set.uIcc 0 L) :=
    edp079GalerkinVelocityField_continuousOn basis v
  have hux :
      ContinuousOn (edp079GalerkinDisplacementFieldX basis d) (Set.uIcc 0 L) :=
    edp079GalerkinDisplacementFieldX_continuousOn basis d
  have huxx :
      ContinuousOn (edp079GalerkinDisplacementFieldXX basis d) (Set.uIcc 0 L) :=
    edp079GalerkinDisplacementFieldXX_continuousOn basis d
  have hEnergy' :
      edp079ContinuousTotalEnergy L ρ₀ ε c P
        (edp079GalerkinDisplacementField basis d)
        (edp079GalerkinVelocityField basis v)
        (edp079GalerkinDisplacementFieldX basis d)
        (edp079GalerkinDisplacementFieldXX basis d) ≤ E := hEnergy
  have hcoercive :=
    edp079ContinuousTotalEnergy_coercive_lower_bound
      L ρ₀ ε c P
      (edp079GalerkinDisplacementField basis d)
      (edp079GalerkinVelocityField basis v)
      (edp079GalerkinDisplacementFieldX basis d)
      (edp079GalerkinDisplacementFieldXX basis d)
      hL hc hv hux huxx hPcont hP
  have hAint :
      IntervalIntegrable
        (fun x : ℝ => (ρ₀ / 2) *
          (edp079GalerkinVelocityField basis v x) ^ 2)
        MeasureTheory.volume 0 L :=
    (continuousOn_const.mul (hv.pow 2)).intervalIntegrable
  have hBint :
      IntervalIntegrable
        (fun x : ℝ => (ε / 2) *
          (edp079GalerkinDisplacementFieldXX basis d x) ^ 2)
        MeasureTheory.volume 0 L :=
    (continuousOn_const.mul (huxx.pow 2)).intervalIntegrable
  have hsum :
      (∫ x : ℝ in 0..L,
        (ρ₀ / 2) * (edp079GalerkinVelocityField basis v x) ^ 2) +
      (∫ x : ℝ in 0..L,
        (ε / 2) * (edp079GalerkinDisplacementFieldXX basis d x) ^ 2) ≤ E := by
    have htotal := hcoercive.trans hEnergy'
    rw [intervalIntegral.integral_add hAint hBint] at htotal
    exact htotal
  have hAnonneg :
      0 ≤ ∫ x : ℝ in 0..L,
        (ρ₀ / 2) * (edp079GalerkinVelocityField basis v x) ^ 2 :=
    intervalIntegral.integral_nonneg hL (fun x _ => by positivity)
  have hBnonneg :
      0 ≤ ∫ x : ℝ in 0..L,
        (ε / 2) * (edp079GalerkinDisplacementFieldXX basis d x) ^ 2 :=
    intervalIntegral.integral_nonneg hL (fun x _ => by positivity)
  have hAweighted :
      (ρ₀ / 2) *
        (∫ x : ℝ in 0..L,
          (edp079GalerkinVelocityField basis v x) ^ 2) ≤ E := by
    rw [← intervalIntegral.integral_const_mul]
    exact le_trans (le_add_of_nonneg_right hBnonneg) hsum
  have hBweighted :
      (ε / 2) *
        (∫ x : ℝ in 0..L,
          (edp079GalerkinDisplacementFieldXX basis d x) ^ 2) ≤ E := by
    rw [← intervalIntegral.integral_const_mul]
    exact le_trans (le_add_of_nonneg_left hAnonneg) hsum
  constructor
  · rw [le_div_iff₀ hρ₀]
    nlinarith [hAweighted]
  · rw [le_div_iff₀ hε]
    nlinarith [hBweighted]

/-- The non-coercive induration term controls only the product `u_x u_xx`
in `L²`; it does not by itself control either derivative in `L³`. -/
theorem edp079Galerkin_induration_product_L2_bound
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (ρ₀ ε c E : ℝ) (P : ℝ → ℝ)
    (d v : EDP079GalerkinCoefficients n)
    (hL : 0 ≤ L) (hρ₀ : 0 ≤ ρ₀) (hε : 0 ≤ ε) (hc : 0 < c)
    (hPcont :
      ContinuousOn
        (fun x => P (edp079GalerkinDisplacementField basis d x))
        (Set.uIcc 0 L))
    (hP :
      ∀ x, 0 ≤ P (edp079GalerkinDisplacementField basis d x))
    (hEnergy :
      edp079GalerkinDiscreteEnergy basis ρ₀ ε c P d v ≤ E) :
    (∫ x : ℝ in 0..L,
      (edp079GalerkinDisplacementFieldX basis d x) ^ 2 *
        (edp079GalerkinDisplacementFieldXX basis d x) ^ 2) ≤ 2 * E / c := by
  let u := edp079GalerkinDisplacementField basis d
  let vField := edp079GalerkinVelocityField basis v
  let ux := edp079GalerkinDisplacementFieldX basis d
  let uxx := edp079GalerkinDisplacementFieldXX basis d
  have hu : ContinuousOn u (Set.uIcc 0 L) :=
    edp079GalerkinDisplacementField_continuousOn basis d
  have hv : ContinuousOn vField (Set.uIcc 0 L) :=
    edp079GalerkinVelocityField_continuousOn basis v
  have hux : ContinuousOn ux (Set.uIcc 0 L) :=
    edp079GalerkinDisplacementFieldX_continuousOn basis d
  have huxx : ContinuousOn uxx (Set.uIcc 0 L) :=
    edp079GalerkinDisplacementFieldXX_continuousOn basis d
  have hTotalInt :
      IntervalIntegrable
        (edp079ContinuousTotalEnergyDensity ρ₀ ε c P u vField ux uxx)
        MeasureTheory.volume 0 L :=
    edp079ContinuousTotalEnergyDensity_intervalIntegrable
      L ρ₀ ε c P u vField ux uxx hv hux huxx hPcont
  have hProductInt :
      IntervalIntegrable
        (fun x : ℝ => (c / 2) * (ux x) ^ 2 * (uxx x) ^ 2)
        MeasureTheory.volume 0 L := by
    have hProductCont :
        ContinuousOn
          (fun x : ℝ => (c / 2) * (ux x) ^ 2 * (uxx x) ^ 2)
          (Set.uIcc 0 L) := by
      fun_prop
    exact hProductCont.intervalIntegrable
  have hpoint (x : ℝ) :
      (c / 2) * (ux x) ^ 2 * (uxx x) ^ 2 ≤
        edp079ContinuousTotalEnergyDensity ρ₀ ε c P u vField ux uxx x := by
    have hkin :
        0 ≤ (ρ₀ / 2) * (vField x) ^ 2 := by positivity
    have hcurvature :
        0 ≤ (ε / 2) * (uxx x) ^ 2 := by positivity
    have hpotential : 0 ≤ P (edp079GalerkinDisplacementField basis d x) := hP x
    change 0 ≤ P (u x) at hpotential
    rw [edp079ContinuousTotalEnergyDensity_apply]
    linarith [hkin, hcurvature, hpotential]
  have hProductEnergy :
      (∫ x : ℝ in 0..L, (c / 2) * (ux x) ^ 2 * (uxx x) ^ 2) ≤ E := by
    have hIntegral := intervalIntegral.integral_mono_on hL
      hProductInt hTotalInt (fun x _ => hpoint x)
    have hEnergy' :
        edp079ContinuousTotalEnergy L ρ₀ ε c P u vField ux uxx ≤ E := by
      change edp079ContinuousTotalEnergy L ρ₀ ε c P
        (edp079GalerkinDisplacementField basis d)
        (edp079GalerkinVelocityField basis v)
        (edp079GalerkinDisplacementFieldX basis d)
        (edp079GalerkinDisplacementFieldXX basis d) ≤ E
      exact hEnergy
    exact hIntegral.trans hEnergy'
  have hScaled :
      (c / 2) *
        (∫ x : ℝ in 0..L, (ux x) ^ 2 * (uxx x) ^ 2) ≤ E := by
    rw [← intervalIntegral.integral_const_mul]
    simpa [mul_assoc] using hProductEnergy
  rw [le_div_iff₀ hc]
  nlinarith [hScaled]

/-- With an identity Galerkin mass matrix, the physical velocity bound also
controls the squared modal coefficient norm independently of `n`. -/
theorem edp079Galerkin_modal_velocity_bound
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (ρ₀ ε c E : ℝ) (P : ℝ → ℝ)
    (d v : EDP079GalerkinCoefficients n)
    (hL : 0 ≤ L) (hρ₀ : 0 < ρ₀) (hε : 0 < ε) (hc : 0 ≤ c)
    (hPcont :
      ContinuousOn
        (fun x => P (edp079GalerkinDisplacementField basis d x))
        (Set.uIcc 0 L))
    (hP :
      ∀ x, 0 ≤ P (edp079GalerkinDisplacementField basis d x))
    (hEnergy :
      edp079GalerkinDiscreteEnergy basis ρ₀ ε c P d v ≤ E)
    (horth :
      edp079GalerkinMassMatrix basis.toGalerkinFamily = 1) :
    (∑ i : Fin n, (v i) ^ 2) ≤ 2 * E / ρ₀ := by
  have hL2 :=
    (edp079Galerkin_coercive_L2_bounds
      basis ρ₀ ε c E P d v hL hρ₀ hε hc hPcont hP hEnergy).1
  have hmass :
      edp079GalerkinMassQuadraticForm basis.toGalerkinFamily v =
        ∑ i : Fin n, (v i) ^ 2 := by
    unfold edp079GalerkinMassQuadraticForm
    rw [horth]
    simp [Matrix.one_apply, mul_ite, ite_mul, pow_two]
  have hL2' :
      (∫ x : ℝ in 0..L,
        (edp079GalerkinApproximation basis.toGalerkinFamily v x) ^ 2) ≤
        2 * E / ρ₀ := by
    simpa [edp079GalerkinVelocityField] using hL2
  rw [edp079GalerkinApproximation_integral_sq_eq_massQuadraticForm] at hL2'
  rw [hmass] at hL2'
  exact hL2'

/-- A uniform derivative bound gives a global time-Lipschitz estimate. -/
theorem edp079_time_lipschitz_of_deriv_bound
    (f f' : ℝ → ℝ) (M : ℝ)
    (hderiv : ∀ t, HasDerivAt f (f' t) t)
    (hbound : ∀ t, |f' t| ≤ M) :
    ∀ s t, |f t - f s| ≤ M * |t - s| := by
  intro s t
  rcases lt_trichotomy s t with hst | hst | hts
  · have hcont : ContinuousOn f (Set.Icc s t) :=
      fun x _ => (hderiv x).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hquot⟩ :=
      exists_hasDerivAt_eq_slope f f' hst hcont
        (fun x _ => hderiv x)
    have hdiff : f t - f s = f' c * (t - s) := by
      rw [hquot]
      field_simp
    rw [hdiff, abs_mul, abs_of_pos (sub_pos.mpr hst)]
    exact mul_le_mul_of_nonneg_right (hbound c) (le_of_lt (sub_pos.mpr hst))
  · simp [hst]
  · have hcont : ContinuousOn f (Set.Icc t s) :=
      fun x _ => (hderiv x).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hquot⟩ :=
      exists_hasDerivAt_eq_slope f f' hts hcont
        (fun x _ => hderiv x)
    have hdiff : f s - f t = f' c * (s - t) := by
      rw [hquot]
      field_simp
    have hreverse :
        |f s - f t| ≤ M * |s - t| := by
      rw [hdiff, abs_mul, abs_of_pos (sub_pos.mpr hts)]
      exact mul_le_mul_of_nonneg_right (hbound c) (le_of_lt (sub_pos.mpr hts))
    simpa [abs_sub_comm] using hreverse

/-- Explicit epsilon-delta formulation of uniform temporal equicontinuity
for a family with a common time-Lipschitz constant. -/
def edp079TemporallyEquicontinuous
    {ι : Type*} (fields : ι → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧
      ∀ i s t, |s - t| < δ → |fields i s - fields i t| < ε

theorem edp079TemporallyEquicontinuous_of_uniform_lipschitz
    {ι : Type*} (fields : ι → ℝ → ℝ) (M : ℝ)
    (hM : 0 ≤ M)
    (hLipschitz :
      ∀ i s t, |fields i s - fields i t| ≤ M * |s - t|) :
    edp079TemporallyEquicontinuous fields := by
  intro ε hε
  refine ⟨ε / (M + 1), by positivity, ?_⟩
  intro i s t hst
  have hnonneg : 0 ≤ |s - t| := abs_nonneg _
  have hmul := mul_lt_mul_of_pos_left hst (by positivity : 0 < M + 1)
  have hscaled : (M + 1) * |s - t| < ε := by
    calc
      (M + 1) * |s - t| < (M + 1) * (ε / (M + 1)) := hmul
      _ = ε := by field_simp
  have hfactor : M * |s - t| ≤ (M + 1) * |s - t| :=
    mul_le_mul_of_nonneg_right (by linarith) hnonneg
  have hsymm := hLipschitz i t s
  have hdesired : |fields i s - fields i t| ≤ M * |s - t| := by
    simpa [abs_sub_comm] using hsymm
  exact lt_of_le_of_lt (hdesired.trans hfactor) hscaled

/-- The continuous-time energy bound implies a mode-independent `L²` modal
velocity estimate at every time. The bound is conditional on the actual
Galerkin trajectory satisfying the energy inequality. -/
theorem edp079Galerkin_trajectory_uniform_modal_velocity_bound
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (trajectory : EDP079GalerkinTrajectory n)
    (ρ₀ ε c E : ℝ) (P : ℝ → ℝ)
    (hL : 0 ≤ L) (hρ₀ : 0 < ρ₀) (hε : 0 < ε) (hc : 0 ≤ c)
    (horth : edp079GalerkinMassMatrix basis.toGalerkinFamily = 1)
    (hPcont : ∀ t,
      ContinuousOn
        (fun x => P (edp079GalerkinDisplacementField basis (trajectory.d t) x))
        (Set.uIcc 0 L))
    (hP : ∀ t x,
      0 ≤ P (edp079GalerkinDisplacementField basis (trajectory.d t) x))
    (hEnergy : ∀ t,
      edp079GalerkinDiscreteEnergy basis ρ₀ ε c P
        (trajectory.d t) (trajectory.dVelocity t) ≤ E) :
    ∀ t, (∑ i : Fin n, (trajectory.dVelocity t i) ^ 2) ≤ 2 * E / ρ₀ := by
  intro t
  exact edp079Galerkin_modal_velocity_bound
    basis ρ₀ ε c E P (trajectory.d t) (trajectory.dVelocity t)
    hL hρ₀ hε hc (hPcont t) (hP t) (hEnergy t) horth

/-- Uniform-in-time coercive Galerkin estimates for the physical velocity and
the second spatial derivative. These are the energy bounds available without
additional regularity assumptions. -/
theorem edp079Galerkin_trajectory_uniform_L2_bounds
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (trajectory : EDP079GalerkinTrajectory n)
    (ρ₀ ε c E : ℝ) (P : ℝ → ℝ)
    (hL : 0 ≤ L) (hρ₀ : 0 < ρ₀) (hε : 0 < ε) (hc : 0 ≤ c)
    (hPcont : ∀ t,
      ContinuousOn
        (fun x => P (edp079GalerkinDisplacementField basis (trajectory.d t) x))
        (Set.uIcc 0 L))
    (hP : ∀ t x,
      0 ≤ P (edp079GalerkinDisplacementField basis (trajectory.d t) x))
    (hEnergy : ∀ t,
      edp079GalerkinDiscreteEnergy basis ρ₀ ε c P
        (trajectory.d t) (trajectory.dVelocity t) ≤ E) :
    ∀ t,
      (∫ x : ℝ in 0..L,
        (edp079GalerkinVelocityField basis (trajectory.dVelocity t) x) ^ 2)
        ≤ 2 * E / ρ₀ ∧
      (∫ x : ℝ in 0..L,
        (edp079GalerkinDisplacementFieldXX basis (trajectory.d t) x) ^ 2)
        ≤ 2 * E / ε := by
  intro t
  exact edp079Galerkin_coercive_L2_bounds
    basis ρ₀ ε c E P (trajectory.d t) (trajectory.dVelocity t)
    hL hρ₀ hε hc (hPcont t) (hP t) (hEnergy t)

/-- The same energy estimate bounds each modal velocity uniformly in time. -/
theorem edp079Galerkin_trajectory_modal_velocity_abs_bound
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (trajectory : EDP079GalerkinTrajectory n)
    (ρ₀ ε c E : ℝ) (P : ℝ → ℝ)
    (hL : 0 ≤ L) (hρ₀ : 0 < ρ₀) (hε : 0 < ε) (hc : 0 ≤ c)
    (horth : edp079GalerkinMassMatrix basis.toGalerkinFamily = 1)
    (hPcont : ∀ t,
      ContinuousOn
        (fun x => P (edp079GalerkinDisplacementField basis (trajectory.d t) x))
        (Set.uIcc 0 L))
    (hP : ∀ t x,
      0 ≤ P (edp079GalerkinDisplacementField basis (trajectory.d t) x))
    (hEnergy : ∀ t,
      edp079GalerkinDiscreteEnergy basis ρ₀ ε c P
        (trajectory.d t) (trajectory.dVelocity t) ≤ E) :
    ∀ t i, |trajectory.dVelocity t i| ≤ 1 + 2 * E / ρ₀ := by
  intro t i
  have hsum := edp079Galerkin_trajectory_uniform_modal_velocity_bound
    basis trajectory ρ₀ ε c E P hL hρ₀ hε hc horth hPcont hP hEnergy t
  have hi :
      (trajectory.dVelocity t i) ^ 2 ≤
        ∑ j : Fin n, (trajectory.dVelocity t j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (trajectory.dVelocity t j))
      (Finset.mem_univ i)
  have hnonneg : 0 ≤ 2 * E / ρ₀ :=
    le_trans (sq_nonneg (trajectory.dVelocity t i)) (hi.trans hsum)
  nlinarith [sq_abs (trajectory.dVelocity t i),
    sq_nonneg (|trajectory.dVelocity t i| - (1 + 2 * E / ρ₀))]

/-- Zero-extended time trace of mode `j` for a sequence of Galerkin systems. -/
def edp079GalerkinTrajectoryPaddedMode
    (modeCount : ℕ → ℕ)
    (trajectory : ∀ n, EDP079GalerkinTrajectory (modeCount n))
    (j : ℕ) : ℕ → ℝ → ℝ :=
  fun n t =>
    if hj : j < modeCount n then trajectory n |>.d t ⟨j, hj⟩ else 0

/-- Uniform Galerkin energy bounds give a common time modulus for each fixed
zero-extended modal trace, including approximations with fewer retained modes.
This links the abstract equicontinuity hypothesis to actual coefficient
trajectories, but does not assert spatial equicontinuity. -/
theorem edp079Galerkin_family_mode_temporally_equicontinuous
    {L : ℝ} (modeCount : ℕ → ℕ)
    (basis : ∀ n, EDP079IntervalIndependentGalerkinFamily L (modeCount n))
    (trajectory : ∀ n, EDP079GalerkinTrajectory (modeCount n))
    (ρ₀ ε c E : ℝ) (P : ℝ → ℝ)
    (hL : 0 ≤ L) (hρ₀ : 0 < ρ₀) (hε : 0 < ε) (hc : 0 ≤ c)
    (horth : ∀ n,
      edp079GalerkinMassMatrix (basis n).toGalerkinFamily = 1)
    (hPcont : ∀ n t,
      ContinuousOn
        (fun x => P
          (edp079GalerkinDisplacementField (basis n) ((trajectory n).d t) x))
        (Set.uIcc 0 L))
    (hP : ∀ n t x,
      0 ≤ P
        (edp079GalerkinDisplacementField (basis n) ((trajectory n).d t) x))
    (hEnergy : ∀ n t,
      edp079GalerkinDiscreteEnergy (basis n) ρ₀ ε c P
        ((trajectory n).d t) ((trajectory n).dVelocity t) ≤ E)
    (j : ℕ) :
    edp079TemporallyEquicontinuous
      (edp079GalerkinTrajectoryPaddedMode modeCount trajectory j) := by
  let M := 1 + |2 * E / ρ₀|
  have hM : 0 ≤ M := by positivity
  apply edp079TemporallyEquicontinuous_of_uniform_lipschitz
    (edp079GalerkinTrajectoryPaddedMode modeCount trajectory j) M hM
  intro n s t
  by_cases hj : j < modeCount n
  · let i : Fin (modeCount n) := ⟨j, hj⟩
    have hsum :=
      edp079Galerkin_trajectory_uniform_modal_velocity_bound
        (basis n) (trajectory n) ρ₀ ε c E P hL hρ₀ hε hc (horth n)
        (hPcont n) (hP n) (hEnergy n) t
    have hi :
        ((trajectory n).dVelocity t i) ^ 2 ≤
          ∑ k : Fin (modeCount n), ((trajectory n).dVelocity t k) ^ 2 :=
      Finset.single_le_sum
        (fun k _ => sq_nonneg ((trajectory n).dVelocity t k))
        (Finset.mem_univ i)
    have hC : 0 ≤ 2 * E / ρ₀ :=
      le_trans (sq_nonneg ((trajectory n).dVelocity t i)) (hi.trans hsum)
    have hLip := edp079_time_lipschitz_of_deriv_bound
      (fun r => (trajectory n).d r i)
      (fun r => (trajectory n).dVelocity r i)
      M
      (fun r => (trajectory n).hasDerivAt_d r i)
      (fun r => by
        have hsum' :=
          edp079Galerkin_trajectory_uniform_modal_velocity_bound
            (basis n) (trajectory n) ρ₀ ε c E P hL hρ₀ hε hc (horth n)
            (hPcont n) (hP n) (hEnergy n) r
        have hi' :
            ((trajectory n).dVelocity r i) ^ 2 ≤
              ∑ k : Fin (modeCount n), ((trajectory n).dVelocity r k) ^ 2 :=
          Finset.single_le_sum
            (fun k _ => sq_nonneg ((trajectory n).dVelocity r k))
            (Finset.mem_univ i)
        have hCr : 0 ≤ 2 * E / ρ₀ :=
          le_trans (sq_nonneg ((trajectory n).dVelocity r i))
            (hi'.trans hsum')
        have hsmall :
            |(trajectory n).dVelocity r i| ≤ 1 + 2 * E / ρ₀ :=
          by
            nlinarith [sq_abs ((trajectory n).dVelocity r i),
              sq_nonneg (|(trajectory n).dVelocity r i| -
                (1 + 2 * E / ρ₀))]
        simpa [M, abs_of_nonneg hCr] using hsmall)
      s t
    simpa [edp079GalerkinTrajectoryPaddedMode, hj, abs_sub_comm] using hLip
  · have hnonneg : 0 ≤ M * |s - t| :=
      mul_nonneg hM (abs_nonneg (s - t))
    simpa [edp079GalerkinTrajectoryPaddedMode, hj] using hnonneg

/-- Under a uniform-in-time Galerkin energy bound, each retained displacement
coefficient has an explicit common temporal modulus. This gives
equicontinuity of fixed modal traces, not compactness of spatial derivatives. -/
theorem edp079Galerkin_trajectory_mode_temporally_equicontinuous
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (trajectory : EDP079GalerkinTrajectory n)
    (ρ₀ ε c E : ℝ) (P : ℝ → ℝ)
    (hL : 0 ≤ L) (hρ₀ : 0 < ρ₀) (hε : 0 < ε) (hc : 0 ≤ c)
    (horth : edp079GalerkinMassMatrix basis.toGalerkinFamily = 1)
    (hPcont : ∀ t,
      ContinuousOn
        (fun x => P (edp079GalerkinDisplacementField basis (trajectory.d t) x))
        (Set.uIcc 0 L))
    (hP : ∀ t x,
      0 ≤ P (edp079GalerkinDisplacementField basis (trajectory.d t) x))
    (hEnergy : ∀ t,
      edp079GalerkinDiscreteEnergy basis ρ₀ ε c P
        (trajectory.d t) (trajectory.dVelocity t) ≤ E)
    (j : Fin n) :
    edp079TemporallyEquicontinuous
      (fun _ : Unit => fun t => trajectory.d t j) := by
  apply edp079TemporallyEquicontinuous_of_uniform_lipschitz
    (fun _ : Unit => fun t => trajectory.d t j) (1 + 2 * E / ρ₀)
  · have hbound := edp079Galerkin_trajectory_modal_velocity_abs_bound
      basis trajectory ρ₀ ε c E P hL hρ₀ hε hc horth hPcont hP hEnergy
    exact le_trans (abs_nonneg (trajectory.dVelocity 0 j)) (hbound 0 j)
  · intro _ s t
    simpa [abs_sub_comm] using
      edp079_time_lipschitz_of_deriv_bound
        (fun t => trajectory.d t j)
        (fun t => trajectory.dVelocity t j)
        (1 + 2 * E / ρ₀)
        (fun t => trajectory.hasDerivAt_d t j)
        (fun t =>
          edp079Galerkin_trajectory_modal_velocity_abs_bound
            basis trajectory ρ₀ ε c E P hL hρ₀ hε hc horth hPcont hP hEnergy
            t j) s t

end EDP079

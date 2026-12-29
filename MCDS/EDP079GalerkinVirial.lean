module

public import MCDS.EDP079GalerkinP3Identification
public import MCDS.EDP079GalerkinVirialA2
public import MCDS.EDP079GalerkinVirialFlux

/-! # The physical half-spectral virial on a finite time interval

The viscous dissipation in the projected equation is the squared norm of
`u_xt`, not `u_xxt`. The transport is retained in both balances.
-/

@[expose] public section

open Filter Topology MeasureTheory
open scoped Real

namespace EDP079

variable {L T : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
  (a : ∀ n, EDP079GalerkinTrajectory n) (n : ℕ)

local notation "ib" => EDP079BiharmonicEigenGalerkinFamily.toEDP079IntervalIndependentGalerkinFamily
  (EDP079SpectralEigenGalerkinFamily.finite family n)
local notation "bas" => EDP079IntervalIndependentGalerkinFamily.toGalerkinFamily ib
local notation "u" => edp079GalerkinField bas (a n)
local notation "v" => edp079GalerkinFieldT bas (a n)
local notation "ux" => edp079GalerkinFieldX bas (a n)
local notation "b" => edp079GalerkinFieldXX bas (a n)
local notation "vx" => edp079GalerkinFieldXT bas (a n)
local notation "dψ" => fun t => edp079SpectralHalfTestCoefficients family (EDP079GalerkinTrajectory.d (a n) t)
local notation "ψ" => fun t => edp079GalerkinApproximation bas (dψ t)
local notation "ψx" => fun t => edp079GalerkinApproximationX bas (dψ t)
local notation "ψxx" => fun t => edp079GalerkinApproximationXX bas (dψ t)
local notation "J" => edp079SpectralHalfVirial family (a n)
local notation "X" => edp079P3SpectralX family a n

local notation "⟪" f ", " g "⟫ₛ" => ∫ x in (0 : ℝ)..L, f x * g x
local notation "sqN" => fun f : ℝ → ℝ => ∫ x in (0 : ℝ)..L, (f x) ^ 2

/-- Sum of the two physical induration integrals for the half-spectral test. -/
noncomputable def edp079VirialFlux (c t : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..L, c * ux t x * (b t x) ^ 2 * ψx t x) +
  (∫ x in (0 : ℝ)..L, c * (ux t x) ^ 2 * b t x * ψxx t x)

private theorem pair_bound (hL : 0 ≤ L) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.uIcc 0 L)) (hg : ContinuousOn g (Set.uIcc 0 L))
    {F G : ℝ} (hF : √(sqN f) ≤ F) (hG : √(sqN g) ≤ G) :
    |⟪f, g⟫ₛ| ≤ F * G :=
  (edp079_interval_integral_cauchy_schwarz hL f g hf hg).trans
    (mul_le_mul hF hG (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hF))

/-- Exact differentiated virial. In particular neither the viscous term nor
the second induration flux is discarded as a nonnegative remainder. -/
theorem edp079Virial_hasDerivAt_of_mode_residual (ρ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (hVp : Continuous Vprime) (t : ℝ)
    (hs : ∀ k : Fin n,
      edp079GalerkinTrajectoryModeResidual bas (a n) ρ ν γ ε κ c Vprime t k = 0) :
    HasDerivAt (J ρ)
      (ρ * (∑ i : Fin n, √(family.eigenvalue i.val) * (a n).dVelocity t i ^ 2) -
        ε * X t ^ 2 - edp079VirialFlux family a n c t -
        (ν * ⟪vx t, ψx t⟫ₛ + γ * ⟪v t, ψ t⟫ₛ + κ * ⟪ux t, ψ t⟫ₛ -
          ⟪Vprime ∘ u t, ψ t⟫ₛ)) t := by
  have hu := edp079GalerkinApproximation_continuousOn ib ((a n).d t)
  have hv := edp079GalerkinApproximation_continuousOn ib ((a n).dVelocity t)
  have hx := edp079GalerkinApproximationX_continuousOn ib ((a n).d t)
  have hb := edp079GalerkinApproximationXX_continuousOn ib ((a n).d t)
  have hvx := edp079GalerkinApproximationX_continuousOn ib ((a n).dVelocity t)
  have hp := edp079GalerkinApproximation_continuousOn ib (dψ t)
  have hpx := edp079GalerkinApproximationX_continuousOn ib (dψ t)
  have hpxx := edp079GalerkinApproximationXX_continuousOn ib (dψ t)
  have hpot := hVp.comp_continuousOn hu
  have rest (i : Fin n) : IntervalIntegrable (fun x =>
      edp079ContinuousWeakResidualDensity 0 ν γ 0 κ c Vprime
        (u t) (v t) (edp079GalerkinFieldTT bas (a n) t) (ux t) (b t) (vx t)
        ((bas).mode i).phi ((bas).mode i).phix ((bas).mode i).phixx x) volume 0 L := by
    have h₀ : ContinuousOn ((bas).mode i).phi (Set.uIcc 0 L) :=
      fun x _ => (((bas).mode i).hasDerivAt_phi x).continuousAt.continuousWithinAt
    have h₁ : ContinuousOn ((bas).mode i).phix (Set.uIcc 0 L) :=
      fun x _ => (((bas).mode i).hasDerivAt_phix x).continuousAt.continuousWithinAt
    have h₂ : ContinuousOn ((bas).mode i).phixx (Set.uIcc 0 L) :=
      fun x _ => ((family.finite n).hasDerivAt_phixx i x).continuousAt.continuousWithinAt
    simp only [edp079ContinuousWeakResidualDensity, edp079ContinuousIndurationFirstVariationDensity,
      zero_mul, zero_add, add_zero]
    apply ContinuousOn.intervalIntegrable
    exact (((((hvx.const_mul ν).mul h₁).add ((hv.const_mul γ).mul h₀)).add
      ((hx.const_mul κ).mul h₀)).sub (hpot.mul h₀)).add
        ((((hx.const_mul c).mul (hb.pow 2)).mul h₁).add
          ((((hx.pow 2).const_mul c).mul hb).mul h₂))
  have hd := edp079SpectralHalf_physical_balance_at family (a n) ρ ν γ ε κ c Vprime t hs rest
  have hr := edp079SpectralHalf_remainder_eq_weak_residual family (a n) ν γ κ c Vprime t rest
  rw [← hr, ← edp079P3SpectralX_sq family a n t] at hd
  convert hd using 1
  unfold edp079ContinuousWeakResidual edp079ContinuousWeakResidualDensity
    edp079ContinuousIndurationFirstVariationDensity edp079VirialFlux
  simp only [zero_mul, zero_add, add_zero, Function.comp_apply]
  simp_rw [mul_assoc ν, mul_assoc γ, mul_assoc κ]
  have h₁ : IntervalIntegrable (fun x => ν * (vx t x * ψx t x)) volume 0 L :=
    ((hvx.mul hpx).const_mul ν).intervalIntegrable
  have h₂ : IntervalIntegrable (fun x => γ * (v t x * ψ t x)) volume 0 L :=
    ((hv.mul hp).const_mul γ).intervalIntegrable
  have h₃ : IntervalIntegrable (fun x => κ * (ux t x * ψ t x)) volume 0 L :=
    ((hx.mul hp).const_mul κ).intervalIntegrable
  have h₄ : IntervalIntegrable (fun x => Vprime (u t x) * ψ t x) volume 0 L :=
    (hpot.mul hp).intervalIntegrable
  have h₅ : IntervalIntegrable (fun x => c * ux t x * (b t x) ^ 2 * ψx t x) volume 0 L :=
    (((hx.const_mul c).mul (hb.pow 2)).mul hpx).intervalIntegrable
  have h₆ : IntervalIntegrable (fun x => c * (ux t x) ^ 2 * b t x * ψxx t x) volume 0 L :=
    ((((hx.pow 2).const_mul c).mul hb).mul hpxx).intervalIntegrable
  rw [intervalIntegral.integral_add (((h₁.add h₂).add h₃).sub h₄) (h₅.add h₆),
    intervalIntegral.integral_sub ((h₁.add h₂).add h₃) h₄,
    intervalIntegral.integral_add (h₁.add h₂) h₃, intervalIntegral.integral_add h₁ h₂,
    intervalIntegral.integral_add h₅ h₆]
  simp only [intervalIntegral.integral_const_mul]
  ring

/-- The differentiated virial under the global Galerkin system. -/
theorem edp079Virial_hasDerivAt (ρ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (hVp : Continuous Vprime)
    (hs : EDP079GalerkinTrajectorySystem bas (a n) ρ ν γ ε κ c Vprime) (t : ℝ) :
    HasDerivAt (J ρ)
      (ρ * (∑ i : Fin n, √(family.eigenvalue i.val) * (a n).dVelocity t i ^ 2) -
        ε * X t ^ 2 - edp079VirialFlux family a n c t -
        (ν * ⟪vx t, ψx t⟫ₛ + γ * ⟪v t, ψ t⟫ₛ + κ * ⟪ux t, ψ t⟫ₛ -
          ⟪Vprime ∘ u t, ψ t⟫ₛ)) t :=
  edp079Virial_hasDerivAt_of_mode_residual family a n ρ ν γ ε κ c Vprime hVp t (hs t)

private theorem slope_sq_le (hL : 0 ≤ L) (t : ℝ) {U : ℝ} (hU : sqN (b t) ≤ U) :
    sqN (ux t) ≤ L ^ 2 * U := by
  have hx := edp079GalerkinApproximationX_continuousOn ib ((a n).d t)
  have hb := edp079GalerkinApproximationXX_continuousOn ib ((a n).d t)
  rw [Set.uIcc_of_le hL] at hx hb
  exact (edp079_poincare_1d hL hx hb (fun x _ =>
    edp079GalerkinApproximationX_hasDerivAt bas ((a n).d t) x)
    (edp079GalerkinFieldX_zero_left bas (a n) t)).trans
      (mul_le_mul_of_nonneg_left hU (sq_nonneg L))

private theorem diss_integrable (hL : 0 ≤ L) (hT : 0 ≤ T) :
    IntervalIntegrable (fun t => sqN (vx t)) volume 0 T := by
  have hc : Continuous (fun z : ℝ × ℝ => vx z.1 z.2) := by
    change Continuous (fun z : ℝ × ℝ => ∑ i, (a n).dVelocity z.1 i * ((bas).mode i).phix z.2)
    apply continuous_finsetSum
    intro i _
    have ha : Continuous (fun t => (a n).dVelocity t i) :=
      continuous_iff_continuousAt.2 fun t => ((a n).hasDerivAt_dVelocity t i).continuousAt
    have hx : Continuous ((bas).mode i).phix :=
      continuous_iff_continuousAt.2 fun x => (((bas).mode i).hasDerivAt_phix x).continuousAt
    exact (ha.comp continuous_fst).mul (hx.comp continuous_snd)
  have hi := (edp079P3_memLp_of_continuousOn (T := T) (L := L) hc.continuousOn).integrable_sq
  rw [edp079P3SpacetimeMeasure] at hi
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
  simpa only [IntegrableOn, intervalIntegral.integral_of_le hL, ← integral_Icc_eq_integral_Ioc] using
    hi.integral_prod_left

/-- The Galerkin equation bounds dissipation on any terminal subinterval by
its energy drop and the explicitly retained transport work. -/
theorem edp079Virial_dissipation_bound_between (hL : 0 < L) (hT : 0 ≤ T)
    {s : ℝ} (hs₀ : 0 ≤ s) (hsT : s ≤ T)
    {ρ ν γ ε κ c U V : ℝ} (hν : 0 < ν) (hγ : 0 ≤ γ)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    (hs : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ k : Fin n,
      edp079GalerkinTrajectoryModeResidual bas (a n) ρ ν γ ε κ c Vprime t k = 0)
    (ha : Continuous (a n).dAcceleration)
    (hU : ∀ t ∈ Set.Icc (0 : ℝ) T, sqN (b t) ≤ U)
    (hV : ∀ t ∈ Set.Icc (0 : ℝ) T, sqN (v t) ≤ V) :
    (∫ t in s..T, sqN (vx t)) ≤
      (edp079GalerkinEnergy bas (a n) ρ ε c P s -
        edp079GalerkinEnergy bas (a n) ρ ε c P T +
        (T - s) * (|κ| * √(L ^ 2 * U) * √V)) / ν := by
  let drift := |κ| * √(L ^ 2 * U) * √V
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
      HasDerivAt (edp079GalerkinEnergy bas (a n) ρ ε c P)
      (-(ν * sqN (vx t) + (γ * sqN (v t) + κ * ⟪ux t, v t⟫ₛ))) t :=
    edp079GalerkinEnergyIntegralPath_hasDerivAt_of_mode_residual_at t hL.le bas (a n)
      ρ ν γ ε κ c P Vprime hP hVp (hs t ht)
      (fun j => ((continuous_apply j).comp ha).continuousOn)
  have hsub : Set.uIcc s T ⊆ Set.uIcc (0 : ℝ) T := by
    rw [Set.uIcc_of_le hsT, Set.uIcc_of_le hT]
    exact Set.Icc_subset_Icc_left hs₀
  have hi := (diss_integrable family a n hL.le hT).mono_set hsub
  have hc : IntervalIntegrable (fun _ : ℝ => drift) volume s T := intervalIntegrable_const
  have hi' := hc.sub (hi.const_mul ν)
  have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hsT
    (fun t ht => (hd t ⟨hs₀.trans ht.1, ht.2⟩).continuousAt.continuousWithinAt)
    (fun t ht => (hd t ⟨hs₀.trans ht.1.le, ht.2.le⟩).hasDerivWithinAt)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hsT).1 hi') (by
      intro t ht
      have h := pair_bound hL.le (edp079GalerkinApproximationX_continuousOn ib ((a n).d t))
        (edp079GalerkinApproximation_continuousOn ib ((a n).dVelocity t))
        (Real.sqrt_le_sqrt (slope_sq_le family a n hL.le t (hU t ⟨hs₀.trans ht.1.le, ht.2.le⟩)))
        (Real.sqrt_le_sqrt (hV t ⟨hs₀.trans ht.1.le, ht.2.le⟩))
      have hh := (neg_le_abs (κ * ⟪ux t, v t⟫ₛ)).trans ((abs_mul _ _).le.trans
        (mul_le_mul_of_nonneg_left h (abs_nonneg κ)))
      have hg : 0 ≤ γ * sqN (v t) := mul_nonneg hγ (intervalIntegral.integral_nonneg hL.le
        (fun x _ => sq_nonneg (v t x)))
      change _ ≤ drift - ν * sqN (vx t)
      dsimp only [drift]
      linarith only [hh, hg])
  rw [intervalIntegral.integral_sub hc (hi.const_mul ν),
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul] at h
  apply (le_div_iff₀ hν).2
  dsimp only [drift] at h
  linarith

/-- Time integration of the energy identity, including transport. The bounds
`U,V` are on the squared curvature and velocity norms respectively. -/
theorem edp079Virial_dissipation_bound_on_interval (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c U V E₀ Em : ℝ} (_hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    (hs : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ k : Fin n,
      edp079GalerkinTrajectoryModeResidual bas (a n) ρ ν γ ε κ c Vprime t k = 0)
    (ha : Continuous (a n).dAcceleration)
    (hU : ∀ t ∈ Set.Icc (0 : ℝ) T, sqN (b t) ≤ U)
    (hV : ∀ t ∈ Set.Icc (0 : ℝ) T, sqN (v t) ≤ V)
    (h₀ : edp079GalerkinEnergy bas (a n) ρ ε c P 0 ≤ E₀)
    (hm : Em ≤ edp079GalerkinEnergy bas (a n) ρ ε c P T) :
    (∫ t in (0 : ℝ)..T, sqN (vx t)) ≤
      (E₀ - Em + T * (|κ| * √(L ^ 2 * U) * √V)) / ν := by
  have h := edp079Virial_dissipation_bound_between family a n hL hT
    (s := 0) le_rfl hT hν hγ hP hVp hs ha hU hV
  apply (le_div_iff₀ hν).2
  have := (le_div_iff₀ hν).1 h
  linarith

#print axioms edp079Virial_dissipation_bound_between

/-- Conversely, the energy drop differs from viscous dissipation by at most
the drag and transport work controlled on the same terminal interval. -/
theorem edp079Virial_energy_drop_bound_between (hL : 0 < L) (hT : 0 ≤ T)
    {s : ℝ} (hs₀ : 0 ≤ s) (hsT : s ≤ T)
    {ρ ν γ ε κ c U V : ℝ} (hγ : 0 ≤ γ)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    (hs : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ k : Fin n,
      edp079GalerkinTrajectoryModeResidual bas (a n) ρ ν γ ε κ c Vprime t k = 0)
    (ha : Continuous (a n).dAcceleration)
    (hU : ∀ t ∈ Set.Icc (0 : ℝ) T, sqN (b t) ≤ U)
    (hV : ∀ t ∈ Set.Icc (0 : ℝ) T, sqN (v t) ≤ V) :
    edp079GalerkinEnergy bas (a n) ρ ε c P s -
        edp079GalerkinEnergy bas (a n) ρ ε c P T ≤
      ν * (∫ t in s..T, sqN (vx t)) +
        (T - s) * (γ * V + |κ| * √(L ^ 2 * U) * √V) := by
  let drift := |κ| * √(L ^ 2 * U) * √V
  let E := edp079GalerkinEnergy bas (a n) ρ ε c P
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
      HasDerivAt E (-(ν * sqN (vx t) + (γ * sqN (v t) + κ * ⟪ux t, v t⟫ₛ))) t :=
    edp079GalerkinEnergyIntegralPath_hasDerivAt_of_mode_residual_at t hL.le bas (a n)
      ρ ν γ ε κ c P Vprime hP hVp (hs t ht)
      (fun j => ((continuous_apply j).comp ha).continuousOn)
  have hsub : Set.uIcc s T ⊆ Set.uIcc (0 : ℝ) T := by
    rw [Set.uIcc_of_le hsT, Set.uIcc_of_le hT]
    exact Set.Icc_subset_Icc_left hs₀
  have hi := (diss_integrable family a n hL.le hT).mono_set hsub
  have hc : IntervalIntegrable (fun _ : ℝ => γ * V + drift) volume s T := intervalIntegrable_const
  have hi' := (hi.const_mul ν).add hc
  have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hsT
    (g := fun t => -E t)
    (fun t ht => (hd t ⟨hs₀.trans ht.1, ht.2⟩).neg.continuousAt.continuousWithinAt)
    (fun t ht => (hd t ⟨hs₀.trans ht.1.le, ht.2.le⟩).neg.hasDerivWithinAt)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hsT).1 hi') (by
      intro t ht
      have hpair := pair_bound hL.le (edp079GalerkinApproximationX_continuousOn ib ((a n).d t))
        (edp079GalerkinApproximation_continuousOn ib ((a n).dVelocity t))
        (Real.sqrt_le_sqrt (slope_sq_le family a n hL.le t (hU t ⟨hs₀.trans ht.1.le, ht.2.le⟩)))
        (Real.sqrt_le_sqrt (hV t ⟨hs₀.trans ht.1.le, ht.2.le⟩))
      have hwork := (le_abs_self (κ * ⟪ux t, v t⟫ₛ)).trans ((abs_mul _ _).le.trans
        (mul_le_mul_of_nonneg_left hpair (abs_nonneg κ)))
      have hdrag := mul_le_mul_of_nonneg_left (hV t ⟨hs₀.trans ht.1.le, ht.2.le⟩) hγ
      change -(-(ν * sqN (vx t) + (γ * sqN (v t) + κ * ⟪ux t, v t⟫ₛ))) ≤
        ν * sqN (vx t) + (γ * V + drift)
      dsimp only [drift]
      linarith only [hwork, hdrag])
  rw [intervalIntegral.integral_add (hi.const_mul ν) hc, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at h
  dsimp only [E, drift] at h
  linarith

#print axioms edp079Virial_energy_drop_bound_between

/-- Two-sided terminal estimates identify uniform smallness of dissipation
with uniform smallness of the energy drop. -/
theorem edp079_terminal_dissipation_iff_energy_drop
    {T ν A B : ℝ} (hν : 0 < ν)
    (E Q : ℕ → ℝ → ℝ)
    (hleft : ∀ n s, 0 ≤ s → s ≤ T →
      ν * Q n s ≤ E n s - E n T + (T - s) * A)
    (hright : ∀ n s, 0 ≤ s → s ≤ T →
      E n s - E n T ≤ ν * Q n s + (T - s) * B) :
    (∀ ε > 0, ∃ δ > 0, ∀ n s, 0 ≤ s → s ≤ T → T - s < δ → Q n s < ε) ↔
      (∀ ε > 0, ∃ δ > 0, ∀ n s, 0 ≤ s → s ≤ T → T - s < δ →
        E n s - E n T < ε) := by
  have bound (C ε : ℝ) (hε : 0 < ε) :
      ∃ δ > 0, ∀ s, s ≤ T → T - s < δ → (T - s) * C < ε := by
    let δ := ε / (|C| + 1)
    have hd : 0 < δ := div_pos hε (by positivity)
    refine ⟨δ, hd, ?_⟩
    intro s hs hst
    have hC : C ≤ |C| + 1 := by have := le_abs_self C; linarith
    have hm := mul_le_mul_of_nonneg_left hC (sub_nonneg.mpr hs)
    have hmul := mul_lt_mul_of_pos_right hst (show 0 < |C| + 1 by positivity)
    have heq : δ * (|C| + 1) = ε := by
      dsimp [δ]
      field_simp
    linarith
  constructor
  · intro h ε hε
    obtain ⟨δ₁, hδ₁, h₁⟩ := h (ε / (2 * ν)) (by positivity)
    obtain ⟨δ₂, hδ₂, h₂⟩ := bound B (ε / 2) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
    intro n s hs₀ hsT hst
    have hq := h₁ n s hs₀ hsT (lt_of_lt_of_le hst (min_le_left _ _))
    have hb := h₂ s hsT (lt_of_lt_of_le hst (min_le_right _ _))
    have hq' : ν * Q n s < ε / 2 := by
      have h := mul_lt_mul_of_pos_left hq hν
      have heq : ν * (ε / (2 * ν)) = ε / 2 := by field_simp
      linarith
    linarith [hright n s hs₀ hsT]
  · intro h ε hε
    obtain ⟨δ₁, hδ₁, h₁⟩ := h (ν * ε / 2) (by positivity)
    obtain ⟨δ₂, hδ₂, h₂⟩ := bound A (ν * ε / 2) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
    intro n s hs₀ hsT hst
    have he := h₁ n s hs₀ hsT (lt_of_lt_of_le hst (min_le_left _ _))
    have ha := h₂ s hsT (lt_of_lt_of_le hst (min_le_right _ _))
    have := hleft n s hs₀ hsT
    nlinarith

#print axioms edp079_terminal_dissipation_iff_energy_drop

/-- For the projected equations, uniform terminal dissipation vanishes
exactly when the Galerkin energy drops are uniformly small near `T`. -/
theorem edp079Virial_terminal_dissipation_iff_energy_drop
    (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c U V : ℝ} (hν : 0 < ν) (hγ : 0 ≤ γ)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    (hs : ∀ n t, t ∈ Set.Icc (0 : ℝ) T → ∀ k : Fin n,
      edp079GalerkinTrajectoryModeResidual (family.finite n).toGalerkinFamily
        (a n) ρ ν γ ε κ c Vprime t k = 0)
    (ha : ∀ n, Continuous (a n).dAcceleration)
    (hU : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      sqN (edp079GalerkinFieldXX (family.finite n).toGalerkinFamily (a n) t) ≤ U)
    (hV : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      sqN (edp079GalerkinFieldT (family.finite n).toGalerkinFamily (a n) t) ≤ V) :
    (∀ η > 0, ∃ δ > 0, ∀ n s, 0 ≤ s → s ≤ T → T - s < δ →
      (∫ t in s..T, sqN (edp079GalerkinFieldXT
        (family.finite n).toGalerkinFamily (a n) t)) < η) ↔
    (∀ η > 0, ∃ δ > 0, ∀ n s, 0 ≤ s → s ≤ T → T - s < δ →
      edp079GalerkinEnergy (family.finite n).toGalerkinFamily (a n) ρ ε c P s -
        edp079GalerkinEnergy (family.finite n).toGalerkinFamily (a n) ρ ε c P T < η) := by
  apply edp079_terminal_dissipation_iff_energy_drop hν
    (A := |κ| * √(L ^ 2 * U) * √V)
    (B := γ * V + |κ| * √(L ^ 2 * U) * √V)
  · intro j s hs₀ hsT
    have h := edp079Virial_dissipation_bound_between family a j hL hT hs₀ hsT hν hγ
      hP hVp (hs j) (ha j) (hU j) (hV j)
    have h' := (le_div_iff₀ hν).1 h
    linarith
  · intro j s hs₀ hsT
    exact edp079Virial_energy_drop_bound_between family a j hL hT hs₀ hsT hγ
      hP hVp (hs j) (ha j) (hU j) (hV j)

#print axioms edp079Virial_terminal_dissipation_iff_energy_drop

/-- The dissipation estimate under the global Galerkin system. -/
theorem edp079Virial_dissipation_bound (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c U V E₀ Em : ℝ} (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    (hs : EDP079GalerkinTrajectorySystem bas (a n) ρ ν γ ε κ c Vprime)
    (hU : ∀ t ∈ Set.Icc (0 : ℝ) T, sqN (b t) ≤ U)
    (hV : ∀ t ∈ Set.Icc (0 : ℝ) T, sqN (v t) ≤ V)
    (h₀ : edp079GalerkinEnergy bas (a n) ρ ε c P 0 ≤ E₀)
    (hm : Em ≤ edp079GalerkinEnergy bas (a n) ρ ε c P T) :
    (∫ t in (0 : ℝ)..T, sqN (vx t)) ≤
      (E₀ - Em + T * (|κ| * √(L ^ 2 * U) * √V)) / ν :=
  edp079Virial_dissipation_bound_on_interval family a n hL hT hρ hν hγ hP hVp
    (fun t _ => hs t)
    (edp079GalerkinTrajectory_acceleration_continuous_of_system ib
      hL ρ ν γ ε κ c Vprime hρ.ne' hVp (a n) hs)
    hU hV h₀ hm

private theorem virial_abs (hρ : 0 ≤ ρ) (t : ℝ) {U V : ℝ}
    (hU : sqN (b t) ≤ U) (hV : sqN (v t) ≤ V) :
    |J ρ t| ≤ ρ * (V + U) / 2 := by
  have hm := edp079GalerkinApproximation_integral_sq_eq_massQuadraticForm
    ib ((a n).dVelocity t)
  unfold edp079GalerkinMassQuadraticForm at hm
  rw [(family.finite n).mass_orthonormal] at hm
  simp only [Matrix.one_apply, mul_ite, ite_mul, mul_one, zero_mul,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← sq] at hm
  change (∫ x in (0 : ℝ)..L, (edp079GalerkinApproximation bas ((a n).dVelocity t) x) ^ 2) ≤ V at hV
  rw [hm] at hV
  change (∫ x in (0 : ℝ)..L, (edp079GalerkinApproximationXX bas ((a n).d t) x) ^ 2) ≤ U at hU
  rw [edp079SpectralEigen_curvature_energy] at hU
  unfold edp079SpectralHalfVirial
  rw [abs_mul, abs_of_nonneg hρ, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hρ
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum (g := fun i : Fin n => (a n).dVelocity t i ^ 2 +
    family.eigenvalue i.val * (a n).d t i ^ 2) ?_).trans ?_
  · intro i _
    have h := sq_nonneg (|(a n).dVelocity t i| - √(family.eigenvalue i.val) * |(a n).d t i|)
    rw [sub_sq, mul_pow, Real.sq_sqrt (family.eigenvalue_pos _).le, sq_abs, sq_abs] at h
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    linarith
  · rw [Finset.sum_add_distrib]
    exact add_le_add hV hU

theorem edp079Galerkin_displacement_abs_of_curvature (hL : 0 < L) {U : ℝ} (t : ℝ) (hU : sqN (b t) ≤ U) :
    ∀ x ∈ Set.Icc (0 : ℝ) L, |u t x| ≤ √(L * (L ^ 2 * U)) := by
  have hu := edp079GalerkinApproximation_continuousOn ib ((a n).d t)
  have hx := edp079GalerkinApproximationX_continuousOn ib ((a n).d t)
  rw [Set.uIcc_of_le hL.le] at hu hx
  exact edp079_clamped_poincare_pointwise_L2 (u t) (ux t) (L ^ 2 * U) hL.le hu hx
    (fun x _ => edp079GalerkinField_spatial_hasDerivAt bas (a n) t x)
    (slope_sq_le family a n hL.le t hU) (edp079GalerkinField_zero_left bas (a n) t)

private theorem force_bound (hL : 0 < L) (Vprime : ℝ → ℝ) (hc : Continuous Vprime) (U : ℝ) :
    ∃ F : ℝ, ∀ n t, (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXX (family.finite n).toGalerkinFamily (a n) t x) ^ 2) ≤ U →
      √(∫ x in (0 : ℝ)..L, (Vprime (edp079GalerkinField
        (family.finite n).toGalerkinFamily (a n) t x)) ^ 2) ≤ F := by
  let R := √(L * (L ^ 2 * U))
  obtain ⟨y, _, hy⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (show -R ≤ R by dsimp [R]; linarith [Real.sqrt_nonneg (L * (L ^ 2 * U))]))
    (hc.pow 2).continuousOn
  refine ⟨√(L * (Vprime y) ^ 2), fun n t hU => Real.sqrt_le_sqrt ?_⟩
  have hu := edp079GalerkinApproximation_continuousOn
    (family.finite n).toEDP079IntervalIndependentGalerkinFamily ((a n).d t)
  have hi := ((hc.comp_continuousOn hu).pow 2).intervalIntegrable (μ := volume)
  have hp := edp079Galerkin_displacement_abs_of_curvature family a n hL t hU
  calc
    _ ≤ ∫ _ in (0 : ℝ)..L, (Vprime y) ^ 2 :=
      intervalIntegral.integral_mono_on hL.le hi intervalIntegrable_const
        (fun x hx' => hy (abs_le.mp (hp x hx')))
    _ = _ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- The projected equation tested against any Galerkin vector retains all
forces, including the two induration fluxes and transport. -/
theorem edp079Virial_acceleration_test_identity (hL : 0 < L)
    {ρ ν γ ε κ c : ℝ} {Vprime : ℝ → ℝ} (hVp : Continuous Vprime) (t : ℝ)
    (hs : ∀ k : Fin n,
      edp079GalerkinTrajectoryModeResidual bas (a n) ρ ν γ ε κ c Vprime t k = 0)
    (d : EDP079GalerkinCoefficients n) :
    let φ := edp079GalerkinApproximation bas d
    let φx := edp079GalerkinApproximationX bas d
    let φxx := edp079GalerkinApproximationXX bas d
    ρ * (∫ x in (0 : ℝ)..L, edp079GalerkinFieldTT bas (a n) t x * φ x) +
      ν * ⟪vx t, φx⟫ₛ + γ * ⟪v t, φ⟫ₛ +
      ε * ⟪b t, φxx⟫ₛ + κ * ⟪ux t, φ⟫ₛ +
      ((∫ x in (0 : ℝ)..L, c * ux t x * b t x ^ 2 * φx x) +
       (∫ x in (0 : ℝ)..L, c * ux t x ^ 2 * b t x * φxx x)) -
      (∫ x in (0 : ℝ)..L, Vprime (u t x) * φ x) = 0 := by
  let φ := edp079GalerkinApproximation bas d
  let φx := edp079GalerkinApproximationX bas d
  let φxx := edp079GalerkinApproximationXX bas d
  let acc := edp079GalerkinFieldTT bas (a n) t
  have hu : ContinuousOn (u t) (Set.uIcc 0 L) := by
    change ContinuousOn (fun x => u t x) _
    simp_rw [edp079GalerkinField_apply]
    exact edp079GalerkinApproximation_continuousOn ib ((a n).d t)
  have hv : ContinuousOn (v t) (Set.uIcc 0 L) := by
    change ContinuousOn (fun x => v t x) _
    simp_rw [edp079GalerkinFieldT_apply]
    exact edp079GalerkinApproximation_continuousOn ib ((a n).dVelocity t)
  have hacc : ContinuousOn acc (Set.uIcc 0 L) := by
    change ContinuousOn (fun x => edp079GalerkinFieldTT bas (a n) t x) _
    simp_rw [edp079GalerkinFieldTT_apply]
    exact edp079GalerkinApproximation_continuousOn ib ((a n).dAcceleration t)
  have hux : ContinuousOn (ux t) (Set.uIcc 0 L) := by
    change ContinuousOn (fun x => ux t x) _
    simp_rw [edp079GalerkinFieldX_apply]
    exact edp079GalerkinApproximationX_continuousOn ib ((a n).d t)
  have hb : ContinuousOn (b t) (Set.uIcc 0 L) := by
    change ContinuousOn (fun x => b t x) _
    simp_rw [edp079GalerkinFieldXX_apply]
    exact edp079GalerkinApproximationXX_continuousOn ib ((a n).d t)
  have hvx : ContinuousOn (vx t) (Set.uIcc 0 L) := by
    change ContinuousOn (fun x => vx t x) _
    simp_rw [edp079GalerkinFieldXT_apply]
    exact edp079GalerkinApproximationX_continuousOn ib ((a n).dVelocity t)
  have hφ := edp079GalerkinApproximation_continuousOn ib d
  have hφx := edp079GalerkinApproximationX_continuousOn ib d
  have hφxx := edp079GalerkinApproximationXX_continuousOn ib d
  have hmode := edp079GalerkinModeResidual_intervalIntegrable_of_fields hL.le bas (a n)
    ρ ν γ ε κ c Vprime hVp t
    (by simpa only [Set.uIcc_of_le hL.le] using hu)
    (by simpa only [Set.uIcc_of_le hL.le] using hv)
    (by simpa only [Set.uIcc_of_le hL.le] using hacc)
    (by simpa only [Set.uIcc_of_le hL.le] using hux)
    (by simpa only [Set.uIcc_of_le hL.le] using hb)
    (by simpa only [Set.uIcc_of_le hL.le] using hvx)
  have hres := edp079GalerkinTrajectory_weighted_residual_eq_at bas (a n)
    ρ ν γ ε κ c Vprime t d hmode
  have hz : (∑ k : Fin n, d k *
      edp079GalerkinTrajectoryModeResidual bas (a n) ρ ν γ ε κ c Vprime t k) = 0 := by
    simp only [hs, mul_zero, Finset.sum_const_zero]
  rw [hz] at hres
  change edp079ContinuousWeakResidual L ρ ν γ ε κ c Vprime
    (u t) (v t) acc (ux t) (b t) (vx t) φ φx φxx = 0 at hres
  have h₁ := (hacc.mul hφ).intervalIntegrable (μ := volume)
  have h₂ := (hvx.mul hφx).intervalIntegrable (μ := volume)
  have h₃ := (hv.mul hφ).intervalIntegrable (μ := volume)
  have h₄ := (hb.mul hφxx).intervalIntegrable (μ := volume)
  have h₅ := (hux.mul hφ).intervalIntegrable (μ := volume)
  have h₆ := (((hux.const_mul c).mul (hb.pow 2)).mul hφx).intervalIntegrable (μ := volume)
  have h₇ := ((((hux.pow 2).const_mul c).mul hb).mul hφxx).intervalIntegrable (μ := volume)
  have h₈ := ((hVp.comp_continuousOn hu).mul hφ).intervalIntegrable (μ := volume)
  unfold edp079ContinuousWeakResidual edp079ContinuousWeakResidualDensity
    edp079ContinuousIndurationFirstVariationDensity at hres
  have hsplit : (fun x => ρ * acc x * φ x + ν * vx t x * φx x +
      γ * v t x * φ x + ε * b t x * φxx x + κ * ux t x * φ x -
      Vprime (u t x) * φ x +
      (c * ux t x * b t x ^ 2 * φx x + c * ux t x ^ 2 * b t x * φxx x)) =
      fun x => ρ * (acc x * φ x) + ν * (vx t x * φx x) +
        γ * (v t x * φ x) + ε * (b t x * φxx x) + κ * (ux t x * φ x) +
        ((c * ux t x * b t x ^ 2 * φx x) + (c * ux t x ^ 2 * b t x * φxx x)) -
        Vprime (u t x) * φ x := by
    funext x
    ring
  rw [hsplit] at hres
  change (∫ x in (0 : ℝ)..L,
    ((((((fun x => ρ * (acc * φ) x) + (fun x => ν * ((vx t) * φx) x)) +
      (fun x => γ * ((v t) * φ) x)) + (fun x => ε * ((b t) * φxx) x)) +
      (fun x => κ * ((ux t) * φ) x)) +
      (((fun x => c * ux t x) * (b t) ^ 2 * φx) +
       ((fun x => c * ((ux t) ^ 2) x) * (b t) * φxx)) -
      ((Vprime ∘ u t) * φ)) x) = 0 at hres
  have hsub := intervalIntegral.integral_sub
    ((((((h₁.const_mul ρ).add (h₂.const_mul ν)).add (h₃.const_mul γ)).add
      (h₄.const_mul ε)).add (h₅.const_mul κ)).add (h₆.add h₇)) h₈
  have hadd₁ := intervalIntegral.integral_add
      (((((h₁.const_mul ρ).add (h₂.const_mul ν)).add (h₃.const_mul γ)).add
        (h₄.const_mul ε)).add (h₅.const_mul κ)) (h₆.add h₇)
  have hadd₂ := intervalIntegral.integral_add
      ((((h₁.const_mul ρ).add (h₂.const_mul ν)).add (h₃.const_mul γ)).add
        (h₄.const_mul ε)) (h₅.const_mul κ)
  have hadd₃ := intervalIntegral.integral_add
      (((h₁.const_mul ρ).add (h₂.const_mul ν)).add (h₃.const_mul γ)) (h₄.const_mul ε)
  have hadd₄ := intervalIntegral.integral_add
      ((h₁.const_mul ρ).add (h₂.const_mul ν)) (h₃.const_mul γ)
  have hadd₅ := intervalIntegral.integral_add (h₁.const_mul ρ) (h₂.const_mul ν)
  have hadd₆ := intervalIntegral.integral_add h₆ h₇
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Function.comp_apply] at hres hsub hadd₁ hadd₂ hadd₃ hadd₄ hadd₅ hadd₆
  rw [hsub, hadd₁, hadd₂, hadd₃, hadd₄, hadd₅, hadd₆] at hres
  simpa only [intervalIntegral.integral_const_mul] using hres

#print axioms edp079Virial_acceleration_test_identity

/-- The projected acceleration is controlled against each Galerkin test by
its gradient norm. The potential is retained as its instantaneous L² norm. -/
theorem edp079Virial_acceleration_gradient_dual_bound (hL : 0 < L)
    {ρ ν γ ε κ c U : ℝ} {Vprime : ℝ → ℝ} (hVp : Continuous Vprime) (t : ℝ)
    (hs : ∀ k : Fin n,
      edp079GalerkinTrajectoryModeResidual bas (a n) ρ ν γ ε κ c Vprime t k = 0)
    (hU : sqN (b t) ≤ U) (d : EDP079GalerkinCoefficients n) :
    let φ := edp079GalerkinApproximation bas d
    let φx := edp079GalerkinApproximationX bas d
    |ρ * (∫ x in (0 : ℝ)..L, edp079GalerkinFieldTT bas (a n) t x * φ x)| ≤
      (|ν| * √(sqN (vx t)) +
        L * (|γ| * √(sqN (v t)) + |κ| * √(sqN (ux t)) +
          √(sqN (Vprime ∘ u t))) +
        (|ε| + 4 * |c| * L * U) *
          √(sqN (edp079SpectralEigenApproximationXXX (family.finite n) ((a n).d t)))) *
        √(sqN φx) := by
  let φ := edp079GalerkinApproximation bas d
  let φx := edp079GalerkinApproximationX bas d
  let φxx := edp079GalerkinApproximationXX bas d
  have hp := edp079GalerkinApproximation_continuousOn ib d
  have hpx := edp079GalerkinApproximationX_continuousOn ib d
  have hpsq : sqN φ ≤ L ^ 2 * sqN φx :=
    edp079_poincare_1d hL.le
      (by simpa only [Set.uIcc_of_le hL.le] using hp)
      (by simpa only [Set.uIcc_of_le hL.le] using hpx)
      (fun x _ => by
        change HasDerivAt (fun y => ∑ j : Fin n, d j * ((bas).mode j).phi y)
          (∑ j : Fin n, d j * ((bas).mode j).phix x) x
        exact HasDerivAt.fun_sum (fun j _ => (((bas).mode j).hasDerivAt_phi x).const_mul (d j)))
      (edp079GalerkinApproximation_zero_left bas d)
  have hpn : √(sqN φ) ≤ L * √(sqN φx) := by
    have h := Real.sqrt_le_sqrt hpsq
    simpa only [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL.le] using h
  have hv : ContinuousOn (v t) (Set.uIcc 0 L) := by
    change ContinuousOn (fun x => v t x) _
    simp_rw [edp079GalerkinFieldT_apply]
    exact edp079GalerkinApproximation_continuousOn ib ((a n).dVelocity t)
  have hvx : ContinuousOn (vx t) (Set.uIcc 0 L) := by
    change ContinuousOn (fun x => vx t x) _
    simp_rw [edp079GalerkinFieldXT_apply]
    exact edp079GalerkinApproximationX_continuousOn ib ((a n).dVelocity t)
  have hu : ContinuousOn (u t) (Set.uIcc 0 L) := by
    change ContinuousOn (fun x => u t x) _
    simp_rw [edp079GalerkinField_apply]
    exact edp079GalerkinApproximation_continuousOn ib ((a n).d t)
  have hux : ContinuousOn (ux t) (Set.uIcc 0 L) := by
    change ContinuousOn (fun x => ux t x) _
    simp_rw [edp079GalerkinFieldX_apply]
    exact edp079GalerkinApproximationX_continuousOn ib ((a n).d t)
  have hvis := edp079_interval_integral_cauchy_schwarz hL.le _ _ hvx hpx
  have hdrag := pair_bound hL.le hv hp (le_refl _) hpn
  have htransport := pair_bound hL.le hux hp (le_refl _) hpn
  have hpotential := pair_bound hL.le (hVp.comp_continuousOn hu) hp (le_refl _) hpn
  have hb_eq : b t = edp079GalerkinApproximationXX bas ((a n).d t) := by
    funext x
    simp only [edp079GalerkinFieldXX_apply, edp079GalerkinApproximationXX_apply]
  have hx_eq : ux t = edp079GalerkinApproximationX bas ((a n).d t) := by
    funext x
    simp only [edp079GalerkinFieldX_apply, edp079GalerkinApproximationX_apply]
  have hel := edp079_elastic_gradient_dual_bound hL family a n t ε c U d (by
    rw [← hb_eq]
    exact hU)
  have hid := edp079Virial_acceleration_test_identity family a n hL hVp t hs d
  dsimp only at hid hel
  rw [← hx_eq, ← hb_eq] at hel
  change |ε * ⟪b t, φxx⟫ₛ +
      ((∫ x in (0 : ℝ)..L, c * ux t x * b t x ^ 2 * φx x) +
       (∫ x in (0 : ℝ)..L, c * ux t x ^ 2 * b t x * φxx x))| ≤ _ at hel
  dsimp only
  have h₁ := mul_le_mul_of_nonneg_left hvis (abs_nonneg ν)
  have h₂ := mul_le_mul_of_nonneg_left hdrag (abs_nonneg γ)
  have h₃ := mul_le_mul_of_nonneg_left htransport (abs_nonneg κ)
  rw [← abs_mul] at h₁ h₂ h₃
  simp only [Function.comp_apply] at hpotential ⊢
  dsimp only [φ, φx, φxx] at *
  apply abs_le.mpr
  constructor <;>
  nlinarith [le_abs_self (ν * ⟪vx t, φx⟫ₛ),
    le_abs_self (γ * ⟪v t, φ⟫ₛ), le_abs_self (κ * ⟪ux t, φ⟫ₛ),
    le_abs_self (∫ x in (0 : ℝ)..L, Vprime (u t x) * φ x),
    le_abs_self (ε * ⟪b t, φxx⟫ₛ +
      ((∫ x in (0 : ℝ)..L, c * ux t x * b t x ^ 2 * φx x) +
       (∫ x in (0 : ℝ)..L, c * ux t x ^ 2 * b t x * φxx x))),
    neg_abs_le (ν * ⟪vx t, φx⟫ₛ), neg_abs_le (γ * ⟪v t, φ⟫ₛ),
    neg_abs_le (κ * ⟪ux t, φ⟫ₛ),
    neg_abs_le (∫ x in (0 : ℝ)..L, Vprime (u t x) * φ x),
    neg_abs_le (ε * ⟪b t, φxx⟫ₛ +
      ((∫ x in (0 : ℝ)..L, c * ux t x * b t x ^ 2 * φx x) +
       (∫ x in (0 : ℝ)..L, c * ux t x ^ 2 * b t x * φxx x)))]

#print axioms edp079Virial_acceleration_gradient_dual_bound

/-- Even without a sign assumption on the potential or on `c`, P2 bounds
both energy endpoints: the displacement stays in a fixed compact interval. -/
private theorem energy_abs (hL : 0 < L) (ρ ε c : ℝ) {P : ℝ → ℝ} (hc : Continuous P)
    {U V M : ℝ} (hM : ∀ y, |y| ≤ √(L * (L ^ 2 * U)) → |P y| ≤ M)
    (t : ℝ) (hU : sqN (b t) ≤ U) (hV : sqN (v t) ≤ V) :
    |edp079GalerkinEnergy bas (a n) ρ ε c P t| ≤
      |ρ / 2| * V + (|ε / 2| + |c / 2| * (L * U)) * U + L * M := by
  have hx := edp079GalerkinApproximationX_continuousOn ib ((a n).d t)
  have hb := edp079GalerkinApproximationXX_continuousOn ib ((a n).d t)
  have hu := edp079GalerkinApproximation_continuousOn ib ((a n).d t)
  have hv := edp079GalerkinApproximation_continuousOn ib ((a n).dVelocity t)
  have U₀ : 0 ≤ U :=
    (intervalIntegral.integral_nonneg hL.le (fun x _ => sq_nonneg (b t x))).trans hU
  let k := |ε / 2| + |c / 2| * (L * U)
  have hk : 0 ≤ k := add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (mul_nonneg hL.le U₀))
  have hi : ContinuousOn (edp079ExactEnergyDensity ρ ε c P (u t) (ux t) (b t) (v t))
      (Set.uIcc 0 L) :=
    ((((hv.pow 2).const_mul _).add ((hb.pow 2).const_mul _)).add
      (((hx.pow 2).const_mul _).mul (hb.pow 2))).add (hc.comp_continuousOn hu)
  have h₁ : IntervalIntegrable (fun x => |ρ / 2| * (v t x) ^ 2) volume 0 L :=
    ((hv.pow 2).const_mul _).intervalIntegrable
  have h₂ : IntervalIntegrable (fun x => k * (b t x) ^ 2) volume 0 L :=
    ((hb.pow 2).const_mul _).intervalIntegrable
  have h₃ : IntervalIntegrable (fun _ : ℝ => M) volume 0 L := intervalIntegrable_const
  rw [Set.uIcc_of_le hL.le] at hx hb
  have hp := edp079_clamped_poincare_pointwise_L2 (ux t) (b t) U hL.le hx hb
    (fun x _ => edp079GalerkinApproximationX_hasDerivAt bas ((a n).d t) x) hU
    (edp079GalerkinFieldX_zero_left bas (a n) t)
  unfold edp079GalerkinEnergy
  refine (intervalIntegral.abs_integral_le_integral_abs hL.le).trans ?_
  calc
    _ ≤ ∫ x in (0 : ℝ)..L, (|ρ / 2| * (v t x) ^ 2 + k * (b t x) ^ 2) + M := by
      apply intervalIntegral.integral_mono_on hL.le hi.abs.intervalIntegrable ((h₁.add h₂).add h₃)
      intro x hx'
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (hp x hx') 2
      rw [sq_abs, Real.sq_sqrt (mul_nonneg hL.le U₀)] at hsq
      have hq := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq (abs_nonneg (c / 2))) (sq_nonneg (b t x))
      have hpot := hM _ (edp079Galerkin_displacement_abs_of_curvature family a n hL t hU x hx')
      unfold edp079ExactEnergyDensity
      refine (abs_add_le ..).trans ?_
      apply add_le_add _ hpot
      refine (abs_add_le ..).trans ?_
      refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
      simp only [abs_mul, abs_pow, sq_abs]
      dsimp only [k]
      linarith only [hq]
    _ ≤ _ := by
      rw [intervalIntegral.integral_add (h₁.add h₂) h₃, intervalIntegral.integral_add h₁ h₂,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      simp only [intervalIntegral.integral_const_mul]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hV (abs_nonneg (ρ / 2)))
        (mul_le_mul_of_nonneg_left hU hk)) le_rfl

/-- Integrate a one-sided differential balance. Only the two majorants must
be integrable; no a priori integral bound on the virial remainder is used. -/
private theorem integrate_rate {T m k R : ℝ} {j Y Q : ℝ → ℝ} (hT : 0 ≤ T)
    (hj : ContinuousOn j (Set.Icc 0 T))
    (hd : ∀ t ∈ Set.Ioo 0 T, ∃ r, HasDerivAt j r t ∧ r ≤ k * Q t + R - m * Y t)
    (hY : IntervalIntegrable Y volume 0 T) (hQ : IntervalIntegrable Q volume 0 T) :
    m * (∫ t in (0 : ℝ)..T, Y t) ≤
      k * (∫ t in (0 : ℝ)..T, Q t) + T * R + j 0 - j T := by
  have hC : IntervalIntegrable (fun _ : ℝ => R) volume 0 T := intervalIntegrable_const
  have hi := ((hQ.const_mul k).add hC).sub (hY.const_mul m)
  have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hT hj
    (g' := deriv j) (fun t ht => by
      obtain ⟨r, hr, _⟩ := hd t ht
      exact hr.deriv ▸ hr.hasDerivWithinAt)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).1 hi) (fun t ht => by
      obtain ⟨r, hr, hb⟩ := hd t ht
      exact hr.deriv ▸ hb)
  rw [intervalIntegral.integral_sub ((hQ.const_mul k).add hC) (hY.const_mul m),
    intervalIntegral.integral_add (hQ.const_mul k) hC, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  linarith

private theorem viscous_young {ν δ Q Z : ℝ} (hδ : 0 < δ) (hQ : 0 ≤ Q) :
    ν * √Q * Z ≤ δ * Z ^ 2 + ν ^ 2 / (4 * δ) * Q := by
  have hd : 0 < 4 * δ := by positivity
  have h := sq_nonneg (2 * δ * Z - ν * √Q)
  rw [sub_sq, mul_pow ν, Real.sq_sqrt hQ] at h
  field_simp [hδ.ne']
  nlinarith

/-- The integrated virial for the actual Galerkin fields. `H` controls only
the signed spatial flux, not a time integral; `D` below is proved from energy. -/
theorem edp079Virial_integrated_bound_of_flux_on_interval (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c U V E₀ Em H δ F Cv : ℝ} (hρ : 0 < ρ) (hν : 0 < ν)
    (hγ : 0 ≤ γ) (hδ : 0 < δ) (hsmall : H + δ < ε)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    (hs : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ k : Fin n,
      edp079GalerkinTrajectoryModeResidual bas (a n) ρ ν γ ε κ c Vprime t k = 0)
    (ha : Continuous (a n).dAcceleration)
    (hU : ∀ t ∈ Set.Icc (0 : ℝ) T, sqN (b t) ≤ U)
    (hV : ∀ t ∈ Set.Icc (0 : ℝ) T, sqN (v t) ≤ V)
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) T, √(sqN (Vprime ∘ u t)) ≤ F)
    (h₀ : edp079GalerkinEnergy bas (a n) ρ ε c P 0 ≤ E₀)
    (hm : Em ≤ edp079GalerkinEnergy bas (a n) ρ ε c P T)
    (hcoup : EDP079SpectralHalfH1Coupling family Cv)
    (hflux : ∀ t ∈ Set.Icc (0 : ℝ) T, -edp079VirialFlux family a n c t ≤ H * X t ^ 2) :
    let D := (E₀ - Em + T * (|κ| * √(L ^ 2 * U) * √V)) / ν
    let R := (γ * √V + |κ| * √(L ^ 2 * U) + F) * √U
    (∫ t in (0 : ℝ)..T, X t ^ 2) ≤
      ((ρ * Cv + ν ^ 2 / (4 * δ)) * D + T * R + ρ * (V + U)) / (ε - H - δ) := by
  intro D R
  let k := ρ * Cv + ν ^ 2 / (4 * δ)
  let m := ε - H - δ
  have kpos : 0 ≤ k := add_nonneg (mul_nonneg hρ.le hcoup.1)
    (div_nonneg (sq_nonneg ν) (by positivity))
  have rate (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :=
    edp079Virial_hasDerivAt_of_mode_residual family a n ρ ν γ ε κ c Vprime hVp t (hs t ht)
  have htbound (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
      ∃ r, HasDerivAt (J ρ) r t ∧ r ≤ k * sqN (vx t) + R - m * X t ^ 2 := by
    refine ⟨_, rate t ht, ?_⟩
    have hmass : sqN (ψ t) ≤ U := by
      dsimp only
      rw [edp079SpectralHalf_test_mass, ← edp079SpectralEigen_curvature_energy family]
      exact hU t ht
    have hp := edp079GalerkinApproximation_continuousOn ib (dψ t)
    have hpx := edp079GalerkinApproximationX_continuousOn ib (dψ t)
    have hv := edp079GalerkinApproximation_continuousOn ib ((a n).dVelocity t)
    have hx := edp079GalerkinApproximationX_continuousOn ib ((a n).d t)
    have hu := edp079GalerkinApproximation_continuousOn ib ((a n).d t)
    have hy := Real.sqrt_le_sqrt hmass
    have h₁ := pair_bound hL.le hv hp (Real.sqrt_le_sqrt (hV t ht)) hy
    have h₂ := pair_bound hL.le hx hp
      (Real.sqrt_le_sqrt (slope_sq_le family a n hL.le t (hU t ht))) hy
    have h₃ := (le_abs_self _).trans (pair_bound hL.le (hVp.comp_continuousOn hu)
      hp (hF t ht) hy)
    have h₄ := pair_bound hL.le (edp079GalerkinApproximationX_continuousOn ib ((a n).dVelocity t))
      hpx le_rfl (edp079SpectralHalf_test_gradient_norm_le hL family ((a n).d t))
    have hν' := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans h₄) hν.le
    have hγ' := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans h₁) hγ
    have hκ' := (neg_le_abs (κ * ⟪ux t, ψ t⟫ₛ)).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left h₂ (abs_nonneg κ)))
    have hY := viscous_young (ν := ν) (Z := X t) (Q := sqN (vx t)) hδ
      (intervalIntegral.integral_nonneg hL.le (fun x _ => sq_nonneg (vx t x)))
    have hA := mul_le_mul_of_nonneg_left
      (edp079SpectralHalf_velocity_control family (a n) Cv t hcoup) hρ.le
    change ν * (-⟪vx t, ψx t⟫ₛ) ≤ ν * (√(sqN (vx t)) * X t) at hν'
    change γ * (-⟪v t, ψ t⟫ₛ) ≤ γ * (√V * √U) at hγ'
    change ⟪Vprime ∘ u t, ψ t⟫ₛ ≤ F * √U at h₃
    dsimp only [k, R, m]
    linarith only [hA, hν', hY, hγ', hκ', h₃, hflux t ht]
  have hi := integrate_rate (j := J ρ) hT
    (fun t ht => (rate t ht).continuousAt.continuousWithinAt)
    (fun t ht => htbound t ⟨ht.1.le, ht.2.le⟩)
    (edp079P3SpectralX_sq_intervalIntegrable family a T n) (diss_integrable family a n hL.le hT)
  have hD := edp079Virial_dissipation_bound_on_interval family a n hL hT
    hρ hν hγ hP hVp hs ha hU hV h₀ hm
  have hk : k * (∫ t in (0 : ℝ)..T, sqN (vx t)) ≤ k * D :=
    mul_le_mul_of_nonneg_left hD kpos
  have hleft := (le_abs_self _).trans (virial_abs family a n hρ.le 0
    (hU 0 ⟨le_rfl, hT⟩) (hV 0 ⟨le_rfl, hT⟩))
  have hright := (neg_le_abs _).trans (virial_abs family a n hρ.le T
    (hU T ⟨hT, le_rfl⟩) (hV T ⟨hT, le_rfl⟩))
  apply (le_div_iff₀ (by linarith : 0 < ε - H - δ)).2
  change _ ≤ k * D + T * R + _
  change m * _ ≤ _ at hi
  dsimp only [m] at hi
  linarith

/-- The integrated virial estimate under the global Galerkin system. -/
theorem edp079Virial_integrated_bound_of_flux (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c U V E₀ Em H δ F Cv : ℝ} (hρ : 0 < ρ) (hν : 0 < ν)
    (hγ : 0 ≤ γ) (hδ : 0 < δ) (hsmall : H + δ < ε)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    (hs : EDP079GalerkinTrajectorySystem bas (a n) ρ ν γ ε κ c Vprime)
    (hU : ∀ t ∈ Set.Icc (0 : ℝ) T, sqN (b t) ≤ U)
    (hV : ∀ t ∈ Set.Icc (0 : ℝ) T, sqN (v t) ≤ V)
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) T, √(sqN (Vprime ∘ u t)) ≤ F)
    (h₀ : edp079GalerkinEnergy bas (a n) ρ ε c P 0 ≤ E₀)
    (hm : Em ≤ edp079GalerkinEnergy bas (a n) ρ ε c P T)
    (hcoup : EDP079SpectralHalfH1Coupling family Cv)
    (hflux : ∀ t ∈ Set.Icc (0 : ℝ) T, -edp079VirialFlux family a n c t ≤ H * X t ^ 2) :
    let D := (E₀ - Em + T * (|κ| * √(L ^ 2 * U) * √V)) / ν
    let R := (γ * √V + |κ| * √(L ^ 2 * U) + F) * √U
    (∫ t in (0 : ℝ)..T, X t ^ 2) ≤
      ((ρ * Cv + ν ^ 2 / (4 * δ)) * D + T * R + ρ * (V + U)) / (ε - H - δ) :=
  edp079Virial_integrated_bound_of_flux_on_interval family a n hL hT
    hρ hν hγ hδ hsmall hP hVp (fun t _ => hs t)
    (edp079GalerkinTrajectory_acceleration_continuous_of_system ib
      hL ρ ν γ ε κ c Vprime hρ.ne' hVp (a n) hs)
    hU hV hF h₀ hm hcoup hflux

/-- Mass orthonormality identifies the modal virial with the physical pairing. -/
theorem edp079Virial_eq_pairing (ρ t : ℝ) :
    J ρ t = ρ * ⟪v t, ψ t⟫ₛ := by
  have heq : (fun x => v t x * ψ t x) =
      fun x => ∑ i : Fin n, dψ t i * (v t x * ((bas).mode i).phi x) := by
    funext x
    change _ * (∑ i, dψ t i * ((bas).mode i).phi x) = _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hint (i : Fin n) : IntervalIntegrable
      (fun x => dψ t i * (v t x * ((bas).mode i).phi x)) volume 0 L :=
    (((edp079GalerkinApproximation_continuousOn ib ((a n).dVelocity t)).mul
      ((bas).mode i).phi_continuousOn).const_mul _).intervalIntegrable
  rw [heq, intervalIntegral.integral_finsetSum (fun i _ => hint i)]
  simp only [intervalIntegral.integral_const_mul, edp079SpectralHalfVirial]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have h := congrFun (edp079FractionH1ModeCoefficients_approximation family ((a n).dVelocity t)) i
  change (∫ x in (0 : ℝ)..L, v t x * ((bas).mode i).phi x) = _ at h
  rw [h]
  dsimp only [edp079SpectralHalfTestCoefficients]
  ring

section PhysicalRegime

variable (hL : 0 < L) (hT : 0 ≤ T)
  {ρ ν γ ε κ c U V : ℝ} (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ)
  {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
  (hs : ∀ j t, t ∈ Set.Icc (0 : ℝ) T → ∀ k : Fin j,
    edp079GalerkinTrajectoryModeResidual (family.finite j).toGalerkinFamily (a j)
      ρ ν γ ε κ c Vprime t k = 0)
  (ha : ∀ j, Continuous (a j).dAcceleration)
  (hU : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
    (∫ x in (0 : ℝ)..L, (edp079GalerkinFieldXX (family.finite j).toGalerkinFamily (a j) t x) ^ 2) ≤ U)
  (hV : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
    (∫ x in (0 : ℝ)..L, (edp079GalerkinFieldT (family.finite j).toGalerkinFamily (a j) t x) ^ 2) ≤ V)
  (hsmall : 4 * |c| * L * U * edp079VirialA2Constant < ε)

include hL hT hρ hν hγ hP hVp hs ha hU hV hsmall

/-- Uniform spectral and velocity-gradient bounds, from the projected
equations, the two P2 bounds on `[0,T]` and the stated smallness condition.
There is no sign condition on `c`, `κ` or `P`, nor any global bound on `Vprime`. -/
theorem edp079Virial_exists_BT_and_dissipation_on_interval :
    (∃ B : ℝ, 0 < B ∧ ∀ j, (∫ t in (0 : ℝ)..T, (edp079P3SpectralX family a j t) ^ 2) ≤ B) ∧
    ∃ D : ℝ, ∀ j, (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
      (edp079GalerkinFieldXT (family.finite j).toGalerkinFamily (a j) t x) ^ 2) ≤ D := by
  let H := 4 * |c| * L * U * edp079VirialA2Constant
  let δ := (ε - H) / 2
  have hmargin : H < ε := hsmall
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hm : H + δ < ε := by dsimp only [δ]; linarith
  let radius := √(L * (L ^ 2 * U))
  have hPc : Continuous P := continuous_iff_continuousAt.2 fun y => (hP y).continuousAt
  obtain ⟨y, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (show -radius ≤ radius by
      dsimp [radius]; linarith [Real.sqrt_nonneg (L * (L ^ 2 * U))])) hPc.abs.continuousOn
  let E := |ρ / 2| * V + (|ε / 2| + |c / 2| * (L * U)) * U + L * |P y|
  have hE (j t) (ht : t ∈ Set.Icc (0 : ℝ) T) :
      |edp079GalerkinEnergy (family.finite j).toGalerkinFamily (a j) ρ ε c P t| ≤ E :=
    energy_abs family a j hL ρ ε c hPc (fun _ hz => hmax (abs_le.mp hz))
      t (hU j t ht) (hV j t ht)
  obtain ⟨F, hF⟩ := force_bound family a hL Vprime hVp U
  obtain ⟨Cv, hCv⟩ : ∃ Cv, EDP079SpectralHalfH1Coupling family Cv :=
    ⟨_, edp079P3_half_H1_coupling_dyadic hL family⟩
  let D := (E - (-E) + T * (|κ| * √(L ^ 2 * U) * √V)) / ν
  let R := (γ * √V + |κ| * √(L ^ 2 * U) + F) * √U
  let B := ((ρ * Cv + ν ^ 2 / (4 * δ)) * D + T * R + ρ * (V + U)) / (ε - H - δ)
  have hd (j : ℕ) := edp079Virial_dissipation_bound_on_interval family a j hL hT hρ hν hγ hP hVp
    (hs j) (ha j) (hU j) (hV j) ((abs_le.mp (hE j 0 ⟨le_rfl, hT⟩)).2)
    ((abs_le.mp (hE j T ⟨hT, le_rfl⟩)).1)
  refine ⟨⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left ..), fun j => ?_⟩, D, hd⟩
  refine le_trans ?_ (le_max_right 1 B)
  exact edp079Virial_integrated_bound_of_flux_on_interval family a j hL hT hρ hν hγ hδ hm hP hVp
    (hs j) (ha j) (hU j) (hV j) (fun t ht => hF j t (hU j t ht))
    ((abs_le.mp (hE j 0 ⟨le_rfl, hT⟩)).2) ((abs_le.mp (hE j T ⟨hT, le_rfl⟩)).1)
    hCv (fun t ht => edp079_virial_flux_bound hL family a j t c U _
      (hU j t ht) (edp079GalerkinVirialA2_at hL family a j t))

theorem edp079Virial_exists_BT_on_interval :
    ∃ B : ℝ, 0 < B ∧ ∀ j, (∫ t in (0 : ℝ)..T, (edp079P3SpectralX family a j t) ^ 2) ≤ B :=
  (edp079Virial_exists_BT_and_dissipation_on_interval
    family a hL hT hρ hν hγ hP hVp hs ha hU hV hsmall).1

/-- The projected equations and virial smallness control the physical third
spatial derivative in space-time, uniformly in the Galerkin dimension. -/
theorem edp079Virial_exists_third_derivative_bound_on_interval :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
      (edp079SpectralEigenApproximationXXX (family.finite j) ((a j).d t) x) ^ 2) ≤ C := by
  obtain ⟨B, hB, hbound⟩ :=
    edp079Virial_exists_BT_on_interval family a hL hT hρ hν hγ hP hVp hs ha hU hV hsmall
  refine ⟨edp079VirialA2Constant ^ 2 * B, mul_nonneg (sq_nonneg _) hB.le, ?_⟩
  intro j
  have hc : Continuous (fun z : ℝ × ℝ =>
      edp079SpectralEigenApproximationXXX (family.finite j) ((a j).d z.1) z.2) := by
    change Continuous (fun z : ℝ × ℝ =>
      ∑ i : Fin j, (a j).d z.1 i * (family.finite j).mode_xxx i z.2)
    apply continuous_finsetSum
    intro i _
    have hd : Continuous (fun t => (a j).d t i) :=
      continuous_iff_continuousAt.2 fun t => ((a j).hasDerivAt_d t i).continuousAt
    have hx : Continuous ((family.finite j).mode_xxx i) :=
      continuous_iff_continuousAt.2 fun x =>
        ((family.finite j).hasDerivAt_phixxx i x).continuousAt
    exact (hd.comp continuous_fst).mul (hx.comp continuous_snd)
  have hi := (edp079P3_memLp_of_continuousOn (T := T) (L := L) hc.continuousOn).integrable_sq
  rw [edp079P3SpacetimeMeasure] at hi
  have hthird : IntervalIntegrable (fun t => ∫ x in (0 : ℝ)..L,
      (edp079SpectralEigenApproximationXXX (family.finite j) ((a j).d t) x) ^ 2) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
    simpa only [IntegrableOn, intervalIntegral.integral_of_le hL.le,
      ← integral_Icc_eq_integral_Ioc] using hi.integral_prod_left
  have hX := (edp079P3SpectralX_sq_intervalIntegrable family a T j).const_mul
    (edp079VirialA2Constant ^ 2)
  calc
    _ ≤ ∫ t in (0 : ℝ)..T, edp079VirialA2Constant ^ 2 * (edp079P3SpectralX family a j t) ^ 2 := by
      apply intervalIntegral.integral_mono_on hT hthird hX
      intro t _
      have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..L,
          (edp079SpectralEigenApproximationXXX (family.finite j) ((a j).d t) x) ^ 2 :=
        intervalIntegral.integral_nonneg hL.le fun _ _ => sq_nonneg _
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _)
        (edp079GalerkinVirialA2_at hL family a j t) 2
      rw [Real.sq_sqrt hnonneg, mul_pow] at hsq
      exact hsq
    _ = edp079VirialA2Constant ^ 2 * ∫ t in (0 : ℝ)..T,
        (edp079P3SpectralX family a j t) ^ 2 := intervalIntegral.integral_const_mul _ _
    _ ≤ edp079VirialA2Constant ^ 2 * B :=
      mul_le_mul_of_nonneg_left (hbound j) (sq_nonneg _)

#print axioms edp079Virial_exists_third_derivative_bound_on_interval

/-- The virial and uniform curvature bounds also control the fourth
power of the curvature in space-time, uniformly in the dimension. -/
theorem edp079Virial_exists_curvature_fourth_power_bound_on_interval :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
      (edp079GalerkinFieldXX (family.finite j).toGalerkinFamily (a j) t x) ^ 4) ≤ C := by
  obtain ⟨B, hB, hthird⟩ :=
    edp079Virial_exists_third_derivative_bound_on_interval
      family a hL hT hρ hν hγ hP hVp hs ha hU hV hsmall
  have hU0 : 0 ≤ U :=
    (intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)).trans
      (hU 0 0 ⟨le_rfl, hT⟩)
  refine ⟨9 * L * U * B, by positivity, fun j => ?_⟩
  have hc : Continuous (fun z : ℝ × ℝ =>
      edp079GalerkinFieldXX (family.finite j).toGalerkinFamily (a j) z.1 z.2) := by
    change Continuous (fun z : ℝ × ℝ =>
      ∑ i : Fin j, (a j).d z.1 i * ((family.finite j).toGalerkinFamily.mode i).phixx z.2)
    apply continuous_finsetSum
    intro i _
    have hd : Continuous (fun t => (a j).d t i) :=
      continuous_iff_continuousAt.2 fun t => ((a j).hasDerivAt_d t i).continuousAt
    have hx : Continuous ((family.finite j).toGalerkinFamily.mode i).phixx :=
      continuous_iff_continuousAt.2 fun x =>
        ((family.finite j).hasDerivAt_phixx i x).continuousAt
    exact (hd.comp continuous_fst).mul (hx.comp continuous_snd)
  have hk : Continuous (fun z : ℝ × ℝ =>
      edp079SpectralEigenApproximationXXX (family.finite j) ((a j).d z.1) z.2) := by
    change Continuous (fun z : ℝ × ℝ =>
      ∑ i : Fin j, (a j).d z.1 i * (family.finite j).mode_xxx i z.2)
    apply continuous_finsetSum
    intro i _
    have hd : Continuous (fun t => (a j).d t i) :=
      continuous_iff_continuousAt.2 fun t => ((a j).hasDerivAt_d t i).continuousAt
    have hx : Continuous ((family.finite j).mode_xxx i) :=
      continuous_iff_continuousAt.2 fun x =>
        ((family.finite j).hasDerivAt_phixxx i x).continuousAt
    exact (hd.comp continuous_fst).mul (hx.comp continuous_snd)
  have hw4 := (edp079P3_memLp_of_continuousOn (T := T) (L := L) (hc.pow 2).continuousOn).integrable_sq
  have hk2 := (edp079P3_memLp_of_continuousOn (T := T) (L := L) hk.continuousOn).integrable_sq
  rw [edp079P3SpacetimeMeasure] at hw4 hk2
  have hiw : IntervalIntegrable (fun t => ∫ x in (0 : ℝ)..L,
      (edp079GalerkinFieldXX (family.finite j).toGalerkinFamily (a j) t x) ^ 4) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
    simpa only [IntegrableOn, intervalIntegral.integral_of_le hL.le,
      ← integral_Icc_eq_integral_Ioc, Pi.pow_apply, ← pow_mul] using hw4.integral_prod_left
  have hik : IntervalIntegrable (fun t => ∫ x in (0 : ℝ)..L,
      (edp079SpectralEigenApproximationXXX (family.finite j) ((a j).d t) x) ^ 2) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
    simpa only [IntegrableOn, intervalIntegral.integral_of_le hL.le,
      ← integral_Icc_eq_integral_Ioc] using hk2.integral_prod_left
  calc
    _ ≤ ∫ t in (0 : ℝ)..T, (9 * L * U) * ∫ x in (0 : ℝ)..L,
        (edp079SpectralEigenApproximationXXX (family.finite j) ((a j).d t) x) ^ 2 := by
      apply intervalIntegral.integral_mono_on hT hiw (hik.const_mul (9 * L * U))
      intro t ht
      exact edp079Galerkin_curvature_fourth_power_bound hL family a j t U (hU j t ht)
    _ = (9 * L * U) * ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        (edp079SpectralEigenApproximationXXX (family.finite j) ((a j).d t) x) ^ 2 :=
      intervalIntegral.integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (hthird j) (by positivity)

#print axioms edp079Virial_exists_curvature_fourth_power_bound_on_interval

set_option maxHeartbeats 2000000 in
/-- Under the virial hypotheses, the entire projected acceleration admits a
dimension-independent square-integrable majorant on Galerkin tests. -/
theorem edp079Virial_acceleration_dual_L2_majorant :
    ∃ D B : ℝ, 0 ≤ D ∧ 0 ≤ B ∧
      let K := (|ε| + 4 * |c| * L * U) * edp079VirialA2Constant
      (∀ j t, t ∈ Set.Icc (0 : ℝ) T → ∀ d : EDP079GalerkinCoefficients j,
        |ρ * (∫ x in (0 : ℝ)..L,
          edp079GalerkinFieldTT (family.finite j).toGalerkinFamily (a j) t x *
            edp079GalerkinApproximation (family.finite j).toGalerkinFamily d x)| ≤
          √(3 * (ν ^ 2 * (∫ x in (0 : ℝ)..L,
              (edp079GalerkinFieldXT (family.finite j).toGalerkinFamily (a j) t x) ^ 2) +
            K ^ 2 * (edp079P3SpectralX family a j t) ^ 2 + D ^ 2)) *
          √(∫ x in (0 : ℝ)..L,
            (edp079GalerkinApproximationX (family.finite j).toGalerkinFamily d x) ^ 2)) ∧
      ∀ j, (∫ t in (0 : ℝ)..T,
        3 * (ν ^ 2 * (∫ x in (0 : ℝ)..L,
            (edp079GalerkinFieldXT (family.finite j).toGalerkinFamily (a j) t x) ^ 2) +
          K ^ 2 * (edp079P3SpectralX family a j t) ^ 2 + D ^ 2)) ≤ B := by
  obtain ⟨⟨BX, hBX, hX⟩, BD, hDiss⟩ :=
    edp079Virial_exists_BT_and_dissipation_on_interval
      family a hL hT hρ hν hγ hP hVp hs ha hU hV hsmall
  obtain ⟨F, hF⟩ := force_bound family a hL Vprime hVp U
  have hU₀ : 0 ≤ U :=
    (intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)).trans (hU 0 0 ⟨le_rfl, hT⟩)
  have hF₀ : 0 ≤ F := (Real.sqrt_nonneg _).trans (hF 0 0 (hU 0 0 ⟨le_rfl, hT⟩))
  let D := L * (|γ| * √V + |κ| * √(L ^ 2 * U) + F)
  let K := (|ε| + 4 * |c| * L * U) * edp079VirialA2Constant
  let B := max 0 (3 * (ν ^ 2 * BD + K ^ 2 * BX + T * D ^ 2))
  have hD₀ : 0 ≤ D := by dsimp [D]; positivity
  have hK₀ : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg (by positivity) edp079VirialA2Constant_pos.le
  refine ⟨D, B, hD₀, le_max_left .., ?_, ?_⟩
  · intro j t ht d
    have h := edp079Virial_acceleration_gradient_dual_bound
      family a j hL hVp t (hs j t ht) (hU j t ht) d
    have hv := Real.sqrt_le_sqrt (hV j t ht)
    have hx := Real.sqrt_le_sqrt (slope_sq_le family a j hL.le t (hU j t ht))
    have hf := hF j t (hU j t ht)
    have hq := edp079GalerkinVirialA2_at hL family a j t
    have hX₀ := edp079P3SpectralX_nonneg family a j t
    have hc₀ : 0 ≤ |ε| + 4 * |c| * L * U := by positivity
    have hv' := mul_le_mul_of_nonneg_left hv (abs_nonneg γ)
    have hx' := mul_le_mul_of_nonneg_left hx (abs_nonneg κ)
    have hq' := mul_le_mul_of_nonneg_left hq hc₀
    have hpoint : 0 ≤ ∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXT (family.finite j).toGalerkinFamily (a j) t x) ^ 2 :=
      intervalIntegral.integral_nonneg hL.le fun _ _ => sq_nonneg _
    let p := |ν| * √(∫ x in (0 : ℝ)..L,
      (edp079GalerkinFieldXT (family.finite j).toGalerkinFamily (a j) t x) ^ 2)
    let q := K * edp079P3SpectralX family a j t
    have hp₀ : 0 ≤ p := by dsimp [p]; positivity
    have hq₀ : 0 ≤ q := mul_nonneg hK₀ hX₀
    have hcoeff : |ν| * √(∫ x in (0 : ℝ)..L,
          (edp079GalerkinFieldXT (family.finite j).toGalerkinFamily (a j) t x) ^ 2) +
        L * (|γ| * √(∫ x in (0 : ℝ)..L,
            (edp079GalerkinFieldT (family.finite j).toGalerkinFamily (a j) t x) ^ 2) +
          |κ| * √(∫ x in (0 : ℝ)..L,
            (edp079GalerkinFieldX (family.finite j).toGalerkinFamily (a j) t x) ^ 2) +
          √(∫ x in (0 : ℝ)..L,
            (Vprime (edp079GalerkinField (family.finite j).toGalerkinFamily (a j) t x)) ^ 2)) +
        (|ε| + 4 * |c| * L * U) * √(∫ x in (0 : ℝ)..L,
          (edp079SpectralEigenApproximationXXX (family.finite j) ((a j).d t) x) ^ 2)
          ≤ p + q + D := by
      dsimp [p, q, K, D]
      nlinarith only [hq',
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hv' hx') hf) hL.le]
    have hnonneg : 0 ≤ 3 * (ν ^ 2 * (∫ x in (0 : ℝ)..L,
          (edp079GalerkinFieldXT (family.finite j).toGalerkinFamily (a j) t x) ^ 2) +
        K ^ 2 * (edp079P3SpectralX family a j t) ^ 2 + D ^ 2) := by positivity
    have hsquare : (p + q + D) ^ 2 ≤ 3 * (ν ^ 2 * (∫ x in (0 : ℝ)..L,
          (edp079GalerkinFieldXT (family.finite j).toGalerkinFamily (a j) t x) ^ 2) +
        K ^ 2 * (edp079P3SpectralX family a j t) ^ 2 + D ^ 2) := by
      have hp2 : p ^ 2 = ν ^ 2 * (∫ x in (0 : ℝ)..L,
          (edp079GalerkinFieldXT (family.finite j).toGalerkinFamily (a j) t x) ^ 2) := by
        dsimp [p]
        rw [mul_pow, sq_abs, Real.sq_sqrt hpoint]
      have hq2 : q ^ 2 = K ^ 2 * (edp079P3SpectralX family a j t) ^ 2 := by dsimp [q]; ring
      nlinarith only [hp2, hq2, sq_nonneg (p - q), sq_nonneg (p - D), sq_nonneg (q - D)]
    have hsqrt : p + q + D ≤ √(3 * (ν ^ 2 * (∫ x in (0 : ℝ)..L,
          (edp079GalerkinFieldXT (family.finite j).toGalerkinFamily (a j) t x) ^ 2) +
        K ^ 2 * (edp079P3SpectralX family a j t) ^ 2 + D ^ 2)) := by
      nlinarith only [hsquare, hp₀, hq₀, hD₀, Real.sq_sqrt hnonneg, Real.sqrt_nonneg (3 * (ν ^ 2 * (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXT (family.finite j).toGalerkinFamily (a j) t x) ^ 2) +
        K ^ 2 * (edp079P3SpectralX family a j t) ^ 2 + D ^ 2))]
    simp only [Function.comp_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hcoeff.trans hsqrt) (Real.sqrt_nonneg _))
  · intro j
    have hi := (diss_integrable family a j hL.le hT).const_mul (ν ^ 2)
    have hxint := (edp079P3SpectralX_sq_intervalIntegrable family a T j).const_mul (K ^ 2)
    calc
      _ = 3 * (ν ^ 2 * (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
            (edp079GalerkinFieldXT (family.finite j).toGalerkinFamily (a j) t x) ^ 2) +
          K ^ 2 * (∫ t in (0 : ℝ)..T, (edp079P3SpectralX family a j t) ^ 2) + T * D ^ 2) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (hi.add hxint) intervalIntegrable_const,
          intervalIntegral.integral_add hi hxint,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      _ ≤ 3 * (ν ^ 2 * BD + K ^ 2 * BX + T * D ^ 2) := by
        gcongr
        · exact hDiss j
        · exact hX j
      _ ≤ B := le_max_right _ _

#print axioms edp079Virial_acceleration_dual_L2_majorant

/-- The cubic force has a time-`L²` majorant in the dual of the physical
gradient seminorm, uniformly over Galerkin dimensions and test modes. -/
theorem edp079Virial_induration_dual_L2_bound :
    ∃ B : ℝ, 0 < B ∧
    let C := 4 * |c| * L * U * edp079VirialA2Constant
    0 ≤ C ∧
      (∀ n t, t ∈ Set.Icc (0 : ℝ) T → ∀ d : EDP079GalerkinCoefficients n,
        let F := (family.finite n).toGalerkinFamily
        let coeff := (a n).d t
        |(∫ x in (0 : ℝ)..L, c * edp079GalerkinApproximationX F coeff x *
            edp079GalerkinApproximationXX F coeff x ^ 2 * edp079GalerkinApproximationX F d x) +
          (∫ x in (0 : ℝ)..L, c * edp079GalerkinApproximationX F coeff x ^ 2 *
            edp079GalerkinApproximationXX F coeff x * edp079GalerkinApproximationXX F d x)| ≤
          C * edp079P3SpectralX family a n t *
            Real.sqrt (∫ x in (0 : ℝ)..L, edp079GalerkinApproximationX F d x ^ 2)) ∧
      ∀ n, (∫ t in (0 : ℝ)..T, (C * edp079P3SpectralX family a n t) ^ 2) ≤ C ^ 2 * B := by
  obtain ⟨B, hB, hX⟩ :=
    edp079Virial_exists_BT_on_interval family a hL hT hρ hν hγ hP hVp hs ha hU hV hsmall
  have hU₀ : 0 ≤ U :=
    (intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)).trans (hU 0 0 ⟨le_rfl, hT⟩)
  let C := 4 * |c| * L * U * edp079VirialA2Constant
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (by positivity) edp079VirialA2Constant_pos.le
  refine ⟨B, hB, hC, ?_, ?_⟩
  · intro n t ht d
    have h := edp079_induration_gradient_dual_bound hL family a n t c U d (hU n t ht)
    have h₃ := edp079GalerkinVirialA2_at hL family a n t
    have hcoef : 0 ≤ 4 * |c| * L * U := by positivity
    have hgrad : 0 ≤ Real.sqrt (∫ x in (0 : ℝ)..L,
        edp079GalerkinApproximationX (family.finite n).toGalerkinFamily d x ^ 2) :=
      Real.sqrt_nonneg _
    exact h.trans (by
      nlinarith [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h₃ hcoef) hgrad])
  · intro n
    calc
      _ = ∫ t in (0 : ℝ)..T, C ^ 2 * (edp079P3SpectralX family a n t) ^ 2 := by
        apply intervalIntegral.integral_congr
        intro t _
        ring
      _ = C ^ 2 * ∫ t in (0 : ℝ)..T, (edp079P3SpectralX family a n t) ^ 2 :=
        intervalIntegral.integral_const_mul _ _
      _ ≤ C ^ 2 * B := mul_le_mul_of_nonneg_left (hX n) (sq_nonneg _)

#print axioms edp079Virial_induration_dual_L2_bound

/-- Physical P3 in the smallness regime: the same indices give all three
strong space-time limits, with both spatial derivatives identified. -/
theorem edp079P3_of_virial_smallness_on_interval :
    ∃ (s : ℕ → ℕ) (u₀ p w : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)), StrictMono s ∧
      Tendsto (fun j => edp079P3DisplacementLp family a T (s j)) atTop (𝓝 u₀) ∧
      Tendsto (fun j => edp079P3SlopeLp family a T (s j)) atTop (𝓝 p) ∧
      Tendsto (fun j => edp079P3CurvatureLp hL.le family a T (s j)) atTop (𝓝 w) ∧
      EDP079P3WeakSpatialIdentification T L u₀ p w := by
  obtain ⟨_, _, hB⟩ := edp079Virial_exists_BT_on_interval
    family a hL hT hρ hν hγ hP hVp hs ha hU hV hsmall
  exact edp079P3_identified_subsequence_of_P2_and_integrated_bound hL.le hT family a hU hV hB

end PhysicalRegime

section GlobalPhysicalRegime

variable (hL : 0 < L) (hT : 0 ≤ T)
  {ρ ν γ ε κ c U V : ℝ} (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ)
  {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
  (hs : ∀ j, EDP079GalerkinTrajectorySystem (family.finite j).toGalerkinFamily (a j)
    ρ ν γ ε κ c Vprime)
  (hU : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
    (∫ x in (0 : ℝ)..L, (edp079GalerkinFieldXX (family.finite j).toGalerkinFamily (a j) t x) ^ 2) ≤ U)
  (hV : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
    (∫ x in (0 : ℝ)..L, (edp079GalerkinFieldT (family.finite j).toGalerkinFamily (a j) t x) ^ 2) ≤ V)
  (hsmall : 4 * |c| * L * U * edp079VirialA2Constant < ε)

include hL hT hρ hν hγ hP hVp hs hU hV hsmall

theorem edp079Virial_exists_BT_and_dissipation :
    (∃ B : ℝ, 0 < B ∧ ∀ j, (∫ t in (0 : ℝ)..T, (edp079P3SpectralX family a j t) ^ 2) ≤ B) ∧
    ∃ D : ℝ, ∀ j, (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
      (edp079GalerkinFieldXT (family.finite j).toGalerkinFamily (a j) t x) ^ 2) ≤ D :=
  edp079Virial_exists_BT_and_dissipation_on_interval family a hL hT hρ hν hγ hP hVp
    (fun j t _ => hs j t)
    (fun j => edp079GalerkinTrajectory_acceleration_continuous_of_system
      (family.finite j).toEDP079IntervalIndependentGalerkinFamily
      hL ρ ν γ ε κ c Vprime hρ.ne' hVp (a j) (hs j))
    hU hV hsmall

theorem edp079Virial_exists_BT :
    ∃ B : ℝ, 0 < B ∧ ∀ j, (∫ t in (0 : ℝ)..T, (edp079P3SpectralX family a j t) ^ 2) ≤ B :=
  (edp079Virial_exists_BT_and_dissipation family a hL hT hρ hν hγ hP hVp hs hU hV hsmall).1

theorem edp079P3_of_virial_smallness :
    ∃ (s : ℕ → ℕ) (u₀ p w : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)), StrictMono s ∧
      Tendsto (fun j => edp079P3DisplacementLp family a T (s j)) atTop (𝓝 u₀) ∧
      Tendsto (fun j => edp079P3SlopeLp family a T (s j)) atTop (𝓝 p) ∧
      Tendsto (fun j => edp079P3CurvatureLp hL.le family a T (s j)) atTop (𝓝 w) ∧
      EDP079P3WeakSpatialIdentification T L u₀ p w := by
  obtain ⟨_, _, hB⟩ :=
    edp079Virial_exists_BT family a hL hT hρ hν hγ hP hVp hs hU hV hsmall
  exact edp079P3_identified_subsequence_of_P2_and_integrated_bound hL.le hT family a hU hV hB

end GlobalPhysicalRegime

end EDP079

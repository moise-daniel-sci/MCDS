module

public import MCDS.EDP079GalerkinP4Nonlinear

/-! # The finite-dimensional space-time modal balance for EDP 079

The projected equation determines the mass-weighted modal acceleration. Testing
this scalar derivative in time keeps the initial velocity and requires no
endpoint derivative of the time test or global regularity of the force.
-/

@[expose] public section

open MeasureTheory

namespace EDP079

noncomputable def edp079P4GalerkinModalForce {L : ℝ} {n : ℕ}
    (basis : EDP079BiharmonicEigenGalerkinFamily L n)
    (a : EDP079GalerkinTrajectory n) (ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (k : Fin n) (t : ℝ) : ℝ := by
  let F := basis.toEDP079IntervalIndependentGalerkinFamily.toGalerkinFamily
  exact ∫ x in (0 : ℝ)..L,
    ν * (edp079GalerkinFieldXT F a t x * (F.mode k).phix x) +
    γ * (edp079GalerkinFieldT F a t x * (F.mode k).phi x) +
    ε * (edp079GalerkinFieldXX F a t x * (F.mode k).phixx x) +
    κ * (edp079GalerkinFieldX F a t x * (F.mode k).phi x) +
    (c * (edp079GalerkinFieldX F a t x * edp079GalerkinFieldXX F a t x ^ 2 *
        (F.mode k).phix x) +
      c * (edp079GalerkinFieldX F a t x ^ 2 * edp079GalerkinFieldXX F a t x *
        (F.mode k).phixx x) -
      Vprime (edp079GalerkinField F a t x) * (F.mode k).phi x)

/-- A temporal test on the closed interval, free at the initial endpoint. -/
structure EDP079P4TimeTest (T : ℝ) where
  eta : ℝ → ℝ
  eta' : ℝ → ℝ
  hc : ContinuousOn eta (Set.Icc 0 T)
  hdc : ContinuousOn eta' (Set.Icc 0 T)
  deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt eta (eta' t) t
  zero_T : eta T = 0

/-- The integrated weak residual. Each field is paired separately so that its
own convergence topology can be used in the limit. -/
noncomputable def edp079P4ModalResidual (T L ρ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (u p w v q : ℝ × ℝ → ℝ) (η : EDP079P4TimeTest T) (φ : EDP079RegularClampedTest L) : ℝ :=
  let μ := edp079P3SpacetimeMeasure T L;
  -ρ * (∫ z, v z * (η.eta' z.1 * φ.phi z.2) ∂μ) +
    ν * (∫ z, q z * (η.eta z.1 * φ.phix z.2) ∂μ) +
    γ * (∫ z, v z * (η.eta z.1 * φ.phi z.2) ∂μ) +
    ε * (∫ z, w z * (η.eta z.1 * φ.phixx z.2) ∂μ) +
    κ * (∫ z, p z * (η.eta z.1 * φ.phi z.2) ∂μ) +
    edp079P4NonlinearResidual μ c Vprime u p w (fun z => η.eta z.1 * φ.phi z.2)
      (fun z => η.eta z.1 * φ.phix z.2) (fun z => η.eta z.1 * φ.phixx z.2)

variable {T L : ℝ} {n : ℕ}

local notation "Q" => Set.prod (Set.Icc (0 : ℝ) T) (Set.Icc (0 : ℝ) L)
local notation "μ" => edp079P3SpacetimeMeasure T L

private theorem integrable_rect {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f Q) :
    Integrable f μ := by
  rw [edp079P3SpacetimeMeasure, Measure.prod_restrict]
  exact hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

private theorem time_factor {e : ℝ → ℝ} (he : ContinuousOn e (Set.Icc 0 T)) :
    ContinuousOn (fun z : ℝ × ℝ => e z.1) Q :=
  he.comp continuous_fst.continuousOn (fun _ hz => hz.1)

private theorem slice_integrable (hT : 0 ≤ T) (hL : 0 ≤ L)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f Q) :
    IntervalIntegrable (fun t => ∫ x in (0 : ℝ)..L, f (t, x)) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
  simpa only [IntegrableOn, intervalIntegral.integral_of_le hL, ← integral_Icc_eq_integral_Ioc]
    using (integrable_rect hf).integral_prod_left

private theorem fubini_test (hT : 0 ≤ T) (hL : 0 ≤ L)
    {e : ℝ → ℝ} (he : ContinuousOn e (Set.Icc 0 T)) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f Q) :
    (∫ z, e z.1 * f z ∂μ) = ∫ t in (0 : ℝ)..T, e t * (∫ x in (0 : ℝ)..L, f (t, x)) := by
  rw [edp079P3SpacetimeMeasure, integral_prod (fun z => e z.1 * f z)
    (integrable_rect ((time_factor he).mul hf))]
  simp only [intervalIntegral.integral_of_le hL, intervalIntegral.integral_of_le hT,
    ← integral_Icc_eq_integral_Ioc, integral_const_mul]

theorem edp079P4_integral_rest {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    (ν γ ε κ c : ℝ) {a b d e f g h : Ω → ℝ} (ha : Integrable a m) (hb : Integrable b m)
    (hd : Integrable d m) (he : Integrable e m) (hf : Integrable f m) (hg : Integrable g m)
    (hh : Integrable h m) :
    (∫ z, ν * a z + γ * b z + ε * d z + κ * e z + (c * f z + c * g z - h z) ∂m) =
      ν * (∫ z, a z ∂m) + γ * (∫ z, b z ∂m) + ε * (∫ z, d z ∂m) + κ * (∫ z, e z ∂m) +
        (c * (∫ z, f z ∂m) + c * (∫ z, g z ∂m) - ∫ z, h z ∂m) := by
  simp (disch := fun_prop) only [integral_add, integral_sub, integral_const_mul]

/-- Inertial integration by parts in one temporal coordinate, with the initial
trace and with derivative assumptions only inside the time interval. -/
theorem edp079P4_time_ibp (hT : 0 ≤ T) (η : EDP079P4TimeTest T)
    {b b' : ℝ → ℝ} (hb : ContinuousOn b (Set.Icc 0 T))
    (hd : ∀ t ∈ Set.Ioo 0 T, HasDerivAt b (b' t) t)
    (hi : IntervalIntegrable b' volume 0 T) :
    (∫ t in (0 : ℝ)..T, η.eta t * b' t) =
      -(η.eta 0 * b 0) - ∫ t in (0 : ℝ)..T, η.eta' t * b t := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (by simpa only [Set.uIcc_of_le hT] using η.hc)
    (by simpa only [Set.uIcc_of_le hT] using hb)
    (by simpa only [min_eq_left hT, max_eq_right hT] using η.deriv)
    (by simpa only [min_eq_left hT, max_eq_right hT] using hd)
    ((by simpa only [Set.uIcc_of_le hT] using η.hdc :
      ContinuousOn η.eta' (Set.uIcc 0 T)).intervalIntegrable) hi
  simpa only [η.zero_T, zero_mul, zero_sub] using h

variable (basis : EDP079BiharmonicEigenGalerkinFamily L n) (a : EDP079GalerkinTrajectory n)
local notation "bas" => EDP079IntervalIndependentGalerkinFamily.toGalerkinFamily
  (EDP079BiharmonicEigenGalerkinFamily.toEDP079IntervalIndependentGalerkinFamily basis)
local notation "U" => edp079GalerkinField bas a
local notation "P" => edp079GalerkinFieldX bas a
local notation "W" => edp079GalerkinFieldXX bas a
local notation "V" => edp079GalerkinFieldT bas a
local notation "A" => edp079GalerkinFieldTT bas a
local notation "D" => edp079GalerkinFieldXT bas a

private theorem mass_pair (m : EDP079GalerkinCoefficients n) (k : Fin n) :
    (∫ x in (0 : ℝ)..L, edp079GalerkinApproximation bas m x * ((bas).mode k).phi x) = m k := by
  simpa only [EDP079IntervalIndependentGalerkinFamily_mode, one_mul, basis.mass_orthonormal,
    Matrix.one_mulVec] using edp079GalerkinInertialModeTerm_integral
      basis.toEDP079IntervalIndependentGalerkinFamily 1 m k

theorem edp079P4_velocity_modal_coefficient (k : Fin n) (t : ℝ) :
    (∫ x in (0 : ℝ)..L,
      edp079GalerkinFieldT bas a t x * ((bas).mode k).phi x) = a.dVelocity t k := by
  simp only [edp079GalerkinFieldT, mass_pair]

private theorem mode_c (k : Fin n) : Continuous ((bas).mode k).phi :=
  continuous_iff_continuousAt.2 fun x => (((bas).mode k).hasDerivAt_phi x).continuousAt

private theorem mode_x_c (k : Fin n) : Continuous ((bas).mode k).phix :=
  continuous_iff_continuousAt.2 fun x => (((bas).mode k).hasDerivAt_phix x).continuousAt

private theorem mode_xx_c (k : Fin n) : Continuous ((bas).mode k).phixx :=
  continuous_iff_continuousAt.2 fun x => (basis.hasDerivAt_phixx k x).continuousAt

private theorem coord_c (k : Fin n) : Continuous (fun t => a.d t k) :=
  continuous_iff_continuousAt.2 fun t => (a.hasDerivAt_d t k).continuousAt

private theorem velocity_c (k : Fin n) : Continuous (fun t => a.dVelocity t k) :=
  continuous_iff_continuousAt.2 fun t => (a.hasDerivAt_dVelocity t k).continuousAt

private theorem field_c {m : ℝ → Fin n → ℝ} {g : Fin n → ℝ → ℝ}
    (hm : ∀ i, ContinuousOn (fun t => m t i) (Set.Icc 0 T)) (hg : ∀ i, Continuous (g i)) :
    ContinuousOn (fun z : ℝ × ℝ => ∑ i, m z.1 i * g i z.2) Q := by
  apply continuousOn_finsetSum
  intro i _
  exact (time_factor (hm i)).mul (((hg i).comp continuous_snd).continuousOn)

theorem edp079P4_galerkin_modal_acceleration_force
    (hL : 0 ≤ L) (hVp : Continuous Vprime)
    (hs : ∀ t ∈ Set.Icc (0 : ℝ) T,
      edp079GalerkinTrajectoryModeResidual bas a ρ ν γ ε κ c Vprime t k = 0)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ρ * a.dAcceleration t k +
      edp079P4GalerkinModalForce basis a ν γ ε κ c Vprime k t = 0 := by
  let φ := (bas).mode k
  let G (z : ℝ × ℝ) := ν * (D z.1 z.2 * φ.phix z.2) + γ * (V z.1 z.2 * φ.phi z.2) +
    ε * (W z.1 z.2 * φ.phixx z.2) + κ * (P z.1 z.2 * φ.phi z.2) +
      (c * ((P z.1 z.2 * W z.1 z.2 ^ 2) * φ.phix z.2) +
       c * ((P z.1 z.2 ^ 2 * W z.1 z.2) * φ.phixx z.2) - Vprime (U z.1 z.2) * φ.phi z.2)
  have hp : ContinuousOn (fun z : ℝ × ℝ => P z.1 z.2) Q :=
    field_c (fun i => (coord_c a i).continuousOn) (mode_x_c basis)
  have hw : ContinuousOn (fun z : ℝ × ℝ => W z.1 z.2) Q :=
    field_c (fun i => (coord_c a i).continuousOn) (mode_xx_c basis)
  have hv : ContinuousOn (fun z : ℝ × ℝ => V z.1 z.2) Q :=
    field_c (fun i => (velocity_c a i).continuousOn) (mode_c basis)
  have hq : ContinuousOn (fun z : ℝ × ℝ => D z.1 z.2) Q :=
    field_c (fun i => (velocity_c a i).continuousOn) (mode_x_c basis)
  have hu : ContinuousOn (fun z : ℝ × ℝ => U z.1 z.2) Q :=
    field_c (fun i => (coord_c a i).continuousOn) (mode_c basis)
  have h₀ : ContinuousOn (fun z : ℝ × ℝ => φ.phi z.2) Q :=
    ((mode_c basis k).comp continuous_snd).continuousOn
  have h₁ : ContinuousOn (fun z : ℝ × ℝ => φ.phix z.2) Q :=
    ((mode_x_c basis k).comp continuous_snd).continuousOn
  have h₂ : ContinuousOn (fun z : ℝ × ℝ => φ.phixx z.2) Q :=
    ((mode_xx_c basis k).comp continuous_snd).continuousOn
  have hG : ContinuousOn G Q :=
    (((((hq.mul h₁).const_mul ν).add ((hv.mul h₀).const_mul γ)).add
      ((hw.mul h₂).const_mul ε)).add ((hp.mul h₀).const_mul κ)).add
      (((((hp.mul (hw.pow 2)).mul h₁).const_mul c).add
        ((((hp.pow 2).mul hw).mul h₂).const_mul c)).sub
          ((hVp.continuousOn.comp hu (fun _ _ => Set.mem_univ _)).mul h₀))
  have hforce :
      (∫ x in (0 : ℝ)..L, G (t, x)) =
        -(ρ * a.dAcceleration t k) := by
    have hfx : ContinuousOn (fun x => G (t, x)) (Set.uIcc 0 L) := by
      rw [Set.uIcc_of_le hL]
      exact hG.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hx => ⟨ht, hx⟩)
    have hac : ContinuousOn (A t) (Set.uIcc 0 L) :=
      edp079GalerkinApproximation_continuousOn
        basis.toEDP079IntervalIndependentGalerkinFamily _
    have he := hs t ht
    change (∫ x in (0 : ℝ)..L, edp079ContinuousWeakResidualDensity ρ ν γ ε κ c Vprime
      (U t) (V t) (A t) (P t) (W t) (D t) φ.phi φ.phix φ.phixx x) = 0 at he
    have hsum : (∫ x in (0 : ℝ)..L, ρ * (A t x * φ.phi x) + G (t, x)) = 0 := by
      apply Eq.trans _ he
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only [edp079ContinuousWeakResidualDensity,
        edp079ContinuousIndurationFirstVariationDensity, G]
      ring
    have hmass : IntervalIntegrable (fun x => ρ * (A t x * φ.phi x)) volume 0 L :=
      ((hac.mul φ.phi_continuousOn).const_mul ρ).intervalIntegrable
    rw [intervalIntegral.integral_add hmass hfx.intervalIntegrable,
      intervalIntegral.integral_const_mul] at hsum
    change ρ * (∫ x in (0 : ℝ)..L,
      edp079GalerkinApproximation bas (a.dAcceleration t) x * φ.phi x) +
        (∫ x in (0 : ℝ)..L, G (t, x)) = 0 at hsum
    rw [mass_pair] at hsum
    linarith
  change ρ * a.dAcceleration t k + ∫ x in (0 : ℝ)..L, G (t, x) = 0
  rw [hforce]
  ring

theorem edp079P4_galerkin_modal_force_fubini
    (hT : 0 ≤ T) (hL : 0 ≤ L) (hVp : Continuous Vprime) (k : Fin n) :
    ν * (∫ z, D z.1 z.2 * ((bas).mode k).phix z.2 ∂μ) +
    γ * (∫ z, V z.1 z.2 * ((bas).mode k).phi z.2 ∂μ) +
    ε * (∫ z, W z.1 z.2 * ((bas).mode k).phixx z.2 ∂μ) +
    κ * (∫ z, P z.1 z.2 * ((bas).mode k).phi z.2 ∂μ) +
    c * (∫ z, P z.1 z.2 * W z.1 z.2 ^ 2 * ((bas).mode k).phix z.2 ∂μ) +
    c * (∫ z, P z.1 z.2 ^ 2 * W z.1 z.2 * ((bas).mode k).phixx z.2 ∂μ) -
    (∫ z, Vprime (U z.1 z.2) * ((bas).mode k).phi z.2 ∂μ) =
      ∫ t in (0 : ℝ)..T,
        edp079P4GalerkinModalForce basis a ν γ ε κ c Vprime k t := by
  let φ := (bas).mode k
  let G (z : ℝ × ℝ) := ν * (D z.1 z.2 * φ.phix z.2) + γ * (V z.1 z.2 * φ.phi z.2) +
    ε * (W z.1 z.2 * φ.phixx z.2) + κ * (P z.1 z.2 * φ.phi z.2) +
      (c * ((P z.1 z.2 * W z.1 z.2 ^ 2) * φ.phix z.2) +
       c * ((P z.1 z.2 ^ 2 * W z.1 z.2) * φ.phixx z.2) -
        Vprime (U z.1 z.2) * φ.phi z.2)
  have hp : ContinuousOn (fun z : ℝ × ℝ => P z.1 z.2) Q :=
    field_c (fun i => (coord_c a i).continuousOn) (mode_x_c basis)
  have hw : ContinuousOn (fun z : ℝ × ℝ => W z.1 z.2) Q :=
    field_c (fun i => (coord_c a i).continuousOn) (mode_xx_c basis)
  have hv : ContinuousOn (fun z : ℝ × ℝ => V z.1 z.2) Q :=
    field_c (fun i => (velocity_c a i).continuousOn) (mode_c basis)
  have hq : ContinuousOn (fun z : ℝ × ℝ => D z.1 z.2) Q :=
    field_c (fun i => (velocity_c a i).continuousOn) (mode_x_c basis)
  have hu : ContinuousOn (fun z : ℝ × ℝ => U z.1 z.2) Q :=
    field_c (fun i => (coord_c a i).continuousOn) (mode_c basis)
  have h₀ : ContinuousOn (fun z : ℝ × ℝ => φ.phi z.2) Q :=
    ((mode_c basis k).comp continuous_snd).continuousOn
  have h₁ : ContinuousOn (fun z : ℝ × ℝ => φ.phix z.2) Q :=
    ((mode_x_c basis k).comp continuous_snd).continuousOn
  have h₂ : ContinuousOn (fun z : ℝ × ℝ => φ.phixx z.2) Q :=
    ((mode_xx_c basis k).comp continuous_snd).continuousOn
  have hG : ContinuousOn G Q :=
    (((((hq.mul h₁).const_mul ν).add ((hv.mul h₀).const_mul γ)).add
      ((hw.mul h₂).const_mul ε)).add ((hp.mul h₀).const_mul κ)).add
      (((((hp.mul (hw.pow 2)).mul h₁).const_mul c).add
        ((((hp.pow 2).mul hw).mul h₂).const_mul c)).sub
          ((hVp.continuousOn.comp hu (fun _ _ => Set.mem_univ _)).mul h₀))
  have hfub := fubini_test (T := T) (L := L) hT hL
    (e := fun _ : ℝ => (1 : ℝ)) continuousOn_const (f := G) hG
  have hrect : (∫ z, G z ∂μ) =
      ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, G (t, x) := by
    simpa only [one_mul] using hfub
  have htime : (∫ z, G z ∂μ) =
      ∫ t in (0 : ℝ)..T,
        edp079P4GalerkinModalForce basis a ν γ ε κ c Vprime k t := by
    calc
      _ = ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, G (t, x) := hrect
      _ = _ := by rfl
  have hexpand := edp079P4_integral_rest ν γ ε κ c
    (integrable_rect (hq.mul h₁))
    (integrable_rect (hv.mul h₀))
    (integrable_rect (hw.mul h₂))
    (integrable_rect (hp.mul h₀))
    (integrable_rect ((hp.mul (hw.pow 2)).mul h₁))
    (integrable_rect (((hp.pow 2).mul hw).mul h₂))
    (integrable_rect ((hVp.continuousOn.comp hu (fun _ _ => Set.mem_univ _)).mul h₀))
  calc
    _ = ∫ z, G z ∂μ := by
      have hh := hexpand.symm
      simp only [φ, Function.comp_apply, Pi.mul_apply, Pi.pow_apply] at hh
      linear_combination hh
    _ = _ := htime

theorem edp079P4_galerkin_velocity_integrated_balance
    (hL : 0 ≤ L) (hVp : Continuous Vprime)
    (hs : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i : Fin n,
      edp079GalerkinTrajectoryModeResidual bas a ρ ν γ ε κ c Vprime t i = 0)
    (hacc : Continuous (fun r => a.dAcceleration r k))
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ρ * a.dVelocity t k =
      ρ * a.dVelocity 0 k -
        ∫ r in (0 : ℝ)..t,
          edp079P4GalerkinModalForce basis a ν γ ε κ c Vprime k r := by
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => a.hasDerivAt_dVelocity r k) (hacc.intervalIntegrable 0 t)
  have hforce :
      (∫ r in (0 : ℝ)..t,
        edp079P4GalerkinModalForce basis a ν γ ε κ c Vprime k r) =
        -(ρ * ∫ r in (0 : ℝ)..t, a.dAcceleration r k) := by
    calc
      _ = ∫ r in (0 : ℝ)..t, -(ρ * a.dAcceleration r k) := by
        apply intervalIntegral.integral_congr
        intro r hr
        have hr' : r ∈ Set.Icc (0 : ℝ) T := by
          rw [Set.uIcc_of_le ht.1] at hr
          exact ⟨hr.1, hr.2.trans ht.2⟩
        have he'' := edp079P4_galerkin_modal_acceleration_force
          (basis := basis) (a := a) hL hVp
          (fun s hs' => hs s hs' k) r hr'
        have hresult : edp079P4GalerkinModalForce basis a ν γ ε κ c Vprime k r =
            -(ρ * a.dAcceleration r k) := by
          linarith [he'']
        exact hresult
      _ = -(ρ * ∫ r in (0 : ℝ)..t, a.dAcceleration r k) := by
        rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
  rw [hforce, hFTC]
  ring

private theorem tested_mass (hT : 0 ≤ T) (hL : 0 ≤ L) (k : Fin n)
    {e : ℝ → ℝ} (he : ContinuousOn e (Set.Icc 0 T)) {m : ℝ → Fin n → ℝ}
    (hm : ∀ i, ContinuousOn (fun t => m t i) (Set.Icc 0 T)) :
    (∫ z, edp079GalerkinApproximation bas (m z.1) z.2 * (e z.1 * ((bas).mode k).phi z.2) ∂μ) =
      ∫ t in (0 : ℝ)..T, e t * m t k := by
  have hf : ContinuousOn (fun z : ℝ × ℝ =>
      edp079GalerkinApproximation bas (m z.1) z.2 * ((bas).mode k).phi z.2) Q :=
    (field_c hm (mode_c basis)).mul (((mode_c basis k).comp continuous_snd).continuousOn)
  simpa only [mul_left_comm, mass_pair] using fubini_test hT hL he hf

/-- FTC for the displacement projection on any finite mode, at every time. -/
theorem edp079P4_modal_displacement_ftc (k : Fin n) (t : ℝ) :
    (∫ x in (0 : ℝ)..L, U t x * ((bas).mode k).phi x) =
      (∫ x in (0 : ℝ)..L, U 0 x * ((bas).mode k).phi x) +
      ∫ s in (0 : ℝ)..t, (∫ x in (0 : ℝ)..L, V s x * ((bas).mode k).phi x) := by
  simp only [edp079GalerkinField, edp079GalerkinFieldT, mass_pair]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => a.hasDerivAt_d s k) ((velocity_c a k).intervalIntegrable _ _)]
  ring

/-- The tested kinematic equation, including the initial displacement trace. -/
theorem edp079P4_modal_kinematic_ibp (hT : 0 ≤ T) (hL : 0 ≤ L) (k : Fin n)
    (η : EDP079P4TimeTest T) :
    (∫ z, V z.1 z.2 * (η.eta z.1 * ((bas).mode k).phi z.2) ∂μ) =
      -(∫ z, U z.1 z.2 * (η.eta' z.1 * ((bas).mode k).phi z.2) ∂μ) -
        (∫ x in (0 : ℝ)..L, U 0 x * ((bas).mode k).phi x) * η.eta 0 := by
  simp only [edp079GalerkinFieldT, edp079GalerkinField, mass_pair,
    tested_mass basis hT hL k η.hc (fun i => (velocity_c a i).continuousOn),
    tested_mass basis hT hL k η.hdc (fun i => (coord_c a i).continuousOn)]
  rw [edp079P4_time_ibp hT η (coord_c a k).continuousOn (fun t _ => a.hasDerivAt_d t k)
    ((velocity_c a k).intervalIntegrable _ _)]
  ring

/-- Integration by parts for the physical inertia on a single mode. -/
theorem edp079P4_modal_inertial_ibp (hT : 0 ≤ T) (hL : 0 ≤ L) (k : Fin n)
    (η : EDP079P4TimeTest T)
    (ha : ∀ i, ContinuousOn (fun t => a.dAcceleration t i) (Set.Icc 0 T)) :
    (∫ z, A z.1 z.2 * (η.eta z.1 * ((bas).mode k).phi z.2) ∂μ) =
      -(∫ z, V z.1 z.2 * (η.eta' z.1 * ((bas).mode k).phi z.2) ∂μ) -
        (∫ x in (0 : ℝ)..L, V 0 x * ((bas).mode k).phi x) * η.eta 0 := by
  simp only [edp079GalerkinFieldTT, edp079GalerkinFieldT, mass_pair,
    tested_mass basis hT hL k η.hc ha,
    tested_mass basis hT hL k η.hdc (fun i => (velocity_c a i).continuousOn)]
  have hi : ContinuousOn (fun t => a.dAcceleration t k) (Set.uIcc 0 T) := by
    simpa only [Set.uIcc_of_le hT] using ha k
  rw [edp079P4_time_ibp hT η (velocity_c a k).continuousOn
    (fun t _ => a.hasDerivAt_dVelocity t k) hi.intervalIntegrable]
  ring

/-- The finite projected dynamics gives the entire modal balance, including
the initial velocity. The force needs continuity only along the trajectory on
the rectangle; division by the mass coefficient is not necessary. -/
theorem edp079P4_modal_balance_of_force_continuousOn_on_interval (hT : 0 ≤ T) (hL : 0 ≤ L)
    (ρ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (hforce : ContinuousOn (fun z : ℝ × ℝ => Vprime (U z.1 z.2)) Q)
    (hs : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ k : Fin n,
      edp079GalerkinTrajectoryModeResidual bas a ρ ν γ ε κ c Vprime t k = 0)
    (k : Fin n) (η : EDP079P4TimeTest T) :
    edp079P4ModalResidual T L ρ ν γ ε κ c Vprime
      (fun z => U z.1 z.2) (fun z => P z.1 z.2) (fun z => W z.1 z.2)
      (fun z => V z.1 z.2) (fun z => D z.1 z.2) η ((bas).mode k) =
      ρ * (∫ x in (0 : ℝ)..L, V 0 x * ((bas).mode k).phi x) * η.eta 0 := by
  let φ := (bas).mode k
  let F (z : ℝ × ℝ) := ν * (D z.1 z.2 * φ.phix z.2) + γ * (V z.1 z.2 * φ.phi z.2) +
    ε * (W z.1 z.2 * φ.phixx z.2) + κ * (P z.1 z.2 * φ.phi z.2) +
      (c * ((P z.1 z.2 * W z.1 z.2 ^ 2) * φ.phix z.2) +
       c * ((P z.1 z.2 ^ 2 * W z.1 z.2) * φ.phixx z.2) - Vprime (U z.1 z.2) * φ.phi z.2)
  have hp : ContinuousOn (fun z : ℝ × ℝ => P z.1 z.2) Q :=
    field_c (fun i => (coord_c a i).continuousOn) (mode_x_c basis)
  have hw : ContinuousOn (fun z : ℝ × ℝ => W z.1 z.2) Q :=
    field_c (fun i => (coord_c a i).continuousOn) (mode_xx_c basis)
  have hv : ContinuousOn (fun z : ℝ × ℝ => V z.1 z.2) Q :=
    field_c (fun i => (velocity_c a i).continuousOn) (mode_c basis)
  have hq : ContinuousOn (fun z : ℝ × ℝ => D z.1 z.2) Q :=
    field_c (fun i => (velocity_c a i).continuousOn) (mode_x_c basis)
  have h₀ : ContinuousOn (fun z : ℝ × ℝ => φ.phi z.2) Q :=
    ((mode_c basis k).comp continuous_snd).continuousOn
  have h₁ : ContinuousOn (fun z : ℝ × ℝ => φ.phix z.2) Q :=
    ((mode_x_c basis k).comp continuous_snd).continuousOn
  have h₂ : ContinuousOn (fun z : ℝ × ℝ => φ.phixx z.2) Q :=
    ((mode_xx_c basis k).comp continuous_snd).continuousOn
  have hF : ContinuousOn F Q :=
    (((((hq.mul h₁).const_mul ν).add ((hv.mul h₀).const_mul γ)).add
      ((hw.mul h₂).const_mul ε)).add ((hp.mul h₀).const_mul κ)).add
      (((((hp.mul (hw.pow 2)).mul h₁).const_mul c).add
        ((((hp.pow 2).mul hw).mul h₂).const_mul c)).sub (hforce.mul h₀))
  have slice (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      (∫ x in (0 : ℝ)..L, F (t, x)) = -(ρ * a.dAcceleration t k) := by
    have hf : ContinuousOn (fun x => F (t, x)) (Set.uIcc 0 L) := by
      rw [Set.uIcc_of_le hL]
      exact hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨ht, hx⟩)
    have hac : ContinuousOn (A t) (Set.uIcc 0 L) :=
      edp079GalerkinApproximation_continuousOn basis.toEDP079IntervalIndependentGalerkinFamily _
    have he := hs t ht k
    change (∫ x in (0 : ℝ)..L, edp079ContinuousWeakResidualDensity ρ ν γ ε κ c Vprime
      (U t) (V t) (A t) (P t) (W t) (D t) φ.phi φ.phix φ.phixx x) = 0 at he
    have eqn : (∫ x in (0 : ℝ)..L, ρ * (A t x * φ.phi x) + F (t, x)) = 0 := by
      apply Eq.trans _ he; apply intervalIntegral.integral_congr; intro x _
      dsimp only [edp079ContinuousWeakResidualDensity, edp079ContinuousIndurationFirstVariationDensity, F]
      ring
    have hmass : IntervalIntegrable (fun x => ρ * (A t x * φ.phi x)) volume 0 L :=
      ((hac.mul φ.phi_continuousOn).const_mul ρ).intervalIntegrable
    rw [intervalIntegral.integral_add hmass hf.intervalIntegrable,
      intervalIntegral.integral_const_mul] at eqn
    change ρ * (∫ x in (0 : ℝ)..L, edp079GalerkinApproximation bas (a.dAcceleration t) x *
      ((bas).mode k).phi x) + _ = 0 at eqn
    rw [mass_pair] at eqn
    linarith
  have hi : IntervalIntegrable (fun t => ρ * a.dAcceleration t k) volume 0 T := by
    apply (slice_integrable hT hL hF).neg.congr
    intro t ht
    rw [Set.uIoc_of_le hT] at ht
    change -(∫ x in (0 : ℝ)..L, F (t, x)) = _
    rw [slice t ⟨ht.1.le, ht.2⟩, neg_neg]
  have hparts := edp079P4_time_ibp hT η ((velocity_c a k).continuousOn.const_mul ρ)
    (fun t _ => (a.hasDerivAt_dVelocity t k).const_mul ρ) hi
  have hscale : (∫ t in (0 : ℝ)..T, η.eta' t * (ρ * a.dVelocity t k)) =
      ρ * (∫ t in (0 : ℝ)..T, η.eta' t * a.dVelocity t k) := by
    rw [← intervalIntegral.integral_const_mul]; apply intervalIntegral.integral_congr
    intro t _; ring
  have hwork : (∫ z, η.eta z.1 * F z ∂μ) = -(∫ t in (0 : ℝ)..T,
      η.eta t * (ρ * a.dAcceleration t k)) := by
    rw [fubini_test hT hL η.hc hF, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hT] at ht
    dsimp only
    rw [slice t ht, mul_neg]
  have he := time_factor (L := L) η.hc
  have split := edp079P4_integral_rest ν γ ε κ c (integrable_rect (hq.mul (he.mul h₁)))
    (integrable_rect (hv.mul (he.mul h₀))) (integrable_rect (hw.mul (he.mul h₂)))
    (integrable_rect (hp.mul (he.mul h₀))) (integrable_rect ((hp.mul (hw.pow 2)).mul (he.mul h₁)))
    (integrable_rect (((hp.pow 2).mul hw).mul (he.mul h₂))) (integrable_rect (hforce.mul (he.mul h₀)))
  calc
    _ = -ρ * (∫ z, V z.1 z.2 * (η.eta' z.1 * φ.phi z.2) ∂μ) +
        (∫ z, η.eta z.1 * F z ∂μ) := by
      unfold edp079P4ModalResidual edp079P4NonlinearResidual
      simp only [Pi.mul_apply, Pi.pow_apply] at split
      dsimp only
      rw [show (∫ z, η.eta z.1 * F z ∂μ) = _ from
        (integral_congr_ae (Filter.Eventually.of_forall (fun z => by dsimp only [F]; ring))).trans split]
      dsimp only [φ]
      ring
    _ = _ := by
      rw [hwork, hparts, hscale]
      simp only [φ, edp079GalerkinFieldT, mass_pair,
        tested_mass basis hT hL k η.hdc (fun i => (velocity_c a i).continuousOn)]
      ring

/-- The modal balance under the global Galerkin system. -/
theorem edp079P4_modal_balance_of_force_continuousOn (hT : 0 ≤ T) (hL : 0 ≤ L)
    (ρ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (hforce : ContinuousOn (fun z : ℝ × ℝ => Vprime (U z.1 z.2)) Q)
    (hs : EDP079GalerkinTrajectorySystem bas a ρ ν γ ε κ c Vprime)
    (k : Fin n) (η : EDP079P4TimeTest T) :
    edp079P4ModalResidual T L ρ ν γ ε κ c Vprime
      (fun z => U z.1 z.2) (fun z => P z.1 z.2) (fun z => W z.1 z.2)
      (fun z => V z.1 z.2) (fun z => D z.1 z.2) η ((bas).mode k) =
      ρ * (∫ x in (0 : ℝ)..L, V 0 x * ((bas).mode k).phi x) * η.eta 0 :=
  edp079P4_modal_balance_of_force_continuousOn_on_interval basis a hT hL ρ ν γ ε κ c Vprime
    hforce (fun t _ => hs t) k η

/-- The modal balance with continuous force and equations on `[0,T]`. -/
theorem edp079P4_modal_balance_on_interval (hT : 0 ≤ T) (hL : 0 ≤ L)
    (ρ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ) (hV : Continuous Vprime)
    (hs : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ k : Fin n,
      edp079GalerkinTrajectoryModeResidual bas a ρ ν γ ε κ c Vprime t k = 0)
    (k : Fin n) (η : EDP079P4TimeTest T) :
    edp079P4ModalResidual T L ρ ν γ ε κ c Vprime
      (fun z => U z.1 z.2) (fun z => P z.1 z.2) (fun z => W z.1 z.2)
      (fun z => V z.1 z.2) (fun z => D z.1 z.2) η ((bas).mode k) =
      ρ * (∫ x in (0 : ℝ)..L, V 0 x * ((bas).mode k).phi x) * η.eta 0 :=
  edp079P4_modal_balance_of_force_continuousOn_on_interval basis a hT hL ρ ν γ ε κ c Vprime
    (hV.comp_continuousOn (field_c (fun i => (coord_c a i).continuousOn) (mode_c basis))) hs k η

/-- The modal balance specialized to the usual continuous force assumption. -/
theorem edp079P4_modal_balance (hT : 0 ≤ T) (hL : 0 ≤ L)
    (ρ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ) (hV : Continuous Vprime)
    (hs : EDP079GalerkinTrajectorySystem bas a ρ ν γ ε κ c Vprime)
    (k : Fin n) (η : EDP079P4TimeTest T) :
    edp079P4ModalResidual T L ρ ν γ ε κ c Vprime
      (fun z => U z.1 z.2) (fun z => P z.1 z.2) (fun z => W z.1 z.2)
      (fun z => V z.1 z.2) (fun z => D z.1 z.2) η ((bas).mode k) =
      ρ * (∫ x in (0 : ℝ)..L, V 0 x * ((bas).mode k).phi x) * η.eta 0 :=
  edp079P4_modal_balance_of_force_continuousOn basis a hT hL ρ ν γ ε κ c Vprime
    (hV.comp_continuousOn (field_c (fun i => (coord_c a i).continuousOn) (mode_c basis))) hs k η

end EDP079

module

public import MCDS.EDP079ForcedSpatialCoercivityP10

@[expose] public section

open MeasureTheory

namespace EDP079

/-! Coercivity on regular clamped tests. The completion and its identification
with a trace-defined Sobolev space require separate extension arguments. -/

/-- The square completion only needs a bound on the background slope; no
curvature bound is needed for this lower estimate. -/
theorem edp079_tangent_slope_coercive_pointwise
    (ε c P : ℝ) (ux uxx hx hxx : ℝ → ℝ) (x : ℝ)
    (hc : 0 ≤ c) (hP : 0 ≤ P) (hslope : |ux x| ≤ P) :
    (ε - 3 * c * P ^ 2) * (hxx x) ^ 2 ≤
      ε * (hxx x) ^ 2 +
        edp079IndurationTangentDensity c ux uxx hx hxx hx hxx x := by
  rw [edp079_bending_induration_tangent_square]
  have hp : (ux x) ^ 2 ≤ P ^ 2 := by
    nlinarith [abs_nonneg (ux x), sq_abs (ux x)]
  have hcp := mul_le_mul_of_nonneg_left hp hc
  have hdiff : 0 ≤ (3 * c * P ^ 2 - 3 * c * (ux x) ^ 2) * (hxx x) ^ 2 :=
    mul_nonneg (by nlinarith) (sq_nonneg _)
  have hsq : 0 ≤ c * (uxx x * hx x + 2 * ux x * hxx x) ^ 2 :=
    mul_nonneg hc (sq_nonneg _)
  nlinarith

/-- Integrated estimate for continuous background and perturbation jets. -/
theorem edp079_tangent_slope_coercive_integrated
    {L : ℝ} (hL : 0 < L)
    (ε c P : ℝ) (ux uxx hx hxx : ℝ → ℝ)
    (hux : ContinuousOn ux (Set.uIcc 0 L))
    (huxx : ContinuousOn uxx (Set.uIcc 0 L))
    (hhx : ContinuousOn hx (Set.uIcc 0 L))
    (hhxx : ContinuousOn hxx (Set.uIcc 0 L))
    (hc : 0 ≤ c) (hP : 0 ≤ P)
    (hslope : ∀ x ∈ Set.Icc (0 : ℝ) L, |ux x| ≤ P) :
    (ε - 3 * c * P ^ 2) * (∫ x in (0 : ℝ)..L, (hxx x) ^ 2) ≤
      ∫ x in (0 : ℝ)..L,
        ε * (hxx x) ^ 2 +
          edp079IndurationTangentDensity c ux uxx hx hxx hx hxx x := by
  have hl : IntervalIntegrable
      (fun x => (ε - 3 * c * P ^ 2) * (hxx x) ^ 2) volume 0 L :=
    ((hhxx.pow 2).const_mul _).intervalIntegrable
  have hr : IntervalIntegrable
      (fun x => ε * (hxx x) ^ 2 +
        edp079IndurationTangentDensity c ux uxx hx hxx hx hxx x) volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    unfold edp079IndurationTangentDensity
    fun_prop (disch := assumption)
  have hi := intervalIntegral.integral_mono_on hL.le hl hr
    (fun x hxi => edp079_tangent_slope_coercive_pointwise ε c P ux uxx hx hxx x
      hc hP (hslope x hxi))
  simpa only [intervalIntegral.integral_const_mul] using hi

/-- Coercivity in the full squared regular-test Sobolev norm. -/
theorem edp079_tangent_slope_coercive_regular
    {L : ℝ} (hL : 0 < L)
    (ε c P : ℝ) (ux uxx : ℝ → ℝ) (φ : EDP079RegularClampedTest L)
    (hux : ContinuousOn ux (Set.uIcc 0 L))
    (huxx : ContinuousOn uxx (Set.uIcc 0 L))
    (hc : 0 ≤ c) (hP : 0 ≤ P)
    (hslope : ∀ x ∈ Set.Icc (0 : ℝ) L, |ux x| ≤ P)
    (hsmall : 3 * c * P ^ 2 < ε) :
    0 < (ε - 3 * c * P ^ 2) / (1 + L ^ 2 + L ^ 4) ∧
      ((ε - 3 * c * P ^ 2) / (1 + L ^ 2 + L ^ 4)) *
        ((∫ x in (0 : ℝ)..L, (φ.phi x) ^ 2) +
         (∫ x in (0 : ℝ)..L, (φ.phix x) ^ 2) +
         (∫ x in (0 : ℝ)..L, (φ.phixx x) ^ 2)) ≤
      ∫ x in (0 : ℝ)..L, ε * (φ.phixx x) ^ 2 +
        edp079IndurationTangentDensity c ux uxx φ.phix φ.phixx
          φ.phix φ.phixx x := by
  have hden : 0 < 1 + L ^ 2 + L ^ 4 := by positivity
  have hα : 0 < (ε - 3 * c * P ^ 2) / (1 + L ^ 2 + L ^ 4) :=
    div_pos (sub_pos.mpr hsmall) hden
  refine ⟨hα, ?_⟩
  have hp := edp079H02_regular_test_curvature_controls_lower_orders hL φ
  have hco := edp079_tangent_slope_coercive_integrated hL ε c P ux uxx
    φ.phix φ.phixx hux huxx φ.phix_continuousOn φ.phixx_continuousOn
    hc hP hslope
  have hnorm :
      ((∫ x in (0 : ℝ)..L, (φ.phi x) ^ 2) +
       (∫ x in (0 : ℝ)..L, (φ.phix x) ^ 2) +
       (∫ x in (0 : ℝ)..L, (φ.phixx x) ^ 2)) ≤
      (1 + L ^ 2 + L ^ 4) * (∫ x in (0 : ℝ)..L, (φ.phixx x) ^ 2) := by
    nlinarith [hp.1, hp.2]
  have hm := mul_le_mul_of_nonneg_left hnorm hα.le
  have heq : ((ε - 3 * c * P ^ 2) / (1 + L ^ 2 + L ^ 4)) *
      ((1 + L ^ 2 + L ^ 4) * (∫ x in (0 : ℝ)..L, (φ.phixx x) ^ 2)) =
      (ε - 3 * c * P ^ 2) * (∫ x in (0 : ℝ)..L, (φ.phixx x) ^ 2) := by
    field_simp
  rw [heq] at hm
  exact le_trans hm hco

/-- A nonzero clamped polynomial has full-norm coercivity constant `1/3`
for `L=1, ε=13, c=1, a=1`. -/
theorem edp079_stationary_full_norm_coercive_example
    (φ : EDP079RegularClampedTest 1) :
    edp079StationaryU 1 1 (1 / 2) ≠ 0 ∧
      (1 / 3 : ℝ) *
        ((∫ x in (0 : ℝ)..1, (φ.phi x) ^ 2) +
         (∫ x in (0 : ℝ)..1, (φ.phix x) ^ 2) +
         (∫ x in (0 : ℝ)..1, (φ.phixx x) ^ 2)) ≤
      ∫ x in (0 : ℝ)..1, 13 * (φ.phixx x) ^ 2 +
        edp079IndurationTangentDensity 1 (edp079StationaryP 1 1)
          (edp079StationaryW 1 1) φ.phix φ.phixx φ.phix φ.phixx x := by
  refine ⟨edp079_stationary_nontrivial (by norm_num) (by norm_num), ?_⟩
  have hux : ContinuousOn (edp079StationaryP 1 1) (Set.uIcc 0 1) := by
    unfold edp079StationaryP
    fun_prop
  have huxx : ContinuousOn (edp079StationaryW 1 1) (Set.uIcc 0 1) := by
    unfold edp079StationaryW
    fun_prop
  have hslope : ∀ x ∈ Set.Icc (0 : ℝ) 1, |edp079StationaryP 1 1 x| ≤ 2 := by
    intro x hx
    have h := edp079_stationary_unit_slope_bound 1 x hx
    have habs : 0 ≤ |edp079StationaryP 1 1 x| := abs_nonneg _
    nlinarith [sq_abs (edp079StationaryP 1 1 x)]
  have h := (edp079_tangent_slope_coercive_regular (L := 1) (by norm_num)
    13 1 2 (edp079StationaryP 1 1) (edp079StationaryW 1 1) φ
    hux huxx (by norm_num) (by norm_num) hslope (by norm_num)).2
  norm_num at h ⊢
  exact h

/-- The scalar Lyapunov function is positive definite for positive stiffness. -/
theorem edp079_scalar_lyapunov_positive_definite
    (η k q v : ℝ) (hk : 0 < k) :
    0 ≤ (v + η * q) ^ 2 + k * q ^ 2 ∧
      ((v + η * q) ^ 2 + k * q ^ 2 = 0 ↔ q = 0 ∧ v = 0) := by
  have ha : 0 ≤ (v + η * q) ^ 2 := sq_nonneg _
  have hb : 0 ≤ k * q ^ 2 := mul_nonneg hk.le (sq_nonneg _)
  refine ⟨by linarith, ?_⟩
  constructor
  · intro h
    have hq2 : k * q ^ 2 = 0 := by linarith
    have hq : q = 0 := by
      have h := (mul_eq_zero.mp hq2).resolve_left (ne_of_gt hk)
      nlinarith [sq_nonneg q]
    have hv : v = 0 := by
      rw [hq] at h
      nlinarith [sq_nonneg v]
    exact ⟨hq, hv⟩
  · rintro ⟨rfl, rfl⟩
    ring

/-- A positive scalar stiffness and positive damping yield an explicit
strict Lyapunov rate for a normalized one-mode tangent equation. -/
theorem edp079_positive_scalar_mode_exponential_decay
    (d k : ℝ) (hd : 0 < d) (hk : 0 < k)
    (q v : ℝ → ℝ)
    (hq : ∀ t, HasDerivAt q (v t) t)
    (hv : ∀ t, HasDerivAt v (-d * v t - k * q t) t)
    (t : ℝ) (ht : 0 ≤ t) :
    let η := min (d / 2) (k / (2 * d))
    let F := fun s => (v s + η * q s) ^ 2 + k * (q s) ^ 2
    0 < η ∧ F t ≤ F 0 * Real.exp (-η * t) := by
  let η := min (d / 2) (k / (2 * d))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηd : η ≤ d / 2 := min_le_left _ _
  have hηk : η * d ≤ k / 2 := by
    have h := min_le_right (d / 2) (k / (2 * d))
    dsimp [η] at ⊢
    have hd' : 0 < 2 * d := by positivity
    have hm := (le_div_iff₀ hd').mp h
    nlinarith
  let F : ℝ → ℝ := fun s => (v s + η * q s) ^ 2 + k * (q s) ^ 2
  let R : ℝ → ℝ := fun s =>
    2 * (v s + η * q s) * (-d * v s - k * q s + η * v s) +
      2 * k * q s * v s
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt F (R s) s := by
    intro s _
    have h := (((hv s).add ((hq s).const_mul η)).pow 2).add
      (((hq s).pow 2).const_mul k)
    convert h using 1
    dsimp [F, R]
    ring
  have hdη : 0 ≤ d - η := by linarith
  have hgap : 0 ≤ k - η * (d - η) := by
    nlinarith [sq_nonneg η]
  have hineq : ∀ s ∈ Set.Icc (0 : ℝ) t, R s ≤ -η * F s := by
    intro s _
    have h1 : 0 ≤ (d - η) * (v s) ^ 2 :=
      mul_nonneg hdη (sq_nonneg _)
    have h2 : 0 ≤ (d - 2 * η) * (v s + η * q s) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have h3 : 0 ≤ η * (k - η * (d - η)) * (q s) ^ 2 :=
      mul_nonneg (mul_nonneg hη.le hgap) (sq_nonneg _)
    dsimp [F, R]
    nlinarith
  have hgronwall := edp079_energy_groenwall_closed
    (E := F) (E' := R) (C := -η) ht hderiv hineq t ⟨ht, le_rfl⟩
  exact ⟨hη, hgronwall⟩

/-- In one mode either positive viscous coefficient makes the effective
damping positive, provided the modal gradient coefficient is positive. -/
theorem edp079_one_mode_damping_positive
    (γ ν μ : ℝ) (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hμ : 0 < μ)
    (hactive : 0 < γ ∨ 0 < ν) :
    0 < γ + ν * μ := by
  rcases hactive with hg | hn
  · have h := mul_nonneg hν hμ.le
    linarith
  · have h := mul_pos hn hμ
    linarith

/-- The scalar Galerkin oscillator decays with either active damping
mechanism, for a strictly positive modal stiffness. -/
theorem edp079_one_mode_either_damping_exponential
    (γ ν μ k : ℝ) (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hμ : 0 < μ)
    (hactive : 0 < γ ∨ 0 < ν) (hk : 0 < k)
    (q v : ℝ → ℝ)
    (hq : ∀ t, HasDerivAt q (v t) t)
    (hv : ∀ t, HasDerivAt v (-(γ + ν * μ) * v t - k * q t) t)
    (t : ℝ) (ht : 0 ≤ t) :
    let η := min ((γ + ν * μ) / 2) (k / (2 * (γ + ν * μ)))
    let F := fun s => (v s + η * q s) ^ 2 + k * (q s) ^ 2
    0 < η ∧ F t ≤ F 0 * Real.exp (-η * t) := by
  have hd := edp079_one_mode_damping_positive γ ν μ hγ hν hμ hactive
  exact edp079_positive_scalar_mode_exponential_decay
    (γ + ν * μ) k hd hk q v hq hv t ht

/-- Unit-interval coefficients for the polynomial background and a regular
Galerkin direction. The mass and damping are unweighted spatial integrals. -/
noncomputable def edp079LocalModeMass (φ : EDP079RegularClampedTest 1) : ℝ :=
  ∫ x in (0 : ℝ)..1, (φ.phi x) ^ 2

noncomputable def edp079LocalModeGradient (φ : EDP079RegularClampedTest 1) : ℝ :=
  ∫ x in (0 : ℝ)..1, (φ.phix x) ^ 2

noncomputable def edp079LocalModeStiffness (φ : EDP079RegularClampedTest 1) : ℝ :=
  ∫ x in (0 : ℝ)..1, 13 * (φ.phixx x) ^ 2 +
    edp079IndurationTangentDensity 1 (edp079StationaryP 1 1)
      (edp079StationaryW 1 1) φ.phix φ.phixx φ.phix φ.phixx x

/-- Every scalar trajectory satisfying the one-mode projection about the
certified polynomial background decays for either damping mechanism.
The modal mass and gradient are explicitly assumed positive. -/
theorem edp079_stationary_one_mode_exponential_decay
    (φ : EDP079RegularClampedTest 1) (ρ γ ν : ℝ)
    (hρ : 0 < ρ) (hγ : 0 ≤ γ) (hν : 0 ≤ ν)
    (hm : 0 < edp079LocalModeMass φ) (hg : 0 < edp079LocalModeGradient φ)
    (hactive : 0 < γ ∨ 0 < ν)
    (q v : ℝ → ℝ)
    (hq : ∀ t, HasDerivAt q (v t) t)
    (hv : ∀ t, HasDerivAt v
      (-((γ * edp079LocalModeMass φ + ν * edp079LocalModeGradient φ) /
          (ρ * edp079LocalModeMass φ)) * v t -
        (edp079LocalModeStiffness φ / (ρ * edp079LocalModeMass φ)) * q t) t)
    (t : ℝ) (ht : 0 ≤ t) :
    let d := (γ * edp079LocalModeMass φ + ν * edp079LocalModeGradient φ) /
      (ρ * edp079LocalModeMass φ)
    let k := edp079LocalModeStiffness φ / (ρ * edp079LocalModeMass φ)
    let η := min (d / 2) (k / (2 * d))
    let F := fun s => (v s + η * q s) ^ 2 + k * (q s) ^ 2
    0 < η ∧ F t ≤ F 0 * Real.exp (-η * t) := by
  have hcurv : 0 ≤ ∫ x in (0 : ℝ)..1, (φ.phixx x) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun x _ => sq_nonneg _)
  have hK := (edp079_stationary_full_norm_coercive_example φ).2
  have hKpos : 0 < edp079LocalModeStiffness φ := by
    dsimp [edp079LocalModeMass, edp079LocalModeGradient] at hm hg
    dsimp [edp079LocalModeStiffness]
    nlinarith
  have hmass : 0 < ρ * edp079LocalModeMass φ := mul_pos hρ hm
  have hk : 0 < edp079LocalModeStiffness φ / (ρ * edp079LocalModeMass φ) :=
    div_pos hKpos hmass
  have hnum : 0 < γ * edp079LocalModeMass φ + ν * edp079LocalModeGradient φ := by
    rcases hactive with hga | hnu
    · have h1 := mul_pos hga hm
      have h2 := mul_nonneg hν hg.le
      linarith
    · have h1 := mul_nonneg hγ hm.le
      have h2 := mul_pos hnu hg
      linarith
  have hd : 0 < (γ * edp079LocalModeMass φ + ν * edp079LocalModeGradient φ) /
      (ρ * edp079LocalModeMass φ) := div_pos hnum hmass
  exact edp079_positive_scalar_mode_exponential_decay _ _ hd hk q v hq hv t ht

/-- A skew positional coupling can destabilize a system even with identity
symmetric stiffness and strictly positive damping. -/
theorem edp079_positive_stiffness_skew_transport_unstable_mode :
    ∃ z x y : ℂ, 0 < z.re ∧ (x ≠ 0 ∨ y ≠ 0) ∧
      (z ^ 2 + 2 * z + 1) * x + 8 * y = 0 ∧
      -8 * x + (z ^ 2 + 2 * z + 1) * y = 0 := by
  refine ⟨1 + 2 * Complex.I, 1, -Complex.I, ?_, ?_, ?_, ?_⟩
  · norm_num
  · left
    norm_num
  · apply Complex.ext <;>
      norm_num [Complex.mul_re, Complex.mul_im, pow_two]
  · apply Complex.ext <;>
      norm_num [Complex.mul_re, Complex.mul_im, pow_two]

#print axioms edp079_tangent_slope_coercive_pointwise
#print axioms edp079_tangent_slope_coercive_integrated
#print axioms edp079_tangent_slope_coercive_regular
#print axioms edp079_stationary_full_norm_coercive_example
#print axioms edp079_scalar_lyapunov_positive_definite
#print axioms edp079_positive_scalar_mode_exponential_decay
#print axioms edp079_one_mode_damping_positive
#print axioms edp079_one_mode_either_damping_exponential
#print axioms edp079_stationary_one_mode_exponential_decay
#print axioms edp079_positive_stiffness_skew_transport_unstable_mode

end EDP079

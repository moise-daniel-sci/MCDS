module

public import MCDS.EDP079LocalTangentCoercivityP10
public import MCDS.EDP079SpectralEigenGalerkin
public import MCDS.EDP079GronwallChain

@[expose] public section

open MeasureTheory

namespace EDP079

/-- First-order transport is bounded by the curvature norm, uniformly over
all regular clamped tests, independently of any Galerkin dimension. -/
theorem edp079_real_transport_curvature_bound
    {L : ℝ} (hL : 0 < L) (κ : ℝ)
    (φ ψ : EDP079RegularClampedTest L) :
    |κ * ∫ x in (0 : ℝ)..L, φ.phix x * ψ.phi x| ≤
      |κ| * L *
        Real.sqrt (∫ x in (0 : ℝ)..L, (φ.phixx x) ^ 2) *
        Real.sqrt (∫ x in (0 : ℝ)..L, (ψ.phi x) ^ 2) := by
  have hcs := edp079_interval_integral_cauchy_schwarz hL.le φ.phix ψ.phi
    φ.phix_continuousOn ψ.phi_continuousOn
  have hp := Real.sqrt_le_sqrt (edp079H02_regular_test_curvature_controls_lower_orders hL φ).1
  rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq_eq_abs, abs_of_pos hL] at hp
  rw [abs_mul]
  calc
    |κ| * |∫ x in (0 : ℝ)..L, φ.phix x * ψ.phi x| ≤
        |κ| * (Real.sqrt (∫ x in (0 : ℝ)..L, (φ.phix x) ^ 2) *
          Real.sqrt (∫ x in (0 : ℝ)..L, (ψ.phi x) ^ 2)) :=
      mul_le_mul_of_nonneg_left hcs (abs_nonneg κ)
    _ ≤ |κ| * (L * Real.sqrt (∫ x in (0 : ℝ)..L, (φ.phixx x) ^ 2) *
          Real.sqrt (∫ x in (0 : ℝ)..L, (ψ.phi x) ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg _)) (abs_nonneg κ)
    _ = _ := by ring

/-- Young absorption with arbitrary positive curvature coefficient. -/
theorem edp079_real_transport_young
    {L η : ℝ} (hL : 0 < L) (hη : 0 < η) (κ : ℝ)
    (φ ψ : EDP079RegularClampedTest L) :
    |κ * ∫ x in (0 : ℝ)..L, φ.phix x * ψ.phi x| ≤
      η * (∫ x in (0 : ℝ)..L, (φ.phixx x) ^ 2) +
      (κ ^ 2 * L ^ 2 / (4 * η)) *
        (∫ x in (0 : ℝ)..L, (ψ.phi x) ^ 2) := by
  have h := edp079_transport_absorption (L := L) (ε := 1) (α := 2 * η) (κ := κ)
    (ux := φ.phix) (uxx := φ.phixx) (ut := ψ.phi)
    hL.le (by norm_num) (by linarith)
    (by simpa only [Set.uIcc_of_le hL.le] using φ.phix_continuousOn)
    (by simpa only [Set.uIcc_of_le hL.le] using φ.phixx_continuousOn)
    (by simpa only [Set.uIcc_of_le hL.le] using ψ.phi_continuousOn)
    (fun x _ => φ.hasDerivAt_phix x) φ.phix_zero_left
  convert h using 1
  ring

/-- The same estimate in the complete regular-test Sobolev norm. -/
theorem edp079_real_transport_full_norm_bound
    {L : ℝ} (hL : 0 < L) (κ : ℝ)
    (φ ψ : EDP079RegularClampedTest L) :
    |κ * ∫ x in (0 : ℝ)..L, φ.phix x * ψ.phi x| ≤
      |κ| * L *
        Real.sqrt ((∫ x in (0 : ℝ)..L, (φ.phi x) ^ 2) +
          (∫ x in (0 : ℝ)..L, (φ.phix x) ^ 2) +
          (∫ x in (0 : ℝ)..L, (φ.phixx x) ^ 2)) *
        Real.sqrt (∫ x in (0 : ℝ)..L, (ψ.phi x) ^ 2) := by
  have h0 : 0 ≤ ∫ x in (0 : ℝ)..L, (φ.phi x) ^ 2 :=
    intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)
  have h1 : 0 ≤ ∫ x in (0 : ℝ)..L, (φ.phix x) ^ 2 :=
    intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)
  have hsqrt := Real.sqrt_le_sqrt (show
    (∫ x in (0 : ℝ)..L, (φ.phixx x) ^ 2) ≤
      (∫ x in (0 : ℝ)..L, (φ.phi x) ^ 2) +
      (∫ x in (0 : ℝ)..L, (φ.phix x) ^ 2) +
      (∫ x in (0 : ℝ)..L, (φ.phixx x) ^ 2) by linarith)
  exact (edp079_real_transport_curvature_bound hL κ φ ψ).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsqrt (mul_nonneg (abs_nonneg κ) hL.le))
      (Real.sqrt_nonneg _))

/-- Arbitrarily small full-norm coefficient, with its explicit Young remainder. -/
theorem edp079_real_transport_full_norm_young
    {L η : ℝ} (hL : 0 < L) (hη : 0 < η) (κ : ℝ)
    (φ ψ : EDP079RegularClampedTest L) :
    |κ * ∫ x in (0 : ℝ)..L, φ.phix x * ψ.phi x| ≤
      η * ((∫ x in (0 : ℝ)..L, (φ.phi x) ^ 2) +
        (∫ x in (0 : ℝ)..L, (φ.phix x) ^ 2) +
        (∫ x in (0 : ℝ)..L, (φ.phixx x) ^ 2)) +
      (κ ^ 2 * L ^ 2 / (4 * η)) *
        (∫ x in (0 : ℝ)..L, (ψ.phi x) ^ 2) := by
  have h0 : 0 ≤ ∫ x in (0 : ℝ)..L, (φ.phi x) ^ 2 :=
    intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)
  have h1 : 0 ≤ ∫ x in (0 : ℝ)..L, (φ.phix x) ^ 2 :=
    intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)
  have hnorm :
      (∫ x in (0 : ℝ)..L, (φ.phixx x) ^ 2) ≤
      (∫ x in (0 : ℝ)..L, (φ.phi x) ^ 2) +
      (∫ x in (0 : ℝ)..L, (φ.phix x) ^ 2) +
      (∫ x in (0 : ℝ)..L, (φ.phixx x) ^ 2) := by linarith
  exact (edp079_real_transport_young hL hη κ φ ψ).trans
    (add_le_add (mul_le_mul_of_nonneg_left hnorm hη.le) (le_refl _))

/-- Algebraic Lyapunov absorption, conditional on the displayed energy
identity and the three cross-term estimates. No trajectory is constructed. -/
theorem edp079_tangent_dissipation_algebra
    (α δ d ρ γ ν L κ A V Q T D Z F' : ℝ)
    (hδ : 0 < δ) (hA : 0 ≤ A) (hV : 0 ≤ V)
    (hQ : α * A ≤ Q)
    (hraw : F' ≤ -d * V + δ * ρ * V - δ * Q + T + D + Z)
    (hT : T ≤ δ * α / 4 * A + (κ ^ 2 * L ^ 2 / (δ * α)) * V)
    (hD : D ≤ δ * α / 4 * A + (δ * γ ^ 2 / α) * V)
    (hZ : Z ≤ δ ^ 2 * ν * L ^ 2 / 2 * A)
    (hν : δ * ν * L ^ 2 ≤ α / 2)
    (hd : δ * (ρ + γ ^ 2 / α) + κ ^ 2 * L ^ 2 / (δ * α) ≤ d / 2) :
    F' ≤ -(d / 2) * V - (δ * α / 4) * A := by
  have hQ' := mul_le_mul_of_nonneg_left hQ hδ.le
  have hν' := mul_nonneg (sub_nonneg.mpr hν) hδ.le
  have hν'' := mul_nonneg hν' hA
  have hd' := mul_nonneg (sub_nonneg.mpr hd) hV
  have hdiv : δ * (γ ^ 2 / α) = δ * γ ^ 2 / α := by ring
  rw [mul_add, hdiv] at hd'
  nlinarith

/-- Conditional exponential closure; the energy identity and estimates
remain assumptions and must be established for the trajectory in question. -/
theorem edp079_tangent_conditional_exponential
    {F F' E : ℝ → ℝ} {r c₂ T : ℝ}
    (hT : 0 ≤ T) (hr : 0 < r) (hc₂ : 0 < c₂)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt F (F' t) t)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) T, F t ≤ c₂ * E t)
    (hdiss : ∀ t ∈ Set.Icc (0 : ℝ) T, F' t ≤ -r * E t)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    F t ≤ F 0 * Real.exp (-(r / c₂) * t) := by
  have hcoef : (r / c₂) * c₂ = r := div_mul_cancel₀ r (ne_of_gt hc₂)
  have hineq : ∀ s ∈ Set.Icc (0 : ℝ) T, F' s ≤ -(r / c₂) * F s := by
    intro s hs
    have h := mul_le_mul_of_nonneg_left (hbound s hs) (div_pos hr hc₂).le
    rw [← mul_assoc, hcoef] at h
    nlinarith [hdiss s hs]
  exact edp079_energy_groenwall_closed hT hderiv hineq t ht

/-- Exact Lyapunov derivative for a weak finite-dimensional tangent equation.
The bilinear forms are assumed continuous and symmetric as displayed; the
diagonal transport cancellation is an explicit hypothesis. -/
theorem edp079_tangent_weak_lyapunov_derivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M K D G : E →L[ℝ] E →L[ℝ] ℝ) (κ δ : ℝ)
    (u v a : ℝ → E)
    (hu : ∀ t, HasDerivAt u (v t) t)
    (hv : ∀ t, HasDerivAt v (a t) t)
    (hM : ∀ x y, M x y = M y x)
    (hK : ∀ x y, K x y = K y x)
    (hG : ∀ x, G x x = 0)
    (heq : ∀ t w, M (a t) w + D (v t) w +
      K (u t) w + κ * G (u t) w = 0)
    (t : ℝ) :
    HasDerivAt
      (fun s => M (v s) (v s) / 2 + K (u s) (u s) / 2 +
        δ * M (v s) (u s))
      (-D (v t) (v t) - κ * G (u t) (v t) +
        δ * (M (v t) (v t) - D (v t) (u t) - K (u t) (u t))) t := by
  have hmv := M.hasDerivAt_of_bilinear (fun _ => hv t) (fun _ => hv t)
  have hku := K.hasDerivAt_of_bilinear (fun _ => hu t) (fun _ => hu t)
  have hmvu := M.hasDerivAt_of_bilinear (fun _ => hv t) (fun _ => hu t)
  have hd := ((hmv.div_const 2).add (hku.div_const 2)).add (hmvu.const_mul δ)
  have hvode := heq t (v t)
  have huode := heq t (u t)
  rw [hG] at huode
  have hs₁ := hM (v t) (a t)
  have hs₃ := hK (u t) (v t)
  have hδeq := congrArg (fun x : ℝ => δ * x) huode
  convert hd using 1
  nlinarith

/-- Dimension-independent Lyapunov parameters used by the analytic estimate. -/
noncomputable def edp079TangentDelta (α ρ γ ν L : ℝ) : ℝ :=
  let d := γ + ν / (2 * L ^ 2)
  min (Real.sqrt (α / ρ) / 2)
    (min (α / (4 * (ν * L ^ 2 + 1)))
      (d / (4 * (ρ + γ ^ 2 / α + 1))))

noncomputable def edp079TangentKappaCrit (α ρ γ ν L : ℝ) : ℝ :=
  let d := γ + ν / (2 * L ^ 2)
  Real.sqrt (edp079TangentDelta α ρ γ ν L * α * d / (4 * L ^ 2))

noncomputable def edp079TangentMu (α β ρ γ ν L : ℝ) : ℝ :=
  let d := γ + ν / (2 * L ^ 2)
  let δ := edp079TangentDelta α ρ γ ν L
  min (d / 2) (δ / 4) / ((3 / 4) * max ρ (β / α))

theorem edp079_tangent_explicit_constants_positive
    {α β ρ γ ν L : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ)
    (hν : 0 ≤ ν) (hL : 0 < L)
    (hd : 0 < γ + ν / (2 * L ^ 2)) :
    0 < edp079TangentDelta α ρ γ ν L ∧
      0 < edp079TangentKappaCrit α ρ γ ν L ∧
      0 < edp079TangentMu α β ρ γ ν L := by
  have hδ : 0 < edp079TangentDelta α ρ γ ν L := by
    unfold edp079TangentDelta
    apply lt_min
    · exact div_pos (Real.sqrt_pos.2 (div_pos hα hρ)) (by norm_num)
    · apply lt_min
      · positivity
      · positivity
  have hκ : 0 < edp079TangentKappaCrit α ρ γ ν L := by
    unfold edp079TangentKappaCrit
    exact Real.sqrt_pos.2 (div_pos (mul_pos (mul_pos hδ hα) hd) (by positivity))
  refine ⟨hδ, hκ, ?_⟩
  unfold edp079TangentMu
  exact div_pos (lt_min (div_pos hd (by norm_num)) (div_pos hδ (by norm_num)))
    (mul_pos (by norm_num) (lt_of_lt_of_le hρ (le_max_left _ _)))

theorem edp079_tangent_explicit_delta_bounds
    {α ρ γ ν L : ℝ} :
    edp079TangentDelta α ρ γ ν L ≤ Real.sqrt (α / ρ) / 2 ∧
      edp079TangentDelta α ρ γ ν L ≤ α / (4 * (ν * L ^ 2 + 1)) ∧
      edp079TangentDelta α ρ γ ν L ≤
        (γ + ν / (2 * L ^ 2)) / (4 * (ρ + γ ^ 2 / α + 1)) := by
  unfold edp079TangentDelta
  exact ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩

/-- The first branch of the explicit parameter controls the Lyapunov
cross term. -/
theorem edp079_tangent_delta_square_bound
    {α ρ γ ν L : ℝ} (hα : 0 < α) (hρ : 0 < ρ)
    (hν : 0 ≤ ν) (hL : 0 < L)
    (hd : 0 < γ + ν / (2 * L ^ 2)) :
    (edp079TangentDelta α ρ γ ν L) ^ 2 * ρ ≤ α / 4 := by
  let δ := edp079TangentDelta α ρ γ ν L
  have hδ : 0 < δ :=
    (edp079_tangent_explicit_constants_positive (β := 1) hα hρ hν hL hd).1
  have hδbound : 2 * δ ≤ Real.sqrt (α / ρ) := by
    have h := (edp079_tangent_explicit_delta_bounds
      (α := α) (ρ := ρ) (γ := γ) (ν := ν) (L := L)).1
    dsimp [δ] at *
    linarith
  have hs : (2 * δ) ^ 2 ≤ (Real.sqrt (α / ρ)) ^ 2 :=
    (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).2 hδbound
  rw [Real.sq_sqrt (div_nonneg hα.le hρ.le)] at hs
  have hs' := (le_div_iff₀ hρ).mp hs
  dsimp [δ] at *
  nlinarith

/-- Quadratic control of a mass cross term from Cauchy--Schwarz. -/
theorem edp079_tangent_mass_cross_bound
    {α ρ δ A V C : ℝ} (hρ : 0 < ρ)
    (hA : 0 ≤ A) (hV : 0 ≤ V) (hδsq : δ ^ 2 * ρ ≤ α / 4)
    (hcross : |C| ≤ δ * ρ * Real.sqrt V * Real.sqrt A) :
    |C| ≤ (ρ * V + α * A) / 4 := by
  have hs : 0 ≤
      (Real.sqrt ρ * Real.sqrt V / 2 -
        δ * Real.sqrt ρ * Real.sqrt A) ^ 2 := sq_nonneg _
  have hd : 0 ≤ (α / 4 - δ ^ 2 * ρ) * (Real.sqrt A) ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hδsq) (sq_nonneg _)
  have heq :
      (ρ * (Real.sqrt V) ^ 2 + α * (Real.sqrt A) ^ 2) / 4 -
          δ * ρ * Real.sqrt V * Real.sqrt A =
        (Real.sqrt ρ * Real.sqrt V / 2 -
          δ * Real.sqrt ρ * Real.sqrt A) ^ 2 +
          (α / 4 - δ ^ 2 * ρ) * (Real.sqrt A) ^ 2 := by
    calc
          _ = ((Real.sqrt ρ) ^ 2 * (Real.sqrt V) ^ 2 +
              α * (Real.sqrt A) ^ 2) / 4 -
              δ * (Real.sqrt ρ) ^ 2 * Real.sqrt V * Real.sqrt A := by
            rw [Real.sq_sqrt hρ.le]
          _ = (Real.sqrt ρ * Real.sqrt V / 2 -
              δ * Real.sqrt ρ * Real.sqrt A) ^ 2 +
              (α / 4 - δ ^ 2 * (Real.sqrt ρ) ^ 2) * (Real.sqrt A) ^ 2 := by ring
          _ = _ := by rw [Real.sq_sqrt hρ.le]
  rw [Real.sq_sqrt hV, Real.sq_sqrt hA] at heq
  rw [Real.sq_sqrt hA] at hd
  linarith

/-- Coercive equivalence for a quadratic energy once the mass cross term
has been controlled. -/
theorem edp079_tangent_lyapunov_equivalence_algebra
    {α β ρ A V Q C : ℝ} (hα : 0 < α)
    (hA : 0 ≤ A) (hV : 0 ≤ V)
    (hQlo : α * A ≤ Q) (hQhi : Q ≤ β * A)
    (hcross : |C| ≤ (ρ * V + α * A) / 4) :
    ((1 / 4) * min ρ 1) * (V + α * A) ≤ ρ * V / 2 + Q / 2 + C ∧
      ρ * V / 2 + Q / 2 + C ≤
        ((3 / 4) * max ρ (β / α)) * (V + α * A) := by
  have hmV := mul_le_mul_of_nonneg_right (min_le_left ρ 1) hV
  have hmA := mul_le_mul_of_nonneg_right (min_le_right ρ 1) (mul_nonneg hα.le hA)
  have hMV := mul_le_mul_of_nonneg_right (le_max_left ρ (β / α)) hV
  have hMA := mul_le_mul_of_nonneg_right (le_max_right ρ (β / α))
    (mul_nonneg hα.le hA)
  have hdiv : (β / α) * (α * A) = β * A := by field_simp
  rw [hdiv] at hMA
  have habs := abs_le.mp hcross
  constructor <;> nlinarith

/-- Norm equivalence for actual regular clamped fields and any quadratic
stiffness satisfying the displayed two-sided spatial estimates. -/
theorem edp079_tangent_regular_lyapunov_equivalence
    {L α β ρ γ ν : ℝ} (hL : 0 < L) (hα : 0 < α) (hρ : 0 < ρ)
    (hν : 0 ≤ ν) (hd : 0 < γ + ν / (2 * L ^ 2))
    (φ ψ : EDP079RegularClampedTest L) (Q : ℝ)
    (hQlo : α * ((∫ x in (0 : ℝ)..L, (φ.phi x) ^ 2) +
      (∫ x in (0 : ℝ)..L, (φ.phix x) ^ 2) +
      (∫ x in (0 : ℝ)..L, (φ.phixx x) ^ 2)) ≤ Q)
    (hQhi : Q ≤ β * ((∫ x in (0 : ℝ)..L, (φ.phi x) ^ 2) +
      (∫ x in (0 : ℝ)..L, (φ.phix x) ^ 2) +
      (∫ x in (0 : ℝ)..L, (φ.phixx x) ^ 2))) :
    let A := (∫ x in (0 : ℝ)..L, (φ.phi x) ^ 2) +
      (∫ x in (0 : ℝ)..L, (φ.phix x) ^ 2) +
      (∫ x in (0 : ℝ)..L, (φ.phixx x) ^ 2)
    let V := ∫ x in (0 : ℝ)..L, (ψ.phi x) ^ 2
    let C := edp079TangentDelta α ρ γ ν L * ρ *
      (∫ x in (0 : ℝ)..L, ψ.phi x * φ.phi x)
    ((1 / 4) * min ρ 1) * (V + α * A) ≤ ρ * V / 2 + Q / 2 + C ∧
      ρ * V / 2 + Q / 2 + C ≤
        ((3 / 4) * max ρ (β / α)) * (V + α * A) := by
  let A := (∫ x in (0 : ℝ)..L, (φ.phi x) ^ 2) +
    (∫ x in (0 : ℝ)..L, (φ.phix x) ^ 2) +
    (∫ x in (0 : ℝ)..L, (φ.phixx x) ^ 2)
  let V := ∫ x in (0 : ℝ)..L, (ψ.phi x) ^ 2
  let δ := edp079TangentDelta α ρ γ ν L
  have h0 : 0 ≤ ∫ x in (0 : ℝ)..L, (φ.phi x) ^ 2 :=
    intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)
  have h1 : 0 ≤ ∫ x in (0 : ℝ)..L, (φ.phix x) ^ 2 :=
    intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)
  have h2 : 0 ≤ ∫ x in (0 : ℝ)..L, (φ.phixx x) ^ 2 :=
    intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)
  have hA : 0 ≤ A := by dsimp [A]; linarith
  have hV : 0 ≤ V := intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)
  have hδ : 0 < δ :=
    (edp079_tangent_explicit_constants_positive (β := β) hα hρ hν hL hd).1
  have hδsq := edp079_tangent_delta_square_bound hα hρ hν hL hd
  have hφ : (∫ x in (0 : ℝ)..L, (φ.phi x) ^ 2) ≤ A := by dsimp [A]; linarith
  have hcs := edp079_interval_integral_cauchy_schwarz hL.le ψ.phi φ.phi
    ψ.phi_continuousOn φ.phi_continuousOn
  have hcross :
      |δ * ρ * (∫ x in (0 : ℝ)..L, ψ.phi x * φ.phi x)| ≤
        δ * ρ * Real.sqrt V * Real.sqrt A := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hδ.le hρ.le)]
    have h := hcs.trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hφ) (Real.sqrt_nonneg V))
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left h (mul_nonneg hδ.le hρ.le)
  have hc := edp079_tangent_mass_cross_bound hρ hA hV hδsq hcross
  exact edp079_tangent_lyapunov_equivalence_algebra hα hA hV hQlo hQhi hc

/-- The physical transport estimate at the explicit Lyapunov parameter. -/
theorem edp079_tangent_regular_transport_absorption
    {L α ρ γ ν : ℝ} (hL : 0 < L) (hα : 0 < α) (hρ : 0 < ρ)
    (hν : 0 ≤ ν) (hd : 0 < γ + ν / (2 * L ^ 2))
    (κ : ℝ) (φ ψ : EDP079RegularClampedTest L) :
    let δ := edp079TangentDelta α ρ γ ν L
    (-κ * (∫ x in (0 : ℝ)..L, φ.phix x * ψ.phi x)) ≤
      δ * α / 4 * ((∫ x in (0 : ℝ)..L, (φ.phi x) ^ 2) +
        (∫ x in (0 : ℝ)..L, (φ.phix x) ^ 2) +
        (∫ x in (0 : ℝ)..L, (φ.phixx x) ^ 2)) +
      κ ^ 2 * L ^ 2 / (δ * α) *
        (∫ x in (0 : ℝ)..L, (ψ.phi x) ^ 2) := by
  let δ := edp079TangentDelta α ρ γ ν L
  have hδ : 0 < δ :=
    (edp079_tangent_explicit_constants_positive (β := 1) hα hρ hν hL hd).1
  have hy := edp079_real_transport_full_norm_young
    (η := δ * α / 4) hL (by positivity) κ φ ψ
  have heq : κ ^ 2 * L ^ 2 / (4 * (δ * α / 4)) =
      κ ^ 2 * L ^ 2 / (δ * α) := by ring_nf
  rw [heq] at hy
  simpa only [neg_mul] using (neg_le_abs _).trans hy

/-- Scalar Cauchy--Schwarz followed by Young with explicit coefficient. -/
theorem edp079_tangent_scalar_young
    {η k A V I : ℝ} (hη : 0 < η) (hk : 0 ≤ k)
    (hA : 0 ≤ A) (hV : 0 ≤ V)
    (hI : |I| ≤ Real.sqrt A * Real.sqrt V) :
    k * |I| ≤ η * A + k ^ 2 / (4 * η) * V := by
  have h := two_mul_le_add_mul_sq (a := Real.sqrt A) (b := k * Real.sqrt V)
    (ε := 2 * η) (by positivity)
  rw [Real.sq_sqrt hA, mul_pow, Real.sq_sqrt hV] at h
  have hcoef : (2 * η)⁻¹ * k ^ 2 = 2 * (k ^ 2 / (4 * η)) := by
    field_simp
    ring
  rw [← mul_assoc ((2 * η)⁻¹) (k ^ 2) V, hcoef] at h
  have hcs := mul_le_mul_of_nonneg_left hI hk
  nlinarith

/-- Physical friction and Kelvin--Voigt mixed-term absorption, for regular
clamped displacement and velocity fields. -/
theorem edp079_tangent_regular_damping_absorption
    {L α ρ γ ν : ℝ} (hL : 0 < L) (hα : 0 < α) (hρ : 0 < ρ)
    (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hd : 0 < γ + ν / (2 * L ^ 2))
    (φ ψ : EDP079RegularClampedTest L) :
    let δ := edp079TangentDelta α ρ γ ν L
    let A := (∫ x in (0 : ℝ)..L, (φ.phi x) ^ 2) +
      (∫ x in (0 : ℝ)..L, (φ.phix x) ^ 2) +
      (∫ x in (0 : ℝ)..L, (φ.phixx x) ^ 2)
    let V := ∫ x in (0 : ℝ)..L, (ψ.phi x) ^ 2
    let W := ∫ x in (0 : ℝ)..L, (ψ.phix x) ^ 2
    let I := ∫ x in (0 : ℝ)..L, ψ.phi x * φ.phi x
    let J := ∫ x in (0 : ℝ)..L, ψ.phix x * φ.phix x
    (-γ * V - ν * W - δ * (γ * I + ν * J)) ≤
      -(γ + ν / (2 * L ^ 2)) * V +
        δ * α / 4 * A + (δ * γ ^ 2 / α) * V +
        δ ^ 2 * ν * L ^ 2 / 2 * A := by
  let δ := edp079TangentDelta α ρ γ ν L
  let A := (∫ x in (0 : ℝ)..L, (φ.phi x) ^ 2) +
    (∫ x in (0 : ℝ)..L, (φ.phix x) ^ 2) +
    (∫ x in (0 : ℝ)..L, (φ.phixx x) ^ 2)
  let V := ∫ x in (0 : ℝ)..L, (ψ.phi x) ^ 2
  let W := ∫ x in (0 : ℝ)..L, (ψ.phix x) ^ 2
  let I := ∫ x in (0 : ℝ)..L, ψ.phi x * φ.phi x
  let J := ∫ x in (0 : ℝ)..L, ψ.phix x * φ.phix x
  have h0 : 0 ≤ ∫ x in (0 : ℝ)..L, (φ.phi x) ^ 2 :=
    intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)
  have h1 : 0 ≤ ∫ x in (0 : ℝ)..L, (φ.phix x) ^ 2 :=
    intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)
  have h2 : 0 ≤ ∫ x in (0 : ℝ)..L, (φ.phixx x) ^ 2 :=
    intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)
  have hA : 0 ≤ A := by dsimp [A]; linarith
  have hV : 0 ≤ V := intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)
  have hW : 0 ≤ W := intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)
  have hδ : 0 < δ :=
    (edp079_tangent_explicit_constants_positive (β := 1) hα hρ hν hL hd).1
  have hφ : (∫ x in (0 : ℝ)..L, (φ.phi x) ^ 2) ≤ A := by dsimp [A]; linarith
  have hφx : (∫ x in (0 : ℝ)..L, (φ.phix x) ^ 2) ≤ L ^ 2 * A := by
    have hp := (edp079H02_regular_test_curvature_controls_lower_orders hL φ).1
    have ha : (∫ x in (0 : ℝ)..L, (φ.phixx x) ^ 2) ≤ A := by dsimp [A]; linarith
    exact hp.trans (mul_le_mul_of_nonneg_left ha (sq_nonneg L))
  have hI : |I| ≤ Real.sqrt A * Real.sqrt V := by
    have hc := edp079_interval_integral_cauchy_schwarz hL.le ψ.phi φ.phi
      ψ.phi_continuousOn φ.phi_continuousOn
    have h := hc.trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hφ) (Real.sqrt_nonneg V))
    calc
      |I| ≤ Real.sqrt V * Real.sqrt A := h
      _ = _ := mul_comm _ _
  have hJ : |J| ≤ L * (Real.sqrt W * Real.sqrt A) := by
    have hc := edp079_interval_integral_cauchy_schwarz hL.le ψ.phix φ.phix
      ψ.phix_continuousOn φ.phix_continuousOn
    have hr := Real.sqrt_le_sqrt hφx
    rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq_eq_abs, abs_of_pos hL] at hr
    calc
      |J| ≤ Real.sqrt W * Real.sqrt (∫ x in (0 : ℝ)..L, (φ.phix x) ^ 2) := hc
      _ ≤ Real.sqrt W * (L * Real.sqrt A) :=
        mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg W)
      _ = _ := by ring
  have hγyoung := edp079_tangent_scalar_young (η := α / 4) (k := γ)
    (by positivity) hγ hA hV hI
  have hγcoef : γ ^ 2 / (4 * (α / 4)) = γ ^ 2 / α := by ring_nf
  rw [hγcoef] at hγyoung
  have hγscaled := mul_le_mul_of_nonneg_left hγyoung hδ.le
  have hνyoung := edp079_tangent_scalar_young (η := (1 / 2 : ℝ)) (k := δ * L)
    (by norm_num) (mul_nonneg hδ.le hL.le) hW hA
    (I := Real.sqrt W * Real.sqrt A) (by
      rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))])
  rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hνyoung
  have hνscaled := mul_le_mul_of_nonneg_left hνyoung hν
  have hJscaled := mul_le_mul_of_nonneg_left hJ (mul_nonneg hδ.le hν)
  have hp := edp079_poincare_1d hL.le
    (by simpa only [Set.uIcc_of_le hL.le] using ψ.phi_continuousOn)
    (by simpa only [Set.uIcc_of_le hL.le] using ψ.phix_continuousOn)
    (fun x _ => ψ.hasDerivAt_phi x) ψ.phi_zero_left
  have hp' : ν / (2 * L ^ 2) * V ≤ ν / 2 * W := by
    have h := mul_le_mul_of_nonneg_left hp (div_nonneg hν (by positivity : 0 ≤ 2 * L ^ 2))
    have heq : ν / (2 * L ^ 2) * (L ^ 2 * W) = ν / 2 * W := by
      field_simp
    rw [heq] at h
    exact h
  have hIneg : -I ≤ |I| := neg_le_abs _
  have hJneg : -J ≤ |J| := neg_le_abs _
  have hIscale := mul_le_mul_of_nonneg_left hIneg (mul_nonneg hδ.le hγ)
  have hJscale := mul_le_mul_of_nonneg_left hJneg (mul_nonneg hδ.le hν)
  have hg : -δ * γ * I ≤ δ * α / 4 * A + (δ * γ ^ 2 / α) * V := by
    calc
      -δ * γ * I ≤ δ * γ * |I| := by linarith
      _ = δ * (γ * |I|) := by ring
      _ ≤ δ * (α / 4 * A + γ ^ 2 / α * V) := hγscaled
      _ = _ := by ring
  have hn : -δ * ν * J ≤ ν / 2 * W + δ ^ 2 * ν * L ^ 2 / 2 * A := by
    calc
      -δ * ν * J ≤ δ * ν * |J| := by linarith
      _ ≤ δ * ν * (L * (Real.sqrt W * Real.sqrt A)) := hJscaled
      _ = ν * (δ * L * (Real.sqrt W * Real.sqrt A)) := by ring
      _ ≤ ν * ((1 / 2) * W + (δ * L) ^ 2 / (4 * (1 / 2)) * A) := hνscaled
      _ = _ := by ring
  dsimp [δ, A, V, W, I, J] at hg hn hp' ⊢
  linarith

/-- The explicit transport threshold implies the two algebraic smallness
conditions used by the conditional dissipation theorem. -/
theorem edp079_tangent_explicit_absorption_conditions
    {α ρ γ ν L κ : ℝ} (hα : 0 < α) (hρ : 0 < ρ)
    (hν : 0 ≤ ν) (hL : 0 < L)
    (hd : 0 < γ + ν / (2 * L ^ 2))
    (hκ : |κ| < edp079TangentKappaCrit α ρ γ ν L) :
    let δ := edp079TangentDelta α ρ γ ν L
    let d := γ + ν / (2 * L ^ 2)
    δ * ν * L ^ 2 ≤ α / 2 ∧
      δ * (ρ + γ ^ 2 / α) + κ ^ 2 * L ^ 2 / (δ * α) ≤ d / 2 := by
  let δ := edp079TangentDelta α ρ γ ν L
  let d := γ + ν / (2 * L ^ 2)
  have hδ : 0 < δ :=
    (edp079_tangent_explicit_constants_positive (β := 1) hα hρ hν hL hd).1
  have hdenν : 0 < 4 * (ν * L ^ 2 + 1) := by positivity
  have hdenγ : 0 < 4 * (ρ + γ ^ 2 / α + 1) := by positivity
  have hbd := edp079_tangent_explicit_delta_bounds (α := α) (ρ := ρ) (γ := γ) (ν := ν) (L := L)
  have hν' := (le_div_iff₀ hdenν).mp hbd.2.1
  have hγ' := (le_div_iff₀ hdenγ).mp hbd.2.2
  have hνterm : δ * ν * L ^ 2 ≤ α / 2 := by
    have hp := mul_nonneg hδ.le (mul_nonneg hν (sq_nonneg L))
    nlinarith
  have hγterm : δ * (ρ + γ ^ 2 / α) ≤ d / 4 := by
    dsimp [δ, d] at *
    nlinarith [hδ.le]
  have hkcrit : |κ| < Real.sqrt (δ * α * d / (4 * L ^ 2)) := by
    simpa [edp079TangentKappaCrit, δ, d] using hκ
  have hr : 0 ≤ δ * α * d / (4 * L ^ 2) := by positivity
  have hk2 : κ ^ 2 < δ * α * d / (4 * L ^ 2) := by
    have hs := (sq_lt_sq₀ (abs_nonneg κ) (Real.sqrt_nonneg _)).2 hkcrit
    rwa [sq_abs, Real.sq_sqrt hr] at hs
  have hka : 0 < δ * α := mul_pos hδ hα
  have hkl : κ ^ 2 * L ^ 2 / (δ * α) < d / 4 := by
    have hLden : 0 < 4 * L ^ 2 := by positivity
    have h := (lt_div_iff₀ hLden).mp hk2
    apply (div_lt_iff₀ hka).mpr
    nlinarith
  exact ⟨hνterm, by linarith⟩

/-- Weak-system exponential decay with the explicit dimension-independent
constants. The spatial form bounds and Lyapunov upper bound remain explicit
hypotheses; this theorem does not establish them for a Galerkin basis. -/
theorem edp079_tangent_weak_conditional_decay
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M K D G : E →L[ℝ] E →L[ℝ] ℝ)
    (α β ρ γ ν L κ T : ℝ)
    (hα : 0 < α) (hρ : 0 < ρ) (hν : 0 ≤ ν) (hL : 0 < L)
    (hd : 0 < γ + ν / (2 * L ^ 2))
    (hκ : |κ| < edp079TangentKappaCrit α ρ γ ν L)
    (hT : 0 ≤ T)
    (u v a : ℝ → E) (A V : ℝ → ℝ)
    (hu : ∀ t, HasDerivAt u (v t) t)
    (hv : ∀ t, HasDerivAt v (a t) t)
    (hM : ∀ x y, M x y = M y x)
    (hK : ∀ x y, K x y = K y x)
    (hG : ∀ x, G x x = 0)
    (heq : ∀ t w, M (a t) w + D (v t) w +
      K (u t) w + κ * G (u t) w = 0)
    (hA : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ A t)
    (hV : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ V t)
    (hQ : ∀ t ∈ Set.Icc (0 : ℝ) T, α * A t ≤ K (u t) (u t))
    (hkin : ∀ t ∈ Set.Icc (0 : ℝ) T, M (v t) (v t) ≤ ρ * V t)
    (htransport : ∀ t ∈ Set.Icc (0 : ℝ) T,
      -κ * G (u t) (v t) ≤
        edp079TangentDelta α ρ γ ν L * α / 4 * A t +
        κ ^ 2 * L ^ 2 / (edp079TangentDelta α ρ γ ν L * α) * V t)
    (hdamping : ∀ t ∈ Set.Icc (0 : ℝ) T,
      -D (v t) (v t) - edp079TangentDelta α ρ γ ν L * D (v t) (u t) ≤
        -(γ + ν / (2 * L ^ 2)) * V t +
        edp079TangentDelta α ρ γ ν L * α / 4 * A t +
        (edp079TangentDelta α ρ γ ν L * γ ^ 2 / α) * V t +
        edp079TangentDelta α ρ γ ν L ^ 2 * ν * L ^ 2 / 2 * A t)
    (hupper : ∀ t ∈ Set.Icc (0 : ℝ) T,
      M (v t) (v t) / 2 + K (u t) (u t) / 2 +
          edp079TangentDelta α ρ γ ν L * M (v t) (u t) ≤
        ((3 / 4) * max ρ (β / α)) * (V t + α * A t))
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    (M (v t) (v t) / 2 + K (u t) (u t) / 2 +
        edp079TangentDelta α ρ γ ν L * M (v t) (u t)) ≤
      (M (v 0) (v 0) / 2 + K (u 0) (u 0) / 2 +
        edp079TangentDelta α ρ γ ν L * M (v 0) (u 0)) *
        Real.exp (-edp079TangentMu α β ρ γ ν L * t) := by
  let δ := edp079TangentDelta α ρ γ ν L
  let d := γ + ν / (2 * L ^ 2)
  let r := min (d / 2) (δ / 4)
  let c₂ := (3 / 4) * max ρ (β / α)
  let F : ℝ → ℝ := fun s => M (v s) (v s) / 2 + K (u s) (u s) / 2 +
    δ * M (v s) (u s)
  let F' : ℝ → ℝ := fun s => -D (v s) (v s) - κ * G (u s) (v s) +
    δ * (M (v s) (v s) - D (v s) (u s) - K (u s) (u s))
  have hδ : 0 < δ :=
    (edp079_tangent_explicit_constants_positive (β := β) hα hρ hν hL hd).1
  have hr : 0 < r := lt_min (div_pos hd (by norm_num)) (div_pos hδ (by norm_num))
  have hc₂ : 0 < c₂ := mul_pos (by norm_num) (lt_of_lt_of_le hρ (le_max_left _ _))
  have habs := edp079_tangent_explicit_absorption_conditions hα hρ hν hL hd hκ
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) T, HasDerivAt F (F' s) s := by
    intro s _
    exact edp079_tangent_weak_lyapunov_derivative M K D G κ δ u v a hu hv hM hK hG heq s
  have hdiss : ∀ s ∈ Set.Icc (0 : ℝ) T, F' s ≤ -r * (V s + α * A s) := by
    intro s hs
    have hraw : F' s ≤ -d * V s + δ * ρ * V s - δ * K (u s) (u s) +
        (-κ * G (u s) (v s)) +
        (δ * α / 4 * A s + (δ * γ ^ 2 / α) * V s) +
        (δ ^ 2 * ν * L ^ 2 / 2 * A s) := by
      have hk := mul_le_mul_of_nonneg_left (hkin s hs) hδ.le
      dsimp [F', δ, d] at *
      nlinarith [hdamping s hs]
    have hdec := edp079_tangent_dissipation_algebra α δ d ρ γ ν L κ
      (A s) (V s) (K (u s) (u s)) (-κ * G (u s) (v s))
      (δ * α / 4 * A s + (δ * γ ^ 2 / α) * V s)
      (δ ^ 2 * ν * L ^ 2 / 2 * A s) (F' s)
      hδ (hA s hs) (hV s hs) (hQ s hs) hraw (htransport s hs)
      le_rfl le_rfl habs.1 habs.2
    have hrV := mul_nonneg (sub_nonneg.mpr (min_le_left (d / 2) (δ / 4))) (hV s hs)
    have hrA := mul_nonneg (sub_nonneg.mpr (min_le_right (d / 2) (δ / 4)))
      (mul_nonneg hα.le (hA s hs))
    dsimp [r] at *
    nlinarith
  have h := edp079_tangent_conditional_exponential hT hr hc₂ hderiv hupper hdiss t ht
  simpa [F, r, c₂, δ, d, edp079TangentMu] using h

#print axioms edp079_real_transport_curvature_bound
#print axioms edp079_real_transport_young
#print axioms edp079_real_transport_full_norm_bound
#print axioms edp079_real_transport_full_norm_young
#print axioms edp079_tangent_dissipation_algebra
#print axioms edp079_tangent_conditional_exponential
#print axioms edp079_tangent_weak_lyapunov_derivative
#print axioms edp079_tangent_explicit_constants_positive
#print axioms edp079_tangent_explicit_delta_bounds
#print axioms edp079_tangent_delta_square_bound
#print axioms edp079_tangent_mass_cross_bound
#print axioms edp079_tangent_lyapunov_equivalence_algebra
#print axioms edp079_tangent_regular_lyapunov_equivalence
#print axioms edp079_tangent_regular_transport_absorption
#print axioms edp079_tangent_scalar_young
#print axioms edp079_tangent_regular_damping_absorption
#print axioms edp079_tangent_explicit_absorption_conditions
#print axioms edp079_tangent_weak_conditional_decay

end EDP079

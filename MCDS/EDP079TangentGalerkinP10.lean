module

public import MCDS.EDP079RealTransportP10

@[expose] public section

open MeasureTheory

namespace EDP079

/-- Every finite Galerkin coefficient vector represents a regular clamped test. -/
def edp079TangentGalerkinTest {L : ℝ} {n : ℕ}
    (basis : EDP079GalerkinFamily L n) (q : Fin n → ℝ) :
    EDP079RegularClampedTest L where
  phi x := ∑ i, q i * (basis.mode i).phi x
  phix x := ∑ i, q i * (basis.mode i).phix x
  phixx x := ∑ i, q i * (basis.mode i).phixx x
  phi_continuousOn := continuousOn_finsetSum _ fun i _ =>
    (basis.mode i).phi_continuousOn.const_mul _
  phix_continuousOn := continuousOn_finsetSum _ fun i _ =>
    (basis.mode i).phix_continuousOn.const_mul _
  phixx_continuousOn := continuousOn_finsetSum _ fun i _ =>
    (basis.mode i).phixx_continuousOn.const_mul _
  hasDerivAt_phi x := HasDerivAt.fun_sum fun i _ =>
    ((basis.mode i).hasDerivAt_phi x).const_mul (q i)
  hasDerivAt_phix x := HasDerivAt.fun_sum fun i _ =>
    ((basis.mode i).hasDerivAt_phix x).const_mul (q i)
  phi_zero_left := by simp [EDP079RegularClampedTest.phi_zero_left]
  phi_zero_right := by simp [EDP079RegularClampedTest.phi_zero_right]
  phix_zero_left := by simp [EDP079RegularClampedTest.phix_zero_left]
  phix_zero_right := by simp [EDP079RegularClampedTest.phix_zero_right]

noncomputable def edp079TangentTestNormSq {L : ℝ}
    (φ : EDP079RegularClampedTest L) : ℝ :=
  (∫ x in (0 : ℝ)..L, (φ.phi x) ^ 2) +
    (∫ x in (0 : ℝ)..L, (φ.phix x) ^ 2) +
    (∫ x in (0 : ℝ)..L, (φ.phixx x) ^ 2)

noncomputable def edp079TangentTestValueSq {L : ℝ}
    (φ : EDP079RegularClampedTest L) : ℝ :=
  ∫ x in (0 : ℝ)..L, (φ.phi x) ^ 2

/-- The first-order transport vanishes on the diagonal of every finite
Galerkin space, without assuming vanishing of the velocity work. -/
theorem edp079_tangent_galerkin_transport_self_zero
    {L : ℝ} {n : ℕ} (hL : 0 < L)
    (basis : EDP079GalerkinFamily L n) (q : Fin n → ℝ) :
    (∫ x in (0 : ℝ)..L, (edp079TangentGalerkinTest basis q).phix x *
      (edp079TangentGalerkinTest basis q).phi x) = 0 := by
  let φ := edp079TangentGalerkinTest basis q
  exact edp079_blockA_integral_ux_u_eq_zero hL.le
    (by simpa only [Set.uIcc_of_le hL.le] using φ.phi_continuousOn)
    (by simpa only [Set.uIcc_of_le hL.le] using φ.phix_continuousOn)
    (fun x _ => φ.hasDerivAt_phi x) φ.phi_zero_left φ.phi_zero_right

/-- An explicit upper bound on the tangent density for bounded background
slope and curvature. -/
theorem edp079_tangent_regular_upper_pointwise
    (ε c P W : ℝ) (ux uxx hx hxx : ℝ → ℝ) (x : ℝ)
    (hε : 0 ≤ ε) (hc : 0 ≤ c) (hP : 0 ≤ P) (hW : 0 ≤ W)
    (hp : |ux x| ≤ P) (hw : |uxx x| ≤ W) :
    ε * (hxx x) ^ 2 +
        edp079IndurationTangentDensity c ux uxx hx hxx hx hxx x ≤
      (ε + c * (2 * W ^ 2 + 8 * P ^ 2)) *
        ((hx x) ^ 2 + (hxx x) ^ 2) := by
  have hp2 : (ux x) ^ 2 ≤ P ^ 2 := by nlinarith [abs_nonneg (ux x), sq_abs (ux x)]
  have hw2 : (uxx x) ^ 2 ≤ W ^ 2 := by nlinarith [abs_nonneg (uxx x), sq_abs (uxx x)]
  have hwa := mul_le_mul_of_nonneg_right hw2 (sq_nonneg (hx x))
  have hpb := mul_le_mul_of_nonneg_right hp2 (sq_nonneg (hxx x))
  have hsq :
      (uxx x * hx x + 2 * ux x * hxx x) ^ 2 ≤
        2 * W ^ 2 * (hx x) ^ 2 + 8 * P ^ 2 * (hxx x) ^ 2 := by
    nlinarith [sq_nonneg (uxx x * hx x - 2 * ux x * hxx x)]
  have hcs := mul_le_mul_of_nonneg_left hsq hc
  have hneg : 0 ≤ 3 * c * (ux x) ^ 2 * (hxx x) ^ 2 := by positivity
  have hextra : 0 ≤ ε * (hx x) ^ 2 +
      c * (8 * P ^ 2 * (hx x) ^ 2 + 2 * W ^ 2 * (hxx x) ^ 2) := by positivity
  rw [edp079_bending_induration_tangent_square]
  nlinarith

/-- Uniform upper bound on the exact tangent quadratic form. -/
theorem edp079_tangent_regular_upper
    {L : ℝ} (hL : 0 < L) (ε c P W : ℝ) (ux uxx : ℝ → ℝ)
    (hux : ContinuousOn ux (Set.uIcc 0 L))
    (huxx : ContinuousOn uxx (Set.uIcc 0 L))
    (hε : 0 ≤ ε) (hc : 0 ≤ c) (hP : 0 ≤ P) (hW : 0 ≤ W)
    (hp : ∀ x ∈ Set.Icc (0 : ℝ) L, |ux x| ≤ P)
    (hw : ∀ x ∈ Set.Icc (0 : ℝ) L, |uxx x| ≤ W)
    (φ : EDP079RegularClampedTest L) :
    (∫ x in (0 : ℝ)..L, ε * (φ.phixx x) ^ 2 +
      edp079IndurationTangentDensity c ux uxx φ.phix φ.phixx φ.phix φ.phixx x) ≤
      (ε + c * (2 * W ^ 2 + 8 * P ^ 2)) * edp079TangentTestNormSq φ := by
  let B := ε + c * (2 * W ^ 2 + 8 * P ^ 2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hhx := φ.phix_continuousOn
  have hhxx := φ.phixx_continuousOn
  have hl : IntervalIntegrable
      (fun x => ε * (φ.phixx x) ^ 2 +
        edp079IndurationTangentDensity c ux uxx φ.phix φ.phixx φ.phix φ.phixx x)
      volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    unfold edp079IndurationTangentDensity
    fun_prop (disch := assumption)
  have hr : IntervalIntegrable (fun x => B * ((φ.phix x) ^ 2 + (φ.phixx x) ^ 2))
      volume 0 L :=
    ((φ.phix_continuousOn.pow 2 |>.add (φ.phixx_continuousOn.pow 2)).const_mul B).intervalIntegrable
  have hi := intervalIntegral.integral_mono_on hL.le hl hr
    (fun x hx => edp079_tangent_regular_upper_pointwise ε c P W ux uxx φ.phix φ.phixx x
      hε hc hP hW (hp x hx) (hw x hx))
  have hix : IntervalIntegrable (fun x => (φ.phix x) ^ 2) volume 0 L :=
    (φ.phix_continuousOn.pow 2).intervalIntegrable
  have hixx : IntervalIntegrable (fun x => (φ.phixx x) ^ 2) volume 0 L :=
    (φ.phixx_continuousOn.pow 2).intervalIntegrable
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hix hixx] at hi
  have hv : 0 ≤ ∫ x in (0 : ℝ)..L, (φ.phi x) ^ 2 :=
    intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)
  have hbv := mul_nonneg hB hv
  dsimp [edp079TangentTestNormSq, B] at *
  nlinarith

/-- Exponential decay for any Galerkin trajectory satisfying the displayed
weak tangent equation and the stated physical representation identities.
The stiffness hypotheses are uniform in the truncation dimension. -/
theorem edp079_tangent_galerkin_represented_decay
    {L : ℝ} {n : ℕ} (hL : 0 < L)
    (basis : EDP079GalerkinFamily L n) (trajectory : EDP079GalerkinTrajectory n)
    (M K D G : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ)
    (α β ρ γ ν κ T : ℝ)
    (hα : 0 < α) (hρ : 0 < ρ) (hγ : 0 ≤ γ) (hν : 0 ≤ ν)
    (hd : 0 < γ + ν / (2 * L ^ 2))
    (hκ : |κ| < edp079TangentKappaCrit α ρ γ ν L) (hT : 0 ≤ T)
    (hMform : ∀ q r, M q r = ρ * ∫ x in (0 : ℝ)..L,
      (edp079TangentGalerkinTest basis q).phi x *
        (edp079TangentGalerkinTest basis r).phi x)
    (hDform : ∀ q r, D q r =
      γ * (∫ x in (0 : ℝ)..L, (edp079TangentGalerkinTest basis q).phi x *
        (edp079TangentGalerkinTest basis r).phi x) +
      ν * (∫ x in (0 : ℝ)..L, (edp079TangentGalerkinTest basis q).phix x *
        (edp079TangentGalerkinTest basis r).phix x))
    (hGform : ∀ q r, G q r = ∫ x in (0 : ℝ)..L,
      (edp079TangentGalerkinTest basis q).phix x *
        (edp079TangentGalerkinTest basis r).phi x)
    (hKsym : ∀ q r, K q r = K r q)
    (hKlo : ∀ q, α * edp079TangentTestNormSq (edp079TangentGalerkinTest basis q) ≤ K q q)
    (hKhi : ∀ q, K q q ≤ β * edp079TangentTestNormSq (edp079TangentGalerkinTest basis q))
    (hsystem : ∀ t w, M (trajectory.dAcceleration t) w +
      D (trajectory.dVelocity t) w + K (trajectory.d t) w +
      κ * G (trajectory.d t) w = 0)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    let F := fun s => M (trajectory.dVelocity s) (trajectory.dVelocity s) / 2 +
      K (trajectory.d s) (trajectory.d s) / 2 +
      edp079TangentDelta α ρ γ ν L * M (trajectory.dVelocity s) (trajectory.d s)
    F t ≤ F 0 * Real.exp (-edp079TangentMu α β ρ γ ν L * t) := by
  let u := trajectory.d
  let v := trajectory.dVelocity
  let a := trajectory.dAcceleration
  let A := fun s => edp079TangentTestNormSq (edp079TangentGalerkinTest basis (u s))
  let V := fun s => edp079TangentTestValueSq (edp079TangentGalerkinTest basis (v s))
  have hu : ∀ s, HasDerivAt u (v s) s := by
    intro s
    exact hasDerivAt_pi.mpr (trajectory.hasDerivAt_d s)
  have hv : ∀ s, HasDerivAt v (a s) s := by
    intro s
    exact hasDerivAt_pi.mpr (trajectory.hasDerivAt_dVelocity s)
  have hMsym : ∀ q r, M q r = M r q := by
    intro q r
    rw [hMform, hMform]
    congr 1
    apply intervalIntegral.integral_congr
    intro x _
    ring
  have hGzero : ∀ q, G q q = 0 := by
    intro q
    rw [hGform]
    exact edp079_tangent_galerkin_transport_self_zero hL basis q
  have hA : ∀ s ∈ Set.Icc (0 : ℝ) T, 0 ≤ A s := by
    intro s _
    dsimp [A, edp079TangentTestNormSq]
    have h0 : 0 ≤ ∫ x in (0 : ℝ)..L, (edp079TangentGalerkinTest basis (u s)).phi x ^ 2 :=
      intervalIntegral.integral_nonneg hL.le
      (fun x _ => sq_nonneg ((edp079TangentGalerkinTest basis (u s)).phi x))
    have h1 : 0 ≤ ∫ x in (0 : ℝ)..L, (edp079TangentGalerkinTest basis (u s)).phix x ^ 2 :=
      intervalIntegral.integral_nonneg hL.le
      (fun x _ => sq_nonneg ((edp079TangentGalerkinTest basis (u s)).phix x))
    have h2 : 0 ≤ ∫ x in (0 : ℝ)..L, (edp079TangentGalerkinTest basis (u s)).phixx x ^ 2 :=
      intervalIntegral.integral_nonneg hL.le
      (fun x _ => sq_nonneg ((edp079TangentGalerkinTest basis (u s)).phixx x))
    linarith
  have hV : ∀ s ∈ Set.Icc (0 : ℝ) T, 0 ≤ V s := by
    intro s _
    exact intervalIntegral.integral_nonneg hL.le (fun x _ => sq_nonneg _)
  have hQ : ∀ s ∈ Set.Icc (0 : ℝ) T, α * A s ≤ K (u s) (u s) :=
    fun s _ => hKlo (u s)
  have hkin : ∀ s ∈ Set.Icc (0 : ℝ) T, M (v s) (v s) ≤ ρ * V s := by
    intro s _
    rw [hMform]
    simp only [V, edp079TangentTestValueSq, pow_two]
    exact le_rfl
  have htransport : ∀ s ∈ Set.Icc (0 : ℝ) T,
      -κ * G (u s) (v s) ≤ edp079TangentDelta α ρ γ ν L * α / 4 * A s +
        κ ^ 2 * L ^ 2 / (edp079TangentDelta α ρ γ ν L * α) * V s := by
    intro s _
    rw [hGform]
    exact edp079_tangent_regular_transport_absorption hL hα hρ hν hd κ
      (edp079TangentGalerkinTest basis (u s)) (edp079TangentGalerkinTest basis (v s))
  have hdamping : ∀ s ∈ Set.Icc (0 : ℝ) T,
      -D (v s) (v s) - edp079TangentDelta α ρ γ ν L * D (v s) (u s) ≤
        -(γ + ν / (2 * L ^ 2)) * V s +
        edp079TangentDelta α ρ γ ν L * α / 4 * A s +
        (edp079TangentDelta α ρ γ ν L * γ ^ 2 / α) * V s +
        edp079TangentDelta α ρ γ ν L ^ 2 * ν * L ^ 2 / 2 * A s := by
    intro s _
    rw [hDform, hDform]
    have h := edp079_tangent_regular_damping_absorption hL hα hρ hγ hν hd
      (edp079TangentGalerkinTest basis (u s)) (edp079TangentGalerkinTest basis (v s))
    simp only [A, V, edp079TangentTestNormSq, edp079TangentTestValueSq, pow_two] at h ⊢
    linarith
  have hupper : ∀ s ∈ Set.Icc (0 : ℝ) T,
      M (v s) (v s) / 2 + K (u s) (u s) / 2 +
          edp079TangentDelta α ρ γ ν L * M (v s) (u s) ≤
        ((3 / 4) * max ρ (β / α)) * (V s + α * A s) := by
    intro s _
    have h := (edp079_tangent_regular_lyapunov_equivalence hL hα hρ hν hd
      (edp079TangentGalerkinTest basis (u s)) (edp079TangentGalerkinTest basis (v s))
      (K (u s) (u s)) (hKlo (u s)) (hKhi (u s))).2
    rw [hMform, hMform]
    simpa only [A, V, edp079TangentTestNormSq, edp079TangentTestValueSq,
      pow_two, mul_assoc] using h
  exact edp079_tangent_weak_conditional_decay M K D G α β ρ γ ν L κ T
    hα hρ hν hL hd hκ hT u v a A V hu hv hMsym hKsym hGzero hsystem
    hA hV hQ hkin htransport hdamping hupper t ht

/-- Decay for the exact bending and induration Hessian, assuming the displayed
finite-dimensional forms represent the physical integrals and satisfy the
weak modal equation. -/
theorem edp079_tangent_galerkin_exact_hessian_decay
    {L : ℝ} {n : ℕ} (hL : 0 < L)
    (basis : EDP079GalerkinFamily L n) (trajectory : EDP079GalerkinTrajectory n)
    (M K D G : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ)
    (ε c P W ρ γ ν κ T : ℝ) (ux uxx : ℝ → ℝ)
    (hux : ContinuousOn ux (Set.uIcc 0 L))
    (huxx : ContinuousOn uxx (Set.uIcc 0 L))
    (hc : 0 ≤ c) (hP : 0 ≤ P) (hW : 0 ≤ W)
    (hp : ∀ x ∈ Set.Icc (0 : ℝ) L, |ux x| ≤ P)
    (hw : ∀ x ∈ Set.Icc (0 : ℝ) L, |uxx x| ≤ W)
    (hsmall : 3 * c * P ^ 2 < ε)
    (hρ : 0 < ρ) (hγ : 0 ≤ γ) (hν : 0 ≤ ν)
    (hd : 0 < γ + ν / (2 * L ^ 2))
    (hκ : |κ| < edp079TangentKappaCrit
      ((ε - 3 * c * P ^ 2) / (1 + L ^ 2 + L ^ 4)) ρ γ ν L)
    (hT : 0 ≤ T)
    (hMform : ∀ q r, M q r = ρ * ∫ x in (0 : ℝ)..L,
      (edp079TangentGalerkinTest basis q).phi x *
        (edp079TangentGalerkinTest basis r).phi x)
    (hDform : ∀ q r, D q r =
      γ * (∫ x in (0 : ℝ)..L, (edp079TangentGalerkinTest basis q).phi x *
        (edp079TangentGalerkinTest basis r).phi x) +
      ν * (∫ x in (0 : ℝ)..L, (edp079TangentGalerkinTest basis q).phix x *
        (edp079TangentGalerkinTest basis r).phix x))
    (hGform : ∀ q r, G q r = ∫ x in (0 : ℝ)..L,
      (edp079TangentGalerkinTest basis q).phix x *
        (edp079TangentGalerkinTest basis r).phi x)
    (hKform : ∀ q r, K q r = ∫ x in (0 : ℝ)..L,
      ε * (edp079TangentGalerkinTest basis q).phixx x *
          (edp079TangentGalerkinTest basis r).phixx x +
        edp079IndurationTangentDensity c ux uxx
          (edp079TangentGalerkinTest basis q).phix
          (edp079TangentGalerkinTest basis q).phixx
          (edp079TangentGalerkinTest basis r).phix
          (edp079TangentGalerkinTest basis r).phixx x)
    (hsystem : ∀ t w, M (trajectory.dAcceleration t) w +
      D (trajectory.dVelocity t) w + K (trajectory.d t) w +
      κ * G (trajectory.d t) w = 0)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    let α := (ε - 3 * c * P ^ 2) / (1 + L ^ 2 + L ^ 4)
    let β := ε + c * (2 * W ^ 2 + 8 * P ^ 2)
    let F := fun s => M (trajectory.dVelocity s) (trajectory.dVelocity s) / 2 +
      K (trajectory.d s) (trajectory.d s) / 2 +
      edp079TangentDelta α ρ γ ν L * M (trajectory.dVelocity s) (trajectory.d s)
    F t ≤ F 0 * Real.exp (-edp079TangentMu α β ρ γ ν L * t) := by
  have hα : 0 < (ε - 3 * c * P ^ 2) / (1 + L ^ 2 + L ^ 4) :=
    div_pos (sub_pos.mpr hsmall) (by positivity)
  have hε : 0 ≤ ε := by nlinarith [sq_nonneg P]
  have hsym : ∀ q r, K q r = K r q := by
    intro q r
    rw [hKform, hKform]
    apply intervalIntegral.integral_congr
    intro x _
    unfold edp079IndurationTangentDensity
    ring
  have hlo : ∀ q, ((ε - 3 * c * P ^ 2) / (1 + L ^ 2 + L ^ 4)) *
      edp079TangentTestNormSq (edp079TangentGalerkinTest basis q) ≤ K q q := by
    intro q
    rw [hKform]
    simpa only [edp079TangentTestNormSq, pow_two, mul_assoc] using
      (edp079_tangent_slope_coercive_regular hL ε c P ux uxx
        (edp079TangentGalerkinTest basis q) hux huxx hc hP hp hsmall).2
  have hhi : ∀ q, K q q ≤ (ε + c * (2 * W ^ 2 + 8 * P ^ 2)) *
      edp079TangentTestNormSq (edp079TangentGalerkinTest basis q) := by
    intro q
    rw [hKform]
    simpa only [pow_two, mul_assoc] using
      edp079_tangent_regular_upper hL ε c P W ux uxx hux huxx hε hc hP hW hp hw
        (edp079TangentGalerkinTest basis q)
  exact edp079_tangent_galerkin_represented_decay hL basis trajectory M K D G
    _ _ ρ γ ν κ T hα hρ hγ hν hd hκ hT hMform hDform hGform hsym hlo hhi
    hsystem t ht

#print axioms edp079_tangent_galerkin_exact_hessian_decay
#print axioms edp079_tangent_galerkin_represented_decay
#print axioms edp079_tangent_galerkin_transport_self_zero
#print axioms edp079_tangent_regular_upper

end EDP079

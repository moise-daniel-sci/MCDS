module

public import MCDS.EDP079KelvinVoigtEulerP9

@[expose] public section

open MeasureTheory Set
open scoped Topology NNReal

namespace EDP079

local instance {L : ℝ} (hL : 0 < L) :
    CompleteSpace (edp079H02CurvatureCompletion hL) :=
  edp079H02_curvatureCompletion_complete hL

/-- The forced Kelvin--Voigt trajectory obtained by the variation-of-constants
formula. The identity extension at negative times is only a technical choice;
the semigroup evolution is asserted on nonnegative times. -/
noncomputable def edp079KelvinVoigtDuhamel
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (p : EDP079ScaledPhysicalPhase hL) (F : ℝ → EDP079ScaledPhysicalPhase hL)
    (t : ℝ) : EDP079ScaledPhysicalPhase hL :=
  edp079KelvinVoigtEulerLimit hL hk hd he t p +
    ∫ s in (0 : ℝ)..t, edp079KelvinVoigtEulerLimit hL hk hd he (t - s) (F s)

theorem edp079_kelvin_voigt_duhamel_initial
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (p : EDP079ScaledPhysicalPhase hL) (F : ℝ → EDP079ScaledPhysicalPhase hL) :
    edp079KelvinVoigtDuhamel hL hk hd he p F 0 = p := by
  simp [edp079KelvinVoigtDuhamel, edp079KelvinVoigtEulerLimit]

/-- The forced trajectory at nonnegative time depends only on the source
on the preceding interval; no regularity of either source is required. -/
theorem edp079_kelvin_voigt_duhamel_causal
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (p : EDP079ScaledPhysicalPhase hL) (F G : ℝ → EDP079ScaledPhysicalPhase hL)
    {t : ℝ} (ht : 0 ≤ t) (hFG : Set.EqOn F G (Set.Icc 0 t)) :
    edp079KelvinVoigtDuhamel hL hk hd he p F t =
      edp079KelvinVoigtDuhamel hL hk hd he p G t := by
  unfold edp079KelvinVoigtDuhamel
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  change edp079KelvinVoigtEulerLimit hL hk hd he (t - s) (F s) =
    edp079KelvinVoigtEulerLimit hL hk hd he (t - s) (G s)
  rw [hFG (by simpa [uIcc_of_le ht] using hs)]

/-- Continuous phase-valued forcing produces a continuous Duhamel
trajectory for every finite-energy initial phase. -/
theorem edp079_kelvin_voigt_duhamel_continuous
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (p : EDP079ScaledPhysicalPhase hL) (F : ℝ → EDP079ScaledPhysicalPhase hL)
    (hF : Continuous F) :
    Continuous (edp079KelvinVoigtDuhamel hL hk hd he p F) := by
  let G : ℝ → ℝ → EDP079ScaledPhysicalPhase hL := fun t r =>
    edp079KelvinVoigtEulerLimit hL hk hd he (t - t * r) (F (t * r))
  have hG : Continuous G.uncurry := by
    change Continuous (fun z : ℝ × ℝ =>
      edp079KelvinVoigtEulerLimit hL hk hd he (z.1 - z.1 * z.2) (F (z.1 * z.2)))
    exact (edp079_kelvin_voigt_euler_limit_joint_continuous hL hk hd he).comp
      ((continuous_fst.sub (continuous_fst.mul continuous_snd)).prodMk
        (hF.comp (continuous_fst.mul continuous_snd)))
  let : SecondCountableTopologyEither ℝ (EDP079ScaledPhysicalPhase hL) :=
    secondCountableTopologyEither_of_left ℝ _
  have hI : Continuous (fun t => ∫ r in Set.Icc (0 : ℝ) 1, G t r) :=
    continuous_parametric_integral_of_continuous hG isCompact_Icc
  have heq (t : ℝ) :
      t • (∫ r in Set.Icc (0 : ℝ) 1, G t r) =
        ∫ s in (0 : ℝ)..t, edp079KelvinVoigtEulerLimit hL hk hd he (t - s) (F s) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    simpa only [G, mul_zero, mul_one] using
      (intervalIntegral.smul_integral_comp_mul_left
        (fun s => edp079KelvinVoigtEulerLimit hL hk hd he (t - s) (F s))
        (a := 0) (b := 1) t)
  have h := (edp079_kelvin_voigt_euler_limit_continuous hL hk hd he p).add
    (continuous_id.smul hI)
  convert h using 1
  funext t
  change edp079KelvinVoigtEulerLimit hL hk hd he t p +
      (∫ s in (0 : ℝ)..t, edp079KelvinVoigtEulerLimit hL hk hd he (t - s) (F s)) =
    edp079KelvinVoigtEulerLimit hL hk hd he t p +
      t • (∫ r in Set.Icc (0 : ℝ) 1, G t r)
  rw [heq]

/-- The forced trajectory is bounded by the initial norm plus the
accumulated norm of the prescribed source. -/
theorem edp079_kelvin_voigt_duhamel_norm_le
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (p : EDP079ScaledPhysicalPhase hL) (F : ℝ → EDP079ScaledPhysicalPhase hL)
    (hF : Continuous F) {t : ℝ} (ht : 0 ≤ t) :
    ‖edp079KelvinVoigtDuhamel hL hk hd he p F t‖ ≤
      ‖p‖ + ∫ s in (0 : ℝ)..t, ‖F s‖ := by
  have hnorm (s : ℝ) (x : EDP079ScaledPhysicalPhase hL) :
      ‖edp079KelvinVoigtEulerLimit hL hk hd he s x‖ ≤ ‖x‖ := by
    have h := edp079_kelvin_voigt_euler_limit_nonexpansive hL hk hd he s x 0
    have hz : edp079KelvinVoigtEulerLimit hL hk hd he s 0 = 0 :=
      (edp079KelvinVoigtEulerLimitLinear hL hk hd he s).map_zero
    simpa only [hz, sub_zero] using h
  have hG : Continuous (fun s =>
      edp079KelvinVoigtEulerLimit hL hk hd he (t - s) (F s)) :=
    (edp079_kelvin_voigt_euler_limit_joint_continuous hL hk hd he).comp
      ((continuous_const.sub continuous_id).prodMk hF)
  have hint : (∫ s in (0 : ℝ)..t,
        ‖edp079KelvinVoigtEulerLimit hL hk hd he (t - s) (F s)‖) ≤
      ∫ s in (0 : ℝ)..t, ‖F s‖ :=
    intervalIntegral.integral_mono_on ht (hG.norm.intervalIntegrable _ _)
      (hF.norm.intervalIntegrable _ _) (fun s _ => hnorm (t - s) (F s))
  calc
    ‖edp079KelvinVoigtDuhamel hL hk hd he p F t‖ ≤
        ‖edp079KelvinVoigtEulerLimit hL hk hd he t p‖ +
          ‖∫ s in (0 : ℝ)..t,
            edp079KelvinVoigtEulerLimit hL hk hd he (t - s) (F s)‖ := by
      exact norm_add_le _ _
    _ ≤ ‖p‖ + ∫ s in (0 : ℝ)..t, ‖F s‖ := by
      exact add_le_add (hnorm t p)
        ((intervalIntegral.norm_integral_le_integral_norm ht).trans hint)

/-- Dependence on the initial phase and prescribed forcing is linear. -/
theorem edp079_kelvin_voigt_duhamel_sub
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (p q : EDP079ScaledPhysicalPhase hL)
    (F G : ℝ → EDP079ScaledPhysicalPhase hL)
    (hF : Continuous F) (hG : Continuous G) (t : ℝ) :
    edp079KelvinVoigtDuhamel hL hk hd he p F t -
        edp079KelvinVoigtDuhamel hL hk hd he q G t =
      edp079KelvinVoigtDuhamel hL hk hd he (p - q) (fun s => F s - G s) t := by
  have hcont (H : ℝ → EDP079ScaledPhysicalPhase hL) (hH : Continuous H) :
      Continuous (fun s => edp079KelvinVoigtEulerLimit hL hk hd he (t - s) (H s)) :=
    (edp079_kelvin_voigt_euler_limit_joint_continuous hL hk hd he).comp
      ((continuous_const.sub continuous_id).prodMk hH)
  have hFint : IntervalIntegrable
      (fun s => edp079KelvinVoigtEulerLimit hL hk hd he (t - s) (F s)) volume 0 t :=
    (hcont F hF).intervalIntegrable 0 t
  have hGint : IntervalIntegrable
      (fun s => edp079KelvinVoigtEulerLimit hL hk hd he (t - s) (G s)) volume 0 t :=
    (hcont G hG).intervalIntegrable 0 t
  unfold edp079KelvinVoigtDuhamel
  have hp : edp079KelvinVoigtEulerLimit hL hk hd he t (p - q) =
      edp079KelvinVoigtEulerLimit hL hk hd he t p -
        edp079KelvinVoigtEulerLimit hL hk hd he t q :=
    (edp079KelvinVoigtEulerLimitLinear hL hk hd he t).map_sub p q
  rw [hp]
  have heq : (fun s => edp079KelvinVoigtEulerLimit hL hk hd he (t - s) (F s - G s)) =
      (fun s => edp079KelvinVoigtEulerLimit hL hk hd he (t - s) (F s) -
        edp079KelvinVoigtEulerLimit hL hk hd he (t - s) (G s)) := by
    funext s
    exact (edp079KelvinVoigtEulerLimitLinear hL hk hd he (t - s)).map_sub _ _
  rw [heq, intervalIntegral.integral_sub hFint hGint]
  abel

/-- Quantitative stability with respect to the prescribed forcing. -/
theorem edp079_kelvin_voigt_duhamel_difference_bound
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (p q : EDP079ScaledPhysicalPhase hL)
    (F G : ℝ → EDP079ScaledPhysicalPhase hL)
    (hF : Continuous F) (hG : Continuous G) {t : ℝ} (ht : 0 ≤ t) :
    ‖edp079KelvinVoigtDuhamel hL hk hd he p F t -
        edp079KelvinVoigtDuhamel hL hk hd he q G t‖ ≤
      ‖p - q‖ + ∫ s in (0 : ℝ)..t, ‖F s - G s‖ := by
  rw [edp079_kelvin_voigt_duhamel_sub hL hk hd he p q F G hF hG t]
  exact edp079_kelvin_voigt_duhamel_norm_le hL hk hd he (p - q)
    (fun s => F s - G s) (hF.sub hG) ht

/-- Restarting a forced trajectory at a nonnegative time preserves the
variation-of-constants formula, with the source shifted by that time. -/
theorem edp079_kelvin_voigt_duhamel_restart
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (p : EDP079ScaledPhysicalPhase hL) (F : ℝ → EDP079ScaledPhysicalPhase hL)
    (hF : Continuous F) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    edp079KelvinVoigtDuhamel hL hk hd he p F (t + u) =
      edp079KelvinVoigtDuhamel hL hk hd he
        (edp079KelvinVoigtDuhamel hL hk hd he p F t)
        (fun s => F (t + s)) u := by
  let G : ℝ → EDP079ScaledPhysicalPhase hL := fun s =>
    edp079KelvinVoigtEulerLimit hL hk hd he (t + u - s) (F s)
  let H : ℝ → EDP079ScaledPhysicalPhase hL := fun s =>
    edp079KelvinVoigtEulerLimit hL hk hd he (t - s) (F s)
  have hG : Continuous G :=
    (edp079_kelvin_voigt_euler_limit_joint_continuous hL hk hd he).comp
      ((continuous_const.sub continuous_id).prodMk hF)
  have hH : Continuous H :=
    (edp079_kelvin_voigt_euler_limit_joint_continuous hL hk hd he).comp
      ((continuous_const.sub continuous_id).prodMk hF)
  have hfirst : (∫ s in (0 : ℝ)..t, G s) =
      edp079KelvinVoigtEulerLimit hL hk hd he u (∫ s in (0 : ℝ)..t, H s) := by
    calc
      _ = ∫ s in (0 : ℝ)..t,
          edp079KelvinVoigtSemigroupOperator hL hk hd he u (H s) := by
        apply intervalIntegral.integral_congr
        intro s hs
        have hs' : s ∈ Set.Icc (0 : ℝ) t := by simpa [uIcc_of_le ht] using hs
        change edp079KelvinVoigtEulerLimit hL hk hd he (t + u - s) (F s) =
          edp079KelvinVoigtEulerLimit hL hk hd he u
            (edp079KelvinVoigtEulerLimit hL hk hd he (t - s) (F s))
        rw [← edp079_kelvin_voigt_euler_limit_semigroup hL hk hd he hu
          (sub_nonneg.mpr hs'.2)]
        congr 1
        ring
      _ = _ := (edp079KelvinVoigtSemigroupOperator hL hk hd he u).intervalIntegral_comp_comm
        (hH.intervalIntegrable _ _)
  have hsecond : (∫ s in t..t + u, G s) =
      ∫ s in (0 : ℝ)..u, edp079KelvinVoigtEulerLimit hL hk hd he (u - s) (F (t + s)) := by
    have hshift := (intervalIntegral.integral_comp_add_right (f := G) (a := 0) (b := u) t)
    rw [zero_add, add_comm u t] at hshift
    rw [← hshift]
    apply intervalIntegral.integral_congr
    intro s _
    change edp079KelvinVoigtEulerLimit hL hk hd he (t + u - (s + t)) (F (s + t)) = _
    have htime : t + u - (s + t) = u - s := by ring
    rw [htime, add_comm s t]
  have hG₁ : IntervalIntegrable G volume 0 t := hG.intervalIntegrable _ _
  have hG₂ : IntervalIntegrable G volume t (t + u) := hG.intervalIntegrable _ _
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hG₁ hG₂
  have hp := edp079_kelvin_voigt_euler_limit_semigroup hL hk hd he hu ht p
  have hadd := (edp079KelvinVoigtSemigroupOperator hL hk hd he u).map_add
    (edp079KelvinVoigtEulerLimit hL hk hd he t p) (∫ s in (0 : ℝ)..t, H s)
  change edp079KelvinVoigtEulerLimit hL hk hd he u
    (edp079KelvinVoigtEulerLimit hL hk hd he t p + ∫ s in (0 : ℝ)..t, H s) =
    edp079KelvinVoigtEulerLimit hL hk hd he u
      (edp079KelvinVoigtEulerLimit hL hk hd he t p) +
    edp079KelvinVoigtEulerLimit hL hk hd he u (∫ s in (0 : ℝ)..t, H s) at hadd
  unfold edp079KelvinVoigtDuhamel
  change edp079KelvinVoigtEulerLimit hL hk hd he (t + u) p + (∫ s in (0 : ℝ)..t + u, G s) =
    edp079KelvinVoigtEulerLimit hL hk hd he u
      (edp079KelvinVoigtEulerLimit hL hk hd he t p + ∫ s in (0 : ℝ)..t, H s) + _
  rw [← hsplit, hfirst, hsecond, hadd]
  rw [add_comm t u, hp]
  abel

/-- Continuous dependence of mild trajectories on their initial phases,
under an explicit Lipschitz bound for the difference of their forces. -/
theorem edp079_kelvin_voigt_mild_stability_of_force_lipschitz
    {L : ℝ} (hL : 0 < L) {k d e K : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e) (hK : 0 ≤ K)
    (p q : EDP079ScaledPhysicalPhase hL)
    (X Y F G : ℝ → EDP079ScaledPhysicalPhase hL)
    (hXc : Continuous X) (hYc : Continuous Y) (hFc : Continuous F) (hGc : Continuous G)
    {T : ℝ}
    (hX : ∀ s ∈ Set.Icc 0 T, X s = edp079KelvinVoigtDuhamel hL hk hd he p F s)
    (hY : ∀ s ∈ Set.Icc 0 T, Y s = edp079KelvinVoigtDuhamel hL hk hd he q G s)
    (hLip : ∀ s ∈ Set.Icc 0 T, ‖F s - G s‖ ≤ K * ‖X s - Y s‖) :
    ∀ s ∈ Set.Icc 0 T, ‖X s - Y s‖ ≤ ‖p - q‖ * Real.exp (K * s) := by
  let D : ℝ → ℝ := fun s => ‖X s - Y s‖
  let W : ℝ → ℝ := fun s => ‖p - q‖ + K * ∫ r in (0 : ℝ)..s, D r
  have hDc : Continuous D := (hXc.sub hYc).norm
  have hderiv (s : ℝ) : HasDerivAt W (K * D s) s := by
    have hJ : HasDerivAt (fun s => ∫ r in (0 : ℝ)..s, D r) (D s) s :=
      intervalIntegral.integral_hasDerivAt_right (hDc.intervalIntegrable _ _)
        hDc.aestronglyMeasurable.stronglyMeasurableAtFilter hDc.continuousAt
    simpa [W] using (hJ.const_mul K).const_add ‖p - q‖
  have hbound (s : ℝ) (hs : s ∈ Set.Icc 0 T) : D s ≤ W s := by
    have hdiff := edp079_kelvin_voigt_duhamel_difference_bound hL hk hd he
      p q F G hFc hGc hs.1
    rw [← hX s hs, ← hY s hs] at hdiff
    have hmono : (∫ r in (0 : ℝ)..s, ‖F r - G r‖) ≤
        ∫ r in (0 : ℝ)..s, K * D r :=
      intervalIntegral.integral_mono_on hs.1 ((hFc.sub hGc).norm.intervalIntegrable _ _)
        ((continuous_const.mul hDc).intervalIntegrable _ _)
        (fun r hr => hLip r ⟨hr.1, le_trans hr.2 hs.2⟩)
    rw [intervalIntegral.integral_const_mul] at hmono
    change ‖X s - Y s‖ ≤ ‖p - q‖ + K * ∫ r in (0 : ℝ)..s, D r
    linarith
  intro s hs
  have hg := le_gronwallBound_of_liminf_deriv_right_le
    (f := W) (f' := fun r => K * D r) (δ := ‖p - q‖) (K := K)
    (ε := 0) (a := 0) (b := T)
    (fun r _ => (hderiv r).continuousAt.continuousWithinAt)
    (fun r _ a ha => (hderiv r).hasDerivWithinAt.liminf_right_slope_le ha)
    (by simp [W]) (fun r hr => by
      simpa using mul_le_mul_of_nonneg_left (hbound r ⟨hr.1, hr.2.le⟩) hK) s hs
  exact (hbound s hs).trans (by simpa [gronwallBound_ε0] using hg)

/-- Uniqueness of continuous mild trajectories with a common initial phase,
provided their phase-valued nonlinear forces are Lipschitz along those
trajectories. This theorem does not assert existence of such forces or
trajectories. -/
theorem edp079_kelvin_voigt_mild_unique_of_force_lipschitz
    {L : ℝ} (hL : 0 < L) {k d e K : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e) (hK : 0 ≤ K)
    (p : EDP079ScaledPhysicalPhase hL)
    (X Y F G : ℝ → EDP079ScaledPhysicalPhase hL)
    (hXc : Continuous X) (hYc : Continuous Y) (hFc : Continuous F) (hGc : Continuous G)
    {T : ℝ}
    (hX : ∀ s ∈ Set.Icc 0 T, X s = edp079KelvinVoigtDuhamel hL hk hd he p F s)
    (hY : ∀ s ∈ Set.Icc 0 T, Y s = edp079KelvinVoigtDuhamel hL hk hd he p G s)
    (hLip : ∀ s ∈ Set.Icc 0 T, ‖F s - G s‖ ≤ K * ‖X s - Y s‖) :
    Set.EqOn X Y (Set.Icc 0 T) := by
  intro s hs
  have h := edp079_kelvin_voigt_mild_stability_of_force_lipschitz
    hL hk hd he hK p p X Y F G hXc hYc hFc hGc hX hY hLip s hs
  have hzero : ‖X s - Y s‖ ≤ 0 := by simpa using h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hzero)

/-- Retraction of the real line onto a nonempty forward time interval. -/
def edp079ForwardTimeClamp {T : ℝ} (hT : 0 ≤ T) (s : ℝ) : Set.Icc (0 : ℝ) T :=
  ⟨max 0 (min s T), le_max_left _ _, max_le hT (min_le_right _ _)⟩

theorem edp079_forward_time_clamp_continuous {T : ℝ} (hT : 0 ≤ T) :
    Continuous (edp079ForwardTimeClamp hT) :=
  (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _

theorem edp079_forward_time_clamp_of_mem {T : ℝ} (hT : 0 ≤ T)
    (s : Set.Icc (0 : ℝ) T) : edp079ForwardTimeClamp hT s = s := by
  apply Subtype.ext
  simp [edp079ForwardTimeClamp, max_eq_right s.property.1, min_eq_left s.property.2]

/-- Local mild existence and uniqueness for a Lipschitz phase-valued
perturbation and a prescribed continuous source, on intervals satisfying
the contraction condition `K * T < 1`. The clamp merely extends a
continuous trajectory outside the integration interval. No assertion is
made here that the cubic induration force is phase-valued or Lipschitz. -/
theorem edp079_kelvin_voigt_mild_lipschitz_local_exists_unique
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (p : EDP079ScaledPhysicalPhase hL)
    (f : ℝ → EDP079ScaledPhysicalPhase hL) (hf : Continuous f)
    (N : EDP079ScaledPhysicalPhase hL → EDP079ScaledPhysicalPhase hL)
    (K : ℝ≥0) (hN : LipschitzWith K N)
    {T : ℝ} (hT : 0 ≤ T) (hsmall : (K : ℝ) * T < 1) :
    ∃! X : C(Set.Icc (0 : ℝ) T, EDP079ScaledPhysicalPhase hL),
      ∀ t : Set.Icc (0 : ℝ) T,
        X t = edp079KelvinVoigtDuhamel hL hk hd he p
          (fun s => f s + N (X (edp079ForwardTimeClamp hT s))) t := by
  let Z := C(Set.Icc (0 : ℝ) T, EDP079ScaledPhysicalPhase hL)
  let source : Z → ℝ → EDP079ScaledPhysicalPhase hL := fun X s =>
    f s + N (X (edp079ForwardTimeClamp hT s))
  have hsource (X : Z) : Continuous (source X) :=
    hf.add (hN.continuous.comp (X.continuous.comp (edp079_forward_time_clamp_continuous hT)))
  let Φ : Z → Z := fun X =>
    ⟨fun t => edp079KelvinVoigtDuhamel hL hk hd he p (source X) t,
      (edp079_kelvin_voigt_duhamel_continuous hL hk hd he p (source X)
        (hsource X)).comp continuous_subtype_val⟩
  let q : ℝ≥0 := K * ⟨T, hT⟩
  have hq : q < 1 := by
    change (K : ℝ) * T < 1
    exact hsmall
  have hlip : LipschitzWith q Φ := by
    apply LipschitzWith.of_dist_le_mul
    intro X Y
    apply (ContinuousMap.dist_le (by positivity)).2
    intro t
    have hbound (s : ℝ) : ‖source X s - source Y s‖ ≤ (K : ℝ) * dist X Y := by
      have hNbound := hN.dist_le_mul (X (edp079ForwardTimeClamp hT s))
        (Y (edp079ForwardTimeClamp hT s))
      simp only [dist_eq_norm] at hNbound
      have hXY := ContinuousMap.dist_apply_le_dist (f := X) (g := Y)
        (edp079ForwardTimeClamp hT s)
      rw [dist_eq_norm] at hXY
      have hm := mul_le_mul_of_nonneg_left hXY K.coe_nonneg
      change ‖(f s + N (X (edp079ForwardTimeClamp hT s))) -
        (f s + N (Y (edp079ForwardTimeClamp hT s)))‖ ≤ _
      simpa only [add_sub_add_left_eq_sub] using hNbound.trans hm
    have hdiff := edp079_kelvin_voigt_duhamel_difference_bound hL hk hd he
      p p (source X) (source Y) (hsource X) (hsource Y) t.property.1
    have hmono : (∫ s in (0 : ℝ)..(t : ℝ), ‖source X s - source Y s‖) ≤
        ∫ _s in (0 : ℝ)..(t : ℝ), (K : ℝ) * dist X Y :=
      intervalIntegral.integral_mono_on t.property.1
        (((hsource X).sub (hsource Y)).norm.intervalIntegrable _ _)
        (intervalIntegrable_const) (fun s _ => hbound s)
    have htbound : ((K : ℝ) * dist X Y) * (t : ℝ) ≤
        ((K : ℝ) * T) * dist X Y := by
      have h := mul_le_mul_of_nonneg_left t.property.2
        (mul_nonneg K.coe_nonneg (dist_nonneg : 0 ≤ dist X Y))
      nlinarith [h]
    change dist (edp079KelvinVoigtDuhamel hL hk hd he p (source X) t)
      (edp079KelvinVoigtDuhamel hL hk hd he p (source Y) t) ≤ _
    rw [dist_eq_norm]
    simp only [sub_self, norm_zero, zero_add] at hdiff
    have hmono' : (∫ s in (0 : ℝ)..(t : ℝ), ‖source X s - source Y s‖) ≤
        ((K : ℝ) * T) * dist X Y := by
      calc
        _ ≤ ∫ _s in (0 : ℝ)..(t : ℝ), (K : ℝ) * dist X Y := hmono
        _ = ((K : ℝ) * dist X Y) * (t : ℝ) := by simp; ring
        _ ≤ _ := htbound
    apply hdiff.trans
    change (∫ s in (0 : ℝ)..(t : ℝ), ‖source X s - source Y s‖) ≤
      ((K : ℝ) * T) * dist X Y
    exact hmono'
  have hcontract : ContractingWith q Φ := ⟨hq, hlip⟩
  refine ⟨hcontract.fixedPoint Φ, ?_, ?_⟩
  · intro t
    have h := congrArg (fun Z : Z => Z t) hcontract.fixedPoint_isFixedPt
    exact h.symm
  · intro X hX
    apply hcontract.fixedPoint_unique
    apply ContinuousMap.ext
    intro t
    exact (hX t).symm

/-- Every globally Lipschitz phase perturbation admits a unique mild
solution on a strictly positive interval, with an explicit length. -/
theorem edp079_kelvin_voigt_mild_lipschitz_positive_time
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (p : EDP079ScaledPhysicalPhase hL)
    (f : ℝ → EDP079ScaledPhysicalPhase hL) (hf : Continuous f)
    (N : EDP079ScaledPhysicalPhase hL → EDP079ScaledPhysicalPhase hL)
    (K : ℝ≥0) (hN : LipschitzWith K N) :
    ∃ (T : ℝ) (hT : 0 ≤ T), 0 < T ∧
      ∃! X : C(Set.Icc (0 : ℝ) T, EDP079ScaledPhysicalPhase hL),
        ∀ t : Set.Icc (0 : ℝ) T,
          X t = edp079KelvinVoigtDuhamel hL hk hd he p
            (fun s => f s + N (X (edp079ForwardTimeClamp hT s))) t := by
  have hdenom : 0 < (K : ℝ) + 1 := by positivity
  let T : ℝ := ((K : ℝ) + 1)⁻¹
  have hTpos : 0 < T := inv_pos.mpr hdenom
  have hsmall : (K : ℝ) * T < 1 := by
    change (K : ℝ) * ((K : ℝ) + 1)⁻¹ < 1
    rw [← div_eq_mul_inv]
    exact (div_lt_one hdenom).2 (by linarith)
  exact ⟨T, hTpos.le, hTpos,
    edp079_kelvin_voigt_mild_lipschitz_local_exists_unique hL hk hd he
      p f hf N K hN hTpos.le hsmall⟩

/-- The local fixed point has a continuous extension to the real line that
still satisfies the untruncated mild equation on the forward interval. -/
theorem edp079_kelvin_voigt_mild_lipschitz_local_extended
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (p : EDP079ScaledPhysicalPhase hL)
    (f : ℝ → EDP079ScaledPhysicalPhase hL) (hf : Continuous f)
    (N : EDP079ScaledPhysicalPhase hL → EDP079ScaledPhysicalPhase hL)
    (K : ℝ≥0) (hN : LipschitzWith K N)
    {T : ℝ} (hT : 0 ≤ T) (hsmall : (K : ℝ) * T < 1) :
    ∃ X : ℝ → EDP079ScaledPhysicalPhase hL, Continuous X ∧
      ∀ t ∈ Set.Icc 0 T,
        X t = edp079KelvinVoigtDuhamel hL hk hd he p (fun s => f s + N (X s)) t := by
  obtain ⟨X, hX, _⟩ := edp079_kelvin_voigt_mild_lipschitz_local_exists_unique
    hL hk hd he p f hf N K hN hT hsmall
  let Y : ℝ → EDP079ScaledPhysicalPhase hL := fun s => X (edp079ForwardTimeClamp hT s)
  refine ⟨Y, X.continuous.comp (edp079_forward_time_clamp_continuous hT), ?_⟩
  intro t ht
  have hclamp : edp079ForwardTimeClamp hT t = ⟨t, ht⟩ :=
    edp079_forward_time_clamp_of_mem hT ⟨t, ht⟩
  simpa only [Y, hclamp] using hX ⟨t, ht⟩

/-- Two continuous mild trajectories with matching initial state glue at
the junction. The second trajectory uses the time-shifted external source.
Only continuity of the phase perturbation is needed for this identity. -/
theorem edp079_kelvin_voigt_mild_glue
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (p : EDP079ScaledPhysicalPhase hL)
    (f : ℝ → EDP079ScaledPhysicalPhase hL) (hf : Continuous f)
    (N : EDP079ScaledPhysicalPhase hL → EDP079ScaledPhysicalPhase hL)
    (hN : Continuous N) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (X Y : ℝ → EDP079ScaledPhysicalPhase hL) (hXc : Continuous X) (hYc : Continuous Y)
    (hX : ∀ t ∈ Set.Icc 0 a,
      X t = edp079KelvinVoigtDuhamel hL hk hd he p (fun s => f s + N (X s)) t)
    (hY : ∀ t ∈ Set.Icc 0 b,
      Y t = edp079KelvinVoigtDuhamel hL hk hd he (X a)
        (fun s => f (a + s) + N (Y s)) t) :
    ∃ Z : ℝ → EDP079ScaledPhysicalPhase hL, Continuous Z ∧
      ∀ t ∈ Set.Icc 0 (a + b),
        Z t = edp079KelvinVoigtDuhamel hL hk hd he p (fun s => f s + N (Z s)) t := by
  classical
  have hstart : X a = Y 0 := by
    simpa [edp079_kelvin_voigt_duhamel_initial] using (hY 0 ⟨le_rfl, hb⟩).symm
  let Z : ℝ → EDP079ScaledPhysicalPhase hL := fun t => if t ≤ a then X t else Y (t - a)
  have hZc : Continuous Z := by
    apply hXc.if_le (hYc.comp (continuous_id.sub continuous_const))
      continuous_id continuous_const
    intro t ht
    change t = a at ht
    subst t
    simpa using hstart
  have hleft (t : ℝ) (ht : t ≤ a) : Z t = X t := by simp [Z, ht]
  have hright (r : ℝ) (hr : 0 ≤ r) : Z (a + r) = Y r := by
    by_cases hz : r = 0
    · subst r
      simpa [Z] using hstart
    · have hp : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
      simp [Z, show ¬a + r ≤ a by linarith, add_sub_cancel_left]
  let F : ℝ → EDP079ScaledPhysicalPhase hL := fun s => f s + N (Z s)
  have hFc : Continuous F := hf.add (hN.comp hZc)
  have hfirst : X a = edp079KelvinVoigtDuhamel hL hk hd he p F a := by
    calc
      X a = edp079KelvinVoigtDuhamel hL hk hd he p (fun s => f s + N (X s)) a :=
        hX a ⟨ha, le_rfl⟩
      _ = edp079KelvinVoigtDuhamel hL hk hd he p F a := by
        apply edp079_kelvin_voigt_duhamel_causal hL hk hd he p _ _ ha
        intro s hs
        simp only [F, hleft s hs.2]
  refine ⟨Z, hZc, ?_⟩
  intro t ht
  by_cases hta : t ≤ a
  · rw [hleft t hta, hX t ⟨ht.1, hta⟩]
    apply edp079_kelvin_voigt_duhamel_causal hL hk hd he p _ _ ht.1
    intro s hs
    simp only [hleft s (hs.2.trans hta)]
  · have hat : a ≤ t := le_of_lt (lt_of_not_ge hta)
    have htime : 0 ≤ t - a := sub_nonneg.mpr hat
    have htimeb : t - a ≤ b := by linarith [ht.2]
    calc
      Z t = Y (t - a) := by
        simpa using hright (t - a) htime
      _ = edp079KelvinVoigtDuhamel hL hk hd he (X a)
          (fun s => f (a + s) + N (Y s)) (t - a) :=
        hY (t - a) ⟨htime, htimeb⟩
      _ = edp079KelvinVoigtDuhamel hL hk hd he (X a)
          (fun s => F (a + s)) (t - a) := by
        apply edp079_kelvin_voigt_duhamel_causal hL hk hd he _ _ _ htime
        intro s hs
        simp only [F, hright s hs.1]
      _ = edp079KelvinVoigtDuhamel hL hk hd he p F t := by
        rw [hfirst, ← edp079_kelvin_voigt_duhamel_restart hL hk hd he p F hFc ha htime]
        congr 1
        ring

/-- A globally Lipschitz phase perturbation and a continuous external source
admit a unique mild trajectory on every finite forward interval. This is
proved by gluing intervals of one fixed positive length; the extension
outside the interval is not asserted to solve the equation. -/
theorem edp079_kelvin_voigt_mild_lipschitz_finite_time
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (p : EDP079ScaledPhysicalPhase hL)
    (f : ℝ → EDP079ScaledPhysicalPhase hL) (hf : Continuous f)
    (N : EDP079ScaledPhysicalPhase hL → EDP079ScaledPhysicalPhase hL)
    (K : ℝ≥0) (hN : LipschitzWith K N) {T : ℝ} :
    ∃ X : ℝ → EDP079ScaledPhysicalPhase hL, Continuous X ∧
      (∀ t ∈ Set.Icc 0 T,
        X t = edp079KelvinVoigtDuhamel hL hk hd he p (fun s => f s + N (X s)) t) ∧
      ∀ Y : ℝ → EDP079ScaledPhysicalPhase hL, Continuous Y →
        (∀ t ∈ Set.Icc 0 T,
          Y t = edp079KelvinVoigtDuhamel hL hk hd he p (fun s => f s + N (Y s)) t) →
        Set.EqOn X Y (Set.Icc 0 T) := by
  have hdenom : 0 < (K : ℝ) + 1 := by positivity
  let δ : ℝ := ((K : ℝ) + 1)⁻¹
  have hδ : 0 < δ := inv_pos.mpr hdenom
  have hsmall : (K : ℝ) * δ < 1 := by
    change (K : ℝ) * ((K : ℝ) + 1)⁻¹ < 1
    rw [← div_eq_mul_inv]
    exact (div_lt_one hdenom).2 (by linarith)
  have hexist (n : ℕ) :
      ∃ X : ℝ → EDP079ScaledPhysicalPhase hL, Continuous X ∧
        ∀ t ∈ Set.Icc 0 ((n : ℝ) * δ),
          X t = edp079KelvinVoigtDuhamel hL hk hd he p (fun s => f s + N (X s)) t := by
    induction n with
    | zero =>
      refine ⟨fun _ => p, continuous_const, ?_⟩
      intro t ht
      have htle : t ≤ 0 := by simpa using ht.2
      have ht0 : t = 0 := le_antisymm htle ht.1
      subst t
      simp [edp079_kelvin_voigt_duhamel_initial]
    | succ n ih =>
      obtain ⟨X, hXc, hX⟩ := ih
      let a : ℝ := (n : ℝ) * δ
      have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg n) hδ.le
      have hfshift : Continuous (fun t => f (a + t)) :=
        hf.comp (continuous_const.add continuous_id)
      obtain ⟨Y, hYc, hY⟩ := edp079_kelvin_voigt_mild_lipschitz_local_extended
        hL hk hd he (X a) (fun t => f (a + t)) hfshift N K hN hδ.le hsmall
      obtain ⟨Z, hZc, hZ⟩ := edp079_kelvin_voigt_mild_glue
        hL hk hd he p f hf N hN.continuous ha hδ.le X Y hXc hYc hX hY
      refine ⟨Z, hZc, ?_⟩
      simpa only [Nat.cast_succ, add_mul, one_mul] using hZ
  obtain ⟨n, hn⟩ := exists_nat_gt (T / δ)
  have hcover : T ≤ (n : ℝ) * δ := by
    have h := (div_lt_iff₀ hδ).mp hn
    linarith
  obtain ⟨X, hXc, hX⟩ := hexist n
  have hXT : ∀ t ∈ Set.Icc 0 T,
      X t = edp079KelvinVoigtDuhamel hL hk hd he p (fun s => f s + N (X s)) t :=
    fun t ht => hX t ⟨ht.1, ht.2.trans hcover⟩
  refine ⟨X, hXc, hXT, ?_⟩
  intro Y hYc hY
  apply edp079_kelvin_voigt_mild_unique_of_force_lipschitz hL hk hd he
    K.coe_nonneg p X Y (fun s => f s + N (X s)) (fun s => f s + N (Y s))
    hXc hYc (hf.add (hN.continuous.comp hXc))
    (hf.add (hN.continuous.comp hYc)) hXT hY
  intro s _
  have h := hN.dist_le_mul (X s) (Y s)
  simpa only [add_sub_add_left_eq_sub, dist_eq_norm] using h

/-- Global forward mild well-posedness for a globally Lipschitz perturbation
of the Kelvin--Voigt phase semigroup. The value at negative times is a
continuous technical extension and has no asserted dynamical meaning. -/
theorem edp079_kelvin_voigt_mild_lipschitz_global
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (p : EDP079ScaledPhysicalPhase hL)
    (f : ℝ → EDP079ScaledPhysicalPhase hL) (hf : Continuous f)
    (N : EDP079ScaledPhysicalPhase hL → EDP079ScaledPhysicalPhase hL)
    (K : ℝ≥0) (hN : LipschitzWith K N) :
    ∃ X : ℝ → EDP079ScaledPhysicalPhase hL, Continuous X ∧
      (∀ t ≥ 0,
        X t = edp079KelvinVoigtDuhamel hL hk hd he p (fun s => f s + N (X s)) t) ∧
      ∀ Y : ℝ → EDP079ScaledPhysicalPhase hL, Continuous Y →
        (∀ t ≥ 0,
          Y t = edp079KelvinVoigtDuhamel hL hk hd he p (fun s => f s + N (Y s)) t) →
        Set.EqOn X Y (Set.Ici 0) := by
  classical
  let Q : ∀ T : ℝ, ∃ X : ℝ → EDP079ScaledPhysicalPhase hL, Continuous X ∧
      (∀ t ∈ Set.Icc 0 T,
        X t = edp079KelvinVoigtDuhamel hL hk hd he p (fun s => f s + N (X s)) t) ∧
      ∀ Y : ℝ → EDP079ScaledPhysicalPhase hL, Continuous Y →
        (∀ t ∈ Set.Icc 0 T,
          Y t = edp079KelvinVoigtDuhamel hL hk hd he p (fun s => f s + N (Y s)) t) →
        Set.EqOn X Y (Set.Icc 0 T) :=
    fun _ => edp079_kelvin_voigt_mild_lipschitz_finite_time hL hk hd he p f hf N K hN
  let X : ℝ → ℝ → EDP079ScaledPhysicalPhase hL := fun T => Classical.choose (Q T)
  have hXc (T : ℝ) : Continuous (X T) := (Classical.choose_spec (Q T)).1
  have hX (T : ℝ) (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
      X T s = edp079KelvinVoigtDuhamel hL hk hd he p
        (fun r => f r + N (X T r)) s :=
    (Classical.choose_spec (Q T)).2.1 s hs
  let Z : ℝ → EDP079ScaledPhysicalPhase hL := fun t => X (max 0 t) (max 0 t)
  have hlocal (T s : ℝ) (hs : 0 ≤ s) (hsT : s ≤ T) : Z s = X T s := by
    have hXT : ∀ r ∈ Set.Icc 0 s,
        X T r = edp079KelvinVoigtDuhamel hL hk hd he p
          (fun v => f v + N (X T v)) r :=
      fun r hr => hX T r ⟨hr.1, hr.2.trans hsT⟩
    have heq := (Classical.choose_spec (Q s)).2.2 (X T) (hXc T) hXT ⟨hs, le_rfl⟩
    simpa only [Z, max_eq_right hs] using heq
  have hZc : Continuous Z := by
    apply continuous_iff_continuousAt.mpr
    intro t
    let T := max 0 t + 1
    have hopen : IsOpen {s : ℝ | max 0 s < T} :=
      isOpen_lt (continuous_const.max continuous_id) continuous_const
    have hmem : t ∈ {s : ℝ | max 0 s < T} := by
      change max 0 t < max 0 t + 1
      linarith
    have heq : Z =ᶠ[nhds t] (fun s => X T (max 0 s)) := by
      filter_upwards [hopen.mem_nhds hmem] with s hs
      have h := hlocal T (max 0 s) (le_max_left _ _) hs.le
      simpa only [Z, max_eq_right (le_max_left (0 : ℝ) s)] using h
    exact ((hXc T).comp (continuous_const.max continuous_id)).continuousAt.congr_of_eventuallyEq heq
  have hZ (t : ℝ) (ht : 0 ≤ t) :
      Z t = edp079KelvinVoigtDuhamel hL hk hd he p (fun s => f s + N (Z s)) t := by
    calc
      Z t = X t t := hlocal t t ht le_rfl
      _ = edp079KelvinVoigtDuhamel hL hk hd he p
          (fun s => f s + N (X t s)) t := hX t t ⟨ht, le_rfl⟩
      _ = edp079KelvinVoigtDuhamel hL hk hd he p (fun s => f s + N (Z s)) t := by
        apply edp079_kelvin_voigt_duhamel_causal hL hk hd he p _ _ ht
        intro s hs
        change f s + N (X t s) = f s + N (Z s)
        rw [hlocal t s hs.1 hs.2]
  refine ⟨Z, hZc, hZ, ?_⟩
  intro Y hYc hY t ht
  have hYt : ∀ s ∈ Set.Icc 0 t,
      Y s = edp079KelvinVoigtDuhamel hL hk hd he p (fun r => f r + N (Y r)) s :=
    fun s hs => hY s hs.1
  have heq := (Classical.choose_spec (Q t)).2.2 Y hYc hYt ⟨ht, le_rfl⟩
  exact (hlocal t t ht le_rfl).trans heq

#print axioms edp079KelvinVoigtDuhamel
#print axioms edp079_kelvin_voigt_duhamel_initial
#print axioms edp079_kelvin_voigt_duhamel_causal
#print axioms edp079_kelvin_voigt_duhamel_continuous
#print axioms edp079_kelvin_voigt_duhamel_norm_le
#print axioms edp079_kelvin_voigt_duhamel_sub
#print axioms edp079_kelvin_voigt_duhamel_difference_bound
#print axioms edp079_kelvin_voigt_duhamel_restart
#print axioms edp079_kelvin_voigt_mild_unique_of_force_lipschitz
#print axioms edp079_kelvin_voigt_mild_stability_of_force_lipschitz
#print axioms edp079ForwardTimeClamp
#print axioms edp079_forward_time_clamp_continuous
#print axioms edp079_forward_time_clamp_of_mem
#print axioms edp079_kelvin_voigt_mild_lipschitz_local_exists_unique
#print axioms edp079_kelvin_voigt_mild_lipschitz_positive_time
#print axioms edp079_kelvin_voigt_mild_lipschitz_local_extended
#print axioms edp079_kelvin_voigt_mild_glue
#print axioms edp079_kelvin_voigt_mild_lipschitz_finite_time
#print axioms edp079_kelvin_voigt_mild_lipschitz_global

end EDP079

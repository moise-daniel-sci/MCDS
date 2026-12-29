module

public import MCDS.EDP079KelvinVoigtDuhamelP9

@[expose] public section

open MeasureTheory Set
open scoped Topology NNReal

namespace EDP079

local instance {L : ℝ} (hL : 0 < L) :
    CompleteSpace (edp079H02CurvatureCompletion hL) :=
  edp079H02_curvatureCompletion_complete hL

set_option maxHeartbeats 800000 in
/-- Local mild existence and uniqueness in a phase ball. The explicit estimates ensure
that Duhamel maps the ball into itself and is a contraction. This does not
assert that the intrinsic cubic force has an `L²` representative. -/
theorem edp079_kelvin_voigt_mild_local_ball_exists
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (p : EDP079ScaledPhysicalPhase hL)
    (f : ℝ → EDP079ScaledPhysicalPhase hL) (hf : Continuous f)
    (N : EDP079ScaledPhysicalPhase hL → EDP079ScaledPhysicalPhase hL)
    (hNc : Continuous N) (K : ℝ≥0) {R M T : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hN : LipschitzOnWith K N (Metric.closedBall p R))
    (hfbound : ∀ t ∈ Set.Icc 0 T, ‖f t + N p‖ ≤ M)
    (hfree : ∀ t ∈ Set.Icc 0 T,
      ‖edp079KelvinVoigtEulerLimit hL hk hd he t p - p‖ +
        T * (M + (K : ℝ) * R) ≤ R)
    (hsmall : (K : ℝ) * T < 1) :
    ∃! X : C(Set.Icc (0 : ℝ) T, EDP079ScaledPhysicalPhase hL),
      (∀ t, ‖X t - p‖ ≤ R) ∧
      ∀ t, X t = edp079KelvinVoigtDuhamel hL hk hd he p
        (fun s => f s + N (X (edp079ForwardTimeClamp hT s))) t := by
  let Z := C(Set.Icc (0 : ℝ) T, EDP079ScaledPhysicalPhase hL)
  let P : Z := ContinuousMap.const _ p
  let B : Set Z := Metric.closedBall P R
  have : CompleteSpace B := (Metric.isClosed_closedBall : IsClosed B).completeSpace_coe
  have : Nonempty B := ⟨⟨P, by simp [B, hR]⟩⟩
  let source : B → ℝ → EDP079ScaledPhysicalPhase hL := fun X s =>
    f s + N (X.val (edp079ForwardTimeClamp hT s))
  have hsource (X : B) : Continuous (source X) :=
    hf.add (hNc.comp (X.val.continuous.comp (edp079_forward_time_clamp_continuous hT)))
  have hmem (X : B) (s : ℝ) : X.val (edp079ForwardTimeClamp hT s) ∈
      Metric.closedBall p R := by
    rw [Metric.mem_closedBall]
    have h := ContinuousMap.dist_apply_le_dist (f := X.val) (g := P)
      (edp079ForwardTimeClamp hT s)
    exact h.trans X.property
  have hsource_bound (X : B) (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
      ‖source X s‖ ≤ M + (K : ℝ) * R := by
    have hp : p ∈ Metric.closedBall p R := by simp [Metric.mem_closedBall, hR]
    have hlip := hN.dist_le_mul (X.val (edp079ForwardTimeClamp hT s)) (hmem X s) p hp
    have hx : dist (X.val (edp079ForwardTimeClamp hT s)) p ≤ R := hmem X s
    have hb := hlip.trans (mul_le_mul_of_nonneg_left hx K.coe_nonneg)
    have htri := norm_add_le (f s + N p)
      (N (X.val (edp079ForwardTimeClamp hT s)) - N p)
    rw [dist_eq_norm] at hb
    change ‖f s + N (X.val (edp079ForwardTimeClamp hT s))‖ ≤ _
    have heq : f s + N (X.val (edp079ForwardTimeClamp hT s)) =
        (f s + N p) + (N (X.val (edp079ForwardTimeClamp hT s)) - N p) := by abel
    rw [heq]
    exact htri.trans (add_le_add (hfbound s hs) hb)
  let ψ : B → Z := fun X =>
    ⟨fun t => edp079KelvinVoigtDuhamel hL hk hd he p (source X) t,
      (edp079_kelvin_voigt_duhamel_continuous hL hk hd he p (source X)
        (hsource X)).comp continuous_subtype_val⟩
  have hψ (X : B) : ψ X ∈ B := by
    change dist (ψ X) P ≤ R
    apply (ContinuousMap.dist_le hR).2
    intro t
    rw [dist_eq_norm]
    have hint : (∫ s in (0 : ℝ)..(t : ℝ),
        ‖edp079KelvinVoigtEulerLimit hL hk hd he ((t : ℝ) - s) (source X s)‖) ≤
        ∫ _s in (0 : ℝ)..(t : ℝ), M + (K : ℝ) * R := by
      have hcont : Continuous (fun s =>
          edp079KelvinVoigtEulerLimit hL hk hd he ((t : ℝ) - s) (source X s)) :=
        (edp079_kelvin_voigt_euler_limit_joint_continuous hL hk hd he).comp
          ((continuous_const.sub continuous_id).prodMk (hsource X))
      apply intervalIntegral.integral_mono_on t.property.1
        (hcont.norm.intervalIntegrable _ _) intervalIntegrable_const
      intro s hs
      have hcontract := edp079_kelvin_voigt_euler_limit_nonexpansive hL hk hd he
        ((t : ℝ) - s) (source X s) 0
      have hzero : edp079KelvinVoigtEulerLimit hL hk hd he ((t : ℝ) - s) 0 = 0 :=
        (edp079KelvinVoigtEulerLimitLinear hL hk hd he ((t : ℝ) - s)).map_zero
      have hnorm : ‖edp079KelvinVoigtEulerLimit hL hk hd he ((t : ℝ) - s)
          (source X s)‖ ≤ ‖source X s‖ := by
        simpa only [hzero, sub_zero] using hcontract
      exact hnorm.trans (hsource_bound X s ⟨hs.1, hs.2.trans t.property.2⟩)
    have hconst : (∫ _s in (0 : ℝ)..(t : ℝ), M + (K : ℝ) * R) ≤
        T * (M + (K : ℝ) * R) := by
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right t.property.2 (by positivity)
    change ‖edp079KelvinVoigtDuhamel hL hk hd he p (source X) t - p‖ ≤ R
    unfold edp079KelvinVoigtDuhamel
    have htri := norm_add_le
      (edp079KelvinVoigtEulerLimit hL hk hd he t p - p)
      (∫ s in (0 : ℝ)..(t : ℝ),
        edp079KelvinVoigtEulerLimit hL hk hd he ((t : ℝ) - s) (source X s))
    have heq : edp079KelvinVoigtEulerLimit hL hk hd he t p +
        (∫ s in (0 : ℝ)..(t : ℝ),
          edp079KelvinVoigtEulerLimit hL hk hd he ((t : ℝ) - s) (source X s)) - p =
        (edp079KelvinVoigtEulerLimit hL hk hd he t p - p) +
          ∫ s in (0 : ℝ)..(t : ℝ),
            edp079KelvinVoigtEulerLimit hL hk hd he ((t : ℝ) - s) (source X s) := by
      abel
    rw [heq]
    have hi : ‖∫ s in (0 : ℝ)..(t : ℝ),
        edp079KelvinVoigtEulerLimit hL hk hd he ((t : ℝ) - s) (source X s)‖ ≤
        T * (M + (K : ℝ) * R) :=
      (intervalIntegral.norm_integral_le_integral_norm t.property.1).trans
        (hint.trans hconst)
    calc
      _ ≤ ‖edp079KelvinVoigtEulerLimit hL hk hd he t p - p‖ +
          ‖∫ s in (0 : ℝ)..(t : ℝ),
            edp079KelvinVoigtEulerLimit hL hk hd he ((t : ℝ) - s) (source X s)‖ := htri
      _ ≤ ‖edp079KelvinVoigtEulerLimit hL hk hd he t p - p‖ +
          T * (M + (K : ℝ) * R) := add_le_add_right hi _
      _ ≤ R := hfree t t.property
  let Φ : B → B := fun X => ⟨ψ X, hψ X⟩
  let q : ℝ≥0 := K * ⟨T, hT⟩
  have hq : q < 1 := by
    change (K : ℝ) * T < 1
    exact hsmall
  have hlip : LipschitzWith q Φ := by
    apply LipschitzWith.of_dist_le_mul
    intro X Y
    change dist (ψ X) (ψ Y) ≤ (q : ℝ) * dist X.val Y.val
    apply (ContinuousMap.dist_le (by positivity)).2
    intro t
    have hbound (s : ℝ) : ‖source X s - source Y s‖ ≤ (K : ℝ) * dist X.val Y.val := by
      have hNbound := hN.dist_le_mul (X.val (edp079ForwardTimeClamp hT s)) (hmem X s)
        (Y.val (edp079ForwardTimeClamp hT s)) (hmem Y s)
      have hXY := ContinuousMap.dist_apply_le_dist (f := X.val) (g := Y.val)
        (edp079ForwardTimeClamp hT s)
      have hm := mul_le_mul_of_nonneg_left hXY K.coe_nonneg
      simp only [dist_eq_norm] at hNbound hm
      change ‖(f s + N (X.val (edp079ForwardTimeClamp hT s))) -
        (f s + N (Y.val (edp079ForwardTimeClamp hT s)))‖ ≤ _
      simpa only [add_sub_add_left_eq_sub] using hNbound.trans hm
    have hdiff := edp079_kelvin_voigt_duhamel_difference_bound hL hk hd he
      p p (source X) (source Y) (hsource X) (hsource Y) t.property.1
    have hmono : (∫ s in (0 : ℝ)..(t : ℝ), ‖source X s - source Y s‖) ≤
        ∫ _s in (0 : ℝ)..(t : ℝ), (K : ℝ) * dist X.val Y.val :=
      intervalIntegral.integral_mono_on t.property.1
        (((hsource X).sub (hsource Y)).norm.intervalIntegrable _ _)
        intervalIntegrable_const (fun s _ => hbound s)
    have htbound : ((K : ℝ) * dist X.val Y.val) * (t : ℝ) ≤
        ((K : ℝ) * T) * dist X.val Y.val := by
      have h := mul_le_mul_of_nonneg_left t.property.2
        (mul_nonneg K.coe_nonneg (dist_nonneg : 0 ≤ dist X.val Y.val))
      nlinarith [h]
    change dist (edp079KelvinVoigtDuhamel hL hk hd he p (source X) t)
      (edp079KelvinVoigtDuhamel hL hk hd he p (source Y) t) ≤ _
    rw [dist_eq_norm]
    simp only [sub_self, norm_zero, zero_add] at hdiff
    apply hdiff.trans
    change (∫ s in (0 : ℝ)..(t : ℝ), ‖source X s - source Y s‖) ≤
      ((K : ℝ) * T) * dist X.val Y.val
    calc
      _ ≤ ∫ _s in (0 : ℝ)..(t : ℝ), (K : ℝ) * dist X.val Y.val := hmono
      _ = ((K : ℝ) * dist X.val Y.val) * (t : ℝ) := by simp; ring
      _ ≤ _ := htbound
  have hcontract : ContractingWith q Φ := ⟨hq, hlip⟩
  let X := hcontract.fixedPoint Φ
  refine ⟨X.val, ⟨?_, ?_⟩, ?_⟩
  · intro t
    have h := ContinuousMap.dist_apply_le_dist (f := X.val) (g := P) t
    have hx : dist (X.val t) p ≤ R := h.trans X.property
    simpa only [dist_eq_norm] using hx
  · intro t
    have h := congrArg (fun Z : Z => Z t)
      (congrArg Subtype.val hcontract.fixedPoint_isFixedPt)
    exact h.symm
  · intro Y ⟨hYball, hY⟩
    have hYmem : Y ∈ B := by
      change dist Y P ≤ R
      apply (ContinuousMap.dist_le hR).2
      intro t
      simpa only [dist_eq_norm, P, ContinuousMap.const_apply] using hYball t
    let YB : B := ⟨Y, hYmem⟩
    have hYfixed : Function.IsFixedPt Φ YB := by
      apply Subtype.ext
      apply ContinuousMap.ext
      intro t
      exact (hY t).symm
    exact congrArg Subtype.val (hcontract.fixedPoint_unique hYfixed)

set_option maxHeartbeats 800000 in
/-- Every positive ball on which the phase perturbation is Lipschitz
contains a unique mild solution on some strictly positive time interval. -/
theorem edp079_kelvin_voigt_mild_local_ball_positive_time
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (p : EDP079ScaledPhysicalPhase hL)
    (f : ℝ → EDP079ScaledPhysicalPhase hL) (hf : Continuous f)
    (N : EDP079ScaledPhysicalPhase hL → EDP079ScaledPhysicalPhase hL)
    (hNc : Continuous N) (K : ℝ≥0) {R : ℝ} (hR : 0 < R)
    (hN : LipschitzOnWith K N (Metric.closedBall p R)) :
    ∃ (T : ℝ) (hT : 0 ≤ T), 0 < T ∧
      ∃! X : C(Set.Icc (0 : ℝ) T, EDP079ScaledPhysicalPhase hL),
        (∀ t, ‖X t - p‖ ≤ R) ∧
        ∀ t, X t = edp079KelvinVoigtDuhamel hL hk hd he p
          (fun s => f s + N (X (edp079ForwardTimeClamp hT s))) t := by
  let M := ‖f 0 + N p‖ + 1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hFcont : Continuous (fun t => ‖f t + N p‖) := (hf.add continuous_const).norm
  have hF0 : ‖f 0 + N p‖ < M := by dsimp [M]; linarith
  obtain ⟨δf, hδf, hfball⟩ :=
    Metric.eventually_nhds_iff.1 (hFcont.continuousAt.eventually (gt_mem_nhds hF0))
  have hScont : Continuous (fun t =>
      ‖edp079KelvinVoigtEulerLimit hL hk hd he t p - p‖) :=
    ((edp079_kelvin_voigt_euler_limit_continuous hL hk hd he p).sub
      continuous_const).norm
  have hS0 : ‖edp079KelvinVoigtEulerLimit hL hk hd he 0 p - p‖ < R / 2 := by
    simp [edp079KelvinVoigtEulerLimit, hR]
  obtain ⟨δs, hδs, hsball⟩ :=
    Metric.eventually_nhds_iff.1 (hScont.continuousAt.eventually (gt_mem_nhds hS0))
  let D := M + (K : ℝ) * R + 1
  have hD : 0 < D := by dsimp [D]; positivity
  let T := min (δf / 2) (min (δs / 2)
    (min (R / (2 * D)) (1 / (2 * ((K : ℝ) + 1)))))
  have hT : 0 < T := by dsimp [T]; positivity
  have hTf : T < δf := (min_le_left _ _).trans_lt (half_lt_self hδf)
  have hTs : T < δs :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδs)
  have hTD : T ≤ R / (2 * D) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hTK : T ≤ 1 / (2 * ((K : ℝ) + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hTK' : T * (2 * ((K : ℝ) + 1)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp hTK
  have hsmall : (K : ℝ) * T < 1 := by
    have hK : 0 ≤ (K : ℝ) := K.coe_nonneg
    nlinarith
  have hTD' : T * (2 * D) ≤ R := (le_div_iff₀ (by positivity)).mp hTD
  have hfbound : ∀ t ∈ Set.Icc 0 T, ‖f t + N p‖ ≤ M := by
    intro t ht
    apply le_of_lt
    apply hfball
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2.trans_lt hTf
  have hfree : ∀ t ∈ Set.Icc 0 T,
      ‖edp079KelvinVoigtEulerLimit hL hk hd he t p - p‖ +
        T * (M + (K : ℝ) * R) ≤ R := by
    intro t ht
    have hs : ‖edp079KelvinVoigtEulerLimit hL hk hd he t p - p‖ < R / 2 := by
      apply hsball
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_lt hTs
    dsimp [D] at hTD'
    nlinarith
  exact ⟨T, hT.le, hT,
    edp079_kelvin_voigt_mild_local_ball_exists hL hk hd he p f hf N hNc K
      hR.le hM hT.le hN hfbound hfree hsmall⟩

/-- A locally Lipschitz phase-valued perturbation has a unique mild solution
in a suitable phase ball for some positive time. -/
theorem edp079_kelvin_voigt_mild_locally_lipschitz_exists
    {L : ℝ} (hL : 0 < L) {k d e : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (he : 0 ≤ e)
    (p : EDP079ScaledPhysicalPhase hL)
    (f : ℝ → EDP079ScaledPhysicalPhase hL) (hf : Continuous f)
    (N : EDP079ScaledPhysicalPhase hL → EDP079ScaledPhysicalPhase hL)
    (hN : LocallyLipschitz N) :
    ∃ (R T : ℝ) (hT : 0 ≤ T), 0 < R ∧ 0 < T ∧
      ∃! X : C(Set.Icc (0 : ℝ) T, EDP079ScaledPhysicalPhase hL),
        (∀ t, ‖X t - p‖ ≤ R) ∧
        ∀ t, X t = edp079KelvinVoigtDuhamel hL hk hd he p
          (fun s => f s + N (X (edp079ForwardTimeClamp hT s))) t := by
  obtain ⟨K, U, hU, hLip⟩ := hN p
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  have hball : LipschitzOnWith K N (Metric.closedBall p (r / 2)) :=
    hLip.mono ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hrU)
  obtain ⟨T, hT, hTpos, hX⟩ :=
    edp079_kelvin_voigt_mild_local_ball_positive_time hL hk hd he
      p f hf N hN.continuous K (half_pos hr) hball
  exact ⟨r / 2, T, hT, half_pos hr, hTpos, hX⟩

#print axioms edp079_kelvin_voigt_mild_local_ball_exists
#print axioms edp079_kelvin_voigt_mild_local_ball_positive_time
#print axioms edp079_kelvin_voigt_mild_locally_lipschitz_exists

end EDP079

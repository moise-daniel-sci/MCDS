module

public import MCDS.EDP079GalerkinRayleighP10

@[expose] public section

/-!
An abstract two-mode Galerkin obstruction: skew transport can stabilize
an indefinite symmetric stiffness. This is not an EDP realization.
-/

open Filter Topology

namespace EDP079

/-- In the range `3 < a² < 20`, the characteristic polynomial
`(z² + 4z + 1)² + a² - 4` has no root in the closed right half-plane. -/
theorem transport_obstruction_characteristic_stable
    (a : ℝ) (ha₁ : 3 < a ^ 2) (ha₂ : a ^ 2 < 20)
    (z : ℂ) (hz : 0 ≤ z.re) :
    (z ^ 2 + 4 * z + 1) ^ 2 + (a : ℂ) ^ 2 - 4 ≠ 0 := by
  intro h
  let q : ℂ := z ^ 2 + 4 * z + 1
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  change (q ^ 2 + (a : ℂ) ^ 2 - 4).re = 0 at hr
  change (q ^ 2 + (a : ℂ) ^ 2 - 4).im = 0 at hi
  simp [pow_two, Complex.mul_re, Complex.mul_im] at hr hi
  have hqr : q.re = z.re ^ 2 - z.im ^ 2 + 4 * z.re + 1 := by
    dsimp [q]
    simp [pow_two, Complex.mul_re]
  have hqi : q.im = (2 * z.re + 4) * z.im := by
    dsimp [q]
    simp [pow_two, Complex.mul_im]
    ring
  have hcross : q.re * q.im = 0 := by nlinarith [hi]
  rcases mul_eq_zero.mp hcross with hre | him
  · have himsq : 1 ≤ z.im ^ 2 := by
      rw [hqr] at hre
      nlinarith [sq_nonneg z.re]
    have hfactor : 16 ≤ (2 * z.re + 4) ^ 2 := by
      nlinarith [sq_nonneg (2 * z.re)]
    have hprod := mul_le_mul hfactor himsq (by positivity : 0 ≤ (1 : ℝ))
      (by positivity : 0 ≤ (2 * z.re + 4) ^ 2)
    have hqisq : 16 ≤ q.im ^ 2 := by
      rw [hqi, mul_pow]
      nlinarith
    nlinarith [hr]
  · have hfac : 2 * z.re + 4 ≠ 0 := by linarith
    have hzi : z.im = 0 := by
      rw [hqi] at him
      exact (mul_eq_zero.mp him).resolve_left hfac
    have hqpos : 1 ≤ q.re := by
      rw [hqr, hzi]
      nlinarith [sq_nonneg z.re]
    nlinarith [hr, sq_nonneg (q.re - 1)]

/-- The two-mode system has a negative symmetric stiffness direction but no
nonzero exponential mode with nonnegative growth rate in the stated range. -/
theorem transport_obstruction_no_unstable_mode
    (a : ℝ) (ha₁ : 3 < a ^ 2) (ha₂ : a ^ 2 < 20) :
    (-1 : ℝ) < 0 ∧
      ∀ (z x y : ℂ), 0 ≤ z.re →
        (z ^ 2 + 4 * z - 1) * x + a * y = 0 →
        -(a : ℂ) * x + (z ^ 2 + 4 * z + 3) * y = 0 →
        x = 0 ∧ y = 0 := by
  refine ⟨by norm_num, ?_⟩
  intro z x y hz h₁ h₂
  let p : ℂ := (z ^ 2 + 4 * z + 1) ^ 2 + (a : ℂ) ^ 2 - 4
  have hp : p ≠ 0 := transport_obstruction_characteristic_stable a ha₁ ha₂ z hz
  have hx : p * x = 0 := by
    dsimp [p]
    linear_combination (z ^ 2 + 4 * z + 3) * h₁ - (a : ℂ) * h₂
  have hy : p * y = 0 := by
    dsimp [p]
    linear_combination (a : ℂ) * h₁ + (z ^ 2 + 4 * z - 1) * h₂
  exact ⟨(mul_eq_zero.mp hx).resolve_left hp, (mul_eq_zero.mp hy).resolve_left hp⟩

/-- Below the lower transport threshold, the same two-mode system has a
strictly positive real growth rate and a nonzero real eigenvector. -/
theorem transport_obstruction_small_transport_growth
    (a : ℝ) (ha : a ^ 2 < 3) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      (r ^ 2 + 4 * r + 1) ^ 2 + a ^ 2 - 4 = 0 ∧
      ∃ x y : ℝ, 0 < x ∧
      (r ^ 2 + 4 * r - 1) * x + a * y = 0 ∧
      -a * x + (r ^ 2 + 4 * r + 3) * y = 0 := by
  let f : ℝ → ℝ := fun r => (r ^ 2 + 4 * r + 1) ^ 2 + a ^ 2 - 4
  have hf : Continuous f := by
    dsimp [f]
    fun_prop
  have h0 : f 0 < 0 := by
    dsimp [f]
    nlinarith
  have h1 : 0 < f 1 := by
    dsimp [f]
    nlinarith [sq_nonneg a]
  obtain ⟨r, hr, hroot⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hf.continuousOn ⟨h0.le, h1.le⟩
  have hr0 : 0 < r := by
    by_contra h
    have : r = 0 := by linarith [hr.1]
    rw [this] at hroot
    linarith
  have hr1 : r < 1 := by
    by_contra h
    have : r = 1 := by linarith [hr.2]
    rw [this] at hroot
    linarith
  refine ⟨r, ⟨hr0, hr1⟩, hroot, r ^ 2 + 4 * r + 3, a, ?_, ?_, ?_⟩
  · nlinarith [sq_nonneg r]
  · have hid :
        (r ^ 2 + 4 * r - 1) * (r ^ 2 + 4 * r + 3) + a * a = f r := by
      dsimp [f]
      ring
    rw [hid, hroot]
  · ring

/-- Above the upper transport threshold, a complex characteristic root
enters the open right half-plane. -/
theorem transport_obstruction_large_transport_growth
    (a : ℝ) (ha : 20 < a ^ 2) :
    ∃ z : ℂ, 0 < z.re ∧
      (z ^ 2 + 4 * z + 1) ^ 2 + (a : ℂ) ^ 2 - 4 = 0 := by
  let F : ℝ → ℝ := fun s => 4 * (s + 2) ^ 2 * (s ^ 2 + 4 * s + 1)
  let R : ℝ := a ^ 2
  have hR : 0 < R := by dsimp [R]; nlinarith
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hF0 : F 0 < a ^ 2 - 4 := by dsimp [F]; nlinarith
  have hFR : a ^ 2 - 4 < F R := by
    have hR1 : 1 ≤ R := by dsimp [R]; nlinarith
    have hmul := mul_nonneg
      (show 0 ≤ (R + 2) ^ 2 - 1 by nlinarith [sq_nonneg R])
      (show 0 ≤ R ^ 2 + 4 * R + 1 by positivity)
    dsimp [F]
    have hbound : R ≤ (R + 2) ^ 2 * (R ^ 2 + 4 * R + 1) := by
      nlinarith [sq_nonneg R]
    dsimp [R] at hbound ⊢
    nlinarith
  obtain ⟨s, hs, hFs⟩ :=
    intermediate_value_Icc hR.le hF.continuousOn ⟨hF0.le, hFR.le⟩
  have hspos : 0 < s := by
    by_contra h
    have hs0 : s = 0 := by linarith [hs.1]
    rw [hs0] at hFs
    linarith
  let b := s ^ 2 + 4 * s + 1
  have hb : 0 < b := by dsimp [b]; nlinarith [sq_nonneg s]
  let y := Real.sqrt b
  have hy2 : y ^ 2 = b := Real.sq_sqrt hb.le
  let z : ℂ := ⟨s, y⟩
  let q : ℂ := z ^ 2 + 4 * z + 1
  have hqr : q.re = 0 := by
    dsimp [q, z]
    simp [pow_two, Complex.mul_re]
    dsimp [b] at hy2
    nlinarith
  have hqi : q.im = (2 * s + 4) * y := by
    dsimp [q, z]
    simp [pow_two, Complex.mul_im]
    ring
  have hsquare : ((2 * s + 4) * y) ^ 2 = F s := by
    rw [mul_pow, hy2]
    dsimp [F, b]
    ring
  refine ⟨z, hspos, ?_⟩
  change q ^ 2 + (a : ℂ) ^ 2 - 4 = 0
  apply Complex.ext
  · simp [pow_two, Complex.mul_re, hqr, hqi]
    nlinarith [hsquare, hFs]
  · simp [pow_two, Complex.mul_im, hqr]

/-- The upper-threshold root carries a nonzero complex Galerkin mode. -/
theorem transport_obstruction_large_transport_unstable_mode
    (a : ℝ) (ha : 20 < a ^ 2) :
    ∃ z x y : ℂ, 0 < z.re ∧ (x ≠ 0 ∨ y ≠ 0) ∧
      (z ^ 2 + 4 * z - 1) * x + a * y = 0 ∧
      -(a : ℂ) * x + (z ^ 2 + 4 * z + 3) * y = 0 := by
  obtain ⟨z, hz, hroot⟩ := transport_obstruction_large_transport_growth a ha
  have ha0 : a ≠ 0 := by
    intro heq
    rw [heq] at ha
    norm_num at ha
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha0
  refine ⟨z, z ^ 2 + 4 * z + 3, (a : ℂ), hz, Or.inr haC, ?_, ?_⟩
  · linear_combination hroot
  · ring

/-- The high-transport root produces an exponentially growing complex
trajectory of the actual two-mode ODE, restricted to real time. -/
theorem transport_obstruction_large_transport_exponential_solution
    (a : ℝ) (ha : 20 < a ^ 2) :
    ∃ z x y : ℂ, 0 < z.re ∧ y ≠ 0 ∧
      (∀ t : ℝ,
        HasDerivAt (fun s : ℝ => Complex.exp (z * s) * x)
          (z * Complex.exp (z * t) * x) t ∧
        HasDerivAt (fun s : ℝ => z * Complex.exp (z * s) * x)
          (z ^ 2 * Complex.exp (z * t) * x) t ∧
        HasDerivAt (fun s : ℝ => Complex.exp (z * s) * y)
          (z * Complex.exp (z * t) * y) t ∧
        HasDerivAt (fun s : ℝ => z * Complex.exp (z * s) * y)
          (z ^ 2 * Complex.exp (z * t) * y) t) ∧
      (∀ t : ℝ,
        (z ^ 2 * Complex.exp (z * t) * x) +
            4 * (z * Complex.exp (z * t) * x) -
            Complex.exp (z * t) * x + a * (Complex.exp (z * t) * y) = 0 ∧
        (z ^ 2 * Complex.exp (z * t) * y) +
            4 * (z * Complex.exp (z * t) * y) -
            a * (Complex.exp (z * t) * x) + 3 * (Complex.exp (z * t) * y) = 0) ∧
      Tendsto (fun t : ℝ => ‖Complex.exp (z * t) * y‖) atTop atTop := by
  obtain ⟨z, x, y, hz, hnonzero, h₁, h₂⟩ :=
    transport_obstruction_large_transport_unstable_mode a ha
  have ha0 : (a : ℂ) ≠ 0 := by
    have : a ≠ 0 := by
      intro heq
      rw [heq] at ha
      norm_num at ha
    exact_mod_cast this
  have hy : y ≠ 0 := by
    intro hy
    have hx : x = 0 := by
      rw [hy, mul_zero, add_zero] at h₂
      exact (mul_eq_zero.mp h₂).resolve_left (neg_ne_zero.mpr ha0)
    exact hnonzero.elim (fun h => h hx) (fun h => h hy)
  refine ⟨z, x, y, hz, hy, ?_, ?_, ?_⟩
  · intro t
    have hd : HasDerivAt (fun s : ℂ => Complex.exp (z * s))
        (z * Complex.exp (z * t)) (t : ℂ) := by
      simpa [mul_comm] using ((hasDerivAt_id (t : ℂ)).const_mul z).cexp
    have hd2 : HasDerivAt (fun s : ℂ => z * Complex.exp (z * s))
        (z ^ 2 * Complex.exp (z * t)) (t : ℂ) := by
      convert hd.const_mul z using 1
      ring
    exact ⟨(hd.mul_const x).comp_ofReal, (hd2.mul_const x).comp_ofReal,
      (hd.mul_const y).comp_ofReal, (hd2.mul_const y).comp_ofReal⟩
  · intro t
    constructor
    · linear_combination Complex.exp (z * t) * h₁
    · linear_combination Complex.exp (z * t) * h₂
  · have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hexp := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hz)
    have h := hexp.atTop_mul_const hypos
    simpa only [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Function.comp_def, id_eq] using h

/-- At the two endpoints, zero and `i` respectively are characteristic roots. -/
theorem transport_obstruction_threshold_roots (a : ℝ) :
    (a ^ 2 = 3 →
      ((0 : ℂ) ^ 2 + 4 * 0 + 1) ^ 2 + (a : ℂ) ^ 2 - 4 = 0) ∧
    (a ^ 2 = 20 →
      (Complex.I ^ 2 + 4 * Complex.I + 1) ^ 2 + (a : ℂ) ^ 2 - 4 = 0) := by
  constructor
  · intro h
    apply Complex.ext
    · simp [pow_two]
      nlinarith
    · simp [pow_two]
  · intro h
    apply Complex.ext
    · simp [pow_two, Complex.mul_re, Complex.mul_im]
      nlinarith
    · simp [pow_two, Complex.mul_re, Complex.mul_im]

/-- Exact closed-right-half-plane stability window for the two-mode pencil. -/
theorem transport_obstruction_stability_iff (a : ℝ) :
    (∀ z : ℂ, 0 ≤ z.re →
      (z ^ 2 + 4 * z + 1) ^ 2 + (a : ℂ) ^ 2 - 4 ≠ 0) ↔
      3 < a ^ 2 ∧ a ^ 2 < 20 := by
  constructor
  · intro hstable
    have hlower : 3 < a ^ 2 := by
      by_contra hn
      have hle : a ^ 2 ≤ 3 := le_of_not_gt hn
      rcases lt_or_eq_of_le hle with hlt | heq
      · obtain ⟨r, hr, hroot, _⟩ := transport_obstruction_small_transport_growth a hlt
        have hrootC : ((r : ℂ) ^ 2 + 4 * (r : ℂ) + 1) ^ 2 +
            (a : ℂ) ^ 2 - 4 = 0 := by
          exact_mod_cast hroot
        exact (hstable (r : ℂ) (by simpa using hr.1.le)) hrootC
      · exact (hstable 0 (by norm_num)) ((transport_obstruction_threshold_roots a).1 heq)
    have hupper : a ^ 2 < 20 := by
      by_contra hn
      have hle : 20 ≤ a ^ 2 := le_of_not_gt hn
      rcases lt_or_eq_of_le hle with hlt | heq
      · obtain ⟨z, hz, hroot⟩ := transport_obstruction_large_transport_growth a hlt
        exact (hstable z hz.le) hroot
      · exact (hstable Complex.I (by simp))
          ((transport_obstruction_threshold_roots a).2 heq.symm)
    exact ⟨hlower, hupper⟩
  · rintro ⟨hlower, hupper⟩ z hz
    exact transport_obstruction_characteristic_stable a hlower hupper z hz

/-- Real first-order form of the abstract two-mode Galerkin system. -/
def transportRealTrajectory (a : ℝ) (x v y w : ℝ → ℝ) : Prop :=
  (∀ t, HasDerivAt x (v t) t ∧ HasDerivAt y (w t) t) ∧
  (∀ t, HasDerivAt v (-4 * v t + x t - a * y t) t ∧
    HasDerivAt w (-4 * w t + a * x t - 3 * y t) t)

/-- Above the upper transport threshold, an actual real trajectory is
unbounded on positive times. Its oscillatory components need not tend to infinity. -/
theorem transport_large_real_unbounded (a : ℝ) (ha : 20 < a ^ 2) :
    ∃ x v y w : ℝ → ℝ, transportRealTrajectory a x v y w ∧
      ∀ B : ℝ, ∃ t : ℝ, 0 ≤ t ∧ B < |y t| := by
  obtain ⟨z, x, y, hz, hy, hd, he, hg⟩ :=
    transport_obstruction_large_transport_exponential_solution a ha
  let X : ℝ → ℂ := fun t => Complex.exp (z * t) * x
  let V : ℝ → ℂ := fun t => z * Complex.exp (z * t) * x
  let Y : ℝ → ℂ := fun t => Complex.exp (z * t) * y
  let W : ℝ → ℂ := fun t => z * Complex.exp (z * t) * y
  let A : ℝ → ℂ := fun t => z ^ 2 * Complex.exp (z * t) * x
  let B : ℝ → ℂ := fun t => z ^ 2 * Complex.exp (z * t) * y
  have hre : transportRealTrajectory a (fun t => (X t).re) (fun t => (V t).re)
      (fun t => (Y t).re) (fun t => (W t).re) := by
    constructor
    · intro t
      exact ⟨Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd t).1,
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd t).2.2.1⟩
    · intro t
      have h₁ : (A t).re + 4 * (V t).re - (X t).re + a * (Y t).re = 0 := by
        have h : A t + 4 * V t - X t + (a : ℂ) * Y t = 0 := (he t).1
        have h := congrArg Complex.re h
        simpa [Complex.mul_re] using h
      have h₂ : (B t).re + 4 * (W t).re - a * (X t).re + 3 * (Y t).re = 0 := by
        have h : B t + 4 * W t - (a : ℂ) * X t + 3 * Y t = 0 := (he t).2
        have h := congrArg Complex.re h
        simpa [Complex.mul_re] using h
      have hda := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd t).2.1
      have hdb := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd t).2.2.2
      change HasDerivAt (fun t => (V t).re) (A t).re t at hda
      change HasDerivAt (fun t => (W t).re) (B t).re t at hdb
      constructor
      · convert hda using 1; linarith
      · convert hdb using 1; linarith
  have him : transportRealTrajectory a (fun t => (X t).im) (fun t => (V t).im)
      (fun t => (Y t).im) (fun t => (W t).im) := by
    constructor
    · intro t
      exact ⟨Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hd t).1,
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hd t).2.2.1⟩
    · intro t
      have h₁ : (A t).im + 4 * (V t).im - (X t).im + a * (Y t).im = 0 := by
        have h : A t + 4 * V t - X t + (a : ℂ) * Y t = 0 := (he t).1
        have h := congrArg Complex.im h
        simpa [Complex.mul_im] using h
      have h₂ : (B t).im + 4 * (W t).im - a * (X t).im + 3 * (Y t).im = 0 := by
        have h : B t + 4 * W t - (a : ℂ) * X t + 3 * Y t = 0 := (he t).2
        have h := congrArg Complex.im h
        simpa [Complex.mul_im] using h
      have hda := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hd t).2.1
      have hdb := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hd t).2.2.2
      change HasDerivAt (fun t => (V t).im) (A t).im t at hda
      change HasDerivAt (fun t => (W t).im) (B t).im t at hdb
      constructor
      · convert hda using 1; linarith
      · convert hdb using 1; linarith
  have hunbounded :
      (∀ B : ℝ, ∃ t : ℝ, 0 ≤ t ∧ B < |(Y t).re|) ∨
      (∀ B : ℝ, ∃ t : ℝ, 0 ≤ t ∧ B < |(Y t).im|) := by
    by_contra h
    push Not at h
    obtain ⟨⟨B, hB⟩, ⟨C, hC⟩⟩ := h
    have hlarge : ∀ᶠ t : ℝ in atTop, B + C < ‖Y t‖ := by
      filter_upwards [(tendsto_atTop.1 hg) (B + C + 1)] with t ht
      change B + C + 1 ≤ ‖Y t‖ at ht
      linarith
    have hpos : ∀ᶠ t : ℝ in atTop, 0 ≤ t := eventually_ge_atTop 0
    obtain ⟨t, ht, htpos⟩ := (hlarge.and hpos).exists
    have hle := Complex.norm_le_abs_re_add_abs_im (Y t)
    have hbr := hB t htpos
    have hbi := hC t htpos
    linarith
  rcases hunbounded with h | h
  · exact ⟨_, _, _, _, hre, h⟩
  · exact ⟨_, _, _, _, him, h⟩

/-- Arbitrarily small real initial data can produce an unbounded trajectory. -/
theorem transport_small_real_unbounded (a : ℝ) (ha : 20 < a ^ 2)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ x v y w : ℝ → ℝ, transportRealTrajectory a x v y w ∧
      |x 0| + |v 0| + |y 0| + |w 0| < δ ∧
      ∀ B : ℝ, ∃ t : ℝ, 0 ≤ t ∧ B < |y t| := by
  obtain ⟨x, v, y, w, ⟨hp, hv⟩, hu⟩ := transport_large_real_unbounded a ha
  let S := |x 0| + |v 0| + |y 0| + |w 0|
  have hS : 0 ≤ S := by dsimp [S]; positivity
  let r := δ / (1 + S)
  have hr : 0 < r := div_pos hδ (by linarith)
  have hrS : r * S < δ := by
    dsimp [r]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by linarith : 0 < 1 + S)).2
    nlinarith
  refine ⟨fun t => r * x t, fun t => r * v t, fun t => r * y t,
    fun t => r * w t, ?_, ?_, ?_⟩
  · constructor
    · intro t
      exact ⟨((hp t).1.const_mul r), ((hp t).2.const_mul r)⟩
    · intro t
      constructor
      · convert (hv t).1.const_mul r using 1; ring
      · convert (hv t).2.const_mul r using 1; ring
  · simp only [abs_mul, abs_of_pos hr]
    change r * |x 0| + r * |v 0| + r * |y 0| + r * |w 0| < δ
    calc
      _ = r * S := by dsimp [S]; ring
      _ < δ := hrS
  · intro B
    obtain ⟨t, ht, hB⟩ := hu (B / r)
    refine ⟨t, ht, ?_⟩
    rw [abs_mul, abs_of_pos hr]
    simpa [mul_comm] using (div_lt_iff₀ hr).mp hB

#print axioms transport_obstruction_characteristic_stable
#print axioms transport_obstruction_no_unstable_mode
#print axioms transport_obstruction_small_transport_growth
#print axioms transport_obstruction_large_transport_growth
#print axioms transport_obstruction_large_transport_unstable_mode
#print axioms transport_obstruction_large_transport_exponential_solution
#print axioms transport_obstruction_threshold_roots
#print axioms transport_obstruction_stability_iff
#print axioms transport_large_real_unbounded
#print axioms transport_small_real_unbounded

end EDP079

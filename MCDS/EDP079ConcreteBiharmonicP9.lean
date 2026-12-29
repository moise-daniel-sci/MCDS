module

public import MCDS.EDP079MasterSESInstanceP8
public import MCDS.EDP079BiharmonicModesP9
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

@[expose] public section

open Filter Topology MeasureTheory Set Real
open scoped Real InnerProductSpace

namespace EDP079

/-- Characteristic function `g(y) = cosh(y) * cos(y) - 1` whose positive roots give the
clamped beam wavenumbers `β_k = y_k / L`. -/
noncomputable def clampedCharFn (y : ℝ) : ℝ := Real.cosh y * Real.cos y - 1

theorem continuous_clampedCharFn : Continuous clampedCharFn :=
  (Real.continuous_cosh.mul Real.continuous_cos).sub continuous_const

/-- On each interval `[(2k + 3/2)π, (2k + 2)π]`, `cosh(y) cos(y) - 1` changes sign from `-1`
to `cosh((2k + 2)π) - 1 > 0`, yielding a strict interior root `y_k`. -/
theorem exists_clamped_root_in_band (k : ℕ) :
    ∃ y ∈ Set.Ioo ((2 * (k : ℝ) + 3 / 2) * Real.pi) ((2 * (k : ℝ) + 2) * Real.pi),
      clampedCharFn y = 0 := by
  set a : ℝ := (2 * (k : ℝ) + 3 / 2) * Real.pi
  set b : ℝ := (2 * (k : ℝ) + 2) * Real.pi
  have hab : a < b := by
    dsimp [a, b]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith [Real.pi_pos]
  have hcos_a : Real.cos a = 0 := by
    have ha_eq : a = (2 * (k : ℝ) + 1) * Real.pi + Real.pi / 2 := by dsimp [a]; ring
    rw [ha_eq, Real.cos_add_pi_div_two]
    have hsin : Real.sin ((2 * (k : ℝ) + 1) * Real.pi) = 0 := by
      have h1 : (2 * (k : ℝ) + 1) * Real.pi = ((2 * k + 1 : ℕ) : ℝ) * Real.pi := by
        push_cast; ring
      rw [h1]
      exact Real.sin_nat_mul_pi (2 * k + 1)
    linarith
  have hcos_b : Real.cos b = 1 := by
    have hb_eq : b = ((2 * k + 2 : ℕ) : ℝ) * Real.pi := by dsimp [b]; push_cast; ring
    rw [hb_eq, Real.cos_nat_mul_pi]
    have heven : Even (2 * k + 2) := ⟨k + 1, by ring⟩
    simp [heven.neg_one_pow]
  have hb_pos : 0 < b := by
    dsimp [b]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith [Real.pi_pos]
  have hfa : clampedCharFn a < 0 := by
    dsimp [clampedCharFn]
    rw [hcos_a]
    norm_num
  have hfb : 0 < clampedCharFn b := by
    dsimp [clampedCharFn]
    rw [hcos_b, mul_one, sub_pos]
    exact Real.one_lt_cosh.mpr hb_pos.ne'
  have hmem : (0 : ℝ) ∈ Set.Icc (clampedCharFn a) (clampedCharFn b) :=
    ⟨le_of_lt hfa, le_of_lt hfb⟩
  obtain ⟨y, hy_mem, hy_eq⟩ :=
    intermediate_value_Icc hab.le continuous_clampedCharFn.continuousOn hmem
  refine ⟨y, ⟨lt_of_le_of_ne hy_mem.1 ?_, lt_of_le_of_ne hy_mem.2 ?_⟩, hy_eq⟩
  · intro h; rw [← h] at hy_eq; linarith
  · intro h; rw [h] at hy_eq; linarith

/-- Dimensionless clamped roots in increasing order, alternating between the
    two root intervals adjacent to each positive multiple of `2π`. -/
noncomputable def clampedDimlessRoot (k : ℕ) : ℝ :=
  edp079P9Root k

/-- Even-indexed roots occupy the interval immediately to the left of `2π(m+1)`. -/
theorem clampedDimlessRoot_even (m : ℕ) :
    clampedDimlessRoot (2 * m) ∈
      Set.Ioo (2 * Real.pi * ((m : ℝ) + 1) - Real.pi / 2)
        (2 * Real.pi * ((m : ℝ) + 1)) := by
  simpa [clampedDimlessRoot] using edp079P9Root_even m

/-- Odd-indexed roots occupy the interval immediately to the right of `2π(m+1)`. -/
theorem clampedDimlessRoot_odd (m : ℕ) :
    clampedDimlessRoot (2 * m + 1) ∈
      Set.Ioo (2 * Real.pi * ((m : ℝ) + 1))
        (2 * Real.pi * ((m : ℝ) + 1) + Real.pi / 2) := by
  simpa [clampedDimlessRoot] using edp079P9Root_odd m

/-- Uniform bounds for the alternating positive-root enumeration. -/
theorem clampedDimlessRoot_bounds (k : ℕ) :
    Real.pi * ((k : ℝ) + 1) < clampedDimlessRoot k ∧
      clampedDimlessRoot k < Real.pi * ((k : ℝ) + 2) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · have h := edp079P9Root_even m
    constructor <;> dsimp [clampedDimlessRoot] <;> push_cast <;>
      nlinarith [h.1, h.2, Real.pi_pos]
  · have h := edp079P9Root_odd m
    constructor <;> dsimp [clampedDimlessRoot] <;> push_cast <;>
      nlinarith [h.1, h.2, Real.pi_pos]

/-- The first selected root lies strictly between `3π/2` and `2π`. -/
theorem clampedDimlessRoot_zero_bounds :
    3 / 2 * Real.pi < clampedDimlessRoot 0 ∧
      clampedDimlessRoot 0 < 2 * Real.pi := by
  have h := edp079P9Root_even 0
  constructor <;> dsimp [clampedDimlessRoot] <;> norm_num at h ⊢ <;>
    nlinarith [h.1, h.2, Real.pi_pos]

theorem clampedDimlessRoot_spec (k : ℕ) :
    Real.cosh (clampedDimlessRoot k) * Real.cos (clampedDimlessRoot k) = 1 := by
  dsimp [clampedDimlessRoot]
  nlinarith [edp079P9Root_spec k]

/-- Derivative of the clamped characteristic function. -/
theorem hasDerivAt_clampedCharFn (x : ℝ) :
    HasDerivAt clampedCharFn
      (Real.sinh x * Real.cos x - Real.cosh x * Real.sin x) x := by
  have h := (Real.hasDerivAt_cosh x).mul (Real.hasDerivAt_cos x)
  convert h.sub_const 1 using 1
  · funext y
    simp [clampedCharFn]
  · ring

/-- The characteristic function is strictly increasing on each interval
    used to choose a positive clamped root. -/
theorem clampedCharFn_strictMonoOn_band (k : ℕ) :
    StrictMonoOn clampedCharFn
      (Set.Icc ((2 * (k : ℝ) + 3 / 2) * Real.pi)
        ((2 * (k : ℝ) + 2) * Real.pi)) := by
  let a := (2 * (k : ℝ) + 3 / 2) * Real.pi
  let b := (2 * (k : ℝ) + 2) * Real.pi
  refine strictMonoOn_of_deriv_pos (convex_Icc a b)
    (by simpa [a, b] using continuous_clampedCharFn.continuousOn) ?_
  intro x hx
  have hxband : x ∈ Set.Ioo a b := by
    simpa [interior_Icc] using hx
  let n : ℕ := k + 1
  let t : ℝ := x - (n : ℝ) * (2 * Real.pi)
  have hn : (n : ℝ) = (k : ℝ) + 1 := by simp [n]
  have hlow : -(Real.pi / 2) < t := by
    have hxlo := hxband.1
    dsimp [a] at hxlo
    dsimp [t]
    rw [hn]
    nlinarith [hxlo, Real.pi_pos]
  have hup : t < 0 := by
    have hxhi := hxband.2
    dsimp [b] at hxhi
    dsimp [t]
    rw [hn]
    nlinarith [hxhi, Real.pi_pos]
  have hxshift : x = t + (n : ℝ) * (2 * Real.pi) := by
    dsimp [t]
    ring
  have hsin : Real.sin x = Real.sin t := by
    rw [hxshift, Real.sin_add_nat_mul_two_pi]
  have hcos : Real.cos x = Real.cos t := by
    rw [hxshift, Real.cos_add_nat_mul_two_pi]
  have hsinNeg : Real.sin x < 0 := by
    rw [hsin]
    exact Real.sin_neg_of_neg_of_neg_pi_lt hup (by linarith [hlow, Real.pi_pos])
  have hcosPos : 0 < Real.cos x := by
    rw [hcos]
    exact Real.cos_pos_of_mem_Ioo ⟨hlow, by linarith [hup, Real.pi_pos]⟩
  have hxPos : 0 < x := by
    have haPos : 0 < a := by
      dsimp [a]
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith [Real.pi_pos]
    exact lt_trans haPos hxband.1
  rw [(hasDerivAt_clampedCharFn x).deriv]
  exact sub_pos.mpr <| by
    have hsinh : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hxPos
    have hcosh : 0 < Real.cosh x := Real.cosh_pos x
    nlinarith [mul_pos hsinh hcosPos, mul_neg_of_pos_of_neg hcosh hsinNeg]

/-- The positive clamped characteristic root is unique within its selected band. -/
theorem clampedCharFn_root_unique_in_band (k : ℕ) {x y : ℝ}
    (hx : x ∈ Set.Ioo ((2 * (k : ℝ) + 3 / 2) * Real.pi)
      ((2 * (k : ℝ) + 2) * Real.pi))
    (hy : y ∈ Set.Ioo ((2 * (k : ℝ) + 3 / 2) * Real.pi)
      ((2 * (k : ℝ) + 2) * Real.pi))
    (hfx : clampedCharFn x = 0) (hfy : clampedCharFn y = 0) : x = y := by
  have hstrict := clampedCharFn_strictMonoOn_band k
  have hxIcc : x ∈ Set.Icc
      ((2 * (k : ℝ) + 3 / 2) * Real.pi)
      ((2 * (k : ℝ) + 2) * Real.pi) := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
  have hyIcc : y ∈ Set.Icc
      ((2 * (k : ℝ) + 3 / 2) * Real.pi)
      ((2 * (k : ℝ) + 2) * Real.pi) := ⟨le_of_lt hy.1, le_of_lt hy.2⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · have hlt := hstrict hxIcc hyIcc hxy
    rw [hfx, hfy] at hlt
    exact (lt_irrefl 0) hlt
  · have hlt := hstrict hyIcc hxIcc hyx
    rw [hfx, hfy] at hlt
    exact (lt_irrefl 0) hlt

/-- A root in a left-hand band is the corresponding even-indexed root. -/
theorem clampedCharFn_left_root_eq (m : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (2 * Real.pi * ((m : ℝ) + 1) - Real.pi / 2)
      (2 * Real.pi * ((m : ℝ) + 1)))
    (hroot : clampedCharFn x = 0) :
    x = clampedDimlessRoot (2 * m) := by
  have hband (z : ℝ) :
      z ∈ Set.Ioo (2 * Real.pi * ((m : ℝ) + 1) - Real.pi / 2)
          (2 * Real.pi * ((m : ℝ) + 1)) ↔
        z ∈ Set.Ioo ((2 * (m : ℝ) + 3 / 2) * Real.pi)
          ((2 * (m : ℝ) + 2) * Real.pi) := by
    constructor <;> intro hz <;> constructor <;> nlinarith [hz.1, hz.2]
  apply clampedCharFn_root_unique_in_band m (hband x |>.mp hx)
    (hband _ |>.mp (clampedDimlessRoot_even m)) hroot
  dsimp [clampedCharFn]
  rw [clampedDimlessRoot_spec]
  ring

private theorem clampedPhase_strictMono :
    StrictMonoOn (fun x : ℝ => x - Real.arctan (Real.sinh x)) (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    (((continuous_id.sub (Real.continuous_arctan.comp Real.continuous_sinh))).continuousOn)
  intro x hx
  have hxpos : 0 < x := by simpa only [interior_Ici, mem_Ioi] using hx
  have hcosh : 1 < Real.cosh x := Real.one_lt_cosh.mpr hxpos.ne'
  have hderiv : HasDerivAt (fun x : ℝ => x - Real.arctan (Real.sinh x))
      (1 - 1 / Real.cosh x) x := by
    have hd := (hasDerivAt_id x).sub
      ((Real.hasDerivAt_arctan (Real.sinh x)).comp x (Real.hasDerivAt_sinh x))
    have heq : 1 + Real.sinh x ^ 2 = Real.cosh x ^ 2 := by
      nlinarith [Real.cosh_sq_sub_sinh_sq x]
    convert hd using 1
    · rfl
    · rw [heq]
      field_simp
  change 0 < deriv (fun x : ℝ => x - Real.arctan (Real.sinh x)) x
  rw [hderiv.deriv]
  exact sub_pos.mpr ((div_lt_one (by linarith : 0 < Real.cosh x)).2 hcosh)

private theorem clampedCharFn_tan_eq_sinh {x : ℝ} (hxpos : 0 < x)
    (hspos : 0 < Real.sin x) (hcpos : 0 < Real.cos x)
    (hroot : clampedCharFn x = 0) : Real.tan x = Real.sinh x := by
  have hshpos : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hxpos
  have hchpos : 0 < Real.cosh x := Real.cosh_pos x
  have hprod : Real.cosh x * Real.cos x = 1 := by
    dsimp [clampedCharFn] at hroot
    linarith
  have hsq : (Real.sin x * Real.cosh x) ^ 2 = Real.sinh x ^ 2 := by
    have htrig := Real.sin_sq_add_cos_sq x
    have hhyp := Real.cosh_sq_sub_sinh_sq x
    nlinarith [sq_nonneg (Real.cosh x * Real.cos x - 1)]
  have hsinch : Real.sin x * Real.cosh x = Real.sinh x := by
    nlinarith [mul_pos hspos hchpos]
  rw [Real.tan_eq_sin_div_cos]
  apply (div_eq_iff hcpos.ne').2
  nlinarith [hprod, hsinch]

private theorem clampedCharFn_right_root_phase (m : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (2 * Real.pi * ((m : ℝ) + 1))
      (2 * Real.pi * ((m : ℝ) + 1) + Real.pi / 2))
    (hroot : clampedCharFn x = 0) :
    x - Real.arctan (Real.sinh x) = 2 * Real.pi * ((m : ℝ) + 1) := by
  let n : ℕ := m + 1
  let t : ℝ := x - (n : ℝ) * (2 * Real.pi)
  have hn : (n : ℝ) = (m : ℝ) + 1 := by simp [n]
  have ht0 : 0 < t := by dsimp [t]; rw [hn]; nlinarith [hx.1]
  have ht1 : t < Real.pi / 2 := by dsimp [t]; rw [hn]; nlinarith [hx.2]
  have hshift : x = t + (n : ℝ) * (2 * Real.pi) := by dsimp [t]; ring
  have hsin : Real.sin x = Real.sin t := by rw [hshift, Real.sin_add_nat_mul_two_pi]
  have hcos : Real.cos x = Real.cos t := by rw [hshift, Real.cos_add_nat_mul_two_pi]
  have hspos : 0 < Real.sin x := by
    rw [hsin]
    exact Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos])
  have hcpos : 0 < Real.cos x := by
    rw [hcos]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [ht0, Real.pi_pos], ht1⟩
  have hxpos : 0 < x := by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith [hx.1, Real.pi_pos]
  have htan : Real.tan t = Real.sinh x := by
    rw [Real.tan_eq_sin_div_cos, ← hsin, ← hcos, ← Real.tan_eq_sin_div_cos]
    exact clampedCharFn_tan_eq_sinh hxpos hspos hcpos hroot
  have hphase : Real.arctan (Real.sinh x) = t := by
    rw [← htan, Real.arctan_tan (by linarith [ht0, Real.pi_pos]) ht1]
  rw [hphase]
  dsimp [t]
  rw [hn]
  ring

/-- The characteristic equation has at most one root in each right-hand band. -/
theorem clampedCharFn_root_unique_in_right_band (m : ℕ) {x y : ℝ}
    (hx : x ∈ Set.Ioo (2 * Real.pi * ((m : ℝ) + 1))
      (2 * Real.pi * ((m : ℝ) + 1) + Real.pi / 2))
    (hy : y ∈ Set.Ioo (2 * Real.pi * ((m : ℝ) + 1))
      (2 * Real.pi * ((m : ℝ) + 1) + Real.pi / 2))
    (hfx : clampedCharFn x = 0) (hfy : clampedCharFn y = 0) : x = y := by
  apply clampedPhase_strictMono.injOn
  · have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    change 0 ≤ x
    nlinarith [hx.1, Real.pi_pos]
  · have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    change 0 ≤ y
    nlinarith [hy.1, Real.pi_pos]
  · change x - Real.arctan (Real.sinh x) = y - Real.arctan (Real.sinh y)
    rw [clampedCharFn_right_root_phase m hx hfx, clampedCharFn_right_root_phase m hy hfy]

/-- A root in a right-hand band is the corresponding odd-indexed root. -/
theorem clampedCharFn_right_root_eq (m : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (2 * Real.pi * ((m : ℝ) + 1))
      (2 * Real.pi * ((m : ℝ) + 1) + Real.pi / 2))
    (hroot : clampedCharFn x = 0) :
    x = clampedDimlessRoot (2 * m + 1) := by
  apply clampedCharFn_root_unique_in_right_band m hx (clampedDimlessRoot_odd m) hroot
  dsimp [clampedCharFn]
  rw [clampedDimlessRoot_spec]
  ring

private theorem clampedCharFn_root_periodic_band {x : ℝ}
    (hroot : clampedCharFn x = 0) :
    ∃ z : ℤ, x - (z : ℝ) * (2 * Real.pi) ∈
      Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  let θ : Real.Angle := x
  let t : ℝ := θ.toReal
  have hcos : 0 < Real.cos x := by
    have hprod : Real.cosh x * Real.cos x = 1 := by
      dsimp [clampedCharFn] at hroot
      linarith
    have hch := Real.cosh_pos x
    nlinarith
  have hcosAngle : 0 < Real.Angle.cos θ := by
    simpa [θ] using hcos
  have ht : |t| < Real.pi / 2 :=
    Real.Angle.cos_pos_iff_abs_toReal_lt_pi_div_two.mp hcosAngle
  have heq : ((x - t : ℝ) : Real.Angle) = 0 := by
    rw [Real.Angle.coe_sub]
    change θ - (t : Real.Angle) = 0
    rw [Real.Angle.coe_toReal]
    simp
  obtain ⟨z, hz⟩ := Real.Angle.coe_eq_zero_iff.mp heq
  refine ⟨z, ?_⟩
  have hxt : x - (z : ℝ) * (2 * Real.pi) = t := by
    rw [zsmul_eq_mul] at hz
    linarith
  rw [hxt]
  exact abs_lt.mp ht

private theorem clampedCharFn_no_first_root {x : ℝ} (hxpos : 0 < x)
    (hxupper : x < Real.pi / 2) (hroot : clampedCharFn x = 0) : False := by
  have hspos : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hxpos (by linarith [Real.pi_pos])
  have hcpos : 0 < Real.cos x :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hxpos, Real.pi_pos], hxupper⟩
  have htan := clampedCharFn_tan_eq_sinh hxpos hspos hcpos hroot
  have hphase : Real.arctan (Real.sinh x) = x := by
    rw [← htan, Real.arctan_tan (by linarith [hxpos, Real.pi_pos]) hxupper]
  have hstrict := clampedPhase_strictMono (show (0 : ℝ) ∈ Set.Ici 0 by simp)
    (show x ∈ Set.Ici 0 from hxpos.le) hxpos
  change 0 - Real.arctan (Real.sinh 0) < x - Real.arctan (Real.sinh x) at hstrict
  rw [Real.sinh_zero, Real.arctan_zero, sub_zero, hphase, sub_self] at hstrict
  exact (lt_irrefl 0) hstrict

/-- Every strictly positive root of the clamped characteristic equation occurs
    in the alternating root sequence. -/
theorem clampedCharFn_positive_root_exhaustive {x : ℝ} (hxpos : 0 < x)
    (hroot : clampedCharFn x = 0) : ∃ k : ℕ, x = clampedDimlessRoot k := by
  obtain ⟨z, hz⟩ := clampedCharFn_root_periodic_band hroot
  have hznonneg : 0 ≤ z := by
    by_contra hn
    have hzi : z ≤ -1 := by omega
    have hzr : (z : ℝ) ≤ -1 := by exact_mod_cast hzi
    nlinarith [hz.2, Real.pi_pos]
  have hzpos : 0 < z := by
    by_contra hn
    have hz0 : z = 0 := by omega
    subst z
    have hxupper : x < Real.pi / 2 := by simpa using hz.2
    exact clampedCharFn_no_first_root hxpos hxupper hroot
  let n : ℕ := z.toNat
  have hnpos : 0 < n := by
    dsimp [n]
    omega
  have hncast : (n : ℝ) = (z : ℝ) := by
    dsimp [n]
    exact_mod_cast (Int.toNat_of_nonneg hznonneg)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hnpos)
  have hzcast : (z : ℝ) = (m : ℝ) + 1 := by
    rw [← hncast, hm]
    push_cast
    ring
  have hband : x ∈ Set.Ioo
      (2 * Real.pi * ((m : ℝ) + 1) - Real.pi / 2)
      (2 * Real.pi * ((m : ℝ) + 1) + Real.pi / 2) := by
    rw [hzcast] at hz
    constructor <;> nlinarith [hz.1, hz.2]
  let center : ℝ := 2 * Real.pi * ((m : ℝ) + 1)
  have hcenterNe : x ≠ center := by
    intro heq
    have hcoscenter : Real.cos center = 1 := by
      have h := Real.cos_nat_mul_two_pi (m + 1)
      convert h using 1
      dsimp [center]
      push_cast
      ring
    have hch : 1 < Real.cosh x := Real.one_lt_cosh.mpr hxpos.ne'
    have hprod : Real.cosh x * Real.cos x = 1 := by
      dsimp [clampedCharFn] at hroot
      linarith
    rw [heq, hcoscenter] at hprod
    rw [heq] at hch
    linarith
  rcases lt_or_gt_of_ne hcenterNe with hleft | hright
  · refine ⟨2 * m, clampedCharFn_left_root_eq m ?_ hroot⟩
    exact ⟨hband.1, hleft⟩
  · refine ⟨2 * m + 1, clampedCharFn_right_root_eq m ?_ hroot⟩
    exact ⟨hright, hband.2⟩

theorem clampedDimlessRoot_pos (k : ℕ) : 0 < clampedDimlessRoot k := by
  have hbase : 0 < Real.pi * ((k : ℝ) + 1) := by positivity
  exact lt_trans hbase (clampedDimlessRoot_bounds k).1

theorem clampedDimlessRoot_strictMono : StrictMono clampedDimlessRoot := by
  exact edp079P9Root_strictMono

theorem clampedDimlessRoot_tendsto : Tendsto clampedDimlessRoot atTop atTop := by
  exact edp079P9Root_tendsto

/-- Physical wavenumber `β_k = y_k / L > 0` and eigenvalue `λ_k = β_k^4 > 0`. -/
noncomputable def clampedBeta (L : ℝ) (k : ℕ) : ℝ := clampedDimlessRoot k / L

noncomputable def clampedEigenvalue (L : ℝ) (k : ℕ) : ℝ := (clampedBeta L k) ^ 4

/-- Every positive wavenumber satisfying the clamped characteristic equation
    on an interval of positive length is one of the `clampedBeta` values. -/
theorem clampedBeta_exhaustive {L β : ℝ} (hL : 0 < L) (hβ : 0 < β)
    (hroot : clampedCharFn (β * L) = 0) : ∃ k : ℕ, β = clampedBeta L k := by
  obtain ⟨k, hk⟩ :=
    clampedCharFn_positive_root_exhaustive (mul_pos hβ hL) hroot
  refine ⟨k, ?_⟩
  dsimp [clampedBeta]
  rw [← hk, mul_div_cancel_right₀ _ hL.ne']

theorem clampedBeta_pos {L : ℝ} (hL : 0 < L) (k : ℕ) : 0 < clampedBeta L k :=
  div_pos (clampedDimlessRoot_pos k) hL

theorem clampedEigenvalue_pos {L : ℝ} (hL : 0 < L) (k : ℕ) : 0 < clampedEigenvalue L k :=
  pow_pos (clampedBeta_pos hL k) 4

theorem clampedEigenvalue_strictMono {L : ℝ} (hL : 0 < L) :
    StrictMono (clampedEigenvalue L) := by
  intro i j hij
  have h1 : clampedBeta L i < clampedBeta L j :=
    div_lt_div_of_pos_right (clampedDimlessRoot_strictMono hij) hL
  exact pow_lt_pow_left₀ h1 (clampedBeta_pos hL i).le (by decide)

theorem clampedEigenvalue_tendsto {L : ℝ} (hL : 0 < L) :
    Tendsto (clampedEigenvalue L) atTop atTop := by
  have hb : Tendsto (clampedBeta L) atTop atTop :=
    clampedDimlessRoot_tendsto.atTop_div_const hL
  exact (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp hb

/-- Modal aspect ratio `σ_k = (cosh y_k - cos y_k) / (sinh y_k - sin y_k)`. -/
noncomputable def clampedSigma (k : ℕ) : ℝ :=
  let y := clampedDimlessRoot k
  (Real.cosh y - Real.cos y) / (Real.sinh y - Real.sin y)

/-- A nonzero linear combination of the two left-clamped profiles that also
    satisfies the right boundary conditions has one of the enumerated roots
    and the corresponding modal coefficient. -/
theorem clamped_boundary_coefficients_classification {y A B : ℝ} (hy : 0 < y)
    (hnonzero : A ≠ 0 ∨ B ≠ 0)
    (hvalue : A * (Real.cosh y - Real.cos y) +
      B * (Real.sinh y - Real.sin y) = 0)
    (hslope : A * (Real.sinh y + Real.sin y) +
      B * (Real.cosh y - Real.cos y) = 0) :
    ∃ k : ℕ, y = clampedDimlessRoot k ∧ B = -A * clampedSigma k := by
  have hdenpos : 0 < Real.sinh y - Real.sin y := by
    linarith [edp079P9_sin_sub_sinh_neg hy]
  have hA : A ≠ 0 := by
    intro hA0
    have hB : B = 0 := by
      rw [hA0, zero_mul, zero_add] at hvalue
      exact (mul_eq_zero.mp hvalue).resolve_right hdenpos.ne'
    exact hnonzero.elim (fun h => h hA0) (fun h => h hB)
  have hdet : (Real.cosh y - Real.cos y) ^ 2 -
      (Real.sinh y - Real.sin y) * (Real.sinh y + Real.sin y) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hA
    calc
      A * ((Real.cosh y - Real.cos y) ^ 2 -
          (Real.sinh y - Real.sin y) * (Real.sinh y + Real.sin y)) =
        (Real.cosh y - Real.cos y) *
            (A * (Real.cosh y - Real.cos y) +
              B * (Real.sinh y - Real.sin y)) -
          (Real.sinh y - Real.sin y) *
            (A * (Real.sinh y + Real.sin y) +
              B * (Real.cosh y - Real.cos y)) := by ring
      _ = 0 := by rw [hvalue, hslope]; ring
  have hroot : clampedCharFn y = 0 := by
    dsimp [clampedCharFn]
    nlinarith [Real.sin_sq_add_cos_sq y, Real.cosh_sq_sub_sinh_sq y]
  obtain ⟨k, hk⟩ := clampedCharFn_positive_root_exhaustive hy hroot
  refine ⟨k, hk, ?_⟩
  have hden : Real.sinh y - Real.sin y ≠ 0 := hdenpos.ne'
  dsimp [clampedSigma]
  rw [← hk, ← mul_div_assoc]
  apply (eq_div_iff hden).mpr
  nlinarith [hvalue]

theorem clamped_sinh_sub_sin_pos (k : ℕ) :
    0 < Real.sinh (clampedDimlessRoot k) - Real.sin (clampedDimlessRoot k) := by
  set y := clampedDimlessRoot k
  have hy : 0 < y := clampedDimlessRoot_pos k
  have h1 : y < Real.sinh y := by
    have hy2 : 2 < y := by
      have hlow := (clampedDimlessRoot_bounds k).1
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith [Real.pi_gt_three]
    have hexp : 1 + y + y ^ 2 / 2 ≤ Real.exp y := by
      simpa [Finset.sum_range_succ, Nat.factorial] using Real.sum_le_exp_of_nonneg hy.le 3
    have hexp2 : Real.exp (-y) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hy)
    rw [Real.sinh_eq]
    nlinarith
  have h2 : Real.sin y ≤ y := Real.sin_le hy.le
  linarith

/-- Unnormalized clamped biharmonic eigenfunction `ψ_k(x)` and its derivatives up to order 4. -/
noncomputable def clampedRawPhi (L : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  Real.cosh (clampedBeta L k * x) - Real.cos (clampedBeta L k * x) -
    clampedSigma k * (Real.sinh (clampedBeta L k * x) - Real.sin (clampedBeta L k * x))

noncomputable def clampedRawPhiX (L : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  clampedBeta L k *
    (Real.sinh (clampedBeta L k * x) + Real.sin (clampedBeta L k * x) -
      clampedSigma k * (Real.cosh (clampedBeta L k * x) - Real.cos (clampedBeta L k * x)))

noncomputable def clampedRawPhiXX (L : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  clampedBeta L k ^ 2 *
    (Real.cosh (clampedBeta L k * x) + Real.cos (clampedBeta L k * x) -
      clampedSigma k * (Real.sinh (clampedBeta L k * x) + Real.sin (clampedBeta L k * x)))

noncomputable def clampedRawPhiXXX (L : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  clampedBeta L k ^ 3 *
    (Real.sinh (clampedBeta L k * x) - Real.sin (clampedBeta L k * x) -
      clampedSigma k * (Real.cosh (clampedBeta L k * x) + Real.cos (clampedBeta L k * x)))

noncomputable def clampedRawPhiXXXX (L : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  clampedEigenvalue L k * clampedRawPhi L k x

theorem hasDerivAt_clampedRawPhi (L : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (clampedRawPhi L k) (clampedRawPhiX L k x) x := by
  set β := clampedBeta L k
  set σ := clampedSigma k
  have hlin : HasDerivAt (fun t => β * t) β x := by
    simpa using (hasDerivAt_id x).const_mul β
  have hcosh : HasDerivAt (fun t => Real.cosh (β * t)) (Real.sinh (β * x) * β) x :=
    (Real.hasDerivAt_cosh (β * x)).comp x hlin
  have hcos : HasDerivAt (fun t => Real.cos (β * t)) (-Real.sin (β * x) * β) x :=
    (Real.hasDerivAt_cos (β * x)).comp x hlin
  have hsinh : HasDerivAt (fun t => Real.sinh (β * t)) (Real.cosh (β * x) * β) x :=
    (Real.hasDerivAt_sinh (β * x)).comp x hlin
  have hsin : HasDerivAt (fun t => Real.sin (β * t)) (Real.cos (β * x) * β) x :=
    (Real.hasDerivAt_sin (β * x)).comp x hlin
  have hcomb := (hcosh.sub hcos).sub ((hsinh.sub hsin).const_mul σ)
  have hd :
      Real.sinh (β * x) * β - -Real.sin (β * x) * β - σ * (Real.cosh (β * x) * β - Real.cos (β * x) * β) =
        clampedRawPhiX L k x := by
    dsimp [clampedRawPhiX, β, σ]
    ring
  rw [← hd]
  exact hcomb

theorem hasDerivAt_clampedRawPhiX (L : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (clampedRawPhiX L k) (clampedRawPhiXX L k x) x := by
  set β := clampedBeta L k
  set σ := clampedSigma k
  have hlin : HasDerivAt (fun t => β * t) β x := by
    simpa using (hasDerivAt_id x).const_mul β
  have hsinh : HasDerivAt (fun t => Real.sinh (β * t)) (Real.cosh (β * x) * β) x :=
    (Real.hasDerivAt_sinh (β * x)).comp x hlin
  have hsin : HasDerivAt (fun t => Real.sin (β * t)) (Real.cos (β * x) * β) x :=
    (Real.hasDerivAt_sin (β * x)).comp x hlin
  have hcosh : HasDerivAt (fun t => Real.cosh (β * t)) (Real.sinh (β * x) * β) x :=
    (Real.hasDerivAt_cosh (β * x)).comp x hlin
  have hcos : HasDerivAt (fun t => Real.cos (β * t)) (-Real.sin (β * x) * β) x :=
    (Real.hasDerivAt_cos (β * x)).comp x hlin
  have hcomb := ((hsinh.add hsin).sub ((hcosh.sub hcos).const_mul σ)).const_mul β
  have hd :
      β * (Real.cosh (β * x) * β + Real.cos (β * x) * β -
        σ * (Real.sinh (β * x) * β - -Real.sin (β * x) * β)) =
        clampedRawPhiXX L k x := by
    dsimp [clampedRawPhiXX, β, σ]
    ring
  rw [← hd]
  exact hcomb

theorem hasDerivAt_clampedRawPhiXX (L : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (clampedRawPhiXX L k) (clampedRawPhiXXX L k x) x := by
  set β := clampedBeta L k
  set σ := clampedSigma k
  have hlin : HasDerivAt (fun t => β * t) β x := by
    simpa using (hasDerivAt_id x).const_mul β
  have hcosh : HasDerivAt (fun t => Real.cosh (β * t)) (Real.sinh (β * x) * β) x :=
    (Real.hasDerivAt_cosh (β * x)).comp x hlin
  have hcos : HasDerivAt (fun t => Real.cos (β * t)) (-Real.sin (β * x) * β) x :=
    (Real.hasDerivAt_cos (β * x)).comp x hlin
  have hsinh : HasDerivAt (fun t => Real.sinh (β * t)) (Real.cosh (β * x) * β) x :=
    (Real.hasDerivAt_sinh (β * x)).comp x hlin
  have hsin : HasDerivAt (fun t => Real.sin (β * t)) (Real.cos (β * x) * β) x :=
    (Real.hasDerivAt_sin (β * x)).comp x hlin
  have hcomb := ((hcosh.add hcos).sub ((hsinh.add hsin).const_mul σ)).const_mul (β ^ 2)
  have hd :
      β ^ 2 * (Real.sinh (β * x) * β + -Real.sin (β * x) * β -
        σ * (Real.cosh (β * x) * β + Real.cos (β * x) * β)) =
        clampedRawPhiXXX L k x := by
    dsimp [clampedRawPhiXXX, β, σ]
    ring
  rw [← hd]
  exact hcomb

theorem hasDerivAt_clampedRawPhiXXX (L : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (clampedRawPhiXXX L k) (clampedRawPhiXXXX L k x) x := by
  set β := clampedBeta L k
  set σ := clampedSigma k
  have hlin : HasDerivAt (fun t => β * t) β x := by
    simpa using (hasDerivAt_id x).const_mul β
  have hsinh : HasDerivAt (fun t => Real.sinh (β * t)) (Real.cosh (β * x) * β) x :=
    (Real.hasDerivAt_sinh (β * x)).comp x hlin
  have hsin : HasDerivAt (fun t => Real.sin (β * t)) (Real.cos (β * x) * β) x :=
    (Real.hasDerivAt_sin (β * x)).comp x hlin
  have hcosh : HasDerivAt (fun t => Real.cosh (β * t)) (Real.sinh (β * x) * β) x :=
    (Real.hasDerivAt_cosh (β * x)).comp x hlin
  have hcos : HasDerivAt (fun t => Real.cos (β * t)) (-Real.sin (β * x) * β) x :=
    (Real.hasDerivAt_cos (β * x)).comp x hlin
  have hcomb := ((hsinh.sub hsin).sub ((hcosh.add hcos).const_mul σ)).const_mul (β ^ 3)
  have hd :
      β ^ 3 * (Real.cosh (β * x) * β - Real.cos (β * x) * β -
        σ * (Real.sinh (β * x) * β + -Real.sin (β * x) * β)) =
        clampedRawPhiXXXX L k x := by
    dsimp [clampedRawPhiXXXX, clampedEigenvalue, clampedRawPhi, β, σ]
    ring
  rw [← hd]
  exact hcomb

theorem continuous_clampedRawPhi (L : ℝ) (k : ℕ) : Continuous (clampedRawPhi L k) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_clampedRawPhi L k x).continuousAt

theorem continuous_clampedRawPhiX (L : ℝ) (k : ℕ) : Continuous (clampedRawPhiX L k) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_clampedRawPhiX L k x).continuousAt

theorem continuous_clampedRawPhiXX (L : ℝ) (k : ℕ) : Continuous (clampedRawPhiXX L k) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_clampedRawPhiXX L k x).continuousAt

theorem continuous_clampedRawPhiXXX (L : ℝ) (k : ℕ) : Continuous (clampedRawPhiXXX L k) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_clampedRawPhiXXX L k x).continuousAt

theorem clampedRawPhi_zero_left (L : ℝ) (k : ℕ) : clampedRawPhi L k 0 = 0 := by
  simp [clampedRawPhi]

theorem clampedRawPhiX_zero_left (L : ℝ) (k : ℕ) : clampedRawPhiX L k 0 = 0 := by
  simp [clampedRawPhiX]

theorem clampedRawPhi_zero_right {L : ℝ} (hL : 0 < L) (k : ℕ) :
    clampedRawPhi L k L = 0 := by
  have hβL : clampedBeta L k * L = clampedDimlessRoot k := div_mul_cancel₀ _ hL.ne'
  have hden : Real.sinh (clampedDimlessRoot k) - Real.sin (clampedDimlessRoot k) ≠ 0 :=
    (clamped_sinh_sub_sin_pos k).ne'
  dsimp [clampedRawPhi, clampedSigma]
  rw [hβL]
  field_simp [hden]
  ring

theorem clampedRawPhiX_zero_right {L : ℝ} (hL : 0 < L) (k : ℕ) :
    clampedRawPhiX L k L = 0 := by
  have hβL : clampedBeta L k * L = clampedDimlessRoot k := div_mul_cancel₀ _ hL.ne'
  have hden : Real.sinh (clampedDimlessRoot k) - Real.sin (clampedDimlessRoot k) ≠ 0 :=
    (clamped_sinh_sub_sin_pos k).ne'
  have hroot := clampedDimlessRoot_spec k
  have hcosh_sq : Real.cosh (clampedDimlessRoot k) ^ 2 - Real.sinh (clampedDimlessRoot k) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq _
  have hcos_sq : Real.sin (clampedDimlessRoot k) ^ 2 + Real.cos (clampedDimlessRoot k) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  dsimp [clampedRawPhiX, clampedSigma]
  rw [hβL]
  field_simp [hden]
  rw [mul_zero]
  apply mul_eq_zero_of_right
  linear_combination -hcosh_sq - hcos_sq + 2 * hroot

/-- Nonzero L² norm squared of `ψ_k` on `[0, L]`, proved from `ψ_k''(0) = 2 β_k^2 > 0`. -/
noncomputable def clampedRawNormSq (L : ℝ) (k : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..L, (clampedRawPhi L k x) ^ 2

theorem clampedRawNormSq_pos {L : ℝ} (hL : 0 < L) (k : ℕ) :
    0 < clampedRawNormSq L k := by
  have hcont : Continuous (fun x => (clampedRawPhi L k x) ^ 2) :=
    (continuous_clampedRawPhi L k).pow 2
  have hnonneg : ∀ x ∈ Set.Icc (0 : ℝ) L, 0 ≤ (clampedRawPhi L k x) ^ 2 := fun x _ => sq_nonneg _
  have h0_ne : clampedRawPhiXX L k 0 ≠ 0 := by
    have hval : clampedRawPhiXX L k 0 = 2 * (clampedBeta L k) ^ 2 := by
      simp [clampedRawPhiXX]; ring
    rw [hval]
    have hβ := clampedBeta_pos hL k
    positivity
  have hnot_all_zero : ∃ x ∈ Set.Icc (0 : ℝ) L, 0 < (clampedRawPhi L k x) ^ 2 := by
    by_contra! hall
    have hzero : ∀ x ∈ Set.Icc (0 : ℝ) L, clampedRawPhi L k x = 0 := fun x hx =>
      sq_eq_zero_iff.mp (le_antisymm (hall x hx) (hnonneg x hx))
    have hderiv1 : ∀ x ∈ Set.Ioo (0 : ℝ) L, clampedRawPhiX L k x = 0 := by
      intro x hx
      have h_eq : Set.EqOn 0 (clampedRawPhi L k) (Set.Ioo 0 L) := fun y hy =>
        (hzero y (Set.Ioo_subset_Icc_self hy)).symm
      exact ((hasDerivAt_clampedRawPhi L k x).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) h_eq)).unique (hasDerivAt_const x (0 : ℝ))
    have hderiv1_Icc : ∀ x ∈ Set.Icc (0 : ℝ) L, clampedRawPhiX L k x = 0 := by
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0; exact clampedRawPhiX_zero_left L k
      · by_cases hxL : x = L
        · subst hxL; exact clampedRawPhiX_zero_right hL k
        · exact hderiv1 x ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), lt_of_le_of_ne hx.2 hxL⟩
    have hderiv2 : ∀ x ∈ Set.Ioo (0 : ℝ) L, clampedRawPhiXX L k x = 0 := by
      intro x hx
      have h_eq : Set.EqOn 0 (clampedRawPhiX L k) (Set.Ioo 0 L) := fun y hy =>
        (hderiv1_Icc y (Set.Ioo_subset_Icc_self hy)).symm
      exact ((hasDerivAt_clampedRawPhiX L k x).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) h_eq)).unique (hasDerivAt_const x (0 : ℝ))
    have hxx0 : clampedRawPhiXX L k 0 = 0 := by
      have hlim : Tendsto (clampedRawPhiXX L k) (𝓝[>] 0) (𝓝 (clampedRawPhiXX L k 0)) :=
        (continuous_clampedRawPhiXX L k).continuousWithinAt
      have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), clampedRawPhiXX L k x = 0 := by
        filter_upwards [Ioo_mem_nhdsGT hL] with x hx using hderiv2 x hx
      exact tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds
    exact h0_ne hxx0
  exact intervalIntegral.integral_pos hL hcont.continuousOn (fun x _ => sq_nonneg _) hnot_all_zero

/-- L²-normalized clamped biharmonic eigenfunction `φ_k = ψ_k / √(∫_0^L ψ_k^2)`. -/
noncomputable def clampedNormScale (L : ℝ) (k : ℕ) : ℝ :=
  (Real.sqrt (clampedRawNormSq L k))⁻¹

noncomputable def clampedPhi (L : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  clampedNormScale L k * clampedRawPhi L k x

noncomputable def clampedPhiX (L : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  clampedNormScale L k * clampedRawPhiX L k x

noncomputable def clampedPhiXX (L : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  clampedNormScale L k * clampedRawPhiXX L k x

noncomputable def clampedPhiXXX (L : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  clampedNormScale L k * clampedRawPhiXXX L k x

noncomputable def clampedPhiXXXX (L : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  clampedNormScale L k * clampedRawPhiXXXX L k x

/-- Quadruple integration by parts identity for two clamped biharmonic eigenmodes:
`∫_0^L φ_i'' φ_j'' = λ_i ∫_0^L φ_i φ_j`. -/
theorem clampedPhi_stiffness_eq_eigenvalue_mass {L : ℝ} (hL : 0 < L) (i j : ℕ) :
    (∫ x in (0 : ℝ)..L, clampedPhiXX L i x * clampedPhiXX L j x) =
      clampedEigenvalue L i * (∫ x in (0 : ℝ)..L, clampedPhi L i x * clampedPhi L j x) := by
  have hj_bc0 : clampedPhi L j 0 = 0 := by simp [clampedPhi, clampedRawPhi_zero_left]
  have hj_bcL : clampedPhi L j L = 0 := by simp [clampedPhi, clampedRawPhi_zero_right hL]
  have hjx_bc0 : clampedPhiX L j 0 = 0 := by simp [clampedPhiX, clampedRawPhiX_zero_left]
  have hjx_bcL : clampedPhiX L j L = 0 := by simp [clampedPhiX, clampedRawPhiX_zero_right hL]
  have hd_ixx : ∀ x, HasDerivAt (clampedPhiXX L i) (clampedPhiXXX L i x) x := fun x =>
    (hasDerivAt_clampedRawPhiXX L i x).const_mul _
  have hd_ixxx : ∀ x, HasDerivAt (clampedPhiXXX L i) (clampedPhiXXXX L i x) x := fun x =>
    (hasDerivAt_clampedRawPhiXXX L i x).const_mul _
  have hd_j : ∀ x, HasDerivAt (clampedPhi L j) (clampedPhiX L j x) x := fun x =>
    (hasDerivAt_clampedRawPhi L j x).const_mul _
  have hd_jx : ∀ x, HasDerivAt (clampedPhiX L j) (clampedPhiXX L j x) x := fun x =>
    (hasDerivAt_clampedRawPhiX L j x).const_mul _
  have c_ixxx : Continuous (clampedPhiXXX L i) :=
    continuous_const.mul (continuous_clampedRawPhiXXX L i)
  have c_ixxxx : Continuous (clampedPhiXXXX L i) :=
    continuous_const.mul (continuous_const.mul (continuous_clampedRawPhi L i))
  have c_jx : Continuous (clampedPhiX L j) :=
    continuous_const.mul (continuous_clampedRawPhiX L j)
  have c_jxx : Continuous (clampedPhiXX L j) :=
    continuous_const.mul (continuous_clampedRawPhiXX L j)
  have ibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := clampedPhiXXX L i) (v := clampedPhi L j)
    (u' := clampedPhiXXXX L i) (v' := clampedPhiX L j)
    (fun x _ => hd_ixxx x) (fun x _ => hd_j x)
    (c_ixxxx.intervalIntegrable 0 L) (c_jx.intervalIntegrable 0 L)
  have ibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := clampedPhiXX L i) (v := clampedPhiX L j)
    (u' := clampedPhiXXX L i) (v' := clampedPhiXX L j)
    (fun x _ => hd_ixx x) (fun x _ => hd_jx x)
    (c_ixxx.intervalIntegrable 0 L) (c_jxx.intervalIntegrable 0 L)
  rw [hj_bcL, hj_bc0, mul_zero, mul_zero, sub_zero] at ibp1
  rw [hjx_bcL, hjx_bc0, mul_zero, mul_zero, sub_zero] at ibp2
  have h4_eq : (fun x => clampedPhiXXXX L i x * clampedPhi L j x) =
      (fun x => clampedEigenvalue L i * (clampedPhi L i x * clampedPhi L j x)) := by
    ext x
    dsimp [clampedPhiXXXX, clampedRawPhiXXXX, clampedPhi]
    ring
  rw [h4_eq, intervalIntegral.integral_const_mul] at ibp1
  linarith

/-- The weak biharmonic eigen-identity for a clamped mode against every
regular clamped test, not only against another mode. -/
theorem clampedPhi_stiffness_eq_eigenvalue_regular_test {L : ℝ} (_hL : 0 < L)
    (i : ℕ) (ψ : EDP079RegularClampedTest L) :
    (∫ x in (0 : ℝ)..L, clampedPhiXX L i x * ψ.phixx x) =
      clampedEigenvalue L i *
        (∫ x in (0 : ℝ)..L, clampedPhi L i x * ψ.phi x) := by
  have hψ_bc0 : ψ.phi 0 = 0 := ψ.phi_zero_left
  have hψ_bcL : ψ.phi L = 0 := ψ.phi_zero_right
  have hψx_bc0 : ψ.phix 0 = 0 := ψ.phix_zero_left
  have hψx_bcL : ψ.phix L = 0 := ψ.phix_zero_right
  have hd_ixx : ∀ x, HasDerivAt (clampedPhiXX L i) (clampedPhiXXX L i x) x := fun x =>
    (hasDerivAt_clampedRawPhiXX L i x).const_mul _
  have hd_ixxx : ∀ x, HasDerivAt (clampedPhiXXX L i) (clampedPhiXXXX L i x) x := fun x =>
    (hasDerivAt_clampedRawPhiXXX L i x).const_mul _
  have c_ixxx : Continuous (clampedPhiXXX L i) :=
    continuous_const.mul (continuous_clampedRawPhiXXX L i)
  have c_ixxxx : Continuous (clampedPhiXXXX L i) :=
    continuous_const.mul (continuous_const.mul (continuous_clampedRawPhi L i))
  have hψphiInt : IntervalIntegrable ψ.phi volume 0 L :=
    ψ.phi_continuousOn.intervalIntegrable
  have hψxInt : IntervalIntegrable ψ.phix volume 0 L :=
    ψ.phix_continuousOn.intervalIntegrable
  have hψxxInt : IntervalIntegrable ψ.phixx volume 0 L :=
    ψ.phixx_continuousOn.intervalIntegrable
  have ibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := clampedPhiXXX L i) (v := ψ.phi)
    (u' := clampedPhiXXXX L i) (v' := ψ.phix)
    (fun x _ => hd_ixxx x) (fun x _ => ψ.hasDerivAt_phi x)
    (c_ixxxx.intervalIntegrable 0 L) hψxInt
  have ibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := clampedPhiXX L i) (v := ψ.phix)
    (u' := clampedPhiXXX L i) (v' := ψ.phixx)
    (fun x _ => hd_ixx x) (fun x _ => ψ.hasDerivAt_phix x)
    (c_ixxx.intervalIntegrable 0 L) hψxxInt
  rw [hψ_bcL, hψ_bc0, mul_zero, mul_zero, sub_zero] at ibp1
  rw [hψx_bcL, hψx_bc0, mul_zero, mul_zero, sub_zero] at ibp2
  have h4_eq : (fun x => clampedPhiXXXX L i x * ψ.phi x) =
      (fun x => clampedEigenvalue L i * (clampedPhi L i x * ψ.phi x)) := by
    ext x
    dsimp [clampedPhiXXXX, clampedRawPhiXXXX, clampedPhi]
    ring
  rw [h4_eq, intervalIntegral.integral_const_mul] at ibp1
  linarith

theorem clampedPhi_orthonormal {L : ℝ} (hL : 0 < L) (i j : ℕ) :
    (∫ x in (0 : ℝ)..L, clampedPhi L i x * clampedPhi L j x) = if i = j then 1 else 0 := by
  split_ifs with hij
  · subst hij
    have hnorm_pos := clampedRawNormSq_pos hL i
    have h_eq : (fun x => clampedPhi L i x * clampedPhi L i x) =
        (fun x => (clampedNormScale L i) ^ 2 * (clampedRawPhi L i x) ^ 2) := by
      ext x
      dsimp [clampedPhi]
      ring
    rw [h_eq, intervalIntegral.integral_const_mul]
    change (clampedNormScale L i) ^ 2 * clampedRawNormSq L i = 1
    dsimp [clampedNormScale]
    rw [inv_pow, Real.sq_sqrt hnorm_pos.le, inv_mul_cancel₀ hnorm_pos.ne']
  · have h1 := clampedPhi_stiffness_eq_eigenvalue_mass hL i j
    have h2 := clampedPhi_stiffness_eq_eigenvalue_mass hL j i
    have hsym1 : (∫ x in (0 : ℝ)..L, clampedPhiXX L j x * clampedPhiXX L i x) =
        (∫ x in (0 : ℝ)..L, clampedPhiXX L i x * clampedPhiXX L j x) := by
      congr 1
      ext x
      ring
    have hsym2 : (∫ x in (0 : ℝ)..L, clampedPhi L j x * clampedPhi L i x) =
        (∫ x in (0 : ℝ)..L, clampedPhi L i x * clampedPhi L j x) := by
      congr 1
      ext x
      ring
    rw [hsym1, hsym2] at h2
    have hdiff : (clampedEigenvalue L i - clampedEigenvalue L j) *
        (∫ x in (0 : ℝ)..L, clampedPhi L i x * clampedPhi L j x) = 0 := by linarith
    have heig_ne : clampedEigenvalue L i - clampedEigenvalue L j ≠ 0 :=
      sub_ne_zero.mpr ((clampedEigenvalue_strictMono hL).injective.ne hij)
    exact (mul_eq_zero.mp hdiff).resolve_left heig_ne

/-- Regular clamped test function associated with the `k`-th biharmonic eigenmode. -/
noncomputable def clampedTestMode {L : ℝ} (hL : 0 < L) (k : ℕ) : EDP079RegularClampedTest L where
  phi := clampedPhi L k
  phix := clampedPhiX L k
  phixx := clampedPhiXX L k
  phi_continuousOn := (continuous_const.mul (continuous_clampedRawPhi L k)).continuousOn
  phix_continuousOn := (continuous_const.mul (continuous_clampedRawPhiX L k)).continuousOn
  phixx_continuousOn := (continuous_const.mul (continuous_clampedRawPhiXX L k)).continuousOn
  hasDerivAt_phi x := (hasDerivAt_clampedRawPhi L k x).const_mul _
  hasDerivAt_phix x := (hasDerivAt_clampedRawPhiX L k x).const_mul _
  phi_zero_left := by simp [clampedPhi, clampedRawPhi_zero_left]
  phi_zero_right := by simp [clampedPhi, clampedRawPhi_zero_right hL]
  phix_zero_left := by simp [clampedPhiX, clampedRawPhiX_zero_left]
  phix_zero_right := by simp [clampedPhiX, clampedRawPhiX_zero_right hL]

theorem clamped_linearIndependent_phi {L : ℝ} (hL : 0 < L) (n : ℕ) :
    LinearIndependent ℝ (fun j : Fin n => (clampedTestMode hL j.val).phi) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h_int : (∫ x in (0 : ℝ)..L,
      (∑ j : Fin n, c j * clampedPhi L j.val x) * clampedPhi L i.val x) = 0 := by
    have hzero : (fun x => (∑ j : Fin n, c j * clampedPhi L j.val x) * clampedPhi L i.val x) =
        fun _ => 0 := by
      ext x
      have hx := congr_fun hc x
      simp [clampedTestMode] at hx
      rw [hx, zero_mul]
    rw [hzero, intervalIntegral.integral_zero]
  have hsum : (∫ x in (0 : ℝ)..L,
      (∑ j : Fin n, c j * clampedPhi L j.val x) * clampedPhi L i.val x) =
      ∑ j : Fin n, c j * (∫ x in (0 : ℝ)..L, clampedPhi L j.val x * clampedPhi L i.val x) := by
    have h_eq : (fun x => (∑ j : Fin n, c j * clampedPhi L j.val x) * clampedPhi L i.val x) =
        (fun x => ∑ j : Fin n, c j * (clampedPhi L j.val x * clampedPhi L i.val x)) := by
      ext x
      rw [Finset.sum_mul]
      congr 1
      ext j
      ring
    rw [h_eq]
    have hint_term : ∀ j : Fin n,
        IntervalIntegrable (fun x => c j * (clampedPhi L j.val x * clampedPhi L i.val x)) volume 0 L := by
      intro j
      have cj : Continuous (clampedPhi L j.val) :=
        continuous_const.mul (continuous_clampedRawPhi L j.val)
      have ci : Continuous (clampedPhi L i.val) :=
        continuous_const.mul (continuous_clampedRawPhi L i.val)
      exact (continuous_const.mul (cj.mul ci)).intervalIntegrable 0 L
    have hfin : ∀ s : Finset (Fin n),
        IntervalIntegrable (fun x => ∑ j ∈ s, c j * (clampedPhi L j.val x * clampedPhi L i.val x)) volume 0 L ∧
        (∫ x in (0 : ℝ)..L, ∑ j ∈ s, c j * (clampedPhi L j.val x * clampedPhi L i.val x)) =
          ∑ j ∈ s, c j * (∫ x in (0 : ℝ)..L, clampedPhi L j.val x * clampedPhi L i.val x) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        refine ⟨(hint_term a).add ih.1, ?_⟩
        rw [intervalIntegral.integral_add (hint_term a) ih.1, ih.2,
          intervalIntegral.integral_const_mul]
    exact (hfin Finset.univ).2
  rw [hsum] at h_int
  simp_rw [clampedPhi_orthonormal hL] at h_int
  have hdelta : (∑ j : Fin n, c j * if j.val = i.val then (1 : ℝ) else 0) = c i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hval : j.val ≠ i.val := Fin.val_ne_of_ne hji
      simp [hval]
    · intro hi_mem
      exact absurd (Finset.mem_univ i) hi_mem
  linarith

theorem clamped_coefficients_eq_zero_of_vanishesOn {L : ℝ} (hL : 0 < L) (n : ℕ)
    (d : Fin n → ℝ)
    (hd : ∀ x ∈ Set.Icc (0 : ℝ) L,
      edp079GalerkinApproximation (⟨fun j => clampedTestMode hL j.val⟩ : EDP079GalerkinFamily L n) d x = 0) :
    d = 0 := by
  funext i
  simp only [Pi.zero_apply]
  have h_int : (∫ x in (0 : ℝ)..L,
      edp079GalerkinApproximation (⟨fun j => clampedTestMode hL j.val⟩ : EDP079GalerkinFamily L n) d x *
        clampedPhi L i.val x) = 0 := by
    rw [intervalIntegral.integral_of_le hL.le]
    have hzero : Set.EqOn
        (fun x => edp079GalerkinApproximation (⟨fun j => clampedTestMode hL j.val⟩ : EDP079GalerkinFamily L n) d x *
          clampedPhi L i.val x)
        (fun _ => 0) (Set.Ioc 0 L) := by
      intro x hx
      dsimp only
      rw [hd x (Set.Ioc_subset_Icc_self hx), zero_mul]
    rw [setIntegral_congr_fun measurableSet_Ioc hzero, integral_zero]
  have hsum : (∫ x in (0 : ℝ)..L,
      edp079GalerkinApproximation (⟨fun j => clampedTestMode hL j.val⟩ : EDP079GalerkinFamily L n) d x *
        clampedPhi L i.val x) =
      ∑ j : Fin n, d j * (∫ x in (0 : ℝ)..L, clampedPhi L j.val x * clampedPhi L i.val x) := by
    have h_eq : (fun x =>
        edp079GalerkinApproximation (⟨fun j => clampedTestMode hL j.val⟩ : EDP079GalerkinFamily L n) d x *
          clampedPhi L i.val x) =
        (fun x => ∑ j : Fin n, d j * (clampedPhi L j.val x * clampedPhi L i.val x)) := by
      ext x
      dsimp [edp079GalerkinApproximation, clampedTestMode]
      rw [Finset.sum_mul]
      congr 1
      ext j
      ring
    rw [h_eq]
    have hint_term : ∀ j : Fin n,
        IntervalIntegrable (fun x => d j * (clampedPhi L j.val x * clampedPhi L i.val x)) volume 0 L := by
      intro j
      have cj : Continuous (clampedPhi L j.val) :=
        continuous_const.mul (continuous_clampedRawPhi L j.val)
      have ci : Continuous (clampedPhi L i.val) :=
        continuous_const.mul (continuous_clampedRawPhi L i.val)
      exact (continuous_const.mul (cj.mul ci)).intervalIntegrable 0 L
    have hfin : ∀ s : Finset (Fin n),
        IntervalIntegrable (fun x => ∑ j ∈ s, d j * (clampedPhi L j.val x * clampedPhi L i.val x)) volume 0 L ∧
        (∫ x in (0 : ℝ)..L, ∑ j ∈ s, d j * (clampedPhi L j.val x * clampedPhi L i.val x)) =
          ∑ j ∈ s, d j * (∫ x in (0 : ℝ)..L, clampedPhi L j.val x * clampedPhi L i.val x) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        refine ⟨(hint_term a).add ih.1, ?_⟩
        rw [intervalIntegral.integral_add (hint_term a) ih.1, ih.2,
          intervalIntegral.integral_const_mul]
    exact (hfin Finset.univ).2
  rw [hsum] at h_int
  simp_rw [clampedPhi_orthonormal hL] at h_int
  have hdelta : (∑ j : Fin n, d j * if j.val = i.val then (1 : ℝ) else 0) = d i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hval : j.val ≠ i.val := Fin.val_ne_of_ne hji
      simp [hval]
    · intro hi_mem
      exact absurd (Finset.mem_univ i) hi_mem
  linarith

/-- Finite clamped biharmonic eigen-Galerkin family of rank `n` on `(0, L)`. -/
noncomputable def clampedBiharmonicFiniteFamily {L : ℝ} (hL : 0 < L) (n : ℕ) :
    EDP079BiharmonicEigenGalerkinFamily L n where
  mode j := clampedTestMode hL j.val
  linearIndependent_phi := clamped_linearIndependent_phi hL n
  coefficients_eq_zero_of_vanishesOn d hd := clamped_coefficients_eq_zero_of_vanishesOn hL n d hd
  eigenvalue j := clampedEigenvalue L j.val
  eigenvalue_nonneg j := (clampedEigenvalue_pos hL j.val).le
  mode_xxx j := clampedPhiXXX L j.val
  mode_xxxx j := clampedPhiXXXX L j.val
  hasDerivAt_phixx j x := (hasDerivAt_clampedRawPhiXX L j.val x).const_mul _
  hasDerivAt_phixxx j x := (hasDerivAt_clampedRawPhiXXX L j.val x).const_mul _
  biharmonic_eigen_eq j x := by
    dsimp [clampedPhiXXXX, clampedRawPhiXXXX, clampedTestMode, clampedPhi,
      EDP079IntervalIndependentGalerkinFamily.toGalerkinFamily,
      EDP079IndependentGalerkinFamily.toEDP079GalerkinFamily]
    ring
  mass_orthonormal := by
    ext i j
    simp [edp079GalerkinMassMatrix, edp079GalerkinMassCoefficient, Matrix.one_apply, clampedTestMode,
      EDP079IntervalIndependentGalerkinFamily.toGalerkinFamily,
      clampedPhi_orthonormal hL, Fin.ext_iff]

/-- Non-vacuity theorem for `EDP079SpectralEigenGalerkinFamily L`: for every `L > 0`, the
explicit clamped biharmonic eigenfunctions `clampedPhi L k` form a coherent infinite-dimensional
spectral eigen-Galerkin family. -/
noncomputable def edp079ConcreteBiharmonicSpectralFamily {L : ℝ} (hL : 0 < L) :
    EDP079SpectralEigenGalerkinFamily L where
  finite n := clampedBiharmonicFiniteFamily hL n
  eigenvalue k := clampedEigenvalue L k
  eigenvalue_pos k := clampedEigenvalue_pos hL k
  eigenvalue_strictMono := clampedEigenvalue_strictMono hL
  eigenvalue_tendsto := clampedEigenvalue_tendsto hL
  finite_eigenvalue N i := by simp [clampedBiharmonicFiniteFamily]
  mode_compatible {N M} i j hij := by
    simp [clampedBiharmonicFiniteFamily, clampedTestMode,
      EDP079IntervalIndependentGalerkinFamily.toGalerkinFamily, hij]
  stiffness_orthogonal N i j := by
    dsimp [clampedBiharmonicFiniteFamily, clampedTestMode,
      EDP079IntervalIndependentGalerkinFamily.toGalerkinFamily,
      EDP079IndependentGalerkinFamily.toEDP079GalerkinFamily]
    rw [clampedPhi_stiffness_eq_eigenvalue_mass hL i.val j.val,
      clampedPhi_orthonormal hL i.val j.val]
    simp [Fin.ext_iff]

/-- Explicit Weyl/Mercer spectral completeness certificate for the clamped biharmonic operator
on `(0, L)` (`H²₀(0, L)` curvature completeness of the clamped biharmonic eigenmodes). -/
def EDP079BiharmonicCompletenessHypothesis {L : ℝ} (hL : 0 < L) : Prop :=
  EDP079P4SpatialDensity (edp079ConcreteBiharmonicSpectralFamily hL)

/-- The concrete family is inhabited, and a supplied P7 realization instantiates
the weak integral master theorem. This result does not construct the P7 realization. -/
theorem edp079_p9_end_to_end_certification
    {T L : ℝ} (hL : 0 < L) (_hT : 0 ≤ T)
    {ρ ε γ ν κ c E₀ : ℝ}
    {P Vprime : ℝ → ℝ} {u₀ v₀ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (_hcomplete : EDP079BiharmonicCompletenessHypothesis hL)
    (hP7 : EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL) T ρ ν γ ε κ c Vprime P u₀ v₀ E₀ u p w v q) :
    Nonempty (EDP079SpectralEigenGalerkinFamily L) ∧
    WeakIntegralPDEMasterTheorem ∧
    EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL) T ρ ν γ ε κ c Vprime P u₀ v₀ E₀ u p w v q :=
  ⟨⟨edp079ConcreteBiharmonicSpectralFamily hL⟩, edp079_master_ses_instance hP7⟩

#print axioms clampedCharFn_root_unique_in_band
#print axioms clampedCharFn_left_root_eq
#print axioms clampedCharFn_root_unique_in_right_band
#print axioms clampedCharFn_right_root_eq
#print axioms clampedCharFn_positive_root_exhaustive
#print axioms clampedBeta_exhaustive
#print axioms clamped_boundary_coefficients_classification

end EDP079

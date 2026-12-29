module

public import MCDS.EDP079SpectralEigenGalerkin

/-! # Clamped beam modes realising the spectral eigen-Galerkin interface (P9)

For `0 < L` we build a concrete `EDP079SpectralEigenGalerkinFamily L` from the classical
clamped–clamped Euler–Bernoulli beam modes
`X_k x = cos (β_k x) - cosh (β_k x) - σ_k (sin (β_k x) - sinh (β_k x))`,
where `y_k = β_k L` is a positive root of `cos y * cosh y = 1` and
`σ_k = (cos y_k - cosh y_k) / (sin y_k - sinh y_k)`. The modes are normalized in
`L²(0,L)` and the eigenvalues are `β_k ^ 4 = (y_k / L) ^ 4`.

The roots are selected by the intermediate value theorem in the explicit intervals
`(2π(m+1) - π/2, 2π(m+1))` (index `2m`) and `(2π(m+1), 2π(m+1) + π/2)` (index `2m+1`).
Neither the uniqueness of these roots, nor the fact that they exhaust the spectrum, nor the
completeness of the resulting family in `H²₀(0,L)` is asserted here.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace EDP079

/-! ### Raw profiles and their derivatives -/

/-- Raw clamped beam profile with frequency `β` and mixing coefficient `σ`. -/
noncomputable def edp079P9Shape (β σ x : ℝ) : ℝ :=
  Real.cos (β * x) - Real.cosh (β * x) - σ * (Real.sin (β * x) - Real.sinh (β * x))

/-- First derivative of `edp079P9Shape`. -/
noncomputable def edp079P9ShapeX (β σ x : ℝ) : ℝ :=
  β * (-Real.sin (β * x) - Real.sinh (β * x) - σ * (Real.cos (β * x) - Real.cosh (β * x)))

/-- Second derivative of `edp079P9Shape`. -/
noncomputable def edp079P9ShapeXX (β σ x : ℝ) : ℝ :=
  β ^ 2 * (-Real.cos (β * x) - Real.cosh (β * x) + σ * (Real.sin (β * x) + Real.sinh (β * x)))

/-- Third derivative of `edp079P9Shape`. -/
noncomputable def edp079P9ShapeXXX (β σ x : ℝ) : ℝ :=
  β ^ 3 * (Real.sin (β * x) - Real.sinh (β * x) + σ * (Real.cos (β * x) + Real.cosh (β * x)))

private theorem edp079P9_hasDerivAt_lin (β x : ℝ) : HasDerivAt (fun y => β * y) β x := by
  simpa using (hasDerivAt_id x).const_mul β

theorem edp079P9Shape_hasDerivAt (β σ x : ℝ) :
    HasDerivAt (edp079P9Shape β σ) (edp079P9ShapeX β σ x) x := by
  have hl := edp079P9_hasDerivAt_lin β x
  have h := (hl.cos.sub hl.cosh).sub ((hl.sin.sub hl.sinh).const_mul σ)
  refine h.congr_deriv ?_
  simp only [edp079P9ShapeX]
  ring

theorem edp079P9ShapeX_hasDerivAt (β σ x : ℝ) :
    HasDerivAt (edp079P9ShapeX β σ) (edp079P9ShapeXX β σ x) x := by
  have hl := edp079P9_hasDerivAt_lin β x
  have h := (((hl.sin.neg.sub hl.sinh).sub ((hl.cos.sub hl.cosh).const_mul σ))).const_mul β
  refine h.congr_deriv ?_
  simp only [edp079P9ShapeXX]
  ring

theorem edp079P9ShapeXX_hasDerivAt (β σ x : ℝ) :
    HasDerivAt (edp079P9ShapeXX β σ) (edp079P9ShapeXXX β σ x) x := by
  have hl := edp079P9_hasDerivAt_lin β x
  have h := (((hl.cos.neg.sub hl.cosh).add ((hl.sin.add hl.sinh).const_mul σ))).const_mul (β ^ 2)
  refine h.congr_deriv ?_
  simp only [edp079P9ShapeXXX]
  ring

theorem edp079P9ShapeXXX_hasDerivAt (β σ x : ℝ) :
    HasDerivAt (edp079P9ShapeXXX β σ) (β ^ 4 * edp079P9Shape β σ x) x := by
  have hl := edp079P9_hasDerivAt_lin β x
  have h := (((hl.sin.sub hl.sinh).add ((hl.cos.add hl.cosh).const_mul σ))).const_mul (β ^ 3)
  refine h.congr_deriv ?_
  simp only [edp079P9Shape]
  ring

theorem edp079P9Shape_continuous (β σ : ℝ) : Continuous (edp079P9Shape β σ) :=
  continuous_iff_continuousAt.2 fun x => (edp079P9Shape_hasDerivAt β σ x).continuousAt

theorem edp079P9ShapeX_continuous (β σ : ℝ) : Continuous (edp079P9ShapeX β σ) :=
  continuous_iff_continuousAt.2 fun x => (edp079P9ShapeX_hasDerivAt β σ x).continuousAt

theorem edp079P9ShapeXX_continuous (β σ : ℝ) : Continuous (edp079P9ShapeXX β σ) :=
  continuous_iff_continuousAt.2 fun x => (edp079P9ShapeXX_hasDerivAt β σ x).continuousAt

theorem edp079P9ShapeXXX_continuous (β σ : ℝ) : Continuous (edp079P9ShapeXXX β σ) :=
  continuous_iff_continuousAt.2 fun x => (edp079P9ShapeXXX_hasDerivAt β σ x).continuousAt

theorem edp079P9Shape_zero (β σ : ℝ) : edp079P9Shape β σ 0 = 0 := by
  simp [edp079P9Shape]

theorem edp079P9ShapeX_zero (β σ : ℝ) : edp079P9ShapeX β σ 0 = 0 := by
  simp [edp079P9ShapeX]

theorem edp079P9ShapeXX_zero (β σ : ℝ) : edp079P9ShapeXX β σ 0 = -2 * β ^ 2 := by
  simp only [edp079P9ShapeXX, mul_zero, Real.cos_zero, Real.cosh_zero, Real.sin_zero,
    Real.sinh_zero]
  ring

/-! ### Selected roots of the characteristic equation `cos y * cosh y = 1` -/

/-- Characteristic function of the clamped–clamped beam; its zeros are the `β L`. -/
noncomputable def edp079P9CharFn (y : ℝ) : ℝ := Real.cos y * Real.cosh y - 1

theorem edp079P9CharFn_continuous : Continuous edp079P9CharFn :=
  (Real.continuous_cos.mul Real.continuous_cosh).sub continuous_const

private theorem edp079P9CharFn_sub (n : ℕ) :
    edp079P9CharFn ((n : ℝ) * (2 * π) - π / 2) = -1 := by
  rw [edp079P9CharFn, Real.cos_nat_mul_two_pi_sub, Real.cos_pi_div_two]
  ring

private theorem edp079P9CharFn_add (n : ℕ) :
    edp079P9CharFn ((n : ℝ) * (2 * π) + π / 2) = -1 := by
  rw [edp079P9CharFn, add_comm, Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two]
  ring

private theorem edp079P9CharFn_mid {n : ℕ} (hn : n ≠ 0) :
    0 < edp079P9CharFn ((n : ℝ) * (2 * π)) := by
  have hpos : (0 : ℝ) < (n : ℝ) * (2 * π) :=
    mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)) (by positivity)
  rw [edp079P9CharFn, Real.cos_nat_mul_two_pi, one_mul, sub_pos]
  exact Real.one_lt_cosh.2 hpos.ne'

/-- A root of `cos y * cosh y = 1` in `(2πn - π/2, 2πn)` for `n ≠ 0`. -/
theorem edp079P9_exists_root_left {n : ℕ} (hn : n ≠ 0) :
    ∃ y, y ∈ Ioo ((n : ℝ) * (2 * π) - π / 2) ((n : ℝ) * (2 * π)) ∧
      Real.cos y * Real.cosh y = 1 := by
  have hle : (n : ℝ) * (2 * π) - π / 2 ≤ (n : ℝ) * (2 * π) := by linarith [Real.pi_pos]
  have h0 : (0 : ℝ) ∈ Icc (edp079P9CharFn ((n : ℝ) * (2 * π) - π / 2))
      (edp079P9CharFn ((n : ℝ) * (2 * π))) := by
    rw [edp079P9CharFn_sub]
    exact ⟨by norm_num, (edp079P9CharFn_mid hn).le⟩
  obtain ⟨y, ⟨hy₁, hy₂⟩, hfy⟩ :=
    intermediate_value_Icc hle edp079P9CharFn_continuous.continuousOn h0
  refine ⟨y, ⟨lt_of_le_of_ne hy₁ ?_, lt_of_le_of_ne hy₂ ?_⟩, ?_⟩
  · rintro rfl
    rw [edp079P9CharFn_sub] at hfy
    norm_num at hfy
  · rintro rfl
    exact (edp079P9CharFn_mid hn).ne' hfy
  · unfold edp079P9CharFn at hfy
    linarith

/-- A root of `cos y * cosh y = 1` in `(2πn, 2πn + π/2)` for `n ≠ 0`. -/
theorem edp079P9_exists_root_right {n : ℕ} (hn : n ≠ 0) :
    ∃ y, y ∈ Ioo ((n : ℝ) * (2 * π)) ((n : ℝ) * (2 * π) + π / 2) ∧
      Real.cos y * Real.cosh y = 1 := by
  have hle : (n : ℝ) * (2 * π) ≤ (n : ℝ) * (2 * π) + π / 2 := by linarith [Real.pi_pos]
  have h0 : (0 : ℝ) ∈ Icc (edp079P9CharFn ((n : ℝ) * (2 * π) + π / 2))
      (edp079P9CharFn ((n : ℝ) * (2 * π))) := by
    rw [edp079P9CharFn_add]
    exact ⟨by norm_num, (edp079P9CharFn_mid hn).le⟩
  obtain ⟨y, ⟨hy₁, hy₂⟩, hfy⟩ :=
    intermediate_value_Icc' hle edp079P9CharFn_continuous.continuousOn h0
  refine ⟨y, ⟨lt_of_le_of_ne hy₁ ?_, lt_of_le_of_ne hy₂ ?_⟩, ?_⟩
  · rintro rfl
    exact (edp079P9CharFn_mid hn).ne' hfy
  · rintro rfl
    rw [edp079P9CharFn_add] at hfy
    norm_num at hfy
  · unfold edp079P9CharFn at hfy
    linarith

/-- The `k`-th selected positive root of `cos y * cosh y = 1`: index `2m` lies in
`(2π(m+1) - π/2, 2π(m+1))` and index `2m+1` in `(2π(m+1), 2π(m+1) + π/2)`. -/
noncomputable def edp079P9Root (k : ℕ) : ℝ :=
  if k % 2 = 0 then
    Classical.choose (edp079P9_exists_root_left (n := k / 2 + 1) (Nat.succ_ne_zero _))
  else
    Classical.choose (edp079P9_exists_root_right (n := k / 2 + 1) (Nat.succ_ne_zero _))

/-- Every selected root solves the clamped–clamped characteristic equation. -/
theorem edp079P9Root_spec (k : ℕ) :
    Real.cos (edp079P9Root k) * Real.cosh (edp079P9Root k) = 1 := by
  unfold edp079P9Root
  split_ifs
  · exact (Classical.choose_spec
      (edp079P9_exists_root_left (n := k / 2 + 1) (Nat.succ_ne_zero _))).2
  · exact (Classical.choose_spec
      (edp079P9_exists_root_right (n := k / 2 + 1) (Nat.succ_ne_zero _))).2

private theorem edp079P9Root_mem_left {k : ℕ} (hk : k % 2 = 0) :
    edp079P9Root k ∈ Ioo (((k / 2 + 1 : ℕ) : ℝ) * (2 * π) - π / 2)
      (((k / 2 + 1 : ℕ) : ℝ) * (2 * π)) := by
  unfold edp079P9Root
  split_ifs
  exact (Classical.choose_spec
    (edp079P9_exists_root_left (n := k / 2 + 1) (Nat.succ_ne_zero _))).1

private theorem edp079P9Root_mem_right {k : ℕ} (hk : k % 2 ≠ 0) :
    edp079P9Root k ∈ Ioo (((k / 2 + 1 : ℕ) : ℝ) * (2 * π))
      (((k / 2 + 1 : ℕ) : ℝ) * (2 * π) + π / 2) := by
  unfold edp079P9Root
  split_ifs with h
  · exact absurd h hk
  · exact (Classical.choose_spec
      (edp079P9_exists_root_right (n := k / 2 + 1) (Nat.succ_ne_zero _))).1

/-- Localization of the even-indexed roots. -/
theorem edp079P9Root_even (m : ℕ) :
    edp079P9Root (2 * m) ∈ Ioo (2 * π * ((m : ℝ) + 1) - π / 2) (2 * π * ((m : ℝ) + 1)) := by
  have h := edp079P9Root_mem_left (k := 2 * m) (by omega)
  have heq : ((2 * m / 2 + 1 : ℕ) : ℝ) * (2 * π) = 2 * π * ((m : ℝ) + 1) := by
    rw [show 2 * m / 2 = m by omega]
    push_cast
    ring
  rw [heq] at h
  exact h

/-- Localization of the odd-indexed roots. -/
theorem edp079P9Root_odd (m : ℕ) :
    edp079P9Root (2 * m + 1) ∈
      Ioo (2 * π * ((m : ℝ) + 1)) (2 * π * ((m : ℝ) + 1) + π / 2) := by
  have h := edp079P9Root_mem_right (k := 2 * m + 1) (by omega)
  have heq : ((((2 * m + 1) / 2 + 1 : ℕ)) : ℝ) * (2 * π) = 2 * π * ((m : ℝ) + 1) := by
    rw [show (2 * m + 1) / 2 = m by omega]
    push_cast
    ring
  rw [heq] at h
  exact h

theorem edp079P9Root_strictMono : StrictMono edp079P9Root := by
  apply strictMono_nat_of_lt_succ
  intro k
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · exact (edp079P9Root_even m).2.trans (edp079P9Root_odd m).1
  · have h1 := (edp079P9Root_odd m).2
    have h2 := (edp079P9Root_even (m + 1)).1
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring]
    push_cast at h2
    linarith [Real.pi_pos]

theorem edp079P9Root_gt_nat (k : ℕ) : (k : ℝ) < edp079P9Root k := by
  have hπ := Real.pi_gt_three
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · have h := (edp079P9Root_even m).1
    have hm := mul_le_mul_of_nonneg_left hπ.le (Nat.cast_nonneg (α := ℝ) m)
    push_cast
    linarith
  · have h := (edp079P9Root_odd m).1
    have hm := mul_le_mul_of_nonneg_left hπ.le (Nat.cast_nonneg (α := ℝ) m)
    push_cast
    linarith

theorem edp079P9Root_pos (k : ℕ) : 0 < edp079P9Root k :=
  (Nat.cast_nonneg k).trans_lt (edp079P9Root_gt_nat k)

theorem edp079P9Root_tendsto : Tendsto edp079P9Root atTop atTop :=
  tendsto_atTop_mono (fun k => (edp079P9Root_gt_nat k).le) tendsto_natCast_atTop_atTop

/-! ### Clamped boundary conditions -/

theorem edp079P9_sin_sub_sinh_neg {y : ℝ} (hy : 0 < y) : Real.sin y - Real.sinh y < 0 := by
  have h1 := Real.sin_lt hy
  have h2 := Real.self_lt_sinh_iff.2 hy
  linarith

theorem edp079P9Shape_right {y L : ℝ} (hy : 0 < y) (hL : L ≠ 0) :
    edp079P9Shape (y / L) ((Real.cos y - Real.cosh y) / (Real.sin y - Real.sinh y)) L = 0 := by
  have hD := (edp079P9_sin_sub_sinh_neg hy).ne
  rw [edp079P9Shape, div_mul_cancel₀ y hL, div_mul_cancel₀ _ hD]
  ring

theorem edp079P9ShapeX_right {y L : ℝ} (hy : 0 < y) (hL : L ≠ 0)
    (hroot : Real.cos y * Real.cosh y = 1) :
    edp079P9ShapeX (y / L) ((Real.cos y - Real.cosh y) / (Real.sin y - Real.sinh y)) L = 0 := by
  have hD := (edp079P9_sin_sub_sinh_neg hy).ne
  have key : (-Real.sin y - Real.sinh y) * (Real.sin y - Real.sinh y) -
      (Real.cos y - Real.cosh y) * (Real.cos y - Real.cosh y) = 0 := by
    linear_combination (-1 : ℝ) * Real.sin_sq_add_cos_sq y - Real.cosh_sq_sub_sinh_sq y +
      2 * hroot
  have hσ : (Real.cos y - Real.cosh y) / (Real.sin y - Real.sinh y) *
      (Real.sin y - Real.sinh y) = Real.cos y - Real.cosh y := div_mul_cancel₀ _ hD
  have hin : (-Real.sin y - Real.sinh y -
      (Real.cos y - Real.cosh y) / (Real.sin y - Real.sinh y) * (Real.cos y - Real.cosh y)) *
        (Real.sin y - Real.sinh y) = 0 := by
    linear_combination key - (Real.cos y - Real.cosh y) * hσ
  rw [edp079P9ShapeX, div_mul_cancel₀ y hL, (mul_eq_zero.1 hin).resolve_right hD, mul_zero]

/-! ### Normalized modes on `[0,L]` -/

/-- Mixing coefficient `σ_k` of the `k`-th mode. -/
noncomputable def edp079P9Sigma (k : ℕ) : ℝ :=
  (Real.cos (edp079P9Root k) - Real.cosh (edp079P9Root k)) /
    (Real.sin (edp079P9Root k) - Real.sinh (edp079P9Root k))

/-- Frequency `β_k = y_k / L` of the `k`-th mode. -/
noncomputable def edp079P9Beta (L : ℝ) (k : ℕ) : ℝ := edp079P9Root k / L

/-- Eigenvalue `β_k ^ 4 = (y_k / L) ^ 4` of the `k`-th mode. -/
noncomputable def edp079P9Eigenvalue (L : ℝ) (k : ℕ) : ℝ := (edp079P9Root k / L) ^ 4

/-- Unnormalized `k`-th clamped mode. -/
noncomputable def edp079P9RawMode (L : ℝ) (k : ℕ) : ℝ → ℝ :=
  edp079P9Shape (edp079P9Beta L k) (edp079P9Sigma k)

/-- `L²(0,L)` normalization constant of the `k`-th mode. -/
noncomputable def edp079P9NormConst (L : ℝ) (k : ℕ) : ℝ :=
  (Real.sqrt (∫ x in (0 : ℝ)..L, edp079P9RawMode L k x ^ 2))⁻¹

/-- Explicit formula of the unnormalized mode. -/
theorem edp079P9RawMode_apply (L : ℝ) (k : ℕ) (x : ℝ) :
    edp079P9RawMode L k x =
      Real.cos (edp079P9Root k / L * x) - Real.cosh (edp079P9Root k / L * x) -
        (Real.cos (edp079P9Root k) - Real.cosh (edp079P9Root k)) /
            (Real.sin (edp079P9Root k) - Real.sinh (edp079P9Root k)) *
          (Real.sin (edp079P9Root k / L * x) - Real.sinh (edp079P9Root k / L * x)) := rfl

/-- If `f(0) = f'(0) = 0` and `f''(0) < 0`, then `f` is negative somewhere in `(0,L)`. -/
theorem edp079P9_exists_neg_near_zero {f f₁ f₂ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : ∀ x, HasDerivAt f (f₁ x) x) (hf₁ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (hc : Continuous f₂) (h0 : f 0 = 0) (h1 : f₁ 0 = 0) (h2 : f₂ 0 < 0) :
    ∃ x ∈ Ioo 0 L, f x < 0 := by
  obtain ⟨ε, hε, hball⟩ :=
    Metric.eventually_nhds_iff.1 (hc.continuousAt.eventually (gt_mem_nhds h2))
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun y => (hf y).continuousAt
  have hf₁c : Continuous f₁ := continuous_iff_continuousAt.2 fun y => (hf₁ y).continuousAt
  have hxpos : 0 < min (ε / 2) (L / 2) := lt_min (half_pos hε) (half_pos hL)
  have hxε : min (ε / 2) (L / 2) < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hxL : min (ε / 2) (L / 2) < L := (min_le_right _ _).trans_lt (half_lt_self hL)
  obtain ⟨c, hc₁, hcs⟩ :=
    exists_hasDerivAt_eq_slope f f₁ hxpos hfc.continuousOn (fun y _ => hf y)
  obtain ⟨d, hd₁, hds⟩ :=
    exists_hasDerivAt_eq_slope f₁ f₂ hc₁.1 hf₁c.continuousOn (fun y _ => hf₁ y)
  have hd : f₂ d < 0 := by
    apply hball
    rw [Real.dist_eq, sub_zero, abs_of_pos hd₁.1]
    linarith [hd₁.2, hc₁.2]
  rw [h1, sub_zero, sub_zero] at hds
  rw [h0, sub_zero, sub_zero] at hcs
  have hc' : f₁ c < 0 := by
    have hfc' : f₁ c = f₂ d * c := by
      rw [hds, div_mul_cancel₀ _ hc₁.1.ne']
    rw [hfc']
    exact mul_neg_of_neg_of_pos hd hc₁.1
  refine ⟨min (ε / 2) (L / 2), ⟨hxpos, hxL⟩, ?_⟩
  have hfx : f (min (ε / 2) (L / 2)) = f₁ c * min (ε / 2) (L / 2) := by
    rw [hcs, div_mul_cancel₀ _ hxpos.ne']
  rw [hfx]
  exact mul_neg_of_neg_of_pos hc' hxpos

/-- The unnormalized modes have positive `L²(0,L)` norm. -/
theorem edp079P9RawMode_sq_integral_pos {L : ℝ} (hL : 0 < L) (k : ℕ) :
    0 < ∫ x in (0 : ℝ)..L, edp079P9RawMode L k x ^ 2 := by
  have hβ : 0 < edp079P9Beta L k := div_pos (edp079P9Root_pos k) hL
  obtain ⟨x₀, hx₀, hneg⟩ := edp079P9_exists_neg_near_zero hL
    (edp079P9Shape_hasDerivAt (edp079P9Beta L k) (edp079P9Sigma k))
    (edp079P9ShapeX_hasDerivAt (edp079P9Beta L k) (edp079P9Sigma k))
    (edp079P9ShapeXX_continuous _ _) (edp079P9Shape_zero _ _) (edp079P9ShapeX_zero _ _)
    (by rw [edp079P9ShapeXX_zero]; nlinarith [pow_pos hβ 2])
  have hcont : Continuous fun x => edp079P9RawMode L k x ^ 2 :=
    (edp079P9Shape_continuous (edp079P9Beta L k) (edp079P9Sigma k)).pow 2
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hL
    (continuousOn_const (c := (0 : ℝ))) hcont.continuousOn (fun x _ => sq_nonneg _)
    ⟨x₀, Ioo_subset_Icc_self hx₀, by rw [sq]; exact mul_pos_of_neg_of_neg hneg hneg⟩
  simpa using h

theorem edp079P9NormConst_sq_mul {L : ℝ} (hL : 0 < L) (k : ℕ) :
    edp079P9NormConst L k ^ 2 * (∫ x in (0 : ℝ)..L, edp079P9RawMode L k x ^ 2) = 1 := by
  have hI := edp079P9RawMode_sq_integral_pos hL k
  rw [edp079P9NormConst, inv_pow, Real.sq_sqrt hI.le, inv_mul_cancel₀ hI.ne']

/-- Third derivative of the `k`-th normalized mode. -/
noncomputable def edp079P9ModeXXX (L : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  edp079P9NormConst L k * edp079P9ShapeXXX (edp079P9Beta L k) (edp079P9Sigma k) x

/-- The `k`-th `L²(0,L)`-normalized clamped–clamped beam mode. -/
noncomputable def edp079P9Mode (L : ℝ) (hL : 0 < L) (k : ℕ) : EDP079RegularClampedTest L where
  phi x := edp079P9NormConst L k * edp079P9Shape (edp079P9Beta L k) (edp079P9Sigma k) x
  phix x := edp079P9NormConst L k * edp079P9ShapeX (edp079P9Beta L k) (edp079P9Sigma k) x
  phixx x := edp079P9NormConst L k * edp079P9ShapeXX (edp079P9Beta L k) (edp079P9Sigma k) x
  phi_continuousOn := (continuous_const.mul (edp079P9Shape_continuous _ _)).continuousOn
  phix_continuousOn := (continuous_const.mul (edp079P9ShapeX_continuous _ _)).continuousOn
  phixx_continuousOn := (continuous_const.mul (edp079P9ShapeXX_continuous _ _)).continuousOn
  hasDerivAt_phi := fun x => (edp079P9Shape_hasDerivAt _ _ x).const_mul _
  hasDerivAt_phix := fun x => (edp079P9ShapeX_hasDerivAt _ _ x).const_mul _
  phi_zero_left := by
    show edp079P9NormConst L k * edp079P9Shape (edp079P9Beta L k) (edp079P9Sigma k) 0 = 0
    rw [edp079P9Shape_zero, mul_zero]
  phi_zero_right := by
    show edp079P9NormConst L k * edp079P9Shape (edp079P9Beta L k) (edp079P9Sigma k) L = 0
    rw [edp079P9Beta, edp079P9Sigma, edp079P9Shape_right (edp079P9Root_pos k) hL.ne', mul_zero]
  phix_zero_left := by
    show edp079P9NormConst L k * edp079P9ShapeX (edp079P9Beta L k) (edp079P9Sigma k) 0 = 0
    rw [edp079P9ShapeX_zero, mul_zero]
  phix_zero_right := by
    show edp079P9NormConst L k * edp079P9ShapeX (edp079P9Beta L k) (edp079P9Sigma k) L = 0
    rw [edp079P9Beta, edp079P9Sigma,
      edp079P9ShapeX_right (edp079P9Root_pos k) hL.ne' (edp079P9Root_spec k), mul_zero]

@[simp]
theorem edp079P9Mode_phi {L : ℝ} (hL : 0 < L) (k : ℕ) (x : ℝ) :
    (edp079P9Mode L hL k).phi x = edp079P9NormConst L k * edp079P9RawMode L k x := rfl

@[simp]
theorem edp079P9Mode_phixx {L : ℝ} (hL : 0 < L) (k : ℕ) (x : ℝ) :
    (edp079P9Mode L hL k).phixx x =
      edp079P9NormConst L k * edp079P9ShapeXX (edp079P9Beta L k) (edp079P9Sigma k) x := rfl

theorem edp079P9Mode_phi_continuous {L : ℝ} (hL : 0 < L) (k : ℕ) :
    Continuous (edp079P9Mode L hL k).phi :=
  continuous_const.mul (edp079P9Shape_continuous _ _)

theorem edp079P9Mode_phixx_continuous {L : ℝ} (hL : 0 < L) (k : ℕ) :
    Continuous (edp079P9Mode L hL k).phixx :=
  continuous_const.mul (edp079P9ShapeXX_continuous _ _)

theorem edp079P9Mode_hasDerivAt_phixx {L : ℝ} (hL : 0 < L) (k : ℕ) (x : ℝ) :
    HasDerivAt (edp079P9Mode L hL k).phixx (edp079P9ModeXXX L k x) x :=
  (edp079P9ShapeXX_hasDerivAt _ _ x).const_mul _

/-- The normalized modes solve `φ'''' = λ φ` on the whole real line. -/
theorem edp079P9ModeXXX_hasDerivAt {L : ℝ} (hL : 0 < L) (k : ℕ) (x : ℝ) :
    HasDerivAt (edp079P9ModeXXX L k)
      (edp079P9Eigenvalue L k * (edp079P9Mode L hL k).phi x) x := by
  have h := (edp079P9ShapeXXX_hasDerivAt (edp079P9Beta L k) (edp079P9Sigma k) x).const_mul
    (edp079P9NormConst L k)
  refine h.congr_deriv ?_
  simp only [edp079P9Mode_phi, edp079P9RawMode, edp079P9Eigenvalue, edp079P9Beta]
  ring

/-! ### Orthogonality by double integration by parts -/

/-- Double integration by parts against a function satisfying clamped conditions. -/
theorem edp079P9_integral_by_parts_twice {L : ℝ} {f₂ f₃ f₄ g₀ g₁ g₂ : ℝ → ℝ}
    (hf₂ : ∀ x, HasDerivAt f₂ (f₃ x) x) (hf₃ : ∀ x, HasDerivAt f₃ (f₄ x) x)
    (hg₀ : ∀ x, HasDerivAt g₀ (g₁ x) x) (hg₁ : ∀ x, HasDerivAt g₁ (g₂ x) x)
    (hf₄ : Continuous f₄) (hg₂ : Continuous g₂)
    (hg₀l : g₀ 0 = 0) (hg₀r : g₀ L = 0) (hg₁l : g₁ 0 = 0) (hg₁r : g₁ L = 0) :
    ∫ x in (0 : ℝ)..L, g₀ x * f₄ x = ∫ x in (0 : ℝ)..L, g₂ x * f₂ x := by
  have hf₃c : Continuous f₃ := continuous_iff_continuousAt.2 fun x => (hf₃ x).continuousAt
  have hg₁c : Continuous g₁ := continuous_iff_continuousAt.2 fun x => (hg₁ x).continuousAt
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := L)
    (fun x _ => hg₀ x) (fun x _ => hf₃ x) (hg₁c.intervalIntegrable _ _)
    (hf₄.intervalIntegrable _ _)
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := L)
    (fun x _ => hg₁ x) (fun x _ => hf₂ x) (hg₂.intervalIntegrable _ _)
    (hf₃c.intervalIntegrable _ _)
  rw [h1, h2, hg₀l, hg₀r, hg₁l, hg₁r]
  ring

/-- Weak form of the eigenvalue equation tested against another clamped mode. -/
theorem edp079P9Mode_weak_eigen {L : ℝ} (hL : 0 < L) (k l : ℕ) :
    edp079P9Eigenvalue L k *
        (∫ x in (0 : ℝ)..L, (edp079P9Mode L hL l).phi x * (edp079P9Mode L hL k).phi x) =
      ∫ x in (0 : ℝ)..L, (edp079P9Mode L hL l).phixx x * (edp079P9Mode L hL k).phixx x := by
  have h := edp079P9_integral_by_parts_twice (L := L)
    (f₂ := (edp079P9Mode L hL k).phixx) (f₃ := edp079P9ModeXXX L k)
    (f₄ := fun x => edp079P9Eigenvalue L k * (edp079P9Mode L hL k).phi x)
    (g₀ := (edp079P9Mode L hL l).phi) (g₁ := (edp079P9Mode L hL l).phix)
    (g₂ := (edp079P9Mode L hL l).phixx)
    (edp079P9Mode_hasDerivAt_phixx hL k) (edp079P9ModeXXX_hasDerivAt hL k)
    (edp079P9Mode L hL l).hasDerivAt_phi (edp079P9Mode L hL l).hasDerivAt_phix
    (continuous_const.mul (edp079P9Mode_phi_continuous hL k))
    (edp079P9Mode_phixx_continuous hL l)
    (edp079P9Mode L hL l).phi_zero_left (edp079P9Mode L hL l).phi_zero_right
    (edp079P9Mode L hL l).phix_zero_left (edp079P9Mode L hL l).phix_zero_right
  rw [← h, ← intervalIntegral.integral_const_mul]
  congr 1
  funext x
  ring

theorem edp079P9Eigenvalue_pos {L : ℝ} (hL : 0 < L) (k : ℕ) : 0 < edp079P9Eigenvalue L k :=
  pow_pos (div_pos (edp079P9Root_pos k) hL) 4

theorem edp079P9Eigenvalue_strictMono {L : ℝ} (hL : 0 < L) :
    StrictMono (edp079P9Eigenvalue L) := by
  intro a b hab
  unfold edp079P9Eigenvalue
  exact pow_lt_pow_left₀ (div_lt_div_of_pos_right (edp079P9Root_strictMono hab) hL)
    (div_pos (edp079P9Root_pos a) hL).le (by norm_num)

theorem edp079P9Eigenvalue_tendsto {L : ℝ} (hL : 0 < L) :
    Tendsto (edp079P9Eigenvalue L) atTop atTop := by
  unfold edp079P9Eigenvalue
  exact (tendsto_pow_atTop (by norm_num : (4 : ℕ) ≠ 0)).comp
    (edp079P9Root_tendsto.atTop_div_const hL)

/-- `L²(0,L)` orthonormality of the clamped modes. -/
theorem edp079P9Mode_mass {L : ℝ} (hL : 0 < L) (k l : ℕ) :
    ∫ x in (0 : ℝ)..L, (edp079P9Mode L hL k).phi x * (edp079P9Mode L hL l).phi x =
      if k = l then 1 else 0 := by
  split_ifs with hkl
  · subst hkl
    have hsq : ∀ x, (edp079P9Mode L hL k).phi x * (edp079P9Mode L hL k).phi x =
        edp079P9NormConst L k ^ 2 * edp079P9RawMode L k x ^ 2 := by
      intro x
      rw [edp079P9Mode_phi]
      ring
    simp only [hsq]
    rw [intervalIntegral.integral_const_mul, edp079P9NormConst_sq_mul hL k]
  · have h1 := edp079P9Mode_weak_eigen hL k l
    have h2 := edp079P9Mode_weak_eigen hL l k
    have hc1 : (∫ x in (0 : ℝ)..L, (edp079P9Mode L hL l).phi x * (edp079P9Mode L hL k).phi x) =
        ∫ x in (0 : ℝ)..L, (edp079P9Mode L hL k).phi x * (edp079P9Mode L hL l).phi x := by
      congr 1
      funext x
      ring
    have hc2 :
        (∫ x in (0 : ℝ)..L, (edp079P9Mode L hL l).phixx x * (edp079P9Mode L hL k).phixx x) =
          ∫ x in (0 : ℝ)..L, (edp079P9Mode L hL k).phixx x * (edp079P9Mode L hL l).phixx x := by
      congr 1
      funext x
      ring
    rw [hc1, hc2] at h1
    have hne : edp079P9Eigenvalue L k ≠ edp079P9Eigenvalue L l :=
      (edp079P9Eigenvalue_strictMono hL).injective.ne hkl
    have hzero : (edp079P9Eigenvalue L k - edp079P9Eigenvalue L l) *
        (∫ x in (0 : ℝ)..L, (edp079P9Mode L hL k).phi x * (edp079P9Mode L hL l).phi x) = 0 := by
      rw [sub_mul, h1, h2, sub_self]
    exact (mul_eq_zero.1 hzero).resolve_left (sub_ne_zero.2 hne)

/-- Diagonalization of the bending form by the clamped modes. -/
theorem edp079P9Mode_stiffness {L : ℝ} (hL : 0 < L) (k l : ℕ) :
    ∫ x in (0 : ℝ)..L, (edp079P9Mode L hL k).phixx x * (edp079P9Mode L hL l).phixx x =
      if k = l then edp079P9Eigenvalue L k else 0 := by
  rw [← edp079P9Mode_weak_eigen hL l k, edp079P9Mode_mass hL k l]
  split_ifs with h
  · subst h
    ring
  · ring

/-! ### Finite families and the spectral family -/

theorem edp079P9_coefficients_eq_zero {L : ℝ} (hL : 0 < L) {N : ℕ} (d : Fin N → ℝ)
    (h : ∀ x ∈ Icc 0 L, ∑ j : Fin N, d j * (edp079P9Mode L hL j.val).phi x = 0) :
    d = 0 := by
  funext i
  have hint : ∀ j : Fin N, IntervalIntegrable
      (fun x => d j * ((edp079P9Mode L hL j.val).phi x * (edp079P9Mode L hL i.val).phi x))
      MeasureTheory.volume 0 L := fun j =>
    (continuous_const.mul ((edp079P9Mode_phi_continuous hL j.val).mul
      (edp079P9Mode_phi_continuous hL i.val))).intervalIntegrable _ _
  have hsum : ∀ x, (∑ j : Fin N, d j * (edp079P9Mode L hL j.val).phi x) *
      (edp079P9Mode L hL i.val).phi x =
        ∑ j : Fin N, d j * ((edp079P9Mode L hL j.val).phi x *
          (edp079P9Mode L hL i.val).phi x) := by
    intro x
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h1 : (∫ x in (0 : ℝ)..L, (∑ j : Fin N, d j * (edp079P9Mode L hL j.val).phi x) *
      (edp079P9Mode L hL i.val).phi x) = d i := by
    simp only [hsum]
    rw [intervalIntegral.integral_finsetSum (fun j _ => hint j)]
    simp only [intervalIntegral.integral_const_mul, edp079P9Mode_mass hL, Fin.val_inj]
    simp
  have h2 : (∫ x in (0 : ℝ)..L, (∑ j : Fin N, d j * (edp079P9Mode L hL j.val).phi x) *
      (edp079P9Mode L hL i.val).phi x) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
    · simp
    · intro x hx
      rw [uIcc_of_le hL.le] at hx
      simp only [h x hx, zero_mul]
  show d i = 0
  rw [← h1, h2]

theorem edp079P9_linearIndependent {L : ℝ} (hL : 0 < L) (N : ℕ) :
    LinearIndependent ℝ (fun j : Fin N => (edp079P9Mode L hL j.val).phi) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h := edp079P9_coefficients_eq_zero hL g (fun x _ => by
    have hx := congrFun hg x
    simpa [Finset.sum_apply] using hx)
  exact congrFun h i

/-- The finite eigenfamily made of the first `N` normalized clamped beam modes. -/
noncomputable def edp079P9Finite (L : ℝ) (hL : 0 < L) (N : ℕ) :
    EDP079BiharmonicEigenGalerkinFamily L N where
  mode j := edp079P9Mode L hL j.val
  linearIndependent_phi := edp079P9_linearIndependent hL N
  coefficients_eq_zero_of_vanishesOn d hd := edp079P9_coefficients_eq_zero hL d hd
  eigenvalue j := edp079P9Eigenvalue L j.val
  eigenvalue_nonneg j := (edp079P9Eigenvalue_pos hL j.val).le
  mode_xxx j := edp079P9ModeXXX L j.val
  mode_xxxx j x := edp079P9Eigenvalue L j.val * (edp079P9Mode L hL j.val).phi x
  hasDerivAt_phixx j x := edp079P9Mode_hasDerivAt_phixx hL j.val x
  hasDerivAt_phixxx j x := edp079P9ModeXXX_hasDerivAt hL j.val x
  biharmonic_eigen_eq _ _ := rfl
  mass_orthonormal := by
    ext i j
    rw [edp079GalerkinMassMatrix_apply, Matrix.one_apply]
    exact (edp079P9Mode_mass hL i.val j.val).trans (by simp [Fin.val_inj])

/-- Concrete spectral eigen-Galerkin family given by the clamped–clamped beam modes. -/
noncomputable def edp079P9ClampedFamily (L : ℝ) (hL : 0 < L) :
    EDP079SpectralEigenGalerkinFamily L where
  finite N := edp079P9Finite L hL N
  eigenvalue := edp079P9Eigenvalue L
  eigenvalue_pos := edp079P9Eigenvalue_pos hL
  eigenvalue_strictMono := edp079P9Eigenvalue_strictMono hL
  eigenvalue_tendsto := edp079P9Eigenvalue_tendsto hL
  finite_eigenvalue _ _ := rfl
  mode_compatible N M i j h := by
    show edp079P9Mode L hL i.val = edp079P9Mode L hL j.val
    rw [h]
  stiffness_orthogonal N i j := by
    refine (edp079P9Mode_stiffness hL i.val j.val).trans ?_
    simp [Fin.val_inj]

/-! ### Documentation of the constructed family -/

@[simp]
theorem edp079P9ClampedFamily_eigenvalue (L : ℝ) (hL : 0 < L) (k : ℕ) :
    (edp079P9ClampedFamily L hL).eigenvalue k = (edp079P9Root k / L) ^ 4 := rfl

theorem edp079P9ClampedFamily_mode (L : ℝ) (hL : 0 < L) (N : ℕ) (i : Fin N) :
    ((edp079P9ClampedFamily L hL).finite N).toGalerkinFamily.mode i = edp079P9Mode L hL i.val :=
  rfl

/-- Explicit formula of the `i`-th mode: a normalization constant times
`cos (β x) - cosh (β x) - σ (sin (β x) - sinh (β x))`, with `β = y_i / L`. -/
theorem edp079P9ClampedFamily_phi (L : ℝ) (hL : 0 < L) (N : ℕ) (i : Fin N) (x : ℝ) :
    (((edp079P9ClampedFamily L hL).finite N).toGalerkinFamily.mode i).phi x =
      (Real.sqrt (∫ t in (0 : ℝ)..L, edp079P9RawMode L i.val t ^ 2))⁻¹ *
        (Real.cos (edp079P9Root i.val / L * x) - Real.cosh (edp079P9Root i.val / L * x) -
          (Real.cos (edp079P9Root i.val) - Real.cosh (edp079P9Root i.val)) /
              (Real.sin (edp079P9Root i.val) - Real.sinh (edp079P9Root i.val)) *
            (Real.sin (edp079P9Root i.val / L * x) - Real.sinh (edp079P9Root i.val / L * x))) :=
  rfl

/-- The fourth derivative stored in the finite families is `λ_i φ_i`. -/
theorem edp079P9ClampedFamily_mode_xxxx (L : ℝ) (hL : 0 < L) (N : ℕ) (i : Fin N) (x : ℝ) :
    ((edp079P9ClampedFamily L hL).finite N).mode_xxxx i x =
      (edp079P9Root i.val / L) ^ 4 *
        (((edp079P9ClampedFamily L hL).finite N).toGalerkinFamily.mode i).phi x :=
  rfl

end EDP079

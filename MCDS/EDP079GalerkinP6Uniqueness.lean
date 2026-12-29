module

public import MCDS.EDP079GalerkinP5Energy

/-! # Relative energy for weak–strong comparison in EDP 079

Subtracting only the spatial tangent of the total P5 energy does not separate
initial velocities. We use the relative kinetic energy and the Taylor remainder
of the bending/induration energy. The potential force is left in the work.
-/

@[expose] public section

open Filter Topology MeasureTheory
open scoped Real InnerProductSpace

namespace EDP079

local notation "space" => edp079P4SpaceMeasure
local notation "rect" => edp079P3SpacetimeMeasure

/-- On identical zero spatial data a nonzero clamped polynomial and its negative
have identical total energies, but positive relative kinetic energy.
The spatial tangent on the zero increment is zero, irrespective of stiffness. -/
theorem edp079P6_spatial_tangent_counterexample {ρ ε : ℝ} (hρ : 0 < ρ) :
    let b := fun x : ℝ => x ^ 2 * (1 - x) ^ 2
    let E := edp079P5Energy (space 1) (fun _ => 1) ρ ε 0 (fun _ => 0) 0 0 0
    E (fun x => -b x) - E b = 0 ∧
      0 < ρ / 2 * ∫ x, ((-b x) - b x) ^ 2 ∂space 1 := by
  let b := fun x : ℝ => x ^ 2 * (1 - x) ^ 2
  constructor
  · simp [edp079P5Energy, edp079P5Pair]
  · apply mul_pos (by positivity)
    rw [edp079P4SpaceMeasure, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
      (Continuous.intervalIntegrable (by fun_prop) ..) _ zero_lt_one
    intro x hx
    have hb : 0 < b x := mul_pos (sq_pos_of_pos hx.1) (sq_pos_of_pos (sub_pos.2 hx.2))
    exact sq_pos_of_neg (by change -b x - b x < 0; linarith)

noncomputable def edp079P6Elastic (ε c p w : ℝ) : ℝ := ε / 2 * w ^ 2 + c / 2 * p ^ 2 * w ^ 2

noncomputable def edp079P6ElasticRemainder (ε c p w r s : ℝ) : ℝ :=
  edp079P6Elastic ε c p w - edp079P6Elastic ε c r s -
    (c * r * s ^ 2 * (p - r) + (ε * s + c * r ^ 2 * s) * (w - s))

theorem edp079P6_elastic_taylor (ε c p w r s : ℝ) :
    edp079P6ElasticRemainder ε c p w r s =
      ε / 2 * (w - s) ^ 2 + c / 2 * (p * w - r * s) ^ 2 + c * r * s * (p - r) * (w - s) := by
  unfold edp079P6ElasticRemainder edp079P6Elastic
  ring

/-- Subtracting the *full kinetic tangent* at the initial endpoint produces
the relative kinetic energy with the same (positive) boundary weight. -/
theorem edp079P6_initial_cross_term (η₀ ρ ε c p w v r s V : ℝ) :
    η₀ * (ρ / 2 * v ^ 2 + edp079P6Elastic ε c p w) -
        η₀ * (ρ / 2 * V ^ 2 + edp079P6Elastic ε c r s) -
        η₀ * (ρ * V * (v - V) + c * r * s ^ 2 * (p - r) + (ε * s + c * r ^ 2 * s) * (w - s)) =
      η₀ * (ρ / 2 * (v - V) ^ 2 + edp079P6ElasticRemainder ε c p w r s) := by
  unfold edp079P6ElasticRemainder
  ring

noncomputable def edp079P6RelativeEnergy (L ρ ε c : ℝ) (p w v r s V : ℝ → ℝ) :=
  ∫ x, ρ / 2 * (v x - V x) ^ 2 + edp079P6ElasticRemainder ε c (p x) (w x) (r x) (s x) ∂space L

/-- A zero-trace primitive of an `L²` field; no continuity of its derivative
is used. The pointwise bound controls the induration, the integral one the transport. -/
theorem edp079P6_clamped_poincare {L : ℝ} (hL : 0 ≤ L) {p w : ℝ → ℝ}
    (hw : MemLp w 2 (space L)) (hp : p =ᵐ[space L] fun x => ∫ y in (0 : ℝ)..x, w y) :
    (∀ᵐ x ∂space L, p x ^ 2 ≤ L * ∫ y, w y ^ 2 ∂space L) ∧
      (∫ x, p x ^ 2 ∂space L) ≤ L ^ 2 * ∫ y, w y ^ 2 ∂space L := by
  have h₁ := memLp_const (μ := space L) (p := (2 : ENNReal)) (1 : ℝ)
  have ha := hw.norm
  have hpair : ⟪ha.toLp _, h₁.toLp _⟫_ℝ = ∫ y, ‖w y‖ ∂space L := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ha.coeFn_toLp, h₁.coeFn_toLp] with y hy h1
    rw [Real.inner_apply, hy, h1]; simp
  have hcs := real_inner_le_norm (ha.toLp _) (h₁.toLp _)
  rw [hpair] at hcs
  have hsq : (∫ y, ‖w y‖ ∂space L) ^ 2 ≤ L * ∫ y, w y ^ 2 ∂space L := by
    have h := pow_le_pow_left₀ (integral_nonneg (fun _ => norm_nonneg _)) hcs 2
    rw [mul_pow, edp079_memLp_norm_sq_integral, edp079_memLp_norm_sq_integral] at h
    simpa [Real.norm_eq_abs, edp079P4SpaceMeasure, setIntegral_const, Real.volume_real_Icc_of_le hL, mul_comm] using h
  have hi := hw.integrable (by norm_num)
  have hpt : ∀ᵐ x ∂space L, p x ^ 2 ≤ L * ∫ y, w y ^ 2 ∂space L := by
    filter_upwards [hp, ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx hxl
    rw [hx, intervalIntegral.integral_of_le hxl.1, ← integral_Icc_eq_integral_Ioc]
    have hsub := setIntegral_le_integral (μ := space L) hi.norm
      (.of_forall fun y => norm_nonneg (w y)) (s := Set.Icc 0 x)
    rw [edp079P4SpaceMeasure, Measure.restrict_restrict_of_subset (Set.Icc_subset_Icc_right hxl.2)] at hsub
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_integral_le_integral_abs.trans hsub) 2
    rw [sq_abs] at h
    exact h.trans hsq
  refine ⟨hpt, ?_⟩
  calc
    _ ≤ ∫ _ : ℝ, (L * ∫ y, w y ^ 2 ∂space L) ∂space L :=
      integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrable_const _) hpt
    _ = _ := by rw [setIntegral_const, Real.volume_real_Icc_of_le hL]; simp; ring

private theorem elastic_lower {ε c p w r s A D : ℝ} (hp : p ^ 2 ≤ A) (hr : r ^ 2 ≤ A)
    (hd : (p - r) ^ 2 ≤ D) :
    ε / 2 * (w - s) ^ 2 - 3 * |c| / 2 * (A * (w - s) ^ 2 + D * s ^ 2) ≤
      edp079P6ElasticRemainder ε c p w r s := by
  let a := p * (w - s)
  let b := (p - r) * s
  let d := r * (w - s)
  have H (z : ℝ) (hz : z ^ 2 ≤ A) : (z * (w - s)) ^ 2 ≤ A * (w - s) ^ 2 := by
    rw [mul_pow]; gcongr
  have hb : b ^ 2 ≤ D * s ^ 2 := by dsimp [b]; rw [mul_pow]; gcongr
  have h₁ : (a + b) ^ 2 ≤ 2 * (A * (w - s) ^ 2 + D * s ^ 2) := by
    nlinarith only [sq_nonneg (a - b), H p hp, hb, show a = p * (w - s) from rfl]
  have h₂ : |d * b| ≤ (A * (w - s) ^ 2 + D * s ^ 2) / 2 := by
    apply abs_le.2
    constructor <;> nlinarith only [sq_nonneg (d + b), sq_nonneg (d - b), H r hr, hb,
      show d = r * (w - s) from rfl]
  rw [edp079P6_elastic_taylor, show p * w - r * s = a + b by dsimp [a,b]; ring,
    show c * r * s * (p - r) * (w - s) = c * (d * b) by dsimp [d,b]; ring]
  have h₃ := mul_le_mul_of_nonneg_right (neg_abs_le c) (sq_nonneg (a + b))
  have h₄ := neg_abs_le (c * (d * b))
  rw [abs_mul] at h₄
  linarith [mul_le_mul_of_nonneg_left h₁ (abs_nonneg c), mul_le_mul_of_nonneg_left h₂ (abs_nonneg c)]

/-- Slice coercivity for rough curvatures, using their clamped slope primitives.
`B` bounds squared norms of *both* curvatures, not a spacetime norm. -/
theorem edp079P6_relative_energy_coercive {L B : ℝ} (hL : 0 ≤ L) (ρ ε c : ℝ)
    {p w v r s V : ℝ → ℝ} (hw : MemLp w 2 (space L)) (hs : MemLp s 2 (space L))
    (hv : MemLp v 2 (space L)) (hV : MemLp V 2 (space L))
    (hp : p =ᵐ[space L] fun x => ∫ y in (0 : ℝ)..x, w y)
    (hr : r =ᵐ[space L] fun x => ∫ y in (0 : ℝ)..x, s y)
    (hwB : (∫ x, w x ^ 2 ∂space L) ≤ B) (hsB : (∫ x, s x ^ 2 ∂space L) ≤ B) :
    ρ / 2 * (∫ x, (v x - V x) ^ 2 ∂space L) +
      (ε - 6 * |c| * L * B) / 2 * (∫ x, (w x - s x) ^ 2 ∂space L) ≤
      edp079P6RelativeEnergy L ρ ε c p w v r s V := by
  let D := ∫ x, (w x - s x) ^ 2 ∂space L
  have hD : 0 ≤ D := integral_nonneg fun _ => sq_nonneg _
  have diff : (fun x => p x - r x) =ᵐ[space L] fun x => ∫ y in (0 : ℝ)..x, (w y - s y) := by
    filter_upwards [hp, hr, ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx hy hxl
    have I {f : ℝ → ℝ} (h : MemLp f 2 (space L)) : IntervalIntegrable f volume 0 x :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hxl.1).2
        (IntegrableOn.mono_set (h.integrable (by norm_num)) (Set.Icc_subset_Icc_right hxl.2))
    rw [intervalIntegral.integral_sub (I hw) (I hs), hx, hy]
  have bound {f g : ℝ → ℝ} (hg : MemLp g 2 (space L))
      (hf : f =ᵐ[space L] fun x => ∫ y in (0 : ℝ)..x, g y) (hB : (∫ y, g y ^ 2 ∂space L) ≤ B) :
      ∀ᵐ x ∂space L, f x ^ 2 ≤ L * B :=
    (edp079P6_clamped_poincare hL hg hf).1.mono fun _ h => h.trans (by gcongr)
  have pb := bound hw hp hwB
  have rb := bound hs hr hsB
  have top {f g : ℝ → ℝ} (hg : MemLp g 2 (space L))
      (hf : f =ᵐ[space L] fun x => ∫ y in (0 : ℝ)..x, g y) (hfB : ∀ᵐ x ∂space L, f x ^ 2 ≤ L * B) :
      MemLp f ⊤ (space L) := by
    have hc := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := L)
      (f := g) (by rw [Set.uIcc_of_le hL]; exact hg.integrable (by norm_num))
    rw [Set.uIcc_of_le hL] at hc
    refine MemLp.of_bound ((hc.aestronglyMeasurable measurableSet_Icc).congr hf.symm) (√(L * B)) ?_
    exact hfB.mono fun x hx => Real.le_sqrt_of_sq_le (by simpa using hx)
  have pt := top hw hp pb
  have rt := top hs hr rb
  have pw : MemLp (fun x => p x * w x) 2 (space L) := pt.mul hw
  have rs : MemLp (fun x => r x * s x) 2 (space L) := rt.mul hs
  have e : Integrable (fun x => edp079P6ElasticRemainder ε c (p x) (w x) (r x) (s x)) (space L) := by
    simp_rw [edp079P6_elastic_taylor, show ∀ x, c * r x * s x * (p x - r x) * (w x - s x) =
      c * ((r x * s x) * ((p x - r x) * (w x - s x))) by intro x; ring]
    exact (((hw.sub hs).integrable_sq.const_mul _).add ((pw.sub rs).integrable_sq.const_mul _)).add
      ((rs.integrable_mul ((pt.sub rt).mul (hw.sub hs) : MemLp _ 2 _)).const_mul _)
  have HD : Integrable (fun x => (w x - s x) ^ 2) (space L) := (hw.sub hs).integrable_sq
  have HS : Integrable (fun x => s x ^ 2) (space L) := hs.integrable_sq
  have low := integral_mono_ae (HD.const_mul (ε / 2) |>.sub
    (((HD.const_mul (L * B)).add (HS.const_mul (L * D))).const_mul (3 * |c| / 2))) e
    (by filter_upwards [pb, rb, (edp079P6_clamped_poincare hL (hw.sub hs) diff).1] with x hx hy hz
        exact elastic_lower hx hy hz)
  change (∫ x, ε / 2 * (w x - s x) ^ 2 - 3 * |c| / 2 *
    (L * B * (w x - s x) ^ 2 + L * D * s x ^ 2) ∂space L) ≤ _ at low
  rw [integral_sub (g := fun x => 3 * |c| / 2 * (L * B * (w x - s x) ^ 2 + L * D * s x ^ 2))
    (HD.const_mul (ε / 2)) (((HD.const_mul (L * B)).add (HS.const_mul (L * D))).const_mul (3 * |c| / 2)),
    integral_const_mul, integral_const_mul, integral_add (HD.const_mul _) (HS.const_mul _),
    integral_const_mul, integral_const_mul] at low
  change ε / 2 * D - 3 * |c| / 2 * (L * B * D + L * D * _) ≤ _ at low
  rw [edp079P6RelativeEnergy, integral_add (f := fun x => ρ / 2 * (v x - V x) ^ 2)
    ((hv.sub hV).integrable_sq.const_mul _) e, integral_const_mul]
  apply add_le_add le_rfl
  change (ε - 6 * |c| * L * B) / 2 * D ≤ _
  linarith [mul_le_mul_of_nonneg_left hsB (show 0 ≤ 3 * |c| / 2 * (L * D) by positivity)]

/-- P5 smallness with the *same* curvature ball makes the relative elastic
coercivity coefficient strictly positive. -/
theorem edp079P6_coercivity_gap {ε c L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B)
    (h : 4 * |c| * L * B * edp079VirialA2Constant < ε) : 0 < ε - 6 * |c| * L * B := by
  have h₁ : 4 ≤ 4 * (1 + Real.pi ^ 4) / Real.pi ^ 2 := by
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [sq_nonneg (Real.pi ^ 2 - 1), sq_nonneg Real.pi]
  have h₂ : (3 / 2 : ℝ) ≤ √edp079VirialA2TestConstant := by
    apply Real.le_sqrt_of_sq_le
    unfold edp079VirialA2TestConstant
    apply (le_div_iff₀ (by positivity)).2
    have hden := sub_pos.2 Real.one_lt_sqrt_two
    have hn : 0 ≤ (6053 / 105 : ℝ) * (2 * √2 / (√2 - 1)) := by positivity
    linarith [Real.pi_lt_four]
  have ht : (3 / 2 : ℝ) ≤ edp079VirialA2Constant := by
    unfold edp079VirialA2Constant
    simpa only [one_mul] using mul_le_mul (show 1 ≤ √(6/5 : ℝ) by
      apply Real.le_sqrt_of_sq_le; norm_num) h₂ (by norm_num) (Real.sqrt_nonneg _)
  linarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ 4 * |c| * L * B by positivity)]

/-- Pointwise polarization of the dissipative and signed transport work.
The last summand has no sign, even when viscosity and damping are positive. -/
theorem edp079P6_cross_work (ν γ κ q Q v V p r : ℝ) :
    (ν * q ^ 2 + γ * v ^ 2 + κ * p * v) + (ν * Q ^ 2 + γ * V ^ 2 + κ * r * V) -
      (ν * q * Q + γ * v * V + κ * p * V) - (ν * Q * q + γ * V * v + κ * r * v) =
    ν * (q - Q) ^ 2 + γ * (v - V) ^ 2 + κ * (p - r) * (v - V) := by ring

/-- Taylor remainders of the two elastic forces. Only the *reference*
curvature `s`, not the weak curvature `w`, needs an `L∞` bound. -/
theorem edp079P6_induration_work_bound {c p w r s rt st H J : ℝ}
    (hp : |p| ≤ H) (hr : |r| ≤ H) (hs : |s| ≤ H) (ht : |rt| ≤ J) (ht' : |st| ≤ J) :
    |c * ((p * w ^ 2 - r * s ^ 2 - s ^ 2 * (p - r) - 2 * r * s * (w - s)) * rt +
      (p ^ 2 * w - r ^ 2 * s - 2 * r * s * (p - r) - r ^ 2 * (w - s)) * st)| ≤
      3 * |c| * J * H * ((p - r) ^ 2 + (w - s) ^ 2) := by
  let a := p - r
  let b := w - s
  have hH := (abs_nonneg _).trans hp
  have hj := (abs_nonneg _).trans ht
  have hy : 2 * (|a| * |b|) ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  have h₁ : |p * b ^ 2 + 2 * s * (a * b)| ≤ H * b ^ 2 + H * (a ^ 2 + b ^ 2) := by
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul (2 * s), abs_mul 2, abs_mul a, abs_of_nonneg (sq_nonneg b)]
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg b), mul_le_mul_of_nonneg_left hy hH,
      mul_le_mul_of_nonneg_right hs (mul_nonneg (abs_nonneg a) (abs_nonneg b))]
  have h₂ : |s * a ^ 2 + (p + r) * (a * b)| ≤ H * a ^ 2 + H * (a ^ 2 + b ^ 2) := by
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul (p+r), abs_mul a, abs_of_nonneg (sq_nonneg a)]
    have hpr : |p + r| ≤ 2 * H := (abs_add_le ..).trans (by linarith)
    nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg a), mul_le_mul_of_nonneg_left hy hH,
      mul_le_mul_of_nonneg_right hpr (mul_nonneg (abs_nonneg a) (abs_nonneg b))]
  rw [show p * w ^ 2 - r * s ^ 2 - s ^ 2 * (p - r) - 2 * r * s * (w - s) =
    p * b ^ 2 + 2 * s * (a * b) by dsimp [a,b]; ring,
    show p ^ 2 * w - r ^ 2 * s - 2 * r * s * (p - r) - r ^ 2 * (w - s) =
    s * a ^ 2 + (p + r) * (a * b) by dsimp [a,b]; ring, abs_mul]
  change _ ≤ 3 * |c| * J * H * (a ^ 2 + b ^ 2)
  calc
    _ ≤ |c| * (|(p * b ^ 2 + 2 * s * (a * b)) * rt| + |(s * a ^ 2 + (p+r) * (a*b)) * st|) :=
      mul_le_mul_of_nonneg_left (abs_add_le ..) (abs_nonneg _)
    _ ≤ |c| * ((H * b ^ 2 + H * (a ^ 2 + b ^ 2)) * J + (H * a ^ 2 + H * (a ^ 2 + b ^ 2)) * J) := by
      simp only [abs_mul _ rt, abs_mul _ st]; gcongr
    _ = _ := by ring

/-- No choice of sign for transport or for the potential is required. `K` is
the local Lipschitz bound on the common displacement range. -/
theorem edp079P6_lower_order_work_bound {κ K f F u U p r v V : ℝ} (hK : 0 ≤ K)
    (hf : |f - F| ≤ K * |u - U|) :
    |(f - F) * (v - V) - κ * (p - r) * (v - V)| ≤
      K / 2 * ((u - U) ^ 2 + (v - V) ^ 2) + |κ| / 2 * ((p - r) ^ 2 + (v - V) ^ 2) := by
  apply (abs_sub ..).trans
  simp only [abs_mul]
  have young (a b : ℝ) : 2 * (|a| * |b|) ≤ a ^ 2 + b ^ 2 := by
    nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  nlinarith only [mul_le_mul_of_nonneg_right hf (abs_nonneg (v - V)),
    mul_le_mul_of_nonneg_left (young (u-U) (v-V)) hK, mul_le_mul_of_nonneg_left (young (p-r) (v-V)) (abs_nonneg κ)]

/-- P5 preparation upgrades the *interior* P4 slope identity to an identity
with its initial value, including for nonseparated space–time tests. -/
theorem EDP079P4ModalLimit.preparedSlopeTrace {T L ρ ν γ ε κ c : ℝ} {hL : 0 < L}
    {F : EDP079SpectralEigenGalerkinFamily L} {a : ∀ n, EDP079GalerkinTrajectory n}
    {Vprime : ℝ → ℝ} {u₀ p₀ w₀ u₁ : Lp ℝ 2 (space L)} {s : ℕ → ℕ}
    {u p w v q : Lp ℝ 2 (rect T L)}
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (I : EDP079P5PreparedData F a u₀ p₀ w₀ u₁) (hT : 0 ≤ T) :
    EDP079P4TimeDerivativeWithTrace T L p q p₀ := by
  intro ζ ζt hζ
  have hp := EDP079P4WeakLimit.of_strong (fun j => edp079P3SlopeField_memLp F a T (s j)) M.slope
  apply tendsto_nhds_unique_of_eventuallyEq ((M.velocityX ζ hζ.mem).add (hp ζt hζ.mem_t))
    (((I.slope.tested hζ.initial).comp M.indices.tendsto_atTop).neg)
  refine .of_forall fun j => edp079P4_time_integration_by_parts hT
    (edp079P3SlopeField_memLp F a T (s j)) (edp079P4_velocityX_mem F a T (s j))
    (fun t x => edp079GalerkinFieldX_hasDerivAt _ _ t x) (fun x => ?_) hζ
  apply Continuous.continuousOn
  change Continuous (fun t => ∑ i, (a (s j)).dVelocity t i * ((F.finite (s j)).toGalerkinFamily.mode i).phix x)
  apply continuous_finsetSum
  intro i _
  exact (continuous_iff_continuousAt.2 (fun t => ((a (s j)).hasDerivAt_dVelocity t i).continuousAt)).mul
    continuous_const

/-- Mixed elastic integration by parts. With smooth reference forces `A,B`,
take `Z = η (Bₓₓ − Aₓ)` and `a,b = ∂ₜ(η A), ∂ₜ(η B)`. All high derivatives
fall on the test. The boundary pairing is on `u₀`, not on an arbitrary slice
`w(0)`; no second derivative of the weak velocity occurs. -/
theorem edp079P6_elastic_cross_cancellation {T L : ℝ} {u p w v : Lp ℝ 2 (rect T L)}
    {u₀ : Lp ℝ 2 (space L)} (S : EDP079P3WeakSpatialIdentification T L u p w)
    (H : EDP079P4TimeDerivativeWithTrace T L u v u₀)
    {Z a ax b bx bxx : ℝ × ℝ → ℝ} (ha : EDP079P3SpatialTestPair T L a ax)
    (hb : EDP079P3SpatialTestPair T L b bx) (hbx : EDP079P3SpatialTestPair T L bx bxx)
    (hZ : EDP079P4TimeTestPair T L Z (fun z => bxx z - ax z)) :
    (∫ z, v z * Z z ∂rect T L) + (∫ z, p z * a z ∂rect T L) + (∫ z, w z * b z ∂rect T L) =
      -(∫ x, u₀ x * Z (0,x) ∂space L) := by
  have h := H _ _ hZ
  simp_rw [mul_sub] at h
  rw [integral_sub (f := fun z => u z * bxx z) (g := fun z => u z * ax z)
    ((Lp.memLp u).integrable_mul hbx.memLp_x) ((Lp.memLp u).integrable_mul ha.memLp_x)] at h
  rw [S.slope a ax ha, S.second hb hbx]
  linarith

/-- Removing the potential from the P5 energy is an identity, not a convexity
assumption. The derivative is taken *before* passage to the weak velocity.
In particular the initial potential is that of the prepared displacement. -/
theorem edp079P6_potential_chain {T L ρ ν γ ε κ c B K : ℝ} {hL : 0 < L} (hT : 0 ≤ T)
    {F : EDP079SpectralEigenGalerkinFamily L} {a : ∀ n, EDP079GalerkinTrajectory n}
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    {u₀ p₀ w₀ u₁ : Lp ℝ 2 (space L)} {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (rect T L)}
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (I : EDP079P5PreparedData F a u₀ p₀ w₀ u₁)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField F a n (t,x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P4VelocityField F a n (t,x) ^ 2) ≤ K) (η : EDP079P4TimeTest T) :
    (∫ z, -η.eta' z.1 * P (u z) ∂rect T L) + (∫ z, v z * (η.eta z.1 * Vprime (u z)) ∂rect T L) =
      η.eta 0 * ∫ x, P (u₀ x) ∂space L := by
  have : IsFiniteMeasure (rect T L) := by unfold edp079P3SpacetimeMeasure; infer_instance
  let U := edp079P3DisplacementField F a
  let V := edp079P4VelocityField F a
  let rad := √(L * (L ^ 2 * B))
  have hc : Continuous P := continuous_iff_continuousAt.2 fun y => (hP y).continuousAt
  have bd n t (ht : t ∈ Set.Icc 0 T) x (hx : x ∈ Set.Icc 0 L) : |U n (t,x)| ≤ rad :=
    edp079Galerkin_displacement_abs_of_curvature F a n hL t (hB n t ht) x hx
  have box : ∀ᵐ z ∂rect T L, z ∈ Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) L := by
    rw [edp079P3SpacetimeMeasure, Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  have hp := edp079P4_potential_tendsto (Real.sqrt_nonneg _) hc.continuousOn
    (EDP079P4StrongLimit.of_Lp M.displacement (fun j => (edp079P3DisplacementField_memLp F a T (s j)).coeFn_toLp)
      EventuallyEq.rfl) (fun j => box.mono fun z hz => bd (s j) z.1 hz.1 z.2 hz.2)
  have hp₀ := edp079P4_potential_tendsto (Real.sqrt_nonneg _) hc.continuousOn I.displacement
    (fun n => (ae_restrict_mem (μ := volume) measurableSet_Icc).mono (bd n 0 ⟨le_rfl,hT⟩))
  have mem {b : ℝ → ℝ} (hb : ContinuousOn b (Set.Icc 0 T)) (r : ENNReal) :
      MemLp (fun z : ℝ × ℝ => b z.1) r (rect T L) := (edp079P4_interval_memLp hb r).comp_fst (space L)
  have hζ : EDP079P4TimeTestPair T L (fun z => η.eta z.1) (fun z => η.eta' z.1) :=
    ⟨mem η.hc 2, mem η.hdc 2, memLp_const (μ := space L) (p := (2 : ENNReal)) (η.eta 0), fun _ _ => η.hc, fun _ _ => η.hdc,
      fun _ _ t ht => η.deriv t ht, fun _ _ => η.zero_T⟩
  have hwork := M.velocity.weighted_work (fun j => edp079P4_velocity_mem F a T (s j))
    (fun j => edp079P4_velocity_norm_bound F a hT hL.le (s j) (hK _)) M.nonlinear.potential (mem η.hc ⊤)
  have ht := (hp.tested (mem η.hdc 2)).sub hwork
  have hi := ((hp₀.tested (memLp_const (μ := space L) (p := (2 : ENNReal)) (η.eta 0))).comp M.indices.tendsto_atTop).neg
  have eqn := tendsto_nhds_unique_of_eventuallyEq ht hi (by
    refine .of_forall fun j => ?_
    let b := (F.finite (s j)).toGalerkinFamily
    have fields := edp079P5_fields_continuousOn (T := T) F a hL.le (s j)
    have h := edp079P4_time_integration_by_parts hT (hp.memSeq j)
      (g := fun z => -Vprime (U (s j) z) * V (s j) z)
      (edp079P3_memLp_of_continuousOn ((hVp.comp_continuousOn fields.1).neg.mul fields.2.2.2.1))
      (fun t x => (hP _).comp t (edp079GalerkinField_hasDerivAt b (a (s j)) t x))
      (fun x t _ => ((hVp.continuousAt.comp (edp079GalerkinField_hasDerivAt b (a (s j)) t x).continuousAt).neg.mul
        (edp079GalerkinFieldT_hasDerivAt b (a (s j)) t x).continuousAt).continuousWithinAt) hζ
    change (∫ z, P (U (s j) z) * η.eta' z.1 ∂rect T L) -
      (∫ z, V (s j) z * (η.eta z.1 * Vprime (U (s j) z)) ∂rect T L) =
        -(∫ x, P (U (s j) (0,x)) * η.eta 0 ∂space L)
    simp only [neg_mul, integral_neg] at h
    simpa only [U, V, sub_eq_neg_add, mul_assoc, mul_comm, mul_left_comm] using h)
  change (∫ z, P (u z) * η.eta' z.1 ∂rect T L) - _ = -(∫ x, P (u₀ x) * η.eta 0 ∂space L) at eqn
  simp_rw [neg_mul, mul_comm (η.eta' _) _, integral_neg]
  rw [integral_mul_const] at eqn
  linarith only [eqn]

/-- Localizing a signed `L¹` density by nonnegative continuous tests.
Approximate the density itself in `L¹`, then clamp its positive part to `[0,1]`
before dominated convergence. No regularity of its time representative is needed. -/
private theorem nonpos_of_tests {T : ℝ} {f : ℝ → ℝ} (hf : Integrable f (space T))
    (h : ∀ g : ℝ → ℝ, Continuous g → (∀ t, 0 ≤ g t) → (∫ t, g t * f t ∂space T) ≤ 0) :
    ∀ᵐ t ∂space T, f t ≤ 0 := by
  let μ := space T
  let clip (x : ℝ) := min 1 (max 0 x)
  have hc : Continuous clip := continuous_const.min (continuous_const.max continuous_id)
  have hpos x : 0 ≤ clip x := le_min zero_le_one (le_max_left ..)
  have hle x : ‖clip x‖ ≤ 1 := by rw [Real.norm_of_nonneg (hpos x)]; exact min_le_left ..
  have h₁ := memLp_one_iff_integrable.2 hf
  obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.mp
    (BoundedContinuousFunction.toLp_denseRange ℝ μ ℝ (by norm_num : (1 : ENNReal) ≠ ⊤) (h₁.toLp _))
  choose g hg using hy
  have hμ : TendstoInMeasure μ (fun n => ⇑(g n)) atTop f :=
    TendstoInMeasure.congr (fun n => hg n ▸ BoundedContinuousFunction.coeFn_toLp 1 μ ℝ (g n))
      h₁.coeFn_toLp (tendstoInMeasure_of_tendsto_Lp hlim)
  obtain ⟨k, _, hk⟩ := hμ.exists_seq_tendsto_ae
  have m : AEStronglyMeasurable (fun t => clip (f t)) μ := hc.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have hi : Integrable (fun t => clip (f t) * f t) μ := by
    simpa only [mul_comm] using hf.mul_bdd m (.of_forall fun t => hle (f t))
  have ht : Tendsto (fun n => ∫ t, clip (g (k n) t) * f t ∂μ) atTop
      (𝓝 (∫ t, clip (f t) * f t ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun t => ‖f t‖)
      (fun n => (hc.comp (g (k n)).continuous).aestronglyMeasurable.mul hf.aestronglyMeasurable) hf.norm
    · intro n
      exact .of_forall fun t => (norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) (hle _))
    · exact hk.mono fun t ht => (hc.continuousAt.tendsto.comp ht).mul_const (f t)
  have hp : ∀ᵐ t ∂μ, 0 ≤ clip (f t) * f t := .of_forall fun t => by
    by_cases H : 0 ≤ f t
    · exact mul_nonneg (hpos _) H
    · simp [clip, max_eq_left (le_of_not_ge H)]
  have hz := (integral_eq_zero_iff_of_nonneg_ae hp hi).1
    (le_antisymm (le_of_tendsto' ht fun n => h _ (hc.comp (g (k n)).continuous) (fun _ => hpos _))
      (integral_nonneg_of_ae hp))
  filter_upwards [hz] with t ht
  by_contra! hft
  exact (mul_pos (lt_min zero_lt_one (lt_max_of_lt_right hft)) hft).ne' ht

/-- A P2 uniform spatial bound survives on almost every time slice, even
for a merely weak velocity. This is stronger than the spacetime bound `T B`. -/
theorem EDP079P4WeakLimit.slice_square_bound {T L B : ℝ} {f : ℕ → ℝ × ℝ → ℝ}
    {v : Lp ℝ 2 (rect T L)} (H : EDP079P4WeakLimit (rect T L) f v)
    (hf : ∀ n, MemLp (f n) 2 (rect T L))
    (hB : ∀ n, ∀ᵐ t ∂space T, (∫ x, f n (t,x) ^ 2 ∂space L) ≤ B) :
    ∀ᵐ t ∂space T, (∫ x, v (t,x) ^ 2 ∂space L) ≤ B := by
  have hv := (Lp.memLp v).integrable_sq
  have hI : Integrable (fun t => ∫ x, v (t,x) ^ 2 ∂space L) (space T) := hv.integral_prod_left
  apply Eventually.mono (nonpos_of_tests (hI.sub (integrable_const B)) ?_) (fun _ ht => sub_nonpos.mp ht)
  intro g hg hg₀
  have hb := edp079P4_interval_memLp (L := T) hg.continuousOn ⊤
  obtain ⟨m, hm, hle⟩ := edp079P5_weighted_square_minorant hf H (hb.comp_fst (space L))
    (.of_forall fun z => hg₀ z.1)
  have cmp : (∫ z, g z.1 * v z ^ 2 ∂rect T L) ≤ ∫ t, g t * B ∂space T := by
    apply le_of_tendsto' hm fun n => (hle n).trans ?_
    rw [edp079P4_time_weight_pair hg.continuousOn (hf n).integrable_sq]
    apply integral_mono_ae (hb.integrable_mul (memLp_one_iff_integrable.2 (hf n).integrable_sq.integral_prod_left))
      (hg.continuousOn.integrableOn_compact isCompact_Icc |>.mul_const B)
    exact (hB n).mono fun t ht => mul_le_mul_of_nonneg_left ht (hg₀ t)
  rw [edp079P4_time_weight_pair hg.continuousOn hv] at cmp
  change (∫ t, g t * ((∫ x, v (t,x) ^ 2 ∂space L) - B) ∂space T) ≤ 0
  simp_rw [mul_sub]
  rw [integral_sub (f := fun t => g t * ∫ x, v (t,x) ^ 2 ∂space L) (g := fun t => g t * B)
    (hb.integrable_mul (memLp_one_iff_integrable.2 hI)) ((hg.continuousOn.integrableOn_compact isCompact_Icc).mul_const B)]
  exact sub_nonpos.mpr cmp

/-- Dual Grönwall for P5 weights. The test solving `-η' = g + Cη`, `η(T)=0`,
gives the exponential estimate directly; `R` need only be integrable. This is
a scalar implication, not an assumption that the PDE supplies its premise. -/
theorem edp079P6_weighted_gronwall {T C R₀ : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) {R : ℝ → ℝ}
    (hR : Integrable R (space T))
    (h : ∀ ψ : ℝ → ℝ, Continuous ψ → (∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ ψ t) →
      (∫ t, ψ t * R t ∂space T) ≤ (∫ t in (0 : ℝ)..T, ψ t) * R₀ +
        C * ∫ t, (∫ s in t..T, ψ s) * R t ∂space T) :
    ∀ᵐ t ∂space T, R t ≤ R₀ * Real.exp (C * t) := by
  let E (t : ℝ) := R₀ * Real.exp (C * t)
  have hE : Continuous E := by dsimp [E]; fun_prop
  have hEint : Integrable E (space T) := hE.continuousOn.integrableOn_compact isCompact_Icc
  suffices hh : ∀ᵐ t ∂space T, R t - E t ≤ 0 from hh.mono fun _ ht => sub_nonpos.mp ht
  apply nonpos_of_tests (hR.sub hEint)
  intro g hg hpos
  let G (t : ℝ) := Real.exp (C * t) * g t
  have hG : Continuous G := by dsimp [G]; fun_prop
  let e (t : ℝ) := Real.exp (-C * t) * ∫ s in t..T, G s
  let ψ (t : ℝ) := g t + C * e t
  have ed (t : ℝ) : HasDerivAt e (-ψ t) t := by
    have hd := (((hasDerivAt_id t).const_mul (-C)).exp).mul
      (intervalIntegral.integral_hasDerivAt_left (hG.intervalIntegrable t T)
        hG.aestronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt)
    convert hd using 1
    · rfl
    · dsimp [ψ,e,G]
      rw [neg_mul, Real.exp_neg]
      field_simp
      ring
  have he : Continuous e := continuous_iff_continuousAt.2 fun t => (ed t).continuousAt
  have hψ : Continuous ψ := hg.add (he.const_mul C)
  have ep (t : ℝ) (ht : t ≤ T) : 0 ≤ e t := mul_nonneg (Real.exp_pos _).le
    (intervalIntegral.integral_nonneg ht fun s _ => mul_nonneg (Real.exp_pos _).le (hpos s))
  have e_eq (t : ℝ) (ht : t ≤ T) : (∫ s in t..T, ψ s) = e t := by
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht he.neg.continuousOn
      (fun x _ => by simpa only [neg_neg] using (ed x).neg) (hψ.intervalIntegrable t T)
    simpa [e] using hh
  have hh := h ψ hψ (fun t ht => add_nonneg (hpos t) (mul_nonneg hC (ep t ht.2)))
  rw [e_eq 0 hT, integral_congr_ae (f := fun t => (∫ s in t..T, ψ s) * R t) (g := fun t => e t * R t)
    ((ae_restrict_mem (μ := volume) measurableSet_Icc).mono fun t ht => congrArg (· * R t) (e_eq t ht.2))] at hh
  have integ {b : ℝ → ℝ} (hb : Continuous b) {a : ℝ → ℝ} (ha : Integrable a (space T)) :
      Integrable (fun t => b t * a t) (space T) :=
    (edp079P4_interval_memLp hb.continuousOn ⊤).integrable_mul (memLp_one_iff_integrable.2 ha)
  have hs : (∫ t, ψ t * R t ∂space T) =
      (∫ t, g t * R t ∂space T) + C * ∫ t, e t * R t ∂space T := by
    simp only [ψ, add_mul, mul_assoc]
    rw [integral_add (integ hg hR) ((integ he hR).const_mul C), integral_const_mul]
  have hz : e 0 * R₀ = ∫ t, g t * E t ∂space T := by
    simp only [e, mul_zero, Real.exp_zero, one_mul, G, E,
      intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
    rw [← integral_mul_const]
    congr 1; funext t; ring
  change (∫ t, g t * (R t - E t) ∂space T) ≤ 0
  simp_rw [mul_sub]
  rw [integral_sub (integ hg hR) (integ hg hEint)]
  linarith [hs, hz]

/-- At zero initial distance the weighted inequality also kills the relative
dissipation. No estimate for a second spatial derivative of velocity is needed. -/
theorem edp079P6_zero_energy_and_dissipation {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    {R D : ℝ → ℝ} (hR : Integrable R (space T)) (hD : Integrable D (space T))
    (hRp : 0 ≤ᵐ[space T] R) (hDp : 0 ≤ᵐ[space T] D)
    (h : ∀ ψ : ℝ → ℝ, Continuous ψ → (∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ ψ t) →
      (∫ t, ψ t * R t ∂space T) + (∫ t, (∫ s in t..T, ψ s) * D t ∂space T) ≤
        C * ∫ t, (∫ s in t..T, ψ s) * R t ∂space T) :
    R =ᵐ[space T] 0 ∧ D =ᵐ[space T] 0 := by
  have zeroR := edp079P6_weighted_gronwall (R₀ := 0) hT hC hR (fun ψ hc hp => by
    rw [mul_zero, zero_add]
    apply (le_add_of_nonneg_right (b := ∫ t, (∫ s in t..T, ψ s) * D t ∂space T) ?_).trans (h ψ hc hp)
    apply integral_nonneg_of_ae
    filter_upwards [hDp, ae_restrict_mem (μ := volume) measurableSet_Icc] with t hd ht
    exact mul_nonneg (intervalIntegral.integral_nonneg ht.2 (fun s hs => hp s ⟨ht.1.trans hs.1, hs.2⟩)) hd)
  have hz : R =ᵐ[space T] 0 := zeroR.mp (hRp.mono fun t hp hr => le_antisymm (by simpa using hr) hp)
  refine ⟨hz, ?_⟩
  have h₁ := h (fun _ => 1) continuous_const (fun _ _ => zero_le_one)
  simp only [one_mul, intervalIntegral.integral_const, smul_eq_mul, mul_one] at h₁
  have hzt : ∫ t, (T - t) * R t ∂space T = 0 := by
    rw [← integral_zero (μ := space T) (G := ℝ)]
    exact integral_congr_ae (hz.mono fun t ht => by simp [ht])
  rw [integral_congr_ae (g := fun _ => (0 : ℝ)) hz, integral_zero, zero_add, hzt, mul_zero] at h₁
  have pos : ∀ᵐ t ∂space T, 0 < T - t := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := T)),
      (space T).ae_ne T] with t ht ht'
    exact sub_pos.mpr (lt_of_le_of_ne ht.2 ht')
  have nn := pos.mp (hDp.mono fun t ht hp => mul_nonneg hp.le ht)
  have hi : Integrable (fun t => (T - t) * D t) (space T) :=
    (edp079P4_interval_memLp (L := T) (continuous_const.sub continuous_id).continuousOn ⊤).integrable_mul
      (memLp_one_iff_integrable.2 hD)
  have hzero := (integral_eq_zero_iff_of_nonneg_ae nn hi).1 (le_antisymm h₁ (integral_nonneg_of_ae nn))
  exact hzero.mp (pos.mono fun t ht hzero => (mul_eq_zero.mp hzero).resolve_left ht.ne')

/-- Spatial norm estimates for the relative energy below are applied on the
full-measure time set supplied by P4, not at arbitrary time slices. -/
private theorem memLp_slices {T L : ℝ} {b : ℝ × ℝ → ℝ} (hb : MemLp b 2 (rect T L)) :
    ∀ᵐ t ∂space T, MemLp (fun x => b (t,x)) 2 (space L) :=
  edp079P4_memLp_slices hb

/-- The spatial primitive with zero left trace is closed under the two
strong P3 convergences. Extract on the scalar *slice error*, not only on
pointwise curvatures (pointwise convergence would not justify the primitive). -/
private theorem primitive_closed {T L : ℝ} (hL : 0 ≤ L) {f g : ℕ → ℝ × ℝ → ℝ}
    {p w : Lp ℝ 2 (rect T L)} (hf : ∀ n, MemLp (f n) 2 (rect T L)) (hg : ∀ n, MemLp (g n) 2 (rect T L))
    (hp : Tendsto (fun n => (hf n).toLp _) atTop (𝓝 p)) (hw : Tendsto (fun n => (hg n).toLp _) atTop (𝓝 w))
    (hprim : ∀ n t x, x ∈ Set.Icc (0 : ℝ) L → f n (t,x) = ∫ y in (0 : ℝ)..x, g n (t,y)) :
    ∀ᵐ t ∂space T, (fun x => p (t,x)) =ᵐ[space L] fun x => ∫ y in (0 : ℝ)..x, w (t,y) := by
  let d n t := ∫ x, (g n (t,x) - w (t,x)) ^ 2 ∂space L
  have hm n := (hg n).sub (Lp.memLp w)
  have hd n : Integrable (d n) (space T) := (hm n).integrable_sq.integral_prod_left
  have normD n : ‖(hd n).toL1 _‖ = ‖(hg n).toLp _ - w‖ ^ 2 := by
    rw [L1.norm_eq_integral_norm]
    calc
      _ = ∫ t, d n t ∂space T := integral_congr_ae ((hd n).coeFn_toL1.mono fun t ht => by
        rw [ht, Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)])
      _ = ‖(hm n).toLp _‖ ^ 2 := by
        rw [edp079_memLp_norm_sq_integral]
        exact (integral_prod (μ := space T) (ν := space L) _ (hm n).integrable_sq).symm
      _ = _ := by rw [MemLp.toLp_sub (hg n) (Lp.memLp w), Lp.toLp_coeFn]
  have hw' : Tendsto (fun n => (hd n).toL1 _) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [normD]
    simpa only [dist_eq_norm, zero_pow (by decide : 2 ≠ 0)] using (tendsto_iff_dist_tendsto_zero.1 hw).pow 2
  have hdμ : TendstoInMeasure (space T) d atTop 0 :=
    TendstoInMeasure.congr (fun n => (hd n).coeFn_toL1) (Lp.coeFn_zero ℝ 1 _) (tendstoInMeasure_of_tendsto_Lp hw')
  obtain ⟨k, hk, hdk⟩ := hdμ.exists_seq_tendsto_ae
  have hfμ : TendstoInMeasure (rect T L) f atTop p :=
    TendstoInMeasure.congr (fun n => (hf n).coeFn_toLp) EventuallyEq.rfl (tendstoInMeasure_of_tendsto_Lp hp)
  obtain ⟨j, hj, hfj⟩ := (hfμ.comp hk.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [hdk, Measure.ae_ae_of_ae_prod (μ := space T) (ν := space L) hfj,
    memLp_slices (Lp.memLp w), ae_all_iff.2 (fun n => memLp_slices (hg n))] with t ht ht' hwt hgt
  have bnd n := (edp079P6_clamped_poincare hL ((hgt n).sub hwt) EventuallyEq.rfl).1
  filter_upwards [ht', ae_all_iff.2 bnd, ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx hb hxL
  have I {b : ℝ → ℝ} (h : MemLp b 2 (space L)) : IntervalIntegrable b volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hxL.1).2
      (IntegrableOn.mono_set (h.integrable (by norm_num)) (Set.Icc_subset_Icc_right hxL.2))
  have cmp n : (f n (t,x) - ∫ y in (0 : ℝ)..x, w (t,y)) ^ 2 ≤ L * d n t := by
    rw [hprim n t x hxL, ← intervalIntegral.integral_sub (I (hgt n)) (I hwt)]
    exact hb n
  have H := le_of_tendsto_of_tendsto' ((hx.sub_const (∫ y in (0 : ℝ)..x, w (t,y))).pow 2)
    ((ht.comp hj.tendsto_atTop).const_mul L) (fun n => cmp (k (j n)))
  change (p (t,x) - ∫ y in (0 : ℝ)..x, w (t,y)) ^ 2 ≤ L * 0 at H
  nlinarith

theorem EDP079P4ModalLimit.clamped_primitives {T L ρ ν γ ε κ c : ℝ} {hL : 0 < L}
    {F : EDP079SpectralEigenGalerkinFamily L} {a : ∀ n, EDP079GalerkinTrajectory n}
    {Vprime : ℝ → ℝ} {u₀ u₁ : Lp ℝ 2 (space L)} {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (rect T L)}
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q) :
    ∀ᵐ t ∂space T,
      ((fun x => u (t,x)) =ᵐ[space L] fun x => ∫ y in (0 : ℝ)..x, p (t,y)) ∧
      ((fun x => p (t,x)) =ᵐ[space L] fun x => ∫ y in (0 : ℝ)..x, w (t,y)) := by
  apply Eventually.and
  · apply primitive_closed hL.le (fun n => edp079P3DisplacementField_memLp F a T (s n))
      (fun n => edp079P3SlopeField_memLp F a T (s n)) M.displacement M.slope
    intro n t x hx
    let b := (F.finite (s n)).toGalerkinFamily
    let A := a (s n)
    have hd y := edp079GalerkinField_spatial_hasDerivAt b A t y
    have hc : ContinuousOn (edp079GalerkinFieldX b A t) (Set.uIcc 0 x) :=
      fun y _ => (edp079GalerkinApproximationX_hasDerivAt b (A.d t) y).continuousAt.continuousWithinAt
    change edp079GalerkinField b A t x = ∫ y in (0 : ℝ)..x, edp079GalerkinFieldX b A t y
    simpa only [edp079GalerkinField_zero_left, sub_zero] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y) hc.intervalIntegrable).symm
  · apply primitive_closed hL.le (fun n => edp079P3SlopeField_memLp F a T (s n))
      (fun n => edp079P3CurvatureField_memLp hL.le F a T (s n)) M.slope M.curvature
    intro n t x hx
    let b := (F.finite (s n)).toGalerkinFamily
    let A := a (s n)
    have hd y := edp079GalerkinApproximationX_hasDerivAt b (A.d t) y
    have hc := edp079GalerkinApproximationXX_continuousOn
      (F.finite (s n)).toEDP079IntervalIndependentGalerkinFamily (A.d t)
    have sub : Set.uIcc 0 x ⊆ Set.uIcc 0 L := by
      rw [Set.uIcc_of_le hx.1, Set.uIcc_of_le hL.le]; exact Set.Icc_subset_Icc_right hx.2
    change edp079GalerkinApproximationX b (A.d t) x = ∫ y in (0 : ℝ)..x, edp079GalerkinApproximationXX b (A.d t) y
    simpa only [edp079GalerkinApproximationX_zero_left, sub_zero] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y) (hc.mono sub).intervalIntegrable).symm

/-- Coercivity on the actual extracted fields. Only the comparison fields
are supplied as slice data; the weak curvature ball and the weak slope trace
are consequences of P2 and P3. -/
theorem EDP079P4ModalLimit.relative_energy_coercive_ae {T L ρ ν γ ε κ c B : ℝ} {hL : 0 < L}
    {F : EDP079SpectralEigenGalerkinFamily L} {a : ∀ n, EDP079GalerkinTrajectory n}
    {Vprime : ℝ → ℝ} {u₀ u₁ : Lp ℝ 2 (space L)} {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (rect T L)}
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField F a n (t,x) ^ 2) ≤ B)
    {r S V : ℝ × ℝ → ℝ}
    (href : ∀ᵐ t ∂space T, MemLp (fun x => S (t,x)) 2 (space L) ∧ MemLp (fun x => V (t,x)) 2 (space L) ∧
      ((fun x => r (t,x)) =ᵐ[space L] fun x => ∫ y in (0 : ℝ)..x, S (t,y)) ∧ (∫ x, S (t,x) ^ 2 ∂space L) ≤ B) :
    ∀ᵐ t ∂space T, ρ / 2 * (∫ x, (v (t,x) - V (t,x)) ^ 2 ∂space L) +
      (ε - 6 * |c| * L * B) / 2 * (∫ x, (w (t,x) - S (t,x)) ^ 2 ∂space L) ≤
      edp079P6RelativeEnergy L ρ ε c (fun x => p (t,x)) (fun x => w (t,x)) (fun x => v (t,x))
        (fun x => r (t,x)) (fun x => S (t,x)) (fun x => V (t,x)) := by
  have hm n := edp079P3CurvatureField_memLp hL.le F a T (s n)
  have hwB := (EDP079P4WeakLimit.of_strong hm M.curvature).slice_square_bound hm (B := B) (fun n =>
    (ae_restrict_mem (μ := volume) measurableSet_Icc).mono fun t ht => by
      simpa only [intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc] using hB (s n) t ht)
  filter_upwards [M.clamped_primitives, hwB, memLp_slices (Lp.memLp w), memLp_slices (Lp.memLp v), href] with t hp hb hw hv hr
  exact edp079P6_relative_energy_coercive hL.le ρ ε c hw hr.1 hv hr.2.1 hp.2 hr.2.2.1 hb hr.2.2.2

/-- The final separation step on any good slice: zero *corrected* energy and
zero relative dissipation determine all five fields. This does not assert that
the PDE supplies the weighted difference inequality. -/
theorem edp079P6_five_fields_of_zero_slice {L ρ ε c ν γ B : ℝ} (hL : 0 ≤ L) (hρ : 0 < ρ)
    (hν : 0 < ν) (hγ : 0 ≤ γ) (hε : 0 < ε - 6 * |c| * L * B)
    {u p w v q U r s V Q : ℝ → ℝ} (hw : MemLp w 2 (space L)) (hs : MemLp s 2 (space L))
    (hv : MemLp v 2 (space L)) (hV : MemLp V 2 (space L)) (hq : MemLp q 2 (space L)) (hQ : MemLp Q 2 (space L))
    (hu : u =ᵐ[space L] fun x => ∫ y in (0 : ℝ)..x, p y) (hU : U =ᵐ[space L] fun x => ∫ y in (0 : ℝ)..x, r y)
    (hp : p =ᵐ[space L] fun x => ∫ y in (0 : ℝ)..x, w y) (hr : r =ᵐ[space L] fun x => ∫ y in (0 : ℝ)..x, s y)
    (hwB : (∫ x, w x ^ 2 ∂space L) ≤ B) (hsB : (∫ x, s x ^ 2 ∂space L) ≤ B)
    (hR : edp079P6RelativeEnergy L ρ ε c p w v r s V = 0)
    (hD : ν * (∫ x, (q x - Q x) ^ 2 ∂space L) + γ * (∫ x, (v x - V x) ^ 2 ∂space L) = 0) :
    u =ᵐ[space L] U ∧ p =ᵐ[space L] r ∧ w =ᵐ[space L] s ∧ v =ᵐ[space L] V ∧ q =ᵐ[space L] Q := by
  have co := edp079P6_relative_energy_coercive hL ρ ε c hw hs hv hV hp hr hwB hsB
  rw [hR] at co
  have separate {f g : ℝ → ℝ} (hf : MemLp f 2 (space L)) (hg : MemLp g 2 (space L))
      {a : ℝ} (ha : 0 < a) (hz : a * (∫ x, (f x - g x) ^ 2 ∂space L) ≤ 0) : f =ᵐ[space L] g := by
    have nn := integral_nonneg (μ := space L) (fun x => sq_nonneg (f x - g x))
    have he := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun x => sq_nonneg (f x - g x))
      (show Integrable (fun x => (f x - g x) ^ 2) (space L) from (hf.sub hg).integrable_sq)).1
      (le_antisymm (nonpos_of_mul_nonpos_right hz ha) nn)
    filter_upwards [he] with x hx
    change (f x - g x) ^ 2 = 0 at hx
    nlinarith
  have nn (f g : ℝ → ℝ) : 0 ≤ ∫ x, (f x - g x) ^ 2 ∂space L := integral_nonneg fun _ => sq_nonneg _
  have ev := separate hv hV (half_pos hρ) (by linarith [mul_nonneg (half_pos hε).le (nn w s)])
  have ew := separate hw hs (half_pos hε) (by linarith [mul_nonneg (half_pos hρ).le (nn v V)])
  have eq := separate hq hQ hν (by linarith [mul_nonneg hγ (nn v V)])
  have prim {f g : ℝ → ℝ} (h : f =ᵐ[space L] g) :
      (fun x => ∫ y in (0 : ℝ)..x, f y) =ᵐ[space L] fun x => ∫ y in (0 : ℝ)..x, g y := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
    simp only [intervalIntegral.integral_of_le hx.1, ← integral_Icc_eq_integral_Ioc]
    exact integral_congr_ae (ae_mono (Measure.restrict_mono (Set.Icc_subset_Icc_right hx.2) le_rfl) h)
  have ep := hp.trans ((prim ew).trans hr.symm)
  exact ⟨hu.trans ((prim ep).trans hU.symm), ep, ew, ev, eq⟩

section MovingTest

variable {T L : ℝ}
local notation "box" => Set.prod (Set.Icc (0 : ℝ) T) (Set.Icc (0 : ℝ) L)

/-- A path of clamped spatial tests with continuous jets on the physical
rectangle. No convergence of any projection is part of the definition. -/
structure EDP079P6TestPath (T L : ℝ) where
  slice : ℝ → EDP079RegularClampedTest L
  hc : ContinuousOn (fun z : ℝ × ℝ => (slice z.1).phi z.2) ((Set.Icc 0 T).prod (Set.Icc 0 L))
  hx : ContinuousOn (fun z : ℝ × ℝ => (slice z.1).phix z.2) ((Set.Icc 0 T).prod (Set.Icc 0 L))
  hxx : ContinuousOn (fun z : ℝ × ℝ => (slice z.1).phixx z.2) ((Set.Icc 0 T).prod (Set.Icc 0 L))

private theorem box_ae : ∀ᵐ z ∂rect T L, z ∈ box := by
  rw [edp079P3SpacetimeMeasure, Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)

private theorem slice_integral_cont {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f box) :
    ContinuousOn (fun t => ∫ x, f (t,x) ∂space L) (Set.Icc 0 T) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hf
  apply continuousOn_of_dominated (bound := fun _ => C)
  · intro t ht
    exact (hf.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨ht,hx⟩)).aestronglyMeasurable measurableSet_Icc
  · exact fun t ht => (ae_restrict_mem measurableSet_Icc).mono fun x hx => hC (t,x) ⟨ht,hx⟩
  · exact integrable_const C
  · exact (ae_restrict_mem measurableSet_Icc).mono fun x hx =>
      hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht,hx⟩)

private theorem slice_integral_deriv {f g : ℝ × ℝ → ℝ} (hf : ContinuousOn f box) (hg : ContinuousOn g box)
    (hd : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Icc 0 L, HasDerivAt (fun s => f (s,x)) (g (t,x)) t)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (fun s => ∫ x, f (s,x) ∂space L) (∫ x, g (t,x) ∂space L) t := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg
  have sl {a : ℝ × ℝ → ℝ} (ha : ContinuousOn a box) {s : ℝ} (hs : s ∈ Set.Ioo 0 T) :
      Integrable (fun x => a (s,x)) (space L) :=
    (ha.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨Set.Ioo_subset_Icc_self hs,hx⟩)).integrableOn_compact isCompact_Icc
  have nh := isOpen_Ioo.mem_nhds ht
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := space L) (F := fun s x => f (s,x))
    (F' := fun s x => g (s,x)) nh (Filter.mem_of_superset nh fun _ hs => (sl hf hs).aestronglyMeasurable) (sl hf ht)
    (sl hg ht).aestronglyMeasurable ((ae_restrict_mem measurableSet_Icc).mono fun x hx s hs =>
      hC (s,x) ⟨Set.Ioo_subset_Icc_self hs,hx⟩) (integrable_const C)
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx s hs => hd s hs x hx)).2

private theorem mode_snd (F : EDP079SpectralEigenGalerkinFamily L) (k : ℕ) :
    ContinuousOn (fun z : ℝ × ℝ => (edp079P4Mode F k).phi z.2) box :=
  ((continuous_iff_continuousAt.2 fun x => ((edp079P4Mode F k).hasDerivAt_phi x).continuousAt).comp
    continuous_snd).continuousOn

noncomputable def edp079P6Moment (F : EDP079SpectralEigenGalerkinFamily L)
    (A : EDP079P6TestPath T L) (k : ℕ) (t : ℝ) :=
  ∫ x, (A.slice t).phi x * (edp079P4Mode F k).phi x ∂space L

theorem edp079P6_moment_continuousOn (F : EDP079SpectralEigenGalerkinFamily L) (A : EDP079P6TestPath T L) (k : ℕ) :
    ContinuousOn (edp079P6Moment F A k) (Set.Icc 0 T) :=
  slice_integral_cont (A.hc.mul (mode_snd F k))

/-- Differentiation of the actual mass coefficient, before taking any limit. -/
theorem edp079P6_moment_derivative (F : EDP079SpectralEigenGalerkinFamily L)
    (A At : EDP079P6TestPath T L)
    (hd : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Icc 0 L,
      HasDerivAt (fun s => (A.slice s).phi x) ((At.slice t).phi x) t)
    (k : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (edp079P6Moment F A k) (edp079P6Moment F At k t) t :=
  slice_integral_deriv (A.hc.mul (mode_snd F k)) (At.hc.mul (mode_snd F k))
    (fun s hs x hx => (hd s hs x hx).mul_const ((edp079P4Mode F k).phi x)) ht

/-- Coefficients of `-η U_t`, with the endpoint and both terms of the
product derivative built in. -/
noncomputable def edp079P6NegativeVelocityMode (F : EDP079SpectralEigenGalerkinFamily L)
    (V A : EDP079P6TestPath T L) (η : EDP079P4TimeTest T)
    (hd : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Icc 0 L,
      HasDerivAt (fun s => (V.slice s).phi x) ((A.slice t).phi x) t) (k : ℕ) : EDP079P4TimeTest T where
  eta t := -η.eta t * edp079P6Moment F V k t
  eta' t := -η.eta' t * edp079P6Moment F V k t - η.eta t * edp079P6Moment F A k t
  hc := η.hc.neg.mul (edp079P6_moment_continuousOn F V k)
  hdc := (η.hdc.neg.mul (edp079P6_moment_continuousOn F V k)).sub (η.hc.mul (edp079P6_moment_continuousOn F A k))
  deriv t ht := by
    simpa only [Pi.mul_apply, Pi.neg_apply, neg_mul, sub_eq_add_neg] using
      ((η.deriv t ht).neg.fun_mul (edp079P6_moment_derivative F V A hd k ht))
  zero_T := by simp [η.zero_T]

private noncomputable def projected (F : EDP079SpectralEigenGalerkinFamily L)
    (A : EDP079P6TestPath T L) (K : ℕ) (t : ℝ) :=
  edp079P4ModalSum F (K := K) (fun i => edp079P6Moment F A i t)

/-- Best approximation in curvature by the *mass* projection, rather
than by unknown density coefficients. Orthogonality follows from the
biharmonic eigen-equation and all four clamped traces. -/
private theorem projection_best (F : EDP079SpectralEigenGalerkinFamily L) (hL : 0 < L)
    (A : EDP079P6TestPath T L) (K : ℕ) (t : ℝ) (d : Fin K → ℝ) :
    edp079P4TestSqError L (projected F A K t).phixx (A.slice t).phixx ≤
      edp079P4TestSqError L (edp079P4ModalSum F d).phixx (A.slice t).phixx := by
  let a := A.slice t
  let b := projected F A K t
  let m i := edp079P6Moment F A i t
  let R (x : ℝ) := b.phixx x - a.phixx x
  have hc : ContinuousOn R (Set.uIcc 0 L) := b.phixx_continuousOn.sub a.phixx_continuousOn
  have mode (i : Fin K) : (F.finite K).toGalerkinFamily.mode i = edp079P4Mode F i.val :=
    F.mode_compatible _ _ _ _ rfl
  have bxx : b.phixx = edp079GalerkinApproximationXX (F.finite K).toGalerkinFamily (fun i => m i) := by
    funext x; simp only [edp079GalerkinApproximationXX, mode]; rfl
  have orth (i : Fin K) : (∫ x in (0 : ℝ)..L, R x * (edp079P4Mode F i.val).phixx x) = 0 := by
    have h₁ := edp079SpectralEigen_bending_mode F (fun i : Fin K => m i) i
    rw [← bxx, mode i] at h₁
    have h₂ := edp079_fractionH1_weak_eigenmode hL (F.finite K) a.phi a.phix a.phixx
      a.phi_continuousOn a.phix_continuousOn a.phixx_continuousOn (fun x _ => a.hasDerivAt_phi x)
      (fun x _ => a.hasDerivAt_phix x) a.phi_zero_left a.phi_zero_right a.phix_zero_left a.phix_zero_right i
    rw [mode i, F.finite_eigenvalue] at h₂
    change (∫ x in (0 : ℝ)..L, (b.phixx x - a.phixx x) * _) = 0
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub (f := fun x => b.phixx x * (edp079P4Mode F i.val).phixx x)
      (g := fun x => a.phixx x * (edp079P4Mode F i.val).phixx x)
      (b.phixx_continuousOn.mul (edp079P4Mode F i.val).phixx_continuousOn).intervalIntegrable
      (a.phixx_continuousOn.mul (edp079P4Mode F i.val).phixx_continuousOn).intervalIntegrable, h₁, h₂]
    simp only [m, edp079P6Moment, intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc, a, edp079P4SpaceMeasure, sub_self]
  let S (x : ℝ) := ∑ i : Fin K, (d i - m i) * (edp079P4Mode F i.val).phixx x
  have sc : ContinuousOn S (Set.uIcc 0 L) := continuousOn_finsetSum _ fun i _ =>
    (edp079P4Mode F i.val).phixx_continuousOn.const_mul _
  have cross : (∫ x in (0 : ℝ)..L, R x * S x) = 0 := by
    simp only [S, Finset.mul_sum, mul_left_comm (R _) (d _ - m _)]
    rw [intervalIntegral.integral_finsetSum (f := fun i x => (d i - m i) * (R x * (edp079P4Mode F i.val).phixx x)) (fun i _ =>
      ((hc.mul (edp079P4Mode F i.val).phixx_continuousOn).const_mul (d i - m i)).intervalIntegrable)]
    simp only [intervalIntegral.integral_const_mul, orth, mul_zero, Finset.sum_const_zero]
  have idn x : ((edp079P4ModalSum F d).phixx x - a.phixx x) ^ 2 =
      R x ^ 2 + S x ^ 2 + 2 * (R x * S x) := by
    have hs : (edp079P4ModalSum F d).phixx x - a.phixx x = R x + S x := by
      simp only [R,S,b,projected,edp079P4ModalSum,sub_mul,Finset.sum_sub_distrib,m]; ring
    rw [hs]; ring
  change (∫ x in (0 : ℝ)..L, R x ^ 2) ≤ ∫ x in (0 : ℝ)..L, ((edp079P4ModalSum F d).phixx x - a.phixx x) ^ 2
  simp_rw [idn]
  rw [intervalIntegral.integral_add (f := fun x => R x ^ 2 + S x ^ 2) (g := fun x => 2 * (R x * S x))
    ((hc.pow 2).add (sc.pow 2)).intervalIntegrable ((hc.mul sc).const_mul 2).intervalIntegrable,
    intervalIntegral.integral_add (f := fun x => R x ^ 2) (g := fun x => S x ^ 2)
    (hc.pow 2).intervalIntegrable (sc.pow 2).intervalIntegrable, intervalIntegral.integral_const_mul, cross]
  linarith [intervalIntegral.integral_nonneg (μ := volume) hL.le (fun x _ => sq_nonneg (S x))]

private theorem projected_slice (F : EDP079SpectralEigenGalerkinFamily L) (hL : 0 < L)
    (hd : EDP079P4SpatialDensity F) (A : EDP079P6TestPath T L) (t : ℝ) :
    Tendsto (fun K => edp079P4TestSqError L (projected F A K t).phixx (A.slice t).phixx) atTop (𝓝 0) := by
  obtain ⟨d,h⟩ := hd (A.slice t)
  exact squeeze_zero (fun K => intervalIntegral.integral_nonneg hL.le fun _ _ => sq_nonneg _)
    (fun K => projection_best F hL A K t (d K)) h

private theorem proj_cont (F : EDP079SpectralEigenGalerkinFamily L) (hL : 0 < L)
    (A : EDP079P6TestPath T L) (K : ℕ) (b : EDP079RegularClampedTest L → ℝ → ℝ)
    (hb : ∀ φ, ContinuousOn (b φ) (Set.uIcc 0 L)) :
    ContinuousOn (fun z : ℝ × ℝ => ∑ i : Fin K, edp079P6Moment F A i z.1 * b (edp079P4Mode F i) z.2) box := by
  apply continuousOn_finsetSum
  intro i _
  exact ((edp079P6_moment_continuousOn F A i).comp (s := box) continuous_fst.continuousOn (fun _ hz => hz.1)).mul
    ((hb _).comp continuous_snd.continuousOn (fun _ hz => by rw [Set.uIcc_of_le hL.le]; exact hz.2))

private theorem projection_bound (F : EDP079SpectralEigenGalerkinFamily L) (hL : 0 < L)
    (A : EDP079P6TestPath T L) :
    ∃ B : ℝ, ∀ K t, t ∈ Set.Icc (0 : ℝ) T →
      edp079P4TestSqError L (projected F A K t).phixx (A.slice t).phixx ≤ B := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (slice_integral_cont (A.hxx.pow 2))
  refine ⟨B,fun K t ht => (projection_best F hL A K t (fun _ => 0)).trans ?_⟩
  simpa [edp079P4TestSqError, edp079P4ModalSum, intervalIntegral.integral_of_le hL.le,
    ← integral_Icc_eq_integral_Ioc, edp079P4SpaceMeasure] using
    (le_abs_self _).trans (hB t ht)

private theorem projected_curvature_pair (F : EDP079SpectralEigenGalerkinFamily L) (hL : 0 < L)
    (hd : EDP079P4SpatialDensity F) (A : EDP079P6TestPath T L) {b : ℝ × ℝ → ℝ} (hb : MemLp b 2 (rect T L)) :
    Tendsto (fun K => ∫ z, b z * (projected F A K z.1).phixx z.2 ∂rect T L) atTop
      (𝓝 (∫ z, b z * (A.slice z.1).phixx z.2 ∂rect T L)) := by
  let e K (z : ℝ × ℝ) := (projected F A K z.1).phixx z.2 - (A.slice z.1).phixx z.2
  have pc K : ContinuousOn (fun z : ℝ × ℝ => (projected F A K z.1).phixx z.2) box :=
    proj_cont F hL A K _ EDP079RegularClampedTest.phixx_continuousOn
  have hm K : MemLp (e K) 2 (rect T L) := edp079P3_memLp_of_continuousOn ((pc K).sub A.hxx)
  have err K t : (∫ x, e K (t,x) ^ 2 ∂space L) =
      edp079P4TestSqError L (projected F A K t).phixx (A.slice t).phixx := by
    simp only [edp079P4TestSqError, intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc]; rfl
  obtain ⟨B,hB⟩ := projection_bound F hL A
  have h : Tendsto (fun K => ∫ z, e K z ^ 2 ∂rect T L) atTop (𝓝 0) := by
    simp_rw [show ∀ K, (∫ z, e K z ^ 2 ∂rect T L) = ∫ t, (∫ x, e K (t,x) ^ 2 ∂space L) ∂space T from
      fun K => integral_prod _ (hm K).integrable_sq]
    rw [← integral_zero (μ := space T) (G := ℝ)]
    apply tendsto_integral_of_dominated_convergence (fun _ => B) _ (integrable_const B)
    · exact fun K => (ae_restrict_mem measurableSet_Icc).mono fun t ht => by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _), err]; exact hB K t ht
    · exact .of_forall fun t => by simpa only [err] using projected_slice F hL hd A t
    · exact fun K => (hm K).integrable_sq.integral_prod_left.aestronglyMeasurable
  have hs : EDP079P4StrongLimit (rect T L) 2 (fun K z => (projected F A K z.1).phixx z.2)
      (fun z => (A.slice z.1).phixx z.2) := by
    refine ⟨fun K => edp079P3_memLp_of_continuousOn (pc K), edp079P3_memLp_of_continuousOn A.hxx, ?_⟩
    have eqn K : ENNReal.ofReal (√(∫ z, e K z ^ 2 ∂rect T L)) = eLpNorm (e K) 2 (rect T L) := by
      rw [← edp079_memLp_norm_sq_integral (show MemLp (e K) 2 (rect T L) from hm K),
        Real.sqrt_sq (norm_nonneg _), Lp.norm_toLp, ENNReal.ofReal_toReal (hm K).eLpNorm_ne_top]
    change Tendsto (fun K => eLpNorm (e K) 2 (rect T L)) atTop (𝓝 0)
    simpa only [eqn, Real.sqrt_zero, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h.sqrt
  simpa only [mul_comm (b _) _] using hs.tested hb

private theorem projected_lower_pair (F : EDP079SpectralEigenGalerkinFamily L) (hL : 0 < L)
    (hd : EDP079P4SpatialDensity F) (A : EDP079P6TestPath T L) {b : ℝ × ℝ → ℝ} (hb : Integrable b (rect T L)) :
    (Tendsto (fun K => ∫ z, b z * (projected F A K z.1).phi z.2 ∂rect T L) atTop
      (𝓝 (∫ z, b z * (A.slice z.1).phi z.2 ∂rect T L))) ∧
    Tendsto (fun K => ∫ z, b z * (projected F A K z.1).phix z.2 ∂rect T L) atTop
      (𝓝 (∫ z, b z * (A.slice z.1).phix z.2 ∂rect T L)) := by
  obtain ⟨B,hB⟩ := projection_bound F hL A
  have lower K t (ht : t ∈ Set.Icc (0 : ℝ) T) x (hx : x ∈ Set.Icc (0 : ℝ) L) :
      |(projected F A K t).phi x - (A.slice t).phi x| ≤ √(L * (L^2 * B)) ∧
      |(projected F A K t).phix x - (A.slice t).phix x| ≤ √(L * B) := by
    let a := A.slice t
    let p := projected F A K t
    have lo {f : ℝ → ℝ} (hf : ContinuousOn f (Set.uIcc 0 L)) : ContinuousOn f (Set.Icc 0 L) := Set.uIcc_of_le hL.le ▸ hf
    have cc := lo (p.phixx_continuousOn.sub a.phixx_continuousOn)
    have cx := lo (p.phix_continuousOn.sub a.phix_continuousOn)
    have c0 := lo (p.phi_continuousOn.sub a.phi_continuousOn)
    have dx y (_ : y ∈ Set.Ioo 0 L) := (p.hasDerivAt_phix y).sub (a.hasDerivAt_phix y)
    have d0 y (_ : y ∈ Set.Ioo 0 L) := (p.hasDerivAt_phi y).sub (a.hasDerivAt_phi y)
    have zx : (p.phix - a.phix) 0 = 0 := by simp [EDP079RegularClampedTest.phix_zero_left]
    have z0 : (p.phi - a.phi) 0 = 0 := by simp [EDP079RegularClampedTest.phi_zero_left]
    have hh := edp079_poincare_1d hL.le cx cc dx zx
    exact ⟨edp079_clamped_poincare_pointwise_L2 _ _ _ hL.le c0 cx d0
      (hh.trans (mul_le_mul_of_nonneg_left (hB K t ht) (sq_nonneg L))) z0 x hx,
      edp079_clamped_poincare_pointwise_L2 _ _ _ hL.le cx cc dx (hB K t ht) zx x hx⟩
  have pair {f : ℕ → ℝ × ℝ → ℝ} {g : ℝ × ℝ → ℝ} {C : ℝ} (hc : ∀ K, ContinuousOn (f K) box)
      (hg : ContinuousOn g box) (bound : ∀ K z, z ∈ box → |f K z - g z| ≤ C)
      (lim : ∀ z ∈ box, Tendsto (fun K => f K z) atTop (𝓝 (g z))) :
      Tendsto (fun K => ∫ z, b z * f K z ∂rect T L) atTop (𝓝 (∫ z, b z * g z ∂rect T L)) := by
    obtain ⟨D,hD⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg
    apply tendsto_integral_of_dominated_convergence (fun z => ‖b z‖ * (C + D))
      (fun K => hb.aestronglyMeasurable.mul (edp079P3_memLp_of_continuousOn (hc K)).aestronglyMeasurable)
      (hb.norm.mul_const _)
    · exact fun K => box_ae.mono fun z hz => by
        rw [Pi.mul_apply, norm_mul]; gcongr; exact (norm_le_norm_sub_add _ _).trans (add_le_add (bound K z hz) (hD z hz))
    · exact box_ae.mono fun z hz => (lim z hz).const_mul _
  have conv t := edp079P4_clamped_test_convergence hL.le (projected_slice F hL hd A t)
  exact ⟨pair (fun K => proj_cont F hL A K _ EDP079RegularClampedTest.phi_continuousOn) A.hc
      (fun K z hz => (lower K z.1 hz.1 z.2 hz.2).1) (fun z hz => (conv z.1).1.2.tendsto_at hz.2),
    pair (fun K => proj_cont F hL A K _ EDP079RegularClampedTest.phix_continuousOn) A.hx
      (fun K z hz => (lower K z.1 hz.1 z.2 hz.2).2) (fun z hz => (conv z.1).2.2.tendsto_at hz.2)⟩

/-- The weak equation on a moving jet. The trace is taken on the smooth
test, never on a representative of the weak velocity. -/
noncomputable def edp079P6MovingResidual (T L ρ ν γ ε κ c : ℝ) (force : ℝ → ℝ)
    (u p w v q : ℝ × ℝ → ℝ) (u₁ : ℝ → ℝ) (φ φt φx φxx : ℝ × ℝ → ℝ) :=
  let pair (f g : ℝ × ℝ → ℝ) := ∫ z, f z * g z ∂rect T L;
  -ρ * pair v φt + ν * pair q φx + γ * pair v φ + ε * pair w φxx + κ * pair p φ +
    edp079P4NonlinearResidual (rect T L) c force u p w φ φx φxx -
    ρ * ∫ x, u₁ x * φ (0,x) ∂space L

section Modal

variable {F : EDP079SpectralEigenGalerkinFamily L} {a : ∀ n, EDP079GalerkinTrajectory n}
  {hL : 0 < L} {ρ ν γ ε κ c : ℝ} {force : ℝ → ℝ} {u₀ u₁ : Lp ℝ 2 (space L)}
  {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (rect T L)}
  (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c force u₀ u₁ s u p w v q)

local notation "res" => edp079P6MovingResidual T L ρ ν γ ε κ c force u p w v q u₁
include M

/-- Unlike a separated tensor, each mode in this sum has its own time
profile. The endpoint term is summed with those same coefficients. -/
theorem edp079P6_moving_finite {K : ℕ} (e : Fin K → EDP079P4TimeTest T) :
    res (fun z => ∑ i, (e i).eta z.1 * (edp079P4Mode F i).phi z.2)
      (fun z => ∑ i, (e i).eta' z.1 * (edp079P4Mode F i).phi z.2)
      (fun z => ∑ i, (e i).eta z.1 * (edp079P4Mode F i).phix z.2)
      (fun z => ∑ i, (e i).eta z.1 * (edp079P4Mode F i).phixx z.2) = 0 := by
  have : IsFiniteMeasure (rect T L) := by unfold edp079P3SpacetimeMeasure; infer_instance
  let φ (i : Fin K) := edp079P4Mode F i.val
  have split {f : ℝ × ℝ → ℝ} (hf : Integrable f (rect T L)) (g : Fin K → ℝ → ℝ)
      (hg : ∀ i, ContinuousOn (g i) (Set.Icc 0 T)) (b : EDP079RegularClampedTest L → ℝ → ℝ)
      (hb : ∀ i, ContinuousOn (b (φ i)) (Set.uIcc 0 L)) :
      (∫ z, f z * ∑ i, g i z.1 * b (φ i) z.2 ∂rect T L) =
        ∑ i, ∫ z, f z * (g i z.1 * b (φ i) z.2) ∂rect T L := by
    simp_rw [Finset.mul_sum]
    exact integral_finsetSum _ fun i _ => (memLp_one_iff_integrable.2 hf).integrable_mul
      (edp079P4_tensor_memLp (hg i) (Set.uIcc_of_le hL.le ▸ hb i) ⊤)
  have bd : (∫ x, u₁ x * ∑ i, (e i).eta 0 * (φ i).phi x ∂space L) =
      ∑ i, (e i).eta 0 * ∫ x, u₁ x * (φ i).phi x ∂space L := by
    simp_rw [Finset.mul_sum, mul_left_comm (u₁ _) ((e _).eta 0)]
    rw [integral_finsetSum (f := fun i x => (e i).eta 0 * (u₁ x * (φ i).phi x)) _ (fun i _ => ((Lp.memLp u₁).integrable_mul
      (edp079P4_interval_memLp (Set.uIcc_of_le hL.le ▸ (φ i).phi_continuousOn) 2)).const_mul ((e i).eta 0))]
    simp only [integral_const_mul]
  have hi {b : ℝ × ℝ → ℝ} (hb : MemLp b 2 (rect T L)) := hb.integrable (by norm_num)
  have A {f : ℝ × ℝ → ℝ} (hf : Integrable f (rect T L)) := split hf _ (fun i => (e i).hc)
  have sum : (∑ i, edp079P4WeakResidual T L ρ ν γ ε κ c force u p w v q u₁ (e i) (φ i)) = 0 := by
    simp only [edp079P4WeakResidual, φ, M.balance, sub_self, Finset.sum_const_zero]
  rw [← sum]
  unfold edp079P6MovingResidual edp079P4WeakResidual edp079P4ModalResidual edp079P4NonlinearResidual
  dsimp only
  change _ = ∑ i, _
  rw [split (hi (Lp.memLp v)) _ (fun i => (e i).hdc) _ (fun i => (φ i).phi_continuousOn),
    A (hi (Lp.memLp q)) _ (fun i => (φ i).phix_continuousOn),
    A (hi (Lp.memLp v)) _ (fun i => (φ i).phi_continuousOn),
    A (hi (Lp.memLp w)) _ (fun i => (φ i).phixx_continuousOn),
    A (hi (Lp.memLp p)) _ (fun i => (φ i).phi_continuousOn),
    A (memLp_one_iff_integrable.1 M.nonlinear.firstFlux.memLimit) _ (fun i => (φ i).phix_continuousOn),
    A (hi M.nonlinear.secondFlux.memLimit) _ (fun i => (φ i).phixx_continuousOn),
    A (hi M.nonlinear.potential.memLimit) _ (fun i => (φ i).phi_continuousOn), bd]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem edp079P6_moving_test (hdensity : EDP079P4SpatialDensity F) (A At : EDP079P6TestPath T L)
    (hd : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Icc 0 L, HasDerivAt (fun s => (A.slice s).phi x) ((At.slice t).phi x) t)
    (hend : ∀ x ∈ Set.Icc 0 L, (A.slice T).phi x = 0) :
    res (fun z => (A.slice z.1).phi z.2) (fun z => (At.slice z.1).phi z.2)
      (fun z => (A.slice z.1).phix z.2) (fun z => (A.slice z.1).phixx z.2) = 0 := by
  have : IsFiniteMeasure (rect T L) := by unfold edp079P3SpacetimeMeasure; infer_instance
  let e (k : ℕ) : EDP079P4TimeTest T :=
    ⟨edp079P6Moment F A k, edp079P6Moment F At k, edp079P6_moment_continuousOn F A k,
      edp079P6_moment_continuousOn F At k, fun _ ht => edp079P6_moment_derivative F A At hd k ht, by
        apply integral_eq_zero_of_ae
        exact (ae_restrict_mem measurableSet_Icc).mono fun x hx => by simp [hend x hx]⟩
  have hi {b : ℝ × ℝ → ℝ} (hb : MemLp b 2 (rect T L)) := hb.integrable (by norm_num)
  have lo {b : ℝ × ℝ → ℝ} (hb : Integrable b (rect T L)) := projected_lower_pair F hL hdensity A hb
  have xx {b : ℝ × ℝ → ℝ} (hb : MemLp b 2 (rect T L)) := projected_curvature_pair F hL hdensity A hb
  have inert := (projected_lower_pair F hL hdensity At (hi (Lp.memLp v))).1
  have nonlin := (((lo (memLp_one_iff_integrable.1 M.nonlinear.firstFlux.memLimit)).2.const_mul c).add
    ((xx M.nonlinear.secondFlux.memLimit).const_mul c)).sub (lo (hi M.nonlinear.potential.memLimit)).1
  have trace := (edp079P4_initial_pairings_tendsto hL.le u₀ u₁ (projected_slice F hL hdensity A 0)).2
  have lim := ((((((inert.const_mul (-ρ)).add ((lo (hi (Lp.memLp q))).2.const_mul ν)).add
    ((lo (hi (Lp.memLp v))).1.const_mul γ)).add ((xx (Lp.memLp w)).const_mul ε)).add
    ((lo (hi (Lp.memLp p))).1.const_mul κ)).add nonlin).sub (trace.const_mul ρ)
  exact tendsto_nhds_unique_of_eventuallyEq lim tendsto_const_nhds
    (.of_forall fun K => edp079P6_moving_finite M (fun i : Fin K => e i.val))

private def pathLin (a b : ℝ → ℝ) (ha : ContinuousOn a (Set.Icc 0 T)) (hb : ContinuousOn b (Set.Icc 0 T))
    (A B : EDP079P6TestPath T L) : EDP079P6TestPath T L where
  slice t :=
    { phi := fun x => a t * (A.slice t).phi x + b t * (B.slice t).phi x
      phix := fun x => a t * (A.slice t).phix x + b t * (B.slice t).phix x
      phixx := fun x => a t * (A.slice t).phixx x + b t * (B.slice t).phixx x
      phi_continuousOn := ((A.slice t).phi_continuousOn.const_mul _).add ((B.slice t).phi_continuousOn.const_mul _)
      phix_continuousOn := ((A.slice t).phix_continuousOn.const_mul _).add ((B.slice t).phix_continuousOn.const_mul _)
      phixx_continuousOn := ((A.slice t).phixx_continuousOn.const_mul _).add ((B.slice t).phixx_continuousOn.const_mul _)
      hasDerivAt_phi := fun x => (((A.slice t).hasDerivAt_phi x).const_mul _).add (((B.slice t).hasDerivAt_phi x).const_mul _)
      hasDerivAt_phix := fun x => (((A.slice t).hasDerivAt_phix x).const_mul _).add (((B.slice t).hasDerivAt_phix x).const_mul _)
      phi_zero_left := by simp [EDP079RegularClampedTest.phi_zero_left]
      phi_zero_right := by simp [EDP079RegularClampedTest.phi_zero_right]
      phix_zero_left := by simp [EDP079RegularClampedTest.phix_zero_left]
      phix_zero_right := by simp [EDP079RegularClampedTest.phix_zero_right] }
  hc := ((ha.comp (s := box) continuous_fst.continuousOn (fun _ hz => hz.1)).mul A.hc).add
    ((hb.comp (s := box) continuous_fst.continuousOn (fun _ hz => hz.1)).mul B.hc)
  hx := ((ha.comp (s := box) continuous_fst.continuousOn (fun _ hz => hz.1)).mul A.hx).add
    ((hb.comp (s := box) continuous_fst.continuousOn (fun _ hz => hz.1)).mul B.hx)
  hxx := ((ha.comp (s := box) continuous_fst.continuousOn (fun _ hz => hz.1)).mul A.hxx).add
    ((hb.comp (s := box) continuous_fst.continuousOn (fun _ hz => hz.1)).mul B.hxx)

/-- P6.4, dynamic test: the full P4 residual, with its initial momentum,
vanishes at `-η U_t`. Neither jet convergence nor a crossed balance is a premise. -/
theorem edp079P6_test_negative_velocity (hdensity : EDP079P4SpatialDensity F)
    (V A : EDP079P6TestPath T L) (η : EDP079P4TimeTest T)
    (hd : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Icc 0 L,
      HasDerivAt (fun s => (V.slice s).phi x) ((A.slice t).phi x) t) :
    res (fun z => -η.eta z.1 * (V.slice z.1).phi z.2)
      (fun z => -η.eta' z.1 * (V.slice z.1).phi z.2 - η.eta z.1 * (A.slice z.1).phi z.2)
      (fun z => -η.eta z.1 * (V.slice z.1).phix z.2) (fun z => -η.eta z.1 * (V.slice z.1).phixx z.2) = 0 := by
  let W := pathLin (-η.eta) (fun _ => 0) η.hc.neg continuousOn_const V V
  let Wt := pathLin (-η.eta') (-η.eta) η.hdc.neg η.hc.neg V A
  have deriv t (ht : t ∈ Set.Ioo 0 T) x (hx : x ∈ Set.Icc 0 L) :
      HasDerivAt (fun s => (W.slice s).phi x) ((Wt.slice t).phi x) t := by
    simpa only [W,Wt,pathLin,Pi.neg_apply,zero_mul,add_zero] using
      (η.deriv t ht).neg.fun_mul (hd t ht x hx)
  have h := edp079P6_moving_test M hdensity W Wt deriv (fun x _ => by simp [W,pathLin,η.zero_T])
  simpa only [W,Wt,pathLin,Pi.neg_apply,zero_mul,add_zero,neg_mul,sub_eq_add_neg] using h

end Modal

private theorem time_slice {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f box) {x : ℝ} (hx : x ∈ Set.Icc 0 L) :
    ContinuousOn (fun t => f (t,x)) (Set.Icc 0 T) :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht,hx⟩)

private theorem space_slice {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f box) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ContinuousOn (fun x => f (t,x)) (Set.Icc 0 L) :=
  hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨ht,hx⟩)

private theorem spatial_pair {f fx : ℝ × ℝ → ℝ} (hf : ContinuousOn f box) (hfx : ContinuousOn fx box)
    (hd : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ioo 0 L, HasDerivAt (fun y => f (t,y)) (fx (t,x)) x) :
    EDP079P3SpatialTestPair T L f fx :=
  ⟨edp079P3_memLp_of_continuousOn hf, edp079P3_memLp_of_continuousOn hfx, fun _ => space_slice hf,
    fun _ => space_slice hfx, hd⟩

private theorem time_lift {e : ℝ → ℝ} (he : ContinuousOn e (Set.Icc 0 T)) :
    ContinuousOn (fun z : ℝ × ℝ => e z.1) box :=
  he.comp continuous_fst.continuousOn (fun _ hz => hz.1)

private theorem weighted_time_pair (hT : 0 ≤ T) (η : EDP079P4TimeTest T)
    {f ft : ℝ × ℝ → ℝ} (hf : ContinuousOn f box) (hft : ContinuousOn ft box)
    (hd : ∀ x ∈ Set.Icc 0 L, ∀ t ∈ Set.Ioo 0 T, HasDerivAt (fun s => f (s,x)) (ft (t,x)) t) :
    EDP079P4TimeTestPair T L (fun z => η.eta z.1 * f z)
      (fun z => η.eta' z.1 * f z + η.eta z.1 * ft z) := by
  have H := (time_lift (L := L) η.hc).mul hf
  have D := ((time_lift (L := L) η.hdc).mul hf).add ((time_lift η.hc).mul hft)
  exact ⟨edp079P3_memLp_of_continuousOn H, edp079P3_memLp_of_continuousOn D,
    edp079P4_interval_memLp (space_slice H ⟨le_rfl,hT⟩) 2,
    fun _ => time_slice H, fun _ => time_slice D, fun x hx t ht => (η.deriv t ht).fun_mul (hd x hx t ht),
    fun x _ => by simp [η.zero_T]⟩

/-- Prepared curvature acts on an arbitrary initial stress. This is a
boundary identity for the data, not an evaluation of `w` at time zero. -/
theorem EDP079P5PreparedData.curvature_pair {F : EDP079SpectralEigenGalerkinFamily L}
    {a : ∀ n, EDP079GalerkinTrajectory n} {u₀ p₀ w₀ u₁ : Lp ℝ 2 (space L)}
    (I : EDP079P5PreparedData F a u₀ p₀ w₀ u₁) (hL : 0 < L)
    {b bx : ℝ → ℝ} (hb : ContinuousOn b (Set.Icc 0 L)) (hx : ContinuousOn bx (Set.Icc 0 L))
    (hd : ∀ x ∈ Set.Ioo 0 L, HasDerivAt b (bx x) x) :
    (∫ x, w₀ x * b x ∂space L) = -(∫ x, p₀ x * bx x ∂space L) := by
  apply tendsto_nhds_unique_of_eventuallyEq (I.curvature.tested (edp079P4_interval_memLp hb 2))
    (I.slope.tested (edp079P4_interval_memLp hx 2)).neg
  refine .of_forall fun n => ?_
  let B := (F.finite n).toGalerkinFamily
  let d := (a n).d 0
  have h y := edp079GalerkinApproximationX_hasDerivAt B d y
  have hc : ContinuousOn (edp079GalerkinApproximationX B d) (Set.uIcc 0 L) :=
    fun y _ => (h y).continuousAt.continuousWithinAt
  have H := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hc (Set.uIcc_of_le hL.le ▸ hb)
    (fun y _ => h y) (fun y hy => hd y (by simpa [hL.le] using hy))
    (edp079GalerkinApproximationXX_continuousOn (F.finite n).toEDP079IntervalIndependentGalerkinFamily d).intervalIntegrable
    (ContinuousOn.intervalIntegrable (Set.uIcc_of_le hL.le ▸ hx))
  simp only [edp079GalerkinApproximationX_zero_left, edp079GalerkinApproximationX_zero_right, zero_mul,
    sub_zero,zero_sub,intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc] at H
  change (∫ x, edp079GalerkinApproximationXX B d x * b x ∂space L) =
    -(∫ x, edp079GalerkinApproximationX B d x * bx x ∂space L)
  linarith

/-- Time differentiation of the mixed elastic energy on physical weak
fields. `a,b` are already weighted stresses, and `bt_x` is the mixed jet.
Only one derivative of the weak velocity ever occurs. -/
theorem edp079P6_prepared_elastic_work {F : EDP079SpectralEigenGalerkinFamily L}
    {traj : ∀ n, EDP079GalerkinTrajectory n} {hL : 0 < L} {ρ ν γ ε κ c : ℝ} {force : ℝ → ℝ}
    {u₀ p₀ w₀ u₁ : Lp ℝ 2 (space L)} {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (rect T L)}
    (M : EDP079P4ModalLimit F traj hL ρ ν γ ε κ c force u₀ u₁ s u p w v q)
    (I : EDP079P5PreparedData F traj u₀ p₀ w₀ u₁) (hT : 0 ≤ T)
    {a at' b bx bt btx : ℝ × ℝ → ℝ}
    (ha : EDP079P4TimeTestPair T L a at') (hbx : EDP079P4TimeTestPair T L bx btx)
    (hb : EDP079P3SpatialTestPair T L b bx) (hbt : EDP079P3SpatialTestPair T L bt btx) :
    (∫ z, q z * a z ∂rect T L) - (∫ z, q z * bx z ∂rect T L) +
      (∫ z, p z * at' z ∂rect T L) + (∫ z, w z * bt z ∂rect T L) =
      -((∫ x, p₀ x * a (0,x) ∂space L) + ∫ x, w₀ x * b (0,x) ∂space L) := by
  have h₁ := M.preparedSlopeTrace I hT _ _ ha
  have h₂ := M.preparedSlopeTrace I hT _ _ hbx
  have h₃ := M.spatial.curvature _ _ hbt
  have h₄ := I.curvature_pair hL (hb.continuousOn 0 ⟨le_rfl,hT⟩) (hb.continuousOn_x 0 ⟨le_rfl,hT⟩)
    (hb.derivative 0 ⟨le_rfl,hT⟩)
  linarith

/-- The strong momentum equation tested against the weak velocity. In
divergence form `H = c r s² - (ε s + c r² s)_x + ν U_xt`. All high
derivatives belong to the reference, not to the weak test. -/
theorem edp079P6_strong_momentum_against_weak_velocity {v q : Lp ℝ 2 (rect T L)}
    (hv : EDP079P3WeakSpatialDerivative T L v q) (η : EDP079P4TimeTest T)
    {H Hx body : ℝ × ℝ → ℝ} (hH : ContinuousOn H box) (hHx : ContinuousOn Hx box)
    (hd : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ioo 0 L, HasDerivAt (fun y => H (t,y)) (Hx (t,x)) x)
    (heq : ∀ z ∈ box, body z = Hx z) :
    (∫ z, v z * (η.eta z.1 * body z) ∂rect T L) + (∫ z, q z * (η.eta z.1 * H z) ∂rect T L) = 0 := by
  have hpair := spatial_pair ((time_lift η.hc).mul hH) ((time_lift η.hc).mul hHx)
    (fun t ht x hx => (hd t ht x hx).const_mul (η.eta t))
  have eqn := hv _ _ hpair
  simp only [Pi.mul_apply] at eqn
  rw [integral_congr_ae (g := fun z => v z * (η.eta z.1 * Hx z)) (box_ae.mono fun z hz => by rw [heq z hz])]
  linarith

end MovingTest

section Comparison

namespace P6
abbrev cyl (T L : ℝ) := Set.prod (Set.Icc (0 : ℝ) T) (Set.Icc (0 : ℝ) L)
abbrev val {T L : ℝ} (A : EDP079P6TestPath T L) (z : ℝ × ℝ) := (A.slice z.1).phi z.2
abbrev dx {T L : ℝ} (A : EDP079P6TestPath T L) (z : ℝ × ℝ) := (A.slice z.1).phix z.2
abbrev dxx {T L : ℝ} (A : EDP079P6TestPath T L) (z : ℝ × ℝ) := (A.slice z.1).phixx z.2
abbrev stress (c r s : ℝ) := c * r * s ^ 2
abbrev moment (ε c r s : ℝ) := ε * s + c * r ^ 2 * s
abbrev stressDt (c r s Q S : ℝ) := c * (Q * s ^ 2 + 2 * r * s * S)
abbrev momentDt (ε c r s Q S : ℝ) := ε * S + c * (2 * r * Q * s + r ^ 2 * S)
end P6
open P6

/-- Classical jets needed for comparison, specified only on the physical
rectangle. `bx` is the spatial derivative of the bending moment and `bxt`
is its mixed derivative. The last field is the pointwise momentum equation
in divergence form, not a balance against the weak solution. -/
structure EDP079P6Reference (T L ρ ν γ ε κ c : ℝ) (force : ℝ → ℝ) where
  U : EDP079P6TestPath T L
  V : EDP079P6TestPath T L
  A : EDP079P6TestPath T L
  bx : ℝ × ℝ → ℝ
  bxt : ℝ × ℝ → ℝ
  cbx : ContinuousOn bx (cyl T L)
  cbxt : ContinuousOn bxt (cyl T L)
  ut : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Icc 0 L, HasDerivAt (fun s => val U (s,x)) (val V (t,x)) t
  rt : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Icc 0 L, HasDerivAt (fun s => dx U (s,x)) (dx V (t,x)) t
  st : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Icc 0 L, HasDerivAt (fun s => dxx U (s,x)) (dxx V (t,x)) t
  vt : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Icc 0 L, HasDerivAt (fun s => val V (s,x)) (val A (t,x)) t
  moment_x : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ioo 0 L,
    HasDerivAt (fun y => moment ε c (dx U (t,y)) (dxx U (t,y))) (bx (t,x)) x
  moment_tx : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ioo 0 L, HasDerivAt
    (fun y => momentDt ε c (dx U (t,y)) (dxx U (t,y)) (dx V (t,y)) (dxx V (t,y))) (bxt (t,x)) x
  moment_xt : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Icc 0 L, HasDerivAt (fun s => bx (s,x)) (bxt (t,x)) t
  equation : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ioo 0 L, HasDerivAt
    (fun y => stress c (dx U (t,y)) (dxx U (t,y)) - bx (t,y) + ν * dx V (t,y))
    (ρ * val A (t,x) + γ * val V (t,x) + κ * dx U (t,x) - force (val U (t,x))) x

section Reference

variable {T L ρ ν γ ε κ c : ℝ} {force : ℝ → ℝ}
  (Z : EDP079P6Reference T L ρ ν γ ε κ c force)
local notation "r" => dx Z.U
local notation "s" => dxx Z.U
local notation "vel" => val Z.V
local notation "acc" => val Z.A
local notation "Q" => dx Z.V
local notation "S" => dxx Z.V
local notation "a" => fun z => stress c (r z) (s z)
local notation "b" => fun z => moment ε c (r z) (s z)
local notation "da" => fun z => stressDt c (r z) (s z) (Q z) (S z)
local notation "db" => fun z => momentDt ε c (r z) (s z) (Q z) (S z)
local notation "G" => fun z => ρ/2 * vel z ^ 2 + a z * r z + b z * s z - edp079P6Elastic ε c (r z) (s z)
local notation "Gd" => fun z => ρ * vel z * acc z + da z * r z + db z * s z

private theorem stress_jets :
    ContinuousOn a (cyl T L) ∧ ContinuousOn b (cyl T L) ∧ ContinuousOn da (cyl T L) ∧ ContinuousOn db (cyl T L) := by
  have hr := Z.U.hx
  have hs := Z.U.hxx
  have hQ := Z.V.hx
  have hS := Z.V.hxx
  unfold stress moment stressDt momentDt
  exact ⟨(hr.const_mul c).mul (hs.pow 2), (hs.const_mul ε).add (((hr.pow 2).const_mul c).mul hs),
    ((hQ.mul (hs.pow 2)).add (((hr.const_mul 2).mul hs).mul hS)).const_mul c,
    (hS.const_mul ε).add (((((hr.const_mul 2).mul hQ).mul hs).add ((hr.pow 2).mul hS)).const_mul c)⟩

private theorem stress_deriv {t x : ℝ} (ht : t ∈ Set.Ioo 0 T) (hx : x ∈ Set.Icc 0 L) :
    HasDerivAt (fun y => a (y,x)) (da (t,x)) t ∧ HasDerivAt (fun y => b (y,x)) (db (t,x)) t := by
  have hr := Z.rt t ht x hx
  have hs := Z.st t ht x hx
  constructor
  · convert (hr.const_mul c).fun_mul (hs.pow 2) using 1
    dsimp [stressDt]; ring
  · convert (hs.const_mul ε).fun_add (((hr.pow 2).const_mul c).fun_mul hs) using 1
    dsimp [momentDt]; ring

private theorem corrector_jets : ContinuousOn G (cyl T L) ∧ ContinuousOn Gd (cyl T L) := by
  obtain ⟨ha,hb,hda,hdb⟩ := stress_jets Z
  exact ⟨((((Z.V.hc.pow 2).const_mul (ρ/2)).add (ha.mul Z.U.hx)).add (hb.mul Z.U.hxx)).sub
    (((Z.U.hxx.pow 2).const_mul (ε/2)).add (((Z.U.hx.pow 2).const_mul (c/2)).mul (Z.U.hxx.pow 2))),
    ((((Z.V.hc.const_mul ρ).mul Z.A.hc).add (hda.mul Z.U.hx)).add (hdb.mul Z.U.hxx))⟩

/-- This corrector identity is the strong contribution to the relative
energy. Its boundary term has the same positive weight as the P5 data. -/
theorem EDP079P6Reference.corrector_identity (hT : 0 ≤ T) (η : EDP079P4TimeTest T) :
    (∫ z, -(η.eta' z.1 * G z + η.eta z.1 * Gd z) ∂rect T L) = η.eta 0 * ∫ x, G (0,x) ∂space L := by
  have dh x (hx : x ∈ Set.Icc 0 L) t (ht : t ∈ Set.Ioo 0 T) :
      HasDerivAt (fun y => G (y,x)) (Gd (t,x)) t := by
    obtain ⟨ha,hb⟩ := stress_deriv Z ht hx
    have hr := Z.rt t ht x hx
    have hs := Z.st t ht x hx
    have hv := Z.vt t ht x hx
    have dF := ((hs.pow 2).const_mul (ε/2)).fun_add (((hr.pow 2).const_mul (c/2)).fun_mul (hs.pow 2))
    convert (((((hv.pow 2).const_mul (ρ/2)).fun_add (ha.fun_mul hr)).fun_add (hb.fun_mul hs)).fun_sub dF) using 1
    · rfl
    · dsimp [stress,moment,stressDt,momentDt]; ring
  have hg := corrector_jets Z
  have H := weighted_time_pair hT η hg.1 hg.2 dh
  have : IsFiniteMeasure (rect T L) := by unfold edp079P3SpacetimeMeasure; infer_instance
  have h := edp079P4_time_integration_by_parts hT
    (memLp_const (μ := rect T L) (p := (2 : ENNReal)) (1 : ℝ))
    (memLp_const (μ := rect T L) (p := (2 : ENNReal)) (0 : ℝ))
    (fun _ _ => hasDerivAt_const _ _) (fun _ => continuousOn_const) H
  simp only [one_mul,zero_mul,integral_zero,zero_add,integral_const_mul] at h
  rw [integral_neg,h,neg_neg]

variable {F : EDP079SpectralEigenGalerkinFamily L} {traj : ∀ n, EDP079GalerkinTrajectory n}
  {hL : 0 < L} {u₀ p₀ w₀ u₁ : Lp ℝ 2 (space L)} {j : ℕ → ℕ} {u p w v q : Lp ℝ 2 (rect T L)}
  (M : EDP079P4ModalLimit F traj hL ρ ν γ ε κ c force u₀ u₁ j u p w v q)

include M in
theorem EDP079P6Reference.elastic_work (I : EDP079P5PreparedData F traj u₀ p₀ w₀ u₁)
    (hT : 0 ≤ T) (η : EDP079P4TimeTest T) :
    (∫ z, q z * (η.eta z.1 * a z) ∂rect T L) - (∫ z, q z * (η.eta z.1 * Z.bx z) ∂rect T L) +
    (∫ z, p z * (η.eta' z.1 * a z + η.eta z.1 * da z) ∂rect T L) +
    (∫ z, w z * (η.eta' z.1 * b z + η.eta z.1 * db z) ∂rect T L) =
    -((∫ x, p₀ x * (η.eta 0 * a (0,x)) ∂space L) + ∫ x, w₀ x * (η.eta 0 * b (0,x)) ∂space L) := by
  obtain ⟨ha,hb,hda,hdb⟩ := stress_jets Z
  have hc := time_lift (L := L) η.hc
  have hdc := time_lift (L := L) η.hdc
  exact edp079P6_prepared_elastic_work M I hT (weighted_time_pair hT η ha hda (fun _ hx _ ht => (stress_deriv Z ht hx).1))
    (weighted_time_pair hT η Z.cbx Z.cbxt (fun x hx t ht => Z.moment_xt t ht x hx))
    (spatial_pair (hc.mul hb) (hc.mul Z.cbx) (fun t ht x hx => (Z.moment_x t ht x hx).const_mul (η.eta t)))
    (spatial_pair ((hdc.mul hb).add (hc.mul hdb)) ((hdc.mul Z.cbx).add (hc.mul Z.cbxt))
      (fun t ht x hx => ((Z.moment_x t ht x hx).const_mul (η.eta' t)).fun_add ((Z.moment_tx t ht x hx).const_mul (η.eta t))))

local notation "flux" => fun z => a z - Z.bx z + ν * Q z
local notation "body" => fun z => ρ * acc z + γ * vel z + κ * r z - force (val Z.U z)

include M in
theorem EDP079P6Reference.momentum_difference (hforce : Continuous force) (η : EDP079P4TimeTest T) :
    (∫ z, v z * (η.eta z.1 * body z) ∂rect T L) + (∫ z, q z * (η.eta z.1 * flux z) ∂rect T L) -
      ((∫ z, vel z * (η.eta z.1 * body z) ∂rect T L) + ∫ z, Q z * (η.eta z.1 * flux z) ∂rect T L) = 0 := by
  have hflux := ((stress_jets Z).1.sub Z.cbx).add (Z.V.hx.const_mul ν)
  have hbody := (((Z.A.hc.const_mul ρ).add (Z.V.hc.const_mul γ)).add (Z.U.hx.const_mul κ)).sub
    (hforce.comp_continuousOn Z.U.hc)
  have he := edp079P6_strong_momentum_against_weak_velocity M.velocitySpace η hflux hbody Z.equation (fun _ _ => rfl)
  have H := spatial_pair ((time_lift η.hc).mul hflux) ((time_lift η.hc).mul hbody)
    (fun t ht x hx => (Z.equation t ht x hx).const_mul (η.eta t))
  have hs := edp079_spatial_integration_by_parts hL.le (edp079P3_memLp_of_continuousOn Z.V.hc)
    (edp079P3_memLp_of_continuousOn Z.V.hx) (fun t => (Z.V.slice t).phix_continuousOn)
    (fun t x => (Z.V.slice t).hasDerivAt_phi x) (fun t => (Z.V.slice t).phi_zero_left)
    (fun t => (Z.V.slice t).phi_zero_right) H
  simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply] at he hs
  linarith

theorem EDP079P6Reference.moment_boundary (hL : 0 < L) (η : EDP079P4TimeTest T) :
    (∫ z, S z * (η.eta z.1 * b z) ∂rect T L) + (∫ z, Q z * (η.eta z.1 * Z.bx z) ∂rect T L) = 0 := by
  have H := spatial_pair ((time_lift η.hc).mul (stress_jets Z).2.1) ((time_lift η.hc).mul Z.cbx)
    (fun t ht x hx => (Z.moment_x t ht x hx).const_mul (η.eta t))
  have h := edp079_spatial_integration_by_parts hL.le (edp079P3_memLp_of_continuousOn Z.V.hx)
    (edp079P3_memLp_of_continuousOn Z.V.hxx) (fun t => (Z.V.slice t).phixx_continuousOn)
    (fun t x => (Z.V.slice t).hasDerivAt_phix x) (fun t => (Z.V.slice t).phix_zero_left)
    (fun t => (Z.V.slice t).phix_zero_right) H
  simp only [Pi.mul_apply] at h
  linarith

end Reference

/-- The remainder is work, not an energy. The transport is signed and the
force is the physical `Vprime`, not the derivative of the stored potential. -/
noncomputable def edp079P6ComparisonWork (ε c κ f F p w v r s V Q S : ℝ) :=
  (f - F) * (v - V) - κ * (p - r) * (v - V) +
    ((stress c p w - stress c r s) * Q + (moment ε c p w - moment ε c r s) * S -
      stressDt c r s Q S * (p - r) - momentDt ε c r s Q S * (w - s))

/-- Pointwise summation of the six bulk integrands (before Grönwall).
In order: weak mechanical energy, dynamic P4, negative elastic cross
term, strong correction, strong momentum on `v-V`, spatial IPP on `Q`.
The last integrand integrates to zero, not necessarily pointwise. -/
theorem edp079P6_bulk_identity (ψ η ρ ν γ ε κ c f F p w v q r s V Vt Q S Bx : ℝ) :
    let a := stress c r s
    let b := moment ε c r s
    let da := stressDt c r s Q S
    let db := momentDt ε c r s Q S
    let G := ρ / 2 * V ^ 2 + a * r + b * s - edp079P6Elastic ε c r s
    (ψ * (ρ / 2 * v ^ 2 + edp079P6Elastic ε c p w) + η * (ν*q^2 + γ*v^2 + κ*p*v - f*v)) +
      (-ρ * v * (ψ*V - η*Vt) - η * (ν*q*Q + γ*v*V + moment ε c p w*S + κ*p*V + stress c p w*Q - f*V)) +
      (-ψ * (a*p + b*w) + η * ((a-Bx)*q + da*p + db*w)) +
      (ψ * G - η * (ρ*V*Vt + da*r + db*s)) -
      η * ((v-V)*(ρ*Vt + γ*V + κ*r - F) + (q-Q)*(a-Bx+ν*Q)) +
      η * (Bx * Q + b * S) =
    ψ * (ρ / 2 * (v-V)^2 + edp079P6ElasticRemainder ε c p w r s) +
      η * (ν*(q-Q)^2 + γ*(v-V)^2 - edp079P6ComparisonWork ε c κ f F p w v r s V Q S) := by
  dsimp only [edp079P6ElasticRemainder, edp079P6ComparisonWork,stress,moment]
  ring

theorem edp079P6_comparison_work_bound {ε c κ f F u U p w v r s V Q S H J K : ℝ}
    (hp : |p| ≤ H) (hr : |r| ≤ H) (hs : |s| ≤ H) (hQ : |Q| ≤ J) (hS : |S| ≤ J)
    (hK : 0 ≤ K) (hf : |f-F| ≤ K * |u-U|) :
    edp079P6ComparisonWork ε c κ f F p w v r s V Q S ≤
      K / 2 * ((u-U)^2 + (v-V)^2) + |κ| / 2 * ((p-r)^2 + (v-V)^2) +
      3 * |c| * J * H * ((p-r)^2 + (w-s)^2) := by
  have hl := edp079P6_lower_order_work_bound (κ := κ) (p := p) (r := r) (v := v) (V := V) hK hf
  have he := edp079P6_induration_work_bound (c := c) (w := w) hp hr hs hQ hS
  have idn : (moment ε c p w - moment ε c r s) * S + (stress c p w - stress c r s) * Q -
      stressDt c r s Q S * (p-r) - momentDt ε c r s Q S * (w-s) =
      c * ((p*w^2-r*s^2-s^2*(p-r)-2*r*s*(w-s))*Q + (p^2*w-r^2*s-2*r*s*(p-r)-r^2*(w-s))*S) := by
    unfold moment stress momentDt stressDt; ring
  unfold edp079P6ComparisonWork
  rw [add_comm ((stress c p w - stress c r s) * Q), idn]
  exact add_le_add ((le_abs_self _).trans hl) ((le_abs_self _).trans he)

private theorem primitive_diff {L : ℝ} {a b f g : ℝ → ℝ} (hf : MemLp f 2 (space L)) (hg : MemLp g 2 (space L))
    (ha : a =ᵐ[space L] fun x => ∫ y in (0 : ℝ)..x, f y)
    (hb : b =ᵐ[space L] fun x => ∫ y in (0 : ℝ)..x, g y) :
    (fun x => a x - b x) =ᵐ[space L] fun x => ∫ y in (0 : ℝ)..x, (f y - g y) := by
  filter_upwards [ha,hb,ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx hy hxl
  have hi {k : ℝ → ℝ} (hk : MemLp k 2 (space L)) : IntervalIntegrable k volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hxl.1).2
      (IntegrableOn.mono_set (hk.integrable (by norm_num)) (Set.Icc_subset_Icc_right hxl.2))
  rw [intervalIntegral.integral_sub (hi hf) (hi hg),hx,hy]

/-- Absorb the signed work on a physical slice. The multiplier depends on
the common bounds and coercivity gap, never on the initial distance. -/
theorem edp079P6_absorb_work {L ρ ε κ c B K H J : ℝ} (hL : 0 ≤ L) (hρ : 0 < ρ)
    (gap : 0 < ε - 6 * |c| * L * B) (hK : 0 ≤ K) (hH : 0 ≤ H) (hJ : 0 ≤ J)
    {u U p w v r s V Q S f F : ℝ → ℝ}
    (hp : MemLp p 2 (space L)) (hr : MemLp r 2 (space L)) (hw : MemLp w 2 (space L)) (hs : MemLp s 2 (space L))
    (hv : MemLp v 2 (space L)) (hV : MemLp V 2 (space L)) (hu : MemLp u 2 (space L)) (hU : MemLp U 2 (space L))
    (up : u =ᵐ[space L] fun x => ∫ y in (0 : ℝ)..x, p y) (Ur : U =ᵐ[space L] fun x => ∫ y in (0 : ℝ)..x, r y)
    (pw : p =ᵐ[space L] fun x => ∫ y in (0 : ℝ)..x, w y) (rs : r =ᵐ[space L] fun x => ∫ y in (0 : ℝ)..x, s y)
    (wB : (∫ x, w x ^ 2 ∂space L) ≤ B) (sB : (∫ x, s x ^ 2 ∂space L) ≤ B)
    (bounds : ∀ᵐ x ∂space L, |p x| ≤ H ∧ |r x| ≤ H ∧ |s x| ≤ H ∧ |Q x| ≤ J ∧ |S x| ≤ J ∧
      |f x - F x| ≤ K * |u x - U x|)
    (hi : Integrable (fun x => edp079P6ComparisonWork ε c κ (f x) (F x) (p x) (w x) (v x) (r x) (s x) (V x) (Q x) (S x))
      (space L)) :
    let C := (K + |κ|) / ρ +
      (K * L^4 + |κ| * L^2 + 6 * |c| * J * H * (L^2+1)) / (ε - 6 * |c| * L * B)
    (∫ x, edp079P6ComparisonWork ε c κ (f x) (F x) (p x) (w x) (v x) (r x) (s x) (V x) (Q x) (S x) ∂space L) ≤
      C * edp079P6RelativeEnergy L ρ ε c p w v r s V := by
  let d (a b : ℝ → ℝ) := ∫ x, (a x-b x)^2 ∂space L
  have nn (a b : ℝ → ℝ) : 0 ≤ d a b := integral_nonneg fun _ => sq_nonneg _
  have di {a b : ℝ → ℝ} (ha : MemLp a 2 (space L)) (hb : MemLp b 2 (space L)) :
      Integrable (fun x => (a x-b x)^2) (space L) := (ha.sub hb).integrable_sq
  have hpu := (edp079P6_clamped_poincare hL (hp.sub hr) (primitive_diff hp hr up Ur)).2
  have hpw := (edp079P6_clamped_poincare hL (hw.sub hs) (primitive_diff hw hs pw rs)).2
  change d u U ≤ L ^ 2 * d p r at hpu
  change d p r ≤ L ^ 2 * d w s at hpw
  have est := integral_mono_ae hi (((((di hu hU).add (di hv hV)).const_mul (K/2)).add
    (((di hp hr).add (di hv hV)).const_mul (|κ| / 2))).add (((di hp hr).add (di hw hs)).const_mul (3 * |c| * J * H)))
    (bounds.mono fun _ h => edp079P6_comparison_work_bound h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 hK h.2.2.2.2.2)
  have iu := di hu hU
  have ip := di hp hr
  have iw' := di hw hs
  have iv' := di hv hV
  simp (disch := fun_prop (disch := assumption)) only [Pi.add_apply,integral_add,integral_const_mul] at est
  let g := ε - 6 * |c| * L * B
  let k := K*L^4 + |κ| * L^2 + 6 * |c| * J * H*(L^2+1)
  have kg : 0 ≤ k := by dsimp [k]; positivity
  have co := edp079P6_relative_energy_coercive hL ρ ε c hw hs hv hV pw rs wB sB
  let E := edp079P6RelativeEnergy L ρ ε c p w v r s V
  change ρ/2 * d v V + g/2 * d w s ≤ E at co
  have iv : (K+|κ|)/2 * d v V ≤ (K+|κ|)/ρ * E := by
    rw [div_mul_eq_mul_div (a := K + |κ|) (b := ρ), le_div_iff₀ hρ]
    nlinarith only [mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_right
      (mul_nonneg (half_pos gap).le (nn w s))) co) (add_nonneg hK (abs_nonneg κ))]
  have iw : k/2 * d w s ≤ k/g * E := by
    rw [div_mul_eq_mul_div (a := k) (b := g), le_div_iff₀ gap]
    nlinarith only [mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_left
      (mul_nonneg (half_pos hρ).le (nn v V))) co) kg]
  change _ ≤ ((K+|κ|)/ρ + k/g) * E
  rw [add_mul]
  apply le_trans est
  apply le_trans _ (add_le_add iv iw)
  change K/2 * (d u U + d v V) + |κ| / 2 * (d p r + d v V) + 3 * |c| * J * H*(d p r + d w s) ≤ _
  have hU' := hpu.trans (mul_le_mul_of_nonneg_left hpw (sq_nonneg L))
  dsimp [k]
  nlinarith only [mul_le_mul_of_nonneg_left hU' hK, mul_le_mul_of_nonneg_left hpw (abs_nonneg κ),
    mul_le_mul_of_nonneg_left hpw (show 0 ≤ 3 * |c| * J * H by positivity)]

/-- On a product of the two physical intervals this also works for
reference jets which are only measurable on the rectangle. -/
private theorem eq_prod_of_slices {T L : ℝ} {a b : ℝ × ℝ → ℝ} (ha : MemLp a 2 (rect T L))
    (hb : MemLp b 2 (rect T L)) (h : ∀ᵐ t ∂space T, (fun x => a (t,x)) =ᵐ[space L] fun x => b (t,x)) :
    a =ᵐ[rect T L] b := by
  have hi : Integrable (fun z => (a z - b z)^2) (rect T L) := (ha.sub hb).integrable_sq
  have zero : (∫ z, (a z - b z)^2 ∂rect T L) = 0 := by
    rw [edp079P3SpacetimeMeasure, integral_prod _ hi]
    apply integral_eq_zero_of_ae
    exact h.mono fun t ht => integral_eq_zero_of_ae (ht.mono fun x hx => by simp [hx])
  exact ((integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ => sq_nonneg _) hi).1 zero).mono
    fun z hz => by change (a z-b z)^2 = 0 at hz; nlinarith

private theorem path_primitives {T L : ℝ} (hL : 0 ≤ L) (A : EDP079P6TestPath T L) (t : ℝ) :
    ((A.slice t).phi =ᵐ[space L] fun x => ∫ y in (0 : ℝ)..x, (A.slice t).phix y) ∧
    ((A.slice t).phix =ᵐ[space L] fun x => ∫ y in (0 : ℝ)..x, (A.slice t).phixx y) := by
  have prim {f g : ℝ → ℝ} (hg : ContinuousOn g (Set.uIcc 0 L)) (hd : ∀ y, HasDerivAt f (g y) y)
      (hz : f 0 = 0) : f =ᵐ[space L] fun x => ∫ y in (0 : ℝ)..x, g y := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
    have sub : Set.uIcc 0 x ⊆ Set.uIcc 0 L := by
      rw [Set.uIcc_of_le hx.1,Set.uIcc_of_le hL]; exact Set.Icc_subset_Icc_right hx.2
    simpa only [hz,sub_zero] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y) (hg.mono sub).intervalIntegrable).symm
  exact ⟨prim (A.slice t).phix_continuousOn (A.slice t).hasDerivAt_phi (A.slice t).phi_zero_left,
    prim (A.slice t).phixx_continuousOn (A.slice t).hasDerivAt_phix (A.slice t).phix_zero_left⟩

/-- Separation on the entire cylinder, not evaluation of an `Lp` class
at a prescribed time. The balance-to-zero step is separate from this one. -/
theorem EDP079P4ModalLimit.five_fields_of_zero_energy_dissipation {T L ρ ν γ ε κ c B : ℝ} {hL : 0 < L}
    {F : EDP079SpectralEigenGalerkinFamily L} {a : ∀ n, EDP079GalerkinTrajectory n}
    {force : ℝ → ℝ} {u₀ u₁ : Lp ℝ 2 (space L)} {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (rect T L)}
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c force u₀ u₁ s u p w v q)
    (U V : EDP079P6TestPath T L) (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ) (gap : 0 < ε - 6 * |c| * L * B)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField F a n (t,x)^2) ≤ B)
    (href : ∀ t ∈ Set.Icc (0 : ℝ) T, (∫ x, (U.slice t).phixx x ^ 2 ∂space L) ≤ B)
    (hR : ∀ᵐ t ∂space T, edp079P6RelativeEnergy L ρ ε c (fun x => p (t,x)) (fun x => w (t,x)) (fun x => v (t,x))
      (U.slice t).phix (U.slice t).phixx (V.slice t).phi = 0)
    (hD : ∀ᵐ t ∂space T, ν * (∫ x, (q (t,x) - (V.slice t).phix x)^2 ∂space L) +
      γ * (∫ x, (v (t,x) - (V.slice t).phi x)^2 ∂space L) = 0) :
    (⇑u =ᵐ[rect T L] fun z => (U.slice z.1).phi z.2) ∧ (⇑v =ᵐ[rect T L] fun z => (V.slice z.1).phi z.2) ∧
      (⇑p =ᵐ[rect T L] fun z => (U.slice z.1).phix z.2) ∧ (⇑w =ᵐ[rect T L] fun z => (U.slice z.1).phixx z.2) ∧
      (⇑q =ᵐ[rect T L] fun z => (V.slice z.1).phix z.2) := by
  have hm n := edp079P3CurvatureField_memLp hL.le F a T (s n)
  have hwB := (EDP079P4WeakLimit.of_strong hm M.curvature).slice_square_bound hm (B := B) (fun n =>
    (ae_restrict_mem (μ := volume) measurableSet_Icc).mono fun t ht => by
      simpa only [intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc] using hB (s n) t ht)
  have sep := hR.and (hD.and (M.clamped_primitives.and (hwB.and ((memLp_slices (Lp.memLp w)).and
    ((memLp_slices (Lp.memLp v)).and ((memLp_slices (Lp.memLp q)).and (ae_restrict_mem (μ := volume) measurableSet_Icc)))))))
  have fields := sep.mono fun t ⟨er,ed,pr,wb,mw,mv,mq,ht⟩ =>
    edp079P6_five_fields_of_zero_slice hL.le hρ hν hγ gap mw (edp079P4_interval_memLp (space_slice U.hxx ht) 2)
      mv (edp079P4_interval_memLp (space_slice V.hc ht) 2) mq (edp079P4_interval_memLp (space_slice V.hx ht) 2)
      pr.1 (path_primitives hL.le U t).1 pr.2 (path_primitives hL.le U t).2 wb (href t ht) er ed
  exact ⟨eq_prod_of_slices (Lp.memLp u) (edp079P3_memLp_of_continuousOn U.hc) (fields.mono fun _ h => h.1),
    eq_prod_of_slices (Lp.memLp v) (edp079P3_memLp_of_continuousOn V.hc) (fields.mono fun _ h => h.2.2.2.1),
    eq_prod_of_slices (Lp.memLp p) (edp079P3_memLp_of_continuousOn U.hx) (fields.mono fun _ h => h.2.1),
    eq_prod_of_slices (Lp.memLp w) (edp079P3_memLp_of_continuousOn U.hxx) (fields.mono fun _ h => h.2.2.1),
    eq_prod_of_slices (Lp.memLp q) (edp079P3_memLp_of_continuousOn V.hx) (fields.mono fun _ h => h.2.2.2.2)⟩

end Comparison

section Balance

open P6

private theorem bounded_jet {T L : ℝ} {f : ℝ × ℝ → ℝ} (hc : ContinuousOn f (cyl T L)) :
    MemLp f ⊤ (rect T L) := by
  have : IsFiniteMeasure (rect T L) := by unfold edp079P3SpacetimeMeasure; infer_instance
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  exact MemLp.of_bound (edp079P3_memLp_of_continuousOn hc).aestronglyMeasurable C (box_ae.mono hC)

private theorem bounded_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {u : Ω → ℝ}
    {f : ℕ → Ω → ℝ} {C : ℝ} (h : EDP079P4StrongLimit μ 2 f u)
    (hb : ∀ n, ∀ᵐ z ∂μ, |f n z| ≤ C) : ∀ᵐ z ∂μ, |u z| ≤ C := by
  obtain ⟨j,_,hj⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ENNReal) ≠ 0) h.tends).exists_seq_tendsto_ae
  filter_upwards [hj,ae_all_iff.2 hb] with z hz h
  exact le_of_tendsto' hz.abs fun n => h (j n)

private theorem weak_bounds {T L B : ℝ} {F : EDP079SpectralEigenGalerkinFamily L}
    {traj : ∀ n, EDP079GalerkinTrajectory n} (hL : 0 < L)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField F traj n (t,x)^2) ≤ B)
    (n : ℕ) {t x : ℝ} (ht : t ∈ Set.Icc 0 T) (hx : x ∈ Set.Icc 0 L) :
    |edp079P3DisplacementField F traj n (t,x)| ≤ √(L*(L^2*B)) ∧
      |edp079P3SlopeField F traj n (t,x)| ≤ √(L*B) := by
  let b := (F.finite n).toEDP079IntervalIndependentGalerkinFamily
  let d := (traj n).d t
  exact ⟨edp079Galerkin_displacement_abs_of_curvature F traj n hL t (hB n t ht) x hx,
    edp079_clamped_poincare_pointwise_L2 _ _ B hL.le
      (Set.uIcc_of_le hL.le ▸ edp079GalerkinApproximationX_continuousOn b d)
      (Set.uIcc_of_le hL.le ▸ edp079GalerkinApproximationXX_continuousOn b d)
      (fun y _ => edp079GalerkinApproximationX_hasDerivAt _ d y) (hB n t ht)
      (edp079GalerkinApproximationX_zero_left _ d) x hx⟩

private theorem bounded_composition {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {u : Ω → ℝ} {C : ℝ} (hu : MemLp u 2 μ) (hc : ∀ᵐ z ∂μ, |u z| ≤ C) {P : ℝ → ℝ} (hP : Continuous P) :
    MemLp (fun z => P (u z)) ⊤ μ := by
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-C) C) hP.continuousOn
  exact MemLp.of_bound (hP.comp_aestronglyMeasurable hu.aestronglyMeasurable) D (hc.mono fun z hz => hD _ (abs_le.mp hz))

namespace P6
noncomputable abbrev mech (ρ ε c p w v : ℝ) := ρ/2 * v^2 + edp079P6Elastic ε c p w
noncomputable abbrev rel (ρ ε c p w v r s V : ℝ) := ρ/2 * (v-V)^2 + edp079P6ElasticRemainder ε c p w r s
abbrev diss (ν γ q Q v V : ℝ) := ν*(q-Q)^2 + γ*(v-V)^2
end P6

private theorem int_top_left {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f ⊤ μ) (hg : Integrable g μ) : Integrable (fun z => f z * g z) μ :=
  hf.integrable_mul (memLp_one_iff_integrable.2 hg)

private theorem int_top_right {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : MemLp g ⊤ μ) : Integrable (fun z => f z * g z) μ :=
  (memLp_one_iff_integrable.2 hf).integrable_mul hg

private theorem top_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f ⊤ μ) (hg : MemLp g ⊤ μ) : MemLp (fun z => f z * g z) ⊤ μ := hf.mul hg

private theorem top_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hf : MemLp f ⊤ μ) : MemLp (fun z => f z ^ 2) ⊤ μ := by simpa only [pow_two] using top_mul hf hf

private theorem int_top {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : MemLp f ⊤ μ) : Integrable f μ := hf.integrable (by norm_num)

private theorem pair_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun z => f z * g z) μ := hf.integrable_mul hg

local macro "p6int" : tactic => `(tactic| first | assumption | fun_prop (disch := assumption))
local macro "p6join" : tactic => `(tactic|
  simp (disch := p6int) only [← integral_neg, ← integral_const_mul, ← integral_mul_const,
    ← integral_add, ← integral_sub])

variable {T L ρ ν γ ε κ c B K : ℝ} {F : EDP079SpectralEigenGalerkinFamily L}
  {traj : ∀ n, EDP079GalerkinTrajectory n} {hL : 0 < L} {P force : ℝ → ℝ}
  {u₀ p₀ w₀ u₁ : Lp ℝ 2 (space L)} {j : ℕ → ℕ} {u p w v q : Lp ℝ 2 (rect T L)}
  (M : EDP079P4ModalLimit F traj hL ρ ν γ ε κ c force u₀ u₁ j u p w v q)
  (I : EDP079P5PreparedData F traj u₀ p₀ w₀ u₁)
  (hT : 0 ≤ T) (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ)
  (hP : ∀ y, HasDerivAt P (-force y) y) (hf : Continuous force)
  (hsys : ∀ n, EDP079GalerkinTrajectorySystem (F.finite n).toGalerkinFamily (traj n) ρ ν γ ε κ c force)
  (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
    (∫ x in (0 : ℝ)..L, edp079P3CurvatureField F traj n (t,x)^2) ≤ B)
  (hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
    (∫ x in (0 : ℝ)..L, edp079P4VelocityField F traj n (t,x)^2) ≤ K)

include M I hT hρ hν hγ hP hf hsys hB hK in
theorem edp079P6_mechanical_inequality (η : EDP079P5EnergyTest T) :
    (∫ z, -η.eta' z.1 * mech ρ ε c (p z) (w z) (v z) +
      η.eta z.1 * (ν*q z^2 + γ*v z^2 + κ*p z*v z - force (u z)*v z) ∂rect T L) ≤
      η.eta 0 * ∫ x, mech ρ ε c (p₀ x) (w₀ x) (u₁ x) ∂space L := by
  have : IsFiniteMeasure (rect T L) := by unfold edp079P3SpacetimeMeasure; infer_instance
  have hc := continuous_iff_continuousAt.2 (fun y => (hP y).continuousAt)
  have init := edp079P5_initial_energy_tendsto F traj hL ρ ε c hc (fun n => hB n 0 ⟨le_rfl,hT⟩) I
  have energy := edp079_limit_energy_inequality F traj hL hT hρ hν.le hγ hP hf hsys hB hK M
    (init.comp M.indices.tendsto_atTop) η
  have chain := edp079P6_potential_chain hT hP hf M I hB hK η.toEDP079P4TimeTest
  have hw := Lp.memLp w
  have hv := Lp.memLp v
  have hq := Lp.memLp q
  have hp := Lp.memLp p
  have hF := M.nonlinear.potential.memLimit
  have sq : Integrable (fun z => p z^2*w z^2) (rect T L) := by
    simpa only [pow_two,mul_assoc] using pair_two M.nonlinear.secondFlux.memLimit hw
  have hη := bounded_jet (time_lift (L := L) η.hc)
  have hψ : MemLp (fun z : ℝ × ℝ => -η.eta' z.1) ⊤ (rect T L) := bounded_jet (time_lift (L := L) η.hdc.neg)
  have fη : MemLp (fun z => η.eta z.1 * force (u z)) 2 (rect T L) := hη.mul hF
  have wv := int_top_left hψ hv.integrable_sq
  have ww := int_top_left hψ hw.integrable_sq
  have wp := int_top_left hψ sq
  have vη := int_top_left hη hv.integrable_sq
  have qη := int_top_left hη hq.integrable_sq
  have pη := int_top_left hη (pair_two hp hv)
  have vf := pair_two hv fη
  have U₁ := Lp.memLp u₁
  have W₀ := Lp.memLp w₀
  have bd n := (ae_restrict_mem (μ := volume) measurableSet_Icc).mono fun x hx => weak_bounds hL hB n ⟨le_rfl,hT⟩ hx
  have pbd := bounded_limit I.slope (fun n => (bd n).mono fun _ h => h.2)
  have ub := bounded_limit I.displacement (fun n => (bd n).mono fun _ h => h.1)
  have ptop := memLp_top_of_bound (Lp.memLp p₀).aestronglyMeasurable _ pbd
  have pot := bounded_composition (Lp.memLp u₀) ub hc
  have ipot := int_top pot
  have iw₀ := W₀.integrable_sq
  have iv₁ := U₁.integrable_sq
  have psq := top_sq ptop
  have ipw := int_top_left psq iw₀
  have imech : Integrable (fun x => mech ρ ε c (p₀ x) (w₀ x) (u₁ x)) (space L) := by
    unfold mech edp079P6Elastic
    simp_rw [mul_assoc (c/2)]
    exact (iv₁.const_mul _).add ((iw₀.const_mul _).add (ipw.const_mul _))
  have hi : edp079ExactTotalEnergy L ρ ε c P u₀ p₀ w₀ u₁ =
      (∫ x, mech ρ ε c (p₀ x) (w₀ x) (u₁ x) ∂space L) + ∫ x, P (u₀ x) ∂space L := by
    unfold edp079ExactTotalEnergy edp079ExactEnergyDensity
    rw [intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc, ← integral_add imech ipot]
    apply integral_congr_ae; exact .of_forall fun x => by unfold mech edp079P6Elastic; ring
  have hh : (∫ z, -η.eta' z.1 * mech ρ ε c (p z) (w z) (v z) +
      η.eta z.1 * (ν*q z^2 + γ*v z^2 + κ*p z*v z - force (u z)*v z) ∂rect T L) =
      (ρ/2 * edp079P5Pair (rect T L) (fun z => -η.eta' z.1) (fun z => v z^2) +
      ε/2 * edp079P5Pair (rect T L) (fun z => -η.eta' z.1) (fun z => w z^2) +
      c/2 * edp079P5Pair (rect T L) (fun z => -η.eta' z.1) (fun z => p z^2*w z^2)) +
      edp079P5DissipationWork (rect T L) (fun z => η.eta z.1) ν γ κ p v q -
      ∫ z, v z * (η.eta z.1 * force (u z)) ∂rect T L := by
    unfold edp079P5Pair edp079P5DissipationWork
    simp only [edp079P5Pair]
    p6join
    apply integral_congr_ae; exact .of_forall fun z => by unfold mech edp079P6Elastic; ring
  rw [hi,mul_add] at energy
  unfold edp079P5Energy at energy
  unfold edp079P5Pair at energy hh
  linarith only [energy,chain,hh]

variable (Z : EDP079P6Reference T L ρ ν γ ε κ c force) (density : EDP079P4SpatialDensity F)
local notation "r" => dx Z.U
local notation "s" => dxx Z.U
local notation "V" => val Z.V
local notation "A" => val Z.A
local notation "Q" => dx Z.V
local notation "S" => dxx Z.V
local notation "a" => fun z => stress c (r z) (s z)
local notation "b" => fun z => moment ε c (r z) (s z)
local notation "da" => fun z => stressDt c (r z) (s z) (Q z) (S z)
local notation "db" => fun z => momentDt ε c (r z) (s z) (Q z) (S z)
local notation "G" => fun z => ρ/2 * V z ^ 2 + a z * r z + b z * s z - edp079P6Elastic ε c (r z) (s z)
local notation "Gd" => fun z => ρ * V z * A z + da z * r z + db z * s z
local notation "H" => fun z => a z - Z.bx z + ν * Q z
local notation "J" => fun z => ρ * A z + γ * V z + κ * r z - force (val Z.U z)
local notation "R" => fun z => rel ρ ε c (p z) (w z) (v z) (r z) (s z) (V z)
local notation "D" => fun z => diss ν γ (q z) (Q z) (v z) (V z)
local notation "W" => fun z => edp079P6ComparisonWork ε c κ (force (u z)) (force (val Z.U z))
  (p z) (w z) (v z) (r z) (s z) (V z) (Q z) (S z)
local notation "R₀" => edp079P6RelativeEnergy L ρ ε c p₀ w₀ u₁ (fun x => r (0,x)) (fun x => s (0,x)) (fun x => V (0,x))

include M I hT hρ hν hγ hP hf hsys hB hK density in
/-- The weak–strong relative balance, before estimating any work. The
strong equation, not an assumed difference inequality, supplies the two
crossed momentum identities. -/
theorem edp079P6_relative_balance_work (η : EDP079P5EnergyTest T) :
    (∫ z, -η.eta' z.1 * R z + η.eta z.1 * (D z - W z) ∂rect T L) ≤ η.eta 0 * R₀ := by
  have : IsFiniteMeasure (rect T L) := by unfold edp079P3SpacetimeMeasure; infer_instance
  let e (z : ℝ × ℝ) := η.eta z.1
  let et (z : ℝ × ℝ) := η.eta' z.1
  have ce : ContinuousOn e (cyl T L) := time_lift η.hc
  have cet : ContinuousOn et (cyl T L) := time_lift η.hdc
  have B₁ := edp079P6_mechanical_inequality M I hT hρ hν hγ hP hf hsys hB hK η
  have B₂ := edp079P6_test_negative_velocity M density Z.V Z.A η.toEDP079P4TimeTest Z.vt
  have B₃ := Z.elastic_work M I hT η.toEDP079P4TimeTest
  have B₄ := Z.corrector_identity hT η.toEDP079P4TimeTest
  have B₅ := Z.momentum_difference M hf η.toEDP079P4TimeTest
  have B₆ := Z.moment_boundary hL η.toEDP079P4TimeTest
  obtain ⟨ca,cb,cda,cdb⟩ := stress_jets Z
  have cH : ContinuousOn H (cyl T L) := (ca.sub Z.cbx).add (Z.V.hx.const_mul ν)
  have cJ : ContinuousOn J (cyl T L) := (((Z.A.hc.const_mul ρ).add (Z.V.hc.const_mul γ)).add (Z.U.hx.const_mul κ)).sub
    (hf.comp_continuousOn Z.U.hc)
  have mul2 {f g : ℝ × ℝ → ℝ} (h : MemLp f 2 (rect T L)) (hc : ContinuousOn g (cyl T L)) :
      Integrable (fun z => f z * g z) (rect T L) := pair_two h (edp079P3_memLp_of_continuousOn hc)
  have hv := Lp.memLp v
  have hq := Lp.memLp q
  have hp := Lp.memLp p
  have hw := Lp.memLp w
  have i₂v := mul2 hv ((cet.neg.mul Z.V.hc).sub (ce.mul Z.A.hc))
  have i₂q := mul2 hq (ce.neg.mul Z.V.hx)
  have i₂d := mul2 hv (ce.neg.mul Z.V.hc)
  have i₂b := mul2 hw (ce.neg.mul Z.V.hxx)
  have i₂p := mul2 hp (ce.neg.mul Z.V.hc)
  have i₂a := int_top_right (memLp_one_iff_integrable.1 M.nonlinear.firstFlux.memLimit) (bounded_jet (ce.neg.mul Z.V.hx))
  have i₂c := mul2 M.nonlinear.secondFlux.memLimit (ce.neg.mul Z.V.hxx)
  have i₂f := mul2 M.nonlinear.potential.memLimit (ce.neg.mul Z.V.hc)
  have i₃a := mul2 hq (ce.mul ca)
  have i₃x := mul2 hq (ce.mul Z.cbx)
  have i₃p := mul2 hp ((cet.mul ca).add (ce.mul cda))
  have i₃w := mul2 hw ((cet.mul cb).add (ce.mul cdb))
  have i₅v := mul2 hv (ce.mul cJ)
  have i₅q := mul2 hq (ce.mul cH)
  have i₅V := mul2 (edp079P3_memLp_of_continuousOn Z.V.hc) (ce.mul cJ)
  have i₅Q := mul2 (edp079P3_memLp_of_continuousOn Z.V.hx) (ce.mul cH)
  have i₆S := mul2 (edp079P3_memLp_of_continuousOn Z.V.hxx) (ce.mul cb)
  have i₆Q := mul2 (edp079P3_memLp_of_continuousOn Z.V.hx) (ce.mul Z.cbx)
  have i₄ : Integrable (fun z => -(et z * G z + e z * Gd z)) (rect T L) :=
    int_top (bounded_jet (((cet.mul (corrector_jets Z).1).add (ce.mul (corrector_jets Z).2)).neg))
  have ipw : Integrable (fun z => p z^2 * w z^2) (rect T L) := by
    simpa only [pow_two,mul_assoc] using pair_two M.nonlinear.secondFlux.memLimit hw
  have imech : Integrable (fun z => mech ρ ε c (p z) (w z) (v z)) (rect T L) := by
    unfold mech edp079P6Elastic; simp_rw [mul_assoc (c/2)]
    exact (hv.integrable_sq.const_mul _).add ((hw.integrable_sq.const_mul _).add (ipw.const_mul _))
  have iηm := int_top_left (bounded_jet cet.neg) imech
  have iηd := int_top_left (bounded_jet ce) ((((hq.integrable_sq.const_mul ν).add
    (hv.integrable_sq.const_mul γ)).add ((pair_two hp hv).const_mul κ)).sub (pair_two M.nonlinear.potential.memLimit hv))
  have i₁ : Integrable (fun z => -et z * mech ρ ε c (p z) (w z) (v z) +
      e z * (ν*q z^2 + γ*v z^2 + κ*p z*v z - force (u z)*v z)) (rect T L) := by
    simpa only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply, mul_assoc κ] using iηm.fun_add iηd
  let t₀ : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl,hT⟩
  have ini {f : ℝ → ℝ} (h : MemLp f 2 (space L)) {g : ℝ × ℝ → ℝ} (cg : ContinuousOn g (cyl T L)) :=
    pair_two h (edp079P4_interval_memLp (space_slice cg t₀) 2)
  have iv₀ := ini (Lp.memLp u₁) (ce.neg.mul Z.V.hc)
  have ia₀ := ini (Lp.memLp p₀) (ce.mul ca)
  have ib₀ := ini (Lp.memLp w₀) (ce.mul cb)
  have ig₀ := int_top (edp079P4_interval_memLp (space_slice (corrector_jets Z).1 t₀) ⊤)
  have bound₀ n := (ae_restrict_mem (μ := volume) measurableSet_Icc).mono fun x hx => (weak_bounds hL hB n t₀ hx).2
  have ptop := memLp_top_of_bound (Lp.memLp p₀).aestronglyMeasurable _ (bounded_limit I.slope bound₀)
  have pw₀ := int_top_left (top_sq ptop) (Lp.memLp w₀).integrable_sq
  have im₀ : Integrable (fun x => mech ρ ε c (p₀ x) (w₀ x) (u₁ x)) (space L) := by
    unfold mech edp079P6Elastic; simp_rw [mul_assoc (c/2)]
    exact ((Lp.memLp u₁).integrable_sq.const_mul _).add (((Lp.memLp w₀).integrable_sq.const_mul _).add (pw₀.const_mul _))
  simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, e,et] at i₁ i₂v i₂q i₂d i₂b i₂p i₂a i₂c i₂f i₃a i₃x i₃p i₃w i₅v i₅q i₅V i₅Q i₆S i₆Q i₄ iv₀ ia₀ ib₀
  unfold edp079P6MovingResidual edp079P4NonlinearResidual at B₂
  dsimp only at B₂
  rw [sub_eq_zero] at B₂
  have combined := add_le_add (add_le_add (add_le_add B₁ B₂.le) B₃.le) B₄.le
  have total := add_le_add (sub_le_sub combined B₅.ge) B₆.le
  simp only [sub_zero,add_zero] at total
  refine le_trans ?_ (total.trans ?_)
  · apply le_of_eq
    p6join
    apply integral_congr_ae; refine .of_forall fun z => ?_
    have h := edp079P6_bulk_identity (-η.eta' z.1) (η.eta z.1) ρ ν γ ε κ c (force (u z)) (force (val Z.U z))
      (p z) (w z) (v z) (q z) (r z) (s z) (V z) (A z) (Q z) (S z) (Z.bx z)
    dsimp only [mech,rel,diss,stress,moment, val, dx, dxx] at h ⊢
    linear_combination -h
  · apply le_of_eq
    unfold edp079P6RelativeEnergy
    p6join
    apply integral_congr_ae; refine .of_forall fun x => ?_
    dsimp only [mech,edp079P6ElasticRemainder,stress,moment]; ring

include M in
private theorem comparison_integrable (hf : Continuous force) :
    Integrable R (rect T L) ∧ Integrable D (rect T L) ∧ Integrable W (rect T L) := by
  have : IsFiniteMeasure (rect T L) := by unfold edp079P3SpacetimeMeasure; infer_instance
  obtain ⟨ca,cb,cda,cdb⟩ := stress_jets Z
  have hp := Lp.memLp p
  have hw := Lp.memLp w
  have dv := (Lp.memLp v).sub (edp079P3_memLp_of_continuousOn Z.V.hc)
  have dp := hp.sub (edp079P3_memLp_of_continuousOn Z.U.hx)
  have dw := hw.sub (edp079P3_memLp_of_continuousOn Z.U.hxx)
  have dq := (Lp.memLp q).sub (edp079P3_memLp_of_continuousOn Z.V.hx)
  have ic : Integrable (fun z => p z^2 * w z^2) (rect T L) := by
    simpa only [pow_two,mul_assoc] using pair_two M.nonlinear.secondFlux.memLimit hw
  have iw : Integrable (fun z => edp079P6Elastic ε c (p z) (w z)) (rect T L) := by
    unfold edp079P6Elastic; simp_rw [mul_assoc (c/2)]
    exact (hw.integrable_sq.const_mul _).add (ic.const_mul _)
  have is := int_top (bounded_jet (((Z.U.hxx.pow 2).const_mul (ε/2)).add
    (((Z.U.hx.pow 2).const_mul (c/2)).mul (Z.U.hxx.pow 2))))
  have md : MemLp (fun z => moment ε c (p z) (w z) - b z) 2 (rect T L) := by
    change MemLp ((fun z => moment ε c (p z) (w z)) - b) 2 (rect T L)
    apply MemLp.sub _ (edp079P3_memLp_of_continuousOn cb)
    simpa only [moment,mul_assoc,← Pi.add_def] using (hw.const_mul ε).add (M.nonlinear.secondFlux.memLimit.const_mul c)
  have ia : Integrable (fun z => stress c (p z) (w z) - a z) (rect T L) := by
    have iw' : Integrable (fun z => stress c (p z) (w z)) (rect T L) := by
      unfold stress; simp_rw [mul_assoc c]; exact (memLp_one_iff_integrable.1 M.nonlinear.firstFlux.memLimit).const_mul c
    exact iw'.sub (int_top (bounded_jet ca))
  refine ⟨(dv.integrable_sq.const_mul _).add ((iw.sub is).sub
    ((pair_two (edp079P3_memLp_of_continuousOn ca) dp).add (pair_two (edp079P3_memLp_of_continuousOn cb) dw))),
    (dq.integrable_sq.const_mul _).add (dv.integrable_sq.const_mul _), ?_⟩
  unfold edp079P6ComparisonWork
  simp_rw [mul_assoc κ]
  exact ((pair_two (M.nonlinear.potential.memLimit.sub (edp079P3_memLp_of_continuousOn
    (hf.comp_continuousOn Z.U.hc))) dv).sub ((pair_two dp dv).const_mul κ)).add
    ((((int_top_right ia (bounded_jet Z.V.hx)).add (pair_two md (edp079P3_memLp_of_continuousOn Z.V.hxx))).sub
      (pair_two (edp079P3_memLp_of_continuousOn cda) dp)).sub (pair_two (edp079P3_memLp_of_continuousOn cdb) dw))

local notation "Rt" => fun t => ∫ x, R (t,x) ∂space L
local notation "Dt" => fun t => ∫ x, D (t,x) ∂space L
local notation "Wt" => fun t => ∫ x, W (t,x) ∂space L

variable (gap : 0 < ε - 6 * |c| * L * B)
  (refB : ∀ t ∈ Set.Icc (0 : ℝ) T, (∫ x, (Z.U.slice t).phixx x ^ 2 ∂space L) ≤ B)

private theorem curvature_slices (M : EDP079P4ModalLimit F traj hL ρ ν γ ε κ c force u₀ u₁ j u p w v q)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField F traj n (t,x)^2) ≤ B) :
    ∀ᵐ t ∂space T, (∫ x, w (t,x)^2 ∂space L) ≤ B := by
  have hm n := edp079P3CurvatureField_memLp hL.le F traj T (j n)
  exact (EDP079P4WeakLimit.of_strong hm M.curvature).slice_square_bound hm (B := B) (fun n =>
    (ae_restrict_mem (μ := volume) measurableSet_Icc).mono fun t ht => by
      simpa only [intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc] using hB (j n) t ht)

include M hB refB hρ gap in
private theorem relative_nonneg : 0 ≤ᵐ[space T] Rt := by
  have co := M.relative_energy_coercive_ae hB («r» := r) («S» := s) («V» := V)
    ((ae_restrict_mem (μ := volume) measurableSet_Icc).mono fun t ht =>
      ⟨edp079P4_interval_memLp (space_slice Z.U.hxx ht) 2, edp079P4_interval_memLp (space_slice Z.V.hc ht) 2,
        (path_primitives hL.le Z.U t).2, refB t ht⟩)
  exact co.mono fun t ht => (add_nonneg (mul_nonneg (half_pos hρ).le (integral_nonneg fun _ => sq_nonneg _))
    (mul_nonneg (half_pos gap).le (integral_nonneg fun _ => sq_nonneg _))).trans ht

variable (lip : ∀ rad : ℝ, 0 ≤ rad → ∃ k : ℝ, 0 ≤ k ∧ ∀ x ∈ Set.Icc (-rad) rad,
  ∀ y ∈ Set.Icc (-rad) rad, |force x - force y| ≤ k * |x-y|)

theorem P6.comparison_parameters (Z : EDP079P6Reference T L ρ ν γ ε κ c force) (B : ℝ)
    (lip : ∀ rad : ℝ, 0 ≤ rad → ∃ k : ℝ, 0 ≤ k ∧ ∀ x ∈ Set.Icc (-rad) rad,
      ∀ y ∈ Set.Icc (-rad) rad, |force x - force y| ≤ k * |x-y|) :
    ∃ C N Jm k rad' : ℝ, C = (k+|κ|)/ρ + (k*L^4 + |κ| * L^2 + 6 * |c| * Jm*N*(L^2+1))/(ε-6 * |c| * L*B) ∧
      √(L*B) ≤ N ∧ 0 ≤ Jm ∧ 0 ≤ k ∧ √(L*(L^2*B)) ≤ rad' ∧
      (∀ z ∈ cyl T L, |dx Z.U z| ≤ N ∧ |dxx Z.U z| ≤ N ∧ |dx Z.V z| ≤ Jm ∧ |dxx Z.V z| ≤ Jm ∧ |val Z.U z| ≤ rad') ∧
      ∀ x ∈ Set.Icc (-rad') rad', ∀ y ∈ Set.Icc (-rad') rad', |force x - force y| ≤ k * |x-y| := by
  let bound {f : ℝ × ℝ → ℝ} (hc : ContinuousOn f (cyl T L)) :=
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  obtain ⟨a₁,ha₁⟩ := bound Z.U.hx
  obtain ⟨a₂,ha₂⟩ := bound Z.U.hxx
  obtain ⟨b₁,hb₁⟩ := bound Z.V.hx
  obtain ⟨b₂,hb₂⟩ := bound Z.V.hxx
  obtain ⟨rad,hrad⟩ := bound Z.U.hc
  let N := max (√(L*B)) (max a₁ a₂)
  let Jm := max 0 (max b₁ b₂)
  let rad' := max (√(L*(L^2*B))) rad
  obtain ⟨k,hk,hf'⟩ := lip rad' ((Real.sqrt_nonneg _).trans (le_max_left ..))
  refine ⟨_,N,Jm,k,rad',rfl,le_max_left ..,le_max_left ..,hk,le_max_left ..,fun z hz => ?_,hf'⟩
  exact ⟨(ha₁ z hz).trans ((le_max_left ..).trans (le_max_right ..)), (ha₂ z hz).trans ((le_max_right ..).trans (le_max_right ..)),
    (hb₁ z hz).trans ((le_max_left ..).trans (le_max_right ..)), (hb₂ z hz).trans ((le_max_right ..).trans (le_max_right ..)),
    (hrad z hz).trans (le_max_right ..)⟩

/-- A fixed comparison rate for *all* prepared Galerkin limits in the
same curvature ball. No weak fields or weak initial data are arguments. -/
noncomputable def edp079P6UniformRate (Z : EDP079P6Reference T L ρ ν γ ε κ c force) (B : ℝ)
    (lip : ∀ rad : ℝ, 0 ≤ rad → ∃ k : ℝ, 0 ≤ k ∧ ∀ x ∈ Set.Icc (-rad) rad,
      ∀ y ∈ Set.Icc (-rad) rad, |force x - force y| ≤ k * |x-y|) : ℝ :=
  Classical.choose (comparison_parameters Z B lip)

include M hρ hf hB gap refB lip in
private theorem absorb_slices : 0 ≤ edp079P6UniformRate Z B lip ∧
    ∀ᵐ t ∂space T, Wt t ≤ edp079P6UniformRate Z B lip * Rt t := by
  obtain ⟨N,Jm,k,rad',eqC,hN,jpos,hk,hrad,strong,hf'⟩ := Classical.choose_spec (comparison_parameters Z B lip)
  change edp079P6UniformRate Z B lip = _ at eqC
  rw [eqC]
  have npos := (Real.sqrt_nonneg _).trans hN
  refine ⟨by positivity, ?_⟩
  have hu := EDP079P4StrongLimit.of_Lp M.displacement
    (fun n => (edp079P3DisplacementField_memLp F traj T (j n)).coeFn_toLp) EventuallyEq.rfl
  have hp := EDP079P4StrongLimit.of_Lp M.slope
    (fun n => (edp079P3SlopeField_memLp F traj T (j n)).coeFn_toLp) EventuallyEq.rfl
  have bds n := box_ae.mono fun z hz => weak_bounds hL hB (j n) hz.1 hz.2
  have ub := bounded_limit hu (fun n => (bds n).mono fun _ hz => hz.1)
  have pb := bounded_limit hp (fun n => (bds n).mono fun _ hz => hz.2)
  have joint := (Measure.ae_ae_of_ae_prod (μ := space T) (ν := space L) (ub.and pb))
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc, joint, memLp_slices (Lp.memLp p),
    memLp_slices (Lp.memLp w), memLp_slices (Lp.memLp v), memLp_slices (Lp.memLp u), M.clamped_primitives,
    curvature_slices M hB, (comparison_integrable M Z hf).2.2.prod_right_ae] with t ht bounds mp mw mv mu pr wb integ
  have refp := path_primitives hL.le Z.U t
  have num : ∀ᵐ x ∂space L, |p (t,x)| ≤ N ∧ |r (t,x)| ≤ N ∧ |s (t,x)| ≤ N ∧ |Q (t,x)| ≤ Jm ∧ |S (t,x)| ≤ Jm ∧
      |force (u (t,x)) - force (val Z.U (t,x))| ≤ k * |u (t,x) - val Z.U (t,x)| := by
    filter_upwards [bounds,ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx hxL
    obtain ⟨hr,hs,hq,hS,hu'⟩ := strong (t,x) ⟨ht,hxL⟩
    exact ⟨hx.2.trans hN, hr,hs,hq,hS,hf' _ (abs_le.mp (hx.1.trans hrad)) _ (abs_le.mp hu')⟩
  exact edp079P6_absorb_work hL.le hρ gap hk npos jpos mp (edp079P4_interval_memLp (space_slice Z.U.hx ht) 2)
    mw (edp079P4_interval_memLp (space_slice Z.U.hxx ht) 2) mv (edp079P4_interval_memLp (space_slice Z.V.hc ht) 2)
    mu (edp079P4_interval_memLp (space_slice Z.U.hc ht) 2) pr.1 refp.1 pr.2 refp.2 wb (refB _ ht) num integ

include M I hT hρ hν hγ hP hf hsys hB hK density gap refB lip in
/-- P6.4. The constant works simultaneously for every weight, and the
full relative dissipation is retained on the left. -/
theorem edp079P6_relative_balance :
    let C := edp079P6UniformRate Z B lip
    0 ≤ C ∧ ∀ ψ : ℝ → ℝ, Continuous ψ → (∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ ψ t) →
      (∫ t, ψ t * Rt t ∂space T) + (∫ t, (∫ y in t..T, ψ y) * Dt t ∂space T) ≤
      (∫ y in (0 : ℝ)..T, ψ y) * R₀ + C * ∫ t, (∫ y in t..T, ψ y) * Rt t ∂space T := by
  let C := edp079P6UniformRate Z B lip
  obtain ⟨hC,hwork⟩ := absorb_slices M hρ hf hB Z gap refB lip
  change ∀ᵐ t ∂space T, Wt t ≤ C * Rt t at hwork
  refine ⟨hC,fun ψ hc hpos => ?_⟩
  let η := edp079P5EnergyTestOfWeight ψ hc hpos
  have raw := edp079P6_relative_balance_work M I hT hρ hν hγ hP hf hsys hB hK Z density η
  have ie := edp079P4_interval_memLp η.hc ⊤
  have im := comparison_integrable M Z hf
  have te := bounded_jet (time_lift (L := L) η.hc)
  have it := bounded_jet (time_lift (T := T) (L := L) hc.continuousOn)
  have ir := int_top_left it im.1
  have id' := int_top_left te im.2.1
  have iw := int_top_left te im.2.2
  have hrw : (∫ z, ψ z.1 * R z + η.eta z.1 * (D z - W z) ∂rect T L) ≤ η.eta 0 * R₀ := by
    simpa only [η,edp079P5EnergyTestOfWeight,neg_neg] using raw
  simp_rw [mul_sub] at hrw
  rw [integral_add (g := fun z => η.eta z.1 * D z - η.eta z.1 * W z) ir (id'.sub iw),
    integral_sub id' iw,edp079P4_time_weight_pair hc.continuousOn im.1,
    edp079P4_time_weight_pair η.hc im.2.1,edp079P4_time_weight_pair η.hc im.2.2] at hrw
  have est := integral_mono_ae (int_top_left ie im.2.2.integral_prod_left)
    ((int_top_left ie im.1.integral_prod_left).const_mul C)
    (hwork.mp ((ae_restrict_mem (μ := volume) measurableSet_Icc).mono fun t ht hz => by
      have h := mul_le_mul_of_nonneg_left hz (η.nonneg t ht)
      simpa only [mul_left_comm (η.eta t) C] using h))
  rw [integral_const_mul] at est
  change (∫ t, ψ t * Rt t ∂space T) + (∫ t, η.eta t * Dt t ∂space T) ≤
    η.eta 0 * R₀ + C * ∫ t, η.eta t * Rt t ∂space T
  change (∫ t, η.eta t * Wt t ∂space T) ≤ C * ∫ t, η.eta t * Rt t ∂space T at est
  linarith only [hrw,est]

include M I hT hρ hν hγ hP hf hsys hB hK density gap refB lip in
theorem edp079P6_weak_strong_stability :
    ∀ᵐ t ∂space T, Rt t ≤ R₀ * Real.exp (edp079P6UniformRate Z B lip * t) := by
  obtain ⟨hC,h⟩ := edp079P6_relative_balance M I hT hρ hν hγ hP hf hsys hB hK Z density gap refB lip
  refine edp079P6_weighted_gronwall hT hC (comparison_integrable M Z hf).1.integral_prod_left
    (fun ψ hc hpos => (le_add_of_nonneg_right ?_).trans (h ψ hc hpos))
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
  exact mul_nonneg ((edp079P5EnergyTestOfWeight ψ hc hpos).nonneg t ht)
    (integral_nonneg fun _ => add_nonneg (mul_nonneg hν.le (sq_nonneg _)) (mul_nonneg hγ (sq_nonneg _)))

include M I hT hρ hν hγ hP hf hsys hB hK density gap refB lip in
/-- P6.6: weak–strong uniqueness on the physical cylinder, conditional on
existence of the classical reference but not on a relative inequality. -/
theorem edp079P6_weak_strong_uniqueness (initial : R₀ = 0) :
    (⇑u =ᵐ[rect T L] val Z.U) ∧ (⇑v =ᵐ[rect T L] V) ∧ (⇑p =ᵐ[rect T L] r) ∧
      (⇑w =ᵐ[rect T L] s) ∧ (⇑q =ᵐ[rect T L] Q) := by
  obtain ⟨hC,h⟩ := edp079P6_relative_balance M I hT hρ hν hγ hP hf hsys hB hK Z density gap refB lip
  have im := comparison_integrable M Z hf
  obtain ⟨hz,hd⟩ := edp079P6_zero_energy_and_dissipation hT hC im.1.integral_prod_left im.2.1.integral_prod_left
    (relative_nonneg M hρ hB Z gap refB) (.of_forall fun t => integral_nonneg fun _ =>
      add_nonneg (mul_nonneg hν.le (sq_nonneg _)) (mul_nonneg hγ (sq_nonneg _)))
    (fun ψ hc hp => by simpa only [initial,mul_zero,zero_add] using h ψ hc hp)
  apply M.five_fields_of_zero_energy_dissipation Z.U Z.V hρ hν hγ gap hB refB hz
  filter_upwards [hd, memLp_slices (Lp.memLp q),memLp_slices (Lp.memLp v),ae_restrict_mem (μ := volume) measurableSet_Icc]
    with t ht hq hv tim
  have iq := (hq.sub (edp079P4_interval_memLp (space_slice Z.V.hx tim) 2)).integrable_sq
  have iv := (hv.sub (edp079P4_interval_memLp (space_slice Z.V.hc tim) 2)).integrable_sq
  change (∫ x, ν * (q (t,x)-Q (t,x))^2 + γ * (v (t,x)-V (t,x))^2 ∂space L) = 0 at ht
  rw [integral_add (f := fun x => ν * (q (t,x)-Q (t,x))^2) (g := fun x => γ * (v (t,x)-V (t,x))^2)
    (iq.const_mul _) (iv.const_mul _), integral_const_mul, integral_const_mul] at ht
  exact ht

end Balance

end EDP079

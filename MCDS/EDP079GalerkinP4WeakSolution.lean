module

public import MCDS.EDP079GalerkinP4ModalWeak

/-! # The space-time weak equation on regular clamped spatial tests

Density is an assumption on the physical eigenfunctions, not on residuals or
on the Galerkin solutions. We use the curvature norm of a clamped test:
Poincaré controls both lower orders and gives uniform convergence of the slopes.
-/

@[expose] public section

open Filter Topology MeasureTheory
open scoped Real

namespace EDP079

local notation "space" => edp079P4SpaceMeasure
local notation "rect" => edp079P3SpacetimeMeasure

variable {T L : ℝ}

/-- A physical finite sum with both actual derivatives and all four clamped traces. -/
def edp079P4ModalSum (F : EDP079SpectralEigenGalerkinFamily L) {K : ℕ} (d : Fin K → ℝ) :
    EDP079RegularClampedTest L where
  phi x := ∑ i, d i * (edp079P4Mode F i.val).phi x
  phix x := ∑ i, d i * (edp079P4Mode F i.val).phix x
  phixx x := ∑ i, d i * (edp079P4Mode F i.val).phixx x
  phi_continuousOn := continuousOn_finsetSum _ fun i _ => (edp079P4Mode F i.val).phi_continuousOn.const_mul _
  phix_continuousOn := continuousOn_finsetSum _ fun i _ => (edp079P4Mode F i.val).phix_continuousOn.const_mul _
  phixx_continuousOn := continuousOn_finsetSum _ fun i _ => (edp079P4Mode F i.val).phixx_continuousOn.const_mul _
  hasDerivAt_phi x := HasDerivAt.fun_sum fun i _ => ((edp079P4Mode F i.val).hasDerivAt_phi x).const_mul (d i)
  hasDerivAt_phix x := HasDerivAt.fun_sum fun i _ => ((edp079P4Mode F i.val).hasDerivAt_phix x).const_mul (d i)
  phi_zero_left := by simp [EDP079RegularClampedTest.phi_zero_left]
  phi_zero_right := by simp [EDP079RegularClampedTest.phi_zero_right]
  phix_zero_left := by simp [EDP079RegularClampedTest.phix_zero_left]
  phix_zero_right := by simp [EDP079RegularClampedTest.phix_zero_right]

noncomputable def edp079P4TestSqError (L : ℝ) (b d : ℝ → ℝ) :=
  ∫ x in (0 : ℝ)..L, (b x - d x) ^ 2
local notation "sqError" => edp079P4TestSqError

/-- Density in the clamped `H²` norm, written using its equivalent curvature
seminorm. Coefficients may vary with the cutoff; no convergence of tests in
`L∞`, tensor products, boundary pairings or residuals is assumed. -/
def EDP079P4SpatialDensity (F : EDP079SpectralEigenGalerkinFamily L) : Prop :=
  ∀ φ : EDP079RegularClampedTest L, ∃ d : (K : ℕ) → Fin K → ℝ,
    Tendsto (fun K => sqError L (edp079P4ModalSum F (d K)).phixx φ.phixx) atTop (𝓝 0)

private theorem h1_step (hL : 0 ≤ L) {f g : ℕ → ℝ → ℝ} {a b : ℝ → ℝ}
    (hc : ∀ n, ContinuousOn (f n - a) (Set.Icc 0 L))
    (hd : ∀ n, ContinuousOn (g n - b) (Set.Icc 0 L))
    (hder : ∀ n x, HasDerivAt (f n - a) (g n x - b x) x)
    (hz : ∀ n, (f n - a) 0 = 0)
    (hg : Tendsto (fun n => sqError L (g n) b) atTop (𝓝 0)) :
    Tendsto (fun n => sqError L (f n) a) atTop (𝓝 0) ∧ TendstoUniformlyOn f a atTop (Set.Icc 0 L) := by
  refine ⟨squeeze_zero (fun n => intervalIntegral.integral_nonneg hL (fun _ _ => sq_nonneg _))
    (fun n => edp079_poincare_1d hL (hc n) (hd n) (fun x _ => hder n x) (hz n))
    (by simpa only [edp079P4TestSqError, Pi.sub_apply, mul_zero] using hg.const_mul (L ^ 2)), ?_⟩
  have hr : Tendsto (fun n => √(L * sqError L (g n) b)) atTop (𝓝 0) := by
    simpa only [mul_zero, Real.sqrt_zero] using (hg.const_mul L).sqrt
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  filter_upwards [hr.eventually_lt_const hε] with n hn
  intro x hx
  rw [dist_comm, Real.dist_eq]
  exact (edp079_clamped_poincare_pointwise_L2 _ _ _ hL (hc n) (hd n) (fun y _ => hder n y)
    le_rfl (hz n) x hx).trans_lt hn

/-- Curvature convergence of regular clamped approximants implies both lower
`L²` limits and both uniform limits, including uniform convergence of slopes. -/
theorem edp079P4_clamped_test_convergence (hL : 0 ≤ L) {ψ : ℕ → EDP079RegularClampedTest L}
    {φ : EDP079RegularClampedTest L} (h : Tendsto (fun n => sqError L (ψ n).phixx φ.phixx) atTop (𝓝 0)) :
    (Tendsto (fun n => sqError L (ψ n).phi φ.phi) atTop (𝓝 0) ∧
      TendstoUniformlyOn (fun n => (ψ n).phi) φ.phi atTop (Set.Icc 0 L)) ∧
    (Tendsto (fun n => sqError L (ψ n).phix φ.phix) atTop (𝓝 0) ∧
      TendstoUniformlyOn (fun n => (ψ n).phix) φ.phix atTop (Set.Icc 0 L)) := by
  have lo {b : ℝ → ℝ} (hb : ContinuousOn b (Set.uIcc 0 L)) : ContinuousOn b (Set.Icc 0 L) := by
    rwa [Set.uIcc_of_le hL] at hb
  have hx := h1_step hL (fun n => (lo (ψ n).phix_continuousOn).sub (lo φ.phix_continuousOn))
    (fun n => (lo (ψ n).phixx_continuousOn).sub (lo φ.phixx_continuousOn))
    (fun n x => ((ψ n).hasDerivAt_phix x).sub (φ.hasDerivAt_phix x))
    (fun n => by simp [EDP079RegularClampedTest.phix_zero_left]) h
  exact ⟨h1_step hL (fun n => (lo (ψ n).phi_continuousOn).sub (lo φ.phi_continuousOn))
    (fun n => (lo (ψ n).phix_continuousOn).sub (lo φ.phix_continuousOn))
    (fun n x => ((ψ n).hasDerivAt_phi x).sub (φ.hasDerivAt_phi x))
    (fun n => by simp [EDP079RegularClampedTest.phi_zero_left]) hx.1, hx⟩

private theorem strong_of_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun n => ∫ z, (f n z - g z) ^ 2 ∂μ) atTop (𝓝 0)) :
    EDP079P4StrongLimit μ 2 f g := by
  refine ⟨hf, hg, ?_⟩
  have eqn (n : ℕ) : ENNReal.ofReal (√(∫ z, (f n z - g z) ^ 2 ∂μ)) = eLpNorm (f n - g) 2 μ := by
    change ENNReal.ofReal (√(∫ z, ((f n - g) z) ^ 2 ∂μ)) = _
    rw [← edp079_memLp_norm_sq_integral ((hf n).sub hg), Real.sqrt_sq (norm_nonneg _),
      Lp.norm_toLp, ENNReal.ofReal_toReal ((hf n).sub hg).eLpNorm_ne_top]
  simpa only [eqn, Real.sqrt_zero, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h.sqrt

private theorem space_strong (hL : 0 ≤ L) {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ n, ContinuousOn (f n) (Set.Icc 0 L)) (hg : ContinuousOn g (Set.Icc 0 L))
    (h : Tendsto (fun n => sqError L (f n) g) atTop (𝓝 0)) :
    EDP079P4StrongLimit (space L) 2 f g :=
  strong_of_sq (fun n => edp079P4_interval_memLp (hf n) 2) (edp079P4_interval_memLp hg 2)
    (by simpa only [edp079P4TestSqError, intervalIntegral.integral_of_le hL, ← integral_Icc_eq_integral_Ioc] using h)

/-- Square-error convergence of continuous spatial fields gives strong `L²` convergence. -/
theorem edp079P4_space_strong (hL : 0 ≤ L) {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ n, ContinuousOn (f n) (Set.Icc 0 L)) (hg : ContinuousOn g (Set.Icc 0 L))
    (h : Tendsto (fun n => sqError L (f n) g) atTop (𝓝 0)) :
    EDP079P4StrongLimit (space L) 2 f g :=
  space_strong hL hf hg h

private theorem tensor_strong (hL : 0 ≤ L) {e g : ℝ → ℝ} {f : ℕ → ℝ → ℝ}
    (he : ContinuousOn e (Set.Icc 0 T)) (hf : ∀ n, ContinuousOn (f n) (Set.Icc 0 L))
    (hg : ContinuousOn g (Set.Icc 0 L)) (h : Tendsto (fun n => sqError L (f n) g) atTop (𝓝 0)) :
    EDP079P4StrongLimit (rect T L) 2 (fun n z => e z.1 * f n z.2) (fun z => e z.1 * g z.2) := by
  apply strong_of_sq (fun n => edp079P4_tensor_memLp he (hf n) 2) (edp079P4_tensor_memLp he hg 2)
  have eqn (n : ℕ) := integral_prod_mul (μ := space T) (ν := space L) (fun t => e t ^ 2)
    (fun x => (f n x - g x) ^ 2)
  simp only [← mul_sub, mul_pow]
  change Tendsto (fun n => ∫ z, e z.1 ^ 2 * (f n z.2 - g z.2) ^ 2 ∂(space T).prod (space L)) _ _
  simp_rw [eqn]
  simpa only [edp079P4TestSqError, intervalIntegral.integral_of_le hL, ← integral_Icc_eq_integral_Ioc, mul_zero] using
    h.const_mul (∫ t, e t ^ 2 ∂space T)

private theorem tensor_uniform {e g : ℝ → ℝ} {f : ℕ → ℝ → ℝ}
    (he : ContinuousOn e (Set.Icc 0 T)) (hf : ∀ n, ContinuousOn (f n) (Set.Icc 0 L))
    (hg : ContinuousOn g (Set.Icc 0 L)) (h : TendstoUniformlyOn f g atTop (Set.Icc 0 L)) :
    EDP079P4StrongLimit (rect T L) ⊤ (fun n z => e z.1 * f n z.2) (fun z => e z.1 * g z.2) := by
  refine ⟨fun n => edp079P4_tensor_memLp he (hf n) ⊤, edp079P4_tensor_memLp he hg ⊤, ?_⟩
  have hrect : ∀ᵐ z ∂rect T L, z ∈ Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) L := by
    rw [edp079P3SpacetimeMeasure, Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn he
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  obtain ⟨r, _, hr, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have hr' : 0 < r := ENNReal.ofReal_pos.1 hr
  have hpos : 0 < |C| + 1 := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h _ (div_pos hr' hpos)] with n hn
  refine le_trans ?_ hrε.le
  rw [eLpNorm_exponent_top ((edp079P4_tensor_memLp he (hf n) ⊤).sub (edp079P4_tensor_memLp he hg ⊤)).aestronglyMeasurable]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [hrect] with z hz
  simp only [Pi.sub_apply, ← mul_sub, norm_mul, Real.norm_eq_abs]
  have hh := hn z.2 hz.2
  rw [dist_comm, Real.dist_eq, lt_div_iff₀ hpos] at hh
  calc
    _ ≤ (|C| + 1) * |f n z.2 - g z.2| := mul_le_mul_of_nonneg_right
      ((hC z.1 hz.1).trans ((le_abs_self C).trans (by linarith))) (abs_nonneg _)
    _ ≤ r := by linarith only [hh]

/-- Subtracting the initial momentum from the eight-term integral gives the
space-time residual that actually vanishes for tests free at `t = 0`. -/
noncomputable def edp079P4WeakResidual (T L ρ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (u p w v q : ℝ × ℝ → ℝ) (u₁ : ℝ → ℝ) (η : EDP079P4TimeTest T) (φ : EDP079RegularClampedTest L) :=
  edp079P4ModalResidual T L ρ ν γ ε κ c Vprime u p w v q η φ -
    ρ * (∫ x, u₁ x * φ.phi x ∂space L) * η.eta 0

private theorem pair_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ}
    (d : Fin K → ℝ) (f e : Ω → ℝ) (b : Fin K → Ω → ℝ)
    (hi : ∀ i, Integrable (fun z => f z * (e z * b i z)) μ) :
    (∫ z, f z * (e z * ∑ i, d i * b i z) ∂μ) =
      ∑ i, d i * ∫ z, f z * (e z * b i z) ∂μ := by
  simp_rw [Finset.mul_sum, mul_left_comm (e _) (d _), mul_left_comm (f _) (d _)]
  rw [integral_finsetSum _ (fun i _ => (hi i).const_mul (d i))]
  simp only [integral_const_mul]

private theorem tensor_sum {K : ℕ} (d : Fin K → ℝ) {f : ℝ × ℝ → ℝ}
    (hf : Integrable f (rect T L)) {e : ℝ → ℝ} (he : ContinuousOn e (Set.Icc 0 T))
    (b : Fin K → ℝ → ℝ) (hb : ∀ i, ContinuousOn (b i) (Set.Icc 0 L)) :
    (∫ z, f z * (e z.1 * ∑ i, d i * b i z.2) ∂rect T L) =
      ∑ i, d i * ∫ z, f z * (e z.1 * b i z.2) ∂rect T L :=
  pair_sum d f _ _ fun i => (memLp_one_iff_integrable.2 hf).integrable_mul (edp079P4_tensor_memLp he (hb i) ⊤)

private theorem pair_tendsto {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r l : ENNReal} [Fact (1 ≤ r)] [Fact (1 ≤ l)] [ENNReal.HolderConjugate r l]
    {f : ℕ → Ω → ℝ} {g b : Ω → ℝ} (h : EDP079P4StrongLimit μ r f g) (hb : MemLp b l μ) :
    Tendsto (fun n => ∫ z, b z * f n z ∂μ) atTop (𝓝 (∫ z, b z * g z ∂μ)) := by
  simpa only [mul_comm (b _) _] using h.tested hb

/-- Both boundary pairings are continuous for curvature convergence of the
spatial tests. Neither datum needs a pointwise trace in `x`. -/
theorem edp079P4_initial_pairings_tendsto (hL : 0 ≤ L) (u₀ u₁ : Lp ℝ 2 (space L))
    {ψ : ℕ → EDP079RegularClampedTest L} {φ : EDP079RegularClampedTest L}
    (h : Tendsto (fun n => sqError L (ψ n).phixx φ.phixx) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, u₀ x * (ψ n).phi x ∂space L) atTop (𝓝 (∫ x, u₀ x * φ.phi x ∂space L)) ∧
    Tendsto (fun n => ∫ x, u₁ x * (ψ n).phi x ∂space L) atTop (𝓝 (∫ x, u₁ x * φ.phi x ∂space L)) := by
  have hu := space_strong hL (fun n => by simpa only [Set.uIcc_of_le hL] using (ψ n).phi_continuousOn)
    (by simpa only [Set.uIcc_of_le hL] using φ.phi_continuousOn) (edp079P4_clamped_test_convergence hL h).1.1
  exact ⟨pair_tendsto hu (Lp.memLp u₀), pair_tendsto hu (Lp.memLp u₁)⟩

section Limit

variable {F : EDP079SpectralEigenGalerkinFamily L} {a : ∀ n, EDP079GalerkinTrajectory n}
  {hL : 0 < L} {ρ ν γ ε κ c : ℝ} {Vprime : ℝ → ℝ} {u₀ u₁ : Lp ℝ 2 (space L)}
  {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (rect T L)}
  (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)

local notation "R" => edp079P4WeakResidual T L ρ ν γ ε κ c Vprime u p w v q u₁
include M

/-- Fixed finite combinations satisfy the full equation, including the initial term. -/
theorem edp079P4_finite_weak_residual {K : ℕ} (d : Fin K → ℝ) (η : EDP079P4TimeTest T) :
    R η (edp079P4ModalSum F d) = 0 := by
  have : IsFiniteMeasure (rect T L) := by unfold edp079P3SpacetimeMeasure; infer_instance
  let φ (i : Fin K) := edp079P4Mode F i.val
  have lo {b : ℝ → ℝ} (hb : ContinuousOn b (Set.uIcc 0 L)) : ContinuousOn b (Set.Icc 0 L) := by
    rwa [Set.uIcc_of_le hL.le] at hb
  have A (b : ℝ × ℝ → ℝ) (hb : Integrable b (rect T L)) (e : ℝ → ℝ) (he : ContinuousOn e (Set.Icc 0 T)) :=
    tensor_sum d hb he (fun i => (φ i).phi) (fun i => lo (φ i).phi_continuousOn)
  have X (b : ℝ × ℝ → ℝ) (hb : Integrable b (rect T L)) :=
    tensor_sum d hb η.hc (fun i => (φ i).phix) (fun i => lo (φ i).phix_continuousOn)
  have XX (b : ℝ × ℝ → ℝ) (hb : Integrable b (rect T L)) :=
    tensor_sum d hb η.hc (fun i => (φ i).phixx) (fun i => lo (φ i).phixx_continuousOn)
  have bd := pair_sum (μ := space L) d u₁ (fun _ => 1) (fun i => (φ i).phi)
    (fun i => by
      simp only [one_mul]
      exact (Lp.memLp u₁).integrable_mul (edp079P4_interval_memLp (lo (φ i).phi_continuousOn) 2))
  simp only [one_mul] at bd
  have hi {b : ℝ × ℝ → ℝ} (hb : MemLp b 2 (rect T L)) := hb.integrable (by norm_num)
  have hsum : (∑ i, d i * R η (φ i)) = 0 := by
    simp only [edp079P4WeakResidual, φ, M.balance, sub_self, mul_zero, Finset.sum_const_zero]
  rw [← hsum]
  unfold edp079P4WeakResidual edp079P4ModalResidual edp079P4NonlinearResidual
  dsimp only [edp079P4ModalSum]
  rw [A _ (hi (Lp.memLp v)) _ η.hdc, X _ (hi (Lp.memLp q)), A _ (hi (Lp.memLp v)) _ η.hc,
    XX _ (hi (Lp.memLp w)), A _ (hi (Lp.memLp p)) _ η.hc, X _ (memLp_one_iff_integrable.1 M.nonlinear.firstFlux.memLimit),
    XX _ (hi M.nonlinear.secondFlux.memLimit), A _ (hi M.nonlinear.potential.memLimit) _ η.hc, bd]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Continuity of the entire residual in the clamped test norm. The `L¹`
first flux uses the `L∞` tensor limit; bending and the second flux only use `L²`. -/
theorem edp079P4_weak_residual_tendsto (η : EDP079P4TimeTest T)
    {ψ : ℕ → EDP079RegularClampedTest L} {φ : EDP079RegularClampedTest L}
    (h : Tendsto (fun n => sqError L (ψ n).phixx φ.phixx) atTop (𝓝 0)) :
    Tendsto (fun n => R η (ψ n)) atTop (𝓝 (R η φ)) := by
  obtain ⟨⟨h0, _⟩, hx, hsup⟩ := edp079P4_clamped_test_convergence hL.le h
  have lo {b : ℝ → ℝ} (hb : ContinuousOn b (Set.uIcc 0 L)) : ContinuousOn b (Set.Icc 0 L) := by
    rwa [Set.uIcc_of_le hL.le] at hb
  have A {e : ℝ → ℝ} (he : ContinuousOn e (Set.Icc 0 T)) :=
    tensor_strong hL.le he (fun n => lo (ψ n).phi_continuousOn) (lo φ.phi_continuousOn) h0
  have X := tensor_strong hL.le η.hc (fun n => lo (ψ n).phix_continuousOn) (lo φ.phix_continuousOn) hx
  have Xsup := tensor_uniform η.hc (fun n => lo (ψ n).phix_continuousOn) (lo φ.phix_continuousOn) hsup
  have XX := tensor_strong hL.le η.hc (fun n => lo (ψ n).phixx_continuousOn) (lo φ.phixx_continuousOn) h
  have hnon := (((pair_tendsto Xsup M.nonlinear.firstFlux.memLimit).const_mul c).add
    ((pair_tendsto XX M.nonlinear.secondFlux.memLimit).const_mul c)).sub
      (pair_tendsto (A η.hc) M.nonlinear.potential.memLimit)
  have hbd := (edp079P4_initial_pairings_tendsto hL.le u₀ u₁ h).2
  exact (((((((pair_tendsto (A η.hdc) (Lp.memLp v)).const_mul (-ρ)).add
    ((pair_tendsto X (Lp.memLp q)).const_mul ν)).add ((pair_tendsto (A η.hc) (Lp.memLp v)).const_mul γ)).add
    ((pair_tendsto XX (Lp.memLp w)).const_mul ε)).add ((pair_tendsto (A η.hc) (Lp.memLp p)).const_mul κ)).add hnon).sub
    ((hbd.const_mul ρ).mul_const (η.eta 0))

end Limit

/-- Weak solution on separated tests `η(t) φ(x)` for every regular clamped
spatial test. The definition has no reference to indices, modes or a density witness. -/
structure EDP079P4WeakSolution (T L ρ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ) (u₀ u₁ : Lp ℝ 2 (space L))
    (u p w v q : Lp ℝ 2 (rect T L)) : Prop where
  spatial : EDP079P3WeakSpatialIdentification T L u p w
  timeTrace : EDP079P4TimeDerivativeWithTrace T L u v u₀
  slopeTime : EDP079P4TimeDerivative T L p q
  velocitySpace : EDP079P3WeakSpatialDerivative T L v q
  firstFlux : MemLp (fun z => p z * w z ^ 2) 1 (rect T L)
  secondFlux : MemLp (fun z => p z ^ 2 * w z) 2 (rect T L)
  potential : MemLp (fun z => Vprime (u z)) 2 (rect T L)
  residual : ∀ (η : EDP079P4TimeTest T) (φ : EDP079RegularClampedTest L),
    edp079P4WeakResidual T L ρ ν γ ε κ c Vprime u p w v q u₁ η φ = 0

/-- Density is the only additional premise on a modal limit. -/
theorem edp079_limit_is_weak_solution {F : EDP079SpectralEigenGalerkinFamily L}
    {a : ∀ n, EDP079GalerkinTrajectory n} {hL : 0 < L} {ρ ν γ ε κ c : ℝ} {Vprime : ℝ → ℝ}
    {u₀ u₁ : Lp ℝ 2 (space L)} {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (rect T L)}
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (hd : EDP079P4SpatialDensity F) : EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime u₀ u₁ u p w v q := by
  refine ⟨M.spatial, M.timeTrace, M.slopeTime, M.velocitySpace, M.nonlinear.firstFlux.memLimit,
    M.nonlinear.secondFlux.memLimit, M.nonlinear.potential.memLimit, fun η φ => ?_⟩
  obtain ⟨d, h⟩ := hd φ
  exact tendsto_nhds_unique_of_eventuallyEq (edp079P4_weak_residual_tendsto M η h) tendsto_const_nhds
    (.of_forall fun K => edp079P4_finite_weak_residual M (d K) η)

/-- The boundary term really fixes the initial velocity moment for every
regular clamped spatial test, not just for modes. -/
theorem EDP079P4WeakSolution.velocityTrace {ρ ν γ ε κ c : ℝ} {Vprime : ℝ → ℝ}
    {u₀ u₁ : Lp ℝ 2 (space L)} {u p w v q : Lp ℝ 2 (rect T L)}
    (H : EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime u₀ u₁ u p w v q)
    (hT : 0 ≤ T) (hL : 0 ≤ L) (hρ : 0 < ρ) (φ : EDP079RegularClampedTest L) :
    ∃ m : ℝ → ℝ, AbsolutelyContinuousOnInterval m 0 T ∧ m 0 = (∫ x, u₁ x * φ.phi x ∂space L) ∧
      ∀ᵐ t ∂space T, (∫ x, v (t,x) * φ.phi x ∂space L) = m t := by
  obtain ⟨m, hm, hzero, hrepr, _⟩ :=
    edp079P4_modal_velocity_trace hT hL hρ φ H.firstFlux H.secondFlux H.potential
      (fun η => sub_eq_zero.1 (H.residual η φ))
  exact ⟨m, hm, hzero, hrepr⟩

/-- The velocity moment has a continuous representative whose values at
every time, including the terminal time, are fixed by the modal force. -/
theorem EDP079P4WeakSolution.velocityTrace_balance {ρ ν γ ε κ c : ℝ} {Vprime : ℝ → ℝ}
    {u₀ u₁ : Lp ℝ 2 (space L)} {u p w v q : Lp ℝ 2 (rect T L)}
    (H : EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime u₀ u₁ u p w v q)
    (hT : 0 ≤ T) (hL : 0 ≤ L) (hρ : 0 < ρ) (φ : EDP079RegularClampedTest L) :
    Integrable (edp079P4ModalForce ν γ ε κ c Vprime u p w v q φ) (space T) ∧
    ∃ m : ℝ → ℝ, AbsolutelyContinuousOnInterval m 0 T ∧
      (∀ᵐ t ∂space T, (∫ x, v (t,x) * φ.phi x ∂space L) = m t) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        m t = (∫ x, u₁ x * φ.phi x ∂space L) -
          ρ⁻¹ * ∫ r in (0 : ℝ)..t, edp079P4ModalForce ν γ ε κ c Vprime u p w v q φ r := by
  obtain ⟨hF, m, hm, hzero, hrepr, hder, _⟩ :=
    edp079P4_modal_velocity_rate hT hL hρ φ H.firstFlux H.secondFlux H.potential
      (fun η => sub_eq_zero.1 (H.residual η φ))
  refine ⟨hF, m, hm, hrepr, ?_⟩
  intro t ht
  have hmt := hm.mono (Set.uIcc_subset_uIcc_left (by simpa [Set.uIcc_of_le hT] using ht))
  have hder' := (ae_restrict_iff' measurableSet_Icc).1 hder
  have hFTC := hmt.integral_deriv_eq_sub
  have hcalc : (∫ r in (0 : ℝ)..t, deriv m r) =
      ∫ r in (0 : ℝ)..t, -(ρ⁻¹ * edp079P4ModalForce ν γ ε κ c Vprime u p w v q φ r) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hder'] with r hr hrmem
    apply (hr ?_).deriv
    have hr' : r ∈ Set.Icc (0 : ℝ) t := by
      simpa only [Set.uIcc_of_le ht.1] using Set.uIoc_subset_uIcc hrmem
    exact ⟨hr'.1, hr'.2.trans ht.2⟩
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hcalc
  rw [hcalc, hzero] at hFTC
  linarith

#print axioms EDP079P4WeakSolution.velocityTrace_balance

/-- Physical existence with the same five converging fields as in the
modal theorem; the density premise is independent of the initial data. -/
theorem edp079_weak_solution_of_virial_smallness_on_interval
    (F : EDP079SpectralEigenGalerkinFamily L) (a : ∀ n, EDP079GalerkinTrajectory n)
    (hL : 0 < L) (hT : 0 ≤ T) {ρ ν γ ε κ c B K : ℝ} (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ)
    {pot Vprime : ℝ → ℝ} (hPot : ∀ y, HasDerivAt pot (-Vprime y) y) (hVp : Continuous Vprime)
    (hsys : ∀ n t, t ∈ Set.Icc (0 : ℝ) T → ∀ k : Fin n,
      edp079GalerkinTrajectoryModeResidual (F.finite n).toGalerkinFamily
        (a n) ρ ν γ ε κ c Vprime t k = 0)
    (ha : ∀ n, Continuous (a n).dAcceleration)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField F a n (t,x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T → (∫ x in (0 : ℝ)..L, edp079P4VelocityField F a n (t,x) ^ 2) ≤ K)
    (hsmall : 4 * |c| * L * B * edp079VirialA2Constant < ε)
    {u₀ u₁ : Lp ℝ 2 (space L)}
    (h₀ : EDP079P4WeakLimit (space L) (fun n x => edp079P3DisplacementField F a n (0,x)) u₀)
    (h₁ : EDP079P4WeakLimit (space L) (fun n x => edp079P4VelocityField F a n (0,x)) u₁)
    (hd : EDP079P4SpatialDensity F) :
    ∃ (s : ℕ → ℕ) (u p w v q : Lp ℝ 2 (rect T L)),
      EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q ∧
      EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime u₀ u₁ u p w v q := by
  obtain ⟨s, u, p, w, v, q, M⟩ :=
    edp079P4_modal_of_virial_smallness_on_interval
      F a hL hT hρ hν hγ hPot hVp hsys ha hB hK hsmall h₀ h₁
  exact ⟨s, u, p, w, v, q, M, edp079_limit_is_weak_solution M hd⟩

/-- Weak-solution extraction under the global Galerkin system. -/
theorem edp079_weak_solution_of_virial_smallness
    (F : EDP079SpectralEigenGalerkinFamily L) (a : ∀ n, EDP079GalerkinTrajectory n)
    (hL : 0 < L) (hT : 0 ≤ T) {ρ ν γ ε κ c B K : ℝ} (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ)
    {pot Vprime : ℝ → ℝ} (hPot : ∀ y, HasDerivAt pot (-Vprime y) y) (hVp : Continuous Vprime)
    (hsys : ∀ n, EDP079GalerkinTrajectorySystem (F.finite n).toGalerkinFamily (a n) ρ ν γ ε κ c Vprime)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField F a n (t,x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T → (∫ x in (0 : ℝ)..L, edp079P4VelocityField F a n (t,x) ^ 2) ≤ K)
    (hsmall : 4 * |c| * L * B * edp079VirialA2Constant < ε)
    {u₀ u₁ : Lp ℝ 2 (space L)}
    (h₀ : EDP079P4WeakLimit (space L) (fun n x => edp079P3DisplacementField F a n (0,x)) u₀)
    (h₁ : EDP079P4WeakLimit (space L) (fun n x => edp079P4VelocityField F a n (0,x)) u₁)
    (hd : EDP079P4SpatialDensity F) :
    ∃ (s : ℕ → ℕ) (u p w v q : Lp ℝ 2 (rect T L)),
      EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q ∧
      EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime u₀ u₁ u p w v q :=
  edp079_weak_solution_of_virial_smallness_on_interval F a hL hT hρ hν hγ hPot hVp
    (fun n t _ => hsys n t)
    (fun n => edp079GalerkinTrajectory_acceleration_continuous_of_system
      (F.finite n).toEDP079IntervalIndependentGalerkinFamily
      hL ρ ν γ ε κ c Vprime hρ.ne' hVp (a n) (hsys n))
    hB hK hsmall h₀ h₁ hd

/-- On the same spatial tests the kinematic equation has the initial
displacement on its boundary, rather than the initial momentum. -/
theorem EDP079P4WeakSolution.kinematic {ρ ν γ ε κ c : ℝ} {Vprime : ℝ → ℝ}
    {u₀ u₁ : Lp ℝ 2 (space L)} {u p w v q : Lp ℝ 2 (rect T L)}
    (H : EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime u₀ u₁ u p w v q)
    (hL : 0 ≤ L) (η : EDP079P4TimeTest T) (φ : EDP079RegularClampedTest L) :
    (∫ z, v z * (η.eta z.1 * φ.phi z.2) ∂rect T L) +
      (∫ z, u z * (η.eta' z.1 * φ.phi z.2) ∂rect T L) =
        -(∫ x, u₀ x * φ.phi x ∂space L) * η.eta 0 := by
  have hc := φ.phi_continuousOn
  rw [Set.uIcc_of_le hL] at hc
  have ht : EDP079P4TimeTestPair T L (fun z => η.eta z.1 * φ.phi z.2)
      (fun z => η.eta' z.1 * φ.phi z.2) :=
    ⟨edp079P4_tensor_memLp η.hc hc 2, edp079P4_tensor_memLp η.hdc hc 2,
      (edp079P4_interval_memLp hc 2).const_mul (η.eta 0), fun x _ => η.hc.mul_const (φ.phi x),
      fun x _ => η.hdc.mul_const (φ.phi x), fun x _ t ht => (η.deriv t ht).mul_const (φ.phi x),
      fun _ _ => by simp [η.zero_T]⟩
  rw [H.timeTrace _ _ ht]
  simp_rw [mul_left_comm (u₀ _) (η.eta 0), integral_const_mul]
  ring

end EDP079

module

public import MCDS.EDP079GalerkinP4ModalBalance
public import MCDS.EDP079GalerkinP4WeakCompactness
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # Time derivatives, initial data and the weak equation on each Galerkin mode

Time traces are specified by boundary terms, not by evaluating an `Lp`
representative at zero. No density of the physical modes is assumed.
-/

@[expose] public section

open Filter Topology MeasureTheory
open scoped InnerProductSpace Real

namespace EDP079

local notation "rect" => edp079P3SpacetimeMeasure
noncomputable abbrev edp079P4SpaceMeasure (L : ℝ) := volume.restrict (Set.Icc (0 : ℝ) L)
local notation "space" => edp079P4SpaceMeasure

/-- Weak `L²` convergence expressed against every `L²` test, on the actual
field representatives. All applications below supply square-integrable fields. -/
def EDP079P4WeakLimit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℕ → Ω → ℝ) (v : Lp ℝ 2 μ) : Prop :=
  ∀ ψ : Ω → ℝ, MemLp ψ 2 μ → Tendsto (fun n => ∫ z, f n z * ψ z ∂μ) atTop
    (𝓝 (∫ z, v z * ψ z ∂μ))

private theorem weakLimit_of_inner {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} (hf : ∀ n, MemLp (f n) 2 μ) {v : Lp ℝ 2 μ}
    (hw : ∀ g : Lp ℝ 2 μ, Tendsto (fun n => ⟪(hf n).toLp _, g⟫_ℝ) atTop (𝓝 ⟪v,g⟫_ℝ)) :
    EDP079P4WeakLimit μ f v := by
  intro ψ hψ
  have pair_eq (b : Lp ℝ 2 μ) : ⟪b, hψ.toLp ψ⟫_ℝ = ∫ z, b z * ψ z ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hψ.coeFn_toLp] with z hz
    rw [Real.inner_apply, hz]
  have h := hw (hψ.toLp ψ)
  simp only [pair_eq] at h
  exact h.congr fun n => integral_congr_ae ((hf n).coeFn_toLp.mul EventuallyEq.rfl)

theorem EDP079P4WeakLimit.of_strong {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} (hf : ∀ n, MemLp (f n) 2 μ) {v : Lp ℝ 2 μ}
    (h : Tendsto (fun n => (hf n).toLp _) atTop (𝓝 v)) : EDP079P4WeakLimit μ f v :=
  weakLimit_of_inner hf fun g => h.inner (𝕜 := ℝ) (tendsto_const_nhds (x := g))

theorem edp079P4_interval_memLp {b : ℝ → ℝ} {L : ℝ} (hb : ContinuousOn b (Set.Icc 0 L))
    (r : ENNReal) : MemLp b r (space L) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hb
  exact MemLp.of_bound (hb.aestronglyMeasurable measurableSet_Icc) C
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx => hC x hx)

theorem edp079P4_tensor_memLp {T L : ℝ} {e b : ℝ → ℝ}
    (he : ContinuousOn e (Set.Icc 0 T)) (hb : ContinuousOn b (Set.Icc 0 L))
    (r : ENNReal) : MemLp (fun z : ℝ × ℝ => e z.1 * b z.2) r (rect T L) := by
  have : IsFiniteMeasure (rect T L) := by unfold edp079P3SpacetimeMeasure; infer_instance
  have hc : ContinuousOn (fun z : ℝ × ℝ => e z.1 * b z.2) (Set.Icc 0 T ×ˢ Set.Icc 0 L) :=
    (he.comp (s := Set.Icc 0 T ×ˢ Set.Icc 0 L) continuous_fst.continuousOn fun _ hz => hz.1).mul
      (hb.comp continuous_snd.continuousOn fun _ hz => hz.2)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine MemLp.of_bound ?_ C ?_
  · rw [edp079P3SpacetimeMeasure, Measure.prod_restrict]
    exact hc.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)
  · rw [edp079P3SpacetimeMeasure, Measure.prod_restrict]
    exact (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono hC

private noncomputable def timeCut (t : ℝ) (ψ : ℝ → ℝ) : ℝ × ℝ → ℝ :=
  (Prod.fst ⁻¹' Set.Icc 0 t).indicator (fun z => ψ z.2)

private theorem timeCut_mem {T L : ℝ} (t : ℝ) {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 (space L)) :
    MemLp (timeCut t ψ) 2 (rect T L) :=
  (hψ.comp_snd (space T)).indicator (measurable_fst measurableSet_Icc).nullMeasurableSet

private theorem timeCut_pair {T L t : ℝ} (ht : t ∈ Set.Icc 0 T) {b : ℝ × ℝ → ℝ} {ψ : ℝ → ℝ}
    (hb : MemLp b 2 (rect T L)) (hψ : MemLp ψ 2 (space L)) :
    (∫ z, b z * timeCut t ψ z ∂rect T L) =
      ∫ s in (0 : ℝ)..t, ∫ x, b (s,x) * ψ x ∂space L := by
  rw [edp079P3SpacetimeMeasure, integral_prod (fun z => b z * timeCut t ψ z) (hb.integrable_mul (timeCut_mem t hψ))]
  change (∫ s, (∫ x, b (s,x) * timeCut t ψ (s,x) ∂space L) ∂space T) = _
  have hi : ∀ s, (∫ x, b (s,x) * timeCut t ψ (s,x) ∂space L) =
      (Set.Icc 0 t).indicator (fun s => ∫ x, b (s,x) * ψ x ∂space L) s := by
    intro s
    by_cases hs : s ∈ Set.Icc 0 t <;> simp [timeCut, Set.indicator, hs]
  simp_rw [hi]
  rw [integral_indicator measurableSet_Icc, edp079P4SpaceMeasure,
    Measure.restrict_restrict_of_subset (Set.Icc_subset_Icc_right ht.2),
    intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]

/-- Weak convergence on the cylinder suffices to pass every time primitive,
including its value zero at `t = 0`, not just almost every time. -/
theorem EDP079P4WeakLimit.timePrimitive {T L : ℝ} {f : ℕ → ℝ × ℝ → ℝ} {v : Lp ℝ 2 (rect T L)}
    (hv : EDP079P4WeakLimit (rect T L) f v) (hf : ∀ n, MemLp (f n) 2 (rect T L))
    {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 (space L)) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Tendsto (fun n => ∫ s in (0 : ℝ)..t, ∫ x, f n (s,x) * ψ x ∂space L) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, ∫ x, v (s,x) * ψ x ∂space L)) := by
  simpa only [timeCut_pair ht (hf _) hψ, timeCut_pair ht (Lp.memLp v) hψ] using hv _ (timeCut_mem t hψ)

/-- A time-differentiable space-time test, vanishing at the terminal time.
The initial test slice is specified independently of its space-time `Lp` class. -/
structure EDP079P4TimeTestPair (T L : ℝ) (ζ ζt : ℝ × ℝ → ℝ) : Prop where
  mem : MemLp ζ 2 (rect T L)
  mem_t : MemLp ζt 2 (rect T L)
  initial : MemLp (fun x => ζ (0, x)) 2 (space L)
  continuous : ∀ x ∈ Set.Icc (0 : ℝ) L, ContinuousOn (fun t => ζ (t, x)) (Set.Icc 0 T)
  continuous_t : ∀ x ∈ Set.Icc (0 : ℝ) L, ContinuousOn (fun t => ζt (t, x)) (Set.Icc 0 T)
  deriv : ∀ x ∈ Set.Icc (0 : ℝ) L, ∀ t ∈ Set.Ioo (0 : ℝ) T,
    HasDerivAt (fun s => ζ (s, x)) (ζt (t, x)) t
  terminal : ∀ x ∈ Set.Icc (0 : ℝ) L, ζ (T, x) = 0

/-- Time differentiation with its prescribed initial trace. -/
def EDP079P4TimeDerivativeWithTrace (T L : ℝ) (u v : Lp ℝ 2 (rect T L))
    (u₀ : Lp ℝ 2 (space L)) : Prop :=
  ∀ ζ ζt, EDP079P4TimeTestPair T L ζ ζt →
    (∫ z, v z * ζ z ∂rect T L) + (∫ z, u z * ζt z ∂rect T L) =
      -(∫ x, u₀ x * ζ (0, x) ∂space L)

/-- Interior distributional derivative, with no assumption on an initial slope. -/
def EDP079P4TimeDerivative (T L : ℝ) (p q : Lp ℝ 2 (rect T L)) : Prop :=
  ∀ ζ ζt, EDP079P4TimeTestPair T L ζ ζt → (∀ x ∈ Set.Icc (0 : ℝ) L, ζ (0, x) = 0) →
    (∫ z, q z * ζ z ∂rect T L) + (∫ z, p z * ζt z ∂rect T L) = 0

theorem edp079P4_time_integration_by_parts {T L : ℝ} (hT : 0 ≤ T)
    {f g ζ ζt : ℝ × ℝ → ℝ} (hf : MemLp f 2 (rect T L)) (hg : MemLp g 2 (rect T L))
    (hd : ∀ t x, HasDerivAt (fun s => f (s,x)) (g (t,x)) t)
    (hc : ∀ x, ContinuousOn (fun t => g (t,x)) (Set.Icc 0 T))
    (hζ : EDP079P4TimeTestPair T L ζ ζt) :
    (∫ z, g z * ζ z ∂rect T L) + (∫ z, f z * ζt z ∂rect T L) =
      -(∫ x, f (0,x) * ζ (0,x) ∂space L) := by
  have h₁ : Integrable (fun z => g z * ζ z) (rect T L) := hg.integrable_mul hζ.mem
  have h₂ : Integrable (fun z => f z * ζt z) (rect T L) := hf.integrable_mul hζ.mem_t
  rw [← integral_add h₁ h₂, ← integral_neg]
  change (∫ z, g z * ζ z + f z * ζt z ∂(space T).prod (space L)) = _
  rw [integral_prod_symm (μ := space T) (ν := space L) (fun z => g z * ζ z + f z * ζt z) (h₁.add h₂)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := L))] with x hx
  have hfc : ContinuousOn (fun t => f (t,x)) (Set.uIcc 0 T) :=
    fun t _ => (hd t x).continuousAt.continuousWithinAt
  have h := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt hfc
    (by simpa only [Set.uIcc_of_le hT] using hζ.continuous x hx)
    (fun t _ => hd t x) (fun t ht => hζ.deriv x hx t (by simpa [hT] using ht))
    (ContinuousOn.intervalIntegrable (by simpa only [Set.uIcc_of_le hT] using hc x))
    (ContinuousOn.intervalIntegrable (by simpa only [Set.uIcc_of_le hT] using hζ.continuous_t x hx))
  simpa only [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc, hζ.terminal x hx,
    mul_zero, zero_sub, edp079P4SpaceMeasure] using h

section Fields

variable {T L : ℝ} (F : EDP079SpectralEigenGalerkinFamily L) (a : ∀ n, EDP079GalerkinTrajectory n)
local notation "U" => edp079P3DisplacementField F a
local notation "P" => edp079P3SlopeField F a

def edp079P4VelocityField (n : ℕ) (z : ℝ × ℝ) : ℝ := edp079GalerkinFieldT (F.finite n).toGalerkinFamily (a n) z.1 z.2
def edp079P4VelocityXField (n : ℕ) (z : ℝ × ℝ) : ℝ := edp079GalerkinFieldXT (F.finite n).toGalerkinFamily (a n) z.1 z.2

local notation "V" => edp079P4VelocityField F a
local notation "Q" => edp079P4VelocityXField F a

private theorem velocity_continuous (n : ℕ) : Continuous (V n) ∧ Continuous (Q n) := by
  have hc (b : Fin n → ℝ → ℝ) (hb : ∀ i, Continuous (b i)) :
      Continuous (fun z : ℝ × ℝ => ∑ i, (a n).dVelocity z.1 i * b i z.2) :=
    continuous_finsetSum _ fun i _ =>
      ((continuous_iff_continuousAt.2 (fun t => ((a n).hasDerivAt_dVelocity t i).continuousAt)).comp
        continuous_fst |>.mul ((hb i).comp continuous_snd))
  exact ⟨hc _ (fun i => continuous_iff_continuousAt.2 fun x => (((F.finite n).mode i).hasDerivAt_phi x).continuousAt),
    hc _ (fun i => continuous_iff_continuousAt.2 fun x => (((F.finite n).mode i).hasDerivAt_phix x).continuousAt)⟩

theorem edp079P4_velocity_mem (T : ℝ) (n : ℕ) : MemLp (V n) 2 (rect T L) :=
  edp079P3_memLp_of_continuousOn (velocity_continuous F a n).1.continuousOn
theorem edp079P4_velocityX_mem (T : ℝ) (n : ℕ) : MemLp (Q n) 2 (rect T L) :=
  edp079P3_memLp_of_continuousOn (velocity_continuous F a n).2.continuousOn

private theorem norm_sq_cylinder {b : ℝ × ℝ → ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hb : MemLp b 2 (rect T L)) :
    ‖hb.toLp b‖ ^ 2 = ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, b (t,x) ^ 2 := by
  rw [edp079_memLp_norm_sq_integral, edp079P3SpacetimeMeasure, integral_prod _ hb.integrable_sq]
  simp only [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hL,
    ← integral_Icc_eq_integral_Ioc]

theorem edp079P4_velocity_norm_bound (hT : 0 ≤ T) (hL : 0 ≤ L) {K : ℝ} (n : ℕ)
    (hK : ∀ t ∈ Set.Icc (0 : ℝ) T, (∫ x in (0 : ℝ)..L, V n (t,x) ^ 2) ≤ K) :
    ‖(edp079P4_velocity_mem F a T n).toLp _‖ ≤ √(T * K) := by
  apply Real.le_sqrt_of_sq_le
  rw [norm_sq_cylinder hT hL]
  have hi : IntervalIntegrable (fun t => ∫ x in (0 : ℝ)..L, V n (t,x) ^ 2) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
    simpa only [IntegrableOn, intervalIntegral.integral_of_le hL, ← integral_Icc_eq_integral_Ioc]
      using (edp079P4_velocity_mem F a T n).integrable_sq.integral_prod_left
  exact (intervalIntegral.integral_mono_on hT hi intervalIntegrable_const hK).trans_eq
    (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul])

private theorem velocityX_norm_bound (hT : 0 ≤ T) (hL : 0 ≤ L) {D : ℝ} (n : ℕ)
    (hD : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, Q n (t,x) ^ 2) ≤ D) :
    ‖(edp079P4_velocityX_mem F a T n).toLp _‖ ≤ √D :=
  Real.le_sqrt_of_sq_le ((norm_sq_cylinder hT hL _).trans_le hD)

/-- Weak compactness of the kinetic and dissipative fields along a common
subsequence of any supplied indices. The two radii are independent of dimension. -/
theorem edp079P4_weak_time_fields (hT : 0 ≤ T) (hL : 0 ≤ L) (s : ℕ → ℕ) {K D : ℝ}
    (hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T → (∫ x in (0 : ℝ)..L, V n (t,x) ^ 2) ≤ K)
    (hD : ∀ n, (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, Q n (t,x) ^ 2) ≤ D) :
    ∃ (m : ℕ → ℕ) (v q : Lp ℝ 2 (rect T L)), StrictMono m ∧
      EDP079P4WeakLimit (rect T L) (fun j => V (s (m j))) v ∧
      EDP079P4WeakLimit (rect T L) (fun j => Q (s (m j))) q := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have : TopologicalSpace.SeparableSpace (Lp ℝ 2 (rect T L)) := by
    unfold edp079P3SpacetimeMeasure; infer_instance
  obtain ⟨i, v, hi, hv⟩ := edp079P4_weak_subsequence (fun j => (edp079P4_velocity_mem F a T (s j)).toLp _)
    (fun j => edp079P4_velocity_norm_bound F a hT hL _ (hK (s j)))
  obtain ⟨l, q, hl, hq⟩ := edp079P4_weak_subsequence (fun j => (edp079P4_velocityX_mem F a T (s (i j))).toLp _)
    (fun j => velocityX_norm_bound F a hT hL _ (hD (s (i j))))
  exact ⟨i ∘ l, v, q, hi.comp hl, weakLimit_of_inner (fun _ => edp079P4_velocity_mem F a T _)
    (fun g => (hv g).comp hl.tendsto_atTop), weakLimit_of_inner (fun _ => edp079P4_velocityX_mem F a T _) hq⟩

/-- Convergence of the given initial displacements suffices for the boundary
term; the initial slope need not converge. -/
theorem edp079P4_time_identification {s : ℕ → ℕ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    {u p v q : Lp ℝ 2 (rect T L)} {u₀ : Lp ℝ 2 (space L)}
    (hu : EDP079P4WeakLimit (rect T L) (fun j => U (s j)) u)
    (hp : EDP079P4WeakLimit (rect T L) (fun j => P (s j)) p)
    (hv : EDP079P4WeakLimit (rect T L) (fun j => V (s j)) v)
    (hq : EDP079P4WeakLimit (rect T L) (fun j => Q (s j)) q)
    (h₀ : EDP079P4WeakLimit (space L) (fun j x => U (s j) (0,x)) u₀) :
    EDP079P4TimeDerivativeWithTrace T L u v u₀ ∧ EDP079P4TimeDerivative T L p q ∧
      EDP079P3WeakSpatialDerivative T L v q := by
  refine ⟨?_, ?_, ?_⟩
  · intro ζ ζt hζ
    apply tendsto_nhds_unique_of_eventuallyEq ((hv _ hζ.mem).add (hu _ hζ.mem_t)) (h₀ _ hζ.initial).neg
    exact .of_forall fun j => edp079P4_time_integration_by_parts hT
      (edp079P3DisplacementField_memLp F a T _) (edp079P4_velocity_mem F a T _)
      (fun t x => edp079GalerkinField_hasDerivAt _ _ t x)
      (fun x => ((velocity_continuous F a _).1.comp (continuous_id.prodMk continuous_const)).continuousOn) hζ
  · intro ζ ζt hζ hz
    apply tendsto_nhds_unique_of_eventuallyEq ((hq _ hζ.mem).add (hp _ hζ.mem_t)) tendsto_const_nhds
    apply Eventually.of_forall
    intro j
    have h := edp079P4_time_integration_by_parts hT (edp079P3SlopeField_memLp F a T (s j))
      (edp079P4_velocityX_mem F a T _) (fun t x => edp079GalerkinFieldX_hasDerivAt _ _ t x)
      (fun x => ((velocity_continuous F a _).2.comp (continuous_id.prodMk continuous_const)).continuousOn) hζ
    convert h using 1
    rw [← integral_zero (μ := space L) (G := ℝ), ← integral_neg]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := L))] with x hx
    simp [hz x hx]
  · intro ψ ψx hψ
    apply tendsto_nhds_unique_of_eventuallyEq (hq _ hψ.memLp) (hv _ hψ.memLp_x).neg
    apply Eventually.of_forall
    intro j
    apply edp079_spatial_integration_by_parts hL (edp079P4_velocity_mem F a T (s j)) (edp079P4_velocityX_mem F a T _)
    · exact fun t => edp079GalerkinApproximationX_continuousOn
        (F.finite _).toEDP079IntervalIndependentGalerkinFamily ((a _).dVelocity t)
    · intro t x
      let b := (F.finite (s j)).toGalerkinFamily
      change HasDerivAt (fun y => ∑ i, (a (s j)).dVelocity t i * (b.mode i).phi y)
        (∑ i, (a (s j)).dVelocity t i * (b.mode i).phix x) x
      simpa using HasDerivAt.fun_sum (u := Finset.univ)
        (A := fun i y => (a (s j)).dVelocity t i * (b.mode i).phi y)
        (fun i _ => ((b.mode i).hasDerivAt_phi x).const_mul ((a (s j)).dVelocity t i))
    · exact fun t => edp079GalerkinApproximation_zero_left _ _
    · exact fun t => edp079GalerkinApproximation_zero_right _ _
    · exact hψ

/-- A fixed physical mode, represented already in dimension `k+1`. -/
def edp079P4Mode (k : ℕ) : EDP079RegularClampedTest L :=
  (F.finite (k+1)).toGalerkinFamily.mode ⟨k, Nat.lt_succ_self k⟩

private theorem mode_eq (k n : ℕ) (hk : k < n) :
    (F.finite n).toGalerkinFamily.mode ⟨k,hk⟩ = edp079P4Mode F k :=
  F.mode_compatible n (k+1) _ _ rfl

/-- Every fixed mode admits a continuous displacement moment with the
prescribed value at zero. Its primitive is obtained from the weak velocities. -/
theorem edp079P4_modal_displacement_moment_limit (hL : 0 ≤ L) {s : ℕ → ℕ} (hs : StrictMono s)
    {u₀ : Lp ℝ 2 (space L)} {v : Lp ℝ 2 (rect T L)}
    (h₀ : EDP079P4WeakLimit (space L) (fun j x => U (s j) (0,x)) u₀)
    (hv : EDP079P4WeakLimit (rect T L) (fun j => V (s j)) v) (k : ℕ) :
    let φ := (edp079P4Mode F k).phi
    let m := fun t => (∫ x, u₀ x * φ x ∂space L) + ∫ r in (0 : ℝ)..t, ∫ x, v (r,x) * φ x ∂space L
    ContinuousOn m (Set.Icc 0 T) ∧ m 0 = (∫ x, u₀ x * φ x ∂space L) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, Tendsto (fun j => ∫ x, U (s j) (t,x) * φ x ∂space L) atTop (𝓝 (m t)) := by
  let φ := (edp079P4Mode F k).phi
  have hφ : MemLp φ 2 (space L) := edp079P4_interval_memLp (by
    simpa only [Set.uIcc_of_le hL] using (edp079P4Mode F k).phi_continuousOn) 2
  have hit : Integrable (fun r => ∫ x, v (r,x) * φ x ∂space L) (space T) :=
    ((Lp.memLp v).integrable_mul (hφ.comp_snd (space T))).integral_prod_left
  by_cases hT : 0 ≤ T
  · refine ⟨continuousOn_const.add ?_, by simp, ?_⟩
    · rw [← Set.uIcc_of_le hT]
      apply intervalIntegral.continuousOn_primitive_interval
      rwa [Set.uIcc_of_le hT]
    · intro t ht
      apply ((h₀ _ hφ).add (hv.timePrimitive (fun _ => edp079P4_velocity_mem F a T _) hφ ht)).congr'
      filter_upwards [hs.tendsto_atTop.eventually (eventually_ge_atTop (k+1))] with j hj
      have h := edp079P4_modal_displacement_ftc (F.finite (s j)) (a _) (⟨k,hj⟩ : Fin (s j)) t
      rw [mode_eq F] at h
      simpa only [φ, edp079P4SpaceMeasure, edp079P3DisplacementField, edp079P4VelocityField,
        intervalIntegral.integral_of_le hL, ← integral_Icc_eq_integral_Ioc] using h.symm
  · simp [Set.Icc_eq_empty_of_lt (lt_of_not_ge hT)]

/-- Endpoint convergence of a fixed velocity moment follows from convergence
of its initial moment and of the integrated modal forces. This avoids
requiring equicontinuity of the approximating traces. -/
theorem edp079P4_modal_velocity_moment_from_integrated_balance
    {T ρ : ℝ} {vN : ℕ → ℝ → ℝ} {v₀N : ℕ → ℝ}
    {F_N : ℕ → ℝ → ℝ} {F : ℝ → ℝ}
    {v₀ : ℝ} {m : ℝ → ℝ}
    (hv₀ : Tendsto v₀N atTop (𝓝 v₀))
    (hforce : ∀ t ∈ Set.Icc (0 : ℝ) T,
      Tendsto (fun n => ∫ r in (0 : ℝ)..t, F_N n r) atTop
        (𝓝 (∫ r in (0 : ℝ)..t, F r)))
    (hbalance : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      vN n t = v₀N n - ρ⁻¹ * ∫ r in (0 : ℝ)..t, F_N n r)
    (htrace : ∀ t, t ∈ Set.Icc (0 : ℝ) T →
      m t = v₀ - ρ⁻¹ * ∫ r in (0 : ℝ)..t, F r) :
    ∀ t, t ∈ Set.Icc (0 : ℝ) T → Tendsto (fun n => vN n t) atTop (𝓝 (m t)) := by
  intro t ht
  have h := hv₀.sub ((hforce t ht).const_mul (ρ⁻¹))
  have heq : (fun n => vN n t) =
      fun n => v₀N n - ρ⁻¹ * ∫ r in (0 : ℝ)..t, F_N n r := by
    funext n
    exact hbalance n t ht
  rw [heq]
  simpa only [htrace t ht] using h

private theorem modal_residual_tendsto {s : ℕ → ℕ} (hL : 0 ≤ L) (ρ ν γ ε κ c : ℝ)
    {Vprime : ℝ → ℝ} {u p w v q : Lp ℝ 2 (rect T L)}
    (hp : EDP079P4WeakLimit (rect T L) (fun j => P (s j)) p)
    (hw : EDP079P4WeakLimit (rect T L) (fun j => edp079P3CurvatureField F a (s j)) w)
    (hv : EDP079P4WeakLimit (rect T L) (fun j => V (s j)) v)
    (hq : EDP079P4WeakLimit (rect T L) (fun j => Q (s j)) q)
    (hn : EDP079P4NonlinearLimits (rect T L) Vprime (fun j => U (s j)) (fun j => P (s j))
      (fun j => edp079P3CurvatureField F a (s j)) u p w)
    (η : EDP079P4TimeTest T) (φ : EDP079RegularClampedTest L) :
    Tendsto (fun j => edp079P4ModalResidual T L ρ ν γ ε κ c Vprime (U (s j)) (P (s j))
      (edp079P3CurvatureField F a (s j)) (V (s j)) (Q (s j)) η φ) atTop
      (𝓝 (edp079P4ModalResidual T L ρ ν γ ε κ c Vprime u p w v q η φ)) := by
  have hb := φ.phi_continuousOn
  have hx := φ.phix_continuousOn
  have hxx := φ.phixx_continuousOn
  rw [Set.uIcc_of_le hL] at hb hx hxx
  exact ((((((hv _ (edp079P4_tensor_memLp η.hdc hb 2)).const_mul (-ρ)).add
    ((hq _ (edp079P4_tensor_memLp η.hc hx 2)).const_mul ν)).add
    ((hv _ (edp079P4_tensor_memLp η.hc hb 2)).const_mul γ)).add
    ((hw _ (edp079P4_tensor_memLp η.hc hxx 2)).const_mul ε)).add
    ((hp _ (edp079P4_tensor_memLp η.hc hb 2)).const_mul κ)).add
    (hn.tested c (edp079P4_tensor_memLp η.hc hb 2) (edp079P4_tensor_memLp η.hc hx ⊤) (edp079P4_tensor_memLp η.hc hxx 2))

/-- Complete weak balance for each fixed mode, not for arbitrary physical
tests. The initial velocity appears only in the initial momentum pairing. -/
theorem edp079P4_modal_weak_identity_on_interval {s : ℕ → ℕ}
    (hs : StrictMono s) (hT : 0 ≤ T) (hL : 0 ≤ L)
    (ρ ν γ ε κ c : ℝ) {Vprime : ℝ → ℝ} (hVp : Continuous Vprime)
    (hsys : ∀ n t, t ∈ Set.Icc (0 : ℝ) T → ∀ k : Fin n,
      edp079GalerkinTrajectoryModeResidual (F.finite n).toGalerkinFamily
        (a n) ρ ν γ ε κ c Vprime t k = 0)
    {u p w v q : Lp ℝ 2 (rect T L)} {u₁ : Lp ℝ 2 (space L)}
    (hp : EDP079P4WeakLimit (rect T L) (fun j => P (s j)) p)
    (hw : EDP079P4WeakLimit (rect T L) (fun j => edp079P3CurvatureField F a (s j)) w)
    (hv : EDP079P4WeakLimit (rect T L) (fun j => V (s j)) v)
    (hq : EDP079P4WeakLimit (rect T L) (fun j => Q (s j)) q)
    (hn : EDP079P4NonlinearLimits (rect T L) Vprime (fun j => U (s j)) (fun j => P (s j))
      (fun j => edp079P3CurvatureField F a (s j)) u p w)
    (h₁ : EDP079P4WeakLimit (space L) (fun j x => V (s j) (0,x)) u₁)
    (η : EDP079P4TimeTest T) (k : ℕ) :
    edp079P4ModalResidual T L ρ ν γ ε κ c Vprime u p w v q η (edp079P4Mode F k) =
      ρ * (∫ x, u₁ x * (edp079P4Mode F k).phi x ∂space L) * η.eta 0 := by
  have hφ := (edp079P4Mode F k).phi_continuousOn
  rw [Set.uIcc_of_le hL] at hφ
  apply tendsto_nhds_unique_of_eventuallyEq
    (modal_residual_tendsto F a hL ρ ν γ ε κ c hp hw hv hq hn η (edp079P4Mode F k))
    (((h₁ _ (edp079P4_interval_memLp hφ 2)).const_mul ρ).mul_const (η.eta 0))
  filter_upwards [hs.tendsto_atTop.eventually (eventually_ge_atTop (k+1))] with j hj
  have h := edp079P4_modal_balance_on_interval
    (F.finite (s j)) (a _) hT hL ρ ν γ ε κ c Vprime hVp (hsys _)
    (⟨k,hj⟩ : Fin (s j)) η
  rw [mode_eq F] at h
  change edp079P4ModalResidual T L ρ ν γ ε κ c Vprime (U (s j)) (P (s j))
    (edp079P3CurvatureField F a (s j)) (V (s j)) (Q (s j)) η (edp079P4Mode F k) =
    ρ * (∫ x in Set.Icc (0 : ℝ) L, V (s j) (0,x) * (edp079P4Mode F k).phi x) * η.eta 0
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL]
  exact h

/-- The weak modal balance under the global Galerkin system. -/
theorem edp079P4_modal_weak_identity {s : ℕ → ℕ} (hs : StrictMono s) (hT : 0 ≤ T) (hL : 0 ≤ L)
    (ρ ν γ ε κ c : ℝ) {Vprime : ℝ → ℝ} (hVp : Continuous Vprime)
    (hsys : ∀ n, EDP079GalerkinTrajectorySystem (F.finite n).toGalerkinFamily (a n) ρ ν γ ε κ c Vprime)
    {u p w v q : Lp ℝ 2 (rect T L)} {u₁ : Lp ℝ 2 (space L)}
    (hp : EDP079P4WeakLimit (rect T L) (fun j => P (s j)) p)
    (hw : EDP079P4WeakLimit (rect T L) (fun j => edp079P3CurvatureField F a (s j)) w)
    (hv : EDP079P4WeakLimit (rect T L) (fun j => V (s j)) v)
    (hq : EDP079P4WeakLimit (rect T L) (fun j => Q (s j)) q)
    (hn : EDP079P4NonlinearLimits (rect T L) Vprime (fun j => U (s j)) (fun j => P (s j))
      (fun j => edp079P3CurvatureField F a (s j)) u p w)
    (h₁ : EDP079P4WeakLimit (space L) (fun j x => V (s j) (0,x)) u₁)
    (η : EDP079P4TimeTest T) (k : ℕ) :
    edp079P4ModalResidual T L ρ ν γ ε κ c Vprime u p w v q η (edp079P4Mode F k) =
      ρ * (∫ x, u₁ x * (edp079P4Mode F k).phi x ∂space L) * η.eta 0 :=
  edp079P4_modal_weak_identity_on_interval F a hs hT hL ρ ν γ ε κ c hVp
    (fun n t _ => hsys n t) hp hw hv hq hn h₁ η k

/-- The pointwise limit of the finite moments represents the actual `Lp`
displacement moment. The auxiliary a.e. subsequence does not change `m`. -/
private theorem displacement_moment_ae (hL : 0 < L) {s : ℕ → ℕ} {u : Lp ℝ 2 (rect T L)}
    {B : ℝ} (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField F a n (t,x) ^ 2) ≤ B)
    (hu : Tendsto (fun j => edp079P3DisplacementLp F a T (s j)) atTop (𝓝 u))
    {φ m : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc 0 L))
    (hm : ∀ t ∈ Set.Icc (0 : ℝ) T, Tendsto (fun j => ∫ x, U (s j) (t,x) * φ x ∂space L)
      atTop (𝓝 (m t))) :
    ∀ᵐ t ∂space T, (∫ x, u (t,x) * φ x ∂space L) = m t := by
  have hμ : TendstoInMeasure (rect T L) (fun j => U (s j)) atTop u :=
    TendstoInMeasure.congr (fun j => (edp079P3DisplacementField_memLp F a T (s j)).coeFn_toLp)
      EventuallyEq.rfl (tendstoInMeasure_of_tendsto_Lp hu)
  obtain ⟨i, hi, hai⟩ := hμ.exists_seq_tendsto_ae
  have hslices := Measure.ae_ae_of_ae_prod (μ := space T) (ν := space L) hai
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc, hslices] with t ht hxt
  apply tendsto_nhds_unique _ ((hm t ht).comp hi.tendsto_atTop)
  apply tendsto_integral_of_dominated_convergence (fun x => √(L * (L ^ 2 * B)) * ‖φ x‖)
  · intro j
    have hc := edp079GalerkinApproximation_continuousOn
      (F.finite (s (i j))).toEDP079IntervalIndependentGalerkinFamily ((a _).d t)
    rw [Set.uIcc_of_le hL.le] at hc
    exact (hc.mul hφ).aestronglyMeasurable measurableSet_Icc
  · exact (hφ.integrableOn_compact isCompact_Icc).norm.const_mul _
  · intro j
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (edp079Galerkin_displacement_abs_of_curvature F a _ hL t (hB _ _ ht) x hx) (abs_nonneg _)
  · exact hxt.mono fun x hx => hx.mul_const (φ x)

/-- The boundary term in a scalar weak evolution determines the value of
the absolutely continuous representative, even though a time slice of `Lp` does not. -/
private theorem scalar_trace (hT : 0 ≤ T) {b d : ℝ → ℝ} {b₀ : ℝ}
    (hb : Integrable b (space T)) (hd : Integrable d (space T))
    (he : ∀ η : EDP079P4TimeTest T, -(∫ t, η.eta' t * b t ∂space T) +
      (∫ t, η.eta t * d t ∂space T) = b₀ * η.eta 0) :
    ∃ m : ℝ → ℝ, AbsolutelyContinuousOnInterval m 0 T ∧ m 0 = b₀ ∧ b =ᵐ[space T] m ∧
      (∀ᵐ t ∂space T, HasDerivAt m (-d t) t) ∧
      ∀ t, m t = b₀ - ∫ r in (0 : ℝ)..t, d r := by
  have hi : IntervalIntegrable d volume 0 T := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2 hd
  let m := fun t => b₀ - ∫ r in (0 : ℝ)..t, d r
  have hc : AbsolutelyContinuousOnInterval m 0 T :=
    (contDiffOn_const (c := b₀)).absolutelyContinuousOnInterval.sub
      (hi.absolutelyContinuousOnInterval_intervalIntegral (by simp))
  have hz : m 0 = b₀ := by simp [m]
  have hm' : ∀ᵐ t ∂space T, HasDerivAt m (-d t) t := by
    apply (ae_restrict_iff' measurableSet_Icc).2
    filter_upwards [hi.ae_hasDerivAt_integral] with t ht ht'
    rw [Set.uIcc_of_le hT] at ht
    exact (ht ht' 0 ⟨le_rfl, hT⟩).const_sub b₀
  refine ⟨m, hc, hz, ?_, hm', ?_⟩
  refine ae_eq_of_integral_contDiff_smul_eq hb.locallyIntegrable
    ((by simpa only [Set.uIcc_of_le hT] using hc.continuousOn : ContinuousOn m (Set.Icc 0 T)).integrableOn_compact
      isCompact_Icc).locallyIntegrable ?_
  intro g hg _
  let e := fun t => ∫ r in T..t, g r
  have eg (t : ℝ) : HasDerivAt e (g t) t := intervalIntegral.integral_hasDerivAt_right
    (hg.continuous.intervalIntegrable _ _) hg.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    hg.continuous.continuousAt
  have eT : e T = 0 := by simp [e]
  have hec := (hg.continuous.intervalIntegrable (μ := volume) 0 T).absolutelyContinuousOnInterval_intervalIntegral
    (c := T) (by simp)
  let η : EDP079P4TimeTest T := ⟨e, g, by simpa only [Set.uIcc_of_le hT] using hec.continuousOn,
    hg.continuous.continuousOn, fun t _ => eg t, eT⟩
  have h := hc.integral_mul_deriv_eq_deriv_mul hec
  change (∫ t in (0 : ℝ)..T, m t * deriv e t) =
    m T * e T - m 0 * e 0 - (∫ t in (0 : ℝ)..T, deriv m t * e t) at h
  have hder : (∫ t in (0 : ℝ)..T, deriv m t * e t) = -(∫ t in (0 : ℝ)..T, e t * d t) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hi.ae_hasDerivAt_integral] with t ht ht'
    have hm : HasDerivAt m (-d t) t := (ht (Set.uIoc_subset_uIcc ht') 0 (by simp)).const_sub b₀
    rw [hm.deriv]; ring
  simp only [fun t => (eg t).deriv, hder, hz, eT, mul_zero, zero_sub, sub_neg_eq_add,
    intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc] at h
  have hbal := he η
  change -(∫ t, g t * b t ∂space T) + (∫ t, e t * d t ∂space T) = b₀ * e 0 at hbal
  simp only [smul_eq_mul]
  simp only [mul_comm (m _) _] at h
  change (∫ t, g t * m t ∂space T) = _ at h
  linarith
  intro t
  rfl

private theorem time_weight_mem {e : ℝ → ℝ} (he : ContinuousOn e (Set.Icc 0 T))
    {f : ℝ × ℝ → ℝ} (hf : Integrable f (rect T L)) :
    Integrable (fun z => e z.1 * f z) (rect T L) :=
  ((edp079P4_interval_memLp he ⊤).comp_fst (space L)).integrable_mul (memLp_one_iff_integrable.2 hf)

theorem edp079P4_time_weight_pair {e : ℝ → ℝ} (he : ContinuousOn e (Set.Icc 0 T))
    {f : ℝ × ℝ → ℝ} (hf : Integrable f (rect T L)) :
    (∫ z, e z.1 * f z ∂rect T L) = ∫ t, e t * (∫ x, f (t,x) ∂space L) ∂space T := by
  rw [edp079P3SpacetimeMeasure, integral_prod (fun z => e z.1 * f z) (time_weight_mem he hf)]
  simp only [integral_const_mul, edp079P4SpaceMeasure]

/-- Spatial density of the seven non-inertial terms of the modal residual,
with the signs of `edp079P4ModalResidual`; the inertial term is `ρ · m'`. -/
noncomputable def edp079P4ModalForce (ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ) (u p w v q : ℝ × ℝ → ℝ)
    (φ : EDP079RegularClampedTest L) (t : ℝ) : ℝ :=
  ∫ x, (ν * (q (t,x) * φ.phix x) + γ * (v (t,x) * φ.phi x) + ε * (w (t,x) * φ.phixx x) +
    κ * (p (t,x) * φ.phi x) + (c * (p (t,x) * w (t,x) ^ 2 * φ.phix x) +
      c * (p (t,x) ^ 2 * w (t,x) * φ.phixx x) - Vprime (u (t,x)) * φ.phi x)) ∂space L

/-- Every fixed mode of the limiting velocity has an absolutely continuous
representative with the prescribed initial value, whose derivative is a.e.
`-ρ⁻¹` times the integrable modal force. No density of modes is needed. -/
theorem edp079P4_modal_velocity_rate (hT : 0 ≤ T) (hL : 0 ≤ L)
    {ρ ν γ ε κ c : ℝ} (hρ : 0 < ρ) {Vprime : ℝ → ℝ} {u p w v q : Lp ℝ 2 (rect T L)}
    {u₁ : Lp ℝ 2 (space L)} (φ : EDP079RegularClampedTest L)
    (hf₁ : MemLp (fun z => p z * w z ^ 2) 1 (rect T L))
    (hf₂ : MemLp (fun z => p z ^ 2 * w z) 2 (rect T L)) (hf₃ : MemLp (fun z => Vprime (u z)) 2 (rect T L))
    (he : ∀ η : EDP079P4TimeTest T, edp079P4ModalResidual T L ρ ν γ ε κ c Vprime u p w v q η φ =
      ρ * (∫ x, u₁ x * φ.phi x ∂space L) * η.eta 0) :
    Integrable (edp079P4ModalForce ν γ ε κ c Vprime u p w v q φ) (space T) ∧
    ∃ m : ℝ → ℝ, AbsolutelyContinuousOnInterval m 0 T ∧ m 0 = (∫ x, u₁ x * φ.phi x ∂space L) ∧
      (∀ᵐ t ∂space T, (∫ x, v (t,x) * φ.phi x ∂space L) = m t) ∧
      (∀ᵐ t ∂space T,
        HasDerivAt m (-(ρ⁻¹ * edp079P4ModalForce ν γ ε κ c Vprime u p w v q φ t)) t) ∧
      ∀ t, m t = (∫ x, u₁ x * φ.phi x ∂space L) -
        ∫ r in (0 : ℝ)..t, ρ⁻¹ * edp079P4ModalForce ν γ ε κ c Vprime u p w v q φ r := by
  let Y (f : ℝ × ℝ → ℝ) (ψ : ℝ → ℝ) (z : ℝ × ℝ) := f z * ψ z.2
  let b := Y v φ.phi
  let G (z : ℝ × ℝ) := ν * Y q φ.phix z + γ * b z + ε * Y w φ.phixx z + κ * Y p φ.phi z +
    (c * Y (fun y => p y * w y ^ 2) φ.phix z + c * Y (fun y => p y ^ 2 * w y) φ.phixx z - Y (fun y => Vprime (u y)) φ.phi z)
  have test {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Set.uIcc 0 L)) (r : ENNReal) :
      MemLp (fun z : ℝ × ℝ => ψ z.2) r (rect T L) :=
    (edp079P4_interval_memLp (by simpa only [Set.uIcc_of_le hL] using hψ) r).comp_snd (space T)
  have hb : Integrable b (rect T L) := (Lp.memLp v).integrable_mul (test φ.phi_continuousOn 2)
  have hq := (Lp.memLp q).integrable_mul (test φ.phix_continuousOn 2)
  have hw := (Lp.memLp w).integrable_mul (test φ.phixx_continuousOn 2)
  have hp := (Lp.memLp p).integrable_mul (test φ.phi_continuousOn 2)
  have h₁ := hf₁.integrable_mul (test φ.phix_continuousOn ⊤)
  have h₂ := hf₂.integrable_mul (test φ.phixx_continuousOn 2)
  have h₃ := hf₃.integrable_mul (test φ.phi_continuousOn 2)
  have hG : Integrable G (rect T L) := ((((hq.const_mul ν).add (hb.const_mul γ)).add
    (hw.const_mul ε)).add (hp.const_mul κ)).add (((h₁.const_mul c).add (h₂.const_mul c)).sub h₃)
  refine ⟨hG.integral_prod_left, ?_⟩
  apply scalar_trace hT hb.integral_prod_left (hG.integral_prod_left.const_mul ρ⁻¹)
  intro η
  have hsplit := edp079P4_integral_rest ν γ ε κ c (time_weight_mem η.hc hq) (time_weight_mem η.hc hb)
    (time_weight_mem η.hc hw) (time_weight_mem η.hc hp) (time_weight_mem η.hc h₁)
    (time_weight_mem η.hc h₂) (time_weight_mem η.hc h₃)
  have hwork : (∫ z, η.eta z.1 * G z ∂rect T L) = _ := (integral_congr_ae
    (Filter.Eventually.of_forall (fun z => by dsimp only [G, Y, b, Pi.mul_apply]; ring))).trans hsplit
  have h := he η
  unfold edp079P4ModalResidual edp079P4NonlinearResidual at h
  simp only [mul_left_comm (η.eta _), Pi.mul_apply, b, Y] at hwork
  rw [← edp079P4_time_weight_pair η.hdc hb]
  have hscale : (∫ t, η.eta t * (ρ⁻¹ * ∫ x, G (t,x) ∂space L) ∂space T) =
      ρ⁻¹ * (∫ z, η.eta z.1 * G z ∂rect T L) := by
    rw [edp079P4_time_weight_pair η.hc hG, ← integral_const_mul]; simp only [mul_left_comm]
  rw [hscale]
  apply (mul_left_cancel₀ hρ.ne')
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul, hwork]
  simpa only [b, Y, mul_left_comm (η.eta' _), neg_mul, mul_neg, mul_assoc, add_assoc] using h

/-- Every fixed mode of the limiting velocity has an absolutely continuous
representative with the prescribed initial value. No density of modes is needed. -/
theorem edp079P4_modal_velocity_trace (hT : 0 ≤ T) (hL : 0 ≤ L)
    {ρ ν γ ε κ c : ℝ} (hρ : 0 < ρ) {Vprime : ℝ → ℝ} {u p w v q : Lp ℝ 2 (rect T L)}
    {u₁ : Lp ℝ 2 (space L)} (φ : EDP079RegularClampedTest L)
    (hf₁ : MemLp (fun z => p z * w z ^ 2) 1 (rect T L))
    (hf₂ : MemLp (fun z => p z ^ 2 * w z) 2 (rect T L)) (hf₃ : MemLp (fun z => Vprime (u z)) 2 (rect T L))
    (he : ∀ η : EDP079P4TimeTest T, edp079P4ModalResidual T L ρ ν γ ε κ c Vprime u p w v q η φ =
      ρ * (∫ x, u₁ x * φ.phi x ∂space L) * η.eta 0) :
    ∃ m : ℝ → ℝ, AbsolutelyContinuousOnInterval m 0 T ∧ m 0 = (∫ x, u₁ x * φ.phi x ∂space L) ∧
      (∀ᵐ t ∂space T, (∫ x, v (t,x) * φ.phi x ∂space L) = m t) ∧
      ∀ t, m t = (∫ x, u₁ x * φ.phi x ∂space L) -
        ∫ r in (0 : ℝ)..t, ρ⁻¹ * edp079P4ModalForce ν γ ε κ c Vprime u p w v q φ r := by
  obtain ⟨_, m, hm, h0, hv, _, hformula⟩ :=
    edp079P4_modal_velocity_rate hT hL hρ φ hf₁ hf₂ hf₃ he
  exact ⟨m, hm, h0, hv, hformula⟩

/-- All limits and traces refer to the same physical subsequence. `moment`
specifies a continuous representative, not values of the `Lp` class at fixed times. -/
structure EDP079P4ModalLimit (hL : 0 < L) (ρ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (u₀ u₁ : Lp ℝ 2 (space L)) (s : ℕ → ℕ) (u p w v q : Lp ℝ 2 (rect T L)) : Prop where
  indices : StrictMono s
  initialVelocityWeak : EDP079P4WeakLimit (space L) (fun j x => V (s j) (0, x)) u₁
  galerkinSystem : ∀ j t, t ∈ Set.Icc (0 : ℝ) T → ∀ i : Fin (s j),
    edp079GalerkinTrajectoryModeResidual (F.finite (s j)).toGalerkinFamily
      (a (s j)) ρ ν γ ε κ c Vprime t i = 0
  accelerationContinuous : ∀ j, Continuous (a (s j)).dAcceleration
  displacement : Tendsto (fun j => edp079P3DisplacementLp F a T (s j)) atTop (𝓝 u)
  slope : Tendsto (fun j => edp079P3SlopeLp F a T (s j)) atTop (𝓝 p)
  curvature : Tendsto (fun j => edp079P3CurvatureLp hL.le F a T (s j)) atTop (𝓝 w)
  velocity : EDP079P4WeakLimit (rect T L) (fun j => V (s j)) v
  velocityX : EDP079P4WeakLimit (rect T L) (fun j => Q (s j)) q
  spatial : EDP079P3WeakSpatialIdentification T L u p w
  timeTrace : EDP079P4TimeDerivativeWithTrace T L u v u₀
  slopeTime : EDP079P4TimeDerivative T L p q
  velocitySpace : EDP079P3WeakSpatialDerivative T L v q
  velocityTrace : ∀ k, let φ := (edp079P4Mode F k).phi
    ∃ m : ℝ → ℝ, AbsolutelyContinuousOnInterval m 0 T ∧ m 0 = (∫ x, u₁ x * φ x ∂space L) ∧
      (∀ᵐ t ∂space T, (∫ x, v (t,x) * φ x ∂space L) = m t) ∧
      ∀ t, m t = (∫ x, u₁ x * φ x ∂space L) -
        ∫ r in (0 : ℝ)..t, ρ⁻¹ *
          edp079P4ModalForce ν γ ε κ c Vprime u p w v q (edp079P4Mode F k) r
  moment : ∀ k, let φ := (edp079P4Mode F k).phi
    let m := fun t => (∫ x, u₀ x * φ x ∂space L) + ∫ r in (0 : ℝ)..t, ∫ x, v (r,x) * φ x ∂space L
    ContinuousOn m (Set.Icc 0 T) ∧ m 0 = (∫ x, u₀ x * φ x ∂space L) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, Tendsto (fun j => ∫ x, U (s j) (t,x) * φ x ∂space L) atTop (𝓝 (m t))) ∧
      ∀ᵐ t ∂space T, (∫ x, u (t,x) * φ x ∂space L) = m t
  balance : ∀ (η : EDP079P4TimeTest T) (k : ℕ),
    edp079P4ModalResidual T L ρ ν γ ε κ c Vprime u p w v q η (edp079P4Mode F k) =
      ρ * (∫ x, u₁ x * (edp079P4Mode F k).phi x ∂space L) * η.eta 0
  nonlinear : EDP079P4NonlinearLimits (rect T L) Vprime (fun j => U (s j)) (fun j => P (s j))
    (fun j => edp079P3CurvatureField F a (s j)) u p w

noncomputable def EDP079P4ModalLimit.velocityTraceValue
    {hL : 0 < L} {ρ ν γ ε κ c : ℝ} {Vprime : ℝ → ℝ}
    {u₀ u₁ : Lp ℝ 2 (space L)} {s : ℕ → ℕ}
    {u p w v q : Lp ℝ 2 (rect T L)}
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (k : ℕ) : ℝ :=
  (Classical.choose (M.velocityTrace k)) T

/-- Weak convergence of the initial velocities passes to every fixed spectral
moment along the extracted Galerkin indices. -/
theorem edp079P4_initial_velocity_mode_tendsto
    {hL : 0 < L}
    {u₁ : Lp ℝ 2 (space L)} {s : ℕ → ℕ}
    (h₁ : EDP079P4WeakLimit (space L) (fun j x => V (s j) (0, x)) u₁)
    (k : ℕ) :
    Tendsto
      (fun j => ∫ x, V (s j) (0, x) * (edp079P4Mode F k).phi x ∂space L)
      atTop
      (𝓝 (∫ x, u₁ x * (edp079P4Mode F k).phi x ∂space L)) := by
  have hφ : MemLp (fun x => (edp079P4Mode F k).phi x) 2 (space L) :=
    edp079P4_interval_memLp
      (by simpa only [Set.uIcc_of_le hL.le] using (edp079P4Mode F k).phi_continuousOn) 2
  exact h₁ _ hφ

/-- The full-time integrated modal force converges on the same extracted
indices. This is the force-primitive input needed to recover terminal
velocity moments from the finite-dimensional balance. -/
theorem EDP079P4ModalLimit.integrated_modal_force_tendsto
    {hL : 0 < L} {ρ ν γ ε κ c : ℝ} {Vprime : ℝ → ℝ}
    {u₀ u₁ : Lp ℝ 2 (space L)} {s : ℕ → ℕ}
    {u p w v q : Lp ℝ 2 (rect T L)}
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (k : ℕ) :
    Tendsto
      (fun j =>
        ν * ∫ z, Q (s j) z * (edp079P4Mode F k).phix z.2 ∂rect T L +
        γ * ∫ z, V (s j) z * (edp079P4Mode F k).phi z.2 ∂rect T L +
        ε * ∫ z, edp079P3CurvatureField F a (s j) z *
          (edp079P4Mode F k).phixx z.2 ∂rect T L +
        κ * ∫ z, P (s j) z * (edp079P4Mode F k).phi z.2 ∂rect T L +
        c * ∫ z, P (s j) z * edp079P3CurvatureField F a (s j) z ^ 2 *
          (edp079P4Mode F k).phix z.2 ∂rect T L +
        c * ∫ z, P (s j) z ^ 2 * edp079P3CurvatureField F a (s j) z *
          (edp079P4Mode F k).phixx z.2 ∂rect T L -
        ∫ z, Vprime (U (s j) z) * (edp079P4Mode F k).phi z.2 ∂rect T L)
      atTop
      (𝓝 (
        ν * ∫ z, q z * (edp079P4Mode F k).phix z.2 ∂rect T L +
        γ * ∫ z, v z * (edp079P4Mode F k).phi z.2 ∂rect T L +
        ε * ∫ z, w z * (edp079P4Mode F k).phixx z.2 ∂rect T L +
        κ * ∫ z, p z * (edp079P4Mode F k).phi z.2 ∂rect T L +
        c * ∫ z, p z * w z ^ 2 * (edp079P4Mode F k).phix z.2 ∂rect T L +
        c * ∫ z, p z ^ 2 * w z * (edp079P4Mode F k).phixx z.2 ∂rect T L -
        ∫ z, Vprime (u z) * (edp079P4Mode F k).phi z.2 ∂rect T L)) := by
  let φ := edp079P4Mode F k
  have hφ : ContinuousOn φ.phi (Set.Icc (0 : ℝ) L) := by
    simpa only [Set.uIcc_of_le hL.le] using φ.phi_continuousOn
  have hφx : ContinuousOn φ.phix (Set.Icc (0 : ℝ) L) := by
    simpa only [Set.uIcc_of_le hL.le] using φ.phix_continuousOn
  have hφxx : ContinuousOn φ.phixx (Set.Icc (0 : ℝ) L) := by
    simpa only [Set.uIcc_of_le hL.le] using φ.phixx_continuousOn
  have htime : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc (0 : ℝ) T) :=
    continuousOn_const
  have hφ2 := edp079P4_tensor_memLp htime hφ 2
  have hφx2 := edp079P4_tensor_memLp htime hφx 2
  have hφxTop := edp079P4_tensor_memLp htime hφx ⊤
  have hφxx2 := edp079P4_tensor_memLp htime hφxx 2
  have hφ2' : MemLp (fun z : ℝ × ℝ => φ.phi z.2) 2 (rect T L) := by
    simpa using hφ2
  have hφxTop' : MemLp (fun z : ℝ × ℝ => φ.phix z.2) ⊤ (rect T L) := by
    simpa using hφxTop
  have hφx2' : MemLp (fun z : ℝ × ℝ => φ.phix z.2) 2 (rect T L) := by
    simpa using hφx2
  have hφxx2' : MemLp (fun z : ℝ × ℝ => φ.phixx z.2) 2 (rect T L) := by
    simpa using hφxx2
  have hp : EDP079P4WeakLimit (rect T L) (fun j => P (s j)) p :=
    EDP079P4WeakLimit.of_strong
      (fun j => edp079P3SlopeField_memLp F a T (s j)) M.slope
  have hw : EDP079P4WeakLimit (rect T L)
      (fun j => edp079P3CurvatureField F a (s j)) w :=
    EDP079P4WeakLimit.of_strong
      (fun j => edp079P3CurvatureField_memLp hL.le F a T (s j)) M.curvature
  have hq := M.velocityX (fun z => φ.phix z.2) hφx2'
  have hv := M.velocity (fun z => φ.phi z.2) hφ2'
  have hwp := hw (fun z => φ.phixx z.2) hφxx2'
  have hpp := hp (fun z => φ.phi z.2) hφ2'
  have hfirst := M.nonlinear.firstFlux.tested hφxTop'
  have hsecond := M.nonlinear.secondFlux.tested hφxx2'
  have hpotential := M.nonlinear.potential.tested hφ2'
  have hsum₁ := (hq.const_mul ν).add (hv.const_mul γ)
  have hsum₂ := hsum₁.add (hwp.const_mul ε)
  have hsum₃ := hsum₂.add (hpp.const_mul κ)
  have hsum₄ := hsum₃.add (hfirst.const_mul c)
  have hsum₅ := hsum₄.add (hsecond.const_mul c)
  have hsum₆ := hsum₅.sub hpotential
  simpa only [φ] using hsum₆

/-- The integrated modal force of the finite Galerkin trajectories converges
along the extracted indices. For all sufficiently large dimensions, this is
the exact force primitive in the finite-dimensional velocity balance. -/
theorem EDP079P4ModalLimit.galerkin_force_primitive_tendsto
    {hL : 0 < L} {ρ ν γ ε κ c : ℝ} {Vprime : ℝ → ℝ}
    {u₀ u₁ : Lp ℝ 2 (space L)} {s : ℕ → ℕ}
    {u p w v q : Lp ℝ 2 (rect T L)}
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (hT : 0 ≤ T) (hVp : Continuous Vprime) (k : ℕ) :
    ∃ action : ℕ → ℝ,
      Tendsto action atTop
        (𝓝 (
          ν * ∫ z, q z * (edp079P4Mode F k).phix z.2 ∂rect T L +
          γ * ∫ z, v z * (edp079P4Mode F k).phi z.2 ∂rect T L +
          ε * ∫ z, w z * (edp079P4Mode F k).phixx z.2 ∂rect T L +
          κ * ∫ z, p z * (edp079P4Mode F k).phi z.2 ∂rect T L +
          c * ∫ z, p z * w z ^ 2 * (edp079P4Mode F k).phix z.2 ∂rect T L +
          c * ∫ z, p z ^ 2 * w z * (edp079P4Mode F k).phixx z.2 ∂rect T L -
          ∫ z, Vprime (u z) * (edp079P4Mode F k).phi z.2 ∂rect T L)) ∧
      ∀ᶠ j in atTop, ∀ hj : k < s j,
        action j =
          ∫ t in (0 : ℝ)..T,
            edp079P4GalerkinModalForce (F.finite (s j)) (a (s j))
              ν γ ε κ c Vprime ⟨k, hj⟩ t ∂volume := by
  let action := fun j =>
    ν * ∫ z, Q (s j) z * (edp079P4Mode F k).phix z.2 ∂rect T L +
    γ * ∫ z, V (s j) z * (edp079P4Mode F k).phi z.2 ∂rect T L +
    ε * ∫ z, edp079P3CurvatureField F a (s j) z *
      (edp079P4Mode F k).phixx z.2 ∂rect T L +
    κ * ∫ z, P (s j) z * (edp079P4Mode F k).phi z.2 ∂rect T L +
    c * ∫ z, P (s j) z * edp079P3CurvatureField F a (s j) z ^ 2 *
      (edp079P4Mode F k).phix z.2 ∂rect T L +
    c * ∫ z, P (s j) z ^ 2 * edp079P3CurvatureField F a (s j) z *
      (edp079P4Mode F k).phixx z.2 ∂rect T L -
    ∫ z, Vprime (U (s j) z) * (edp079P4Mode F k).phi z.2 ∂rect T L
  refine ⟨action, ?_, ?_⟩
  · simpa only [action] using EDP079P4ModalLimit.integrated_modal_force_tendsto F a M k
  · have hs_atTop : Tendsto s atTop atTop := M.indices.tendsto_atTop
    filter_upwards [hs_atTop.eventually (eventually_ge_atTop (k + 1))] with j hj
    intro hjk
    have hforce := edp079P4_galerkin_modal_force_fubini
      (basis := F.finite (s j)) (a := a (s j))
      (ν := ν) (γ := γ) (ε := ε) (κ := κ) (c := c) (Vprime := Vprime)
      hT hL.le hVp ⟨k, hjk⟩
    rw [mode_eq F k (s j) hjk] at hforce
    simpa [action, edp079P4VelocityXField, edp079P4VelocityField,
      edp079P3CurvatureField, edp079P3SlopeField, edp079P3DisplacementField] using hforce

/-- The finite-dimensional terminal velocity coefficient converges for each
fixed mode. Its limit is the initial modal moment minus the limiting force
primitive divided by the inertia. -/
theorem EDP079P4ModalLimit.terminal_velocity_mode_tendsto
    {hL : 0 < L} {ρ ν γ ε κ c : ℝ} {Vprime : ℝ → ℝ}
    {u₀ u₁ : Lp ℝ 2 (space L)} {s : ℕ → ℕ}
    {u p w v q : Lp ℝ 2 (rect T L)}
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (hT : 0 ≤ T) (hVp : Continuous Vprime) (hρ : ρ ≠ 0) (k : ℕ) :
    Tendsto
      (fun j => if hj : k < s j then (a (s j)).dVelocity T ⟨k, hj⟩ else 0)
      atTop
      (𝓝 (
        (∫ x, u₁ x * (edp079P4Mode F k).phi x ∂space L) -
        (ν * ∫ z, q z * (edp079P4Mode F k).phix z.2 ∂rect T L +
         γ * ∫ z, v z * (edp079P4Mode F k).phi z.2 ∂rect T L +
         ε * ∫ z, w z * (edp079P4Mode F k).phixx z.2 ∂rect T L +
         κ * ∫ z, p z * (edp079P4Mode F k).phi z.2 ∂rect T L +
         c * ∫ z, p z * w z ^ 2 * (edp079P4Mode F k).phix z.2 ∂rect T L +
         c * ∫ z, p z ^ 2 * w z * (edp079P4Mode F k).phixx z.2 ∂rect T L -
         ∫ z, Vprime (u z) * (edp079P4Mode F k).phi z.2 ∂rect T L) / ρ)) := by
  let terminal := fun j =>
    if hj : k < s j then (a (s j)).dVelocity T ⟨k, hj⟩ else 0
  let initial := fun j =>
    ∫ x, V (s j) (0, x) * (edp079P4Mode F k).phi x ∂space L
  let initialLimit := ∫ x, u₁ x * (edp079P4Mode F k).phi x ∂space L
  let forceLimit :=
    ν * ∫ z, q z * (edp079P4Mode F k).phix z.2 ∂rect T L +
    γ * ∫ z, v z * (edp079P4Mode F k).phi z.2 ∂rect T L +
    ε * ∫ z, w z * (edp079P4Mode F k).phixx z.2 ∂rect T L +
    κ * ∫ z, p z * (edp079P4Mode F k).phi z.2 ∂rect T L +
    c * ∫ z, p z * w z ^ 2 * (edp079P4Mode F k).phix z.2 ∂rect T L +
    c * ∫ z, p z ^ 2 * w z * (edp079P4Mode F k).phixx z.2 ∂rect T L -
    ∫ z, Vprime (u z) * (edp079P4Mode F k).phi z.2 ∂rect T L
  obtain ⟨action, hAction, hForce⟩ :=
    EDP079P4ModalLimit.galerkin_force_primitive_tendsto F a M hT hVp k
  have hAction' : Tendsto action atTop (𝓝 forceLimit) := by
    simpa only [forceLimit] using hAction
  have hInitial : Tendsto initial atTop (𝓝 initialLimit) := by
    simpa only [initial, initialLimit] using
      edp079P4_initial_velocity_mode_tendsto F a (hL := hL)
        M.initialVelocityWeak k
  have hrelation : ∀ᶠ j in atTop, ρ * terminal j = ρ * initial j - action j := by
    have hs_atTop : Tendsto s atTop atTop := M.indices.tendsto_atTop
    filter_upwards
      [hs_atTop.eventually (eventually_ge_atTop (k + 1)), hForce] with j hj hforce
    have hjk : k < s j := by omega
    have hmode := mode_eq F k (s j) hjk
    have hcoeff := edp079P4_velocity_modal_coefficient
      (basis := F.finite (s j)) (a := a (s j)) ⟨k, hjk⟩ (0 : ℝ)
    rw [hmode] at hcoeff
    have hcoeff' : initial j = (a (s j)).dVelocity 0 ⟨k, hjk⟩ := by
      simpa only [initial, edp079P4VelocityField, edp079P4SpaceMeasure,
        intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc] using hcoeff
    have hbalance := edp079P4_galerkin_velocity_integrated_balance
      (basis := F.finite (s j)) (a := a (s j)) hL.le hVp
      (fun t ht i => M.galerkinSystem j t ht i)
      ((continuous_apply ⟨k, hjk⟩).comp (M.accelerationContinuous j)) T ⟨hT, le_rfl⟩
    have hbalance' :
        ρ * (a (s j)).dVelocity T ⟨k, hjk⟩ = ρ * initial j - action j := by
      calc
        _ = ρ * (a (s j)).dVelocity 0 ⟨k, hjk⟩ -
            ∫ t in (0 : ℝ)..T,
              edp079P4GalerkinModalForce (F.finite (s j)) (a (s j))
                ν γ ε κ c Vprime ⟨k, hjk⟩ t := hbalance
        _ = _ := by rw [← hcoeff', ← hforce hjk]
    simpa [terminal, hjk] using hbalance'
  have hscaled :
      Tendsto (fun j => ρ * terminal j) atTop
        (𝓝 (ρ * initialLimit - forceLimit)) := by
    have hright := (hInitial.const_mul ρ).sub hAction'
    have hright' : Tendsto (fun j => ρ * initial j - action j) atTop
        (𝓝 (ρ * initialLimit - forceLimit)) := by
      simpa only [mul_comm] using hright
    exact hright'.congr' (hrelation.mono fun _ h => h.symm)
  have hterminal := hscaled.div_const ρ
  have hseq : (fun j => ρ * terminal j / ρ) =ᶠ[atTop] terminal := by
    filter_upwards with j
    field_simp [hρ]
  have hterminal' := hterminal.congr' hseq
  have hlim : (ρ * initialLimit - forceLimit) / ρ =
      initialLimit - forceLimit / ρ := by
    field_simp [hρ]
  rw [hlim] at hterminal'
  simpa only [terminal, initialLimit, forceLimit] using hterminal'

/-- The integrated weak modal force is the space-time action of its seven
terms. This identifies the primitive in the terminal trace with the limit
already obtained from the Galerkin sequence. -/
theorem EDP079P4ModalLimit.modal_force_time_integral
    {hL : 0 < L} {ρ ν γ ε κ c : ℝ} {Vprime : ℝ → ℝ}
    {u₀ u₁ : Lp ℝ 2 (space L)} {s : ℕ → ℕ}
    {u p w v q : Lp ℝ 2 (rect T L)}
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (hT : 0 ≤ T) (k : ℕ) :
    ∫ t in (0 : ℝ)..T,
        edp079P4ModalForce ν γ ε κ c Vprime u p w v q (edp079P4Mode F k) t =
      ν * ∫ z, q z * (edp079P4Mode F k).phix z.2 ∂rect T L +
      γ * ∫ z, v z * (edp079P4Mode F k).phi z.2 ∂rect T L +
      ε * ∫ z, w z * (edp079P4Mode F k).phixx z.2 ∂rect T L +
      κ * ∫ z, p z * (edp079P4Mode F k).phi z.2 ∂rect T L +
      c * ∫ z, p z * w z ^ 2 * (edp079P4Mode F k).phix z.2 ∂rect T L +
      c * ∫ z, p z ^ 2 * w z * (edp079P4Mode F k).phixx z.2 ∂rect T L -
      ∫ z, Vprime (u z) * (edp079P4Mode F k).phi z.2 ∂rect T L := by
  let φ := edp079P4Mode F k
  let G (z : ℝ × ℝ) :=
    ν * (q z * φ.phix z.2) + γ * (v z * φ.phi z.2) +
    ε * (w z * φ.phixx z.2) + κ * (p z * φ.phi z.2) +
    (c * (p z * w z ^ 2 * φ.phix z.2) +
      c * (p z ^ 2 * w z * φ.phixx z.2) - Vprime (u z) * φ.phi z.2)
  have test {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Set.uIcc 0 L)) (r : ENNReal) :
      MemLp (fun z : ℝ × ℝ => ψ z.2) r (rect T L) :=
    (edp079P4_interval_memLp
      (by simpa only [Set.uIcc_of_le hL.le] using hψ) r).comp_snd (space T)
  have hq := (Lp.memLp q).integrable_mul (test φ.phix_continuousOn 2)
  have hv := (Lp.memLp v).integrable_mul (test φ.phi_continuousOn 2)
  have hw := (Lp.memLp w).integrable_mul (test φ.phixx_continuousOn 2)
  have hp := (Lp.memLp p).integrable_mul (test φ.phi_continuousOn 2)
  have hfirst := M.nonlinear.firstFlux.memLimit.integrable_mul
    (test φ.phix_continuousOn ⊤)
  have hsecond := M.nonlinear.secondFlux.memLimit.integrable_mul
    (test φ.phixx_continuousOn 2)
  have hpotential := M.nonlinear.potential.memLimit.integrable_mul
    (test φ.phi_continuousOn 2)
  have hG : Integrable G (rect T L) := ((((hq.const_mul ν).add (hv.const_mul γ)).add
    (hw.const_mul ε)).add (hp.const_mul κ)).add
      (((hfirst.const_mul c).add (hsecond.const_mul c)).sub hpotential)
  have hpoint (t : ℝ) :
      (∫ x, G (t, x) ∂space L) =
        edp079P4ModalForce ν γ ε κ c Vprime u p w v q φ t := by
    unfold edp079P4ModalForce
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      dsimp [G]
  have hpair := edp079P4_time_weight_pair
    (e := fun _ : ℝ => (1 : ℝ)) continuousOn_const hG
  have htime :
      ∫ t in (0 : ℝ)..T,
          edp079P4ModalForce ν γ ε κ c Vprime u p w v q φ t =
        ∫ z, G z ∂rect T L := by
    calc
      _ = ∫ t in (0 : ℝ)..T, ∫ x, G (t, x) ∂space L := by
        apply intervalIntegral.integral_congr
        intro t _
        exact hpoint t
      _ = _ := by
        have h := hpair.symm
        simpa only [one_mul, edp079P4SpaceMeasure, intervalIntegral.integral_of_le hT,
          ← integral_Icc_eq_integral_Ioc] using h
  have hsplit := edp079P4_integral_rest ν γ ε κ c hq hv hw hp hfirst hsecond hpotential
  calc
    _ = ∫ z, G z ∂rect T L := htime
    _ = _ := by
      have h := hsplit
      simp only [G, φ, Pi.mul_apply, edp079P3SpacetimeMeasure] at h ⊢
      linear_combination h

/-- Each fixed Galerkin terminal velocity moment converges to the terminal
value of the continuous modal representative of the weak solution. -/
theorem EDP079P4ModalLimit.terminal_velocity_trace_tendsto
    {hL : 0 < L} {ρ ν γ ε κ c : ℝ} {Vprime : ℝ → ℝ}
    {u₀ u₁ : Lp ℝ 2 (space L)} {s : ℕ → ℕ}
    {u p w v q : Lp ℝ 2 (rect T L)}
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (hT : 0 ≤ T) (hVp : Continuous Vprime) (hρ : 0 < ρ) (k : ℕ) :
    Tendsto
      (fun j => if hj : k < s j then (a (s j)).dVelocity T ⟨k, hj⟩ else 0)
      atTop (𝓝 (EDP079P4ModalLimit.velocityTraceValue F a M k)) := by
  let m := Classical.choose (M.velocityTrace k)
  have htrace := Classical.choose_spec (M.velocityTrace k)
  rcases htrace with ⟨hm, hm0, hmrepr, hmformula⟩
  have hforce := EDP079P4ModalLimit.modal_force_time_integral F a M hT k
  have hmterminal :
      m T =
        (∫ x, u₁ x * (edp079P4Mode F k).phi x ∂space L) -
        (ν * ∫ z, q z * (edp079P4Mode F k).phix z.2 ∂rect T L +
         γ * ∫ z, v z * (edp079P4Mode F k).phi z.2 ∂rect T L +
         ε * ∫ z, w z * (edp079P4Mode F k).phixx z.2 ∂rect T L +
         κ * ∫ z, p z * (edp079P4Mode F k).phi z.2 ∂rect T L +
         c * ∫ z, p z * w z ^ 2 * (edp079P4Mode F k).phix z.2 ∂rect T L +
         c * ∫ z, p z ^ 2 * w z * (edp079P4Mode F k).phixx z.2 ∂rect T L -
         ∫ z, Vprime (u z) * (edp079P4Mode F k).phi z.2 ∂rect T L) / ρ := by
    have h := hmformula T
    rw [intervalIntegral.integral_const_mul, hforce] at h
    simpa only [div_eq_mul_inv, mul_comm] using h
  have hterminal := EDP079P4ModalLimit.terminal_velocity_mode_tendsto
    F a M hT hVp hρ.ne' k
  rw [← hmterminal] at hterminal
  simpa only [EDP079P4ModalLimit.velocityTraceValue, m] using hterminal

/-- Every fixed finite sum of terminal modal kinetic energies converges to the
corresponding sum for the limiting modal trace. -/
theorem EDP079P4ModalLimit.terminal_velocity_finite_mode_sum_tendsto
    {hL : 0 < L} {ρ ν γ ε κ c : ℝ} {Vprime : ℝ → ℝ}
    {u₀ u₁ : Lp ℝ 2 (space L)} {s : ℕ → ℕ}
    {u p w v q : Lp ℝ 2 (rect T L)}
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (hT : 0 ≤ T) (hVp : Continuous Vprime) (hρ : 0 < ρ) (K : ℕ) :
    Tendsto
      (fun j => ∑ k ∈ Finset.range K,
        (if hj : k < s j then (a (s j)).dVelocity T ⟨k, hj⟩ else 0) ^ 2)
      atTop
      (𝓝 (∑ k ∈ Finset.range K,
        (EDP079P4ModalLimit.velocityTraceValue F a M k) ^ 2)) := by
  have hterm (k : ℕ) :
      Tendsto
        (fun j =>
          (if hj : k < s j then (a (s j)).dVelocity T ⟨k, hj⟩ else 0) ^ 2)
        atTop (𝓝 ((EDP079P4ModalLimit.velocityTraceValue F a M k) ^ 2)) := by
    exact (EDP079P4ModalLimit.terminal_velocity_trace_tendsto
      F a M hT hVp hρ k).pow 2
  have hsum (N : ℕ) :
      Tendsto
        (fun j => ∑ k ∈ Finset.range N,
          (if hj : k < s j then (a (s j)).dVelocity T ⟨k, hj⟩ else 0) ^ 2)
        atTop
        (𝓝 (∑ k ∈ Finset.range N,
          (EDP079P4ModalLimit.velocityTraceValue F a M k) ^ 2)) := by
    induction N with
    | zero =>
        simp
    | succ N ih =>
        simpa [Finset.sum_range_succ] using ih.add (hterm N)
  exact hsum K

/-- Every fixed finite set of limiting terminal velocity modes is bounded
from below by the asymptotic Galerkin kinetic energy. -/
theorem EDP079P4ModalLimit.terminal_velocity_finite_mode_energy_lower
    {hL : 0 < L} {ρ ν γ ε κ c : ℝ} {Vprime : ℝ → ℝ}
    {u₀ u₁ : Lp ℝ 2 (space L)} {s : ℕ → ℕ}
    {u p w v q : Lp ℝ 2 (rect T L)}
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (hT : 0 ≤ T) (hVp : Continuous Vprime) (hρ : 0 < ρ) (K : ℕ) :
    ∀ δ > 0, ∀ᶠ j in atTop,
      (∑ k ∈ Finset.range K,
        (EDP079P4ModalLimit.velocityTraceValue F a M k) ^ 2) - δ <
      ∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (F.finite (s j)).toGalerkinFamily
          (a (s j)) T x) ^ 2 := by
  classical
  intro δ hδ
  have hsum := EDP079P4ModalLimit.terminal_velocity_finite_mode_sum_tendsto
    F a M hT hVp hρ K
  filter_upwards [M.indices.tendsto_atTop.eventually (eventually_ge_atTop K),
    hsum.eventually (Ioi_mem_nhds (by linarith : _ - δ < _))] with j hj hclose
  have hsubset : Finset.range K ⊆ Finset.range (s j) := Finset.range_mono hj
  let f (k : ℕ) : ℝ :=
    (if hk : k < s j then (a (s j)).dVelocity T ⟨k, hk⟩ else 0) ^ 2
  have hle : (∑ k ∈ Finset.range K, f k) ≤ ∑ k ∈ Finset.range (s j), f k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (by intro k _ _; exact sq_nonneg _)
  have hparseval :
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (F.finite (s j)).toGalerkinFamily
          (a (s j)) T x) ^ 2) =
      ∑ i : Fin (s j), (a (s j)).dVelocity T i ^ 2 := by
    change (∫ x in (0 : ℝ)..L,
      (edp079GalerkinApproximation (F.finite (s j)).toGalerkinFamily
        ((a (s j)).dVelocity T) x) ^ 2) = _
    rw [edp079GalerkinApproximation_integral_sq_eq_massQuadraticForm]
    unfold edp079GalerkinMassQuadraticForm
    rw [(F.finite (s j)).mass_orthonormal]
    simp only [Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp [pow_two]
  have hrange : (∑ k ∈ Finset.range (s j), f k) =
      ∑ i : Fin (s j), (a (s j)).dVelocity T i ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range f]
    simp [f]
  rw [hparseval, ← hrange]
  exact lt_of_lt_of_le hclose hle

#print axioms EDP079P4ModalLimit.terminal_velocity_finite_mode_energy_lower

/-- Uniform physical kinetic energy at the Galerkin terminal times bounds every
finite sum of squared moments of the limiting terminal velocity trace. -/
theorem EDP079P4ModalLimit.terminal_velocity_finite_mode_energy_bound
    {hL : 0 < L} {ρ ν γ ε κ c : ℝ} {Vprime : ℝ → ℝ}
    {u₀ u₁ : Lp ℝ 2 (space L)} {s : ℕ → ℕ}
    {u p w v q : Lp ℝ 2 (rect T L)}
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (hT : 0 ≤ T) (hVp : Continuous Vprime) (hρ : 0 < ρ)
    (B : ℝ)
    (hV : ∀ j,
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (F.finite (s j)).toGalerkinFamily
          (a (s j)) T x) ^ 2) ≤ B)
    (K : ℕ) :
    (∑ k ∈ Finset.range K,
      (EDP079P4ModalLimit.velocityTraceValue F a M k) ^ 2) ≤ B := by
  classical
  let f (j k : ℕ) : ℝ :=
    (if hj : k < s j then (a (s j)).dVelocity T ⟨k, hj⟩ else 0) ^ 2
  have hkin (j : ℕ) :
      (∑ i : Fin (s j), (a (s j)).dVelocity T i ^ 2) ≤ B := by
    have h := hV j
    change (∫ x in (0 : ℝ)..L,
      (edp079GalerkinApproximation
        (F.finite (s j)).toGalerkinFamily
        ((a (s j)).dVelocity T) x) ^ 2) ≤ B at h
    rw [edp079GalerkinApproximation_integral_sq_eq_massQuadraticForm] at h
    unfold edp079GalerkinMassQuadraticForm at h
    rw [(F.finite (s j)).mass_orthonormal] at h
    simp only [Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
    simpa [pow_two] using h
  have hkin_range (j : ℕ) :
      (∑ k ∈ Finset.range (s j),
        if hk : k < s j then (a (s j)).dVelocity T ⟨k, hk⟩ ^ 2 else 0) ≤ B := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun k => if hk : k < s j then (a (s j)).dVelocity T ⟨k, hk⟩ ^ 2 else 0)]
    simpa using hkin j
  have hsum :
      Tendsto (fun j => ∑ k ∈ Finset.range K, f j k) atTop
        (𝓝 (∑ k ∈ Finset.range K,
          (EDP079P4ModalLimit.velocityTraceValue F a M k) ^ 2)) := by
    simpa [f] using
      (EDP079P4ModalLimit.terminal_velocity_finite_mode_sum_tendsto
        F a M hT hVp hρ K)
  have hs : Tendsto s atTop atTop := M.indices.tendsto_atTop
  have hbound : ∀ᶠ j in atTop, (∑ k ∈ Finset.range K, f j k) ≤ B := by
    filter_upwards [hs.eventually (eventually_ge_atTop K)] with j hj
    have hsub : Finset.range K ⊆ Finset.range (s j) :=
      Finset.range_mono hj
    have hle :
        (∑ k ∈ Finset.range K, f j k) ≤
          ∑ k ∈ Finset.range (s j), f j k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (by
          intro k hk _
          exact sq_nonneg _)
    have hsum_eq :
        (∑ k ∈ Finset.range (s j), f j k) =
          ∑ k ∈ Finset.range (s j),
            if hk : k < s j then (a (s j)).dVelocity T ⟨k, hk⟩ ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      have hks : k < s j := Finset.mem_range.mp hk
      simp [f, hks]
    exact hle.trans (hsum_eq ▸ hkin_range j)
  exact le_of_tendsto_of_tendsto hsum tendsto_const_nhds hbound

/-- The terminal modal trace has no infinite-frequency kinetic-energy
concentration: its squared modal coefficients form a summable series. -/
theorem EDP079P4ModalLimit.terminal_velocity_trace_square_summable
    {hL : 0 < L} {ρ ν γ ε κ c : ℝ} {Vprime : ℝ → ℝ}
    {u₀ u₁ : Lp ℝ 2 (space L)} {s : ℕ → ℕ}
    {u p w v q : Lp ℝ 2 (rect T L)}
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (hT : 0 ≤ T) (hVp : Continuous Vprime) (hρ : 0 < ρ)
    (B : ℝ)
    (hV : ∀ j,
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (F.finite (s j)).toGalerkinFamily
          (a (s j)) T x) ^ 2) ≤ B) :
    Summable (fun k =>
      (EDP079P4ModalLimit.velocityTraceValue F a M k) ^ 2) := by
  apply summable_of_sum_range_le
  · intro k
    exact sq_nonneg _
  · intro K
    exact EDP079P4ModalLimit.terminal_velocity_finite_mode_energy_bound
      F a M hT hVp hρ B hV K

/-- Parseval identifies the kinetic energy left after the first `K` modes with
the exact finite Galerkin tail. -/
theorem EDP079P4ModalLimit.terminal_velocity_energy_tail_identity
    {hL : 0 < L} {ρ ν γ ε κ c : ℝ} {Vprime : ℝ → ℝ}
    {u₀ u₁ : Lp ℝ 2 (space L)} {s : ℕ → ℕ}
    {u p w v q : Lp ℝ 2 (rect T L)}
    (_M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (j K : ℕ) (hK : K ≤ s j) :
    (∫ x in (0 : ℝ)..L,
      (edp079GalerkinFieldT (F.finite (s j)).toGalerkinFamily
        (a (s j)) T x) ^ 2) -
      ∑ k ∈ Finset.range K,
        (if hk : k < s j then (a (s j)).dVelocity T ⟨k, hk⟩ else 0) ^ 2 =
    ∑ k ∈ Finset.Ico K (s j),
        (if hk : k < s j then (a (s j)).dVelocity T ⟨k, hk⟩ else 0) ^ 2 := by
  let n := s j
  let f (k : ℕ) : ℝ :=
    if hk : k < n then (a n).dVelocity T ⟨k, hk⟩ ^ 2 else 0
  have hfull :
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (F.finite n).toGalerkinFamily
          (a n) T x) ^ 2) =
        ∑ i : Fin n, (a n).dVelocity T i ^ 2 := by
    change (∫ x in (0 : ℝ)..L,
      (edp079GalerkinApproximation (F.finite n).toGalerkinFamily
        ((a n).dVelocity T) x) ^ 2) = _
    rw [edp079GalerkinApproximation_integral_sq_eq_massQuadraticForm]
    unfold edp079GalerkinMassQuadraticForm
    rw [(F.finite n).mass_orthonormal]
    simp only [Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp [pow_two]
  have hfull_range :
      (∑ i : Fin n, (a n).dVelocity T i ^ 2) =
        ∑ k ∈ Finset.range n, f k := by
    rw [← Fin.sum_univ_eq_sum_range f]
    simp [f]
  have hlow_filter :
      (Finset.range n).filter (fun k => k < K) = Finset.range K := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have htail_filter :
      (Finset.range n).filter (fun k => K ≤ k) = Finset.Ico K n := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  have hlow :
      (∑ k ∈ Finset.range n, if k < K then f k else 0) =
        ∑ k ∈ Finset.range K,
          (if hk : k < n then (a n).dVelocity T ⟨k, hk⟩ else 0) ^ 2 := by
    rw [← Finset.sum_filter, hlow_filter]
    apply Finset.sum_congr rfl
    intro k hk
    simp [f]
  have htail :
      (∑ k ∈ Finset.range n, if K ≤ k then f k else 0) =
        ∑ k ∈ Finset.Ico K n,
          (if hk : k < n then (a n).dVelocity T ⟨k, hk⟩ else 0) ^ 2 := by
    rw [← Finset.sum_filter, htail_filter]
    apply Finset.sum_congr rfl
    intro k hk
    simp [f, (Finset.mem_Ico.mp hk).2]
  have hsplit :
      (∑ k ∈ Finset.range n, f k) =
        (∑ k ∈ Finset.range n, if k < K then f k else 0) +
          ∑ k ∈ Finset.range n, if K ≤ k then f k else 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases h : k < K
    · simp [h, Nat.not_le.mpr h]
    · have h' : K ≤ k := Nat.le_of_not_gt h
      simp [h, h']
  have hdecomp :
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (F.finite n).toGalerkinFamily
          (a n) T x) ^ 2) =
        (∑ k ∈ Finset.range K,
          (if hk : k < n then (a n).dVelocity T ⟨k, hk⟩ else 0) ^ 2) +
          ∑ k ∈ Finset.Ico K n,
              (if hk : k < n then (a n).dVelocity T ⟨k, hk⟩ else 0) ^ 2 := by
    rw [hfull, hfull_range, hsplit, hlow, htail]
  dsimp only [n] at hdecomp ⊢
  linarith

/-- Recovery of the total terminal kinetic energy by the modal trace excludes
uniform high-frequency energy concentration along the extracted subsequence. -/
theorem EDP079P4ModalLimit.terminal_velocity_tail_vanishes_of_energy_recovery
    {hL : 0 < L} {ρ ν γ ε κ c : ℝ} {Vprime : ℝ → ℝ}
    {u₀ u₁ : Lp ℝ 2 (space L)} {s : ℕ → ℕ}
    {u p w v q : Lp ℝ 2 (rect T L)}
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (hT : 0 ≤ T) (hVp : Continuous Vprime) (hρ : 0 < ρ)
    (B : ℝ)
    (hV : ∀ j,
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (F.finite (s j)).toGalerkinFamily
          (a (s j)) T x) ^ 2) ≤ B)
    {A : ℝ}
    (henergy : Tendsto
      (fun j => ∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (F.finite (s j)).toGalerkinFamily
          (a (s j)) T x) ^ 2) atTop (𝓝 A))
    (hsat :
      ∑' k, (EDP079P4ModalLimit.velocityTraceValue F a M k) ^ 2 = A) :
    ∀ ε > 0, ∃ K N, ∀ j ≥ N,
      ∑ k ∈ Finset.Ico K (s j),
        (if hk : k < s j then (a (s j)).dVelocity T ⟨k, hk⟩ else 0) ^ 2 < ε := by
  have htraceSummable :=
    EDP079P4ModalLimit.terminal_velocity_trace_square_summable
      F a M hT hVp hρ B hV
  have hpartial :
      Tendsto
        (fun K => ∑ k ∈ Finset.range K,
          (EDP079P4ModalLimit.velocityTraceValue F a M k) ^ 2)
        atTop (𝓝 A) := by
    simpa only [hsat] using htraceSummable.tendsto_sum_tsum_nat
  have htail :
      Tendsto
        (fun K => A - ∑ k ∈ Finset.range K,
          (EDP079P4ModalLimit.velocityTraceValue F a M k) ^ 2)
        atTop (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℕ => A) atTop (𝓝 A) :=
      tendsto_const_nhds
    simpa only [sub_self] using hconst.sub hpartial
  intro ε hε
  let δ := ε / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδε : 4 * δ = ε := by dsimp [δ]; ring
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htail δ hδ
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (EDP079P4ModalLimit.terminal_velocity_finite_mode_sum_tendsto
      F a M hT hVp hρ K) δ hδ
  obtain ⟨Nenergy, hNenergy⟩ :=
    Metric.tendsto_atTop.mp henergy δ hδ
  have hs : Tendsto s atTop atTop := M.indices.tendsto_atTop
  obtain ⟨Ndim, hNdim⟩ :=
    Filter.eventually_atTop.1 (hs.eventually (eventually_ge_atTop K))
  have hKclose :
      |A - ∑ k ∈ Finset.range K,
        (EDP079P4ModalLimit.velocityTraceValue F a M k) ^ 2| < δ := by
    simpa only [Real.dist_eq, sub_zero] using hK K (le_refl K)
  refine ⟨K, max N (max Ndim Nenergy), ?_⟩
  intro j hj
  have hjN : N ≤ j := le_trans (le_max_left _ _) hj
  have hjdim : Ndim ≤ j :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hj
  have hjenergy : Nenergy ≤ j :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hj
  have hKj : K ≤ s j := hNdim j hjdim
  have hprefixClose :
      |(∑ k ∈ Finset.range K,
          (if hk : k < s j then (a (s j)).dVelocity T ⟨k, hk⟩ else 0) ^ 2) -
        (∑ k ∈ Finset.range K,
          (EDP079P4ModalLimit.velocityTraceValue F a M k) ^ 2)| < δ := by
    simpa only [Real.dist_eq] using hN j hjN
  have henergyClose :
      |(∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (F.finite (s j)).toGalerkinFamily
          (a (s j)) T x) ^ 2) - A| < δ := by
    simpa only [Real.dist_eq] using hNenergy j hjenergy
  have hbudget :
      A - ∑ k ∈ Finset.range K,
        (EDP079P4ModalLimit.velocityTraceValue F a M k) ^ 2 < δ :=
    (abs_lt.mp hKclose).2
  have hprefix :
      (∑ k ∈ Finset.range K,
        (EDP079P4ModalLimit.velocityTraceValue F a M k) ^ 2) -
        ∑ k ∈ Finset.range K,
          (if hk : k < s j then (a (s j)).dVelocity T ⟨k, hk⟩ else 0) ^ 2 < δ :=
    by linarith [(abs_lt.mp hprefixClose).1]
  have hsplit :
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (F.finite (s j)).toGalerkinFamily
          (a (s j)) T x) ^ 2) -
        ∑ k ∈ Finset.range K,
          (if hk : k < s j then (a (s j)).dVelocity T ⟨k, hk⟩ else 0) ^ 2 =
      ((∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (F.finite (s j)).toGalerkinFamily
            (a (s j)) T x) ^ 2) - A) +
          (A - ∑ k ∈ Finset.range K,
          (EDP079P4ModalLimit.velocityTraceValue F a M k) ^ 2) +
        ((∑ k ∈ Finset.range K,
          (EDP079P4ModalLimit.velocityTraceValue F a M k) ^ 2) -
          ∑ k ∈ Finset.range K,
            (if hk : k < s j then (a (s j)).dVelocity T ⟨k, hk⟩ else 0) ^ 2) := by
    ring
  have hgap :
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (F.finite (s j)).toGalerkinFamily
          (a (s j)) T x) ^ 2) -
        ∑ k ∈ Finset.range K,
          (if hk : k < s j then (a (s j)).dVelocity T ⟨k, hk⟩ else 0) ^ 2 < ε := by
    rw [hsplit]
    have henergyUpper :
        (∫ x in (0 : ℝ)..L,
          (edp079GalerkinFieldT (F.finite (s j)).toGalerkinFamily
            (a (s j)) T x) ^ 2) - A < δ :=
      (abs_lt.mp henergyClose).2
    linarith [hδε, henergyUpper, hbudget, (abs_lt.mp hprefixClose).1]
  rw [EDP079P4ModalLimit.terminal_velocity_energy_tail_identity
    F a M j K hKj] at hgap
  exact hgap


/-- P2, virial smallness and convergence of the initial data imply the
eight-term modal equation. Neither dissipation nor residual convergence is assumed. -/
theorem edp079P4_modal_of_virial_smallness_on_interval (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c B K : ℝ} (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ)
    {pot Vprime : ℝ → ℝ} (hPot : ∀ y, HasDerivAt pot (-Vprime y) y) (hVp : Continuous Vprime)
    (hsys : ∀ n t, t ∈ Set.Icc (0 : ℝ) T → ∀ k : Fin n,
      edp079GalerkinTrajectoryModeResidual (F.finite n).toGalerkinFamily
        (a n) ρ ν γ ε κ c Vprime t k = 0)
    (ha : ∀ n, Continuous (a n).dAcceleration)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField F a n (t,x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T → (∫ x in (0 : ℝ)..L, V n (t,x) ^ 2) ≤ K)
    (hsmall : 4 * |c| * L * B * edp079VirialA2Constant < ε)
    {u₀ u₁ : Lp ℝ 2 (space L)}
    (h₀ : EDP079P4WeakLimit (space L) (fun n x => U n (0,x)) u₀)
    (h₁ : EDP079P4WeakLimit (space L) (fun n x => V n (0,x)) u₁) :
    ∃ (s : ℕ → ℕ) (u p w v q : Lp ℝ 2 (rect T L)),
      EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q := by
  obtain ⟨⟨_, _, hX⟩, _, hD⟩ :=
    edp079Virial_exists_BT_and_dissipation_on_interval F a hL hT hρ hν hγ hPot hVp
      hsys ha hB hK hsmall
  obtain ⟨s, u, p, w, hs, hu, hp, hw, hid⟩ :=
    edp079P3_identified_subsequence_of_P2_and_integrated_bound hL.le hT F a hB hK hX
  obtain ⟨m, v, q, hm, hv, hq⟩ := edp079P4_weak_time_fields F a hT hL.le s hK hD
  let S := s ∘ m
  have hS : StrictMono S := hs.comp hm
  have hu' := hu.comp hm.tendsto_atTop
  have hp' := hp.comp hm.tendsto_atTop
  have hw' := hw.comp hm.tendsto_atTop
  have h₀' : EDP079P4WeakLimit (space L) (fun j x => U (S j) (0,x)) u₀ :=
    fun ψ hψ => (h₀ ψ hψ).comp hS.tendsto_atTop
  have h₁' : EDP079P4WeakLimit (space L) (fun j x => V (S j) (0,x)) u₁ :=
    fun ψ hψ => (h₁ ψ hψ).comp hS.tendsto_atTop
  have hpu := EDP079P4WeakLimit.of_strong (fun j => edp079P3DisplacementField_memLp F a T (S j)) hu'
  have hpp := EDP079P4WeakLimit.of_strong (fun j => edp079P3SlopeField_memLp F a T (S j)) hp'
  have hpw := EDP079P4WeakLimit.of_strong (fun j => edp079P3CurvatureField_memLp hL.le F a T (S j)) hw'
  have hn := edp079P4_nonlinear_of_P3 hL F a (s := S) hVp.continuousOn hB hu' hp' hw'
  obtain ⟨hut, hpt, hvx⟩ := edp079P4_time_identification F a hT hL.le hpu hpp hv hq h₀'
  have he := edp079P4_modal_weak_identity_on_interval
    F a hS hT hL.le ρ ν γ ε κ c hVp hsys hpp hpw hv hq hn h₁'
  refine ⟨S, u, p, w, v, q, hS, h₁',
    (fun j t ht i => hsys (S j) t ht i), (fun j => ha (S j)),
    hu', hp', hw', hv, hq, hid, hut, hpt, hvx,
    fun k => edp079P4_modal_velocity_trace hT hL.le hρ (edp079P4Mode F k) hn.firstFlux.memLimit
      hn.secondFlux.memLimit hn.potential.memLimit (fun η => he η k), ?_, he, hn⟩
  intro k
  obtain ⟨hc, hzero, hptwise⟩ := edp079P4_modal_displacement_moment_limit F a hL.le hS h₀' hv k
  exact ⟨hc, hzero, hptwise, displacement_moment_ae F a hL hB hu'
    (by simpa only [Set.uIcc_of_le hL.le] using (edp079P4Mode F k).phi_continuousOn) hptwise⟩

/-- Modal compactness under the global Galerkin system. -/
theorem edp079P4_modal_of_virial_smallness (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c B K : ℝ} (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ)
    {pot Vprime : ℝ → ℝ} (hPot : ∀ y, HasDerivAt pot (-Vprime y) y) (hVp : Continuous Vprime)
    (hsys : ∀ n, EDP079GalerkinTrajectorySystem (F.finite n).toGalerkinFamily (a n) ρ ν γ ε κ c Vprime)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField F a n (t,x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T → (∫ x in (0 : ℝ)..L, V n (t,x) ^ 2) ≤ K)
    (hsmall : 4 * |c| * L * B * edp079VirialA2Constant < ε)
    {u₀ u₁ : Lp ℝ 2 (space L)}
    (h₀ : EDP079P4WeakLimit (space L) (fun n x => U n (0,x)) u₀)
    (h₁ : EDP079P4WeakLimit (space L) (fun n x => V n (0,x)) u₁) :
    ∃ (s : ℕ → ℕ) (u p w v q : Lp ℝ 2 (rect T L)),
      EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q :=
  edp079P4_modal_of_virial_smallness_on_interval F a hL hT hρ hν hγ hPot hVp
    (fun n t _ => hsys n t)
    (fun n => edp079GalerkinTrajectory_acceleration_continuous_of_system
      (F.finite n).toEDP079IntervalIndependentGalerkinFamily
      hL ρ ν γ ε κ c Vprime hρ.ne' hVp (a n) (hsys n))
    hB hK hsmall h₀ h₁

end Fields

/-- Square-integrable space-time fields have square-integrable spatial slices a.e. -/
theorem edp079P4_memLp_slices {T L : ℝ} {b : ℝ × ℝ → ℝ} (hb : MemLp b 2 (rect T L)) :
    ∀ᵐ t ∂space T, MemLp (fun x => b (t,x)) 2 (space L) := by
  have : IsFiniteMeasure (rect T L) := by unfold edp079P3SpacetimeMeasure; infer_instance
  filter_upwards [(hb.integrable (by norm_num)).prod_right_ae, hb.integrable_sq.prod_right_ae] with t hs hsq
  exact (memLp_two_iff_integrable_sq hs.aestronglyMeasurable).2 hsq

end EDP079

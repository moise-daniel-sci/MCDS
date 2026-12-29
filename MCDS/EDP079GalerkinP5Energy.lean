module

public import MCDS.EDP079GalerkinP4WeakSolution

/-! # Weighted energy and dissipation of the EDP 079 weak limit

The transport work has no sign. The spatial energy converges strongly;
only kinetic energy and the two dissipations use weak lower semicontinuity.
Initial energy recovery is separate from the weak initial traces in P4.
-/

@[expose] public section

open Filter Topology MeasureTheory
open scoped Real InnerProductSpace

namespace EDP079

local notation "space" => edp079P4SpaceMeasure
local notation "rect" => edp079P3SpacetimeMeasure

section Measure

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem strong_mul {r l k : ENNReal} [Fact (1 ≤ r)] [Fact (1 ≤ l)] [Fact (1 ≤ k)]
    [ENNReal.HolderTriple r l k] {f g : ℕ → Ω → ℝ} {a b : Ω → ℝ}
    (hf : EDP079P4StrongLimit μ r f a) (hg : EDP079P4StrongLimit μ l g b) :
    EDP079P4StrongLimit μ k (fun n z => f n z * g n z) (fun z => a z * b z) := by
  let B := (ContinuousLinearMap.mul ℝ ℝ).holderL μ r l k
  have rep {x y : Ω → ℝ} (hx : MemLp x r μ) (hy : MemLp y l μ) :
      ⇑(B (hx.toLp _) (hy.toLp _)) =ᵐ[μ] fun z => x z * y z :=
    ((ContinuousLinearMap.mul ℝ ℝ).coeFn_holder _ _).trans (hx.coeFn_toLp.mul hy.coeFn_toLp)
  exact EDP079P4StrongLimit.of_Lp (edp079_tendsto_continuous_bilinear B _ _ _ _
    hf.tendsto_toLp hg.tendsto_toLp) (fun n => rep (hf.memSeq n) (hg.memSeq n)) (rep hf.memLimit hg.memLimit)

private theorem strong_const {r : ENNReal} {a : Ω → ℝ} (ha : MemLp a r μ) :
    EDP079P4StrongLimit μ r (fun _ => a) a :=
  ⟨fun _ => ha, ha, by simp⟩

private theorem strong_sq {f : ℕ → Ω → ℝ} {a : Ω → ℝ} (hf : EDP079P4StrongLimit μ 2 f a) :
    EDP079P4StrongLimit μ 1 (fun n z => f n z ^ 2) (fun z => a z ^ 2) := by
  simpa only [pow_two] using strong_mul (k := 1) hf hf

/-- The spatial energy terms converge separately, including for negative `c`.
The second induration flux is paired with the strongly convergent curvature. -/
theorem edp079P5_spatial_energy_convergence [IsFiniteMeasure μ]
    {uN pN wN : ℕ → Ω → ℝ} {u p w : Ω → ℝ} {P : ℝ → ℝ} {R : ℝ}
    (hu : EDP079P4StrongLimit μ 2 uN u) (hw : EDP079P4StrongLimit μ 2 wN w)
    (hflux : EDP079P4StrongLimit μ 2 (fun n z => pN n z ^ 2 * wN n z) (fun z => p z ^ 2 * w z))
    (hR : 0 ≤ R) (hP : ContinuousOn P (Set.Icc (-R) R)) (hb : ∀ n, ∀ᵐ z ∂μ, |uN n z| ≤ R) :
    EDP079P4StrongLimit μ 1 (fun n z => wN n z ^ 2) (fun z => w z ^ 2) ∧
    EDP079P4StrongLimit μ 1 (fun n z => pN n z ^ 2 * wN n z ^ 2) (fun z => p z ^ 2 * w z ^ 2) ∧
    EDP079P4StrongLimit μ 2 (fun n z => P (uN n z)) (fun z => P (u z)) := by
  exact ⟨strong_sq hw, by simpa only [pow_two, mul_assoc] using strong_mul (k := 1) hflux hw,
    edp079P4_potential_tendsto hR hP hu hb⟩

/-- A convergent lower bound for each weighted square. This formulation
allows several liminfs to be taken together without subtracting liminfs. -/
theorem edp079P5_weighted_square_minorant {f : ℕ → Ω → ℝ} {v : Lp ℝ 2 μ} {b : Ω → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hv : EDP079P4WeakLimit μ f v)
    (hb : MemLp b ⊤ μ) (hpos : ∀ᵐ z ∂μ, 0 ≤ b z) :
    ∃ m : ℕ → ℝ, Tendsto m atTop (𝓝 (∫ z, b z * v z ^ 2 ∂μ)) ∧
      ∀ n, m n ≤ ∫ z, b z * f n z ^ 2 ∂μ := by
  let test := fun z => b z * v z
  have ht : MemLp test 2 μ := hb.mul (Lp.memLp v)
  let A := ∫ z, b z * v z ^ 2 ∂μ
  have eqn : (∫ z, v z * test z ∂μ) = A := by
    dsimp [A, test]; congr 1; funext z; ring
  refine ⟨fun n => 2 * (∫ z, f n z * test z ∂μ) - A, ?_, fun n => ?_⟩
  · have h := ((hv test ht).const_mul 2).sub_const A
    rwa [eqn, show 2 * A - A = A by ring] at h
  · have hi (g : Ω → ℝ) (hg : MemLp g 2 μ) : Integrable (fun z => b z * g z ^ 2) μ :=
      hb.integrable_mul (memLp_one_iff_integrable.2 hg.integrable_sq)
    dsimp only [A]
    have hft : Integrable (fun z => f n z * test z) μ := (hf n).integrable_mul ht
    rw [← integral_const_mul, ← integral_sub (hft.const_mul 2) (hi _ (Lp.memLp v))]
    apply integral_mono_ae ((hft.const_mul 2).sub (hi _ (Lp.memLp v))) (hi _ (hf n))
    filter_upwards [hpos] with z hz
    change 2 * (f n z * (b z * v z)) - b z * v z ^ 2 ≤ b z * f n z ^ 2
    nlinarith only [mul_nonneg hz (sq_nonneg (f n z - v z))]

/-- Weak lower semicontinuity for nonnegative essentially bounded measurable
weights, including indicators. Extended nonnegative reals avoid a boundedness
side condition on the real `liminf`. -/
theorem edp079P5_weighted_square_lsc {f : ℕ → Ω → ℝ} {v : Lp ℝ 2 μ} {b : Ω → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hv : EDP079P4WeakLimit μ f v)
    (hb : MemLp b ⊤ μ) (hpos : ∀ᵐ z ∂μ, 0 ≤ b z) :
    ENNReal.ofReal (∫ z, b z * v z ^ 2 ∂μ) ≤ liminf (fun n => ENNReal.ofReal (∫ z, b z * f n z ^ 2 ∂μ)) atTop := by
  obtain ⟨m, hm, hle⟩ := edp079P5_weighted_square_minorant hf hv hb hpos
  rw [← (ENNReal.tendsto_ofReal hm).liminf_eq]
  exact liminf_le_liminf (.of_forall fun n => ENNReal.ofReal_le_ofReal (hle n))

private theorem weak_strong_pair {f g : ℕ → Ω → ℝ} {v : Lp ℝ 2 μ} {p : Ω → ℝ} {C : ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hC : ∀ n, ‖(hf n).toLp _‖ ≤ C)
    (hv : EDP079P4WeakLimit μ f v) (hg : EDP079P4StrongLimit μ 2 g p) :
    Tendsto (fun n => ∫ z, f n z * g n z ∂μ) atTop (𝓝 (∫ z, v z * p z ∂μ)) := by
  let d n := g n - p
  have hd (n) : MemLp (d n) 2 μ := (hg.memSeq n).sub hg.memLimit
  have hnorm : Tendsto (fun n => ‖(hd n).toLp _‖) atTop (𝓝 0) := by
    simpa only [dist_eq_norm, ← MemLp.toLp_sub] using tendsto_iff_dist_tendsto_zero.1 hg.tendsto_toLp
  have hpair (n) : ⟪(hf n).toLp _, (hd n).toLp _⟫_ℝ = ∫ z, f n z * d n z ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hf n).coeFn_toLp, (hd n).coeFn_toLp] with z hz hz'
    simp only [Real.inner_apply, hz, hz']
  have hzero : Tendsto (fun n => ∫ z, f n z * d n z ∂μ) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_) (by simpa only [mul_zero] using hnorm.const_mul C)
    rw [← hpair, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))
  have h := hzero.add (hv p hg.memLimit)
  rw [zero_add] at h
  apply h.congr
  intro n
  rw [← integral_add (f := fun z => f n z * d n z) (g := fun z => f n z * p z)
    ((hf n).integrable_mul (hd n)) ((hf n).integrable_mul hg.memLimit)]
  congr 1; funext z; dsimp [d]; ring

/-- A fixed bounded weight may also multiply the strongly convergent factor. -/
theorem EDP079P4WeakLimit.weighted_work {f g : ℕ → Ω → ℝ} {v : Lp ℝ 2 μ} {p b : Ω → ℝ} {C : ℝ}
    (hv : EDP079P4WeakLimit μ f v) (hf : ∀ n, MemLp (f n) 2 μ) (hC : ∀ n, ‖(hf n).toLp _‖ ≤ C)
    (hg : EDP079P4StrongLimit μ 2 g p) (hb : MemLp b ⊤ μ) :
    Tendsto (fun n => ∫ z, f n z * (b z * g n z) ∂μ) atTop (𝓝 (∫ z, v z * (b z * p z) ∂μ)) :=
  weak_strong_pair hf hC hv (strong_mul (k := 2) (strong_const hb) hg)

end Measure

variable {T L : ℝ}

/-- `η(T)=0`; `η` weights dissipation and `-η'` weights energy. -/
structure EDP079P5EnergyTest (T : ℝ) extends EDP079P4TimeTest T where
  nonneg : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ eta t
  nonpos_deriv : ∀ t ∈ Set.Icc (0 : ℝ) T, eta' t ≤ 0

/-- Any continuous nonnegative averaging weight yields an admissible test:
`η(s) = ∫_s^T ψ(t) dt`, `-η' = ψ`. -/
noncomputable def edp079P5EnergyTestOfWeight (ψ : ℝ → ℝ) (hψ : Continuous ψ)
    (hp : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ ψ t) : EDP079P5EnergyTest T where
  eta t := ∫ r in t..T, ψ r
  eta' t := -ψ t
  hc := fun t _ => (intervalIntegral.integral_hasDerivAt_left (hψ.intervalIntegrable t T)
    hψ.aestronglyMeasurable.stronglyMeasurableAtFilter hψ.continuousAt).continuousAt.continuousWithinAt
  hdc := hψ.neg.continuousOn
  deriv t _ := intervalIntegral.integral_hasDerivAt_left (hψ.intervalIntegrable t T)
    hψ.aestronglyMeasurable.stronglyMeasurableAtFilter hψ.continuousAt
  zero_T := by simp
  nonneg t ht := intervalIntegral.integral_nonneg ht.2 (fun r hr => hp r ⟨ht.1.trans hr.1, hr.2⟩)
  nonpos_deriv t ht := neg_nonpos.2 (hp t ht)

noncomputable def edp079P5Pair {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (b f : Ω → ℝ) :=
  ∫ z, b z * f z ∂μ

noncomputable def edp079P5Energy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (b : Ω → ℝ) (ρ ε c : ℝ) (P : ℝ → ℝ) (u p w v : Ω → ℝ) :=
  ρ / 2 * edp079P5Pair μ b (fun z => v z ^ 2) + ε / 2 * edp079P5Pair μ b (fun z => w z ^ 2) +
    c / 2 * edp079P5Pair μ b (fun z => p z ^ 2 * w z ^ 2) + edp079P5Pair μ b (fun z => P (u z))

noncomputable def edp079P5DissipationWork {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (b : Ω → ℝ) (ν γ κ : ℝ) (p v q : Ω → ℝ) :=
  ν * edp079P5Pair μ b (fun z => q z ^ 2) + γ * edp079P5Pair μ b (fun z => v z ^ 2) +
    κ * edp079P5Pair μ b (fun z => p z * v z)

private theorem split_three {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {b f g h : Ω → ℝ}
    (A B C : ℝ) (hf : Integrable (fun z => b z * f z) μ) (hg : Integrable (fun z => b z * g z) μ)
    (hh : Integrable (fun z => b z * h z) μ) :
    (∫ z, b z * (A * f z + B * g z + C * h z) ∂μ) =
      A * edp079P5Pair μ b f + B * edp079P5Pair μ b g + C * edp079P5Pair μ b h := by
  simp_rw [mul_add, mul_left_comm (b _) A, mul_left_comm (b _) B, mul_left_comm (b _) C]
  rw [integral_add (f := fun z => A * (b z * f z) + B * (b z * g z)) ((hf.const_mul A).add (hg.const_mul B)) (hh.const_mul C),
    integral_add (hf.const_mul A) (hg.const_mul B)]
  simp only [edp079P5Pair, integral_const_mul]

private theorem split_energy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {b : Ω → ℝ}
    (ρ ε c : ℝ) {P : ℝ → ℝ} {u p w v : Ω → ℝ}
    (hv : Integrable (fun z => b z * v z ^ 2) μ) (hw : Integrable (fun z => b z * w z ^ 2) μ)
    (hi : Integrable (fun z => b z * (p z ^ 2 * w z ^ 2)) μ) (hP : Integrable (fun z => b z * P (u z)) μ) :
    (∫ z, b z * (ρ / 2 * v z ^ 2 + ε / 2 * w z ^ 2 + c / 2 * (p z ^ 2 * w z ^ 2) + P (u z)) ∂μ) =
      edp079P5Energy μ b ρ ε c P u p w v := by
  have h3 : Integrable (fun z => b z * (ρ / 2 * v z ^ 2 + ε / 2 * w z ^ 2 + c / 2 * (p z ^ 2 * w z ^ 2))) μ := by
    simp_rw [mul_add, mul_left_comm (b _) (ρ / 2), mul_left_comm (b _) (ε / 2), mul_left_comm (b _) (c / 2)]
    exact ((hv.const_mul _).add (hw.const_mul _)).add (hi.const_mul _)
  simp_rw [mul_add (b _) (_ + _ + _) (P _)]
  rw [integral_add h3 hP, split_three _ _ _ hv hw hi]
  rfl

section Finite

variable (F : EDP079SpectralEigenGalerkinFamily L) (a : ∀ n, EDP079GalerkinTrajectory n)
local notation "U" => edp079P3DisplacementField F a
local notation "S" => edp079P3SlopeField F a
local notation "W" => edp079P3CurvatureField F a
local notation "V" => edp079P4VelocityField F a
local notation "Q" => edp079P4VelocityXField F a
local notation "cyl" => rect T L
local notation "box" => Set.prod (Set.Icc (0 : ℝ) T) (Set.Icc (0 : ℝ) L)

theorem edp079P5_fields_continuousOn (hL : 0 ≤ L) (n : ℕ) :
    ContinuousOn (U n) box ∧ ContinuousOn (S n) box ∧ ContinuousOn (W n) box ∧
      ContinuousOn (V n) box ∧ ContinuousOn (Q n) box := by
  let B := (F.finite n).toGalerkinFamily
  have hd (i : Fin n) : ContinuousOn (fun t => (a n).d t i) (Set.Icc 0 T) :=
    fun t _ => ((a n).hasDerivAt_d t i).continuousAt.continuousWithinAt
  have hv (i : Fin n) : ContinuousOn (fun t => (a n).dVelocity t i) (Set.Icc 0 T) :=
    fun t _ => ((a n).hasDerivAt_dVelocity t i).continuousAt.continuousWithinAt
  have hc (i) := (B.mode i).phi_continuousOn
  have hx (i) := (B.mode i).phix_continuousOn
  have hxx (i) := (B.mode i).phixx_continuousOn
  simp only [Set.uIcc_of_le hL] at hc hx hxx
  exact ⟨edp079GalerkinModeSum_continuousOn _ _ hd hc, edp079GalerkinModeSum_continuousOn _ _ hd hx,
    edp079GalerkinModeSum_continuousOn _ _ hd hxx, edp079GalerkinModeSum_continuousOn _ _ hv hc,
    edp079GalerkinModeSum_continuousOn _ _ hv hx⟩

private theorem box_int {f : ℝ × ℝ → ℝ} (h : ContinuousOn f box) : Integrable f cyl := by
  rw [edp079P3SpacetimeMeasure, Measure.prod_restrict]
  exact h.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

/-- The exact weighted balance at finite dimension. Nothing is discarded,
including the transport term. -/
theorem edp079P5_finite_energy_balance_on_interval (n : ℕ) (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c : ℝ} (_hρ : ρ ≠ 0) {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hVp : Continuous Vprime)
    (hs : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ k : Fin n,
      edp079GalerkinTrajectoryModeResidual (F.finite n).toGalerkinFamily
        (a n) ρ ν γ ε κ c Vprime t k = 0)
    (ha : Continuous (a n).dAcceleration)
    (η : EDP079P5EnergyTest T) :
    edp079P5Energy cyl (fun z => -η.eta' z.1) ρ ε c P (U n) (S n) (W n) (V n) +
      edp079P5DissipationWork cyl (fun z => η.eta z.1) ν γ κ (S n) (V n) (Q n) =
      η.eta 0 * edp079GalerkinEnergy (F.finite n).toGalerkinFamily (a n) ρ ε c P 0 := by
  let E := edp079GalerkinEnergy (F.finite n).toGalerkinFamily (a n) ρ ε c P
  let e (z : ℝ × ℝ) := ρ / 2 * V n z ^ 2 + ε / 2 * W n z ^ 2 + c / 2 * (S n z ^ 2 * W n z ^ 2) + P (U n z)
  let d (z : ℝ × ℝ) := ν * Q n z ^ 2 + γ * V n z ^ 2 + κ * (S n z * V n z)
  have hcP : Continuous P := continuous_iff_continuousAt.2 fun y => (hP y).continuousAt
  obtain ⟨hu, hp, hw, hv, hq⟩ := edp079P5_fields_continuousOn (T := T) F a hL.le n
  have he : ContinuousOn e box := by dsimp [e]; fun_prop
  have hd : ContinuousOn d box := by dsimp [d]; fun_prop
  have timeC {b : ℝ → ℝ} (hb : ContinuousOn b (Set.Icc 0 T)) :
      ContinuousOn (fun z : ℝ × ℝ => b z.1) box := hb.comp continuous_fst.continuousOn fun _ hz => hz.1
  have hed := timeC η.hdc.neg
  have het := timeC η.hc
  have e_eq (t : ℝ) : (∫ x, e (t,x) ∂space L) = E t := by
    simp only [E, edp079GalerkinEnergy, edp079ExactEnergyDensity, intervalIntegral.integral_of_le hL.le,
      ← integral_Icc_eq_integral_Ioc, e, mul_assoc, edp079P4SpaceMeasure]
    rfl
  have derivE (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :=
    edp079GalerkinEnergyIntegralPath_hasDerivAt_of_mode_residual_at t hL.le
      (F.finite n).toGalerkinFamily (a n) ρ ν γ ε κ c P Vprime hP hVp
      (hs t ht) (fun j => ((continuous_apply j).comp ha).continuousOn)
  have rate (t : ℝ) (ht : t ∈ Set.Icc 0 T) : HasDerivAt E (-(∫ x, d (t,x) ∂space L)) t := by
    have sl {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g box) : Integrable (fun x => g (t,x)) (space L) :=
      (hg.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨ht,hx⟩)).integrableOn_compact isCompact_Icc
    have h := split_three (μ := space L) (b := fun _ => 1) ν γ κ
      (f := fun x => Q n (t,x) ^ 2) (g := fun x => V n (t,x) ^ 2) (h := fun x => S n (t,x) * V n (t,x))
      (by simp only [one_mul]; exact sl (hq.pow 2)) (by simp only [one_mul]; exact sl (hv.pow 2))
      (by simp only [one_mul]; exact sl (hp.mul hv))
    simp only [one_mul, edp079P5Pair] at h
    dsimp only [d]; rw [h, add_assoc]
    have hh : HasDerivAt E (-(ν * (∫ x in (0 : ℝ)..L, Q n (t,x) ^ 2) +
        (γ * (∫ x in (0 : ℝ)..L, V n (t,x) ^ 2) + κ * ∫ x in (0 : ℝ)..L, S n (t,x) * V n (t,x)))) t := derivE t ht
    simpa only [intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc, edp079P4SpaceMeasure] using hh
  have hi : IntervalIntegrable (fun t => -(∫ x, d (t,x) ∂space L)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2 (box_int hd).integral_prod_left.neg
  have ibp := edp079P4_time_ibp hT η.toEDP079P4TimeTest (b := E)
    (fun t ht => (rate t ht).continuousAt.continuousWithinAt)
    (fun t ht => rate t ⟨ht.1.le, ht.2.le⟩) hi
  have e_rewrite := split_energy (μ := cyl) (b := fun z => -η.eta' z.1) ρ ε c
    (v := V n) (w := W n) (p := S n) (P := P) (u := U n)
    (box_int (hed.mul (hv.pow 2))) (box_int (hed.mul (hw.pow 2)))
    (box_int (hed.mul ((hp.pow 2).mul (hw.pow 2)))) (box_int (hed.mul (hcP.comp_continuousOn hu)))
  have d_rewrite := split_three (μ := cyl) (b := fun z => η.eta z.1) ν γ κ
    (f := fun z => Q n z ^ 2) (g := fun z => V n z ^ 2) (h := fun z => S n z * V n z)
    (box_int (het.mul (hq.pow 2))) (box_int (het.mul (hv.pow 2))) (box_int (het.mul (hp.mul hv)))
  change _ + (ν * _ + γ * _ + κ * _) = η.eta 0 * E 0
  rw [← e_rewrite, ← d_rewrite]
  change (∫ z, -η.eta' z.1 * e z ∂cyl) + (∫ z, η.eta z.1 * d z ∂cyl) = _
  rw [edp079P4_time_weight_pair (e := fun t => -η.eta' t) η.hdc.neg (box_int he),
    edp079P4_time_weight_pair η.hc (box_int hd)]
  simp_rw [e_eq, neg_mul, integral_neg]
  simp only [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc, mul_neg, integral_neg] at ibp
  change -(∫ t, η.eta t * (∫ x, d (t,x) ∂space L) ∂space T) =
    -(η.eta 0 * E 0) - (∫ t, η.eta' t * E t ∂space T) at ibp
  linarith only [ibp]

/-- The finite energy balance under the global Galerkin system. -/
theorem edp079P5_finite_energy_balance (n : ℕ) (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c : ℝ} (hρ : ρ ≠ 0) {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hVp : Continuous Vprime) (hs : EDP079GalerkinTrajectorySystem (F.finite n).toGalerkinFamily (a n) ρ ν γ ε κ c Vprime)
    (η : EDP079P5EnergyTest T) :
    edp079P5Energy cyl (fun z => -η.eta' z.1) ρ ε c P (U n) (S n) (W n) (V n) +
      edp079P5DissipationWork cyl (fun z => η.eta z.1) ν γ κ (S n) (V n) (Q n) =
      η.eta 0 * edp079GalerkinEnergy (F.finite n).toGalerkinFamily (a n) ρ ε c P 0 :=
  edp079P5_finite_energy_balance_on_interval F a n hL hT hρ hP hVp
    (fun t _ => hs t)
    (edp079GalerkinTrajectory_acceleration_continuous_of_system
      (F.finite n).toEDP079IntervalIndependentGalerkinFamily
      hL ρ ν γ ε κ c Vprime hρ hVp (a n) hs) η

private theorem pair_limit {r l : ENNReal} [Fact (1 ≤ r)] [Fact (1 ≤ l)] [ENNReal.HolderConjugate r l]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → ℝ} {a b : Ω → ℝ}
    (hf : EDP079P4StrongLimit μ r f a) (hb : MemLp b l μ) :
    Tendsto (fun n => edp079P5Pair μ b (f n)) atTop (𝓝 (edp079P5Pair μ b a)) := by
  simpa only [edp079P5Pair, mul_comm (b _) _] using hf.tested hb

private theorem ae_box : ∀ᵐ z ∂cyl, z ∈ box := by
  rw [edp079P3SpacetimeMeasure, Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)

/-- Weak lower semicontinuity on `[0,t]`, with no continuity assumption on
the indicator of the time window. -/
theorem edp079P5_interval_lsc {f : ℕ → ℝ × ℝ → ℝ} {v : Lp ℝ 2 cyl}
    (hf : ∀ n, MemLp (f n) 2 cyl) (hv : EDP079P4WeakLimit cyl f v) (t : ℝ) :
    ENNReal.ofReal (∫ z in Prod.fst ⁻¹' Set.Icc (0 : ℝ) t, v z ^ 2 ∂cyl) ≤
      liminf (fun n => ENNReal.ofReal (∫ z in Prod.fst ⁻¹' Set.Icc (0 : ℝ) t, f n z ^ 2 ∂cyl)) atTop := by
  let A : Set (ℝ × ℝ) := Prod.fst ⁻¹' Set.Icc (0 : ℝ) t
  have ha : MeasurableSet A := measurable_fst measurableSet_Icc
  have hb : MemLp (A.indicator (fun _ => (1 : ℝ))) ⊤ cyl :=
    (memLp_top_const (μ := cyl) 1).indicator ha.nullMeasurableSet
  have h := edp079P5_weighted_square_lsc hf hv hb (.of_forall fun z => Set.indicator_nonneg (fun _ _ => zero_le_one) z)
  have eqn (g : ℝ × ℝ → ℝ) : (∫ z, A.indicator (fun _ => (1 : ℝ)) z * g z ^ 2 ∂cyl) =
      ∫ z in A, g z ^ 2 ∂cyl := by
    rw [← integral_indicator ha]; apply integral_congr_ae; filter_upwards with z
    by_cases hz : z ∈ A <;> simp [hz]
  simpa only [eqn] using h

private theorem point_bounds (n : ℕ) {B : ℝ} (hL : 0 < L) (t : ℝ)
    (hB : (∫ x in (0 : ℝ)..L, W n (t,x) ^ 2) ≤ B) (x : ℝ) (hx : x ∈ Set.Icc 0 L) :
    |U n (t,x)| ≤ √(L * (L ^ 2 * B)) ∧ |S n (t,x)| ≤ √(L * B) := by
  let b := (F.finite n).toEDP079IntervalIndependentGalerkinFamily
  let d := (a n).d t
  exact ⟨edp079Galerkin_displacement_abs_of_curvature F a n hL t hB x hx,
    edp079_clamped_poincare_pointwise_L2 _ _ B hL.le
      (by simpa only [Set.uIcc_of_le hL.le] using edp079GalerkinApproximationX_continuousOn b d)
      (by simpa only [Set.uIcc_of_le hL.le] using edp079GalerkinApproximationXX_continuousOn b d)
      (fun y _ => edp079GalerkinApproximationX_hasDerivAt b.toGalerkinFamily d y)
      hB (edp079GalerkinApproximationX_zero_left b.toGalerkinFamily d) x hx⟩

/-- The nonlinear energy densities of a P4 limit are integrable under the
same curvature bound used to prove the energy inequality. -/
theorem edp079P5_limit_energy_terms_integrable (hL : 0 < L)
    {ρ ν γ ε κ c B : ℝ} {P Vprime : ℝ → ℝ} (hP : Continuous P)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, W n (t,x) ^ 2) ≤ B)
    {u₀ u₁ : Lp ℝ 2 (space L)} {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 cyl}
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q) :
    Integrable (fun z => p z ^ 2 * w z ^ 2) cyl ∧
      Integrable (fun z => P (u z)) cyl := by
  have : IsFiniteMeasure cyl := by unfold edp079P3SpacetimeMeasure; infer_instance
  have hu := EDP079P4StrongLimit.of_Lp M.displacement
    (fun j => (edp079P3DisplacementField_memLp F a T (s j)).coeFn_toLp) EventuallyEq.rfl
  have hw := EDP079P4StrongLimit.of_Lp M.curvature
    (fun j => (edp079P3CurvatureField_memLp hL.le F a T (s j)).coeFn_toLp) EventuallyEq.rfl
  obtain ⟨_, hind, hpot⟩ := edp079P5_spatial_energy_convergence hu hw M.nonlinear.secondFlux
    (Real.sqrt_nonneg (L * (L ^ 2 * B))) hP.continuousOn (fun j => ae_box.mono fun z hz =>
      (point_bounds F a (s j) hL z.1 (hB _ _ hz.1) z.2 hz.2).1)
  exact ⟨memLp_one_iff_integrable.1 hind.memLimit, hpot.memLimit.integrable (by norm_num)⟩

/-- Integrated energy inequality. The initial hypothesis here is scalar
energy recovery; the physical theorem below obtains it from strong initial data. -/
theorem edp079_limit_energy_inequality_on_interval (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c B K E₀ : ℝ} (hρ : 0 < ρ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    (hs : ∀ n t, t ∈ Set.Icc (0 : ℝ) T → ∀ k : Fin n,
      edp079GalerkinTrajectoryModeResidual (F.finite n).toGalerkinFamily
        (a n) ρ ν γ ε κ c Vprime t k = 0)
    (ha : ∀ n, Continuous (a n).dAcceleration)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T → (∫ x in (0 : ℝ)..L, W n (t,x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T → (∫ x in (0 : ℝ)..L, V n (t,x) ^ 2) ≤ K)
    {u₀ u₁ : Lp ℝ 2 (space L)} {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 cyl}
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (hinit : Tendsto (fun j => edp079GalerkinEnergy (F.finite (s j)).toGalerkinFamily (a (s j)) ρ ε c P 0)
      atTop (𝓝 E₀)) (η : EDP079P5EnergyTest T) :
    edp079P5Energy cyl (fun z => -η.eta' z.1) ρ ε c P u p w v +
      edp079P5DissipationWork cyl (fun z => η.eta z.1) ν γ κ p v q ≤ η.eta 0 * E₀ := by
  have : IsFiniteMeasure cyl := by unfold edp079P3SpacetimeMeasure; infer_instance
  let b (z : ℝ × ℝ) := -η.eta' z.1
  let d (z : ℝ × ℝ) := η.eta z.1
  have hb : MemLp b ⊤ cyl := (edp079P4_interval_memLp η.hdc.neg ⊤).comp_fst (space L)
  have hd : MemLp d ⊤ cyl := (edp079P4_interval_memLp η.hc ⊤).comp_fst (space L)
  have bpos : ∀ᵐ z ∂cyl, 0 ≤ b z := ae_box.mono fun z hz => neg_nonneg.2 (η.nonpos_deriv _ hz.1)
  have dpos : ∀ᵐ z ∂cyl, 0 ≤ d z := ae_box.mono fun z hz => η.nonneg _ hz.1
  have vmem j := edp079P4_velocity_mem F a T (s j)
  obtain ⟨A, hA, leA⟩ := edp079P5_weighted_square_minorant vmem M.velocity hb bpos
  obtain ⟨D, hD, leD⟩ := edp079P5_weighted_square_minorant (fun j => edp079P4_velocityX_mem F a T (s j)) M.velocityX hd dpos
  obtain ⟨G, hG, leG⟩ := edp079P5_weighted_square_minorant vmem M.velocity hd dpos
  have hu := EDP079P4StrongLimit.of_Lp M.displacement
    (fun j => (edp079P3DisplacementField_memLp F a T (s j)).coeFn_toLp) EventuallyEq.rfl
  have hp := EDP079P4StrongLimit.of_Lp M.slope
    (fun j => (edp079P3SlopeField_memLp F a T (s j)).coeFn_toLp) EventuallyEq.rfl
  have hw := EDP079P4StrongLimit.of_Lp M.curvature
    (fun j => (edp079P3CurvatureField_memLp hL.le F a T (s j)).coeFn_toLp) EventuallyEq.rfl
  have hcP : Continuous P := continuous_iff_continuousAt.2 fun y => (hP y).continuousAt
  obtain ⟨hw2, hind, hpot⟩ := edp079P5_spatial_energy_convergence hu hw M.nonlinear.secondFlux
    (Real.sqrt_nonneg (L * (L ^ 2 * B))) hcP.continuousOn (fun j => ae_box.mono fun z hz =>
      (point_bounds F a (s j) hL z.1 (hB _ _ hz.1) z.2 hz.2).1)
  have hwork := M.velocity.weighted_work vmem (fun j => edp079P4_velocity_norm_bound F a hT hL.le (s j) (hK _)) hp hd
  have work (j : ℕ) : (∫ z, V (s j) z * (d z * S (s j) z) ∂cyl) =
      edp079P5Pair cyl d (fun z => S (s j) z * V (s j) z) := by
    unfold edp079P5Pair; congr 1; funext z; ring
  have work' : (∫ z, v z * (d z * p z) ∂cyl) = edp079P5Pair cyl d (fun z => p z * v z) := by
    unfold edp079P5Pair; congr 1; funext z; ring
  simp only [work, work'] at hwork
  have hleft := (((((hA.const_mul (ρ / 2)).add ((pair_limit hw2 hb).const_mul (ε / 2))).add
    ((pair_limit hind hb).const_mul (c / 2))).add (pair_limit hpot (hb.mono_exponent (by norm_num : (2 : ENNReal) ≤ ⊤)))).add
    (((hD.const_mul ν).add (hG.const_mul γ)).add (hwork.const_mul κ)))
  apply le_of_tendsto_of_tendsto' hleft (hinit.const_mul (η.eta 0))
  intro j
  rw [← edp079P5_finite_energy_balance_on_interval F a (s j) hL hT hρ.ne' hP hVp
    (hs _) (ha _) η]
  dsimp only [edp079P5Energy, edp079P5DissipationWork]
  gcongr
  all_goals first | exact leA j | exact leD j | exact leG j

/-- If the weak limit satisfies the exact weighted balance for a given test,
then the viscous square is recovered with that test's time weight.
The exact balance is an explicit hypothesis, not a consequence of P5. -/
theorem edp079P5_weighted_viscous_recovery_of_energy_equality
    (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c B K E₀ : ℝ} (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    (hs : ∀ n t, t ∈ Set.Icc (0 : ℝ) T → ∀ k : Fin n,
      edp079GalerkinTrajectoryModeResidual (F.finite n).toGalerkinFamily
        (a n) ρ ν γ ε κ c Vprime t k = 0)
    (ha : ∀ n, Continuous (a n).dAcceleration)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T → (∫ x in (0 : ℝ)..L, W n (t,x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T → (∫ x in (0 : ℝ)..L, V n (t,x) ^ 2) ≤ K)
    {u₀ u₁ : Lp ℝ 2 (space L)} {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 cyl}
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (hinit : Tendsto (fun j => edp079GalerkinEnergy (F.finite (s j)).toGalerkinFamily
      (a (s j)) ρ ε c P 0) atTop (𝓝 E₀))
    (η : EDP079P5EnergyTest T)
    (heq : edp079P5Energy cyl (fun z => -η.eta' z.1) ρ ε c P u p w v +
      edp079P5DissipationWork cyl (fun z => η.eta z.1) ν γ κ p v q = η.eta 0 * E₀) :
    Tendsto (fun j => ∫ z, η.eta z.1 * Q (s j) z ^ 2 ∂cyl) atTop
      (𝓝 (∫ z, η.eta z.1 * q z ^ 2 ∂cyl)) := by
  have : IsFiniteMeasure cyl := by unfold edp079P3SpacetimeMeasure; infer_instance
  let b (z : ℝ × ℝ) := -η.eta' z.1
  let d (z : ℝ × ℝ) := η.eta z.1
  have hb : MemLp b ⊤ cyl := (edp079P4_interval_memLp η.hdc.neg ⊤).comp_fst (space L)
  have hd : MemLp d ⊤ cyl := (edp079P4_interval_memLp η.hc ⊤).comp_fst (space L)
  have bpos : ∀ᵐ z ∂cyl, 0 ≤ b z := ae_box.mono fun z hz => neg_nonneg.2 (η.nonpos_deriv _ hz.1)
  have dpos : ∀ᵐ z ∂cyl, 0 ≤ d z := ae_box.mono fun z hz => η.nonneg _ hz.1
  have vmem j := edp079P4_velocity_mem F a T (s j)
  obtain ⟨A, hA, leA⟩ := edp079P5_weighted_square_minorant vmem M.velocity hb bpos
  obtain ⟨D, hD, leD⟩ := edp079P5_weighted_square_minorant
    (fun j => edp079P4_velocityX_mem F a T (s j)) M.velocityX hd dpos
  obtain ⟨G, hG, leG⟩ := edp079P5_weighted_square_minorant vmem M.velocity hd dpos
  have hu := EDP079P4StrongLimit.of_Lp M.displacement
    (fun j => (edp079P3DisplacementField_memLp F a T (s j)).coeFn_toLp) EventuallyEq.rfl
  have hp := EDP079P4StrongLimit.of_Lp M.slope
    (fun j => (edp079P3SlopeField_memLp F a T (s j)).coeFn_toLp) EventuallyEq.rfl
  have hw := EDP079P4StrongLimit.of_Lp M.curvature
    (fun j => (edp079P3CurvatureField_memLp hL.le F a T (s j)).coeFn_toLp) EventuallyEq.rfl
  have hcP : Continuous P := continuous_iff_continuousAt.2 fun y => (hP y).continuousAt
  obtain ⟨hw2, hind, hpot⟩ := edp079P5_spatial_energy_convergence hu hw M.nonlinear.secondFlux
    (Real.sqrt_nonneg (L * (L ^ 2 * B))) hcP.continuousOn (fun j => ae_box.mono fun z hz =>
      (point_bounds F a (s j) hL z.1 (hB _ _ hz.1) z.2 hz.2).1)
  have hwork := M.velocity.weighted_work vmem (fun j => edp079P4_velocity_norm_bound F a hT hL.le
    (s j) (hK _)) hp hd
  have work (j : ℕ) : (∫ z, V (s j) z * (d z * S (s j) z) ∂cyl) =
      edp079P5Pair cyl d (fun z => S (s j) z * V (s j) z) := by
    unfold edp079P5Pair; congr 1; funext z; ring
  have work' : (∫ z, v z * (d z * p z) ∂cyl) = edp079P5Pair cyl d (fun z => p z * v z) := by
    unfold edp079P5Pair; congr 1; funext z; ring
  simp only [work, work'] at hwork
  let R (j : ℕ) := ε / 2 * edp079P5Pair cyl b (fun z => W (s j) z ^ 2) +
    c / 2 * edp079P5Pair cyl b (fun z => S (s j) z ^ 2 * W (s j) z ^ 2) +
    edp079P5Pair cyl b (fun z => P (U (s j) z)) +
    κ * edp079P5Pair cyl d (fun z => S (s j) z * V (s j) z)
  let r := ε / 2 * edp079P5Pair cyl b (fun z => w z ^ 2) +
    c / 2 * edp079P5Pair cyl b (fun z => p z ^ 2 * w z ^ 2) +
    edp079P5Pair cyl b (fun z => P (u z)) +
    κ * edp079P5Pair cyl d (fun z => p z * v z)
  have hR : Tendsto R atTop (𝓝 r) :=
    ((((pair_limit hw2 hb).const_mul (ε / 2)).add ((pair_limit hind hb).const_mul (c / 2))).add
      (pair_limit hpot (hb.mono_exponent (by norm_num : (2 : ENNReal) ≤ ⊤)))).add
      (hwork.const_mul κ)
  have hUpper := ((((hinit.const_mul (η.eta 0)).sub hR).sub (hA.const_mul (ρ / 2))).sub
    (hG.const_mul γ)).div_const ν
  have hlimit : (η.eta 0 * E₀ - r - ρ / 2 * (∫ z, b z * v z ^ 2 ∂cyl) -
      γ * (∫ z, d z * v z ^ 2 ∂cyl)) / ν = ∫ z, d z * q z ^ 2 ∂cyl := by
    apply (div_eq_iff hν.ne').2
    dsimp [r, b, d, edp079P5Energy, edp079P5DissipationWork, edp079P5Pair] at heq ⊢
    linarith
  rw [hlimit] at hUpper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hD hUpper
    (.of_forall leD) (.of_forall fun j => ?_)
  apply (le_div_iff₀ hν).2
  have hf := edp079P5_finite_energy_balance_on_interval F a (s j) hL hT hρ.ne'
    hP hVp (hs _) (ha _) η
  dsimp [edp079P5Energy, edp079P5DissipationWork, edp079P5Pair] at hf
  dsimp [R, b, d, edp079P5Pair] at *
  nlinarith [mul_le_mul_of_nonneg_left (leA j) (show 0 ≤ ρ / 2 by positivity),
    mul_le_mul_of_nonneg_left (leG j) hγ]

#print axioms edp079P5_weighted_viscous_recovery_of_energy_equality

/-- Strong convergence of both kinetic and viscous fields eliminates the
possible weak-limit energy defect. -/
theorem edp079_limit_energy_equality_on_interval (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c B K E₀ : ℝ} (hρ : 0 < ρ)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    (hs : ∀ n t, t ∈ Set.Icc (0 : ℝ) T → ∀ k : Fin n,
      edp079GalerkinTrajectoryModeResidual (F.finite n).toGalerkinFamily
        (a n) ρ ν γ ε κ c Vprime t k = 0)
    (ha : ∀ n, Continuous (a n).dAcceleration)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T → (∫ x in (0 : ℝ)..L, W n (t,x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T → (∫ x in (0 : ℝ)..L, V n (t,x) ^ 2) ≤ K)
    {u₀ u₁ : Lp ℝ 2 (space L)} {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 cyl}
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (hV : EDP079P4StrongLimit cyl 2 (fun j => V (s j)) v)
    (hQ : EDP079P4StrongLimit cyl 2 (fun j => Q (s j)) q)
    (hinit : Tendsto (fun j => edp079GalerkinEnergy (F.finite (s j)).toGalerkinFamily (a (s j)) ρ ε c P 0)
      atTop (𝓝 E₀)) (η : EDP079P5EnergyTest T) :
    edp079P5Energy cyl (fun z => -η.eta' z.1) ρ ε c P u p w v +
      edp079P5DissipationWork cyl (fun z => η.eta z.1) ν γ κ p v q = η.eta 0 * E₀ := by
  have : IsFiniteMeasure cyl := by unfold edp079P3SpacetimeMeasure; infer_instance
  let b (z : ℝ × ℝ) := -η.eta' z.1
  let d (z : ℝ × ℝ) := η.eta z.1
  have hb : MemLp b ⊤ cyl := (edp079P4_interval_memLp η.hdc.neg ⊤).comp_fst (space L)
  have hd : MemLp d ⊤ cyl := (edp079P4_interval_memLp η.hc ⊤).comp_fst (space L)
  have hu := EDP079P4StrongLimit.of_Lp M.displacement
    (fun j => (edp079P3DisplacementField_memLp F a T (s j)).coeFn_toLp) EventuallyEq.rfl
  have hp := EDP079P4StrongLimit.of_Lp M.slope
    (fun j => (edp079P3SlopeField_memLp F a T (s j)).coeFn_toLp) EventuallyEq.rfl
  have hw := EDP079P4StrongLimit.of_Lp M.curvature
    (fun j => (edp079P3CurvatureField_memLp hL.le F a T (s j)).coeFn_toLp) EventuallyEq.rfl
  have hcP : Continuous P := continuous_iff_continuousAt.2 fun y => (hP y).continuousAt
  obtain ⟨hw2, hind, hpot⟩ := edp079P5_spatial_energy_convergence hu hw M.nonlinear.secondFlux
    (Real.sqrt_nonneg (L * (L ^ 2 * B))) hcP.continuousOn (fun j => ae_box.mono fun z hz =>
      (point_bounds F a (s j) hL z.1 (hB _ _ hz.1) z.2 hz.2).1)
  have hwork := M.velocity.weighted_work (fun j => edp079P4_velocity_mem F a T (s j))
    (fun j => edp079P4_velocity_norm_bound F a hT hL.le (s j) (hK _)) hp hd
  have work (j : ℕ) : (∫ z, V (s j) z * (d z * S (s j) z) ∂cyl) =
      edp079P5Pair cyl d (fun z => S (s j) z * V (s j) z) := by
    unfold edp079P5Pair; congr 1; funext z; ring
  have work' : (∫ z, v z * (d z * p z) ∂cyl) = edp079P5Pair cyl d (fun z => p z * v z) := by
    unfold edp079P5Pair; congr 1; funext z; ring
  simp only [work, work'] at hwork
  have hv2 := strong_sq hV
  have hq2 := strong_sq hQ
  have hleft := ((((((pair_limit hv2 hb).const_mul (ρ / 2)).add
      ((pair_limit hw2 hb).const_mul (ε / 2))).add
      ((pair_limit hind hb).const_mul (c / 2))).add
      (pair_limit hpot (hb.mono_exponent (by norm_num : (2 : ENNReal) ≤ ⊤)))).add
      ((((pair_limit hq2 hd).const_mul ν).add
        ((pair_limit hv2 hd).const_mul γ)).add (hwork.const_mul κ)))
  apply tendsto_nhds_unique hleft
  apply (hinit.const_mul (η.eta 0)).congr
  intro j
  exact (edp079P5_finite_energy_balance_on_interval F a (s j) hL hT hρ.ne' hP hVp
    (hs _) (ha _) η).symm

#print axioms edp079_limit_energy_equality_on_interval

/-- The limiting energy inequality under the global Galerkin system. -/
theorem edp079_limit_energy_inequality (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c B K E₀ : ℝ} (hρ : 0 < ρ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    (hs : ∀ n, EDP079GalerkinTrajectorySystem (F.finite n).toGalerkinFamily (a n) ρ ν γ ε κ c Vprime)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T → (∫ x in (0 : ℝ)..L, W n (t,x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T → (∫ x in (0 : ℝ)..L, V n (t,x) ^ 2) ≤ K)
    {u₀ u₁ : Lp ℝ 2 (space L)} {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 cyl}
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (hinit : Tendsto (fun j => edp079GalerkinEnergy (F.finite (s j)).toGalerkinFamily (a (s j)) ρ ε c P 0)
      atTop (𝓝 E₀)) (η : EDP079P5EnergyTest T) :
    edp079P5Energy cyl (fun z => -η.eta' z.1) ρ ε c P u p w v +
      edp079P5DissipationWork cyl (fun z => η.eta z.1) ν γ κ p v q ≤ η.eta 0 * E₀ :=
  edp079_limit_energy_inequality_on_interval F a hL hT hρ hν hγ hP hVp
    (fun n t _ => hs n t)
    (fun n => edp079GalerkinTrajectory_acceleration_continuous_of_system
      (F.finite n).toEDP079IntervalIndependentGalerkinFamily
      hL ρ ν γ ε κ c Vprime hρ.ne' hVp (a n) (hs n))
    hB hK M hinit η

/-- Strong preparation in the energy topology: the initial clamped jets
and velocity converge in spatial `L²`. No energy convergence is assumed. -/
structure EDP079P5PreparedData (u₀ p₀ w₀ u₁ : Lp ℝ 2 (space L)) : Prop where
  displacement : EDP079P4StrongLimit (space L) 2 (fun n x => U n (0,x)) u₀
  slope : EDP079P4StrongLimit (space L) 2 (fun n x => S n (0,x)) p₀
  curvature : EDP079P4StrongLimit (space L) 2 (fun n x => W n (0,x)) w₀
  velocity : EDP079P4StrongLimit (space L) 2 (fun n x => V n (0,x)) u₁

private theorem exact_energy_split (hL : 0 ≤ L) (ρ ε c : ℝ) (P : ℝ → ℝ) (u p w v : ℝ → ℝ)
    (hv : Integrable (fun x => v x ^ 2) (space L)) (hw : Integrable (fun x => w x ^ 2) (space L))
    (hi : Integrable (fun x => p x ^ 2 * w x ^ 2) (space L)) (hP : Integrable (fun x => P (u x)) (space L)) :
    edp079ExactTotalEnergy L ρ ε c P u p w v = edp079P5Energy (space L) (fun _ => 1) ρ ε c P u p w v := by
  have h := split_energy (μ := space L) (b := fun _ => 1) ρ ε c (u := u) (p := p) (w := w) (v := v) (P := P)
    (by simpa only [one_mul] using hv) (by simpa only [one_mul] using hw)
    (by simpa only [one_mul] using hi) (by simpa only [one_mul] using hP)
  simpa only [edp079ExactTotalEnergy, edp079ExactEnergyDensity, intervalIntegral.integral_of_le hL,
    ← integral_Icc_eq_integral_Ioc, edp079P4SpaceMeasure, one_mul, mul_assoc] using h

/-- The energy of the prescribed initial jets, not just an unspecified
upper bound, is recovered on the full sequence. -/
theorem edp079P5_initial_energy_tendsto (hL : 0 < L) {B : ℝ} (ρ ε c : ℝ) {P : ℝ → ℝ} (hP : Continuous P)
    (hB : ∀ n, (∫ x in (0 : ℝ)..L, W n (0,x) ^ 2) ≤ B)
    {u₀ p₀ w₀ u₁ : Lp ℝ 2 (space L)} (I : EDP079P5PreparedData F a u₀ p₀ w₀ u₁) :
    Tendsto (fun n => edp079GalerkinEnergy (F.finite n).toGalerkinFamily (a n) ρ ε c P 0) atTop
      (𝓝 (edp079ExactTotalEnergy L ρ ε c P u₀ p₀ w₀ u₁)) := by
  have bounds n := (ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := L))).mono
    (fun x hx => point_bounds F a n hL 0 (hB n) x hx)
  have flux := (edp079P4_cubic_fluxes_tendsto (fun n => (I.slope.memSeq n).aestronglyMeasurable)
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) I.slope.tends)
    (fun n => (bounds n).mono fun _ hz => hz.2) I.curvature).2
  obtain ⟨hw, hi, hpot⟩ := edp079P5_spatial_energy_convergence I.displacement I.curvature flux
    (Real.sqrt_nonneg _) hP.continuousOn (fun n => (bounds n).mono fun _ hz => hz.1)
  have hv := strong_sq I.velocity
  have oneTop := memLp_top_const (μ := space L) (1 : ℝ)
  have oneTwo := memLp_const (μ := space L) (p := (2 : ENNReal)) (1 : ℝ)
  have he := ((((pair_limit hv oneTop).const_mul (ρ / 2)).add ((pair_limit hw oneTop).const_mul (ε / 2))).add
    ((pair_limit hi oneTop).const_mul (c / 2))).add (pair_limit hpot oneTwo)
  have splitN n := exact_energy_split hL.le ρ ε c P (fun x => U n (0,x)) (fun x => S n (0,x))
    (fun x => W n (0,x)) (fun x => V n (0,x)) (memLp_one_iff_integrable.1 (hv.memSeq n))
    (memLp_one_iff_integrable.1 (hw.memSeq n)) (memLp_one_iff_integrable.1 (hi.memSeq n))
    ((hpot.memSeq n).integrable (by norm_num))
  rw [exact_energy_split hL.le ρ ε c P u₀ p₀ w₀ u₁ (memLp_one_iff_integrable.1 hv.memLimit)
    (memLp_one_iff_integrable.1 hw.memLimit) (memLp_one_iff_integrable.1 hi.memLimit) (hpot.memLimit.integrable (by norm_num))]
  exact he.congr fun n => (splitN n).symm

/-- Strongly prepared initial data recover their exact energy without a
separate curvature-bound hypothesis. -/
theorem edp079P5_prepared_initial_energy_tendsto (hL : 0 < L)
    (ρ ε c : ℝ) {P : ℝ → ℝ} (hP : Continuous P)
    {u₀ p₀ w₀ u₁ : Lp ℝ 2 (space L)}
    (I : EDP079P5PreparedData F a u₀ p₀ w₀ u₁) :
    Tendsto (fun n => edp079GalerkinEnergy (F.finite n).toGalerkinFamily (a n) ρ ε c P 0) atTop
      (𝓝 (edp079ExactTotalEnergy L ρ ε c P u₀ p₀ w₀ u₁)) := by
  have hbounded := Metric.isBounded_range_of_tendsto
    (fun n => (I.curvature.memSeq n).toLp _) I.curvature.tendsto_toLp
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbounded
  have hB (n : ℕ) : (∫ x in (0 : ℝ)..L, W n (0,x) ^ 2) ≤ C ^ 2 := by
    have hn := hC _ ⟨n, rfl⟩
    have hsq : (∫ x, W n (0,x) ^ 2 ∂space L) ≤ C ^ 2 := by
      rw [← edp079_memLp_norm_sq_integral (I.curvature.memSeq n)]
      nlinarith [norm_nonneg ((I.curvature.memSeq n).toLp _)]
    simpa only [edp079P4SpaceMeasure, intervalIntegral.integral_of_le hL.le,
      ← integral_Icc_eq_integral_Ioc] using hsq
  exact edp079P5_initial_energy_tendsto F a hL ρ ε c hP hB I

/-- Strongly prepared initial data automatically have uniformly bounded
finite-dimensional energies. -/
theorem edp079P5_prepared_initial_energy_bounded (hL : 0 < L)
    (ρ ε c : ℝ) {P : ℝ → ℝ} (hP : Continuous P)
    {u₀ p₀ w₀ u₁ : Lp ℝ 2 (space L)}
    (I : EDP079P5PreparedData F a u₀ p₀ w₀ u₁) :
    ∃ E₀ : ℝ, ∀ n, edp079GalerkinEnergy (F.finite n).toGalerkinFamily (a n) ρ ε c P 0 ≤ E₀ := by
  have hE := edp079P5_prepared_initial_energy_tendsto F a hL ρ ε c hP I
  have hboundedEnergy := Metric.isBounded_range_of_tendsto
    (fun n => edp079GalerkinEnergy (F.finite n).toGalerkinFamily (a n) ρ ε c P 0) hE
  obtain ⟨D, hD⟩ := isBounded_iff_forall_norm_le.mp hboundedEnergy
  exact ⟨D, fun n => (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hD _ ⟨n, rfl⟩)⟩

/-- P5: the P4 solution (including weak initial and boundary conditions)
and every weighted energy inequality, with the energy of the prescribed data. -/
theorem edp079_energy_solution_of_virial_smallness_on_interval (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c B K : ℝ} (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    (hs : ∀ n t, t ∈ Set.Icc (0 : ℝ) T → ∀ k : Fin n,
      edp079GalerkinTrajectoryModeResidual (F.finite n).toGalerkinFamily
        (a n) ρ ν γ ε κ c Vprime t k = 0)
    (ha : ∀ n, Continuous (a n).dAcceleration)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T → (∫ x in (0 : ℝ)..L, W n (t,x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T → (∫ x in (0 : ℝ)..L, V n (t,x) ^ 2) ≤ K)
    (hsmall : 4 * |c| * L * B * edp079VirialA2Constant < ε)
    {u₀ p₀ w₀ u₁ : Lp ℝ 2 (space L)} (I : EDP079P5PreparedData F a u₀ p₀ w₀ u₁)
    (hd : EDP079P4SpatialDensity F) :
    ∃ (s : ℕ → ℕ) (u p w v q : Lp ℝ 2 cyl),
      EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q ∧
      EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime u₀ u₁ u p w v q ∧
      ∀ η : EDP079P5EnergyTest T, edp079P5Energy cyl (fun z => -η.eta' z.1) ρ ε c P u p w v +
        edp079P5DissipationWork cyl (fun z => η.eta z.1) ν γ κ p v q ≤
        η.eta 0 * edp079ExactTotalEnergy L ρ ε c P u₀ p₀ w₀ u₁ := by
  obtain ⟨s,u,p,w,v,q,M,H⟩ :=
    edp079_weak_solution_of_virial_smallness_on_interval F a hL hT hρ hν hγ hP hVp hs ha hB hK
    hsmall (fun _ h => I.displacement.tested h) (fun _ h => I.velocity.tested h) hd
  have hE := edp079P5_initial_energy_tendsto F a hL ρ ε c
    (continuous_iff_continuousAt.2 fun y => (hP y).continuousAt) (fun n => hB n 0 ⟨le_rfl, hT⟩) I
  exact ⟨s,u,p,w,v,q,M,H, edp079_limit_energy_inequality_on_interval F a hL hT hρ hν.le hγ hP hVp hs ha hB hK M
    (hE.comp M.indices.tendsto_atTop)⟩

/-- Weak energy solution under the global Galerkin system. -/
theorem edp079_energy_solution_of_virial_smallness (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c B K : ℝ} (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    (hs : ∀ n, EDP079GalerkinTrajectorySystem (F.finite n).toGalerkinFamily (a n) ρ ν γ ε κ c Vprime)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T → (∫ x in (0 : ℝ)..L, W n (t,x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T → (∫ x in (0 : ℝ)..L, V n (t,x) ^ 2) ≤ K)
    (hsmall : 4 * |c| * L * B * edp079VirialA2Constant < ε)
    {u₀ p₀ w₀ u₁ : Lp ℝ 2 (space L)} (I : EDP079P5PreparedData F a u₀ p₀ w₀ u₁)
    (hd : EDP079P4SpatialDensity F) :
    ∃ (s : ℕ → ℕ) (u p w v q : Lp ℝ 2 cyl),
      EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q ∧
      EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime u₀ u₁ u p w v q ∧
      ∀ η : EDP079P5EnergyTest T, edp079P5Energy cyl (fun z => -η.eta' z.1) ρ ε c P u p w v +
        edp079P5DissipationWork cyl (fun z => η.eta z.1) ν γ κ p v q ≤
        η.eta 0 * edp079ExactTotalEnergy L ρ ε c P u₀ p₀ w₀ u₁ :=
  edp079_energy_solution_of_virial_smallness_on_interval F a hL hT hρ hν hγ hP hVp
    (fun n t _ => hs n t)
    (fun n => edp079GalerkinTrajectory_acceleration_continuous_of_system
      (F.finite n).toEDP079IntervalIndependentGalerkinFamily
      hL ρ ν γ ε κ c Vprime hρ.ne' hVp (a n) (hs n))
    hB hK hsmall I hd

end Finite

end EDP079

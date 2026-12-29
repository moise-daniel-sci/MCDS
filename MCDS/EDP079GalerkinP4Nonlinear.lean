module

public import MCDS.EDP079GalerkinVirial

/-! # The nonlinear part of the EDP 079 space-time residual

The multiplier converges in measure, not necessarily in `L∞`. All strong
limits below concern the original indices, including when P3 supplies them.
-/

@[expose] public section

open Filter Topology MeasureTheory
open scoped Real

namespace EDP079

section Multipliers

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {aN : ℕ → Ω → ℝ} {a g : Ω → ℝ} {M : ℝ} {r : ENNReal}

private theorem multiplier_limit_bound (ha : TendstoInMeasure μ aN atTop a)
    (hM : ∀ n, ∀ᵐ z ∂μ, |aN n z| ≤ M) : ∀ᵐ z ∂μ, |a z| ≤ M := by
  obtain ⟨s, _, hs⟩ := ha.exists_seq_tendsto_ae
  filter_upwards [hs, ae_all_iff.2 hM] with z hz hzM
  exact le_of_tendsto' hz.abs (fun j => hzM (s j))

/-- A limit in measure of uniformly bounded multipliers is itself
essentially bounded. -/
theorem edp079P4_bounded_multiplier_limit_memLp_top
    (hm : ∀ n, AEStronglyMeasurable (aN n) μ)
    (ha : TendstoInMeasure μ aN atTop a)
    (hM : ∀ n, ∀ᵐ z ∂μ, |aN n z| ≤ M) : MemLp a ⊤ μ :=
  memLp_top_of_bound (ha.aestronglyMeasurable hm) M (multiplier_limit_bound ha hM)

/-- The integral of the `r`-th power of the multiplier error tends to zero.
The bound on the limit follows from convergence in measure. -/
theorem edp079P4_bounded_multiplier_integral (hr : 1 ≤ r) (hr' : r ≠ ⊤)
    (hm : ∀ n, AEStronglyMeasurable (aN n) μ) (ha : TendstoInMeasure μ aN atTop a)
    (hM : ∀ n, ∀ᵐ z ∂μ, |aN n z| ≤ M) (hg : MemLp g r μ) :
    Tendsto (fun n => ∫ z, |(aN n z - a z) * g z| ^ r.toReal ∂μ) atTop (𝓝 0) := by
  have hr₀ := (zero_lt_one.trans_le hr).ne'
  have hpos := ENNReal.toReal_pos hr₀ hr'
  have hb := multiplier_limit_bound ha hM
  have hmeas := ha.aestronglyMeasurable hm
  apply tendsto_of_subseq_tendsto
  intro s hs
  obtain ⟨j, _, hj⟩ := (ha.comp hs).exists_seq_tendsto_ae
  refine ⟨j, ?_⟩
  have h := tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ => (0 : ℝ))
    (F := fun k z => |(aN (s (j k)) z - a z) * g z| ^ r.toReal)
    (fun z => ‖(2 * M) * g z‖ ^ r.toReal)
    (fun k => (((((hm _).sub hmeas).mul hg.aestronglyMeasurable).norm.aemeasurable).pow_const
      r.toReal).aestronglyMeasurable)
    ((hg.const_mul _).integrable_norm_rpow hr₀ hr') ?_ ?_
  · simpa only [integral_zero] using h
  · intro k
    filter_upwards [hM (s (j k)), hb] with z hn hz
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), Real.norm_eq_abs,
      abs_mul, abs_mul]
    apply Real.rpow_le_rpow (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _ hpos.le
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact (abs_sub _ _).trans ((add_le_add hn hz).trans (by linarith [le_abs_self (2 * M)]))
  · filter_upwards [hj] with z hz
    have ht : Tendsto (fun k => (aN (s (j k)) z - a z) * g z) atTop (𝓝 0) := by
      simpa using (hz.sub_const (a z)).mul_const (g z)
    simpa [Function.comp_def, Real.zero_rpow hpos.ne'] using
      (Real.continuous_rpow_const hpos.le).continuousAt.tendsto.comp ht.abs

/-- A uniformly bounded multiplier converging in measure acts strongly on
each fixed `Lʳ` vector for every `1 ≤ r < ∞`. -/
theorem edp079P4_bounded_multiplier_tendsto_Lp (hr : 1 ≤ r) (hr' : r ≠ ⊤)
    (hm : ∀ n, AEStronglyMeasurable (aN n) μ) (ha : TendstoInMeasure μ aN atTop a)
    (hM : ∀ n, ∀ᵐ z ∂μ, |aN n z| ≤ M) (hg : MemLp g r μ) :
    Tendsto (fun n => eLpNorm (fun z => (aN n z - a z) * g z) r μ) atTop (𝓝 0) := by
  have hr₀ := (zero_lt_one.trans_le hr).ne'
  have hpos := ENNReal.toReal_pos hr₀ hr'
  have htop : MemLp a ⊤ μ := memLp_top_of_bound (ha.aestronglyMeasurable hm) M
    (multiplier_limit_bound ha hM)
  have hmem (n : ℕ) : MemLp (fun z => (aN n z - a z) * g z) r μ :=
    ((memLp_top_of_bound (hm n) M (hM n)).sub htop).mul hg
  simp_rw [MemLp.eLpNorm_eq_integral_rpow_norm hr₀ hr' (hmem _), Real.norm_eq_abs]
  have h := edp079P4_bounded_multiplier_integral hr hr' hm ha hM hg
  simpa [Function.comp_def, Real.zero_rpow (inv_pos.mpr hpos).ne'] using
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((Real.continuous_rpow_const (inv_pos.mpr hpos).le).continuousAt.tendsto.comp h)

end Multipliers

/-- Strong convergence of actual fields, retaining integrability for testing
and avoiding any choice of pointwise values for quotient representatives. -/
structure EDP079P4StrongLimit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (r : ENNReal) (fN : ℕ → Ω → ℝ) (f : Ω → ℝ) : Prop where
  memSeq : ∀ n, MemLp (fN n) r μ
  memLimit : MemLp f r μ
  tends : Tendsto (fun n => eLpNorm (fN n - f) r μ) atTop (𝓝 0)

section Fields

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {r : ENNReal} {fN : ℕ → Ω → ℝ} {f : Ω → ℝ}

theorem EDP079P4StrongLimit.tendsto_toLp [Fact (1 ≤ r)] (h : EDP079P4StrongLimit μ r fN f) :
    Tendsto (fun n => (h.memSeq n).toLp _) atTop (𝓝 (h.memLimit.toLp _)) :=
  (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ _).2 h.tends

theorem EDP079P4StrongLimit.of_Lp [Fact (1 ≤ r)] {vN : ℕ → Lp ℝ r μ} {v : Lp ℝ r μ}
    (hv : Tendsto vN atTop (𝓝 v)) (hn : ∀ n, ⇑(vN n) =ᵐ[μ] fN n) (hl : ⇑v =ᵐ[μ] f) :
    EDP079P4StrongLimit μ r fN f := by
  refine ⟨fun n => (Lp.memLp _).ae_eq (hn n), (Lp.memLp _).ae_eq hl, ?_⟩
  exact ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hv).congr
    (fun n => eLpNorm_congr_ae ((hn n).sub hl))

private theorem strongLimit_bounded_mul {aN : ℕ → Ω → ℝ} {a : Ω → ℝ} {M : ℝ}
    (hr : 1 ≤ r) (hr' : r ≠ ⊤)
    (hm : ∀ n, AEStronglyMeasurable (aN n) μ) (ha : TendstoInMeasure μ aN atTop a)
    (hM : ∀ n, ∀ᵐ z ∂μ, |aN n z| ≤ M) (h : EDP079P4StrongLimit μ r fN f) :
    EDP079P4StrongLimit μ r (fun n z => aN n z * fN n z) (fun z => a z * f z) := by
  refine ⟨fun n => (memLp_top_of_bound (hm n) M (hM n)).mul (h.memSeq n),
    (memLp_top_of_bound (ha.aestronglyMeasurable hm) M (multiplier_limit_bound ha hM)).mul
      h.memLimit, ?_⟩
  have h₁ := ENNReal.Tendsto.const_mul h.tends (a := ENNReal.ofReal M) (.inr ENNReal.ofReal_ne_top)
  have h₂ := edp079P4_bounded_multiplier_tendsto_Lp hr hr' hm ha hM h.memLimit
  apply tendsto_nhds_bot_mono (by simpa only [bot_eq_zero, mul_zero, zero_add] using h₁.add h₂)
  apply Eventually.of_forall
  intro n
  let d := fN n - f
  let A := fun z => aN n z * d z
  let B := fun z => (aN n z - a z) * f z
  have heq : (fun z => aN n z * fN n z) - (fun z => a z * f z) = A + B := by
    funext z; dsimp [A, B, d]; ring
  change eLpNorm _ r μ ≤ ENNReal.ofReal M * eLpNorm d r μ + eLpNorm B r μ
  rw [heq]
  apply (eLpNorm_add_le hr).trans
  refine add_le_add ?_ le_rfl
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    ((hm n).mul ((h.memSeq n).sub h.memLimit).aestronglyMeasurable)
  filter_upwards [hM n] with z hz
  change |aN n z * d z| ≤ M * |d z|
  simpa only [abs_mul] using mul_le_mul_of_nonneg_right hz (abs_nonneg (d z))

/-- Uniformly bounded multipliers converging in measure preserve strong
`Lʳ` convergence of the multiplied fields. -/
theorem edp079P4_bounded_multiplier_strong_limit
    {aN : ℕ → Ω → ℝ} {a : Ω → ℝ} {M : ℝ}
    (hr : 1 ≤ r) (hr' : r ≠ ⊤)
    (hm : ∀ n, AEStronglyMeasurable (aN n) μ) (ha : TendstoInMeasure μ aN atTop a)
    (hM : ∀ n, ∀ᵐ z ∂μ, |aN n z| ≤ M) (h : EDP079P4StrongLimit μ r fN f) :
    EDP079P4StrongLimit μ r (fun n z => aN n z * fN n z) (fun z => a z * f z) :=
  strongLimit_bounded_mul hr hr' hm ha hM h

/-- The two induration fluxes converge in different spaces on the same
indices; the slopes need only converge in measure and be uniformly bounded. -/
theorem edp079P4_cubic_fluxes_tendsto {pN wN : ℕ → Ω → ℝ} {p w : Ω → ℝ} {M : ℝ}
    (hm : ∀ n, AEStronglyMeasurable (pN n) μ) (hp : TendstoInMeasure μ pN atTop p)
    (hM : ∀ n, ∀ᵐ z ∂μ, |pN n z| ≤ M) (hw : EDP079P4StrongLimit μ 2 wN w) :
    EDP079P4StrongLimit μ 1 (fun n z => pN n z * wN n z ^ 2) (fun z => p z * w z ^ 2) ∧
    EDP079P4StrongLimit μ 2 (fun n z => pN n z ^ 2 * wN n z) (fun z => p z ^ 2 * w z) := by
  have sq_rep (b : Ω → ℝ) (hb : MemLp b 2 μ) :
      ⇑(edp079LpSquareL2 μ (hb.toLp b)) =ᵐ[μ] fun z => b z ^ 2 :=
    (edp079LpSquareL2_ae μ _).trans (hb.coeFn_toLp.fun_comp (· ^ 2))
  have hsq := EDP079P4StrongLimit.of_Lp (edp079LpSquareL2_tendsto μ _ _ hw.tendsto_toLp)
    (fun n => sq_rep _ (hw.memSeq n)) (sq_rep _ hw.memLimit)
  refine ⟨strongLimit_bounded_mul le_rfl ENNReal.one_ne_top hm hp hM hsq, ?_⟩
  have hpw := strongLimit_bounded_mul (by norm_num) (by norm_num) hm hp hM hw
  simpa only [pow_two, mul_assoc] using
    strongLimit_bounded_mul (by norm_num) (by norm_num) hm hp hM hpw

/-- Continuity only on the visited compact interval suffices for the force.
No global measurability or growth condition on `Vprime` is required. -/
theorem edp079P4_potential_tendsto [IsFiniteMeasure μ] {Vprime : ℝ → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hV : ContinuousOn Vprime (Set.Icc (-R) R))
    (hu : EDP079P4StrongLimit μ 2 fN f) (hb : ∀ n, ∀ᵐ z ∂μ, |fN n z| ≤ R) :
    EDP079P4StrongLimit μ 2 (fun n z => Vprime (fN n z)) (fun z => Vprime (f z)) := by
  have hI : -R ≤ R := by linarith
  obtain ⟨y, _, hy⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hI) hV.abs
  let F := Set.IccExtend hI (fun x : Set.Icc (-R) R => Vprime x)
  have hF : Continuous F := continuous_IccExtend_iff.2 (continuousOn_iff_continuous_domRestrict.1 hV)
  have heq {b : Ω → ℝ} (h : ∀ᵐ z ∂μ, |b z| ≤ R) : F ∘ b =ᵐ[μ] Vprime ∘ b :=
    h.mono fun z hz => Set.IccExtend_of_mem hI (fun x : Set.Icc (-R) R => Vprime x) (abs_le.mp hz)
  have hm (n : ℕ) : AEStronglyMeasurable (Vprime ∘ fN n) μ :=
    (hF.comp_aestronglyMeasurable (hu.memSeq n).aestronglyMeasurable).congr (heq (hb n))
  have hf := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ENNReal) ≠ 0) hu.tends
  have hv : TendstoInMeasure μ (fun n => Vprime ∘ fN n) atTop (Vprime ∘ f) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff hm).2
    intro s hs
    obtain ⟨j, hj, hj'⟩ := (hf.comp hs.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨j, hj, ?_⟩
    filter_upwards [hj', ae_all_iff.2 (fun n => heq (hb n)), heq (multiplier_limit_bound hf hb)]
      with z hz hn hl
    simp only [Function.comp_apply] at hn hl hz ⊢
    simpa only [Function.comp_def, hn, hl] using hF.continuousAt.tendsto.comp hz
  have hbound (n : ℕ) : ∀ᵐ z ∂μ, |(Vprime ∘ fN n) z| ≤ |Vprime y| :=
    (hb n).mono fun _ hz => hy (abs_le.mp hz)
  refine ⟨fun n => MemLp.of_bound (hm n) _ (hbound n),
    MemLp.of_bound (hv.aestronglyMeasurable hm) _ (multiplier_limit_bound hv hbound), ?_⟩
  change Tendsto (fun n => eLpNorm (fun z => Vprime (fN n z) - Vprime (f z)) 2 μ) atTop (𝓝 0)
  simpa only [mul_one, Pi.sub_apply, Function.comp_apply] using
    edp079P4_bounded_multiplier_tendsto_Lp (by norm_num : 1 ≤ (2 : ENNReal)) (by norm_num)
      hm hv hbound (memLp_const (1 : ℝ))

theorem EDP079P4StrongLimit.integral_sq_error (h : EDP079P4StrongLimit μ 2 fN f) :
    Tendsto (fun n => ∫ z, (fN n z - f z) ^ 2 ∂μ) atTop (𝓝 0) := by
  have ht := (tendsto_iff_dist_tendsto_zero.1 h.tendsto_toLp).pow 2
  simpa only [dist_eq_norm, ← MemLp.toLp_sub, edp079_memLp_norm_sq_integral, Pi.sub_apply,
    zero_pow (by decide : 2 ≠ 0)] using ht

theorem EDP079P4StrongLimit.tested {q : ENNReal} [Fact (1 ≤ r)] [Fact (1 ≤ q)]
    [ENNReal.HolderConjugate r q] (h : EDP079P4StrongLimit μ r fN f)
    {φ : Ω → ℝ} (hφ : MemLp φ q μ) :
    Tendsto (fun n => ∫ z, fN n z * φ z ∂μ) atTop (𝓝 (∫ z, f z * φ z ∂μ)) := by
  let B := (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ r q
  have pair_eq {b : Ω → ℝ} (hb : MemLp b r μ) :
      B (hb.toLp _) (hφ.toLp _) = ∫ z, b z * φ z ∂μ := by
    dsimp only [B]
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    exact integral_congr_ae (hb.coeFn_toLp.mul hφ.coeFn_toLp)
  simpa only [pair_eq] using edp079_tendsto_continuous_bilinear B _ (fun _ => hφ.toLp _)
    _ _ h.tendsto_toLp tendsto_const_nhds

end Fields

/-- The two induration fluxes and the force on a single sequence of fields. -/
structure EDP079P4NonlinearLimits {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Vprime : ℝ → ℝ) (uN pN wN : ℕ → Ω → ℝ) (u p w : Ω → ℝ) : Prop where
  firstFlux : EDP079P4StrongLimit μ 1 (fun n z => pN n z * wN n z ^ 2) (fun z => p z * w z ^ 2)
  secondFlux : EDP079P4StrongLimit μ 2 (fun n z => pN n z ^ 2 * wN n z) (fun z => p z ^ 2 * w z)
  potential : EDP079P4StrongLimit μ 2 (fun n z => Vprime (uN n z)) (fun z => Vprime (u z))

/-- The signed nonlinear terms in the space-time weak identity. -/
noncomputable def edp079P4NonlinearResidual {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (c : ℝ) (Vprime : ℝ → ℝ) (u p w φ φx φxx : Ω → ℝ) : ℝ :=
  c * (∫ z, (p z * w z ^ 2) * φx z ∂μ) + c * (∫ z, (p z ^ 2 * w z) * φxx z ∂μ) -
    ∫ z, Vprime (u z) * φ z ∂μ

theorem EDP079P4NonlinearLimits.tested {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Vprime : ℝ → ℝ} {uN pN wN : ℕ → Ω → ℝ} {u p w φ φx φxx : Ω → ℝ}
    (h : EDP079P4NonlinearLimits μ Vprime uN pN wN u p w) (c : ℝ)
    (hφ : MemLp φ 2 μ) (hx : MemLp φx ⊤ μ) (hxx : MemLp φxx 2 μ) :
    Tendsto (fun n => edp079P4NonlinearResidual μ c Vprime (uN n) (pN n) (wN n) φ φx φxx)
      atTop (𝓝 (edp079P4NonlinearResidual μ c Vprime u p w φ φx φxx)) :=
  (((h.firstFlux.tested hx).const_mul c).add
    ((h.secondFlux.tested hxx).const_mul c)).sub (h.potential.tested hφ)

/-- Apply step 1 on the *given* indices of P3. The only bound used in
addition to the three P3 limits is P2's squared spatial curvature bound. -/
theorem edp079P4_nonlinear_of_P3 {T L U : ℝ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L) (a : ∀ n, EDP079GalerkinTrajectory n)
    {s : ℕ → ℕ} {u p w : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)} {Vprime : ℝ → ℝ}
    (hV : ContinuousOn Vprime (Set.Icc (-√(L * (L ^ 2 * U))) (√(L * (L ^ 2 * U)))))
    (hU : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, (edp079GalerkinFieldXX (family.finite n).toGalerkinFamily (a n) t x) ^ 2) ≤ U)
    (hu : Tendsto (fun j => edp079P3DisplacementLp family a T (s j)) atTop (𝓝 u))
    (hp : Tendsto (fun j => edp079P3SlopeLp family a T (s j)) atTop (𝓝 p))
    (hw : Tendsto (fun j => edp079P3CurvatureLp hL.le family a T (s j)) atTop (𝓝 w)) :
    EDP079P4NonlinearLimits (edp079P3SpacetimeMeasure T L) Vprime
      (fun j => edp079P3DisplacementField family a (s j)) (fun j => edp079P3SlopeField family a (s j))
      (fun j => edp079P3CurvatureField family a (s j)) u p w := by
  let μ := edp079P3SpacetimeMeasure T L
  let : IsFiniteMeasure μ := by unfold μ edp079P3SpacetimeMeasure; infer_instance
  have hrect : ∀ᵐ z ∂μ, z ∈ Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) L := by
    dsimp only [μ, edp079P3SpacetimeMeasure]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  have hpu := EDP079P4StrongLimit.of_Lp hu (fun j => (edp079P3DisplacementField_memLp family a T (s j)).coeFn_toLp)
    EventuallyEq.rfl
  have hpp := EDP079P4StrongLimit.of_Lp hp (fun j => (edp079P3SlopeField_memLp family a T (s j)).coeFn_toLp)
    EventuallyEq.rfl
  have hpw := EDP079P4StrongLimit.of_Lp hw (fun j => (edp079P3CurvatureField_memLp hL.le family a T (s j)).coeFn_toLp)
    EventuallyEq.rfl
  have hb (j : ℕ) : ∀ᵐ z ∂μ, |edp079P3SlopeField family a (s j) z| ≤ √(L * U) := by
    filter_upwards [hrect] with z hz
    let b := (family.finite (s j)).toEDP079IntervalIndependentGalerkinFamily
    let d := (a (s j)).d z.1
    exact edp079_clamped_poincare_pointwise_L2 _ _ U hL.le
      (by simpa only [Set.uIcc_of_le hL.le] using edp079GalerkinApproximationX_continuousOn b d)
      (by simpa only [Set.uIcc_of_le hL.le] using edp079GalerkinApproximationXX_continuousOn b d)
      (fun x _ => edp079GalerkinApproximationX_hasDerivAt b.toGalerkinFamily d x)
      (hU _ _ hz.1) (edp079GalerkinApproximationX_zero_left b.toGalerkinFamily d) z.2 hz.2
  obtain ⟨h₁, h₂⟩ := edp079P4_cubic_fluxes_tendsto (fun j => (hpp.memSeq j).aestronglyMeasurable)
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hpp.tends) hb hpw
  refine ⟨h₁, h₂, edp079P4_potential_tendsto (Real.sqrt_nonneg _) hV hpu (fun j => ?_)⟩
  filter_upwards [hrect] with z hz
  exact edp079Galerkin_displacement_abs_of_curvature family a (s j) hL z.1 (hU _ _ hz.1) z.2 hz.2

/-- P3 with its nonlinear limits: no extra extraction, a priori flux
convergence, or extra hypothesis on the physical trajectories. -/
theorem edp079P4_nonlinear_of_virial_smallness {T L : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    (family : EDP079SpectralEigenGalerkinFamily L) (a : ∀ n, EDP079GalerkinTrajectory n)
    {ρ ν γ ε κ c U V : ℝ} (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    (hs : ∀ n, EDP079GalerkinTrajectorySystem (family.finite n).toGalerkinFamily (a n)
      ρ ν γ ε κ c Vprime)
    (hU : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, (edp079GalerkinFieldXX (family.finite n).toGalerkinFamily (a n) t x) ^ 2) ≤ U)
    (hV : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, (edp079GalerkinFieldT (family.finite n).toGalerkinFamily (a n) t x) ^ 2) ≤ V)
    (hsmall : 4 * |c| * L * U * edp079VirialA2Constant < ε) :
    ∃ (s : ℕ → ℕ) (u p w : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)), StrictMono s ∧
      Tendsto (fun j => edp079P3DisplacementLp family a T (s j)) atTop (𝓝 u) ∧
      Tendsto (fun j => edp079P3SlopeLp family a T (s j)) atTop (𝓝 p) ∧
      Tendsto (fun j => edp079P3CurvatureLp hL.le family a T (s j)) atTop (𝓝 w) ∧
      EDP079P3WeakSpatialIdentification T L u p w ∧
      EDP079P4NonlinearLimits (edp079P3SpacetimeMeasure T L) Vprime
        (fun j => edp079P3DisplacementField family a (s j)) (fun j => edp079P3SlopeField family a (s j))
        (fun j => edp079P3CurvatureField family a (s j)) u p w := by
  obtain ⟨s, u, p, w, hmono, hu, hp, hw, hid⟩ :=
    edp079P3_of_virial_smallness family a hL hT hρ hν hγ hP hVp hs hU hV hsmall
  exact ⟨s, u, p, w, hmono, hu, hp, hw, hid,
    edp079P4_nonlinear_of_P3 hL family a hVp.continuousOn hU hu hp hw⟩

end EDP079

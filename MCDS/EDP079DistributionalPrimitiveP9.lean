module

public import MCDS.EDP079SpectralClassificationP9
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section

open Filter MeasureTheory Topology
open scoped Real ContDiff

namespace EDP079

private theorem primitive_test {L a b : ℝ} (ha : 0 < a) (hb : b < L)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ Set.Ioo a b)
    (hzero : ∫ x, g x = 0) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ tsupport f ⊆ Set.Ioo 0 L ∧ deriv f = g := by
  let f : ℝ → ℝ := fun x => ∫ y in a..x, g y
  have hd (x : ℝ) : HasDerivAt f (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable _ _)
      hg.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuous.continuousAt
  have hderiv : deriv f = g := by
    funext x
    exact (hd x).deriv
  have hdiff : ContDiff ℝ ∞ f :=
    contDiff_infty_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt, by rw [hderiv]; exact hg⟩
  have hzero_interval {x y : ℝ} (h : ∀ z ∈ Set.uIcc x y, g z = 0) :
      (∫ z in x..y, g z) = 0 := by
    calc
      _ = ∫ _ in x..y, (0 : ℝ) := intervalIntegral.integral_congr h
      _ = 0 := by simp
  have hfull : (∫ x in a..b, g x) = 0 := by
    rw [intervalIntegral.integral_eq_integral_of_support_subset
      ((subset_closure : Function.support g ⊆ tsupport g).trans
        (hs.trans Set.Ioo_subset_Ioc_self)), hzero]
  have hleft {x : ℝ} (hx : x ≤ a) : f x = 0 := by
    apply hzero_interval
    intro y hy
    have hy' : y ≤ a := (Set.uIcc_of_ge hx ▸ hy).2
    apply Function.notMem_support.mp
    intro hy
    exact (not_lt_of_ge hy') ((hs (subset_closure hy)).1)
  have hright {x : ℝ} (hx : b ≤ x) : f x = 0 := by
    have htail : (∫ y in b..x, g y) = 0 := by
      apply hzero_interval
      intro y hy
      have hy' : b ≤ y := (Set.uIcc_of_le hx ▸ hy).1
      apply Function.notMem_support.mp
      intro hy
      exact (not_lt_of_ge hy') ((hs (subset_closure hy)).2)
    change (∫ y in a..x, g y) = 0
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg.continuous.intervalIntegrable a b) (hg.continuous.intervalIntegrable b x), hfull, htail]
    simp
  have hsupport : Function.support f ⊆ Set.Icc a b := by
    intro x hx
    have hx0 : f x ≠ 0 := hx
    exact ⟨lt_of_not_ge (fun h => hx0 (hleft h)) |>.le,
      lt_of_not_ge (fun h => hx0 (hright h)) |>.le⟩
  refine ⟨f, hdiff, ?_, hderiv⟩
  exact (closure_minimal hsupport isClosed_Icc).trans fun x hx =>
    ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩

private theorem inner_bounds {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hs : tsupport g ⊆ Set.Ioo 0 L) :
    ∃ a b : ℝ, 0 < a ∧ b < L ∧ tsupport g ⊆ Set.Ioo a b := by
  by_cases hempty : tsupport g = ∅
  · refine ⟨L / 3, 2 * L / 3, by positivity, by linarith, ?_⟩
    rw [hempty]
    exact Set.empty_subset _
  · have hcompact : IsCompact (tsupport g) :=
      isCompact_Icc.of_isClosed_subset isClosed_closure (hs.trans Set.Ioo_subset_Icc_self)
    have hn : (tsupport g).Nonempty := Set.nonempty_iff_ne_empty.mpr hempty
    obtain ⟨x, hx, hmin⟩ := hcompact.exists_isMinOn hn continuous_id.continuousOn
    obtain ⟨y, hy, hmax⟩ := hcompact.exists_isMaxOn hn continuous_id.continuousOn
    have hx0 : 0 < x := (hs hx).1
    have hyL : y < L := (hs hy).2
    refine ⟨x / 2, (y + L) / 2, by positivity, by linarith, ?_⟩
    intro z hz
    have hzx : x ≤ z := hmin hz
    have hzy : z ≤ y := hmax hz
    constructor <;> linarith

private theorem primitive_test_general {L : ℝ} (hL : 0 < L)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ Set.Ioo 0 L)
    (hzero : ∫ x, g x = 0) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ tsupport f ⊆ Set.Ioo 0 L ∧ deriv f = g := by
  obtain ⟨a, b, ha, hb, hs'⟩ := inner_bounds hL hs
  exact primitive_test ha hb hg hs' hzero

private theorem unit_test {L : ℝ} (hL : 0 < L) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ tsupport f ⊆ Set.Ioo 0 L ∧ ∫ x, f x = 1 := by
  have hm : L / 2 ∈ Set.Ioo (0 : ℝ) L := ⟨by linarith, by linarith⟩
  obtain ⟨g, hs, hc, hg, hrange, hm⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (Ioo_mem_nhds hm.1 hm.2)
  have hg0 : 0 ≤ g := fun x => (hrange ⟨x, rfl⟩).1
  have hp : 0 < ∫ x, g x :=
    hg.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hc hg0 (by rw [hm]; norm_num)
  refine ⟨fun x => (∫ y, g y)⁻¹ * g x, contDiff_const.mul hg, ?_, ?_⟩
  · exact (tsupport_mul_subset_right (f := fun _ => (∫ y, g y)⁻¹) (g := g)).trans hs
  · rw [integral_const_mul, inv_mul_cancel₀ (ne_of_gt hp)]

private theorem distributional_zero_derivative {L : ℝ} (hL : 0 < L)
    {f : ℝ → ℝ} (hf : Integrable f volume)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Set.Ioo 0 L →
      (∫ x, f x * deriv φ x) = 0) :
    ∃ c : ℝ, ∀ᵐ x, x ∈ Set.Ioo 0 L → f x = c := by
  obtain ⟨b, hb, hbs, hbint⟩ := unit_test hL
  have hbcompact : HasCompactSupport b :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (hbs.trans Set.Ioo_subset_Icc_self)
  let c : ℝ := ∫ x, f x * b x
  refine ⟨c, ?_⟩
  have hloc : LocallyIntegrableOn (fun x => f x - c) (Set.Ioo 0 L) volume :=
    (hf.locallyIntegrable.locallyIntegrableOn _).sub
      ((locallyIntegrable_const c).locallyIntegrableOn _)
  have hresult := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (by
    intro ψ hψ hψc hψs
    let m : ℝ := ∫ x, ψ x
    let g : ℝ → ℝ := fun x => ψ x - m * b x
    have hg : ContDiff ℝ ∞ g := hψ.sub (contDiff_const.mul hb)
    have hgs : tsupport g ⊆ Set.Ioo 0 L :=
      (tsupport_sub ψ (fun x => m * b x)).trans
        (Set.union_subset hψs ((tsupport_mul_subset_right
          (f := fun _ => m) (g := b)).trans hbs))
    have hintψ : Integrable ψ volume := hψ.continuous.integrable_of_hasCompactSupport hψc
    have hintb : Integrable b volume := hb.continuous.integrable_of_hasCompactSupport hbcompact
    have hgzero : ∫ x, g x = 0 := by
      dsimp [g]
      rw [integral_sub hintψ (hintb.const_mul m), integral_const_mul, hbint]
      simp [m]
    obtain ⟨φ, hφ, hφs, hφd⟩ := primitive_test_general hL hg hgs hgzero
    have hw := hweak φ hφ hφs
    rw [hφd] at hw
    have hfb : Integrable (fun x => f x * b x) volume :=
      (memLp_one_iff_integrable.2 hf).integrable_mul
        (hb.continuous.memLp_top_of_hasCompactSupport hbcompact volume)
    have hfψ : Integrable (fun x => f x * ψ x) volume :=
      (memLp_one_iff_integrable.2 hf).integrable_mul
        (hψ.continuous.memLp_top_of_hasCompactSupport hψc volume)
    have hfg : (∫ x, f x * ψ x) - m * c = 0 := by
      have heq : (fun x => f x * g x) =
          fun x => f x * ψ x - m * (f x * b x) := by
        funext x
        dsimp [g]
        ring
      rw [heq, integral_sub hfψ (hfb.const_mul m), integral_const_mul] at hw
      exact hw
    have heq : (fun x => ψ x • (f x - c)) =
        fun x => f x * ψ x - c * ψ x := by
      funext x
      simp only [smul_eq_mul]
      ring
    rw [heq, integral_sub hfψ (hintψ.const_mul c), integral_const_mul]
    dsimp [m] at hfg
    linarith)
  filter_upwards [hresult] with x hx hxI
  have h := hx hxI
  linarith

private theorem distributional_derivative_primitive {L : ℝ} (hL : 0 < L)
    {f g : ℝ → ℝ} (hf : Integrable f volume) (hg : Integrable g volume)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Set.Ioo 0 L →
      (∫ x, f x * deriv φ x) = -(∫ x, g x * φ x)) :
    ∃ c : ℝ, ∀ᵐ x, x ∈ Set.Ioo 0 L → f x = c + ∫ y in (0 : ℝ)..x, g y := by
  let G : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, g y
  have hGc : Continuous G := intervalIntegral.continuous_primitive
    (fun _ _ => hg.intervalIntegrable) 0
  have hGAC : AbsolutelyContinuousOnInterval G 0 L :=
    hg.intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral
      (c := 0) (by simp [Set.uIcc_of_le hL.le]; exact hL.le)
  let H : ℝ → ℝ := (Set.Icc (0 : ℝ) L).indicator G
  have hH : Integrable H volume :=
    (hGc.continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc
  have hzero : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Set.Ioo 0 L →
      (∫ x, (f x - H x) * deriv φ x) = 0 := by
    intro φ hφ hs
    have hs0 : Function.support φ ⊆ Set.Ioc (0 : ℝ) L :=
      (subset_closure : Function.support φ ⊆ tsupport φ).trans (hs.trans Set.Ioo_subset_Ioc_self)
    have hs1 : Function.support (deriv φ) ⊆ Set.Ioc (0 : ℝ) L :=
      support_deriv_subset.trans (hs.trans Set.Ioo_subset_Ioc_self)
    have hφcompact : HasCompactSupport (deriv φ) :=
      isCompact_Icc.of_isClosed_subset isClosed_closure
        ((closure_minimal (hs1.trans Set.Ioc_subset_Icc_self) isClosed_Icc))
    have hφAC : AbsolutelyContinuousOnInterval φ 0 L :=
      (hφ.of_le (by simp)).contDiffOn.absolutelyContinuousOnInterval
    have hφ0 : φ 0 = 0 := image_eq_zero_of_notMem_tsupport (by
      intro hx; exact (lt_irrefl (0 : ℝ)) (hs hx).1)
    have hφL : φ L = 0 := image_eq_zero_of_notMem_tsupport (by
      intro hx; exact (lt_irrefl L) (hs hx).2)
    have hGderiv : ∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L → deriv G x = g x := by
      filter_upwards [hg.intervalIntegrable.ae_hasDerivAt_integral] with x hx hxIcc
      have hxU : x ∈ Set.uIcc (0 : ℝ) L := by
        simpa only [Set.uIcc_of_le hL.le] using hxIcc
      exact (hx hxU 0 (by simp [hL.le])).deriv
    have hright : (∫ x in (0 : ℝ)..L, deriv G x * φ x) =
        ∫ x in (0 : ℝ)..L, g x * φ x := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hGderiv] with x hx hxmem
      have hxIcc : x ∈ Set.Icc (0 : ℝ) L := by
        simpa [Set.uIcc_of_le hL.le] using Set.uIoc_subset_uIcc hxmem
      rw [hx hxIcc]
    have hGweak : (∫ x, G x * deriv φ x) = -(∫ x, g x * φ x) := by
      rw [← intervalIntegral.integral_eq_integral_of_support_subset
          ((Function.support_mul_subset_right G (deriv φ)).trans hs1),
        ← intervalIntegral.integral_eq_integral_of_support_subset
          ((Function.support_mul_subset_right g φ).trans hs0),
        hGAC.integral_mul_deriv_eq_deriv_mul hφAC, hright]
      simp [hφ0, hφL]
    have hHweak : (∫ x, H x * deriv φ x) = -(∫ x, g x * φ x) := by
      rw [← hGweak]
      apply integral_congr_ae
      filter_upwards [] with x
      by_cases hx : x ∈ Set.Icc (0 : ℝ) L
      · simp [H, hx]
      · have hz : deriv φ x = 0 := Function.notMem_support.mp (fun h => hx
          ((hs1 h) |> Set.Ioc_subset_Icc_self))
        simp [hz]
    have hfprod : Integrable (fun x => f x * deriv φ x) volume :=
      (memLp_one_iff_integrable.2 hf).integrable_mul
        ((hφ.continuous_deriv (by simp)).memLp_top_of_hasCompactSupport hφcompact volume)
    have hHprod : Integrable (fun x => H x * deriv φ x) volume :=
      (memLp_one_iff_integrable.2 hH).integrable_mul
        ((hφ.continuous_deriv (by simp)).memLp_top_of_hasCompactSupport hφcompact volume)
    simp_rw [sub_mul]
    rw [integral_sub hfprod hHprod, hweak φ hφ hs, hHweak, sub_self]
  obtain ⟨c, hc⟩ := distributional_zero_derivative hL (hf.sub hH) hzero
  refine ⟨c, ?_⟩
  filter_upwards [hc] with x hx hxI
  have hxIcc : x ∈ Set.Icc (0 : ℝ) L := ⟨hxI.1.le, hxI.2.le⟩
  have h := hx hxI
  change f x - H x = c at h
  rw [show H x = G x by simp [H, hxIcc]] at h
  dsimp [G] at h
  linarith

private theorem Lp_distributional_derivative_primitive {L : ℝ} (hL : 0 < L)
    (f g : Lp ℝ 2 (EDP079.edp079P4SpaceMeasure L))
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Set.Ioo 0 L →
      (∫ x, f x * deriv φ x) = -(∫ x, g x * φ x)) :
    ∃ c : ℝ, ∀ᵐ x, x ∈ Set.Ioo 0 L →
      f x = c + ∫ y in (0 : ℝ)..x, (Set.Icc (0 : ℝ) L).indicator g y := by
  let F : ℝ → ℝ := (Set.Icc (0 : ℝ) L).indicator f
  let G : ℝ → ℝ := (Set.Icc (0 : ℝ) L).indicator g
  have hmem (v : Lp ℝ 2 (EDP079.edp079P4SpaceMeasure L)) :
      Integrable (fun x => v x) (EDP079.edp079P4SpaceMeasure L) := by
    rw [← memLp_one_iff_integrable]
    exact (Lp.memLp v).mono_exponent (by norm_num)
  have hFon : IntegrableOn (fun x => f x) (Set.Icc (0 : ℝ) L) volume := hmem f
  have hGon : IntegrableOn (fun x => g x) (Set.Icc (0 : ℝ) L) volume := hmem g
  have hF : Integrable F volume := hFon.integrable_indicator measurableSet_Icc
  have hG : Integrable G volume := hGon.integrable_indicator measurableSet_Icc
  have heq (v : Lp ℝ 2 (EDP079.edp079P4SpaceMeasure L)) (ψ : ℝ → ℝ)
      (hs : Function.support ψ ⊆ Set.Icc (0 : ℝ) L) :
      (∫ x, (Set.Icc (0 : ℝ) L).indicator v x * ψ x) = ∫ x, v x * ψ x := by
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) L
    · simp [hx]
    · have hψ : ψ x = 0 := Function.notMem_support.mp (fun h => hx (hs h))
      simp [hψ]
  have hweak' : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Set.Ioo 0 L →
      (∫ x, F x * deriv φ x) = -(∫ x, G x * φ x) := by
    intro φ hφ hs
    have hs0 : Function.support φ ⊆ Set.Icc (0 : ℝ) L :=
      (subset_closure : Function.support φ ⊆ tsupport φ).trans (hs.trans Set.Ioo_subset_Icc_self)
    have hs1 : Function.support (deriv φ) ⊆ Set.Icc (0 : ℝ) L :=
      support_deriv_subset.trans (hs.trans Set.Ioo_subset_Icc_self)
    rw [heq f (deriv φ) hs1, heq g φ hs0]
    exact hweak φ hφ hs
  obtain ⟨c, hc⟩ := distributional_derivative_primitive hL hF hG hweak'
  refine ⟨c, ?_⟩
  filter_upwards [hc] with x hx hxI
  have hxIcc : x ∈ Set.Icc (0 : ℝ) L := ⟨hxI.1.le, hxI.2.le⟩
  have h := hx hxI
  simpa [F, G, hxIcc] using h

/-- An `L²` distributional derivative on the interval yields an absolutely
continuous representative, without assuming one in advance. -/
theorem edp079P9_Lp_distributional_derivative_representative {L : ℝ} (hL : 0 < L)
    (f g : Lp ℝ 2 (EDP079.edp079P4SpaceMeasure L))
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Set.Ioo 0 L →
      (∫ x, f x * deriv φ x) = -(∫ x, g x * φ x)) :
    ∃ F : ℝ → ℝ, Continuous F ∧ AbsolutelyContinuousOnInterval F 0 L ∧
      F =ᵐ[EDP079.edp079P4SpaceMeasure L] f ∧
      ∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L → HasDerivAt F (g x) x := by
  obtain ⟨c, hc⟩ := Lp_distributional_derivative_primitive hL f g hweak
  let G : ℝ → ℝ := (Set.Icc (0 : ℝ) L).indicator g
  let F : ℝ → ℝ := fun x => c + ∫ y in (0 : ℝ)..x, G y
  have hgOn : IntegrableOn (fun x => g x) (Set.Icc (0 : ℝ) L) volume := by
    change Integrable (fun x => g x) (EDP079.edp079P4SpaceMeasure L)
    rw [← memLp_one_iff_integrable]
    exact (Lp.memLp g).mono_exponent (by norm_num)
  have hg : Integrable G volume := hgOn.integrable_indicator measurableSet_Icc
  have hFc : Continuous F := continuous_const.add (intervalIntegral.continuous_primitive
    (fun _ _ => hg.intervalIntegrable) 0)
  have hFac : AbsolutelyContinuousOnInterval F 0 L := by
    have hc' : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) 0 L :=
      (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval
    exact hc'.add (hg.intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral
      (c := 0) (by simp [Set.uIcc_of_le hL.le]; exact hL.le))
  refine ⟨F, hFc, hFac, ?_, ?_⟩
  · apply (ae_restrict_iff' measurableSet_Icc).2
    filter_upwards [hc, volume.ae_ne (0 : ℝ), volume.ae_ne L] with x hx hx0 hxL hxIcc
    have hxI : x ∈ Set.Ioo (0 : ℝ) L :=
      ⟨lt_of_le_of_ne hxIcc.1 (Ne.symm hx0), lt_of_le_of_ne hxIcc.2 hxL⟩
    exact (hx hxI).symm
  · filter_upwards [hg.intervalIntegrable.ae_hasDerivAt_integral] with x hx hxIcc
    have hxU : x ∈ Set.uIcc (0 : ℝ) L := by
      simpa only [Set.uIcc_of_le hL.le] using hxIcc
    have hd := (hx hxU 0 (by simp [hL.le])).const_add c
    simpa [F, G, hxIcc] using hd

/-- Distributional spatial derivative tested against all smooth functions
supported in the open interval. -/
def EDP079DistributionalDerivative {L : ℝ}
    (f g : Lp ℝ 2 (edp079P4SpaceMeasure L)) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Set.Ioo 0 L →
    (∫ x, f x * deriv φ x) = -(∫ x, g x * φ x)

/-- The continuous representative canonically chosen from a distributional
derivative pair; its endpoint values define the one-dimensional traces. -/
noncomputable def edp079P9DistributionalRepresentative {L : ℝ} (hL : 0 < L)
    (f g : Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hweak : EDP079DistributionalDerivative f g) : ℝ → ℝ :=
  Classical.choose (edp079P9_Lp_distributional_derivative_representative hL f g hweak)

theorem edp079P9_distributionalRepresentative_spec {L : ℝ} (hL : 0 < L)
    (f g : Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hweak : EDP079DistributionalDerivative f g) :
    Continuous (edp079P9DistributionalRepresentative hL f g hweak) ∧
      AbsolutelyContinuousOnInterval (edp079P9DistributionalRepresentative hL f g hweak) 0 L ∧
      edp079P9DistributionalRepresentative hL f g hweak =ᵐ[edp079P4SpaceMeasure L] f ∧
      ∀ᵐ x, x ∈ Set.Icc (0 : ℝ) L →
        HasDerivAt (edp079P9DistributionalRepresentative hL f g hweak) (g x) x :=
  Classical.choose_spec (edp079P9_Lp_distributional_derivative_representative hL f g hweak)

/-- Any continuous representative of the same `L²` class agrees on the
closed interval, so the endpoint traces do not depend on the choice. -/
theorem edp079P9_distributionalRepresentative_eqOn {L : ℝ} (hL : 0 < L)
    (f g : Lp ℝ 2 (edp079P4SpaceMeasure L))
    (hweak : EDP079DistributionalDerivative f g) {F : ℝ → ℝ}
    (hF : Continuous F) (hFeq : F =ᵐ[edp079P4SpaceMeasure L] f) :
    Set.EqOn (edp079P9DistributionalRepresentative hL f g hweak) F (Set.Icc (0 : ℝ) L) := by
  have h := edp079P9_distributionalRepresentative_spec hL f g hweak
  exact Measure.eqOn_Icc_of_ae_eq (μ := volume) (ne_of_lt hL)
    (h.2.2.1.trans hFeq.symm) h.1.continuousOn hF.continuousOn

#print axioms edp079P9_Lp_distributional_derivative_representative
#print axioms edp079P9_distributionalRepresentative_spec
#print axioms edp079P9_distributionalRepresentative_eqOn

end EDP079

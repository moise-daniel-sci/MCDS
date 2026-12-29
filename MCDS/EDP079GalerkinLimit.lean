module

public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Sequences
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import MCDS.loi_079
public import MCDS.EDP079GalerkinUniformity
public import MCDS.SpectralGaugeQuotient
public import MCDS.EDP079SpectralBridge

@[expose] public section

open Filter Topology
open scoped BoundedContinuousFunction
open SpectralGaugeQuotient

namespace EDP079

/-- Embed a finite Galerkin coefficient vector into a fixed sequence space by
zero extension. -/
def edp079GalerkinPad {n : ℕ} (a : Fin n → ℝ) : ℕ → ℝ :=
  fun k => if hk : k < n then a ⟨k, hk⟩ else 0

/-- A uniform bound on the squared coefficient norm bounds every coordinate
of its zero extension. -/
theorem edp079GalerkinPad_abs_le
    {n : ℕ} (a : Fin n → ℝ) (E : ℝ)
    (hE : 0 ≤ E)
    (hEnergy : (∑ i : Fin n, (a i) ^ 2) ≤ E)
    (k : ℕ) :
    |edp079GalerkinPad a k| ≤ 1 + E := by
  by_cases hk : k < n
  · have hcoordinate :
        (a ⟨k, hk⟩) ^ 2 ≤ E :=
      (Finset.single_le_sum
        (fun i _ => sq_nonneg (a i))
        (Finset.mem_univ ⟨k, hk⟩)).trans hEnergy
    rw [edp079GalerkinPad, dite_eq_left hk]
    nlinarith [sq_abs (a ⟨k, hk⟩),
      sq_nonneg (|a ⟨k, hk⟩| - (1 + E))]
  · simp [edp079GalerkinPad, hk]; positivity

/-- Every finite partial energy of the zero-padded vector is bounded by its
full finite-dimensional energy. -/
theorem edp079GalerkinPad_partial_energy_le
    {n : ℕ} (a : Fin n → ℝ) (m : ℕ) :
    (∑ k ∈ Finset.range m, (edp079GalerkinPad a k) ^ 2) ≤
      ∑ i : Fin n, (a i) ^ 2 := by
  let N := max m n
  have hmN : m ≤ N := Nat.le_max_left m n
  have hnN : n ≤ N := Nat.le_max_right m n
  calc
    (∑ k ∈ Finset.range m, (edp079GalerkinPad a k) ^ 2) ≤
        ∑ k ∈ Finset.range N, (edp079GalerkinPad a k) ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.range_mono hmN
      · intro k hk hnot
        exact sq_nonneg (edp079GalerkinPad a k)
    _ = ∑ k ∈ Finset.range n, (edp079GalerkinPad a k) ^ 2 := by
      symm
      apply Finset.sum_subset (Finset.range_mono hnN)
      intro k hk hnot
      have hknot : ¬ k < n := by simpa using hnot
      simp [edp079GalerkinPad, hknot]
    _ = ∑ i : Fin n, (a i) ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range
        (fun k : ℕ => (edp079GalerkinPad a k) ^ 2)]
      simp [edp079GalerkinPad]

/-- Convergence in the countable product of bounded modal intervals implies
convergence of each fixed mode after coercion back to `ℝ`. -/
theorem edp079_product_tendsto_coordinate
    {lower upper : ℝ}
    (sequence : ℕ → ℕ → Set.Icc lower upper)
    (limit : ℕ → Set.Icc lower upper)
    (hConverges :
      Tendsto (fun n k => sequence n k) atTop (𝓝 limit))
    (k : ℕ) :
    Tendsto (fun n => (sequence n k : ℝ)) atTop (𝓝 (limit k : ℝ)) :=
  continuous_subtype_val.continuousAt.tendsto.comp
    ((continuous_apply k).continuousAt.tendsto.comp hConverges)

/-- A uniform modal `ℓ²` bound yields a coordinatewise convergent subsequence
after zero extension to a common countable sequence space. This is a weak
compactness step, not norm convergence of the Galerkin fields. -/
theorem edp079_galerkin_coefficients_coordinatewise_subsequence
    (modeCount : ℕ → ℕ)
    (coefficients : ∀ n, Fin (modeCount n) → ℝ)
    (E : ℝ) (hE : 0 ≤ E)
    (hEnergy :
      ∀ n, (∑ i : Fin (modeCount n), (coefficients n i) ^ 2) ≤ E) :
    ∃ subsequence : ℕ → ℕ, StrictMono subsequence ∧
      ∃ limit : ℕ → Set.Icc (-(1 + E)) (1 + E),
        Tendsto
          (fun n k =>
            ⟨edp079GalerkinPad (coefficients (subsequence n)) k,
              abs_le.mp
                (edp079GalerkinPad_abs_le
                  (coefficients (subsequence n)) E hE
                  (hEnergy (subsequence n)) k)⟩)
          atTop (𝓝 limit) := by
  let : CompactSpace (Set.Icc (-(1 + E)) (1 + E)) :=
    isCompact_iff_compactSpace.1 isCompact_Icc
  let : FirstCountableTopology (Set.Icc (-(1 + E)) (1 + E)) := inferInstance
  let : CompactSpace (ℕ → Set.Icc (-(1 + E)) (1 + E)) := Pi.compactSpace
  let : FirstCountableTopology (ℕ → Set.Icc (-(1 + E)) (1 + E)) :=
    inferInstance
  let padded : ℕ → ℕ → Set.Icc (-(1 + E)) (1 + E) :=
    fun n k =>
      ⟨edp079GalerkinPad (coefficients n) k,
        abs_le.mp
          (edp079GalerkinPad_abs_le
            (coefficients n) E hE (hEnergy n) k)⟩
  have hcompact : IsCompact (Set.univ : Set (ℕ → Set.Icc (-(1 + E)) (1 + E))) :=
    isCompact_univ
  obtain ⟨limit, _, subsequence, hsubsequence, hconverges⟩ :=
    hcompact.tendsto_subseq (fun n => Set.mem_univ (padded n))
  exact ⟨subsequence, hsubsequence, limit,
    by simpa [padded, Function.comp_def] using hconverges⟩

/-- Coordinatewise convergence preserves every finite partial-energy bound.
This is the lower-semicontinuity step needed to show that a Galerkin
coefficient limit belongs to `ℓ²`; the finite approximants must satisfy the
stated partial-sum bound. -/
theorem edp079_limit_partial_energy_bound
    (coefficients : ℕ → ℕ → ℝ) (limit : ℕ → ℝ) (E : ℝ)
    (hCoordinate :
      ∀ k, Tendsto (fun n => coefficients n k) atTop (𝓝 (limit k)))
    (hPartialEnergy :
      ∀ n m, (∑ k ∈ Finset.range m, (coefficients n k) ^ 2) ≤ E)
    (m : ℕ) :
    (∑ k ∈ Finset.range m, (limit k) ^ 2) ≤ E := by
  have hsum : ∀ m,
      Tendsto
        (fun n => ∑ k ∈ Finset.range m, (coefficients n k) ^ 2)
        atTop (𝓝 (∑ k ∈ Finset.range m, (limit k) ^ 2)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        simpa only [Finset.sum_range_succ] using
          ih.add ((hCoordinate m).pow 2)
  have hmem :
      ∀ᶠ n in atTop,
        (∑ k ∈ Finset.range m, (coefficients n k) ^ 2) ∈ Set.Iic E :=
    Filter.Eventually.of_forall (fun n => hPartialEnergy n m)
  exact isClosed_Iic.mem_of_tendsto (hsum m) hmem

/-- Uniform full Galerkin energy bounds pass to every finite partial energy
of the coordinatewise limit along the extracted subsequence. -/
theorem edp079_galerkin_limit_partial_energy_bound
    (modeCount : ℕ → ℕ)
    (coefficients : ∀ n, Fin (modeCount n) → ℝ)
    (E : ℝ)
    (hEnergy :
      ∀ n, (∑ i : Fin (modeCount n), (coefficients n i) ^ 2) ≤ E)
    (subsequence : ℕ → ℕ) (limit : ℕ → ℝ)
    (hCoordinate :
      ∀ k, Tendsto
        (fun n => edp079GalerkinPad (coefficients (subsequence n)) k)
        atTop (𝓝 (limit k)))
    (m : ℕ) :
    (∑ k ∈ Finset.range m, (limit k) ^ 2) ≤ E := by
  apply edp079_limit_partial_energy_bound
    (fun n k => edp079GalerkinPad (coefficients (subsequence n)) k)
    limit E hCoordinate
  intro n m
  exact (edp079GalerkinPad_partial_energy_le
    (coefficients (subsequence n)) m).trans
      (hEnergy (subsequence n))

/-- The coordinatewise limit is an `ℓ²` coefficient profile whenever the
finite Galerkin energies are uniformly bounded. -/
theorem edp079_galerkin_limit_coefficients_square_summable
    (modeCount : ℕ → ℕ)
    (coefficients : ∀ n, Fin (modeCount n) → ℝ)
    (E : ℝ)
    (hEnergy :
      ∀ n, (∑ i : Fin (modeCount n), (coefficients n i) ^ 2) ≤ E)
    (subsequence : ℕ → ℕ) (limit : ℕ → ℝ)
    (hCoordinate :
      ∀ k, Tendsto
        (fun n => edp079GalerkinPad (coefficients (subsequence n)) k)
        atTop (𝓝 (limit k))) :
    Summable (fun k => (limit k) ^ 2) := by
  apply summable_of_sum_range_le
  · intro k
    exact sq_nonneg (limit k)
  · intro m
    exact edp079_galerkin_limit_partial_energy_bound
      modeCount coefficients E hEnergy subsequence limit hCoordinate m

/-- Pairing of modal coefficients with a test supported on the finite set `s`. -/
def edp079FiniteSupportModalPairing
    (coefficients test : ℕ → ℝ) (s : Finset ℕ) : ℝ :=
  ∑ k ∈ s, coefficients k * test k

/-- The unit test concentrated at a single modal coordinate in `ℓ²`. -/
def edp079FiniteModalCoordinateTest (k : ℕ) :
    lp (fun _ : ℕ => ℝ) 2 :=
  lp.single 2 k 1

/-- Finite linear combinations of modal coordinate tests are dense in the
square-summable modal test space. -/
theorem edp079_finite_modal_tests_dense_in_l2 :
    (Submodule.span ℝ (Set.range edp079FiniteModalCoordinateTest)).topologicalClosure
      = ⊤ := by
  let basis : HilbertBasis ℕ ℝ (lp (fun _ : ℕ => ℝ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)
  have hbasis (k : ℕ) :
      basis k = edp079FiniteModalCoordinateTest k := by
    rw [← HilbertBasis.repr_symm_single basis k]
    change (LinearEquiv.refl ℝ (lp (fun _ : ℕ => ℝ) 2)).symm
      (lp.single 2 k (1 : ℝ)) = lp.single 2 k (1 : ℝ)
    simp
  have hrange :
      Set.range basis = Set.range edp079FiniteModalCoordinateTest := by
    ext x
    simp only [Set.mem_range]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k, (hbasis k).symm⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, hbasis k⟩
  rw [← hrange]
  exact basis.dense_span

/-- A continuous modal residual functional that vanishes on every coordinate
test vanishes on the whole `ℓ²` test space. The continuity hypothesis is the
analytic input needed to extend finite-test identities. -/
theorem edp079_continuous_modal_functional_zero_of_coordinate_tests
    (F : lp (fun _ : ℕ => ℝ) 2 →L[ℝ] ℝ)
    (hCoordinate : ∀ k, F (edp079FiniteModalCoordinateTest k) = 0) :
    ∀ test, F test = 0 := by
  have hspan :
      Submodule.span ℝ (Set.range edp079FiniteModalCoordinateTest) ≤ F.ker := by
    refine Submodule.span_le.2 ?_
    rintro x ⟨k, rfl⟩
    exact LinearMap.mem_ker.mpr (hCoordinate k)
  have hker : F.ker = ⊤ := by
    apply top_unique
    rw [← edp079_finite_modal_tests_dense_in_l2]
    exact Submodule.topologicalClosure_minimal
      (Submodule.span ℝ (Set.range edp079FiniteModalCoordinateTest))
      hspan F.isClosed_ker
  intro test
  have htest : test ∈ F.ker := by rw [hker]; simp
  exact LinearMap.mem_ker.mp htest

/-- Modewise convergence implies convergence against every finite-support
modal test. -/
theorem edp079_finiteSupport_modal_pairing_tendsto
    (coefficients : ℕ → ℕ → ℝ) (limit test : ℕ → ℝ)
    (s : Finset ℕ)
    (hCoordinate :
      ∀ k ∈ s, Tendsto (fun n => coefficients n k) atTop (𝓝 (limit k))) :
    Tendsto
      (fun n => edp079FiniteSupportModalPairing
        (coefficients n) test s)
      atTop (𝓝 (edp079FiniteSupportModalPairing limit test s)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [edp079FiniteSupportModalPairing]
  | @insert k s hk ih =>
      simp only [edp079FiniteSupportModalPairing, Finset.sum_insert hk]
      have hfirst :
          Tendsto (fun n => coefficients n k * test k) atTop
            (𝓝 (limit k * test k)) :=
        (hCoordinate k (Finset.mem_insert_self k s)).mul_const (test k)
      have hrest :
          Tendsto
            (fun n => ∑ j ∈ s, coefficients n j * test j)
            atTop (𝓝 (∑ j ∈ s, limit j * test j)) :=
        ih (fun j hj => hCoordinate j (Finset.mem_insert_of_mem hj))
      simpa using hfirst.add hrest

/-- A finite set of tested modes is eventually contained in the Galerkin
space when the mode counts tend to infinity. -/
theorem edp079_finiteSupport_modes_eventually
    (modeCount : ℕ → ℕ)
    (hModeCount : Tendsto modeCount atTop atTop)
    (s : Finset ℕ) (supportBound : ℕ)
    (hSupport : ∀ k ∈ s, k < supportBound) :
    ∀ᶠ n in atTop, ∀ k ∈ s, k < modeCount n := by
  filter_upwards
    [hModeCount.eventually (Filter.eventually_ge_atTop supportBound)] with
    n hn
  intro k hk
  exact lt_of_lt_of_le (hSupport k hk) hn

/-- Galerkin equations on all retained modes force every fixed finite-support
modal residual test to vanish eventually. -/
theorem edp079_finiteSupport_modal_pairing_eventually_zero
    (modeCount : ℕ → ℕ)
    (hModeCount : Tendsto modeCount atTop atTop)
    (residual : ℕ → ℕ → ℝ) (test : ℕ → ℝ)
    (s : Finset ℕ) (supportBound : ℕ)
    (hSupport : ∀ k ∈ s, k < supportBound)
    (hGalerkin : ∀ n k, k < modeCount n → residual n k = 0) :
    ∀ᶠ n in atTop,
      edp079FiniteSupportModalPairing (residual n) test s = 0 := by
  have hModes := edp079_finiteSupport_modes_eventually
    modeCount hModeCount s supportBound hSupport
  filter_upwards [hModes] with n hn
  unfold edp079FiniteSupportModalPairing
  apply Finset.sum_eq_zero
  intro k hk
  rw [hGalerkin n k (hn k hk)]
  simp

/-- The limiting residual annihilates every finite-support modal test when
the Galerkin equations hold on retained modes and each fixed mode converges. -/
theorem edp079_finiteSupport_modal_test_limit_zero
    (modeCount : ℕ → ℕ)
    (hModeCount : Tendsto modeCount atTop atTop)
    (residual : ℕ → ℕ → ℝ) (limit test : ℕ → ℝ)
    (s : Finset ℕ) (supportBound : ℕ)
    (hSupport : ∀ k ∈ s, k < supportBound)
    (hGalerkin : ∀ n k, k < modeCount n → residual n k = 0)
    (hCoordinate :
      ∀ k, Tendsto (fun n => residual n k) atTop (𝓝 (limit k))) :
    edp079FiniteSupportModalPairing limit test s = 0 := by
  have hPairLimit := edp079_finiteSupport_modal_pairing_tendsto
    residual limit test s (fun k _ => hCoordinate k)
  have hEventuallyZero := edp079_finiteSupport_modal_pairing_eventually_zero
    modeCount hModeCount residual test s supportBound hSupport hGalerkin
  have hPairZero :
      Tendsto (fun n => edp079FiniteSupportModalPairing
        (residual n) test s) atTop (𝓝 0) :=
    tendsto_const_nhds.congr'
      (hEventuallyZero.mono fun _ h => h.symm)
  exact tendsto_nhds_unique hPairLimit hPairZero

/-- Difference decomposition for the cubic flux `ux * uxx^2`, isolating one
factor at a time for a strong-convergence estimate. -/
theorem edp079_cubic_flux_first_difference
    (c a b aLimit bLimit : ℝ) :
    c * a * b ^ 2 - c * aLimit * bLimit ^ 2 =
      c * (a - aLimit) * b ^ 2 +
        c * aLimit * (b - bLimit) * (b + bLimit) := by
  ring

/-- Difference decomposition for the cubic flux `ux^2 * uxx`, isolating one
factor at a time for a strong-convergence estimate. -/
theorem edp079_cubic_flux_second_difference
    (c a b aLimit bLimit : ℝ) :
    c * a ^ 2 * b - c * aLimit ^ 2 * bLimit =
      c * (a - aLimit) * (a + aLimit) * b +
        c * aLimit ^ 2 * (b - bLimit) := by
  ring

instance edp079LpOne_ge_one : Fact (1 ≤ (1 : ENNReal)) := ⟨by norm_num⟩
instance edp079LpThree_ge_one : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩
instance edp079LpTop_ge_one : Fact (1 ≤ (⊤ : ENNReal)) := ⟨le_top⟩

noncomputable def edp079LpThreeHalves : ENNReal :=
  ((3 : ENNReal)⁻¹ + 3⁻¹)⁻¹

instance edp079LpThreeHalves_ge_one : Fact (1 ≤ edp079LpThreeHalves) := by
  constructor
  apply ENNReal.one_le_inv.2
  calc
    (3 : ENNReal)⁻¹ + 3⁻¹ ≤ 3⁻¹ + 3⁻¹ + 3⁻¹ :=
      le_add_of_nonneg_right (by positivity)
    _ = 1 := ENNReal.inv_three_add_inv_three

instance edp079LpHolderThreeThree :
    ENNReal.HolderTriple (3 : ENNReal) 3 edp079LpThreeHalves where
  inv_add_inv_eq_inv := by simp [edp079LpThreeHalves]

instance edp079LpHolderThreeHalvesThree :
    ENNReal.HolderTriple edp079LpThreeHalves 3 1 where
  inv_add_inv_eq_inv := by
    simp [edp079LpThreeHalves, ENNReal.inv_three_add_inv_three]

/-- Hölder multiplication `L³ × L³ → L^(3/2)` for scalar-valued fields. -/
noncomputable def edp079LpMultiply33 (μ : MeasureTheory.Measure ℝ) :
    MeasureTheory.Lp ℝ (3 : ENNReal) μ →L[ℝ]
      MeasureTheory.Lp ℝ (3 : ENNReal) μ →L[ℝ]
        MeasureTheory.Lp ℝ edp079LpThreeHalves μ :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ 3 3 edp079LpThreeHalves

/-- Hölder multiplication `L^(3/2) × L³ → L¹`. -/
noncomputable def edp079LpMultiply321 (μ : MeasureTheory.Measure ℝ) :
    MeasureTheory.Lp ℝ edp079LpThreeHalves μ →L[ℝ]
      MeasureTheory.Lp ℝ (3 : ENNReal) μ →L[ℝ]
        MeasureTheory.Lp ℝ 1 μ :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ edp079LpThreeHalves 3 1

/-- A continuous bilinear map preserves simultaneous convergence of its two
arguments. -/
theorem edp079_tendsto_continuous_bilinear
    {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G)
    (xSeq : ℕ → E) (ySeq : ℕ → F) (xLimit : E) (yLimit : F)
    (hx : Tendsto xSeq atTop (𝓝 xLimit))
    (hy : Tendsto ySeq atTop (𝓝 yLimit)) :
    Tendsto (fun n => B (xSeq n) (ySeq n)) atTop
      (𝓝 (B xLimit yLimit)) :=
  (B.continuous₂.continuousAt (x := (xLimit, yLimit))).tendsto.comp
    (hx.prodMk_nhds hy)

/-- The square of an `L²` field as an `L¹` element on any measure space. -/
noncomputable def edp079LpSquareL2
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (b : MeasureTheory.Lp ℝ (2 : ENNReal) μ) :
    MeasureTheory.Lp ℝ 1 μ :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ 2 2 1 b b

theorem edp079LpSquareL2_ae
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (b : MeasureTheory.Lp ℝ (2 : ENNReal) μ) :
    edp079LpSquareL2 μ b =ᵐ[μ] fun x => (b x) ^ 2 := by
  have h : (ContinuousLinearMap.mul ℝ ℝ).holderL μ 2 2 1 b b =ᵐ[μ]
      fun x => b x * b x :=
    (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder b b
  filter_upwards [h] with x hx
  simpa [edp079LpSquareL2, pow_two] using hx

/-- Strong `L²` convergence entails strong `L¹` convergence of the squares. -/
theorem edp079LpSquareL2_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (bSeq : ℕ → MeasureTheory.Lp ℝ (2 : ENNReal) μ)
    (bLimit : MeasureTheory.Lp ℝ (2 : ENNReal) μ)
    (hb : Tendsto bSeq atTop (𝓝 bLimit)) :
    Tendsto (fun n => edp079LpSquareL2 μ (bSeq n)) atTop
      (𝓝 (edp079LpSquareL2 μ bLimit)) :=
  edp079_tendsto_continuous_bilinear
    ((ContinuousLinearMap.mul ℝ ℝ).holderL μ 2 2 1)
    bSeq bSeq bLimit bLimit hb hb

/-- The first induration flux for an `L∞` slope and an `L²` curvature. -/
noncomputable def edp079LpCubicFluxFirstInfTwo
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (a : MeasureTheory.Lp ℝ ⊤ μ)
    (b : MeasureTheory.Lp ℝ (2 : ENNReal) μ) :
    MeasureTheory.Lp ℝ 1 μ :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ ⊤ 1 1 a (edp079LpSquareL2 μ b)

/-- The second induration flux for an `L∞` slope and an `L²` curvature. -/
noncomputable def edp079LpCubicFluxSecondInfTwo
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (a : MeasureTheory.Lp ℝ ⊤ μ)
    (b : MeasureTheory.Lp ℝ (2 : ENNReal) μ) :
    MeasureTheory.Lp ℝ 2 μ :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ ⊤ 2 2
    ((ContinuousLinearMap.mul ℝ ℝ).holderL μ ⊤ ⊤ ⊤ a a) b

theorem edp079LpCubicFluxFirstInfTwo_ae
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (a : MeasureTheory.Lp ℝ ⊤ μ)
    (b : MeasureTheory.Lp ℝ (2 : ENNReal) μ) :
    edp079LpCubicFluxFirstInfTwo μ a b =ᵐ[μ] fun x => a x * (b x) ^ 2 := by
  have hp : edp079LpCubicFluxFirstInfTwo μ a b =ᵐ[μ]
      fun x => a x * edp079LpSquareL2 μ b x := by
    exact (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder a (edp079LpSquareL2 μ b)
  filter_upwards [hp, edp079LpSquareL2_ae μ b] with x hx hs
  rw [hx, hs]

theorem edp079LpCubicFluxSecondInfTwo_ae
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (a : MeasureTheory.Lp ℝ ⊤ μ)
    (b : MeasureTheory.Lp ℝ (2 : ENNReal) μ) :
    edp079LpCubicFluxSecondInfTwo μ a b =ᵐ[μ] fun x => (a x) ^ 2 * b x := by
  let aa := (ContinuousLinearMap.mul ℝ ℝ).holderL μ ⊤ ⊤ ⊤ a a
  have hs : aa =ᵐ[μ] fun x => a x * a x := by
    exact (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder a a
  have hp : edp079LpCubicFluxSecondInfTwo μ a b =ᵐ[μ] fun x => aa x * b x := by
    exact (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder aa b
  filter_upwards [hp, hs] with x hx hs'
  rw [hx, hs', pow_two]

/-- Strong `L∞` convergence of slopes and strong `L²` convergence of
curvatures imply strong `L¹` convergence of the first flux. -/
theorem edp079LpCubicFluxFirstInfTwo_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (aSeq : ℕ → MeasureTheory.Lp ℝ ⊤ μ)
    (bSeq : ℕ → MeasureTheory.Lp ℝ (2 : ENNReal) μ)
    (aLimit : MeasureTheory.Lp ℝ ⊤ μ)
    (bLimit : MeasureTheory.Lp ℝ (2 : ENNReal) μ)
    (ha : Tendsto aSeq atTop (𝓝 aLimit))
    (hb : Tendsto bSeq atTop (𝓝 bLimit)) :
    Tendsto (fun n => edp079LpCubicFluxFirstInfTwo μ (aSeq n) (bSeq n))
      atTop (𝓝 (edp079LpCubicFluxFirstInfTwo μ aLimit bLimit)) :=
  edp079_tendsto_continuous_bilinear
    ((ContinuousLinearMap.mul ℝ ℝ).holderL μ ⊤ 1 1)
    aSeq (fun n => edp079LpSquareL2 μ (bSeq n)) aLimit
    (edp079LpSquareL2 μ bLimit) ha (edp079LpSquareL2_tendsto μ bSeq bLimit hb)

/-- Under the same strong convergences, the second flux converges in `L²`. -/
theorem edp079LpCubicFluxSecondInfTwo_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (aSeq : ℕ → MeasureTheory.Lp ℝ ⊤ μ)
    (bSeq : ℕ → MeasureTheory.Lp ℝ (2 : ENNReal) μ)
    (aLimit : MeasureTheory.Lp ℝ ⊤ μ)
    (bLimit : MeasureTheory.Lp ℝ (2 : ENNReal) μ)
    (ha : Tendsto aSeq atTop (𝓝 aLimit))
    (hb : Tendsto bSeq atTop (𝓝 bLimit)) :
    Tendsto (fun n => edp079LpCubicFluxSecondInfTwo μ (aSeq n) (bSeq n))
      atTop (𝓝 (edp079LpCubicFluxSecondInfTwo μ aLimit bLimit)) :=
  edp079_tendsto_continuous_bilinear
    ((ContinuousLinearMap.mul ℝ ℝ).holderL μ ⊤ 2 2)
    (fun n => (ContinuousLinearMap.mul ℝ ℝ).holderL μ ⊤ ⊤ ⊤ (aSeq n) (aSeq n))
    bSeq ((ContinuousLinearMap.mul ℝ ℝ).holderL μ ⊤ ⊤ ⊤ aLimit aLimit) bLimit
    (edp079_tendsto_continuous_bilinear
      ((ContinuousLinearMap.mul ℝ ℝ).holderL μ ⊤ ⊤ ⊤)
      aSeq aSeq aLimit aLimit ha ha) hb

/-- The first cubic flux as an `L¹` element, built from `L³` factors by
Hölder multiplication. -/
noncomputable def edp079LpCubicFluxFirst
    (μ : MeasureTheory.Measure ℝ)
    (a b : MeasureTheory.Lp ℝ (3 : ENNReal) μ) :
    MeasureTheory.Lp ℝ 1 μ :=
  edp079LpMultiply321 μ (edp079LpMultiply33 μ b b) a

/-- The second cubic flux as an `L¹` element, built from `L³` factors by
Hölder multiplication. -/
noncomputable def edp079LpCubicFluxSecond
    (μ : MeasureTheory.Measure ℝ)
    (a b : MeasureTheory.Lp ℝ (3 : ENNReal) μ) :
    MeasureTheory.Lp ℝ 1 μ :=
  edp079LpMultiply321 μ (edp079LpMultiply33 μ a a) b

/-- The first `L¹` flux agrees almost everywhere with the pointwise product
`a * b²`. -/
theorem edp079LpCubicFluxFirst_ae
    (μ : MeasureTheory.Measure ℝ)
    (a b : MeasureTheory.Lp ℝ (3 : ENNReal) μ) :
    edp079LpCubicFluxFirst μ a b =ᵐ[μ]
      fun x => a x * (b x) ^ 2 := by
  have hSquare :
      edp079LpMultiply33 μ b b =ᵐ[μ] fun x => b x * b x := by
    simpa [edp079LpMultiply33] using
      (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder b b
  have hProduct :
      edp079LpMultiply321 μ (edp079LpMultiply33 μ b b) a =ᵐ[μ]
        fun x => (edp079LpMultiply33 μ b b) x * a x := by
    simpa [edp079LpMultiply321] using
        (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder
          (edp079LpMultiply33 μ b b) a
  filter_upwards [hProduct, hSquare] with x hproduct hsquare
  rw [edp079LpCubicFluxFirst, hproduct, hsquare]
  ring

/-- The second `L¹` flux agrees almost everywhere with the pointwise product
`a² * b`. -/
theorem edp079LpCubicFluxSecond_ae
    (μ : MeasureTheory.Measure ℝ)
    (a b : MeasureTheory.Lp ℝ (3 : ENNReal) μ) :
    edp079LpCubicFluxSecond μ a b =ᵐ[μ]
      fun x => (a x) ^ 2 * b x := by
  have hSquare :
      edp079LpMultiply33 μ a a =ᵐ[μ] fun x => a x * a x := by
    simpa [edp079LpMultiply33] using
      (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder a a
  have hProduct :
      edp079LpMultiply321 μ (edp079LpMultiply33 μ a a) b =ᵐ[μ]
        fun x => (edp079LpMultiply33 μ a a) x * b x := by
    simpa [edp079LpMultiply321] using
      (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder
          (edp079LpMultiply33 μ a a) b
  filter_upwards [hProduct, hSquare] with x hproduct hsquare
  rw [edp079LpCubicFluxSecond, hproduct, hsquare]
  ring

/-- Strong `L³` convergence of the two factors gives strong `L¹`
convergence of the first cubic flux. -/
theorem edp079LpCubicFluxFirst_tendsto
    (μ : MeasureTheory.Measure ℝ)
    (aSeq bSeq : ℕ → MeasureTheory.Lp ℝ (3 : ENNReal) μ)
    (aLimit bLimit : MeasureTheory.Lp ℝ (3 : ENNReal) μ)
    (ha : Tendsto aSeq atTop (𝓝 aLimit))
    (hb : Tendsto bSeq atTop (𝓝 bLimit)) :
    Tendsto
      (fun n => edp079LpCubicFluxFirst μ (aSeq n) (bSeq n))
      atTop (𝓝 (edp079LpCubicFluxFirst μ aLimit bLimit)) := by
  let mul33 := edp079LpMultiply33 μ
  let mul321 := edp079LpMultiply321 μ
  have hsquare := edp079_tendsto_continuous_bilinear
    mul33 bSeq bSeq bLimit bLimit hb hb
  have hflux :
      Tendsto
        (fun n => mul321 (mul33 (bSeq n) (bSeq n)) (aSeq n))
        atTop (𝓝 (mul321 (mul33 bLimit bLimit) aLimit)) :=
    edp079_tendsto_continuous_bilinear
      mul321 (fun n => mul33 (bSeq n) (bSeq n)) aSeq
      (mul33 bLimit bLimit) aLimit hsquare ha
  exact hflux

/-- Strong `L³` convergence of the two factors gives strong `L¹`
convergence of the second cubic flux. -/
theorem edp079LpCubicFluxSecond_tendsto
    (μ : MeasureTheory.Measure ℝ)
    (aSeq bSeq : ℕ → MeasureTheory.Lp ℝ (3 : ENNReal) μ)
    (aLimit bLimit : MeasureTheory.Lp ℝ (3 : ENNReal) μ)
    (ha : Tendsto aSeq atTop (𝓝 aLimit))
    (hb : Tendsto bSeq atTop (𝓝 bLimit)) :
    Tendsto
      (fun n => edp079LpCubicFluxSecond μ (aSeq n) (bSeq n))
      atTop (𝓝 (edp079LpCubicFluxSecond μ aLimit bLimit)) := by
  let mul33 := edp079LpMultiply33 μ
  let mul321 := edp079LpMultiply321 μ
  have hsquare := edp079_tendsto_continuous_bilinear
    mul33 aSeq aSeq aLimit aLimit ha ha
  have hflux :
      Tendsto
        (fun n => mul321 (mul33 (aSeq n) (aSeq n)) (bSeq n))
        atTop (𝓝 (mul321 (mul33 aLimit aLimit) bLimit)) :=
    edp079_tendsto_continuous_bilinear
      mul321 (fun n => mul33 (aSeq n) (aSeq n)) bSeq
      (mul33 aLimit aLimit) bLimit hsquare hb
  exact hflux

/-- Pairing with a fixed `L∞` test is continuous in the `L¹` flux. -/
theorem edp079LpIntegralPairing_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (fluxSeq : ℕ → MeasureTheory.Lp ℝ 1 μ)
    (fluxLimit : MeasureTheory.Lp ℝ 1 μ)
    (test : MeasureTheory.Lp ℝ ⊤ μ)
    (hflux : Tendsto fluxSeq atTop (𝓝 fluxLimit)) :
    Tendsto
      (fun n =>
        ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 1 ⊤) (fluxSeq n) test)
      atTop
      (𝓝 (((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 1 ⊤)
        fluxLimit test)) := by
  exact edp079_tendsto_continuous_bilinear
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 1 ⊤)
    fluxSeq (fun _ => test) fluxLimit test hflux tendsto_const_nhds

/-- The `L¹`/`L∞` pairing used above is the Lebesgue integral of the product. -/
theorem edp079LpIntegralPairing_eq_integral
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (flux : MeasureTheory.Lp ℝ 1 μ)
    (test : MeasureTheory.Lp ℝ ⊤ μ) :
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 1 ⊤) flux test =
      ∫ x, flux x * test x ∂μ :=
  (ContinuousLinearMap.mul ℝ ℝ).lpPairing_eq_integral flux test

/-- The two cubic induration terms in the weak residual converge after
pairing with fixed `L∞` test derivatives, provided both state derivatives
converge strongly in `L³`. -/
theorem edp079LpCubicWeakTerms_tendsto
    (μ : MeasureTheory.Measure ℝ) (c : ℝ)
    (uxSeq uxxSeq : ℕ → MeasureTheory.Lp ℝ (3 : ENNReal) μ)
    (uxLimit uxxLimit : MeasureTheory.Lp ℝ (3 : ENNReal) μ)
    (phix phixx : MeasureTheory.Lp ℝ ⊤ μ)
    (hux : Tendsto uxSeq atTop (𝓝 uxLimit))
    (huxx : Tendsto uxxSeq atTop (𝓝 uxxLimit)) :
    Tendsto
      (fun n =>
        ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 1 ⊤)
            (c • edp079LpCubicFluxFirst μ (uxSeq n) (uxxSeq n)) phix
          +
        ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 1 ⊤)
            (c • edp079LpCubicFluxSecond μ (uxSeq n) (uxxSeq n)) phixx)
      atTop
      (𝓝 (
        ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 1 ⊤)
            (c • edp079LpCubicFluxFirst μ uxLimit uxxLimit) phix
          +
        ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 1 ⊤)
            (c • edp079LpCubicFluxSecond μ uxLimit uxxLimit) phixx)) := by
  have hFirst := edp079LpCubicFluxFirst_tendsto
    μ uxSeq uxxSeq uxLimit uxxLimit hux huxx
  have hSecond := edp079LpCubicFluxSecond_tendsto
    μ uxSeq uxxSeq uxLimit uxxLimit hux huxx
  have hFirstScaled :
      Tendsto (fun n => c • edp079LpCubicFluxFirst μ
        (uxSeq n) (uxxSeq n)) atTop
        (𝓝 (c • edp079LpCubicFluxFirst μ uxLimit uxxLimit)) :=
    hFirst.const_smul c
  have hSecondScaled :
      Tendsto (fun n => c • edp079LpCubicFluxSecond μ
        (uxSeq n) (uxxSeq n)) atTop
        (𝓝 (c • edp079LpCubicFluxSecond μ uxLimit uxxLimit)) :=
    hSecond.const_smul c
  exact
    (edp079LpIntegralPairing_tendsto μ
      (fun n => c • edp079LpCubicFluxFirst μ (uxSeq n) (uxxSeq n))
      (c • edp079LpCubicFluxFirst μ uxLimit uxxLimit)
      phix hFirstScaled).add
    (edp079LpIntegralPairing_tendsto μ
      (fun n => c • edp079LpCubicFluxSecond μ (uxSeq n) (uxxSeq n))
      (c • edp079LpCubicFluxSecond μ uxLimit uxxLimit)
      phixx hSecondScaled)

/-- A globally Lipschitz potential derivative induces a continuous centered
superposition map on `L¹`. Subtracting `Vprime 0` makes the scalar map fix
zero, as required by `Lᵖ` composition. -/
theorem edp079CenteredPotentialLipschitz
    (Vprime : ℝ → ℝ) (K : NNReal)
    (hVprime : LipschitzWith K Vprime) :
    LipschitzWith K (fun x => Vprime x - Vprime 0) :=
  LipschitzWith.of_dist_le_mul
    (f := fun x => Vprime x - Vprime 0) fun x y => by
      simpa [dist_eq_norm, sub_sub_sub_cancel_right] using
        hVprime.dist_le_mul x y

theorem edp079_centered_potential_L1_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    (Vprime : ℝ → ℝ) (K : NNReal)
    (hVprime : LipschitzWith K Vprime)
    (uSeq : ℕ → MeasureTheory.Lp ℝ 1 μ)
    (uLimit : MeasureTheory.Lp ℝ 1 μ)
    (hu : Tendsto uSeq atTop (𝓝 uLimit)) :
    Tendsto
      (fun n =>
        (edp079CenteredPotentialLipschitz Vprime K hVprime).compLp
          (by simp) (uSeq n))
      atTop
      (𝓝
        ((edp079CenteredPotentialLipschitz Vprime K hVprime).compLp
          (by simp) uLimit)) := by
  have hcontinuous : Continuous
      ((edp079CenteredPotentialLipschitz Vprime K hVprime).compLp
        (by simp) : MeasureTheory.Lp ℝ 1 μ → MeasureTheory.Lp ℝ 1 μ) :=
    LipschitzWith.continuous_compLp
      (edp079CenteredPotentialLipschitz Vprime K hVprime) (by simp)
  exact hcontinuous.continuousAt.tendsto.comp hu

/-- The `L¹` representative of `Vprime(u)`, splitting off the constant
`Vprime 0` so the centered Lipschitz composition is well-defined. -/
noncomputable def edp079LpPotential
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsFiniteMeasure μ]
    (Vprime : ℝ → ℝ) (K : NNReal)
    (hVprime : LipschitzWith K Vprime)
    (u : MeasureTheory.Lp ℝ 1 μ) :
    MeasureTheory.Lp ℝ 1 μ :=
  (edp079CenteredPotentialLipschitz Vprime K hVprime).compLp
    (by simp) u + MeasureTheory.Lp.const 1 μ (Vprime 0)

/-- The `L¹` potential representative agrees almost everywhere with the
pointwise composition `Vprime ∘ u`. -/
theorem edp079LpPotential_ae
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsFiniteMeasure μ]
    (Vprime : ℝ → ℝ) (K : NNReal)
    (hVprime : LipschitzWith K Vprime)
    (u : MeasureTheory.Lp ℝ 1 μ) :
    edp079LpPotential μ Vprime K hVprime u =ᵐ[μ]
      fun x => Vprime (u x) := by
  let centered :=
    (edp079CenteredPotentialLipschitz Vprime K hVprime).compLp
      (by simp) u
  let constant := MeasureTheory.Lp.const 1 μ (Vprime 0)
  have hCentered :=
    (edp079CenteredPotentialLipschitz Vprime K hVprime).coeFn_compLp
      (by simp) u
  have hConstant := MeasureTheory.Lp.coeFn_const 1 μ (Vprime 0)
  change (centered + constant) =ᵐ[μ] fun x => Vprime (u x)
  calc
    centered + constant =ᵐ[μ] fun x => centered x + constant x :=
      MeasureTheory.Lp.coeFn_add centered constant
    _ =ᵐ[μ] fun x => Vprime (u x) := by
      filter_upwards [hCentered, hConstant] with x hcenter hconstant
      calc
        centered x + constant x =
            (Vprime (u x) - Vprime 0) + Vprime 0 := by
          rw [hcenter, hconstant]
          rfl
        _ = Vprime (u x) := by ring

/-- Strong `L¹` convergence of the state and a globally Lipschitz `Vprime`
give strong `L¹` convergence of the full potential term. The constant
`Vprime 0` contribution is fixed because the measure is finite. -/
theorem edp079LpPotential_tendsto
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsFiniteMeasure μ]
    (Vprime : ℝ → ℝ) (K : NNReal)
    (hVprime : LipschitzWith K Vprime)
    (uSeq : ℕ → MeasureTheory.Lp ℝ 1 μ)
    (uLimit : MeasureTheory.Lp ℝ 1 μ)
    (hu : Tendsto uSeq atTop (𝓝 uLimit)) :
    Tendsto
      (fun n => edp079LpPotential μ Vprime K hVprime (uSeq n))
      atTop
      (𝓝 (edp079LpPotential μ Vprime K hVprime uLimit)) := by
  have hCentered := edp079_centered_potential_L1_tendsto
    Vprime K hVprime uSeq uLimit hu
  simpa [edp079LpPotential] using
    hCentered.add (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => MeasureTheory.Lp.const 1 μ (Vprime 0))
        atTop (𝓝 (MeasureTheory.Lp.const 1 μ (Vprime 0))))

/-- The weak potential term converges against each fixed bounded test when
`u` converges strongly in `L¹` and `Vprime` is globally Lipschitz. -/
theorem edp079LpPotentialPairing_tendsto
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsFiniteMeasure μ]
    (Vprime : ℝ → ℝ) (K : NNReal)
    (hVprime : LipschitzWith K Vprime)
    (uSeq : ℕ → MeasureTheory.Lp ℝ 1 μ)
    (uLimit : MeasureTheory.Lp ℝ 1 μ)
    (test : MeasureTheory.Lp ℝ ⊤ μ)
    (hu : Tendsto uSeq atTop (𝓝 uLimit)) :
    Tendsto
      (fun n =>
        ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 1 ⊤)
          (edp079LpPotential μ Vprime K hVprime (uSeq n)) test)
      atTop
      (𝓝 (((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 1 ⊤)
        (edp079LpPotential μ Vprime K hVprime uLimit) test)) :=
  edp079LpIntegralPairing_tendsto μ
    (fun n => edp079LpPotential μ Vprime K hVprime (uSeq n))
    (edp079LpPotential μ Vprime K hVprime uLimit) test
    (edp079LpPotential_tendsto μ Vprime K hVprime uSeq uLimit hu)

/-- The nonlinear part of the continuous weak residual converges when the
two cubic factors converge strongly in `L³` and the potential state converges
strongly in `L¹` under the stated Lipschitz hypothesis. -/
theorem edp079LpNonlinearWeakTerms_tendsto
    (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ]
    (c : ℝ) (Vprime : ℝ → ℝ) (K : NNReal)
    (hVprime : LipschitzWith K Vprime)
    (uxSeq uxxSeq : ℕ → MeasureTheory.Lp ℝ (3 : ENNReal) μ)
    (uxLimit uxxLimit : MeasureTheory.Lp ℝ (3 : ENNReal) μ)
    (uSeq : ℕ → MeasureTheory.Lp ℝ 1 μ)
    (uLimit : MeasureTheory.Lp ℝ 1 μ)
    (phix phixx phi : MeasureTheory.Lp ℝ ⊤ μ)
    (hux : Tendsto uxSeq atTop (𝓝 uxLimit))
    (huxx : Tendsto uxxSeq atTop (𝓝 uxxLimit))
    (hu : Tendsto uSeq atTop (𝓝 uLimit)) :
    Tendsto
      (fun n =>
        (((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 1 ⊤)
            (c • edp079LpCubicFluxFirst μ (uxSeq n) (uxxSeq n)) phix
          +
        ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 1 ⊤)
            (c • edp079LpCubicFluxSecond μ (uxSeq n) (uxxSeq n)) phixx)
          -
        ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 1 ⊤)
          (edp079LpPotential μ Vprime K hVprime (uSeq n)) phi)
      atTop
      (𝓝 (
        (((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 1 ⊤)
            (c • edp079LpCubicFluxFirst μ uxLimit uxxLimit) phix
          +
        ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 1 ⊤)
            (c • edp079LpCubicFluxSecond μ uxLimit uxxLimit) phixx)
          -
        ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 1 ⊤)
          (edp079LpPotential μ Vprime K hVprime uLimit) phi)) := by
  have hCubic := edp079LpCubicWeakTerms_tendsto
    μ c uxSeq uxxSeq uxLimit uxxLimit phix phixx hux huxx
  have hPotential := edp079LpPotentialPairing_tendsto
    μ Vprime K hVprime uSeq uLimit phi hu
  exact hCubic.sub hPotential

/-- Arzelà–Ascoli extracts a uniformly convergent subsequence of a
pointwise-bounded equicontinuous family of Galerkin fields on a compact domain.
The hypotheses are stated explicitly so later estimates must establish them. -/
theorem edp079_galerkin_ascoli_subsequence
    {X Y : Type*} [UniformSpace X] [CompactSpace X]
    [PseudoMetricSpace Y] [T2Space Y]
    (K : Set Y) (hK : IsCompact K)
    (approximation : ℕ → X →ᵇ Y)
    (hRange : ∀ n x, approximation n x ∈ K)
    (hEquicontinuous :
      Equicontinuous ((↑) : Set.range approximation → X → Y)) :
    ∃ limit : X →ᵇ Y,
      limit ∈ closure (Set.range approximation) ∧
      ∃ subsequence : ℕ → ℕ,
        StrictMono subsequence ∧
        Tendsto (approximation ∘ subsequence) atTop (𝓝 limit) := by
  have hcompact :
      IsCompact (closure (Set.range approximation)) :=
    BoundedContinuousFunction.arzela_ascoli
      K hK (Set.range approximation)
      (by
        intro f x hf
        rcases hf with ⟨n, rfl⟩
        exact hRange n x)
      hEquicontinuous
  obtain ⟨limit, hlimit, subsequence, hsubsequence, hconverges⟩ :=
    hcompact.tendsto_subseq (fun n => subset_closure ⟨n, rfl⟩)
  exact ⟨limit, hlimit, subsequence, hsubsequence, hconverges⟩

/-- Rellich's compact-inclusion conclusion in an abstract form: a compact
linear embedding sends every bounded sequence to a sequence with a convergent
subsequence. A concrete Sobolev inclusion must still prove
`IsCompactOperator embedding`. -/
theorem edp079_rellich_compact_embedding_subsequence
    {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [T2Space Y]
    (embedding : X →L[ℝ] Y)
    (hEmbedding : IsCompactOperator embedding)
    (sequence : ℕ → X) (R : ℝ)
    (hBound : ∀ n, ‖sequence n‖ ≤ R) :
    ∃ subsequence : ℕ → ℕ,
      StrictMono subsequence ∧
      ∃ limit : Y,
        Tendsto (fun n => embedding (sequence (subsequence n)))
          atTop (𝓝 limit) := by
  have hcompact :
      IsCompact (closure (embedding '' Metric.closedBall (0 : X) R)) :=
    hEmbedding.isCompact_closure_image_closedBall R
  obtain ⟨limit, _, subsequence, hsubsequence, hconverges⟩ :=
    hcompact.tendsto_subseq (fun n => subset_closure ⟨
      sequence n,
      by
        simpa [Metric.mem_closedBall] using hBound n,
      rfl⟩)
  exact ⟨subsequence, hsubsequence, limit, hconverges⟩

/-- Conditional `H³` compactness for the second derivative: if the chosen
`H³` realization maps the second derivative into `L² × L³` by a compact
linear operator, every uniformly `H³`-bounded Galerkin sequence has a
subsequence whose second derivatives converge strongly in both spaces.
Constructing this Sobolev realization and proving compactness of its embedding
remain separate analytical obligations. -/
theorem edp079_h3_second_derivative_strong_L2_L3_subsequence
    {H3 L2 L3 : Type*}
    [NormedAddCommGroup H3] [NormedSpace ℝ H3]
    [NormedAddCommGroup L2] [NormedSpace ℝ L2]
    [NormedAddCommGroup L3] [NormedSpace ℝ L3]
    [NormedAddCommGroup (L2 × L3)] [NormedSpace ℝ (L2 × L3)]
    [T2Space (L2 × L3)]
    (secondDerivative : H3 →L[ℝ] (L2 × L3))
    (hCompact : IsCompactOperator secondDerivative)
    (sequence : ℕ → H3) (R : ℝ)
    (hBound : ∀ n, ‖sequence n‖ ≤ R) :
    ∃ subsequence : ℕ → ℕ,
      StrictMono subsequence ∧
      ∃ limit : L2 × L3,
        Tendsto
          (fun n => secondDerivative (sequence (subsequence n)))
            atTop (𝓝 limit) := by
  have hcompact :
        IsCompact
          (closure
            (secondDerivative '' Metric.closedBall (0 : H3) R)) :=
      hCompact.isCompact_closure_image_closedBall R
  obtain ⟨limit, _, subsequence, hsubsequence, hconverges⟩ :=
      hcompact.tendsto_subseq (fun n => subset_closure ⟨
        sequence n,
        by
          simpa [Metric.mem_closedBall] using hBound n,
        rfl⟩)
  exact ⟨subsequence, hsubsequence, limit, hconverges⟩

/-- For fixed `u_x`, the second induration flux is monotone as a function
of `u_xx` when `c ≥ 0`. This is a fiberwise statement; it does not assert
joint monotonicity when `u_x` varies. -/
theorem edp079_induration_second_flux_monotone
    (c ux z₁ z₂ : ℝ) (hc : 0 ≤ c) :
    0 ≤
      (c * ux ^ 2 * z₁ - c * ux ^ 2 * z₂) * (z₁ - z₂) := by
  have hfactor :
      (c * ux ^ 2 * z₁ - c * ux ^ 2 * z₂) * (z₁ - z₂) =
        c * ux ^ 2 * (z₁ - z₂) ^ 2 := by ring
  rw [hfactor]
  positivity

/-- Scalar Minty identification for the second induration flux: if a candidate
graph point satisfies the Minty inequality against every real comparison
state, it lies on the graph `z ↦ c * ux² * z`. -/
theorem edp079_induration_second_flux_minty_identification
    (c ux z flux : ℝ) (hc : 0 ≤ c)
    (hMinty :
      ∀ y : ℝ,
        0 ≤ (flux - c * ux ^ 2 * y) * (z - y)) :
    flux = c * ux ^ 2 * z := by
  let m := c * ux ^ 2
  have hm : 0 ≤ m := by
    dsimp [m]
    positivity
  by_contra hne
  let δ := (flux - m * z) / (2 * (m + 1))
  have hplus := hMinty (z + δ)
  have hplus' : 0 ≤ -(flux - m * z) * δ + m * δ ^ 2 := by
    dsimp [m] at *
    nlinarith [hplus]
  have hδsq : δ ^ 2 = (flux - m * z) ^ 2 / (4 * (m + 1) ^ 2) := by
    dsimp [δ]
    field_simp
    ring
  rw [hδsq] at hplus'
  have hden : 0 < 4 * (m + 1) ^ 2 := by positivity
  have hbad :
      -(flux - m * z) * δ +
          m * ((flux - m * z) ^ 2 / (4 * (m + 1) ^ 2)) =
        -((flux - m * z) ^ 2 * (m + 2)) / (4 * (m + 1) ^ 2) := by
    dsimp [δ]
    field_simp
    ring
  rw [hbad] at hplus'
  have hne' : flux - m * z ≠ 0 := sub_ne_zero.mpr (by simpa [m] using hne)
  have hsq : 0 < (flux - m * z) ^ 2 := sq_pos_of_ne_zero hne'
  have hfactor : 0 < m + 2 := by linarith
  have hnumerator :
      -((flux - m * z) ^ 2 * (m + 2)) < 0 :=
    neg_lt_zero.mpr (mul_pos hsq hfactor)
  have : -((flux - m * z) ^ 2 * (m + 2)) / (4 * (m + 1) ^ 2) < 0 :=
    div_neg_of_neg_of_pos hnumerator hden
  linarith

/-- The first induration flux `u_x * u_xx²` is not monotone in `u_xx` on all
of `ℝ`, even with `c = u_x = 1`; a Minty argument for the second flux alone
therefore does not identify this first cubic term. -/
theorem edp079_induration_first_flux_not_globally_monotone :
    ¬ ∀ z₁ z₂ : ℝ,
      0 ≤ ((1 : ℝ) * (1 : ℝ) * z₁ ^ 2 -
        (1 : ℝ) * (1 : ℝ) * z₂ ^ 2) * (z₁ - z₂) := by
  intro h
  have hcounter := h (-2) 1
  norm_num at hcounter

/-- One-dimensional Poincaré estimate with a clamped left trace and a
uniform bound on the derivative: the pointwise size grows at most linearly
from the zero boundary value. -/
theorem edp079_clamped_poincare_pointwise
    {L : ℝ} (f f' : ℝ → ℝ) (K : ℝ)
    (hcont : ContinuousOn f (Set.Icc 0 L))
    (hderivCont : ContinuousOn f' (Set.Icc 0 L))
    (hderiv : ∀ x ∈ Set.Ioo 0 L, HasDerivAt f (f' x) x)
    (hderivBound : ∀ x ∈ Set.Icc 0 L, |f' x| ≤ K)
    (htrace : f 0 = 0)
    (x : ℝ) (hx : x ∈ Set.Icc 0 L) :
    |f x| ≤ K * x := by
  by_cases hx0 : x = 0
  · subst x
    simp [htrace]
  · have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    have hsub : Set.Icc 0 x ⊆ Set.Icc 0 L := by
      intro y hy
      exact ⟨hy.1, le_trans hy.2 hx.2⟩
    have hcontx : ContinuousOn f (Set.Icc 0 x) := hcont.mono hsub
    have hderivContx : ContinuousOn f' (Set.Icc 0 x) :=
      hderivCont.mono hsub
    have hderivContxu : ContinuousOn f' (Set.uIcc 0 x) := by
      simpa [Set.uIcc_of_le hx.1] using hderivContx
    have hintx : IntervalIntegrable f' MeasureTheory.volume 0 x :=
      hderivContxu.intervalIntegrable
    have hFTC :
        (∫ y : ℝ in 0..x, f' y) = f x - f 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hcontx
        (fun y hy => hderiv y ⟨hy.1, lt_of_lt_of_le hy.2 hx.2⟩)
        hintx
    have habsInt :
        IntervalIntegrable (fun y : ℝ => |f' y|)
          MeasureTheory.volume 0 x :=
      hintx.abs
    have hconstInt :
        IntervalIntegrable (fun _ : ℝ => K)
          MeasureTheory.volume 0 x :=
      intervalIntegrable_const
    have hIntBound :
        (∫ y : ℝ in 0..x, |f' y|) ≤
          ∫ y : ℝ in 0..x, K :=
      intervalIntegral.integral_mono_on hx.1 habsInt hconstInt
        (fun y hy => hderivBound y ⟨hy.1, le_trans hy.2 hx.2⟩)
    have hIntBound' :
        (∫ y : ℝ in 0..x, |f' y|) ≤ K * x := by
      rw [intervalIntegral.integral_const] at hIntBound
      simpa [sub_zero, mul_comm] using hIntBound
    calc
      |f x| = |∫ y : ℝ in 0..x, f' y| := by
        rw [hFTC, htrace, sub_zero]
      _ ≤ ∫ y : ℝ in 0..x, |f' y| :=
        intervalIntegral.abs_integral_le_integral_abs hx.1
      _ ≤ K * x := hIntBound'

/-- Cauchy–Schwarz for an interval integral, proved by integrating the
nonnegative square of the function minus its average. -/
theorem edp079_intervalIntegral_abs_le_sqrt_integral_sq
    {a b : ℝ} (g : ℝ → ℝ) (hab : a ≤ b)
    (hgCont : ContinuousOn g (Set.Icc a b)) :
    |∫ y : ℝ in a..b, g y| ≤
      Real.sqrt ((b - a) * ∫ y : ℝ in a..b, (g y) ^ 2) := by
  by_cases habEq : a = b
  · subst b
    simp
  · have habPos : a < b := lt_of_le_of_ne hab habEq
    let I := ∫ y : ℝ in a..b, g y
    let average := I / (b - a)
    have hgu : ContinuousOn g (Set.uIcc a b) := by
      simpa [Set.uIcc_of_le hab] using hgCont
    have hG2 : ContinuousOn (fun y : ℝ => (g y) ^ 2) (Set.uIcc a b) :=
      hgu.pow 2
    have hLinear :
        ContinuousOn (fun y : ℝ => (-2 * average) * g y)
          (Set.uIcc a b) :=
      continuousOn_const.mul hgu
    have hQR :
        ContinuousOn
          (fun y : ℝ => (g y) ^ 2 + (-2 * average) * g y)
          (Set.uIcc a b) :=
      hG2.add hLinear
    have hConstant :
        ContinuousOn (fun _ : ℝ => average ^ 2) (Set.uIcc a b) :=
      continuousOn_const
    have hCenter :
        ContinuousOn (fun y : ℝ => (g y - average) ^ 2)
          (Set.uIcc a b) :=
      (hgu.sub continuousOn_const).pow 2
    have hG2Int :
        IntervalIntegrable (fun y : ℝ => (g y) ^ 2)
          MeasureTheory.volume a b :=
      hG2.intervalIntegrable
    have hLinearInt :
        IntervalIntegrable (fun y : ℝ => (-2 * average) * g y)
          MeasureTheory.volume a b :=
      hLinear.intervalIntegrable
    have hQRInt :
        IntervalIntegrable
          (fun y : ℝ => (g y) ^ 2 + (-2 * average) * g y)
          MeasureTheory.volume a b :=
      hQR.intervalIntegrable
    have hConstantInt :
        IntervalIntegrable (fun _ : ℝ => average ^ 2)
          MeasureTheory.volume a b :=
      hConstant.intervalIntegrable
    have hCenterIdentity :
        (∫ y : ℝ in a..b, (g y - average) ^ 2) =
          (∫ y : ℝ in a..b, (g y) ^ 2) +
            (-2 * average) * I + average ^ 2 * (b - a) := by
      calc
        (∫ y : ℝ in a..b, (g y - average) ^ 2) =
            ∫ y : ℝ in a..b,
              ((g y) ^ 2 + (-2 * average) * g y + average ^ 2) := by
          apply intervalIntegral.integral_congr
          intro y hy
          ring
        _ =
            (∫ y : ℝ in a..b,
              (g y) ^ 2 + (-2 * average) * g y) +
              ∫ y : ℝ in a..b, average ^ 2 := by
          exact intervalIntegral.integral_add hQRInt hConstantInt
        _ =
            ((∫ y : ℝ in a..b, (g y) ^ 2) +
              ∫ y : ℝ in a..b, (-2 * average) * g y) +
              ∫ y : ℝ in a..b, average ^ 2 := by
          rw [intervalIntegral.integral_add hG2Int hLinearInt]
        _ = (∫ y : ℝ in a..b, (g y) ^ 2) +
              (-2 * average) * I + average ^ 2 * (b - a) := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const]
          simp only [I]
          ring
    have hCenterNonneg :
        0 ≤ ∫ y : ℝ in a..b, (g y - average) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)
    have hVariance :
        0 ≤ (∫ y : ℝ in a..b, (g y) ^ 2) - I ^ 2 / (b - a) := by
      have hRewrite :
          (∫ y : ℝ in a..b, (g y) ^ 2) - I ^ 2 / (b - a) =
            ∫ y : ℝ in a..b, (g y - average) ^ 2 := by
        rw [hCenterIdentity]
        dsimp [average]
        field_simp
        ring
      rw [hRewrite]
      exact hCenterNonneg
    have hQuotient :
        I ^ 2 / (b - a) ≤ ∫ y : ℝ in a..b, (g y) ^ 2 := by
      linarith
    have hSquare :
        I ^ 2 ≤ (b - a) * ∫ y : ℝ in a..b, (g y) ^ 2 := by
      simpa [mul_comm] using (div_le_iff₀ (sub_pos.mpr habPos)).mp hQuotient
    calc
      |I| = Real.sqrt (I ^ 2) := (Real.sqrt_sq_eq_abs I).symm
      _ ≤ Real.sqrt ((b - a) * ∫ y : ℝ in a..b, (g y) ^ 2) :=
        Real.sqrt_le_sqrt hSquare

/-- An `L∞` bound on the displacement gradient and an `L²` bound on the
velocity control the transport pairing appearing in the energy balance. -/
theorem edp079_transportIntegral_abs_le_of_bounds
    {L : ℝ} (hL : 0 ≤ L)
    (ux v : ℝ → ℝ) (B V : ℝ)
    (hB : 0 ≤ B)
    (hUxCont : ContinuousOn ux (Set.Icc 0 L))
    (hVCont : ContinuousOn v (Set.Icc 0 L))
    (hUxBound :
      ∀ x ∈ Set.Icc 0 L, |ux x| ≤ B)
    (hVBound :
      (∫ x : ℝ in 0..L, (v x) ^ 2) ≤ V) :
    |∫ x : ℝ in 0..L, ux x * v x| ≤
      B * Real.sqrt (L * V) := by
  have hUxContU : ContinuousOn ux (Set.uIcc 0 L) := by
    simpa [Set.uIcc_of_le hL] using hUxCont
  have hVContU : ContinuousOn v (Set.uIcc 0 L) := by
    simpa [Set.uIcc_of_le hL] using hVCont
  have hProductCont :
      ContinuousOn (fun x : ℝ => ux x * v x) (Set.uIcc 0 L) :=
    hUxContU.mul hVContU
  have hAbsProductCont :
      ContinuousOn (fun x : ℝ => |ux x * v x|) (Set.uIcc 0 L) :=
    hProductCont.abs
  have hRhsCont :
      ContinuousOn (fun x : ℝ => B * |v x|) (Set.uIcc 0 L) :=
    continuousOn_const.mul hVContU.abs
  have hProductInt :
      IntervalIntegrable (fun x : ℝ => ux x * v x)
        MeasureTheory.volume 0 L :=
    hProductCont.intervalIntegrable
  have hAbsProductInt :
      IntervalIntegrable (fun x : ℝ => |ux x * v x|)
        MeasureTheory.volume 0 L :=
    hAbsProductCont.intervalIntegrable
  have hRhsInt :
      IntervalIntegrable (fun x : ℝ => B * |v x|)
        MeasureTheory.volume 0 L :=
    hRhsCont.intervalIntegrable
  have hPointwise :
      ∀ x ∈ Set.Icc 0 L, |ux x * v x| ≤ B * |v x| := by
    intro x hx
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hUxBound x hx) (abs_nonneg _)
  have hIntegralBound :=
    intervalIntegral.integral_mono_on hL hAbsProductInt hRhsInt hPointwise
  have hVAbsCauchy :=
    edp079_intervalIntegral_abs_le_sqrt_integral_sq
      (fun x : ℝ => |v x|) hL hVCont.abs
  have hVAbsNonneg :
      0 ≤ ∫ x : ℝ in 0..L, |v x| :=
    intervalIntegral.integral_nonneg hL (fun _ _ => abs_nonneg _)
  have hVAbsSquare :
      (∫ x : ℝ in 0..L, (|v x|) ^ 2) =
        ∫ x : ℝ in 0..L, (v x) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    simp
  have hVAbsBound :
      (∫ x : ℝ in 0..L, |v x|) ≤ Real.sqrt (L * V) := by
    have hProductBound :
        L * (∫ x : ℝ in 0..L, (|v x|) ^ 2) ≤ L * V := by
      rw [hVAbsSquare]
      exact mul_le_mul_of_nonneg_left hVBound hL
    calc
      (∫ x : ℝ in 0..L, |v x|) =
          |(∫ x : ℝ in 0..L, |v x|)| := by
        rw [abs_of_nonneg hVAbsNonneg]
      _ ≤ Real.sqrt
          (L * ∫ x : ℝ in 0..L, (|v x|) ^ 2) := by
        simpa [sub_zero] using hVAbsCauchy
      _ ≤ Real.sqrt (L * V) := Real.sqrt_le_sqrt hProductBound
  calc
    |∫ x : ℝ in 0..L, ux x * v x| ≤
        ∫ x : ℝ in 0..L, |ux x * v x| :=
      intervalIntegral.abs_integral_le_integral_abs hL
    _ ≤ ∫ x : ℝ in 0..L, B * |v x| := hIntegralBound
    _ = B * ∫ x : ℝ in 0..L, |v x| := by
      rw [intervalIntegral.integral_const_mul]
    _ ≤ B * Real.sqrt (L * V) :=
      mul_le_mul_of_nonneg_left hVAbsBound hB

/-- A one-dimensional `1/2`-Hölder modulus follows from an `L²` bound on
the derivative, locally on any closed interval. -/
theorem edp079_interval_difference_le_sqrt_integral_sq
    {a b : ℝ} (f f' : ℝ → ℝ) (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderivCont : ContinuousOn f' (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x) :
    |f b - f a| ≤
      Real.sqrt ((b - a) * ∫ x : ℝ in a..b, (f' x) ^ 2) := by
  have hderivContu : ContinuousOn f' (Set.uIcc a b) := by
    simpa [Set.uIcc_of_le hab] using hderivCont
  have hFTC :
      (∫ x : ℝ in a..b, f' x) = f b - f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv
      hderivContu.intervalIntegrable
  rw [← hFTC]
  exact edp079_intervalIntegral_abs_le_sqrt_integral_sq
    f' hab hderivCont

/-- The clamped trace and an `L²` bound on the derivative give the usual
one-dimensional Poincaré pointwise estimate, without an `L∞` assumption on
the derivative. -/
theorem edp079_clamped_poincare_pointwise_L2
    {L : ℝ} (f f' : ℝ → ℝ) (E : ℝ)
    (hL : 0 ≤ L)
    (hcont : ContinuousOn f (Set.Icc 0 L))
    (hderivCont : ContinuousOn f' (Set.Icc 0 L))
    (hderiv : ∀ x ∈ Set.Ioo 0 L, HasDerivAt f (f' x) x)
    (hEnergy : (∫ y : ℝ in 0..L, (f' y) ^ 2) ≤ E)
    (htrace : f 0 = 0)
    (x : ℝ) (hx : x ∈ Set.Icc 0 L) :
    |f x| ≤ Real.sqrt (L * E) := by
  by_cases hx0 : x = 0
  · subst x
    simp [htrace]
  · have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    have hsub : Set.Icc 0 x ⊆ Set.Icc 0 L := by
      intro y hy
      exact ⟨hy.1, le_trans hy.2 hx.2⟩
    have hderivContx : ContinuousOn f' (Set.Icc 0 x) :=
      hderivCont.mono hsub
    have hderivContxu : ContinuousOn f' (Set.uIcc 0 x) := by
      simpa [Set.uIcc_of_le hx.1] using hderivContx
    have hLocalInt :
        IntervalIntegrable (fun y : ℝ => (f' y) ^ 2)
          MeasureTheory.volume 0 x :=
      (hderivContxu.pow 2).intervalIntegrable
    have hRestSub : Set.Icc x L ⊆ Set.Icc 0 L := by
      intro y hy
      exact ⟨le_trans hx.1 hy.1, hy.2⟩
    have hderivContRest : ContinuousOn f' (Set.Icc x L) :=
      hderivCont.mono hRestSub
    have hderivContRestu : ContinuousOn f' (Set.uIcc x L) := by
      simpa [Set.uIcc_of_le hx.2] using hderivContRest
    have hRestInt :
        IntervalIntegrable (fun y : ℝ => (f' y) ^ 2)
          MeasureTheory.volume x L :=
      (hderivContRestu.pow 2).intervalIntegrable
    have hGlobalContu : ContinuousOn f' (Set.uIcc 0 L) := by
      simpa [Set.uIcc_of_le hL] using hderivCont
    have hGlobalInt :
        IntervalIntegrable (fun y : ℝ => (f' y) ^ 2)
          MeasureTheory.volume 0 L :=
      (hGlobalContu.pow 2).intervalIntegrable
    have hTailNonneg :
        0 ≤ ∫ y : ℝ in x..L, (f' y) ^ 2 :=
      intervalIntegral.integral_nonneg hx.2
        (fun _ _ => sq_nonneg _)
    have hLocalEnergy :
        (∫ y : ℝ in 0..x, (f' y) ^ 2) ≤ E := by
      calc
        (∫ y : ℝ in 0..x, (f' y) ^ 2) ≤
            (∫ y : ℝ in 0..x, (f' y) ^ 2) +
              ∫ y : ℝ in x..L, (f' y) ^ 2 :=
          le_add_of_nonneg_right hTailNonneg
        _ = ∫ y : ℝ in 0..L, (f' y) ^ 2 :=
          intervalIntegral.integral_add_adjacent_intervals hLocalInt hRestInt
        _ ≤ E := hEnergy
    have hLocalNonneg :
        0 ≤ ∫ y : ℝ in 0..x, (f' y) ^ 2 :=
      intervalIntegral.integral_nonneg hx.1
        (fun _ _ => sq_nonneg _)
    have hProductBound :
        x * (∫ y : ℝ in 0..x, (f' y) ^ 2) ≤ L * E :=
      mul_le_mul hx.2 hLocalEnergy hLocalNonneg hL
    have hcontx : ContinuousOn f (Set.Icc 0 x) := hcont.mono hsub
    have hFTC :
        (∫ y : ℝ in 0..x, f' y) = f x - f 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hcontx
        (fun y hy => hderiv y ⟨hy.1, lt_of_lt_of_le hy.2 hx.2⟩)
        hderivContxu.intervalIntegrable
    have hCS :
        |∫ y : ℝ in 0..x, f' y| ≤
          Real.sqrt
            (x * ∫ y : ℝ in 0..x, (f' y) ^ 2) := by
      simpa [sub_zero] using
        edp079_intervalIntegral_abs_le_sqrt_integral_sq
          (a := 0) (b := x) f' hx.1 hderivContx
    calc
      |f x| = |∫ y : ℝ in 0..x, f' y| := by
        rw [hFTC, htrace, sub_zero]
      _ ≤ Real.sqrt
          (x * ∫ y : ℝ in 0..x, (f' y) ^ 2) := hCS
      _ ≤ Real.sqrt (L * E) := Real.sqrt_le_sqrt hProductBound

/-- The clamped trace converts an `L²` curvature bound into the pointwise
gradient bound needed to control the transport pairing. -/
theorem edp079_clamped_transportIntegral_abs_le
    {L : ℝ} (hL : 0 ≤ L)
    (ux uxx v : ℝ → ℝ)
    (hUxCont : ContinuousOn ux (Set.Icc 0 L))
    (hUxxCont : ContinuousOn uxx (Set.Icc 0 L))
    (hVCont : ContinuousOn v (Set.Icc 0 L))
    (hUxDeriv :
      ∀ x ∈ Set.Ioo 0 L, HasDerivAt ux (uxx x) x)
    (hUxZero : ux 0 = 0) :
    |∫ x : ℝ in 0..L, ux x * v x| ≤
      Real.sqrt
        (L * (∫ x : ℝ in 0..L, (uxx x) ^ 2)) *
        Real.sqrt
          (L * (∫ x : ℝ in 0..L, (v x) ^ 2)) := by
  let curvature := ∫ x : ℝ in 0..L, (uxx x) ^ 2
  let velocity := ∫ x : ℝ in 0..L, (v x) ^ 2
  have hUxPointwise :
      ∀ x ∈ Set.Icc 0 L,
        |ux x| ≤ Real.sqrt (L * curvature) := by
    intro x hx
    exact edp079_clamped_poincare_pointwise_L2
      ux uxx curvature hL hUxCont hUxxCont hUxDeriv
      (by dsimp [curvature]; exact le_rfl) hUxZero x hx
  have hPairing :=
    edp079_transportIntegral_abs_le_of_bounds
      hL ux v (Real.sqrt (L * curvature)) velocity
      (Real.sqrt_nonneg _)
      hUxCont hVCont hUxPointwise
      (by dsimp [velocity]; exact le_rfl)
  simpa [curvature, velocity] using hPairing

/-- The transport pairing is linearly controlled by a coercive kinetic-plus-
bending energy. The estimate is independent of the number of Galerkin modes. -/
theorem edp079_clamped_transportIntegral_abs_le_of_energy
    {L : ℝ} (hL : 0 ≤ L)
    (ux uxx v : ℝ → ℝ)
    (ρ₀ ε κ E : ℝ)
    (hρ₀ : 0 < ρ₀) (hε : 0 < ε) (hE : 0 ≤ E)
    (hUxCont : ContinuousOn ux (Set.Icc 0 L))
    (hUxxCont : ContinuousOn uxx (Set.Icc 0 L))
    (hVCont : ContinuousOn v (Set.Icc 0 L))
    (hUxDeriv :
      ∀ x ∈ Set.Ioo 0 L, HasDerivAt ux (uxx x) x)
    (hUxZero : ux 0 = 0)
    (hCoercive :
      (ρ₀ / 2) * (∫ x : ℝ in 0..L, (v x) ^ 2) +
        (ε / 2) * (∫ x : ℝ in 0..L, (uxx x) ^ 2) ≤ E) :
    |κ| * |∫ x : ℝ in 0..L, ux x * v x| ≤
      (|κ| * L / Real.sqrt (ρ₀ * ε)) * E := by
  let curvature := ∫ x : ℝ in 0..L, (uxx x) ^ 2
  let velocity := ∫ x : ℝ in 0..L, (v x) ^ 2
  have hCurvatureNonneg : 0 ≤ curvature := by
    dsimp [curvature]
    exact intervalIntegral.integral_nonneg hL (fun _ _ => sq_nonneg _)
  have hVelocityNonneg : 0 ≤ velocity := by
    dsimp [velocity]
    exact intervalIntegral.integral_nonneg hL (fun _ _ => sq_nonneg _)
  have hPairing :=
    edp079_clamped_transportIntegral_abs_le
      hL ux uxx v hUxCont hUxxCont hVCont hUxDeriv hUxZero
  have hRescale :
      Real.sqrt (L * curvature) * Real.sqrt (L * velocity) =
        L * Real.sqrt (curvature * velocity) := by
    calc
      Real.sqrt (L * curvature) * Real.sqrt (L * velocity) =
          (Real.sqrt L * Real.sqrt curvature) *
            (Real.sqrt L * Real.sqrt velocity) := by
        rw [Real.sqrt_mul hL, Real.sqrt_mul hL]
      _ = (Real.sqrt L * Real.sqrt L) *
          (Real.sqrt curvature * Real.sqrt velocity) := by ring
      _ = L * Real.sqrt (curvature * velocity) := by
        rw [← Real.sqrt_mul hCurvatureNonneg]
        have hsqrtL : Real.sqrt L * Real.sqrt L = L := by
          nlinarith [Real.sq_sqrt hL]
        rw [hsqrtL]
  have hEnergyScaled :
      ε * curvature + ρ₀ * velocity ≤ 2 * E := by
    nlinarith [hCoercive]
  have hEnergyScaledNonneg :
      0 ≤ ε * curvature + ρ₀ * velocity :=
    add_nonneg
      (mul_nonneg (le_of_lt hε) hCurvatureNonneg)
      (mul_nonneg (le_of_lt hρ₀) hVelocityNonneg)
  have hEnergyScaledSq :
      (ε * curvature + ρ₀ * velocity) ^ 2 ≤ (2 * E) ^ 2 := by
    have hmul := mul_le_mul hEnergyScaled hEnergyScaled
      hEnergyScaledNonneg (by positivity)
    nlinarith [hmul]
  have hProductBound :
      curvature * velocity ≤ E ^ 2 / (ρ₀ * ε) := by
    have hSquare := sq_nonneg (ε * curvature - ρ₀ * velocity)
    have hMul :
        ρ₀ * ε * (curvature * velocity) ≤ E ^ 2 := by
      nlinarith [hSquare, hEnergyScaledSq]
    exact (le_div_iff₀ (mul_pos hρ₀ hε)).2 (by nlinarith [hMul])
  have hSqrtDenominator :
      0 < Real.sqrt (ρ₀ * ε) :=
    Real.sqrt_pos.2 (mul_pos hρ₀ hε)
  have hRootBound :
      Real.sqrt (curvature * velocity) ≤
        E / Real.sqrt (ρ₀ * ε) := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · exact div_nonneg hE (le_of_lt hSqrtDenominator)
    · calc
        curvature * velocity ≤ E ^ 2 / (ρ₀ * ε) := hProductBound
        _ = (E / Real.sqrt (ρ₀ * ε)) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (le_of_lt (mul_pos hρ₀ hε))]
  calc
    |κ| * |∫ x : ℝ in 0..L, ux x * v x| ≤
        |κ| * (Real.sqrt (L * curvature) *
          Real.sqrt (L * velocity)) :=
      mul_le_mul_of_nonneg_left hPairing (abs_nonneg _)
    _ = |κ| * (L * Real.sqrt (curvature * velocity)) := by
      rw [hRescale]
    _ ≤ |κ| * (L * (E / Real.sqrt (ρ₀ * ε))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hRootBound hL) (abs_nonneg _)
    _ = (|κ| * L / Real.sqrt (ρ₀ * ε)) * E := by ring

/-- From only the `L²` derivative bound and the clamped trace, one obtains a
uniform cubic-integral bound with the one-dimensional constant
`L * sqrt(L * E)^3`. -/
theorem edp079_clamped_poincare_L3_from_L2
    {L : ℝ} (f f' : ℝ → ℝ) (E : ℝ)
    (hL : 0 ≤ L)
    (hcont : ContinuousOn f (Set.Icc 0 L))
    (hderivCont : ContinuousOn f' (Set.Icc 0 L))
    (hderiv : ∀ x ∈ Set.Ioo 0 L, HasDerivAt f (f' x) x)
    (hEnergy : (∫ y : ℝ in 0..L, (f' y) ^ 2) ≤ E)
    (htrace : f 0 = 0) :
    (∫ x : ℝ in 0..L, |f x| ^ 3) ≤
      L * (Real.sqrt (L * E)) ^ 3 := by
  have hcubeCont : ContinuousOn (fun x : ℝ => |f x| ^ 3) (Set.Icc 0 L) := by
    convert hcont.abs.pow 3 using 1
  have hcubeContu : ContinuousOn (fun x : ℝ => |f x| ^ 3) (Set.uIcc 0 L) := by
    simpa [Set.uIcc_of_le hL] using hcubeCont
  have hcubeInt :
      IntervalIntegrable (fun x : ℝ => |f x| ^ 3)
        MeasureTheory.volume 0 L :=
    hcubeContu.intervalIntegrable
  have hconstInt :
      IntervalIntegrable
        (fun _ : ℝ => (Real.sqrt (L * E)) ^ 3)
        MeasureTheory.volume 0 L :=
    intervalIntegrable_const
  have hpoint :
      ∀ x ∈ Set.Icc 0 L,
        |f x| ^ 3 ≤ (Real.sqrt (L * E)) ^ 3 := by
    intro x hx
    have hfx := edp079_clamped_poincare_pointwise_L2
      f f' E hL hcont hderivCont hderiv hEnergy htrace x hx
    exact pow_le_pow_left₀ (abs_nonneg _) hfx 3
  have hIntegral :=
    intervalIntegral.integral_mono_on hL hcubeInt hconstInt hpoint
  calc
    (∫ x : ℝ in 0..L, |f x| ^ 3) ≤
        ∫ x : ℝ in 0..L, (Real.sqrt (L * E)) ^ 3 := hIntegral
    _ = L * (Real.sqrt (L * E)) ^ 3 := by
      simp [intervalIntegral.integral_const]

/-- Cubic-integral Poincaré consequence. Thus a common `L∞` bound on `u_xx`
and the clamped trace `u_x(0)=0` give a uniform `L³` bound on `u_x`.
The energy estimate currently available controls `u_xx` only in `L²`, so it
does not establish this stronger derivative hypothesis by itself. -/
theorem edp079_clamped_poincare_L3_cubic_integral
    {L : ℝ} (f f' : ℝ → ℝ) (K : ℝ)
    (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hcont : ContinuousOn f (Set.Icc 0 L))
    (hderivCont : ContinuousOn f' (Set.Icc 0 L))
    (hderiv : ∀ x ∈ Set.Ioo 0 L, HasDerivAt f (f' x) x)
    (hderivBound : ∀ x ∈ Set.Icc 0 L, |f' x| ≤ K)
    (htrace : f 0 = 0) :
    (∫ x : ℝ in 0..L, |f x| ^ 3) ≤ K ^ 3 * L ^ 4 := by
  have hcubeInt :
      IntervalIntegrable (fun x : ℝ => |f x| ^ 3)
        MeasureTheory.volume 0 L :=
    (show ContinuousOn (fun x : ℝ => |f x| ^ 3) (Set.uIcc 0 L) from by
      have hcubeCont : ContinuousOn (fun x : ℝ => |f x| ^ 3) (Set.Icc 0 L) := by
        convert hcont.abs.pow 3 using 1
      simpa [Set.uIcc_of_le hL] using hcubeCont).intervalIntegrable
  have hconstInt :
      IntervalIntegrable (fun _ : ℝ => (K * L) ^ 3)
        MeasureTheory.volume 0 L :=
    intervalIntegrable_const
  have hpoint : ∀ x ∈ Set.Icc 0 L, |f x| ^ 3 ≤ (K * L) ^ 3 := by
    intro x hx
    have hfx := edp079_clamped_poincare_pointwise
        f f' K hcont hderivCont hderiv hderivBound htrace x hx
    have hfx' : |f x| ≤ K * L :=
      hfx.trans (mul_le_mul_of_nonneg_left hx.2 hK)
    exact pow_le_pow_left₀ (abs_nonneg _) hfx' 3
  have hIntegral :=
    intervalIntegral.integral_mono_on hL hcubeInt hconstInt hpoint
  calc
    (∫ x : ℝ in 0..L, |f x| ^ 3) ≤
        ∫ x : ℝ in 0..L, (K * L) ^ 3 := hIntegral
    _ = K ^ 3 * L ^ 4 := by
      simp [intervalIntegral.integral_const]
      ring

/-- The derivative of a clamped Galerkin approximation is its represented
second spatial derivative. -/
theorem edp079GalerkinApproximationX_hasDerivAt
    {L : ℝ} {n : ℕ}
    (basis : EDP079GalerkinFamily L n)
    (d : EDP079GalerkinCoefficients n) (x : ℝ) :
    HasDerivAt
      (edp079GalerkinApproximationX basis d)
      (edp079GalerkinApproximationXX basis d x) x := by
  have hsum :
      HasDerivAt
        (fun y : ℝ =>
          ∑ j : Fin n, d j * (basis.mode j).phix y)
        (∑ j : Fin n, d j * (basis.mode j).phixx x) x := by
    simpa using
      (HasDerivAt.fun_sum
        (u := Finset.univ)
        (A := fun j y => d j * (basis.mode j).phix y)
        (A' := fun j => d j * (basis.mode j).phixx x)
        (fun j _ => (basis.mode j).hasDerivAt_phix x |>.const_mul (d j)))
  change HasDerivAt
    (fun y : ℝ => ∑ j : Fin n, d j * (basis.mode j).phix y)
    (∑ j : Fin n, d j * (basis.mode j).phixx x) x
  exact hsum

/-- A Galerkin approximation inherits the `L³` bound for `u_x` directly
from an `L²` bound on `u_xx`; no pointwise curvature bound is assumed. -/
theorem edp079GalerkinApproximationX_L3_from_curvature_L2
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (d : EDP079GalerkinCoefficients n) (E : ℝ)
    (hL : 0 ≤ L)
    (hCurvature :
      (∫ x : ℝ in 0..L,
        (edp079GalerkinApproximationXX basis.toGalerkinFamily d x) ^ 2) ≤ E) :
    (∫ x : ℝ in 0..L,
      |edp079GalerkinApproximationX basis.toGalerkinFamily d x| ^ 3) ≤
      L * (Real.sqrt (L * E)) ^ 3 := by
  have hXcont :
      ContinuousOn
        (edp079GalerkinApproximationX basis.toGalerkinFamily d)
        (Set.Icc 0 L) := by
    simpa [Set.uIcc_of_le hL] using
      edp079GalerkinApproximationX_continuousOn basis d
  have hXXcont :
      ContinuousOn
        (edp079GalerkinApproximationXX basis.toGalerkinFamily d)
        (Set.Icc 0 L) := by
    simpa [Set.uIcc_of_le hL] using
      edp079GalerkinApproximationXX_continuousOn basis d
  exact edp079_clamped_poincare_L3_from_L2
    (edp079GalerkinApproximationX basis.toGalerkinFamily d)
    (edp079GalerkinApproximationXX basis.toGalerkinFamily d)
    E hL hXcont hXXcont
    (fun x _ => edp079GalerkinApproximationX_hasDerivAt
      basis.toGalerkinFamily d x)
    hCurvature
    (edp079GalerkinApproximationX_zero_left basis.toGalerkinFamily d)

/-- Uniform-in-dimension Galerkin `L³` bound for `u_x` from a uniform
`L²` curvature estimate and the clamped trace. -/
theorem edp079GalerkinApproximationX_uniform_L3_from_curvature_L2
    {L : ℝ} (modeCount : ℕ → ℕ)
    (basis : ∀ n, EDP079IntervalIndependentGalerkinFamily L (modeCount n))
    (d : ∀ n, EDP079GalerkinCoefficients (modeCount n))
    (E : ℝ) (hL : 0 ≤ L)
    (hCurvature :
      ∀ n,
        (∫ x : ℝ in 0..L,
          (edp079GalerkinApproximationXX
            (basis n).toGalerkinFamily (d n) x) ^ 2) ≤ E) :
    ∀ n,
      (∫ x : ℝ in 0..L,
        |edp079GalerkinApproximationX
          (basis n).toGalerkinFamily (d n) x| ^ 3) ≤
        L * (Real.sqrt (L * E)) ^ 3 := by
  intro n
  exact edp079GalerkinApproximationX_L3_from_curvature_L2
    (basis n) (d n) E hL (hCurvature n)

/-- The Galerkin energy bound controls curvature in `L²`, and the clamped
trace then gives a cubic-integral bound on `u_x`, uniformly in the mode count.
The energy hypotheses are exactly those needed by the coercive estimate. -/
theorem edp079GalerkinApproximationX_L3_from_energy
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (ρ₀ ε c E : ℝ) (P : ℝ → ℝ)
    (d v : EDP079GalerkinCoefficients n)
    (hL : 0 ≤ L) (hρ₀ : 0 < ρ₀) (hε : 0 < ε) (hc : 0 ≤ c)
    (hPcont :
      ContinuousOn
        (fun x => P (edp079GalerkinDisplacementField basis d x))
        (Set.uIcc 0 L))
    (hP :
      ∀ x, 0 ≤ P (edp079GalerkinDisplacementField basis d x))
    (hEnergy :
      edp079GalerkinDiscreteEnergy basis ρ₀ ε c P d v ≤ E) :
    (∫ x : ℝ in 0..L,
      |edp079GalerkinDisplacementFieldX basis d x| ^ 3) ≤
      L * (Real.sqrt (L * (2 * E / ε))) ^ 3 := by
  have hBounds := edp079Galerkin_coercive_L2_bounds
    basis ρ₀ ε c E P d v hL hρ₀ hε hc hPcont hP hEnergy
  simpa [edp079GalerkinDisplacementFieldX] using
    edp079GalerkinApproximationX_L3_from_curvature_L2
      basis d (2 * E / ε) hL hBounds.2

/-- Uniform-in-dimension `L³` bound for `u_x` obtained solely from a
uniform Galerkin energy bound and the stated positivity assumptions. -/
theorem edp079GalerkinApproximationX_uniform_L3_from_energy
    {L : ℝ} (modeCount : ℕ → ℕ)
    (basis : ∀ n, EDP079IntervalIndependentGalerkinFamily L (modeCount n))
    (d v : ∀ n, EDP079GalerkinCoefficients (modeCount n))
    (ρ₀ ε c E : ℝ) (P : ℝ → ℝ) (hL : 0 ≤ L)
    (hρ₀ : 0 < ρ₀) (hε : 0 < ε) (hc : 0 ≤ c)
    (hPcont :
      ∀ n,
        ContinuousOn
          (fun x => P (edp079GalerkinDisplacementField (basis n) (d n) x))
          (Set.uIcc 0 L))
    (hP :
      ∀ n x,
        0 ≤ P (edp079GalerkinDisplacementField (basis n) (d n) x))
    (hEnergy :
      ∀ n,
        edp079GalerkinDiscreteEnergy
          (basis n) ρ₀ ε c P (d n) (v n) ≤ E) :
    ∀ n,
      (∫ x : ℝ in 0..L,
        |edp079GalerkinDisplacementFieldX (basis n) (d n) x| ^ 3) ≤
        L * (Real.sqrt (L * (2 * E / ε))) ^ 3 := by
  intro n
  exact edp079GalerkinApproximationX_L3_from_energy
    (basis n) ρ₀ ε c E P (d n) (v n) hL hρ₀ hε hc
    (hPcont n) (hP n) (hEnergy n)

/-- The clamped trace and an `L²` curvature bound control both induration
fluxes uniformly in `L¹`. The first bound uses `u_x ∈ L∞`; the second uses
the same bound and Cauchy–Schwarz for `u_xx`. -/
theorem edp079_clamped_cubic_fluxes_L1_bound
    {L : ℝ} (ux uxx : ℝ → ℝ) (c E : ℝ)
    (hL : 0 ≤ L)
    (huxCont : ContinuousOn ux (Set.Icc 0 L))
    (huxxCont : ContinuousOn uxx (Set.Icc 0 L))
    (hderiv : ∀ x ∈ Set.Ioo 0 L, HasDerivAt ux (uxx x) x)
    (hCurvature : (∫ x : ℝ in 0..L, (uxx x) ^ 2) ≤ E)
    (htrace : ux 0 = 0) :
    (∫ x : ℝ in 0..L, |c * ux x * (uxx x) ^ 2|) ≤
        |c| * Real.sqrt (L * E) * E ∧
      (∫ x : ℝ in 0..L, |c * (ux x) ^ 2 * uxx x|) ≤
        |c| * (Real.sqrt (L * E)) ^ 2 * Real.sqrt (L * E) := by
  let B := Real.sqrt (L * E)
  have huxBound :
      ∀ x ∈ Set.Icc 0 L, |ux x| ≤ B :=
    fun x hx =>
      edp079_clamped_poincare_pointwise_L2
        ux uxx E hL huxCont huxxCont hderiv hCurvature htrace x hx
  have hBnonneg : 0 ≤ B := by
    dsimp [B]
    positivity
  have hcAbs : 0 ≤ |c| := abs_nonneg c
  have huxxSqCont :
      ContinuousOn (fun x : ℝ => (uxx x) ^ 2) (Set.Icc 0 L) := by
    change ContinuousOn (uxx ^ 2) (Set.Icc 0 L)
    exact huxxCont.pow 2
  have huxxSqInt :
      IntervalIntegrable (fun x : ℝ => (uxx x) ^ 2)
        MeasureTheory.volume 0 L := by
    have hcontu : ContinuousOn (fun x : ℝ => (uxx x) ^ 2)
        (Set.uIcc 0 L) := by
      simpa [Set.uIcc_of_le hL] using huxxSqCont
    exact hcontu.intervalIntegrable
  have hfirstCont :
      ContinuousOn
        (fun x : ℝ => |c * ux x * (uxx x) ^ 2|)
        (Set.Icc 0 L) := by
    exact ((continuousOn_const.mul huxCont).mul (huxxCont.pow 2)).abs
  have hfirstRhsCont :
      ContinuousOn (fun x : ℝ => (|c| * B) * (uxx x) ^ 2)
        (Set.Icc 0 L) :=
    continuousOn_const.mul huxxSqCont
  have hfirstPoint :
      ∀ x ∈ Set.Icc 0 L,
        |c * ux x * (uxx x) ^ 2| ≤ (|c| * B) * (uxx x) ^ 2 := by
    intro x hx
    have hfactor :
        |c * ux x * (uxx x) ^ 2| =
          |c| * |ux x| * (uxx x) ^ 2 := by
      simp [abs_mul, abs_pow, mul_assoc, sq_abs]
    rw [hfactor]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (huxBound x hx) hcAbs)
      (sq_nonneg _)
  have hfirstRhsInt :
      IntervalIntegrable
        (fun x : ℝ => (|c| * B) * (uxx x) ^ 2)
        MeasureTheory.volume 0 L := by
    have hcontu : ContinuousOn
        (fun x : ℝ => (|c| * B) * (uxx x) ^ 2)
        (Set.uIcc 0 L) := by
      simpa [Set.uIcc_of_le hL] using hfirstRhsCont
    exact hcontu.intervalIntegrable
  have hfirstInt :
      IntervalIntegrable
        (fun x : ℝ => |c * ux x * (uxx x) ^ 2|)
        MeasureTheory.volume 0 L := by
    have hcontu : ContinuousOn
        (fun x : ℝ => |c * ux x * (uxx x) ^ 2|)
        (Set.uIcc 0 L) := by
      simpa [Set.uIcc_of_le hL] using hfirstCont
    exact hcontu.intervalIntegrable
  have hfirstMono :=
    intervalIntegral.integral_mono_on hL
      hfirstInt
      hfirstRhsInt
      hfirstPoint
  have hfirstEval :
      (∫ x : ℝ in 0..L, (|c| * B) * (uxx x) ^ 2) =
        (|c| * B) * (∫ x : ℝ in 0..L, (uxx x) ^ 2) := by
    rw [intervalIntegral.integral_const_mul]
  have hfirstBound :
      (∫ x : ℝ in 0..L, |c * ux x * (uxx x) ^ 2|) ≤
        |c| * B * E := by
    calc
      (∫ x : ℝ in 0..L, |c * ux x * (uxx x) ^ 2|) ≤
          ∫ x : ℝ in 0..L, (|c| * B) * (uxx x) ^ 2 := hfirstMono
      _ = |c| * B * (∫ x : ℝ in 0..L, (uxx x) ^ 2) := hfirstEval
      _ ≤ |c| * B * E :=
        mul_le_mul_of_nonneg_left hCurvature (by positivity)
  have hsecondCont :
      ContinuousOn
        (fun x : ℝ => |c * (ux x) ^ 2 * uxx x|)
        (Set.Icc 0 L) := by
    exact ((continuousOn_const.mul (huxCont.pow 2)).mul huxxCont).abs
  have hsecondRhsCont :
      ContinuousOn
        (fun x : ℝ => (|c| * B ^ 2) * |uxx x|)
        (Set.Icc 0 L) :=
    continuousOn_const.mul huxxCont.abs
  have hsecondPoint :
      ∀ x ∈ Set.Icc 0 L,
        |c * (ux x) ^ 2 * uxx x| ≤
          (|c| * B ^ 2) * |uxx x| := by
    intro x hx
    have hfactor :
        |c * (ux x) ^ 2 * uxx x| =
          |c| * |ux x| ^ 2 * |uxx x| := by
      simp [abs_mul, abs_pow, mul_assoc]
    rw [hfactor]
    have hsq : |ux x| ^ 2 ≤ B ^ 2 := by
      nlinarith [abs_nonneg (ux x), huxBound x hx, hBnonneg]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq hcAbs) (abs_nonneg _)
  have hsecondRhsInt :
      IntervalIntegrable
        (fun x : ℝ => (|c| * B ^ 2) * |uxx x|)
        MeasureTheory.volume 0 L := by
    have hcontu : ContinuousOn
        (fun x : ℝ => (|c| * B ^ 2) * |uxx x|)
        (Set.uIcc 0 L) := by
      simpa [Set.uIcc_of_le hL] using hsecondRhsCont
    exact hcontu.intervalIntegrable
  have hsecondInt :
      IntervalIntegrable
        (fun x : ℝ => |c * (ux x) ^ 2 * uxx x|)
        MeasureTheory.volume 0 L := by
    have hcontu : ContinuousOn
        (fun x : ℝ => |c * (ux x) ^ 2 * uxx x|)
        (Set.uIcc 0 L) := by
      simpa [Set.uIcc_of_le hL] using hsecondCont
    exact hcontu.intervalIntegrable
  have hsecondMono :=
    intervalIntegral.integral_mono_on hL
      hsecondInt
      hsecondRhsInt
      hsecondPoint
  have huxxAbsCS :=
    edp079_intervalIntegral_abs_le_sqrt_integral_sq
      (fun x : ℝ => |uxx x|) hL huxxCont.abs
  have huxxAbsNonneg :
      0 ≤ ∫ x : ℝ in 0..L, |uxx x| :=
    intervalIntegral.integral_nonneg hL (fun _ _ => abs_nonneg _)
  have huxxAbsSq :
      (∫ x : ℝ in 0..L, (|uxx x|) ^ 2) =
        ∫ x : ℝ in 0..L, (uxx x) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    simp
  have huxxL1 :
      (∫ x : ℝ in 0..L, |uxx x|) ≤ B := by
    have hprod :
        L * (∫ x : ℝ in 0..L, (|uxx x|) ^ 2) ≤ L * E := by
      rw [huxxAbsSq]
      exact mul_le_mul_of_nonneg_left hCurvature hL
    calc
      (∫ x : ℝ in 0..L, |uxx x|) ≤
          abs (∫ x : ℝ in 0..L, |uxx x|) := le_abs_self _
      _ ≤ Real.sqrt
          (L * ∫ x : ℝ in 0..L, (|uxx x|) ^ 2) := by
        simpa [sub_zero] using huxxAbsCS
      _ ≤ B := by
        dsimp [B]
        exact Real.sqrt_le_sqrt hprod
  have hsecondEval :
      (∫ x : ℝ in 0..L, (|c| * B ^ 2) * |uxx x|) =
        (|c| * B ^ 2) * (∫ x : ℝ in 0..L, |uxx x|) := by
    rw [intervalIntegral.integral_const_mul]
  have hsecondBound :
      (∫ x : ℝ in 0..L, |c * (ux x) ^ 2 * uxx x|) ≤
        |c| * B ^ 2 * B := by
    calc
      (∫ x : ℝ in 0..L, |c * (ux x) ^ 2 * uxx x|) ≤
          ∫ x : ℝ in 0..L, (|c| * B ^ 2) * |uxx x| := hsecondMono
      _ = |c| * B ^ 2 * (∫ x : ℝ in 0..L, |uxx x|) := hsecondEval
      _ ≤ |c| * B ^ 2 * B :=
        mul_le_mul_of_nonneg_left huxxL1 (by positivity)
  constructor
  · simpa [B, mul_assoc] using hfirstBound
  · simpa [B, mul_assoc] using hsecondBound

/-- Uniform-in-time `L¹` bounds for both Galerkin induration fluxes follow
from a uniform energy bound along the trajectory. The theorem explicitly
retains that energy-bound premise; it does not derive conservation from the
projected equations. -/
theorem edp079GalerkinTrajectory_uniform_cubic_flux_L1_bounds
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (trajectory : EDP079GalerkinTrajectory n)
    (ρ₀ ε c E : ℝ) (P : ℝ → ℝ)
    (hL : 0 ≤ L) (hρ₀ : 0 < ρ₀) (hε : 0 < ε) (hc : 0 ≤ c)
    (hPcont : ∀ t,
      ContinuousOn
        (fun x => P (edp079GalerkinDisplacementField basis
          (trajectory.d t) x))
        (Set.uIcc 0 L))
    (hP : ∀ t x,
      0 ≤ P (edp079GalerkinDisplacementField basis (trajectory.d t) x))
    (hEnergy : ∀ t,
      edp079GalerkinDiscreteEnergy basis ρ₀ ε c P
        (trajectory.d t) (trajectory.dVelocity t) ≤ E) :
    ∀ t,
      (∫ x : ℝ in 0..L,
        |c * edp079GalerkinDisplacementFieldX basis
            (trajectory.d t) x *
            (edp079GalerkinDisplacementFieldXX basis (trajectory.d t) x) ^ 2|)
          ≤ |c| * Real.sqrt (L * (2 * E / ε)) * (2 * E / ε) ∧
      (∫ x : ℝ in 0..L,
        |c *
          (edp079GalerkinDisplacementFieldX basis (trajectory.d t) x) ^ 2 *
          edp079GalerkinDisplacementFieldXX basis (trajectory.d t) x|)
          ≤ |c| * (Real.sqrt (L * (2 * E / ε))) ^ 2 *
            Real.sqrt (L * (2 * E / ε)) := by
  intro t
  have hEnergyBounds := edp079Galerkin_coercive_L2_bounds
    basis ρ₀ ε c E P (trajectory.d t) (trajectory.dVelocity t)
    hL hρ₀ hε hc (hPcont t) (hP t) (hEnergy t)
  have huxCont :
      ContinuousOn
        (edp079GalerkinDisplacementFieldX basis (trajectory.d t))
        (Set.Icc 0 L) := by
      simpa [edp079GalerkinDisplacementFieldX, Set.uIcc_of_le hL] using
      edp079GalerkinApproximationX_continuousOn
        basis (trajectory.d t)
  have huxxCont :
      ContinuousOn
        (edp079GalerkinDisplacementFieldXX basis (trajectory.d t))
        (Set.Icc 0 L) := by
      simpa [edp079GalerkinDisplacementFieldXX, Set.uIcc_of_le hL] using
      edp079GalerkinApproximationXX_continuousOn
        basis (trajectory.d t)
  have hflux := edp079_clamped_cubic_fluxes_L1_bound
    (edp079GalerkinDisplacementFieldX basis (trajectory.d t))
    (edp079GalerkinDisplacementFieldXX basis (trajectory.d t))
    c (2 * E / ε) hL huxCont huxxCont
    (fun x _ => edp079GalerkinApproximationX_hasDerivAt
      basis.toGalerkinFamily (trajectory.d t) x)
    hEnergyBounds.2
    (edp079GalerkinApproximationX_zero_left
      basis.toGalerkinFamily (trajectory.d t))
  simpa [mul_assoc] using hflux

/-- Dimension- and time-uniform `L¹` bounds for the two cubic fluxes in a
Galerkin family, conditional on one common energy bound for every trajectory. -/
theorem edp079GalerkinFamily_uniform_cubic_flux_L1_bounds
    {L : ℝ} (modeCount : ℕ → ℕ)
    (basis : ∀ n, EDP079IntervalIndependentGalerkinFamily L (modeCount n))
    (trajectory : ∀ n, EDP079GalerkinTrajectory (modeCount n))
    (ρ₀ ε c E : ℝ) (P : ℝ → ℝ) (hL : 0 ≤ L)
    (hρ₀ : 0 < ρ₀) (hε : 0 < ε) (hc : 0 ≤ c)
    (hPcont : ∀ n t,
      ContinuousOn
        (fun x => P (edp079GalerkinDisplacementField (basis n)
          ((trajectory n).d t) x))
        (Set.uIcc 0 L))
    (hP : ∀ n t x,
      0 ≤ P (edp079GalerkinDisplacementField (basis n)
        ((trajectory n).d t) x))
    (hEnergy : ∀ n t,
      edp079GalerkinDiscreteEnergy (basis n) ρ₀ ε c P
        ((trajectory n).d t) ((trajectory n).dVelocity t) ≤ E) :
    ∀ n t,
      (∫ x : ℝ in 0..L,
        |c * edp079GalerkinDisplacementFieldX (basis n)
            ((trajectory n).d t) x *
            (edp079GalerkinDisplacementFieldXX (basis n)
              ((trajectory n).d t) x) ^ 2|)
          ≤ |c| * Real.sqrt (L * (2 * E / ε)) * (2 * E / ε) ∧
      (∫ x : ℝ in 0..L,
        |c *
          (edp079GalerkinDisplacementFieldX (basis n)
            ((trajectory n).d t) x) ^ 2 *
          edp079GalerkinDisplacementFieldXX (basis n)
            ((trajectory n).d t) x|)
          ≤ |c| * (Real.sqrt (L * (2 * E / ε))) ^ 2 *
            Real.sqrt (L * (2 * E / ε)) := by
  intro n t
  exact edp079GalerkinTrajectory_uniform_cubic_flux_L1_bounds
    (basis n) (trajectory n) ρ₀ ε c E P hL hρ₀ hε hc
    (hPcont n) (hP n) (hEnergy n) t

/-- Finite clamped eigenfamily interface for the fourth-order operator.
This packages extra regularity, the equation `phi'''' = μ phi`, and mass
orthonormality; it does not assert existence or completeness of such a family. -/
structure EDP079BiharmonicEigenGalerkinFamily
    (L : ℝ) (n : ℕ) extends EDP079IntervalIndependentGalerkinFamily L n where
  eigenvalue : Fin n → ℝ
  eigenvalue_nonneg : ∀ j, 0 ≤ eigenvalue j
  mode_xxx : Fin n → ℝ → ℝ
  mode_xxxx : Fin n → ℝ → ℝ
  hasDerivAt_phixx :
    ∀ j x,
      HasDerivAt
        (fun y =>
          (toEDP079IndependentGalerkinFamily.toEDP079GalerkinFamily.mode j).phixx y)
        (mode_xxx j x) x
  hasDerivAt_phixxx :
    ∀ j x,
      HasDerivAt (mode_xxx j) (mode_xxxx j x) x
  biharmonic_eigen_eq :
    ∀ j x,
      mode_xxxx j x =
        eigenvalue j *
          (toEDP079IndependentGalerkinFamily.toEDP079GalerkinFamily.mode j).phi x
  mass_orthonormal :
    edp079GalerkinMassMatrix toEDP079IntervalIndependentGalerkinFamily.toGalerkinFamily = 1

/-- Fourth spatial derivative represented in a finite biharmonic eigenfamily. -/
def edp079GalerkinApproximationXXXX
    {L : ℝ} {n : ℕ}
    (basis : EDP079BiharmonicEigenGalerkinFamily L n)
    (d : EDP079GalerkinCoefficients n) (x : ℝ) : ℝ :=
  ∑ j : Fin n, d j * basis.mode_xxxx j x

/-- In the eigenfamily interface, `u_xxxx` is exactly the Galerkin
combination with coefficients `mu_j * d_j`. -/
theorem edp079GalerkinApproximationXXXX_eq_weighted_modes
    {L : ℝ} {n : ℕ}
    (basis : EDP079BiharmonicEigenGalerkinFamily L n)
    (d : EDP079GalerkinCoefficients n) (x : ℝ) :
    edp079GalerkinApproximationXXXX basis d x =
      edp079GalerkinApproximation basis.toGalerkinFamily
        (fun j => basis.eigenvalue j * d j) x := by
  unfold edp079GalerkinApproximationXXXX edp079GalerkinApproximation
  apply Finset.sum_congr rfl
  intro j hj
  rw [basis.biharmonic_eigen_eq j x]
  simp only [EDP079IntervalIndependentGalerkinFamily_mode]
  ring

/-- The projected system permits weighting its modal residuals by
`mu_j * d_j`; identifying this weighted test with `u_xxxx` uses the
additional eigenfamily relation above. -/
theorem edp079BiharmonicEigen_weighted_residual_zero
    {L : ℝ} {n : ℕ}
    (basis : EDP079BiharmonicEigenGalerkinFamily L n)
    (trajectory : EDP079GalerkinTrajectory n)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (hSystem :
      EDP079GalerkinTrajectorySystem basis.toGalerkinFamily
        trajectory ρ₀ ν γ ε κ c Vprime)
    (t : ℝ) :
    ∑ j : Fin n,
      basis.eigenvalue j * trajectory.d t j *
        edp079GalerkinTrajectoryModeResidual basis.toGalerkinFamily
          trajectory ρ₀ ν γ ε κ c Vprime t j = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  rw [hSystem t j]
  simp

/-- Bounded continuous representative of a Galerkin derivative on the
closed spatial interval. -/
noncomputable def edp079GalerkinApproximationX_bcf
   {L : ℝ} (modeCount : ℕ → ℕ)
   (basis : ∀ n, EDP079IntervalIndependentGalerkinFamily L (modeCount n))
   (d : ∀ n, EDP079GalerkinCoefficients (modeCount n))
   (hL : 0 ≤ L) :
   ℕ → (↥(Set.Icc (0 : ℝ) L)) →ᵇ ℝ := by
 letI : CompactSpace (Set.Icc (0 : ℝ) L) :=
   isCompact_iff_compactSpace.1 isCompact_Icc
 intro n
 have hcont :
     ContinuousOn
       (edp079GalerkinApproximationX
         (basis n).toGalerkinFamily (d n))
       (Set.Icc 0 L) := by
   simpa [Set.uIcc_of_le hL] using
     edp079GalerkinApproximationX_continuousOn (basis n) (d n)
 exact BoundedContinuousFunction.mkOfCompact
   ⟨fun x : Set.Icc (0 : ℝ) L =>
       edp079GalerkinApproximationX
         (basis n).toGalerkinFamily (d n) x.1,
     hcont.domRestrict⟩

/-- A uniform `L²` curvature bound and the clamped trace give a common
one-half Hölder modulus for `u_x`; Arzelà–Ascoli therefore yields a uniformly
convergent subsequence of Galerkin derivatives. -/
theorem edp079GalerkinApproximationX_uniform_subsequence_from_curvature_L2
    {L : ℝ} (modeCount : ℕ → ℕ)
    (basis : ∀ n, EDP079IntervalIndependentGalerkinFamily L (modeCount n))
    (d : ∀ n, EDP079GalerkinCoefficients (modeCount n))
    (E : ℝ) (hL : 0 ≤ L)
    (hCurvature :
      ∀ n,
        (∫ x : ℝ in 0..L,
          (edp079GalerkinApproximationXX
            (basis n).toGalerkinFamily (d n) x) ^ 2) ≤ E) :
    ∃ limit : (↥(Set.Icc (0 : ℝ) L)) →ᵇ ℝ,
      limit ∈ closure (Set.range
        (edp079GalerkinApproximationX_bcf modeCount basis d hL)) ∧
      ∃ subsequence : ℕ → ℕ,
        StrictMono subsequence ∧
        Tendsto
          (edp079GalerkinApproximationX_bcf modeCount basis d hL ∘ subsequence)
          atTop (𝓝 limit) := by
  let X := Set.Icc (0 : ℝ) L
  let : CompactSpace X := isCompact_iff_compactSpace.1 isCompact_Icc
  let approximation := edp079GalerkinApproximationX_bcf modeCount basis d hL
  have hCurvatureNonneg :
      0 ≤ ∫ x : ℝ in 0..L,
        (edp079GalerkinApproximationXX
          (basis 0).toGalerkinFamily (d 0) x) ^ 2 :=
    intervalIntegral.integral_nonneg hL (fun _ _ => sq_nonneg _)
  have hENonneg : 0 ≤ E := le_trans hCurvatureNonneg (hCurvature 0)
  have hRange :
      ∀ n x, approximation n x ∈
        Set.Icc (-(Real.sqrt (L * E))) (Real.sqrt (L * E)) := by
    intro n x
    have hXcont :
        ContinuousOn
          (edp079GalerkinApproximationX
            (basis n).toGalerkinFamily (d n))
          (Set.Icc 0 L) := by
      simpa [Set.uIcc_of_le hL] using
        edp079GalerkinApproximationX_continuousOn (basis n) (d n)
    have hXXcont :
        ContinuousOn
          (edp079GalerkinApproximationXX
            (basis n).toGalerkinFamily (d n))
          (Set.Icc 0 L) := by
      simpa [Set.uIcc_of_le hL] using
        edp079GalerkinApproximationXX_continuousOn (basis n) (d n)
    have hpoint := edp079_clamped_poincare_pointwise_L2
      (edp079GalerkinApproximationX
        (basis n).toGalerkinFamily (d n))
      (edp079GalerkinApproximationXX
        (basis n).toGalerkinFamily (d n))
      E hL hXcont hXXcont
      (fun x _ => edp079GalerkinApproximationX_hasDerivAt
        (basis n).toGalerkinFamily (d n) x)
      (hCurvature n)
      (edp079GalerkinApproximationX_zero_left
        (basis n).toGalerkinFamily (d n))
      x.1 x.2
    exact abs_le.mp hpoint
  have hHolderOrdered :
      ∀ n (x y : X), x.1 ≤ y.1 →
        |approximation n x - approximation n y| ≤
          Real.sqrt E * Real.sqrt (dist x y) := by
    intro n x y hxy
    have hsub : Set.Icc x.1 y.1 ⊆ Set.Icc 0 L := by
        intro z hz
        exact ⟨le_trans x.2.1 hz.1, le_trans hz.2 y.2.2⟩
    have hux :
        ContinuousOn
          (edp079GalerkinApproximationX
            (basis n).toGalerkinFamily (d n))
          (Set.Icc x.1 y.1) :=
      (edp079GalerkinApproximationX_continuousOn
        (basis n) (d n)).mono (by
          simpa [Set.uIcc_of_le hL] using hsub)
    have huxx :
        ContinuousOn
          (edp079GalerkinApproximationXX
            (basis n).toGalerkinFamily (d n))
          (Set.Icc x.1 y.1) :=
      (edp079GalerkinApproximationXX_continuousOn
        (basis n) (d n)).mono (by
          simpa [Set.uIcc_of_le hL] using hsub)
    have hderiv :
        ∀ z ∈ Set.Ioo x.1 y.1,
          HasDerivAt
            (edp079GalerkinApproximationX
              (basis n).toGalerkinFamily (d n))
            (edp079GalerkinApproximationXX
              (basis n).toGalerkinFamily (d n) z) z := by
      intro z hz
      exact edp079GalerkinApproximationX_hasDerivAt
        (basis n).toGalerkinFamily (d n) z
    have hlocal :
        (∫ z : ℝ in x.1..y.1,
          (edp079GalerkinApproximationXX
            (basis n).toGalerkinFamily (d n) z) ^ 2) ≤ E := by
      have hfullInt :
          IntervalIntegrable
            (fun z : ℝ =>
              (edp079GalerkinApproximationXX
                (basis n).toGalerkinFamily (d n) z) ^ 2)
            MeasureTheory.volume 0 L := by
        have hcontu : ContinuousOn
            (fun z : ℝ =>
              (edp079GalerkinApproximationXX
                (basis n).toGalerkinFamily (d n) z) ^ 2)
            (Set.uIcc 0 L) := by
          change ContinuousOn
            ((edp079GalerkinApproximationXX
              (basis n).toGalerkinFamily (d n)) ^ 2)
            (Set.uIcc 0 L)
          exact (edp079GalerkinApproximationXX_continuousOn
            (basis n) (d n)).pow 2
        exact hcontu.intervalIntegrable
      exact (intervalIntegral.integral_mono_interval
        x.2.1 hxy y.2.2
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        hfullInt).trans (hCurvature n)
    have hmod := edp079_interval_difference_le_sqrt_integral_sq
      (edp079GalerkinApproximationX
        (basis n).toGalerkinFamily (d n))
      (edp079GalerkinApproximationXX
        (basis n).toGalerkinFamily (d n))
      hxy hux huxx hderiv
    have hprod :
        (y.1 - x.1) *
            (∫ z : ℝ in x.1..y.1,
              (edp079GalerkinApproximationXX
                (basis n).toGalerkinFamily (d n) z) ^ 2) ≤
          (y.1 - x.1) * E :=
      mul_le_mul_of_nonneg_left hlocal (sub_nonneg.mpr hxy)
    have hroot := Real.sqrt_le_sqrt hprod
    have hdist : dist x y = y.1 - x.1 := by
      change |x.1 - y.1| = y.1 - x.1
      rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
      ring
    calc
      |approximation n x - approximation n y| =
          |edp079GalerkinApproximationX
            (basis n).toGalerkinFamily (d n) x.1 -
            edp079GalerkinApproximationX
              (basis n).toGalerkinFamily (d n) y.1| := rfl
      _ = |edp079GalerkinApproximationX
            (basis n).toGalerkinFamily (d n) y.1 -
            edp079GalerkinApproximationX
              (basis n).toGalerkinFamily (d n) x.1| :=
        abs_sub_comm _ _
      _ ≤ Real.sqrt ((y.1 - x.1) *
            (∫ z : ℝ in x.1..y.1,
              (edp079GalerkinApproximationXX
                (basis n).toGalerkinFamily (d n) z) ^ 2)) := hmod
      _ ≤ Real.sqrt ((y.1 - x.1) * E) := hroot
      _ = Real.sqrt E * Real.sqrt (dist x y) := by
        rw [Real.sqrt_mul (sub_nonneg.mpr hxy), hdist]
        ring
  have hHolder :
      ∀ n (x y : X),
        |approximation n x - approximation n y| ≤
          Real.sqrt E * Real.sqrt (dist x y) := by
    intro n x y
    rcases le_total x.1 y.1 with hxy | hyx
    · exact hHolderOrdered n x y hxy
    · have hreverse := hHolderOrdered n y x hyx
      simpa [abs_sub_comm, dist_comm] using hreverse
  have hEquicontinuous :
      Equicontinuous ((↑) : Set.range approximation → X → ℝ) := by
    intro x₀
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    let C := Real.sqrt E
    let δ := (ε / (C + 1)) ^ 2
    have hratio : 0 < ε / (C + 1) := by
      dsimp [C]
      positivity
    refine ⟨δ, sq_pos_of_pos hratio, ?_⟩
    intro x hx f
    rcases f.property with ⟨n, hf⟩
    have hdist : dist x x₀ < (ε / (C + 1)) ^ 2 := by
      simpa [δ] using hx
    have hsqrt : Real.sqrt (dist x x₀) < ε / (C + 1) :=
      (Real.sqrt_lt' hratio).2 hdist
    have hscale :
        C * Real.sqrt (dist x x₀) ≤
          (C + 1) * Real.sqrt (dist x x₀) := by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      dsimp [C]
      linarith [Real.sqrt_nonneg E]
    have hden : C + 1 ≠ 0 := by
      have hpos : 0 < C + 1 := by
        dsimp [C]
        positivity
      exact ne_of_gt hpos
    have hsmall :
        (C + 1) * Real.sqrt (dist x x₀) < ε := by
      calc
        (C + 1) * Real.sqrt (dist x x₀) <
            (C + 1) * (ε / (C + 1)) :=
          mul_lt_mul_of_pos_left hsqrt (by positivity)
        _ = ε := by
          rw [div_eq_mul_inv]
          calc
            (C + 1) * (ε * (C + 1)⁻¹) =
                ε * ((C + 1) * (C + 1)⁻¹) := by ring
            _ = ε := by rw [mul_inv_cancel₀ hden, mul_one]
    have hfinal :
        |approximation n x - approximation n x₀| < ε :=
      lt_of_le_of_lt (hHolder n x x₀ |>.trans hscale) hsmall
    rw [← hf]
    change |approximation n x₀ - approximation n x| < ε
    simpa [abs_sub_comm] using hfinal
  change ∃ limit : X →ᵇ ℝ,
    limit ∈ closure (Set.range approximation) ∧
      ∃ subsequence : ℕ → ℕ,
        StrictMono subsequence ∧
        Tendsto (approximation ∘ subsequence) atTop (𝓝 limit)
  exact edp079_galerkin_ascoli_subsequence
    (Set.Icc (-(Real.sqrt (L * E))) (Real.sqrt (L * E)))
    isCompact_Icc approximation hRange hEquicontinuous

/-- At any fixed time, a common Galerkin energy bound yields a subsequence
whose spatial derivatives converge uniformly. This uses the coercive `L²`
curvature estimate, the clamped trace, and the preceding Arzelà–Ascoli lemma. -/
theorem edp079GalerkinTrajectory_uX_uniform_subsequence_from_energy_at_time
    {L : ℝ} (modeCount : ℕ → ℕ)
    (basis : ∀ n, EDP079IntervalIndependentGalerkinFamily L (modeCount n))
    (trajectory : ∀ n, EDP079GalerkinTrajectory (modeCount n))
    (ρ₀ ε c E : ℝ) (P : ℝ → ℝ) (hL : 0 ≤ L)
    (hρ₀ : 0 < ρ₀) (hε : 0 < ε) (hc : 0 ≤ c)
    (hPcont : ∀ n t,
      ContinuousOn
        (fun x => P (edp079GalerkinDisplacementField (basis n)
          ((trajectory n).d t) x))
        (Set.uIcc 0 L))
    (hP : ∀ n t x,
      0 ≤ P (edp079GalerkinDisplacementField (basis n)
        ((trajectory n).d t) x))
    (hEnergy : ∀ n t,
      edp079GalerkinDiscreteEnergy (basis n) ρ₀ ε c P
        ((trajectory n).d t) ((trajectory n).dVelocity t) ≤ E)
    (t : ℝ) :
    ∃ limit : (↥(Set.Icc (0 : ℝ) L)) →ᵇ ℝ,
      limit ∈ closure (Set.range
        (edp079GalerkinApproximationX_bcf modeCount basis
          (fun n => (trajectory n).d t) hL)) ∧
      ∃ subsequence : ℕ → ℕ,
        StrictMono subsequence ∧
        Tendsto
          (edp079GalerkinApproximationX_bcf modeCount basis
            (fun n => (trajectory n).d t) hL ∘ subsequence)
          atTop (𝓝 limit) := by
  have hCurvature :
      ∀ n,
        (∫ x : ℝ in 0..L,
          (edp079GalerkinApproximationXX
            (basis n).toGalerkinFamily ((trajectory n).d t) x) ^ 2) ≤
          2 * E / ε := by
    intro n
    exact (edp079Galerkin_coercive_L2_bounds
      (basis n) ρ₀ ε c E P ((trajectory n).d t)
      ((trajectory n).dVelocity t) hL hρ₀ hε hc
      (hPcont n t) (hP n t) (hEnergy n t)).2
  exact edp079GalerkinApproximationX_uniform_subsequence_from_curvature_L2
    modeCount basis (fun n => (trajectory n).d t)
    (2 * E / ε) hL hCurvature

/-- At a fixed time, the energy-to-curvature estimate followed by
Arzelà–Ascoli yields strong `L³` compactness of the spatial derivative.
This does not assert compactness uniformly over a time interval. -/
theorem edp079GalerkinTrajectory_uX_strong_L3_subsequence_from_energy_at_time
    {L : ℝ} (modeCount : ℕ → ℕ)
    (basis : ∀ n, EDP079IntervalIndependentGalerkinFamily L (modeCount n))
    (trajectory : ∀ n, EDP079GalerkinTrajectory (modeCount n))
    (ρ₀ ε c E : ℝ) (P : ℝ → ℝ) (hL : 0 ≤ L)
    (hρ₀ : 0 < ρ₀) (hε : 0 < ε) (hc : 0 ≤ c)
    (hPcont : ∀ n t,
      ContinuousOn
        (fun x => P (edp079GalerkinDisplacementField (basis n)
          ((trajectory n).d t) x))
        (Set.uIcc 0 L))
    (hP : ∀ n t x,
      0 ≤ P (edp079GalerkinDisplacementField (basis n)
        ((trajectory n).d t) x))
    (hEnergy : ∀ n t,
      edp079GalerkinDiscreteEnergy (basis n) ρ₀ ε c P
        ((trajectory n).d t) ((trajectory n).dVelocity t) ≤ E)
    (μ : MeasureTheory.Measure (↥(Set.Icc (0 : ℝ) L)))
    [MeasureTheory.IsFiniteMeasure μ]
    (t : ℝ) :
    ∃ limit : (↥(Set.Icc (0 : ℝ) L)) →ᵇ ℝ,
      limit ∈ closure (Set.range
        (edp079GalerkinApproximationX_bcf modeCount basis
          (fun n => (trajectory n).d t) hL)) ∧
      ∃ subsequence : ℕ → ℕ,
        StrictMono subsequence ∧
        Tendsto
          ((BoundedContinuousFunction.toLp (3 : ENNReal) μ ℝ) ∘
            edp079GalerkinApproximationX_bcf modeCount basis
              (fun n => (trajectory n).d t) hL ∘ subsequence)
          atTop
          (𝓝 ((BoundedContinuousFunction.toLp (3 : ENNReal) μ ℝ) limit)) := by
  obtain ⟨limit, hlimit, subsequence, hsubsequence, huniform⟩ :=
    edp079GalerkinTrajectory_uX_uniform_subsequence_from_energy_at_time
      modeCount basis trajectory ρ₀ ε c E P hL hρ₀ hε hc
      hPcont hP hEnergy t
  let toLpMap :
      ((↥(Set.Icc (0 : ℝ) L)) →ᵇ ℝ) →L[ℝ]
        MeasureTheory.Lp ℝ (3 : ENNReal) μ :=
    BoundedContinuousFunction.toLp (E := ℝ) (3 : ENNReal) μ ℝ
  refine ⟨limit, hlimit, subsequence, hsubsequence, ?_⟩
  exact toLpMap.continuous.continuousAt.tendsto.comp huniform

/-- Testing the time-dependent Galerkin equations with the modal velocity
coefficients gives a vanishing finite velocity-weighted residual. This is
the algebraic test needed for an energy balance; identifying it with the
derivative of the declared total energy requires additional variational
hypotheses. -/
theorem edp079GalerkinTrajectorySystem_velocity_test
    {L : ℝ} {n : ℕ}
    (basis : EDP079GalerkinFamily L n)
    (trajectory : EDP079GalerkinTrajectory n)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (hSystem :
      EDP079GalerkinTrajectorySystem basis trajectory
        ρ₀ ν γ ε κ c Vprime)
    (t : ℝ) :
    ∑ k : Fin n,
      trajectory.dVelocity t k *
        edp079GalerkinTrajectoryModeResidual basis trajectory
          ρ₀ ν γ ε κ c Vprime t k = 0 := by
  apply Finset.sum_eq_zero
  intro k hk
  rw [edp079GalerkinTrajectorySystem_mode
    basis trajectory ρ₀ ν γ ε κ c Vprime hSystem t k]
  simp

/-- Testing the induration first variation by the displacement gives four
times the quartic induration energy, independently of the trajectory. -/
theorem edp079ContinuousIndurationFirstVariation_self_test
    (L c : ℝ) (ux uxx : ℝ → ℝ) :
    (∫ x in (0 : ℝ)..L,
      edp079ContinuousIndurationFirstVariationDensity c ux uxx ux uxx x) =
        2 * c * (∫ x in (0 : ℝ)..L, (ux x) ^ 2 * (uxx x) ^ 2) := by
  have hpointwise :
      (fun x => edp079ContinuousIndurationFirstVariationDensity c ux uxx ux uxx x) =
        fun x => (2 * c) * ((ux x) ^ 2 * (uxx x) ^ 2) := by
    funext x
    simp only [edp079ContinuousIndurationFirstVariationDensity_apply]
    ring
  rw [hpointwise, intervalIntegral.integral_const_mul]

/-- The weak residual density is linear in its test triple. -/
theorem edp079ContinuousWeakResidualDensity_finset_sum_test
    {ι : Type*} (s : Finset ι)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (u ut utt ux uxx uxt : ℝ → ℝ)
    (coeff : ι → ℝ) (phi phix phixx : ι → ℝ → ℝ)
    (x : ℝ) :
    edp079ContinuousWeakResidualDensity
        ρ₀ ν γ ε κ c Vprime u ut utt ux uxx uxt
        (fun y => ∑ i ∈ s, coeff i * phi i y)
        (fun y => ∑ i ∈ s, coeff i * phix i y)
        (fun y => ∑ i ∈ s, coeff i * phixx i y)
        x =
      ∑ i ∈ s, coeff i *
        edp079ContinuousWeakResidualDensity
          ρ₀ ν γ ε κ c Vprime u ut utt ux uxx uxt
          (phi i) (phix i) (phixx i) x := by
  simp only [edp079ContinuousWeakResidualDensity_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Continuity of the Galerkin fields makes every modal weak-residual density
integrable on the finite spatial interval. -/
theorem edp079GalerkinModeResidual_intervalIntegrable_of_fields
    {L : ℝ} {n : ℕ} (hL : 0 ≤ L)
    (basis : EDP079GalerkinFamily L n)
    (trajectory : EDP079GalerkinTrajectory n)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (hVprime : Continuous Vprime) (t : ℝ)
    (hU : ContinuousOn (edp079GalerkinField basis trajectory t)
      (Set.Icc 0 L))
    (hUt : ContinuousOn (edp079GalerkinFieldT basis trajectory t)
      (Set.Icc 0 L))
    (hUtt : ContinuousOn (edp079GalerkinFieldTT basis trajectory t)
      (Set.Icc 0 L))
    (hUx : ContinuousOn (edp079GalerkinFieldX basis trajectory t)
      (Set.Icc 0 L))
    (hUxx : ContinuousOn (edp079GalerkinFieldXX basis trajectory t)
      (Set.Icc 0 L))
    (hUxt : ContinuousOn (edp079GalerkinFieldXT basis trajectory t)
      (Set.Icc 0 L)) :
    ∀ k : Fin n,
      IntervalIntegrable
        (fun x : ℝ =>
          edp079ContinuousWeakResidualDensity
            ρ₀ ν γ ε κ c Vprime
            (edp079GalerkinField basis trajectory t)
            (edp079GalerkinFieldT basis trajectory t)
            (edp079GalerkinFieldTT basis trajectory t)
            (edp079GalerkinFieldX basis trajectory t)
            (edp079GalerkinFieldXX basis trajectory t)
            (edp079GalerkinFieldXT basis trajectory t)
            (basis.mode k).phi
            (basis.mode k).phix
            (basis.mode k).phixx
            x)
        MeasureTheory.volume 0 L := by
  intro k
  have hUu : ContinuousOn (edp079GalerkinField basis trajectory t)
      (Set.uIcc 0 L) := by
    simpa [Set.uIcc_of_le hL] using hU
  have hUtu : ContinuousOn (edp079GalerkinFieldT basis trajectory t)
      (Set.uIcc 0 L) := by
    simpa [Set.uIcc_of_le hL] using hUt
  have hUttu : ContinuousOn (edp079GalerkinFieldTT basis trajectory t)
      (Set.uIcc 0 L) := by
    simpa [Set.uIcc_of_le hL] using hUtt
  have hUxu : ContinuousOn (edp079GalerkinFieldX basis trajectory t)
      (Set.uIcc 0 L) := by
    simpa [Set.uIcc_of_le hL] using hUx
  have hUxxu : ContinuousOn (edp079GalerkinFieldXX basis trajectory t)
      (Set.uIcc 0 L) := by
    simpa [Set.uIcc_of_le hL] using hUxx
  have hUxtu : ContinuousOn (edp079GalerkinFieldXT basis trajectory t)
      (Set.uIcc 0 L) := by
    simpa [Set.uIcc_of_le hL] using hUxt
  have hPhi :
      ContinuousOn (basis.mode k).phi (Set.uIcc 0 L) :=
    (basis.mode k).phi_continuousOn
  have hPhix :
      ContinuousOn (basis.mode k).phix (Set.uIcc 0 L) :=
    (basis.mode k).phix_continuousOn
  have hPhixx :
      ContinuousOn (basis.mode k).phixx (Set.uIcc 0 L) :=
    (basis.mode k).phixx_continuousOn
  have hVprimeU :
      ContinuousOn
        (fun x => Vprime (edp079GalerkinField basis trajectory t x))
        (Set.uIcc 0 L) :=
    hVprime.continuousOn.comp hUu (by intro x hx; exact Set.mem_univ _)
  have hMass :
      ContinuousOn
        (fun x => ρ₀ * edp079GalerkinFieldTT basis trajectory t x *
          (basis.mode k).phi x) (Set.uIcc 0 L) :=
    (hUttu.const_mul ρ₀).mul hPhi
  have hViscous :
      ContinuousOn
        (fun x => ν * edp079GalerkinFieldXT basis trajectory t x *
          (basis.mode k).phix x) (Set.uIcc 0 L) :=
    (hUxtu.const_mul ν).mul hPhix
  have hDamping :
      ContinuousOn
        (fun x => γ * edp079GalerkinFieldT basis trajectory t x *
          (basis.mode k).phi x) (Set.uIcc 0 L) :=
    (hUtu.const_mul γ).mul hPhi
  have hBending :
      ContinuousOn
        (fun x => ε * edp079GalerkinFieldXX basis trajectory t x *
          (basis.mode k).phixx x) (Set.uIcc 0 L) :=
    (hUxxu.const_mul ε).mul hPhixx
  have hTransport :
      ContinuousOn
        (fun x => κ * edp079GalerkinFieldX basis trajectory t x *
          (basis.mode k).phi x) (Set.uIcc 0 L) :=
    (hUxu.const_mul κ).mul hPhi
  have hPotential :
      ContinuousOn
        (fun x => Vprime (edp079GalerkinField basis trajectory t x) *
          (basis.mode k).phi x) (Set.uIcc 0 L) :=
    hVprimeU.mul hPhi
  have hIndurationFirst :
      ContinuousOn
        (fun x => c * edp079GalerkinFieldX basis trajectory t x *
          (edp079GalerkinFieldXX basis trajectory t x) ^ 2 *
          (basis.mode k).phix x) (Set.uIcc 0 L) :=
    (((hUxu.const_mul c).mul (hUxxu.pow 2)).mul hPhix)
  have hIndurationSecond :
      ContinuousOn
        (fun x => c * (edp079GalerkinFieldX basis trajectory t x) ^ 2 *
          edp079GalerkinFieldXX basis trajectory t x *
          (basis.mode k).phixx x) (Set.uIcc 0 L) :=
    (((hUxu.pow 2).const_mul c).mul hUxxu).mul hPhixx
  have hResidualCont :
      ContinuousOn
        (fun x =>
          edp079ContinuousWeakResidualDensity
            ρ₀ ν γ ε κ c Vprime
            (edp079GalerkinField basis trajectory t)
            (edp079GalerkinFieldT basis trajectory t)
            (edp079GalerkinFieldTT basis trajectory t)
            (edp079GalerkinFieldX basis trajectory t)
            (edp079GalerkinFieldXX basis trajectory t)
            (edp079GalerkinFieldXT basis trajectory t)
            (basis.mode k).phi
            (basis.mode k).phix
            (basis.mode k).phixx x)
        (Set.uIcc 0 L) := by
    have hSumCont :=
      hMass.add hViscous |>.add hDamping |>.add hBending
        |>.add hTransport |>.sub hPotential
        |>.add hIndurationFirst |>.add hIndurationSecond
    have hEq :
        (fun x =>
          edp079ContinuousWeakResidualDensity
            ρ₀ ν γ ε κ c Vprime
            (edp079GalerkinField basis trajectory t)
            (edp079GalerkinFieldT basis trajectory t)
            (edp079GalerkinFieldTT basis trajectory t)
            (edp079GalerkinFieldX basis trajectory t)
            (edp079GalerkinFieldXX basis trajectory t)
            (edp079GalerkinFieldXT basis trajectory t)
            (basis.mode k).phi
            (basis.mode k).phix
            (basis.mode k).phixx x) =
        (fun x =>
          ρ₀ * edp079GalerkinFieldTT basis trajectory t x *
              (basis.mode k).phi x +
            ν * edp079GalerkinFieldXT basis trajectory t x *
              (basis.mode k).phix x +
            γ * edp079GalerkinFieldT basis trajectory t x *
              (basis.mode k).phi x +
            ε * edp079GalerkinFieldXX basis trajectory t x *
              (basis.mode k).phixx x +
            κ * edp079GalerkinFieldX basis trajectory t x *
              (basis.mode k).phi x -
            Vprime (edp079GalerkinField basis trajectory t x) *
              (basis.mode k).phi x +
            c * edp079GalerkinFieldX basis trajectory t x *
              (edp079GalerkinFieldXX basis trajectory t x) ^ 2 *
              (basis.mode k).phix x +
            c * (edp079GalerkinFieldX basis trajectory t x) ^ 2 *
              edp079GalerkinFieldXX basis trajectory t x *
              (basis.mode k).phixx x) := by
      funext x
      simp [edp079ContinuousWeakResidualDensity_apply]
    rw [hEq]
    exact hSumCont
  exact hResidualCont.intervalIntegrable

/-- The weak residual tested against any finite modal combination equals the
same combination of modal residuals. -/
theorem edp079GalerkinTrajectory_weighted_residual_eq_at
    {L : ℝ} {n : ℕ}
    (basis : EDP079GalerkinFamily L n)
    (trajectory : EDP079GalerkinTrajectory n)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (t : ℝ) (coeff : Fin n → ℝ)
    (hModeIntegrable :
      ∀ k : Fin n,
        IntervalIntegrable
          (fun x : ℝ =>
            edp079ContinuousWeakResidualDensity
              ρ₀ ν γ ε κ c Vprime
              (edp079GalerkinField basis trajectory t)
              (edp079GalerkinFieldT basis trajectory t)
              (edp079GalerkinFieldTT basis trajectory t)
              (edp079GalerkinFieldX basis trajectory t)
              (edp079GalerkinFieldXX basis trajectory t)
              (edp079GalerkinFieldXT basis trajectory t)
              (basis.mode k).phi
              (basis.mode k).phix
              (basis.mode k).phixx
              x)
          MeasureTheory.volume 0 L) :
    edp079ContinuousWeakResidual L ρ₀ ν γ ε κ c Vprime
      (edp079GalerkinField basis trajectory t)
      (edp079GalerkinFieldT basis trajectory t)
      (edp079GalerkinFieldTT basis trajectory t)
      (edp079GalerkinFieldX basis trajectory t)
      (edp079GalerkinFieldXX basis trajectory t)
      (edp079GalerkinFieldXT basis trajectory t)
      (fun x : ℝ => ∑ k : Fin n, coeff k * (basis.mode k).phi x)
      (fun x : ℝ => ∑ k : Fin n, coeff k * (basis.mode k).phix x)
      (fun x : ℝ => ∑ k : Fin n, coeff k * (basis.mode k).phixx x) =
    ∑ k : Fin n,
      coeff k *
        edp079GalerkinTrajectoryModeResidual basis trajectory
          ρ₀ ν γ ε κ c Vprime t k := by
  let modeDensity : Fin n → ℝ → ℝ := fun k x =>
    edp079ContinuousWeakResidualDensity
      ρ₀ ν γ ε κ c Vprime
      (edp079GalerkinField basis trajectory t)
      (edp079GalerkinFieldT basis trajectory t)
      (edp079GalerkinFieldTT basis trajectory t)
      (edp079GalerkinFieldX basis trajectory t)
      (edp079GalerkinFieldXX basis trajectory t)
      (edp079GalerkinFieldXT basis trajectory t)
      (basis.mode k).phi
      (basis.mode k).phix
      (basis.mode k).phixx
      x
  let weightedDensity : Fin n → ℝ → ℝ := fun k x =>
    coeff k * modeDensity k x
  have hDensitySum (x : ℝ) :
      edp079ContinuousWeakResidualDensity
          ρ₀ ν γ ε κ c Vprime
          (edp079GalerkinField basis trajectory t)
          (edp079GalerkinFieldT basis trajectory t)
          (edp079GalerkinFieldTT basis trajectory t)
          (edp079GalerkinFieldX basis trajectory t)
          (edp079GalerkinFieldXX basis trajectory t)
          (edp079GalerkinFieldXT basis trajectory t)
          (fun y : ℝ => ∑ k : Fin n, coeff k * (basis.mode k).phi y)
          (fun y : ℝ => ∑ k : Fin n, coeff k * (basis.mode k).phix y)
          (fun y : ℝ => ∑ k : Fin n, coeff k * (basis.mode k).phixx y)
          x =
        (∑ k : Fin n, weightedDensity k) x := by
    simpa [weightedDensity, modeDensity] using
        (edp079ContinuousWeakResidualDensity_finset_sum_test
          Finset.univ ρ₀ ν γ ε κ c Vprime
          (edp079GalerkinField basis trajectory t)
          (edp079GalerkinFieldT basis trajectory t)
          (edp079GalerkinFieldTT basis trajectory t)
          (edp079GalerkinFieldX basis trajectory t)
          (edp079GalerkinFieldXX basis trajectory t)
          (edp079GalerkinFieldXT basis trajectory t)
          coeff
          (fun k => (basis.mode k).phi)
          (fun k => (basis.mode k).phix)
          (fun k => (basis.mode k).phixx)
          x)
  have hIntegrable :
      ∀ k : Fin n,
        IntervalIntegrable (weightedDensity k)
          MeasureTheory.volume 0 L := by
    intro k
    exact (hModeIntegrable k).const_mul (coeff k)
  have integral_finset_sum :
      ∀ (s : Finset (Fin n)) (f : Fin n → ℝ → ℝ),
        (∀ k ∈ s,
          IntervalIntegrable (f k) MeasureTheory.volume 0 L) →
        (∫ x : ℝ in 0..L, (∑ k ∈ s, f k) x) =
          ∑ k ∈ s, ∫ x : ℝ in 0..L, f k x := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty =>
        simp
    | @insert k s hk hs =>
        have hfk : IntervalIntegrable (f k) MeasureTheory.volume 0 L :=
          hf k (Finset.mem_insert_self k s)
        have hfs : ∀ j ∈ s, IntervalIntegrable (f j) MeasureTheory.volume 0 L := by
          intro j hj
          exact hf j (Finset.mem_insert_of_mem hj)
        have hsum : IntervalIntegrable (∑ j ∈ s, f j)
            MeasureTheory.volume 0 L :=
          IntervalIntegrable.sum s hfs
        calc
          (∫ x : ℝ in 0..L, (∑ j ∈ insert k s, f j) x) =
              ∫ x : ℝ in 0..L, (f k + ∑ j ∈ s, f j) x := by
                rw [Finset.sum_insert hk]
          _ = (∫ x : ℝ in 0..L, f k x) +
                ∫ x : ℝ in 0..L, (∑ j ∈ s, f j) x :=
              intervalIntegral.integral_add hfk hsum
          _ = (∫ x : ℝ in 0..L, f k x) +
                ∑ j ∈ s, ∫ x : ℝ in 0..L, f j x := by
              rw [hs hfs]
          _ = ∑ j ∈ insert k s, ∫ x : ℝ in 0..L, f j x := by
              rw [Finset.sum_insert hk]
  calc
    edp079ContinuousWeakResidual L ρ₀ ν γ ε κ c Vprime
        (edp079GalerkinField basis trajectory t)
        (edp079GalerkinFieldT basis trajectory t)
        (edp079GalerkinFieldTT basis trajectory t)
        (edp079GalerkinFieldX basis trajectory t)
        (edp079GalerkinFieldXX basis trajectory t)
        (edp079GalerkinFieldXT basis trajectory t)
        (fun x : ℝ => ∑ k : Fin n, coeff k * (basis.mode k).phi x)
        (fun x : ℝ => ∑ k : Fin n, coeff k * (basis.mode k).phix x)
        (fun x : ℝ => ∑ k : Fin n, coeff k * (basis.mode k).phixx x) =
      ∫ x : ℝ in 0..L, (∑ k : Fin n, weightedDensity k) x := by
        unfold edp079ContinuousWeakResidual
        apply intervalIntegral.integral_congr
        intro x hx
        exact hDensitySum x
    _ = ∑ k : Fin n, ∫ x : ℝ in 0..L, weightedDensity k x := by
      rw [← integral_finset_sum Finset.univ weightedDensity
        (by simpa using hIntegrable)]
    _ = ∑ k : Fin n,
        coeff k *
          edp079GalerkinTrajectoryModeResidual basis trajectory
            ρ₀ ν γ ε κ c Vprime t k := by
      apply Finset.sum_congr rfl
      intro k hk
      change (∫ x : ℝ in 0..L,
          coeff k * modeDensity k x) =
        coeff k *
          edp079GalerkinTrajectoryModeResidual basis trajectory
            ρ₀ ν γ ε κ c Vprime t k
      rw [intervalIntegral.integral_const_mul]
      rfl

/-- The velocity test is a specialization of the weighted modal identity. -/
theorem edp079GalerkinTrajectory_velocity_residual_eq_at
    {L : ℝ} {n : ℕ}
    (basis : EDP079GalerkinFamily L n)
    (trajectory : EDP079GalerkinTrajectory n)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (t : ℝ)
    (hModeIntegrable :
      ∀ k : Fin n,
        IntervalIntegrable
          (fun x : ℝ =>
            edp079ContinuousWeakResidualDensity
              ρ₀ ν γ ε κ c Vprime
              (edp079GalerkinField basis trajectory t)
              (edp079GalerkinFieldT basis trajectory t)
              (edp079GalerkinFieldTT basis trajectory t)
              (edp079GalerkinFieldX basis trajectory t)
              (edp079GalerkinFieldXX basis trajectory t)
              (edp079GalerkinFieldXT basis trajectory t)
              (basis.mode k).phi (basis.mode k).phix (basis.mode k).phixx x)
          MeasureTheory.volume 0 L) :
    edp079ContinuousWeakResidual L ρ₀ ν γ ε κ c Vprime
      (edp079GalerkinField basis trajectory t)
      (edp079GalerkinFieldT basis trajectory t)
      (edp079GalerkinFieldTT basis trajectory t)
      (edp079GalerkinFieldX basis trajectory t)
      (edp079GalerkinFieldXX basis trajectory t)
      (edp079GalerkinFieldXT basis trajectory t)
      (edp079GalerkinFieldT basis trajectory t)
      (edp079GalerkinFieldXT basis trajectory t)
      (fun x : ℝ =>
        ∑ k : Fin n, trajectory.dVelocity t k * (basis.mode k).phixx x) =
    ∑ k : Fin n,
      trajectory.dVelocity t k *
        edp079GalerkinTrajectoryModeResidual basis trajectory
          ρ₀ ν γ ε κ c Vprime t k := by
  exact edp079GalerkinTrajectory_weighted_residual_eq_at
    basis trajectory ρ₀ ν γ ε κ c Vprime t (trajectory.dVelocity t) hModeIntegrable

/-- The Galerkin equations imply the continuous weak residual vanishes when
tested by the Galerkin displacement and its spatial derivatives. -/
theorem edp079GalerkinTrajectorySystem_continuous_displacement_test_at
    {L : ℝ} {n : ℕ}
    (basis : EDP079GalerkinFamily L n)
    (trajectory : EDP079GalerkinTrajectory n)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (hSystem :
      EDP079GalerkinTrajectorySystem basis trajectory
        ρ₀ ν γ ε κ c Vprime)
    (t : ℝ)
    (hModeIntegrable :
      ∀ k : Fin n,
        IntervalIntegrable
          (fun x : ℝ =>
            edp079ContinuousWeakResidualDensity
              ρ₀ ν γ ε κ c Vprime
              (edp079GalerkinField basis trajectory t)
              (edp079GalerkinFieldT basis trajectory t)
              (edp079GalerkinFieldTT basis trajectory t)
              (edp079GalerkinFieldX basis trajectory t)
              (edp079GalerkinFieldXX basis trajectory t)
              (edp079GalerkinFieldXT basis trajectory t)
              (basis.mode k).phi (basis.mode k).phix (basis.mode k).phixx x)
          MeasureTheory.volume 0 L) :
    edp079ContinuousWeakResidual L ρ₀ ν γ ε κ c Vprime
      (edp079GalerkinField basis trajectory t)
      (edp079GalerkinFieldT basis trajectory t)
      (edp079GalerkinFieldTT basis trajectory t)
      (edp079GalerkinFieldX basis trajectory t)
      (edp079GalerkinFieldXX basis trajectory t)
      (edp079GalerkinFieldXT basis trajectory t)
      (edp079GalerkinField basis trajectory t)
      (edp079GalerkinFieldX basis trajectory t)
      (edp079GalerkinFieldXX basis trajectory t) = 0 := by
  have hsum :
      (∑ k : Fin n, trajectory.d t k *
        edp079GalerkinTrajectoryModeResidual basis trajectory
          ρ₀ ν γ ε κ c Vprime t k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [edp079GalerkinTrajectorySystem_mode
      basis trajectory ρ₀ ν γ ε κ c Vprime hSystem t k]
    simp
  exact (edp079GalerkinTrajectory_weighted_residual_eq_at
    basis trajectory ρ₀ ν γ ε κ c Vprime t
    (trajectory.d t) hModeIntegrable).trans hsum

/-- The all-times form follows by selecting the mode integrability hypothesis
at the requested time. -/
theorem edp079GalerkinTrajectory_velocity_residual_eq
    {L : ℝ} {n : ℕ}
    (basis : EDP079GalerkinFamily L n)
    (trajectory : EDP079GalerkinTrajectory n)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (hModeIntegrable :
      ∀ (t : ℝ) (k : Fin n),
        IntervalIntegrable
          (fun x : ℝ =>
            edp079ContinuousWeakResidualDensity
              ρ₀ ν γ ε κ c Vprime
              (edp079GalerkinField basis trajectory t)
              (edp079GalerkinFieldT basis trajectory t)
              (edp079GalerkinFieldTT basis trajectory t)
              (edp079GalerkinFieldX basis trajectory t)
              (edp079GalerkinFieldXX basis trajectory t)
              (edp079GalerkinFieldXT basis trajectory t)
              (basis.mode k).phi
              (basis.mode k).phix
              (basis.mode k).phixx
              x)
          MeasureTheory.volume 0 L)
    (t : ℝ) :
    edp079ContinuousWeakResidual L ρ₀ ν γ ε κ c Vprime
      (edp079GalerkinField basis trajectory t)
      (edp079GalerkinFieldT basis trajectory t)
      (edp079GalerkinFieldTT basis trajectory t)
      (edp079GalerkinFieldX basis trajectory t)
      (edp079GalerkinFieldXX basis trajectory t)
      (edp079GalerkinFieldXT basis trajectory t)
      (edp079GalerkinFieldT basis trajectory t)
      (edp079GalerkinFieldXT basis trajectory t)
      (fun x : ℝ =>
        ∑ k : Fin n, trajectory.dVelocity t k * (basis.mode k).phixx x) =
    ∑ k : Fin n,
      trajectory.dVelocity t k *
        edp079GalerkinTrajectoryModeResidual basis trajectory
          ρ₀ ν γ ε κ c Vprime t k := by
  exact edp079GalerkinTrajectory_velocity_residual_eq_at
    basis trajectory ρ₀ ν γ ε κ c Vprime t
    (fun k => hModeIntegrable t k)

/-- A solution of the finite Galerkin system therefore has zero continuous
weak residual when tested against its own velocity field. -/
theorem edp079GalerkinTrajectorySystem_continuous_velocity_test_at
    {L : ℝ} {n : ℕ}
    (basis : EDP079GalerkinFamily L n)
    (trajectory : EDP079GalerkinTrajectory n)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (hSystem :
      EDP079GalerkinTrajectorySystem basis trajectory
        ρ₀ ν γ ε κ c Vprime)
    (t : ℝ)
    (hModeIntegrable :
      ∀ k : Fin n,
        IntervalIntegrable
          (fun x : ℝ =>
            edp079ContinuousWeakResidualDensity
              ρ₀ ν γ ε κ c Vprime
              (edp079GalerkinField basis trajectory t)
              (edp079GalerkinFieldT basis trajectory t)
              (edp079GalerkinFieldTT basis trajectory t)
              (edp079GalerkinFieldX basis trajectory t)
              (edp079GalerkinFieldXX basis trajectory t)
              (edp079GalerkinFieldXT basis trajectory t)
              (basis.mode k).phi
              (basis.mode k).phix
              (basis.mode k).phixx
              x)
          MeasureTheory.volume 0 L) :
    edp079ContinuousWeakResidual L ρ₀ ν γ ε κ c Vprime
      (edp079GalerkinField basis trajectory t)
      (edp079GalerkinFieldT basis trajectory t)
      (edp079GalerkinFieldTT basis trajectory t)
      (edp079GalerkinFieldX basis trajectory t)
      (edp079GalerkinFieldXX basis trajectory t)
      (edp079GalerkinFieldXT basis trajectory t)
      (edp079GalerkinFieldT basis trajectory t)
      (edp079GalerkinFieldXT basis trajectory t)
      (fun x : ℝ =>
        ∑ k : Fin n, trajectory.dVelocity t k * (basis.mode k).phixx x) = 0 := by
  rw [edp079GalerkinTrajectory_velocity_residual_eq_at
    basis trajectory ρ₀ ν γ ε κ c Vprime t hModeIntegrable]
  exact edp079GalerkinTrajectorySystem_velocity_test
    basis trajectory ρ₀ ν γ ε κ c Vprime hSystem t

theorem edp079GalerkinTrajectorySystem_continuous_velocity_test
    {L : ℝ} {n : ℕ}
    (basis : EDP079GalerkinFamily L n)
    (trajectory : EDP079GalerkinTrajectory n)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (hSystem :
      EDP079GalerkinTrajectorySystem basis trajectory
        ρ₀ ν γ ε κ c Vprime)
    (hModeIntegrable :
      ∀ (t : ℝ) (k : Fin n),
        IntervalIntegrable
          (fun x : ℝ =>
            edp079ContinuousWeakResidualDensity
              ρ₀ ν γ ε κ c Vprime
              (edp079GalerkinField basis trajectory t)
              (edp079GalerkinFieldT basis trajectory t)
              (edp079GalerkinFieldTT basis trajectory t)
              (edp079GalerkinFieldX basis trajectory t)
              (edp079GalerkinFieldXX basis trajectory t)
              (edp079GalerkinFieldXT basis trajectory t)
              (basis.mode k).phi
              (basis.mode k).phix
              (basis.mode k).phixx
              x)
          MeasureTheory.volume 0 L)
    (t : ℝ) :
    edp079ContinuousWeakResidual L ρ₀ ν γ ε κ c Vprime
      (edp079GalerkinField basis trajectory t)
      (edp079GalerkinFieldT basis trajectory t)
      (edp079GalerkinFieldTT basis trajectory t)
      (edp079GalerkinFieldX basis trajectory t)
      (edp079GalerkinFieldXX basis trajectory t)
      (edp079GalerkinFieldXT basis trajectory t)
      (edp079GalerkinFieldT basis trajectory t)
      (edp079GalerkinFieldXT basis trajectory t)
      (fun x : ℝ =>
        ∑ k : Fin n, trajectory.dVelocity t k * (basis.mode k).phixx x) = 0 := by
  rw [edp079GalerkinTrajectory_velocity_residual_eq
    basis trajectory ρ₀ ν γ ε κ c Vprime hModeIntegrable t]
  exact edp079GalerkinTrajectorySystem_velocity_test
    basis trajectory ρ₀ ν γ ε κ c Vprime hSystem t

/-- Pointwise chain rule for the declared EDP 079 energy density along a
trajectory. The potential convention is explicit: `P' = -Vprime`, matching
the sign of the potential term in the weak residual. -/
theorem edp079GalerkinEnergyDensityPath_hasDerivAt
    (ρ₀ ε c : ℝ) (P Vprime : ℝ → ℝ)
    (u v a ux uxx uxVelocity uxxVelocity : ℝ → ℝ)
    (t : ℝ)
    (hU : HasDerivAt u (v t) t)
    (hV : HasDerivAt v (a t) t)
    (hUx : HasDerivAt ux (uxVelocity t) t)
    (hUxx : HasDerivAt uxx (uxxVelocity t) t)
    (hP : ∀ y, HasDerivAt P (-Vprime y) y) :
    HasDerivAt
      (fun s =>
        (ρ₀ / 2) * (v s) ^ 2 +
          (ε / 2) * (uxx s) ^ 2 +
          (c / 2) * (ux s) ^ 2 * (uxx s) ^ 2 +
          P (u s))
      (ρ₀ * v t * a t +
        ε * uxx t * uxxVelocity t +
        c * ux t * (uxx t) ^ 2 * uxVelocity t +
        c * (ux t) ^ 2 * uxx t * uxxVelocity t -
        Vprime (u t) * v t)
      t := by
  have hkin :
      HasDerivAt
        (fun s => (ρ₀ / 2) * (v s) ^ 2)
        (ρ₀ * v t * a t) t := by
    convert (hV.pow 2).const_mul (ρ₀ / 2) using 1; ring
  have hbending :
      HasDerivAt
        (fun s => (ε / 2) * (uxx s) ^ 2)
        (ε * uxx t * uxxVelocity t) t := by
    convert (hUxx.pow 2).const_mul (ε / 2) using 1; ring
  have hinduration :
      HasDerivAt
        (fun s => (c / 2) * (ux s) ^ 2 * (uxx s) ^ 2)
        (c * ux t * (uxx t) ^ 2 * uxVelocity t +
          c * (ux t) ^ 2 * uxx t * uxxVelocity t) t := by
    convert (((hUx.pow 2).const_mul (c / 2)).mul (hUxx.pow 2))
      using 1; norm_num; ring
  have hpotential :
      HasDerivAt (fun s => P (u s))
        (-Vprime (u t) * v t) t := by
    simpa only [Function.comp_def] using (hP (u t)).comp t hU
  convert hkin.add (hbending.add (hinduration.add hpotential)) using 1
  · funext s
    dsimp
    ring
  · ring

/-- The declared EDP 079 energy density along a time-dependent field. -/
noncomputable def edp079EnergyDensityPath
    (ρ₀ ε c : ℝ) (P : ℝ → ℝ)
    (u v ux uxx : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun t x =>
    (ρ₀ / 2) * (v t x) ^ 2 +
      (ε / 2) * (uxx t x) ^ 2 +
      (c / 2) * (ux t x) ^ 2 * (uxx t x) ^ 2 +
      P (u t x)

/-- Pointwise time derivative of the declared EDP 079 energy density. -/
noncomputable def edp079EnergyRatePath
    (ρ₀ ε c : ℝ) (Vprime : ℝ → ℝ)
    (u v a ux uxx uxVelocity uxxVelocity : ℝ → ℝ → ℝ) :
    ℝ → ℝ → ℝ :=
  fun t x =>
    ρ₀ * v t x * a t x +
      ε * uxx t x * uxxVelocity t x +
      c * ux t x * (uxx t x) ^ 2 * uxVelocity t x +
      c * (ux t x) ^ 2 * uxx t x * uxxVelocity t x -
      Vprime (u t x) * v t x

/-- A finite Galerkin sum is jointly continuous when its modal coefficients and
spatial modes are continuous on their respective factors. -/
theorem edp079GalerkinModeSum_continuousOn
    {n : ℕ} {timeSet spaceSet : Set ℝ}
    (coefficients : ℝ → Fin n → ℝ)
    (modes : Fin n → ℝ → ℝ)
    (hCoefficients :
      ∀ j, ContinuousOn (fun t => coefficients t j) timeSet)
    (hModes : ∀ j, ContinuousOn (modes j) spaceSet) :
    ContinuousOn
      (fun p : ℝ × ℝ =>
        ∑ j : Fin n, coefficients p.1 j * modes j p.2)
      (timeSet ×ˢ spaceSet) := by
  apply continuousOn_finsetSum Finset.univ
  intro j hj
  have hCoefficient :
      ContinuousOn (fun p : ℝ × ℝ => coefficients p.1 j)
        (timeSet ×ˢ spaceSet) :=
    (hCoefficients j).comp continuousOn_fst
      (by intro p hp; exact hp.1)
  have hMode :
      ContinuousOn (fun p : ℝ × ℝ => modes j p.2)
        (timeSet ×ˢ spaceSet) :=
    (hModes j).comp continuousOn_snd
      (by intro p hp; exact hp.2)
  exact hCoefficient.mul hMode

/-- Continuity of the modal acceleration, together with the trajectory's
derivative identities and the clamped modes' `C²` regularity, gives joint
continuity of all seven fields used in the energy rate. -/
theorem edp079GalerkinEnergyFields_jointContinuousOn
    {L : ℝ} {n : ℕ}
    (t₀ : ℝ) (hL : 0 ≤ L)
    (basis : EDP079GalerkinFamily L n)
    (trajectory : EDP079GalerkinTrajectory n)
    (hAcceleration :
      ∀ j : Fin n,
        ContinuousOn (fun t => trajectory.dAcceleration t j)
          (Set.Icc (t₀ - 1) (t₀ + 1))) :
    let K := Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Set.Icc 0 L
    ContinuousOn (fun p : ℝ × ℝ =>
      edp079GalerkinField basis trajectory p.1 p.2) K ∧
    ContinuousOn (fun p : ℝ × ℝ =>
      edp079GalerkinFieldT basis trajectory p.1 p.2) K ∧
    ContinuousOn (fun p : ℝ × ℝ =>
      edp079GalerkinFieldTT basis trajectory p.1 p.2) K ∧
    ContinuousOn (fun p : ℝ × ℝ =>
      edp079GalerkinFieldX basis trajectory p.1 p.2) K ∧
    ContinuousOn (fun p : ℝ × ℝ =>
      edp079GalerkinFieldXX basis trajectory p.1 p.2) K ∧
    ContinuousOn (fun p : ℝ × ℝ =>
      edp079GalerkinFieldXT basis trajectory p.1 p.2) K ∧
    ContinuousOn (fun p : ℝ × ℝ =>
      edp079GalerkinApproximationXX basis
        (trajectory.dVelocity p.1) p.2) K := by
  dsimp
  let timeSet := Set.Icc (t₀ - 1) (t₀ + 1)
  let spaceSet := Set.Icc (0 : ℝ) L
  have hDisplacement :
      ∀ j : Fin n,
        ContinuousOn (fun t => trajectory.d t j) timeSet := by
    intro j t ht
    exact (trajectory.hasDerivAt_d t j).continuousAt.continuousWithinAt
  have hVelocity :
      ∀ j : Fin n,
        ContinuousOn (fun t => trajectory.dVelocity t j) timeSet := by
    intro j t ht
    exact (trajectory.hasDerivAt_dVelocity t j).continuousAt.continuousWithinAt
  have hPhi :
      ∀ j : Fin n,
        ContinuousOn (fun x => (basis.mode j).phi x) spaceSet := by
    intro j
    simpa [spaceSet, Set.uIcc_of_le hL] using
      (basis.mode j).phi_continuousOn
  have hPhix :
      ∀ j : Fin n,
        ContinuousOn (fun x => (basis.mode j).phix x) spaceSet := by
    intro j
    simpa [spaceSet, Set.uIcc_of_le hL] using
      (basis.mode j).phix_continuousOn
  have hPhixx :
      ∀ j : Fin n,
        ContinuousOn (fun x => (basis.mode j).phixx x) spaceSet := by
    intro j
    simpa [spaceSet, Set.uIcc_of_le hL] using
      (basis.mode j).phixx_continuousOn
  have hD := edp079GalerkinModeSum_continuousOn
    trajectory.d (fun j => (basis.mode j).phi)
    hDisplacement hPhi
  have hV := edp079GalerkinModeSum_continuousOn
    trajectory.dVelocity (fun j => (basis.mode j).phi)
    hVelocity hPhi
  have hA := edp079GalerkinModeSum_continuousOn
    trajectory.dAcceleration (fun j => (basis.mode j).phi)
    hAcceleration hPhi
  have hDx := edp079GalerkinModeSum_continuousOn
    trajectory.d (fun j => (basis.mode j).phix)
    hDisplacement hPhix
  have hDxx := edp079GalerkinModeSum_continuousOn
    trajectory.d (fun j => (basis.mode j).phixx)
    hDisplacement hPhixx
  have hVx := edp079GalerkinModeSum_continuousOn
    trajectory.dVelocity (fun j => (basis.mode j).phix)
    hVelocity hPhix
  have hVxx := edp079GalerkinModeSum_continuousOn
    trajectory.dVelocity (fun j => (basis.mode j).phixx)
    hVelocity hPhixx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [timeSet, spaceSet, Set.Icc_prod_Icc,
      edp079GalerkinField, edp079GalerkinApproximation] using hD
  · simpa [timeSet, spaceSet, Set.Icc_prod_Icc,
      edp079GalerkinFieldT, edp079GalerkinApproximation] using hV
  · simpa [timeSet, spaceSet, Set.Icc_prod_Icc,
      edp079GalerkinFieldTT, edp079GalerkinApproximation] using hA
  · simpa [timeSet, spaceSet, Set.Icc_prod_Icc,
      edp079GalerkinFieldX, edp079GalerkinApproximationX] using hDx
  · simpa [timeSet, spaceSet, Set.Icc_prod_Icc,
      edp079GalerkinFieldXX, edp079GalerkinApproximationXX] using hDxx
  · simpa [timeSet, spaceSet, Set.Icc_prod_Icc,
      edp079GalerkinFieldXT, edp079GalerkinApproximationX] using hVx
  · simpa [timeSet, spaceSet, Set.Icc_prod_Icc,
      edp079GalerkinApproximationXX] using hVxx

/-- Differentiate a finite spatial Galerkin sum by differentiating its
time-dependent modal coefficients. -/
theorem edp079GalerkinModeSum_hasDerivAt
    {n : ℕ}
    (coefficients velocities : ℝ → Fin n → ℝ)
    (modes : Fin n → ℝ → ℝ)
    (hCoefficients :
      ∀ j t, HasDerivAt (fun s => coefficients s j) (velocities t j) t)
    (t x : ℝ) :
    HasDerivAt
      (fun s => ∑ j : Fin n, coefficients s j * modes j x)
      (∑ j : Fin n, velocities t j * modes j x)
      t := by
  have hComponent : ∀ j : Fin n,
      HasDerivAt
        (fun s => coefficients s j * modes j x)
        (velocities t j * modes j x) t := by
    intro j
    exact (hCoefficients j t).mul_const (modes j x)
  have hSum := HasDerivAt.sum (u := Finset.univ)
    (fun j _ => hComponent j)
  have hFunction :
      (∑ j : Fin n, fun s : ℝ => coefficients s j * modes j x) =
        (fun s => ∑ j : Fin n, coefficients s j * modes j x) := by
    funext s
    exact
      (Finset.sum_apply s Finset.univ
        (fun j r => coefficients r j * modes j x)).trans rfl
  rw [hFunction] at hSum
  simpa using hSum

/-- The Galerkin displacement field differentiates to its velocity field. -/
theorem edp079GalerkinField_hasDerivAt
    {L : ℝ} {n : ℕ}
    (basis : EDP079GalerkinFamily L n)
    (trajectory : EDP079GalerkinTrajectory n)
    (t x : ℝ) :
    HasDerivAt
      (fun s => edp079GalerkinField basis trajectory s x)
      (edp079GalerkinFieldT basis trajectory t x)
      t := by
  simpa [edp079GalerkinField, edp079GalerkinFieldT,
    edp079GalerkinApproximation] using
    edp079GalerkinModeSum_hasDerivAt
      trajectory.d trajectory.dVelocity
      (fun j => (basis.mode j).phi)
      (fun j t => trajectory.hasDerivAt_d t j) t x

/-- The Galerkin velocity field differentiates to its acceleration field. -/
theorem edp079GalerkinFieldT_hasDerivAt
    {L : ℝ} {n : ℕ}
    (basis : EDP079GalerkinFamily L n)
    (trajectory : EDP079GalerkinTrajectory n)
    (t x : ℝ) :
    HasDerivAt
      (fun s => edp079GalerkinFieldT basis trajectory s x)
      (edp079GalerkinFieldTT basis trajectory t x)
      t := by
  simpa [edp079GalerkinFieldT, edp079GalerkinFieldTT,
    edp079GalerkinApproximation] using
    edp079GalerkinModeSum_hasDerivAt
      trajectory.dVelocity trajectory.dAcceleration
      (fun j => (basis.mode j).phi)
      (fun j t => trajectory.hasDerivAt_dVelocity t j) t x

/-- The spatial derivative of the Galerkin field differentiates in time to
the corresponding spatial derivative of its velocity. -/
theorem edp079GalerkinFieldX_hasDerivAt
    {L : ℝ} {n : ℕ}
    (basis : EDP079GalerkinFamily L n)
    (trajectory : EDP079GalerkinTrajectory n)
    (t x : ℝ) :
    HasDerivAt
      (fun s => edp079GalerkinFieldX basis trajectory s x)
      (edp079GalerkinFieldXT basis trajectory t x)
      t := by
  simpa [edp079GalerkinFieldX, edp079GalerkinFieldXT,
    edp079GalerkinApproximationX] using
    edp079GalerkinModeSum_hasDerivAt
      trajectory.d trajectory.dVelocity
      (fun j => (basis.mode j).phix)
      (fun j t => trajectory.hasDerivAt_d t j) t x

/-- The second spatial derivative differentiates in time to the second
spatial derivative of the velocity field. -/
theorem edp079GalerkinFieldXX_hasDerivAt
    {L : ℝ} {n : ℕ}
    (basis : EDP079GalerkinFamily L n)
    (trajectory : EDP079GalerkinTrajectory n)
    (t x : ℝ) :
    HasDerivAt
      (fun s => edp079GalerkinFieldXX basis trajectory s x)
      (edp079GalerkinApproximationXX basis
        (trajectory.dVelocity t) x)
      t := by
  simpa [edp079GalerkinFieldXX, edp079GalerkinApproximationXX] using
    edp079GalerkinModeSum_hasDerivAt
      trajectory.d trajectory.dVelocity
      (fun j => (basis.mode j).phixx)
      (fun j t => trajectory.hasDerivAt_d t j) t x

/-- Joint continuity of the fields and continuity of `Vprime` imply joint
continuity of the pointwise energy rate. -/
theorem edp079EnergyRatePath_continuousOn_of_fields
    (t₀ L ρ₀ ε c : ℝ) (Vprime : ℝ → ℝ)
    (u v a ux uxx uxVelocity uxxVelocity : ℝ → ℝ → ℝ)
    (hVprime : Continuous Vprime)
    (hFields :
      let K := Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Set.Icc 0 L
      ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) K ∧
      ContinuousOn (fun p : ℝ × ℝ => v p.1 p.2) K ∧
      ContinuousOn (fun p : ℝ × ℝ => a p.1 p.2) K ∧
      ContinuousOn (fun p : ℝ × ℝ => ux p.1 p.2) K ∧
      ContinuousOn (fun p : ℝ × ℝ => uxx p.1 p.2) K ∧
      ContinuousOn (fun p : ℝ × ℝ => uxVelocity p.1 p.2) K ∧
      ContinuousOn (fun p : ℝ × ℝ => uxxVelocity p.1 p.2) K) :
    ContinuousOn
      (fun p : ℝ × ℝ =>
        edp079EnergyRatePath ρ₀ ε c Vprime
          u v a ux uxx uxVelocity uxxVelocity p.1 p.2)
      (Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Set.Icc 0 L) := by
  dsimp only [edp079EnergyRatePath]
  rcases hFields with ⟨hU, hV, hA, hUx, hUxx, hUxVelocity, hUxxVelocity⟩
  have hPotential :
      ContinuousOn (fun p : ℝ × ℝ => Vprime (u p.1 p.2))
        (Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Set.Icc 0 L) :=
    hVprime.continuousOn.comp hU (by intro p hp; exact Set.mem_univ _)
  have hFirst :
      ContinuousOn
        (fun p : ℝ × ℝ => ρ₀ * v p.1 p.2 * a p.1 p.2)
        (Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Set.Icc 0 L) :=
    (hV.const_mul ρ₀).mul hA
  have hSecond :
      ContinuousOn
        (fun p : ℝ × ℝ => ε * uxx p.1 p.2 * uxxVelocity p.1 p.2)
        (Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Set.Icc 0 L) :=
    (hUxx.const_mul ε).mul hUxxVelocity
  have hThird :
      ContinuousOn
        (fun p : ℝ × ℝ =>
          c * ux p.1 p.2 * (uxx p.1 p.2) ^ 2 * uxVelocity p.1 p.2)
        (Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Set.Icc 0 L) :=
    (((hUx.const_mul c).mul (hUxx.pow 2)).mul hUxVelocity)
  have hFourth :
      ContinuousOn
        (fun p : ℝ × ℝ =>
          c * (ux p.1 p.2) ^ 2 * uxx p.1 p.2 * uxxVelocity p.1 p.2)
        (Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Set.Icc 0 L) :=
    (((hUx.pow 2).const_mul c).mul hUxx).mul hUxxVelocity
  have hFifth :
      ContinuousOn
        (fun p : ℝ × ℝ =>
          Vprime (u p.1 p.2) * v p.1 p.2)
        (Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Set.Icc 0 L) :=
    hPotential.mul hV
  exact hFirst.add hSecond |>.add hThird |>.add hFourth |>.sub hFifth

/-- Joint continuity of the fields and potential implies joint continuity of
the energy density. -/
theorem edp079EnergyDensityPath_continuousOn_of_fields
    (t₀ L ρ₀ ε c : ℝ) (P : ℝ → ℝ)
    (u v ux uxx : ℝ → ℝ → ℝ)
    (hP : Continuous P)
    (hFields :
      let K := Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Set.Icc 0 L
      ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) K ∧
      ContinuousOn (fun p : ℝ × ℝ => v p.1 p.2) K ∧
      ContinuousOn (fun p : ℝ × ℝ => ux p.1 p.2) K ∧
      ContinuousOn (fun p : ℝ × ℝ => uxx p.1 p.2) K) :
    ContinuousOn
      (fun p : ℝ × ℝ =>
        edp079EnergyDensityPath ρ₀ ε c P u v ux uxx p.1 p.2)
      (Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Set.Icc 0 L) := by
  dsimp only [edp079EnergyDensityPath]
  rcases hFields with ⟨hU, hV, hUx, hUxx⟩
  have hPotential :
      ContinuousOn (fun p : ℝ × ℝ => P (u p.1 p.2))
        (Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Set.Icc 0 L) :=
    hP.continuousOn.comp hU (by intro p hp; exact Set.mem_univ _)
  have hKinetic :
      ContinuousOn
        (fun p : ℝ × ℝ => (ρ₀ / 2) * (v p.1 p.2) ^ 2)
        (Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Set.Icc 0 L) :=
    (hV.pow 2).const_mul (ρ₀ / 2)
  have hBending :
      ContinuousOn
        (fun p : ℝ × ℝ => (ε / 2) * (uxx p.1 p.2) ^ 2)
        (Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Set.Icc 0 L) :=
    (hUxx.pow 2).const_mul (ε / 2)
  have hInduration :
      ContinuousOn
        (fun p : ℝ × ℝ =>
          (c / 2) * (ux p.1 p.2) ^ 2 * (uxx p.1 p.2) ^ 2)
        (Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Set.Icc 0 L) :=
    ((hUx.pow 2).const_mul (c / 2)).mul (hUxx.pow 2)
  exact hKinetic.add hBending |>.add hInduration |>.add hPotential

/-- The integrated energy used by the chain rule controls its own kinetic and
bending terms when the remaining potential and induration densities are
nonnegative. -/
theorem edp079EnergyIntegralPath_coercive_of_nonnegative_terms
    {L : ℝ} (hL : 0 ≤ L)
    (ρ₀ ε c : ℝ) (P : ℝ → ℝ)
    (u v ux uxx : ℝ → ℝ → ℝ) (t : ℝ)
    (_hρ₀ : 0 ≤ ρ₀) (_hε : 0 ≤ ε) (hc : 0 ≤ c)
    (hVCont : ContinuousOn (fun x => v t x) (Set.Icc 0 L))
    (hUxCont : ContinuousOn (fun x => ux t x) (Set.Icc 0 L))
    (hUxxCont : ContinuousOn (fun x => uxx t x) (Set.Icc 0 L))
    (hPotentialCont :
      ContinuousOn (fun x => P (u t x)) (Set.Icc 0 L))
    (hPotentialNonneg :
      ∀ x ∈ Set.Icc 0 L, 0 ≤ P (u t x)) :
    (ρ₀ / 2) * (∫ x : ℝ in 0..L, (v t x) ^ 2) +
      (ε / 2) * (∫ x : ℝ in 0..L, (uxx t x) ^ 2) ≤
      ∫ x : ℝ in 0..L,
        edp079EnergyDensityPath ρ₀ ε c P u v ux uxx t x := by
  let kinetic : ℝ → ℝ :=
    fun x => (ρ₀ / 2) * (v t x) ^ 2
  let bending : ℝ → ℝ :=
    fun x => (ε / 2) * (uxx t x) ^ 2
  let base : ℝ → ℝ := fun x => kinetic x + bending x
  let density : ℝ → ℝ :=
    fun x => edp079EnergyDensityPath ρ₀ ε c P u v ux uxx t x
  have hKineticCont :
      ContinuousOn kinetic (Set.Icc 0 L) := by
    exact (hVCont.pow 2).const_mul (ρ₀ / 2)
  have hBendingCont :
      ContinuousOn bending (Set.Icc 0 L) := by
    exact (hUxxCont.pow 2).const_mul (ε / 2)
  have hIndurationCont :
      ContinuousOn
        (fun x : ℝ => (c / 2) * (ux t x) ^ 2 * (uxx t x) ^ 2)
        (Set.Icc 0 L) :=
    ((hUxCont.pow 2).const_mul (c / 2)).mul (hUxxCont.pow 2)
  have hBaseCont : ContinuousOn base (Set.Icc 0 L) := by
    exact hKineticCont.add hBendingCont
  have hDensityCont : ContinuousOn density (Set.Icc 0 L) := by
    dsimp [density, edp079EnergyDensityPath, base, kinetic, bending]
    exact hKineticCont.add hBendingCont |>.add hIndurationCont
      |>.add hPotentialCont
  have hPointwise : ∀ x ∈ Set.Icc 0 L, base x ≤ density x := by
    intro x hx
    have hIndurationNonneg :
        0 ≤ (c / 2) * (ux t x) ^ 2 * (uxx t x) ^ 2 :=
      mul_nonneg
        (mul_nonneg (div_nonneg hc (by norm_num)) (sq_nonneg _))
        (sq_nonneg _)
    have hExtraNonneg :
        0 ≤ (c / 2) * (ux t x) ^ 2 * (uxx t x) ^ 2 +
          P (u t x) :=
      add_nonneg hIndurationNonneg (hPotentialNonneg x hx)
    dsimp [base, density, kinetic, bending, edp079EnergyDensityPath]
    nlinarith [hExtraNonneg]
  have hKineticContU :
      ContinuousOn kinetic (Set.uIcc 0 L) := by
    simpa [Set.uIcc_of_le hL] using hKineticCont
  have hBendingContU :
      ContinuousOn bending (Set.uIcc 0 L) := by
    simpa [Set.uIcc_of_le hL] using hBendingCont
  have hDensityContU :
      ContinuousOn density (Set.uIcc 0 L) := by
    simpa [Set.uIcc_of_le hL] using hDensityCont
  have hKineticInt :
      IntervalIntegrable kinetic MeasureTheory.volume 0 L := by
    exact hKineticContU.intervalIntegrable
  have hBendingInt :
      IntervalIntegrable bending MeasureTheory.volume 0 L := by
    exact hBendingContU.intervalIntegrable
  have hBaseInt :
      IntervalIntegrable base MeasureTheory.volume 0 L :=
    hKineticInt.add hBendingInt
  have hDensityInt :
      IntervalIntegrable density MeasureTheory.volume 0 L := by
    exact hDensityContU.intervalIntegrable
  have hBaseIntegral :
      (∫ x : ℝ in 0..L, base x) =
        (ρ₀ / 2) * (∫ x : ℝ in 0..L, (v t x) ^ 2) +
          (ε / 2) * (∫ x : ℝ in 0..L, (uxx t x) ^ 2) := by
    dsimp [base, kinetic, bending]
    rw [intervalIntegral.integral_add hKineticInt hBendingInt]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hIntegral :=
    intervalIntegral.integral_mono_on hL hBaseInt hDensityInt hPointwise
  rw [hBaseIntegral] at hIntegral
  simpa [density] using hIntegral

/-- A jointly continuous energy rate is uniformly bounded on a compact
time-space rectangle, providing the integrable domination needed for
differentiation under the spatial integral on a finite interval. -/
theorem edp079EnergyRatePath_uniform_bound_of_continuousOn
    (t₀ L : ℝ)
    (rate : ℝ → ℝ → ℝ)
    (hRateContinuous :
      ContinuousOn (fun p : ℝ × ℝ => rate p.1 p.2)
        (Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Set.Icc 0 L)) :
    ∃ B : ℝ, 0 ≤ B ∧
      IntervalIntegrable (fun _ : ℝ => B) MeasureTheory.volume 0 L ∧
      ∀ t ∈ Set.Icc (t₀ - 1) (t₀ + 1),
        ∀ x ∈ Set.Icc 0 L, ‖rate t x‖ ≤ B := by
  let K := Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Set.Icc 0 L
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hImage : IsCompact ((fun p : ℝ × ℝ => rate p.1 p.2) '' K) :=
    hK.image_of_continuousOn hRateContinuous
  obtain ⟨B, hB⟩ :=
    Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mp hImage.isBounded
  refine ⟨max B 0, le_max_right _ _, intervalIntegrable_const, ?_⟩
  intro t ht x hx
  have hPoint : (t, x) ∈ K := ⟨ht, hx⟩
  have hInBall : rate t x ∈ Metric.closedBall (0 : ℝ) B :=
    hB ⟨(t, x), hPoint, rfl⟩
  have hNorm : ‖rate t x‖ ≤ B := by
    simpa [Metric.mem_closedBall, Real.dist_eq] using hInBall
  exact hNorm.trans (le_max_left _ _)

/-- On `[0,L]`, the compact-rectangle bound supplies the exact almost-everywhere
domination hypothesis used by the parametric interval-integral theorem. -/
theorem edp079EnergyRatePath_dominated_of_continuousOn
    (t₀ L : ℝ) (hL : 0 ≤ L)
    (rate : ℝ → ℝ → ℝ)
    (hRateContinuous :
      ContinuousOn (fun p : ℝ × ℝ => rate p.1 p.2)
        (Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Set.Icc 0 L)) :
    ∃ B : ℝ, 0 ≤ B ∧
      IntervalIntegrable (fun _ : ℝ => B) MeasureTheory.volume 0 L ∧
      ∀ᵐ x ∂MeasureTheory.volume,
        x ∈ Set.uIoc 0 L →
          ∀ t ∈ Set.Icc (t₀ - 1) (t₀ + 1), ‖rate t x‖ ≤ B := by
  obtain ⟨B, hBnonneg, hBint, hBound⟩ :=
    edp079EnergyRatePath_uniform_bound_of_continuousOn t₀ L rate
      hRateContinuous
  refine ⟨B, hBnonneg, hBint, ?_⟩
  filter_upwards with x
  intro hx t ht
  have hxIcc : x ∈ Set.Icc 0 L := by
    simpa [Set.uIcc_of_le hL] using Set.uIoc_subset_uIcc hx
  exact hBound t ht x hxIcc

/-- Jointly continuous Galerkin fields therefore provide an integrable
dominator for the energy rate on the finite spatial interval. -/
theorem edp079EnergyRatePath_dominated_of_fields
    (t₀ L ρ₀ ε c : ℝ) (hL : 0 ≤ L)
    (Vprime : ℝ → ℝ)
    (u v a ux uxx uxVelocity uxxVelocity : ℝ → ℝ → ℝ)
    (hVprime : Continuous Vprime)
    (hFields :
      let K := Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Set.Icc 0 L
      ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) K ∧
      ContinuousOn (fun p : ℝ × ℝ => v p.1 p.2) K ∧
      ContinuousOn (fun p : ℝ × ℝ => a p.1 p.2) K ∧
      ContinuousOn (fun p : ℝ × ℝ => ux p.1 p.2) K ∧
      ContinuousOn (fun p : ℝ × ℝ => uxx p.1 p.2) K ∧
      ContinuousOn (fun p : ℝ × ℝ => uxVelocity p.1 p.2) K ∧
      ContinuousOn (fun p : ℝ × ℝ => uxxVelocity p.1 p.2) K) :
    ∃ B : ℝ, 0 ≤ B ∧
      IntervalIntegrable (fun _ : ℝ => B) MeasureTheory.volume 0 L ∧
      ∀ᵐ x ∂MeasureTheory.volume,
        x ∈ Set.uIoc 0 L →
          ∀ t ∈ Set.Icc (t₀ - 1) (t₀ + 1),
            ‖edp079EnergyRatePath ρ₀ ε c Vprime
              u v a ux uxx uxVelocity uxxVelocity t x‖ ≤ B := by
  exact
    edp079EnergyRatePath_dominated_of_continuousOn
          t₀ L hL
          (edp079EnergyRatePath ρ₀ ε c Vprime
            u v a ux uxx uxVelocity uxxVelocity)
          (edp079EnergyRatePath_continuousOn_of_fields
            t₀ L ρ₀ ε c Vprime u v a ux uxx uxVelocity uxxVelocity hVprime hFields)

/-- Differentiation under the spatial integral for the EDP 079 energy.
The time derivative is obtained from the pointwise chain rule and the
displayed local integrable domination; no regularity or domination is inferred
from the Galerkin equations alone. -/
theorem edp079EnergyIntegralPath_hasDerivAt_of_dominated
    {L : ℝ} (t₀ : ℝ) (s : Set ℝ) (hs : s ∈ 𝓝 t₀)
    (ρ₀ ε c : ℝ) (P Vprime : ℝ → ℝ)
    (u v a ux uxx uxVelocity uxxVelocity : ℝ → ℝ → ℝ)
    (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hU : ∀ t ∈ s, ∀ x,
      HasDerivAt (fun r => u r x) (v t x) t)
    (hV : ∀ t ∈ s, ∀ x,
      HasDerivAt (fun r => v r x) (a t x) t)
    (hUx : ∀ t ∈ s, ∀ x,
      HasDerivAt (fun r => ux r x) (uxVelocity t x) t)
    (hUxx : ∀ t ∈ s, ∀ x,
      HasDerivAt (fun r => uxx r x) (uxxVelocity t x) t)
    (hEnergyMeas :
      ∀ᶠ t in 𝓝 t₀,
        MeasureTheory.AEStronglyMeasurable
          (edp079EnergyDensityPath ρ₀ ε c P u v ux uxx t)
          (MeasureTheory.volume.restrict (Set.uIoc 0 L)))
    (hEnergyInt :
      IntervalIntegrable
        (edp079EnergyDensityPath ρ₀ ε c P u v ux uxx t₀)
        MeasureTheory.volume 0 L)
    (hRateMeas :
      MeasureTheory.AEStronglyMeasurable
        (edp079EnergyRatePath ρ₀ ε c Vprime
          u v a ux uxx uxVelocity uxxVelocity t₀)
        (MeasureTheory.volume.restrict (Set.uIoc 0 L)))
    (bound : ℝ → ℝ)
    (hBound :
      ∀ᵐ x ∂MeasureTheory.volume,
        x ∈ Set.uIoc 0 L →
          ∀ t ∈ s,
            ‖edp079EnergyRatePath ρ₀ ε c Vprime
              u v a ux uxx uxVelocity uxxVelocity t x‖ ≤ bound x)
    (hBoundInt : IntervalIntegrable bound MeasureTheory.volume 0 L) :
    HasDerivAt
      (fun t =>
        ∫ x : ℝ in 0..L,
          edp079EnergyDensityPath ρ₀ ε c P u v ux uxx t x)
      (∫ x : ℝ in 0..L,
        edp079EnergyRatePath ρ₀ ε c Vprime
          u v a ux uxx uxVelocity uxxVelocity t₀ x)
      t₀ := by
  have hDiff :
      ∀ᵐ x ∂MeasureTheory.volume,
        x ∈ Set.uIoc 0 L →
          ∀ t ∈ s,
            HasDerivAt
              (fun r =>
                edp079EnergyDensityPath ρ₀ ε c P u v ux uxx r x)
              (edp079EnergyRatePath ρ₀ ε c Vprime
                u v a ux uxx uxVelocity uxxVelocity t x)
              t := by
    filter_upwards with x
    intro hx t ht
    simpa [edp079EnergyDensityPath, edp079EnergyRatePath] using
      edp079GalerkinEnergyDensityPath_hasDerivAt
        ρ₀ ε c P Vprime
        (fun r => u r x) (fun r => v r x) (fun r => a r x)
        (fun r => ux r x) (fun r => uxx r x)
        (fun r => uxVelocity r x) (fun r => uxxVelocity r x)
        t (hU t ht x) (hV t ht x) (hUx t ht x) (hUxx t ht x) hP
  exact
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      hs hEnergyMeas hEnergyInt hRateMeas hBound hBoundInt hDiff).2

/-- For a finite Galerkin trajectory, the modal derivative identities and
continuous acceleration make the energy differentiation hypotheses automatic.
The only temporal regularity assumption beyond the trajectory structure is
continuity of the modal acceleration on a neighborhood of `t₀`. -/
theorem edp079GalerkinEnergyIntegralPath_hasDerivAt_of_regularTrajectory
    {L : ℝ} {n : ℕ}
    (t₀ : ℝ) (hL : 0 ≤ L)
    (basis : EDP079GalerkinFamily L n)
    (trajectory : EDP079GalerkinTrajectory n)
    (ρ₀ ε c : ℝ) (P Vprime : ℝ → ℝ)
    (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hVprime : Continuous Vprime)
    (hAcceleration :
      ∀ j : Fin n,
        ContinuousOn (fun t => trajectory.dAcceleration t j)
          (Set.Icc (t₀ - 1) (t₀ + 1))):
    let u := fun t x => edp079GalerkinField basis trajectory t x
    let v := fun t x => edp079GalerkinFieldT basis trajectory t x
    let a := fun t x => edp079GalerkinFieldTT basis trajectory t x
    let ux := fun t x => edp079GalerkinFieldX basis trajectory t x
    let uxx := fun t x => edp079GalerkinFieldXX basis trajectory t x
    let uxVelocity := fun t x => edp079GalerkinFieldXT basis trajectory t x
    let uxxVelocity := fun t x =>
      edp079GalerkinApproximationXX basis (trajectory.dVelocity t) x
    HasDerivAt
      (fun t => ∫ x : ℝ in 0..L,
        edp079EnergyDensityPath ρ₀ ε c P u v ux uxx t x)
      (∫ x : ℝ in 0..L,
        edp079EnergyRatePath ρ₀ ε c Vprime
          u v a ux uxx uxVelocity uxxVelocity t₀ x)
      t₀ := by
  let timeSet := Set.Icc (t₀ - 1) (t₀ + 1)
  let spaceSet := Set.Icc (0 : ℝ) L
  let K := timeSet ×ˢ spaceSet
  let u : ℝ → ℝ → ℝ :=
    fun t x => edp079GalerkinField basis trajectory t x
  let v : ℝ → ℝ → ℝ :=
    fun t x => edp079GalerkinFieldT basis trajectory t x
  let a : ℝ → ℝ → ℝ :=
    fun t x => edp079GalerkinFieldTT basis trajectory t x
  let ux : ℝ → ℝ → ℝ :=
    fun t x => edp079GalerkinFieldX basis trajectory t x
  let uxx : ℝ → ℝ → ℝ :=
    fun t x => edp079GalerkinFieldXX basis trajectory t x
  let uxVelocity : ℝ → ℝ → ℝ :=
    fun t x => edp079GalerkinFieldXT basis trajectory t x
  let uxxVelocity : ℝ → ℝ → ℝ :=
    fun t x =>
      edp079GalerkinApproximationXX basis (trajectory.dVelocity t) x
  have hJoint := edp079GalerkinEnergyFields_jointContinuousOn
    t₀ hL basis trajectory hAcceleration
  have hFields :
      ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) K ∧
      ContinuousOn (fun p : ℝ × ℝ => v p.1 p.2) K ∧
      ContinuousOn (fun p : ℝ × ℝ => a p.1 p.2) K ∧
      ContinuousOn (fun p : ℝ × ℝ => ux p.1 p.2) K ∧
      ContinuousOn (fun p : ℝ × ℝ => uxx p.1 p.2) K ∧
      ContinuousOn (fun p : ℝ × ℝ => uxVelocity p.1 p.2) K ∧
      ContinuousOn (fun p : ℝ × ℝ => uxxVelocity p.1 p.2) K := by
    simpa [K, timeSet, spaceSet, u, v, a, ux, uxx, uxVelocity,
      uxxVelocity, Set.Icc_prod_Icc] using hJoint
  have hPotentialContinuous : Continuous P :=
    continuous_iff_continuousAt.mpr (fun y => (hP y).continuousAt)
  rcases hFields with
    ⟨hU, hV, hA, hUx, hUxx, hUxVelocity, hUxxVelocity⟩
  have hEnergyFields :
      ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) K ∧
      ContinuousOn (fun p : ℝ × ℝ => v p.1 p.2) K ∧
      ContinuousOn (fun p : ℝ × ℝ => ux p.1 p.2) K ∧
      ContinuousOn (fun p : ℝ × ℝ => uxx p.1 p.2) K :=
    ⟨hU, hV, hUx, hUxx⟩
  have hEnergyContinuous :=
    edp079EnergyDensityPath_continuousOn_of_fields
      t₀ L ρ₀ ε c P u v ux uxx hPotentialContinuous hEnergyFields
  have hRateContinuous :=
    edp079EnergyRatePath_continuousOn_of_fields
      t₀ L ρ₀ ε c Vprime u v a ux uxx uxVelocity uxxVelocity
      hVprime ⟨hU, hV, hA, hUx, hUxx, hUxVelocity, hUxxVelocity⟩
  have ht₀ : t₀ ∈ timeSet := by
    change t₀ - 1 ≤ t₀ ∧ t₀ ≤ t₀ + 1
    constructor <;> linarith
  have hEnergySlice (t : ℝ) (ht : t ∈ timeSet) :
      ContinuousOn
        (fun x : ℝ =>
          edp079EnergyDensityPath ρ₀ ε c P u v ux uxx t x)
        spaceSet := by
    have hMap : ContinuousOn (fun x : ℝ => (t, x)) spaceSet :=
      continuousOn_const.prodMk continuousOn_id
    have hMapRange : ∀ x ∈ spaceSet, (t, x) ∈ K := by
      intro x hx
      exact ⟨ht, hx⟩
    have hComposed := hEnergyContinuous.comp hMap hMapRange
    simpa [Function.comp_def, edp079EnergyDensityPath] using hComposed
  have hRateSlice (t : ℝ) (ht : t ∈ timeSet) :
      ContinuousOn
        (fun x : ℝ =>
          edp079EnergyRatePath ρ₀ ε c Vprime
            u v a ux uxx uxVelocity uxxVelocity t x)
        spaceSet := by
    have hMap : ContinuousOn (fun x : ℝ => (t, x)) spaceSet :=
      continuousOn_const.prodMk continuousOn_id
    have hMapRange : ∀ x ∈ spaceSet, (t, x) ∈ K := by
      intro x hx
      exact ⟨ht, hx⟩
    have hComposed := hRateContinuous.comp hMap hMapRange
    simpa [Function.comp_def, edp079EnergyRatePath] using hComposed
  have hEnergyInt :
      IntervalIntegrable
        (edp079EnergyDensityPath ρ₀ ε c P u v ux uxx t₀)
        MeasureTheory.volume 0 L := by
    have hContU :
        ContinuousOn
          (edp079EnergyDensityPath ρ₀ ε c P u v ux uxx t₀)
          (Set.uIcc 0 L) := by
      simpa [spaceSet, Set.uIcc_of_le hL] using hEnergySlice t₀ ht₀
    exact hContU.intervalIntegrable
  have hTimeNeighborhood : timeSet ∈ 𝓝 t₀ := by
    change Set.Icc (t₀ - 1) (t₀ + 1) ∈ 𝓝 t₀
    exact Icc_mem_nhds (by linarith) (by linarith)
  have hEnergyMeas :
      ∀ᶠ t in 𝓝 t₀,
        MeasureTheory.AEStronglyMeasurable
          (edp079EnergyDensityPath ρ₀ ε c P u v ux uxx t)
          (MeasureTheory.volume.restrict (Set.uIoc 0 L)) := by
    filter_upwards [hTimeNeighborhood] with t ht
    have hContU :
        ContinuousOn
          (edp079EnergyDensityPath ρ₀ ε c P u v ux uxx t)
          (Set.uIcc 0 L) := by
      simpa [spaceSet, Set.uIcc_of_le hL] using hEnergySlice t ht
    exact hContU.intervalIntegrable.aestronglyMeasurable_restrict_uIoc
  have hRateInt :
      IntervalIntegrable
        (edp079EnergyRatePath ρ₀ ε c Vprime
          u v a ux uxx uxVelocity uxxVelocity t₀)
        MeasureTheory.volume 0 L := by
    have hContU :
        ContinuousOn
          (edp079EnergyRatePath ρ₀ ε c Vprime
            u v a ux uxx uxVelocity uxxVelocity t₀)
          (Set.uIcc 0 L) := by
      simpa [spaceSet, Set.uIcc_of_le hL] using hRateSlice t₀ ht₀
    exact hContU.intervalIntegrable
  have hRateMeas :
      MeasureTheory.AEStronglyMeasurable
        (edp079EnergyRatePath ρ₀ ε c Vprime
          u v a ux uxx uxVelocity uxxVelocity t₀)
        (MeasureTheory.volume.restrict (Set.uIoc 0 L)) := by
    exact hRateInt.aestronglyMeasurable_restrict_uIoc
  obtain ⟨B, _hBnonneg, hBoundInt, hBound⟩ :=
    edp079EnergyRatePath_dominated_of_continuousOn
      t₀ L hL
      (edp079EnergyRatePath ρ₀ ε c Vprime
        u v a ux uxx uxVelocity uxxVelocity)
      hRateContinuous
  have hUderiv :
      ∀ t ∈ timeSet, ∀ x,
        HasDerivAt (fun r => u r x) (v t x) t := by
    intro t ht x
    simpa [u, v] using
      edp079GalerkinField_hasDerivAt basis trajectory t x
  have hVderiv :
      ∀ t ∈ timeSet, ∀ x,
        HasDerivAt (fun r => v r x) (a t x) t := by
    intro t ht x
    simpa [v, a] using
      edp079GalerkinFieldT_hasDerivAt basis trajectory t x
  have hUxderiv :
      ∀ t ∈ timeSet, ∀ x,
        HasDerivAt (fun r => ux r x) (uxVelocity t x) t := by
    intro t ht x
    simpa [ux, uxVelocity] using
      edp079GalerkinFieldX_hasDerivAt basis trajectory t x
  have hUxxderiv :
      ∀ t ∈ timeSet, ∀ x,
        HasDerivAt (fun r => uxx r x) (uxxVelocity t x) t := by
    intro t ht x
    simpa [uxx, uxxVelocity] using
      edp079GalerkinFieldXX_hasDerivAt basis trajectory t x
  exact edp079EnergyIntegralPath_hasDerivAt_of_dominated
    (t₀ := t₀) (s := timeSet)
    hTimeNeighborhood
    ρ₀ ε c P Vprime u v a ux uxx uxVelocity uxxVelocity
    hP hUderiv hVderiv hUxderiv hUxxderiv hEnergyMeas hEnergyInt
    hRateMeas (fun _ => B) hBound hBoundInt

/-- Algebraic splitting of the weak residual under the velocity test.
The first five terms are the pointwise energy rate; viscosity, damping and
the `kappa` term remain as explicit corrections. -/
theorem edp079GalerkinEnergyDensity_velocity_residual_split
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (u v a ux uxx uxVelocity uxxVelocity : ℝ) :
    edp079ContinuousWeakResidualDensity
        ρ₀ ν γ ε κ c Vprime
        (fun _ => u) (fun _ => v) (fun _ => a)
        (fun _ => ux) (fun _ => uxx) (fun _ => uxVelocity)
        (fun _ => v) (fun _ => uxVelocity) (fun _ => uxxVelocity)
        0 =
      (ρ₀ * v * a +
        ε * uxx * uxxVelocity +
        c * ux * uxx ^ 2 * uxVelocity +
        c * ux ^ 2 * uxx * uxxVelocity -
        Vprime u * v) +
      ν * uxVelocity ^ 2 + γ * v ^ 2 + κ * ux * v := by
  simp [edp079ContinuousWeakResidualDensity_apply]
  ring

/-- Integrating the velocity-test residual gives the spatial energy-rate
identity, provided the weak residual vanishes and all displayed terms are
integrable. This is not yet a time derivative of the total energy. -/
theorem edp079ContinuousVelocityTest_energyRate_integral
    {L : ℝ}
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (u v a ux uxx uxVelocity uxxVelocity : ℝ → ℝ)
    (hResidual :
      edp079ContinuousWeakResidual L ρ₀ ν γ ε κ c Vprime
        u v a ux uxx uxVelocity v uxVelocity uxxVelocity = 0)
    (hRateInt :
      IntervalIntegrable
        (fun x : ℝ =>
          ρ₀ * v x * a x +
            ε * uxx x * uxxVelocity x +
            c * ux x * (uxx x) ^ 2 * uxVelocity x +
            c * (ux x) ^ 2 * uxx x * uxxVelocity x -
            Vprime (u x) * v x)
        MeasureTheory.volume 0 L)
    (hVelocityGradientInt :
      IntervalIntegrable (fun x : ℝ => (uxVelocity x) ^ 2)
        MeasureTheory.volume 0 L)
    (hVelocityInt :
      IntervalIntegrable (fun x : ℝ => (v x) ^ 2)
        MeasureTheory.volume 0 L)
    (hTransportInt :
      IntervalIntegrable (fun x : ℝ => ux x * v x)
        MeasureTheory.volume 0 L) :
    (∫ x : ℝ in 0..L,
      ρ₀ * v x * a x +
        ε * uxx x * uxxVelocity x +
        c * ux x * (uxx x) ^ 2 * uxVelocity x +
        c * (ux x) ^ 2 * uxx x * uxxVelocity x -
        Vprime (u x) * v x) =
      -(ν * (∫ x : ℝ in 0..L, (uxVelocity x) ^ 2) +
        (γ * (∫ x : ℝ in 0..L, (v x) ^ 2) +
          κ * (∫ x : ℝ in 0..L, ux x * v x))) := by
  let rate : ℝ → ℝ := fun x =>
    ρ₀ * v x * a x +
      ε * uxx x * uxxVelocity x +
      c * ux x * (uxx x) ^ 2 * uxVelocity x +
      c * (ux x) ^ 2 * uxx x * uxxVelocity x -
      Vprime (u x) * v x
  let viscous : ℝ → ℝ := fun x => ν * (uxVelocity x) ^ 2
  let damping : ℝ → ℝ := fun x => γ * (v x) ^ 2
  let transport : ℝ → ℝ := fun x => κ * (ux x * v x)
  have hViscousInt :
      IntervalIntegrable viscous MeasureTheory.volume 0 L := by
    exact hVelocityGradientInt.const_mul ν
  have hDampingInt :
      IntervalIntegrable damping MeasureTheory.volume 0 L := by
    exact hVelocityInt.const_mul γ
  have hTransportScaledInt :
      IntervalIntegrable transport MeasureTheory.volume 0 L := by
    exact hTransportInt.const_mul κ
  have hDissipationInt :
      IntervalIntegrable
        (fun x => viscous x + (damping x + transport x))
        MeasureTheory.volume 0 L :=
    hViscousInt.add (hDampingInt.add hTransportScaledInt)
  have hPointwise (x : ℝ) :
      edp079ContinuousWeakResidualDensity
          ρ₀ ν γ ε κ c Vprime u v a ux uxx uxVelocity
          v uxVelocity uxxVelocity x =
        rate x + (viscous x + (damping x + transport x)) := by
    simp only [edp079ContinuousWeakResidualDensity_apply]
    dsimp [rate, viscous, damping, transport]
    ring
  have hIntegralSplit :
      (∫ x : ℝ in 0..L,
        edp079ContinuousWeakResidualDensity
          ρ₀ ν γ ε κ c Vprime u v a ux uxx uxVelocity
          v uxVelocity uxxVelocity x) =
        (∫ x : ℝ in 0..L, rate x) +
          ((∫ x : ℝ in 0..L, viscous x) +
            ((∫ x : ℝ in 0..L, damping x) +
              ∫ x : ℝ in 0..L, transport x)) := by
    calc
      (∫ x : ℝ in 0..L,
        edp079ContinuousWeakResidualDensity
          ρ₀ ν γ ε κ c Vprime u v a ux uxx uxVelocity
          v uxVelocity uxxVelocity x)
          =
        ∫ x : ℝ in 0..L,
          (rate x + (viscous x + (damping x + transport x))) := by
            apply intervalIntegral.integral_congr
            intro x hx
            exact hPointwise x
      _ =
        (∫ x : ℝ in 0..L, rate x) +
          (∫ x : ℝ in 0..L,
            (viscous x + (damping x + transport x))) :=
        intervalIntegral.integral_add hRateInt hDissipationInt
      _ =
        (∫ x : ℝ in 0..L, rate x) +
          ((∫ x : ℝ in 0..L, viscous x) +
            ((∫ x : ℝ in 0..L, damping x) +
              ∫ x : ℝ in 0..L, transport x)) := by
            rw [intervalIntegral.integral_add hViscousInt
              (hDampingInt.add hTransportScaledInt)]
            rw [intervalIntegral.integral_add hDampingInt
              hTransportScaledInt]
  have hRateBalance :
      0 =
        (∫ x : ℝ in 0..L, rate x) +
          (ν * (∫ x : ℝ in 0..L, (uxVelocity x) ^ 2) +
            (γ * (∫ x : ℝ in 0..L, (v x) ^ 2) +
              κ * (∫ x : ℝ in 0..L, ux x * v x))) := by
    calc
      0 =
          ∫ x : ℝ in 0..L,
            edp079ContinuousWeakResidualDensity
              ρ₀ ν γ ε κ c Vprime u v a ux uxx uxVelocity
              v uxVelocity uxxVelocity x := hResidual.symm
      _ =
          (∫ x : ℝ in 0..L, rate x) +
            ((∫ x : ℝ in 0..L, viscous x) +
              ((∫ x : ℝ in 0..L, damping x) +
                ∫ x : ℝ in 0..L, transport x)) := hIntegralSplit
      _ =
          (∫ x : ℝ in 0..L, rate x) +
            (ν * (∫ x : ℝ in 0..L, (uxVelocity x) ^ 2) +
              (γ * (∫ x : ℝ in 0..L, (v x) ^ 2) +
                κ * (∫ x : ℝ in 0..L, ux x * v x))) := by
          simp only [rate, viscous, damping, transport,
            intervalIntegral.integral_const_mul]
  linarith

/-- Restrict joint continuity on a product set to one fixed time slice. -/
theorem edp079ContinuousOn_prod_slice
    {S T : Set ℝ} {f : ℝ × ℝ → ℝ} {t : ℝ}
    (hf : ContinuousOn f (S ×ˢ T)) (ht : t ∈ S) :
    ContinuousOn (fun x => f (t, x)) T := by
  have hMap : ContinuousOn (fun x : ℝ => (t, x)) T :=
    continuousOn_const.prodMk continuousOn_id
  have hMapRange : ∀ x ∈ T, (t, x) ∈ S ×ˢ T := by
    intro x hx
    exact ⟨ht, hx⟩
  have hCompose := hf.comp hMap hMapRange
  simpa [Function.comp_def] using hCompose

/-- Exact virial identity for a finite Galerkin trajectory. The transport
term is retained explicitly, and the potential convention is `P' = -Vprime`. -/
theorem edp079GalerkinVirial_hasDerivAt_of_trajectorySystem
    {L : ℝ} {n : ℕ}
    (t : ℝ) (hL : 0 ≤ L)
    (basis : EDP079GalerkinFamily L n)
    (trajectory : EDP079GalerkinTrajectory n)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (hVprime : Continuous Vprime)
    (hSystem :
      EDP079GalerkinTrajectorySystem basis trajectory ρ₀ ν γ ε κ c Vprime)
    (hAcceleration :
      ∀ j : Fin n,
        ContinuousOn (fun s => trajectory.dAcceleration s j)
          (Set.Icc (t - 1) (t + 1))) :
    let u := fun s x => edp079GalerkinField basis trajectory s x
    let v := fun s x => edp079GalerkinFieldT basis trajectory s x
    let ux := fun s x => edp079GalerkinFieldX basis trajectory s x
    let uxx := fun s x => edp079GalerkinFieldXX basis trajectory s x
    HasDerivAt
      (fun s => ∫ x : ℝ in 0..L,
        ρ₀ * (u s x * v s x) + (γ / 2) * (u s x) ^ 2 +
          (ν / 2) * (ux s x) ^ 2)
      (∫ x : ℝ in 0..L,
        ρ₀ * (v t x) ^ 2 - ε * (uxx t x) ^ 2 -
          2 * c * (ux t x) ^ 2 * (uxx t x) ^ 2 +
          Vprime (u t x) * u t x - κ * ux t x * u t x)
      t := by
  let timeSet := Set.Icc (t - 1) (t + 1)
  let spaceSet := Set.Icc (0 : ℝ) L
  let K := timeSet ×ˢ spaceSet
  let u := fun s x => edp079GalerkinField basis trajectory s x
  let v := fun s x => edp079GalerkinFieldT basis trajectory s x
  let a := fun s x => edp079GalerkinFieldTT basis trajectory s x
  let ux := fun s x => edp079GalerkinFieldX basis trajectory s x
  let uxx := fun s x => edp079GalerkinFieldXX basis trajectory s x
  let uxt := fun s x => edp079GalerkinFieldXT basis trajectory s x
  let density := fun s x =>
    ρ₀ * (u s x * v s x) + (γ / 2) * (u s x) ^ 2 +
      (ν / 2) * (ux s x) ^ 2
  let rate := fun s x =>
    ρ₀ * (v s x ^ 2 + u s x * a s x) +
      γ * u s x * v s x + ν * ux s x * uxt s x
  have hJoint := edp079GalerkinEnergyFields_jointContinuousOn
    t hL basis trajectory hAcceleration
  have hFields :
      ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) K ∧
      ContinuousOn (fun p : ℝ × ℝ => v p.1 p.2) K ∧
      ContinuousOn (fun p : ℝ × ℝ => a p.1 p.2) K ∧
      ContinuousOn (fun p : ℝ × ℝ => ux p.1 p.2) K ∧
      ContinuousOn (fun p : ℝ × ℝ => uxx p.1 p.2) K ∧
      ContinuousOn (fun p : ℝ × ℝ => uxt p.1 p.2) K := by
    have hAll :
        ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) K ∧
        ContinuousOn (fun p : ℝ × ℝ => v p.1 p.2) K ∧
        ContinuousOn (fun p : ℝ × ℝ => a p.1 p.2) K ∧
        ContinuousOn (fun p : ℝ × ℝ => ux p.1 p.2) K ∧
        ContinuousOn (fun p : ℝ × ℝ => uxx p.1 p.2) K ∧
        ContinuousOn (fun p : ℝ × ℝ => uxt p.1 p.2) K ∧
        ContinuousOn (fun p : ℝ × ℝ =>
          edp079GalerkinApproximationXX basis (trajectory.dVelocity p.1) p.2) K := by
      simpa [K, timeSet, spaceSet, u, v, a, ux, uxx, uxt,
        Set.Icc_prod_Icc] using hJoint
    exact ⟨hAll.1, hAll.2.1, hAll.2.2.1, hAll.2.2.2.1,
      hAll.2.2.2.2.1, hAll.2.2.2.2.2.1⟩
  rcases hFields with ⟨hU, hV, hA, hUx, hUxx, hUxt⟩
  have hDensityCont : ContinuousOn (fun p : ℝ × ℝ => density p.1 p.2) K := by
    dsimp [density]
    exact ((hU.mul hV).const_mul ρ₀ |>.add ((hU.pow 2).const_mul (γ / 2))).add
      ((hUx.pow 2).const_mul (ν / 2))
  have hRateCont : ContinuousOn (fun p : ℝ × ℝ => rate p.1 p.2) K := by
    dsimp [rate]
    exact (((hV.pow 2).add (hU.mul hA)).const_mul ρ₀ |>.add
      ((hU.const_mul γ).mul hV)).add ((hUx.const_mul ν).mul hUxt)
  have ht : t ∈ timeSet := by
    change t - 1 ≤ t ∧ t ≤ t + 1
    constructor <;> linarith
  have hs : timeSet ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hDensitySlice (s : ℝ) (hs : s ∈ timeSet) :
      ContinuousOn (density s) (Set.uIcc 0 L) := by
    simpa [spaceSet, Set.uIcc_of_le hL] using
      edp079ContinuousOn_prod_slice hDensityCont hs
  have hRateSlice :
      ContinuousOn (rate t) (Set.uIcc 0 L) := by
    simpa [spaceSet, Set.uIcc_of_le hL] using
      edp079ContinuousOn_prod_slice hRateCont ht
  have hDensityMeas :
      ∀ᶠ s in 𝓝 t,
        MeasureTheory.AEStronglyMeasurable (density s)
          (MeasureTheory.volume.restrict (Set.uIoc 0 L)) := by
    filter_upwards [hs] with s hst
    exact (hDensitySlice s hst).intervalIntegrable.aestronglyMeasurable_restrict_uIoc
  obtain ⟨B, _, hBoundInt, hBound⟩ :=
    edp079EnergyRatePath_dominated_of_continuousOn
      t L hL rate (by simpa [K, timeSet, spaceSet] using hRateCont)
  have hDiff :
      ∀ᵐ x ∂MeasureTheory.volume,
        x ∈ Set.uIoc 0 L →
          ∀ s ∈ timeSet, HasDerivAt (fun r => density r x) (rate s x) s := by
    filter_upwards with x
    intro hx s hst
    have hu := edp079GalerkinField_hasDerivAt basis trajectory s x
    have hv := edp079GalerkinFieldT_hasDerivAt basis trajectory s x
    have hux := edp079GalerkinFieldX_hasDerivAt basis trajectory s x
    dsimp [density, rate, u, v, a, ux, uxt]
    convert ((hu.mul hv).const_mul ρ₀ |>.add
      ((hu.pow 2).const_mul (γ / 2))).add
        ((hux.pow 2).const_mul (ν / 2)) using 1; ring
  have hDeriv :
      HasDerivAt (fun s => ∫ x : ℝ in 0..L, density s x)
        (∫ x : ℝ in 0..L, rate t x) t :=
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      hs hDensityMeas (hDensitySlice t ht).intervalIntegrable
      hRateSlice.intervalIntegrable.aestronglyMeasurable_restrict_uIoc
      hBound hBoundInt hDiff).2
  have hUs := edp079ContinuousOn_prod_slice hU ht
  have hVs := edp079ContinuousOn_prod_slice hV ht
  have hAs := edp079ContinuousOn_prod_slice hA ht
  have hUxs := edp079ContinuousOn_prod_slice hUx ht
  have hUxxs := edp079ContinuousOn_prod_slice hUxx ht
  have hUxts := edp079ContinuousOn_prod_slice hUxt ht
  have hModeInt := edp079GalerkinModeResidual_intervalIntegrable_of_fields
    hL basis trajectory ρ₀ ν γ ε κ c Vprime hVprime t
    hUs hVs hAs hUxs hUxxs hUxts
  let residual := edp079ContinuousWeakResidualDensity
    ρ₀ ν γ ε κ c Vprime (u t) (v t) (a t) (ux t) (uxx t) (uxt t)
    (u t) (ux t) (uxx t)
  have hResidualInt : IntervalIntegrable residual MeasureTheory.volume 0 L := by
    apply (edp079ContinuousWeakResidualDensity_continuousOn
      L ρ₀ ν γ ε κ c Vprime (u t) (v t) (a t) (ux t) (uxx t) (uxt t)
      (u t) (ux t) (uxx t) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).intervalIntegrable
    all_goals
      try simpa [spaceSet, Set.uIcc_of_le hL] using hVs
      try simpa [spaceSet, Set.uIcc_of_le hL] using hAs
      try simpa [spaceSet, Set.uIcc_of_le hL] using hUxs
      try simpa [spaceSet, Set.uIcc_of_le hL] using hUxxs
      try simpa [spaceSet, Set.uIcc_of_le hL] using hUxts
      try simpa [spaceSet, Set.uIcc_of_le hL] using hUs
    exact hVprime.continuousOn.comp
      (by simpa [spaceSet, Set.uIcc_of_le hL] using hUs)
      (by intro x hx; exact Set.mem_univ _)
  have hResidualZero : (∫ x : ℝ in 0..L, residual x) = 0 := by
    exact edp079GalerkinTrajectorySystem_continuous_displacement_test_at
      basis trajectory ρ₀ ν γ ε κ c Vprime hSystem t hModeInt
  have hRateEq :
      (∫ x : ℝ in 0..L, rate t x) =
        ∫ x : ℝ in 0..L,
          ρ₀ * (v t x) ^ 2 - ε * (uxx t x) ^ 2 -
            2 * c * (ux t x) ^ 2 * (uxx t x) ^ 2 +
            Vprime (u t x) * u t x - κ * ux t x * u t x := by
    have hPointwise (x : ℝ) :
        ρ₀ * (v t x) ^ 2 - ε * (uxx t x) ^ 2 -
          2 * c * (ux t x) ^ 2 * (uxx t x) ^ 2 +
          Vprime (u t x) * u t x - κ * ux t x * u t x =
            rate t x - residual x := by
      simp only [rate, residual, edp079ContinuousWeakResidualDensity_apply]
      ring
    calc
      (∫ x : ℝ in 0..L, rate t x) =
          (∫ x : ℝ in 0..L, rate t x) -
            ∫ x : ℝ in 0..L, residual x := by rw [hResidualZero, sub_zero]
      _ = ∫ x : ℝ in 0..L, rate t x - residual x :=
          (intervalIntegral.integral_sub hRateSlice.intervalIntegrable hResidualInt).symm
      _ = ∫ x : ℝ in 0..L,
          ρ₀ * (v t x) ^ 2 - ε * (uxx t x) ^ 2 -
            2 * c * (ux t x) ^ 2 * (uxx t x) ^ 2 +
            Vprime (u t x) * u t x - κ * ux t x * u t x := by
        apply intervalIntegral.integral_congr
        intro x hx
        exact (hPointwise x).symm
  rw [hRateEq] at hDeriv
  exact hDeriv

/-- The energy balance at one time requires the projected equations only at
that time, not on the entire real line. -/
theorem edp079GalerkinEnergyIntegralPath_hasDerivAt_of_mode_residual_at
    {L : ℝ} {n : ℕ}
    (t : ℝ) (hL : 0 ≤ L)
    (basis : EDP079GalerkinFamily L n)
    (trajectory : EDP079GalerkinTrajectory n)
    (ρ₀ ν γ ε κ c : ℝ) (P Vprime : ℝ → ℝ)
    (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hVprime : Continuous Vprime)
    (hSystem :
      ∀ k : Fin n,
        edp079GalerkinTrajectoryModeResidual basis trajectory
          ρ₀ ν γ ε κ c Vprime t k = 0)
    (hAcceleration :
      ∀ j : Fin n,
        ContinuousOn (fun s => trajectory.dAcceleration s j)
          (Set.Icc (t - 1) (t + 1))) :
    let u := fun s x => edp079GalerkinField basis trajectory s x
    let v := fun s x => edp079GalerkinFieldT basis trajectory s x
    let ux := fun s x => edp079GalerkinFieldX basis trajectory s x
    let uxx := fun s x => edp079GalerkinFieldXX basis trajectory s x
    let uxt := fun s x => edp079GalerkinFieldXT basis trajectory s x
    HasDerivAt
      (fun s => ∫ x : ℝ in 0..L,
        edp079EnergyDensityPath ρ₀ ε c P u v ux uxx s x)
      (-(ν * (∫ x : ℝ in 0..L, (uxt t x) ^ 2) +
        (γ * (∫ x : ℝ in 0..L, (v t x) ^ 2) +
          κ * (∫ x : ℝ in 0..L, ux t x * v t x))))
      t := by
  let timeSet := Set.Icc (t - 1) (t + 1)
  let spaceSet := Set.Icc (0 : ℝ) L
  let K := timeSet ×ˢ spaceSet
  let u : ℝ → ℝ → ℝ :=
    fun s x => edp079GalerkinField basis trajectory s x
  let v : ℝ → ℝ → ℝ :=
    fun s x => edp079GalerkinFieldT basis trajectory s x
  let a : ℝ → ℝ → ℝ :=
    fun s x => edp079GalerkinFieldTT basis trajectory s x
  let ux : ℝ → ℝ → ℝ :=
    fun s x => edp079GalerkinFieldX basis trajectory s x
  let uxx : ℝ → ℝ → ℝ :=
    fun s x => edp079GalerkinFieldXX basis trajectory s x
  let uxt : ℝ → ℝ → ℝ :=
    fun s x => edp079GalerkinFieldXT basis trajectory s x
  let uxxt : ℝ → ℝ → ℝ :=
    fun s x => edp079GalerkinApproximationXX basis
      (trajectory.dVelocity s) x
  have hEnergyDerivative :=
    edp079GalerkinEnergyIntegralPath_hasDerivAt_of_regularTrajectory
      t hL basis trajectory ρ₀ ε c P Vprime hP hVprime hAcceleration
  have hJoint := edp079GalerkinEnergyFields_jointContinuousOn
    t hL basis trajectory hAcceleration
  have hFields :
      ContinuousOn
          (fun p : ℝ × ℝ =>
            edp079GalerkinField basis trajectory p.1 p.2) K ∧
      ContinuousOn
          (fun p : ℝ × ℝ =>
            edp079GalerkinFieldT basis trajectory p.1 p.2) K ∧
      ContinuousOn
          (fun p : ℝ × ℝ =>
            edp079GalerkinFieldTT basis trajectory p.1 p.2) K ∧
      ContinuousOn
          (fun p : ℝ × ℝ =>
            edp079GalerkinFieldX basis trajectory p.1 p.2) K ∧
      ContinuousOn
          (fun p : ℝ × ℝ =>
            edp079GalerkinFieldXX basis trajectory p.1 p.2) K ∧
      ContinuousOn
          (fun p : ℝ × ℝ =>
            edp079GalerkinFieldXT basis trajectory p.1 p.2) K ∧
      ContinuousOn
          (fun p : ℝ × ℝ =>
            edp079GalerkinApproximationXX basis
              (trajectory.dVelocity p.1) p.2) K := by
    simpa [K, timeSet, spaceSet, Set.Icc_prod_Icc] using hJoint
  rcases hFields with
    ⟨hU, hV, hA, hUx, hUxx, hUxt, hUxxt⟩
  have ht : t ∈ timeSet := by
    change t - 1 ≤ t ∧ t ≤ t + 1
    constructor <;> linarith
  have hUslice :
      ContinuousOn (fun x => u t x) spaceSet := by
    simpa [u] using edp079ContinuousOn_prod_slice hU ht
  have hVslice :
      ContinuousOn (fun x => v t x) spaceSet := by
    simpa [v] using edp079ContinuousOn_prod_slice hV ht
  have hAslice :
      ContinuousOn (fun x => a t x) spaceSet := by
    simpa [a] using edp079ContinuousOn_prod_slice hA ht
  have hUxSlice :
      ContinuousOn (fun x => ux t x) spaceSet := by
    simpa [ux] using edp079ContinuousOn_prod_slice hUx ht
  have hUxxSlice :
      ContinuousOn (fun x => uxx t x) spaceSet := by
    simpa [uxx] using edp079ContinuousOn_prod_slice hUxx ht
  have hUxtSlice :
      ContinuousOn (fun x => uxt t x) spaceSet := by
    simpa [uxt] using edp079ContinuousOn_prod_slice hUxt ht
  have hUxxtSlice :
      ContinuousOn (fun x => uxxt t x) spaceSet := by
    simpa [uxxt] using edp079ContinuousOn_prod_slice hUxxt ht
  have hUu : ContinuousOn (u t) (Set.uIcc 0 L) := by
    simpa [spaceSet, Set.uIcc_of_le hL] using hUslice
  have hVu : ContinuousOn (v t) (Set.uIcc 0 L) := by
    simpa [spaceSet, Set.uIcc_of_le hL] using hVslice
  have hAu : ContinuousOn (a t) (Set.uIcc 0 L) := by
    simpa [spaceSet, Set.uIcc_of_le hL] using hAslice
  have hUxu : ContinuousOn (ux t) (Set.uIcc 0 L) := by
    simpa [spaceSet, Set.uIcc_of_le hL] using hUxSlice
  have hUxxu : ContinuousOn (uxx t) (Set.uIcc 0 L) := by
    simpa [spaceSet, Set.uIcc_of_le hL] using hUxxSlice
  have hUxtu : ContinuousOn (uxt t) (Set.uIcc 0 L) := by
    simpa [spaceSet, Set.uIcc_of_le hL] using hUxtSlice
  have hUxxTu : ContinuousOn (uxxt t) (Set.uIcc 0 L) := by
    simpa [spaceSet, Set.uIcc_of_le hL] using hUxxtSlice
  have hModeIntegrable :
      ∀ k : Fin n,
        IntervalIntegrable
          (fun x : ℝ =>
            edp079ContinuousWeakResidualDensity
              ρ₀ ν γ ε κ c Vprime
              (edp079GalerkinField basis trajectory t)
              (edp079GalerkinFieldT basis trajectory t)
              (edp079GalerkinFieldTT basis trajectory t)
              (edp079GalerkinFieldX basis trajectory t)
              (edp079GalerkinFieldXX basis trajectory t)
              (edp079GalerkinFieldXT basis trajectory t)
              (basis.mode k).phi
              (basis.mode k).phix
              (basis.mode k).phixx x)
          MeasureTheory.volume 0 L :=
    edp079GalerkinModeResidual_intervalIntegrable_of_fields
      hL basis trajectory ρ₀ ν γ ε κ c Vprime hVprime t
      hUslice hVslice hAslice hUxSlice hUxxSlice hUxtSlice
  have hResidual :
      edp079ContinuousWeakResidual L ρ₀ ν γ ε κ c Vprime
        (edp079GalerkinField basis trajectory t)
        (edp079GalerkinFieldT basis trajectory t)
        (edp079GalerkinFieldTT basis trajectory t)
        (edp079GalerkinFieldX basis trajectory t)
        (edp079GalerkinFieldXX basis trajectory t)
        (edp079GalerkinFieldXT basis trajectory t)
        (edp079GalerkinFieldT basis trajectory t)
        (edp079GalerkinFieldXT basis trajectory t)
        (fun x : ℝ =>
          ∑ k : Fin n, trajectory.dVelocity t k * (basis.mode k).phixx x) = 0 := by
    rw [edp079GalerkinTrajectory_velocity_residual_eq_at
      basis trajectory ρ₀ ν γ ε κ c Vprime t hModeIntegrable]
    apply Finset.sum_eq_zero
    intro k hk
    rw [hSystem k]
    simp
  have hRateCont :
      ContinuousOn
        (fun x =>
          edp079EnergyRatePath ρ₀ ε c Vprime
            u v a ux uxx uxt uxxt t x) spaceSet := by
    have hPotential :
        ContinuousOn (fun x => Vprime (u t x)) spaceSet :=
      hVprime.continuousOn.comp hUslice
        (by intro x hx; exact Set.mem_univ _)
    have hFirst := (hVslice.const_mul ρ₀).mul hAslice
    have hSecond := (hUxxSlice.const_mul ε).mul hUxxtSlice
    have hThird :=
      (((hUxSlice.const_mul c).mul (hUxxSlice.pow 2)).mul hUxtSlice)
    have hFourth :=
      (((hUxSlice.pow 2).const_mul c).mul hUxxSlice).mul hUxxtSlice
    have hFifth := hPotential.mul hVslice
    have hSumCont :=
      hFirst.add hSecond |>.add hThird |>.add hFourth |>.sub hFifth
    have hRateEq :
        (fun x =>
          edp079EnergyRatePath ρ₀ ε c Vprime
            u v a ux uxx uxt uxxt t x) =
        (fun x =>
          ρ₀ * v t x * a t x +
            ε * uxx t x * uxxt t x +
            c * ux t x * (uxx t x) ^ 2 * uxt t x +
            c * (ux t x) ^ 2 * uxx t x * uxxt t x -
            Vprime (u t x) * v t x) := by
      funext x
      simp [edp079EnergyRatePath]
    rw [hRateEq]
    exact hSumCont
  have hRateInt :
      IntervalIntegrable
        (fun x =>
          edp079EnergyRatePath ρ₀ ε c Vprime
            u v a ux uxx uxt uxxt t x)
        MeasureTheory.volume 0 L := by
    have hContU :
        ContinuousOn
          (fun x =>
            edp079EnergyRatePath ρ₀ ε c Vprime
              u v a ux uxx uxt uxxt t x)
          (Set.uIcc 0 L) := by
      simpa [spaceSet, Set.uIcc_of_le hL] using hRateCont
    exact hContU.intervalIntegrable
  have hUxtSqInt :
      IntervalIntegrable (fun x : ℝ => (uxt t x) ^ 2)
        MeasureTheory.volume 0 L := by
    have hContU :
        ContinuousOn (fun x : ℝ => (uxt t x) ^ 2) (Set.uIcc 0 L) := by
      have hEq : (fun x : ℝ => (uxt t x) ^ 2) = (uxt t) ^ 2 := by
        funext x
        rfl
      rw [hEq]
      exact hUxtu.pow 2
    exact hContU.intervalIntegrable
  have hVSqInt :
      IntervalIntegrable (fun x : ℝ => (v t x) ^ 2)
        MeasureTheory.volume 0 L := by
    have hContU :
        ContinuousOn (fun x : ℝ => (v t x) ^ 2) (Set.uIcc 0 L) := by
      have hEq : (fun x : ℝ => (v t x) ^ 2) = (v t) ^ 2 := by
        funext x
        rfl
      rw [hEq]
      exact hVu.pow 2
    exact hContU.intervalIntegrable
  have hTransportInt :
      IntervalIntegrable (fun x : ℝ => ux t x * v t x)
        MeasureTheory.volume 0 L := by
    have hContU :
        ContinuousOn (fun x : ℝ => ux t x * v t x) (Set.uIcc 0 L) := by
      have hEq : (fun x : ℝ => ux t x * v t x) = ux t * v t := by
        funext x
        rfl
      rw [hEq]
      exact hUxu.mul hVu
    exact hContU.intervalIntegrable
  have hEnergyRate :=
    edp079ContinuousVelocityTest_energyRate_integral
      ρ₀ ν γ ε κ c Vprime
      (u t) (v t) (a t) (ux t) (uxx t) (uxt t) (uxxt t)
      hResidual
      (by
        simpa [edp079EnergyRatePath, u, v, a, ux, uxx, uxt, uxxt] using
          hRateInt)
      hUxtSqInt hVSqInt hTransportInt
  have hEnergyDerivative' :
      HasDerivAt
        (fun s => ∫ x : ℝ in 0..L,
          edp079EnergyDensityPath ρ₀ ε c P u v ux uxx s x)
        (∫ x : ℝ in 0..L,
          edp079EnergyRatePath ρ₀ ε c Vprime
            u v a ux uxx uxt uxxt t x)
        t := by
    simpa [u, v, a, ux, uxx, uxt, uxxt] using hEnergyDerivative
  dsimp only [u, v, ux, uxx, uxt] at hEnergyRate ⊢
  rw [← hEnergyRate]
  exact hEnergyDerivative'

/-- The global projected system implies the pointwise total-energy balance. -/
theorem edp079GalerkinEnergyIntegralPath_hasDerivAt_of_trajectorySystem
    {L : ℝ} {n : ℕ}
    (t : ℝ) (hL : 0 ≤ L)
    (basis : EDP079GalerkinFamily L n)
    (trajectory : EDP079GalerkinTrajectory n)
    (ρ₀ ν γ ε κ c : ℝ) (P Vprime : ℝ → ℝ)
    (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hVprime : Continuous Vprime)
    (hSystem :
      EDP079GalerkinTrajectorySystem basis trajectory
        ρ₀ ν γ ε κ c Vprime)
    (hAcceleration :
      ∀ j : Fin n,
        ContinuousOn (fun s => trajectory.dAcceleration s j)
          (Set.Icc (t - 1) (t + 1))) :
    let u := fun s x => edp079GalerkinField basis trajectory s x
    let v := fun s x => edp079GalerkinFieldT basis trajectory s x
    let ux := fun s x => edp079GalerkinFieldX basis trajectory s x
    let uxx := fun s x => edp079GalerkinFieldXX basis trajectory s x
    let uxt := fun s x => edp079GalerkinFieldXT basis trajectory s x
    HasDerivAt
      (fun s => ∫ x : ℝ in 0..L,
        edp079EnergyDensityPath ρ₀ ε c P u v ux uxx s x)
      (-(ν * (∫ x : ℝ in 0..L, (uxt t x) ^ 2) +
        (γ * (∫ x : ℝ in 0..L, (v t x) ^ 2) +
          κ * (∫ x : ℝ in 0..L, ux t x * v t x))))
      t :=
  edp079GalerkinEnergyIntegralPath_hasDerivAt_of_mode_residual_at
    t hL basis trajectory ρ₀ ν γ ε κ c P Vprime hP hVprime
    (hSystem t) hAcceleration

/-- The two non-transport dissipation terms are nonnegative when the spatial
interval has the standard orientation and both coefficients are nonnegative. -/
theorem edp079IntegratedVelocityDissipation_nonneg
    {L : ℝ} (hL : 0 ≤ L) (ν γ : ℝ)
    (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (uxVelocity v : ℝ → ℝ → ℝ) (t : ℝ) :
    0 ≤
      ν * (∫ x : ℝ in 0..L, (uxVelocity t x) ^ 2) +
        γ * (∫ x : ℝ in 0..L, (v t x) ^ 2) := by
  have hUx :
      0 ≤ ∫ x : ℝ in 0..L, (uxVelocity t x) ^ 2 :=
    intervalIntegral.integral_nonneg hL (fun _ _ => sq_nonneg _)
  have hV :
      0 ≤ ∫ x : ℝ in 0..L, (v t x) ^ 2 :=
    intervalIntegral.integral_nonneg hL (fun _ _ => sq_nonneg _)
  exact add_nonneg (mul_nonneg hν hUx) (mul_nonneg hγ hV)

/-- Under `κ = 0`, a differential energy identity with nonnegative
viscous/damping coefficients gives the uniform-in-time energy bound on every
finite interval. The identity premise is the analytical step that must be
derived from the Galerkin equations and the domination hypotheses. -/
theorem edp079EnergyIntegralPath_energy_le_initial_of_dissipation
    {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    (ρ₀ ν γ ε c : ℝ) (P : ℝ → ℝ)
    (u v ux uxx uxVelocity : ℝ → ℝ → ℝ)
    (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (hEnergyDerivative :
      ∀ t : ℝ,
        HasDerivAt
          (fun s =>
            ∫ x : ℝ in 0..L,
              edp079EnergyDensityPath ρ₀ ε c P u v ux uxx s x)
          (-(ν * (∫ x : ℝ in 0..L, (uxVelocity t x) ^ 2) +
              γ * (∫ x : ℝ in 0..L, (v t x) ^ 2)))
          t) :
    ∀ t ∈ Set.Icc 0 T,
      (∫ x : ℝ in 0..L,
        edp079EnergyDensityPath ρ₀ ε c P u v ux uxx t x) ≤
      (∫ x : ℝ in 0..L,
        edp079EnergyDensityPath ρ₀ ε c P u v ux uxx 0 x) := by
  let energy : ℝ → ℝ := fun t =>
    ∫ x : ℝ in 0..L,
      edp079EnergyDensityPath ρ₀ ε c P u v ux uxx t x
  have hAntitone : AntitoneOn energy (Set.Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    · intro t ht
      exact (hEnergyDerivative t).continuousAt.continuousWithinAt
    · intro t ht
      exact (hEnergyDerivative t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hEnergyDerivative t).deriv]
      exact neg_nonpos.mpr
        (edp079IntegratedVelocityDissipation_nonneg hL ν γ hν hγ
          uxVelocity v t)
  intro t ht
  have hzero : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  simpa [energy] using hAntitone hzero ht ht.1

/-- Scalar Grönwall comparison: the differential inequality `E' ≤ C E`
implies the exponential bound on any finite forward interval. For the
nonzero-`κ` energy balance, the remaining analytical task is to bound the
transport term by `C E`. -/
theorem edp079EnergyPath_groenwall_bound_on_interval
    {T C : ℝ} (hT : 0 ≤ T)
    (energy energyRate : ℝ → ℝ)
    (hDerivative :
      ∀ t ∈ Set.Icc 0 T, HasDerivAt energy (energyRate t) t)
    (hRateBound :
      ∀ t ∈ Set.Icc 0 T, energyRate t ≤ C * energy t) :
    ∀ t ∈ Set.Icc 0 T,
      energy t ≤ energy 0 * Real.exp (C * t) := by
  let weighted : ℝ → ℝ := fun t => Real.exp (-(C * t)) * energy t
  have hWeightedDerivative (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      HasDerivAt weighted
        (Real.exp (-(C * t)) * (energyRate t - C * energy t)) t := by
    have hExponent :
        HasDerivAt (fun s : ℝ => -(C * s)) (-C) t := by
      convert hasDerivAt_const_mul (-C) using 1
      · funext s
        ring
    have hExp :=
      (Real.hasDerivAt_exp (-(C * t))).comp t hExponent
    convert hExp.mul (hDerivative t ht) using 1
    · funext s
      simp [weighted]
    · simp only [Function.comp_apply]
      ring
  have hWeightedAntitone :
      AntitoneOn weighted (Set.Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    · intro t ht
      exact (hWeightedDerivative t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hWeightedDerivative t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hWeightedDerivative t (interior_subset ht)).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos
      · exact le_of_lt (Real.exp_pos _)
      · exact sub_nonpos.mpr (hRateBound t (interior_subset ht))
  intro t ht
  have hzero : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hWeightedBound := hWeightedAntitone hzero ht ht.1
  have hMultiply :=
    mul_le_mul_of_nonneg_right hWeightedBound (le_of_lt (Real.exp_pos (C * t)))
  have hLeft : weighted t * Real.exp (C * t) = energy t := by
    calc
      weighted t * Real.exp (C * t) =
          (Real.exp (-(C * t)) * Real.exp (C * t)) * energy t := by
            dsimp [weighted]
            ring
      _ = energy t := by
        rw [← Real.exp_add]
        simp
  calc
    energy t = weighted t * Real.exp (C * t) := hLeft.symm
    _ ≤ weighted 0 * Real.exp (C * t) := hMultiply
    _ = energy 0 * Real.exp (C * t) := by simp [weighted]

/-- The global-derivative version of the scalar comparison. -/
theorem edp079EnergyPath_groenwall_bound
    {T C : ℝ} (hT : 0 ≤ T)
    (energy energyRate : ℝ → ℝ)
    (hDerivative : ∀ t : ℝ, HasDerivAt energy (energyRate t) t)
    (hRateBound : ∀ t ∈ Set.Icc 0 T, energyRate t ≤ C * energy t) :
    ∀ t ∈ Set.Icc 0 T,
      energy t ≤ energy 0 * Real.exp (C * t) :=
  edp079EnergyPath_groenwall_bound_on_interval hT energy energyRate
    (fun t _ => hDerivative t) hRateBound

/-- Dissipation plus a coercive bound on the signed transport pairing yields
the differential inequality required by the scalar Grönwall estimate. -/
theorem edp079EnergyPath_groenwall_bound_of_transport_on_interval
    {T κ C : ℝ} (hT : 0 ≤ T)
    (energy dissipation transport : ℝ → ℝ)
    (hDerivative :
      ∀ t ∈ Set.Icc 0 T,
        HasDerivAt energy
          (-(dissipation t + κ * transport t)) t)
    (hDissipation :
      ∀ t ∈ Set.Icc 0 T, 0 ≤ dissipation t)
    (hTransport :
      ∀ t ∈ Set.Icc 0 T,
        |κ| * |transport t| ≤ C * energy t) :
    ∀ t ∈ Set.Icc 0 T,
      energy t ≤ energy 0 * Real.exp (C * t) := by
  apply edp079EnergyPath_groenwall_bound_on_interval hT energy
    (fun t => -(dissipation t + κ * transport t)) hDerivative
  intro t ht
  have hTransportSigned :
      -(κ * transport t) ≤ |κ| * |transport t| := by
    calc
      -(κ * transport t) ≤ |-(κ * transport t)| := le_abs_self _
      _ = |κ * transport t| := abs_neg _
      _ = |κ| * |transport t| := abs_mul κ (transport t)
  calc
    -(dissipation t + κ * transport t) =
        -dissipation t + -(κ * transport t) := by ring
    _ ≤ 0 + |κ| * |transport t| :=
      add_le_add (neg_nonpos.mpr (hDissipation t ht)) hTransportSigned
    _ ≤ C * energy t := by simpa using hTransport t ht

/-- The global-derivative form of the transport comparison. -/
theorem edp079EnergyPath_groenwall_bound_of_transport
    {T κ C : ℝ} (hT : 0 ≤ T)
    (energy dissipation transport : ℝ → ℝ)
    (hDerivative : ∀ t : ℝ,
      HasDerivAt energy (-(dissipation t + κ * transport t)) t)
    (hDissipation : ∀ t ∈ Set.Icc 0 T, 0 ≤ dissipation t)
    (hTransport : ∀ t ∈ Set.Icc 0 T,
      |κ| * |transport t| ≤ C * energy t) :
    ∀ t ∈ Set.Icc 0 T,
      energy t ≤ energy 0 * Real.exp (C * t) :=
  edp079EnergyPath_groenwall_bound_of_transport_on_interval hT energy
    dissipation transport (fun t _ => hDerivative t) hDissipation hTransport

/-- Under positive kinetic and bending coefficients, a nonnegative potential,
and nonnegative viscosity/damping, the projected Galerkin trajectory obeys a
Gronwall bound for the declared total energy. The transport term is not
discarded: its contribution gives the explicit rate
`|κ| * L / sqrt (ρ₀ * ε)`. -/
theorem edp079GalerkinEnergyIntegralPath_groenwall_of_mode_residual_on_interval
    {L T : ℝ} {n : ℕ}
    (hL : 0 ≤ L) (hT : 0 ≤ T)
    (basis : EDP079GalerkinFamily L n)
    (trajectory : EDP079GalerkinTrajectory n)
    (ρ₀ ν γ ε κ c : ℝ) (P Vprime : ℝ → ℝ)
    (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hVprime : Continuous Vprime)
    (hSystem :
      ∀ t ∈ Set.Icc 0 T, ∀ k : Fin n,
        edp079GalerkinTrajectoryModeResidual basis trajectory
          ρ₀ ν γ ε κ c Vprime t k = 0)
    (hρ₀ : 0 < ρ₀) (hε : 0 < ε) (hc : 0 ≤ c)
    (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (hAcceleration :
      ∀ t : ℝ, ∀ j : Fin n,
        ContinuousOn (fun s => trajectory.dAcceleration s j)
          (Set.Icc (t - 1) (t + 1)))
    (hPotentialNonneg :
      ∀ t ∈ Set.Icc 0 T, ∀ x, x ∈ Set.Icc 0 L →
        0 ≤ P (edp079GalerkinField basis trajectory t x)) :
    let u := fun t x => edp079GalerkinField basis trajectory t x
    let v := fun t x => edp079GalerkinFieldT basis trajectory t x
    let ux := fun t x => edp079GalerkinFieldX basis trajectory t x
    let uxx := fun t x => edp079GalerkinFieldXX basis trajectory t x
    let energy := fun t =>
      ∫ x : ℝ in 0..L, edp079EnergyDensityPath ρ₀ ε c P u v ux uxx t x
    ∀ t ∈ Set.Icc 0 T,
      energy t ≤ energy 0 *
        Real.exp ((|κ| * L / Real.sqrt (ρ₀ * ε)) * t) := by
  let u : ℝ → ℝ → ℝ :=
    fun t x => edp079GalerkinField basis trajectory t x
  let v : ℝ → ℝ → ℝ :=
    fun t x => edp079GalerkinFieldT basis trajectory t x
  let ux : ℝ → ℝ → ℝ :=
    fun t x => edp079GalerkinFieldX basis trajectory t x
  let uxx : ℝ → ℝ → ℝ :=
    fun t x => edp079GalerkinFieldXX basis trajectory t x
  let uxt : ℝ → ℝ → ℝ :=
    fun t x => edp079GalerkinFieldXT basis trajectory t x
  let energy : ℝ → ℝ := fun t =>
    ∫ x : ℝ in 0..L,
      edp079EnergyDensityPath ρ₀ ε c P u v ux uxx t x
  let dissipation : ℝ → ℝ := fun t =>
    ν * (∫ x : ℝ in 0..L, (uxt t x) ^ 2) +
      γ * (∫ x : ℝ in 0..L, (v t x) ^ 2)
  let transport : ℝ → ℝ := fun t =>
    ∫ x : ℝ in 0..L, ux t x * v t x
  have hDerivative :
      ∀ t ∈ Set.Icc 0 T,
        HasDerivAt energy
          (-(dissipation t + κ * transport t)) t := by
    intro t ht
    have hLocal :=
      edp079GalerkinEnergyIntegralPath_hasDerivAt_of_mode_residual_at
        t hL basis trajectory ρ₀ ν γ ε κ c P Vprime
        hP hVprime (hSystem t ht) (hAcceleration t)
    convert hLocal using 1
    · dsimp [dissipation, transport]
      ring
  have hDissipation :
      ∀ t ∈ Set.Icc 0 T, 0 ≤ dissipation t := by
    intro t ht
    exact edp079IntegratedVelocityDissipation_nonneg
      hL ν γ hν hγ uxt v t
  have hTransport :
      ∀ t ∈ Set.Icc 0 T,
        |κ| * |transport t| ≤
          (|κ| * L / Real.sqrt (ρ₀ * ε)) * energy t := by
    intro t ht
    let timeSet := Set.Icc (t - 1) (t + 1)
    let spaceSet := Set.Icc (0 : ℝ) L
    let K := timeSet ×ˢ spaceSet
    have hJoint := edp079GalerkinEnergyFields_jointContinuousOn
      t hL basis trajectory (hAcceleration t)
    have hFields :
        ContinuousOn
            (fun p : ℝ × ℝ =>
              edp079GalerkinField basis trajectory p.1 p.2) K ∧
        ContinuousOn
            (fun p : ℝ × ℝ =>
              edp079GalerkinFieldT basis trajectory p.1 p.2) K ∧
        ContinuousOn
            (fun p : ℝ × ℝ =>
              edp079GalerkinFieldTT basis trajectory p.1 p.2) K ∧
        ContinuousOn
            (fun p : ℝ × ℝ =>
              edp079GalerkinFieldX basis trajectory p.1 p.2) K ∧
        ContinuousOn
            (fun p : ℝ × ℝ =>
              edp079GalerkinFieldXX basis trajectory p.1 p.2) K ∧
        ContinuousOn
            (fun p : ℝ × ℝ =>
              edp079GalerkinFieldXT basis trajectory p.1 p.2) K ∧
        ContinuousOn
            (fun p : ℝ × ℝ =>
              edp079GalerkinApproximationXX basis
                (trajectory.dVelocity p.1) p.2) K := by
      simpa [K, timeSet, spaceSet, Set.Icc_prod_Icc] using hJoint
    rcases hFields with
      ⟨hU, hV, _hA, hUx, hUxx, _hUxt, _hUxxt⟩
    have htSlice : t ∈ timeSet := by
      change t - 1 ≤ t ∧ t ≤ t + 1
      constructor <;> linarith
    have hUslice :
        ContinuousOn (u t) spaceSet := by
      simpa [u] using edp079ContinuousOn_prod_slice hU htSlice
    have hVslice :
        ContinuousOn (v t) spaceSet := by
      simpa [v] using edp079ContinuousOn_prod_slice hV htSlice
    have hUxslice :
        ContinuousOn (ux t) spaceSet := by
      simpa [ux] using edp079ContinuousOn_prod_slice hUx htSlice
    have hUxxslice :
        ContinuousOn (uxx t) spaceSet := by
      simpa [uxx] using edp079ContinuousOn_prod_slice hUxx htSlice
    have hPcontinuous : Continuous P :=
      continuous_iff_continuousAt.mpr (fun y => (hP y).continuousAt)
    have hPotentialContinuous :
        ContinuousOn (fun x => P (u t x)) spaceSet :=
      hPcontinuous.continuousOn.comp hUslice
        (by intro x hx; exact Set.mem_univ _)
    have hPotentialNonneg' :
        ∀ x ∈ spaceSet, 0 ≤ P (u t x) := by
      intro x hx
      exact hPotentialNonneg t ht x (by simpa [spaceSet] using hx)
    have hCoercive :=
      edp079EnergyIntegralPath_coercive_of_nonnegative_terms
        hL ρ₀ ε c P u v ux uxx t
        (le_of_lt hρ₀) (le_of_lt hε) hc
        hVslice hUxslice hUxxslice hPotentialContinuous hPotentialNonneg'
    have hBaseNonneg :
        0 ≤
          (ρ₀ / 2) * (∫ x : ℝ in 0..L, (v t x) ^ 2) +
            (ε / 2) * (∫ x : ℝ in 0..L, (uxx t x) ^ 2) := by
      apply add_nonneg
      · exact mul_nonneg (by positivity)
          (intervalIntegral.integral_nonneg hL (fun _ _ => sq_nonneg _))
      · exact mul_nonneg (by positivity)
          (intervalIntegral.integral_nonneg hL (fun _ _ => sq_nonneg _))
    have hEnergyNonneg : 0 ≤ energy t := by
      exact hBaseNonneg.trans (by simpa [energy] using hCoercive)
    have hUxDeriv :
        ∀ x ∈ Set.Ioo 0 L,
          HasDerivAt (ux t) (uxx t x) x := by
      intro x hx
      change HasDerivAt
        (edp079GalerkinApproximationX basis (trajectory.d t))
        (edp079GalerkinApproximationXX basis (trajectory.d t) x) x
      exact edp079GalerkinApproximationX_hasDerivAt
        basis (trajectory.d t) x
    have hUxZero : ux t 0 = 0 := by
      simpa [ux, edp079GalerkinFieldX,
        edp079GalerkinApproximationX] using
        edp079GalerkinApproximationX_zero_left
          basis (trajectory.d t)
    exact edp079_clamped_transportIntegral_abs_le_of_energy
      hL (ux t) (uxx t) (v t) ρ₀ ε κ (energy t)
      hρ₀ hε hEnergyNonneg hUxslice hUxxslice hVslice
      hUxDeriv hUxZero (by simpa [energy] using hCoercive)
  exact edp079EnergyPath_groenwall_bound_of_transport_on_interval
    hT energy dissipation transport hDerivative hDissipation hTransport

/-- The global projected system implies the interval Gronwall estimate. -/
theorem edp079GalerkinEnergyIntegralPath_groenwall_of_trajectorySystem
    {L T : ℝ} {n : ℕ}
    (hL : 0 ≤ L) (hT : 0 ≤ T)
    (basis : EDP079GalerkinFamily L n)
    (trajectory : EDP079GalerkinTrajectory n)
    (ρ₀ ν γ ε κ c : ℝ) (P Vprime : ℝ → ℝ)
    (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hVprime : Continuous Vprime)
    (hSystem : EDP079GalerkinTrajectorySystem basis trajectory
      ρ₀ ν γ ε κ c Vprime)
    (hρ₀ : 0 < ρ₀) (hε : 0 < ε) (hc : 0 ≤ c)
    (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (hAcceleration : ∀ t : ℝ, ∀ j : Fin n,
      ContinuousOn (fun s => trajectory.dAcceleration s j)
        (Set.Icc (t - 1) (t + 1)))
    (hPotentialNonneg : ∀ t x, x ∈ Set.Icc 0 L →
      0 ≤ P (edp079GalerkinField basis trajectory t x)) :
    let u := fun t x => edp079GalerkinField basis trajectory t x
    let v := fun t x => edp079GalerkinFieldT basis trajectory t x
    let ux := fun t x => edp079GalerkinFieldX basis trajectory t x
    let uxx := fun t x => edp079GalerkinFieldXX basis trajectory t x
    let energy := fun t =>
      ∫ x : ℝ in 0..L, edp079EnergyDensityPath ρ₀ ε c P u v ux uxx t x
    ∀ t ∈ Set.Icc 0 T,
      energy t ≤ energy 0 *
        Real.exp ((|κ| * L / Real.sqrt (ρ₀ * ε)) * t) :=
  edp079GalerkinEnergyIntegralPath_groenwall_of_mode_residual_on_interval
    hL hT basis trajectory ρ₀ ν γ ε κ c P Vprime hP hVprime
    (fun t _ k => hSystem t k) hρ₀ hε hc hν hγ hAcceleration
    (fun t _ x hx => hPotentialNonneg t x hx)

/-- A spatial mode continuous on the physical interval has a continuous
extension obtained by clamping its argument to that interval. -/
private theorem edp079_continuous_clamped_extension
    {L : ℝ} (hL : 0 ≤ L) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 L)) :
    Continuous (fun x => f (Set.projIcc 0 L hL x)) := by
  exact hf.domRestrict.comp continuous_projIcc

/-- A compact spatial integral is `C¹` in its finite-dimensional parameter
when the integrand and its parameter derivative are jointly continuous.
No differentiability in the spatial variable is required. -/
theorem edp079_contDiff_parametric_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (L : ℝ) (f : E → ℝ → ℝ) (df : E → ℝ → E →L[ℝ] ℝ)
    (hf : Continuous (Function.uncurry f))
    (hdf : Continuous (Function.uncurry df))
    (hderiv : ∀ p x, HasFDerivAt (fun q => f q x) (df p x) p) :
    ContDiff ℝ 1 (fun p => ∫ x in Set.Icc (0 : ℝ) L, f p x) := by
  apply contDiff_one_iff_hasFDerivAt.mpr
  refine ⟨fun p => ∫ x in Set.Icc (0 : ℝ) L, df p x, ?_, ?_⟩
  · exact continuous_parametric_integral_of_continuous
      (μ := MeasureTheory.volume) hdf isCompact_Icc
  · intro p
    let K : Set E := Metric.closedBall p 1
    have hK : IsCompact K := isCompact_closedBall _ _
    have hKnhds : K ∈ 𝓝 p := Metric.closedBall_mem_nhds p zero_lt_one
    have hspace : IsCompact (Set.Icc (0 : ℝ) L) := isCompact_Icc
    have hBdd := (hK.prod hspace).bddAbove_image hdf.norm.continuousOn
    obtain ⟨B, hB⟩ := hBdd
    have hfcont (q : E) : Continuous (f q) := by
      exact hf.comp (continuous_const.prodMk continuous_id)
    have hdfcont (q : E) : Continuous (df q) := by
      exact hdf.comp (continuous_const.prodMk continuous_id)
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) L))
      (s := K) (bound := fun _ => B) hKnhds
    · filter_upwards with q
      exact (hfcont q).aestronglyMeasurable.mono_measure MeasureTheory.Measure.restrict_le_self
    · exact (hfcont p).continuousOn.integrableOn_compact isCompact_Icc
    · exact (hdfcont p).aestronglyMeasurable.mono_measure MeasureTheory.Measure.restrict_le_self
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with x hx
      intro q hq
      exact hB ⟨(q, x), ⟨hq, hx⟩, rfl⟩
    · exact MeasureTheory.integrableOn_const isCompact_Icc.measure_ne_top
    · filter_upwards with x
      intro q hq
      exact hderiv q x

/-- A continuously varying family of affine modal evaluations may be fed
through any `C¹` nonlinearity and integrated against a continuous weight. -/
theorem edp079_contDiff_integral_of_modal_evaluations
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : ℝ) (A : ℝ → E →L[ℝ] F) (b : ℝ → F) (w : ℝ → ℝ) (Φ : F → ℝ)
    (hA : Continuous A) (hb : Continuous b) (hw : Continuous w)
    (hΦ : ContDiff ℝ 1 Φ) :
    ContDiff ℝ 1
      (fun p => ∫ x in Set.Icc (0 : ℝ) L, w x * Φ (A x p + b x)) := by
  have hAp : Continuous (fun z : E × ℝ => A z.2 z.1 + b z.2) :=
    ((hA.comp continuous_snd).clm_apply continuous_fst).add (hb.comp continuous_snd)
  have hf : Continuous (Function.uncurry
      (fun p x => w x * Φ (A x p + b x))) :=
    (hw.comp continuous_snd).mul (hΦ.continuous.comp hAp)
  let df : E → ℝ → E →L[ℝ] ℝ := fun p x =>
    w x • (fderiv ℝ Φ (A x p + b x)).comp (A x)
  have hdf : Continuous (Function.uncurry df) := by
    exact (hw.comp continuous_snd).smul
      ((hΦ.continuous_fderiv (by simp)).comp hAp |>.clm_comp
        (hA.comp continuous_snd))
  apply edp079_contDiff_parametric_integral L _ df hf hdf
  intro p x
  exact (((hΦ.differentiable (by simp) (A x p + b x)).hasFDerivAt.comp p
    ((A x).hasFDerivAt.add_const (b x))).const_mul (w x))

/-- The integrated potential force is `C¹` in the Galerkin phase variables
when `Vprime` is `C¹`. Spatial modes need only be continuous on `[0,L]`. -/
theorem edp079Galerkin_potential_mode_contDiff
    {L : ℝ} {n : ℕ} (hL : 0 ≤ L)
    (basis : EDP079GalerkinFamily L n) (Vprime : ℝ → ℝ)
    (hVprime : ContDiff ℝ 1 Vprime) (k : Fin n) :
    ContDiff ℝ 1 (fun state : EDP079GalerkinState n =>
      ∫ x : ℝ in 0..L,
        Vprime (edp079GalerkinApproximation basis state.1 x) *
          (basis.mode k).phi x) := by
  let φ : Fin n → ℝ → ℝ := fun j x =>
    (basis.mode j).phi (Set.projIcc 0 L hL x)
  have hφ : ∀ j, Continuous (φ j) := by
    intro j
    exact edp079_continuous_clamped_extension hL
      (by simpa [Set.uIcc_of_le hL] using (basis.mode j).phi_continuousOn)
  let A : ℝ → EDP079GalerkinState n →L[ℝ] ℝ := fun x =>
    ∑ j : Fin n, φ j x •
      ((ContinuousLinearMap.proj j).comp
        (ContinuousLinearMap.fst ℝ (EDP079GalerkinCoefficients n)
          (EDP079GalerkinCoefficients n)))
  have hA : Continuous A := by
    dsimp [A]
    apply continuous_finsetSum
    intro j hj
    exact (hφ j).smul continuous_const
  have h := edp079_contDiff_integral_of_modal_evaluations L A
    (fun _ => (0 : ℝ)) (φ k) Vprime hA continuous_const (hφ k) hVprime
  have heq : (fun state : EDP079GalerkinState n =>
      ∫ x : ℝ in 0..L,
        Vprime (edp079GalerkinApproximation basis state.1 x) *
          (basis.mode k).phi x) =
      (fun state => ∫ x in Set.Icc (0 : ℝ) L,
        φ k x * Vprime (A x state + 0)) := by
    funext state
    rw [intervalIntegral.integral_of_le hL,
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Icc
    intro x hx
    simp [A, φ, Set.projIcc_of_mem hL hx,
      edp079GalerkinApproximation, mul_comm]
  rw [heq]
  exact h

/-- The resolved Galerkin phase field is continuous in the phase variables
when the potential force is continuous. Independence on `[0,L]` supplies the
inverse mass matrix; no orthonormality is required. -/
theorem edp079GalerkinConcreteVectorField_continuous
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (hL : 0 < L)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (hVprime : Continuous Vprime) :
    Continuous
      (fun state : EDP079GalerkinState n =>
        edp079GalerkinConcreteVectorField
          basis hL ρ₀ ν γ ε κ c Vprime 0 state) := by
  let project : ℝ → ℝ := fun x => Set.projIcc 0 L hL.le x
  let φ : Fin n → ℝ → ℝ := fun j x => (basis.mode j).phi (project x)
  let φx : Fin n → ℝ → ℝ := fun j x => (basis.mode j).phix (project x)
  let φxx : Fin n → ℝ → ℝ := fun j x => (basis.mode j).phixx (project x)
  have hφ : ∀ j, Continuous (φ j) := by
    intro j
    exact edp079_continuous_clamped_extension hL.le
      (by simpa [Set.uIcc_of_le hL.le] using (basis.mode j).phi_continuousOn)
  have hφx : ∀ j, Continuous (φx j) := by
    intro j
    exact edp079_continuous_clamped_extension hL.le
      (by simpa [Set.uIcc_of_le hL.le] using (basis.mode j).phix_continuousOn)
  have hφxx : ∀ j, Continuous (φxx j) := by
    intro j
    exact edp079_continuous_clamped_extension hL.le
      (by simpa [Set.uIcc_of_le hL.le] using (basis.mode j).phixx_continuousOn)
  let approx : EDP079GalerkinCoefficients n → (Fin n → ℝ → ℝ) → ℝ → ℝ :=
    fun d modes x => ∑ j : Fin n, d j * modes j x
  have hsum (modes : Fin n → ℝ → ℝ) (hmodes : ∀ j, Continuous (modes j))
      (select : EDP079GalerkinState n → EDP079GalerkinCoefficients n)
      (hselect : Continuous select) :
      Continuous (fun p : EDP079GalerkinState n × ℝ =>
        approx (select p.1) modes p.2) := by
    dsimp [approx]
    apply continuous_finsetSum
    intro j hj
    exact ((continuous_apply j).comp (hselect.comp continuous_fst)).mul
      ((hmodes j).comp continuous_snd)
  have hu := hsum φ hφ Prod.fst continuous_fst
  have hv := hsum φ hφ Prod.snd continuous_snd
  have hux := hsum φx hφx Prod.fst continuous_fst
  have huxx := hsum φxx hφxx Prod.fst continuous_fst
  have hvx := hsum φx hφx Prod.snd continuous_snd
  have hmode (k : Fin n) :
      Continuous (fun p : EDP079GalerkinState n × ℝ =>
        ν * approx p.1.2 φx p.2 * φx k p.2 +
        γ * approx p.1.2 φ p.2 * φ k p.2 +
        ε * approx p.1.1 φxx p.2 * φxx k p.2 +
        κ * approx p.1.1 φx p.2 * φ k p.2 -
        Vprime (approx p.1.1 φ p.2) * φ k p.2 +
        (c * approx p.1.1 φx p.2 * (approx p.1.1 φxx p.2) ^ 2 * φx k p.2 +
          c * (approx p.1.1 φx p.2) ^ 2 * approx p.1.1 φxx p.2 * φxx k p.2)) := by
    fun_prop
  have hmodeIntegral (k : Fin n) :
      Continuous (fun state : EDP079GalerkinState n =>
        edp079GalerkinNonInertialModeResidual
          basis ρ₀ ν γ ε κ c Vprime state.1 state.2 k) := by
    let f : EDP079GalerkinState n → ℝ → ℝ := fun state x =>
      ν * approx state.2 φx x * φx k x +
      γ * approx state.2 φ x * φ k x +
      ε * approx state.1 φxx x * φxx k x +
      κ * approx state.1 φx x * φ k x -
      Vprime (approx state.1 φ x) * φ k x +
      (c * approx state.1 φx x * (approx state.1 φxx x) ^ 2 * φx k x +
        c * (approx state.1 φx x) ^ 2 * approx state.1 φxx x * φxx k x)
    have hf : Continuous (Function.uncurry f) := hmode k
    have hi := continuous_parametric_integral_of_continuous
      (μ := MeasureTheory.volume) hf
      (s := Set.Icc (0 : ℝ) L) isCompact_Icc
    have heq : (fun state : EDP079GalerkinState n =>
        edp079GalerkinNonInertialModeResidual
          basis ρ₀ ν γ ε κ c Vprime state.1 state.2 k) =
        (fun state => ∫ x in Set.Icc (0 : ℝ) L, f state x) := by
      funext state
      unfold edp079GalerkinNonInertialModeResidual edp079GalerkinModeResidual
        edp079ContinuousWeakResidual
      rw [intervalIntegral.integral_of_le hL.le,
        ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Icc
      intro x hx
      have hxproj : project x = x := by
        simp [project, Set.projIcc_of_mem hL.le hx]
      simp [f, approx, φ, φx, φxx, hxproj,
        edp079ContinuousWeakResidualDensity,
        edp079ContinuousIndurationFirstVariationDensity,
        edp079GalerkinDisplacementField, edp079GalerkinVelocityField,
        edp079GalerkinDisplacementFieldX, edp079GalerkinDisplacementFieldXX,
        edp079GalerkinVelocityFieldX, edp079GalerkinApproximation,
        edp079GalerkinApproximationX, edp079GalerkinApproximationXX]
    rw [heq]
    exact hi
  have hResidual :
      Continuous (fun state : EDP079GalerkinState n =>
        edp079GalerkinConcreteResidual basis ρ₀ ν γ ε κ c Vprime
          0 state.1 state.2) := by
    apply continuous_pi
    intro k
    simpa [edp079GalerkinConcreteResidual_apply] using
      (hmodeIntegral k).const_mul (-(ρ₀⁻¹))
  have hLinear :
      Continuous (edp079GalerkinAcceleration basis hL) := by
    exact (edp079GalerkinMassLinearEquiv basis hL).symm.toLinearMap.continuous_of_finiteDimensional
  change Continuous (fun state : EDP079GalerkinState n =>
    (state.2, edp079GalerkinAcceleration basis hL
      (edp079GalerkinConcreteResidual basis ρ₀ ν γ ε κ c Vprime
        0 state.1 state.2)))
  exact continuous_snd.prodMk (hLinear.comp hResidual)

/-- The complete resolved phase field is `C¹` if the potential force is
`C¹`. The spatial modes are used only through their interval continuity. -/
theorem edp079GalerkinConcreteVectorField_contDiff
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n) (hL : 0 < L)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (hVprime : ContDiff ℝ 1 Vprime) :
    ContDiff ℝ 1 (fun state : EDP079GalerkinState n =>
      edp079GalerkinConcreteVectorField basis hL ρ₀ ν γ ε κ c Vprime 0 state) := by
  let φ : Fin n → ℝ → ℝ := fun j x =>
    (basis.mode j).phi (Set.projIcc 0 L hL.le x)
  let φx : Fin n → ℝ → ℝ := fun j x =>
    (basis.mode j).phix (Set.projIcc 0 L hL.le x)
  let φxx : Fin n → ℝ → ℝ := fun j x =>
    (basis.mode j).phixx (Set.projIcc 0 L hL.le x)
  have hφ : ∀ j, Continuous (φ j) := by
    intro j
    exact edp079_continuous_clamped_extension hL.le
      (by simpa [Set.uIcc_of_le hL.le] using (basis.mode j).phi_continuousOn)
  have hφx : ∀ j, Continuous (φx j) := by
    intro j
    exact edp079_continuous_clamped_extension hL.le
      (by simpa [Set.uIcc_of_le hL.le] using (basis.mode j).phix_continuousOn)
  have hφxx : ∀ j, Continuous (φxx j) := by
    intro j
    exact edp079_continuous_clamped_extension hL.le
      (by simpa [Set.uIcc_of_le hL.le] using (basis.mode j).phixx_continuousOn)
  let eval (modes : Fin n → ℝ → ℝ)
      (select : EDP079GalerkinState n →L[ℝ] EDP079GalerkinCoefficients n)
      (x : ℝ) : EDP079GalerkinState n →L[ℝ] ℝ :=
    ∑ j : Fin n, modes j x • ((ContinuousLinearMap.proj j).comp select)
  have heval (modes : Fin n → ℝ → ℝ) (hmodes : ∀ j, Continuous (modes j))
      (select : EDP079GalerkinState n →L[ℝ] EDP079GalerkinCoefficients n) :
      Continuous (eval modes select) := by
    dsimp [eval]
    apply continuous_finsetSum
    intro j hj
    exact (hmodes j).smul continuous_const
  let fst := ContinuousLinearMap.fst ℝ (EDP079GalerkinCoefficients n)
    (EDP079GalerkinCoefficients n)
  let snd := ContinuousLinearMap.snd ℝ (EDP079GalerkinCoefficients n)
    (EDP079GalerkinCoefficients n)
  let A (x : ℝ) :=
    (eval φ fst x).prod ((eval φ snd x).prod ((eval φx fst x).prod
      ((eval φxx fst x).prod ((eval φx snd x).prod
        ((0 : EDP079GalerkinState n →L[ℝ] ℝ).prod
          ((0 : EDP079GalerkinState n →L[ℝ] ℝ).prod
            (0 : EDP079GalerkinState n →L[ℝ] ℝ)))))))
  have hprod {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      [NormedAddCommGroup G] [NormedSpace ℝ G]
      {f : ℝ → EDP079GalerkinState n →L[ℝ] F}
      {g : ℝ → EDP079GalerkinState n →L[ℝ] G}
      (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun x => (f x).prod (g x)) :=
    (ContinuousLinearMap.prodL ℝ).continuous.comp (hf.prodMk hg)
  have hA : Continuous A := by
    dsimp [A]
    exact hprod (heval φ hφ fst) (hprod (heval φ hφ snd)
      (hprod (heval φx hφx fst) (hprod (heval φxx hφxx fst)
        (hprod (heval φx hφx snd)
          (hprod continuous_const (hprod continuous_const continuous_const))))))
  let b (k : Fin n) (x : ℝ) :=
    ((0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), φ k x, φx k x, φxx k x)
  have hb (k : Fin n) : Continuous (b k) := by
    dsimp [b]
    fun_prop
  let Ψ (z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
    ν * z.2.2.2.2.1 * z.2.2.2.2.2.2.1 +
    γ * z.2.1 * z.2.2.2.2.2.1 +
    ε * z.2.2.2.1 * z.2.2.2.2.2.2.2 +
    κ * z.2.2.1 * z.2.2.2.2.2.1 -
    Vprime z.1 * z.2.2.2.2.2.1 +
    (c * z.2.2.1 * z.2.2.2.1 ^ 2 * z.2.2.2.2.2.2.1 +
      c * z.2.2.1 ^ 2 * z.2.2.2.1 * z.2.2.2.2.2.2.2)
  have hΨ : ContDiff ℝ 1 Ψ := by
    dsimp [Ψ]
    fun_prop
  have hmode (k : Fin n) :
      ContDiff ℝ 1 (fun state : EDP079GalerkinState n =>
        edp079GalerkinNonInertialModeResidual
          basis ρ₀ ν γ ε κ c Vprime state.1 state.2 k) := by
    have h := edp079_contDiff_integral_of_modal_evaluations L A (b k)
      (fun _ => 1) Ψ hA (hb k) continuous_const hΨ
    have heq : (fun state : EDP079GalerkinState n =>
        edp079GalerkinNonInertialModeResidual
          basis ρ₀ ν γ ε κ c Vprime state.1 state.2 k) =
        (fun state => ∫ x in Set.Icc (0 : ℝ) L, (1 : ℝ) * Ψ (A x state + b k x)) := by
      funext state
      unfold edp079GalerkinNonInertialModeResidual edp079GalerkinModeResidual
        edp079ContinuousWeakResidual
      rw [intervalIntegral.integral_of_le hL.le,
        ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Icc
      intro x hx
      simp [Ψ, A, b, eval, fst, snd, φ, φx, φxx, Set.projIcc_of_mem hL.le hx,
        edp079ContinuousWeakResidualDensity,
        edp079ContinuousIndurationFirstVariationDensity,
        edp079GalerkinDisplacementField, edp079GalerkinVelocityField,
        edp079GalerkinDisplacementFieldX, edp079GalerkinDisplacementFieldXX,
        edp079GalerkinVelocityFieldX, edp079GalerkinApproximation,
        edp079GalerkinApproximationX, edp079GalerkinApproximationXX]
      simp only [mul_comm]
    rw [heq]
    exact h
  have hResidual : ContDiff ℝ 1 (fun state : EDP079GalerkinState n =>
      edp079GalerkinConcreteResidual basis ρ₀ ν γ ε κ c Vprime
        0 state.1 state.2) := by
    apply contDiff_pi.mpr
    intro k
    simpa [edp079GalerkinConcreteResidual_apply] using
      (((contDiff_const : ContDiff ℝ 1
        (fun _ : EDP079GalerkinState n => ρ₀⁻¹)).mul (hmode k)).neg)
  have hLinear : ContDiff ℝ 1 (edp079GalerkinAcceleration basis hL) :=
    (LinearMap.toContinuousLinearMap
      (edp079GalerkinMassLinearEquiv basis hL).symm.toLinearMap).contDiff
  change ContDiff ℝ 1 (fun state : EDP079GalerkinState n =>
    (state.2, edp079GalerkinAcceleration basis hL
      (edp079GalerkinConcreteResidual basis ρ₀ ν γ ε κ c Vprime
        0 state.1 state.2)))
  exact contDiff_snd.prodMk (hLinear.comp hResidual)

/-- On every closed phase-space ball the resolved field has a finite
Lipschitz constant, possibly depending on the ball and the Galerkin family. -/
theorem edp079GalerkinConcreteVectorField_lipschitzOn_closedBall
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n) (hL : 0 < L)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (hVprime : ContDiff ℝ 1 Vprime)
    (X0 : EDP079GalerkinState n) (r : ℝ) :
    ∃ K, LipschitzOnWith K
      (fun state => edp079GalerkinConcreteVectorField
        basis hL ρ₀ ν γ ε κ c Vprime 0 state) (Metric.closedBall X0 r) :=
  (edp079GalerkinConcreteVectorField_contDiff
    basis hL ρ₀ ν γ ε κ c Vprime hVprime).contDiffOn.exists_lipschitzOnWith
      (by simp) (convex_closedBall X0 r) (isCompact_closedBall X0 r)

/-- A bounded local trajectory of a continuous autonomous field in finite
dimension has a finite limit at the right endpoint. This does not by itself
construct an ODE solution beyond that endpoint. -/
theorem edp079_bounded_local_trajectory_has_right_limit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (F : E → E) (hF : Continuous F)
    (X : ℝ → E) (a b R : ℝ)
    (hODE : ∀ t ∈ Set.Ioo a b, HasDerivAt X (F (X t)) t)
    (hBound : ∀ t ∈ Set.Ioo a b, ‖X t‖ ≤ R) :
    ∃ limit : E, Tendsto X (𝓝[Set.Ioo a b] b) (𝓝 limit) := by
  have hcompact : IsCompact (Metric.closedBall (0 : E) R) :=
    isCompact_closedBall _ _
  obtain ⟨B, hB⟩ := hcompact.bddAbove_image hF.norm.continuousOn
  let K : NNReal := ⟨max B 0, le_max_right _ _⟩
  have hspeed : ∀ t ∈ Set.Ioo a b, ‖F (X t)‖ ≤ K := by
    intro t ht
    have hmem : X t ∈ Metric.closedBall (0 : E) R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hBound t ht
    exact (hB ⟨X t, hmem, rfl⟩).trans (le_max_left B 0)
  have hLip : LipschitzOnWith K X (Set.Ioo a b) := by
    apply (convex_Ioo a b).lipschitzOnWith_of_nnnorm_deriv_le
    · intro t ht
      exact (hODE t ht).differentiableAt
    · intro t ht
      change ‖deriv X t‖ ≤ (K : ℝ)
      rw [(hODE t ht).deriv]
      exact hspeed t ht
  obtain ⟨Y, hY, hXY⟩ := hLip.extend_finite_dimension
  refine ⟨Y b, ?_⟩
  have hlim : Tendsto Y (𝓝[Set.Ioo a b] b) (𝓝 (Y b)) :=
    hY.continuous.tendsto b |>.mono_left nhdsWithin_le_nhds
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hXY ht).symm

/-- A solution with a finite right limit can be glued to a local solution
starting at that limit. The resulting curve satisfies the ODE also at the
gluing time. -/
theorem edp079_extend_ode_right_of_limit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E → E) (hF : ContDiff ℝ 1 F)
    (X : ℝ → E) (a b : ℝ) (hab : a < b)
    (hODE : ∀ t ∈ Set.Ioo a b, HasDerivAt X (F (X t)) t)
    (limit : E) (hlimit : Tendsto X (𝓝[Set.Ioo a b] b) (𝓝 limit)) :
    ∃ δ > 0, ∃ Z : ℝ → E,
      Set.EqOn Z X (Set.Ioo a b) ∧
      ∀ t ∈ Set.Ioo a (b + δ), HasDerivAt Z (F (Z t)) t := by
  obtain ⟨r, hr, δ, hδ, hlocal⟩ :=
    hF.contDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt b
  obtain ⟨Y, hYb, hY⟩ := hlocal limit (Metric.mem_closedBall_self hr.le)
  let Z : ℝ → E := fun t => if t < b then X t else Y t
  have hZb : Z b = limit := by simp [Z, hYb]
  have hZleft (t : ℝ) (ht : t < b) : Z =ᶠ[𝓝 t] X := by
    filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
    change s < b at hs
    simp [Z, hs]
  have hZright (t : ℝ) (ht : b < t) : Z =ᶠ[𝓝 t] Y := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    change b < s at hs
    simp [Z, not_lt.mpr hs.le]
  have hZODE (t : ℝ) (ht : t ∈ Set.Ioo a b) :
      HasDerivAt Z (F (Z t)) t := by
    have h := (hODE t ht).congr_of_eventuallyEq (hZleft t ht.2)
    simpa [Z, ht.2] using h
  have hZlimit : Tendsto Z (𝓝[<] b) (𝓝 limit) := by
    have h := hlimit
    rw [nhdsWithin_Ioo_eq_nhdsLT hab] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    change t < b at ht
    simp [Z, ht]
  have hZcont : ContinuousWithinAt Z (Set.Ioo a b) b := by
    rw [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsLT hab, hZb]
    exact hZlimit
  have hderivlimit : Tendsto (fun t => deriv Z t) (𝓝[<] b) (𝓝 (F limit)) := by
    have h := hF.continuous.continuousAt.tendsto.comp hZlimit
    apply h.congr'
    filter_upwards [Ioo_mem_nhdsLT hab] with t ht
    exact (hZODE t ht).deriv.symm
  have hleft : HasDerivWithinAt Z (F limit) (Set.Iic b) b :=
    hasDerivWithinAt_Iic_of_tendsto_deriv
      (fun t ht => (hZODE t ht).differentiableAt.differentiableWithinAt)
      hZcont (Ioo_mem_nhdsLT hab) hderivlimit
  have hright : HasDerivWithinAt Z (F limit) (Set.Ici b) b := by
    have h : HasDerivWithinAt Y (F (Y b)) (Set.Ici b) b :=
      (hY b ⟨by linarith, by linarith⟩).hasDerivWithinAt
    rw [hYb] at h
    apply h.congr
    · intro t ht
      change b ≤ t at ht
      simp [Z, not_lt.mpr ht]
    · simp [Z]
  have hZat : HasDerivAt Z (F (Z b)) b := by
    rw [hZb]
    apply (hleft.union hright).hasDerivAt
    rw [Set.Iic_union_Ici]
    exact Filter.univ_mem
  refine ⟨δ, hδ, Z, ?_, ?_⟩
  · intro t ht
    simp [Z, ht.2]
  · intro t ht
    rcases lt_trichotomy t b with hlt | heq | hgt
    · exact hZODE t ⟨ht.1, hlt⟩
    · subst t
      exact hZat
    · have h := (hY t ⟨by linarith, ht.2⟩).congr_of_eventuallyEq (hZright t hgt)
      simpa [Z, not_lt.mpr hgt.le] using h

/-- Two solutions of a `C¹` autonomous finite-dimensional field with the
same initial phase coincide on their common open interval. -/
theorem edp079_ode_unique_on_open_interval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (F : E → E) (hF : ContDiff ℝ 1 F)
    (X Y : ℝ → E) (a b t₀ : ℝ) (ht₀ : t₀ ∈ Set.Ioo a b)
    (hX : ∀ t ∈ Set.Ioo a b, HasDerivAt X (F (X t)) t)
    (hY : ∀ t ∈ Set.Ioo a b, HasDerivAt Y (F (Y t)) t)
    (hinit : X t₀ = Y t₀) :
    Set.EqOn X Y (Set.Ioo a b) := by
  intro t ht
  let u := (a + min t t₀) / 2
  let v := (b + max t t₀) / 2
  have hmin : a < min t t₀ := lt_min ht.1 ht₀.1
  have hmax : max t t₀ < b := max_lt ht.2 ht₀.2
  have hau : a < u := by dsimp [u]; linarith
  have hut : u < t := by
    have := min_le_left t t₀
    dsimp [u]
    linarith
  have hut₀ : u < t₀ := by
    have := min_le_right t t₀
    dsimp [u]
    linarith
  have htv : t < v := by
    have := le_max_left t t₀
    dsimp [v]
    linarith
  have ht₀v : t₀ < v := by
    have := le_max_right t t₀
    dsimp [v]
    linarith
  have hvb : v < b := by dsimp [v]; linarith
  have hsub : Set.Icc u v ⊆ Set.Ioo a b := by
    intro s hs
    exact ⟨lt_of_lt_of_le hau hs.1, lt_of_le_of_lt hs.2 hvb⟩
  have hXcont : ContinuousOn X (Set.Icc u v) :=
    HasDerivAt.continuousOn (fun s hs => hX s (hsub hs))
  have hYcont : ContinuousOn Y (Set.Icc u v) :=
    HasDerivAt.continuousOn (fun s hs => hY s (hsub hs))
  have hBdd := (isCompact_Icc : IsCompact (Set.Icc u v)).bddAbove_image
    (hXcont.norm.add hYcont.norm)
  obtain ⟨B, hB⟩ := hBdd
  let R := max B 0
  have hball (s : ℝ) (hs : s ∈ Set.Icc u v) :
      X s ∈ Metric.closedBall (0 : E) R ∧
      Y s ∈ Metric.closedBall (0 : E) R := by
    have hsB : ‖X s‖ + ‖Y s‖ ≤ B := hB ⟨s, hs, rfl⟩
    have hXB : ‖X s‖ ≤ R := by dsimp [R]; nlinarith [norm_nonneg (Y s), le_max_left B 0]
    have hYB : ‖Y s‖ ≤ R := by dsimp [R]; nlinarith [norm_nonneg (X s), le_max_left B 0]
    simpa [Metric.mem_closedBall, dist_zero_right] using And.intro hXB hYB
  obtain ⟨K, hLip⟩ := hF.contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_closedBall (0 : E) R) (isCompact_closedBall (0 : E) R)
  have heq : Set.EqOn X Y (Set.Icc u v) := by
    apply ODE_solution_unique_of_mem_Icc
      (v := fun _ => F) (s := fun _ => Metric.closedBall (0 : E) R)
      (K := K) (t₀ := t₀)
    · intro s hs
      exact hLip
    · exact ⟨hut₀, ht₀v⟩
    · exact hXcont
    · intro s hs
      exact hX s (hsub (Set.Ioo_subset_Icc_self hs))
    · intro s hs
      exact (hball s (Set.Ioo_subset_Icc_self hs)).1
    · exact hYcont
    · intro s hs
      exact hY s (hsub (Set.Ioo_subset_Icc_self hs))
    · intro s hs
      exact (hball s (Set.Ioo_subset_Icc_self hs)).2
    · exact hinit
  exact heq ⟨hut.le, htv.le⟩

/-- Uniqueness for forward solutions, using one-sided derivatives at
the initial time rather than requiring an extension to negative time. -/
theorem edp079_ode_unique_on_forward_halfline
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (F : E → E) (hF : ContDiff ℝ 1 F)
    (X Y : ℝ → E) (hinit : X 0 = Y 0)
    (hXcont : ContinuousOn X (Set.Ici 0))
    (hYcont : ContinuousOn Y (Set.Ici 0))
    (hX : ∀ t ∈ Set.Ici 0, HasDerivWithinAt X (F (X t)) (Set.Ici 0) t)
    (hY : ∀ t ∈ Set.Ici 0, HasDerivWithinAt Y (F (Y t)) (Set.Ici 0) t) :
    Set.EqOn X Y (Set.Ici 0) := by
  intro t ht
  have hXc := hXcont.mono (Set.Icc_subset_Ici_self : Set.Icc 0 t ⊆ Set.Ici 0)
  have hYc := hYcont.mono (Set.Icc_subset_Ici_self : Set.Icc 0 t ⊆ Set.Ici 0)
  obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact (Set.Icc 0 t)).bddAbove_image
    (hXc.norm.add hYc.norm)
  let R := max B 0
  have hball (s : ℝ) (hs : s ∈ Set.Icc 0 t) :
      X s ∈ Metric.closedBall (0 : E) R ∧
      Y s ∈ Metric.closedBall (0 : E) R := by
    have hsB : ‖X s‖ + ‖Y s‖ ≤ B := hB ⟨s, hs, rfl⟩
    have hXB : ‖X s‖ ≤ R := by dsimp [R]; nlinarith [norm_nonneg (Y s), le_max_left B 0]
    have hYB : ‖Y s‖ ≤ R := by dsimp [R]; nlinarith [norm_nonneg (X s), le_max_left B 0]
    simpa [Metric.mem_closedBall, dist_zero_right] using And.intro hXB hYB
  obtain ⟨K, hLip⟩ := hF.contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_closedBall (0 : E) R) (isCompact_closedBall (0 : E) R)
  have heq : Set.EqOn X Y (Set.Icc 0 t) := by
    apply ODE_solution_unique_of_mem_Icc_right
      (v := fun _ => F) (s := fun _ => Metric.closedBall (0 : E) R) (K := K)
    · intro s hs
      exact hLip
    · exact hXc
    · intro s hs
      exact (hX s hs.1).mono (Set.Ici_subset_Ici.mpr hs.1)
    · intro s hs
      exact (hball s (Set.Ico_subset_Icc_self hs)).1
    · exact hYc
    · intro s hs
      exact (hY s hs.1).mono (Set.Ici_subset_Ici.mpr hs.1)
    · intro s hs
      exact (hball s (Set.Ico_subset_Icc_self hs)).2
    · exact hinit
  exact heq ⟨ht, le_rfl⟩

/-- If every finite right endpoint can be crossed, local uniqueness allows
the compatible local solutions to be glued into a forward global solution. -/
theorem edp079_ode_global_of_right_extension
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (F : E → E) (hF : ContDiff ℝ 1 F) (Xinit : E)
    (hExtend : ∀ (a b : ℝ) (X : ℝ → E), a < 0 → 0 < b → X 0 = Xinit →
      (∀ t ∈ Set.Ioo a b, HasDerivAt X (F (X t)) t) →
      ∃ δ > 0, ∃ Z : ℝ → E, Set.EqOn Z X (Set.Ioo a b) ∧
        ∀ t ∈ Set.Ioo a (b + δ), HasDerivAt Z (F (Z t)) t) :
    ∃ a < 0, ∃ X : ℝ → E, X 0 = Xinit ∧
      ∀ t ∈ Set.Ioi a, HasDerivAt X (F (X t)) t := by
  classical
  obtain ⟨r, hr, δ, hδ, hlocal⟩ :=
    hF.contDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
  obtain ⟨Y, hY0, hY⟩ := hlocal Xinit (Metric.mem_closedBall_self hr.le)
  let a : ℝ := -(δ / 2)
  let b₀ : ℝ := δ / 2
  have ha : a < 0 := by dsimp [a]; linarith
  have hb₀ : 0 < b₀ := by dsimp [b₀]; linarith
  let good (b : ℝ) : Prop := 0 < b ∧ ∃ X : ℝ → E,
    X 0 = Xinit ∧ ∀ t ∈ Set.Ioo a b, HasDerivAt X (F (X t)) t
  have hgood₀ : good b₀ := by
    refine ⟨hb₀, Y, hY0, ?_⟩
    intro t ht
    apply hY t
    constructor <;> dsimp [a, b₀] at ht <;> linarith [ht.1, ht.2]
  let curve (b : ℝ) (hb : good b) : ℝ → E := Classical.choose hb.2
  have hcurve (b : ℝ) (hb : good b) :
      curve b hb 0 = Xinit ∧
        ∀ t ∈ Set.Ioo a b, HasDerivAt (curve b hb) (F (curve b hb t)) t :=
    Classical.choose_spec hb.2
  have hagree (b c : ℝ) (hb : good b) (hc : good c)
      (t : ℝ) (ht : t ∈ Set.Ioo a (min b c)) :
      curve b hb t = curve c hc t := by
    apply edp079_ode_unique_on_open_interval F hF
      (curve b hb) (curve c hc) a (min b c) 0 ⟨ha, lt_min hb.1 hc.1⟩
    · intro s hs
      exact (hcurve b hb).2 s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left b c)⟩
    · intro s hs
      exact (hcurve c hc).2 s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right b c)⟩
    · rw [(hcurve b hb).1, (hcurve c hc).1]
    · exact ht
  let X : ℝ → E := fun t =>
    if h : ∃ b, good b ∧ t < b then
      curve (Classical.choose h) (Classical.choose_spec h).1 t
    else 0
  have hXeq (b : ℝ) (hb : good b) (t : ℝ) (ht : t ∈ Set.Ioo a b) :
      X t = curve b hb t := by
    have hex : ∃ c, good c ∧ t < c := ⟨b, hb, ht.2⟩
    dsimp [X]
    rw [dite_eq_left hex]
    exact hagree (Classical.choose hex) b (Classical.choose_spec hex).1 hb t
      ⟨ht.1, lt_min (Classical.choose_spec hex).2 ht.2⟩
  have hXode (b : ℝ) (hb : good b) :
      ∀ t ∈ Set.Ioo a b, HasDerivAt X (F (X t)) t := by
    intro t ht
    have hnear : X =ᶠ[𝓝 t] curve b hb := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hXeq b hb s hs
    have h := ((hcurve b hb).2 t ht).congr_of_eventuallyEq hnear
    simpa [hXeq b hb t ht] using h
  have hX0 : X 0 = Xinit := by
    rw [hXeq b₀ hgood₀ 0 ⟨ha, hb₀⟩, (hcurve b₀ hgood₀).1]
  have hne : {b : ℝ | good b}.Nonempty := ⟨b₀, hgood₀⟩
  have hunbounded : ¬ BddAbove {b : ℝ | good b} := by
    intro hbounded
    let B : ℝ := sSup {b : ℝ | good b}
    have hb₀B : b₀ ≤ B := le_csSup hbounded hgood₀
    have hB : 0 < B := lt_of_lt_of_le hb₀ hb₀B
    have hXB : ∀ t ∈ Set.Ioo a B, HasDerivAt X (F (X t)) t := by
      intro t ht
      obtain ⟨b, hb, htb⟩ := exists_lt_of_lt_csSup hne ht.2
      exact hXode b hb t ⟨ht.1, htb⟩
    obtain ⟨η, hη, Z, hZX, hZ⟩ := hExtend a B X ha hB hX0 hXB
    have hgood : good (B + η) := by
      refine ⟨by linarith, Z, ?_, hZ⟩
      calc
        Z 0 = X 0 := hZX ⟨ha, hB⟩
        _ = Xinit := hX0
    have hle : B + η ≤ B := le_csSup hbounded hgood
    linarith
  refine ⟨a, ha, X, hX0, ?_⟩
  intro t ht
  obtain ⟨b, hb, htb⟩ := not_bddAbove_iff.mp hunbounded t
  exact hXode b hb t ⟨ht, htb⟩

/-- The endpoint limit criterion applies to the actual resolved Galerkin
field, assuming a phase bound on the open interval. -/
theorem edp079GalerkinConcrete_bounded_trajectory_has_right_limit
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n) (hL : 0 < L)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (hVprime : Continuous Vprime) (X : ℝ → EDP079GalerkinState n)
    (a b R : ℝ)
    (hODE : ∀ t ∈ Set.Ioo a b, HasDerivAt X
      (edp079GalerkinConcreteVectorField basis hL ρ₀ ν γ ε κ c Vprime t (X t)) t)
    (hBound : ∀ t ∈ Set.Ioo a b, ‖X t‖ ≤ R) :
    ∃ limit, Tendsto X (𝓝[Set.Ioo a b] b) (𝓝 limit) := by
  apply edp079_bounded_local_trajectory_has_right_limit
    (fun state => edp079GalerkinConcreteVectorField
      basis hL ρ₀ ν γ ε κ c Vprime 0 state)
    (edp079GalerkinConcreteVectorField_continuous
      basis hL ρ₀ ν γ ε κ c Vprime hVprime) X a b R
  · intro t ht
    exact hODE t ht
  · exact hBound

/-- On an independent Galerkin family, the projected equations identify the
acceleration with the continuous resolved phase field. -/
theorem edp079GalerkinTrajectory_acceleration_continuous_of_system
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (hL : 0 < L)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (hρ₀ : ρ₀ ≠ 0) (hVprime : Continuous Vprime)
    (trajectory : EDP079GalerkinTrajectory n)
    (hSystem : EDP079GalerkinTrajectorySystem basis.toGalerkinFamily
      trajectory ρ₀ ν γ ε κ c Vprime) :
    Continuous trajectory.dAcceleration := by
  have hd : Continuous trajectory.d := by
    apply continuous_pi
    intro j
    exact continuous_iff_continuousAt.mpr
      (fun t => (trajectory.hasDerivAt_d t j).continuousAt)
  have hv : Continuous trajectory.dVelocity := by
    apply continuous_pi
    intro j
    exact continuous_iff_continuousAt.mpr
      (fun t => (trajectory.hasDerivAt_dVelocity t j).continuousAt)
  have hphase : Continuous (fun t => (trajectory.d t, trajectory.dVelocity t)) :=
    hd.prodMk hv
  have hfield :=
    (edp079GalerkinConcreteVectorField_continuous
      basis hL ρ₀ ν γ ε κ c Vprime hVprime).comp hphase
  have hacc : ∀ t,
      trajectory.dAcceleration t =
        (edp079GalerkinConcreteVectorField basis hL
          ρ₀ ν γ ε κ c Vprime 0
          (trajectory.d t, trajectory.dVelocity t)).2 := by
    intro t
    have hmode :
        ∀ j : Fin n,
          edp079GalerkinModeResidual basis.toGalerkinFamily
            ρ₀ ν γ ε κ c Vprime
            (edp079GalerkinDisplacementField basis (trajectory.d t))
            (edp079GalerkinVelocityField basis (trajectory.dVelocity t))
            (edp079GalerkinApproximation basis.toGalerkinFamily
              (trajectory.dAcceleration t))
            (edp079GalerkinDisplacementFieldX basis (trajectory.d t))
            (edp079GalerkinDisplacementFieldXX basis (trajectory.d t))
            (edp079GalerkinVelocityFieldX basis
              (trajectory.dVelocity t)) j = 0 := by
      intro j
      exact hSystem t j
    exact edp079GalerkinProjectedSystem_implies_vectorField_snd_of_continuous
      basis hL ρ₀ ν γ ε κ c Vprime
      (trajectory.d t) (trajectory.dVelocity t)
      (trajectory.dAcceleration t) 0 hρ₀ hVprime hmode
  have heq : trajectory.dAcceleration = fun t =>
      (edp079GalerkinConcreteVectorField basis hL
        ρ₀ ν γ ε κ c Vprime 0
        (trajectory.d t, trajectory.dVelocity t)).2 :=
    funext hacc
  rw [heq]
  exact continuous_snd.comp hfield

/-- Gronwall for an independent Galerkin family, with acceleration regularity
derived from the projected equations rather than assumed separately. -/
theorem edp079GalerkinEnergyIntegralPath_groenwall_of_independent_system
    {L T : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (hL : 0 < L) (hT : 0 ≤ T)
    (trajectory : EDP079GalerkinTrajectory n)
    (ρ₀ ν γ ε κ c : ℝ) (P Vprime : ℝ → ℝ)
    (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hVprime : Continuous Vprime)
    (hSystem : EDP079GalerkinTrajectorySystem basis.toGalerkinFamily
      trajectory ρ₀ ν γ ε κ c Vprime)
    (hρ₀ : 0 < ρ₀) (hε : 0 < ε) (hc : 0 ≤ c)
    (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (hPotentialNonneg :
      ∀ t x, x ∈ Set.Icc 0 L →
        0 ≤ P (edp079GalerkinField basis.toGalerkinFamily trajectory t x)) :
    let u := fun t x => edp079GalerkinField basis.toGalerkinFamily trajectory t x
    let v := fun t x => edp079GalerkinFieldT basis.toGalerkinFamily trajectory t x
    let ux := fun t x => edp079GalerkinFieldX basis.toGalerkinFamily trajectory t x
    let uxx := fun t x => edp079GalerkinFieldXX basis.toGalerkinFamily trajectory t x
    let energy := fun t =>
      ∫ x : ℝ in 0..L, edp079EnergyDensityPath ρ₀ ε c P u v ux uxx t x
    ∀ t ∈ Set.Icc 0 T,
      energy t ≤ energy 0 *
        Real.exp ((|κ| * L / Real.sqrt (ρ₀ * ε)) * t) := by
  have hacc :=
    edp079GalerkinTrajectory_acceleration_continuous_of_system
      basis hL ρ₀ ν γ ε κ c Vprime (ne_of_gt hρ₀) hVprime
      trajectory hSystem
  apply edp079GalerkinEnergyIntegralPath_groenwall_of_trajectorySystem
    hL.le hT basis.toGalerkinFamily trajectory ρ₀ ν γ ε κ c P Vprime
    hP hVprime hSystem hρ₀ hε hc hν hγ
  · intro t j
    exact ((continuous_apply j).comp hacc).continuousOn
  · exact hPotentialNonneg

/-- A locally twice differentiable modal curve can be extended to a global
trajectory when its acceleration has a continuous global extension. The
extension agrees with the original curve only on the stated open interval;
no projected equation is asserted outside it. -/
theorem edp079GalerkinTrajectory_extend_of_continuous_acceleration
    {n : ℕ} {a b t₀ : ℝ}
    (d v acc : ℝ → EDP079GalerkinCoefficients n)
    (ht₀ : t₀ ∈ Set.Ioo a b)
    (hacc : Continuous acc)
    (hd : ∀ t ∈ Set.Ioo a b, HasDerivAt d (v t) t)
    (hv : ∀ t ∈ Set.Ioo a b, HasDerivAt v (acc t) t) :
    ∃ trajectory : EDP079GalerkinTrajectory n,
      (∀ t, trajectory.dAcceleration t = acc t) ∧
      ∀ t ∈ Set.Ioo a b, trajectory.d t = d t ∧ trajectory.dVelocity t = v t := by
  let V : ℝ → EDP079GalerkinCoefficients n := fun t =>
    v t₀ + ∫ s : ℝ in t₀..t, acc s
  have hVderiv : ∀ t, HasDerivAt V (acc t) t := by
    intro t
    have h := intervalIntegral.integral_hasDerivAt_right
      (hacc.intervalIntegrable t₀ t)
      hacc.aestronglyMeasurable.stronglyMeasurableAtFilter hacc.continuousAt
    simpa [V] using h.const_add (v t₀)
  have hVcont : Continuous V :=
    continuous_iff_continuousAt.mpr (fun t => (hVderiv t).continuousAt)
  let D : ℝ → EDP079GalerkinCoefficients n := fun t =>
    d t₀ + ∫ s : ℝ in t₀..t, V s
  have hDderiv : ∀ t, HasDerivAt D (V t) t := by
    intro t
    have h := intervalIntegral.integral_hasDerivAt_right
      (hVcont.intervalIntegrable t₀ t)
      hVcont.aestronglyMeasurable.stronglyMeasurableAtFilter hVcont.continuousAt
    simpa [D] using h.const_add (d t₀)
  have hVeq : ∀ t ∈ Set.Ioo a b, V t = v t := by
    intro t ht
    have hsub : Set.uIcc t₀ t ⊆ Set.Ioo a b :=
      (Set.ordConnected_Ioo).uIcc_subset ht₀ ht
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hv s (hsub hs)) (hacc.intervalIntegrable t₀ t)
    dsimp [V]
    rw [hFTC]
    abel
  have hDeq : ∀ t ∈ Set.Ioo a b, D t = d t := by
    intro t ht
    have hsub : Set.uIcc t₀ t ⊆ Set.Ioo a b :=
      (Set.ordConnected_Ioo).uIcc_subset ht₀ ht
    have hvcont : ContinuousOn v (Set.uIcc t₀ t) := by
      intro s hs
      exact (hv s (hsub hs)).continuousAt.continuousWithinAt
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hd s (hsub hs)) hvcont.intervalIntegrable
    have hIntegral : (∫ s : ℝ in t₀..t, V s) = ∫ s : ℝ in t₀..t, v s := by
      apply intervalIntegral.integral_congr
      intro s hs
      exact hVeq s (hsub hs)
    dsimp [D]
    rw [hIntegral, hFTC]
    abel
  refine ⟨⟨D, V, acc, ?_, ?_⟩, (fun _ => rfl), ?_⟩
  · intro t j
    exact hasDerivAt_pi.mp (hDderiv t) j
  · intro t j
    exact hasDerivAt_pi.mp (hVderiv t) j
  · intro t ht
    exact ⟨hDeq t ht, hVeq t ht⟩

/-- The resolved vector field satisfies every projected Galerkin equation.
This is the converse direction needed to use an ODE solution in the weak
energy balance. -/
theorem edp079GalerkinConcreteVectorField_mode_residual_zero
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n) (hL : 0 < L)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (hρ₀ : ρ₀ ≠ 0) (hVprime : Continuous Vprime)
    (t : ℝ) (d v : EDP079GalerkinCoefficients n) (k : Fin n) :
    edp079GalerkinModeResidual basis.toGalerkinFamily
      ρ₀ ν γ ε κ c Vprime
      (edp079GalerkinDisplacementField basis d)
      (edp079GalerkinVelocityField basis v)
      (edp079GalerkinApproximation basis.toGalerkinFamily
        ((edp079GalerkinConcreteVectorField
          basis hL ρ₀ ν γ ε κ c Vprime t (d, v)).2))
      (edp079GalerkinDisplacementFieldX basis d)
      (edp079GalerkinDisplacementFieldXX basis d)
      (edp079GalerkinVelocityFieldX basis v) k = 0 := by
  have hmass := congrFun
    (edp079GalerkinConcreteVectorField_solves_mass_system
      basis hL ρ₀ ν γ ε κ c Vprime t d v) k
  rw [edp079GalerkinConcreteResidual_apply] at hmass
  rw [edp079GalerkinModeResidual_eq_inertial_add_nonInertial
    basis ρ₀ ν γ ε κ c Vprime d v
    ((edp079GalerkinConcreteVectorField
      basis hL ρ₀ ν γ ε κ c Vprime t (d, v)).2) k
    (edp079GalerkinNonInertialDensity_intervalIntegrable
      basis ρ₀ ν γ ε κ c Vprime d v k hVprime)]
  change ρ₀ * ((edp079GalerkinMassMatrix basis.toGalerkinFamily).mulVec
      ((edp079GalerkinConcreteVectorField
        basis hL ρ₀ ν γ ε κ c Vprime t (d, v)).2)) k +
    edp079GalerkinNonInertialModeResidual basis ρ₀ ν γ ε κ c Vprime d v k = 0
  rw [hmass]
  field_simp
  ring

/-- Identifying a trajectory's acceleration with the resolved field implies
the projected modal equations at that time. -/
theorem edp079GalerkinTrajectory_mode_residual_zero_of_resolved
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n) (hL : 0 < L)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (hρ₀ : ρ₀ ≠ 0) (hVprime : Continuous Vprime)
    (trajectory : EDP079GalerkinTrajectory n) (t : ℝ)
    (hacc : trajectory.dAcceleration t =
      (edp079GalerkinConcreteVectorField basis hL ρ₀ ν γ ε κ c Vprime t
        (trajectory.d t, trajectory.dVelocity t)).2) :
    ∀ k : Fin n,
      edp079GalerkinTrajectoryModeResidual basis.toGalerkinFamily trajectory
        ρ₀ ν γ ε κ c Vprime t k = 0 := by
  intro k
  change edp079GalerkinModeResidual basis.toGalerkinFamily
    ρ₀ ν γ ε κ c Vprime
    (edp079GalerkinApproximation basis.toGalerkinFamily (trajectory.d t))
    (edp079GalerkinApproximation basis.toGalerkinFamily (trajectory.dVelocity t))
    (edp079GalerkinApproximation basis.toGalerkinFamily (trajectory.dAcceleration t))
    (edp079GalerkinApproximationX basis.toGalerkinFamily (trajectory.d t))
    (edp079GalerkinApproximationXX basis.toGalerkinFamily (trajectory.d t))
    (edp079GalerkinApproximationX basis.toGalerkinFamily (trajectory.dVelocity t)) k = 0
  rw [hacc]
  simpa [edp079GalerkinDisplacementField, edp079GalerkinVelocityField,
    edp079GalerkinDisplacementFieldX, edp079GalerkinDisplacementFieldXX,
    edp079GalerkinVelocityFieldX] using
    edp079GalerkinConcreteVectorField_mode_residual_zero
      basis hL ρ₀ ν γ ε κ c Vprime hρ₀ hVprime
      t (trajectory.d t) (trajectory.dVelocity t) k

/-- A local solution of the concrete phase ODE admits an auxiliary global
regular trajectory agreeing with it on the interior of the Picard interval.
The auxiliary trajectory need not solve the ODE outside that interval. -/
theorem edp079GalerkinConcrete_local_solution_regular_extension
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n) (hL : 0 < L)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (hVprime : Continuous Vprime)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo a b)
    (Xinit : EDP079GalerkinPhase n) (X : ℝ → EDP079GalerkinPhase n)
    (hX : EDP079GalerkinLocalCauchyProblem
      (edp079GalerkinConcreteVectorField basis hL ρ₀ ν γ ε κ c Vprime)
      a b t₀ Xinit X) :
    ∃ trajectory : EDP079GalerkinTrajectory n,
      Continuous trajectory.dAcceleration ∧
      ∀ t ∈ Set.Ioo a b,
        trajectory.d t = (X t).1 ∧
        trajectory.dVelocity t = (X t).2 ∧
        trajectory.dAcceleration t =
          (edp079GalerkinConcreteVectorField
            basis hL ρ₀ ν γ ε κ c Vprime t (X t)).2 := by
  have hab : a ≤ b := le_trans ht₀.1.le ht₀.2.le
  let project : ℝ → ℝ := fun t => Set.projIcc a b hab t
  let Xext : ℝ → EDP079GalerkinPhase n := fun t => X (project t)
  let acc : ℝ → EDP079GalerkinCoefficients n := fun t =>
    (edp079GalerkinConcreteVectorField
      basis hL ρ₀ ν γ ε κ c Vprime 0 (Xext t)).2
  have hXcont : ContinuousOn X (Set.Icc a b) := by
    intro t ht
    exact (hX.2 t ht).continuousWithinAt
  have hXext : Continuous Xext := hXcont.domRestrict.comp continuous_projIcc
  have hacc : Continuous acc := by
    dsimp [acc]
    exact continuous_snd.comp
      ((edp079GalerkinConcreteVectorField_continuous
        basis hL ρ₀ ν γ ε κ c Vprime hVprime).comp hXext)
  have hproject (t : ℝ) (ht : t ∈ Set.Ioo a b) : project t = t := by
    simp [project, Set.projIcc_of_mem hab (Set.Ioo_subset_Icc_self ht)]
  have hODE (t : ℝ) (ht : t ∈ Set.Ioo a b) :
      HasDerivAt X
        (edp079GalerkinConcreteVectorField basis hL ρ₀ ν γ ε κ c Vprime
          t (X t)) t :=
    (hX.2 t (Set.Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  have hd : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun s => (X s).1) ((X t).2) t := by
    intro t ht
    have h := (ContinuousLinearMap.fst ℝ
      (EDP079GalerkinCoefficients n) (EDP079GalerkinCoefficients n)).hasFDerivAt
      |>.comp_hasDerivAt t (hODE t ht)
    simpa [Function.comp_def, edp079GalerkinConcreteVectorField,
      edp079GalerkinTimeVectorField] using h
  have hv : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun s => (X s).2) (acc t) t := by
    intro t ht
    have h := (ContinuousLinearMap.snd ℝ
      (EDP079GalerkinCoefficients n) (EDP079GalerkinCoefficients n)).hasFDerivAt
      |>.comp_hasDerivAt t (hODE t ht)
    have htime := edp079GalerkinConcreteResidual_time_independent
      basis ρ₀ ν γ ε κ c Vprime t 0 (X t).1 (X t).2
    simpa [Function.comp_def, acc, Xext, hproject t ht,
      edp079GalerkinConcreteVectorField, edp079GalerkinTimeVectorField, htime] using h
  obtain ⟨trajectory, hAcceleration, hAgreement⟩ :=
    edp079GalerkinTrajectory_extend_of_continuous_acceleration
      (fun t => (X t).1) (fun t => (X t).2) acc ht₀ hacc hd hv
  refine ⟨trajectory, ?_, ?_⟩
  · have heq : trajectory.dAcceleration = acc := funext hAcceleration
    rw [heq]
    exact hacc
  · intro t ht
    obtain ⟨hD, hV⟩ := hAgreement t ht
    refine ⟨hD, hV, ?_⟩
    rw [hAcceleration]
    have htime := edp079GalerkinConcreteResidual_time_independent
      basis ρ₀ ν γ ε κ c Vprime t 0 (X t).1 (X t).2
    simp [acc, Xext, hproject t ht, edp079GalerkinConcreteVectorField,
      edp079GalerkinTimeVectorField, htime]

/-- At a fixed Galerkin dimension, independence of the modes makes the
physical mass quadratic form coercive in the coefficient norm. The constant
depends on the family and is not asserted uniform in the dimension. -/
theorem edp079GalerkinMassQuadraticForm_coercive
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n) (hL : 0 < L) :
    ∃ m : ℝ, 0 < m ∧ ∀ d : EDP079GalerkinCoefficients n,
      m * ‖d‖ ^ 2 ≤ edp079GalerkinMassQuadraticForm basis.toGalerkinFamily d := by
  let Q : EDP079GalerkinCoefficients n → ℝ :=
    edp079GalerkinMassQuadraticForm basis.toGalerkinFamily
  let F : EDP079GalerkinCoefficients n → ℝ :=
    fun d => Q d + (1 - ‖d‖) ^ 2
  let S : Set (EDP079GalerkinCoefficients n) :=
    Metric.sphere 0 1 ∪ {0}
  have hQ : Continuous Q := by
    change Continuous (fun d : EDP079GalerkinCoefficients n =>
      ∑ i : Fin n, ∑ j : Fin n,
        d i * edp079GalerkinMassMatrix basis.toGalerkinFamily i j * d j)
    fun_prop
  have hF : Continuous F := by
    dsimp [F]
    fun_prop
  have hS : IsCompact S :=
    (isCompact_sphere (0 : EDP079GalerkinCoefficients n) 1).union isCompact_singleton
  have hSnonempty : S.Nonempty := ⟨0, Or.inr (by simp)⟩
  obtain ⟨z, hz, hzmin⟩ := hS.exists_isMinOn hSnonempty hF.continuousOn
  have hFpos : 0 < F z := by
    rcases hz with hz | hz
    · have hnorm : ‖z‖ = 1 := by
        simpa [Metric.mem_sphere, dist_zero_right] using hz
      have hz0 : z ≠ 0 := by
        intro heq
        simp [heq] at hnorm
      have hpos := edp079GalerkinMassQuadraticForm_pos basis z hL hz0
      simpa [F, Q, hnorm] using hpos
    · have hz0 : z = 0 := by simpa using hz
      subst z
      simp [F, Q, edp079GalerkinMassQuadraticForm]
  refine ⟨F z, hFpos, ?_⟩
  intro d
  by_cases hd : d = 0
  · subst d
    simp [edp079GalerkinMassQuadraticForm]
  · have hnormpos : 0 < ‖d‖ := norm_pos_iff.mpr hd
    let e : EDP079GalerkinCoefficients n := ‖d‖⁻¹ • d
    have henorm : ‖e‖ = 1 := by
      simp [e, norm_smul, ne_of_gt hnormpos]
    have heS : e ∈ S := Or.inl (by
      simpa [Metric.mem_sphere, dist_zero_right] using henorm)
    have hmin : F z ≤ Q e := by
      have := hzmin heS
      simpa [F, henorm] using this
    have hhom : Q e = ‖d‖⁻¹ ^ 2 * Q d := by
      dsimp [Q, e, edp079GalerkinMassQuadraticForm]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [hhom] at hmin
    have hsquare : 0 < ‖d‖ ^ 2 := sq_pos_of_pos hnormpos
    have hscaled := mul_le_mul_of_nonneg_right hmin hsquare.le
    have hcancel : (‖d‖⁻¹ ^ 2 * Q d) * ‖d‖ ^ 2 = Q d := by
      field_simp
    rw [hcancel] at hscaled
    exact hscaled

/-- A clamped Galerkin displacement has its squared spatial `L²` norm
controlled by the `L²` curvature bound. -/
theorem edp079GalerkinApproximation_L2_from_curvature_L2
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (d : EDP079GalerkinCoefficients n) (B : ℝ) (hL : 0 ≤ L)
    (hcurvature :
      (∫ x : ℝ in 0..L,
        (edp079GalerkinApproximationXX basis.toGalerkinFamily d x) ^ 2) ≤ B) :
    (∫ x : ℝ in 0..L,
      (edp079GalerkinApproximation basis.toGalerkinFamily d x) ^ 2) ≤
      L * (Real.sqrt (L * B) * L) ^ 2 := by
  let u := edp079GalerkinApproximation basis.toGalerkinFamily d
  let ux := edp079GalerkinApproximationX basis.toGalerkinFamily d
  let uxx := edp079GalerkinApproximationXX basis.toGalerkinFamily d
  have hu : ContinuousOn u (Set.Icc 0 L) := by
    simpa [u, Set.uIcc_of_le hL] using
      edp079GalerkinApproximation_continuousOn basis d
  have hux : ContinuousOn ux (Set.Icc 0 L) := by
    simpa [ux, Set.uIcc_of_le hL] using
      edp079GalerkinApproximationX_continuousOn basis d
  have huxx : ContinuousOn uxx (Set.Icc 0 L) := by
    simpa [uxx, Set.uIcc_of_le hL] using
      edp079GalerkinApproximationXX_continuousOn basis d
  have hderiv : ∀ x, HasDerivAt u (ux x) x := by
    intro x
    change HasDerivAt
      (fun y : ℝ => ∑ j : Fin n, d j * (basis.mode j).phi y)
      (∑ j : Fin n, d j * (basis.mode j).phix x) x
    simpa using HasDerivAt.fun_sum
      (u := Finset.univ)
      (A := fun j y => d j * (basis.mode j).phi y)
      (A' := fun j => d j * (basis.mode j).phix x)
      (fun j _ => (basis.mode j).hasDerivAt_phi x |>.const_mul (d j))
  have huxBound : ∀ x ∈ Set.Icc 0 L, |ux x| ≤ Real.sqrt (L * B) := by
    intro x hx
    exact edp079_clamped_poincare_pointwise_L2 ux uxx B hL hux huxx
      (fun x _ => edp079GalerkinApproximationX_hasDerivAt
        basis.toGalerkinFamily d x)
      hcurvature
      (edp079GalerkinApproximationX_zero_left basis.toGalerkinFamily d) x hx
  have huBound : ∀ x ∈ Set.Icc 0 L, |u x| ≤ Real.sqrt (L * B) * L := by
    intro x hx
    have h := edp079_clamped_poincare_pointwise u ux (Real.sqrt (L * B))
      hu hux (fun x _ => hderiv x) huxBound
      (edp079GalerkinApproximation_zero_left basis.toGalerkinFamily d) x hx
    exact h.trans (mul_le_mul_of_nonneg_left hx.2 (Real.sqrt_nonneg _))
  have huInt : IntervalIntegrable (fun x => (u x) ^ 2)
      MeasureTheory.volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    change ContinuousOn (u ^ 2) (Set.uIcc 0 L)
    simpa [Set.uIcc_of_le hL] using hu.pow 2
  have hpoint : ∀ x ∈ Set.Icc 0 L,
      (u x) ^ 2 ≤ (Real.sqrt (L * B) * L) ^ 2 := by
    intro x hx
    simpa only [sq_abs] using
      pow_le_pow_left₀ (abs_nonneg (u x)) (huBound x hx) 2
  have h := intervalIntegral.integral_mono_on hL huInt
    (intervalIntegrable_const : IntervalIntegrable
      (fun _ : ℝ => (Real.sqrt (L * B) * L) ^ 2)
      MeasureTheory.volume 0 L) hpoint
  simpa [u, intervalIntegral.integral_const, mul_comm] using h

/-- At fixed dimension, a physical energy bound controls both modal phase
components without assuming an orthonormal mass matrix. -/
theorem edp079Galerkin_energy_controls_phase_coefficients
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (hL : 0 < L) :
    ∃ m : ℝ, 0 < m ∧
      ∀ (ρ₀ ε c E : ℝ) (P : ℝ → ℝ)
        (d v : EDP079GalerkinCoefficients n),
        0 < ρ₀ → 0 < ε → 0 ≤ c →
        ContinuousOn (fun x => P (edp079GalerkinDisplacementField basis d x))
          (Set.uIcc 0 L) →
        (∀ x ∈ Set.Icc 0 L,
          0 ≤ P (edp079GalerkinDisplacementField basis d x)) →
        edp079GalerkinDiscreteEnergy basis ρ₀ ε c P d v ≤ E →
        m * ‖v‖ ^ 2 ≤ 2 * E / ρ₀ ∧
        m * ‖d‖ ^ 2 ≤ L ^ 4 * (2 * E / ε) := by
  obtain ⟨m, hm, hmass⟩ := edp079GalerkinMassQuadraticForm_coercive basis hL
  refine ⟨m, hm, ?_⟩
  intro ρ₀ ε c E P d v hρ₀ hε hc hPcont hP hE
  let u := edp079GalerkinDisplacementField basis d
  let w := edp079GalerkinVelocityField basis v
  let ux := edp079GalerkinDisplacementFieldX basis d
  let uxx := edp079GalerkinDisplacementFieldXX basis d
  have hwcont : ContinuousOn w (Set.Icc 0 L) := by
    simpa [w, Set.uIcc_of_le hL.le] using
      edp079GalerkinVelocityField_continuousOn basis v
  have huxcont : ContinuousOn ux (Set.Icc 0 L) := by
    simpa [ux, Set.uIcc_of_le hL.le] using
      edp079GalerkinDisplacementFieldX_continuousOn basis d
  have huxxcont : ContinuousOn uxx (Set.Icc 0 L) := by
    simpa [uxx, Set.uIcc_of_le hL.le] using
      edp079GalerkinDisplacementFieldXX_continuousOn basis d
  have hpcont : ContinuousOn (fun x => P (u x)) (Set.Icc 0 L) := by
    simpa [u, Set.uIcc_of_le hL.le] using hPcont
  have hcoercive := edp079EnergyIntegralPath_coercive_of_nonnegative_terms
    hL.le ρ₀ ε c P (fun _ => u) (fun _ => w) (fun _ => ux) (fun _ => uxx)
    0 hρ₀.le hε.le hc hwcont huxcont huxxcont hpcont hP
  have hbase :
      (ρ₀ / 2) * (∫ x : ℝ in 0..L, (w x) ^ 2) +
        (ε / 2) * (∫ x : ℝ in 0..L, (uxx x) ^ 2) ≤ E := by
    apply hcoercive.trans
    simpa [edp079GalerkinDiscreteEnergy, edp079ContinuousTotalEnergy,
      edp079ContinuousTotalEnergyDensity, edp079ContinuousIndurationDensity,
      edp079EnergyDensityPath, u, w, ux, uxx] using hE
  have hw_nonneg : 0 ≤ ∫ x : ℝ in 0..L, (w x) ^ 2 :=
    intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)
  have huxx_nonneg : 0 ≤ ∫ x : ℝ in 0..L, (uxx x) ^ 2 :=
    intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)
  have hb :
      (∫ x : ℝ in 0..L, (w x) ^ 2) ≤ 2 * E / ρ₀ ∧
      (∫ x : ℝ in 0..L, (uxx x) ^ 2) ≤ 2 * E / ε := by
    constructor
    · rw [le_div_iff₀ hρ₀]
      have : 0 ≤ (ε / 2) * (∫ x : ℝ in 0..L, (uxx x) ^ 2) := by positivity
      nlinarith
    · rw [le_div_iff₀ hε]
      have : 0 ≤ (ρ₀ / 2) * (∫ x : ℝ in 0..L, (w x) ^ 2) := by positivity
      nlinarith
  have hv : edp079GalerkinMassQuadraticForm basis.toGalerkinFamily v ≤
      2 * E / ρ₀ := by
    rw [← edp079GalerkinApproximation_integral_sq_eq_massQuadraticForm]
    simpa [w, edp079GalerkinVelocityField] using hb.1
  have hd' : edp079GalerkinMassQuadraticForm basis.toGalerkinFamily d ≤
      L * (Real.sqrt (L * (2 * E / ε)) * L) ^ 2 := by
    rw [← edp079GalerkinApproximation_integral_sq_eq_massQuadraticForm]
    apply edp079GalerkinApproximation_L2_from_curvature_L2 basis d
      (2 * E / ε) hL.le
    simpa [uxx, edp079GalerkinDisplacementFieldXX] using hb.2
  have hB : 0 ≤ 2 * E / ε := huxx_nonneg.trans hb.2
  have hsqrt :
      L * (Real.sqrt (L * (2 * E / ε)) * L) ^ 2 =
        L ^ 4 * (2 * E / ε) := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hL.le hB)]
    ring
  have hd := hd'.trans_eq hsqrt
  exact ⟨(hmass v).trans hv, (hmass d).trans hd⟩

/-- A continuously differentiable resolved phase field supplies the
Picard–Lindelöf parameters locally around any initial phase. The regularity
of this particular field is an explicit premise, not a consequence of mere
continuity of `Vprime`. -/
theorem edp079GalerkinConcrete_picard_of_contDiffAt
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (hL : 0 < L)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (X0 : EDP079GalerkinState n)
    (hfield : ContDiffAt ℝ 1
      (fun state => edp079GalerkinConcreteVectorField
        basis hL ρ₀ ν γ ε κ c Vprime 0 state) X0) :
    ∃ (δ : ℝ) (hδ : 0 < δ) (a r Lip K : NNReal), 0 < r ∧
      ∀ t0 : ℝ,
        IsPicardLindelof
          (edp079GalerkinConcreteVectorField
            basis hL ρ₀ ν γ ε κ c Vprime)
          (tmin := t0 - δ) (tmax := t0 + δ)
          ⟨t0, by simp [le_of_lt hδ]⟩ X0 a r Lip K := by
  obtain ⟨δ, hδ, a, r, Lip, K, hr, hPL⟩ :=
    IsPicardLindelof.of_contDiffAt_one hfield
  refine ⟨δ, hδ, a, r, Lip, K, hr, ?_⟩
  intro t0
  change IsPicardLindelof
    (fun _ state => edp079GalerkinConcreteVectorField
      basis hL ρ₀ ν γ ε κ c Vprime 0 state)
    (tmin := t0 - δ) (tmax := t0 + δ)
    ⟨t0, by simp [le_of_lt hδ]⟩ X0 a r Lip K
  exact hPL t0

/-- `C¹` regularity of the potential force supplies Picard parameters for
the concrete field at any initial phase. -/
theorem edp079GalerkinConcrete_picard_of_contDiff_potential
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n) (hL : 0 < L)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (hVprime : ContDiff ℝ 1 Vprime) (X0 : EDP079GalerkinState n) :
    ∃ (δ : ℝ) (hδ : 0 < δ) (a r Lip K : NNReal), 0 < r ∧
      ∀ t0 : ℝ,
        IsPicardLindelof
          (edp079GalerkinConcreteVectorField
            basis hL ρ₀ ν γ ε κ c Vprime)
          (tmin := t0 - δ) (tmax := t0 + δ)
          ⟨t0, by simp [le_of_lt hδ]⟩ X0 a r Lip K :=
  edp079GalerkinConcrete_picard_of_contDiffAt
    basis hL ρ₀ ν γ ε κ c Vprime X0
    (edp079GalerkinConcreteVectorField_contDiff
      basis hL ρ₀ ν γ ε κ c Vprime hVprime).contDiffAt

/-- The physical total energy, including the nonquadratic terms, is a general
real-valued observable of the same phase state as the spectral generator. -/
noncomputable def edp079GalerkinPhaseEnergy
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (ρ₀ ε c : ℝ) (P : ℝ → ℝ)
    (state : EDP079GalerkinState n) : ℝ :=
  edp079GalerkinDiscreteEnergy basis ρ₀ ε c P state.1 state.2

/-- The full physical Galerkin energy is `C¹` in phase space when its
potential derivative is continuous. No sign hypothesis is needed here. -/
theorem edp079GalerkinPhaseEnergy_contDiff
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n) (hL : 0 < L)
    (ρ₀ ε c : ℝ) (P Vprime : ℝ → ℝ)
    (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVprime : Continuous Vprime) :
    ContDiff ℝ 1 (edp079GalerkinPhaseEnergy basis ρ₀ ε c P) := by
  have hPdiff : ContDiff ℝ 1 P := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun y => (hP y).differentiableAt, ?_⟩
    have hder : deriv P = fun y => -Vprime y := by
      funext y
      exact (hP y).deriv
    rw [hder]
    exact hVprime.neg
  let φ : Fin n → ℝ → ℝ := fun j x =>
    (basis.mode j).phi (Set.projIcc 0 L hL.le x)
  let φx : Fin n → ℝ → ℝ := fun j x =>
    (basis.mode j).phix (Set.projIcc 0 L hL.le x)
  let φxx : Fin n → ℝ → ℝ := fun j x =>
    (basis.mode j).phixx (Set.projIcc 0 L hL.le x)
  have hφ : ∀ j, Continuous (φ j) := by
    intro j
    exact edp079_continuous_clamped_extension hL.le
      (by simpa [Set.uIcc_of_le hL.le] using (basis.mode j).phi_continuousOn)
  have hφx : ∀ j, Continuous (φx j) := by
    intro j
    exact edp079_continuous_clamped_extension hL.le
      (by simpa [Set.uIcc_of_le hL.le] using (basis.mode j).phix_continuousOn)
  have hφxx : ∀ j, Continuous (φxx j) := by
    intro j
    exact edp079_continuous_clamped_extension hL.le
      (by simpa [Set.uIcc_of_le hL.le] using (basis.mode j).phixx_continuousOn)
  let eval (modes : Fin n → ℝ → ℝ)
      (select : EDP079GalerkinState n →L[ℝ] EDP079GalerkinCoefficients n)
      (x : ℝ) : EDP079GalerkinState n →L[ℝ] ℝ :=
    ∑ j : Fin n, modes j x • ((ContinuousLinearMap.proj j).comp select)
  have heval (modes : Fin n → ℝ → ℝ) (hmodes : ∀ j, Continuous (modes j))
      (select : EDP079GalerkinState n →L[ℝ] EDP079GalerkinCoefficients n) :
      Continuous (eval modes select) := by
    dsimp [eval]
    apply continuous_finsetSum
    intro j hj
    exact (hmodes j).smul continuous_const
  let fst := ContinuousLinearMap.fst ℝ (EDP079GalerkinCoefficients n)
    (EDP079GalerkinCoefficients n)
  let snd := ContinuousLinearMap.snd ℝ (EDP079GalerkinCoefficients n)
    (EDP079GalerkinCoefficients n)
  let A (x : ℝ) := (eval φ fst x).prod ((eval φ snd x).prod
    ((eval φx fst x).prod (eval φxx fst x)))
  have hprod {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      [NormedAddCommGroup G] [NormedSpace ℝ G]
      {f : ℝ → EDP079GalerkinState n →L[ℝ] F}
      {g : ℝ → EDP079GalerkinState n →L[ℝ] G}
      (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun x => (f x).prod (g x)) :=
    (ContinuousLinearMap.prodL ℝ).continuous.comp (hf.prodMk hg)
  have hA : Continuous A :=
    hprod (heval φ hφ fst) (hprod (heval φ hφ snd)
      (hprod (heval φx hφx fst) (heval φxx hφxx fst)))
  let Ψ (z : ℝ × ℝ × ℝ × ℝ) : ℝ :=
    (ρ₀ / 2) * z.2.1 ^ 2 + (ε / 2) * z.2.2.2 ^ 2 +
      (c / 2) * z.2.2.1 ^ 2 * z.2.2.2 ^ 2 + P z.1
  have hΨ : ContDiff ℝ 1 Ψ := by
    dsimp [Ψ]
    fun_prop
  have h := edp079_contDiff_integral_of_modal_evaluations L A
    (fun _ => (0 : ℝ × ℝ × ℝ × ℝ)) (fun _ => 1) Ψ
    hA continuous_const continuous_const hΨ
  have heq : edp079GalerkinPhaseEnergy basis ρ₀ ε c P =
      (fun state => ∫ x in Set.Icc (0 : ℝ) L,
        (1 : ℝ) * Ψ (A x state + 0)) := by
    funext state
    unfold edp079GalerkinPhaseEnergy edp079GalerkinDiscreteEnergy
      edp079ContinuousTotalEnergy
    rw [intervalIntegral.integral_of_le hL.le,
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Icc
    intro x hx
    simp [Ψ, A, eval, fst, snd, φ, φx, φxx, Set.projIcc_of_mem hL.le hx,
      edp079ContinuousTotalEnergyDensity, edp079ContinuousIndurationDensity,
      edp079GalerkinDisplacementField, edp079GalerkinVelocityField,
      edp079GalerkinDisplacementFieldX, edp079GalerkinDisplacementFieldXX,
      edp079GalerkinApproximation, edp079GalerkinApproximationX,
      edp079GalerkinApproximationXX]
    simp only [mul_comm]
  rw [heq]
  exact h

/-- The physical energy expressed as a function of all displacement and
velocity spectral coordinates, without asserting quadraticity. -/
noncomputable def edp079GalerkinEnergyCoordinateObservable
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (ρ₀ ε c : ℝ) (P : ℝ → ℝ) (z : (Fin n × Bool) → ℝ) : ℝ :=
  edp079GalerkinPhaseEnergy basis ρ₀ ε c P
    (fun k => z (k, false), fun k => z (k, true))

theorem edp079GalerkinEnergyCoordinateObservable_contDiff
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n) (hL : 0 < L)
    (ρ₀ ε c : ℝ) (P Vprime : ℝ → ℝ)
    (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVprime : Continuous Vprime) :
    ContDiff ℝ 1 (edp079GalerkinEnergyCoordinateObservable basis ρ₀ ε c P) := by
  have hdecode : ContDiff ℝ 1
      (fun z : (Fin n × Bool) → ℝ =>
        (fun k : Fin n => z (k, false), fun k : Fin n => z (k, true))) := by
    fun_prop
  exact (edp079GalerkinPhaseEnergy_contDiff
    basis hL ρ₀ ε c P Vprime hP hVprime).comp hdecode

theorem edp079GalerkinEnergyCoordinateObservable_eq_phaseEnergy
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (ρ₀ ε c : ℝ) (P : ℝ → ℝ) (state : EDP079GalerkinState n) :
    (EDP079.SpectralBridge.galerkinFullPhaseSystem n).spectralCoordinateObservable
        (edp079GalerkinEnergyCoordinateObservable basis ρ₀ ε c P) state =
      edp079GalerkinPhaseEnergy basis ρ₀ ε c P state := by
  simp [SpectralEvolutionSystem.spectralCoordinateObservable,
    edp079GalerkinEnergyCoordinateObservable, SpectralEvolutionSystem.coeff]

/-- Every interior point of a local resolved ODE solution satisfies the
modal spectral trajectory equation for the complete phase generator. -/
theorem edp079GalerkinConcrete_local_spectral_rate
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n) (hL : 0 < L)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (hVprime : Continuous Vprime)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo a b)
    (Xinit : EDP079GalerkinPhase n) (X : ℝ → EDP079GalerkinPhase n)
    (hX : EDP079GalerkinLocalCauchyProblem
      (edp079GalerkinConcreteVectorField basis hL ρ₀ ν γ ε κ c Vprime)
      a b t₀ Xinit X) :
    ∀ t ∈ Set.Ioo a b, ∀ mode : Fin n × Bool,
      HasDerivAt
        (fun s => (EDP079.SpectralBridge.galerkinFullPhaseSystem n).coeff (X s) mode)
        ((EDP079.SpectralBridge.galerkinFullPhaseResolvedGenerator
          basis hL ρ₀ ν γ ε κ c Vprime).rate (X t) mode) t := by
  obtain ⟨trajectory, _, hagree⟩ :=
    edp079GalerkinConcrete_local_solution_regular_extension
      basis hL ρ₀ ν γ ε κ c Vprime hVprime ht₀ Xinit X hX
  intro t ht mode
  obtain ⟨hD, hV, hA⟩ := hagree t ht
  have hDnear : (fun s => (X s).1) =ᶠ[𝓝 t] trajectory.d := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (hagree s hs).1.symm
  have hVnear : (fun s => (X s).2) =ᶠ[𝓝 t] trajectory.dVelocity := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (hagree s hs).2.1.symm
  rcases mode with ⟨k, tag⟩
  cases tag
  · change HasDerivAt (fun s => (X s).1 k) ((X t).2 k) t
    rw [← hV]
    apply (trajectory.hasDerivAt_d t k).congr_of_eventuallyEq
    exact hDnear.mono (fun s hs => congrFun hs k)
  · change HasDerivAt (fun s => (X s).2 k)
      ((edp079GalerkinConcreteVectorField
        basis hL ρ₀ ν γ ε κ c Vprime 0 (X t)).2 k) t
    have htime := edp079GalerkinConcreteResidual_time_independent
      basis ρ₀ ν γ ε κ c Vprime t 0 (X t).1 (X t).2
    have hA0 : trajectory.dAcceleration t =
        (edp079GalerkinConcreteVectorField
          basis hL ρ₀ ν γ ε κ c Vprime 0 (X t)).2 := by
      simpa [edp079GalerkinConcreteVectorField, edp079GalerkinTimeVectorField,
        htime] using hA
    rw [← hA0]
    apply (trajectory.hasDerivAt_dVelocity t k).congr_of_eventuallyEq
    exact hVnear.mono (fun s hs => congrFun hs k)

/-- The universal quadratic spectral transport law holds along a local
concrete Galerkin solution at every interior time. -/
theorem edp079GalerkinConcrete_local_spectral_transport
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n) (hL : 0 < L)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (hVprime : Continuous Vprime)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo a b)
    (Xinit : EDP079GalerkinPhase n) (X : ℝ → EDP079GalerkinPhase n)
    (hX : EDP079GalerkinLocalCauchyProblem
      (edp079GalerkinConcreteVectorField basis hL ρ₀ ν γ ε κ c Vprime)
      a b t₀ Xinit X)
    (ψ : ℝ → ℝ) :
    ∀ t ∈ Set.Ioo a b,
      HasDerivAt
        (fun s => (EDP079.SpectralBridge.galerkinFullPhaseSystem n).spectralQWeighted
          ψ (X s))
        (SpectralEvolutionSystem.spectralFlux
          (EDP079.SpectralBridge.galerkinFullPhaseResolvedGenerator
            basis hL ρ₀ ν γ ε κ c Vprime) ψ (X t)) t := by
  intro t ht
  exact SpectralEvolutionSystem.universal_spectral_observable_transport_at
    (EDP079.SpectralBridge.galerkinFullPhaseResolvedGenerator
      basis hL ρ₀ ν γ ε κ c Vprime) ψ t
    (edp079GalerkinConcrete_local_spectral_rate
      basis hL ρ₀ ν γ ε κ c Vprime hVprime ht₀ Xinit X hX t ht)

/-- The exact physical energy balance holds in the interior of a local
solution of the resolved Galerkin ODE. No global ODE solution is assumed. -/
theorem edp079GalerkinConcrete_local_energy_balance
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n) (hL : 0 < L)
    (ρ₀ ν γ ε κ c : ℝ) (P Vprime : ℝ → ℝ)
    (hρ₀ : ρ₀ ≠ 0)
    (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hVprime : Continuous Vprime)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo a b)
    (Xinit : EDP079GalerkinPhase n) (X : ℝ → EDP079GalerkinPhase n)
    (hX : EDP079GalerkinLocalCauchyProblem
      (edp079GalerkinConcreteVectorField basis hL ρ₀ ν γ ε κ c Vprime)
      a b t₀ Xinit X) :
    ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun s => edp079GalerkinPhaseEnergy basis ρ₀ ε c P (X s))
        (-(ν * (∫ x : ℝ in 0..L,
              (edp079GalerkinApproximationX basis.toGalerkinFamily (X t).2 x) ^ 2) +
            (γ * (∫ x : ℝ in 0..L,
              (edp079GalerkinApproximation basis.toGalerkinFamily (X t).2 x) ^ 2) +
              κ * (∫ x : ℝ in 0..L,
                edp079GalerkinApproximationX basis.toGalerkinFamily (X t).1 x *
                  edp079GalerkinApproximation basis.toGalerkinFamily (X t).2 x))))
        t := by
  obtain ⟨trajectory, hacc, hagree⟩ :=
    edp079GalerkinConcrete_local_solution_regular_extension
      basis hL ρ₀ ν γ ε κ c Vprime hVprime ht₀ Xinit X hX
  intro t ht
  obtain ⟨hD, hV, hA⟩ := hagree t ht
  have hmode : ∀ k : Fin n,
      edp079GalerkinTrajectoryModeResidual basis.toGalerkinFamily trajectory
        ρ₀ ν γ ε κ c Vprime t k = 0 := by
    apply edp079GalerkinTrajectory_mode_residual_zero_of_resolved
      basis hL ρ₀ ν γ ε κ c Vprime hρ₀ hVprime trajectory t
    rw [hD, hV, hA]
  have hbalance := edp079GalerkinEnergyIntegralPath_hasDerivAt_of_mode_residual_at
    t hL.le basis.toGalerkinFamily trajectory ρ₀ ν γ ε κ c P Vprime
    hP hVprime hmode
    (fun j => ((continuous_apply j).comp hacc).continuousOn)
  have hbalance' :
      HasDerivAt
        (fun s => edp079GalerkinPhaseEnergy basis ρ₀ ε c P
          (trajectory.d s, trajectory.dVelocity s))
        (-(ν * (∫ x : ℝ in 0..L,
              (edp079GalerkinApproximationX basis.toGalerkinFamily (X t).2 x) ^ 2) +
            (γ * (∫ x : ℝ in 0..L,
              (edp079GalerkinApproximation basis.toGalerkinFamily (X t).2 x) ^ 2) +
              κ * (∫ x : ℝ in 0..L,
                edp079GalerkinApproximationX basis.toGalerkinFamily (X t).1 x *
                  edp079GalerkinApproximation basis.toGalerkinFamily (X t).2 x))))
        t := by
    simpa [edp079GalerkinPhaseEnergy, edp079GalerkinDiscreteEnergy,
      edp079ContinuousTotalEnergy, edp079ContinuousTotalEnergyDensity,
      edp079ContinuousIndurationDensity, edp079EnergyDensityPath,
      edp079GalerkinDisplacementField, edp079GalerkinVelocityField,
      edp079GalerkinDisplacementFieldX, edp079GalerkinDisplacementFieldXX,
      edp079GalerkinField, edp079GalerkinFieldT, edp079GalerkinFieldX,
      edp079GalerkinFieldXX, edp079GalerkinFieldXT, hD, hV] using hbalance
  apply hbalance'.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  obtain ⟨hsD, hsV, _⟩ := hagree s hs
  have hp : X s = (trajectory.d s, trajectory.dVelocity s) := by
    rw [hsD, hsV]
  rw [hp]

/-- On any closed forward interval contained in the local existence
interval, the concrete ODE solution satisfies the physical Gronwall bound. -/
theorem edp079GalerkinConcrete_local_energy_groenwall
    {L T : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n) (hL : 0 < L)
    (hT : 0 ≤ T)
    (ρ₀ ν γ ε κ c : ℝ) (P Vprime : ℝ → ℝ)
    (hρ₀ : 0 < ρ₀) (hε : 0 < ε) (hc : 0 ≤ c)
    (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hVprime : Continuous Vprime)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo a b)
    (ha : a < 0) (hb : T < b)
    (Xinit : EDP079GalerkinPhase n) (X : ℝ → EDP079GalerkinPhase n)
    (hX : EDP079GalerkinLocalCauchyProblem
      (edp079GalerkinConcreteVectorField basis hL ρ₀ ν γ ε κ c Vprime)
      a b t₀ Xinit X)
    (hPotentialNonneg : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 L,
      0 ≤ P (edp079GalerkinDisplacementField basis (X t).1 x)) :
    ∀ t ∈ Set.Icc 0 T,
      edp079GalerkinPhaseEnergy basis ρ₀ ε c P (X t) ≤
        edp079GalerkinPhaseEnergy basis ρ₀ ε c P (X 0) *
          Real.exp ((|κ| * L / Real.sqrt (ρ₀ * ε)) * t) := by
  obtain ⟨trajectory, hacc, hagree⟩ :=
    edp079GalerkinConcrete_local_solution_regular_extension
      basis hL ρ₀ ν γ ε κ c Vprime hVprime ht₀ Xinit X hX
  have hsub : Set.Icc 0 T ⊆ Set.Ioo a b := by
    intro t ht
    exact ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb⟩
  have hmode : ∀ t ∈ Set.Icc 0 T, ∀ k : Fin n,
      edp079GalerkinTrajectoryModeResidual basis.toGalerkinFamily trajectory
        ρ₀ ν γ ε κ c Vprime t k = 0 := by
    intro t ht
    obtain ⟨hD, hV, hA⟩ := hagree t (hsub ht)
    apply edp079GalerkinTrajectory_mode_residual_zero_of_resolved
      basis hL ρ₀ ν γ ε κ c Vprime (ne_of_gt hρ₀) hVprime trajectory t
    rw [hD, hV, hA]
  have hpot : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 L,
      0 ≤ P (edp079GalerkinField basis.toGalerkinFamily trajectory t x) := by
    intro t ht x hx
    obtain ⟨hD, _, _⟩ := hagree t (hsub ht)
    simpa [edp079GalerkinField, edp079GalerkinDisplacementField, hD] using
      hPotentialNonneg t ht x hx
  have hGronwall :=
    edp079GalerkinEnergyIntegralPath_groenwall_of_mode_residual_on_interval
      hL.le hT basis.toGalerkinFamily trajectory ρ₀ ν γ ε κ c P Vprime
      hP hVprime hmode hρ₀ hε hc hν hγ
      (fun t j => ((continuous_apply j).comp hacc).continuousOn) hpot
  intro t ht
  obtain ⟨hD, hV, _⟩ := hagree t (hsub ht)
  obtain ⟨hD0, hV0, _⟩ := hagree 0 (hsub ⟨le_rfl, hT⟩)
  have hPair : (trajectory.d t, trajectory.dVelocity t) = X t := by
    rw [hD, hV]
  have hPair0 : (trajectory.d 0, trajectory.dVelocity 0) = X 0 := by
    rw [hD0, hV0]
  have h := hGronwall t ht
  have h' :
      edp079GalerkinPhaseEnergy basis ρ₀ ε c P
          (trajectory.d t, trajectory.dVelocity t) ≤
        edp079GalerkinPhaseEnergy basis ρ₀ ε c P
          (trajectory.d 0, trajectory.dVelocity 0) *
            Real.exp ((|κ| * L / Real.sqrt (ρ₀ * ε)) * t) := by
    simpa [edp079GalerkinPhaseEnergy, edp079GalerkinDiscreteEnergy,
      edp079ContinuousTotalEnergy, edp079ContinuousTotalEnergyDensity,
      edp079ContinuousIndurationDensity, edp079EnergyDensityPath,
      edp079GalerkinDisplacementField, edp079GalerkinVelocityField,
      edp079GalerkinDisplacementFieldX, edp079GalerkinDisplacementFieldXX,
      edp079GalerkinField, edp079GalerkinFieldT, edp079GalerkinFieldX,
      edp079GalerkinFieldXX] using h
  simpa only [hPair, hPair0] using h'

/-- The local ODE solution has uniformly bounded phase coefficients on each
closed forward interval contained in its existence interval. -/
theorem edp079GalerkinConcrete_local_phase_bound
    {L T : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n) (hL : 0 < L)
    (hT : 0 ≤ T)
    (ρ₀ ν γ ε κ c : ℝ) (P Vprime : ℝ → ℝ)
    (hρ₀ : 0 < ρ₀) (hε : 0 < ε) (hc : 0 ≤ c)
    (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hVprime : Continuous Vprime)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo a b)
    (ha : a < 0) (hb : T < b)
    (Xinit : EDP079GalerkinPhase n) (X : ℝ → EDP079GalerkinPhase n)
    (hX : EDP079GalerkinLocalCauchyProblem
      (edp079GalerkinConcreteVectorField basis hL ρ₀ ν γ ε κ c Vprime)
      a b t₀ Xinit X)
    (hPotentialNonneg : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 L,
      0 ≤ P (edp079GalerkinDisplacementField basis (X t).1 x)) :
    ∃ m : ℝ, 0 < m ∧
      ∀ t ∈ Set.Icc 0 T,
        let bound := edp079GalerkinPhaseEnergy basis ρ₀ ε c P (X 0) *
          Real.exp ((|κ| * L / Real.sqrt (ρ₀ * ε)) * T)
        m * ‖(X t).2‖ ^ 2 ≤ 2 * bound / ρ₀ ∧
        m * ‖(X t).1‖ ^ 2 ≤ L ^ 4 * (2 * bound / ε) := by
  obtain ⟨m, hm, hcoeff⟩ :=
    edp079Galerkin_energy_controls_phase_coefficients basis hL
  let energy : ℝ → ℝ := fun t => edp079GalerkinPhaseEnergy basis ρ₀ ε c P (X t)
  let α : ℝ := |κ| * L / Real.sqrt (ρ₀ * ε)
  have hPcontinuous : Continuous P :=
    continuous_iff_continuousAt.mpr (fun x => (hP x).continuousAt)
  have hPcont (t : ℝ) :
      ContinuousOn
        (fun x => P (edp079GalerkinDisplacementField basis (X t).1 x))
        (Set.uIcc 0 L) :=
    hPcontinuous.continuousOn.comp
      (edp079GalerkinDisplacementField_continuousOn basis (X t).1)
      (fun _ _ => Set.mem_univ _)
  have hE0 : 0 ≤ energy 0 := by
    have h := (hcoeff ρ₀ ε c (energy 0) P (X 0).1 (X 0).2
      hρ₀ hε hc (hPcont 0) (hPotentialNonneg 0 ⟨le_rfl, hT⟩)
      (by simp [energy, edp079GalerkinPhaseEnergy])).1
    have hnonneg : 0 ≤ m * ‖(X 0).2‖ ^ 2 := by positivity
    have hE : 0 ≤ 2 * energy 0 / ρ₀ := hnonneg.trans h
    rw [le_div_iff₀ hρ₀] at hE
    linarith
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hG := edp079GalerkinConcrete_local_energy_groenwall
    basis hL hT ρ₀ ν γ ε κ c P Vprime hρ₀ hε hc hν hγ hP hVprime
    ht₀ ha hb Xinit X hX hPotentialNonneg
  have hbound (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      energy t ≤ energy 0 * Real.exp (α * T) := by
    have htbound : energy t ≤ energy 0 * Real.exp (α * t) := hG t ht
    exact htbound.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hα)) hE0)
  refine ⟨m, hm, ?_⟩
  intro t ht
  apply hcoeff ρ₀ ε c (energy 0 * Real.exp (α * T)) P (X t).1 (X t).2
    hρ₀ hε hc (hPcont t) (hPotentialNonneg t ht)
  simpa [energy, edp079GalerkinPhaseEnergy] using hbound t ht

/-- Gronwall on an open local existence interval, obtained by restricting the
ODE to a smaller closed interval around each requested time. -/
theorem edp079GalerkinConcrete_open_energy_groenwall
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n) (hL : 0 < L)
    (ρ₀ ν γ ε κ c : ℝ) (P Vprime : ℝ → ℝ)
    (hρ₀ : 0 < ρ₀) (hε : 0 < ε) (hc : 0 ≤ c)
    (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hVprime : Continuous Vprime)
    (a b : ℝ) (ha : a < 0) (_hb : 0 < b)
    (X : ℝ → EDP079GalerkinPhase n)
    (hODE : ∀ t ∈ Set.Ioo a b, HasDerivAt X
      (edp079GalerkinConcreteVectorField basis hL ρ₀ ν γ ε κ c Vprime t (X t)) t)
    (hPotentialNonneg : ∀ t ∈ Set.Ico 0 b, ∀ x ∈ Set.Icc 0 L,
      0 ≤ P (edp079GalerkinDisplacementField basis (X t).1 x)) :
    ∀ t ∈ Set.Ico 0 b,
      edp079GalerkinPhaseEnergy basis ρ₀ ε c P (X t) ≤
        edp079GalerkinPhaseEnergy basis ρ₀ ε c P (X 0) *
          Real.exp ((|κ| * L / Real.sqrt (ρ₀ * ε)) * t) := by
  intro t ht
  let a' := a / 2
  let b' := (t + b) / 2
  have htb : t < b := ht.2
  have ha' : a < a' := by dsimp [a']; linarith
  have ha'0 : a' < 0 := by dsimp [a']; linarith
  have htb' : t < b' := by dsimp [b']; linarith
  have hb'b : b' < b := by dsimp [b']; linarith
  have hb'0 : 0 < b' := lt_of_le_of_lt ht.1 htb'
  have hX : EDP079GalerkinLocalCauchyProblem
      (edp079GalerkinConcreteVectorField basis hL ρ₀ ν γ ε κ c Vprime)
      a' b' 0 (X 0) X := by
    refine ⟨rfl, ?_⟩
    intro s hs
    exact (hODE s ⟨lt_of_lt_of_le ha' hs.1, lt_of_le_of_lt hs.2 hb'b⟩).hasDerivWithinAt
  have hpot : ∀ s ∈ Set.Icc 0 t, ∀ x ∈ Set.Icc 0 L,
      0 ≤ P (edp079GalerkinDisplacementField basis (X s).1 x) := by
    intro s hs x hx
    exact hPotentialNonneg s ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩ x hx
  exact edp079GalerkinConcrete_local_energy_groenwall
    basis hL ht.1 ρ₀ ν γ ε κ c P Vprime hρ₀ hε hc hν hγ hP hVprime
    ⟨ha'0, hb'0⟩ ha'0 htb' (X 0) X hX hpot t ⟨ht.1, le_rfl⟩

/-- Energy coercivity and Gronwall give one phase bound on the entire
forward part of a finite open existence interval. -/
theorem edp079GalerkinConcrete_open_phase_bound
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n) (hL : 0 < L)
    (ρ₀ ν γ ε κ c : ℝ) (P Vprime : ℝ → ℝ)
    (hρ₀ : 0 < ρ₀) (hε : 0 < ε) (hc : 0 ≤ c)
    (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hVprime : Continuous Vprime)
    (a b : ℝ) (ha : a < 0) (hb : 0 < b)
    (X : ℝ → EDP079GalerkinPhase n)
    (hODE : ∀ t ∈ Set.Ioo a b, HasDerivAt X
      (edp079GalerkinConcreteVectorField basis hL ρ₀ ν γ ε κ c Vprime t (X t)) t)
    (hPotentialNonneg : ∀ t ∈ Set.Ico 0 b, ∀ x ∈ Set.Icc 0 L,
      0 ≤ P (edp079GalerkinDisplacementField basis (X t).1 x)) :
    ∃ R : ℝ, ∀ t ∈ Set.Ico 0 b, ‖X t‖ ≤ R := by
  obtain ⟨m, hm, hcoeff⟩ :=
    edp079Galerkin_energy_controls_phase_coefficients basis hL
  let energy : ℝ → ℝ := fun t => edp079GalerkinPhaseEnergy basis ρ₀ ε c P (X t)
  let α : ℝ := |κ| * L / Real.sqrt (ρ₀ * ε)
  let B : ℝ := energy 0 * Real.exp (α * b)
  have hPcontinuous : Continuous P :=
    continuous_iff_continuousAt.mpr (fun x => (hP x).continuousAt)
  have hPcont (t : ℝ) :
      ContinuousOn
        (fun x => P (edp079GalerkinDisplacementField basis (X t).1 x))
        (Set.uIcc 0 L) :=
    hPcontinuous.continuousOn.comp
      (edp079GalerkinDisplacementField_continuousOn basis (X t).1)
      (fun _ _ => Set.mem_univ _)
  have hE0 : 0 ≤ energy 0 := by
    have h := (hcoeff ρ₀ ε c (energy 0) P (X 0).1 (X 0).2
      hρ₀ hε hc (hPcont 0) (hPotentialNonneg 0 ⟨le_rfl, hb⟩)
      (by simp [energy, edp079GalerkinPhaseEnergy])).1
    have hnonneg : 0 ≤ m * ‖(X 0).2‖ ^ 2 := by positivity
    have hE : 0 ≤ 2 * energy 0 / ρ₀ := hnonneg.trans h
    rw [le_div_iff₀ hρ₀] at hE
    linarith
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hG := edp079GalerkinConcrete_open_energy_groenwall
    basis hL ρ₀ ν γ ε κ c P Vprime hρ₀ hε hc hν hγ hP hVprime
    a b ha hb X hODE hPotentialNonneg
  refine ⟨2 + (2 * B / ρ₀) / m + (L ^ 4 * (2 * B / ε)) / m, ?_⟩
  intro t ht
  have henergy : energy t ≤ B := by
    apply (hG t ht).trans
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le hα)) hE0
  have hbounds := hcoeff ρ₀ ε c B P (X t).1 (X t).2
    hρ₀ hε hc (hPcont t) (hPotentialNonneg t ht)
    (by simpa [energy, edp079GalerkinPhaseEnergy] using henergy)
  have hv : ‖(X t).2‖ ^ 2 ≤ (2 * B / ρ₀) / m :=
    (le_div_iff₀ hm).2 (by simpa [mul_comm] using hbounds.1)
  have hd : ‖(X t).1‖ ^ 2 ≤ (L ^ 4 * (2 * B / ε)) / m :=
    (le_div_iff₀ hm).2 (by simpa [mul_comm] using hbounds.2)
  have hv' : ‖(X t).2‖ ≤ 1 + (2 * B / ρ₀) / m := by
    nlinarith [sq_nonneg (‖(X t).2‖ - 1)]
  have hd' : ‖(X t).1‖ ≤ 1 + (L ^ 4 * (2 * B / ε)) / m := by
    nlinarith [sq_nonneg (‖(X t).1‖ - 1)]
  have hv0 : 0 ≤ (2 * B / ρ₀) / m := (sq_nonneg _).trans hv
  have hd0 : 0 ≤ (L ^ 4 * (2 * B / ε)) / m := (sq_nonneg _).trans hd
  rw [Prod.norm_def]
  apply max_le
  · linarith
  · linarith

/-- Under the coercive energy hypotheses, a local solution on a finite
forward open interval has a phase limit at its right endpoint. -/
theorem edp079GalerkinConcrete_open_energy_right_limit
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n) (hL : 0 < L)
    (ρ₀ ν γ ε κ c : ℝ) (P Vprime : ℝ → ℝ)
    (hρ₀ : 0 < ρ₀) (hε : 0 < ε) (hc : 0 ≤ c)
    (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hVprime : Continuous Vprime)
    (a b : ℝ) (ha : a < 0) (hb : 0 < b)
    (X : ℝ → EDP079GalerkinPhase n)
    (hODE : ∀ t ∈ Set.Ioo a b, HasDerivAt X
      (edp079GalerkinConcreteVectorField basis hL ρ₀ ν γ ε κ c Vprime t (X t)) t)
    (hPotentialNonneg : ∀ t ∈ Set.Ico 0 b, ∀ x ∈ Set.Icc 0 L,
      0 ≤ P (edp079GalerkinDisplacementField basis (X t).1 x)) :
    ∃ limit, Tendsto X (𝓝[Set.Ioo 0 b] b) (𝓝 limit) := by
  obtain ⟨R, hR⟩ := edp079GalerkinConcrete_open_phase_bound
    basis hL ρ₀ ν γ ε κ c P Vprime hρ₀ hε hc hν hγ hP hVprime
    a b ha hb X hODE hPotentialNonneg
  apply edp079GalerkinConcrete_bounded_trajectory_has_right_limit
    basis hL ρ₀ ν γ ε κ c Vprime hVprime X 0 b R
  · intro t ht
    exact hODE t ⟨lt_trans ha ht.1, ht.2⟩
  · intro t ht
    exact hR t ⟨ht.1.le, ht.2⟩

/-- A finite open Galerkin solution extends strictly beyond its right
endpoint under the coercive energy hypotheses. Positivity of the potential
is required only on the original forward space-time trajectory. -/
theorem edp079GalerkinConcrete_extend_right_of_energy
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n) (hL : 0 < L)
    (ρ₀ ν γ ε κ c : ℝ) (P Vprime : ℝ → ℝ)
    (hρ₀ : 0 < ρ₀) (hε : 0 < ε) (hc : 0 ≤ c)
    (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hVprime : ContDiff ℝ 1 Vprime)
    (a b : ℝ) (ha : a < 0) (hb : 0 < b)
    (X : ℝ → EDP079GalerkinPhase n)
    (hODE : ∀ t ∈ Set.Ioo a b, HasDerivAt X
      (edp079GalerkinConcreteVectorField basis hL ρ₀ ν γ ε κ c Vprime t (X t)) t)
    (hPotentialNonneg : ∀ t ∈ Set.Ico 0 b, ∀ x ∈ Set.Icc 0 L,
      0 ≤ P (edp079GalerkinDisplacementField basis (X t).1 x)) :
    ∃ δ > 0, ∃ Z : ℝ → EDP079GalerkinPhase n,
      Set.EqOn Z X (Set.Ioo a b) ∧
      ∀ t ∈ Set.Ioo a (b + δ), HasDerivAt Z
        (edp079GalerkinConcreteVectorField basis hL ρ₀ ν γ ε κ c Vprime t (Z t)) t := by
  obtain ⟨limit, hlimit⟩ := edp079GalerkinConcrete_open_energy_right_limit
    basis hL ρ₀ ν γ ε κ c P Vprime hρ₀ hε hc hν hγ hP hVprime.continuous
    a b ha hb X hODE hPotentialNonneg
  have hab : a < b := lt_trans ha hb
  have hlimit' : Tendsto X (𝓝[Set.Ioo a b] b) (𝓝 limit) := by
    rw [nhdsWithin_Ioo_eq_nhdsLT hb] at hlimit
    rw [nhdsWithin_Ioo_eq_nhdsLT hab]
    exact hlimit
  exact edp079_extend_ode_right_of_limit
    (fun state => edp079GalerkinConcreteVectorField
      basis hL ρ₀ ν γ ε κ c Vprime 0 state)
    (edp079GalerkinConcreteVectorField_contDiff
      basis hL ρ₀ ν γ ε κ c Vprime hVprime)
    X a b hab hODE limit hlimit'

/-- For a globally nonnegative potential, the concrete finite-dimensional
Galerkin system has a forward global solution satisfying the physical
Gronwall bound. The solution is also defined on some interval to the left
of zero, which makes the equation valid at the initial time. -/
theorem edp079GalerkinConcrete_global_solution_of_energy
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n) (hL : 0 < L)
    (ρ₀ ν γ ε κ c : ℝ) (P Vprime : ℝ → ℝ)
    (hρ₀ : 0 < ρ₀) (hε : 0 < ε) (hc : 0 ≤ c)
    (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hPotentialNonneg : ∀ y, 0 ≤ P y)
    (hVprime : ContDiff ℝ 1 Vprime) (Xinit : EDP079GalerkinPhase n) :
    ∃ a < 0, ∃ X : ℝ → EDP079GalerkinPhase n,
      X 0 = Xinit ∧
      (∀ t ∈ Set.Ioi a, HasDerivAt X
        (edp079GalerkinConcreteVectorField basis hL ρ₀ ν γ ε κ c Vprime t (X t)) t) ∧
      ∀ t ∈ Set.Ici 0,
        edp079GalerkinPhaseEnergy basis ρ₀ ε c P (X t) ≤
          edp079GalerkinPhaseEnergy basis ρ₀ ε c P Xinit *
            Real.exp ((|κ| * L / Real.sqrt (ρ₀ * ε)) * t) := by
  obtain ⟨a, ha, X, hX0, hX⟩ := edp079_ode_global_of_right_extension
    (fun state => edp079GalerkinConcreteVectorField
      basis hL ρ₀ ν γ ε κ c Vprime 0 state)
    (edp079GalerkinConcreteVectorField_contDiff
      basis hL ρ₀ ν γ ε κ c Vprime hVprime) Xinit
    (by
      intro a b X ha hb hX0 hODE
      apply edp079GalerkinConcrete_extend_right_of_energy
        basis hL ρ₀ ν γ ε κ c P Vprime hρ₀ hε hc hν hγ hP hVprime
        a b ha hb X hODE
      intro t ht x hx
      exact hPotentialNonneg _)
  refine ⟨a, ha, X, hX0, hX, ?_⟩
  intro t ht
  change 0 ≤ t at ht
  have hb : 0 < t + 1 := by linarith
  have hODE : ∀ s ∈ Set.Ioo a (t + 1), HasDerivAt X
      (edp079GalerkinConcreteVectorField basis hL ρ₀ ν γ ε κ c Vprime s (X s)) s := by
    intro s hs
    exact hX s hs.1
  have hpot : ∀ s ∈ Set.Ico 0 (t + 1), ∀ x ∈ Set.Icc 0 L,
      0 ≤ P (edp079GalerkinDisplacementField basis (X s).1 x) := by
    intro s hs x hx
    exact hPotentialNonneg _
  have h := edp079GalerkinConcrete_open_energy_groenwall
    basis hL ρ₀ ν γ ε κ c P Vprime hρ₀ hε hc hν hγ hP hVprime.continuous
    a (t + 1) ha hb X hODE hpot t ⟨ht, by linarith⟩
  simpa [hX0] using h

/-- Forward solutions with the same initial phase coincide. Each solution is
assumed to satisfy the ODE on an open interval extending left of zero. -/
theorem edp079GalerkinConcrete_forward_solution_unique
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n) (hL : 0 < L)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (hVprime : ContDiff ℝ 1 Vprime)
    (X Y : ℝ → EDP079GalerkinPhase n) (aX aY : ℝ)
    (haX : aX < 0) (haY : aY < 0) (hinit : X 0 = Y 0)
    (hX : ∀ t ∈ Set.Ioi aX, HasDerivAt X
      (edp079GalerkinConcreteVectorField basis hL ρ₀ ν γ ε κ c Vprime t (X t)) t)
    (hY : ∀ t ∈ Set.Ioi aY, HasDerivAt Y
      (edp079GalerkinConcreteVectorField basis hL ρ₀ ν γ ε κ c Vprime t (Y t)) t) :
    Set.EqOn X Y (Set.Ici 0) := by
  intro t ht
  change 0 ≤ t at ht
  let a := max aX aY
  have ha : a < 0 := max_lt haX haY
  have hb : 0 < t + 1 := by linarith
  have heq := edp079_ode_unique_on_open_interval
    (fun state => edp079GalerkinConcreteVectorField
      basis hL ρ₀ ν γ ε κ c Vprime 0 state)
    (edp079GalerkinConcreteVectorField_contDiff
      basis hL ρ₀ ν γ ε κ c Vprime hVprime)
    X Y a (t + 1) 0 ⟨ha, hb⟩
    (by
      intro s hs
      exact hX s (lt_of_le_of_lt (le_max_left aX aY) hs.1))
    (by
      intro s hs
      exact hY s (lt_of_le_of_lt (le_max_right aX aY) hs.1))
    hinit
  exact heq ⟨lt_of_lt_of_le ha ht, by linarith⟩

/-- Uniqueness among continuous forward solutions with one-sided
derivatives, without assuming that either curve exists before time zero. -/
theorem edp079GalerkinConcrete_forward_solution_unique_within
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n) (hL : 0 < L)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (hVprime : ContDiff ℝ 1 Vprime)
    (X Y : ℝ → EDP079GalerkinPhase n) (hinit : X 0 = Y 0)
    (hXcont : ContinuousOn X (Set.Ici 0))
    (hYcont : ContinuousOn Y (Set.Ici 0))
    (hX : ∀ t ∈ Set.Ici 0, HasDerivWithinAt X
      (edp079GalerkinConcreteVectorField basis hL ρ₀ ν γ ε κ c Vprime t (X t))
      (Set.Ici 0) t)
    (hY : ∀ t ∈ Set.Ici 0, HasDerivWithinAt Y
      (edp079GalerkinConcreteVectorField basis hL ρ₀ ν γ ε κ c Vprime t (Y t))
      (Set.Ici 0) t) :
    Set.EqOn X Y (Set.Ici 0) :=
  edp079_ode_unique_on_forward_halfline
    (fun state => edp079GalerkinConcreteVectorField
      basis hL ρ₀ ν γ ε κ c Vprime 0 state)
    (edp079GalerkinConcreteVectorField_contDiff
      basis hL ρ₀ ν γ ε κ c Vprime hVprime)
    X Y hinit hXcont hYcont hX hY

/-- Every finite forward time of an open-left global solution belongs to a
closed local Cauchy interval on which the same curve solves the ODE. -/
theorem edp079GalerkinConcrete_forward_solution_local_problem
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n) (hL : 0 < L)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (X : ℝ → EDP079GalerkinPhase n) (a t : ℝ) (ha : a < 0) (_ht : 0 ≤ t)
    (hX : ∀ s ∈ Set.Ioi a, HasDerivAt X
      (edp079GalerkinConcreteVectorField basis hL ρ₀ ν γ ε κ c Vprime s (X s)) s) :
    ∃ l r : ℝ, l < 0 ∧ t < r ∧
      EDP079GalerkinLocalCauchyProblem
        (edp079GalerkinConcreteVectorField basis hL ρ₀ ν γ ε κ c Vprime)
        l r 0 (X 0) X := by
  refine ⟨a / 2, t + 1, by linarith, by linarith, rfl, ?_⟩
  intro s hs
  apply (hX s ?_).hasDerivWithinAt
  change a < s
  have hs' : a / 2 ≤ s := hs.1
  linarith

/-- A forward global resolved solution satisfies both the universal
quadratic spectral transport law and the separate physical energy balance. -/
theorem edp079GalerkinConcrete_forward_spectral_and_energy_balance
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n) (hL : 0 < L)
    (ρ₀ ν γ ε κ c : ℝ) (P Vprime : ℝ → ℝ)
    (hρ₀ : ρ₀ ≠ 0) (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hVprime : Continuous Vprime)
    (X : ℝ → EDP079GalerkinPhase n) (a : ℝ) (ha : a < 0)
    (hX : ∀ s ∈ Set.Ioi a, HasDerivAt X
      (edp079GalerkinConcreteVectorField basis hL ρ₀ ν γ ε κ c Vprime s (X s)) s) :
    ∀ t ∈ Set.Ici 0,
      (∀ ψ : ℝ → ℝ,
        HasDerivAt
          (fun s => (EDP079.SpectralBridge.galerkinFullPhaseSystem n).spectralQWeighted
            ψ (X s))
          (SpectralEvolutionSystem.spectralFlux
            (EDP079.SpectralBridge.galerkinFullPhaseResolvedGenerator
              basis hL ρ₀ ν γ ε κ c Vprime) ψ (X t)) t) ∧
      HasDerivAt (fun s => edp079GalerkinPhaseEnergy basis ρ₀ ε c P (X s))
        (-(ν * (∫ x : ℝ in 0..L,
              (edp079GalerkinApproximationX basis.toGalerkinFamily (X t).2 x) ^ 2) +
            (γ * (∫ x : ℝ in 0..L,
              (edp079GalerkinApproximation basis.toGalerkinFamily (X t).2 x) ^ 2) +
              κ * (∫ x : ℝ in 0..L,
                edp079GalerkinApproximationX basis.toGalerkinFamily (X t).1 x *
                  edp079GalerkinApproximation basis.toGalerkinFamily (X t).2 x))))
        t := by
  intro t ht
  change 0 ≤ t at ht
  obtain ⟨l, r, hl, hr, hlocal⟩ :=
    edp079GalerkinConcrete_forward_solution_local_problem
      basis hL ρ₀ ν γ ε κ c Vprime X a t ha ht hX
  have ht₀ : (0 : ℝ) ∈ Set.Ioo l r := ⟨hl, lt_of_le_of_lt ht hr⟩
  have htt : t ∈ Set.Ioo l r := ⟨lt_of_lt_of_le hl ht, hr⟩
  constructor
  · intro ψ
    exact edp079GalerkinConcrete_local_spectral_transport
      basis hL ρ₀ ν γ ε κ c Vprime hVprime ht₀ (X 0) X hlocal ψ t htt
  · exact edp079GalerkinConcrete_local_energy_balance
      basis hL ρ₀ ν γ ε κ c P Vprime hρ₀ hP hVprime
      ht₀ (X 0) X hlocal t htt

/-- The generalized spectral flux of the exact physical energy equals its
previously proved dissipation and transport balance on a forward solution. -/
theorem edp079GalerkinConcrete_forward_energy_coordinate_flux
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n) (hL : 0 < L)
    (ρ₀ ν γ ε κ c : ℝ) (P Vprime : ℝ → ℝ)
    (hρ₀ : ρ₀ ≠ 0) (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hVprime : Continuous Vprime)
    (X : ℝ → EDP079GalerkinPhase n) (a : ℝ) (ha : a < 0)
    (hX : ∀ s ∈ Set.Ioi a, HasDerivAt X
      (edp079GalerkinConcreteVectorField basis hL ρ₀ ν γ ε κ c Vprime s (X s)) s) :
    ∀ t ∈ Set.Ici 0,
      SpectralEvolutionSystem.spectralCoordinateFlux
        (EDP079.SpectralBridge.galerkinFullPhaseResolvedGenerator
          basis hL ρ₀ ν γ ε κ c Vprime)
        (edp079GalerkinEnergyCoordinateObservable basis ρ₀ ε c P) (X t) =
        -(ν * (∫ x : ℝ in 0..L,
              (edp079GalerkinApproximationX basis.toGalerkinFamily (X t).2 x) ^ 2) +
            (γ * (∫ x : ℝ in 0..L,
              (edp079GalerkinApproximation basis.toGalerkinFamily (X t).2 x) ^ 2) +
              κ * (∫ x : ℝ in 0..L,
                edp079GalerkinApproximationX basis.toGalerkinFamily (X t).1 x *
                  edp079GalerkinApproximation basis.toGalerkinFamily (X t).2 x))) := by
  intro t ht
  have ht' : 0 ≤ t := ht
  obtain ⟨l, r, hl, hr, hlocal⟩ :=
    edp079GalerkinConcrete_forward_solution_local_problem
      basis hL ρ₀ ν γ ε κ c Vprime X a t ha ht' hX
  have ht₀ : (0 : ℝ) ∈ Set.Ioo l r := ⟨hl, lt_of_le_of_lt ht' hr⟩
  have htt : t ∈ Set.Ioo l r := ⟨lt_of_lt_of_le hl ht', hr⟩
  have hQ := edp079GalerkinEnergyCoordinateObservable_contDiff
    basis hL ρ₀ ε c P Vprime hP hVprime
  have htransport := SpectralEvolutionSystem.universal_spectral_coordinate_transport_at
    (EDP079.SpectralBridge.galerkinFullPhaseResolvedGenerator
      basis hL ρ₀ ν γ ε κ c Vprime)
    (edp079GalerkinEnergyCoordinateObservable basis ρ₀ ε c P) t
    (hQ.differentiable (by simp) _)
    (edp079GalerkinConcrete_local_spectral_rate
      basis hL ρ₀ ν γ ε κ c Vprime hVprime ht₀ (X 0) X hlocal t htt)
  have heq : (fun s =>
      (EDP079.SpectralBridge.galerkinFullPhaseSystem n).spectralCoordinateObservable
        (edp079GalerkinEnergyCoordinateObservable basis ρ₀ ε c P) (X s)) =
      (fun s => edp079GalerkinPhaseEnergy basis ρ₀ ε c P (X s)) := by
    funext s
    exact edp079GalerkinEnergyCoordinateObservable_eq_phaseEnergy
      basis ρ₀ ε c P (X s)
  rw [heq] at htransport
  exact htransport.unique
    ((edp079GalerkinConcrete_forward_spectral_and_energy_balance
      basis hL ρ₀ ν γ ε κ c P Vprime hρ₀ hP hVprime X a ha hX t ht).2)

/-- The constructed global Galerkin solution simultaneously satisfies the
physical energy bound and realizes its exact generalized spectral flux. -/
theorem edp079GalerkinConcrete_global_spectral_energy_solution
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n) (hL : 0 < L)
    (ρ₀ ν γ ε κ c : ℝ) (P Vprime : ℝ → ℝ)
    (hρ₀ : 0 < ρ₀) (hε : 0 < ε) (hc : 0 ≤ c)
    (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hPotentialNonneg : ∀ y, 0 ≤ P y)
    (hVprime : ContDiff ℝ 1 Vprime) (Xinit : EDP079GalerkinPhase n) :
    ∃ a < 0, ∃ X : ℝ → EDP079GalerkinPhase n,
      X 0 = Xinit ∧
      (∀ t ∈ Set.Ioi a, HasDerivAt X
        (edp079GalerkinConcreteVectorField basis hL ρ₀ ν γ ε κ c Vprime t (X t)) t) ∧
      (∀ t ∈ Set.Ici 0,
        edp079GalerkinPhaseEnergy basis ρ₀ ε c P (X t) ≤
          edp079GalerkinPhaseEnergy basis ρ₀ ε c P Xinit *
            Real.exp ((|κ| * L / Real.sqrt (ρ₀ * ε)) * t)) ∧
      ∀ t ∈ Set.Ici 0,
        SpectralEvolutionSystem.spectralCoordinateFlux
          (EDP079.SpectralBridge.galerkinFullPhaseResolvedGenerator
            basis hL ρ₀ ν γ ε κ c Vprime)
          (edp079GalerkinEnergyCoordinateObservable basis ρ₀ ε c P) (X t) =
          -(ν * (∫ x : ℝ in 0..L,
                (edp079GalerkinApproximationX basis.toGalerkinFamily (X t).2 x) ^ 2) +
              (γ * (∫ x : ℝ in 0..L,
                (edp079GalerkinApproximation basis.toGalerkinFamily (X t).2 x) ^ 2) +
                κ * (∫ x : ℝ in 0..L,
                  edp079GalerkinApproximationX basis.toGalerkinFamily (X t).1 x *
                    edp079GalerkinApproximation basis.toGalerkinFamily (X t).2 x))) := by
  obtain ⟨a, ha, X, hX0, hX, hbound⟩ :=
    edp079GalerkinConcrete_global_solution_of_energy
      basis hL ρ₀ ν γ ε κ c P Vprime hρ₀ hε hc hν hγ hP
      hPotentialNonneg hVprime Xinit
  exact ⟨a, ha, X, hX0, hX, hbound,
    edp079GalerkinConcrete_forward_energy_coordinate_flux
      basis hL ρ₀ ν γ ε κ c P Vprime (ne_of_gt hρ₀) hP
      hVprime.continuous X a ha hX⟩

/-- The Gronwall estimate bounds both phase components uniformly on `[0,T]`
for a global projected trajectory already given. This is a fixed-dimensional
bound, not a continuation or a uniform-in-mode estimate. -/
theorem edp079GalerkinPhase_coefficients_uniform_of_groenwall
    {L T : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (hL : 0 < L) (hT : 0 ≤ T)
    (trajectory : EDP079GalerkinTrajectory n)
    (ρ₀ ν γ ε κ c : ℝ) (P Vprime : ℝ → ℝ)
    (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hVprime : Continuous Vprime)
    (hSystem : EDP079GalerkinTrajectorySystem basis.toGalerkinFamily
      trajectory ρ₀ ν γ ε κ c Vprime)
    (hρ₀ : 0 < ρ₀) (hε : 0 < ε) (hc : 0 ≤ c)
    (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (hPotentialNonneg :
      ∀ t x, x ∈ Set.Icc 0 L →
        0 ≤ P (edp079GalerkinField basis.toGalerkinFamily trajectory t x)) :
    ∃ m : ℝ, 0 < m ∧
      ∀ t ∈ Set.Icc 0 T,
        let E₀ := edp079GalerkinPhaseEnergy basis ρ₀ ε c P
          (trajectory.d 0, trajectory.dVelocity 0)
        let bound := E₀ * Real.exp ((|κ| * L / Real.sqrt (ρ₀ * ε)) * T)
        m * ‖trajectory.dVelocity t‖ ^ 2 ≤ 2 * bound / ρ₀ ∧
        m * ‖trajectory.d t‖ ^ 2 ≤ L ^ 4 * (2 * bound / ε) := by
  let energy : ℝ → ℝ := fun t =>
    edp079GalerkinPhaseEnergy basis ρ₀ ε c P
      (trajectory.d t, trajectory.dVelocity t)
  let α : ℝ := |κ| * L / Real.sqrt (ρ₀ * ε)
  obtain ⟨m, hm, hcoeff⟩ :=
    edp079Galerkin_energy_controls_phase_coefficients basis hL
  have hPcontinuous : Continuous P :=
    continuous_iff_continuousAt.mpr (fun x => (hP x).continuousAt)
  have hPcont (t : ℝ) :
      ContinuousOn
        (fun x => P (edp079GalerkinDisplacementField basis (trajectory.d t) x))
        (Set.uIcc 0 L) :=
    hPcontinuous.continuousOn.comp
      (edp079GalerkinDisplacementField_continuousOn basis (trajectory.d t))
      (fun _ _ => Set.mem_univ _)
  have hPot (t : ℝ) :
      ∀ x ∈ Set.Icc 0 L,
        0 ≤ P (edp079GalerkinDisplacementField basis (trajectory.d t) x) := by
    intro x hx
    simpa [edp079GalerkinDisplacementField, edp079GalerkinField] using
      hPotentialNonneg t x hx
  have henergy_nonneg : 0 ≤ energy 0 := by
    have h := (hcoeff ρ₀ ε c (energy 0) P
      (trajectory.d 0) (trajectory.dVelocity 0) hρ₀ hε hc
      (hPcont 0) (hPot 0) (by rfl)).1
    have hnonneg : 0 ≤ m * ‖trajectory.dVelocity 0‖ ^ 2 := by positivity
    have : 0 ≤ 2 * energy 0 / ρ₀ := hnonneg.trans h
    rw [le_div_iff₀ hρ₀] at this
    linarith
  have hα : 0 ≤ α := by
    dsimp [α]
    positivity
  have hgronwall :=
    edp079GalerkinEnergyIntegralPath_groenwall_of_independent_system
      basis hL hT trajectory ρ₀ ν γ ε κ c P Vprime hP hVprime
      hSystem hρ₀ hε hc hν hγ hPotentialNonneg
  have hbound (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      energy t ≤ energy 0 * Real.exp (α * T) := by
    have htbound : energy t ≤ energy 0 * Real.exp (α * t) := by
      simpa [energy, α, edp079GalerkinPhaseEnergy, edp079GalerkinDiscreteEnergy,
        edp079ContinuousTotalEnergy, edp079ContinuousTotalEnergyDensity,
        edp079ContinuousIndurationDensity, edp079EnergyDensityPath,
        edp079GalerkinDisplacementField, edp079GalerkinVelocityField,
        edp079GalerkinDisplacementFieldX, edp079GalerkinDisplacementFieldXX,
        edp079GalerkinField, edp079GalerkinFieldT, edp079GalerkinFieldX,
        edp079GalerkinFieldXX] using hgronwall t ht
    exact htbound.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hα)) henergy_nonneg)
  refine ⟨m, hm, ?_⟩
  intro t ht
  exact hcoeff ρ₀ ε c (energy 0 * Real.exp (α * T)) P
    (trajectory.d t) (trajectory.dVelocity t) hρ₀ hε hc
    (hPcont t) (hPot t) (hbound t ht)

/-- The finite-dimensional sup-norm estimates also yield an explicit
uniform-in-time bound on the sums of squared modal coefficients. -/
theorem edp079GalerkinPhase_l2_uniform_of_groenwall
    {L T : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (hL : 0 < L) (hT : 0 ≤ T)
    (trajectory : EDP079GalerkinTrajectory n)
    (ρ₀ ν γ ε κ c : ℝ) (P Vprime : ℝ → ℝ)
    (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hVprime : Continuous Vprime)
    (hSystem : EDP079GalerkinTrajectorySystem basis.toGalerkinFamily
      trajectory ρ₀ ν γ ε κ c Vprime)
    (hρ₀ : 0 < ρ₀) (hε : 0 < ε) (hc : 0 ≤ c)
    (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (hPotentialNonneg :
      ∀ t x, x ∈ Set.Icc 0 L →
        0 ≤ P (edp079GalerkinField basis.toGalerkinFamily trajectory t x)) :
    ∃ m : ℝ, 0 < m ∧
      ∀ t ∈ Set.Icc 0 T,
        let E₀ := edp079GalerkinPhaseEnergy basis ρ₀ ε c P
          (trajectory.d 0, trajectory.dVelocity 0)
        let bound := E₀ * Real.exp ((|κ| * L / Real.sqrt (ρ₀ * ε)) * T)
        m * (∑ j : Fin n, (trajectory.dVelocity t j) ^ 2) ≤
            n * (2 * bound / ρ₀) ∧
        m * (∑ j : Fin n, (trajectory.d t j) ^ 2) ≤
            n * (L ^ 4 * (2 * bound / ε)) := by
  obtain ⟨m, hm, hbound⟩ :=
    edp079GalerkinPhase_coefficients_uniform_of_groenwall
      basis hL hT trajectory ρ₀ ν γ ε κ c P Vprime
      hP hVprime hSystem hρ₀ hε hc hν hγ hPotentialNonneg
  have hsum (d : EDP079GalerkinCoefficients n) :
      (∑ j : Fin n, (d j) ^ 2) ≤ (n : ℝ) * ‖d‖ ^ 2 := by
    calc
      (∑ j : Fin n, (d j) ^ 2) ≤ ∑ _j : Fin n, ‖d‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro j hj
        have h := pow_le_pow_left₀ (norm_nonneg (d j)) (norm_le_pi_norm d j) 2
        simpa [Real.norm_eq_abs, sq_abs] using h
      _ = (n : ℝ) * ‖d‖ ^ 2 := by simp
  refine ⟨m, hm, ?_⟩
  intro t ht
  obtain ⟨hv, hd⟩ := hbound t ht
  constructor
  · calc
      m * (∑ j : Fin n, (trajectory.dVelocity t j) ^ 2) ≤
          m * ((n : ℝ) * ‖trajectory.dVelocity t‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hsum _) hm.le
      _ = (n : ℝ) * (m * ‖trajectory.dVelocity t‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg n)
  · calc
      m * (∑ j : Fin n, (trajectory.d t j) ^ 2) ≤
          m * ((n : ℝ) * ‖trajectory.d t‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hsum _) hm.le
      _ = (n : ℝ) * (m * ‖trajectory.d t‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg n)

/-- A projected Galerkin solution is simultaneously a trajectory of the
resolved spectral generator and obeys the exact balance for the physical,
possibly nonquadratic, phase-energy observable. -/
theorem edp079Galerkin_spectral_trajectory_and_total_energy_balance
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (hL : 0 < L)
    (ρ₀ ν γ ε κ c : ℝ) (P Vprime : ℝ → ℝ)
    (hρ₀ : ρ₀ ≠ 0)
    (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hVprime : Continuous Vprime)
    (trajectory : EDP079GalerkinTrajectory n)
    (hSystem : EDP079GalerkinTrajectorySystem basis.toGalerkinFamily
      trajectory ρ₀ ν γ ε κ c Vprime) :
    SpectralEvolutionSystem.IsSpectralTrajectory
      (EDP079.SpectralBridge.galerkinFullPhaseResolvedGenerator
        basis hL ρ₀ ν γ ε κ c Vprime)
      (fun t => (trajectory.d t, trajectory.dVelocity t)) ∧
    ∀ t : ℝ,
      HasDerivAt
        (fun s => edp079GalerkinPhaseEnergy basis ρ₀ ε c P
          (trajectory.d s, trajectory.dVelocity s))
        (-(ν * (∫ x : ℝ in 0..L,
              (edp079GalerkinFieldXT basis.toGalerkinFamily trajectory t x) ^ 2) +
            (γ * (∫ x : ℝ in 0..L,
              (edp079GalerkinFieldT basis.toGalerkinFamily trajectory t x) ^ 2) +
              κ * (∫ x : ℝ in 0..L,
                edp079GalerkinFieldX basis.toGalerkinFamily trajectory t x *
                  edp079GalerkinFieldT basis.toGalerkinFamily trajectory t x))))
        t := by
  refine ⟨EDP079.SpectralBridge.galerkin_projected_solution_is_full_phase_resolved_spectral_trajectory
      basis hL ρ₀ ν γ ε κ c Vprime hρ₀ hVprime trajectory hSystem, ?_⟩
  intro t
  have hacc := edp079GalerkinTrajectory_acceleration_continuous_of_system
    basis hL ρ₀ ν γ ε κ c Vprime hρ₀ hVprime trajectory hSystem
  have hbalance :=
    edp079GalerkinEnergyIntegralPath_hasDerivAt_of_trajectorySystem
      t hL.le basis.toGalerkinFamily trajectory ρ₀ ν γ ε κ c P Vprime
      hP hVprime hSystem
      (fun j => ((continuous_apply j).comp hacc).continuousOn)
  simpa [edp079GalerkinPhaseEnergy, edp079GalerkinDiscreteEnergy,
    edp079ContinuousTotalEnergy, edp079ContinuousTotalEnergyDensity,
    edp079ContinuousIndurationDensity, edp079EnergyDensityPath,
    edp079GalerkinDisplacementField, edp079GalerkinVelocityField,
    edp079GalerkinDisplacementFieldX, edp079GalerkinDisplacementFieldXX,
    edp079GalerkinField, edp079GalerkinFieldT, edp079GalerkinFieldX,
    edp079GalerkinFieldXX] using hbalance

/-- At zero transport coefficient, the physical total energy gives the
abstract dissipation certificate on the resolved Galerkin phase space.
Admissibility requires an already existing global projected trajectory. -/
noncomputable def edp079GalerkinPhaseDissipationCertificate
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (hL : 0 < L)
    (ρ₀ ν γ ε c : ℝ) (P Vprime : ℝ → ℝ)
    (hρ₀ : ρ₀ ≠ 0)
    (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hVprime : Continuous Vprime) (hν : 0 ≤ ν) (hγ : 0 ≤ γ) :
    SpectralEvolutionSystem.ContinuousDissipationBalanceCertificate
      (EDP079GalerkinState n) where
  admissibleTrajectory u :=
    ∃ trajectory : EDP079GalerkinTrajectory n,
      EDP079GalerkinTrajectorySystem basis.toGalerkinFamily trajectory
        ρ₀ ν γ ε 0 c Vprime ∧
      u = fun t => (trajectory.d t, trajectory.dVelocity t)
  observable := edp079GalerkinPhaseEnergy basis ρ₀ ε c P
  dissipation state :=
    ν * (∫ x : ℝ in 0..L,
      (edp079GalerkinApproximationX basis.toGalerkinFamily state.2 x) ^ 2) +
    γ * (∫ x : ℝ in 0..L,
      (edp079GalerkinApproximation basis.toGalerkinFamily state.2 x) ^ 2)
  dissipation_nonneg state := by
    apply add_nonneg
    · exact mul_nonneg hν
        (intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _))
    · exact mul_nonneg hγ
        (intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _))
  balance := by
    intro u hu t
    obtain ⟨trajectory, hSystem, rfl⟩ := hu
    have h :=
      (edp079Galerkin_spectral_trajectory_and_total_energy_balance
        basis hL ρ₀ ν γ ε 0 c P Vprime
        hρ₀ hP hVprime trajectory hSystem).2 t
    simpa [edp079GalerkinFieldXT, edp079GalerkinFieldT] using h

/-- Every trajectory admitted by the total-energy certificate is also a
trajectory of the resolved spectral generator. -/
theorem edp079GalerkinPhaseDissipationCertificate_spectral_trajectory
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (hL : 0 < L)
    (ρ₀ ν γ ε c : ℝ) (P Vprime : ℝ → ℝ)
    (hρ₀ : ρ₀ ≠ 0)
    (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hVprime : Continuous Vprime) (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    {u : ℝ → EDP079GalerkinState n}
    (hu : (edp079GalerkinPhaseDissipationCertificate
      basis hL ρ₀ ν γ ε c P Vprime hρ₀ hP hVprime hν hγ).admissibleTrajectory u) :
    SpectralEvolutionSystem.IsSpectralTrajectory
      (EDP079.SpectralBridge.galerkinFullPhaseResolvedGenerator
        basis hL ρ₀ ν γ ε 0 c Vprime) u := by
  obtain ⟨trajectory, hSystem, rfl⟩ := hu
  exact (edp079Galerkin_spectral_trajectory_and_total_energy_balance
    basis hL ρ₀ ν γ ε 0 c P Vprime hρ₀ hP hVprime
    trajectory hSystem).1

/-- The physical total energy decreases along any already existing global
projected trajectory when transport vanishes and damping is nonnegative. -/
theorem edp079GalerkinPhaseEnergy_antitone_of_zero_transport
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (hL : 0 < L)
    (ρ₀ ν γ ε c : ℝ) (P Vprime : ℝ → ℝ)
    (hρ₀ : ρ₀ ≠ 0)
    (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hVprime : Continuous Vprime) (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (trajectory : EDP079GalerkinTrajectory n)
    (hSystem : EDP079GalerkinTrajectorySystem basis.toGalerkinFamily
      trajectory ρ₀ ν γ ε 0 c Vprime)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    edp079GalerkinPhaseEnergy basis ρ₀ ε c P
        (trajectory.d t₂, trajectory.dVelocity t₂) ≤
      edp079GalerkinPhaseEnergy basis ρ₀ ε c P
        (trajectory.d t₁, trajectory.dVelocity t₁) := by
  let B := edp079GalerkinPhaseDissipationCertificate
    basis hL ρ₀ ν γ ε c P Vprime hρ₀ hP hVprime hν hγ
  have hu : B.admissibleTrajectory
      (fun t => (trajectory.d t, trajectory.dVelocity t)) :=
    ⟨trajectory, hSystem, rfl⟩
  exact B.observable_antitone hu ht

/-- Without transport or damping, the full physical energy is a conserved
observable, including the potential and induration terms. -/
theorem edp079GalerkinPhaseEnergy_conserved
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (hL : 0 < L)
    (ρ₀ ε c : ℝ) (P Vprime : ℝ → ℝ)
    (hρ₀ : ρ₀ ≠ 0)
    (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hVprime : Continuous Vprime)
    (trajectory : EDP079GalerkinTrajectory n)
    (hSystem : EDP079GalerkinTrajectorySystem basis.toGalerkinFamily
      trajectory ρ₀ 0 0 ε 0 c Vprime)
    (t₁ t₂ : ℝ) :
    edp079GalerkinPhaseEnergy basis ρ₀ ε c P
        (trajectory.d t₂, trajectory.dVelocity t₂) =
      edp079GalerkinPhaseEnergy basis ρ₀ ε c P
        (trajectory.d t₁, trajectory.dVelocity t₁) := by
  let E : ℝ → ℝ := fun t =>
    edp079GalerkinPhaseEnergy basis ρ₀ ε c P
      (trajectory.d t, trajectory.dVelocity t)
  have hderiv : ∀ t, HasDerivAt E 0 t := by
    intro t
    have h := (edp079Galerkin_spectral_trajectory_and_total_energy_balance
      basis hL ρ₀ 0 0 ε 0 c P Vprime hρ₀ hP hVprime
      trajectory hSystem).2 t
    simpa [E] using h
  exact is_const_of_deriv_eq_zero
    (fun t => (hderiv t).differentiableAt)
    (fun t => (hderiv t).deriv) t₂ t₁

/-- The Picard–Lindelöf solution of the resolved finite Galerkin phase
equation has continuous modal acceleration on its existence interval. The
second component is the acceleration obtained by solving the mass system,
not an independently assumed trajectory coordinate. -/
theorem edp079GalerkinConcrete_localCauchyProblem_exists_with_continuous_acceleration
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (hL : 0 < L)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    {tmin tmax : ℝ} {t0 : Set.Icc tmin tmax}
    {X0 Xinit : EDP079GalerkinPhase n}
    {a r Lip K : NNReal}
    (hPL :
      IsPicardLindelof
        (edp079GalerkinConcreteVectorField
          basis hL ρ₀ ν γ ε κ c Vprime)
        t0 X0 a r Lip K)
    (hinit : Xinit ∈ Metric.closedBall X0 (r : ℝ)) :
    ∃ X : ℝ → EDP079GalerkinPhase n,
      EDP079GalerkinLocalCauchyProblem
        (edp079GalerkinConcreteVectorField
          basis hL ρ₀ ν γ ε κ c Vprime)
        tmin tmax (t0 : ℝ) Xinit X ∧
      ∀ k : Fin n,
        ContinuousOn
          (fun t =>
            (edp079GalerkinConcreteVectorField
              basis hL ρ₀ ν γ ε κ c Vprime t (X t)).2 k)
          (Set.Icc tmin tmax) := by
  let F : ℝ → EDP079GalerkinPhase n → EDP079GalerkinPhase n :=
    edp079GalerkinConcreteVectorField
      basis hL ρ₀ ν γ ε κ c Vprime
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hPL hinit
  let X : ℝ → EDP079GalerkinPhase n := α.compProj
  have hX0 : X (t0 : ℝ) = Xinit := by
    change α.compProj (t0 : ℝ) = Xinit
    rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
  have hODE :
      ∀ t ∈ Set.Icc tmin tmax,
        HasDerivWithinAt X (F t (X t)) (Set.Icc tmin tmax) t := by
    intro t ht
    dsimp [X]
    apply
      (ODE.hasDerivWithinAt_picard_Icc
        t0.2 hPL.continuousOn_uncurry
        α.continuous_compProj.continuousOn
        (fun _ _ => α.compProj_mem_closedBall hPL.mul_max_le)
        Xinit ht).congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]
  have hXcontinuous :
      ContinuousOn X (Set.Icc tmin tmax) :=
    α.continuous_compProj.continuousOn
  have hXmaps :
      Set.MapsTo X (Set.Icc tmin tmax) (Metric.closedBall X0 (a : ℝ)) := by
    intro t ht
    exact α.compProj_mem_closedBall hPL.mul_max_le
  have hRHS :
      ContinuousOn (fun t => F t (X t)) (Set.Icc tmin tmax) :=
    ODE.continuousOn_comp
      hPL.continuousOn_uncurry hXcontinuous hXmaps
  have hAcceleration :
      ContinuousOn (fun t => (F t (X t)).2) (Set.Icc tmin tmax) := by
    exact continuous_snd.comp_continuousOn hRHS
  refine ⟨X, ⟨hX0, hODE⟩, ?_⟩
  intro k
  change ContinuousOn (fun t => ((F t (X t)).2) k)
    (Set.Icc tmin tmax)
  exact (continuous_apply k).comp_continuousOn hAcceleration

/-- Conditional local construction from `C¹` regularity of the concrete
resolved field, with continuous modal acceleration on the constructed
interval. -/
theorem edp079GalerkinConcrete_local_solution_of_contDiffAt
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (hL : 0 < L)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (X0 : EDP079GalerkinState n) (t0 : ℝ)
    (hfield : ContDiffAt ℝ 1
      (fun state => edp079GalerkinConcreteVectorField
        basis hL ρ₀ ν γ ε κ c Vprime 0 state) X0) :
    ∃ (δ : ℝ), 0 < δ ∧
      ∃ X : ℝ → EDP079GalerkinState n,
        EDP079GalerkinLocalCauchyProblem
          (edp079GalerkinConcreteVectorField
            basis hL ρ₀ ν γ ε κ c Vprime)
          (t0 - δ) (t0 + δ) t0 X0 X ∧
        ∀ k : Fin n,
          ContinuousOn
            (fun t => (edp079GalerkinConcreteVectorField
              basis hL ρ₀ ν γ ε κ c Vprime t (X t)).2 k)
            (Set.Icc (t0 - δ) (t0 + δ)) := by
  obtain ⟨δ, hδ, a, r, Lip, K, hr, hPL⟩ :=
    edp079GalerkinConcrete_picard_of_contDiffAt
      basis hL ρ₀ ν γ ε κ c Vprime X0 hfield
  refine ⟨δ, hδ, ?_⟩
  exact edp079GalerkinConcrete_localCauchyProblem_exists_with_continuous_acceleration
    basis hL ρ₀ ν γ ε κ c Vprime (hPL t0)
    (Metric.mem_closedBall_self r.coe_nonneg)

/-- A `C¹` potential force yields a local concrete Galerkin solution with
continuous resolved modal acceleration. -/
theorem edp079GalerkinConcrete_local_solution_of_contDiff_potential
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n) (hL : 0 < L)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (hVprime : ContDiff ℝ 1 Vprime) (X0 : EDP079GalerkinState n) (t0 : ℝ) :
    ∃ (δ : ℝ), 0 < δ ∧
      ∃ X : ℝ → EDP079GalerkinState n,
        EDP079GalerkinLocalCauchyProblem
          (edp079GalerkinConcreteVectorField
            basis hL ρ₀ ν γ ε κ c Vprime)
          (t0 - δ) (t0 + δ) t0 X0 X ∧
        ∀ k : Fin n,
          ContinuousOn
            (fun t => (edp079GalerkinConcreteVectorField
              basis hL ρ₀ ν γ ε κ c Vprime t (X t)).2 k)
            (Set.Icc (t0 - δ) (t0 + δ)) :=
  edp079GalerkinConcrete_local_solution_of_contDiffAt
    basis hL ρ₀ ν γ ε κ c Vprime X0 t0
    (edp079GalerkinConcreteVectorField_contDiff
      basis hL ρ₀ ν γ ε κ c Vprime hVprime).contDiffAt

/-- Local uniqueness on the Picard interval for two solutions that stay in
the ball on which the Picard hypotheses apply. -/
theorem edp079GalerkinConcrete_local_solution_unique_on_ball
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (hL : 0 < L)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    {tmin tmax : ℝ} {t0 : Set.Icc tmin tmax}
    {X0 Xinit : EDP079GalerkinPhase n}
    {a r Lip K : NNReal}
    (hPL : IsPicardLindelof
      (edp079GalerkinConcreteVectorField basis hL ρ₀ ν γ ε κ c Vprime)
      t0 X0 a r Lip K)
    (ht0 : (t0 : ℝ) ∈ Set.Ioo tmin tmax)
    (X Y : ℝ → EDP079GalerkinPhase n)
    (hX : EDP079GalerkinLocalCauchyProblem
      (edp079GalerkinConcreteVectorField basis hL ρ₀ ν γ ε κ c Vprime)
      tmin tmax t0 Xinit X)
    (hY : EDP079GalerkinLocalCauchyProblem
      (edp079GalerkinConcreteVectorField basis hL ρ₀ ν γ ε κ c Vprime)
      tmin tmax t0 Xinit Y)
    (hXball : ∀ t ∈ Set.Ioo tmin tmax,
      X t ∈ Metric.closedBall X0 (a : ℝ))
    (hYball : ∀ t ∈ Set.Ioo tmin tmax,
      Y t ∈ Metric.closedBall X0 (a : ℝ)) :
    Set.EqOn X Y (Set.Icc tmin tmax) := by
  apply ODE_solution_unique_of_mem_Icc
    (s := fun _ => Metric.closedBall X0 (a : ℝ))
    (fun t ht => hPL.lipschitzOnWith t (Set.Ioo_subset_Icc_self ht))
    ht0
    (fun t ht => (hX.2 t ht).continuousWithinAt)
    (fun t ht => (hX.2 t (Set.Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2))
    hXball
    (fun t ht => (hY.2 t ht).continuousWithinAt)
    (fun t ht => (hY.2 t (Set.Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2))
    hYball
  exact hX.1.trans hY.1.symm

/-- Conditional `L³` bound for each Galerkin derivative from a uniform
pointwise bound on its second derivative. The endpoint trace needed for
Poincaré follows from the clamped mode conditions. -/
theorem edp079GalerkinApproximationX_L3_cubic_integral_bound
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (d : EDP079GalerkinCoefficients n) (K : ℝ)
    (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hXXBound :
      ∀ x ∈ Set.Icc 0 L,
        |edp079GalerkinApproximationXX basis.toGalerkinFamily d x| ≤ K) :
    (∫ x : ℝ in 0..L,
      |edp079GalerkinApproximationX basis.toGalerkinFamily d x| ^ 3) ≤
      K ^ 3 * L ^ 4 := by
  have hXcont :
      ContinuousOn
        (edp079GalerkinApproximationX basis.toGalerkinFamily d)
        (Set.Icc 0 L) := by
    simpa [Set.uIcc_of_le hL] using
      edp079GalerkinApproximationX_continuousOn basis d
  have hXXcont :
      ContinuousOn
        (edp079GalerkinApproximationXX basis.toGalerkinFamily d)
        (Set.Icc 0 L) := by
    simpa [Set.uIcc_of_le hL] using
      edp079GalerkinApproximationXX_continuousOn basis d
  exact edp079_clamped_poincare_L3_cubic_integral
    (edp079GalerkinApproximationX basis.toGalerkinFamily d)
    (edp079GalerkinApproximationXX basis.toGalerkinFamily d)
    K hL hK hXcont hXXcont
    (fun x _ => edp079GalerkinApproximationX_hasDerivAt
      basis.toGalerkinFamily d x)
    hXXBound
    (edp079GalerkinApproximationX_zero_left basis.toGalerkinFamily d)

/-- A sequence of clamped Galerkin approximations has a uniform `L³`
bound on `u_x` whenever their second derivatives have a common pointwise
bound. This isolates the extra estimate not supplied by the energy's `L²`
curvature control. -/
theorem edp079GalerkinApproximationX_uniform_L3_cubic_integral_bound
    {L : ℝ} (modeCount : ℕ → ℕ)
    (basis : ∀ n, EDP079IntervalIndependentGalerkinFamily L (modeCount n))
    (d : ∀ n, EDP079GalerkinCoefficients (modeCount n))
    (K : ℝ) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hXXBound :
      ∀ n x, x ∈ Set.Icc 0 L →
        |edp079GalerkinApproximationXX
          (basis n).toGalerkinFamily (d n) x| ≤ K) :
    ∀ n,
      (∫ x : ℝ in 0..L,
        |edp079GalerkinApproximationX
          (basis n).toGalerkinFamily (d n) x| ^ 3) ≤
        K ^ 3 * L ^ 4 := by
  intro n
  exact edp079GalerkinApproximationX_L3_cubic_integral_bound
    (basis n) (d n) K hL hK (fun x hx => hXXBound n x hx)

/-- Rellich plus Arzelà–Ascoli: if every time slice of a family is uniformly
bounded in a stronger norm, a compact linear embedding places its range in a
compact subset of the weaker space. Equicontinuity in that weaker-space norm
then gives uniform-in-time subsequential convergence. This is a strong
continuous-time Aubin–Lions-type criterion; it does not prove a Sobolev
embedding or derive equicontinuity from a weak time-derivative bound. -/
theorem edp079_rellich_ascoli_compactness
    {T X Y : Type*}
    [UniformSpace T] [CompactSpace T]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [T2Space Y]
    (embedding : X →L[ℝ] Y)
    (hEmbedding : IsCompactOperator embedding)
    (approximation : ℕ → T →ᵇ X)
    (mapped : ℕ → T →ᵇ Y)
    (R : ℝ)
    (hBound : ∀ n t, ‖approximation n t‖ ≤ R)
    (hMapped : ∀ n t, mapped n t = embedding (approximation n t))
    (hEquicontinuous :
      Equicontinuous ((↑) : Set.range mapped → T → Y)) :
    ∃ limit : T →ᵇ Y,
      limit ∈ closure (Set.range mapped) ∧
      ∃ subsequence : ℕ → ℕ,
        StrictMono subsequence ∧
        Tendsto (mapped ∘ subsequence) atTop (𝓝 limit) := by
  let K := closure (embedding '' Metric.closedBall (0 : X) R)
  have hK : IsCompact K :=
    hEmbedding.isCompact_closure_image_closedBall R
  have hRange : ∀ n t, mapped n t ∈ K := by
    intro n t
    rw [hMapped]
    apply subset_closure
    refine ⟨approximation n t, ?_, rfl⟩
    simpa [Metric.mem_closedBall] using hBound n t
  exact edp079_galerkin_ascoli_subsequence K hK mapped hRange
    hEquicontinuous

/-- On a finite Borel measure space, the Arzelà–Ascoli subsequence of bounded
continuous fields also converges strongly in `L³`. This makes explicit the
extra equicontinuity/compact-range input missing from energy bounds alone. -/
theorem edp079_galerkin_ascoli_strong_L3_subsequence
    {X : Type*} [UniformSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopologyEither X ℝ]
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ]
    (K : Set ℝ) (hK : IsCompact K)
    (approximation : ℕ → X →ᵇ ℝ)
    (hRange : ∀ n x, approximation n x ∈ K)
    (hEquicontinuous :
      Equicontinuous ((↑) : Set.range approximation → X → ℝ)) :
    ∃ limit : X →ᵇ ℝ,
      limit ∈ closure (Set.range approximation) ∧
      ∃ subsequence : ℕ → ℕ,
        StrictMono subsequence ∧
        Tendsto
          ((BoundedContinuousFunction.toLp (3 : ENNReal) μ ℝ) ∘
            approximation ∘ subsequence)
          atTop
          (𝓝 (BoundedContinuousFunction.toLp (3 : ENNReal) μ ℝ limit)) := by
  obtain ⟨limit, hlimit, subsequence, hsubsequence, hconverges⟩ :=
    edp079_galerkin_ascoli_subsequence K hK approximation hRange
      hEquicontinuous
  let toLpMap : (X →ᵇ ℝ) →L[ℝ] MeasureTheory.Lp ℝ (3 : ENNReal) μ :=
    BoundedContinuousFunction.toLp (E := ℝ) (3 : ENNReal) μ ℝ
  have htoLp : Continuous toLpMap := toLpMap.continuous
  refine ⟨limit, hlimit, subsequence, hsubsequence, ?_⟩
  exact htoLp.continuousAt.tendsto.comp hconverges

/-- A common one-half Hölder modulus and a uniform range bound give strong
`L³` compactness on a compact finite-measure domain. This is the direct
Arzelà–Ascoli realization of the one-dimensional `H¹ ↪↪ L³` route once its
Morrey estimate has been established. -/
theorem edp079_galerkin_holder_half_strong_L3_subsequence
    {L : ℝ}
    (μ : MeasureTheory.Measure (↥(Set.Icc (0 : ℝ) L)))
    [MeasureTheory.IsFiniteMeasure μ]
    (B C : ℝ) (hC : 0 ≤ C)
    (approximation : ℕ → (↥(Set.Icc (0 : ℝ) L)) →ᵇ ℝ)
    (hBound : ∀ n x, |approximation n x| ≤ B)
    (hHolder : ∀ n (x y : ↥(Set.Icc (0 : ℝ) L)),
      |approximation n x - approximation n y| ≤
        C * Real.sqrt (dist x y)) :
    ∃ limit : (↥(Set.Icc (0 : ℝ) L)) →ᵇ ℝ,
      limit ∈ closure (Set.range approximation) ∧
      ∃ subsequence : ℕ → ℕ,
        StrictMono subsequence ∧
        Tendsto
          ((BoundedContinuousFunction.toLp (3 : ENNReal) μ ℝ) ∘
            approximation ∘ subsequence)
          atTop
          (𝓝 (BoundedContinuousFunction.toLp (3 : ENNReal) μ ℝ limit)) := by
  let : CompactSpace (↥(Set.Icc (0 : ℝ) L)) :=
    isCompact_iff_compactSpace.1 isCompact_Icc
  have hEquicontinuous :
      Equicontinuous
        ((↑) : Set.range approximation → (↥(Set.Icc (0 : ℝ) L)) → ℝ) := by
    intro x₀
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    let δ := (ε / (C + 1)) ^ 2
    have hratio : 0 < ε / (C + 1) := by positivity
    refine ⟨δ, sq_pos_of_pos hratio, ?_⟩
    intro x hx f
    rcases f.property with ⟨n, hf⟩
    have hdist : dist x x₀ < (ε / (C + 1)) ^ 2 := by
      simpa [δ] using hx
    have hsqrt : Real.sqrt (dist x x₀) < ε / (C + 1) :=
      (Real.sqrt_lt' hratio).2 hdist
    have hscale :
        C * Real.sqrt (dist x x₀) ≤
          (C + 1) * Real.sqrt (dist x x₀) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    have hsmall :
        (C + 1) * Real.sqrt (dist x x₀) < ε := by
      calc
        (C + 1) * Real.sqrt (dist x x₀) <
            (C + 1) * (ε / (C + 1)) :=
          mul_lt_mul_of_pos_left hsqrt (by positivity)
        _ = ε := by field_simp
    have hfinal :
        |approximation n x - approximation n x₀| < ε :=
      lt_of_le_of_lt (hHolder n x x₀ |>.trans hscale) hsmall
    rw [← hf]
    simpa [Real.dist_eq, abs_sub_comm] using hfinal
  have hRange : ∀ n x, approximation n x ∈ Set.Icc (-B) B := by
    intro n x
    exact abs_le.mp (hBound n x)
  exact edp079_galerkin_ascoli_strong_L3_subsequence
    μ (Set.Icc (-B) B) isCompact_Icc approximation hRange hEquicontinuous

/-- The same compactness criterion also gives strong `L¹` convergence of the
state, which is the topology used by the globally Lipschitz potential lemma. -/
theorem edp079_galerkin_ascoli_strong_L1_subsequence
    {X : Type*} [UniformSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopologyEither X ℝ]
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ]
    (K : Set ℝ) (hK : IsCompact K)
    (approximation : ℕ → X →ᵇ ℝ)
    (hRange : ∀ n x, approximation n x ∈ K)
    (hEquicontinuous :
      Equicontinuous ((↑) : Set.range approximation → X → ℝ)) :
    ∃ limit : X →ᵇ ℝ,
      limit ∈ closure (Set.range approximation) ∧
      ∃ subsequence : ℕ → ℕ,
        StrictMono subsequence ∧
        Tendsto
          ((BoundedContinuousFunction.toLp (1 : ENNReal) μ ℝ) ∘
            approximation ∘ subsequence)
          atTop
          (𝓝 (BoundedContinuousFunction.toLp (1 : ENNReal) μ ℝ limit)) := by
  obtain ⟨limit, hlimit, subsequence, hsubsequence, hconverges⟩ :=
    edp079_galerkin_ascoli_subsequence K hK approximation hRange
      hEquicontinuous
  let toLpMap : (X →ᵇ ℝ) →L[ℝ] MeasureTheory.Lp ℝ 1 μ :=
    BoundedContinuousFunction.toLp (E := ℝ) (1 : ENNReal) μ ℝ
  have htoLp : Continuous toLpMap := toLpMap.continuous
  refine ⟨limit, hlimit, subsequence, hsubsequence, ?_⟩
  exact htoLp.continuousAt.tendsto.comp hconverges

/-- If the Galerkin weak residuals vanish asymptotically against every fixed
test triple and converge to the residual of the limiting fields, the limit
satisfies the full weak EDP 079 equation. The density and residual-convergence
estimates needed to establish these hypotheses remain analytic obligations. -/
theorem edp079ContinuousWeakEquation_of_residual_limit
    (L ρ₀ ν γ ε κ c : ℝ)
    (Vprime : ℝ → ℝ)
    (uSeq utSeq uttSeq uxSeq uxxSeq uxtSeq : ℕ → ℝ → ℝ)
    (uLimit utLimit uttLimit uxLimit uxxLimit uxtLimit : ℝ → ℝ)
    (hResidualZero :
      ∀ (phi phix phixx : ℝ → ℝ),
        Tendsto
          (fun n =>
            edp079ContinuousWeakResidual L ρ₀ ν γ ε κ c Vprime
              (uSeq n) (utSeq n) (uttSeq n) (uxSeq n) (uxxSeq n) (uxtSeq n)
              phi phix phixx)
          atTop (𝓝 0))
    (hResidualConverges :
      ∀ (phi phix phixx : ℝ → ℝ),
        Tendsto
          (fun n =>
            edp079ContinuousWeakResidual L ρ₀ ν γ ε κ c Vprime
              (uSeq n) (utSeq n) (uttSeq n) (uxSeq n) (uxxSeq n) (uxtSeq n)
              phi phix phixx)
          atTop
          (𝓝
            (edp079ContinuousWeakResidual L ρ₀ ν γ ε κ c Vprime
              uLimit utLimit uttLimit uxLimit uxxLimit uxtLimit
              phi phix phixx))) :
    EDP079ContinuousWeakEquation L ρ₀ ν γ ε κ c Vprime
      uLimit utLimit uttLimit uxLimit uxxLimit uxtLimit := by
  intro phi phix phixx
  have hzero := hResidualZero phi phix phixx
  have hlimit := hResidualConverges phi phix phixx
  exact (tendsto_nhds_unique hzero hlimit).symm

/-- Galerkin residual convergence tested on each regular clamped test passes
to the continuous clamped weak formulation. The assumptions explicitly
include both eventual Galerkin annihilation in the limit and convergence of
the residual to that of the limiting fields. -/
theorem edp079ContinuousClampedWeakEquation_of_residual_limit
    (L ρ₀ ν γ ε κ c : ℝ)
    (Vprime : ℝ → ℝ)
    (uSeq utSeq uttSeq uxSeq uxxSeq uxtSeq : ℕ → ℝ → ℝ)
    (uLimit utLimit uttLimit uxLimit uxxLimit uxtLimit : ℝ → ℝ)
    (hResidualZero :
      ∀ Phi : EDP079RegularClampedTest L,
        Tendsto
          (fun n =>
            edp079ContinuousWeakResidual L ρ₀ ν γ ε κ c Vprime
              (uSeq n) (utSeq n) (uttSeq n) (uxSeq n) (uxxSeq n) (uxtSeq n)
              Phi.phi Phi.phix Phi.phixx)
          atTop (𝓝 0))
    (hResidualConverges :
      ∀ Phi : EDP079RegularClampedTest L,
        Tendsto
          (fun n =>
            edp079ContinuousWeakResidual L ρ₀ ν γ ε κ c Vprime
              (uSeq n) (utSeq n) (uttSeq n) (uxSeq n) (uxxSeq n) (uxtSeq n)
              Phi.phi Phi.phix Phi.phixx)
          atTop
          (𝓝
            (edp079ContinuousWeakResidual L ρ₀ ν γ ε κ c Vprime
              uLimit utLimit uttLimit uxLimit uxxLimit uxtLimit
              Phi.phi Phi.phix Phi.phixx))) :
    EDP079ContinuousClampedWeakEquation L ρ₀ ν γ ε κ c Vprime
      uLimit utLimit uttLimit uxLimit uxxLimit uxtLimit := by
  intro Phi
  have hzero := hResidualZero Phi
  have hlimit := hResidualConverges Phi
  exact (tendsto_nhds_unique hzero hlimit).symm

/-- Gauge equivalence is closed under limits whenever the transfer boundary
is continuous, so equality in the observable quotient survives subsequence
extraction. -/
theorem gaugeEquiv_limit_of_tendsto
    {C₀ C₁ C₂ : Type*}
    [NormedAddCommGroup C₀] [NormedSpace ℝ C₀]
    [NormedAddCommGroup C₁] [NormedSpace ℝ C₁]
    [AddCommGroup C₂] [Module ℝ C₂]
    (complex : TransferComplex ℝ C₀ C₁ C₂)
    (T U : ℕ → C₁) (TLimit ULimit : C₁)
    (hT : Tendsto T atTop (𝓝 TLimit))
    (hU : Tendsto U atTop (𝓝 ULimit))
    (hboundary : Continuous complex.boundary₁)
    (hGauge : ∀ n, GaugeEquiv complex (T n) (U n)) :
    GaugeEquiv complex TLimit ULimit := by
  apply (gaugeEquiv_iff_boundary_eq complex TLimit ULimit).2
  have hT' :
      Tendsto (fun n => complex.boundary₁ (T n)) atTop
        (𝓝 (complex.boundary₁ TLimit)) :=
    hboundary.continuousAt.tendsto.comp hT
  have hU' :
      Tendsto (fun n => complex.boundary₁ (U n)) atTop
        (𝓝 (complex.boundary₁ ULimit)) :=
    hboundary.continuousAt.tendsto.comp hU
  have hseq :
      (fun n => complex.boundary₁ (T n)) =
        fun n => complex.boundary₁ (U n) := by
    funext n
    exact (gaugeEquiv_iff_boundary_eq complex (T n) (U n)).1 (hGauge n)
  rw [hseq] at hT'
  exact tendsto_nhds_unique hT' hU'

end EDP079

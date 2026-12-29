module

public import MCDS.EDP079TransportResolventP10
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
public import Mathlib.Analysis.Normed.Module.RieszLemma
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Algebra.Module.LinearMap.Index
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic

@[expose] public section

open Filter MeasureTheory Topology

namespace EDP079

local instance (L : ℝ) (hL : 0 < L) :
    CompleteSpace (edp079H02CurvatureCompletion hL) :=
  edp079H02_curvatureCompletion_complete hL

/-- A complexification of a real Banach space, with the operator norm. -/
abbrev edp079Complexification (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ℂ →L[ℝ] E

noncomputable def edp079ComplexMultiplication (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.lsmul ℝ (E := ℂ) ℂ) z

noncomputable local instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    SMul ℂ (edp079Complexification E) :=
  ⟨fun z f => f.comp (edp079ComplexMultiplication z)⟩

noncomputable local instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Module ℂ (edp079Complexification E) := by
  apply Module.ofMinimalAxioms
  · intro z f g
    apply ContinuousLinearMap.ext
    intro w
    change (f + g) (z * w) = f (z * w) + g (z * w)
    rfl
  · intro z t f
    apply ContinuousLinearMap.ext
    intro w
    change f ((z + t) * w) = f (z * w) + f (t * w)
    rw [add_mul, map_add]
  · intro z t f
    apply ContinuousLinearMap.ext
    intro w
    change f ((z * t) * w) = f (t * (z * w))
    congr 1
    ring
  · intro f
    apply ContinuousLinearMap.ext
    intro w
    change f (1 * w) = f w
    rw [one_mul]

noncomputable local instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℂ (edp079Complexification E) := by
  constructor
  intro z f
  change ‖f.comp (edp079ComplexMultiplication z)‖ ≤ ‖z‖ * ‖f‖
  have hz : ‖edp079ComplexMultiplication z‖ ≤ ‖z‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro w
    change ‖z * w‖ ≤ ‖z‖ * ‖w‖
    rw [norm_mul]
  calc
    ‖f.comp (edp079ComplexMultiplication z)‖ ≤
        ‖f‖ * ‖edp079ComplexMultiplication z‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖f‖ * ‖z‖ := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
    _ = ‖z‖ * ‖f‖ := mul_comm _ _

local instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsScalarTower ℝ ℂ (edp079Complexification E) where
  smul_assoc a z f := by
    ext w
    change f ((a • z) * w) = a • f (z * w)
    rw [← map_smul]
    congr 1
    simp [Algebra.smul_def, mul_assoc]

/-- Extend a real operator by postcomposition. -/
noncomputable def edp079ComplexExtend {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (T : E →L[ℝ] E) :
    edp079Complexification E →L[ℂ] edp079Complexification E :=
  LinearMap.mkContinuous
    { toFun := fun f => T.comp f
      map_add' := by
        intro f g
        ext z
        simp
      map_smul' := by
        intro z f
        ext w
        rfl } ‖T‖ (fun f => ContinuousLinearMap.opNorm_comp_le T f)

noncomputable def edp079ComplexRebuild {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E × E →L[ℝ] edp079Complexification E :=
  ((ContinuousLinearMap.smulRightL ℝ ℂ E) Complex.reCLM).comp
      (ContinuousLinearMap.fst ℝ E E) +
    ((ContinuousLinearMap.smulRightL ℝ ℂ E) Complex.imCLM).comp
      (ContinuousLinearMap.snd ℝ E E)

/-- Real linear maps out of the complex plane are determined by `1` and `I`. -/
theorem edp079_complex_rebuild_eval {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : edp079Complexification E) :
    edp079ComplexRebuild (f 1, f Complex.I) = f := by
  ext z
  change z.re • f 1 + z.im • f Complex.I = f z
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  simp [Algebra.smul_def]

/-- Compactness is preserved by complexification. -/
theorem edp079_complex_extend_compact {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (T : E →L[ℝ] E)
    (hT : IsCompactOperator T.toLinearMap) :
    IsCompactOperator (edp079ComplexExtend T).toLinearMap := by
  let e1 : edp079Complexification E →L[ℝ] E := (ContinuousLinearMap.apply ℝ E) 1
  let ei : edp079Complexification E →L[ℝ] E := (ContinuousLinearMap.apply ℝ E) Complex.I
  have hc := edp079_compact_operator_prod (T.comp e1) (T.comp ei)
    (hT.comp_clm e1) (hT.comp_clm ei)
  have hr := hc.clm_comp (edp079ComplexRebuild (E := E))
  convert hr using 1
  ext f z
  change T (f z) = edp079ComplexRebuild (T (f 1), T (f Complex.I)) z
  exact (congrArg (fun g : edp079Complexification E => g z)
    (edp079_complex_rebuild_eval (T.comp f))).symm

/-- Real and imaginary parts of multiplication by `a + ib` after `T`. -/
noncomputable def edp079ComplexPairMap {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (a b : ℝ) : (E × E) →L[ℝ] (E × E) :=
  let fst := ContinuousLinearMap.fst ℝ E E
  let snd := ContinuousLinearMap.snd ℝ E E
  (a • (T.comp fst) - b • (T.comp snd)).prod
    (b • (T.comp fst) + a • (T.comp snd))

theorem edp079_complex_ext {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : edp079Complexification E} (h1 : f 1 = g 1)
    (hi : f Complex.I = g Complex.I) : f = g := by
  rw [← edp079_complex_rebuild_eval f, ← edp079_complex_rebuild_eval g, h1, hi]

/-- Fixed real-imaginary pairs give reciprocal eigenvalues of the
complexified operator. -/
theorem edp079_complex_pair_fixed_mem_spectrum {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E) (hT : IsCompactOperator T.toLinearMap)
    (z : ℂ) (hz : z ≠ 0) (x : E × E) (hx : x ≠ 0)
    (hfix : edp079ComplexPairMap T z.re z.im x = x) :
    z⁻¹ ∈ spectrum ℂ (edp079ComplexExtend T) := by
  let f : edp079Complexification E := edp079ComplexRebuild (x.1, -x.2)
  have hf1 : f 1 = x.1 := by simp [f, edp079ComplexRebuild]
  have hfi : f Complex.I = -x.2 := by simp [f, edp079ComplexRebuild]
  have hfz (w : ℂ) : f w = w.re • x.1 - w.im • x.2 := by
    change w.re • x.1 + w.im • (-x.2) = _
    simp [sub_eq_add_neg]
  have hf : f ≠ 0 := by
    intro h
    have h1 : x.1 = 0 := by simpa [h] using hf1.symm
    have hi : x.2 = 0 := by
      have : -x.2 = 0 := by simpa [h] using hfi.symm
      exact neg_eq_zero.mp this
    exact hx (Prod.ext h1 hi)
  have hfirst := congrArg Prod.fst hfix
  have hsecond := congrArg Prod.snd hfix
  change z.re • T x.1 - z.im • T x.2 = x.1 at hfirst
  change z.im • T x.1 + z.re • T x.2 = x.2 at hsecond
  have hscalar : z • edp079ComplexExtend T f = f := by
    apply edp079_complex_ext
    · change T (f (z * 1)) = f 1
      rw [mul_one, hfz, hf1, map_sub, map_smul, map_smul]
      exact hfirst
    · change T (f (z * Complex.I)) = f Complex.I
      rw [hfz, hfi]
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, add_zero, zero_sub, map_sub, map_smul, map_neg, neg_smul]
      rw [sub_eq_add_neg]
      rw [← neg_add]
      exact congrArg Neg.neg hsecond
  have he : edp079ComplexExtend T f = z⁻¹ • f := by
    have h := congrArg (fun v : edp079Complexification E => z⁻¹ • v) hscalar
    simpa [smul_smul, inv_mul_cancel₀ hz] using h
  have hev : Module.End.HasEigenvalue (edp079ComplexExtend T).toLinearMap z⁻¹ :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ((Module.End.hasEigenvector_iff).2 ⟨Module.End.mem_eigenspace_iff.mpr he, hf⟩)
  exact ((edp079_complex_extend_compact T hT).hasEigenvalue_iff_mem_spectrum
    (inv_ne_zero hz)).mp hev

theorem edp079_complex_pair_map_compact {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (a b : ℝ) (hT : IsCompactOperator T.toLinearMap) :
    IsCompactOperator (edp079ComplexPairMap T a b).toLinearMap := by
  let fst := ContinuousLinearMap.fst ℝ E E
  let snd := ContinuousLinearMap.snd ℝ E E
  have hfst := hT.comp_clm fst
  have hsnd := hT.comp_clm snd
  exact edp079_compact_operator_prod _ _
    ((hfst.smul a).sub (hsnd.smul b))
    ((hfst.smul b).add (hsnd.smul a))

/-- The diagonal action of a real operator on real-imaginary pairs. -/
noncomputable def edp079ComplexPairDiagonal {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) : (E × E) →L[ℝ] (E × E) :=
  (T.comp (ContinuousLinearMap.fst ℝ E E)).prod
    (T.comp (ContinuousLinearMap.snd ℝ E E))

theorem edp079_complex_pair_diagonal_compact {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (hT : IsCompactOperator T.toLinearMap) :
    IsCompactOperator (edp079ComplexPairDiagonal T).toLinearMap :=
  edp079_compact_operator_prod _ _
    (hT.comp_clm (ContinuousLinearMap.fst ℝ E E))
    (hT.comp_clm (ContinuousLinearMap.snd ℝ E E))

/-- The realified pencil commutes with the diagonal inverse. -/
theorem edp079_complex_pair_pencil_commutes {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E) (a b : ℝ) :
    Commute (1 - edp079ComplexPairMap (-B) a b) (edp079ComplexPairDiagonal B) := by
  change (1 - edp079ComplexPairMap (-B) a b) * edp079ComplexPairDiagonal B =
    edp079ComplexPairDiagonal B * (1 - edp079ComplexPairMap (-B) a b)
  apply ContinuousLinearMap.ext
  rintro ⟨x, y⟩
  apply Prod.ext <;>
    simp [edp079ComplexPairMap, edp079ComplexPairDiagonal, map_add, map_sub, map_smul]

/-- A chain transported through a commuting bounded inverse belongs to
the corresponding iterated kernel. -/
theorem edp079_commuting_chain_mem_kernel {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S D : E →L[ℝ] E) (hcomm : Commute S D) (x : ℕ → E)
    (hbase : S (x 0) = 0) (n : ℕ)
    (hstep : ∀ i < n, S (x (i + 1)) = D (x i)) :
    x n ∈ (S ^ (n + 1)).ker := by
  induction n with
  | zero => simpa using hbase
  | succ n ih =>
      have hn := ih (fun i hi => hstep i (by omega))
      have hs := hstep n (by omega)
      change (S ^ (n + 1 + 1)) (x (n + 1)) = 0
      rw [pow_succ]
      change (S ^ (n + 1)) (S (x (n + 1))) = 0
      rw [hs]
      have heq := (hcomm.pow_left (n + 1)).eq
      change (S ^ (n + 1)) (x n) = 0 at hn
      calc
        (S ^ (n + 1)) (D (x n)) = ((S ^ (n + 1)) * D) (x n) := rfl
        _ = (D * (S ^ (n + 1))) (x n) := by rw [heq]
        _ = 0 := by simp [hn]

/-- Chain inclusion specialized to real-imaginary pairs. -/
theorem edp079_complex_pair_chain_mem_kernel {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E) (a b : ℝ) (x : ℕ → E × E)
    (hbase : edp079ComplexPairMap (-B) a b (x 0) = x 0)
    (n : ℕ) (hstep : ∀ i < n,
      (1 - edp079ComplexPairMap (-B) a b) (x (i + 1)) =
        -(edp079ComplexPairDiagonal B (x i))) :
    x n ∈ ((1 - edp079ComplexPairMap (-B) a b) ^ (n + 1)).ker := by
  refine edp079_commuting_chain_mem_kernel _ (-(edp079ComplexPairDiagonal B))
    (edp079_complex_pair_pencil_commutes B a b).neg_right x ?_ n ?_
  · change x 0 - edp079ComplexPairMap (-B) a b (x 0) = 0
    exact sub_eq_zero.mpr hbase.symm
  · intro i hi
    simpa only [neg_apply] using hstep i hi

/-- Candidate resolvent, constructed only when the bounded pencil is bijective. -/
noncomputable def edp079ComplexPairResolvent {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (B : E →L[ℝ] E) (a b : ℝ)
    (hbij : Function.Bijective
      (ContinuousLinearMap.id ℝ (E × E) - edp079ComplexPairMap (-B) a b)) :
    (E × E) →L[ℝ] (E × E) :=
  (ContinuousLinearEquiv.ofBijective
    (ContinuousLinearMap.id ℝ (E × E) - edp079ComplexPairMap (-B) a b)
    (LinearMap.ker_eq_bot.mpr hbij.injective)
    (LinearMap.range_eq_top.mpr hbij.surjective)).symm.toContinuousLinearMap.comp
      (edp079ComplexPairDiagonal B)

theorem edp079_complex_pair_resolvent_compact {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (B : E →L[ℝ] E) (a b : ℝ) (hB : IsCompactOperator B.toLinearMap)
    (hbij : Function.Bijective
      (ContinuousLinearMap.id ℝ (E × E) - edp079ComplexPairMap (-B) a b)) :
    IsCompactOperator (edp079ComplexPairResolvent B a b hbij).toLinearMap := by
  change IsCompactOperator
    ((ContinuousLinearEquiv.ofBijective
      (ContinuousLinearMap.id ℝ (E × E) - edp079ComplexPairMap (-B) a b)
      (LinearMap.ker_eq_bot.mpr hbij.injective)
      (LinearMap.range_eq_top.mpr hbij.surjective)).symm.toContinuousLinearMap ∘
        edp079ComplexPairDiagonal B)
  exact (edp079_complex_pair_diagonal_compact B hB).clm_comp _

theorem edp079_complex_pair_resolvent_equation {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (B : E →L[ℝ] E) (a b : ℝ)
    (hbij : Function.Bijective
      (ContinuousLinearMap.id ℝ (E × E) - edp079ComplexPairMap (-B) a b))
    (f : E × E) :
    (ContinuousLinearMap.id ℝ (E × E) - edp079ComplexPairMap (-B) a b)
      (edp079ComplexPairResolvent B a b hbij f) = (B f.1, B f.2) := by
  let e := ContinuousLinearEquiv.ofBijective
    (ContinuousLinearMap.id ℝ (E × E) - edp079ComplexPairMap (-B) a b)
    (LinearMap.ker_eq_bot.mpr hbij.injective)
    (LinearMap.range_eq_top.mpr hbij.surjective)
  change e (e.symm (edp079ComplexPairDiagonal B f)) = edp079ComplexPairDiagonal B f
  exact e.apply_symm_apply _

/-- The fixed-point space of a compact map is finite dimensional. -/
theorem edp079_compact_fixed_space_finite {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E) (hT : IsCompactOperator T.toLinearMap) :
    FiniteDimensional ℝ ((ContinuousLinearMap.id ℝ E - T).ker) := by
  let V := (ContinuousLinearMap.id ℝ E - T).ker
  have hclosed : IsClosed (V : Set E) := (ContinuousLinearMap.id ℝ E - T).isClosed_ker
  have hfixed (x : V) : T x = x := by
    have h := x.property
    change (ContinuousLinearMap.id ℝ E - T) x = 0 at h
    simpa using (sub_eq_zero.mp h).symm
  have hmem (x : V) : T x ∈ V := by rw [hfixed]; exact x.property
  have hc := (hT.comp_clm V.subtypeL).codRestrict hmem hclosed
  change IsCompactOperator (Set.codRestrict (T ∘ V.subtypeL) V hmem) at hc
  have heq : Set.codRestrict (T ∘ V.subtypeL) V hmem = id := by
    funext x
    apply Subtype.ext
    exact hfixed x
  rw [heq] at hc
  exact FiniteDimensional.of_isCompactOperator_id hc

/-- Every power of the identity-minus-compact pencil differs from the
identity by a compact operator. -/
theorem edp079_compact_power_deviation {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (hT : IsCompactOperator T.toLinearMap) (n : ℕ) :
    IsCompactOperator ((1 - (1 - T) ^ n : E →L[ℝ] E).toLinearMap) := by
  induction n with
  | zero =>
      simp only [pow_zero, sub_self, ContinuousLinearMap.toLinearMap_zero]
      exact isCompactOperator_zero
  | succ n ih =>
      have hcomp : IsCompactOperator (T * (1 - T) ^ n).toLinearMap := by
        change IsCompactOperator ((T : E → E) ∘ ((1 - T) ^ n : E →L[ℝ] E))
        exact hT.comp_clm ((1 - T) ^ n)
      have heq : (1 - (1 - T) ^ (n + 1) : E →L[ℝ] E) =
          (1 - (1 - T) ^ n) + T * (1 - T) ^ n := by
        rw [pow_succ']
        noncomm_ring
      rw [heq]
      exact ih.add hcomp

/-- Every fixed-order generalized eigenspace of a compact operator is finite
dimensional, independently of any kernel-stabilization hypothesis. -/
theorem edp079_compact_iterated_kernel_finite {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E) (hT : IsCompactOperator T.toLinearMap) (n : ℕ) :
    FiniteDimensional ℝ (((1 - T) ^ n : E →L[ℝ] E).ker) := by
  have h := edp079_compact_fixed_space_finite
    (1 - (1 - T) ^ n) (edp079_compact_power_deviation T hT n)
  have heq : ContinuousLinearMap.id ℝ E - (1 - (1 - T) ^ n) = (1 - T) ^ n := by
    rw [← ContinuousLinearMap.one_def]
    abel
  rw [heq] at h
  exact h

/-- The kernels of an identity-minus-compact map eventually stabilize. -/
theorem edp079_compact_iterated_kernel_stabilizes {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E) (hT : IsCompactOperator T.toLinearMap) :
    ∃ n : ℕ, (((1 - T) ^ n : E →L[ℝ] E).ker) =
      (((1 - T) ^ (n + 1) : E →L[ℝ] E).ker) := by
  let S : E →L[ℝ] E := 1 - T
  let K (n : ℕ) : Submodule ℝ E := (S.toLinearMap ^ n).ker
  have hmono : Monotone K := S.toLinearMap.iterateKer.monotone
  have hclosed (n : ℕ) : IsClosed (K n : Set E) := by
    change IsClosed (((S.toLinearMap ^ n).ker : Submodule ℝ E) : Set E)
    rw [← ContinuousLinearMap.toLinearMap_pow]
    exact (S ^ n).isClosed_ker
  by_contra hn
  have hneq (n : ℕ) : K n ≠ K (n + 1) := by
    intro heq
    apply hn
    refine ⟨n, ?_⟩
    simpa only [K, S, ContinuousLinearMap.toLinearMap_pow] using heq
  have hstrict (n : ℕ) : K n < K (n + 1) :=
    lt_of_le_of_ne (hmono (Nat.le_succ n)) (hneq n)
  have hex (n : ℕ) : ∃ x ∈ K (n + 1), ‖x‖ ≤ 3 ∧
      ∀ y ∈ K n, 1 ≤ ‖x - y‖ := by
    have hsub : IsClosed (((K n).comap (K (n + 1)).subtype :
        Submodule ℝ (K (n + 1))) : Set (K (n + 1))) := by
      simpa using! (hclosed n).preimage_val
    obtain ⟨x, hx, hxn⟩ := IsConcreteLE.exists_of_lt (hstrict n)
    have hproper : ∃ z : K (n + 1), z ∉ (K n).comap (K (n + 1)).subtype :=
      ⟨⟨x, hx⟩, hxn⟩
    obtain ⟨⟨z, hz⟩, hbound, hfar⟩ :=
      riesz_lemma_of_norm_lt (c := (2 : ℝ)) (by norm_num)
        (R := 3) (by norm_num) hsub hproper
    refine ⟨z, hz, hbound, ?_⟩
    intro y hy
    have hy' : y ∈ K (n + 1) := hmono (Nat.le_succ n) hy
    exact hfar ⟨y, hy'⟩ hy
  choose x hxK hxbound hxfar using hex
  have hS (n : ℕ) : S (x n) ∈ K n := by
    have h := hxK n
    change (S.toLinearMap ^ (n + 1)) (x n) = 0 at h
    change (S.toLinearMap ^ n) (S (x n)) = 0
    rw [pow_succ, Module.End.mul_apply] at h
    exact h
  have hsep : Pairwise fun m n => 1 ≤ ‖T (x m) - T (x n)‖ := by
    have : Std.Symm (fun m n => 1 ≤ ‖T (x m) - T (x n)‖) := by
      grind [symm_def, norm_sub_rev]
    apply Pairwise.of_lt
    intro m n hmn
    have hy : x m + S (x n) - S (x m) ∈ K n := by
      apply Submodule.sub_mem
      · exact Submodule.add_mem _ (hmono (by omega : m + 1 ≤ n) (hxK m)) (hS n)
      · exact hmono (Nat.le_of_lt hmn) (hS m)
    have hfar := hxfar n (x m + S (x n) - S (x m)) hy
    have heq : T (x n) - T (x m) =
        x n - (x m + S (x n) - S (x m)) := by
      dsimp [S]
      simp only [sub_apply, one_apply_eq_self]
      abel
    have hrev : 1 ≤ ‖T (x n) - T (x m)‖ := by rw [heq]; exact hfar
    simpa only [norm_sub_rev] using hrev
  obtain ⟨Q, hQ, hQT⟩ := hT.image_closedBall_subset_compact 3
  obtain ⟨y, hy, φ, hφ, hφy⟩ := hQ.tendsto_subseq
    (x := fun n => T (x n)) (fun n => hQT ⟨x n, by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hxbound n, rfl⟩)
  have hcauchy := hφy.cauchySeq
  rw [Metric.cauchySeq_iff'] at hcauchy
  obtain ⟨N, hN⟩ := hcauchy 1 zero_lt_one
  have hlt : ‖T (x (φ (N + 1))) - T (x (φ N))‖ < 1 := by
    simpa [dist_eq_norm_sub] using hN (N + 1)
  exact hlt.not_ge (hsep (hφ.injective.ne (by omega)))

/-- A positive stabilization index contains every generalized eigenvector,
and its kernel is finite dimensional. -/
theorem edp079_compact_generalized_kernel_finite {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E) (hT : IsCompactOperator T.toLinearMap) :
    ∃ N : ℕ, 0 < N ∧
      (((1 - T) ^ N : E →L[ℝ] E).ker) =
        (((1 - T) ^ (N + 1) : E →L[ℝ] E).ker) ∧
      (∀ m : ℕ, (((1 - T) ^ m : E →L[ℝ] E).ker) ≤
        (((1 - T) ^ N : E →L[ℝ] E).ker)) ∧
      FiniteDimensional ℝ (((1 - T) ^ N : E →L[ℝ] E).ker) := by
  let S : E →L[ℝ] E := 1 - T
  let F : E →ₗ[ℝ] E := S.toLinearMap
  obtain ⟨n, hn⟩ := edp079_compact_iterated_kernel_stabilizes T hT
  have hn' : (F ^ n).ker = (F ^ (n + 1)).ker := by
    simpa only [F, S, ← ContinuousLinearMap.toLinearMap_pow] using hn
  have hstable (m : ℕ) : (F ^ n).ker = (F ^ (n + m)).ker :=
    Module.End.ker_pow_constant hn' m
  have hnext : (F ^ (n + 1)).ker = (F ^ (n + 1 + 1)).ker := by
    simpa only [Nat.add_assoc, Nat.reduceAdd] using (hstable 1).symm.trans (hstable 2)
  have hcontain (m : ℕ) : (F ^ m).ker ≤ (F ^ (n + 1)).ker := by
    by_cases hmn : m ≤ n
    · exact F.iterateKer.monotone (by omega : m ≤ n + 1)
    · have hnm : n ≤ m := by omega
      have heq : (F ^ m).ker = (F ^ n).ker := by
        nth_rewrite 1 [← Nat.add_sub_of_le hnm]
        exact (hstable (m - n)).symm
      rw [heq, hstable 1]
  refine ⟨n + 1, by omega, ?_, ?_, edp079_compact_iterated_kernel_finite T hT (n + 1)⟩
  · simpa only [F, S, ← ContinuousLinearMap.toLinearMap_pow] using hnext
  · intro m
    simpa only [F, S, ← ContinuousLinearMap.toLinearMap_pow] using hcontain m

/-- The union of the iterated kernels is itself one finite-dimensional
kernel, rather than merely a union of finite-dimensional spaces. -/
theorem edp079_compact_generalized_kernel_iSup {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E) (hT : IsCompactOperator T.toLinearMap) :
    ∃ N : ℕ, 0 < N ∧
      (⨆ m : ℕ, (((1 - T) ^ m : E →L[ℝ] E).ker)) =
        (((1 - T) ^ N : E →L[ℝ] E).ker) ∧
      FiniteDimensional ℝ (((1 - T) ^ N : E →L[ℝ] E).ker) := by
  obtain ⟨N, hN, _, hcontain, hfinite⟩ :=
    edp079_compact_generalized_kernel_finite T hT
  refine ⟨N, hN, ?_, hfinite⟩
  exact le_antisymm (iSup_le hcontain)
    (le_iSup (fun m : ℕ => (((1 - T) ^ m : E →L[ℝ] E).ker)) N)

/-- The operator induced on a quotient by an invariant subspace. -/
noncomputable def edp079InvariantQuotientMap {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (K : Submodule ℝ E) (hK : ∀ x ∈ K, T x ∈ K) :
    (E ⧸ K) →L[ℝ] (E ⧸ K) :=
  K.liftQL (K.mkQL.comp T) (by
    intro x hx
    change (Submodule.Quotient.mk (T x) : E ⧸ K) = 0
    simpa using hK x hx)

theorem edp079_invariant_quotient_map_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (K : Submodule ℝ E) (hK : ∀ x ∈ K, T x ∈ K) (x : E) :
    edp079InvariantQuotientMap T K hK (K.mkQL x) = K.mkQL (T x) := rfl

/-- Compactness descends to a quotient by a closed invariant subspace. -/
theorem edp079_compact_invariant_quotient {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (hT : IsCompactOperator T.toLinearMap)
    (K : Submodule ℝ E) (hclosed : IsClosed (K : Set E))
    (hK : ∀ x ∈ K, T x ∈ K) :
    IsCompactOperator (edp079InvariantQuotientMap T K hK).toLinearMap := by
  let : IsClosed (K : Set E) := hclosed
  obtain ⟨Q, hQ, hQT⟩ := hT.image_closedBall_subset_compact 2
  apply (isCompactOperator_iff_image_closedBall_subset_compact
    (edp079InvariantQuotientMap T K hK).toLinearMap zero_lt_one).2
  refine ⟨K.mkQL '' Q, hQ.image K.mkQL.continuous, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨x, hx, hxnorm⟩ := Submodule.Quotient.norm_mk_lt q (ε := 1) zero_lt_one
  have hqnorm : ‖q‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hq
  have hxnorm' : ‖x‖ ≤ 2 := by linarith
  refine ⟨T x, hQT ⟨x, ?_, rfl⟩, ?_⟩
  · simpa [Metric.mem_closedBall, dist_eq_norm] using hxnorm'
  · change K.mkQL (T x) = edp079InvariantQuotientMap T K hK q
    rw [← hx]
    exact (edp079_invariant_quotient_map_apply T K hK x).symm

/-- If the pencil is injective modulo an invariant closed subspace, the
compact Fredholm alternative makes it bijective on the quotient. -/
theorem edp079_compact_quotient_pencil_bijective {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E) (hT : IsCompactOperator T.toLinearMap)
    (K : Submodule ℝ E) (hclosed : IsClosed (K : Set E))
    (hK : ∀ x ∈ K, T x ∈ K)
    (hpre : ∀ x : E, x - T x ∈ K → x ∈ K) :
    Function.Bijective (ContinuousLinearMap.id ℝ (E ⧸ K) -
      edp079InvariantQuotientMap T K hK) := by
  let : IsClosed (K : Set E) := hclosed
  let U := edp079InvariantQuotientMap T K hK
  let A := ContinuousLinearMap.id ℝ (E ⧸ K) - U
  have hU : IsCompactOperator U.toLinearMap :=
    edp079_compact_invariant_quotient T hT K hclosed hK
  have hinj : Function.Injective A := by
    apply (LinearMap.ker_eq_bot).mp
    apply le_antisymm
    · intro q hq
      obtain ⟨x, hx⟩ := K.mkQ_surjective q
      subst q
      have hzero : K.mkQL (x - T x) = 0 := by
        have hq' : A (K.mkQL x) = 0 := hq
        simpa only [A, U, sub_apply, ContinuousLinearMap.id_apply,
          edp079_invariant_quotient_map_apply, map_sub] using hq'
      have hmem : x - T x ∈ K := by
        change (Submodule.Quotient.mk (x - T x) : E ⧸ K) = 0 at hzero
        exact (Submodule.Quotient.mk_eq_zero K).mp hzero
      have hxmem := hpre x hmem
      change K.mkQL x = 0
      simpa using hxmem
    · exact bot_le
  rcases hU.hasEigenvalue_or_mem_resolventSet (μ := (1 : ℝ)) one_ne_zero with he | hr
  · obtain ⟨x, hx⟩ := he.exists_hasEigenvector
    have hfixed := Module.End.mem_eigenspace_iff.mp
      (Module.End.hasEigenvector_iff.mp hx).1
    have hn := (Module.End.hasEigenvector_iff.mp hx).2
    have hz : A x = A 0 := by
      rw [map_zero]
      change x - U x = 0
      simpa using (sub_eq_zero.mpr (by simpa using hfixed.symm))
    exact False.elim (hn (hinj hz))
  · rw [spectrum.mem_resolventSet_iff,
      ContinuousLinearMap.isUnit_iff_bijective] at hr
    simpa only [map_one, ContinuousLinearMap.one_def] using hr

/-- At a stabilizing power, the pencil is invertible modulo its generalized
kernel. -/
theorem edp079_compact_stable_kernel_quotient_bijective {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E) (hT : IsCompactOperator T.toLinearMap) (N : ℕ)
    (hstable : (((1 - T) ^ N : E →L[ℝ] E).ker) =
      (((1 - T) ^ (N + 1) : E →L[ℝ] E).ker)) :
    ∃ hK : ∀ x ∈ (((1 - T) ^ N : E →L[ℝ] E).ker),
      T x ∈ (((1 - T) ^ N : E →L[ℝ] E).ker),
      Function.Bijective (ContinuousLinearMap.id ℝ
        (E ⧸ (((1 - T) ^ N : E →L[ℝ] E).ker)) -
        edp079InvariantQuotientMap T (((1 - T) ^ N : E →L[ℝ] E).ker) hK) := by
  let S : E →L[ℝ] E := 1 - T
  let K : Submodule ℝ E := (S ^ N).ker
  have hS (x : E) (hx : x ∈ K) : S x ∈ K := by
    change (S ^ N) (S x) = 0
    have hx' : (S ^ N) x = 0 := hx
    have hcomm : (S ^ N) * S = S * (S ^ N) := (Commute.self_pow S N).eq.symm
    calc
      (S ^ N) (S x) = ((S ^ N) * S) x := rfl
      _ = (S * (S ^ N)) x := by rw [hcomm]
      _ = 0 := by simp [hx']
  have hK : ∀ x ∈ K, T x ∈ K := by
    intro x hx
    have h := K.sub_mem hx (hS x hx)
    simpa [S] using h
  have hpre : ∀ x : E, x - T x ∈ K → x ∈ K := by
    intro x hx
    have hx' : S x ∈ K := by simpa [S] using hx
    have hpow : x ∈ (S ^ (N + 1)).ker := by
      change (S ^ (N + 1)) x = 0
      rw [pow_succ]
      exact hx'
    change x ∈ (((1 - T) ^ N : E →L[ℝ] E).ker)
    rw [hstable]
    exact hpow
  exact ⟨hK, edp079_compact_quotient_pencil_bijective T hT K
    (S ^ N).isClosed_ker hK hpre⟩

/-- A finite-dimensional invariant subspace with an invertible induced
quotient map leaves an endomorphism with index zero. -/
theorem edp079_index_zero_of_finite_invariant_quotient {E : Type*}
    [AddCommGroup E] [Module ℝ E] (S : E →ₗ[ℝ] E)
    (K : Submodule ℝ E) [FiniteDimensional ℝ K]
    [FiniteDimensional ℝ S.ker] (A : (E ⧸ K) →ₗ[ℝ] (E ⧸ K))
    (hA : Function.Bijective A)
    (hcomm : K.mkQ ∘ₗ S = A ∘ₗ K.mkQ) :
    FiniteDimensional ℝ (E ⧸ S.range) ∧ S.index = 0 := by
  let q := S.range.mkQ
  let f : K →ₗ[ℝ] (E ⧸ S.range) := q ∘ₗ K.subtype
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨x, rfl⟩ := S.range.mkQ_surjective z
    obtain ⟨y, hy⟩ := hA.surjective (K.mkQ x)
    obtain ⟨v, rfl⟩ := K.mkQ_surjective y
    have hq : K.mkQ (S v) = K.mkQ x := by
      rw [← hy]
      exact LinearMap.congr_fun hcomm v
    have hk : x - S v ∈ K := by
      apply (Submodule.Quotient.eq K).mp
      exact hq.symm
    refine ⟨⟨x - S v, hk⟩, ?_⟩
    change S.range.mkQ (x - S v) = S.range.mkQ x
    simp
  let : FiniteDimensional ℝ (E ⧸ S.range) :=
    FiniteDimensional.of_surjective f hf
  let : FiniteDimensional ℝ K.mkQ.ker := by
    rw [Submodule.ker_mkQ]
    infer_instance
  let : FiniteDimensional ℝ ((E ⧸ K) ⧸ K.mkQ.range) := by
    rw [LinearMap.range_eq_top.mpr K.mkQ_surjective]
    infer_instance
  let : FiniteDimensional ℝ A.ker := by
    rw [LinearMap.ker_eq_bot.mpr hA.injective]
    infer_instance
  let : FiniteDimensional ℝ ((E ⧸ K) ⧸ A.range) := by
    rw [LinearMap.range_eq_top.mpr hA.surjective]
    infer_instance
  have hl := LinearMap.index_comp K.mkQ S
  have hr := LinearMap.index_comp A K.mkQ
  rw [hcomm] at hl
  rw [hr, LinearMap.index_of_bijective hA] at hl
  exact ⟨inferInstance, by omega⟩

/-- The kernel and cokernel of an identity-minus-compact map have equal
finite dimensions. -/
theorem edp079_compact_pencil_index_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E) (hT : IsCompactOperator T.toLinearMap) :
    FiniteDimensional ℝ (E ⧸ (1 - T).range) ∧
      Module.finrank ℝ (1 - T).ker =
        Module.finrank ℝ (E ⧸ (1 - T).range) := by
  obtain ⟨N, _, hstable, _, hfinite⟩ :=
    edp079_compact_generalized_kernel_finite T hT
  let K := ((1 - T) ^ N).ker
  let : FiniteDimensional ℝ K := hfinite
  let : FiniteDimensional ℝ (1 - T).ker :=
    edp079_compact_fixed_space_finite T hT
  obtain ⟨hK, hbij⟩ := edp079_compact_stable_kernel_quotient_bijective T hT N hstable
  let A := ContinuousLinearMap.id ℝ (E ⧸ K) - edp079InvariantQuotientMap T K hK
  have hcomm : K.mkQ ∘ₗ (1 - T).toLinearMap = A.toLinearMap ∘ₗ K.mkQ := by
    ext x
    change K.mkQL (x - T x) = A (K.mkQL x)
    simp only [A, sub_apply, ContinuousLinearMap.id_apply,
      edp079_invariant_quotient_map_apply, map_sub]
  obtain ⟨hfd, hindex⟩ :=
    edp079_index_zero_of_finite_invariant_quotient
      (1 - T).toLinearMap K A.toLinearMap hbij hcomm
  refine ⟨hfd, ?_⟩
  rw [LinearMap.index_eq_finrank_sub] at hindex
  exact_mod_cast sub_eq_zero.mp hindex

/-- A stable kernel with invertible quotient yields a closed range for the
corresponding power. -/
theorem edp079_stable_power_closed_range {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (S : E →L[ℝ] E) (N : ℕ)
    (K : Submodule ℝ E) (hK : K = (S ^ N).ker)
    (A : (E ⧸ K) →L[ℝ] (E ⧸ K))
    (hbij : Function.Bijective A)
    (hcomm : ∀ x : E, K.mkQL (S x) = A (K.mkQL x)) :
    IsClosed (((S ^ N).range : Submodule ℝ E) : Set E) := by
  let : IsClosed (K : Set E) := by rw [hK]; exact (S ^ N).isClosed_ker
  let V : (E ⧸ K) →L[ℝ] E := K.liftQL (S ^ N) (by rw [hK])
  have hV (x : E) : V (K.mkQL x) = (S ^ N) x := rfl
  have hpow (n : ℕ) (x : E) : K.mkQL ((S ^ n) x) = (A ^ n) (K.mkQL x) := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ', pow_succ']
        change K.mkQL (S ((S ^ n) x)) = A ((A ^ n) (K.mkQL x))
        rw [hcomm, ih]
  have heq : K.mkQL.comp V = A ^ N := by
    apply ContinuousLinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := K.mkQ_surjective q
    change K.mkQL (V (K.mkQL x)) = (A ^ N) (K.mkQL x)
    rw [hV, hpow]
  have hpowbij : Function.Bijective (K.mkQL.comp V) := by
    rw [heq]
    apply ContinuousLinearMap.isUnit_iff_bijective.mp
    exact IsUnit.pow N (ContinuousLinearMap.isUnit_iff_bijective.mpr hbij)
  let e := ContinuousLinearEquiv.ofBijective (K.mkQL.comp V)
    (LinearMap.ker_eq_bot.mpr hpowbij.injective)
    (LinearMap.range_eq_top.mpr hpowbij.surjective)
  have hleft : Function.LeftInverse (e.symm.toContinuousLinearMap.comp K.mkQL) V := by
    intro q
    exact e.symm_apply_apply q
  have hclosed : IsClosed (Set.range V) :=
    (hleft.isClosedEmbedding
      (e.symm.toContinuousLinearMap.comp K.mkQL).continuous V.continuous).isClosed_range
  have hrange : Set.range V = Set.range (S ^ N) := by
    ext y
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨x, rfl⟩ := K.mkQ_surjective q
      exact ⟨x, hV x⟩
    · rintro ⟨x, rfl⟩
      exact ⟨K.mkQL x, (hV x).symm⟩
  rw [hrange] at hclosed
  exact hclosed

/-- Every identity-minus-compact map on a real Banach space has closed
range. -/
theorem edp079_compact_pencil_closed_range {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E) (hT : IsCompactOperator T.toLinearMap) :
    IsClosed (((1 - T).range : Submodule ℝ E) : Set E) := by
  obtain ⟨N, hN, hstable, _, _⟩ := edp079_compact_generalized_kernel_finite T hT
  let S : E →L[ℝ] E := 1 - T
  let K := (S ^ N).ker
  obtain ⟨hK, hbij⟩ := edp079_compact_stable_kernel_quotient_bijective T hT N hstable
  let A := ContinuousLinearMap.id ℝ (E ⧸ K) - edp079InvariantQuotientMap T K hK
  have hcomm (x : E) : K.mkQL (S x) = A (K.mkQL x) := by
    simp only [S, A, sub_apply, one_apply_eq_self, ContinuousLinearMap.id_apply,
      edp079_invariant_quotient_map_apply, map_sub]
  have hclosed := edp079_stable_power_closed_range S N K rfl A hbij hcomm
  have hfinite := (edp079_compact_pencil_index_zero
    (1 - S ^ N) (edp079_compact_power_deviation T hT N)).1
  have hcancel : (1 - (1 - S ^ N) : E →L[ℝ] E) = S ^ N := by abel
  rw [hcancel] at hfinite
  let : FiniteDimensional ℝ (E ⧸ (S ^ N).range) := hfinite
  apply Submodule.isClosed_mono_of_finiteDimensional_quotient hclosed
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  rintro y ⟨x, rfl⟩
  refine ⟨(S ^ n) x, ?_⟩
  rw [pow_succ']
  rfl

/-- The identity minus a compact map is Fredholm with index zero. -/
theorem edp079_compact_pencil_fredholm_index_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E) (hT : IsCompactOperator T.toLinearMap) :
    (1 - T).IsFredholm ∧ (1 - T).toLinearMap.index = 0 := by
  let S : E →L[ℝ] E := 1 - T
  have hclosed : IsClosed (S.range : Set E) := edp079_compact_pencil_closed_range T hT
  let : FiniteDimensional ℝ S.ker := edp079_compact_fixed_space_finite T hT
  obtain ⟨hfinite, heq⟩ := edp079_compact_pencil_index_zero T hT
  let : FiniteDimensional ℝ (E ⧸ S.range) := hfinite
  let : CompleteSpace S.range := hclosed.completeSpace_coe
  have hsurj : Function.Surjective S.rangeRestrict := by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  have hstrict : IsStrictMap S := by
    apply (LinearMap.isStrictMap_iff_isOpenQuotientMap_rangeRestrict).mpr
    exact ⟨hsurj, S.rangeRestrict.continuous, S.rangeRestrict.isOpenMap hsurj⟩
  refine ⟨⟨hstrict, hclosed, inferInstance, inferInstance,
    Submodule.ClosedComplemented.of_finiteDimensional S.ker⟩, ?_⟩
  rw [LinearMap.index_eq_finrank_sub]
  exact sub_eq_zero.mpr (congrArg (fun n : ℕ => (n : ℤ)) heq)

/-- Eigenvalues of a compact complex operator cannot form an injective
sequence uniformly separated from zero. -/
theorem edp079_compact_distinct_eigenvalues_not_bounded_below {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) (hT : IsCompactOperator T.toLinearMap)
    (μ : ℕ → ℂ) (hμ : Function.Injective μ)
    (hev : ∀ n, Module.End.HasEigenvalue T.toLinearMap (μ n))
    (ε : ℝ) (hε : 0 < ε) :
    ¬ ∀ n, ε ≤ ‖μ n‖ := by
  intro hlower
  choose v hv using fun n => (hev n).exists_hasEigenvector
  have hvind : LinearIndependent ℂ v :=
    Module.End.eigenvectors_linearIndependent' T.toLinearMap μ hμ v hv
  have hveq (n : ℕ) : T (v n) = μ n • v n :=
    Module.End.mem_eigenspace_iff.mp (Module.End.hasEigenvector_iff.mp (hv n)).1
  let V (n : ℕ) : Submodule ℂ E := Submodule.span ℂ (v '' {i | i < n})
  have hfinite (n : ℕ) : FiniteDimensional ℂ (V n) :=
    FiniteDimensional.span_of_finite ℂ ((Set.finite_lt_nat n).image v)
  have hclosed (n : ℕ) : IsClosed (V n : Set E) := by
    let : FiniteDimensional ℂ (V n) := hfinite n
    exact (V n).closed_of_finiteDimensional
  have hmono : Monotone V := by
    intro m n hmn
    apply Submodule.span_mono
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨i, lt_of_lt_of_le hi hmn, rfl⟩
  have hvnot (n : ℕ) : v n ∉ V n := by
    apply fun h => hvind.notMem_span n ((Submodule.span_mono ?_) h)
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨i, by simpa using (ne_of_lt hi), rfl⟩
  have hnext (n : ℕ) : v n ∈ V (n + 1) :=
    Submodule.subset_span ⟨n, by simp, rfl⟩
  have hex (n : ℕ) : ∃ x ∈ V (n + 1), ‖x‖ ≤ 3 ∧
      ∀ y ∈ V n, 1 ≤ ‖x - y‖ := by
    have hsub : IsClosed (((V n).comap (V (n + 1)).subtype :
        Submodule ℂ (V (n + 1))) : Set (V (n + 1))) := by
      simpa using! (hclosed n).preimage_val
    have hproper : ∃ z : V (n + 1), z ∉ (V n).comap (V (n + 1)).subtype :=
      ⟨⟨v n, hnext n⟩, hvnot n⟩
    obtain ⟨⟨z, hz⟩, hbound, hfar⟩ :=
      riesz_lemma_of_norm_lt (c := (2 : ℂ)) (by norm_num)
        (R := 3) (by norm_num) hsub hproper
    refine ⟨z, hz, hbound, ?_⟩
    intro y hy
    exact hfar ⟨y, hmono (Nat.le_succ n) hy⟩ hy
  choose x hxV hxbound hxfar using hex
  have hdiff (n : ℕ) (y : E) (hy : y ∈ V (n + 1)) :
      T y - μ n • y ∈ V n := by
    apply Submodule.span_induction (p := fun y _ => T y - μ n • y ∈ V n) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨i, hi, rfl⟩
      change i < n + 1 at hi
      by_cases hin : i = n
      · subst i
        simp [hveq]
      · have hi' : i < n := by omega
        rw [hveq, ← sub_smul]
        exact (V n).smul_mem _ (Submodule.subset_span ⟨i, hi', rfl⟩)
    · simp
    · intro u v _ _ hu hv'
      simpa only [map_add, smul_add, add_sub_add_comm] using (V n).add_mem hu hv'
    · intro a u _ hu
      simpa only [map_smul, smul_sub, smul_smul, mul_comm] using (V n).smul_mem a hu
  have hmap (n : ℕ) : T (x n) ∈ V (n + 1) := by
    have hd := hdiff n (x n) (hxV n)
    have := (V (n + 1)).add_mem (hmono (Nat.le_succ n) hd)
      ((V (n + 1)).smul_mem (μ n) (hxV n))
    simpa using this
  have hsep : Pairwise fun m n => ε ≤ ‖T (x m) - T (x n)‖ := by
    have : Std.Symm (fun m n => ε ≤ ‖T (x m) - T (x n)‖) := by
      grind [symm_def, norm_sub_rev]
    apply Pairwise.of_lt
    intro m n hmn
    have hne : μ n ≠ 0 := by
      intro hz
      have := hlower n
      simp [hz] at this
      linarith
    let y := (μ n)⁻¹ • (T (x m) - (T (x n) - μ n • x n))
    have hymem : y ∈ V n := by
      apply (V n).smul_mem
      exact (V n).sub_mem (hmono (by omega : m + 1 ≤ n) (hmap m))
        (hdiff n (x n) (hxV n))
    have hfar := hxfar n y hymem
    have hid : T (x n) - T (x m) = μ n • (x n - y) := by
      have hy : μ n • y = T (x m) - (T (x n) - μ n • x n) := by
        dsimp [y]
        rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
      rw [smul_sub, hy]
      abel
    have hn : ε ≤ ‖T (x n) - T (x m)‖ := by
      rw [hid, norm_smul]
      calc
        ε ≤ ‖μ n‖ := hlower n
        _ = ‖μ n‖ * 1 := by ring
        _ ≤ ‖μ n‖ * ‖x n - y‖ := mul_le_mul_of_nonneg_left hfar (norm_nonneg _)
    simpa only [norm_sub_rev] using hn
  obtain ⟨Q, hQ, hQT⟩ := hT.image_closedBall_subset_compact 3
  obtain ⟨z, hz, φ, hφ, hφz⟩ := hQ.tendsto_subseq
    (x := fun n => T (x n)) (fun n => hQT ⟨x n, by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hxbound n, rfl⟩)
  have hcauchy := hφz.cauchySeq
  rw [Metric.cauchySeq_iff'] at hcauchy
  obtain ⟨N, hN⟩ := hcauchy ε hε
  have hlt : ‖T (x (φ (N + 1))) - T (x (φ N))‖ < ε := by
    simpa [dist_eq_norm_sub] using hN (N + 1)
  exact hlt.not_ge (hsep (hφ.injective.ne (by omega)))

/-- Any injective sequence of eigenvalues of a compact complex operator
converges to zero. -/
theorem edp079_compact_distinct_eigenvalues_tendsto_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) (hT : IsCompactOperator T.toLinearMap)
    (μ : ℕ → ℂ) (hμ : Function.Injective μ)
    (hev : ∀ n, Module.End.HasEigenvalue T.toLinearMap (μ n)) :
    Tendsto μ atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  by_contra hn
  push Not at hn
  have hf : ∃ᶠ n in atTop, ε ≤ ‖μ n‖ := by
    apply Filter.frequently_atTop.mpr
    intro N
    obtain ⟨n, hN, hn⟩ := hn N
    exact ⟨n, hN, by simpa [dist_eq_norm] using hn⟩
  obtain ⟨φ, hφ, hφbound⟩ := Filter.extraction_of_frequently_atTop hf
  exact edp079_compact_distinct_eigenvalues_not_bounded_below T hT
    (μ ∘ φ) (hμ.comp hφ.injective) (fun n => hev (φ n)) ε hε hφbound

/-- A compact complex operator has only finitely many eigenvalues outside
any positive-radius ball. -/
theorem edp079_compact_eigenvalues_outside_ball_finite {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) (hT : IsCompactOperator T.toLinearMap)
    (ε : ℝ) (hε : 0 < ε) :
    {z : ℂ | ε ≤ ‖z‖ ∧ Module.End.HasEigenvalue T.toLinearMap z}.Finite := by
  by_contra hn
  let F := {z : ℂ | ε ≤ ‖z‖ ∧ Module.End.HasEigenvalue T.toLinearMap z}
  let : Infinite F := Set.Infinite.to_subtype hn
  let f := Infinite.natEmbedding F
  let μ : ℕ → ℂ := fun n => (f n).val
  have hμ : Function.Injective μ := Subtype.val_injective.comp f.injective
  exact edp079_compact_distinct_eigenvalues_not_bounded_below T hT μ hμ
    (fun n => (f n).property.2) ε hε (fun n => (f n).property.1)

/-- Every nonzero spectral point of a compact complex operator is isolated. -/
theorem edp079_compact_nonzero_spectrum_isolated {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) (hT : IsCompactOperator T.toLinearMap)
    (z : ℂ) (hz : z ≠ 0) :
    ∃ δ > 0, ∀ w ∈ spectrum ℂ T, dist w z < δ → w = z := by
  have hpos : 0 < ‖z‖ / 2 := by positivity
  let F := {w : ℂ | ‖z‖ / 2 ≤ ‖w‖ ∧ Module.End.HasEigenvalue T.toLinearMap w}
  have hfin : F.Finite := edp079_compact_eigenvalues_outside_ball_finite T hT _ hpos
  have hopen : IsOpen (F \ {z})ᶜ := hfin.sdiff.isClosed.isOpen_compl
  have hzmem : z ∈ (F \ {z})ᶜ := by simp
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen z hzmem
  refine ⟨min r (‖z‖ / 2), lt_min hr hpos, ?_⟩
  intro w hw hdist
  by_contra hwz
  have hdist' : ‖w - z‖ < ‖z‖ / 2 := by
    simpa [dist_eq_norm_sub] using lt_of_lt_of_le hdist (min_le_right _ _)
  have hnorm : ‖z‖ / 2 ≤ ‖w‖ := by
    have h := norm_le_norm_add_norm_sub w z
    linarith
  have hwne : w ≠ 0 := by
    intro heq
    simp [heq] at hnorm
    linarith
  have heig : Module.End.HasEigenvalue T.toLinearMap w :=
    (hT.hasEigenvalue_iff_mem_spectrum hwne).mpr hw
  have hballw : w ∈ Metric.ball z r :=
    lt_of_lt_of_le hdist (min_le_left _ _)
  have hnot := hball hballw
  exact hnot ⟨⟨hnorm, heig⟩, by simpa using hwz⟩

/-- Reciprocal spectral parameters of a compact complex operator are
isolated at every nonzero point. -/
theorem edp079_compact_reciprocal_spectrum_isolated {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) (hT : IsCompactOperator T.toLinearMap)
    (z : ℂ) (hz : z ≠ 0) :
    ∃ δ > 0, ∀ w : ℂ, w⁻¹ ∈ spectrum ℂ T → dist w z < δ → w = z := by
  obtain ⟨r, hr, hiso⟩ :=
    edp079_compact_nonzero_spectrum_isolated T hT z⁻¹ (inv_ne_zero hz)
  have hn : {w : ℂ | dist w⁻¹ z⁻¹ < r} ∈ 𝓝 z :=
    (continuousAt_inv₀ hz).tendsto (Metric.ball_mem_nhds z⁻¹ hr)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨δ, hδ, ?_⟩
  intro w hw hdist
  apply inv_injective
  exact hiso w⁻¹ hw (hball hdist)

/-- Reciprocal spectral parameters of a bounded complex operator stay
uniformly away from zero. -/
theorem edp079_reciprocal_spectrum_away_from_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) :
    ∃ δ > 0, ∀ q : ℂ, q ≠ 0 → q⁻¹ ∈ spectrum ℂ T → δ ≤ ‖q‖ := by
  let K := ‖T‖ * ‖(1 : E →L[ℂ] E)‖ + 1
  have hK : 0 < K := by
    dsimp [K]
    positivity
  refine ⟨K⁻¹, inv_pos.mpr hK, ?_⟩
  intro q hq hs
  have hb : ‖q⁻¹‖ ≤ ‖T‖ * ‖(1 : E →L[ℂ] E)‖ :=
    spectrum.norm_le_norm_mul_of_mem hs
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hinv : ‖q‖ * ‖q⁻¹‖ = 1 := by
    rw [← norm_mul, mul_inv_cancel₀ hq, norm_one]
  by_contra hn
  have hsmall : ‖q‖ < K⁻¹ := lt_of_not_ge hn
  have hsmall' : ‖q‖ * K < 1 := by
    have h := mul_lt_mul_of_pos_right hsmall hK
    simpa [inv_mul_cancel₀ (ne_of_gt hK)] using h
  have hbound := mul_le_mul_of_nonneg_left hb (le_of_lt hqpos)
  dsimp [K] at hsmall'
  nlinarith

/-- Fredholm's alternative for the real and imaginary parts: either a
nonzero fixed pair exists, or the realified pencil is bijective. -/
theorem edp079_complex_pair_fredholm_alternative {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E) (a b : ℝ) (hT : IsCompactOperator T.toLinearMap) :
    (∃ x : E × E, x ≠ 0 ∧ edp079ComplexPairMap T a b x = x) ∨
      Function.Bijective (ContinuousLinearMap.id ℝ (E × E) - edp079ComplexPairMap T a b) := by
  have hc := edp079_complex_pair_map_compact T a b hT
  rcases hc.hasEigenvalue_or_mem_resolventSet (μ := (1 : ℝ)) one_ne_zero with he | hr
  · obtain ⟨x, hx⟩ := he.exists_hasEigenvector
    have hm := (Module.End.hasEigenvector_iff.mp hx).1
    have hn := (Module.End.hasEigenvector_iff.mp hx).2
    left
    exact ⟨x, hn, by simpa using (Module.End.mem_eigenspace_iff.mp hm)⟩
  · right
    rw [spectrum.mem_resolventSet_iff,
      ContinuousLinearMap.isUnit_iff_bijective] at hr
    simpa only [map_one, ContinuousLinearMap.one_def] using hr

/-- The real inverse constructed in the transport module is the inverse of
`-A`: this equivalence identifies its range with the exact graph domain. -/
theorem edp079_transport_phase_graph_iff_zero_inverse
    {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ γ ν : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε)
    (x q : edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) :
    (x, q) ∈ edp079TransportPhaseGraph hL ε c κ ρ γ ν p w ↔
      x = -(edp079TransportPhaseZeroInverse hL ε c P κ ρ γ ν p w hc hp hsmall q) := by
  constructor
  · intro hx
    have h := edp079_transport_phase_zero_inverse_unique
      hL ε c P κ ρ γ ν p w hc hp hsmall (-q) x (by simpa using hx)
    simpa using h
  · intro hx
    have h := edp079_transport_phase_zero_inverse_graph
      hL ε c P κ ρ γ ν p w hc hp hsmall (-q)
    simpa [hx] using h

/-- The inverse of `-A` has exactly the domain of the weak phase graph as its range. -/
theorem edp079_transport_phase_zero_inverse_range
    {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ γ ν : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε) :
    Set.range (edp079TransportPhaseZeroInverse hL ε c P κ ρ γ ν p w hc hp hsmall) =
      {x | ∃ q, (x, q) ∈ edp079TransportPhaseGraph hL ε c κ ρ γ ν p w} := by
  ext x
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨-f, edp079_transport_phase_zero_inverse_graph
      hL ε c P κ ρ γ ν p w hc hp hsmall f⟩
  · rintro ⟨q, hq⟩
    refine ⟨-q, ?_⟩
    have h := (edp079_transport_phase_graph_iff_zero_inverse
      hL ε c P κ ρ γ ν p w hc hp hsmall x q).1 hq
    simpa using h.symm

/-- Nonzero inertia makes the inverse of `-A` injective, so the weak graph
is a single-valued operator with this inverse on its exact domain. -/
theorem edp079_transport_phase_zero_inverse_injective
    {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ γ ν : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε) (hρ : ρ ≠ 0) :
    Function.Injective
      (edp079TransportPhaseZeroInverse hL ε c P κ ρ γ ν p w hc hp hsmall) := by
  intro f g hfg
  have hf := edp079_transport_phase_zero_inverse_graph
    hL ε c P κ ρ γ ν p w hc hp hsmall f
  have hg := edp079_transport_phase_zero_inverse_graph
    hL ε c P κ ρ γ ν p w hc hp hsmall g
  rw [hfg] at hf
  have h := edp079_transport_phase_graph_single_valued
    hL ε c κ ρ γ ν p w hρ hf hg
  exact neg_injective h

/-- The two real graph equations expressing `A x = (a + ib) x`. -/
def edp079ComplexPhaseEigenpair {L : ℝ} (hL : 0 < L)
    (ε c κ ρ γ ν a b : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (x : (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) ×
      (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L)) : Prop :=
  (x.1, a • x.1 - b • x.2) ∈ edp079TransportPhaseGraph hL ε c κ ρ γ ν p w ∧
    (x.2, b • x.1 + a • x.2) ∈ edp079TransportPhaseGraph hL ε c κ ρ γ ν p w

theorem edp079_complex_phase_eigenpair_iff_fixed
    {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ γ ν a b : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε)
    (x : (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) ×
      (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L)) :
    edp079ComplexPhaseEigenpair hL ε c κ ρ γ ν a b p w x ↔
      edp079ComplexPairMap
        (-edp079TransportPhaseZeroInverse hL ε c P κ ρ γ ν p w hc hp hsmall) a b x = x := by
  let B := edp079TransportPhaseZeroInverse hL ε c P κ ρ γ ν p w hc hp hsmall
  have hfirst : (edp079ComplexPairMap (-B) a b x).1 =
      -(B (a • x.1 - b • x.2)) := by
    change a • (-(B x.1)) - b • (-(B x.2)) =
      -(B (a • x.1 - b • x.2))
    simp only [map_sub, map_smul, smul_neg]
    abel
  have hsecond : (edp079ComplexPairMap (-B) a b x).2 =
      -(B (b • x.1 + a • x.2)) := by
    change b • (-(B x.1)) + a • (-(B x.2)) =
      -(B (b • x.1 + a • x.2))
    simp only [map_add, map_smul, smul_neg]
    abel
  rw [edp079ComplexPhaseEigenpair,
    edp079_transport_phase_graph_iff_zero_inverse hL ε c P κ ρ γ ν p w hc hp hsmall,
    edp079_transport_phase_graph_iff_zero_inverse hL ε c P κ ρ γ ν p w hc hp hsmall]
  change (x.1 = -(B (a • x.1 - b • x.2)) ∧ x.2 = -(B (b • x.1 + a • x.2))) ↔
    edp079ComplexPairMap (-B) a b x = x
  constructor
  · rintro ⟨h₁, h₂⟩
    exact Prod.ext (hfirst.trans h₁.symm) (hsecond.trans h₂.symm)
  · intro h
    exact ⟨(hfirst.symm.trans (congrArg Prod.fst h)).symm,
      (hsecond.symm.trans (congrArg Prod.snd h)).symm⟩

/-- The phase resolvent equation, written on the exact weak graph and then
factored through the compact inverse of `-A`. -/
theorem edp079_complex_phase_resolvent_factorization
    {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ γ ν a b : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε)
    (x f : (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) ×
      (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L)) :
    ((x.1, a • x.1 - b • x.2 - f.1) ∈
        edp079TransportPhaseGraph hL ε c κ ρ γ ν p w ∧
      (x.2, b • x.1 + a • x.2 - f.2) ∈
        edp079TransportPhaseGraph hL ε c κ ρ γ ν p w) ↔
    (ContinuousLinearMap.id ℝ
      ((edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) ×
        (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L)) - edp079ComplexPairMap
      (-edp079TransportPhaseZeroInverse hL ε c P κ ρ γ ν p w hc hp hsmall) a b) x =
      (edp079TransportPhaseZeroInverse hL ε c P κ ρ γ ν p w hc hp hsmall f.1,
       edp079TransportPhaseZeroInverse hL ε c P κ ρ γ ν p w hc hp hsmall f.2) := by
  let B := edp079TransportPhaseZeroInverse hL ε c P κ ρ γ ν p w hc hp hsmall
  have hfirst : (edp079ComplexPairMap (-B) a b x).1 =
      -(B (a • x.1 - b • x.2)) := by
    change a • (-(B x.1)) - b • (-(B x.2)) =
      -(B (a • x.1 - b • x.2))
    simp only [map_sub, map_smul, smul_neg]
    abel
  have hsecond : (edp079ComplexPairMap (-B) a b x).2 =
      -(B (b • x.1 + a • x.2)) := by
    change b • (-(B x.1)) + a • (-(B x.2)) =
      -(B (b • x.1 + a • x.2))
    simp only [map_add, map_smul, smul_neg]
    abel
  rw [edp079_transport_phase_graph_iff_zero_inverse hL ε c P κ ρ γ ν p w hc hp hsmall,
    edp079_transport_phase_graph_iff_zero_inverse hL ε c P κ ρ γ ν p w hc hp hsmall]
  change (x.1 = -(B (a • x.1 - b • x.2 - f.1)) ∧
      x.2 = -(B (b • x.1 + a • x.2 - f.2))) ↔
    (x.1 - (edp079ComplexPairMap (-B) a b x).1,
      x.2 - (edp079ComplexPairMap (-B) a b x).2) = (B f.1, B f.2)
  constructor
  · rintro ⟨h₁, h₂⟩
    apply Prod.ext
    · change x.1 - (edp079ComplexPairMap (-B) a b x).1 = B f.1
      rw [hfirst]
      have h₁' : x.1 = -(B (a • x.1 - b • x.2)) + B f.1 := by
        calc
          x.1 = -(B (a • x.1 - b • x.2 - f.1)) := h₁
          _ = -(B (a • x.1 - b • x.2)) + B f.1 := by
            simp only [map_sub]
            abel
      calc
        x.1 - -(B (a • x.1 - b • x.2)) =
            (-(B (a • x.1 - b • x.2)) + B f.1) -
              -(B (a • x.1 - b • x.2)) :=
          congrArg (fun z => z - -(B (a • x.1 - b • x.2))) h₁'
        _ = B f.1 := by abel
    · change x.2 - (edp079ComplexPairMap (-B) a b x).2 = B f.2
      rw [hsecond]
      have h₂' : x.2 = -(B (b • x.1 + a • x.2)) + B f.2 := by
        calc
          x.2 = -(B (b • x.1 + a • x.2 - f.2)) := h₂
          _ = -(B (b • x.1 + a • x.2)) + B f.2 := by
            simp only [map_sub]
            abel
      calc
        x.2 - -(B (b • x.1 + a • x.2)) =
            (-(B (b • x.1 + a • x.2)) + B f.2) -
              -(B (b • x.1 + a • x.2)) :=
          congrArg (fun z => z - -(B (b • x.1 + a • x.2))) h₂'
        _ = B f.2 := by abel
  · intro h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change x.1 - (edp079ComplexPairMap (-B) a b x).1 = B f.1 at h₁
    change x.2 - (edp079ComplexPairMap (-B) a b x).2 = B f.2 at h₂
    rw [hfirst] at h₁
    rw [hsecond] at h₂
    constructor
    · calc
        x.1 = (x.1 - -(B (a • x.1 - b • x.2))) +
          -(B (a • x.1 - b • x.2)) := by abel
        _ = B f.1 + -(B (a • x.1 - b • x.2)) := by rw [h₁]
        _ = -(B (a • x.1 - b • x.2 - f.1)) := by
          simp only [map_sub, neg_sub]
          abel
    · calc
        x.2 = (x.2 - -(B (b • x.1 + a • x.2))) +
          -(B (b • x.1 + a • x.2)) := by abel
        _ = B f.2 + -(B (b • x.1 + a • x.2)) := by rw [h₂]
        _ = -(B (b • x.1 + a • x.2 - f.2)) := by
          simp only [map_sub, neg_sub]
          abel

/-- Every finite Jordan chain in the exact weak graph ends in the
corresponding generalized kernel of the bounded realified pencil. -/
theorem edp079_complex_phase_graph_chain_mem_pencil_kernel
    {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ γ ν a b : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε)
    (x : ℕ → ((edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) ×
      (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L)))
    (hbase : edp079ComplexPhaseEigenpair hL ε c κ ρ γ ν a b p w (x 0))
    (n : ℕ)
    (hstep : ∀ i < n,
      ((x (i + 1)).1, a • (x (i + 1)).1 - b • (x (i + 1)).2 + (x i).1) ∈
        edp079TransportPhaseGraph hL ε c κ ρ γ ν p w ∧
      ((x (i + 1)).2, b • (x (i + 1)).1 + a • (x (i + 1)).2 + (x i).2) ∈
        edp079TransportPhaseGraph hL ε c κ ρ γ ν p w) :
    x n ∈ ((1 - edp079ComplexPairMap
      (-edp079TransportPhaseZeroInverse hL ε c P κ ρ γ ν p w hc hp hsmall) a b) ^
        (n + 1)).ker := by
  apply edp079_complex_pair_chain_mem_kernel _ a b x
    ((edp079_complex_phase_eigenpair_iff_fixed
      hL ε c P κ ρ γ ν a b p w hc hp hsmall (x 0)).mp hbase) n
  intro i hi
  have h := (edp079_complex_phase_resolvent_factorization
    hL ε c P κ ρ γ ν a b p w hc hp hsmall (x (i + 1)) (-(x i))).mp (by
      simpa using hstep i hi)
  change (ContinuousLinearMap.id ℝ
    ((edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) ×
      (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L)) - edp079ComplexPairMap
    (-edp079TransportPhaseZeroInverse hL ε c P κ ρ γ ν p w hc hp hsmall) a b)
      (x (i + 1)) =
    (-(edp079TransportPhaseZeroInverse hL ε c P κ ρ γ ν p w hc hp hsmall (x i).1),
      -(edp079TransportPhaseZeroInverse hL ε c P κ ρ γ ν p w hc hp hsmall (x i).2))
  simpa only [Prod.fst_neg, Prod.snd_neg, map_neg] using h

/-- A finite Jordan chain in the real-imaginary realization of the graph. -/
def edp079ComplexPhaseJordanChain {L : ℝ} (hL : 0 < L)
    (ε c κ ρ γ ν a b : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (x : ℕ → ((edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) ×
      (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L))) (n : ℕ) : Prop :=
  edp079ComplexPhaseEigenpair hL ε c κ ρ γ ν a b p w (x 0) ∧
    ∀ i < n,
      ((x (i + 1)).1, a • (x (i + 1)).1 - b • (x (i + 1)).2 + (x i).1) ∈
        edp079TransportPhaseGraph hL ε c κ ρ γ ν p w ∧
      ((x (i + 1)).2, b • (x (i + 1)).1 + a • (x (i + 1)).2 + (x i).2) ∈
        edp079TransportPhaseGraph hL ε c κ ρ γ ν p w

/-- The real span of all Jordan-chain endpoints in the weak phase graph. -/
noncomputable def edp079ComplexPhaseGeneralizedSpace {L : ℝ} (hL : 0 < L)
    (ε c κ ρ γ ν a b : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L)) :
    Submodule ℝ ((edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) ×
      (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L)) :=
  Submodule.span ℝ {y | ∃ (n : ℕ), ∃ x,
    edp079ComplexPhaseJordanChain hL ε c κ ρ γ ν a b p w x n ∧ y = x n}

/-- The realified complex pencil is identity minus a compact map. -/
theorem edp079_complex_phase_compact_perturbation
    {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ γ ν a b : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε) :
    IsCompactOperator (edp079ComplexPairMap
      (-edp079TransportPhaseZeroInverse hL ε c P κ ρ γ ν p w hc hp hsmall) a b).toLinearMap :=
  edp079_complex_pair_map_compact _ _ _
    (edp079_transport_phase_zero_inverse_compact
      hL ε c P κ ρ γ ν p w hc hp hsmall).neg

/-- The real-imaginary bounded pencil has a finite-dimensional generalized
kernel and an explicitly certified stabilization index. -/
theorem edp079_complex_phase_generalized_pencil_finite
    {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ γ ν a b : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε) :
    let T := edp079ComplexPairMap
      (-edp079TransportPhaseZeroInverse hL ε c P κ ρ γ ν p w hc hp hsmall) a b
    ∃ N : ℕ, 0 < N ∧
      (⨆ m : ℕ, (((1 - T) ^ m).ker)) = (((1 - T) ^ N).ker) ∧
      FiniteDimensional ℝ (((1 - T) ^ N).ker) :=
  edp079_compact_generalized_kernel_iSup _
    (edp079_complex_phase_compact_perturbation
      hL ε c P κ ρ γ ν a b p w hc hp hsmall)

/-- The generalized eigenspace generated by Jordan chains in the exact
weak graph has finite real dimension. -/
theorem edp079_complex_phase_graph_generalized_finite
    {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ γ ν a b : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε) :
    FiniteDimensional ℝ (edp079ComplexPhaseGeneralizedSpace hL ε c κ ρ γ ν a b p w) := by
  let T := edp079ComplexPairMap
    (-edp079TransportPhaseZeroInverse hL ε c P κ ρ γ ν p w hc hp hsmall) a b
  obtain ⟨N, _, _, hcontain, hfinite⟩ :=
    edp079_compact_generalized_kernel_finite T
      (edp079_complex_phase_compact_perturbation
        hL ε c P κ ρ γ ν a b p w hc hp hsmall)
  let : FiniteDimensional ℝ ((1 - T) ^ N).ker := hfinite
  apply Submodule.finiteDimensional_of_le (S₂ := ((1 - T) ^ N).ker)
  apply Submodule.span_le.mpr
  rintro y ⟨n, x, ⟨hbase, hstep⟩, rfl⟩
  apply hcontain (n + 1)
  exact edp079_complex_phase_graph_chain_mem_pencil_kernel
    hL ε c P κ ρ γ ν a b p w hc hp hsmall x hbase n hstep

/-- Encode a real-imaginary pair as a vector in the complexification. -/
noncomputable def edp079ComplexEncode {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E × E →L[ℝ] edp079Complexification E :=
  edp079ComplexRebuild.comp
    ((ContinuousLinearMap.fst ℝ E E).prod (-(ContinuousLinearMap.snd ℝ E E)))

theorem edp079_complex_encode_bijective {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Function.Bijective (edp079ComplexEncode (E := E)) := by
  constructor
  · intro x y h
    have h1 := congrArg (fun f : edp079Complexification E => f 1) h
    have hi := congrArg (fun f : edp079Complexification E => f Complex.I) h
    apply Prod.ext
    · simpa [edp079ComplexEncode, edp079ComplexRebuild] using h1
    · have hneg : -x.2 = -y.2 := by
        simpa [edp079ComplexEncode, edp079ComplexRebuild] using hi
      exact neg_injective hneg
  · intro f
    refine ⟨(f 1, -f Complex.I), ?_⟩
    change edp079ComplexRebuild (f 1, -(-f Complex.I)) = f
    simpa using edp079_complex_rebuild_eval f

/-- Complex span of the endpoints of the generalized graph chains. -/
noncomputable def edp079ComplexPhaseJordanSpace {L : ℝ} (hL : 0 < L)
    (ε c κ ρ γ ν a b : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L)) :
    Submodule ℂ (edp079Complexification
      (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L)) :=
  Submodule.span ℂ (edp079ComplexEncode ''
    (edp079ComplexPhaseGeneralizedSpace hL ε c κ ρ γ ν a b p w : Set _))

theorem edp079_complex_span_finite_of_real_map {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] [Module ℂ F]
    [IsScalarTower ℝ ℂ F] (G : Submodule ℝ E) [FiniteDimensional ℝ G]
    (R : E →ₗ[ℝ] F) :
    FiniteDimensional ℂ (Submodule.span ℂ (R '' (G : Set E))) := by
  let V := G.map R
  have hG : G.FG := (Submodule.fg_iff_finiteDimensional G).2 inferInstance
  have hV : V.FG := hG.map R
  obtain ⟨s, hs, heq⟩ := Submodule.fg_def.mp hV
  have himage : (R '' (G : Set E)) = (V : Set F) := by
    ext x
    simp [V]
  rw [himage, ← heq, Submodule.span_span_of_tower ℝ ℂ s]
  exact FiniteDimensional.span_of_finite ℂ hs

/-- The generalized graph chains have finite complex algebraic multiplicity. -/
theorem edp079_complex_phase_jordan_complex_finite
    {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ γ ν a b : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε) :
    FiniteDimensional ℂ (edp079ComplexPhaseJordanSpace hL ε c κ ρ γ ν a b p w) := by
  let := edp079_complex_phase_graph_generalized_finite
    hL ε c P κ ρ γ ν a b p w hc hp hsmall
  exact edp079_complex_span_finite_of_real_map
    (edp079ComplexPhaseGeneralizedSpace hL ε c κ ρ γ ν a b p w)
    edp079ComplexEncode.toLinearMap

/-- The realified dynamic pencil has equal finite kernel and cokernel
dimensions for every complex parameter. -/
theorem edp079_complex_phase_pencil_index_zero
    {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ γ ν a b : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε) :
    let T := edp079ComplexPairMap
      (-edp079TransportPhaseZeroInverse hL ε c P κ ρ γ ν p w hc hp hsmall) a b
    FiniteDimensional ℝ (_ ⧸ (1 - T).range) ∧
      Module.finrank ℝ (1 - T).ker =
        Module.finrank ℝ (_ ⧸ (1 - T).range) :=
  edp079_compact_pencil_index_zero _
    (edp079_complex_phase_compact_perturbation
      hL ε c P κ ρ γ ν a b p w hc hp hsmall)

/-- The realified dynamic pencil is Fredholm of index zero for every
complex parameter. -/
theorem edp079_complex_phase_pencil_fredholm_index_zero
    {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ γ ν a b : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε) :
    let T := edp079ComplexPairMap
      (-edp079TransportPhaseZeroInverse hL ε c P κ ρ γ ν p w hc hp hsmall) a b
    (1 - T).IsFredholm ∧ (1 - T).toLinearMap.index = 0 :=
  edp079_compact_pencil_fredholm_index_zero _
    (edp079_complex_phase_compact_perturbation
      hL ε c P κ ρ γ ν a b p w hc hp hsmall)

/-- A compact complex realization implies isolation of graph eigenvalues
once the reciprocal spectral correspondence is established. -/
theorem edp079_complex_phase_eigenvalues_isolated_of_complex_bridge
    {L : ℝ} (hL : 0 < L)
    (ε c κ ρ γ ν : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (T : F →L[ℂ] F) (hT : IsCompactOperator T.toLinearMap)
    (hbridge : ∀ z : ℂ, z ≠ 0 →
      (∃ x, x ≠ 0 ∧ edp079ComplexPhaseEigenpair hL ε c κ ρ γ ν z.re z.im p w x) →
        z⁻¹ ∈ spectrum ℂ T)
    (z : ℂ) (hz : z ≠ 0) :
    ∃ δ > 0, ∀ q : ℂ,
      (∃ x, x ≠ 0 ∧ edp079ComplexPhaseEigenpair hL ε c κ ρ γ ν q.re q.im p w x) →
        dist q z < δ → q = z := by
  obtain ⟨r, hr, hiso⟩ := edp079_compact_reciprocal_spectrum_isolated T hT z hz
  have hpos : 0 < ‖z‖ / 2 := by positivity
  refine ⟨min r (‖z‖ / 2), lt_min hr hpos, ?_⟩
  intro q hq hdist
  have hqne : q ≠ 0 := by
    intro heq
    have h := lt_of_lt_of_le hdist (min_le_right r (‖z‖ / 2))
    simp [heq, dist_eq_norm] at h
    linarith
  exact hiso q (hbridge q hqne hq) (lt_of_lt_of_le hdist (min_le_left _ _))

/-- Every nonzero parameter is isolated from the other eigenvalues of the
weak dynamic graph. -/
theorem edp079_complex_phase_eigenvalues_isolated
    {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ γ ν : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε)
    (z : ℂ) (hz : z ≠ 0) :
    ∃ δ > 0, ∀ q : ℂ,
      (∃ x, x ≠ 0 ∧ edp079ComplexPhaseEigenpair hL ε c κ ρ γ ν q.re q.im p w x) →
        dist q z < δ → q = z := by
  let T := -edp079TransportPhaseZeroInverse hL ε c P κ ρ γ ν p w hc hp hsmall
  have hT : IsCompactOperator T.toLinearMap :=
    (edp079_transport_phase_zero_inverse_compact
      hL ε c P κ ρ γ ν p w hc hp hsmall).neg
  apply edp079_complex_phase_eigenvalues_isolated_of_complex_bridge
    hL ε c κ ρ γ ν p w (edp079ComplexExtend T) (edp079_complex_extend_compact T hT)
  · intro q hq ⟨x, hx, he⟩
    apply edp079_complex_pair_fixed_mem_spectrum T hT q hq x hx
    exact (edp079_complex_phase_eigenpair_iff_fixed
      hL ε c P κ ρ γ ν q.re q.im p w hc hp hsmall x).1 he
  · exact hz

/-- Zero has a neighbourhood without eigenvalues of the weak dynamic graph. -/
theorem edp079_complex_phase_eigenvalue_free_near_zero
    {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ γ ν : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε) :
    ∃ δ > 0, ∀ q : ℂ, ‖q‖ < δ →
      ¬ ∃ x, x ≠ 0 ∧ edp079ComplexPhaseEigenpair hL ε c κ ρ γ ν q.re q.im p w x := by
  let T := -edp079TransportPhaseZeroInverse hL ε c P κ ρ γ ν p w hc hp hsmall
  let C := edp079ComplexExtend T
  obtain ⟨δ, hδ, hbound⟩ := edp079_reciprocal_spectrum_away_from_zero C
  refine ⟨δ, hδ, ?_⟩
  intro q hq ⟨x, hx, he⟩
  have hfix := (edp079_complex_phase_eigenpair_iff_fixed
    hL ε c P κ ρ γ ν q.re q.im p w hc hp hsmall x).1 he
  change edp079ComplexPairMap T q.re q.im x = x at hfix
  have hqne : q ≠ 0 := by
    intro hzero
    subst q
    apply hx
    apply Prod.ext
    · simpa [edp079ComplexPairMap] using (congrArg Prod.fst hfix).symm
    · simpa [edp079ComplexPairMap] using (congrArg Prod.snd hfix).symm
  have hs : q⁻¹ ∈ spectrum ℂ C :=
    edp079_complex_pair_fixed_mem_spectrum T
      (edp079_transport_phase_zero_inverse_compact
        hL ε c P κ ρ γ ν p w hc hp hsmall).neg q hqne x hx hfix
  exact (not_le_of_gt hq) (hbound q hqne hs)

/-- The weak graph's complex eigenvalues have no finite accumulation point. -/
theorem edp079_complex_phase_eigenvalues_locally_isolated
    {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ γ ν : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε) (z : ℂ) :
    ∃ δ > 0, ∀ q : ℂ,
      (∃ x, x ≠ 0 ∧ edp079ComplexPhaseEigenpair hL ε c κ ρ γ ν q.re q.im p w x) →
        dist q z < δ → q = z := by
  by_cases hz : z = 0
  · subst z
    obtain ⟨δ, hδ, hfree⟩ := edp079_complex_phase_eigenvalue_free_near_zero
      hL ε c P κ ρ γ ν p w hc hp hsmall
    refine ⟨δ, hδ, ?_⟩
    intro q he hq
    exfalso
    exact hfree q (by simpa [dist_eq_norm] using hq) he
  · exact edp079_complex_phase_eigenvalues_isolated
      hL ε c P κ ρ γ ν p w hc hp hsmall z hz

/-- At every bijective pencil parameter the explicit compact map solves the
two weak phase equations, including their domain conditions. -/
theorem edp079_complex_phase_resolvent_solves
    {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ γ ν a b : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε)
    (hbij : Function.Bijective (ContinuousLinearMap.id ℝ
      ((edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) ×
        (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L)) - edp079ComplexPairMap
      (-edp079TransportPhaseZeroInverse hL ε c P κ ρ γ ν p w hc hp hsmall) a b))
    (f : (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) ×
      (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L)) :
    let x := edp079ComplexPairResolvent
      (edp079TransportPhaseZeroInverse hL ε c P κ ρ γ ν p w hc hp hsmall) a b hbij f
    (x.1, a • x.1 - b • x.2 - f.1) ∈ edp079TransportPhaseGraph hL ε c κ ρ γ ν p w ∧
      (x.2, b • x.1 + a • x.2 - f.2) ∈ edp079TransportPhaseGraph hL ε c κ ρ γ ν p w := by
  apply (edp079_complex_phase_resolvent_factorization
    hL ε c P κ ρ γ ν a b p w hc hp hsmall _ f).2
  exact edp079_complex_pair_resolvent_equation _ _ _ hbij f

theorem edp079_complex_phase_fredholm_alternative
    {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ γ ν a b : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε) :
    (∃ x : (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) ×
      (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L),
      x ≠ 0 ∧ edp079ComplexPhaseEigenpair hL ε c κ ρ γ ν a b p w x) ∨
      Function.Bijective (ContinuousLinearMap.id ℝ
        ((edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) ×
          (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L)) - edp079ComplexPairMap
        (-edp079TransportPhaseZeroInverse hL ε c P κ ρ γ ν p w hc hp hsmall) a b) := by
  rcases edp079_complex_pair_fredholm_alternative
    (-edp079TransportPhaseZeroInverse hL ε c P κ ρ γ ν p w hc hp hsmall) a b
    (edp079_transport_phase_zero_inverse_compact
      hL ε c P κ ρ γ ν p w hc hp hsmall).neg with h | h
  · obtain ⟨x, hn, hx⟩ := h
    exact Or.inl ⟨x, hn, (edp079_complex_phase_eigenpair_iff_fixed
      hL ε c P κ ρ γ ν a b p w hc hp hsmall x).2 hx⟩
  · exact Or.inr h

/-- Non-bijective parameters of the weak dynamic pencil have no finite
accumulation point. -/
theorem edp079_complex_phase_pencil_spectrum_locally_isolated
    {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ γ ν : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε) (z : ℂ) :
    ∃ δ > 0, ∀ q : ℂ,
      ¬ Function.Bijective (ContinuousLinearMap.id ℝ
        ((edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) ×
          (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L)) - edp079ComplexPairMap
        (-edp079TransportPhaseZeroInverse hL ε c P κ ρ γ ν p w hc hp hsmall) q.re q.im) →
      dist q z < δ → q = z := by
  obtain ⟨δ, hδ, hiso⟩ := edp079_complex_phase_eigenvalues_locally_isolated
    hL ε c P κ ρ γ ν p w hc hp hsmall z
  refine ⟨δ, hδ, ?_⟩
  intro q hnot hdist
  rcases edp079_complex_phase_fredholm_alternative
    hL ε c P κ ρ γ ν q.re q.im p w hc hp hsmall with he | hb
  · exact hiso q he hdist
  · exact (hnot hb).elim

/-- Away from complex eigenpairs, the weak phase resolvent equation has a
unique solution for every real-imaginary forcing pair. -/
theorem edp079_complex_phase_eigenpair_or_unique_resolvent
    {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ γ ν a b : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε) :
    (∃ x : (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) ×
      (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L),
      x ≠ 0 ∧ edp079ComplexPhaseEigenpair hL ε c κ ρ γ ν a b p w x) ∨
    (∀ f : (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) ×
      (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L),
      ∃! x : (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) ×
        (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L),
        (x.1, a • x.1 - b • x.2 - f.1) ∈
          edp079TransportPhaseGraph hL ε c κ ρ γ ν p w ∧
        (x.2, b • x.1 + a • x.2 - f.2) ∈
          edp079TransportPhaseGraph hL ε c κ ρ γ ν p w) := by
  rcases edp079_complex_phase_fredholm_alternative
    hL ε c P κ ρ γ ν a b p w hc hp hsmall with he | hb
  · exact Or.inl he
  · right
    intro f
    obtain ⟨x, hx⟩ := hb.surjective
      (edp079TransportPhaseZeroInverse hL ε c P κ ρ γ ν p w hc hp hsmall f.1,
       edp079TransportPhaseZeroInverse hL ε c P κ ρ γ ν p w hc hp hsmall f.2)
    refine ⟨x, (edp079_complex_phase_resolvent_factorization
      hL ε c P κ ρ γ ν a b p w hc hp hsmall x f).2 hx, ?_⟩
    intro y hy
    apply hb.injective
    exact ((edp079_complex_phase_resolvent_factorization
      hL ε c P κ ρ γ ν a b p w hc hp hsmall y f).1 hy).trans hx.symm

theorem edp079_complex_phase_geometric_multiplicity_finite
    {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ γ ν a b : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε) :
    FiniteDimensional ℝ ((ContinuousLinearMap.id ℝ _ - edp079ComplexPairMap
      (-edp079TransportPhaseZeroInverse hL ε c P κ ρ γ ν p w hc hp hsmall) a b).ker) :=
  edp079_compact_fixed_space_finite _
    (edp079_complex_phase_compact_perturbation
      hL ε c P κ ρ γ ν a b p w hc hp hsmall)

#print axioms edp079_complex_extend_compact
#print axioms edp079_complex_pair_fixed_mem_spectrum
#print axioms edp079_complex_pair_map_compact
#print axioms edp079_complex_pair_diagonal_compact
#print axioms edp079_complex_pair_pencil_commutes
#print axioms edp079_commuting_chain_mem_kernel
#print axioms edp079_complex_pair_chain_mem_kernel
#print axioms edp079_complex_pair_resolvent_compact
#print axioms edp079_complex_pair_resolvent_equation
#print axioms edp079_compact_fixed_space_finite
#print axioms edp079_compact_power_deviation
#print axioms edp079_compact_iterated_kernel_finite
#print axioms edp079_compact_iterated_kernel_stabilizes
#print axioms edp079_compact_generalized_kernel_finite
#print axioms edp079_compact_generalized_kernel_iSup
#print axioms edp079_compact_invariant_quotient
#print axioms edp079_compact_quotient_pencil_bijective
#print axioms edp079_compact_stable_kernel_quotient_bijective
#print axioms edp079_index_zero_of_finite_invariant_quotient
#print axioms edp079_compact_pencil_index_zero
#print axioms edp079_stable_power_closed_range
#print axioms edp079_compact_pencil_closed_range
#print axioms edp079_compact_pencil_fredholm_index_zero
#print axioms edp079_compact_distinct_eigenvalues_not_bounded_below
#print axioms edp079_compact_distinct_eigenvalues_tendsto_zero
#print axioms edp079_compact_eigenvalues_outside_ball_finite
#print axioms edp079_compact_nonzero_spectrum_isolated
#print axioms edp079_compact_reciprocal_spectrum_isolated
#print axioms edp079_reciprocal_spectrum_away_from_zero
#print axioms edp079_complex_pair_fredholm_alternative
#print axioms edp079_transport_phase_graph_iff_zero_inverse
#print axioms edp079_transport_phase_zero_inverse_range
#print axioms edp079_transport_phase_zero_inverse_injective
#print axioms edp079_complex_phase_eigenpair_iff_fixed
#print axioms edp079_complex_phase_resolvent_factorization
#print axioms edp079_complex_phase_graph_chain_mem_pencil_kernel
#print axioms edp079_complex_phase_compact_perturbation
#print axioms edp079_complex_phase_generalized_pencil_finite
#print axioms edp079_complex_phase_graph_generalized_finite
#print axioms edp079_complex_encode_bijective
#print axioms edp079_complex_phase_jordan_complex_finite
#print axioms edp079_complex_phase_pencil_index_zero
#print axioms edp079_complex_phase_pencil_fredholm_index_zero
#print axioms edp079_complex_phase_eigenvalues_isolated_of_complex_bridge
#print axioms edp079_complex_phase_eigenvalues_isolated
#print axioms edp079_complex_phase_eigenvalue_free_near_zero
#print axioms edp079_complex_phase_eigenvalues_locally_isolated
#print axioms edp079_complex_phase_resolvent_solves
#print axioms edp079_complex_phase_fredholm_alternative
#print axioms edp079_complex_phase_pencil_spectrum_locally_isolated
#print axioms edp079_complex_phase_eigenpair_or_unique_resolvent
#print axioms edp079_complex_phase_geometric_multiplicity_finite

end EDP079

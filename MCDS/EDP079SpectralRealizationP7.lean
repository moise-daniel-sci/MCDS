module

public import MCDS.EDP079GalerkinP5Energy
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # Modal coordinates of a continuous Galerkin limit

Moments of `Lp` representatives are specified a.e.; the primitive of the
velocity moment, not a time slice of that representative, carries the trace.
-/

@[expose] public section

open Filter Topology MeasureTheory
open scoped Real InnerProductSpace

namespace EDP079

local notation "space" => edp079P4SpaceMeasure
local notation "rect" => edp079P3SpacetimeMeasure

variable {T L : ℝ}

private noncomputable def moment (f : ℝ × ℝ → ℝ) (b : ℝ → ℝ) (t : ℝ) :=
  ∫ x, f (t,x) * b x ∂space L

/-- Mass coordinate; apply to `u` for displacement and to `v` for its rate. -/
noncomputable def edp079P7Coeff (F : EDP079SpectralEigenGalerkinFamily L)
    (f : ℝ × ℝ → ℝ) (k : ℕ) : ℝ → ℝ :=
  fun t => ∫ x, f (t,x) * (edp079P4Mode F k).phi x ∂space L

private theorem pair_inner {f b : ℝ → ℝ} (hf : MemLp f 2 (space L)) (hb : MemLp b 2 (space L)) :
    ⟪hb.toLp b, hf.toLp f⟫_ℝ = ∫ x, f x * b x ∂space L := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hb.coeFn_toLp] with x hx hy
  simp [hx, hy]

private theorem mode_eq (F : EDP079SpectralEigenGalerkinFamily L) {n : ℕ} (i : Fin n) :
    (F.finite n).toGalerkinFamily.mode i = edp079P4Mode F i.val :=
  F.mode_compatible _ _ i _ rfl

private theorem mass_mem (F : EDP079SpectralEigenGalerkinFamily L) (hL : 0 ≤ L) (k : ℕ) :
    MemLp (edp079P4Mode F k).phi 2 (space L) :=
  edp079P4_interval_memLp (by simpa only [Set.uIcc_of_le hL] using (edp079P4Mode F k).phi_continuousOn) 2

private theorem bend_mem (F : EDP079SpectralEigenGalerkinFamily L) (hL : 0 ≤ L) (k : ℕ) :
    MemLp (edp079P4Mode F k).phixx 2 (space L) :=
  edp079P4_interval_memLp (by simpa only [Set.uIcc_of_le hL] using (edp079P4Mode F k).phixx_continuousOn) 2

private noncomputable def massMode (F : EDP079SpectralEigenGalerkinFamily L) (hL : 0 ≤ L) (k : ℕ) :=
  (mass_mem F hL k).toLp _

private noncomputable def bendMode (F : EDP079SpectralEigenGalerkinFamily L) (hL : 0 ≤ L) (k : ℕ) :=
  (√(F.eigenvalue k))⁻¹ • (bend_mem F hL k).toLp _

private theorem gram (F : EDP079SpectralEigenGalerkinFamily L) (hL : 0 ≤ L) (i j : ℕ) :
    (∫ x, (edp079P4Mode F i).phi x * (edp079P4Mode F j).phi x ∂space L) = (if i = j then 1 else 0) ∧
    (∫ x, (edp079P4Mode F i).phixx x * (edp079P4Mode F j).phixx x ∂space L) =
      (if i = j then F.eigenvalue i else 0) := by
  let n := max i j + 1
  let I : Fin n := ⟨i, Nat.lt_succ_of_le (le_max_left ..)⟩
  let J : Fin n := ⟨j, Nat.lt_succ_of_le (le_max_right ..)⟩
  have hm := congrFun (congrFun (F.finite n).mass_orthonormal I) J
  have hs := F.stiffness_orthogonal n I J
  have eq : I = J ↔ i = j := Fin.ext_iff
  simpa only [edp079GalerkinMassMatrix_apply, edp079GalerkinMassCoefficient, Matrix.one_apply,
    intervalIntegral.integral_of_le hL, ← integral_Icc_eq_integral_Ioc, mode_eq, eq, I, J,
    edp079P4SpaceMeasure] using And.intro hm hs

private theorem mode_orthonormal (F : EDP079SpectralEigenGalerkinFamily L) (hL : 0 ≤ L) :
    Orthonormal ℝ (massMode F hL) ∧ Orthonormal ℝ (bendMode F hL) := by
  constructor
  · rw [orthonormal_iff_ite]
    intro i j
    rw [massMode, massMode, pair_inner, (gram F hL j i).1]
    split_ifs <;> simp_all
  · rw [orthonormal_iff_ite]
    intro i j
    simp only [bendMode, real_inner_smul_left, real_inner_smul_right, pair_inner, (gram F hL j i).2]
    by_cases h : i = j
    · subst j
      simp only [ite_true]
      have hp := Real.sqrt_pos.2 (F.eigenvalue_pos i)
      field_simp
      nlinarith [Real.sq_sqrt (F.eigenvalue_pos i).le]
    · simp [h, Ne.symm h]

private theorem finite_mass (F : EDP079SpectralEigenGalerkinFamily L) (hL : 0 ≤ L)
    {n : ℕ} (d : Fin n → ℝ) (i : Fin n) :
    (∫ x, edp079GalerkinApproximation (F.finite n).toGalerkinFamily d x *
      (edp079P4Mode F i.val).phi x ∂space L) = d i := by
  simp only [edp079GalerkinApproximation, mode_eq, Finset.sum_mul, mul_assoc]
  have hs := integral_finsetSum (Finset.univ : Finset (Fin n)) (fun j _ =>
    ((mass_mem F hL j.val).integrable_mul (mass_mem F hL i)).const_mul (d j))
  simp only [Pi.mul_apply] at hs
  rw [hs]
  simp only [integral_const_mul, (gram F hL _ _).1, Fin.val_inj, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem tensor_mem {b g : ℝ → ℝ} (hb : MemLp b 2 (space L)) (hg : MemLp g 2 (space T)) :
    MemLp (fun z : ℝ × ℝ => g z.1 * b z.2) 2 (rect T L) := by
  apply (memLp_two_iff_integrable_sq ((hg.comp_fst (space L)).aestronglyMeasurable.mul
    (hb.comp_snd (space T)).aestronglyMeasurable)).2
  simpa only [Pi.mul_apply, mul_pow] using hg.integrable_sq.mul_prod hb.integrable_sq

private theorem tensor_pair {f : ℝ × ℝ → ℝ} {b g : ℝ → ℝ}
    (hf : MemLp f 2 (rect T L)) (hb : MemLp b 2 (space L)) (hg : MemLp g 2 (space T)) :
    (∫ z, f z * (g z.1 * b z.2) ∂rect T L) = ∫ t, moment (L := L) f b t * g t ∂space T := by
  rw [edp079P3SpacetimeMeasure, integral_prod (fun z => f z * (g z.1 * b z.2)) (hf.integrable_mul (tensor_mem hb hg))]
  simp only [moment, mul_comm (g _) (b _), ← mul_assoc, integral_mul_const]

private theorem moment_weak {f : ℕ → ℝ × ℝ → ℝ} {v : Lp ℝ 2 (rect T L)}
    (hf : ∀ n, MemLp (f n) 2 (rect T L)) (hw : EDP079P4WeakLimit (rect T L) f v)
    {b g : ℝ → ℝ} (hb : MemLp b 2 (space L)) (hg : MemLp g 2 (space T)) :
    Tendsto (fun n => ∫ t, moment (L := L) (f n) b t * g t ∂space T) atTop
      (𝓝 (∫ t, moment (L := L) v b t * g t ∂space T)) := by
  simpa only [tensor_pair (hf _) hb hg, tensor_pair (Lp.memLp v) hb hg] using hw _ (tensor_mem hb hg)

private theorem moment_bound {f : ℝ × ℝ → ℝ} {b : ℝ → ℝ}
    (hf : MemLp f 2 (rect T L)) (hb : MemLp b 2 (space L)) :
    ∀ᵐ t ∂space T, moment (L := L) f b t ^ 2 ≤ ‖hb.toLp _‖ ^ 2 * ∫ x, f (t,x) ^ 2 ∂space L := by
  filter_upwards [edp079P4_memLp_slices hf] with t ht
  rw [moment, ← pair_inner ht hb, ← edp079_memLp_norm_sq_integral ht, ← mul_pow]
  exact (sq_le_sq.mpr (by simpa only [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using
    abs_real_inner_le_norm (hb.toLp _) (ht.toLp _)))

private theorem moment_mem {f : ℝ × ℝ → ℝ} {b : ℝ → ℝ}
    (hf : MemLp f 2 (rect T L)) (hb : MemLp b 2 (space L)) :
    MemLp (moment (L := L) f b) 2 (space T) := by
  have hm : Integrable (moment (L := L) f b) (space T) :=
    (hf.integrable_mul (hb.comp_snd (space T))).integral_prod_left
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
  apply (hf.integrable_sq.integral_prod_left.const_mul (‖hb.toLp _‖ ^ 2)).mono'
    (hm.aestronglyMeasurable.pow 2)
  simpa only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)] using moment_bound hf hb

/-- An `L²` space-time field has an `L²` time-dependent pairing with any
fixed spatial `L²` field. -/
theorem edp079P7_moment_memLp {f : ℝ × ℝ → ℝ} {b : ℝ → ℝ}
    (hf : MemLp f 2 (rect T L)) (hb : MemLp b 2 (space L)) :
    MemLp (fun t => ∫ x, f (t,x) * b x ∂space L) 2 (space T) :=
  moment_mem hf hb

/-- Products of fixed spatial and temporal `L²` tests are admissible on
the space-time product. -/
theorem edp079P7_tensor_memLp {b g : ℝ → ℝ}
    (hb : MemLp b 2 (space L)) (hg : MemLp g 2 (space T)) :
    MemLp (fun z : ℝ × ℝ => g z.1 * b z.2) 2 (rect T L) :=
  tensor_mem hb hg

/-- The spatial mass projection of a field is a contraction from the
space-time `L²` norm to the temporal `L²` norm. -/
theorem edp079P7_coefficient_contraction (F : EDP079SpectralEigenGalerkinFamily L) (hL : 0 ≤ L)
    {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 (rect T L)) (k : ℕ) :
    ∫ t, edp079P7Coeff F f k t ^ 2 ∂space T ≤ ∫ z, f z ^ 2 ∂rect T L := by
  have hb := mass_mem F hL k
  have hn := (mode_orthonormal F hL).1.norm_eq_one k
  change ‖hb.toLp _‖ = 1 at hn
  have h := moment_bound hf hb
  simp only [hn, one_pow, one_mul] at h
  exact (integral_mono_ae (moment_mem hf hb).integrable_sq hf.integrable_sq.integral_prod_left h).trans_eq
    (integral_prod (μ := space T) (ν := space L) _ hf.integrable_sq).symm

variable (F : EDP079SpectralEigenGalerkinFamily L) (a : ∀ n, EDP079GalerkinTrajectory n)
variable {hL : 0 < L} {ρ ν γ ε κ c : ℝ} {Vp : ℝ → ℝ}
  {u₀ u₁ : Lp ℝ 2 (space L)} {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (rect T L)}
local notation "Limit" => EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vp u₀ u₁ s u p w v q

/-- The AC coordinate has the prepared trace, the actual velocity moment as
derivative a.e., and is the limit of finite displacement coordinates at every time. -/
theorem edp079P7_modal_kinematics (M : Limit) (hT : 0 ≤ T) (k : ℕ) :
    ∃ A : ℝ → ℝ, AbsolutelyContinuousOnInterval A 0 T ∧
      A 0 = (∫ x, u₀ x * (edp079P4Mode F k).phi x ∂space L) ∧ edp079P7Coeff F u k =ᵐ[space T] A ∧
      (∀ᵐ t ∂space T, HasDerivAt A (edp079P7Coeff F v k t) t) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, Tendsto (fun j => edp079GalerkinTrajectoryPaddedMode id a k (s j) t)
        atTop (𝓝 (A t)) := by
  let A₀ := ∫ x, u₀ x * (edp079P4Mode F k).phi x ∂space L
  let b := edp079P7Coeff F v k
  have hi : IntervalIntegrable b volume 0 T := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2
    ((moment_mem (Lp.memLp v) (mass_mem F hL.le k)).integrable (by norm_num))
  obtain ⟨_, hz, ht, he⟩ := M.moment k
  refine ⟨fun t => A₀ + ∫ r in (0 : ℝ)..t, b r, (LipschitzWith.const A₀).lipschitzOnWith.absolutelyContinuousOnInterval.add
    (hi.absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc), hz, he, ?_, ?_⟩
  · apply (ae_restrict_iff' measurableSet_Icc).2
    filter_upwards [hi.ae_hasDerivAt_integral] with t hd
    rw [Set.uIcc_of_le hT] at hd
    exact fun h => (hd h 0 ⟨le_rfl, hT⟩).const_add A₀
  · intro t h
    apply (ht t h).congr'
    filter_upwards [M.indices.tendsto_atTop.eventually (eventually_ge_atTop (k+1))] with j hj
    exact (finite_mass F hL.le ((a _).d t) (⟨k,hj⟩ : Fin (s j))).trans
      (by simp [edp079GalerkinTrajectoryPaddedMode, show k < s j from hj])

/-- Weak convergence of the actual finite velocity coordinates, tested
against every temporal `L²` function; no strong velocity limit is used. -/
theorem edp079P7_velocity_coeff_weak (M : Limit) (k : ℕ) {g : ℝ → ℝ} (hg : MemLp g 2 (space T)) :
    Tendsto (fun j => ∫ t, (if h : k < s j then (a (s j)).dVelocity t ⟨k,h⟩ else 0) * g t ∂space T)
      atTop (𝓝 (∫ t, edp079P7Coeff F v k t * g t ∂space T)) := by
  apply (moment_weak (fun j => edp079P4_velocity_mem F a T (s j)) M.velocity (mass_mem F hL.le k) hg).congr'
  filter_upwards [M.indices.tendsto_atTop.eventually (eventually_ge_atTop (k+1))] with j hj
  apply integral_congr_ae
  refine .of_forall fun t => ?_
  simp only [dite_eq_left (show k < s j from hj)]
  exact congrArg (· * g t) (finite_mass F hL.le ((a _).dVelocity t) (⟨k,hj⟩ : Fin (s j)))

private theorem eq_of_tests {f b : ℝ → ℝ} (hf : MemLp f 2 (space T)) (hb : MemLp b 2 (space T))
    (h : ∀ g : ℝ → ℝ, MemLp g 2 (space T) →
      (∫ t, f t * g t ∂space T) = ∫ t, b t * g t ∂space T) : f =ᵐ[space T] b := by
  have hd := hf.sub hb
  have hz : (∫ t, ((f - b) t) ^ 2 ∂space T) = 0 := by
    rw [show (fun t => ((f - b) t) ^ 2) = (fun t => (f * (f-b)) t - (b * (f-b)) t) by
      funext t; simp only [Pi.sub_apply, Pi.mul_apply]; ring, integral_sub (hf.integrable_mul hd) (hb.integrable_mul hd)]
    simp only [Pi.mul_apply]
    rw [h _ hd, sub_self]
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hd.integrable_sq).1 hz] with t ht
  exact sub_eq_zero.1 (sq_eq_zero_iff.1 ht)

/-- Identification of the curvature coefficient uses the finite bending
equation, not mass orthogonality or a spatial trace of `w`. -/
theorem edp079P7_bending_moment (M : Limit) (k : ℕ) :
    (fun t => ∫ x, w (t,x) * (edp079P4Mode F k).phixx x ∂space L) =ᵐ[space T]
      fun t => F.eigenvalue k * edp079P7Coeff F u k t := by
  have hfu j := edp079P3DisplacementField_memLp F a T (s j)
  have hfw j := edp079P3CurvatureField_memLp hL.le F a T (s j)
  have hu := EDP079P4WeakLimit.of_strong hfu M.displacement
  have hw := EDP079P4WeakLimit.of_strong hfw M.curvature
  apply eq_of_tests (moment_mem (Lp.memLp w) (bend_mem F hL.le k))
    ((moment_mem (Lp.memLp u) (mass_mem F hL.le k)).const_mul _)
  intro g hg
  have hv := moment_weak hfw hw (bend_mem F hL.le k) hg
  have hd := (moment_weak hfu hu (mass_mem F hL.le k) hg).const_mul (F.eigenvalue k)
  simp_rw [mul_assoc, integral_const_mul]
  apply tendsto_nhds_unique hv (hd.congr' ?_)
  filter_upwards [M.indices.tendsto_atTop.eventually (eventually_ge_atTop (k+1))] with j hj
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun t => ?_
  let i : Fin (s j) := ⟨k,hj⟩
  have hm := finite_mass F hL.le ((a (s j)).d t) i
  have he := edp079SpectralEigen_bending_mode F ((a (s j)).d t) i
  rw [mode_eq, intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc] at he
  change F.eigenvalue k * ((_ : ℝ) * g t) = _ * g t
  rw [← mul_assoc]
  exact congrArg (· * g t) ((congrArg (F.eigenvalue k * ·) hm).trans he.symm)

/-- The finite displacement coordinates converge strongly in temporal `L²`
on the *same* extracted indices (squared error, including the zero padding). -/
theorem edp079P7_displacement_coeff_strong (M : Limit) (k : ℕ) :
    Tendsto (fun j => ∫ t, (edp079GalerkinTrajectoryPaddedMode id a k (s j) t -
      edp079P7Coeff F u k t) ^ 2 ∂space T) atTop (𝓝 0) := by
  let f j := edp079P3DisplacementField F a (s j)
  have hf j := edp079P3DisplacementField_memLp F a T (s j)
  have hd := tendsto_iff_dist_tendsto_zero.1 M.displacement
  have he : Tendsto (fun j => ∫ z, (f j z - u z) ^ 2 ∂rect T L) atTop (𝓝 0) := by
    have eq j : (∫ z, (f j z - u z) ^ 2 ∂rect T L) = ‖edp079P3DisplacementLp F a T (s j) - u‖ ^ 2 := by
      have h := edp079_memLp_norm_sq_integral ((hf j).sub (Lp.memLp u))
      rw [MemLp.toLp_sub (hf j) (Lp.memLp u), Lp.toLp_coeFn] at h
      exact h.symm
    simpa only [eq, dist_eq_norm, zero_pow (by decide : 2 ≠ 0)] using hd.pow 2
  apply squeeze_zero' (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) _ he
  filter_upwards [M.indices.tendsto_atTop.eventually (eventually_ge_atTop (k+1))] with j hj
  apply le_trans (le_of_eq ?_) (edp079P7_coefficient_contraction F hL.le ((hf j).sub (Lp.memLp u)) k)
  apply integral_congr_ae
  filter_upwards [edp079P4_memLp_slices (hf j), edp079P4_memLp_slices (Lp.memLp u)] with t h₁ h₂
  have hb := mass_mem F hL.le k
  have hm := finite_mass F hL.le ((a _).d t) (⟨k,hj⟩ : Fin (s j))
  simp only [edp079P7Coeff, Pi.sub_apply, sub_mul, edp079GalerkinTrajectoryPaddedMode, id_eq,
    dite_eq_left (show k < s j from hj)]
  have hi := integral_sub (h₁.integrable_mul hb) (h₂.integrable_mul hb)
  simp only [Pi.mul_apply] at hi
  rw [hi, ← hm]
  rfl

private theorem parseval_in_span {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {e : ι → E} (he : Orthonormal ℝ e) {x : E} (hx : x ∈ (Submodule.span ℝ (Set.range e)).topologicalClosure) :
    HasSum (fun k => ⟪e k,x⟫_ℝ ^ 2) (‖x‖ ^ 2) := by
  let S := Submodule.span ℝ (Set.range e)
  let K := S.topologicalClosure
  have hK : IsClosed (K : Set E) := S.isClosed_topologicalClosure
  let : CompleteSpace K := hK.completeSpace_coe
  have mem k : e k ∈ K := S.le_topologicalClosure (Submodule.subset_span ⟨k,rfl⟩)
  let d : ι → K := fun k => ⟨e k, mem k⟩
  have ho : Orthonormal ℝ d := he.codRestrict K mem
  have dense : (Submodule.span ℝ (Set.range d))ᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro y hy
    have hsy : S ≤ (ℝ ∙ (y : E))ᗮ := by
      apply Submodule.span_le.2
      rintro _ ⟨k,rfl⟩
      apply Submodule.mem_orthogonal_singleton_iff_inner_left.2
      exact ((Submodule.span ℝ (Set.range d)).mem_orthogonal y).1 hy _ (Submodule.subset_span ⟨k,rfl⟩)
    have hky := S.topologicalClosure_minimal hsy (Submodule.isClosed_orthogonal _)
    have hyy := Submodule.mem_orthogonal_singleton_iff_inner_left.1 (hky y.property)
    exact Subtype.ext (inner_self_eq_zero.1 hyy)
  let B := HilbertBasis.mkOfOrthogonalEqBot ho dense
  have hb : (B : ι → K) = d := HilbertBasis.coe_mkOfOrthogonalEqBot ho dense
  let y : K := ⟨x,hx⟩
  have h := B.hasSum_inner_mul_inner y y
  rw [real_inner_self_eq_norm_sq] at h
  exact h.congr_fun fun k => by
    change ⟪d k,y⟫_ℝ ^ 2 = ⟪y,B k⟫_ℝ * ⟪B k,y⟫_ℝ
    rw [hb, real_inner_comm (d k) y, sq]

private theorem weak_slices_in_span {f : ℕ → ℝ × ℝ → ℝ} {z : Lp ℝ 2 (rect T L)}
    (hf : ∀ n, MemLp (f n) 2 (rect T L)) (hw : EDP079P4WeakLimit (rect T L) f z)
    (S : Submodule ℝ (Lp ℝ 2 (space L)))
    (hfin : ∀ n t (ht : MemLp (fun x => f n (t,x)) 2 (space L)), ht.toLp _ ∈ S) :
    ∀ᵐ t ∂space T, ∀ ht : MemLp (fun x => z (t,x)) 2 (space L), ht.toLp _ ∈ S.topologicalClosure := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let d := TopologicalSpace.denseSeq Sᗮ
  have zero (y : Sᗮ) : moment (L := L) z (y : Lp ℝ 2 (space L)) =ᵐ[space T] 0 := by
    have hy := Lp.memLp (y : Lp ℝ 2 (space L))
    apply eq_of_tests (moment_mem (Lp.memLp z) hy) MemLp.zero
    intro g hg
    apply tendsto_nhds_unique (moment_weak hf hw hy hg)
    apply tendsto_const_nhds.congr' (.of_forall fun n => ?_)
    apply integral_congr_ae
    filter_upwards [edp079P4_memLp_slices (hf n)] with t ht
    have hi := Submodule.inner_left_of_mem_orthogonal (hfin n t ht) y.property
    have hh := pair_inner ht hy
    rw [Lp.toLp_coeFn] at hh
    rw [hh] at hi
    simp [moment, hi]
  filter_upwards [ae_all_iff.2 (fun n => zero (d n))] with t hd
  intro ht
  rw [← S.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
  intro y hy
  let b (y : Sᗮ) := ⟪(y : Lp ℝ 2 (space L)), ht.toLp _⟫_ℝ
  have hc : Continuous b := continuous_subtype_val.inner continuous_const
  have eq := (TopologicalSpace.denseRange_denseSeq Sᗮ).equalizer hc (continuous_const (y := (0 : ℝ))) (by
    funext n
    have hh := pair_inner ht (Lp.memLp ((d n : Sᗮ) : Lp ℝ 2 (space L)))
    rw [Lp.toLp_coeFn] at hh
    exact hh.trans (hd n))
  exact congrFun eq ⟨y,hy⟩

private theorem finite_in_span {n : ℕ} (d : Fin n → ℝ) {b : ℕ → ℝ → ℝ}
    (hb : ∀ i, MemLp (b i) 2 (space L)) (S : Submodule ℝ (Lp ℝ 2 (space L)))
    (hm : ∀ i, (hb i).toLp _ ∈ S) {f : ℝ → ℝ} (hf : MemLp f 2 (space L))
    (he : ∀ x, f x = ∑ i : Fin n, d i * b i x) : hf.toLp _ ∈ S := by
  have eq : hf.toLp _ = ∑ i : Fin n, d i • (hb i).toLp _ := by
    apply Lp.ext
    filter_upwards [hf.coeFn_toLp, Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin n => d i • (hb i).toLp _),
      ae_all_iff.2 (fun i : Fin n => Lp.coeFn_smul (d i) ((hb i).toLp _)),
      ae_all_iff.2 (fun i => (hb i).coeFn_toLp)] with x hx hs hsm hbi
    simp only [hx, hs, he, hsm, Pi.smul_apply, smul_eq_mul, hbi]
  exact eq ▸ S.sum_mem fun i _ => S.smul_mem _ (hm i)

/-- Parseval on the actual P5 slices, without assuming that either family
spans all of spatial `L²`. Weak limits of Galerkin velocities stay in the
closed mass span; the curvatures stay in the closed normalized bending span. -/
theorem edp079P7_energy_parseval (M : Limit) :
    ∀ᵐ t ∂space T,
      HasSum (fun k => edp079P7Coeff F v k t ^ 2) (∫ x, v (t,x) ^ 2 ∂space L) ∧
      HasSum (fun k => F.eigenvalue k * edp079P7Coeff F u k t ^ 2) (∫ x, w (t,x) ^ 2 ∂space L) := by
  let S := Submodule.span ℝ (Set.range (massMode F hL.le))
  let K := Submodule.span ℝ (Set.range (bendMode F hL.le))
  have hv := weak_slices_in_span (fun j => edp079P4_velocity_mem F a T (s j)) M.velocity S (by
    intro j t ht
    apply finite_in_span ((a (s j)).dVelocity t) (mass_mem F hL.le) S (fun i => Submodule.subset_span ⟨i,rfl⟩) ht
    intro x
    simp only [edp079P4VelocityField, edp079GalerkinFieldT, edp079GalerkinApproximation, mode_eq])
  have hcur j := edp079P3CurvatureField_memLp hL.le F a T (s j)
  have hw := weak_slices_in_span hcur (EDP079P4WeakLimit.of_strong hcur M.curvature) K (by
    intro j t ht
    refine finite_in_span ((a (s j)).d t) (bend_mem F hL.le) K ?_ ht ?_
    · intro i
      have hm : bendMode F hL.le i ∈ K := Submodule.subset_span ⟨i,rfl⟩
      simpa only [bendMode, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 (F.eigenvalue_pos i)).ne', one_smul]
        using K.smul_mem (√(F.eigenvalue i)) hm
    · intro x
      simp only [edp079P3CurvatureField, edp079GalerkinFieldXX, edp079GalerkinApproximationXX, mode_eq])
  filter_upwards [hv, hw, edp079P4_memLp_slices (Lp.memLp v), edp079P4_memLp_slices (Lp.memLp w),
    ae_all_iff.2 (edp079P7_bending_moment F a M)] with t hvt hwt mv mw hm
  have pv := parseval_in_span (mode_orthonormal F hL.le).1 (hvt mv)
  have pw := parseval_in_span (mode_orthonormal F hL.le).2 (hwt mw)
  rw [edp079_memLp_norm_sq_integral] at pv pw
  refine ⟨pv.congr_fun (fun k => by rw [massMode, pair_inner]; rfl), pw.congr_fun fun k => ?_⟩
  rw [bendMode, real_inner_smul_left, pair_inner, hm k, mul_pow, mul_pow,
    inv_pow, Real.sq_sqrt (F.eigenvalue_pos k).le]
  field_simp

/-- Finite Bessel bounds for any set of modes and the off-cutoff mass
estimate. The decay factor is `1 / λ_K`, not a rate for Galerkin velocities. -/
theorem edp079P7_bessel_and_tail (M : Limit) :
    ∀ᵐ t ∂space T, ∀ I : Finset ℕ,
      (∑ k ∈ I, edp079P7Coeff F v k t ^ 2) ≤ (∫ x, v (t,x) ^ 2 ∂space L) ∧
      (∑ k ∈ I, F.eigenvalue k * edp079P7Coeff F u k t ^ 2) ≤ (∫ x, w (t,x) ^ 2 ∂space L) ∧
      ∀ K, (∀ k ∈ I, K ≤ k) → (∑ k ∈ I, edp079P7Coeff F u k t ^ 2) ≤
        (∫ x, w (t,x) ^ 2 ∂space L) / F.eigenvalue K := by
  filter_upwards [edp079P7_energy_parseval F a M] with t ht
  intro I
  have hv := ht.1.summable.sum_le_tsum I (fun k _ => sq_nonneg (edp079P7Coeff F v k t))
  have hw := ht.2.summable.sum_le_tsum I (fun k _ => mul_nonneg (F.eigenvalue_pos k).le (sq_nonneg _))
  rw [ht.1.tsum_eq] at hv
  rw [ht.2.tsum_eq] at hw
  refine ⟨hv, hw, fun K hK => (le_div_iff₀ (F.eigenvalue_pos K)).2 ?_⟩
  rw [mul_comm, Finset.mul_sum]
  exact le_trans (Finset.sum_le_sum fun k hk =>
    mul_le_mul_of_nonneg_right (F.eigenvalue_strictMono.monotone (hK k hk)) (sq_nonneg _)) hw

/-- In particular, both coordinates in the temporal weak convergence
statement are genuine `L²` moments, not just totalized integrals. -/
theorem edp079P7_coeff_memLp (hL : 0 ≤ L) {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 (rect T L)) (k : ℕ) :
    MemLp (edp079P7Coeff F f k) 2 (space T) :=
  moment_mem hf (mass_mem F hL k)

/-- Infinite system of modal equations: every rate coordinate has an
absolutely continuous representative with the prepared initial rate, and
`ρ Bₖ' = -(ν⟨q,φₖ'⟩ + γBₖ + ελₖAₖ + κ⟨p,φₖ⟩ + c⟨pw²,φₖ'⟩ + c⟨p²w,φₖ''⟩ - ⟨V'(u),φₖ⟩)`
a.e. The stiffness enters through `λₖ`, never through a trace of `w`. -/
theorem edp079P7_modal_rate_equation (M : Limit) (hT : 0 ≤ T) (hρ : 0 < ρ) (k : ℕ) :
    ∃ B : ℝ → ℝ, AbsolutelyContinuousOnInterval B 0 T ∧
      B 0 = (∫ x, u₁ x * (edp079P4Mode F k).phi x ∂space L) ∧
      edp079P7Coeff F v k =ᵐ[space T] B ∧
      ∀ᵐ t ∂space T, HasDerivAt B (-(ρ⁻¹ * (ν * (∫ x, q (t,x) * (edp079P4Mode F k).phix x ∂space L) +
        γ * edp079P7Coeff F v k t + ε * (F.eigenvalue k * edp079P7Coeff F u k t) +
        κ * (∫ x, p (t,x) * (edp079P4Mode F k).phi x ∂space L) +
        (c * (∫ x, p (t,x) * w (t,x) ^ 2 * (edp079P4Mode F k).phix x ∂space L) +
          c * (∫ x, p (t,x) ^ 2 * w (t,x) * (edp079P4Mode F k).phixx x ∂space L) -
          ∫ x, Vp (u (t,x)) * (edp079P4Mode F k).phi x ∂space L)))) t := by
  let φ := edp079P4Mode F k
  obtain ⟨_, B, hB, h0, hv, hd, _⟩ := edp079P4_modal_velocity_rate hT hL.le hρ φ
    M.nonlinear.firstFlux.memLimit M.nonlinear.secondFlux.memLimit M.nonlinear.potential.memLimit
    (fun η => M.balance η k)
  refine ⟨B, hB, h0, hv, ?_⟩
  have md {b : ℝ → ℝ} (hb : ContinuousOn b (Set.uIcc 0 L)) (r : ENNReal) : MemLp b r (space L) :=
    edp079P4_interval_memLp (by simpa only [Set.uIcc_of_le hL.le] using hb) r
  have h₁ := (memLp_one_iff_integrable.1 M.nonlinear.firstFlux.memLimit).prod_right_ae
  filter_upwards [hd, edp079P7_bending_moment F a M k, edp079P4_memLp_slices (Lp.memLp q),
    edp079P4_memLp_slices (Lp.memLp v), edp079P4_memLp_slices (Lp.memLp w),
    edp079P4_memLp_slices (Lp.memLp p), h₁, edp079P4_memLp_slices M.nonlinear.secondFlux.memLimit,
    edp079P4_memLp_slices M.nonlinear.potential.memLimit] with t ht hm sq sv sw sp s₁ s₂ s₃
  have eq : edp079P4ModalForce ν γ ε κ c Vp u p w v q φ t = ν * (∫ x, q (t,x) * φ.phix x ∂space L) +
      γ * edp079P7Coeff F v k t + ε * (F.eigenvalue k * edp079P7Coeff F u k t) +
      κ * (∫ x, p (t,x) * φ.phi x ∂space L) + (c * (∫ x, p (t,x) * w (t,x) ^ 2 * φ.phix x ∂space L) +
        c * (∫ x, p (t,x) ^ 2 * w (t,x) * φ.phixx x ∂space L) - ∫ x, Vp (u (t,x)) * φ.phi x ∂space L) := by
    unfold edp079P4ModalForce
    rw [edp079P4_integral_rest ν γ ε κ c (a := fun x => q (t,x) * φ.phix x)
      (b := fun x => v (t,x) * φ.phi x) (d := fun x => w (t,x) * φ.phixx x)
      (e := fun x => p (t,x) * φ.phi x) (f := fun x => p (t,x) * w (t,x) ^ 2 * φ.phix x)
      (g := fun x => p (t,x) ^ 2 * w (t,x) * φ.phixx x) (h := fun x => Vp (u (t,x)) * φ.phi x)
      (sq.integrable_mul (md φ.phix_continuousOn 2)) (sv.integrable_mul (md φ.phi_continuousOn 2))
      (sw.integrable_mul (md φ.phixx_continuousOn 2)) (sp.integrable_mul (md φ.phi_continuousOn 2))
      ((memLp_one_iff_integrable.2 s₁).integrable_mul (md φ.phix_continuousOn ⊤))
      (s₂.integrable_mul (md φ.phixx_continuousOn 2)) (s₃.integrable_mul (md φ.phi_continuousOn 2))]
    rw [show (∫ x, w (t,x) * φ.phixx x ∂space L) = F.eigenvalue k * edp079P7Coeff F u k t from hm]
    rfl
  rwa [eq] at ht

/-! ### Viscous coordinates

The slopes `φₖ'` are not orthogonal; their Gram–Schmidt orthonormalization
(dropping dependent slopes) diagonalizes `ν ∫ q²`. -/

/-- `L²` classes of the mode slopes `φₖ'`. -/
noncomputable def edp079P7SlopeMode (k : ℕ) : Lp ℝ 2 (space L) :=
  (edp079P4_interval_memLp ((edp079P4Mode F k).phix_continuousOn.mono Set.Icc_subset_uIcc) 2).toLp _

/-- Indices kept by Gram–Schmidt (the normalized vector is nonzero). -/
def edp079P7ViscousIndex : Set ℕ := {i | InnerProductSpace.gramSchmidtNormed ℝ (edp079P7SlopeMode F) i ≠ 0}

noncomputable def edp079P7ViscousBasis (i : edp079P7ViscousIndex F) : Lp ℝ 2 (space L) :=
  InnerProductSpace.gramSchmidtNormed ℝ (edp079P7SlopeMode F) i

noncomputable def edp079P7ViscousCoeff (f : ℝ × ℝ → ℝ) (i : edp079P7ViscousIndex F) (t : ℝ) : ℝ :=
  ∫ x, f (t,x) * edp079P7ViscousBasis F i x ∂space L

theorem edp079P7_viscous_basis :
    Orthonormal ℝ (edp079P7ViscousBasis F) ∧ Submodule.span ℝ (Set.range (edp079P7ViscousBasis F)) =
      Submodule.span ℝ (Set.range (edp079P7SlopeMode F)) := by
  refine ⟨InnerProductSpace.gramSchmidtNormed_orthonormal' _, ?_⟩
  rw [← InnerProductSpace.span_gramSchmidt ℝ (edp079P7SlopeMode F), ← InnerProductSpace.span_gramSchmidtNormed_range]
  apply le_antisymm
  · exact Submodule.span_mono (Set.range_subset_iff.2 fun i => ⟨i, rfl⟩)
  · apply Submodule.span_le.2
    rintro _ ⟨i, rfl⟩
    by_cases h : InnerProductSpace.gramSchmidtNormed ℝ (edp079P7SlopeMode F) i = 0
    · rw [h]; exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨i, h⟩, rfl⟩

/-- Parseval for the viscous dissipation density: weak limits of the
Galerkin `uₓₜ` stay in the closed span of the slopes. -/
theorem edp079P7_viscous_parseval (M : Limit) :
    ∀ᵐ t ∂space T, HasSum (fun i => edp079P7ViscousCoeff F q i t ^ 2) (∫ x, q (t,x) ^ 2 ∂space L) := by
  let S := Submodule.span ℝ (Set.range (edp079P7SlopeMode F))
  have slope k : MemLp (edp079P4Mode F k).phix 2 (space L) :=
    edp079P4_interval_memLp ((edp079P4Mode F k).phix_continuousOn.mono Set.Icc_subset_uIcc) 2
  have hq := weak_slices_in_span (fun j => edp079P4_velocityX_mem F a T (s j)) M.velocityX S (by
    intro j t ht
    apply finite_in_span ((a (s j)).dVelocity t) slope S (fun i => Submodule.subset_span ⟨i,rfl⟩) ht
    intro x
    simp only [edp079P4VelocityXField, edp079GalerkinFieldXT, edp079GalerkinApproximationX, mode_eq])
  obtain ⟨ho, hspan⟩ := edp079P7_viscous_basis F
  filter_upwards [hq, edp079P4_memLp_slices (Lp.memLp q)] with t hqt mq
  have pq := parseval_in_span ho (by rw [hspan]; exact hqt mq)
  rw [edp079_memLp_norm_sq_integral] at pq
  refine pq.congr_fun fun i => ?_
  have hh := pair_inner mq (Lp.memLp (edp079P7ViscousBasis F i))
  rw [Lp.toLp_coeFn] at hh
  rw [hh]
  rfl

/-! ### Exact modal energy balance -/

/-- Non-diagonal power density of mode `k`: viscous coupling, signed
transport, both induration fluxes and the potential force. -/
noncomputable def edp079P7ModalExchange (ν κ c : ℝ) (Vp : ℝ → ℝ) (u p w q : ℝ × ℝ → ℝ) (k : ℕ)
    (t : ℝ) : ℝ :=
  ν * (∫ x, q (t,x) * (edp079P4Mode F k).phix x ∂space L) +
    κ * (∫ x, p (t,x) * (edp079P4Mode F k).phi x ∂space L) +
    (c * (∫ x, p (t,x) * w (t,x) ^ 2 * (edp079P4Mode F k).phix x ∂space L) +
      c * (∫ x, p (t,x) ^ 2 * w (t,x) * (edp079P4Mode F k).phixx x ∂space L) -
      ∫ x, Vp (u (t,x)) * (edp079P4Mode F k).phi x ∂space L)

/-- Each mode satisfies an exact (not just an inequality) energy balance:
`eₖ = ρ/2 Bₖ² + ελₖ/2 Aₖ²` changes by damping and by the exchange power. -/
theorem edp079P7_modal_energy_balance (M : Limit) (hT : 0 ≤ T) (hρ : 0 < ρ) (k : ℕ) :
    ∃ A B : ℝ → ℝ, AbsolutelyContinuousOnInterval A 0 T ∧ AbsolutelyContinuousOnInterval B 0 T ∧
      A 0 = (∫ x, u₀ x * (edp079P4Mode F k).phi x ∂space L) ∧
      B 0 = (∫ x, u₁ x * (edp079P4Mode F k).phi x ∂space L) ∧
      edp079P7Coeff F u k =ᵐ[space T] A ∧ edp079P7Coeff F v k =ᵐ[space T] B ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, ρ / 2 * B t ^ 2 + ε * F.eigenvalue k / 2 * A t ^ 2 =
        ρ / 2 * B 0 ^ 2 + ε * F.eigenvalue k / 2 * A 0 ^ 2 +
          ∫ r in (0 : ℝ)..t, -(γ * B r ^ 2) - B r * edp079P7ModalExchange F ν κ c Vp u p w q k r := by
  obtain ⟨A, hA, hA0, hAu, hAd, -⟩ := edp079P7_modal_kinematics F a M hT k
  obtain ⟨B, hB, hB0, hBv, hBd⟩ := edp079P7_modal_rate_equation F a M hT hρ k
  refine ⟨A, B, hA, hB, hA0, hB0, hAu, hBv, fun t ht => ?_⟩
  let E := fun r => ρ / 2 * B r ^ 2 + ε * F.eigenvalue k / 2 * A r ^ 2
  have sub : Set.uIcc 0 t ⊆ Set.uIcc 0 T := by
    rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hT]; exact Set.Icc_subset_Icc_right ht.2
  have hE : AbsolutelyContinuousOnInterval E 0 t := by
    have h := (((hB.mono sub).fun_mul (hB.mono sub)).const_mul (ρ / 2)).add
      (((hA.mono sub).fun_mul (hA.mono sub)).const_mul (ε * F.eigenvalue k / 2))
    convert h using 1
    funext r; simp only [E, Pi.add_apply]; ring
  have hall := (ae_restrict_iff' measurableSet_Icc).1
    (Filter.Eventually.and hAd (Filter.Eventually.and hBd (Filter.Eventually.and hAu hBv)))
  have hcongr : (∫ r in (0 : ℝ)..t, deriv E r) =
      ∫ r in (0 : ℝ)..t, -(γ * B r ^ 2) - B r * edp079P7ModalExchange F ν κ c Vp u p w q k r := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hall] with r hr hr'
    rw [Set.uIoc_of_le ht.1] at hr'
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hr ⟨hr'.1.le, hr'.2.trans ht.2⟩
    rw [h₄] at h₁
    have hd := ((h₂.pow 2).const_mul (ρ / 2)).add ((h₁.pow 2).const_mul (ε * F.eigenvalue k / 2))
    simp only [show (2 : ℕ) - 1 = 1 from rfl, pow_one, Nat.cast_ofNat] at hd
    refine hd.deriv.trans ?_
    rw [h₃, h₄]
    unfold edp079P7ModalExchange
    field_simp
    ring
  show E t = E 0 + _
  linarith [hE.integral_deriv_eq_sub]

/-! ### Gauge compatibility on finite windows

Exchanges of 079 are not neutral between modes (induration, potential and
transport store energy outside the quadratic modal energies), so a window
`k < K` is closed by one reservoir node `none`. Only the divergence of a
transfer field is observable. -/

/-- Transfer complex of a window: `∂₁ X i = Σⱼ (X i j - X j i)` is the net power received by `i`. -/
noncomputable def edp079P7WindowComplex (K : ℕ) :
    SpectralGaugeQuotient.TransferComplex ℝ (Option (Fin K) → ℝ) (Option (Fin K) → Option (Fin K) → ℝ) ℝ where
  boundary₁ :=
    { toFun := fun X i => ∑ j, (X i j - X j i)
      map_add' := fun X Y => by
        funext i; simp only [Pi.add_apply, ← Finset.sum_add_distrib]; congr 1; funext j; ring
      map_smul' := fun r X => by
        funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        congr 1; funext j; ring }
  boundary₂ := 0
  boundary_comp := LinearMap.comp_zero _

theorem edp079P7_window_divergence_sum (K : ℕ) (X : Option (Fin K) → Option (Fin K) → ℝ) :
    (∑ i, (edp079P7WindowComplex K).boundary₁ X i) = 0 := by
  change (∑ i, ∑ j, (X i j - X j i)) = 0
  simp only [Finset.sum_sub_distrib]
  rw [Finset.sum_comm, sub_self]

/-- The divergence is continuous, so `gaugeEquiv_limit_of_tendsto` applies on every window. -/
theorem edp079P7_window_boundary_continuous (K : ℕ) :
    Continuous (edp079P7WindowComplex K).boundary₁ :=
  LinearMap.continuous_of_finiteDimensional _

/-- On every window and at every time, the modal energies change exactly by
the divergence of a transfer field with reservoir; that field is determined
only up to gauge, its class by the integrated modal powers. -/
theorem edp079P7_window_gauge_balance (M : Limit) (hT : 0 ≤ T) (hρ : 0 < ρ) (K : ℕ) :
    ∃ A B : ℕ → ℝ → ℝ, (∀ k, edp079P7Coeff F u k =ᵐ[space T] A k ∧ edp079P7Coeff F v k =ᵐ[space T] B k) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∃ X : Option (Fin K) → Option (Fin K) → ℝ,
        (∀ k : Fin K, ρ / 2 * B k t ^ 2 + ε * F.eigenvalue k / 2 * A k t ^ 2 =
            ρ / 2 * B k 0 ^ 2 + ε * F.eigenvalue k / 2 * A k 0 ^ 2 +
              (edp079P7WindowComplex K).boundary₁ X (some k) ∧
          (edp079P7WindowComplex K).boundary₁ X (some k) = ∫ r in (0 : ℝ)..t,
            -(γ * B k r ^ 2) - B k r * edp079P7ModalExchange F ν κ c Vp u p w q k r) ∧
        (∑ i, (edp079P7WindowComplex K).boundary₁ X i) = 0 ∧
        ∀ Y, SpectralGaugeQuotient.GaugeEquiv (edp079P7WindowComplex K) X Y ↔
          (edp079P7WindowComplex K).boundary₁ Y = (edp079P7WindowComplex K).boundary₁ X := by
  choose A B _ _ _ _ hAu hBv hbal using fun k => edp079P7_modal_energy_balance F a M hT hρ k
  refine ⟨A, B, fun k => ⟨hAu k, hBv k⟩, fun t ht => ?_⟩
  let pw (k : Fin K) := ∫ r in (0 : ℝ)..t,
    -(γ * B k r ^ 2) - B k r * edp079P7ModalExchange F ν κ c Vp u p w q k r
  let X : Option (Fin K) → Option (Fin K) → ℝ := fun i j => Option.elim j (Option.elim i 0 pw) fun _ => 0
  have hX (k : Fin K) : (edp079P7WindowComplex K).boundary₁ X (some k) = pw k := by
    change (∑ j, (X (some k) j - X j (some k))) = pw k
    simp [X, Fintype.sum_option]
  refine ⟨X, fun k => ⟨by rw [hX]; exact hbal k t ht, hX k⟩, edp079P7_window_divergence_sum K X, fun Y => ?_⟩
  rw [SpectralGaugeQuotient.gaugeEquiv_iff_boundary_eq, eq_comm]

/-! ### Spectral form of the P5 inequality -/

private theorem pair_slices {e : ℝ → ℝ} (he : ContinuousOn e (Set.Icc 0 T)) {f : ℝ × ℝ → ℝ}
    (hf : Integrable f (rect T L)) {g : ℝ → ℝ} (hg : ∀ᵐ t ∂space T, (∫ x, f (t,x) ∂space L) = g t) :
    edp079P5Pair (rect T L) (fun z => e z.1) f = ∫ t, e t * g t ∂space T := by
  unfold edp079P5Pair
  rw [edp079P4_time_weight_pair he hf]
  apply integral_congr_ae
  filter_upwards [hg] with t ht
  rw [ht]

/-- Every weighted P5 inequality, with the kinetic, bending and viscous
densities replaced by their convergent modal series. -/
theorem edp079P7_spectral_energy_inequality (M : Limit) {P : ℝ → ℝ} {E₀ : ℝ} (η : EDP079P5EnergyTest T)
    (hE : edp079P5Energy (rect T L) (fun z => -η.eta' z.1) ρ ε c P u p w v +
      edp079P5DissipationWork (rect T L) (fun z => η.eta z.1) ν γ κ p v q ≤ η.eta 0 * E₀) :
    ρ / 2 * (∫ t, -η.eta' t * ∑' k, edp079P7Coeff F v k t ^ 2 ∂space T) +
      ε / 2 * (∫ t, -η.eta' t * ∑' k, F.eigenvalue k * edp079P7Coeff F u k t ^ 2 ∂space T) +
      c / 2 * edp079P5Pair (rect T L) (fun z => -η.eta' z.1) (fun z => p z ^ 2 * w z ^ 2) +
      edp079P5Pair (rect T L) (fun z => -η.eta' z.1) (fun z => P (u z)) +
      (ν * (∫ t, η.eta t * ∑' i, edp079P7ViscousCoeff F q i t ^ 2 ∂space T) +
        γ * (∫ t, η.eta t * ∑' k, edp079P7Coeff F v k t ^ 2 ∂space T) +
        κ * edp079P5Pair (rect T L) (fun z => η.eta z.1) (fun z => p z * v z)) ≤ η.eta 0 * E₀ := by
  have hp := edp079P7_energy_parseval F a M
  have hv := edp079P7_viscous_parseval F a M
  have e₁ : edp079P5Pair (rect T L) (fun z => -η.eta' z.1) (fun z => v z ^ 2) =
      ∫ t, -η.eta' t * ∑' k, edp079P7Coeff F v k t ^ 2 ∂space T :=
    pair_slices η.hdc.neg (Lp.memLp v).integrable_sq (by
      filter_upwards [hp] with t ht; exact ht.1.tsum_eq.symm)
  have e₂ : edp079P5Pair (rect T L) (fun z => -η.eta' z.1) (fun z => w z ^ 2) =
      ∫ t, -η.eta' t * ∑' k, F.eigenvalue k * edp079P7Coeff F u k t ^ 2 ∂space T :=
    pair_slices η.hdc.neg (Lp.memLp w).integrable_sq (by
      filter_upwards [hp] with t ht; exact ht.2.tsum_eq.symm)
  have e₃ : edp079P5Pair (rect T L) (fun z => η.eta z.1) (fun z => q z ^ 2) =
      ∫ t, η.eta t * ∑' i, edp079P7ViscousCoeff F q i t ^ 2 ∂space T :=
    pair_slices η.hc (Lp.memLp q).integrable_sq (by
      filter_upwards [hv] with t ht; exact ht.tsum_eq.symm)
  have e₄ : edp079P5Pair (rect T L) (fun z => η.eta z.1) (fun z => v z ^ 2) =
      ∫ t, η.eta t * ∑' k, edp079P7Coeff F v k t ^ 2 ∂space T :=
    pair_slices η.hc (Lp.memLp v).integrable_sq (by
      filter_upwards [hp] with t ht; exact ht.1.tsum_eq.symm)
  unfold edp079P5Energy edp079P5DissipationWork at hE
  rwa [e₁, e₂, e₃, e₄] at hE

/-! ### P7 closure -/

/-- Spectral realization of a weak limit with data `(u₀,u₁)` and initial
energy `E₀`: Parseval for the three quadratic densities, the infinite modal
system, exact modal energy balances, their gauge form on every window and
every weighted energy inequality in spectral variables. -/
structure EDP079P7SpectralRealization (T ρ ν γ ε κ c : ℝ) (Vp P : ℝ → ℝ) (u₀ u₁ : Lp ℝ 2 (space L))
    (E₀ : ℝ) (u p w v q : Lp ℝ 2 (rect T L)) : Prop where
  parseval : ∀ᵐ t ∂space T,
    HasSum (fun k => edp079P7Coeff F v k t ^ 2) (∫ x, v (t,x) ^ 2 ∂space L) ∧
    HasSum (fun k => F.eigenvalue k * edp079P7Coeff F u k t ^ 2) (∫ x, w (t,x) ^ 2 ∂space L) ∧
    HasSum (fun i => edp079P7ViscousCoeff F q i t ^ 2) (∫ x, q (t,x) ^ 2 ∂space L)
  rate : ∀ k, ∃ B : ℝ → ℝ, AbsolutelyContinuousOnInterval B 0 T ∧
    B 0 = (∫ x, u₁ x * (edp079P4Mode F k).phi x ∂space L) ∧
    edp079P7Coeff F v k =ᵐ[space T] B ∧
    ∀ᵐ t ∂space T, HasDerivAt B (-(ρ⁻¹ * (ν * (∫ x, q (t,x) * (edp079P4Mode F k).phix x ∂space L) +
      γ * edp079P7Coeff F v k t + ε * (F.eigenvalue k * edp079P7Coeff F u k t) +
      κ * (∫ x, p (t,x) * (edp079P4Mode F k).phi x ∂space L) +
      (c * (∫ x, p (t,x) * w (t,x) ^ 2 * (edp079P4Mode F k).phix x ∂space L) +
        c * (∫ x, p (t,x) ^ 2 * w (t,x) * (edp079P4Mode F k).phixx x ∂space L) -
        ∫ x, Vp (u (t,x)) * (edp079P4Mode F k).phi x ∂space L)))) t
  balance : ∀ k, ∃ A B : ℝ → ℝ, AbsolutelyContinuousOnInterval A 0 T ∧
    AbsolutelyContinuousOnInterval B 0 T ∧
    A 0 = (∫ x, u₀ x * (edp079P4Mode F k).phi x ∂space L) ∧
    B 0 = (∫ x, u₁ x * (edp079P4Mode F k).phi x ∂space L) ∧
    edp079P7Coeff F u k =ᵐ[space T] A ∧ edp079P7Coeff F v k =ᵐ[space T] B ∧
    ∀ t ∈ Set.Icc (0 : ℝ) T, ρ / 2 * B t ^ 2 + ε * F.eigenvalue k / 2 * A t ^ 2 =
      ρ / 2 * B 0 ^ 2 + ε * F.eigenvalue k / 2 * A 0 ^ 2 +
        ∫ r in (0 : ℝ)..t, -(γ * B r ^ 2) - B r * edp079P7ModalExchange F ν κ c Vp u p w q k r
  gauge : ∀ K : ℕ, ∃ A B : ℕ → ℝ → ℝ,
    (∀ k, edp079P7Coeff F u k =ᵐ[space T] A k ∧ edp079P7Coeff F v k =ᵐ[space T] B k) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∃ X : Option (Fin K) → Option (Fin K) → ℝ,
      (∀ k : Fin K, ρ / 2 * B k t ^ 2 + ε * F.eigenvalue k / 2 * A k t ^ 2 =
          ρ / 2 * B k 0 ^ 2 + ε * F.eigenvalue k / 2 * A k 0 ^ 2 +
            (edp079P7WindowComplex K).boundary₁ X (some k) ∧
        (edp079P7WindowComplex K).boundary₁ X (some k) = ∫ r in (0 : ℝ)..t,
          -(γ * B k r ^ 2) - B k r * edp079P7ModalExchange F ν κ c Vp u p w q k r) ∧
      (∑ i, (edp079P7WindowComplex K).boundary₁ X i) = 0 ∧
      ∀ Y, SpectralGaugeQuotient.GaugeEquiv (edp079P7WindowComplex K) X Y ↔
        (edp079P7WindowComplex K).boundary₁ Y = (edp079P7WindowComplex K).boundary₁ X
  inequality : ∀ η : EDP079P5EnergyTest T,
    ρ / 2 * (∫ t, -η.eta' t * ∑' k, edp079P7Coeff F v k t ^ 2 ∂space T) +
      ε / 2 * (∫ t, -η.eta' t * ∑' k, F.eigenvalue k * edp079P7Coeff F u k t ^ 2 ∂space T) +
      c / 2 * edp079P5Pair (rect T L) (fun z => -η.eta' z.1) (fun z => p z ^ 2 * w z ^ 2) +
      edp079P5Pair (rect T L) (fun z => -η.eta' z.1) (fun z => P (u z)) +
      (ν * (∫ t, η.eta t * ∑' i, edp079P7ViscousCoeff F q i t ^ 2 ∂space T) +
        γ * (∫ t, η.eta t * ∑' k, edp079P7Coeff F v k t ^ 2 ∂space T) +
        κ * edp079P5Pair (rect T L) (fun z => η.eta z.1) (fun z => p z * v z)) ≤ η.eta 0 * E₀

/-- One common family of absolutely continuous modal representatives works
simultaneously for all modes outside a single null set. -/
theorem edp079P7_simultaneous_modal_representatives
    {ρ ν γ ε κ c E₀ : ℝ} {Vp P : ℝ → ℝ}
    {u₀ u₁ : Lp ℝ 2 (space L)} {u p w v q : Lp ℝ 2 (rect T L)}
    (H : EDP079P7SpectralRealization F T ρ ν γ ε κ c Vp P u₀ u₁ E₀ u p w v q) :
    ∃ A B : ℕ → ℝ → ℝ,
      (∀ k, AbsolutelyContinuousOnInterval (A k) 0 T ∧
        AbsolutelyContinuousOnInterval (B k) 0 T ∧
        A k 0 = (∫ x, u₀ x * (edp079P4Mode F k).phi x ∂space L) ∧
        B k 0 = (∫ x, u₁ x * (edp079P4Mode F k).phi x ∂space L) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) T,
          ρ / 2 * B k t ^ 2 + ε * F.eigenvalue k / 2 * A k t ^ 2 =
            ρ / 2 * B k 0 ^ 2 + ε * F.eigenvalue k / 2 * A k 0 ^ 2 +
              ∫ s in (0 : ℝ)..t,
                -(γ * B k s ^ 2) - B k s * edp079P7ModalExchange F ν κ c Vp u p w q k s) ∧
      ∀ᵐ t ∂space T,
        (∀ k, edp079P7Coeff F u k t = A k t ∧ edp079P7Coeff F v k t = B k t) ∧
        HasSum (fun k => B k t ^ 2) (∫ x, v (t,x) ^ 2 ∂space L) ∧
        HasSum (fun k => F.eigenvalue k * A k t ^ 2)
          (∫ x, w (t,x) ^ 2 ∂space L) := by
  choose A B hA hB hA0 hB0 hAu hBv hbal using H.balance
  refine ⟨A, B, fun k => ⟨hA k, hB k, hA0 k, hB0 k, hbal k⟩, ?_⟩
  filter_upwards [ae_all_iff.2 (fun k => (hAu k).and (hBv k)), H.parseval] with t ht hp
  refine ⟨ht, ?_, ?_⟩
  · convert hp.1 using 1
    funext k
    rw [(ht k).2]
  · convert hp.2.1 using 1
    funext k
    rw [(ht k).1]

private theorem summable_continuous_modes_of_ae_bound {T C : ℝ} (hT : 0 < T)
    (f : ℕ → ℝ → ℝ) (E : ℝ → ℝ)
    (hf : ∀ k, ContinuousOn (f k) (Set.Icc 0 T))
    (hnonneg : ∀ k t, t ∈ Set.Icc (0 : ℝ) T → 0 ≤ f k t)
    (hbound : ∀ᵐ t ∂space T, HasSum (fun k => f k t) (E t) ∧ E t ≤ C) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      Summable (fun k => f k t) ∧ (∑' k, f k t) ≤ C := by
  intro t ht
  have hfinite (n : ℕ) : (∑ k ∈ Finset.range n, f k t) ≤ C := by
    let S : ℝ → ℝ := fun s => ∑ k ∈ Finset.range n, f k s
    have hS : ContinuousOn S (Set.Icc 0 T) :=
      continuousOn_finsetSum _ (fun k _ => hf k)
    have hzero : (fun s => max (S s - C) 0) =ᵐ[space T] (fun _ => 0) := by
      filter_upwards [hbound, ae_restrict_mem (μ := volume) measurableSet_Icc] with s hs hsi
      have hsum := hs.1.summable.sum_le_tsum (Finset.range n) (fun k _ => hnonneg k s hsi)
      rw [hs.1.tsum_eq] at hsum
      exact max_eq_right (sub_nonpos.mpr (hsum.trans hs.2))
    have hpoint := Measure.eqOn_Icc_of_ae_eq (μ := volume) (ne_of_lt hT) hzero
      ((hS.sub continuousOn_const).sup continuousOn_const) continuousOn_const
    have hp := hpoint ht
    exact sub_nonpos.mp (le_trans (le_max_left _ _) (le_of_eq hp))
  exact ⟨summable_of_sum_range_le (fun k => hnonneg k t ht) hfinite,
    Real.tsum_le_of_sum_range_le (fun k => hnonneg k t ht) hfinite⟩

/-- Uniform almost-everywhere P2 slice bounds make both modal energy series
summable and bounded at every time, including exceptional time slices. -/
theorem edp079P7_modal_representatives_energy_bounded
    {ρ ν γ ε κ c E₀ Cw Cv : ℝ} {Vp P : ℝ → ℝ}
    {u₀ u₁ : Lp ℝ 2 (space L)} {u p w v q : Lp ℝ 2 (rect T L)}
    (hT : 0 < T)
    (H : EDP079P7SpectralRealization F T ρ ν γ ε κ c Vp P u₀ u₁ E₀ u p w v q)
    (hbound : ∀ᵐ t ∂space T,
      (∫ x, v (t,x) ^ 2 ∂space L) ≤ Cv ∧
      (∫ x, w (t,x) ^ 2 ∂space L) ≤ Cw) :
    ∃ A B : ℕ → ℝ → ℝ,
      (∀ k, AbsolutelyContinuousOnInterval (A k) 0 T ∧
        AbsolutelyContinuousOnInterval (B k) 0 T ∧
        A k 0 = (∫ x, u₀ x * (edp079P4Mode F k).phi x ∂space L) ∧
        B k 0 = (∫ x, u₁ x * (edp079P4Mode F k).phi x ∂space L)) ∧
      (∀ᵐ t ∂space T, ∀ k,
        edp079P7Coeff F u k t = A k t ∧ edp079P7Coeff F v k t = B k t) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        Summable (fun k => B k t ^ 2) ∧ (∑' k, B k t ^ 2) ≤ Cv ∧
        Summable (fun k => F.eigenvalue k * A k t ^ 2) ∧
        (∑' k, F.eigenvalue k * A k t ^ 2) ≤ Cw := by
  obtain ⟨A, B, hreg, hae⟩ := edp079P7_simultaneous_modal_representatives F H
  have hv := summable_continuous_modes_of_ae_bound hT
    (fun k t => B k t ^ 2) (fun t => ∫ x, v (t,x) ^ 2 ∂space L)
    (fun k => by simpa only [Set.uIcc_of_le hT.le] using (hreg k).2.1.continuousOn.fun_pow 2)
    (fun k t _ => sq_nonneg (B k t))
    (by filter_upwards [hae, hbound] with t ht hb; exact ⟨ht.2.1, hb.1⟩)
  have hw := summable_continuous_modes_of_ae_bound hT
    (fun k t => F.eigenvalue k * A k t ^ 2)
    (fun t => ∫ x, w (t,x) ^ 2 ∂space L)
    (fun k => by
      simpa only [Set.uIcc_of_le hT.le] using
        continuousOn_const.fun_mul ((hreg k).1.continuousOn.fun_pow 2))
    (fun k t _ => mul_nonneg (F.eigenvalue_pos k).le (sq_nonneg (A k t)))
    (by filter_upwards [hae, hbound] with t ht hb; exact ⟨ht.2.2, hb.2⟩)
  refine ⟨A, B, fun k => ⟨(hreg k).1, (hreg k).2.1,
    (hreg k).2.2.1, (hreg k).2.2.2.1⟩, ?_, ?_⟩
  · exact hae.mono fun _ ht => ht.1
  · intro t ht
    exact ⟨(hv t ht).1, (hv t ht).2, (hw t ht).1, (hw t ht).2⟩

private theorem ac_hasDerivAt_of_ae_continuous_derivative {T : ℝ} (hT : 0 < T)
    {A B : ℝ → ℝ} (hA : AbsolutelyContinuousOnInterval A 0 T)
    (hB : ContinuousOn B (Set.Icc 0 T))
    (hder : ∀ᵐ t ∂space T, HasDerivAt A (B t) t) :
    ∀ t ∈ Set.Ioo (0 : ℝ) T, HasDerivAt A (B t) t := by
  have hprim (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
      A t = A 0 + ∫ s in (0 : ℝ)..t, B s := by
    have hsub : Set.uIcc (0 : ℝ) t ⊆ Set.uIcc 0 T := by
      rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hT.le]
      exact Set.Icc_subset_Icc_right ht.2
    have hI : (∫ s in (0 : ℝ)..t, deriv A s) = ∫ s in (0 : ℝ)..t, B s := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hder] with s hs hst
      have hsI : s ∈ Set.Icc (0 : ℝ) T := by
        simpa only [Set.uIcc_of_le hT.le] using hsub (Set.uIoc_subset_uIcc hst)
      rw [(hs hsI).deriv]
    have hFTC := (hA.mono hsub).integral_deriv_eq_sub
    rw [hI] at hFTC
    linarith
  intro t ht
  have hBt : ContinuousAt B t :=
    hB.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hBi : IntervalIntegrable B volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    apply hB.mono
    rw [Set.uIcc_of_le ht.1.le]
    exact Set.Icc_subset_Icc_right ht.2.le
  have hBmeas : StronglyMeasurableAtFilter B (𝓝 t) volume :=
    (hB.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
  have hd := (intervalIntegral.integral_hasDerivAt_right hBi
    hBmeas hBt).const_add (A 0)
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact hprim s ⟨hs.1.le, hs.2.le⟩

/-- Simultaneous continuous representatives of a P4 modal limit satisfy
the kinematic equation at every interior time. -/
theorem edp079P7_modal_representatives_kinematics (M : Limit) (hT : 0 < T)
    (A B : ℕ → ℝ → ℝ)
    (hA : ∀ k, AbsolutelyContinuousOnInterval (A k) 0 T)
    (hB : ∀ k, AbsolutelyContinuousOnInterval (B k) 0 T)
    (hae : ∀ᵐ t ∂space T, ∀ k,
      edp079P7Coeff F u k t = A k t ∧ edp079P7Coeff F v k t = B k t) :
    ∀ k t, t ∈ Set.Ioo (0 : ℝ) T → HasDerivAt (A k) (B k t) t := by
  intro k
  obtain ⟨A₀, hA₀, _, hA₀eq, hA₀der, _⟩ :=
    edp079P7_modal_kinematics F a M hT.le k
  have hk := (ae_all_iff.1 hae) k
  have heq : Set.EqOn A₀ (A k) (Set.Icc (0 : ℝ) T) :=
    Measure.eqOn_Icc_of_ae_eq (μ := volume) (ne_of_lt hT)
      (hA₀eq.symm.trans (hk.mono fun _ h => h.1))
      (by simpa only [Set.uIcc_of_le hT.le] using hA₀.continuousOn)
      (by simpa only [Set.uIcc_of_le hT.le] using (hA k).continuousOn)
  have hder : ∀ᵐ t ∂space T, HasDerivAt A₀ (B k t) t := by
    filter_upwards [hA₀der, hk] with t hd he
    rw [← he.2]
    exact hd
  have hpoint := ac_hasDerivAt_of_ae_continuous_derivative hT hA₀
    (by simpa only [Set.uIcc_of_le hT.le] using (hB k).continuousOn) hder
  intro t ht
  apply (hpoint t ht).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
  exact (heq ⟨hx.1.le, hx.2.le⟩).symm

/-- Every P4 limit obeying the weighted P5 inequalities is spectrally realized. -/
theorem edp079P7_spectral_realization (M : Limit) (hT : 0 ≤ T) (hρ : 0 < ρ) {P : ℝ → ℝ} {E₀ : ℝ}
    (hE : ∀ η : EDP079P5EnergyTest T, edp079P5Energy (rect T L) (fun z => -η.eta' z.1) ρ ε c P u p w v +
      edp079P5DissipationWork (rect T L) (fun z => η.eta z.1) ν γ κ p v q ≤ η.eta 0 * E₀) :
    EDP079P7SpectralRealization F T ρ ν γ ε κ c Vp P u₀ u₁ E₀ u p w v q where
  parseval := by
    filter_upwards [edp079P7_energy_parseval F a M, edp079P7_viscous_parseval F a M] with t h₁ h₂
    exact ⟨h₁.1, h₁.2, h₂⟩
  rate := edp079P7_modal_rate_equation F a M hT hρ
  balance := edp079P7_modal_energy_balance F a M hT hρ
  gauge := edp079P7_window_gauge_balance F a M hT hρ
  inequality η := edp079P7_spectral_energy_inequality F a M η (hE η)

/-- P7: under the hypotheses of P5, the weak solution is realized spectrally,
with the energy of the prescribed data. -/
theorem edp079_spectral_realization_of_virial_smallness_on_interval (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c B K : ℝ} (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    (hs : ∀ n t, t ∈ Set.Icc (0 : ℝ) T → ∀ k : Fin n,
      edp079GalerkinTrajectoryModeResidual (F.finite n).toGalerkinFamily
        (a n) ρ ν γ ε κ c Vprime t k = 0)
    (ha : ∀ n, Continuous (a n).dAcceleration)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField F a n (t,x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P4VelocityField F a n (t,x) ^ 2) ≤ K)
    (hsmall : 4 * |c| * L * B * edp079VirialA2Constant < ε)
    {u₀ p₀ w₀ u₁ : Lp ℝ 2 (space L)} (I : EDP079P5PreparedData F a u₀ p₀ w₀ u₁)
    (hd : EDP079P4SpatialDensity F) :
    ∃ (s : ℕ → ℕ) (u p w v q : Lp ℝ 2 (rect T L)),
      EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q ∧
      EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime u₀ u₁ u p w v q ∧
      EDP079P7SpectralRealization F T ρ ν γ ε κ c Vprime P u₀ u₁
        (edp079ExactTotalEnergy L ρ ε c P u₀ p₀ w₀ u₁) u p w v q := by
  obtain ⟨s, u, p, w, v, q, M, H, hE⟩ :=
    edp079_energy_solution_of_virial_smallness_on_interval
      F a hL hT hρ hν hγ hP hVp hs ha hB hK hsmall I hd
  exact ⟨s, u, p, w, v, q, M, H, edp079P7_spectral_realization F a M hT hρ hE⟩

/-- P7 realization under the global Galerkin system. -/
theorem edp079_spectral_realization_of_virial_smallness (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c B K : ℝ} (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    (hs : ∀ n, EDP079GalerkinTrajectorySystem (F.finite n).toGalerkinFamily (a n) ρ ν γ ε κ c Vprime)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField F a n (t,x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P4VelocityField F a n (t,x) ^ 2) ≤ K)
    (hsmall : 4 * |c| * L * B * edp079VirialA2Constant < ε)
    {u₀ p₀ w₀ u₁ : Lp ℝ 2 (space L)} (I : EDP079P5PreparedData F a u₀ p₀ w₀ u₁)
    (hd : EDP079P4SpatialDensity F) :
    ∃ (s : ℕ → ℕ) (u p w v q : Lp ℝ 2 (rect T L)),
      EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q ∧
      EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime u₀ u₁ u p w v q ∧
      EDP079P7SpectralRealization F T ρ ν γ ε κ c Vprime P u₀ u₁
        (edp079ExactTotalEnergy L ρ ε c P u₀ p₀ w₀ u₁) u p w v q :=
  edp079_spectral_realization_of_virial_smallness_on_interval F a hL hT hρ hν hγ hP hVp
    (fun n t _ => hs n t)
    (fun n => edp079GalerkinTrajectory_acceleration_continuous_of_system
      (F.finite n).toEDP079IntervalIndependentGalerkinFamily
      hL ρ ν γ ε κ c Vprime hρ.ne' hVp (a n) (hs n))
    hB hK hsmall I hd

#print axioms edp079P7_simultaneous_modal_representatives
#print axioms edp079P7_modal_representatives_energy_bounded
#print axioms edp079P7_modal_representatives_kinematics

end EDP079

module

public import MCDS.EDP079LinearSpectrumP10

@[expose] public section

/-! A compact-sphere crossing lemma for finite-dimensional Galerkin pencils. -/

open Set Metric Matrix Filter Topology
open scoped Matrix

namespace EDP079

theorem compact_sphere_minimum_crossing
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Q : ℝ → E → ℝ) (hQ : Continuous ↿Q)
    (v : E) (R : ℝ) (hR : 0 < R)
    (hneg : Q 0 v < 0)
    (hpos : ∀ x ∈ sphere (0 : E) ‖v‖, 0 < Q R x) :
    ∃ r ∈ Ioo (0 : ℝ) R, ∃ w ∈ sphere (0 : E) ‖v‖,
      Q r w = 0 ∧ ∀ x ∈ sphere (0 : E) ‖v‖, 0 ≤ Q r x := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  let S := sphere (0 : E) ‖v‖
  have hS : IsCompact S := isCompact_sphere _ _
  have hvS : v ∈ S := by simp [S]
  have hSne : S.Nonempty := ⟨v, hvS⟩
  have hcont (t : ℝ) : Continuous (Q t) :=
    hQ.comp (continuous_const.prodMk continuous_id)
  let f : ℝ → ℝ := fun t => sInf ((Q t) '' S)
  have hf : Continuous f := hS.continuous_sInf hQ
  have hf0 : f 0 < 0 := by
    obtain ⟨x, hx, hmin, hle⟩ :=
      hS.exists_sInf_image_eq_and_le hSne (hcont 0).continuousOn
    dsimp [f]
    rw [hmin]
    exact lt_of_le_of_lt (hle v hvS) hneg
  have hfR : 0 < f R := by
    dsimp [f]
    apply (hS.lt_sInf_iff_of_continuous hSne (hcont R).continuousOn 0).2
    exact hpos
  have hz : (0 : ℝ) ∈ f '' Icc 0 R :=
    intermediate_value_Icc hR.le hf.continuousOn ⟨hf0.le, hfR.le⟩
  obtain ⟨r, hr, hfr⟩ := hz
  have hr0 : 0 < r := by
    have hrne : r ≠ 0 := by
      intro heq
      rw [heq] at hfr
      linarith
    exact lt_of_le_of_ne hr.1 (Ne.symm hrne)
  have hrR : r < R := by
    have hrne : r ≠ R := by
      intro heq
      rw [heq] at hfr
      linarith
    exact lt_of_le_of_ne hr.2 hrne
  obtain ⟨w, hw, hmin, hle⟩ :=
    hS.exists_sInf_image_eq_and_le hSne (hcont r).continuousOn
  refine ⟨r, ⟨hr0, hrR⟩, w, hw, ?_, ?_⟩
  · change f r = Q r w at hmin
    linarith
  · intro x hx
    change f r = Q r w at hmin
    have := hle x hx
    linarith

noncomputable def galerkinPencil {n : ℕ}
    (M D K : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :=
  t ^ 2 • M + t • D + K

noncomputable def galerkinQuadratic {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  x ⬝ᵥ (A *ᵥ x)

theorem galerkin_pencil_quadratic_continuous {n : ℕ}
    (M D K : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun p : ℝ × (Fin n → ℝ) =>
      galerkinQuadratic (galerkinPencil M D K p.1) p.2) := by
  simp only [galerkinQuadratic, galerkinPencil, dotProduct, Matrix.mulVec,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

theorem galerkin_quadratic_scale {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (a : ℝ) :
    galerkinQuadratic A (a • x) = a ^ 2 * galerkinQuadratic A x := by
  simp only [galerkinQuadratic, Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  ring

theorem galerkin_pencil_quadratic {n : ℕ}
    (M D K : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (x : Fin n → ℝ) :
    galerkinQuadratic (galerkinPencil M D K t) x =
      t ^ 2 * galerkinQuadratic M x + t * galerkinQuadratic D x +
        galerkinQuadratic K x := by
  simp [galerkinQuadratic, galerkinPencil, Matrix.add_mulVec,
    Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]

theorem galerkin_pencil_eventually_positive {n : ℕ}
    (M D K : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.PosDef) (hD : D.PosSemidef)
    (v : Fin n → ℝ) (hv : v ≠ 0) :
    ∃ R : ℝ, 0 < R ∧
      ∀ x ∈ sphere (0 : Fin n → ℝ) ‖v‖,
        0 < galerkinQuadratic (galerkinPencil M D K R) x := by
  have : ProperSpace (Fin n → ℝ) := FiniteDimensional.proper ℝ _
  let S := sphere (0 : Fin n → ℝ) ‖v‖
  have hS : IsCompact S := isCompact_sphere _ _
  have hSne : S.Nonempty := ⟨v, by simp [S]⟩
  have hcont (A : Matrix (Fin n) (Fin n) ℝ) : Continuous (galerkinQuadratic A) := by
    change Continuous (fun x => galerkinQuadratic A x)
    simp only [galerkinQuadratic, dotProduct, Matrix.mulVec]
    fun_prop
  obtain ⟨u, hu, _, huMin⟩ := hS.exists_sInf_image_eq_and_le hSne (hcont M).continuousOn
  obtain ⟨z, hz, _, hzMin⟩ := hS.exists_sInf_image_eq_and_le hSne (hcont K).continuousOn
  let δ := galerkinQuadratic M u
  let b := galerkinQuadratic K z
  have hu0 : u ≠ 0 := by
    have hn : ‖u‖ = ‖v‖ := by simpa [S] using hu
    intro heq
    rw [heq, norm_zero] at hn
    exact hv (norm_eq_zero.mp hn.symm)
  have hδ : 0 < δ := by
    simpa [δ, galerkinQuadratic] using hM.dotProduct_mulVec_pos hu0
  let R := 1 + |b| / δ
  have hR1 : 1 ≤ R := by
    dsimp [R]
    have := div_nonneg (abs_nonneg b) hδ.le
    linarith
  have hR : 0 < R := by linarith
  have hRbound : |b| + δ = R * δ := by
    dsimp [R]
    field_simp
    ring
  refine ⟨R, hR, ?_⟩
  intro x hx
  have hmx : δ ≤ galerkinQuadratic M x := huMin x hx
  have hkx : b ≤ galerkinQuadratic K x := hzMin x hx
  have hdx : 0 ≤ galerkinQuadratic D x := by
    simpa [galerkinQuadratic] using hD.dotProduct_mulVec_nonneg x
  have hmul := mul_le_mul_of_nonneg_left hmx (sq_nonneg R)
  have hdpos := mul_nonneg hR.le hdx
  have hlarge : R * δ ≤ R ^ 2 * δ := by
    have := mul_nonneg (mul_nonneg (by linarith : 0 ≤ R - 1) hR.le) hδ.le
    nlinarith
  rw [galerkin_pencil_quadratic]
  have habs : -|b| ≤ b := neg_abs_le b
  linarith

/-- A negative stiffness direction forces a positive real characteristic root.
The damping need only be positive semidefinite. -/
theorem galerkin_negative_stiffness_positive_root {n : ℕ}
    (M D K : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.PosDef) (hD : D.PosSemidef) (hK : K.IsHermitian)
    (v : Fin n → ℝ) (hv : v ≠ 0) (hneg : galerkinQuadratic K v < 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ w : Fin n → ℝ, w ≠ 0 ∧
      galerkinPencil M D K r *ᵥ w = 0 ∧
      (galerkinPencil M D K r).det = 0 := by
  obtain ⟨R, hR, hpos⟩ := galerkin_pencil_eventually_positive M D K hM hD v hv
  have hQneg : galerkinQuadratic (galerkinPencil M D K 0) v < 0 := by
    simpa [galerkin_pencil_quadratic] using hneg
  obtain ⟨r, hr, w, hw, hwzero, hnonneg⟩ :=
    compact_sphere_minimum_crossing
      (fun t x => galerkinQuadratic (galerkinPencil M D K t) x)
      (galerkin_pencil_quadratic_continuous M D K) v R hR hQneg hpos
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hwnorm : ‖w‖ = ‖v‖ := by simpa using hw
  have hwne : w ≠ 0 := by
    intro heq
    rw [heq, norm_zero] at hwnorm
    linarith
  let A := galerkinPencil M D K r
  have hherm : A.IsHermitian := by
    dsimp [A, galerkinPencil]
    exact ((hM.isHermitian.smul (IsSelfAdjoint.all _)).add
      (hD.isHermitian.smul (IsSelfAdjoint.all _))).add hK
  have hnonnegAll (x : Fin n → ℝ) : 0 ≤ galerkinQuadratic A x := by
    by_cases hx : x = 0
    · subst x
      simp [galerkinQuadratic]
    · have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let a := ‖v‖ / ‖x‖
      have ha : 0 < a := div_pos hvnorm hxnorm
      have hax : a • x ∈ sphere (0 : Fin n → ℝ) ‖v‖ := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
        dsimp [a]
        exact div_mul_cancel₀ _ (ne_of_gt hxnorm)
      have hs := hnonneg (a • x) hax
      change 0 ≤ galerkinQuadratic A (a • x) at hs
      rw [galerkin_quadratic_scale] at hs
      exact (mul_nonneg_iff_of_pos_left (sq_pos_of_pos ha)).mp hs
  have hsemidef : A.PosSemidef :=
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm (by
      intro x
      simpa [galerkinQuadratic] using hnonnegAll x)
  have hwq : star w ⬝ᵥ (A *ᵥ w) = 0 := by
    simpa [A, galerkinQuadratic] using hwzero
  have hwker : A *ᵥ w = 0 := hsemidef.dotProduct_mulVec_zero_iff.mp hwq
  have hdet : A.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hwne, hwker⟩
  exact ⟨r, hr.1, w, hwne, hwker, hdet⟩

/-- The characteristic root yields an exponentially growing solution of the
finite-dimensional second-order system, with its derivatives checked. -/
theorem galerkin_negative_stiffness_exponential_mode {n : ℕ}
    (M D K : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.PosDef) (hD : D.PosSemidef) (hK : K.IsHermitian)
    (v : Fin n → ℝ) (hv : v ≠ 0) (hneg : galerkinQuadratic K v < 0) :
    ∃ (r : ℝ) (w : Fin n → ℝ), 0 < r ∧ w ≠ 0 ∧
      (galerkinPencil M D K r).det = 0 ∧
      (∀ (t : ℝ) (i : Fin n),
        HasDerivAt (fun s => Real.exp (r * s) * w i)
          (r * Real.exp (r * t) * w i) t ∧
        HasDerivAt (fun s => r * Real.exp (r * s) * w i)
          (r ^ 2 * Real.exp (r * t) * w i) t) ∧
      (∀ t : ℝ,
        M *ᵥ ((r ^ 2 * Real.exp (r * t)) • w) +
          D *ᵥ ((r * Real.exp (r * t)) • w) +
          K *ᵥ (Real.exp (r * t) • w) = 0) ∧
      Tendsto (fun t : ℝ => ‖Real.exp (r * t) • w‖) atTop atTop := by
  obtain ⟨r, hr, w, hw, hker, hdet⟩ :=
    galerkin_negative_stiffness_positive_root M D K hM hD hK v hv hneg
  refine ⟨r, w, hr, hw, hdet, ?_, ?_, ?_⟩
  · intro t i
    have hd : HasDerivAt (fun s => Real.exp (r * s))
        (r * Real.exp (r * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul r).exp
    constructor
    · exact hd.mul_const _
    · convert (hd.const_mul r).mul_const (w i) using 1
      ring
  · intro t
    ext i
    have hi := congrFun hker i
    simp only [galerkinPencil, Matrix.add_mulVec, Matrix.smul_mulVec,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    simp only [Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply]
    have hh := congrArg (fun z : ℝ => z * Real.exp (r * t)) hi
    nlinarith
  · have hexp := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hr)
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have h := hexp.atTop_mul_const hwpos
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Function.comp_def, id_eq] using h

#print axioms compact_sphere_minimum_crossing
#print axioms galerkin_pencil_eventually_positive
#print axioms galerkin_negative_stiffness_positive_root
#print axioms galerkin_negative_stiffness_exponential_mode

end EDP079

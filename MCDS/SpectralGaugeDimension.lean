import MCDS.SpectralPairwiseTransfer

open BigOperators

namespace SpectralPairwiseTransfer

/-- Skew transfers with zero divergence on a finite complete graph. -/
def GaugeSpace (n : ℕ) : Submodule ℝ (Fin n → Fin n → ℝ) where
  carrier := {T | (∀ i j, T i j = -T j i) ∧ (∀ i, ∑ j, T i j = 0)}
  zero_mem' := by simp
  add_mem' := by
    intro T U hT hU
    constructor
    · intro i j
      simp only [Pi.add_apply, hT.1 i j, hU.1 i j]
      ring
    · intro i
      simp [Finset.sum_add_distrib, hT.2 i, hU.2 i]
  smul_mem' := by
    intro c T hT
    constructor
    · intro i j
      simp only [Pi.smul_apply, smul_eq_mul, hT.1 i j]
      ring
    · intro i
      change (∑ j, c * T i j) = 0
      rw [← Finset.mul_sum, hT.2 i, mul_zero]

abbrev InternalEdge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- The unique skew matrix with the specified strictly upper entries. -/
def edgeMatrix {n : ℕ} (x : InternalEdge n → ℝ) (i j : Fin n) : ℝ :=
  if h : i < j then x ⟨(i, j), h⟩
  else if h : j < i then -x ⟨(j, i), h⟩
  else 0

theorem edgeMatrix_skew {n : ℕ} (x : InternalEdge n → ℝ) (i j : Fin n) :
    edgeMatrix x i j = -edgeMatrix x j i := by
  rcases lt_trichotomy i j with h | h | h
  · simp [edgeMatrix, h, not_lt_of_ge h.le]
  · subst j
    simp [edgeMatrix]
  · simp [edgeMatrix, h, not_lt_of_ge h.le]

/-- Complete an interior skew matrix with a root vertex and zero row sums. -/
def rootComplete {n : ℕ} (B : Fin n → Fin n → ℝ) :
    Fin (n + 1) → Fin (n + 1) → ℝ :=
  Fin.cases (Fin.cases 0 (fun j => ∑ k, B j k))
    (fun i => Fin.cases (-(∑ k, B i k)) (fun j => B i j))

theorem rootComplete_skew {n : ℕ} (B : Fin n → Fin n → ℝ)
    (hB : ∀ i j, B i j = -B j i) (i j : Fin (n + 1)) :
    rootComplete B i j = -rootComplete B j i := by
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j <;> simp [rootComplete]
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp [rootComplete]
    · simpa [rootComplete] using hB i j

theorem rootComplete_rows {n : ℕ} (B : Fin n → Fin n → ℝ)
    (hB : ∀ i j, B i j = -B j i) (i : Fin (n + 1)) :
    ∑ j, rootComplete B i j = 0 := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa [rootComplete, Fin.sum_univ_succ] using sum_rows_eq_zero B hB
  · simp [rootComplete, Fin.sum_univ_succ]

/-- Restriction to oriented edges away from the root. -/
def gaugeRestriction (n : ℕ) :
    GaugeSpace (n + 1) →ₗ[ℝ] (InternalEdge n → ℝ) where
  toFun T p := T.1 p.1.1.succ p.1.2.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem gaugeRestriction_injective (n : ℕ) :
    Function.Injective (gaugeRestriction n) := by
  intro T U h
  apply Subtype.ext
  apply pairwise_unique_of_root_edges T.1 U.1 0 T.2.1 U.2.1
  · intro i
    rw [T.2.2 i, U.2.2 i]
  · intro i j hi hj
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
    rcases lt_trichotomy i j with hij | hij | hij
    · exact congrFun h ⟨(i, j), hij⟩
    · subst j
      linarith [T.2.1 i.succ i.succ, U.2.1 i.succ i.succ]
    · have he := congrFun h ⟨(j, i), hij⟩
      change T.1 j.succ i.succ = U.1 j.succ i.succ at he
      linarith [T.2.1 i.succ j.succ, U.2.1 i.succ j.succ]

theorem gaugeRestriction_surjective (n : ℕ) :
    Function.Surjective (gaugeRestriction n) := by
  intro x
  let B : Fin n → Fin n → ℝ := edgeMatrix x
  let T : GaugeSpace (n + 1) :=
    ⟨rootComplete B, rootComplete_skew B (edgeMatrix_skew x),
      rootComplete_rows B (edgeMatrix_skew x)⟩
  refine ⟨T, ?_⟩
  funext p
  simp [gaugeRestriction, T, B, rootComplete, edgeMatrix, p.2]

/-- The circulation space is linearly equivalent to the free edge coordinates
between all vertices other than the root. -/
noncomputable def gaugeCoordinates (n : ℕ) :
    GaugeSpace (n + 1) ≃ₗ[ℝ] (InternalEdge n → ℝ) :=
  LinearEquiv.ofBijective (gaugeRestriction n)
    ⟨gaugeRestriction_injective n, gaugeRestriction_surjective n⟩

theorem gaugeSpace_finrank_succ (n : ℕ) :
    Module.finrank ℝ (GaugeSpace (n + 1)) = n.choose 2 := by
  calc
    _ = Module.finrank ℝ (InternalEdge n → ℝ) :=
      LinearEquiv.finrank_eq (gaugeCoordinates n)
    _ = Fintype.card (InternalEdge n) := Module.finrank_fintype_fun_eq_card ℝ
    _ = n.choose 2 := by
      simpa [InternalEdge, Fintype.card_subtype] using
        (Fintype.card_product_filter_lt (α := Fin n))

theorem gaugeSpace_finrank (N : ℕ) :
    Module.finrank ℝ (GaugeSpace N) = (N - 1) * (N - 2) / 2 := by
  cases N with
  | zero =>
    have : Subsingleton (GaugeSpace 0) :=
      ⟨fun T U => Subtype.ext (funext fun i => Fin.elim0 i)⟩
    simpa using (Module.finrank_zero_of_subsingleton (R := ℝ) (M := GaugeSpace 0))
  | succ n =>
    simpa [Nat.choose_two_right, Nat.succ_eq_add_one] using gaugeSpace_finrank_succ n

end SpectralPairwiseTransfer

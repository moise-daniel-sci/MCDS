module

public import MCDS.SpectralEvolutionSystem

@[expose] public section

open BigOperators SpectralEvolutionSystem

namespace SpectralPairwiseTransfer

variable {ι : Type*} [Fintype ι]

/-- A balanced modal profile has a symmetric-choice representation on the
complete graph. This construction does not assert physical locality. -/
noncomputable def balancedTransfer (d : ι → ℝ) (i j : ι) : ℝ :=
  (d i - d j) / Fintype.card ι

theorem balancedTransfer_skew (d : ι → ℝ) (i j : ι) :
    balancedTransfer d i j = -balancedTransfer d j i := by
  simp only [balancedTransfer]
  ring

theorem balancedTransfer_row (d : ι → ℝ) (hzero : ∑ i, d i = 0) (i : ι) :
    ∑ j, balancedTransfer d i j = d i := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Fintype.card_pos_iff.mpr ⟨i⟩))
  simp only [balancedTransfer, ← Finset.sum_div, Finset.sum_sub_distrib,
    hzero, sub_zero, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- Pairwise skew transfers necessarily have zero total divergence. -/
theorem sum_rows_eq_zero (T : ι → ι → ℝ)
    (hskew : ∀ i j, T i j = -T j i) :
    (∑ i, ∑ j, T i j) = 0 := by
  have hswap : (∑ i, ∑ j, T i j) = -(∑ i, ∑ j, T i j) := by
    calc
      (∑ i, ∑ j, T i j) = ∑ j, ∑ i, T i j := Finset.sum_comm
      _ = ∑ j, ∑ i, -T j i := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        exact hskew i j
      _ = -(∑ j, ∑ i, T j i) := by simp
  linarith

/-- For a finite modal set, exact total neutrality is necessary and sufficient
for an antisymmetric pairwise representation, including the empty set. -/
theorem zero_sum_iff_pairwise (d : ι → ℝ) :
    (∑ i, d i = 0) ↔
      ∃ T : ι → ι → ℝ,
        (∀ i j, T i j = -T j i) ∧ (∀ i, d i = ∑ j, T i j) := by
  constructor
  · intro h
    exact ⟨balancedTransfer d, balancedTransfer_skew d,
      fun i => (balancedTransfer_row d h i).symm⟩
  · rintro ⟨T, hskew, hrow⟩
    simp_rw [hrow]
    exact sum_rows_eq_zero T hskew

/-- Two representations of the same modal profile differ by a divergence-free
skew circulation; conversely such a circulation preserves the profile. -/
theorem same_rows_iff_zero_difference (T U : ι → ι → ℝ) :
    (∀ i, (∑ j, T i j) = ∑ j, U i j) ↔
      ∀ i, ∑ j, (T i j - U i j) = 0 := by
  simp only [Finset.sum_sub_distrib, sub_eq_zero]

/-- On a complete finite graph, a skew transfer with prescribed row sums is
determined by its edges not incident to a chosen root. -/
theorem pairwise_unique_of_root_edges
    (T U : ι → ι → ℝ) (root : ι)
    (hT : ∀ i j, T i j = -T j i) (hU : ∀ i j, U i j = -U j i)
    (hrow : ∀ i, (∑ j, T i j) = ∑ j, U i j)
    (hinterior : ∀ i j, i ≠ root → j ≠ root → T i j = U i j) :
    T = U := by
  classical
  have hdiff := (same_rows_iff_zero_difference T U).1 hrow
  have hroot : ∀ i, i ≠ root → T i root = U i root := by
    intro i hi
    have hsingle : (∑ j, (T i j - U i j)) = T i root - U i root := by
      apply Finset.sum_eq_single root
      · intro j _ hj
        rw [hinterior i j hi hj, sub_self]
      · simp
    have h := hdiff i
    rw [hsingle] at h
    exact sub_eq_zero.mp h
  funext i j
  by_cases hi : i = root
  · subst i
    by_cases hj : j = root
    · subst j
      linarith [hT root root, hU root root]
    · linarith [hT root j, hU root j, hroot j hj]
  · by_cases hj : j = root
    · subst j
      exact hroot i hi
    · exact hinterior i j hi hj

/-- The complete-graph construction preserves homogeneity of any degree. -/
theorem balancedTransfer_homogeneous (d : (ι → ℝ) → ι → ℝ) (m : ℕ)
    (hdegree : ∀ (c : ℝ) (a : ι → ℝ) i,
      d (fun k => c * a k) i = c ^ m * d a i)
    (c : ℝ) (a : ι → ℝ) (i j : ι) :
    balancedTransfer (d (fun k => c * a k)) i j =
      c ^ m * balancedTransfer (d a) i j := by
  simp only [balancedTransfer, hdegree]
  ring

/-- On two modes the row sums determine the skew transfer uniquely. -/
theorem pairwise_unique_fin_two (T U : Fin 2 → Fin 2 → ℝ)
    (hT : ∀ i j, T i j = -T j i) (hU : ∀ i j, U i j = -U j i)
    (hrow : ∀ i, (∑ j, T i j) = ∑ j, U i j) :
    T = U := by
  have h0 := hrow 0
  simp only [Fin.sum_univ_two] at h0
  funext i j
  fin_cases i <;> fin_cases j
  · change T 0 0 = U 0 0
    linarith [hT 0 0, hU 0 0]
  · change T 0 1 = U 0 1
    linarith [hT 0 0, hU 0 0]
  · change T 1 0 = U 1 0
    linarith [hT 0 0, hU 0 0, hT 0 1, hU 0 1]
  · change T 1 1 = U 1 1
    linarith [hT 1 1, hU 1 1]

/-- A nonzero circulation with zero divergence exists on three modes. -/
def threeCycle : Fin 3 → Fin 3 → ℝ :=
  ![![0, 1, -1], ![-1, 0, 1], ![1, -1, 0]]

theorem threeCycle_properties :
    (∀ i j, threeCycle i j = -threeCycle j i) ∧
      (∀ i, ∑ j, threeCycle i j = 0) ∧ threeCycle 0 1 ≠ 0 := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [threeCycle]
  · constructor
    · intro i
      fin_cases i <;> norm_num [threeCycle, Fin.sum_univ_succ]
    · norm_num [threeCycle]

/-- Every divergence-free skew matrix on three modes is one oriented cycle. -/
theorem threeMode_circulation_iff (C : Fin 3 → Fin 3 → ℝ) :
    ((∀ i j, C i j = -C j i) ∧ (∀ i, ∑ j, C i j = 0)) ↔
      ∃! c : ℝ, ∀ i j, C i j = c * threeCycle i j := by
  constructor
  · rintro ⟨hskew, hrow⟩
    have h0 := hrow 0
    have h1 := hrow 1
    simp only [Fin.sum_univ_three] at h0 h1
    refine ⟨C 0 1, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [threeCycle] <;>
        linarith [hskew 0 0, hskew 1 1, hskew 2 2,
          hskew 0 1, hskew 0 2, hskew 1 2]
    · intro c hc
      have h := hc 0 1
      simpa [threeCycle] using h.symm
  · rintro ⟨c, hc, _⟩
    constructor
    · intro i j
      rw [hc i j, hc j i, (threeCycle_properties.1 i j)]
      ring
    · intro i
      simp_rw [hc]
      rw [← Finset.mul_sum, (threeCycle_properties.2.1 i), mul_zero]

/-- Every compatible three-mode transfer is a fixed balanced representative
plus one uniquely determined cycle. -/
theorem threeMode_transfer_classification
    (d : Fin 3 → ℝ) (hzero : ∑ i, d i = 0) (T : Fin 3 → Fin 3 → ℝ) :
    ((∀ i j, T i j = -T j i) ∧ (∀ i, d i = ∑ j, T i j)) ↔
      ∃! c : ℝ, ∀ i j,
        T i j = balancedTransfer d i j + c * threeCycle i j := by
  constructor
  · rintro ⟨hskew, hrow⟩
    let C : Fin 3 → Fin 3 → ℝ := fun i j => T i j - balancedTransfer d i j
    have hC : (∀ i j, C i j = -C j i) ∧ (∀ i, ∑ j, C i j = 0) := by
      constructor
      · intro i j
        dsimp [C]
        linarith [hskew i j, balancedTransfer_skew d i j]
      · intro i
        simp only [C, Finset.sum_sub_distrib, balancedTransfer_row d hzero,
          ← hrow i, sub_self]
    rcases (threeMode_circulation_iff C).1 hC with ⟨c, hc, hunique⟩
    refine ⟨c, ?_, ?_⟩
    · intro i j
      have h := hc i j
      dsimp [C] at h
      linarith
    · intro c' hc'
      apply hunique c'
      intro i j
      dsimp [C]
      have h := hc' i j
      linarith
  · rintro ⟨c, hc, _⟩
    constructor
    · intro i j
      rw [hc i j, hc j i, balancedTransfer_skew d i j,
        (threeCycle_properties.1 i j)]
      ring
    · intro i
      simp_rw [hc]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum,
        balancedTransfer_row d hzero, (threeCycle_properties.2.1 i)]
      ring

/-- One prescribed edge removes the remaining three-mode circulation. -/
theorem threeMode_unique_of_edge (T U : Fin 3 → Fin 3 → ℝ)
    (hT : ∀ i j, T i j = -T j i) (hU : ∀ i j, U i j = -U j i)
    (hrow : ∀ i, (∑ j, T i j) = ∑ j, U i j) (hedge : T 0 1 = U 0 1) :
    T = U := by
  let C : Fin 3 → Fin 3 → ℝ := fun i j => T i j - U i j
  have hC : (∀ i j, C i j = -C j i) ∧ (∀ i, ∑ j, C i j = 0) := by
    constructor
    · intro i j
      dsimp [C]
      linarith [hT i j, hU i j]
    · exact (same_rows_iff_zero_difference T U).1 hrow
  rcases (threeMode_circulation_iff C).1 hC with ⟨c, hc, _⟩
  have hc0 : c = 0 := by
    have h := hc 0 1
    simp [C, threeCycle, hedge] at h
    exact h.symm
  funext i j
  have h := hc i j
  simp [C, hc0] at h
  exact sub_eq_zero.mp h

/-- A weighted skew modal rotation gives pairwise energy transfers directly. -/
def linearTransfer (w : ι → ℝ) (L : ι → ι → ℝ)
    (a : ι → ℝ) (i j : ι) : ℝ :=
  2 * w i * a i * L i j * a j

omit [Fintype ι] in
theorem linearTransfer_skew (w : ι → ℝ) (L : ι → ι → ℝ)
    (hskew : ∀ i j, w i * L i j + w j * L j i = 0)
    (a : ι → ℝ) (i j : ι) :
    linearTransfer w L a i j = -linearTransfer w L a j i := by
  have h : w i * L i j = -(w j * L j i) := by linarith [hskew i j]
  unfold linearTransfer
  calc
    2 * w i * a i * L i j * a j = 2 * (w i * L i j) * a i * a j := by ring
    _ = -(2 * w j * a j * L j i * a i) := by rw [h]; ring

theorem linearTransfer_row (w : ι → ℝ) (L : ι → ι → ℝ)
    (a : ι → ℝ) (i : ι) :
    (∑ j, linearTransfer w L a i j) =
      2 * w i * a i * (∑ j, L i j * a j) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [linearTransfer]
  ring

omit [Fintype ι] in
theorem linearTransfer_degree_two (w : ι → ℝ) (L : ι → ι → ℝ)
    (c : ℝ) (a : ι → ℝ) (i j : ι) :
    linearTransfer w L (fun k => c * a k) i j =
      c ^ 2 * linearTransfer w L a i j := by
  simp only [linearTransfer]
  ring

/-- Quadratic interaction rates produce cubic weighted transfers. -/
def quadraticTransfer (w : ι → ℝ) (C : ι → ι → ι → ℝ)
    (a : ι → ℝ) (i j : ι) : ℝ :=
  ∑ q, 2 * (w i * C i j q) * a i * a j * a q

theorem quadraticTransfer_skew (w : ι → ℝ) (C : ι → ι → ι → ℝ)
    (hskew : ∀ i j q, w i * C i j q + w j * C j i q = 0)
    (a : ι → ℝ) (i j : ι) :
    quadraticTransfer w C a i j = -quadraticTransfer w C a j i := by
  unfold quadraticTransfer
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro q _
  have h : w i * C i j q = -(w j * C j i q) := by linarith [hskew i j q]
  rw [h]
  ring

theorem quadraticTransfer_row (w : ι → ℝ) (C : ι → ι → ι → ℝ)
    (a : ι → ℝ) (i : ι) :
    (∑ j, quadraticTransfer w C a i j) =
      2 * w i * a i * (∑ j, ∑ q, C i j q * a j * a q) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  unfold quadraticTransfer
  apply Finset.sum_congr rfl
  intro q _
  ring

theorem quadraticTransfer_degree_three (w : ι → ℝ) (C : ι → ι → ι → ℝ)
    (c : ℝ) (a : ι → ℝ) (i j : ι) :
    quadraticTransfer w C (fun k => c * a k) i j =
      c ^ 3 * quadraticTransfer w C a i j := by
  unfold quadraticTransfer
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  ring

/-- A missing operator coupling and the same missing transfer edge select
the unique three-mode transfer of a weighted skew linear interaction. -/
theorem linearTransfer_unique_of_missing_edge
    (w : Fin 3 → ℝ) (L : Fin 3 → Fin 3 → ℝ)
    (hskew : ∀ i j, w i * L i j + w j * L j i = 0)
    (hmissing : L 0 1 = 0) (a : Fin 3 → ℝ)
    (T : Fin 3 → Fin 3 → ℝ)
    (hT : ∀ i j, T i j = -T j i)
    (hrow : ∀ i, (∑ j, T i j) =
      2 * w i * a i * (∑ j, L i j * a j))
    (hedge : T 0 1 = 0) :
    T = linearTransfer w L a := by
  apply threeMode_unique_of_edge T (linearTransfer w L a) hT
    (linearTransfer_skew w L hskew a)
  · intro i
    rw [hrow i, linearTransfer_row]
  · simp [hedge, linearTransfer, hmissing]

/-- The analogous selection criterion for a quadratic interaction tensor. -/
theorem quadraticTransfer_unique_of_missing_edge
    (w : Fin 3 → ℝ) (C : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hskew : ∀ i j q, w i * C i j q + w j * C j i q = 0)
    (hmissing : ∀ q, C 0 1 q = 0) (a : Fin 3 → ℝ)
    (T : Fin 3 → Fin 3 → ℝ)
    (hT : ∀ i j, T i j = -T j i)
    (hrow : ∀ i, (∑ j, T i j) =
      2 * w i * a i * (∑ j, ∑ q, C i j q * a j * a q))
    (hedge : T 0 1 = 0) :
    T = quadraticTransfer w C a := by
  apply threeMode_unique_of_edge T (quadraticTransfer w C a) hT
    (quadraticTransfer_skew w C hskew a)
  · intro i
    rw [hrow i, quadraticTransfer_row]
  · simp [hedge, quadraticTransfer, hmissing]

/-- A fully alternating tensor changes no quadratic field on the diagonal,
but can change its pairwise transfer by a nonzero circulation. -/
def alternatingThreeTensor (i j q : Fin 3) : ℝ :=
  threeCycle i j * threeCycle j q * threeCycle q i

theorem alternatingThreeTensor_skew (i j q : Fin 3) :
    alternatingThreeTensor i j q + alternatingThreeTensor j i q = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases q <;>
    norm_num [alternatingThreeTensor, threeCycle]

theorem alternatingThreeTensor_zero_field (a : Fin 3 → ℝ) (i : Fin 3) :
    (∑ j, ∑ q, alternatingThreeTensor i j q * a j * a q) = 0 := by
  fin_cases i <;>
    simp [Fin.sum_univ_three, alternatingThreeTensor, threeCycle] <;> ring

theorem alternatingThreeTensor_transfer (a : Fin 3 → ℝ) (i j : Fin 3) :
    quadraticTransfer (fun _ => 1) alternatingThreeTensor a i j =
      (2 * a 0 * a 1 * a 2) * threeCycle i j := by
  fin_cases i <;> fin_cases j <;>
    simp [quadraticTransfer, Fin.sum_univ_three,
      alternatingThreeTensor, threeCycle]
  all_goals ring_nf
  all_goals simp

theorem alternatingThreeTensor_nonzero_transfer :
    quadraticTransfer (fun _ => 1) alternatingThreeTensor (fun _ => 1) 0 1 = 2 := by
  rw [alternatingThreeTensor_transfer]
  norm_num [threeCycle]

/-- Adding the alternating tensor leaves the quadratic vector field unchanged. -/
theorem quadratic_add_alternating_field
    (C : Fin 3 → Fin 3 → Fin 3 → ℝ) (scale : ℝ)
    (a : Fin 3 → ℝ) (i : Fin 3) :
    (∑ j, ∑ q, (C i j q + scale * alternatingThreeTensor i j q) * a j * a q) =
      ∑ j, ∑ q, C i j q * a j * a q := by
  have hterms :
      (∑ j, ∑ q, (C i j q + scale * alternatingThreeTensor i j q) * a j * a q) =
        (∑ j, ∑ q, C i j q * a j * a q) +
          scale * (∑ j, ∑ q, alternatingThreeTensor i j q * a j * a q) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    ring
  rw [hterms, alternatingThreeTensor_zero_field, mul_zero, add_zero]

/-- The same modification changes the selected pairwise transfers by a cycle. -/
theorem quadratic_add_alternating_transfer
    (C : Fin 3 → Fin 3 → Fin 3 → ℝ) (scale : ℝ)
    (a : Fin 3 → ℝ) (i j : Fin 3) :
    quadraticTransfer (fun _ => 1)
        (fun i j q => C i j q + scale * alternatingThreeTensor i j q) a i j =
      quadraticTransfer (fun _ => 1) C a i j +
        scale * ((2 * a 0 * a 1 * a 2) * threeCycle i j) := by
  rw [← alternatingThreeTensor_transfer]
  unfold quadraticTransfer
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  ring

/-- This tensor modification also preserves weighted skewness for unit weights. -/
theorem quadratic_add_alternating_skew
    (C : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hC : ∀ i j q, C i j q + C j i q = 0) (scale : ℝ) (i j q : Fin 3) :
    (C i j q + scale * alternatingThreeTensor i j q) +
      (C j i q + scale * alternatingThreeTensor j i q) = 0 := by
  have hc : C i j q = -C j i q := by linarith [hC i j q]
  have he : alternatingThreeTensor i j q = -alternatingThreeTensor j i q := by
    linarith [alternatingThreeTensor_skew i j q]
  rw [hc, he]
  ring

/-- One pairwise allocation for the conserved `(1, 1, 2)` three-wave charge.
There is no direct transfer on the edge between the two input modes. -/
def threeWaveChargeTransfer (γ : ℝ) (u : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  let p := 2 * γ * u 0 * u 1 * u 2
  ![![0, 0, -p], ![0, 0, -p], ![p, p, 0]]

theorem threeWaveChargeTransfer_balance (γ : ℝ) (u : Fin 3 → ℝ) :
    (∀ i j, threeWaveChargeTransfer γ u i j = -threeWaveChargeTransfer γ u j i) ∧
      (∀ i : Fin 3, (∑ j, threeWaveChargeTransfer γ u i j) =
        (![1, 1, 2] : Fin 3 → ℝ) i * triadModeRate (triad3WaveSystem γ) u i) ∧
      threeWaveChargeTransfer γ u 0 1 = 0 := by
  have hr := triad3WaveSystem_modeRate γ u
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [threeWaveChargeTransfer]
  · constructor
    · intro i
      fin_cases i <;>
        simp [threeWaveChargeTransfer, Fin.sum_univ_three,
          hr.1, hr.2.1, hr.2.2] <;> ring
    · simp [threeWaveChargeTransfer]

/-- The triad's modal charge rates and the chosen absent edge fix its
pairwise transfer. The absent-edge condition is additional data. -/
theorem threeWaveChargeTransfer_unique (γ : ℝ) (u : Fin 3 → ℝ)
    (T : Fin 3 → Fin 3 → ℝ)
    (hskew : ∀ i j, T i j = -T j i)
    (hrow : ∀ i : Fin 3, (∑ j, T i j) =
      (![1, 1, 2] : Fin 3 → ℝ) i * triadModeRate (triad3WaveSystem γ) u i)
    (hedge : T 0 1 = 0) :
    T = threeWaveChargeTransfer γ u := by
  have h := threeWaveChargeTransfer_balance γ u
  apply threeMode_unique_of_edge T (threeWaveChargeTransfer γ u) hskew h.1
  · intro i
    rw [hrow i, h.2.1 i]
  · rw [hedge, h.2.2]

/-- The spectral flux is the sum of its weighted modal contributions. -/
def modalFlux {S : SpectralEvolutionSystem} (G : AbstractSpectralGenerator S)
    (ψ : ℝ → ℝ) (u : S.State) (i : S.Mode) : ℝ :=
  2 * ψ (S.eig i) * S.coeff u i * G.rate u i

theorem spectralFlux_eq_sum_modalFlux {S : SpectralEvolutionSystem} [Fintype S.Mode]
    (G : AbstractSpectralGenerator S) (ψ : ℝ → ℝ) (u : S.State) :
    spectralFlux G ψ u = ∑ i, modalFlux G ψ u i := by
  unfold spectralFlux modalFlux
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A neutral finite spectral flux is exactly a profile admitting skew
pairwise transfers. The representative need not be a physical interaction. -/
theorem spectralFlux_zero_iff_pairwise {S : SpectralEvolutionSystem} [Fintype S.Mode]
    (G : AbstractSpectralGenerator S) (ψ : ℝ → ℝ) (u : S.State) :
    spectralFlux G ψ u = 0 ↔
      ∃ T : S.Mode → S.Mode → ℝ,
        (∀ i j, T i j = -T j i) ∧
          (∀ i, modalFlux G ψ u i = ∑ j, T i j) := by
  rw [spectralFlux_eq_sum_modalFlux]
  exact zero_sum_iff_pairwise _

end SpectralPairwiseTransfer

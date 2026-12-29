import MCDS.SpectralPairwiseTransfer
import MCDS.SpectralDissipationInvariant

open BigOperators SpectralDissipationInvariant

namespace SpectralPairwiseTransfer

/-- The existing three-mode Burgers tensor, restricted to its active modes. -/
def burgersTensor3 (i j q : Fin 3) : ℝ :=
  burgers3Tensor i.val j.val q.val

/-- The wavenumbers 1, 2 and 3 satisfy the sum selection rule whenever the
existing tensor coefficient is nonzero, including repeated modes. -/
theorem burgersTensor3_triad_rule (i j q : Fin 3)
    (h : burgersTensor3 i j q ≠ 0) :
    i.val + 1 + (j.val + 1) = q.val + 1 ∨
      i.val + 1 + (q.val + 1) = j.val + 1 ∨
      j.val + 1 + (q.val + 1) = i.val + 1 := by
  fin_cases i <;> fin_cases j <;> fin_cases q
  all_goals norm_num [burgersTensor3, burgers3Tensor] at h
  all_goals norm_num

theorem burgersTensor3_skew (i j q : Fin 3) :
    (1 : ℝ) * burgersTensor3 i j q +
      (1 : ℝ) * burgersTensor3 j i q = 0 :=
  burgers3Tensor_skew i.val j.val q.val

/-- The transfers selected by this tensor reproduce the squared-amplitude
contribution of each Burgers component. -/
theorem burgersTensor3_transfer_row (u : ℕ → ℝ) (i : Fin 3) :
    (∑ j, quadraticTransfer (fun _ => 1) burgersTensor3
      (fun k => u k.val) i j) =
        2 * u i.val * burgers3Convection u i.val := by
  rw [quadraticTransfer_row]
  fin_cases i <;>
    simp [burgersTensor3, burgers3Tensor, burgers3Convection,
      Fin.sum_univ_three, Finset.sum_range_succ]

/-- Every pair is active for this choice of tensor and nonzero amplitudes. -/
theorem burgersTensor3_transfer_edges (a : Fin 3 → ℝ) :
    quadraticTransfer (fun _ => 1) burgersTensor3 a 0 1 = 2 * a 0 ^ 2 * a 1 ∧
    quadraticTransfer (fun _ => 1) burgersTensor3 a 0 2 = 2 * a 0 * a 1 * a 2 ∧
    quadraticTransfer (fun _ => 1) burgersTensor3 a 1 2 = 4 * a 0 * a 1 * a 2 := by
  simp [quadraticTransfer, burgersTensor3, burgers3Tensor, Fin.sum_univ_three]
  ring_nf
  simp

theorem burgersTensor3_gauge_skew (scale : ℝ) (i j q : Fin 3) :
    (burgersTensor3 i j q + scale * alternatingThreeTensor i j q) +
      (burgersTensor3 j i q + scale * alternatingThreeTensor j i q) = 0 := by
  apply quadratic_add_alternating_skew burgersTensor3
  intro i j q
  simpa using burgersTensor3_skew i j q

/-- Adding a triad-supported alternating tensor preserves the field but changes
its selected transfers by a divergence-free cycle. -/
theorem burgersTensor3_gauge (scale : ℝ) (a : Fin 3 → ℝ) :
    (∀ i, (∑ j, ∑ q,
      (burgersTensor3 i j q + scale * alternatingThreeTensor i j q) * a j * a q) =
        ∑ j, ∑ q, burgersTensor3 i j q * a j * a q) ∧
    (∀ i j, quadraticTransfer (fun _ => 1)
      (fun i j q => burgersTensor3 i j q + scale * alternatingThreeTensor i j q)
      a i j = quadraticTransfer (fun _ => 1) burgersTensor3 a i j +
        scale * ((2 * a 0 * a 1 * a 2) * threeCycle i j)) :=
  ⟨quadratic_add_alternating_field burgersTensor3 scale a,
    quadratic_add_alternating_transfer burgersTensor3 scale a⟩

/-- The gauge modification also obeys the same wavenumber selection rule. -/
theorem burgersTensor3_gauge_triad_rule (scale : ℝ) (i j q : Fin 3)
    (h : burgersTensor3 i j q + scale * alternatingThreeTensor i j q ≠ 0) :
    i.val + 1 + (j.val + 1) = q.val + 1 ∨
      i.val + 1 + (q.val + 1) = j.val + 1 ∨
      j.val + 1 + (q.val + 1) = i.val + 1 := by
  fin_cases i <;> fin_cases j <;> fin_cases q
  all_goals
    norm_num [burgersTensor3, burgers3Tensor, alternatingThreeTensor, threeCycle] at h
  all_goals norm_num

/-- A skew three-mode tensor whose quadratic field vanishes is necessarily
totally alternating. -/
theorem threeMode_skew_zero_field_classification
    (D : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hskew : ∀ i j q, D i j q + D j i q = 0)
    (hfield : ∀ (a : Fin 3 → ℝ) i, ∑ j, ∑ q, D i j q * a j * a q = 0) :
    ∃! c : ℝ, ∀ i j q, D i j q = c * alternatingThreeTensor i j q := by
  have hlast : ∀ i j q, D i j q + D i q j = 0 := by
    intro i j q
    have h0 := hfield ![1, 0, 0] i
    have h1 := hfield ![0, 1, 0] i
    have h2 := hfield ![0, 0, 1] i
    have h01 := hfield ![1, 1, 0] i
    have h02 := hfield ![1, 0, 1] i
    have h12 := hfield ![0, 1, 1] i
    simp [Fin.sum_univ_three] at h0 h1 h2 h01 h02 h12
    fin_cases j <;> fin_cases q <;> norm_num <;> linarith
  have hdiag : ∀ i q, D i i q = 0 := by
    intro i q
    linarith [hskew i i q]
  have hsecond : ∀ i j, D i j j = 0 := by
    intro i j
    linarith [hlast i j j]
  have hfirstlast : ∀ i j, D i j i = 0 := by
    intro i j
    linarith [hskew i j i, hsecond j i]
  refine ⟨D 0 1 2, ?_, ?_⟩
  · intro i j q
    fin_cases i <;> fin_cases j <;> fin_cases q <;>
      simp [alternatingThreeTensor, threeCycle, hdiag, hsecond, hfirstlast] <;>
      linarith [hskew 0 1 2, hskew 0 2 1, hskew 1 2 0,
        hlast 0 1 2, hlast 1 0 2, hlast 2 0 1]
  · intro c hc
    have h := hc 0 1 2
    simpa [alternatingThreeTensor, threeCycle] using h.symm

/-- Every skew tensor representing the Burgers quadratic field is the
existing tensor plus one uniquely determined alternating tensor. -/
theorem burgersTensor3_complete_classification
    (C : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hskew : ∀ i j q, C i j q + C j i q = 0)
    (hfield : ∀ (a : Fin 3 → ℝ) i,
      (∑ j, ∑ q, C i j q * a j * a q) =
        ∑ j, ∑ q, burgersTensor3 i j q * a j * a q) :
    ∃! c : ℝ, ∀ i j q,
      C i j q = burgersTensor3 i j q + c * alternatingThreeTensor i j q := by
  let D : Fin 3 → Fin 3 → Fin 3 → ℝ := fun i j q => C i j q - burgersTensor3 i j q
  have hDskew : ∀ i j q, D i j q + D j i q = 0 := by
    intro i j q
    dsimp [D]
    have hB := burgersTensor3_skew i j q
    linarith [hskew i j q]
  have hDfield : ∀ (a : Fin 3 → ℝ) i,
      ∑ j, ∑ q, D i j q * a j * a q = 0 := by
    intro a i
    simp only [D, sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (hfield a i)
  obtain ⟨c, hc, hunique⟩ :=
    threeMode_skew_zero_field_classification D hDskew hDfield
  refine ⟨c, ?_, ?_⟩
  · intro i j q
    have h := hc i j q
    dsimp [D] at h
    linarith
  · intro d hd
    apply hunique d
    intro i j q
    dsimp [D]
    have h := hd i j q
    linarith

/-- The classification is also sufficient: no additional support assumption
is needed for the one-parameter family. -/
theorem burgersTensor3_classification_iff
    (C : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    ((∀ i j q, C i j q + C j i q = 0) ∧
      (∀ (a : Fin 3 → ℝ) i,
        (∑ j, ∑ q, C i j q * a j * a q) =
          ∑ j, ∑ q, burgersTensor3 i j q * a j * a q)) ↔
      ∃! c : ℝ, ∀ i j q,
        C i j q = burgersTensor3 i j q + c * alternatingThreeTensor i j q := by
  constructor
  · rintro ⟨hskew, hfield⟩
    exact burgersTensor3_complete_classification C hskew hfield
  · rintro ⟨c, hc, _⟩
    constructor
    · intro i j q
      rw [hc i j q, hc j i q]
      exact burgersTensor3_gauge_skew c i j q
    · intro a i
      simp_rw [hc]
      exact (burgersTensor3_gauge c a).1 i

/-- Prescribing the coefficient absent in the existing tensor selects it
uniquely among all skew representations of the same quadratic field. -/
theorem burgersTensor3_selected_by_coefficient
    (C : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hskew : ∀ i j q, C i j q + C j i q = 0)
    (hfield : ∀ (a : Fin 3 → ℝ) i,
      (∑ j, ∑ q, C i j q * a j * a q) =
        ∑ j, ∑ q, burgersTensor3 i j q * a j * a q)
    (hcoefficient : C 0 1 2 = 0) :
    C = burgersTensor3 := by
  obtain ⟨c, hc, _⟩ := burgersTensor3_complete_classification C hskew hfield
  have h := hc 0 1 2
  have hc0 : c = 0 := by
    simpa [hcoefficient, burgersTensor3, burgers3Tensor,
      alternatingThreeTensor, threeCycle] using h.symm
  funext i j q
  simpa [hc0] using hc i j q

end SpectralPairwiseTransfer

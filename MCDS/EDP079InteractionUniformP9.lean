module

public import MCDS.EDP079SpectralPerturbationP9

@[expose] public section

open Set
open scoped NNReal

namespace EDP079

/-- Local interaction solutions exist on a time interval whose radius
depends only on the norm of the bounded perturbation, not on the
initial time or initial phase. This is a continuation prerequisite;
it does not itself construct a global trajectory. -/
theorem edp079_spectral_interaction_uniform_local_exists
    (freq : ℕ → ℝ) (B : SpectralPhaseSpace →L[ℝ] SpectralPhaseSpace) :
    ∃ d > (0 : ℝ), ∀ (t₀ : ℝ) (X₀ : SpectralPhaseSpace),
      ∃ Y : ℝ → SpectralPhaseSpace, Y t₀ = X₀ ∧
        ∀ t ∈ Ioo (t₀ - d) (t₀ + d),
          HasDerivAt Y (edp079SpectralInteraction freq B t (Y t)) t := by
  let d : ℝ := (2 * ‖B‖ + 1)⁻¹
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨d, hd, ?_⟩
  intro t₀ X₀
  let A : ℝ≥0 := ‖X₀‖₊ + 1
  let M : ℝ≥0 := 2 * ‖B‖₊ * A
  have hpl : IsPicardLindelof (edp079SpectralInteraction freq B)
      (tmin := t₀ - d) (tmax := t₀ + d)
      ⟨t₀, by constructor <;> linarith⟩ X₀ A 0 M ‖B‖₊ := by
    constructor
    · intro t _ht
      exact (edp079_spectral_interaction_lipschitz freq B t).lipschitzOnWith
    · intro X _hX
      exact ((edp079_spectral_interaction_continuous freq B).comp
        (continuous_id.prodMk continuous_const)).continuousOn
    · intro t _ht X hX
      have hx : ‖X - X₀‖ ≤ A := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hX
      have hn : ‖X‖ ≤ 2 * (A : ℝ) := by
        have h := norm_add_le (X - X₀) X₀
        rw [sub_add_cancel] at h
        have hA : ‖X₀‖ ≤ (A : ℝ) := by simp [A]
        linarith
      calc
        ‖edp079SpectralInteraction freq B t X‖ ≤ ‖B‖ * ‖X‖ :=
          edp079_spectral_interaction_norm_le freq B t X
        _ ≤ ‖B‖ * (2 * (A : ℝ)) := mul_le_mul_of_nonneg_left hn (norm_nonneg _)
        _ = M := by simp [M]; ring
    · change (M : ℝ) * max (t₀ + d - t₀) (t₀ - (t₀ - d)) ≤ (A : ℝ) - 0
      have htime : max (t₀ + d - t₀) (t₀ - (t₀ - d)) = d := by
        have h1 : t₀ + d - t₀ = d := by ring
        have h2 : t₀ - (t₀ - d) = d := by ring
        rw [h1, h2, max_self]
      rw [htime, sub_zero]
      have hA : 0 ≤ (A : ℝ) := A.coe_nonneg
      have hden : 0 < 2 * ‖B‖ + 1 := by positivity
      change (M : ℝ) * (2 * ‖B‖ + 1)⁻¹ ≤ (A : ℝ)
      rw [← div_eq_mul_inv, div_le_iff₀ hden]
      have hM : (M : ℝ) = 2 * ‖B‖ * (A : ℝ) := by simp [M]
      rw [hM]
      nlinarith
  obtain ⟨Y, hY₀, hY⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨Y, hY₀, ?_⟩
  intro t ht
  exact (hY t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- The same interval works for every initial phase in the mild
free-plus-bounded-perturbation equation. -/
theorem edp079_free_bounded_perturbation_uniform_local_mild_exists
    (freq : ℕ → ℝ) (B : SpectralPhaseSpace →L[ℝ] SpectralPhaseSpace) :
    ∃ d > (0 : ℝ), ∀ X₀ : SpectralPhaseSpace,
      ∃ X : ℝ → SpectralPhaseSpace,
        X 0 = X₀ ∧ ContinuousOn X (Ioo (-d) d) ∧
        ∀ t ∈ Ioo (-d) d,
          X t = edp079FreeSpectralEvolution freq X₀ t +
            ∫ s in (0 : ℝ)..t,
              edp079FreeSpectralEvolution freq (B (X s)) (t - s) := by
  obtain ⟨d, hd, hlocal⟩ := edp079_spectral_interaction_uniform_local_exists freq B
  refine ⟨d, hd, ?_⟩
  intro X₀
  obtain ⟨Y, hY₀, hY⟩ := hlocal 0 X₀
  have hY' : ∀ t ∈ Ioo (-d) d,
      HasDerivAt Y (edp079SpectralInteraction freq B t (Y t)) t := by
    simpa using hY
  let X : ℝ → SpectralPhaseSpace := fun t => edp079FreeSpectralEvolution freq (Y t) t
  refine ⟨X, ?_, ?_, ?_⟩
  · simp [X, edp079_free_spectral_evolution_zero, hY₀]
  · have hYc : ContinuousOn Y (Ioo (-d) d) :=
      fun s hs => (hY' s hs).continuousAt.continuousWithinAt
    exact (edp079_free_spectral_evolution_joint_continuous freq).comp_continuousOn
      (continuousOn_id.prodMk hYc)
  · intro t ht
    simpa [X, hY₀] using edp079_spectral_interaction_mild freq B hd Y hY' t ht

#print axioms edp079_spectral_interaction_uniform_local_exists
#print axioms edp079_free_bounded_perturbation_uniform_local_mild_exists

end EDP079

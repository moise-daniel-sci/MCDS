module

public import MCDS.EDP079InteractionGlobalP9
public import MCDS.EDP079MildUniquenessP9

@[expose] public section

open MeasureTheory Set

namespace EDP079

/-- Every finite-energy phase has a unique global continuous mild
evolution under the free spectral group and any bounded perturbation. -/
theorem edp079_free_bounded_perturbation_global_mild_exists_unique
    (freq : ℕ → ℝ) (B : SpectralPhaseSpace →L[ℝ] SpectralPhaseSpace)
    (X₀ : SpectralPhaseSpace) :
    ∃! X : ℝ → SpectralPhaseSpace,
      X 0 = X₀ ∧ Continuous X ∧
      ∀ t, X t = edp079FreeSpectralEvolution freq X₀ t +
        ∫ s in (0 : ℝ)..t, edp079FreeSpectralEvolution freq (B (X s)) (t - s) := by
  obtain ⟨Y, ⟨hY₀, hY⟩, _⟩ :=
    edp079_spectral_interaction_global_exists_unique freq B X₀
  let X : ℝ → SpectralPhaseSpace := fun t => edp079FreeSpectralEvolution freq (Y t) t
  have hX₀ : X 0 = X₀ := by
    simp [X, edp079_free_spectral_evolution_zero, hY₀]
  have hXc : Continuous X := by
    have hYc : Continuous Y := continuous_iff_continuousAt.mpr fun t => (hY t).continuousAt
    exact (edp079_free_spectral_evolution_joint_continuous freq).comp
      (continuous_id.prodMk hYc)
  have hX : ∀ t, X t = edp079FreeSpectralEvolution freq X₀ t +
      ∫ s in (0 : ℝ)..t, edp079FreeSpectralEvolution freq (B (X s)) (t - s) := by
    intro t
    let d := |t| + 1
    have hd : 0 < d := by dsimp [d]; positivity
    have ht : t ∈ Ioo (-d) d := by dsimp [d]; exact abs_lt.mp (lt_add_one _)
    simpa [X, hY₀] using edp079_spectral_interaction_mild freq B hd Y
      (fun s _ => hY s) t ht
  refine ⟨X, ⟨hX₀, hXc, hX⟩, ?_⟩
  intro Z ⟨_hZ₀, hZc, hZ⟩
  funext t
  let d := |t| + 1
  have hd : 0 < d := by dsimp [d]; positivity
  have ht : t ∈ Ioo (-d) d := by dsimp [d]; exact abs_lt.mp (lt_add_one _)
  exact edp079_free_bounded_perturbation_local_mild_unique freq B hd Z X X₀
    hZc.continuousOn hXc.continuousOn (fun s _ => hZ s) (fun s _ => hX s) ht

/-- Global forward growth bound for the continuous mild evolution. -/
theorem edp079_free_bounded_perturbation_global_mild_forward_bound
    (freq : ℕ → ℝ) (B : SpectralPhaseSpace →L[ℝ] SpectralPhaseSpace)
    (X : ℝ → SpectralPhaseSpace) (X₀ : SpectralPhaseSpace)
    (hXc : Continuous X)
    (hX : ∀ t, X t = edp079FreeSpectralEvolution freq X₀ t +
      ∫ s in (0 : ℝ)..t, edp079FreeSpectralEvolution freq (B (X s)) (t - s))
    (t : ℝ) (ht : 0 ≤ t) :
    ‖X t‖ ≤ ‖X₀‖ * Real.exp (‖B‖ * t) := by
  let d := |t| + 1
  have hd : 0 < d := by dsimp [d]; positivity
  have htd : t < d := by dsimp [d]; exact lt_of_le_of_lt (le_abs_self t) (lt_add_one _)
  exact edp079_free_bounded_perturbation_mild_forward_bound freq B hd X X₀
    hXc.continuousOn (fun s _ => hX s) t ht htd

/-- Application to the biharmonic free frequencies and the bounded
first-order transport operator, without viscosity, potential, induration
or forcing. -/
theorem edp079_free_transport_global_mild_exists_unique
    {L ε ρ : ℝ} (hL : 0 < L) (κ : ℝ) (X₀ : SpectralPhaseSpace) :
    ∃! X : ℝ → SpectralPhaseSpace,
      X 0 = X₀ ∧ Continuous X ∧
      ∀ t, X t = edp079FreeSpectralEvolution (edp079FreeBiharmonicFrequency L ε ρ) X₀ t +
        ∫ s in (0 : ℝ)..t,
          edp079FreeSpectralEvolution (edp079FreeBiharmonicFrequency L ε ρ)
            (edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ (X s))
            (t - s) :=
  edp079_free_bounded_perturbation_global_mild_exists_unique
    (edp079FreeBiharmonicFrequency L ε ρ)
    (edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ) X₀

/-- Explicit cutoff-independent growth estimate for the actual bounded
transport operator. Physical interpretations require positive material
parameters in addition to the mathematical hypotheses here. -/
theorem edp079_free_transport_global_mild_forward_bound
    {L ε ρ : ℝ} (hL : 0 < L) (κ : ℝ)
    (X : ℝ → SpectralPhaseSpace) (X₀ : SpectralPhaseSpace)
    (hXc : Continuous X)
    (hX : ∀ t, X t = edp079FreeSpectralEvolution (edp079FreeBiharmonicFrequency L ε ρ) X₀ t +
      ∫ s in (0 : ℝ)..t,
        edp079FreeSpectralEvolution (edp079FreeBiharmonicFrequency L ε ρ)
          (edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ (X s))
          (t - s))
    (t : ℝ) (ht : 0 ≤ t) :
    ‖X t‖ ≤ ‖X₀‖ * Real.exp
      ((|κ| * (Real.sqrt ρ)⁻¹ * L * (Real.sqrt ε)⁻¹) * t) := by
  let K := |κ| * (Real.sqrt ρ)⁻¹ * L * (Real.sqrt ε)⁻¹
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hB : ‖edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ‖ ≤ K := by
    apply ContinuousLinearMap.opNorm_le_bound _ hK
    intro Z
    exact edp079_spectral_transport_phase_norm_le hL κ Z
  calc
    ‖X t‖ ≤ ‖X₀‖ * Real.exp
        (‖edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ‖ * t) :=
      edp079_free_bounded_perturbation_global_mild_forward_bound _ _ X X₀ hXc hX t ht
    _ ≤ ‖X₀‖ * Real.exp (K * t) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hB ht))
        (norm_nonneg _)

#print axioms edp079_free_bounded_perturbation_global_mild_exists_unique
#print axioms edp079_free_bounded_perturbation_global_mild_forward_bound
#print axioms edp079_free_transport_global_mild_exists_unique
#print axioms edp079_free_transport_global_mild_forward_bound

end EDP079

module

public import MCDS.EDP079SpectralDragP9

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace EDP079

/-- Even when the phase trajectory is only mild, its squared norm is
strongly differentiable and its derivative is the bounded perturbation
power. No differentiability of the phase itself is assumed. -/
theorem edp079_global_mild_norm_sq_hasDerivAt
    (freq : ℕ → ℝ) (B : SpectralPhaseSpace →L[ℝ] SpectralPhaseSpace)
    (X : ℝ → SpectralPhaseSpace) (X₀ : SpectralPhaseSpace)
    (hXc : Continuous X)
    (hX : ∀ t, X t = edp079FreeSpectralEvolution freq X₀ t +
      ∫ s in (0 : ℝ)..t, edp079FreeSpectralEvolution freq (B (X s)) (t - s))
    (t : ℝ) :
    HasDerivAt (fun s => ‖X s‖ ^ 2) (2 * ⟪X t, B (X t)⟫_ℝ) t := by
  let d := |t| + 1
  have hd : 0 < d := by dsimp [d]; positivity
  have ht : t ∈ Ioo (-d) d := by dsimp [d]; exact abs_lt.mp (lt_add_one _)
  let Y := edp079InteractionState freq X
  have hY := edp079_mild_interaction_hasDerivAt freq B hd X X₀
    hXc.continuousOn (fun s _ => hX s) t ht
  have hfield : edp079SpectralInteraction freq B t (Y t) =
      edp079FreeSpectralEvolution freq (B (X t)) (-t) := by
    dsimp [Y, edp079InteractionState, edp079SpectralInteraction]
    rw [edp079_free_spectral_evolution_add]
    simp [edp079_free_spectral_evolution_zero]
  have hinner : ⟪Y t, edp079SpectralInteraction freq B t (Y t)⟫_ℝ =
      ⟪X t, B (X t)⟫_ℝ := by
    rw [hfield]
    exact (edp079FreeSpectralIsometry freq (-t)).inner_map_map (X t) (B (X t))
  have hnorm : (fun s => ‖X s‖ ^ 2) = fun s => ‖Y s‖ ^ 2 := by
    funext s
    dsimp [Y, edp079InteractionState]
    rw [edp079_free_spectral_evolution_energy]
  rw [hnorm, ← hinner]
  exact hY.norm_sq

/-- Exact infinite-dimensional quadratic-energy balance for a global
mild solution with a bounded perturbation. -/
theorem edp079_global_mild_norm_sq_balance
    (freq : ℕ → ℝ) (B : SpectralPhaseSpace →L[ℝ] SpectralPhaseSpace)
    (X : ℝ → SpectralPhaseSpace) (X₀ : SpectralPhaseSpace)
    (hXc : Continuous X)
    (hX : ∀ t, X t = edp079FreeSpectralEvolution freq X₀ t +
      ∫ s in (0 : ℝ)..t, edp079FreeSpectralEvolution freq (B (X s)) (t - s))
    (a b : ℝ) :
    ‖X b‖ ^ 2 - ‖X a‖ ^ 2 =
      ∫ t in a..b, 2 * ⟪X t, B (X t)⟫_ℝ := by
  have hc : Continuous (fun t => 2 * ⟪X t, B (X t)⟫_ℝ) := by
    exact continuous_const.mul (hXc.inner (B.continuous.comp hXc))
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => edp079_global_mild_norm_sq_hasDerivAt freq B X X₀ hXc hX t)
    (hc.intervalIntegrable a b)).symm

/-- Exact quadratic-energy balance for the coupled bounded transport and
linear drag. The transport work need not have a sign; the drag contribution
is dissipative for positive density and nonnegative drag. -/
theorem edp079_transport_drag_global_mild_norm_sq_balance
    {L ε ρ : ℝ} (hL : 0 < L) (κ γ : ℝ)
    (X : ℝ → SpectralPhaseSpace) (X₀ : SpectralPhaseSpace)
    (hXc : Continuous X)
    (hX : ∀ t, X t = edp079FreeSpectralEvolution (edp079FreeBiharmonicFrequency L ε ρ) X₀ t +
      ∫ s in (0 : ℝ)..t,
        edp079FreeSpectralEvolution (edp079FreeBiharmonicFrequency L ε ρ)
          ((edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ +
            edp079SpectralDragPhaseOperator ρ γ) (X s)) (t - s))
    (a b : ℝ) :
    ‖X b‖ ^ 2 - ‖X a‖ ^ 2 =
      ∫ t in a..b, 2 * (-κ *
        (∫ x, edp079SpectralSlopeBounded (ε := ε) hL (X t) x *
          edp079SpectralVelocity (ρ := ρ) hL (X t) x ∂edp079P4SpaceMeasure L) +
        (-γ / ρ) * ‖(X t).snd‖ ^ 2) := by
  have h := edp079_global_mild_norm_sq_balance
    (edp079FreeBiharmonicFrequency L ε ρ)
    (edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ +
      edp079SpectralDragPhaseOperator ρ γ) X X₀ hXc hX a b
  simpa only [add_apply, inner_add_right,
    edp079_spectral_transport_phase_power, edp079_spectral_drag_phase_power] using h

/-- A dissipative bounded perturbation makes the quadratic energy of
every global mild solution nonincreasing. -/
theorem edp079_global_mild_norm_sq_antitone_of_dissipative
    (freq : ℕ → ℝ) (B : SpectralPhaseSpace →L[ℝ] SpectralPhaseSpace)
    (X : ℝ → SpectralPhaseSpace) (X₀ : SpectralPhaseSpace)
    (hXc : Continuous X)
    (hX : ∀ t, X t = edp079FreeSpectralEvolution freq X₀ t +
      ∫ s in (0 : ℝ)..t, edp079FreeSpectralEvolution freq (B (X s)) (t - s))
    (hB : ∀ Z, ⟪Z, B Z⟫_ℝ ≤ 0) :
    Antitone (fun t => ‖X t‖ ^ 2) := by
  apply antitone_of_hasDerivAt_nonpos
    (f' := fun t => 2 * ⟪X t, B (X t)⟫_ℝ)
    (fun t => edp079_global_mild_norm_sq_hasDerivAt freq B X X₀ hXc hX t)
  intro t
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hB (X t))

/-- In the absence of transport, linear drag makes the quadratic energy
nonincreasing, including for initial states outside the free domain. -/
theorem edp079_drag_global_mild_norm_sq_antitone
    {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 0 ≤ γ) (freq : ℕ → ℝ)
    (X : ℝ → SpectralPhaseSpace) (X₀ : SpectralPhaseSpace)
    (hXc : Continuous X)
    (hX : ∀ t, X t = edp079FreeSpectralEvolution freq X₀ t +
      ∫ s in (0 : ℝ)..t,
        edp079FreeSpectralEvolution freq (edp079SpectralDragPhaseOperator ρ γ (X s)) (t - s)) :
    Antitone (fun t => ‖X t‖ ^ 2) :=
  edp079_global_mild_norm_sq_antitone_of_dissipative freq
    (edp079SpectralDragPhaseOperator ρ γ) X X₀ hXc hX
    (edp079_spectral_drag_phase_power_nonpos hρ hγ)

#print axioms edp079_global_mild_norm_sq_hasDerivAt
#print axioms edp079_global_mild_norm_sq_balance
#print axioms edp079_transport_drag_global_mild_norm_sq_balance
#print axioms edp079_global_mild_norm_sq_antitone_of_dissipative
#print axioms edp079_drag_global_mild_norm_sq_antitone

end EDP079

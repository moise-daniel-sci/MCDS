module

public import MCDS.EDP079GlobalMildP9

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace lp

namespace EDP079

/-- Linear velocity drag in energy-normalized spectral phase coordinates. -/
noncomputable def edp079SpectralDragPhaseOperator (ρ γ : ℝ) :
    SpectralPhaseSpace →L[ℝ] SpectralPhaseSpace :=
  (-γ / ρ) •
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (ℓ²(ℕ, ℝ)) (ℓ²(ℕ, ℝ))).symm.toContinuousLinearMap.comp
      ((0 : SpectralPhaseSpace →L[ℝ] ℓ²(ℕ, ℝ)).prod
        (WithLp.sndL (p := 2) (𝕜 := ℝ) (α := ℓ²(ℕ, ℝ)) (β := ℓ²(ℕ, ℝ)))))

theorem edp079_spectral_drag_phase_components (ρ γ : ℝ) (X : SpectralPhaseSpace) :
    (edp079SpectralDragPhaseOperator ρ γ X).fst = 0 ∧
      (edp079SpectralDragPhaseOperator ρ γ X).snd = (-γ / ρ) • X.snd := by
  simp [edp079SpectralDragPhaseOperator]

/-- Drag power is nonpositive when density is positive and the drag
coefficient is nonnegative. -/
theorem edp079_spectral_drag_phase_power (ρ γ : ℝ) (X : SpectralPhaseSpace) :
    ⟪X, edp079SpectralDragPhaseOperator ρ γ X⟫_ℝ =
      (-γ / ρ) * ‖X.snd‖ ^ 2 := by
  rw [WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd,
    (edp079_spectral_drag_phase_components ρ γ X).1,
    (edp079_spectral_drag_phase_components ρ γ X).2,
    inner_zero_right, zero_add, real_inner_smul_right, real_inner_self_eq_norm_sq]

theorem edp079_spectral_drag_phase_power_nonpos
    {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 0 ≤ γ) (X : SpectralPhaseSpace) :
    ⟪X, edp079SpectralDragPhaseOperator ρ γ X⟫_ℝ ≤ 0 := by
  rw [edp079_spectral_drag_phase_power]
  exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ) hρ.le)
    (sq_nonneg _)

/-- Global mild evolution with both bounded transport and linear velocity
drag. Kelvin--Voigt viscosity and nonlinear terms are not included. -/
theorem edp079_free_transport_drag_global_mild_exists_unique
    {L ε ρ : ℝ} (hL : 0 < L) (κ γ : ℝ) (X₀ : SpectralPhaseSpace) :
    ∃! X : ℝ → SpectralPhaseSpace,
      X 0 = X₀ ∧ Continuous X ∧
      ∀ t, X t = edp079FreeSpectralEvolution (edp079FreeBiharmonicFrequency L ε ρ) X₀ t +
        ∫ s in (0 : ℝ)..t,
          edp079FreeSpectralEvolution (edp079FreeBiharmonicFrequency L ε ρ)
            ((edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ +
              edp079SpectralDragPhaseOperator ρ γ) (X s)) (t - s) :=
  edp079_free_bounded_perturbation_global_mild_exists_unique
    (edp079FreeBiharmonicFrequency L ε ρ)
    (edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ +
      edp079SpectralDragPhaseOperator ρ γ) X₀

#print axioms edp079_spectral_drag_phase_components
#print axioms edp079_spectral_drag_phase_power
#print axioms edp079_spectral_drag_phase_power_nonpos
#print axioms edp079_free_transport_drag_global_mild_exists_unique

end EDP079

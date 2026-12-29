module

public import MCDS.EDP079MildModesP9

@[expose] public section

open MeasureTheory Set
open scoped lp

namespace EDP079

/-- Modal coordinates of a continuous global mild trajectory are C¹. -/
theorem edp079_global_mild_modes_contDiff
    (freq : ℕ → ℝ) (B : SpectralPhaseSpace →L[ℝ] SpectralPhaseSpace)
    (X : ℝ → SpectralPhaseSpace) (X₀ : SpectralPhaseSpace)
    (hXc : Continuous X)
    (hX : ∀ t, X t = edp079FreeSpectralEvolution freq X₀ t +
      ∫ s in (0 : ℝ)..t, edp079FreeSpectralEvolution freq (B (X s)) (t - s))
    (k : ℕ) :
    ContDiff ℝ 1 (fun t => (X t).fst k) ∧
      ContDiff ℝ 1 (fun t => (X t).snd k) := by
  let P : SpectralPhaseSpace →L[ℝ] ℝ :=
    (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 k).comp
      (WithLp.fstL (p := 2) (𝕜 := ℝ) (α := ℓ²(ℕ, ℝ)) (β := ℓ²(ℕ, ℝ)))
  let Q : SpectralPhaseSpace →L[ℝ] ℝ :=
    (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 k).comp
      (WithLp.sndL (p := 2) (𝕜 := ℝ) (α := ℓ²(ℕ, ℝ)) (β := ℓ²(ℕ, ℝ)))
  have hP : Continuous (fun t => (X t).fst k) := P.continuous.comp hXc
  have hQ : Continuous (fun t => (X t).snd k) := Q.continuous.comp hXc
  have hBP : Continuous (fun t => (B (X t)).fst k) :=
    P.continuous.comp (B.continuous.comp hXc)
  have hBQ : Continuous (fun t => (B (X t)).snd k) :=
    Q.continuous.comp (B.continuous.comp hXc)
  have hm := fun t => edp079_global_mild_modal_derivatives freq B X X₀ hXc hX t k
  constructor
  · apply contDiff_one_iff_deriv.mpr
    refine ⟨fun t => (hm t).1.differentiableAt, ?_⟩
    have heq : deriv (fun t => (X t).fst k) =
        fun t => freq k * (X t).snd k + (B (X t)).fst k := by
      funext t
      exact (hm t).1.deriv
    rw [heq]
    exact (continuous_const.mul hQ).add hBP
  · apply contDiff_one_iff_deriv.mpr
    refine ⟨fun t => (hm t).2.differentiableAt, ?_⟩
    have heq : deriv (fun t => (X t).snd k) =
        fun t => -freq k * (X t).fst k + (B (X t)).snd k := by
      funext t
      exact (hm t).2.deriv
    rw [heq]
    exact (continuous_const.mul hP).add hBQ

/-- The globally constructed transport-drag mild dynamics satisfies the
existing finite-time SES kinematic interface for positive physical
parameters. This does not assert the full nonlinear EDP correspondence. -/
theorem edp079_transport_drag_global_mild_kinematics
    {L ε ρ : ℝ} (hL : 0 < L) (hε : 0 < ε) (hρ : 0 < ρ)
    (κ γ T : ℝ) (X : ℝ → SpectralPhaseSpace) (X₀ : SpectralPhaseSpace)
    (hXc : Continuous X)
    (hX : ∀ t, X t = edp079FreeSpectralEvolution (edp079FreeBiharmonicFrequency L ε ρ) X₀ t +
      ∫ s in (0 : ℝ)..t,
        edp079FreeSpectralEvolution (edp079FreeBiharmonicFrequency L ε ρ)
          ((edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ +
            edp079SpectralDragPhaseOperator ρ γ) (X s)) (t - s)) :
    EDP079IntrinsicSpectralKinematics L ε ρ T X := by
  have hc k := edp079_global_mild_modes_contDiff
    (edp079FreeBiharmonicFrequency L ε ρ)
    (edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ +
      edp079SpectralDragPhaseOperator ρ γ) X X₀ hXc hX k
  constructor
  · intro k
    apply ContDiffOn.absolutelyContinuousOnInterval
    have hcd : ContDiff ℝ 1 (fun t =>
        (Real.sqrt ε * Real.sqrt (clampedEigenvalue L k))⁻¹ * (X t).fst k) :=
      contDiff_const.mul (hc k).1
    simpa only [edp079SpectralAmplitude] using hcd.contDiffOn
  · intro k
    apply ContDiffOn.absolutelyContinuousOnInterval
    have hcd : ContDiff ℝ 1 (fun t => (Real.sqrt ρ)⁻¹ * (X t).snd k) :=
      contDiff_const.mul (hc k).2
    simpa only [edp079SpectralVelocityAmplitude] using hcd.contDiffOn
  · intro k t _ht
    have he : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.2 hε).ne'
    have hr : Real.sqrt ρ ≠ 0 := (Real.sqrt_pos.2 hρ).ne'
    have hl : Real.sqrt (clampedEigenvalue L k) ≠ 0 :=
      (Real.sqrt_pos.2 (clampedEigenvalue_pos hL k)).ne'
    have hm := (edp079_transport_drag_global_mild_modal_derivatives hL κ γ X X₀ hXc hX t k).1
    convert hm.const_mul (Real.sqrt ε * Real.sqrt (clampedEigenvalue L k))⁻¹ using 1
    · rfl
    · dsimp [edp079FreeBiharmonicFrequency, edp079SpectralVelocityAmplitude]
      field_simp

/-- Nonvacuous SES kinematics for the global transport-drag mild model. -/
theorem edp079_transport_drag_global_mild_kinematics_exists_unique
    {L ε ρ : ℝ} (hL : 0 < L) (hε : 0 < ε) (hρ : 0 < ρ)
    (κ γ T : ℝ) (X₀ : SpectralPhaseSpace) :
    ∃! X : ℝ → SpectralPhaseSpace,
      X 0 = X₀ ∧ Continuous X ∧
      (∀ t, X t = edp079FreeSpectralEvolution (edp079FreeBiharmonicFrequency L ε ρ) X₀ t +
        ∫ s in (0 : ℝ)..t,
          edp079FreeSpectralEvolution (edp079FreeBiharmonicFrequency L ε ρ)
            ((edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ +
              edp079SpectralDragPhaseOperator ρ γ) (X s)) (t - s)) ∧
      EDP079IntrinsicSpectralKinematics L ε ρ T X := by
  obtain ⟨X, ⟨hX₀, hXc, hX⟩, hu⟩ :=
    edp079_free_transport_drag_global_mild_exists_unique hL κ γ X₀
  refine ⟨X, ⟨hX₀, hXc, hX,
    edp079_transport_drag_global_mild_kinematics hL hε hρ κ γ T X X₀ hXc hX⟩, ?_⟩
  intro Y ⟨hY₀, hYc, hY, _⟩
  exact hu Y ⟨hY₀, hYc, hY⟩

#print axioms edp079_global_mild_modes_contDiff
#print axioms edp079_transport_drag_global_mild_kinematics
#print axioms edp079_transport_drag_global_mild_kinematics_exists_unique

end EDP079

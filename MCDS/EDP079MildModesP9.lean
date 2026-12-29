module

public import MCDS.EDP079MildEnergyP9

@[expose] public section

open MeasureTheory Set
open scoped lp

namespace EDP079

/-- Every global mild trajectory obeys the coupled modal equations
coordinatewise, even when it need not be strongly differentiable in phase
space. -/
theorem edp079_global_mild_modal_derivatives
    (freq : ℕ → ℝ) (B : SpectralPhaseSpace →L[ℝ] SpectralPhaseSpace)
    (X : ℝ → SpectralPhaseSpace) (X₀ : SpectralPhaseSpace)
    (hXc : Continuous X)
    (hX : ∀ t, X t = edp079FreeSpectralEvolution freq X₀ t +
      ∫ s in (0 : ℝ)..t, edp079FreeSpectralEvolution freq (B (X s)) (t - s))
    (t : ℝ) (k : ℕ) :
    HasDerivAt (fun s => (X s).fst k)
      (freq k * (X t).snd k + (B (X t)).fst k) t ∧
    HasDerivAt (fun s => (X s).snd k)
      (-freq k * (X t).fst k + (B (X t)).snd k) t := by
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
  rw [hfield] at hY
  let P : SpectralPhaseSpace →L[ℝ] ℝ :=
    (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 k).comp
      (WithLp.fstL (p := 2) (𝕜 := ℝ) (α := ℓ²(ℕ, ℝ)) (β := ℓ²(ℕ, ℝ)))
  let Q : SpectralPhaseSpace →L[ℝ] ℝ :=
    (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 k).comp
      (WithLp.sndL (p := 2) (𝕜 := ℝ) (α := ℓ²(ℕ, ℝ)) (β := ℓ²(ℕ, ℝ)))
  have hp := P.hasFDerivAt.comp_hasDerivAt t hY
  have hq := Q.hasFDerivAt.comp_hasDerivAt t hY
  change HasDerivAt (fun s => (Y s).fst k)
    ((edp079FreeSpectralEvolution freq (B (X t)) (-t)).fst k) t at hp
  change HasDerivAt (fun s => (Y s).snd k)
    ((edp079FreeSpectralEvolution freq (B (X t)) (-t)).snd k) t at hq
  have hx (s : ℝ) : X s = edp079FreeSpectralEvolution freq (Y s) s := by
    dsimp [Y, edp079InteractionState]
    rw [edp079_free_spectral_evolution_add]
    simp [edp079_free_spectral_evolution_zero]
  have hpfunc :
      (fun s => Real.cos (freq k * s) * (Y s).fst k +
        Real.sin (freq k * s) * (Y s).snd k) = fun s => (X s).fst k := by
    funext s
    rw [hx s]
    rfl
  have hqfunc :
      (fun s => -Real.sin (freq k * s) * (Y s).fst k +
        Real.cos (freq k * s) * (Y s).snd k) = fun s => (X s).snd k := by
    funext s
    rw [hx s]
    rfl
  have hangle := (hasDerivAt_id t).const_mul (freq k)
  have hpderiv := (hangle.cos.mul hp).add (hangle.sin.mul hq)
  have hqderiv := ((hangle.sin.neg).mul hp).add (hangle.cos.mul hq)
  change HasDerivAt (fun s => Real.cos (freq k * s) * (Y s).fst k +
    Real.sin (freq k * s) * (Y s).snd k) _ t at hpderiv
  change HasDerivAt (fun s => -Real.sin (freq k * s) * (Y s).fst k +
    Real.cos (freq k * s) * (Y s).snd k) _ t at hqderiv
  rw [hpfunc] at hpderiv
  rw [hqfunc] at hqderiv
  have hpos : (X t).fst k = edp079FreeSpectralPosition freq (Y t) t k := by
    rw [hx t]
    rfl
  have hvel : (X t).snd k = edp079FreeSpectralVelocity freq (Y t) t k := by
    rw [hx t]
    rfl
  constructor
  · convert hpderiv using 1
    rw [hvel]
    dsimp [edp079FreeSpectralVelocity, edp079FreeSpectralEvolution,
      edp079FreeSpectralPosition]
    simp only [Real.cos_neg, Real.sin_neg, mul_neg]
    have hs := congrArg (fun r : ℝ => r * (B (X t)).fst k)
      (Real.sin_sq_add_cos_sq (freq k * t))
    nlinarith [hs]
  · convert hqderiv using 1
    rw [hpos]
    dsimp [edp079FreeSpectralVelocity, edp079FreeSpectralEvolution,
      edp079FreeSpectralPosition]
    simp only [Real.cos_neg, Real.sin_neg, mul_neg]
    have hs := congrArg (fun r : ℝ => r * (B (X t)).snd k)
      (Real.sin_sq_add_cos_sq (freq k * t))
    nlinarith [hs]

/-- Modal equations for biharmonic evolution with the actual transport
operator and linear velocity drag. -/
theorem edp079_transport_drag_global_mild_modal_derivatives
    {L ε ρ : ℝ} (hL : 0 < L) (κ γ : ℝ)
    (X : ℝ → SpectralPhaseSpace) (X₀ : SpectralPhaseSpace)
    (hXc : Continuous X)
    (hX : ∀ t, X t = edp079FreeSpectralEvolution (edp079FreeBiharmonicFrequency L ε ρ) X₀ t +
      ∫ s in (0 : ℝ)..t,
        edp079FreeSpectralEvolution (edp079FreeBiharmonicFrequency L ε ρ)
          ((edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ +
            edp079SpectralDragPhaseOperator ρ γ) (X s)) (t - s))
    (t : ℝ) (k : ℕ) :
    HasDerivAt (fun s => (X s).fst k)
      (edp079FreeBiharmonicFrequency L ε ρ k * (X t).snd k) t ∧
    HasDerivAt (fun s => (X s).snd k)
      (-edp079FreeBiharmonicFrequency L ε ρ k * (X t).fst k +
        edp079SpectralTransportOperator (ε := ε) (ρ := ρ) hL κ (X t) k +
        (-γ / ρ) * (X t).snd k) t := by
  have h := edp079_global_mild_modal_derivatives
    (edp079FreeBiharmonicFrequency L ε ρ)
    (edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ +
      edp079SpectralDragPhaseOperator ρ γ) X X₀ hXc hX t k
  have hf :
      ((edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ +
        edp079SpectralDragPhaseOperator ρ γ) (X t)).fst k = 0 := by
    change ((edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ (X t)).fst +
      (edp079SpectralDragPhaseOperator ρ γ (X t)).fst) k = 0
    rw [(edp079_spectral_transport_phase_components hL κ (X t)).1,
      (edp079_spectral_drag_phase_components ρ γ (X t)).1]
    simp
  have hs :
      ((edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ +
        edp079SpectralDragPhaseOperator ρ γ) (X t)).snd k =
      edp079SpectralTransportOperator (ε := ε) (ρ := ρ) hL κ (X t) k +
        (-γ / ρ) * (X t).snd k := by
    change ((edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ (X t)).snd +
      (edp079SpectralDragPhaseOperator ρ γ (X t)).snd) k = _
    rw [(edp079_spectral_transport_phase_components hL κ (X t)).2,
      (edp079_spectral_drag_phase_components ρ γ (X t)).2]
    rw [lp.coeFn_add, lp.coeFn_smul]
    rfl
  constructor
  · simpa only [hf, add_zero] using h.1
  · simpa only [hs, ← add_assoc] using h.2

#print axioms edp079_global_mild_modal_derivatives
#print axioms edp079_transport_drag_global_mild_modal_derivatives

end EDP079

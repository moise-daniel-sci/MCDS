module

public import MCDS.EDP079SpectralPerturbationP9

@[expose] public section

open Filter MeasureTheory Set
open scoped lp

namespace EDP079

/-- Inverse free evolution of a phase trajectory. -/
noncomputable def edp079InteractionState
    (freq : ℕ → ℝ) (X : ℝ → SpectralPhaseSpace) (t : ℝ) : SpectralPhaseSpace :=
  edp079FreeSpectralEvolution freq (X t) (-t)

set_option maxHeartbeats 4000000 in
/-- A mild trajectory satisfies the integral equation in interaction
coordinates. The interval stays inside the domain of continuity. -/
theorem edp079_mild_interaction_integral
    (freq : ℕ → ℝ) (B : SpectralPhaseSpace →L[ℝ] SpectralPhaseSpace)
    {d : ℝ} (hd : 0 < d) (X : ℝ → SpectralPhaseSpace) (X₀ : SpectralPhaseSpace)
    (hXc : ContinuousOn X (Ioo (-d) d))
    (hX : ∀ t ∈ Ioo (-d) d,
      X t = edp079FreeSpectralEvolution freq X₀ t +
        ∫ s in (0 : ℝ)..t, edp079FreeSpectralEvolution freq (B (X s)) (t - s))
    (t : ℝ) (ht : t ∈ Ioo (-d) d) :
    edp079InteractionState freq X t = X₀ +
      ∫ s in (0 : ℝ)..t, edp079FreeSpectralEvolution freq (B (X s)) (-s) := by
  have hzero : (0 : ℝ) ∈ Ioo (-d) d := ⟨neg_lt_zero.mpr hd, hd⟩
  have hsub : uIcc (0 : ℝ) t ⊆ Ioo (-d) d :=
    (ordConnected_Ioo : OrdConnected (Ioo (-d) d)).uIcc_subset hzero ht
  have hBc : ContinuousOn (fun s => B (X s)) (Ioo (-d) d) :=
    B.continuous.comp_continuousOn hXc
  have hJc : ContinuousOn (fun s => edp079FreeSpectralEvolution freq (B (X s)) (t - s))
      (Ioo (-d) d) :=
    (edp079_free_spectral_evolution_joint_continuous freq).comp_continuousOn
      ((continuousOn_const.sub continuousOn_id).prodMk hBc)
  have hi : IntervalIntegrable
      (fun s => edp079FreeSpectralEvolution freq (B (X s)) (t - s)) volume 0 t :=
    (hJc.mono hsub).intervalIntegrable
  let V := (edp079FreeSpectralIsometry freq (-t)).toLinearIsometry.toContinuousLinearMap
  have hmap := V.intervalIntegral_comp_comm hi
  have hpoint (s : ℝ) :
      V (edp079FreeSpectralEvolution freq (B (X s)) (t - s)) =
        edp079FreeSpectralEvolution freq (B (X s)) (-s) := by
    change edp079FreeSpectralEvolution freq
      (edp079FreeSpectralEvolution freq (B (X s)) (t - s)) (-t) = _
    rw [edp079_free_spectral_evolution_add, show t - s + -t = -s by ring]
  have hfun : (fun s => V (edp079FreeSpectralEvolution freq (B (X s)) (t - s))) =
      (fun s => edp079FreeSpectralEvolution freq (B (X s)) (-s)) := by
    funext s
    exact hpoint s
  rw [hfun] at hmap
  have hinit : V (edp079FreeSpectralEvolution freq X₀ t) = X₀ := by
    change edp079FreeSpectralEvolution freq
      (edp079FreeSpectralEvolution freq X₀ t) (-t) = X₀
    rw [edp079_free_spectral_evolution_add]
    simp [edp079_free_spectral_evolution_zero]
  have happly := congrArg V (hX t ht)
  rw [map_add, hinit, ← hmap] at happly
  exact happly

set_option maxHeartbeats 4000000 in
/-- Every continuous mild trajectory solves the interaction ODE strongly
on the interval. -/
theorem edp079_mild_interaction_hasDerivAt
    (freq : ℕ → ℝ) (B : SpectralPhaseSpace →L[ℝ] SpectralPhaseSpace)
    {d : ℝ} (hd : 0 < d) (X : ℝ → SpectralPhaseSpace) (X₀ : SpectralPhaseSpace)
    (hXc : ContinuousOn X (Ioo (-d) d))
    (hX : ∀ t ∈ Ioo (-d) d,
      X t = edp079FreeSpectralEvolution freq X₀ t +
        ∫ s in (0 : ℝ)..t, edp079FreeSpectralEvolution freq (B (X s)) (t - s))
    (t : ℝ) (ht : t ∈ Ioo (-d) d) :
    HasDerivAt (edp079InteractionState freq X)
      (edp079SpectralInteraction freq B t (edp079InteractionState freq X t)) t := by
  let G : ℝ → SpectralPhaseSpace :=
    fun s => edp079FreeSpectralEvolution freq (B (X s)) (-s)
  have hBc : ContinuousOn (fun s => B (X s)) (Ioo (-d) d) :=
    B.continuous.comp_continuousOn hXc
  have hGc : ContinuousOn G (Ioo (-d) d) :=
    (edp079_free_spectral_evolution_joint_continuous freq).comp_continuousOn
      (continuousOn_id.neg.prodMk hBc)
  have hzero : (0 : ℝ) ∈ Ioo (-d) d := ⟨neg_lt_zero.mpr hd, hd⟩
  have hsub : uIcc (0 : ℝ) t ⊆ Ioo (-d) d :=
    (ordConnected_Ioo : OrdConnected (Ioo (-d) d)).uIcc_subset hzero ht
  have hi : IntervalIntegrable G volume 0 t := (hGc.mono hsub).intervalIntegrable
  have hGat : ContinuousAt G t := (hGc t ht).continuousAt (isOpen_Ioo.mem_nhds ht)
  have hder := (hasDerivAt_const t X₀).add
    (intervalIntegral.integral_hasDerivAt_right hi
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hGc t ht) hGat)
  have heq : (fun s => X₀ + ∫ r in (0 : ℝ)..s, G r) =ᶠ[nhds t]
      edp079InteractionState freq X := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (edp079_mild_interaction_integral freq B hd X X₀ hXc hX s hs).symm
  have hvalue : edp079SpectralInteraction freq B t (edp079InteractionState freq X t) = G t := by
    dsimp [edp079SpectralInteraction, edp079InteractionState, G]
    rw [edp079_free_spectral_evolution_add]
    simp [edp079_free_spectral_evolution_zero]
  rw [hvalue]
  simpa using hder.congr_of_eventuallyEq heq.symm

/-- Uniqueness of continuous mild solutions of the free group perturbed by
any bounded phase operator, on a common symmetric interval. -/
theorem edp079_free_bounded_perturbation_local_mild_unique
    (freq : ℕ → ℝ) (B : SpectralPhaseSpace →L[ℝ] SpectralPhaseSpace)
    {d : ℝ} (hd : 0 < d) (X Z : ℝ → SpectralPhaseSpace) (X₀ : SpectralPhaseSpace)
    (hXc : ContinuousOn X (Ioo (-d) d))
    (hZc : ContinuousOn Z (Ioo (-d) d))
    (hX : ∀ t ∈ Ioo (-d) d,
      X t = edp079FreeSpectralEvolution freq X₀ t +
        ∫ s in (0 : ℝ)..t, edp079FreeSpectralEvolution freq (B (X s)) (t - s))
    (hZ : ∀ t ∈ Ioo (-d) d,
      Z t = edp079FreeSpectralEvolution freq X₀ t +
        ∫ s in (0 : ℝ)..t, edp079FreeSpectralEvolution freq (B (Z s)) (t - s)) :
    EqOn X Z (Ioo (-d) d) := by
  have hzero : (0 : ℝ) ∈ Ioo (-d) d := ⟨neg_lt_zero.mpr hd, hd⟩
  have hX₀ : X 0 = X₀ := by
    simpa [edp079_free_spectral_evolution_zero] using hX 0 hzero
  have hZ₀ : Z 0 = X₀ := by
    simpa [edp079_free_spectral_evolution_zero] using hZ 0 hzero
  have hinit : edp079InteractionState freq X 0 = edp079InteractionState freq Z 0 := by
    simp [edp079InteractionState, edp079_free_spectral_evolution_zero, hX₀, hZ₀]
  have hEq := edp079_spectral_interaction_unique freq B hd
    (edp079InteractionState freq X) (edp079InteractionState freq Z)
    (edp079_mild_interaction_hasDerivAt freq B hd X X₀ hXc hX)
    (edp079_mild_interaction_hasDerivAt freq B hd Z X₀ hZc hZ) hinit
  intro t ht
  have h := congrArg (fun W => edp079FreeSpectralEvolution freq W t) (hEq ht)
  change edp079FreeSpectralEvolution freq
      (edp079FreeSpectralEvolution freq (X t) (-t)) t =
    edp079FreeSpectralEvolution freq
      (edp079FreeSpectralEvolution freq (Z t) (-t)) t at h
  simp only [edp079_free_spectral_evolution_add, neg_add_cancel,
    edp079_free_spectral_evolution_zero] at h
  exact h

/-- A continuous mild solution cannot grow faster than the exponential
bound determined by the bounded perturbation, for nonnegative times.
This estimate alone does not establish global existence. -/
theorem edp079_free_bounded_perturbation_mild_forward_bound
    (freq : ℕ → ℝ) (B : SpectralPhaseSpace →L[ℝ] SpectralPhaseSpace)
    {d : ℝ} (hd : 0 < d) (X : ℝ → SpectralPhaseSpace) (X₀ : SpectralPhaseSpace)
    (hXc : ContinuousOn X (Ioo (-d) d))
    (hX : ∀ s ∈ Ioo (-d) d,
      X s = edp079FreeSpectralEvolution freq X₀ s +
        ∫ r in (0 : ℝ)..s, edp079FreeSpectralEvolution freq (B (X r)) (s - r))
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < d) :
    ‖X t‖ ≤ ‖X₀‖ * Real.exp (‖B‖ * t) := by
  let Y := edp079InteractionState freq X
  have hsub : Icc (0 : ℝ) t ⊆ Ioo (-d) d := by
    intro s hs
    exact ⟨lt_of_lt_of_le (neg_lt_zero.mpr hd) hs.1, lt_of_le_of_lt hs.2 htd⟩
  have hY (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) :
      HasDerivAt Y (edp079SpectralInteraction freq B s (Y s)) s :=
    edp079_mild_interaction_hasDerivAt freq B hd X X₀ hXc hX s (hsub hs)
  have hX₀ : X 0 = X₀ := by
    have hzero : (0 : ℝ) ∈ Ioo (-d) d := ⟨neg_lt_zero.mpr hd, hd⟩
    simpa [edp079_free_spectral_evolution_zero] using hX 0 hzero
  have hY₀ : Y 0 = X₀ := by
    simp [Y, edp079InteractionState, edp079_free_spectral_evolution_zero, hX₀]
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := Y) (f' := fun s => edp079SpectralInteraction freq B s (Y s))
    (δ := ‖X₀‖) (K := ‖B‖) (ε := 0) (a := 0) (b := t)
    (fun s hs => (hY s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hY s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt)
    (by rw [hY₀])
    (fun s _ => by simpa using edp079_spectral_interaction_norm_le freq B s (Y s))
    t ⟨ht0, le_rfl⟩
  simpa [Y, edp079InteractionState, edp079_free_spectral_evolution_energy,
    gronwallBound_ε0] using hg

#print axioms edp079_mild_interaction_integral
#print axioms edp079_mild_interaction_hasDerivAt
#print axioms edp079_free_bounded_perturbation_local_mild_unique
#print axioms edp079_free_bounded_perturbation_mild_forward_bound

end EDP079

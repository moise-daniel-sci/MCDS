module

public import MCDS.EDP079FreeGroupP9
public import MCDS.EDP079IntrinsicTransportP9
public import Mathlib.Analysis.ODE.ExistUnique

@[expose] public section

open MeasureTheory Set
open scoped lp NNReal

namespace EDP079

/-- Interaction-picture vector field associated with a bounded phase
perturbation of the free spectral group. -/
noncomputable def edp079SpectralInteraction
    (freq : ℕ → ℝ) (B : SpectralPhaseSpace →L[ℝ] SpectralPhaseSpace)
    (t : ℝ) (X : SpectralPhaseSpace) : SpectralPhaseSpace :=
  edp079FreeSpectralEvolution freq
    (B (edp079FreeSpectralEvolution freq X t)) (-t)

theorem edp079_spectral_interaction_continuous
    (freq : ℕ → ℝ) (B : SpectralPhaseSpace →L[ℝ] SpectralPhaseSpace) :
    Continuous (fun p : ℝ × SpectralPhaseSpace =>
      edp079SpectralInteraction freq B p.1 p.2) := by
  have hU := edp079_free_spectral_evolution_joint_continuous freq
  have hBX : Continuous (fun p : ℝ × SpectralPhaseSpace =>
      B (edp079FreeSpectralEvolution freq p.2 p.1)) := B.continuous.comp hU
  exact hU.comp (continuous_fst.neg.prodMk hBX)

theorem edp079_spectral_interaction_lipschitz
    (freq : ℕ → ℝ) (B : SpectralPhaseSpace →L[ℝ] SpectralPhaseSpace) (t : ℝ) :
    LipschitzWith ‖B‖₊ (edp079SpectralInteraction freq B t) := by
  have h := (edp079FreeSpectralIsometry freq (-t)).lipschitzWith.comp
    (B.lipschitzWith.comp (edp079FreeSpectralIsometry freq t).lipschitzWith)
  change LipschitzWith ‖B‖₊
    (fun X => edp079FreeSpectralIsometry freq (-t)
      (B (edp079FreeSpectralIsometry freq t X)))
  simpa only [Function.comp_def, one_mul, mul_one] using h

theorem edp079_spectral_interaction_norm_le
    (freq : ℕ → ℝ) (B : SpectralPhaseSpace →L[ℝ] SpectralPhaseSpace)
    (t : ℝ) (X : SpectralPhaseSpace) :
    ‖edp079SpectralInteraction freq B t X‖ ≤ ‖B‖ * ‖X‖ := by
  rw [edp079SpectralInteraction, edp079_free_spectral_evolution_energy]
  exact (B.le_opNorm _).trans_eq (by rw [edp079_free_spectral_evolution_energy])

/-- Every initial phase admits a local strong solution in interaction
coordinates for any bounded perturbation. No boundedness of the
frequency sequence is assumed. -/
theorem edp079_spectral_interaction_local_exists
    (freq : ℕ → ℝ) (B : SpectralPhaseSpace →L[ℝ] SpectralPhaseSpace)
    (X₀ : SpectralPhaseSpace) :
    ∃ d > (0 : ℝ), ∃ Y : ℝ → SpectralPhaseSpace,
      Y 0 = X₀ ∧ ∀ t ∈ Set.Ioo (-d) d,
        HasDerivAt Y (edp079SpectralInteraction freq B t (Y t)) t := by
  let M : ℝ≥0 := ‖B‖₊ * (‖X₀‖₊ + 1)
  let d : ℝ := ((M : ℝ) + 1)⁻¹
  have hd : 0 < d := by
    dsimp [d]
    positivity
  have hpl : IsPicardLindelof (edp079SpectralInteraction freq B)
      (tmin := -d) (tmax := d) ⟨0, by simp [hd.le]⟩ X₀ 1 0 M ‖B‖₊ := by
    constructor
    · intro t _ht
      exact (edp079_spectral_interaction_lipschitz freq B t).lipschitzOnWith
    · intro X _hX
      exact ((edp079_spectral_interaction_continuous freq B).comp
        (continuous_id.prodMk continuous_const)).continuousOn
    · intro t _ht X hX
      have hx : ‖X - X₀‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hX
      have hn : ‖X‖ ≤ ‖X₀‖ + 1 := by
        have h := norm_add_le (X - X₀) X₀
        have he : X - X₀ + X₀ = X := sub_add_cancel X X₀
        rw [he] at h
        linarith
      calc
        ‖edp079SpectralInteraction freq B t X‖ ≤ ‖B‖ * ‖X‖ :=
          edp079_spectral_interaction_norm_le freq B t X
        _ ≤ ‖B‖ * (‖X₀‖ + 1) := mul_le_mul_of_nonneg_left hn (norm_nonneg _)
        _ = M := by simp [M]
    · have hM : 0 ≤ (M : ℝ) := M.coe_nonneg
      change (M : ℝ) * max (d - 0) (0 - -d) ≤ (1 : ℝ) - 0
      simp only [sub_zero, sub_neg_eq_add, zero_add, max_self]
      dsimp [d]
      have hden : 0 < (M : ℝ) + 1 := by positivity
      rw [← div_eq_mul_inv, div_le_one hden]
      linarith
  obtain ⟨Y, hY₀, hY⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨d, hd, Y, hY₀, ?_⟩
  intro t ht
  exact (hY t (Set.Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

/-- Interaction-coordinate solutions with the same initial value are
unique on any common open interval containing zero. -/
theorem edp079_spectral_interaction_unique
    (freq : ℕ → ℝ) (B : SpectralPhaseSpace →L[ℝ] SpectralPhaseSpace)
    {d : ℝ} (hd : 0 < d) (Y Z : ℝ → SpectralPhaseSpace)
    (hY : ∀ t ∈ Ioo (-d) d,
      HasDerivAt Y (edp079SpectralInteraction freq B t (Y t)) t)
    (hZ : ∀ t ∈ Ioo (-d) d,
      HasDerivAt Z (edp079SpectralInteraction freq B t (Z t)) t)
    (hinit : Y 0 = Z 0) :
    EqOn Y Z (Ioo (-d) d) := by
  apply ODE_solution_unique_of_mem_Ioo
    (v := edp079SpectralInteraction freq B) (s := fun _ => Set.univ) (K := ‖B‖₊)
    (fun t _ => (edp079_spectral_interaction_lipschitz freq B t).lipschitzOnWith)
    (show (0 : ℝ) ∈ Ioo (-d) d from ⟨neg_lt_zero.mpr hd, hd⟩)
    (fun t ht => ⟨hY t ht, Set.mem_univ _⟩)
    (fun t ht => ⟨hZ t ht, Set.mem_univ _⟩)
    hinit

set_option maxHeartbeats 4000000 in
/-- A solution in interaction coordinates gives a mild solution of the
free-plus-bounded-perturbation equation on its interval of existence. -/
theorem edp079_spectral_interaction_mild
    (freq : ℕ → ℝ) (B : SpectralPhaseSpace →L[ℝ] SpectralPhaseSpace)
    {d : ℝ} (hd : 0 < d) (Y : ℝ → SpectralPhaseSpace)
    (hY : ∀ t ∈ Ioo (-d) d,
      HasDerivAt Y (edp079SpectralInteraction freq B t (Y t)) t)
    (t : ℝ) (ht : t ∈ Ioo (-d) d) :
    edp079FreeSpectralEvolution freq (Y t) t =
      edp079FreeSpectralEvolution freq (Y 0) t +
        ∫ s in (0 : ℝ)..t,
          edp079FreeSpectralEvolution freq
            (B (edp079FreeSpectralEvolution freq (Y s) s)) (t - s) := by
  have hzero : (0 : ℝ) ∈ Ioo (-d) d := ⟨neg_lt_zero.mpr hd, hd⟩
  have hsub : uIcc (0 : ℝ) t ⊆ Ioo (-d) d :=
    (ordConnected_Ioo : OrdConnected (Ioo (-d) d)).uIcc_subset hzero ht
  have hYc : ContinuousOn Y (Ioo (-d) d) :=
    fun s hs => (hY s hs).continuousAt.continuousWithinAt
  have hfc : ContinuousOn (fun s => edp079SpectralInteraction freq B s (Y s))
      (Ioo (-d) d) :=
    (edp079_spectral_interaction_continuous freq B).comp_continuousOn
      (continuousOn_id.prodMk hYc)
  have hi : IntervalIntegrable (fun s => edp079SpectralInteraction freq B s (Y s))
      volume 0 t := (hfc.mono hsub).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hY s (hsub hs)) hi
  let U := (edp079FreeSpectralIsometry freq t).toLinearIsometry.toContinuousLinearMap
  have hmap := U.intervalIntegral_comp_comm hi
  have hpoint (s : ℝ) :
      U (edp079SpectralInteraction freq B s (Y s)) =
        edp079FreeSpectralEvolution freq
          (B (edp079FreeSpectralEvolution freq (Y s) s)) (t - s) := by
    change edp079FreeSpectralEvolution freq
      (edp079FreeSpectralEvolution freq
        (B (edp079FreeSpectralEvolution freq (Y s) s)) (-s)) t = _
    rw [edp079_free_spectral_evolution_add, show -s + t = t - s by ring]
  have hfun : (fun s => U (edp079SpectralInteraction freq B s (Y s))) =
      (fun s => edp079FreeSpectralEvolution freq
        (B (edp079FreeSpectralEvolution freq (Y s) s)) (t - s)) := by
    funext s
    exact hpoint s
  rw [hfun] at hmap
  rw [hFTC, map_sub] at hmap
  change (∫ s in (0 : ℝ)..t, edp079FreeSpectralEvolution freq
      (B (edp079FreeSpectralEvolution freq (Y s) s)) (t - s)) =
    edp079FreeSpectralEvolution freq (Y t) t -
      edp079FreeSpectralEvolution freq (Y 0) t at hmap
  have hresult := sub_eq_iff_eq_add.mp hmap.symm
  simpa only [add_comm] using hresult

/-- Local mild existence for any bounded perturbation of the free modal
group, with arbitrary finite-energy initial phase. -/
theorem edp079_free_bounded_perturbation_local_mild_exists
    (freq : ℕ → ℝ) (B : SpectralPhaseSpace →L[ℝ] SpectralPhaseSpace)
    (X₀ : SpectralPhaseSpace) :
    ∃ d > (0 : ℝ), ∃ X : ℝ → SpectralPhaseSpace,
      X 0 = X₀ ∧ ContinuousOn X (Ioo (-d) d) ∧
      ∀ t ∈ Ioo (-d) d,
        X t = edp079FreeSpectralEvolution freq X₀ t +
          ∫ s in (0 : ℝ)..t, edp079FreeSpectralEvolution freq (B (X s)) (t - s) := by
  obtain ⟨d, hd, Y, hY₀, hY⟩ := edp079_spectral_interaction_local_exists freq B X₀
  let X : ℝ → SpectralPhaseSpace := fun t => edp079FreeSpectralEvolution freq (Y t) t
  refine ⟨d, hd, X, ?_, ?_, ?_⟩
  · simp [X, edp079_free_spectral_evolution_zero, hY₀]
  · have hYc : ContinuousOn Y (Ioo (-d) d) :=
      fun s hs => (hY s hs).continuousAt.continuousWithinAt
    exact (edp079_free_spectral_evolution_joint_continuous freq).comp_continuousOn
      (continuousOn_id.prodMk hYc)
  · intro t ht
    simpa [X, hY₀] using edp079_spectral_interaction_mild freq B hd Y hY t ht

/-- Local mild solution for the actual biharmonic free frequencies and
the normalized first-order transport operator. This excludes viscosity,
potential, induration and forcing. -/
theorem edp079_free_transport_local_mild_exists
    {L ε ρ : ℝ} (hL : 0 < L) (κ : ℝ) (X₀ : SpectralPhaseSpace) :
    ∃ d > (0 : ℝ), ∃ X : ℝ → SpectralPhaseSpace,
      X 0 = X₀ ∧ ContinuousOn X (Ioo (-d) d) ∧
      ∀ t ∈ Ioo (-d) d,
        X t = edp079FreeSpectralEvolution (edp079FreeBiharmonicFrequency L ε ρ) X₀ t +
          ∫ s in (0 : ℝ)..t,
            edp079FreeSpectralEvolution (edp079FreeBiharmonicFrequency L ε ρ)
              (edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ (X s))
              (t - s) :=
  edp079_free_bounded_perturbation_local_mild_exists
    (edp079FreeBiharmonicFrequency L ε ρ)
    (edp079SpectralTransportPhaseOperator (ε := ε) (ρ := ρ) hL κ) X₀

#print axioms edp079_spectral_interaction_continuous
#print axioms edp079_spectral_interaction_lipschitz
#print axioms edp079_spectral_interaction_norm_le
#print axioms edp079_spectral_interaction_local_exists
#print axioms edp079_spectral_interaction_unique
#print axioms edp079_spectral_interaction_mild
#print axioms edp079_free_bounded_perturbation_local_mild_exists
#print axioms edp079_free_transport_local_mild_exists

end EDP079

module

public import MCDS.EDP079SpectralPerturbationP9

@[expose] public section

open Filter Set
open scoped Topology

namespace EDP079

/-- Local interaction trajectories which agree at one point of an
overlap can be glued without losing differentiability. -/
theorem edp079_spectral_interaction_glue
    (freq : ℕ → ℝ) (B : SpectralPhaseSpace →L[ℝ] SpectralPhaseSpace)
    {a b a' b' t₀ : ℝ} (Y Z : ℝ → SpectralPhaseSpace)
    (hY : ∀ t ∈ Ioo a b,
      HasDerivAt Y (edp079SpectralInteraction freq B t (Y t)) t)
    (hZ : ∀ t ∈ Ioo a' b',
      HasDerivAt Z (edp079SpectralInteraction freq B t (Z t)) t)
    (ht₀ : t₀ ∈ Ioo a b ∩ Ioo a' b') (h₀ : Y t₀ = Z t₀) :
    ∀ t ∈ Ioo a b ∪ Ioo a' b',
      HasDerivAt (piecewise (Ioo a b) Y Z)
        (edp079SpectralInteraction freq B t (piecewise (Ioo a b) Y Z t)) t := by
  classical
  have hoverlap : EqOn Y Z (Ioo (max a a') (min b b')) := by
    apply ODE_solution_unique_of_mem_Ioo
      (v := edp079SpectralInteraction freq B) (s := fun _ => univ) (K := ‖B‖₊)
      (fun t _ => (edp079_spectral_interaction_lipschitz freq B t).lipschitzOnWith)
      (show t₀ ∈ Ioo (max a a') (min b b') from
        ⟨max_lt ht₀.1.1 ht₀.2.1, lt_min ht₀.1.2 ht₀.2.2⟩)
      (fun t ht => ⟨hY t ⟨(le_max_left a a').trans_lt ht.1,
        ht.2.trans_le (min_le_left b b')⟩, mem_univ _⟩)
      (fun t ht => ⟨hZ t ⟨(le_max_right a a').trans_lt ht.1,
        ht.2.trans_le (min_le_right b b')⟩, mem_univ _⟩)
      h₀
  have hpieceZ : EqOn (piecewise (Ioo a b) Y Z) Z (Ioo a' b') := by
    intro t ht
    by_cases h : t ∈ Ioo a b
    · rw [piecewise, ite_eq_left h]
      exact hoverlap ⟨max_lt h.1 ht.1, lt_min h.2 ht.2⟩
    · rw [piecewise, ite_eq_right h]
  intro t ht
  by_cases h : t ∈ Ioo a b
  · have heq : piecewise (Ioo a b) Y Z =ᶠ[𝓝 t] Y := by
      filter_upwards [isOpen_Ioo.mem_nhds h] with s hs
      rw [piecewise, ite_eq_left hs]
    have hval := heq.self_of_nhds
    rw [hval]
    exact (hY t h).congr_of_eventuallyEq heq
  · have hz : t ∈ Ioo a' b' := ht.resolve_left h
    have heq : piecewise (Ioo a b) Y Z =ᶠ[𝓝 t] Z := by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with s hs
      exact hpieceZ hs
    have hval := heq.self_of_nhds
    rw [hval]
    exact (hZ t hz).congr_of_eventuallyEq heq

#print axioms edp079_spectral_interaction_glue

end EDP079

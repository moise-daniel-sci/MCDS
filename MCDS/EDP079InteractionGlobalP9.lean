module

public import MCDS.EDP079InteractionUniformP9
public import MCDS.EDP079InteractionGluingP9

@[expose] public section

open Filter Set
open scoped Topology

namespace EDP079

/-- Every interaction trajectory extends to any prescribed finite
symmetric time interval. -/
theorem edp079_spectral_interaction_arbitrary_interval_exists
    (freq : ℕ → ℝ) (B : SpectralPhaseSpace →L[ℝ] SpectralPhaseSpace)
    (X₀ : SpectralPhaseSpace) (r : ℝ) :
    ∃ Y : ℝ → SpectralPhaseSpace, Y 0 = X₀ ∧
      ∀ t ∈ Ioo (-r) r,
        HasDerivAt Y (edp079SpectralInteraction freq B t (Y t)) t := by
  classical
  obtain ⟨d, hd, hlocal⟩ := edp079_spectral_interaction_uniform_local_exists freq B
  let s : Set ℝ := {a | ∃ Y : ℝ → SpectralPhaseSpace, Y 0 = X₀ ∧
    ∀ t ∈ Ioo (-a) a, HasDerivAt Y (edp079SpectralInteraction freq B t (Y t)) t}
  have hdmem : d ∈ s := by
    obtain ⟨Y, h₀, hY⟩ := hlocal 0 X₀
    exact ⟨Y, h₀, by simpa using hY⟩
  have hunbounded : ¬BddAbove s := by
    intro hbdd
    let m := sSup s
    obtain ⟨a, ha, hlt⟩ := Real.add_neg_lt_sSup (⟨d, hdmem⟩ : s.Nonempty)
      (ε := -(d / 2)) (by rw [neg_lt, neg_zero]; exact half_pos hd)
    rw [mem_ofPred] at ha
    change m + -(d / 2) < a at hlt
    have hdle : d ≤ m := le_csSup hbdd hdmem
    obtain ⟨Y, hY₀, hY⟩ := ha
    obtain ⟨Z₁, hZ₁₀, hZ₁⟩ := hlocal (-(m - d / 2)) (Y (-(m - d / 2)))
    obtain ⟨Z₂, hZ₂₀, hZ₂⟩ := hlocal (m - d / 2) (Y (m - d / 2))
    let W := piecewise (Ioo (-(m + d / 2)) a) (piecewise (Ioo (-a) a) Y Z₁) Z₂
    have hW₀ : W 0 = X₀ := by
      dsimp [W]
      rw [piecewise, ite_eq_left (show (0 : ℝ) ∈ Ioo (-(m + d / 2)) a from
        ⟨by linarith, by linarith⟩)]
      rw [piecewise, ite_eq_left (show (0 : ℝ) ∈ Ioo (-a) a from
        ⟨by linarith, by linarith⟩), hY₀]
    have hleft := edp079_spectral_interaction_glue freq B Y Z₁ hY hZ₁
      (t₀ := -(m - d / 2))
      (show -(m - d / 2) ∈ Ioo (-a) a ∩
          Ioo (-(m - d / 2) - d) (-(m - d / 2) + d) from
        ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
      hZ₁₀.symm
    have hleft' : ∀ t ∈ Ioo (-(m + d / 2)) a,
        HasDerivAt (piecewise (Ioo (-a) a) Y Z₁)
          (edp079SpectralInteraction freq B t (piecewise (Ioo (-a) a) Y Z₁ t)) t := by
      intro t ht
      apply hleft t
      exact (union_comm _ _ ▸ Ioo_subset_Ioo_union_Ioo (by linarith)
        (by linarith) le_rfl) ht
    have hmatch : piecewise (Ioo (-a) a) Y Z₁ (m - d / 2) = Z₂ (m - d / 2) := by
      rw [piecewise, ite_eq_left (show m - d / 2 ∈ Ioo (-a) a from
        ⟨by linarith, by linarith⟩), hZ₂₀]
    have hright := edp079_spectral_interaction_glue freq B
      (piecewise (Ioo (-a) a) Y Z₁) Z₂ hleft' hZ₂
      (t₀ := m - d / 2)
      (show m - d / 2 ∈ Ioo (-(m + d / 2)) a ∩
          Ioo (m - d / 2 - d) (m - d / 2 + d) from
        ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩) hmatch
    have hW : ∀ t ∈ Ioo (-(m + d / 2)) (m + d / 2),
        HasDerivAt W (edp079SpectralInteraction freq B t (W t)) t := by
      intro t ht
      apply hright t
      exact (Ioo_subset_Ioo_union_Ioo le_rfl (by linarith) (by linarith)) ht
    have hmem : m + d / 2 ∈ s := ⟨W, hW₀, hW⟩
    have hbound := le_csSup hbdd hmem
    linarith
  rw [not_bddAbove_iff] at hunbounded
  obtain ⟨a, ⟨Y, hY₀, hY⟩, hra⟩ := hunbounded r
  exact ⟨Y, hY₀, fun t ht => hY t
    ⟨lt_of_le_of_lt (neg_le_neg hra.le) ht.1, lt_of_lt_of_le ht.2 hra.le⟩⟩

/-- The interaction equation for an arbitrary bounded perturbation has
a unique global strong trajectory for every finite-energy initial phase. -/
theorem edp079_spectral_interaction_global_exists_unique
    (freq : ℕ → ℝ) (B : SpectralPhaseSpace →L[ℝ] SpectralPhaseSpace)
    (X₀ : SpectralPhaseSpace) :
    ∃! Y : ℝ → SpectralPhaseSpace, Y 0 = X₀ ∧
      ∀ t, HasDerivAt Y (edp079SpectralInteraction freq B t (Y t)) t := by
  classical
  choose Y hY₀ hY using edp079_spectral_interaction_arbitrary_interval_exists freq B X₀
  let Z : ℝ → SpectralPhaseSpace := fun t => Y (|t| + 1) t
  have hcoh (a : ℝ) (ha : 0 < a) : EqOn Z (Y a) (Ioo (-a) a) := by
    intro t ht
    have hq : 0 < |t| + 1 := by positivity
    have htq : t ∈ Ioo (-(|t| + 1)) (|t| + 1) := abs_lt.mp (lt_add_one _)
    dsimp [Z]
    by_cases h : |t| + 1 < a
    · apply edp079_spectral_interaction_unique freq B hq (Y (|t| + 1)) (Y a)
        (hY (|t| + 1))
        (fun s hs => hY a s ⟨lt_of_le_of_lt (neg_le_neg h.le) hs.1,
          lt_of_lt_of_le hs.2 h.le⟩)
        (by rw [hY₀, hY₀]) htq
    · have hle : a ≤ |t| + 1 := le_of_not_gt h
      exact (edp079_spectral_interaction_unique freq B ha (Y a) (Y (|t| + 1))
        (hY a)
        (fun s hs => hY (|t| + 1) s ⟨lt_of_le_of_lt (neg_le_neg hle) hs.1,
          lt_of_lt_of_le hs.2 hle⟩)
        (by rw [hY₀, hY₀]) ht).symm
  have hZ : ∀ t, HasDerivAt Z (edp079SpectralInteraction freq B t (Z t)) t := by
    intro t
    let a := |t| + 1
    have ha : 0 < a := by dsimp [a]; positivity
    have ht : t ∈ Ioo (-a) a := by dsimp [a]; exact abs_lt.mp (lt_add_one _)
    have heq : Z =ᶠ[𝓝 t] Y a := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hcoh a ha hs
    rw [heq.eq_of_nhds]
    exact (hY a t ht).congr_of_eventuallyEq heq
  refine ⟨Z, ⟨?_, hZ⟩, ?_⟩
  · dsimp [Z]
    exact hY₀ _
  · intro W ⟨hW₀, hW⟩
    apply ODE_solution_unique_univ
      (v := edp079SpectralInteraction freq B) (s := fun _ => univ) (K := ‖B‖₊)
      (fun t => (edp079_spectral_interaction_lipschitz freq B t).lipschitzOnWith)
      (fun t => ⟨hW t, mem_univ _⟩) (fun t => ⟨hZ t, mem_univ _⟩)
    change W 0 = Z 0
    rw [hW₀]
    dsimp [Z]
    exact (hY₀ _).symm

#print axioms edp079_spectral_interaction_arbitrary_interval_exists
#print axioms edp079_spectral_interaction_global_exists_unique

end EDP079

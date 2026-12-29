module

public import MCDS.SpectralEvolutionSystem

@[expose] public section

namespace MCDS.PhaseObstructionHiddenModesBridge

open SpectralEvolutionSystem

/-- Pont formel entre un générateur spectral continu `G` sur un système fini `S`
    (mesuré par l'invariant d'obstruction de phase différentiable `H_{C¹}(G)`)
    et sa signature dissipative discrète extraite `sig : AdmissibleDissipativeSignature`
    (mesurée par la dimension spectrale cachée `hiddenModeDimension sig`). -/
structure SpectralPhaseDiscretizationBridge
    {S : SpectralEvolutionSystem}
    [NormedAddCommGroup S.State] [NormedSpace ℝ S.State] [Fintype S.Mode]
    (G : AbstractSpectralGenerator S)
    (sig : AdmissibleDissipativeSignature) where
  /-- Plongement injectif des modes de `sig` dans le spectre fini `S.Mode`. -/
  modeToFinite : ℕ → S.Mode
  /-- Réalisation de la signature discrète comme complétion autonome de classe 2
      dès que le registre de phase de `G` est de dimension `d`. -/
  phaseClosureImpliesHiddenCompletion :
    ∀ d : ℕ,
      HasSmoothPhaseClosureOfDimension G d →
      HasHiddenModeAutonomousCompletion sig d
  /-- Réciproque sur le secteur markovien observable (`H_{C¹}(G) = 0 ↔ sig ∈ Class2`). -/
  closedPhaseIffClass2 :
    IsSpectrallyClosed G ↔ RealizabilityClass2 sig

/-- Théorème 1 (Équivalence du Niveau 0 — Fermeture Spectrale Sans Modes Cachés) :
    Le générateur `G` est spectralement fermé (`H_{C¹}(G) = 0`) SI ET SEULEMENT SI
    la dimension des modes cachés de la signature discrète est nulle (`hiddenModeDimension sig = 0`),
    ce qui équivaut à l'appartenance à la strate markovienne `RealizabilityClass2 sig`. -/
theorem zero_phaseObstruction_iff_zero_hiddenModeDimension
    {S : SpectralEvolutionSystem}
    [NormedAddCommGroup S.State] [NormedSpace ℝ S.State] [Fintype S.Mode]
    {G : AbstractSpectralGenerator S} {sig : AdmissibleDissipativeSignature}
    (B : SpectralPhaseDiscretizationBridge G sig) :
    smoothPhaseObstructionDimension G = (0 : ℕ) ↔
      hiddenModeDimension sig = (0 : ℕ) := by
  have h0_G : smoothPhaseObstructionDimension G = (0 : ℕ) ↔ IsSpectrallyClosed G := by
    constructor
    · intro h0
      unfold smoothPhaseObstructionDimension at h0
      by_cases hex : ∃ d : ℕ, HasSmoothPhaseClosureOfDimension G d
      · rw [dite_eq_left hex] at h0
        have hf0 : @Nat.find _ (Classical.decPred _) hex = 0 := WithTop.coe_inj.mp h0
        have hc0 : HasSmoothPhaseClosureOfDimension G 0 := by
          rw [← hf0]; exact @Nat.find_spec _ (Classical.decPred _) hex
        obtain ⟨θ, L, _, _, h_fac⟩ := hc0
        intro u v huv ψ
        have hθ : θ u = θ v := funext (fun i => Fin.elim0 i)
        have hμ : toSpectralDistribution u = toSpectralDistribution v := Quotient.sound huv
        rw [h_fac u ψ, h_fac v ψ, hθ, hμ]
      · rw [dite_eq_right hex] at h0
        simp at h0
    · intro h_cl
      obtain ⟨L, h_fac⟩ := (spectrallyClosed_iff_factors_through_spectralDistribution G).mp h_cl
      have hc0 : HasSmoothPhaseClosureOfDimension G 0 :=
        ⟨fun _ => Fin.elim0, fun μ _ ψ => L μ ψ,
         differentiable_pi.mpr (fun i => Fin.elim0 i),
         fun _ _ => differentiable_const _,
         fun u ψ => h_fac u ψ⟩
      unfold smoothPhaseObstructionDimension
      have hex : ∃ d : ℕ, HasSmoothPhaseClosureOfDimension G d := ⟨0, hc0⟩
      rw [dite_eq_left hex]
      have h_le : @Nat.find _ (Classical.decPred _) hex ≤ 0 :=
        @Nat.find_min' _ (Classical.decPred _) hex 0 hc0
      exact WithTop.coe_inj.mpr (Nat.eq_zero_of_le_zero h_le)
  rw [h0_G, B.closedPhaseIffClass2, ← hiddenModeDimension_eq_zero_iff sig]

/-- Théorème 2 (Inégalité Fondamentale de Pont : `hiddenModeDimension sig ≤ H_{C¹}(G)`) :
    Le nombre minimal de modes cachés requis pour refermer la dynamique discrète
    ne peut jamais excéder l'invariant d'obstruction de phase différentiable `H_{C¹}(G)`. -/
theorem hiddenModeDimension_le_smoothPhaseObstructionDimension
    {S : SpectralEvolutionSystem}
    [NormedAddCommGroup S.State] [NormedSpace ℝ S.State] [Fintype S.Mode]
    {G : AbstractSpectralGenerator S} {sig : AdmissibleDissipativeSignature}
    (B : SpectralPhaseDiscretizationBridge G sig) :
    hiddenModeDimension sig ≤ smoothPhaseObstructionDimension G := by
  unfold smoothPhaseObstructionDimension
  by_cases hex_G : ∃ d : ℕ, HasSmoothPhaseClosureOfDimension G d
  · rw [dite_eq_left hex_G]
    set d := @Nat.find _ (Classical.decPred _) hex_G
    have hd_G : HasSmoothPhaseClosureOfDimension G d :=
      @Nat.find_spec _ (Classical.decPred _) hex_G
    have hd_sig : HasHiddenModeAutonomousCompletion sig d :=
      B.phaseClosureImpliesHiddenCompletion d hd_G
    unfold hiddenModeDimension
    have hex_sig : ∃ k : ℕ, HasHiddenModeAutonomousCompletion sig k := ⟨d, hd_sig⟩
    rw [dite_eq_left hex_sig]
    exact WithTop.coe_le_coe.mpr (@Nat.find_min' _ (Classical.decPred _) hex_sig d hd_sig)
  · rw [dite_eq_right hex_G]
    exact le_top

/-- Théorème 3 (Finitude de la Mémoire Cachée sous Fermeture de Phase Finie) :
    Si l'invariant d'obstruction de phase `H_{C¹}(G)` est fini (`H_{C¹}(G) ≠ ⊤`), alors
    la signature discrète associée possède une dimension de modes cachés finie. -/
theorem finite_hiddenModeDimension_of_finite_phaseObstruction
    {S : SpectralEvolutionSystem}
    [NormedAddCommGroup S.State] [NormedSpace ℝ S.State] [Fintype S.Mode]
    {G : AbstractSpectralGenerator S} {sig : AdmissibleDissipativeSignature}
    (B : SpectralPhaseDiscretizationBridge G sig)
    (h_fin : smoothPhaseObstructionDimension G ≠ ⊤) :
    hiddenModeDimension sig ≠ ⊤ := by
  have h_le := hiddenModeDimension_le_smoothPhaseObstructionDimension B
  intro h_top
  rw [h_top] at h_le
  exact h_fin (top_unique h_le)

/-- Théorème 4 (Identification Exacte des Deux Invariants sur un Témoin Non Trivial) :
    Lorsque `H_{C¹}(G) = 1` (cas d'une triade résonante ou de Burgers visqueux à 3 modes)
    et que la signature discrète observée présente une obstruction de mémoire non nulle
    (`¬ RealizabilityClass2 sig`), les deux invariants coïncident exactement :
      `hiddenModeDimension sig = 1 = H_{C¹}(G)`. -/
theorem exact_rank_one_bridge_identity
    {S : SpectralEvolutionSystem}
    [NormedAddCommGroup S.State] [NormedSpace ℝ S.State] [Fintype S.Mode]
    {G : AbstractSpectralGenerator S} {sig : AdmissibleDissipativeSignature}
    (B : SpectralPhaseDiscretizationBridge G sig)
    (h_H1 : smoothPhaseObstructionDimension G = (1 : ℕ))
    (h_not_c2 : ¬ RealizabilityClass2 sig) :
    hiddenModeDimension sig = (1 : ℕ) ∧
    hiddenModeDimension sig = smoothPhaseObstructionDimension G := by
  have h_le : hiddenModeDimension sig ≤ (1 : ℕ) := by
    rw [← h_H1]
    exact hiddenModeDimension_le_smoothPhaseObstructionDimension B
  have h_ne0 : hiddenModeDimension sig ≠ (0 : ℕ) := by
    intro h0
    exact h_not_c2 ((hiddenModeDimension_eq_zero_iff sig).mp h0)
  cases h_dim : hiddenModeDimension sig with
  | top =>
    rw [h_dim] at h_le
    exact absurd h_le (by decide)
  | coe d =>
    rw [h_dim] at h_le h_ne0
    have hd_le : d ≤ 1 := WithTop.coe_le_coe.mp h_le
    have hd_ne0 : d ≠ 0 := fun h => h_ne0 (by rw [h]; rfl)
    have hd_eq : d = 1 := by omega
    rw [hd_eq, h_H1]
    exact ⟨rfl, rfl⟩

#print axioms zero_phaseObstruction_iff_zero_hiddenModeDimension
#print axioms hiddenModeDimension_le_smoothPhaseObstructionDimension
#print axioms finite_hiddenModeDimension_of_finite_phaseObstruction
#print axioms exact_rank_one_bridge_identity

end MCDS.PhaseObstructionHiddenModesBridge

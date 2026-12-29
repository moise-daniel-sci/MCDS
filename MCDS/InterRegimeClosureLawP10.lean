import MCDS.EDP079DynamicalBaryoDerivationP10

/-! # Loi Inter-Régimes des Fermetures dans les Systèmes Cohérents

Formalisation du cadre de [doi:10.5281/zenodo.20591908](https://doi.org/10.5281/zenodo.20591908) :
un système cohérent `(X, Φ, I)` sélectionne des états stationnaires stables
(**fermetures / closures**) caractérisés par :
1. stationnarité (`step x = x`),
2. invariance sous itération (`step^[n] x = x`),
3. saturation d'un invariant (`I x = I_cap`).

Les régimes physiques, nucléaires et cosmologiques apparaissent comme des classes
de fermetures reliées par des transitions inter-régimes `InterRegimeTransition`.
-/

namespace EDP079

/-- Système cohérent abstrait `(State, step, I, I_cap)`. -/
structure CoherentSystem where
  State : Type
  step : State → State
  I : State → ℝ
  I_cap : ℝ

/-- Un état `x` est une **fermeture** (*closure*) de `S` s'il est stationnaire,
dynamiquement invariant et sature l'invariant `S.I` à `S.I_cap`. -/
def IsClosure (S : CoherentSystem) (x : S.State) : Prop :=
  S.step x = x ∧ S.I x = S.I_cap

/-- Deux fermetures appartiennent à la même **classe de régime** lorsqu'elles
saturent le même invariant. -/
def SameRegimeClass (S : CoherentSystem) (x y : S.State) : Prop :=
  IsClosure S x ∧ IsClosure S y ∧ S.I x = S.I y

/-- Transition inter-régimes transmettant l'invariant saturé d'un régime `S₁`
comme paramètre d'entrée d'un régime `S₂`. -/
structure InterRegimeTransition (S₁ S₂ : CoherentSystem) where
  transfer : S₁.State → S₂.State
  preserves_closure : ∀ x, IsClosure S₁ x → IsClosure S₂ (transfer x)
  coupling_law : ℝ → ℝ
  coupling_exact : ∀ x, IsClosure S₁ x → S₂.I (transfer x) = coupling_law (S₁.I x)

theorem closure_stationary_and_saturated
    (S : CoherentSystem) {x : S.State} (hx : IsClosure S x) (n : ℕ) :
    (S.step^[n]) x = x ∧ S.I ((S.step^[n]) x) = S.I_cap := by
  have h_iter : ∀ m : ℕ, (S.step^[m]) x = x := by
    intro m
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, hx.1]
  have hn := h_iter n
  refine ⟨hn, ?_⟩
  rw [hn]
  exact hx.2

theorem inter_regime_transition_preserves_chain
    {S₁ S₂ : CoherentSystem} (T : InterRegimeTransition S₁ S₂)
    {x₁ : S₁.State} (hx₁ : IsClosure S₁ x₁) :
    IsClosure S₂ (T.transfer x₁) ∧
      S₂.I (T.transfer x₁) = T.coupling_law S₁.I_cap := by
  refine ⟨T.preserves_closure x₁ hx₁, ?_⟩
  rw [T.coupling_exact x₁ hx₁, hx₁.2]

/-- Instanciation 1 : Système cohérent d'un soliton topologique saturant la borne
de Bogomolny (`energy = c_top * |(Q_top : ℝ)| / ell_UV`). -/
noncomputable def solitonClosureSystem (c_top ell_UV : ℝ) (Q_top : ℤ) : CoherentSystem where
  State := Unit
  step _ := ()
  I _ := c_top * |(Q_top : ℝ)| / ell_UV
  I_cap := c_top * |(Q_top : ℝ)| / ell_UV

theorem soliton_bogomolny_is_closure
    {c_top ell_UV : ℝ} {Q_top : ℤ}
    (hc : 0 < c_top) (hell : 0 < ell_UV) (hQ : Q_top ≠ 0) :
    IsClosure (solitonClosureSystem c_top ell_UV Q_top) () ∧
      0 < (solitonClosureSystem c_top ell_UV Q_top).I () := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  have hQ_real : (Q_top : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hQ
  have hQ_abs : 0 < |(Q_top : ℝ)| := abs_pos.mpr hQ_real
  dsimp [solitonClosureSystem]
  positivity

/-- Instanciation 2 : Transition inter-régimes entre la sélection dynamique
(`λ_mat = δ_conv - γ_eff > 0`) et la cascade complète d'assemblage de la matière. -/
theorem dynamical_closure_feeds_matter_cascade
    {γ_eff δ_conv : ℝ} (hγ : 0 < γ_eff) (hδ : γ_eff < δ_conv)
    (M : MatterAssemblyCascade) (h_feed : M.eps_conv = lambdaMat γ_eff δ_conv) :
    let S_dyn : CoherentSystem :=
      { State := Unit
        step := fun _ => ()
        I := fun _ => lambdaMat γ_eff δ_conv
        I_cap := lambdaMat γ_eff δ_conv }
    let S_eta : CoherentSystem :=
      { State := Unit
        step := fun _ => ()
        I := fun _ => (runCanonicalBaryoChain M.eps_conv M.Q_quark M.f_freeze M.g_star).finalEtaB
        I_cap := abInitioEtaB (lambdaMat γ_eff δ_conv) M.f_freeze M.g_star }
    IsClosure S_dyn () ∧
      IsClosure S_eta () ∧
      0 < S_eta.I () := by
  have h_all := dynamical_selection_feeds_matter_cascade hγ hδ M h_feed
  refine ⟨⟨rfl, rfl⟩, ⟨rfl, ?_⟩, h_all.2.2.1.1⟩
  dsimp [runCanonicalBaryoChain, step1_openWindow, step2_convectiveBias,
    step3_asymmetricCompression, step4_topologicalFreeze, initialCosmicBaryoState]
  rw [h_feed]

/-- Instanciation 3 : Fermeture des nombres magiques nucléaires
`[2, 8, 20, 28, 50, 82, 126]` comme sommes cumulées des capacités de couches. -/
def nuclearShellCapacities : List ℕ :=
  [2, 6, 12, 8, 22, 32, 44]

def nuclearMagicNumbers : List ℕ :=
  [2, 8, 20, 28, 50, 82, 126]

theorem nuclear_magic_numbers_from_shell_closures :
    (nuclearShellCapacities.scanl (· + ·) 0).tail = nuclearMagicNumbers := by
  decide

#print axioms closure_stationary_and_saturated
#print axioms inter_regime_transition_preserves_chain
#print axioms soliton_bogomolny_is_closure
#print axioms dynamical_closure_feeds_matter_cascade
#print axioms nuclear_magic_numbers_from_shell_closures

end EDP079

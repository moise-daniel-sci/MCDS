import MCDS.EDP079MatterAssemblyAndHomochiralityP10

/-! # Dérivation dynamique de l'extinction asymétrique depuis l'EDP 079

Ce module dérive dynamiquement la séparation matière/antimatière à partir des
taux effectifs de croissance/décroissance de l'EDP 079 sous dissipation `γ_eff > 0`
et brisure convective `δ_conv > 0` :
- `lambdaMat γ_eff δ_conv = δ_conv - γ_eff`
- `lambdaAnti γ_eff δ_conv = -δ_conv - γ_eff`

Il certifie :
1. `convective_window_selects_matter_and_kills_antimatter` : pour `δ_conv > γ_eff > 0`,
   la branche matière est amplifiée (`λ_mat > 0`) et la branche antimatière est
   sur-amortie (`λ_anti < -γ_eff < 0`).
2. `dynamical_extinction_envelope_bound` : au-delà du temps critique
   `t_ext = log(E₀ / ε_cut) / (δ_conv + γ_eff)`, l'enveloppe exponentielle de
   l'antimatière passe sous tout seuil `ε_cut > 0`.
3. `dynamical_selection_feeds_matter_cascade` : relie cette sélection dynamique
   aux 4 paliers de `MatterAssemblyCascade`.
-/

namespace EDP079

/-- Taux effectif de la branche matière : `λ_mat = δ_conv - γ_eff`. -/
def lambdaMat (γ_eff δ_conv : ℝ) : ℝ :=
  δ_conv - γ_eff

/-- Taux effectif de la branche antimatière : `λ_anti = -δ_conv - γ_eff`. -/
def lambdaAnti (γ_eff δ_conv : ℝ) : ℝ :=
  -δ_conv - γ_eff

/-- Sélection dynamique spontanée dans la fenêtre convective (`δ_conv > γ_eff > 0`) :
`λ_mat > 0` (amplification de la matière) et `λ_anti < -γ_eff < 0`
(sur-amortissement strict de l'antimatière). -/
theorem convective_window_selects_matter_and_kills_antimatter
    {γ_eff δ_conv : ℝ} (hγ : 0 < γ_eff) (hδ : γ_eff < δ_conv) :
    0 < lambdaMat γ_eff δ_conv ∧
      lambdaAnti γ_eff δ_conv < -γ_eff ∧ -γ_eff < 0 := by
  unfold lambdaMat lambdaAnti
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Borne d'extinction dynamique : pour `t ≥ log(E₀ / ε_cut) / (δ_conv + γ_eff)`,
l'enveloppe exponentielle de la branche antimatière reste sous `ε_cut`. -/
theorem dynamical_extinction_envelope_bound
    {γ_eff δ_conv E₀ ε_cut t : ℝ}
    (hγ : 0 < γ_eff) (hδ : 0 < δ_conv) (hE₀ : 0 < E₀) (hε : 0 < ε_cut)
    (ht : Real.log (E₀ / ε_cut) / (δ_conv + γ_eff) ≤ t) :
    E₀ * Real.exp (lambdaAnti γ_eff δ_conv * t) ≤ ε_cut := by
  unfold lambdaAnti
  have hsum : 0 < δ_conv + γ_eff := by linarith
  have hmul : Real.log (E₀ / ε_cut) ≤ t * (δ_conv + γ_eff) :=
    (div_le_iff₀ hsum).mp ht
  have hneg : (-δ_conv - γ_eff) * t ≤ -Real.log (E₀ / ε_cut) := by
    linarith
  have h_log_inv : -Real.log (E₀ / ε_cut) = Real.log (ε_cut / E₀) := by
    rw [Real.log_div (ne_of_gt hE₀) (ne_of_gt hε),
        Real.log_div (ne_of_gt hε) (ne_of_gt hE₀)]
    ring
  rw [h_log_inv] at hneg
  have hexp : Real.exp ((-δ_conv - γ_eff) * t) ≤ ε_cut / E₀ := by
    calc
      Real.exp ((-δ_conv - γ_eff) * t) ≤ Real.exp (Real.log (ε_cut / E₀)) :=
        Real.exp_le_exp.mpr hneg
      _ = ε_cut / E₀ := Real.exp_log (div_pos hε hE₀)
  have hprod := mul_le_mul_of_nonneg_left hexp hE₀.le
  have h_cancel : E₀ * (ε_cut / E₀) = ε_cut := by
    field_simp [ne_of_gt hE₀]
  linarith

/-- Connexion directe entre la sélection dynamique de fenêtre critique
et la cascade complète d'assemblage de la matière (`MatterAssemblyCascade`). -/
theorem dynamical_selection_feeds_matter_cascade
    {γ_eff δ_conv : ℝ} (hγ : 0 < γ_eff) (hδ : γ_eff < δ_conv)
    (M : MatterAssemblyCascade) (_h_feed : M.eps_conv = lambdaMat γ_eff δ_conv) :
    0 < lambdaMat γ_eff δ_conv ∧
      lambdaAnti γ_eff δ_conv < 0 ∧
      (let s1 := runCanonicalBaryoChain M.eps_conv M.Q_quark M.f_freeze M.g_star
       0 < s1.finalEtaB ∧ s1.antiExtinct = true) ∧
      (0 < M.c_top * |((3 * M.Q_quark : ℤ) : ℝ)| / M.ell_UV ∧ 0 < M.E_nucleon) ∧
      (0 < bbnHeliumMassFraction M.x_n ∧ bbnHeliumMassFraction M.x_n < 1) ∧
      (let s4 := runCanonicalBaryoChain M.eps_chiral M.Q_chiral M.f_chiral M.g_chiral
       0 < s4.finalEtaB ∧ s4.antiExtinct = true ∧
       Finite (SpectralEvolutionSystem.MinimalMachineState M.Sig_D)) := by
  have h_dyn := convective_window_selects_matter_and_kills_antimatter hγ hδ
  have h_cas := matter_assembly_cascade_certified M
  have h_mat_pos : 0 < lambdaMat γ_eff δ_conv := h_dyn.1
  have h_anti_neg : lambdaAnti γ_eff δ_conv < 0 := lt_trans h_dyn.2.1 h_dyn.2.2
  exact ⟨h_mat_pos, h_anti_neg, h_cas.1, h_cas.2.1, h_cas.2.2.1, h_cas.2.2.2⟩

#print axioms lambdaMat
#print axioms lambdaAnti
#print axioms convective_window_selects_matter_and_kills_antimatter
#print axioms dynamical_extinction_envelope_bound
#print axioms dynamical_selection_feeds_matter_cascade

end EDP079

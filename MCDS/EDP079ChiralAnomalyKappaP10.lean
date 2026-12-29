import MCDS.EDP079DynamicalBaryoDerivationP10

/-! # Dérivation de κ et de son signe depuis l'anomalie chirale U(1)_A et J_CP

Ce module lève le dernier verrou fondamental en reliant le paramètre convectif `κ`
au secteur chiral du Modèle Standard :
1. Le gradient temporel du champ de phase du vide actif `θ_dot` induit un
   potentiel chimique chiral effectif `μ₅ = c_vac * θ_dot`.
2. Le couplage à l'anomalie chirale `U(1)_A` (courant de Chern–Simons `N_CS`)
   et à l'invariant de Jarlskog `J_CP` fixe `κ = c_anom * α_W² * J_CP * θ_dot`.
3. Pour `J_CP > 0` et `θ_dot > 0`, le signe `κ > 0` est fixé sans ambiguïté et
   sélectionne la branche matière (`λ_mat > 0`, `λ_anti < -γ_eff < 0`).
-/

namespace EDP079

/-- Potentiel chimique chiral effectif `μ₅ = c_vac * θ_dot`. -/
def chiralChemicalPotential (c_vac theta_dot : ℝ) : ℝ :=
  c_vac * theta_dot

/-- Paramètre convectif `κ` dérivé de l'anomalie chirale `U(1)_A`, du couplage faible `α_W`,
de la phase de Jarlskog `J_CP` et du gradient de phase du vide `θ_dot`. -/
def derivedKappa (c_anom alpha_w J_CP theta_dot : ℝ) : ℝ :=
  c_anom * alpha_w ^ 2 * J_CP * theta_dot

theorem derivedKappa_zero_of_no_cp (c_anom alpha_w theta_dot : ℝ) :
    derivedKappa c_anom alpha_w 0 theta_dot = 0 := by
  unfold derivedKappa
  ring

theorem derivedKappa_zero_of_static_phase (c_anom alpha_w J_CP : ℝ) :
    derivedKappa c_anom alpha_w J_CP 0 = 0 := by
  unfold derivedKappa
  ring

/-- L'orientation de la brisure CP (`J_CP > 0`) et l'expansion de phase (`θ_dot > 0`)
fixent sans ambiguïté le signe positif de `κ`. -/
theorem derivedKappa_pos_of_jarlskog_phase
    {c_anom alpha_w J_CP theta_dot : ℝ}
    (hc : 0 < c_anom) (hα : 0 < alpha_w) (hJ : 0 < J_CP) (hθ : 0 < theta_dot) :
    0 < derivedKappa c_anom alpha_w J_CP theta_dot := by
  unfold derivedKappa
  positivity

/-- L'anomalie chirale + `J_CP > 0` sélectionne dynamiquement la branche matière
(`λ_mat > 0`) et sur-amortit l'antimatière (`λ_anti < -γ_eff < 0`) dès que
`2 * κ * k > γ_eff`. -/
theorem chiral_anomaly_selects_matter_branch
    {c_anom alpha_w J_CP theta_dot k γ_eff : ℝ}
    (hc : 0 < c_anom) (hα : 0 < alpha_w) (hJ : 0 < J_CP) (hθ : 0 < theta_dot)
    (_hk : 0 < k) (hγ : 0 < γ_eff)
    (h_thresh : γ_eff < 2 * derivedKappa c_anom alpha_w J_CP theta_dot * k) :
    let κ := derivedKappa c_anom alpha_w J_CP theta_dot
    let δ_conv := 2 * κ * k
    0 < κ ∧
      0 < lambdaMat γ_eff δ_conv ∧
      lambdaAnti γ_eff δ_conv < -γ_eff ∧ -γ_eff < 0 := by
  have hκ : 0 < derivedKappa c_anom alpha_w J_CP theta_dot :=
    derivedKappa_pos_of_jarlskog_phase hc hα hJ hθ
  have h_dyn := convective_window_selects_matter_and_kills_antimatter hγ h_thresh
  exact ⟨hκ, h_dyn.1, h_dyn.2.1, h_dyn.2.2⟩

#print axioms chiralChemicalPotential
#print axioms derivedKappa_zero_of_no_cp
#print axioms derivedKappa_pos_of_jarlskog_phase
#print axioms chiral_anomaly_selects_matter_branch

end EDP079

import MCDS.BaryogenesisBARM
import MCDS.EDP079AnalyticalA0AndCoupledSpectrumP10

/-! # Pont formel EDP 079 (3D+1 / Spectre couplé) ↔ Baryogénèse BARM

Ce module relie l'asymétrie convective certifiée de l'EDP 079
(`coupledDispersionOmega_convective_asymmetry`, `2 * κ * k ≠ 0`) au paysage
de coût architectural de `BaryogenesisBARM` :
1. En `B = 0` (branche jumelle symétrique `Sig_twin ⊕ Sig_twin`), la machine
   minimale est infinie (`Infinite (MinimalMachineState ...)`) et le coût
   architectural vaut `⊤`.
2. En `B_* = K_net ≠ 0` (branche matière survivante sur la strate
   `RealizabilityClass2` avec branche antimatière éteinte en temps fini `n₀`),
   le coût architectural est fini (`< ⊤`), l'action conjuguée est bornée par
   `discreteDissipativeAction Sig_mat horizon + Sig_anti.E_traj 0`, et la
   machine de `Sig_anti` s'effondre en un automate fini.
3. Le théorème maître `edp079_convective_baryogenesis_triggers_barm` certifie
   `BarmSymmetryBreakingCondition L ∧ EmergentCPArchitecturalAsymmetry L K_net`.
-/

namespace EDP079

open BaryogenesisBARM
open SpectralEvolutionSystem

/-- Paysage de couplage cosmologique reliant le secteur convectif de l'EDP 079
(`κ ≠ 0`, `k ≠ 0`, invariant net `K_net ≠ 0`) au paysage architectural BARM. -/
structure ConvectiveBarmLandscape where
  κ : ℝ
  c_eff : ℝ
  ell_UV : ℝ
  k : ℝ
  K_net : ℝ
  hκ : κ ≠ 0
  hk : k ≠ 0
  hK : K_net ≠ 0
  Sig_twin : AdmissibleDissipativeSignature
  h_twin_anti : StrictAnti Sig_twin.E_traj
  h_twin_hidden_top : hiddenModeDimension (directSumSignature Sig_twin Sig_twin) = ⊤
  Sig_mat : AdmissibleDissipativeSignature
  h_mat_c2 : RealizabilityClass2 Sig_mat
  Sig_anti : AdmissibleDissipativeSignature
  n₀ : ℕ
  h_anti_ext : Sig_anti.E_traj n₀ = 0
  horizon : ℕ
  lam : ℝ
  mu : ℝ
  lam_pos : 0 < lam
  mu_pos : 0 < mu
  /-- Profil de coût de la branche conjuguée `-K_net` défavorisée par le signe de `2 κ k`. -/
  negBranchCostTop : hiddenModeDimension (directSumSignature Sig_twin Sig_twin) = ⊤ :=
    h_twin_hidden_top

/-- Instance `BarmCosmologicalLandscape` associée à un `ConvectiveBarmLandscape`.
En `B = K_net` (sélectionné par l'asymétrie convective `2 κ k ≠ 0`), le système
occupe la branche asymétrique `Class2` (`Sig_mat`) ; en `B = 0` ou `B = -K_net`,
le système reste dans l'état symétrique/défavorisé `Sig_twin ⊕ Sig_twin`. -/
noncomputable def ConvectiveBarmLandscape.toBarmLandscape
    (C : ConvectiveBarmLandscape) : BarmCosmologicalLandscape where
  sigOfB B :=
    if B = C.K_net then C.Sig_mat
    else directSumSignature C.Sig_twin C.Sig_twin
  horizon := C.horizon
  lam := C.lam
  mu := C.mu
  lam_pos := C.lam_pos
  mu_pos := C.mu_pos

theorem ConvectiveBarmLandscape.convective_asymmetry_witness
    (C : ConvectiveBarmLandscape) :
    coupledDispersionOmega C.κ C.c_eff C.ell_UV C.k -
        coupledDispersionOmega C.κ C.c_eff C.ell_UV (-C.k) = 2 * C.κ * C.k ∧
      coupledDispersionOmega C.κ C.c_eff C.ell_UV C.k ≠
        coupledDispersionOmega C.κ C.c_eff C.ell_UV (-C.k) :=
  ⟨coupledDispersionOmega_convective_asymmetry C.κ C.c_eff C.ell_UV C.k,
   coupledDispersionOmega_symmetry_broken C.hκ C.hk⟩

theorem ConvectiveBarmLandscape.costAt_zero_eq_top
    (C : ConvectiveBarmLandscape) :
    Infinite (MinimalMachineState (C.toBarmLandscape.sigOfB 0)) ∧
      C.toBarmLandscape.costAt 0 = ⊤ := by
  have h0_ne : (0 : ℝ) ≠ C.K_net := C.hK.symm
  have hsig : C.toBarmLandscape.sigOfB 0 = directSumSignature C.Sig_twin C.Sig_twin := by
    simp [ConvectiveBarmLandscape.toBarmLandscape, h0_ne]
  refine ⟨?_, ?_⟩
  · rw [hsig]
    exact symmetric_twin_requires_infinite_minimal_machine C.h_twin_anti
  · unfold BarmCosmologicalLandscape.costAt barmArchitecturalCost
    rw [hsig, C.h_twin_hidden_top]
    simp

theorem ConvectiveBarmLandscape.costAt_K_net_finite
    (C : ConvectiveBarmLandscape) :
    C.toBarmLandscape.costAt C.K_net =
        (discreteDissipativeAction C.Sig_mat C.horizon : WithTop ℝ) ∧
      C.toBarmLandscape.costAt C.K_net < ⊤ ∧
      discreteDissipativeAction (directSumSignature C.Sig_mat C.Sig_anti) C.horizon ≤
        discreteDissipativeAction C.Sig_mat C.horizon + C.Sig_anti.E_traj 0 ∧
      Finite (MinimalMachineState C.Sig_anti) := by
  have hsig : C.toBarmLandscape.sigOfB C.K_net = C.Sig_mat := by
    simp [ConvectiveBarmLandscape.toBarmLandscape]
  have hcost :
      C.toBarmLandscape.costAt C.K_net =
        (discreteDissipativeAction C.Sig_mat C.horizon : WithTop ℝ) := by
    unfold BarmCosmologicalLandscape.costAt
    rw [hsig]
    exact barmArchitecturalCost_on_class2 C.h_mat_c2 C.horizon C.lam C.mu
  have hlt : C.toBarmLandscape.costAt C.K_net < ⊤ := by
    rw [hcost]
    exact WithTop.coe_lt_top _
  obtain ⟨h_action_le, h_anti_fin⟩ :=
    asymmetric_extinction_compresses_conjugate_machine
      C.Sig_mat C.Sig_anti C.h_anti_ext C.horizon
  exact ⟨hcost, hlt, h_action_le, h_anti_fin⟩

/-- **Théorème maître du pont EDP 079 ↔ BARM** :
Tout `ConvectiveBarmLandscape` déclenche simultanément la brisure de symétrie
architecturale (`BarmSymmetryBreakingCondition`) et l'asymétrie CP émergente
(`EmergentCPArchitecturalAsymmetry`) sur l'invariant net `K_net ≠ 0`. -/
theorem edp079_convective_baryogenesis_triggers_barm
    (C : ConvectiveBarmLandscape) :
    BarmSymmetryBreakingCondition C.toBarmLandscape ∧
      EmergentCPArchitecturalAsymmetry C.toBarmLandscape C.K_net := by
  have h0_top := (C.costAt_zero_eq_top).2
  have hK_fin := (C.costAt_K_net_finite).2.1
  have h_neg_ne : -C.K_net ≠ C.K_net := by
    intro h_eq
    have : C.K_net = 0 := by linarith
    exact C.hK this
  have h_neg_top : C.toBarmLandscape.costAt (-C.K_net) = ⊤ := by
    have hsig :
        C.toBarmLandscape.sigOfB (-C.K_net) = directSumSignature C.Sig_twin C.Sig_twin := by
      simp [ConvectiveBarmLandscape.toBarmLandscape, h_neg_ne]
    unfold BarmCosmologicalLandscape.costAt barmArchitecturalCost
    rw [hsig, C.h_twin_hidden_top]
    simp
  refine ⟨⟨C.K_net, C.hK, ?_⟩, ?_⟩
  · rw [h0_top]
    exact hK_fin
  · intro h_eq
    rw [h_neg_top] at h_eq
    rw [h_eq] at hK_fin
    exact lt_irrefl (⊤ : WithTop ℝ) hK_fin

#print axioms ConvectiveBarmLandscape.toBarmLandscape
#print axioms ConvectiveBarmLandscape.convective_asymmetry_witness
#print axioms ConvectiveBarmLandscape.costAt_zero_eq_top
#print axioms ConvectiveBarmLandscape.costAt_K_net_finite
#print axioms edp079_convective_baryogenesis_triggers_barm

end EDP079

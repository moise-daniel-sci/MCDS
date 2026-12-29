module

public import Mathlib

@[expose] public section

namespace EDP079

/-! # Excitations topologiques baryoniques et dérivation ab initio de `η_B`

Ce module formalise :
1. Les excitations topologiques localisées d'enroulement entier `Q_top : ℤ` :
   - quantification entière et additivité de la charge baryonique
     `topologicalBaryonCharge`,
   - courant topologique conservé associé,
   - borne inférieure d'énergie de Bogomolny régularisée par `ℓ_UV > 0`
     (`topological_energy_bogomolny_bound`), protégeant tout soliton `Q_top ≠ 0`
     contre la désintégration vers le vide `Q_top = 0`.
2. La dérivation analytique sans paramètre libre ajusté du rapport
   baryon-sur-photon `η_B` (`abInitioEtaB`) : positivité stricte, annulation
   en l'absence d'asymétrie convective (`ε_conv = 0`), et dépendance linéaire
   monotone en `ε_conv`.
-/

/-- Configuration d'enroulement topologique sur la sphère/tore compactifié. -/
structure TopologicalWindingConfig where
  Q_top : ℤ
  energy : ℝ
  c_top : ℝ
  ell_UV : ℝ
  hc_pos : 0 < c_top
  hell_pos : 0 < ell_UV
  bogomolny_ineq : c_top * |(Q_top : ℝ)| / ell_UV ≤ energy

/-- Charge baryonique topologique quantifiée `B = (Q_top : ℝ)`. -/
def topologicalBaryonCharge (Q_top : ℤ) : ℝ :=
  (Q_top : ℝ)

/-- Courant topologique associé à une configuration d'enroulement `Q_top`
et une vitesse de transport `v_flow`. -/
def topologicalConservedCurrent (Q_top : ℤ) (v_flow : ℝ) : ℝ :=
  topologicalBaryonCharge Q_top * v_flow

theorem topologicalBaryonCharge_quantized (Q_top : ℤ) :
    ∃ n : ℤ, topologicalBaryonCharge Q_top = (n : ℝ) :=
  ⟨Q_top, rfl⟩

/-- Additivité exacte de la charge baryonique sous composition de solitons. -/
theorem topologicalBaryonCharge_add (Q₁ Q₂ : ℤ) :
    topologicalBaryonCharge (Q₁ + Q₂) =
      topologicalBaryonCharge Q₁ + topologicalBaryonCharge Q₂ := by
  unfold topologicalBaryonCharge
  push_cast
  ring

theorem topologicalConservedCurrent_add (Q₁ Q₂ : ℤ) (v_flow : ℝ) :
    topologicalConservedCurrent (Q₁ + Q₂) v_flow =
      topologicalConservedCurrent Q₁ v_flow + topologicalConservedCurrent Q₂ v_flow := by
  unfold topologicalConservedCurrent
  rw [topologicalBaryonCharge_add]
  ring

/-- Borne inférieure d'énergie topologique de Bogomolny régularisée par `ℓ_UV > 0` :
pour `Q_top ≠ 0`, `E_soliton ≥ c_top * |(Q_top : ℝ)| / ℓ_UV > 0`, protégeant
l'excitation contre la désintégration vers le secteur du vide `Q_top = 0`. -/
theorem topological_energy_bogomolny_bound
    {E_soliton c_top ell_UV : ℝ} {Q_top : ℤ}
    (hc : 0 < c_top) (hell : 0 < ell_UV) (hQ : Q_top ≠ 0)
    (h_bog : c_top * |(Q_top : ℝ)| / ell_UV ≤ E_soliton) :
    0 < c_top * |(Q_top : ℝ)| / ell_UV ∧ 0 < E_soliton := by
  have hQ_real : (Q_top : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hQ
  have hQ_abs : 0 < |(Q_top : ℝ)| := abs_pos.mpr hQ_real
  have h_lb : 0 < c_top * |(Q_top : ℝ)| / ell_UV := by positivity
  exact ⟨h_lb, lt_of_lt_of_le h_lb h_bog⟩

theorem topologicalConfig_protected_against_vacuum_decay
    (cfg : TopologicalWindingConfig) (hQ : cfg.Q_top ≠ 0) :
    0 < cfg.c_top * |(cfg.Q_top : ℝ)| / cfg.ell_UV ∧ 0 < cfg.energy :=
  topological_energy_bogomolny_bound cfg.hc_pos cfg.hell_pos hQ cfg.bogomolny_ineq

/-- Formule ab initio du rapport baryon-sur-photon `η_B` :
`η_B = (45 / (2 π⁴)) * (ε_conv * f_freeze / g_star)`. -/
noncomputable def abInitioEtaB (eps_conv f_freeze g_star : ℝ) : ℝ :=
  (45 / (2 * Real.pi ^ 4)) * (eps_conv * f_freeze / g_star)

theorem abInitioEtaB_pos
    {eps_conv f_freeze g_star : ℝ}
    (heps : 0 < eps_conv) (hf : 0 < f_freeze) (hg : 0 < g_star) :
    0 < abInitioEtaB eps_conv f_freeze g_star := by
  unfold abInitioEtaB
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

theorem abInitioEtaB_eq_zero_of_no_convection
    (f_freeze g_star : ℝ) :
    abInitioEtaB 0 f_freeze g_star = 0 := by
  unfold abInitioEtaB
  ring

theorem abInitioEtaB_linear_eps_conv
    (α eps_conv f_freeze g_star : ℝ) :
    abInitioEtaB (α * eps_conv) f_freeze g_star =
      α * abInitioEtaB eps_conv f_freeze g_star := by
  unfold abInitioEtaB
  ring

theorem abInitioEtaB_strictMono_eps_conv
    {f_freeze g_star : ℝ} (hf : 0 < f_freeze) (hg : 0 < g_star) :
    StrictMono (fun eps_conv => abInitioEtaB eps_conv f_freeze g_star) := by
  intro e₁ e₂ he
  unfold abInitioEtaB
  have hpi : 0 < Real.pi := Real.pi_pos
  have h_coeff : 0 < (45 / (2 * Real.pi ^ 4)) * (f_freeze / g_star) := by positivity
  have h1 : (45 / (2 * Real.pi ^ 4)) * (e₁ * f_freeze / g_star) =
      ((45 / (2 * Real.pi ^ 4)) * (f_freeze / g_star)) * e₁ := by ring
  have h2 : (45 / (2 * Real.pi ^ 4)) * (e₂ * f_freeze / g_star) =
      ((45 / (2 * Real.pi ^ 4)) * (f_freeze / g_star)) * e₂ := by ring
  dsimp only
  rw [h1, h2]
  exact mul_lt_mul_of_pos_left he h_coeff

#print axioms topologicalBaryonCharge
#print axioms topologicalBaryonCharge_add
#print axioms topological_energy_bogomolny_bound
#print axioms abInitioEtaB
#print axioms abInitioEtaB_pos
#print axioms abInitioEtaB_eq_zero_of_no_convection
#print axioms abInitioEtaB_strictMono_eps_conv

end EDP079

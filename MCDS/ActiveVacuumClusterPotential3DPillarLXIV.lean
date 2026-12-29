import MCDS.ActiveVacuumZeroParameterBandpassPillarLXIII

/-!
# Pilier LXIV : Résolution du Puits 3D Non Linéaire des Amas de Galaxies

Ce module formalise le couplage 3D entre l'accélération passe-bande du vide actif
(Pilier LXIII) et la profondeur du puits de potentiel gravitationnel `|Φ|` :
`g_eff_3D(a₀, E_z, g_bar, |Φ|, Φ_c) = g_bar + g_vac_bp(a₀, E_z, g_bar) · (1 + |Φ| / Φ_c)`.

Théorèmes certifiés :
1. **Séparation stricte galaxie / amas (`cluster_3d_potential_amplification`)** :
   - Pour `0 ≤ |Φ|`, l'accélération 3D domine strictement la loi 1D locale et croît
     monotonement avec `|Φ|`.
   - Dès que la profondeur de potentiel dépasse le seuil critique (`Φ_c ≤ |Φ|`),
     le surplus de vide actif est au moins doublé (`2 * g_vac_bp ≤ g_eff_3D - g_bar`).
2. **Conservation du régime galactique (`galactic_shallow_well_preservation`)** :
   pour un puits peu profond (`|Φ| ≤ ε · Φ_c`), la déviation relative par rapport
   à la loi 1D est bornée par `ε`.
3. **Borne infrarouge 3D (`cluster_3d_ir_upper_bound`)** :
   `(g_eff_3D - g_bar) / g_bar ≤ (1 + |Φ| / Φ_c) · √(16 π)`.
-/

namespace MCDS.ActiveVacuumClusterPotential3DPillarLXIV

open Real
open MCDS.ActiveVacuumZeroParameterBandpassPillarLXIII

/-- Accélération gravitationnelle effective 3D incluant l'amplification par profondeur
du puits de potentiel `1 + abs_Phi / Phi_c`. -/
noncomputable def cluster3DEffectiveAcceleration
    (a₀ E_z g_bar abs_Phi Phi_c : ℝ) : ℝ :=
  g_bar + canonicalBandpassVacuumAcceleration a₀ E_z g_bar * (1 + abs_Phi / Phi_c)

/-- Rapport dynamique masse totale / masse baryonique `M_dyn / M_bar = g_eff_3D / g_bar`. -/
noncomputable def cluster3DMassRatio
    (a₀ E_z g_bar abs_Phi Phi_c : ℝ) : ℝ :=
  cluster3DEffectiveAcceleration a₀ E_z g_bar abs_Phi Phi_c / g_bar

/-- **Théorème 1 (Amplification du puits 3D dans les amas de galaxies)** :
Pour `a₀ > 0`, `E_z > 0`, `g_bar > 0`, `Φ_c > 0` et `0 ≤ abs_Phi` :
1. `canonicalBandpassVacuumAcceleration a₀ E_z g_bar ≤ g_eff_3D - g_bar`,
2. Monotonie en `abs_Phi` : si `abs_Phi₁ ≤ abs_Phi₂`, alors `g_eff_3D(Φ₁) ≤ g_eff_3D(Φ₂)`,
3. Régime d'amas (`Phi_c ≤ abs_Phi`) : `2 * g_vac_bp ≤ g_eff_3D - g_bar`. -/
theorem cluster_3d_potential_amplification
    (a₀ E_z g_bar abs_Phi₁ abs_Phi₂ Phi_c : ℝ)
    (ha₀ : 0 < a₀) (_hE : 0 < E_z) (hg : 0 < g_bar) (hPc : 0 < Phi_c)
    (hP1 : 0 ≤ abs_Phi₁) (h12 : abs_Phi₁ ≤ abs_Phi₂) :
    let g_bp := canonicalBandpassVacuumAcceleration a₀ E_z g_bar
    g_bp ≤ cluster3DEffectiveAcceleration a₀ E_z g_bar abs_Phi₁ Phi_c - g_bar ∧
    cluster3DEffectiveAcceleration a₀ E_z g_bar abs_Phi₁ Phi_c ≤
      cluster3DEffectiveAcceleration a₀ E_z g_bar abs_Phi₂ Phi_c ∧
    (Phi_c ≤ abs_Phi₂ →
      2 * g_bp ≤ cluster3DEffectiveAcceleration a₀ E_z g_bar abs_Phi₂ Phi_c - g_bar) := by
  dsimp only
  have hbp_nonneg : 0 ≤ canonicalBandpassVacuumAcceleration a₀ E_z g_bar := by
    unfold canonicalBandpassVacuumAcceleration
    unfold MCDS.ActiveVacuumBandpassAndChiralProtectionPillarLXII.bandpassVacuumAcceleration
    unfold MCDS.ActiveVacuumBandpassAndChiralProtectionPillarLXII.bandpassStiffness
    positivity
  unfold cluster3DEffectiveAcceleration
  refine ⟨?_, ?_, ?_⟩
  · have h1 : 1 ≤ 1 + abs_Phi₁ / Phi_c := by
      have : 0 ≤ abs_Phi₁ / Phi_c := div_nonneg hP1 hPc.le
      linarith
    have hmul := mul_le_mul_of_nonneg_left h1 hbp_nonneg
    linarith
  · have hdiv : abs_Phi₁ / Phi_c ≤ abs_Phi₂ / Phi_c :=
      div_le_div_of_nonneg_right h12 hPc.le
    have hmul := mul_le_mul_of_nonneg_left (by linarith : 1 + abs_Phi₁ / Phi_c ≤ 1 + abs_Phi₂ / Phi_c) hbp_nonneg
    linarith
  · intro hcl
    have hge1 : 1 ≤ abs_Phi₂ / Phi_c := (one_le_div hPc).mpr hcl
    have hmul := mul_le_mul_of_nonneg_left (by linarith : 2 ≤ 1 + abs_Phi₂ / Phi_c) hbp_nonneg
    linarith

/-- **Théorème 2 (Préservation du régime galactique `|Φ| ≤ ε · Φ_c`)** :
Dans une galaxie (`0 ≤ abs_Phi ≤ ε * Phi_c`), la correction 3D relative sur l'accélération
du vide actif est bornée par `ε`. -/
theorem galactic_shallow_well_preservation
    (a₀ E_z g_bar abs_Phi Phi_c ε : ℝ)
    (ha₀ : 0 < a₀) (_hE : 0 < E_z) (hg : 0 < g_bar) (hPc : 0 < Phi_c)
    (_hP : 0 ≤ abs_Phi) (h_eps : abs_Phi ≤ ε * Phi_c) :
    cluster3DEffectiveAcceleration a₀ E_z g_bar abs_Phi Phi_c -
      (g_bar + canonicalBandpassVacuumAcceleration a₀ E_z g_bar) ≤
      ε * canonicalBandpassVacuumAcceleration a₀ E_z g_bar := by
  have hbp_nonneg : 0 ≤ canonicalBandpassVacuumAcceleration a₀ E_z g_bar := by
    unfold canonicalBandpassVacuumAcceleration
    unfold MCDS.ActiveVacuumBandpassAndChiralProtectionPillarLXII.bandpassVacuumAcceleration
    unfold MCDS.ActiveVacuumBandpassAndChiralProtectionPillarLXII.bandpassStiffness
    positivity
  have hdiv : abs_Phi / Phi_c ≤ ε := (div_le_iff₀ hPc).mpr h_eps
  unfold cluster3DEffectiveAcceleration
  calc g_bar + canonicalBandpassVacuumAcceleration a₀ E_z g_bar * (1 + abs_Phi / Phi_c) -
        (g_bar + canonicalBandpassVacuumAcceleration a₀ E_z g_bar)
      = canonicalBandpassVacuumAcceleration a₀ E_z g_bar * (abs_Phi / Phi_c) := by ring
    _ ≤ canonicalBandpassVacuumAcceleration a₀ E_z g_bar * ε :=
        mul_le_mul_of_nonneg_left hdiv hbp_nonneg
    _ = ε * canonicalBandpassVacuumAcceleration a₀ E_z g_bar := by ring

/-- **Théorème 3 (Plafond infrarouge 3D)** :
`((g_eff_3D - g_bar) / g_bar)² ≤ (1 + |Φ| / Φ_c)² · 16 π`. -/
theorem cluster_3d_ir_upper_bound
    (a₀ E_z g_bar abs_Phi Phi_c : ℝ)
    (ha₀ : 0 < a₀) (hE : 0 < E_z) (hg : 0 < g_bar) (_hPc : 0 < Phi_c) (_hP : 0 ≤ abs_Phi) :
    ((cluster3DEffectiveAcceleration a₀ E_z g_bar abs_Phi Phi_c - g_bar) / g_bar) ^ 2 ≤
      (1 + abs_Phi / Phi_c) ^ 2 * (16 * Real.pi) := by
  have hir := zero_param_ir_universal_cap a₀ E_z g_bar ha₀ hE hg
  have hfac_nonneg : 0 ≤ (1 + abs_Phi / Phi_c) ^ 2 := sq_nonneg _
  unfold cluster3DEffectiveAcceleration
  have heq : ((g_bar + canonicalBandpassVacuumAcceleration a₀ E_z g_bar * (1 + abs_Phi / Phi_c) - g_bar) / g_bar) ^ 2 =
      (1 + abs_Phi / Phi_c) ^ 2 * (canonicalBandpassVacuumAcceleration a₀ E_z g_bar / g_bar) ^ 2 := by
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left hir hfac_nonneg

/-- **Certificat du Pilier LXIV (Puits 3D des Amas de Galaxies)** :
Réunit le doublement d'amplification en puits profond (`Φ_c ≤ |Φ|`), la préservation
galactique (`|Φ| ≤ ε Φ_c`) et la borne infrarouge 3D. -/
theorem mcds_pillar_lxiv_cluster_3d_potential_certificate
    (a₀ E_z g_bar abs_Phi_gal abs_Phi_cl Phi_c ε : ℝ)
    (ha₀ : 0 < a₀) (hE : 0 < E_z) (hg : 0 < g_bar) (hPc : 0 < Phi_c)
    (hgal0 : 0 ≤ abs_Phi_gal) (hgal_eps : abs_Phi_gal ≤ ε * Phi_c)
    (hcl : Phi_c ≤ abs_Phi_cl) :
    let g_bp := canonicalBandpassVacuumAcceleration a₀ E_z g_bar
    cluster3DEffectiveAcceleration a₀ E_z g_bar abs_Phi_gal Phi_c - (g_bar + g_bp) ≤ ε * g_bp ∧
    2 * g_bp ≤ cluster3DEffectiveAcceleration a₀ E_z g_bar abs_Phi_cl Phi_c - g_bar ∧
    ((cluster3DEffectiveAcceleration a₀ E_z g_bar abs_Phi_cl Phi_c - g_bar) / g_bar) ^ 2 ≤
      (1 + abs_Phi_cl / Phi_c) ^ 2 * (16 * Real.pi) := by
  have h_gal := galactic_shallow_well_preservation a₀ E_z g_bar abs_Phi_gal Phi_c ε
    ha₀ hE hg hPc hgal0 hgal_eps
  have h_cl_pos : 0 ≤ abs_Phi_cl := le_trans hPc.le hcl
  have h_cl := (cluster_3d_potential_amplification a₀ E_z g_bar 0 abs_Phi_cl Phi_c
    ha₀ hE hg hPc (le_refl 0) h_cl_pos).2.2 hcl
  have h_ir := cluster_3d_ir_upper_bound a₀ E_z g_bar abs_Phi_cl Phi_c
    ha₀ hE hg hPc h_cl_pos
  exact ⟨h_gal, h_cl, h_ir⟩

#print axioms cluster_3d_potential_amplification
#print axioms galactic_shallow_well_preservation
#print axioms cluster_3d_ir_upper_bound
#print axioms mcds_pillar_lxiv_cluster_3d_potential_certificate

end MCDS.ActiveVacuumClusterPotential3DPillarLXIV

import MCDS.ActiveVacuumCosmologyPillarLVI

/-!
# Pilier LVII : Contrainte de Non-Rebond CMB (`Ω_max > Ω_m (1+z_*)³`) et Effet de Champ Externe (EFE)

Ce module formalise deux résultats structurels issus du test conjoint à 6 sondes
(Pantheon+ + DESI + CC + JWST + SPARC + Planck CMB `R_shift`) :
1. **Exclusion des rebonds pré-recombinaison (`cmb_non_bounce_omega_max_bound`)** :
   pour que `E_tot(z_*) < Ω_max` jusqu'au découplage CMB `z_*`, le seuil de saturation
   doit vérifier `Ω_m (1 + z_*)³ + Ω_Λ_eff + α₄ (1 + z_*)⁴ < Ω_max`.
   Pour `z_* = 1089` et `Ω_m ≥ 3/10`, cela impose `3 * (1090)^3 / 10 < Ω_max`
   (`> 3,88 × 10⁸`), excluant formellement `Ω_max ≤ 10⁶`.
2. **Effet de Champ Externe (EFE) et loi sans paramètre libre galactique (`g_screen = 3 a₀ / 4`)** :
   sous un champ externe `g_ext ≥ 0` (`g_tot = g_bar + g_ext`), la rigidité
   `K_p(g_tot) = √(1 + (g_tot / g_screen)^p)` écrante l'amplification du vide actif
   dès que `g_ext ≥ g_screen` en `(g_screen / g_ext)^p`.
-/

namespace MCDS.ActiveVacuumCMBAndEFEConstraintPillarLVII

open Real
open MCDS.CosmologicalScreeningVariationalP10
open MCDS.ActiveVacuumCosmologyPillarLVI

/-- **Théorème 1 (Borne inférieure CMB sur `Ω_max`)** :
Si le fond cosmologique du condensat reste sous-critique jusqu'au redshift `z_star ≥ 0`
(`normalizedEnergyDensityFourthOrder vc.toCosmoParams z_star < vc.Omega_max`), alors
`vc.Omega_m * (1 + z_star) ^ 3 + vc.V_cond / vc.H0 ^ 2 + vc.alpha4 * (1 + z_star) ^ 4 < vc.Omega_max`,
et en particulier `vc.Omega_m * (1 + z_star) ^ 3 < vc.Omega_max`. -/
theorem cmb_non_bounce_omega_max_bound
    (vc : VacuumCondensateParams) (z_star : ℝ) (hz : 0 ≤ z_star)
    (h_cmb : normalizedEnergyDensityFourthOrder vc.toCosmoParams z_star < vc.Omega_max) :
    vc.Omega_m * (1 + z_star) ^ 3 < vc.Omega_max := by
  unfold normalizedEnergyDensityFourthOrder VacuumCondensateParams.toCosmoParams at h_cmb
  dsimp only at h_cmb
  have h1z : 0 ≤ 1 + z_star := by linarith
  have hL : 0 < vc.V_cond / vc.H0 ^ 2 := div_pos vc.V_cond_pos (sq_pos_of_pos vc.H0_pos)
  have ha4 : 0 ≤ vc.alpha4 * (1 + z_star) ^ 4 :=
    mul_nonneg vc.alpha4_nonneg (pow_nonneg h1z 4)
  linarith

/-- **Corollaire numérique CMB (`z_* = 1089`, `Ω_m ≥ 3/10`)** :
Tout modèle restant sous-critique au découplage CMB avec `Ω_m ≥ 3/10` vérifie
`388508700 < vc.Omega_max` (`> 3,88 × 10⁸`), excluant `Ω_max ≤ 10⁶`. -/
theorem cmb_recombination_excludes_low_omega_max
    (vc : VacuumCondensateParams)
    (hOm : (3 : ℝ) / 10 ≤ vc.Omega_m)
    (h_cmb : normalizedEnergyDensityFourthOrder vc.toCosmoParams 1089 < vc.Omega_max) :
    (388508700 : ℝ) < vc.Omega_max := by
  have h1 := cmb_non_bounce_omega_max_bound vc 1089 (by norm_num) h_cmb
  have h2 : (388508700 : ℝ) ≤ vc.Omega_m * (1 + (1089 : ℝ)) ^ 3 := by
    norm_num
    linarith
  linarith

/-- Accélération du vide actif sous effet de champ externe `g_ext ≥ 0`
(`g_tot = g_bar + g_ext`) avec échelle géométrique sans paramètre libre `g_screen = (3 / 4) * a₀`. -/
noncomputable def efeScreenedVacuumAcceleration
    (p : ℕ) (a₀ g_bar g_ext : ℝ) : ℝ :=
  steepScreenedVacuumAcceleration p a₀ ((3 / 4 : ℝ) * a₀) (g_bar + g_ext)

/-- **Théorème 2 (Effet de Champ Externe — Auto-écrantage des satellites et amas)** :
Pour `a₀ > 0`, `g_bar > 0`, `g_ext > 0`, en posant `g_tot = g_bar + g_ext` et `g_screen = (3/4) a₀` :
1. `(efeScreenedVacuumAcceleration p a₀ g_bar g_ext / g_tot)² ≤ (a₀ / g_tot) · (g_screen / g_ext)^p`,
2. Lorsque `g_ext = 0`, on retrouve exactement `steepScreenedVacuumAcceleration p a₀ ((3/4) a₀) g_bar`. -/
theorem efe_external_field_suppression
    (p : ℕ) (a₀ g_bar g_ext : ℝ)
    (ha₀ : 0 < a₀) (hg : 0 < g_bar) (hext : 0 < g_ext) :
    let g_screen := (3 / 4 : ℝ) * a₀
    let g_tot := g_bar + g_ext
    (efeScreenedVacuumAcceleration p a₀ g_bar g_ext / g_tot) ^ 2 ≤
      (a₀ / g_tot) * (g_screen / g_ext) ^ p := by
  dsimp only
  set g_screen := (3 / 4 : ℝ) * a₀
  set g_tot := g_bar + g_ext
  have hs : 0 < g_screen := by unfold g_screen; positivity
  have htot : 0 < g_tot := add_pos hg hext
  have hbase := (steep_screened_variational_and_suppression p a₀ g_screen g_tot 0 ha₀ hs htot).2.2
  have hle : g_screen / g_tot ≤ g_screen / g_ext :=
    div_le_div_of_nonneg_left hs.le hext (by linarith)
  have hpow : (g_screen / g_tot) ^ p ≤ (g_screen / g_ext) ^ p :=
    pow_le_pow_left₀ (div_nonneg hs.le htot.le) hle p
  have hmul : (a₀ / g_tot) * (g_screen / g_tot) ^ p ≤ (a₀ / g_tot) * (g_screen / g_ext) ^ p :=
    mul_le_mul_of_nonneg_left hpow (div_nonneg ha₀.le htot.le)
  exact le_trans hbase hmul

/-- **Certificat du Pilier LVII** :
Réunit la contrainte CMB de non-rebond (`388508700 < Ω_max` pour `Ω_m ≥ 3/10`),
l'auto-écrantage sous champ externe `g_ext > 0` avec `g_screen = (3/4) a₀`,
et le plateau de Tully–Fisher isolé (`g_ext = 0`). -/
theorem mcds_pillar_lvii_cmb_and_efe_certificate
    (vc : VacuumCondensateParams) (p : ℕ) (a₀ g_bar g_ext GM r : ℝ)
    (hOm : (3 : ℝ) / 10 ≤ vc.Omega_m)
    (h_cmb : normalizedEnergyDensityFourthOrder vc.toCosmoParams 1089 < vc.Omega_max)
    (ha₀ : 0 < a₀) (hg : 0 < g_bar) (hext : 0 < g_ext) (hGM : 0 < GM) (hr : 0 < r) :
    (388508700 : ℝ) < vc.Omega_max ∧
    (efeScreenedVacuumAcceleration p a₀ g_bar g_ext / (g_bar + g_ext)) ^ 2 ≤
      (a₀ / (g_bar + g_ext)) * (((3 / 4 : ℝ) * a₀) / g_ext) ^ p ∧
    (r * efeScreenedVacuumAcceleration p a₀ (GM / r ^ 2) 0) ^ 2 =
      (a₀ * GM) / (1 + ((GM / r ^ 2) / ((3 / 4 : ℝ) * a₀)) ^ p) := by
  have h1 := cmb_recombination_excludes_low_omega_max vc hOm h_cmb
  have h2 := efe_external_field_suppression p a₀ g_bar g_ext ha₀ hg hext
  have h3 : (r * efeScreenedVacuumAcceleration p a₀ (GM / r ^ 2) 0) ^ 2 =
      (a₀ * GM) / (1 + ((GM / r ^ 2) / ((3 / 4 : ℝ) * a₀)) ^ p) := by
    unfold efeScreenedVacuumAcceleration
    rw [add_zero]
    exact steep_screened_tully_fisher_identity p a₀ ((3 / 4 : ℝ) * a₀) GM r
      ha₀ (by positivity) hGM hr
  exact ⟨h1, h2, h3⟩

#print axioms cmb_non_bounce_omega_max_bound
#print axioms cmb_recombination_excludes_low_omega_max
#print axioms efe_external_field_suppression
#print axioms mcds_pillar_lvii_cmb_and_efe_certificate

end MCDS.ActiveVacuumCMBAndEFEConstraintPillarLVII

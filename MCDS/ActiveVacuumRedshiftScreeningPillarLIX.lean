import MCDS.ActiveVacuumEnergyDensityCubicPillarLVIII

/-!
# Pilier LIX : Écrantage Évolutif en Redshift `g_screen(z) = (3/4) a₀(0) E(z)^(-γ)`

*(Complément direct du Pilier LVIII sur la base du benchmark SPARC 175 galaxies + JWST.)*

Ce module certifie les propriétés analytiques de la loi d'écrantage évolutive
`g_screen(z) = (3 / 4) · a₀(0) · E(z)^(-γ)` avec exposant `p = 2` :
1. **Décroissance monotone avec l'expansion (`redshift_screening_threshold_lt`)** :
   pour `a₀_0 > 0`, `γ > 0` et `E_z > 1`, `g_screen(z) < g_screen(0)`.
2. **Inégalité stricte d'écrantage à haut redshift (`high_z_vacuum_acceleration_strictly_screened`)** :
   à échelle `a₀` fixée, pour toute accélération baryonique `g_bar > 0`,
   `g_vac(z, g_bar) < g_vac(0, g_bar)`.
3. **Borne universelle de suppression en champ fort (`high_z_strong_field_suppression_bound`)** :
   `(g_vac(z, g_bar) / g_bar)² ≤ (a₀ / g_bar) · (g_screen(0) / g_bar)² · E_z^(-2γ)`.
-/

namespace MCDS.ActiveVacuumRedshiftScreeningPillarLIX

open Real
open MCDS.CosmologicalScreeningVariationalP10
open MCDS.ActiveVacuumCosmologyPillarLVI

/-- Seuil d'écrantage évolutif en redshift :
`g_screen(z) = (3 / 4) * a₀(0) * E(z) ^ (-γ)`. -/
noncomputable def redshiftScreeningThreshold (a₀_0 E_z gamma : ℝ) : ℝ :=
  (3 / 4 : ℝ) * a₀_0 * E_z ^ (-gamma)

/-- **Théorème 1 (Décroissance stricte du seuil d'écrantage lorsque `E(z) > 1` et `γ > 0`)** :
`0 < redshiftScreeningThreshold a₀_0 E_z gamma < (3 / 4) * a₀_0`. -/
theorem redshift_screening_threshold_lt
    (a₀_0 E_z gamma : ℝ) (ha : 0 < a₀_0) (hE : 1 < E_z) (hγ : 0 < gamma) :
    0 < redshiftScreeningThreshold a₀_0 E_z gamma ∧
    redshiftScreeningThreshold a₀_0 E_z gamma < (3 / 4 : ℝ) * a₀_0 := by
  unfold redshiftScreeningThreshold
  have hE_pos : 0 < E_z := by linarith
  have hpow_pos : 0 < E_z ^ (-gamma) := Real.rpow_pos_of_pos hE_pos (-gamma)
  have hpow_lt : E_z ^ (-gamma) < 1 := by
    rw [Real.rpow_neg hE_pos.le]
    have hgt : 1 < E_z ^ gamma := Real.one_lt_rpow hE hγ
    exact inv_lt_one_of_one_lt₀ hgt
  refine ⟨by positivity, ?_⟩
  have hbase : 0 < (3 / 4 : ℝ) * a₀_0 := by positivity
  nlinarith

/-- **Théorème 2 (Inégalité stricte d'écrantage à haut redshift à `a₀` fixé)** :
Pour `a₀_0 > 0`, `a₀ > 0`, `g_bar > 0`, `E_z > 1` et `γ > 0`,
`steepScreenedVacuumAcceleration 2 a₀ (redshiftScreeningThreshold a₀_0 E_z gamma) g_bar <
 steepScreenedVacuumAcceleration 2 a₀ ((3 / 4) * a₀_0) g_bar`. -/
theorem high_z_vacuum_acceleration_strictly_screened
    (a₀_0 a₀ E_z gamma g_bar : ℝ)
    (ha0 : 0 < a₀_0) (ha : 0 < a₀) (hE : 1 < E_z) (hγ : 0 < gamma) (hg : 0 < g_bar) :
    steepScreenedVacuumAcceleration 2 a₀ (redshiftScreeningThreshold a₀_0 E_z gamma) g_bar <
      steepScreenedVacuumAcceleration 2 a₀ ((3 / 4 : ℝ) * a₀_0) g_bar := by
  have hgs := redshift_screening_threshold_lt a₀_0 E_z gamma ha0 hE hγ
  have hgs0 : 0 < (3 / 4 : ℝ) * a₀_0 := by positivity
  unfold steepScreenedVacuumAcceleration indurationStiffnessPower
  have hnum_pos : 0 < Real.sqrt (a₀ * g_bar) := Real.sqrt_pos.mpr (mul_pos ha hg)
  have hr_gt : g_bar / ((3 / 4 : ℝ) * a₀_0) < g_bar / redshiftScreeningThreshold a₀_0 E_z gamma :=
    div_lt_div_of_pos_left hg hgs.1 hgs.2
  have hsq_lt : (g_bar / ((3 / 4 : ℝ) * a₀_0)) ^ 2 <
      (g_bar / redshiftScreeningThreshold a₀_0 E_z gamma) ^ 2 :=
    pow_lt_pow_left₀ hr_gt (div_nonneg hg.le hgs0.le) (by decide)
  have hden0_pos : 0 < Real.sqrt (1 + (g_bar / ((3 / 4 : ℝ) * a₀_0)) ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hden_lt : Real.sqrt (1 + (g_bar / ((3 / 4 : ℝ) * a₀_0)) ^ 2) <
      Real.sqrt (1 + (g_bar / redshiftScreeningThreshold a₀_0 E_z gamma) ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  exact div_lt_div_of_pos_left hnum_pos hden0_pos hden_lt

/-- **Théorème 3 (Borne universelle de suppression en champ fort à haut redshift)** :
`(g_vac(z, g_bar) / g_bar)² ≤ (a₀ / g_bar) · (((3/4) a₀_0) / g_bar)² · E_z^(-2γ)`. -/
theorem high_z_strong_field_suppression_bound
    (a₀_0 a₀ E_z gamma g_bar : ℝ)
    (ha0 : 0 < a₀_0) (ha : 0 < a₀) (hE : 1 < E_z) (hγ : 0 < gamma) (hg : 0 < g_bar) :
    (steepScreenedVacuumAcceleration 2 a₀
      (redshiftScreeningThreshold a₀_0 E_z gamma) g_bar / g_bar) ^ 2 ≤
      (a₀ / g_bar) * (((3 / 4 : ℝ) * a₀_0) / g_bar) ^ 2 * E_z ^ (-2 * gamma) := by
  have hE_pos : 0 < E_z := by linarith
  have hgs := redshift_screening_threshold_lt a₀_0 E_z gamma ha0 hE hγ
  have hbase := (steep_screened_variational_and_suppression 2 a₀
    (redshiftScreeningThreshold a₀_0 E_z gamma) g_bar 0 ha hgs.1 hg).2.2
  have hrpow_sq : (E_z ^ (-gamma)) ^ 2 = E_z ^ (-2 * gamma) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hE_pos.le]
    congr 1
    ring
  have heq : (redshiftScreeningThreshold a₀_0 E_z gamma / g_bar) ^ 2 =
      (((3 / 4 : ℝ) * a₀_0) / g_bar) ^ 2 * E_z ^ (-2 * gamma) := by
    unfold redshiftScreeningThreshold
    calc ((3 / 4 : ℝ) * a₀_0 * E_z ^ (-gamma) / g_bar) ^ 2
        = (((3 / 4 : ℝ) * a₀_0) / g_bar) ^ 2 * (E_z ^ (-gamma)) ^ 2 := by ring
      _ = (((3 / 4 : ℝ) * a₀_0) / g_bar) ^ 2 * E_z ^ (-2 * gamma) := by rw [hrpow_sq]
  rw [heq] at hbase
  linarith

/-- **Certificat du Pilier LIX** :
Synthétise la décroissance monotone de `g_screen(z)`, l'inégalité stricte
d'écrantage à haut redshift et la borne universelle de suppression en `E(z)^(-2γ)`. -/
theorem mcds_pillar_lix_redshift_screening_certificate
    (a₀_0 a₀ E_z gamma g_bar : ℝ)
    (ha0 : 0 < a₀_0) (ha : 0 < a₀) (hE : 1 < E_z) (hγ : 0 < gamma) (hg : 0 < g_bar) :
    (0 < redshiftScreeningThreshold a₀_0 E_z gamma ∧
     redshiftScreeningThreshold a₀_0 E_z gamma < (3 / 4 : ℝ) * a₀_0) ∧
    steepScreenedVacuumAcceleration 2 a₀ (redshiftScreeningThreshold a₀_0 E_z gamma) g_bar <
      steepScreenedVacuumAcceleration 2 a₀ ((3 / 4 : ℝ) * a₀_0) g_bar ∧
    (steepScreenedVacuumAcceleration 2 a₀
      (redshiftScreeningThreshold a₀_0 E_z gamma) g_bar / g_bar) ^ 2 ≤
      (a₀ / g_bar) * (((3 / 4 : ℝ) * a₀_0) / g_bar) ^ 2 * E_z ^ (-2 * gamma) :=
  ⟨redshift_screening_threshold_lt a₀_0 E_z gamma ha0 hE hγ,
   high_z_vacuum_acceleration_strictly_screened a₀_0 a₀ E_z gamma g_bar ha0 ha hE hγ hg,
   high_z_strong_field_suppression_bound a₀_0 a₀ E_z gamma g_bar ha0 ha hE hγ hg⟩

#print axioms redshift_screening_threshold_lt
#print axioms high_z_vacuum_acceleration_strictly_screened
#print axioms high_z_strong_field_suppression_bound
#print axioms mcds_pillar_lix_redshift_screening_certificate

end MCDS.ActiveVacuumRedshiftScreeningPillarLIX

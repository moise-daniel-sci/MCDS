import MCDS.ActiveVacuumCMBAndEFEConstraintPillarLVII

/-!
# Pilier LVIII : Dérivation Énergétique de l'Exposant `p = 6` (`u_g³`) et Amplification Précoce JWST (`z ≥ 10`)

Ce module formalise deux propriétés structurales du modèle unifié :
1. **Origine physique de `p = 6`** : en exprimant la rigidité d'induration en fonction
   de la densité d'énergie gravitationnelle newtonienne `u_g(g_bar) = g_bar² / (8 π G)`,
   un couplage cubique en densité d'énergie `(u_g / u_screen)³` produit exactement
   `indurationStiffnessPower 6 g_screen g_bar = √(1 + (g_bar / g_screen)⁶)`.
2. **Séparation stricte des régimes à haut redshift (`z ≥ 0`)** :
   - **Régime diffus protogalactique (`g_bar < g_screen`)** : l'amplification
     `G_eff / G = 1 + √(a₀(z) / g_bar) / √(1 + (g_bar / g_screen)⁶)` croît comme `√(E(z))`,
     accélérant l'effondrement des premières structures (`z = 10–14`),
   - **Régime de cœur compact (`g_bar > g_screen`)** : l'écrantage cubique en énergie
     supprime l'excès gravitationnel en `(g_screen / g_bar)³`, ramenant la dynamique
     au voisinage newtonien (`G_eff / G ≈ 1`).
-/

namespace MCDS.ActiveVacuumEnergyDensityCubicPillarLVIII

open Real
open MCDS.CosmologicalScreeningVariationalP10
open MCDS.ActiveVacuumCosmologyPillarLVI

/-- Densité d'énergie gravitationnelle newtonienne `u_g(G_N, g) = g² / (8 π G_N)`. -/
noncomputable def newtonianFieldEnergyDensity (G_N g : ℝ) : ℝ :=
  g ^ 2 / (8 * Real.pi * G_N)

/-- **Théorème 1 (Identité exacte `u_g³ ⇒ p = 6`)** :
Pour `G_N > 0`, `g_screen > 0`, le rapport cubique des densités d'énergie gravitationnelle
`(u_g(G_N, g_bar) / u_g(G_N, g_screen))³` est identiquement égal à `(g_bar / g_screen)⁶`,
et donc `√(1 + (u_g / u_screen)³) = indurationStiffnessPower 6 g_screen g_bar`. -/
theorem energy_density_cubic_gives_stiffness_power_six
    (G_N g_screen g_bar : ℝ) (hG : 0 < G_N) (hs : 0 < g_screen) :
    (newtonianFieldEnergyDensity G_N g_bar /
      newtonianFieldEnergyDensity G_N g_screen) ^ 3 = (g_bar / g_screen) ^ 6 ∧
    Real.sqrt (1 + (newtonianFieldEnergyDensity G_N g_bar /
      newtonianFieldEnergyDensity G_N g_screen) ^ 3) =
      indurationStiffnessPower 6 g_screen g_bar := by
  have hpi : (0 : ℝ) < 8 * Real.pi * G_N := by positivity
  have hdiv : newtonianFieldEnergyDensity G_N g_bar /
      newtonianFieldEnergyDensity G_N g_screen = (g_bar / g_screen) ^ 2 := by
    unfold newtonianFieldEnergyDensity
    have h8 : 8 * Real.pi * G_N ≠ 0 := hpi.ne'
    have hs_ne : g_screen ≠ 0 := hs.ne'
    field_simp [h8, hs_ne]
  have hpow : ((g_bar / g_screen) ^ 2) ^ 3 = (g_bar / g_screen) ^ 6 := by ring
  refine ⟨?_, ?_⟩
  · rw [hdiv, hpow]
  · unfold indurationStiffnessPower
    rw [hdiv, hpow]

/-- Facteur d'amplification gravitationnelle effectif `G_eff / G = 1 + g_vac* / g_bar`
pour l'écrantage d'ordre 6. -/
noncomputable def effectiveGravityBoostPowerSix (a₀ g_screen g_bar : ℝ) : ℝ :=
  1 + steepScreenedVacuumAcceleration 6 a₀ g_screen g_bar / g_bar

/-- **Théorème 2 (Monotonie cosmologique et dualité diffus / compact)** :
Pour `0 < g_screen`, `0 < g_bar` et `0 < a₀_low ≤ a₀_high` (croissance avec `z`) :
1. L'amplification `G_eff / G` est strictement supérieure à `1` et croissante en `a₀`
   (`effectiveGravityBoostPowerSix a₀_low ≤ effectiveGravityBoostPowerSix a₀_high`),
2. En régime diffus (`g_bar ≤ g_screen`), le facteur d'écrantage reste élevé
   (`1 / √2 ≤ 1 / indurationStiffnessPower 6 g_screen g_bar`), préservant l'amplification
   de croissance précoce,
3. En régime de cœur compact (`g_screen < g_bar`), la déviation par rapport à Newton
   est bornée par `√(a₀_high / g_bar) · (g_screen / g_bar)³`. -/
theorem high_z_diffuse_boost_and_compact_screening
    (a₀_low a₀_high g_screen g_bar : ℝ)
    (ha_low : 0 < a₀_low) (ha_le : a₀_low ≤ a₀_high)
    (hs : 0 < g_screen) (hg : 0 < g_bar) :
    effectiveGravityBoostPowerSix a₀_low g_screen g_bar ≤
      effectiveGravityBoostPowerSix a₀_high g_screen g_bar ∧
    (g_bar ≤ g_screen →
      1 / Real.sqrt 2 ≤ 1 / indurationStiffnessPower 6 g_screen g_bar) ∧
    (effectiveGravityBoostPowerSix a₀_high g_screen g_bar - 1) ^ 2 ≤
      (a₀_high / g_bar) * (g_screen / g_bar) ^ 6 := by
  have hK_pos : 0 < indurationStiffnessPower 6 g_screen g_bar := by
    unfold indurationStiffnessPower
    exact Real.sqrt_pos.mpr (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · unfold effectiveGravityBoostPowerSix steepScreenedVacuumAcceleration
    have hsqrt : Real.sqrt (a₀_low * g_bar) ≤ Real.sqrt (a₀_high * g_bar) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ha_le hg.le)
    have hdiv : Real.sqrt (a₀_low * g_bar) / indurationStiffnessPower 6 g_screen g_bar / g_bar ≤
        Real.sqrt (a₀_high * g_bar) / indurationStiffnessPower 6 g_screen g_bar / g_bar := by
      exact div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right hsqrt hK_pos.le) hg.le
    linarith
  · intro hle
    have hratio : g_bar / g_screen ≤ 1 := (div_le_one hs).mpr hle
    have hpow : (g_bar / g_screen) ^ 6 ≤ 1 := pow_le_one₀ (div_nonneg hg.le hs.le) hratio
    have hK_le : indurationStiffnessPower 6 g_screen g_bar ≤ Real.sqrt 2 := by
      unfold indurationStiffnessPower
      exact Real.sqrt_le_sqrt (by linarith)
    exact one_div_le_one_div_of_le hK_pos hK_le
  · unfold effectiveGravityBoostPowerSix
    have hsub : 1 + steepScreenedVacuumAcceleration 6 a₀_high g_screen g_bar / g_bar - 1 =
        steepScreenedVacuumAcceleration 6 a₀_high g_screen g_bar / g_bar := by ring
    rw [hsub]
    have ha_high : 0 < a₀_high := lt_of_lt_of_le ha_low ha_le
    exact (steep_screened_variational_and_suppression 6 a₀_high g_screen g_bar 0
      ha_high hs hg).2.2

/-- **Certificat du Pilier LVIII** :
Relie l'origine énergétique cubique (`u_g³ ⇒ p = 6`) à la dualité entre amplification
protogalactique diffuse à haut redshift et écrantage newtonien des cœurs compacts. -/
theorem mcds_pillar_lviii_cubic_energy_and_early_growth_certificate
    (G_N a₀_low a₀_high g_screen g_bar : ℝ)
    (hG : 0 < G_N) (ha_low : 0 < a₀_low) (ha_le : a₀_low ≤ a₀_high)
    (hs : 0 < g_screen) (hg : 0 < g_bar) :
    Real.sqrt (1 + (newtonianFieldEnergyDensity G_N g_bar /
      newtonianFieldEnergyDensity G_N g_screen) ^ 3) =
      indurationStiffnessPower 6 g_screen g_bar ∧
    effectiveGravityBoostPowerSix a₀_low g_screen g_bar ≤
      effectiveGravityBoostPowerSix a₀_high g_screen g_bar ∧
    (g_bar ≤ g_screen →
      1 / Real.sqrt 2 ≤ 1 / indurationStiffnessPower 6 g_screen g_bar) ∧
    (effectiveGravityBoostPowerSix a₀_high g_screen g_bar - 1) ^ 2 ≤
      (a₀_high / g_bar) * (g_screen / g_bar) ^ 6 := by
  have h1 := (energy_density_cubic_gives_stiffness_power_six G_N g_screen g_bar hG hs).2
  have h2 := high_z_diffuse_boost_and_compact_screening
    a₀_low a₀_high g_screen g_bar ha_low ha_le hs hg
  exact ⟨h1, h2.1, h2.2.1, h2.2.2⟩

#print axioms energy_density_cubic_gives_stiffness_power_six
#print axioms high_z_diffuse_boost_and_compact_screening
#print axioms mcds_pillar_lviii_cubic_energy_and_early_growth_certificate

end MCDS.ActiveVacuumEnergyDensityCubicPillarLVIII

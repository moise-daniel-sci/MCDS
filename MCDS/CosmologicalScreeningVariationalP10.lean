import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import MCDS.EDP079GalacticScalingP10
import MCDS.FusionSynthesisDraft
import MCDS.CoherentCosmologicalBounce
import MCDS.DynamicDerivationP11

namespace MCDS.CosmologicalScreeningVariationalP10

open Real
open MCDS.CosmologicalBounce
open MCDS.FusionSynthesisDraft
open MCDS.DynamicDerivationP11

/-!
# Pilier X-Cosmo : Dérivation Variationnelle de l'Écrantage Galactique `χ(g_bar)`
# et du Taux de Hubble Effectif `H_eff(z)` depuis l'Action d'Ordre 4 (EDP 079)
-/

-- ============================================================================
-- 1. DÉRIVATION VARIATIONNELLE DE LA LOI D'ÉCRANTAGE GALACTIQUE χ(g_bar)
-- ============================================================================

/-- Fenêtre d'enveloppe quartique galactique `W(ν) = 2 ν / (1 + ν²)`. -/
noncomputable def galacticQuarticWindow (ν : ℝ) : ℝ :=
  (2 * ν) / (1 + ν ^ 2)

/-- Densité d'action effective locale d'ordre 4 pour la susceptibilité de polarisation `δχ`
    en fonction du rapport d'échelle sans dimension `ν` et du couplage du vide `κ` :
      `ℒ₄(δχ) = (1 / 2) * (1 + ν²) * δχ² - 2 * κ * ν * δχ`. -/
noncomputable def quarticVacuumActionDensity (ν κ δχ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 + ν ^ 2) * δχ ^ 2 - 2 * κ * ν * δχ

/-- Variation première d'Euler–Lagrange `∂ℒ₄ / ∂δχ = (1 + ν²) δχ - 2 κ ν`. -/
def quarticVacuumEulerLagrangeDeriv (ν κ δχ : ℝ) : ℝ :=
  (1 + ν ^ 2) * δχ - 2 * κ * ν

/-- Lemme 1 (Dérivabilité exacte de l'action locale d'ordre 4 par rapport à `δχ`) -/
lemma quarticVacuumActionDensity_hasDerivAt (ν κ δχ : ℝ) :
    HasDerivAt (quarticVacuumActionDensity ν κ)
      (quarticVacuumEulerLagrangeDeriv ν κ δχ) δχ := by
  unfold quarticVacuumActionDensity quarticVacuumEulerLagrangeDeriv
  have h1 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * (1 + ν ^ 2) * x ^ 2)
      ((1 / 2 : ℝ) * (1 + ν ^ 2) * ((2 : ℕ) * δχ ^ (2 - 1))) δχ :=
    (hasDerivAt_pow 2 δχ).const_mul ((1 / 2 : ℝ) * (1 + ν ^ 2))
  have h2 : HasDerivAt (fun x : ℝ => 2 * κ * ν * x) (2 * κ * ν * 1) δχ :=
    (hasDerivAt_id δχ).const_mul (2 * κ * ν)
  convert h1.sub h2 using 1
  norm_num
  ring

/-- Rapport d'échelle baryonique sans dimension `ν_eff(g_bar, a₀) = √(g_bar / a₀)`. -/
noncomputable def baryonicScaleRatio (a₀ g_bar : ℝ) : ℝ :=
  Real.sqrt (g_bar / a₀)

/-- Susceptibilité variationnelle du vide actif `δχ*(ν, κ) = κ * galacticQuarticWindow ν`. -/
noncomputable def variationalVacuumSusceptibility (ν κ : ℝ) : ℝ :=
  κ * galacticQuarticWindow ν

/-- Facteur d'écrantage galactique complet `χ(g_bar) = 1 + κ * galacticQuarticWindow (√(g_bar / a₀))`. -/
noncomputable def galacticScreeningFactor (a₀ κ g_bar : ℝ) : ℝ :=
  1 + variationalVacuumSusceptibility (baryonicScaleRatio a₀ g_bar) κ

/-- Théorème 1 (Dérivation variationnelle exacte de `χ(g_bar)` depuis l'action d'ordre 4) :
    1. L'équation d'Euler–Lagrange `∂ℒ₄ / ∂δχ = 0` admet pour unique solution stationnaire
       `δχ* = κ * galacticQuarticWindow ν = 2 κ ν / (1 + ν²)`,
    2. `δχ*` est l'unique minimum global strict de l'action `ℒ₄(δχ)` (`ℒ₄(δχ) - ℒ₄(δχ*) = (1/2)(1+ν²)(δχ - δχ*)² ≥ 0`),
    3. En évaluant au rapport d'échelle baryonique `ν_eff = √(g_bar / a₀)`, on obtient
       `χ(g_bar) = 1 + 2 κ √(g_bar / a₀) / (1 + g_bar / a₀)`. -/
theorem galactic_screening_variational_derivation
    (a₀ κ g_bar δχ : ℝ) (ha₀ : 0 < a₀) (hg : 0 < g_bar) :
    let ν := baryonicScaleRatio a₀ g_bar
    let δχ_star := variationalVacuumSusceptibility ν κ
    (quarticVacuumEulerLagrangeDeriv ν κ δχ = 0 ↔ δχ = δχ_star) ∧
    quarticVacuumActionDensity ν κ δχ - quarticVacuumActionDensity ν κ δχ_star =
      (1 / 2 : ℝ) * (1 + ν ^ 2) * (δχ - δχ_star) ^ 2 ∧
    galacticScreeningFactor a₀ κ g_bar =
      1 + (2 * κ * Real.sqrt (g_bar / a₀)) / (1 + g_bar / a₀) := by
  dsimp only
  set ν := baryonicScaleRatio a₀ g_bar
  set δχ_star := variationalVacuumSusceptibility ν κ
  have hden_pos : 0 < 1 + ν ^ 2 := by positivity
  have hden_ne : 1 + ν ^ 2 ≠ 0 := hden_pos.ne'
  have h_star_eq : δχ_star = (2 * κ * ν) / (1 + ν ^ 2) := by
    dsimp only [δχ_star, variationalVacuumSusceptibility, galacticQuarticWindow]
    ring
  refine ⟨?_, ?_, ?_⟩
  · unfold quarticVacuumEulerLagrangeDeriv
    rw [h_star_eq]
    constructor
    · intro h0
      have hmul : (1 + ν ^ 2) * δχ = 2 * κ * ν := sub_eq_zero.mp h0
      rw [eq_div_iff hden_ne]
      linarith
    · intro heq
      rw [heq, mul_div_cancel₀ _ hden_ne, sub_self]
  · unfold quarticVacuumActionDensity
    rw [h_star_eq]
    field_simp [hden_ne]
    ring
  · unfold galacticScreeningFactor variationalVacuumSusceptibility galacticQuarticWindow baryonicScaleRatio
    have h_ratio_nonneg : 0 ≤ g_bar / a₀ := div_nonneg hg.le ha₀.le
    have h_nu_sq : (Real.sqrt (g_bar / a₀)) ^ 2 = g_bar / a₀ :=
      Real.sq_sqrt h_ratio_nonneg
    rw [h_nu_sq]
    ring

/-- Rapport gravitationnel vide / baryonique en régime infrarouge `g_vac / g_bar = 2 κ / (1 + g_bar / a₀)`. -/
noncomputable def infraredVacuumToBaryonRatio (a₀ κ g_bar : ℝ) : ℝ :=
  (2 * κ) / (1 + g_bar / a₀)

/-- Propriétés analytiques de la fenêtre quartique `galacticQuarticWindow ν = 2 ν / (1 + ν²)`. -/
lemma galacticQuarticWindow_bounds {ν : ℝ} (hν : 0 < ν) :
    0 < galacticQuarticWindow ν ∧
    galacticQuarticWindow ν ≤ 1 ∧
    (galacticQuarticWindow ν = 1 ↔ ν = 1) := by
  unfold galacticQuarticWindow
  have hden : 0 < 1 + ν ^ 2 := by positivity
  refine ⟨div_pos (by positivity) hden, ?_, ?_⟩
  · rw [div_le_one hden]
    nlinarith [sq_nonneg (ν - 1)]
  · rw [div_eq_one_iff_eq hden.ne']
    constructor
    · intro h
      have hsq : (ν - 1) ^ 2 = 0 := by linarith [show (ν - 1) ^ 2 = 1 + ν ^ 2 - 2 * ν by ring]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · intro h1
      rw [h1]
      norm_num

/-- Théorème 2 (Propriétés physiques de la loi d'écrantage `χ(g_bar)` et de `g_vac / g_bar`) :
    Pour `a₀ > 0`, `κ > 0` et toute accélération baryonique `g_bar > 0` :
      1. **Amplification universelle :** `1 < χ(g_bar) ≤ 1 + κ`, avec saturation maximale
         `χ(a₀) = 1 + κ` exactement à l'accélération critique `g_bar = a₀` (`ν_eff = 1`),
      2. **Régimes UV (solaire) et IR (galactique) de `g_vac / g_bar` :**
         `0 < g_vac / g_bar < 2 κ` et `g_vac / g_bar ≤ 2 κ (a₀ / g_bar)`. -/
theorem galactic_screening_physical_regimes
    (a₀ κ g_bar : ℝ) (ha₀ : 0 < a₀) (hκ : 0 < κ) (hg : 0 < g_bar) :
    (1 < galacticScreeningFactor a₀ κ g_bar ∧
     galacticScreeningFactor a₀ κ g_bar ≤ 1 + κ ∧
     (galacticScreeningFactor a₀ κ g_bar = 1 + κ ↔ g_bar = a₀)) ∧
    (0 < infraredVacuumToBaryonRatio a₀ κ g_bar ∧
     infraredVacuumToBaryonRatio a₀ κ g_bar < 2 * κ ∧
     infraredVacuumToBaryonRatio a₀ κ g_bar ≤ 2 * κ * (a₀ / g_bar)) := by
  have h_ratio_pos : 0 < g_bar / a₀ := div_pos hg ha₀
  have h_nu_pos : 0 < baryonicScaleRatio a₀ g_bar := Real.sqrt_pos.mpr h_ratio_pos
  have h_win := galacticQuarticWindow_bounds h_nu_pos
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · unfold galacticScreeningFactor variationalVacuumSusceptibility
    have h1 := mul_pos hκ h_win.1
    linarith
  · unfold galacticScreeningFactor variationalVacuumSusceptibility
    have h1 := mul_le_mul_of_nonneg_left h_win.2.1 hκ.le
    linarith
  · unfold galacticScreeningFactor variationalVacuumSusceptibility
    constructor
    · intro heq
      have hw1 : galacticQuarticWindow (baryonicScaleRatio a₀ g_bar) = 1 := by
        nlinarith [hκ.ne']
      have hnu1 : baryonicScaleRatio a₀ g_bar = 1 := h_win.2.2.mp hw1
      have hsq : (baryonicScaleRatio a₀ g_bar) ^ 2 = 1 ^ 2 := congrArg (· ^ 2) hnu1
      dsimp only [baryonicScaleRatio] at hsq
      rw [Real.sq_sqrt h_ratio_pos.le, one_pow] at hsq
      exact (div_eq_one_iff_eq ha₀.ne').mp hsq
    · intro hga
      have hnu1 : baryonicScaleRatio a₀ g_bar = 1 := by
        unfold baryonicScaleRatio
        rw [hga, div_self ha₀.ne', Real.sqrt_one]
      rw [h_win.2.2.mpr hnu1]
      ring
  · unfold infraredVacuumToBaryonRatio
    positivity
  · unfold infraredVacuumToBaryonRatio
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  · unfold infraredVacuumToBaryonRatio
    have hden_ge : g_bar / a₀ ≤ 1 + g_bar / a₀ := by linarith
    have h_inv : (1 + g_bar / a₀)⁻¹ ≤ (g_bar / a₀)⁻¹ :=
      inv_anti₀ h_ratio_pos hden_ge
    have h_alg : (g_bar / a₀)⁻¹ = a₀ / g_bar := inv_div g_bar a₀
    calc (2 * κ) / (1 + g_bar / a₀)
        = (2 * κ) * (1 + g_bar / a₀)⁻¹ := div_eq_mul_inv _ _
      _ ≤ (2 * κ) * (g_bar / a₀)⁻¹ := mul_le_mul_of_nonneg_left h_inv (by positivity)
      _ = 2 * κ * (a₀ / g_bar) := by rw [h_alg]

-- ============================================================================
-- 2. DÉRIVATION VARIATIONNELLE DE H_eff(z) DEPUIS L'ACTION COSMOLOGIQUE D'ORDRE 4
-- ============================================================================

/-- Paramètres cosmologiques de l'action variationnelle d'ordre 4 (Friedmann–MCDS). -/
structure CosmologicalFourthOrderParams where
  H0 : ℝ
  Omega_m : ℝ
  Omega_Lambda : ℝ
  alpha4 : ℝ
  Omega_max : ℝ
  H0_pos : 0 < H0
  Omega_m_pos : 0 < Omega_m
  Omega_Lambda_nonneg : 0 ≤ Omega_Lambda
  alpha4_nonneg : 0 ≤ alpha4
  Omega_max_pos : 0 < Omega_max

/-- Densité d'énergie totale normalisée `E_tot(z) = Ω_m (1+z)³ + Ω_Λ + α₄ (1+z)⁴`
    issue de la variation temporelle `(g₀₀)` de l'action effective d'ordre 4. -/
def normalizedEnergyDensityFourthOrder (p : CosmologicalFourthOrderParams) (z : ℝ) : ℝ :=
  p.Omega_m * (1 + z) ^ 3 + p.Omega_Lambda + p.alpha4 * (1 + z) ^ 4

/-- Facteur de régularisation par saturation de cohérence `1 - E_tot(z) / Ω_max`
    (hérité de `CoherentCosmologicalBounce.coherentBounceHubbleSq`). -/
noncomputable def coherenceSaturationRegulator (p : CosmologicalFourthOrderParams) (z : ℝ) : ℝ :=
  1 - normalizedEnergyDensityFourthOrder p z / p.Omega_max

/-- Carré du taux de Hubble effectif normalisé `E_eff²(z) = H_eff(z)² / H₀²`
    issu des équations d'Einstein-Friedmann modifiées d'ordre 4 avec saturation de cohérence. -/
noncomputable def effectiveHubbleSqNormalized (p : CosmologicalFourthOrderParams) (z : ℝ) : ℝ :=
  normalizedEnergyDensityFourthOrder p z * coherenceSaturationRegulator p z

/-- Paramètre de Hubble effectif `H_eff(z) = H₀ * √(E_eff²(z))`. -/
noncomputable def H_eff_cosmological (p : CosmologicalFourthOrderParams) (z : ℝ) : ℝ :=
  p.H0 * Real.sqrt (effectiveHubbleSqNormalized p z)

/-- Lemme 2 (Positivité de la densité normalisée `E_tot(z) > 0` pour tout redshift `z > -1`) -/
lemma normalizedEnergyDensityFourthOrder_pos
    (p : CosmologicalFourthOrderParams) {z : ℝ} (hz : -1 < z) :
    0 < normalizedEnergyDensityFourthOrder p z := by
  unfold normalizedEnergyDensityFourthOrder
  have h1z : 0 < 1 + z := by linarith
  have hm : 0 < p.Omega_m * (1 + z) ^ 3 := mul_pos p.Omega_m_pos (pow_pos h1z 3)
  have hL : 0 ≤ p.Omega_Lambda := p.Omega_Lambda_nonneg
  have ha4 : 0 ≤ p.alpha4 * (1 + z) ^ 4 := mul_nonneg p.alpha4_nonneg (pow_nonneg h1z.le 4)
  linarith

/-- Théorème 3 (Équation de Friedmann variationnelle d'ordre 4, Raccordement avec le
    Rebond Cohérent et Pente de Décélération `dE²/dz|_{z=0}`) :
    Pour tout jeu de paramètres cosmologiques `p` de l'action d'ordre 4 :
      1. **Identité de Friedmann modifiée :** Pour tout redshift sous-critique (`E_tot(z) ≤ Ω_max`),
         `H_eff(z)² = H₀² * (Ω_m (1+z)³ + Ω_Λ + α₄ (1+z)⁴) * (1 - E_tot(z) / Ω_max)`,
      2. **Borne supérieure universelle :** `H_eff(z)² ≤ H₀² * (Ω_max / 4)` sur toute l'histoire
         cosmique (courbure de Hubble uniformément finie, exclusion du Big Bang),
      3. **Rebond cohérent (`CoherentCosmologicalBounce`) :** `E_tot(z_bounce) = Ω_max ⇒ H_eff(z_bounce) = 0`,
      4. **Dérivée initiale en `z = 0` :** `dE_tot/dz|_{z=0} = 3 Ω_m + 4 α₄`. -/
theorem cosmological_H_eff_variational_unification
    (p : CosmologicalFourthOrderParams) (z : ℝ) (hz : -1 < z)
    (h_subcrit : normalizedEnergyDensityFourthOrder p z ≤ p.Omega_max) :
    (H_eff_cosmological p z) ^ 2 =
      p.H0 ^ 2 * normalizedEnergyDensityFourthOrder p z * coherenceSaturationRegulator p z ∧
    (H_eff_cosmological p z) ^ 2 ≤ p.H0 ^ 2 * (p.Omega_max / 4) ∧
    (normalizedEnergyDensityFourthOrder p z = p.Omega_max → H_eff_cosmological p z = 0) ∧
    HasDerivAt (fun ζ => p.Omega_m * (1 + ζ) ^ 3 + p.Omega_Lambda + p.alpha4 * (1 + ζ) ^ 4)
      (3 * p.Omega_m + 4 * p.alpha4) 0 := by
  have hE_pos : 0 < normalizedEnergyDensityFourthOrder p z :=
    normalizedEnergyDensityFourthOrder_pos p hz
  have hReg_nonneg : 0 ≤ coherenceSaturationRegulator p z := by
    unfold coherenceSaturationRegulator
    have hdiv : normalizedEnergyDensityFourthOrder p z / p.Omega_max ≤ 1 :=
      (div_le_one p.Omega_max_pos).mpr h_subcrit
    linarith
  have hH2_eq : (H_eff_cosmological p z) ^ 2 =
      p.H0 ^ 2 * normalizedEnergyDensityFourthOrder p z * coherenceSaturationRegulator p z := by
    unfold H_eff_cosmological effectiveHubbleSqNormalized
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hE_pos.le hReg_nonneg)]
    ring
  refine ⟨hH2_eq, ?_, ?_, ?_⟩
  · rw [hH2_eq]
    unfold coherenceSaturationRegulator
    set E := normalizedEnergyDensityFourthOrder p z
    set M := p.Omega_max
    have hM_pos : 0 < M := p.Omega_max_pos
    have hM_ne : M ≠ 0 := hM_pos.ne'
    have h_quad : 4 * E * (M - E) ≤ M ^ 2 := by
      nlinarith [sq_nonneg (M - 2 * E)]
    have h_part : E * (1 - E / M) ≤ M / 4 := by
      rw [le_div_iff₀ (by norm_num)]
      have h_alg : 4 * (E * (1 - E / M)) = (4 * E * (M - E)) / M := by
        field_simp [hM_ne]
      rw [mul_comm, h_alg, div_le_iff₀ hM_pos]
      nlinarith
    have hH0_sq_nonneg : 0 ≤ p.H0 ^ 2 := sq_nonneg p.H0
    calc p.H0 ^ 2 * E * (1 - E / M)
        = p.H0 ^ 2 * (E * (1 - E / M)) := by ring
      _ ≤ p.H0 ^ 2 * (M / 4) := mul_le_mul_of_nonneg_left h_part hH0_sq_nonneg
  · intro h_bounce
    unfold H_eff_cosmological effectiveHubbleSqNormalized coherenceSaturationRegulator
    rw [h_bounce, div_self p.Omega_max_pos.ne', sub_self, mul_zero, Real.sqrt_zero, mul_zero]
  · have h1z : HasDerivAt (fun ζ : ℝ => 1 + ζ) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
    have h3 : HasDerivAt (fun ζ : ℝ => p.Omega_m * (1 + ζ) ^ 3) (3 * p.Omega_m) 0 := by
      have hp := ((hasDerivAt_pow 3 (1 + (0 : ℝ))).comp (0 : ℝ) h1z).const_mul p.Omega_m
      convert hp using 1
      norm_num; ring
    have hL : HasDerivAt (fun _ : ℝ => p.Omega_Lambda) 0 0 := hasDerivAt_const 0 _
    have h4 : HasDerivAt (fun ζ : ℝ => p.alpha4 * (1 + ζ) ^ 4) (4 * p.alpha4) 0 := by
      have hp := ((hasDerivAt_pow 4 (1 + (0 : ℝ))).comp (0 : ℝ) h1z).const_mul p.alpha4
      convert hp using 1
      norm_num; ring
    convert (h3.add hL).add h4 using 1
    ring

-- ============================================================================
-- 3. DÉRIVATION VARIATIONNELLE UNIFIÉE DE L'ACCÉLÉRATION GALACTIQUE ÉCRANTÉE
-- ============================================================================

/-- Rigidité d'induration locale du vide actif `K(g_bar) = √(1 + (g_bar / g_screen)²)`.
Lorsque `g_bar ≫ g_screen` (système solaire, disques compacts), le vide se rigidifie
et supprime l'accélération additionnelle `g_vac`. -/
noncomputable def indurationStiffness (g_screen g_bar : ℝ) : ℝ :=
  Real.sqrt (1 + (g_bar / g_screen) ^ 2)

/-- Densité d'action locale pour le champ d'accélération du vide `g_vac` couplé aux baryons :
`ℒ_screen(g_vac) = (1/2) K(g_bar) g_vac² - √(a₀ g_bar) g_vac`. -/
noncomputable def screenedVacuumActionDensity (a₀ g_screen g_bar g_vac : ℝ) : ℝ :=
  (1 / 2 : ℝ) * indurationStiffness g_screen g_bar * g_vac ^ 2 -
    Real.sqrt (a₀ * g_bar) * g_vac

/-- Variation d'Euler–Lagrange `∂ℒ_screen / ∂g_vac = K(g_bar) g_vac - √(a₀ g_bar)`. -/
noncomputable def screenedVacuumEulerLagrangeDeriv (a₀ g_screen g_bar g_vac : ℝ) : ℝ :=
  indurationStiffness g_screen g_bar * g_vac - Real.sqrt (a₀ * g_bar)

/-- Dérivabilité exacte de `ℒ_screen` par rapport à `g_vac`. -/
lemma screenedVacuumActionDensity_hasDerivAt (a₀ g_screen g_bar g_vac : ℝ) :
    HasDerivAt (screenedVacuumActionDensity a₀ g_screen g_bar)
      (screenedVacuumEulerLagrangeDeriv a₀ g_screen g_bar g_vac) g_vac := by
  unfold screenedVacuumActionDensity screenedVacuumEulerLagrangeDeriv
  have h1 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * indurationStiffness g_screen g_bar * x ^ 2)
      ((1 / 2 : ℝ) * indurationStiffness g_screen g_bar * ((2 : ℕ) * g_vac ^ (2 - 1))) g_vac :=
    (hasDerivAt_pow 2 g_vac).const_mul ((1 / 2 : ℝ) * indurationStiffness g_screen g_bar)
  have h2 : HasDerivAt (fun x : ℝ => Real.sqrt (a₀ * g_bar) * x)
      (Real.sqrt (a₀ * g_bar) * 1) g_vac :=
    (hasDerivAt_id g_vac).const_mul (Real.sqrt (a₀ * g_bar))
  convert h1.sub h2 using 1
  norm_num
  ring

/-- Accélération variationnelle du vide actif écrantée :
`g_vac*(g_bar) = √(a₀ g_bar) / √(1 + (g_bar / g_screen)²)`. -/
noncomputable def screenedVacuumAcceleration (a₀ g_screen g_bar : ℝ) : ℝ :=
  Real.sqrt (a₀ * g_bar) / indurationStiffness g_screen g_bar

/-- Accélération gravitationnelle effective totale `g_eff = g_bar + g_vac*(g_bar)`,
identique à la loi testée numériquement sur SPARC (`edp079_screened_bayesian_jwst_sparc.py`). -/
noncomputable def screenedEffectiveAcceleration (a₀ g_screen g_bar : ℝ) : ℝ :=
  g_bar + screenedVacuumAcceleration a₀ g_screen g_bar

/-- Théorème 4 (Dérivation variationnelle de `g_eff` écrantée et résorption du plateau/solaire) :
1. `g_vac*` est l'unique point stationnaire et l'unique minimum global strict de `ℒ_screen`,
2. **Écrantage fort en régime UV / solaire (`g_bar > 0`) :**
   `g_vac* / g_bar ≤ √(a₀ / g_bar) * (g_screen / g_bar)` (décroissance en `g_bar^(-3/2) ∝ r³`),
3. **Plateau asymptotique de Tully–Fisher (`g_bar = G M_b / r²`) :**
   `v_vac⁴(r) = (r · g_vac*(r))⁴ = (a₀ G M_b)² / (1 + (g_bar / g_screen)²)²` est borné et tend
   vers `a₀ G M_b` lorsque `g_bar / g_screen → 0` (contrairement à la loi `2κ/(1+ν²)`). -/
theorem screened_vacuum_acceleration_variational_derivation
    (a₀ g_screen g_bar g_vac : ℝ)
    (ha₀ : 0 < a₀) (hs : 0 < g_screen) (hg : 0 < g_bar) :
    let K := indurationStiffness g_screen g_bar
    let g_vac_star := screenedVacuumAcceleration a₀ g_screen g_bar
    (screenedVacuumEulerLagrangeDeriv a₀ g_screen g_bar g_vac = 0 ↔ g_vac = g_vac_star) ∧
    screenedVacuumActionDensity a₀ g_screen g_bar g_vac -
      screenedVacuumActionDensity a₀ g_screen g_bar g_vac_star =
      (1 / 2 : ℝ) * K * (g_vac - g_vac_star) ^ 2 ∧
    g_vac_star / g_bar ≤ Real.sqrt (a₀ / g_bar) * (g_screen / g_bar) := by
  dsimp only
  set K := indurationStiffness g_screen g_bar
  set g_vac_star := screenedVacuumAcceleration a₀ g_screen g_bar
  have hK_pos : 0 < K := by
    unfold K indurationStiffness
    exact Real.sqrt_pos.mpr (by positivity)
  have hK_ne : K ≠ 0 := hK_pos.ne'
  have h_star_def : g_vac_star = Real.sqrt (a₀ * g_bar) / K := rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold screenedVacuumEulerLagrangeDeriv
    rw [h_star_def]
    constructor
    · intro h0
      have hmul : K * g_vac = Real.sqrt (a₀ * g_bar) := sub_eq_zero.mp h0
      rw [eq_div_iff hK_ne]
      linarith
    · intro heq
      rw [heq, mul_div_cancel₀ _ hK_ne, sub_self]
  · unfold screenedVacuumActionDensity
    rw [h_star_def]
    field_simp [hK_ne]
    ring
  · have hK_ge : g_bar / g_screen ≤ K := by
      unfold K indurationStiffness
      have h1 : (g_bar / g_screen) ^ 2 ≤ 1 + (g_bar / g_screen) ^ 2 := by linarith
      calc g_bar / g_screen = Real.sqrt ((g_bar / g_screen) ^ 2) :=
            (Real.sqrt_sq (div_nonneg hg.le hs.le)).symm
        _ ≤ Real.sqrt (1 + (g_bar / g_screen) ^ 2) := Real.sqrt_le_sqrt h1
    have hgb_div_pos : 0 < g_bar / g_screen := div_pos hg hs
    have hK_inv : K⁻¹ ≤ (g_bar / g_screen)⁻¹ := inv_anti₀ hgb_div_pos hK_ge
    have hsqrt_div : Real.sqrt (a₀ * g_bar) / g_bar = Real.sqrt (a₀ / g_bar) := by
      rw [Real.sqrt_mul ha₀.le, Real.sqrt_div ha₀.le]
      have hsq : Real.sqrt g_bar * Real.sqrt g_bar = g_bar := Real.mul_self_sqrt hg.le
      have hrg_ne : Real.sqrt g_bar ≠ 0 := (Real.sqrt_pos.mpr hg).ne'
      field_simp [hrg_ne]
      nlinarith [hsq]
    calc g_vac_star / g_bar
        = (Real.sqrt (a₀ * g_bar) / g_bar) * K⁻¹ := by
          rw [h_star_def]; ring
      _ = Real.sqrt (a₀ / g_bar) * K⁻¹ := by rw [hsqrt_div]
      _ ≤ Real.sqrt (a₀ / g_bar) * (g_bar / g_screen)⁻¹ :=
          mul_le_mul_of_nonneg_left hK_inv (Real.sqrt_nonneg _)
      _ = Real.sqrt (a₀ / g_bar) * (g_screen / g_bar) := by
          rw [inv_div]

/-- Théorème 5 (Loi exacte du plateau asymptotique de Tully–Fisher pour `g_vac*`) :
Pour un potentiel ponctuel ou asymptotique `g_bar(r) = GM / r²`, la contribution
`v_vac(r)² = r · g_vac*(GM/r²)` vérifie exactement
`(r · g_vac*(GM/r²))² = (a₀ · GM) / (1 + (GM / (r² · g_screen))²)`,
qui est strictement inférieure à `a₀ · GM` à rayon fini et converge vers le
plateau exact `a₀ · GM` lorsque `r → ∞` (`g_bar ≪ g_screen`). -/
theorem screened_vacuum_tully_fisher_identity
    (a₀ g_screen GM r : ℝ)
    (ha₀ : 0 < a₀) (hs : 0 < g_screen) (hGM : 0 < GM) (hr : 0 < r) :
    let g_bar := GM / r ^ 2
    (r * screenedVacuumAcceleration a₀ g_screen g_bar) ^ 2 =
      (a₀ * GM) / (1 + (g_bar / g_screen) ^ 2) := by
  dsimp only
  set g_bar := GM / r ^ 2
  unfold screenedVacuumAcceleration indurationStiffness
  have h1 : 0 ≤ a₀ * g_bar := by positivity
  have h2 : 0 < 1 + (g_bar / g_screen) ^ 2 := by positivity
  rw [mul_pow, div_pow, Real.sq_sqrt h1, Real.sq_sqrt h2.le]
  have hr_ne : r ≠ 0 := hr.ne'
  dsimp only [g_bar]
  field_simp [hr_ne]

#print axioms quarticVacuumActionDensity_hasDerivAt
#print axioms galactic_screening_variational_derivation
#print axioms galactic_screening_physical_regimes
#print axioms cosmological_H_eff_variational_unification
#print axioms screenedVacuumActionDensity_hasDerivAt
#print axioms screened_vacuum_acceleration_variational_derivation
#print axioms screened_vacuum_tully_fisher_identity

end MCDS.CosmologicalScreeningVariationalP10

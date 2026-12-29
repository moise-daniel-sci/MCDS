import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import MCDS.HopfStandardModelSpectrum
import MCDS.CasimirCutoffVacuumP24
import MCDS.CosmologicalScreeningVariationalP10
import MCDS.CosmologicalObservablesP10

namespace MCDS.GeometricScreeningLockingP28

open Real
open MCDS.HopfStandardModelSpectrum
open MCDS.CasimirCutoffVacuumP24
open MCDS.CosmologicalScreeningVariationalP10
open MCDS.CosmologicalObservablesP10

/-!
# Pilier XXVIII : Verrouillage Géométrique Sans Paramètre Libre de `κ` et `a₀ ~ c H₀`

Ce module élimine les derniers paramètres ajustables de l'écrantage galactique
(`CosmologicalScreeningVariationalP10`) en reliant :
1. **La constante d'amplitude `κ_geo` :**
   Rapport pur entre la charge topologique du secteur bosonique médiateur
   (`∑_{w ∈ B} w = 56`, Pilier XXII) et la somme spectrale totale des 14 modes
   (`Z_spec = ∑_{w=1}^{14} w^(4/3)`, Pilier XXIV) :
     `κ_geo = 56 / Z_spec ∈ (2 / 17, 4]`.
2. **L'échelle d'accélération critique `a₀_geo` :**
   Verrouillée sur l'échelle de Hubble `c H₀` et le quantum de flux `2π` de Dirac–Hopf :
     `a₀_geo(c, H₀) = (κ_geo / (2π)) * c * H₀ ∈ (c H₀ / (17π), 2 c H₀ / π]`.
3. **Écrantage galactique sans paramètre libre :**
   Certification que `χ_geo(g_bar)` et `v_rot²(r)` héritent de toutes les bornes
   variationnelles et asymptotiques du Pilier XIX/XXIII sans paramètre libre.
-/

-- ============================================================================
-- 1. VERROUILLAGE GÉOMÉTRIQUE DE κ_geo ET DE L'ACCÉLÉRATION CRITIQUE a₀ ~ c H₀
-- ============================================================================

/-- Constante d'écrantage géométrique sans paramètre libre :
      `κ_geo = (∑_{w ∈ B} w) / Z_spec = 56 / Z_spec`. -/
noncomputable def geometricScreeningKappa : ℝ :=
  ((∑ w ∈ admissibleBosonFinset, w : ℕ) : ℝ) / totalAdmissibleSpectralSum

/-- Accélération critique verrouillée sur l'échelle de Hubble `c * H₀` et le
    quantum topologique `2π` : `a₀_geo(c, H₀) = (κ_geo / (2π)) * c * H₀`. -/
noncomputable def geometricCriticalAccel (c H₀ : ℝ) : ℝ :=
  (geometricScreeningKappa / (2 * Real.pi)) * c * H₀

/-- **Théorème 1 (Encadrement strict sans paramètre libre de `κ_geo` et `a₀_geo`)** :
    À partir des invariants spectraux certifiés (`∑_B w = 56` et `14 ≤ Z_spec < 476`) :
      1. `2 / 17 < κ_geo ≤ 4` (en particulier `0 < κ_geo`),
      2. Pour toute vitesse de la lumière `c > 0` et constante de Hubble `H₀ > 0`,
         l'échelle critique `a₀_geo(c, H₀)` est strictement positive et encadrée par :
           `(c * H₀) / (17 * π) < a₀_geo(c, H₀) ≤ (2 * c * H₀) / π`. -/
theorem geometric_kappa_and_a0_locking_bounds
    (c H₀ : ℝ) (hc : 0 < c) (hH₀ : 0 < H₀) :
    (2 / 17 : ℝ) < geometricScreeningKappa ∧
    geometricScreeningKappa ≤ 4 ∧
    ((c * H₀) / (17 * Real.pi) < geometricCriticalAccel c H₀ ∧
     geometricCriticalAccel c H₀ ≤ (2 * c * H₀) / Real.pi) := by
  have h_sumB : ((∑ w ∈ admissibleBosonFinset, w : ℕ) : ℝ) = 56 := by
    exact_mod_cast hopf_spectrum_combinatorial_invariants.2.2.2.1
  have h_vac := finite_vacuum_energy_cutoff_bounds 1 zero_lt_one
  have hZ_ge14 : (14 : ℝ) ≤ totalAdmissibleSpectralSum := h_vac.1.1
  have hZ_lt476 : totalAdmissibleSpectralSum < 476 := h_vac.1.2.2
  have hZ_pos : 0 < totalAdmissibleSpectralSum := by linarith
  have hκ_eq : geometricScreeningKappa = 56 / totalAdmissibleSpectralSum := by
    unfold geometricScreeningKappa
    rw [h_sumB]
  have hκ_gt : (2 / 17 : ℝ) < geometricScreeningKappa := by
    rw [hκ_eq, div_lt_div_iff₀ (by norm_num) hZ_pos]
    linarith
  have hκ_le4 : geometricScreeningKappa ≤ 4 := by
    rw [hκ_eq, div_le_iff₀ hZ_pos]
    linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hcH_pos : 0 < c * H₀ := mul_pos hc hH₀
  refine ⟨hκ_gt, hκ_le4, ?_, ?_⟩
  · unfold geometricCriticalAccel
    have h1 : ((2 / 17 : ℝ) / (2 * Real.pi)) * c * H₀ <
        (geometricScreeningKappa / (2 * Real.pi)) * c * H₀ := by
      have h_div : (2 / 17 : ℝ) / (2 * Real.pi) < geometricScreeningKappa / (2 * Real.pi) :=
        div_lt_div_of_pos_right hκ_gt (by positivity)
      nlinarith
    have h_alg : ((2 / 17 : ℝ) / (2 * Real.pi)) * c * H₀ = (c * H₀) / (17 * Real.pi) := by
      field_simp [hpi_pos.ne']
    linarith
  · unfold geometricCriticalAccel
    have h1 : (geometricScreeningKappa / (2 * Real.pi)) * c * H₀ ≤
        ((4 : ℝ) / (2 * Real.pi)) * c * H₀ := by
      have h_div : geometricScreeningKappa / (2 * Real.pi) ≤ (4 : ℝ) / (2 * Real.pi) :=
        div_le_div_of_nonneg_right hκ_le4 (by positivity)
      nlinarith
    have h_alg : ((4 : ℝ) / (2 * Real.pi)) * c * H₀ = (2 * c * H₀) / Real.pi := by
      field_simp [hpi_pos.ne']
      ring
    linarith

-- ============================================================================
-- 2. LOI D'ÉCRANTAGE GALACTIQUE SANS PARAMÈTRE LIBRE
-- ============================================================================

/-- Facteur d'écrantage galactique entièrement déterminé par la géométrie de Hopf
    et l'échelle de Hubble `(c, H₀)` : `χ_geo(c, H₀, g_bar)`. -/
noncomputable def parameterFreeGalacticScreening (c H₀ g_bar : ℝ) : ℝ :=
  galacticScreeningFactor (geometricCriticalAccel c H₀) geometricScreeningKappa g_bar

/-- **Théorème 2 (Dynamique galactique sans paramètre libre)** :
    Pour `c > 0`, `H₀ > 0`, toute masse baryonique `GM > 0` et rayon `r > 0` :
      1. `1 < χ_geo(c, H₀, g_bar) ≤ 1 + κ_geo ≤ 5`,
      2. La vitesse circulaire observée satisfait sans paramètre ajustable :
         `v_Newt²(r) < v_rot,geo²(r) ≤ (1 + κ_geo) v_Newt²(r) ≤ 5 v_Newt²(r)`. -/
theorem parameter_free_galactic_dynamics
    (c H₀ GM r : ℝ) (hc : 0 < c) (hH₀ : 0 < H₀) (hGM : 0 < GM) (hr : 0 < r) :
    let g_b := newtonianBaryonicAccel GM r
    (1 < parameterFreeGalacticScreening c H₀ g_b ∧
     parameterFreeGalacticScreening c H₀ g_b ≤ 1 + geometricScreeningKappa ∧
     parameterFreeGalacticScreening c H₀ g_b ≤ 5) ∧
    (newtonianRotationVelSq GM r <
       effectiveRotationVelSq (geometricCriticalAccel c H₀) geometricScreeningKappa GM r ∧
     effectiveRotationVelSq (geometricCriticalAccel c H₀) geometricScreeningKappa GM r ≤
       5 * newtonianRotationVelSq GM r) := by
  dsimp only
  set g_b := newtonianBaryonicAccel GM r
  have h_lock := geometric_kappa_and_a0_locking_bounds c H₀ hc hH₀
  have hκ_pos : 0 < geometricScreeningKappa := by linarith [h_lock.1]
  have ha₀_pos : 0 < geometricCriticalAccel c H₀ := by
    have : 0 < (c * H₀) / (17 * Real.pi) := by positivity [Real.pi_pos]
    linarith [h_lock.2.2.1]
  have hg_pos : 0 < g_b := by
    unfold g_b newtonianBaryonicAccel
    positivity
  have hv_pos : 0 < newtonianRotationVelSq GM r := by
    unfold newtonianRotationVelSq
    positivity
  have h_reg := galactic_screening_physical_regimes
    (geometricCriticalAccel c H₀) geometricScreeningKappa g_b ha₀_pos hκ_pos hg_pos
  have h_rot := galactic_rotation_curve_observables
    (geometricCriticalAccel c H₀) geometricScreeningKappa GM r ha₀_pos hκ_pos hGM hr
  have h_le5 : parameterFreeGalacticScreening c H₀ g_b ≤ 5 := by
    unfold parameterFreeGalacticScreening
    linarith [h_reg.1.2.1, h_lock.2.1]
  refine ⟨⟨h_reg.1.1, h_reg.1.2.1, h_le5⟩, h_rot.2.1.1, ?_⟩
  have h1 : effectiveRotationVelSq (geometricCriticalAccel c H₀) geometricScreeningKappa GM r ≤
      (1 + geometricScreeningKappa) * newtonianRotationVelSq GM r := h_rot.2.1.2
  have h2 : (1 + geometricScreeningKappa) * newtonianRotationVelSq GM r ≤
      5 * newtonianRotationVelSq GM r :=
    mul_le_mul_of_nonneg_right (by linarith [h_lock.2.1]) hv_pos.le
  linarith

#print axioms geometric_kappa_and_a0_locking_bounds
#print axioms parameter_free_galactic_dynamics

end MCDS.GeometricScreeningLockingP28

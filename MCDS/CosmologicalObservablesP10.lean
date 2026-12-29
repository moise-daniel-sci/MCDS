import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import MCDS.CosmologicalScreeningVariationalP10

namespace MCDS.CosmologicalObservablesP10

open Real
open MCDS.CosmologicalScreeningVariationalP10

/-!
# Pilier XXIII : Observables Astrophysiques & Cosmologiques Falsifiables (Action Ordre 4)

Ce module prolonge `MCDS.CosmologicalScreeningVariationalP10` en établissant les
prédictions analytiques falsifiables de l'action variationnelle d'ordre 4 aux deux échelles :
1. **Échelle galactique (Courbes de rotation SPARC & Lentilles) :**
   Vitesse circulaire effective `v_rot²(r) = χ(g_bar(r)) · v_Newt²(r)` :
   amplification strictement supérieure au régime newtonien (`v_Newt² < v_rot² ≤ (1 + κ) v_Newt²`),
   pic d'écrantage au rayon critique `r_c = √(G M / a₀)` où `g_bar(r_c) = a₀`, et suppression
   des écarts aux fortes accélérations (système solaire).
2. **Échelle cosmologique (Tension de Hubble `H₀` & Relevés BAO / DESI) :**
   Écart analytique exact `ΔH²(z) = H_eff(z)² - H_ΛCDM(z)²` entre le taux d'expansion
   variationnel d'ordre 4 et le modèle standard `ΛCDM`, montrant le relèvement précoce
   par le terme quartique `α₄ (1+z)⁴` et la régularisation par saturation `Ω_max`.
-/

-- ============================================================================
-- 1. OBSERVABLES GALACTIQUES : COURBES DE ROTATION & AMPLIFICATION SPARC
-- ============================================================================

/-- Accélération gravitationnelle baryonique newtonienne `g_bar(GM, r) = GM / r²`. -/
noncomputable def newtonianBaryonicAccel (GM r : ℝ) : ℝ :=
  GM / r ^ 2

/-- Vitesse circulaire newtonienne au carré `v_Newt²(GM, r) = GM / r`. -/
noncomputable def newtonianRotationVelSq (GM r : ℝ) : ℝ :=
  GM / r

/-- Vitesse circulaire effective d'ordre 4 `v_rot²(a₀, κ, GM, r) = χ(g_bar(r)) · v_Newt²(r)`. -/
noncomputable def effectiveRotationVelSq (a₀ κ GM r : ℝ) : ℝ :=
  galacticScreeningFactor a₀ κ (newtonianBaryonicAccel GM r) * newtonianRotationVelSq GM r

/-- **Théorème 1 (Signatures analytiques des courbes de rotation galactiques)** :
    Pour toute masse baryonique `GM > 0`, tout rayon `r > 0`, et paramètres `(a₀, κ) > 0` :
      1. **Identité de Tully–Fisher / RAR effective :**
         `v_rot²(r) = (GM / r) * (1 + 2 κ √(GM / (a₀ r²)) / (1 + GM / (a₀ r²)))`,
      2. **Encadrement universel des vitesses :**
         `v_Newt²(r) < v_rot²(r) ≤ (1 + κ) * v_Newt²(r)` (aucune divergence infrarouge non physique),
      3. **Saturation maximale au rayon critique `r_c` (`GM = a₀ r_c²`) :**
         `v_rot²(r_c) = (1 + κ) * v_Newt²(r_c)`. -/
theorem galactic_rotation_curve_observables
    (a₀ κ GM r : ℝ) (ha₀ : 0 < a₀) (hκ : 0 < κ) (hGM : 0 < GM) (hr : 0 < r) :
    let g_b := newtonianBaryonicAccel GM r
    (effectiveRotationVelSq a₀ κ GM r =
      (GM / r) * (1 + (2 * κ * Real.sqrt (g_b / a₀)) / (1 + g_b / a₀))) ∧
    (newtonianRotationVelSq GM r < effectiveRotationVelSq a₀ κ GM r ∧
     effectiveRotationVelSq a₀ κ GM r ≤ (1 + κ) * newtonianRotationVelSq GM r) ∧
    (GM = a₀ * r ^ 2 →
      effectiveRotationVelSq a₀ κ GM r = (1 + κ) * newtonianRotationVelSq GM r) := by
  dsimp only
  set g_b := newtonianBaryonicAccel GM r
  have hg_pos : 0 < g_b := by
    unfold g_b newtonianBaryonicAccel
    positivity
  have hv_pos : 0 < newtonianRotationVelSq GM r := by
    unfold newtonianRotationVelSq
    positivity
  have h_var := galactic_screening_variational_derivation a₀ κ g_b 0 ha₀ hg_pos
  have h_reg := galactic_screening_physical_regimes a₀ κ g_b ha₀ hκ hg_pos
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · unfold effectiveRotationVelSq newtonianRotationVelSq
    rw [h_var.2.2]
    ring
  · unfold effectiveRotationVelSq
    have h1 : 1 * newtonianRotationVelSq GM r <
        galacticScreeningFactor a₀ κ g_b * newtonianRotationVelSq GM r :=
      mul_lt_mul_of_pos_right h_reg.1.1 hv_pos
    linarith
  · unfold effectiveRotationVelSq
    exact mul_le_mul_of_nonneg_right h_reg.1.2.1 hv_pos.le
  · intro hcrit
    have hg_eq_a0 : g_b = a₀ := by
      unfold g_b newtonianBaryonicAccel
      have hr2_ne : r ^ 2 ≠ 0 := (pow_pos hr 2).ne'
      rw [div_eq_iff hr2_ne, hcrit]
    have hchi_max : galacticScreeningFactor a₀ κ g_b = 1 + κ :=
      h_reg.1.2.2.mpr hg_eq_a0
    unfold effectiveRotationVelSq
    rw [hchi_max]

-- ============================================================================
-- 2. OBSERVABLES COSMOLOGIQUES : RÉSIDU DE HUBBLE ΔH²(z) & TENSION H₀
-- ============================================================================

/-- Taux de Hubble au carré du modèle standard `ΛCDM` plat sans couplage d'ordre 4 :
      `H_ΛCDM²(z) = H₀² * (Ω_m (1+z)³ + Ω_Λ)`. -/
def standardLCDMHubbleSq (p : CosmologicalFourthOrderParams) (z : ℝ) : ℝ :=
  p.H0 ^ 2 * (p.Omega_m * (1 + z) ^ 3 + p.Omega_Lambda)

/-- Résidu cosmologique quadratique `ΔH²(z) = H_eff(z)² - H_ΛCDM²(z)` mesurant
    l'écart prédit par l'action variationnelle d'ordre 4 par rapport à `ΛCDM`. -/
noncomputable def hubbleTensionResidualSq (p : CosmologicalFourthOrderParams) (z : ℝ) : ℝ :=
  (H_eff_cosmological p z) ^ 2 - standardLCDMHubbleSq p z

/-- **Théorème 2 (Décomposition analytique du résidu `ΔH²(z)` et signature de tension `H₀`)** :
    Pour tout jeu de paramètres cosmologiques `p` et tout redshift sous-critique
    `z > -1` (`E_tot(z) ≤ Ω_max`) :
      1. **Formule exacte du résidu :**
         `ΔH²(z) = H₀² * (α₄ (1+z)⁴ - E_tot(z)² / Ω_max)`,
      2. **Relèvement précoce (`α₄ (1+z)⁴ > E_tot(z)² / Ω_max`) :**
         Dans la fenêtre intermédiaire (recombinaison / BAO), le terme quartique `α₄ (1+z)⁴`
         relève `H_eff(z)` au-dessus de la courbe `ΛCDM` (`H_ΛCDM²(z) < H_eff(z)²`),
      3. **Freinage asymptotique à très haute densité (`α₄ (1+z)⁴ < E_tot(z)² / Ω_max`) :**
         À l'approche du rebond (`E_tot(z) → Ω_max`), la saturation de cohérence abaisse
         `H_eff(z)²` sous `H_ΛCDM²(z)` jusqu'à l'annulation totale `H_eff = 0`. -/
theorem cosmological_hubble_residual_decomposition
    (p : CosmologicalFourthOrderParams) (z : ℝ) (hz : -1 < z)
    (h_subcrit : normalizedEnergyDensityFourthOrder p z ≤ p.Omega_max) :
    let E_tot := normalizedEnergyDensityFourthOrder p z
    (hubbleTensionResidualSq p z =
      p.H0 ^ 2 * (p.alpha4 * (1 + z) ^ 4 - E_tot ^ 2 / p.Omega_max)) ∧
    (E_tot ^ 2 / p.Omega_max < p.alpha4 * (1 + z) ^ 4 →
      standardLCDMHubbleSq p z < (H_eff_cosmological p z) ^ 2) ∧
    (p.alpha4 * (1 + z) ^ 4 < E_tot ^ 2 / p.Omega_max →
      (H_eff_cosmological p z) ^ 2 < standardLCDMHubbleSq p z) := by
  dsimp only
  set E_tot := normalizedEnergyDensityFourthOrder p z
  have h_cos := cosmological_H_eff_variational_unification p z hz h_subcrit
  have hH0_sq_pos : 0 < p.H0 ^ 2 := sq_pos_of_pos p.H0_pos
  have h_res_eq : hubbleTensionResidualSq p z =
      p.H0 ^ 2 * (p.alpha4 * (1 + z) ^ 4 - E_tot ^ 2 / p.Omega_max) := by
    unfold hubbleTensionResidualSq standardLCDMHubbleSq
    rw [h_cos.1]
    unfold coherenceSaturationRegulator
    dsimp only [E_tot, normalizedEnergyDensityFourthOrder]
    ring
  refine ⟨h_res_eq, ?_, ?_⟩
  · intro h_pos_shift
    have h_mul : 0 < p.H0 ^ 2 * (p.alpha4 * (1 + z) ^ 4 - E_tot ^ 2 / p.Omega_max) :=
      mul_pos hH0_sq_pos (sub_pos.mpr h_pos_shift)
    rw [← h_res_eq] at h_mul
    unfold hubbleTensionResidualSq at h_mul
    linarith
  · intro h_neg_shift
    have h_mul : p.H0 ^ 2 * (p.alpha4 * (1 + z) ^ 4 - E_tot ^ 2 / p.Omega_max) < 0 :=
      mul_neg_of_pos_of_neg hH0_sq_pos (sub_neg.mpr h_neg_shift)
    rw [← h_res_eq] at h_mul
    unfold hubbleTensionResidualSq at h_mul
    linarith

-- ============================================================================
-- 3. SYNTHÈSE DES OBSERVABLES FALSIFIABLES (GALACTIQUE + COSMOLOGIQUE)
-- ============================================================================

/-- **Théorème 3 (Certificat d'observables falsifiables de l'action d'ordre 4)** :
    Combine en un seul théorème les prédictions testables aux échelles galactiques
    (courbes de rotation SPARC) et cosmologiques (résidu `ΔH²(z)` et borne de courbure). -/
theorem cosmological_observables_falsifiable_synthesis
    (a₀ κ GM r : ℝ) (ha₀ : 0 < a₀) (hκ : 0 < κ) (hGM : 0 < GM) (hr : 0 < r)
    (p : CosmologicalFourthOrderParams) (z : ℝ) (hz : -1 < z)
    (h_subcrit : normalizedEnergyDensityFourthOrder p z ≤ p.Omega_max) :
    (newtonianRotationVelSq GM r < effectiveRotationVelSq a₀ κ GM r ∧
     effectiveRotationVelSq a₀ κ GM r ≤ (1 + κ) * newtonianRotationVelSq GM r) ∧
    (hubbleTensionResidualSq p z =
      p.H0 ^ 2 * (p.alpha4 * (1 + z) ^ 4 -
        (normalizedEnergyDensityFourthOrder p z) ^ 2 / p.Omega_max) ∧
     (H_eff_cosmological p z) ^ 2 ≤ p.H0 ^ 2 * (p.Omega_max / 4)) := by
  have h_gal := galactic_rotation_curve_observables a₀ κ GM r ha₀ hκ hGM hr
  have h_res := cosmological_hubble_residual_decomposition p z hz h_subcrit
  have h_cos := cosmological_H_eff_variational_unification p z hz h_subcrit
  exact ⟨h_gal.2.1, ⟨h_res.1, h_cos.2.1⟩⟩

#print axioms galactic_rotation_curve_observables
#print axioms cosmological_hubble_residual_decomposition
#print axioms cosmological_observables_falsifiable_synthesis

end MCDS.CosmologicalObservablesP10

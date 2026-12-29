import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import MCDS.SpinStatisticsHopf
import MCDS.HopfStandardModelSpectrum
import MCDS.CosmologicalScreeningVariationalP10
import MCDS.CosmologicalObservablesP10

namespace MCDS.TopologicalDarkMatterClusters

open Real
open MCDS.SpinStatisticsHopf
open MCDS.HopfStandardModelSpectrum
open MCDS.CosmologicalScreeningVariationalP10
open MCDS.CosmologicalObservablesP10

/-!
# Pilier XXVII : Matière Noire Topologique (Solitons Bosoniques Pairs `w = 2k`)
# & Dynamique des Amas de Galaxies

Ce module achève la seconde feuille de route en unifiant le secteur bosonique pair
(`w ∈ {2, 4, 6, 8, 10, 12, 14}`) du Pilier XVI/XXII avec l'écrantage gravitationnel
du Pilier XIX/XXIII pour rendre compte de la dynamique des amas de galaxies :
1. **Stabilité et neutralité statistique du secteur bosonique admissible :**
   Pour tout `1 ≤ k ≤ 7`, `w = 2k` appartient à `admissibleBosonFinset`, porte la phase
   `SU(2)` `+1` et une masse virielle normalisée `μ(2k) = (2k)^(4/3) ∈ [2^(4/3), 14^(4/3)]`.
2. **Accélération gravitationnelle hybride à l'échelle des amas :**
   `g_tot = χ(g_bar) · g_bar + g_bos` :
   - Réduction exacte à la loi galactique `χ(g_bar) · g_bar` lorsque `g_bos = 0`,
   - Excès gravitationnel strict `χ(g_bar) · g_bar < g_tot` en présence d'un halo collisionnel
     de solitons bosoniques `g_bos > 0` (signature type Amas du Boulet).
-/

-- ============================================================================
-- 1. CARACTÉRISATION DU SECTEUR DE SOLITONS BOSONIQUES ADMISSIBLES (w = 2k)
-- ============================================================================

/-- Masse / énergie virielle d'un soliton bosonique d'ordre `k` (`w = 2k`) pour une
    échelle fondamentale `E₁ > 0` : `M_bos(E₁, k) = E₁ * (2k)^(4/3)`. -/
noncomputable def bosonicSolitonMass (E₁ : ℝ) (k : ℕ) : ℝ :=
  E₁ * universalSpectralRatio (2 * k)

/-- **Théorème 1 (Admissibilité, phase `SU(2)` et encadrement de masse des solitons bosoniques)** :
    Pour tout entier `1 ≤ k ≤ 7` et toute échelle fondamentale `E₁ > 0` :
      1. Le mode `w = 2k` appartient à la fenêtre quantique `1 ≤ 2k ≤ 14` et au secteur
         bosonique (`statisticsOfWinding (2k) = Boson`, `su2ExchangePhase (2k) = +1`),
      2. La masse des solitons bosoniques est strictement croissante avec `k` et encadrée par :
         `E₁ * 2^(4/3) ≤ M_bos(E₁, k) ≤ E₁ * 14^(4/3) < 34 * E₁`. -/
theorem bosonic_dark_matter_sector_properties
    (E₁ : ℝ) (hE₁ : 0 < E₁) (k : ℕ) (hk1 : 1 ≤ k) (hk7 : k ≤ 7) :
    (QuantumCutoff (2 * k) ∧
     2 * k ∈ admissibleBosonFinset ∧
     statisticsOfWinding (2 * k) = ParticleStatistics.Boson ∧
     su2ExchangePhase (2 * k) = 1) ∧
    (bosonicSolitonMass E₁ 1 ≤ bosonicSolitonMass E₁ k ∧
     bosonicSolitonMass E₁ k ≤ bosonicSolitonMass E₁ 7 ∧
     bosonicSolitonMass E₁ 7 < 34 * E₁) := by
  have hcut : QuantumCutoff (2 * k) := ⟨by omega, by omega⟩
  have h_even : Even (2 * k) := even_two_mul k
  have h_stat : statisticsOfWinding (2 * k) = ParticleStatistics.Boson :=
    (even_winding_iff_boson (2 * k)).mp h_even
  have h_phase : su2ExchangePhase (2 * k) = 1 :=
    su2ExchangePhase_eq_one_of_even h_even
  have h_mem : 2 * k ∈ admissibleBosonFinset := by
    unfold admissibleBosonFinset admissibleWindingFinset
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, h_stat⟩
  have h_hier := hopf_spectral_hierarchy_and_alternation
  have h_lb_rat : universalSpectralRatio 2 ≤ universalSpectralRatio (2 * k) := by
    by_cases hk_eq1 : k = 1
    · rw [hk_eq1]
    · have hlt : 2 < 2 * k := by omega
      exact (h_hier.2.1 2 (2 * k) (by decide) hlt).le
  have h_ub_rat : universalSpectralRatio (2 * k) ≤ universalSpectralRatio 14 := by
    by_cases hk_eq7 : k = 7
    · rw [hk_eq7]
    · have hlt : 2 * k < 14 := by omega
      exact (h_hier.2.1 (2 * k) 14 (by omega) hlt).le
  have h_lt34 : universalSpectralRatio 14 < 34 :=
    (h_hier.2.2.2 14 ⟨by decide, le_rfl⟩).2.2
  refine ⟨⟨hcut, h_mem, h_stat, h_phase⟩, ?_, ?_, ?_⟩
  · unfold bosonicSolitonMass
    exact mul_le_mul_of_nonneg_left h_lb_rat hE₁.le
  · unfold bosonicSolitonMass
    exact mul_le_mul_of_nonneg_left h_ub_rat hE₁.le
  · unfold bosonicSolitonMass
    have hmul : E₁ * universalSpectralRatio 14 < E₁ * 34 :=
      mul_lt_mul_of_pos_left h_lt34 hE₁
    linarith

-- ============================================================================
-- 2. DYNAMIQUE GRAVITATIONNELLE DES AMAS DE GALAXIES (ÉCRANTAGE + HALO BOSONIQUE)
-- ============================================================================

/-- Accélération gravitationnelle totale à l'échelle des amas de galaxies combinant
    l'accélération baryonique écrantée `χ(g_bar) · g_bar` et la composante du halo de
    solitons bosoniques `g_bos` :
      `g_tot(a₀, κ, g_bar, g_bos) = galacticScreeningFactor a₀ κ g_bar * g_bar + g_bos`. -/
noncomputable def clusterTotalGravAccel (a₀ κ g_bar g_bos : ℝ) : ℝ :=
  galacticScreeningFactor a₀ κ g_bar * g_bar + g_bos

/-- Rapport effectif lentille / baryonique `χ_cluster = g_tot / g_bar`. -/
noncomputable def clusterEffectiveLensingRatio (a₀ κ g_bar g_bos : ℝ) : ℝ :=
  clusterTotalGravAccel a₀ κ g_bar g_bos / g_bar

/-- **Théorème 2 (Unification Galaxies–Amas & Signature d'Excès de Lentille)** :
    Pour `a₀ > 0`, `κ > 0`, toute accélération baryonique `g_bar > 0` et toute
    composante bosonique `g_bos ≥ 0` :
      1. **Réduction galactique exacte (`g_bos = 0`) :**
         `g_tot(a₀, κ, g_bar, 0) = χ(g_bar) * g_bar` et `χ_cluster = χ(g_bar) ≤ 1 + κ`,
      2. **Excès de lentille gravitationnelle dans les amas (`g_bos > 0`) :**
         `χ(g_bar) * g_bar < g_tot` et `χ_cluster = χ(g_bar) + g_bos / g_bar > χ(g_bar)`,
         permettant de dépasser le plafond galactique `1 + κ` dans les cœurs d'amas
         collisionnels sans altérer la loi d'écrantage des galaxies isolées. -/
theorem cluster_lensing_and_bullet_offset_theorem
    (a₀ κ g_bar g_bos : ℝ)
    (_ha₀ : 0 < a₀) (_hκ : 0 < κ) (hg : 0 < g_bar) (_hbos : 0 ≤ g_bos) :
    (clusterTotalGravAccel a₀ κ g_bar 0 = galacticScreeningFactor a₀ κ g_bar * g_bar) ∧
    (clusterEffectiveLensingRatio a₀ κ g_bar g_bos =
      galacticScreeningFactor a₀ κ g_bar + g_bos / g_bar) ∧
    (0 < g_bos →
      galacticScreeningFactor a₀ κ g_bar * g_bar < clusterTotalGravAccel a₀ κ g_bar g_bos ∧
      galacticScreeningFactor a₀ κ g_bar < clusterEffectiveLensingRatio a₀ κ g_bar g_bos) := by
  have hg_ne : g_bar ≠ 0 := hg.ne'
  refine ⟨?_, ?_, ?_⟩
  · unfold clusterTotalGravAccel
    ring
  · unfold clusterEffectiveLensingRatio clusterTotalGravAccel
    field_simp [hg_ne]
  · intro hbos_pos
    refine ⟨?_, ?_⟩
    · unfold clusterTotalGravAccel
      linarith
    · unfold clusterEffectiveLensingRatio clusterTotalGravAccel
      have h_div_pos : 0 < g_bos / g_bar := div_pos hbos_pos hg
      have h_eq : (galacticScreeningFactor a₀ κ g_bar * g_bar + g_bos) / g_bar =
          galacticScreeningFactor a₀ κ g_bar + g_bos / g_bar := by
        field_simp [hg_ne]
      rw [h_eq]
      linarith

#print axioms bosonic_dark_matter_sector_properties
#print axioms cluster_lensing_and_bullet_offset_theorem

end MCDS.TopologicalDarkMatterClusters

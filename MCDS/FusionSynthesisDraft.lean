import MCDS.UniversalCoherenceLaw
import MCDS.CoherentCosmologicalBounce
import MCDS.EDP079GalacticScalingP10
import MCDS.AspectBellCHSHAudit
import MCDS.ThreeHiddenGemsSynthesis
import MCDS.HopfAlgebraicCriterion
import MCDS.EDP079SpectralDimensionP10

open MCDS.UniversalCoherence
open MCDS.CosmologicalBounce
open MCDS.AspectExperiment
open MCDS.ThreeGems
open MCDS.HopfAlgebraic
open EDP079

namespace MCDS.FusionSynthesisDraft

/-! ### Jonction 1 : Rebond Cosmologique & Bascule d'Advenance -/

theorem cosmological_bounce_coincides_with_advenance_flip
    (pi_val G rho rho_max : ℝ)
    (hpi : 0 < pi_val) (hG : 0 < G) (hrho : 0 < rho) (_hrmax : 0 < rho_max) :
    coherentBounceHubbleSq pi_val G rho rho_max = 0 ↔
    advenanceFromCoherence rho rho_max = 0 := by
  unfold coherentBounceHubbleSq advenanceFromCoherence
  have hK_pos : 0 < ((8 * pi_val * G) / 3) * rho := by
    have h1 : 0 < 8 * pi_val * G := mul_pos (mul_pos (by norm_num) hpi) hG
    exact mul_pos (by linarith) hrho
  constructor
  · intro h_bounce
    rcases mul_eq_zero.mp h_bounce with h_left | h_right
    · linarith
    · exact h_right
  · intro h_adv
    rw [h_adv, mul_zero]

/-! ### Jonction 2 : Enveloppe Quartique EDP 079 ↔ Visibilité Cohérente Aspect-CHSH -/

/-- Corrélation CHSH aux angles optimaux d'Aspect modulée par l'enveloppe quartique EDP 079 -/
noncomputable def edp079AspectCHSH (ν : ℝ) : ℝ :=
  edp079GalacticWindow ν * quantumCHSH 0 (Real.pi / 4) (Real.pi / 8) (3 * Real.pi / 8)

/-- Équivalence mur de Bell ↔ fenêtre demi-puissance EDP 079 -/
theorem edp079_window_violates_bell_iff {ν : ℝ} :
    2 ≤ edp079AspectCHSH ν ↔ Real.sqrt 2 - 1 ≤ ν ∧ ν ≤ Real.sqrt 2 + 1 := by
  unfold edp079AspectCHSH
  rw [aspect_optimal_angles_value, ← edp079_galactic_window_half_power_iff]
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · intro h
    rw [div_le_iff₀ hs]
    nlinarith
  · intro h
    rw [div_le_iff₀ hs] at h
    nlinarith

/-- Coïncidence exacte au seuil irrationnel `√2 - 1` -/
theorem edp079_and_aspect_coincide_at_sqrt2_sub_one :
    edp079GalacticWindow (Real.sqrt 2 - 1) = coherenceVisibility (Real.sqrt 2 - 1) ∧
    edp079AspectCHSH (Real.sqrt 2 - 1) = 2 ∧
    coherenceVisibility (Real.sqrt 2 - 1) *
      quantumCHSH 0 (Real.pi / 4) (Real.pi / 8) (3 * Real.pi / 8) = 2 := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hvis : coherenceVisibility (Real.sqrt 2 - 1) = 1 / Real.sqrt 2 := by
    unfold coherenceVisibility
    have hden : 1 + (Real.sqrt 2 - 1) ≠ 0 := by linarith
    field_simp [hden]
    ring
  have hwin : edp079GalacticWindow (Real.sqrt 2 - 1) = 1 / Real.sqrt 2 := by
    unfold edp079GalacticWindow
    have hden : 1 + (Real.sqrt 2 - 1) ^ 2 ≠ 0 := by positivity
    field_simp [hden, hs.ne']
    nlinarith [hs2]
  refine ⟨by rw [hwin, hvis], ?_, ?_⟩
  · unfold edp079AspectCHSH
    rw [hwin, aspect_optimal_angles_value]
    field_simp [hs.ne']
  · rw [hvis, aspect_optimal_angles_value]
    field_simp [hs.ne']

/-- Plafonnement à la borne de Tsirelson `2√2` et exclusion de la boîte PR (`4`) -/
theorem edp079_unique_max_caps_at_tsirelson {ν : ℝ} (hν : 0 < ν) :
    edp079AspectCHSH ν ≤ 2 * Real.sqrt 2 ∧
    edp079AspectCHSH ν < 4 ∧
    (edp079AspectCHSH ν = 2 * Real.sqrt 2 ↔ ν = 1) := by
  have hmax := edp079_galactic_window_unique_maximum hν
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h_eq : edp079AspectCHSH ν = edp079GalacticWindow ν * (2 * Real.sqrt 2) := by
    unfold edp079AspectCHSH
    rw [aspect_optimal_angles_value]
  rw [h_eq]
  refine ⟨by nlinarith [hmax.2.1], ?_, ?_⟩
  · have hsqrt_lt : Real.sqrt 2 < 2 := by nlinarith
    nlinarith [hmax.2.1]
  · constructor
    · intro h
      have hw1 : edp079GalacticWindow ν = 1 := by
        have hpos : 0 < 2 * Real.sqrt 2 := by positivity
        nlinarith
      exact hmax.2.2.mp hw1
    · intro h1
      rw [hmax.2.2.mpr h1]
      ring

/-! ### Jonction 3 : Verrouillage Viriel Topologique (`ThreeGems` ↔ Rigidité Biharmonique) -/

/-- Raccord direct avec `MCDS.ThreeGems.dispersion_topology_virial_closure` :
    À l'équilibre viriel stationnaire (`E_top = 3 E_disp`) et sous quantification
    topologique non triviale (`w ≥ 1`), la rigidité biharmonique `ε` est verrouillée
    au-dessus du seuil fondamental `(α R²) / (3 β)`. -/
theorem topological_winding_stabilizes_virial
    (α β ε R w : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) (hR : 0 < R) (hw : 1 ≤ w)
    (h_virial : topologicalEnergy α w R = 3 * biharmonicDispersiveEnergy β ε R) :
    (α * R ^ 2) / (3 * β) ≤ ε := by
  have hw_pos : 0 < w := by linarith
  obtain ⟨_, hR2⟩ := dispersion_topology_virial_closure α β ε w R hα hβ hε hw_pos hR h_virial
  have hden1 : α * w ^ 2 ≠ 0 := by positivity
  have hden2 : 3 * β ≠ 0 := by positivity
  have h_eq : R ^ 2 * (α * w ^ 2) = 3 * β * ε := by
    rw [eq_div_iff hden1] at hR2
    exact hR2

  have hw2 : 1 ≤ w ^ 2 := by nlinarith
  have hαR2 : 0 ≤ α * R ^ 2 := by positivity
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-! ### Jonction 4 : Courbure de Hopf (S³ → S²) ↔ Dimension Spectrale UV (D_eff = 2) -/

/-- Spectre d'énergie des deux composantes spinorielles d'un état dipolaire de Hopf -/
def hopfSpinorEnergySpectrum (s : SpinorDipoleState) : Fin 2 → ℝ
  | ⟨0, _⟩ => s.a ^ 2 + s.b ^ 2
  | ⟨1, _⟩ => s.c ^ 2 + s.d ^ 2

/-- Théorème de Jonction 4A (Formule polaire exacte de la dimension spectrale de Hopf) :
    Pour tout état normalisé `s ∈ S³`, la dimension spectrale effective EDP 079 du
    doublet spinoriel vaut exactement `2 / (1 + Z²)`, où `Z = (hopfMap s).Z` est la
    projection polaire sur `S²`. -/
theorem hopf_spectral_dimension_polar_formula (s : SpinorDipoleState) (hs : OnS3 s) :
    edp079EffectiveSpectralDimension (hopfSpinorEnergySpectrum s) =
      2 / (1 + (hopfMap s).Z ^ 2) := by
  unfold edp079EffectiveSpectralDimension hopfSpinorEnergySpectrum OnS3 normSqS3 hopfMap at *
  simp only [Fin.sum_univ_two]

  have hden : (s.a ^ 2 + s.b ^ 2) ^ 2 + (s.c ^ 2 + s.d ^ 2) ^ 2 ≠ 0 := by
    nlinarith [sq_nonneg (s.a ^ 2 + s.b ^ 2 - (s.c ^ 2 + s.d ^ 2))]
  have hden2 : 1 + (s.a ^ 2 + s.b ^ 2 - s.c ^ 2 - s.d ^ 2) ^ 2 ≠ 0 := by positivity
  field_simp [hden, hden2]
  set u := s.a ^ 2 + s.b ^ 2
  set v := s.c ^ 2 + s.d ^ 2
  have huv : u + v = 1 := by linarith
  have hZ : s.a ^ 2 + s.b ^ 2 - s.c ^ 2 - s.d ^ 2 = u - v := by ring
  rw [hZ]
  rw [huv]
  calc
    1 ^ 2 * (1 + (u - v) ^ 2) = (u + v) ^ 2 + (u - v) ^ 2 := by rw [huv]; ring
    _ = (u ^ 2 + v ^ 2) * 2 := by ring

/-- Théorème de Jonction 4B (Équateur de Hopf ↔ Réduction UV `D_eff = 2` et courbure `Ω = 2`) :
    Sur l'équateur dipolaire (`Z = 0`, lieu du raccord topologique `hopf_equatorial_clutching_law`),
    la dimension spectrale effective vaut exactement `2`, coïncidant avec la courbure
    irréductible de Berry-Cartan `Ω(e₂, e₃) = 2` ; aux pôles (`Z = ±1`), elle s'effondre à `1`. -/
theorem hopf_equator_locks_uv_spectral_dimension_two (s : SpinorDipoleState) (hs : OnS3 s) :
    let e2 : SpinorDipoleState := ⟨0, 0, 1, 0⟩
    let e3 : SpinorDipoleState := ⟨0, 0, 0, 1⟩
    ((hopfMap s).Z = 0 →
      edp079EffectiveSpectralDimension (hopfSpinorEnergySpectrum s) =
        hopfCurvature2Form e2 e3 ∧
      edp079EffectiveSpectralDimension (hopfSpinorEnergySpectrum s) = 2) ∧
    ((hopfMap s).Z = 1 ∨ (hopfMap s).Z = -1 →
      edp079EffectiveSpectralDimension (hopfSpinorEnergySpectrum s) = 1) := by
  dsimp only
  refine ⟨fun hZ0 => ?_, fun hPole => ?_⟩
  · have hd : edp079EffectiveSpectralDimension (hopfSpinorEnergySpectrum s) = 2 := by
      rw [hopf_spectral_dimension_polar_formula s hs, hZ0]
      norm_num
    have hcurv : hopfCurvature2Form ⟨0, 0, 1, 0⟩ ⟨0, 0, 0, 1⟩ = 2 :=
      (hopf_connection_and_nonzero_curvature s hs).2
    exact ⟨by rw [hd, hcurv], hd⟩
  · rw [hopf_spectral_dimension_polar_formula s hs]
    rcases hPole with h1 | hm1
    · rw [h1]; norm_num
    · rw [hm1]; norm_num


end MCDS.FusionSynthesisDraft

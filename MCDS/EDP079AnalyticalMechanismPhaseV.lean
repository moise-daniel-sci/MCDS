import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import MCDS.EDP079FredholmSensitivity
import MCDS.EDP079ReentrantWindowPhaseIV

namespace MCDS.EDP079AnalyticalMechanismPhaseV

open Complex
open MCDS.EDP079FredholmSensitivity
open MCDS.EDP079ReentrantWindowPhaseIV

/-!
# PHASE V : Mécanisme analytique, sensibilité biorthogonale et minimum critique (ν_opt, κ_min)

Ce module autonome certifie :
1. Le critère explicite de déphasage biorthogonal `Im(conj(m) g) > 2 ω_c Re(conj(m) g)`
   déclenchant la déstabilisation initiale par amortissement (`κ'_crit(0) < 0`),
2. L'existence d'un minimum intérieur critique `(ν_opt, κ_min)` sur la courbe frontière
   neutre `κ_crit(ν)` par compacité et rejet des bornes,
3. La loi analytique exacte au point optimal `ν_opt` (`κ'_crit(ν_opt) = 0`), reliant le
   creux de la langue d'instabilité à l'équilibre de phase `Im(conj(m) g) = 2 ω_c Re(conj(m) g)`.
-/

/-- [PHASE V.1] Critère explicite de déphasage biorthogonal :
    pour une fréquence critique `ω_c > 0` et un recouvrement inertiel-dissipatif
    `Re(conj(m) * g) > 0`, le déterminant biorthogonal `det2(B, C)` est strictement positif
    si et seulement si le déphasage relatif dépasse `2 ω_c` :
      `2 ω_c * Re(conj(m) * g) < Im(conj(m) * g)`. -/
theorem phase_shift_destabilization_criterion
    {omega_c : ℝ} (homega : 0 < omega_c) (m g : ℂ) :
    0 < det2 (inertialCoeff omega_c m) (dissipativeCoeff omega_c g) ↔
      2 * omega_c * ((starRingEnd ℂ m) * g).re < ((starRingEnd ℂ m) * g).im := by
  rw [det2_inertial_dissipative]
  constructor
  · intro hpos
    have h_diff : 0 < ((starRingEnd ℂ m) * g).im - 2 * omega_c * ((starRingEnd ℂ m) * g).re := by
      by_contra h_le
      push Not at h_le
      have : omega_c * (((starRingEnd ℂ m) * g).im - 2 * omega_c * ((starRingEnd ℂ m) * g).re) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt homega) h_le
      linarith
    linarith
  · intro hphase
    exact mul_pos homega (by linarith)

/-- [PHASE V.2 — EXISTENCE DU MINIMUM CRITIQUE (ν_opt, κ_min)]
    Pour toute courbe frontière neutre continue `kappa_crit : ℝ → ℝ` sur un intervalle
    fermé `[nu_a, nu_b]` (`nu_a < nu_b`) possédant un point intérieur `nu_star ∈ (nu_a, nu_b)`
    strictement inférieur aux deux valeurs aux bords
      `kappa_crit nu_star < kappa_crit nu_a`  et  `kappa_crit nu_star < kappa_crit nu_b`,
    il existe un minimum global sur `[nu_a, nu_b]` atteint en un point strictement intérieur
    `nu_opt ∈ (nu_a, nu_b)` tel que `kappa_min = kappa_crit nu_opt ≤ kappa_crit nu_star`. -/
theorem neutral_curve_interior_minimum_exists
    (kappa_crit : ℝ → ℝ) {nu_a nu_b nu_star : ℝ}
    (ha_star : nu_a < nu_star) (hstar_b : nu_star < nu_b)
    (hcont : ContinuousOn kappa_crit (Set.Icc nu_a nu_b))
    (h_dip_a : kappa_crit nu_star < kappa_crit nu_a)
    (h_dip_b : kappa_crit nu_star < kappa_crit nu_b) :
    ∃ nu_opt : ℝ,
      nu_a < nu_opt ∧ nu_opt < nu_b ∧
      IsMinOn kappa_crit (Set.Icc nu_a nu_b) nu_opt ∧
      kappa_crit nu_opt ≤ kappa_crit nu_star := by
  have hab : nu_a ≤ nu_b := le_of_lt (lt_trans ha_star hstar_b)
  have h_nonempty : (Set.Icc nu_a nu_b).Nonempty := Set.nonempty_Icc.mpr hab
  obtain ⟨nu_opt, hopt_mem, hopt_min⟩ := isCompact_Icc.exists_isMinOn h_nonempty hcont
  have hstar_mem : nu_star ∈ Set.Icc nu_a nu_b := ⟨le_of_lt ha_star, le_of_lt hstar_b⟩
  have h_le_star : kappa_crit nu_opt ≤ kappa_crit nu_star := hopt_min hstar_mem
  have h_gt_a : nu_a < nu_opt := by
    rcases eq_or_lt_of_le hopt_mem.1 with rfl | hlt
    · linarith
    · exact hlt
  have h_lt_b : nu_opt < nu_b := by
    rcases eq_or_lt_of_le hopt_mem.2 with heq | hlt
    · rw [heq] at h_le_star
      linarith
    · exact hlt
  exact ⟨nu_opt, h_gt_a, h_lt_b, hopt_min, h_le_star⟩

/-- [PHASE V.3 — CONDITION ANALYTIQUE AU CREUX CRITIQUE ν_opt]
    En tout minimum intérieur `nu_opt ∈ (nu_a, nu_b)` où `kappa_crit` admet une dérivée
    `dk_opt`, cette dérivée s'annule (`dk_opt = 0`).
    Si en outre la condition de solvabilité biorthogonale de Fredholm est satisfaite au point
    optimal avec `det2 B A ≠ 0`, alors le déterminant dissipatif `det2(B, C)` s'annule,
    ce qui impose la loi d'équilibre de phase exacte :
      `Im(conj(m) * g) = 2 ω_c * Re(conj(m) * g)`. -/
theorem optimal_viscosity_fredholm_equilibrium
    (kappa_crit : ℝ → ℝ) {nu_a nu_b nu_opt dk_opt dw_opt omega_c : ℝ}
    (ha_opt : nu_a < nu_opt) (hopt_b : nu_opt < nu_b)
    (hmin : IsMinOn kappa_crit (Set.Icc nu_a nu_b) nu_opt)
    (hderiv : HasDerivAt kappa_crit dk_opt nu_opt)
    (homega : omega_c ≠ 0)
    (A m g : ℂ)
    (htrans : det2 (inertialCoeff omega_c m) A ≠ 0)
    (hfred : fredholmFirstOrderCondition A (inertialCoeff omega_c m) (dissipativeCoeff omega_c g) dk_opt dw_opt) :
    dk_opt = 0 ∧
      ((starRingEnd ℂ m) * g).im = 2 * omega_c * ((starRingEnd ℂ m) * g).re := by
  have h_nhds : Set.Icc nu_a nu_b ∈ nhds nu_opt :=
    Icc_mem_nhds ha_opt hopt_b
  have h_loc_min : IsLocalMin kappa_crit nu_opt :=
    hmin.isLocalMin h_nhds
  have hdk_zero : dk_opt = 0 :=
    h_loc_min.hasDerivAt_eq_zero hderiv
  refine ⟨hdk_zero, ?_⟩
  have h_slope := fredholm_critical_slope_formula A (inertialCoeff omega_c m) (dissipativeCoeff omega_c g)
    dk_opt dw_opt htrans hfred
  rw [hdk_zero] at h_slope
  have hdet_bc_zero : det2 (inertialCoeff omega_c m) (dissipativeCoeff omega_c g) = 0 := by
    have h_div : det2 (inertialCoeff omega_c m) (dissipativeCoeff omega_c g) /
        det2 (inertialCoeff omega_c m) A = 0 := by rw [neg_div] at h_slope; linarith [h_slope]
    exact (div_eq_zero_iff.mp h_div).resolve_right htrans
  rw [det2_inertial_dissipative] at hdet_bc_zero
  have h_diff_zero : ((starRingEnd ℂ m) * g).im - 2 * omega_c * ((starRingEnd ℂ m) * g).re = 0 :=
    (mul_eq_zero.mp hdet_bc_zero).resolve_left homega
  linarith

end MCDS.EDP079AnalyticalMechanismPhaseV
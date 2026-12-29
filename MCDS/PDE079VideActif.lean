module

public import MCDS.EDP079ConcreteBiharmonicP9
public import MCDS.loi_079

@[expose] public section

open Filter Topology MeasureTheory Set Real
open scoped Real InnerProductSpace

namespace EDP079

/-! # Gate E (`Verrou E`): `PDE079VideActif` — Spectral Falsification & Observable Protocol

Formalizes the dimensionless spectral invariants and experimental confrontation protocol
for PDE 079 on `(0, L)` (`L > 0`):
1. Scale-invariance of the uncoupled biharmonic reference frequency ratios
   `ω_k / ω_0 = (y_k / y_0)^2` and eigenvalue ratios `λ_k / λ_0 = (y_k / y_0)^4`.
2. Certified analytical bounds on `ω_k / ω_0` and `λ_k / λ_0` for every mode `k ≥ 1`.
3. An isolated-mode damping proxy `Γ_k = γ / (2ρ) + (ν / (2ρ)) * G_{kk}` using the exact
   gradient diagonal `G_{kk} = ∫_0^L (φ_k')^2 dx`. This is not a linewidth theorem
   for the coupled EDP.
4. A formal refutation criterion for the reference consistency predicate
   (`PDE079ActiveVacuumConsistency`), not for the full coupled EDP.
-/

/-- Angular frequency `ω_k = √(ε / ρ) * β_k^2` of the uncoupled
undamped biharmonic reference mode, not the full EDP with transport. -/
noncomputable def clampedAngularFreq (L ρ ε : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (ε / ρ) * (clampedBeta L k) ^ 2

/-- Dimensionless angular frequency ratio `ω_k / ω_0` (scale-free prediction). -/
noncomputable def clampedFreqRatio (L ρ ε : ℝ) (k : ℕ) : ℝ :=
  clampedAngularFreq L ρ ε k / clampedAngularFreq L ρ ε 0

/-- Dimensionless biharmonic eigenvalue ratio `λ_k / λ_0` (scale-free prediction). -/
noncomputable def clampedEigenvalueRatio (L : ℝ) (k : ℕ) : ℝ :=
  clampedEigenvalue L k / clampedEigenvalue L 0

/-- Gradient Gram diagonal entry `G_{kk} = ∫_0^L (φ_k'(x))^2 dx` governing viscoelastic modal damping. -/
noncomputable def clampedGradientDiag (L : ℝ) (k : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..L, (clampedPhiX L k x) ^ 2

theorem clampedAngularFreq_pos {L ρ ε : ℝ} (hL : 0 < L) (hρ : 0 < ρ) (hε : 0 < ε) (k : ℕ) :
    0 < clampedAngularFreq L ρ ε k :=
  mul_pos (Real.sqrt_pos.mpr (div_pos hε hρ)) (sq_pos_of_pos (clampedBeta_pos hL k))

/-- Exact scale-invariance: `λ_k / λ_0` depends solely on the dimensionless roots `y_k / y_0`,
independently of the domain length `L > 0`. -/
theorem clampedEigenvalueRatio_independent_of_L {L : ℝ} (hL : 0 < L) (k : ℕ) :
    clampedEigenvalueRatio L k = (clampedDimlessRoot k / clampedDimlessRoot 0) ^ 4 := by
  dsimp [clampedEigenvalueRatio, clampedEigenvalue, clampedBeta]
  have hL_ne : L ≠ 0 := hL.ne'
  field_simp [hL_ne]

/-- Exact scale-invariance: `ω_k / ω_0` depends solely on `(y_k / y_0)^2`, independently of
`L > 0`, `ρ > 0`, and `ε > 0`. -/
theorem clampedFreqRatio_independent_of_L {L ρ ε : ℝ}
    (hL : 0 < L) (hρ : 0 < ρ) (hε : 0 < ε) (k : ℕ) :
    clampedFreqRatio L ρ ε k = (clampedDimlessRoot k / clampedDimlessRoot 0) ^ 2 := by
  dsimp [clampedFreqRatio, clampedAngularFreq, clampedBeta]
  have hsqrt : Real.sqrt (ε / ρ) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hε hρ)).ne'
  have hL_ne : L ≠ 0 := hL.ne'
  field_simp [hsqrt, hL_ne]

/-- Strict monotonicity of the predicted frequency ratios `k ↦ ω_k / ω_0`. -/
theorem clampedFreqRatio_strictMono {L ρ ε : ℝ}
    (hL : 0 < L) (hρ : 0 < ρ) (hε : 0 < ε) :
    StrictMono (clampedFreqRatio L ρ ε) := by
  intro i j hij
  rw [clampedFreqRatio_independent_of_L hL hρ hε i,
    clampedFreqRatio_independent_of_L hL hρ hε j]
  have hnum : clampedDimlessRoot i < clampedDimlessRoot j := clampedDimlessRoot_strictMono hij
  have hden : 0 < clampedDimlessRoot 0 := clampedDimlessRoot_pos 0
  have hdiv : clampedDimlessRoot i / clampedDimlessRoot 0 <
      clampedDimlessRoot j / clampedDimlessRoot 0 := div_lt_div_of_pos_right hnum hden
  exact pow_lt_pow_left₀ hdiv (div_nonneg (clampedDimlessRoot_pos i).le hden.le) (by decide)

/-- Analytical lower and upper bounds on the dimensionless wavenumber ratio `y_k / y_0`
for every mode `k ≥ 1`. -/
theorem clampedDimlessRoot_ratio_bounds {k : ℕ} (_hk : 1 ≤ k) :
    ((k : ℝ) + 1) / 2 < clampedDimlessRoot k / clampedDimlessRoot 0 ∧
      clampedDimlessRoot k / clampedDimlessRoot 0 <
        ((k : ℝ) + 2) / (3 / 2) := by
  have hy0 := clampedDimlessRoot_zero_bounds
  have hyk := clampedDimlessRoot_bounds k
  have hy0_pos : 0 < clampedDimlessRoot 0 := clampedDimlessRoot_pos 0
  have hyk_pos : 0 < clampedDimlessRoot k := clampedDimlessRoot_pos k
  have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  constructor
  · rw [lt_div_iff₀ hy0_pos]
    have hc : 0 < ((k : ℝ) + 1) / 2 := by positivity
    have hmul := mul_lt_mul_of_pos_left hy0.2 hc
    nlinarith [hyk.1, Real.pi_pos]
  · rw [div_lt_iff₀ hy0_pos]
    have hc : 0 < ((k : ℝ) + 2) / (3 / 2) := by positivity
    have hmul := mul_lt_mul_of_pos_left hy0.1 hc
    nlinarith [hyk.2, Real.pi_pos]

/-- Certified parameter-free bounds on the angular frequency ratio `ω_k / ω_0` for `k ≥ 1`. -/
theorem clampedFreqRatio_bounds {L ρ ε : ℝ}
    (hL : 0 < L) (hρ : 0 < ρ) (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k) :
    (((k : ℝ) + 1) / 2) ^ 2 < clampedFreqRatio L ρ ε k ∧
      clampedFreqRatio L ρ ε k < (((k : ℝ) + 2) / (3 / 2)) ^ 2 := by
  rw [clampedFreqRatio_independent_of_L hL hρ hε k]
  obtain ⟨hlow, hhigh⟩ := clampedDimlessRoot_ratio_bounds hk
  have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hl_pos : 0 ≤ ((k : ℝ) + 1) / 2 := by positivity
  have hr_pos : 0 ≤ clampedDimlessRoot k / clampedDimlessRoot 0 :=
    div_nonneg (clampedDimlessRoot_pos k).le (clampedDimlessRoot_pos 0).le
  exact ⟨pow_lt_pow_left₀ hlow hl_pos (by decide), pow_lt_pow_left₀ hhigh hr_pos (by decide)⟩

/-- Certified parameter-free bounds on the biharmonic eigenvalue ratio `λ_k / λ_0` for `k ≥ 1`. -/
theorem clampedEigenvalueRatio_bounds {L : ℝ} (hL : 0 < L) {k : ℕ} (hk : 1 ≤ k) :
    (((k : ℝ) + 1) / 2) ^ 4 < clampedEigenvalueRatio L k ∧
      clampedEigenvalueRatio L k < (((k : ℝ) + 2) / (3 / 2)) ^ 4 := by
  rw [clampedEigenvalueRatio_independent_of_L hL k]
  obtain ⟨hlow, hhigh⟩ := clampedDimlessRoot_ratio_bounds hk
  have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hl_pos : 0 ≤ ((k : ℝ) + 1) / 2 := by positivity
  have hr_pos : 0 ≤ clampedDimlessRoot k / clampedDimlessRoot 0 :=
    div_nonneg (clampedDimlessRoot_pos k).le (clampedDimlessRoot_pos 0).le
  exact ⟨pow_lt_pow_left₀ hlow hl_pos (by decide), pow_lt_pow_left₀ hhigh hr_pos (by decide)⟩

/-- Nonnegativity of the viscoelastic gradient diagonal coefficient `G_{kk}`. -/
theorem clampedGradientDiag_nonneg {L : ℝ} (hL : 0 < L) (k : ℕ) :
    0 ≤ clampedGradientDiag L k :=
  intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)

/-- Isolated-mode weak-damping linewidth proxy. Its identification with
an observed linewidth requires a justified modal reduction. -/
noncomputable def clampedPredictedDampingRate (L ρ γ ν : ℝ) (k : ℕ) : ℝ :=
  γ / (2 * ρ) + (ν / (2 * ρ)) * clampedGradientDiag L k

/-- Experimental observable dataset for Gate E (`Verrou E`) over `N` resolved spectral peaks:
measured angular frequencies `ω_exp`, experimental uncertainties `δω_exp`, measured half-widths
`Γ_exp`, and damping uncertainties `δΓ_exp`. -/
structure PDE079ActiveVacuumObservableData (N : ℕ) where
  omegaExp : Fin N → ℝ
  omegaErr : Fin N → ℝ
  gammaExp : Fin N → ℝ
  gammaErr : Fin N → ℝ
  omegaExp_pos : ∀ k, 0 < omegaExp k
  omegaErr_nonneg : ∀ k, 0 ≤ omegaErr k
  gammaErr_nonneg : ∀ k, 0 ≤ gammaErr k

/-- Consistency of a dataset with the biharmonic reference ratios and the
isolated-mode damping proxy within the stated tolerances. The predicate is
not a necessary condition for the full coupled EDP without further
physical and modal assumptions. -/
def PDE079ActiveVacuumConsistency {N : ℕ} (hN : 0 < N)
    (obs : PDE079ActiveVacuumObservableData N)
    (L ρ ε γ ν : ℝ) : Prop :=
  0 < L ∧ 0 < ρ ∧ 0 < ε ∧ 0 ≤ γ ∧ 0 ≤ ν ∧
  (∀ k : Fin N,

    |obs.omegaExp k / obs.omegaExp ⟨0, hN⟩ - clampedFreqRatio L ρ ε k.val| ≤
      obs.omegaErr k / obs.omegaExp ⟨0, hN⟩) ∧
  (∀ k : Fin N,

    |obs.gammaExp k - clampedPredictedDampingRate L ρ γ ν k.val| ≤ obs.gammaErr k)

/-- A measured ratio outside the reference biharmonic band, after the
specified tolerance is accounted for, refutes the above consistency
predicate for every parameter choice. It does not by itself refute the
full coupled EDP or a physical active vacuum. -/
theorem not_activeVacuumConsistency_of_spectrum_violation {N : ℕ} (hN : 0 < N)
    (obs : PDE079ActiveVacuumObservableData N)
    (k : Fin N) (hk : 1 ≤ k.val)
    (h_viol :
      obs.omegaExp k / obs.omegaExp ⟨0, hN⟩ + obs.omegaErr k / obs.omegaExp ⟨0, hN⟩ ≤
        (((k.val : ℝ) + 1) / 2) ^ 2 ∨
      (((k.val : ℝ) + 2) / (3 / 2)) ^ 2 ≤
        obs.omegaExp k / obs.omegaExp ⟨0, hN⟩ - obs.omegaErr k / obs.omegaExp ⟨0, hN⟩) :
    ∀ L ρ ε γ ν : ℝ, ¬ PDE079ActiveVacuumConsistency hN obs L ρ ε γ ν := by
  intro L ρ ε γ ν ⟨hL, hρ, hε, _, _, hfreq, _⟩
  have hk_err := abs_le.mp (hfreq k)
  obtain ⟨hlow, hhigh⟩ := clampedFreqRatio_bounds hL hρ hε hk
  rcases h_viol with h_too_small | h_too_large
  · linarith
  · linarith

/-- Conjunction of the reference spectral consistency predicate with
independently assumed cosmological parameter conditions. No physical
coupling between the two sectors is established by this definition. -/
def PDE079UnifiedActiveVacuumBridge {N : ℕ} (hN : 0 < N)
    (obs : PDE079ActiveVacuumObservableData N)
    (L ρ ε γ ν V_0 alpha beta : ℝ) : Prop :=
  PDE079ActiveVacuumConsistency hN obs L ρ ε γ ν ∧
  0 < V_0 ∧ 0 < beta ∧ alpha * beta = (5 / 2) * V_0 ∧
  _root_.H_eff V_0 alpha beta 1 ≠ 0 ∧
  (1 + 5 / (2 * beta) * _root_.tanh_exp beta) * (1 - Real.exp (-5)) ≠ 0

/-- End-to-End Gate E (`Verrou E`) Theorem: any unified active-vacuum parameterization
simultaneously satisfies:
- non-vacuity of the concrete clamped biharmonic spectral family `EDP079SpectralEigenGalerkinFamily L`,
- strict parameter-free reference bounds `((k + 1)/2)^2 < ω_k / ω_0 < ((k + 2)/(3/2))^2` for `k ≥ 1`, and
- negative first-order critical expansion coefficient and negative redshift derivative at `z = 0`
  (`E_model_critical_first_order_sign_certificate_phase72`). -/
theorem edp079_unified_active_vacuum_bridge {N : ℕ} (hN : 0 < N)
    (obs : PDE079ActiveVacuumObservableData N)
    {L ρ ε γ ν V_0 alpha beta : ℝ}
    (hBridge : PDE079UnifiedActiveVacuumBridge hN obs L ρ ε γ ν V_0 alpha beta) :
    Nonempty (EDP079SpectralEigenGalerkinFamily L) ∧
    (∀ k : ℕ, 1 ≤ k →
      (((k : ℝ) + 1) / 2) ^ 2 < clampedFreqRatio L ρ ε k ∧
      clampedFreqRatio L ρ ε k < (((k : ℝ) + 2) / (3 / 2)) ^ 2) ∧
    (_root_.E_model_critical_linear_coeff_explicit_phase69 beta < 0 ∧
      deriv (_root_.E_model_phase68 V_0 alpha beta) 0 < 0) := by
  obtain ⟨⟨hL, hρ, hε, _, _, _, _⟩, hV0, hbeta, hcrit, hH1, hden⟩ := hBridge
  refine ⟨⟨edp079ConcreteBiharmonicSpectralFamily hL⟩, ?_, ?_⟩
  · intro k hk
    exact clampedFreqRatio_bounds hL hρ hε hk
  · exact _root_.E_model_critical_first_order_sign_certificate_phase72
      V_0 alpha beta hV0.ne' hbeta.ne' hcrit hH1 hden

/-! ### Coupled Friedmann + Active Vacuum 079 Expansion Law (Pantheon+ Benchmark) -/

/-- Squared normalized Hubble rate `E^2(z) = Ω_m (1 + z)^3 + (1 - Ω_m) E_vac,079(z)`
coupling pressureless matter density `Ω_m` with the regularized active-vacuum sector
`E_model_phase68` from `MCDS/loi_079.lean`. -/
noncomputable def coupledFriedmannE2 (Omega_m V_0 alpha beta z : ℝ) : ℝ :=
  Omega_m * (1 + z) ^ 3 + (1 - Omega_m) * _root_.E_model_phase68 V_0 alpha beta z

/-- Normalized Hubble expansion rate `E(z) = √(E^2(z))` for the coupled Friedmann + PDE 079
cosmological background. -/
noncomputable def coupledFriedmannE (Omega_m V_0 alpha beta z : ℝ) : ℝ :=
  Real.sqrt (coupledFriedmannE2 Omega_m V_0 alpha beta z)

/-- Strict positivity of `E^2(z)` for all `z ≥ 0` whenever `0 < Ω_m ≤ 1` and `E_vac,079(z) ≥ 0`. -/
theorem coupledFriedmannE2_pos {Omega_m V_0 alpha beta z : ℝ}
    (hOm_pos : 0 < Omega_m) (hOm_le : Omega_m ≤ 1) (hz : 0 ≤ z)
    (hEvac_nonneg : 0 ≤ _root_.E_model_phase68 V_0 alpha beta z) :
    0 < coupledFriedmannE2 Omega_m V_0 alpha beta z := by
  dsimp [coupledFriedmannE2]
  have h1z : 0 < (1 + z) ^ 3 := pow_pos (by linarith) 3
  have h_mat : 0 < Omega_m * (1 + z) ^ 3 := mul_pos hOm_pos h1z
  have h_vac : 0 ≤ (1 - Omega_m) * _root_.E_model_phase68 V_0 alpha beta z :=
    mul_nonneg (sub_nonneg.mpr hOm_le) hEvac_nonneg
  linarith

/-- Strict positivity of `E(z)` for all `z ≥ 0`. -/
theorem coupledFriedmannE_pos {Omega_m V_0 alpha beta z : ℝ}
    (hOm_pos : 0 < Omega_m) (hOm_le : Omega_m ≤ 1) (hz : 0 ≤ z)
    (hEvac_nonneg : 0 ≤ _root_.E_model_phase68 V_0 alpha beta z) :
    0 < coupledFriedmannE Omega_m V_0 alpha beta z :=
  Real.sqrt_pos.mpr (coupledFriedmannE2_pos hOm_pos hOm_le hz hEvac_nonneg)

/-- Present-day normalization `E^2(0) = 1` and `E(0) = 1` when `E_vac,079(0) = 1`. -/
theorem coupledFriedmannE_zero {Omega_m V_0 alpha beta : ℝ}
    (hEvac0 : _root_.E_model_phase68 V_0 alpha beta 0 = 1) :
    coupledFriedmannE2 Omega_m V_0 alpha beta 0 = 1 ∧
      coupledFriedmannE Omega_m V_0 alpha beta 0 = 1 := by
  have h2 : coupledFriedmannE2 Omega_m V_0 alpha beta 0 = 1 := by
    dsimp [coupledFriedmannE2]
    rw [hEvac0]
    ring
  exact ⟨h2, by dsimp [coupledFriedmannE]; rw [h2, Real.sqrt_one]⟩

/-- Exact reduction to flat `ΛCDM` (`Ω_m (1 + z)^3 + (1 - Ω_m)`) in the constant-vacuum limit
`E_vac,079(z) = 1`. -/
theorem coupledFriedmannE2_eq_lcdm_of_unit_vac {Omega_m V_0 alpha beta z : ℝ}
    (hEvac1 : _root_.E_model_phase68 V_0 alpha beta z = 1) :
    coupledFriedmannE2 Omega_m V_0 alpha beta z = Omega_m * (1 + z) ^ 3 + (1 - Omega_m) := by
  dsimp [coupledFriedmannE2]
  rw [hEvac1, mul_one]

/-- Exact present-day redshift derivative of `E^2(z)` under the critical bounce condition
`alpha * beta = (5 / 2) * V_0`:
`d(E^2)/dz (0) = 3 Ω_m + (1 - Ω_m) E_vac,079'(0) < 3 Ω_m`. -/
theorem coupledFriedmannE2_critical_slope_lt_lcdm
    {Omega_m V_0 alpha beta : ℝ}
    (hOm_lt : Omega_m < 1)
    (hV0 : V_0 ≠ 0) (hbeta : beta ≠ 0)
    (hcrit : alpha * beta = (5 / 2) * V_0)
    (hH1 : _root_.H_eff V_0 alpha beta 1 ≠ 0)
    (hden : (1 + 5 / (2 * beta) * _root_.tanh_exp beta) * (1 - Real.exp (-5)) ≠ 0) :
    deriv (coupledFriedmannE2 Omega_m V_0 alpha beta) 0 =
      3 * Omega_m + (1 - Omega_m) * deriv (_root_.E_model_phase68 V_0 alpha beta) 0 ∧
    deriv (coupledFriedmannE2 Omega_m V_0 alpha beta) 0 < 3 * Omega_m := by
  obtain ⟨_, hderiv_vac_neg⟩ :=
    _root_.E_model_critical_first_order_sign_certificate_phase72
      V_0 alpha beta hV0 hbeta hcrit hH1 hden
  have hdiff_vac : DifferentiableAt ℝ (_root_.E_model_phase68 V_0 alpha beta) 0 :=
    differentiableAt_of_deriv_ne_zero (ne_of_lt hderiv_vac_neg)
  have h_pow : HasDerivAt (fun z : ℝ => (1 + z) ^ 3) 3 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).const_add 1).pow 3
    norm_num [Pi.pow_apply] at h1
    exact h1
  have h_mat : HasDerivAt (fun z : ℝ => Omega_m * (1 + z) ^ 3) (3 * Omega_m) 0 := by
    convert h_pow.const_mul Omega_m using 1
    ring
  have h_vac : HasDerivAt (fun z : ℝ => (1 - Omega_m) * _root_.E_model_phase68 V_0 alpha beta z)
      ((1 - Omega_m) * deriv (_root_.E_model_phase68 V_0 alpha beta) 0) 0 :=
    hdiff_vac.hasDerivAt.const_mul (1 - Omega_m)
  have h_sum : HasDerivAt (coupledFriedmannE2 Omega_m V_0 alpha beta)
      (3 * Omega_m + (1 - Omega_m) * deriv (_root_.E_model_phase68 V_0 alpha beta) 0) 0 :=
    h_mat.add h_vac
  have h_eq : deriv (coupledFriedmannE2 Omega_m V_0 alpha beta) 0 =
      3 * Omega_m + (1 - Omega_m) * deriv (_root_.E_model_phase68 V_0 alpha beta) 0 :=
    h_sum.deriv
  have h_neg_term : (1 - Omega_m) * deriv (_root_.E_model_phase68 V_0 alpha beta) 0 < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr hOm_lt) hderiv_vac_neg
  exact ⟨h_eq, by linarith⟩


end EDP079

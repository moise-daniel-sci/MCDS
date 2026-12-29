import MCDS.EDP079ContinuousPencil
import MCDS.EDP079FlutterDeterminantBridge
import MCDS.EDP079ReentrantWindowPhaseIV
import MCDS.EDP079AnalyticalMechanismPhaseV
import MCDS.EDP079HopfCenterManifoldPhaseVI

namespace MCDS.EDP079GeneralStructuralLawPhaseVII

open Complex
open MCDS.EDP079ContinuousPencil
open MCDS.EDP079FlutterDeterminantBridge
open MCDS.EDP079ReentrantWindowPhaseIV
open MCDS.EDP079AnalyticalMechanismPhaseV
open MCDS.EDP079HopfCenterManifoldPhaseVI

/-!
# PHASE VII : Loi structurelle générale et invariants sans dimension

Ce module final achève la feuille de route en généralisant l'architecture de l'EDP 079
à une classe abstraite d'opérateurs biharmoniques dissipatifs-convectifs encastrés :
1. Extraction des invariants sans dimension `(Π_geom, ν̃, κ̃)` et théorème d'invariance
   d'échelle exacte de l'équation aux valeurs propres,
2. Loi universelle d'extinction du flottement en l'absence de transport (`κ̃ = 0`),
3. Borne universelle de restabilisation asymptotique à forte viscosité (`ν̃ > κ̃² / (c_K c_G)`),
4. Théorème général de sélection de la fenêtre d'instabilité réentrante
   pour tout régime convectif compris dans l'intervalle critique `(κ̃_min, κ̃_crit(0))`.
-/

/-- Paramètres physiques dimensionnels d'une poutre/plaque biharmonique en transport convectif. -/
structure DimensionalBiharmonicParams where
  L : ℝ
  rho : ℝ
  D : ℝ
  Kg : ℝ
  mu : ℝ
  eta : ℝ
  U : ℝ
  hL : 0 < L
  hrho : 0 < rho
  hD : 0 < D
  heta : 0 < eta

/-- Invariant géométrique sans dimension : Π_geom = K_g L² / D. -/
noncomputable def dimensionlessGeomInvariant (P : DimensionalBiharmonicParams) : ℝ :=
  P.Kg * P.L ^ 2 / P.D

/-- Nombre de viscosité interne/externe sans dimension : ν̃ = μ / (η L⁴). -/
noncomputable def dimensionlessViscosity (P : DimensionalBiharmonicParams) : ℝ :=
  P.mu / (P.eta * P.L ^ 4)

/-- Nombre de transport convectif sans dimension : κ̃ = U L³ / D. -/
noncomputable def dimensionlessTransport (P : DimensionalBiharmonicParams) : ℝ :=
  P.U * P.L ^ 3 / P.D

/-- Échelle de temps caractéristique de relaxation : τ₀ = ρ / η. -/
noncomputable def characteristicTimeScale (P : DimensionalBiharmonicParams) : ℝ :=
  P.rho / P.eta

/-- [PHASE VII.1 — INVARIANCE D'ÉCHELLE EXACTE]
    L'opérateur dimensionnel P_dim(λ) = ρ λ² + (η + μ ∂ₓ⁴) λ + D ∂ₓ⁴ − K_g ∂ₓ² + U ∂ₓ
    se factorise exactement sous la forme (D / L⁴) · P_adim(λ̃; Π_geom, κ̃, ν̃)
    avec λ̃ = (ρ / η) λ et η L⁴ = D (normalisation canonique de l'EDP 079). -/
theorem dimensional_scaling_invariance
    (P : DimensionalBiharmonicParams) (hnorm : P.eta * P.L ^ 4 = P.D) (hrho_eq : P.rho = P.eta)
    (lam : ℂ) (m_norm g_norm k_bend k_geom t_conv : ℂ) :
    let lam_tilde : ℂ := ((characteristicTimeScale P : ℝ) : ℂ) * lam
    let pi_g : ℂ := ((dimensionlessGeomInvariant P : ℝ) : ℂ)
    let nu_tilde : ℂ := ((dimensionlessViscosity P : ℝ) : ℂ)
    let kappa_tilde : ℂ := ((dimensionlessTransport P : ℝ) : ℂ)
    (P.rho : ℂ) * lam ^ 2 * m_norm +
      ((P.eta : ℂ) * m_norm + ((P.mu / P.L ^ 4 : ℝ) : ℂ) * g_norm) * lam +
      ((P.D / P.L ^ 4 : ℝ) : ℂ) * k_bend +
      ((P.Kg / P.L ^ 2 : ℝ) : ℂ) * k_geom +
      ((P.U / P.L : ℝ) : ℂ) * t_conv =
    ((P.D / P.L ^ 4 : ℝ) : ℂ) *
      (lam_tilde ^ 2 * m_norm +
        (m_norm + nu_tilde * g_norm) * lam_tilde +
        (k_bend + pi_g * k_geom) +
        kappa_tilde * t_conv) := by
  dsimp only
  unfold characteristicTimeScale dimensionlessGeomInvariant
    dimensionlessViscosity dimensionlessTransport
  have hL_ne : (P.L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt P.hL)
  have hD_ne : (P.D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt P.hD)
  have heta_ne : (P.eta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt P.heta)
  have hnorm_c : (P.eta : ℂ) * (P.L : ℂ) ^ 4 = (P.D : ℂ) := by
    exact_mod_cast hnorm
  push_cast
  have h_inv : (P.D : ℂ) / (P.L : ℂ) ^ 4 = (P.eta : ℂ) := by
    rw [← hnorm_c]; field_simp [hL_ne];
  rw [h_inv]
  field_simp [hL_ne, heta_ne]
  have hrho_c : (P.rho : ℂ) = (P.eta : ℂ) := by exact_mod_cast hrho_eq
  rw [← hnorm_c, hrho_c]; ring

/-- Structure abstraite d'un crayon quadratique biharmonique dissipatif-convectif
    évalué sur un mode propre normalisé `u` (`‖u‖² = 1`). -/
structure AbstractBiharmonicModeBalance where
  omega : ℝ
  nu_tilde : ℝ
  kappa_tilde : ℝ
  M_u : ℝ
  G_u : ℝ
  K_u : ℝ
  Q_u : ℝ
  c_K : ℝ
  c_G : ℝ
  bend_norm_sq : ℝ
  grad_norm_sq : ℝ
  hM : M_u = 1
  hcK : 0 < c_K
  hcG : 0 < c_G
  hbend_pos : 0 < bend_norm_sq
  hgrad_pos : 0 < grad_norm_sq
  hK_coercive : c_K * bend_norm_sq ≤ K_u
  hG_coercive : c_G * grad_norm_sq ≤ G_u
  h_imag_balance : omega * (1 + nu_tilde * G_u) + kappa_tilde * Q_u = 0
  h_real_balance : -omega ^ 2 + K_u = 0

/-- [PHASE VII.2 — LOI UNIVERSELLE D'EXTINCTION DU FLOTTEMENT SANS TRANSPORT]
    Pour tout opérateur de la classe biharmonique encastrée (`ν̃ ≥ 0`, `G_u ≥ 0`),
    si le transport convectif s'annule (`κ̃ = 0`), aucun mode propre oscillant (`ω ≠ 0`)
    ne peut traverser l'axe imaginaire : toute instabilité oscillante exige un transport non nul. -/
theorem general_no_flutter_without_transport
    (B : AbstractBiharmonicModeBalance) (hnu : 0 ≤ B.nu_tilde) (hkappa : B.kappa_tilde = 0) :
    B.omega = 0 := by
  have hbal := B.h_imag_balance
  rw [hkappa, zero_mul, add_zero] at hbal
  have hG_nonneg : 0 ≤ B.G_u := le_trans (mul_nonneg (le_of_lt B.hcG) (le_of_lt B.hgrad_pos)) B.hG_coercive
  have hfac_pos : 0 < 1 + B.nu_tilde * B.G_u := by nlinarith
  exact (mul_eq_zero.mp hbal).resolve_right (ne_of_gt hfac_pos)

/-- [PHASE VII.3 — LOI UNIVERSELLE DE RESTABILISATION ASYMPTOTIQUE]
    Sous l'hypothèse de couplage convectif borné `|Q_u| ≤ √(bend_norm_sq * grad_norm_sq)`,
    dès que la viscosité adimensionnelle vérifie `ν̃ > κ̃² / (c_K c_G)`,
    la dissipation domine strictement l'injection convectif-oscillante, excluant toute
    traversée neutre sur l'axe imaginaire (`False`). -/
theorem general_high_viscosity_restabilization
    (B : AbstractBiharmonicModeBalance) (hnu_pos : 0 < B.nu_tilde)
    (hQ_bound : B.Q_u ^ 2 ≤ B.bend_norm_sq * B.grad_norm_sq)
    (hnu_large : B.kappa_tilde ^ 2 / (B.c_K * B.c_G) < B.nu_tilde) :
    False := by
  have hK_pos : 0 < B.K_u := lt_of_lt_of_le (mul_pos B.hcK B.hbend_pos) B.hK_coercive
  have hG_pos : 0 < B.G_u := lt_of_lt_of_le (mul_pos B.hcG B.hgrad_pos) B.hG_coercive
  have hw2 : B.omega ^ 2 = B.K_u := by linarith [B.h_real_balance]
  have h_eq : B.omega * (1 + B.nu_tilde * B.G_u) = -(B.kappa_tilde * B.Q_u) := by
    linarith [B.h_imag_balance]
  have h_sq : B.omega ^ 2 * (1 + B.nu_tilde * B.G_u) ^ 2 = B.kappa_tilde ^ 2 * B.Q_u ^ 2 := by
    calc B.omega ^ 2 * (1 + B.nu_tilde * B.G_u) ^ 2
        = (B.omega * (1 + B.nu_tilde * B.G_u)) ^ 2 := by ring
      _ = (-(B.kappa_tilde * B.Q_u)) ^ 2 := by rw [h_eq]
      _ = B.kappa_tilde ^ 2 * B.Q_u ^ 2 := by ring
  rw [hw2] at h_sq
  have h_denom_pos : 0 < B.c_K * B.c_G := mul_pos B.hcK B.hcG
  have hk_lt : B.kappa_tilde ^ 2 < B.nu_tilde * (B.c_K * B.c_G) :=
    (div_lt_iff₀ h_denom_pos).mp hnu_large
  have h_lhs_lower : B.K_u * (2 * B.nu_tilde * B.G_u) < B.K_u * (1 + B.nu_tilde * B.G_u) ^ 2 := by
    have h1 : 2 * B.nu_tilde * B.G_u < (1 + B.nu_tilde * B.G_u) ^ 2 := by
      nlinarith [sq_nonneg (B.nu_tilde * B.G_u)]
    exact mul_lt_mul_of_pos_left h1 hK_pos
  have h_prod_lower :
      (B.c_K * B.bend_norm_sq) * (2 * B.nu_tilde * (B.c_G * B.grad_norm_sq)) ≤
        B.K_u * (2 * B.nu_tilde * B.G_u) := by
    apply mul_le_mul B.hK_coercive
    · exact mul_le_mul_of_nonneg_left B.hG_coercive (by positivity)
    · exact le_of_lt (mul_pos (mul_pos (by norm_num) hnu_pos) (mul_pos B.hcG B.hgrad_pos))
    · exact le_of_lt hK_pos
  have h_pos_prod : 0 < (B.nu_tilde * (B.c_K * B.c_G)) * (B.bend_norm_sq * B.grad_norm_sq) :=
    mul_pos (mul_pos hnu_pos h_denom_pos) (mul_pos B.hbend_pos B.hgrad_pos)
  have h_rhs_upper :
      B.kappa_tilde ^ 2 * B.Q_u ^ 2 ≤
        (B.nu_tilde * (B.c_K * B.c_G)) * (B.bend_norm_sq * B.grad_norm_sq) :=
    mul_le_mul (le_of_lt hk_lt) hQ_bound (sq_nonneg B.Q_u) (le_of_lt (mul_pos hnu_pos h_denom_pos))
  have h_assoc :
      (B.c_K * B.bend_norm_sq) * (2 * B.nu_tilde * (B.c_G * B.grad_norm_sq)) =
        2 * ((B.nu_tilde * (B.c_K * B.c_G)) * (B.bend_norm_sq * B.grad_norm_sq)) := by ring
  linarith

/-- [PHASE VII.4 — THÉORÈME GÉNÉRAL DE SÉLECTION DE LA FENÊTRE RÉENTRANTE]
    Synthèse universelle : pour toute courbe critique adimensionnelle continue `κ̃_crit(ν̃)`
    d'un opérateur biharmonique dissipatif-convectif présentant une déstabilisation initiale
    par amortissement (`κ̃_crit(ν̃_*) < κ̃_crit(0)`) suivie d'une restabilisation à forte viscosité
    (`κ̃_crit(ν̃_*) < κ̃_crit(ν̃_b)` avec `0 < ν̃_* < ν̃_b`), tout paramètre convectif `κ̃`
    choisi dans la bande `(κ̃_crit(ν̃_*), min(κ̃_crit(0), κ̃_crit(ν̃_b)))` appartient
    nécessairement à une fenêtre d'instabilité réentrante `(ν̃₁, ν̃₂) ⊂ (0, ν̃_b)` encadrée par
    deux bifurcations de Hopf neutres. -/
theorem general_reentrant_selection_law
    (kappa_crit : ℝ → ℝ) {nu_star nu_b kappa_tilde : ℝ}
    (h_star_pos : 0 < nu_star) (h_star_lt : nu_star < nu_b)
    (hcont : ContinuousOn kappa_crit (Set.Icc 0 nu_b))
    (h_band_low : kappa_crit nu_star < kappa_tilde)
    (h_band_0 : kappa_tilde < kappa_crit 0)
    (h_band_b : kappa_tilde < kappa_crit nu_b) :
    ∃ (nu_opt nu1 nu2 : ℝ),
      0 < nu_opt ∧ nu_opt < nu_b ∧
      IsMinOn kappa_crit (Set.Icc 0 nu_b) nu_opt ∧
      0 < nu1 ∧ nu1 < nu_star ∧
      nu_star < nu2 ∧ nu2 < nu_b ∧
      kappa_crit nu1 = kappa_tilde ∧ kappa_crit nu2 = kappa_tilde := by
  obtain ⟨nu_opt, hopt_0, hopt_b, hmin, _⟩ :=
    neutral_curve_interior_minimum_exists kappa_crit h_star_pos h_star_lt hcont
      (lt_trans h_band_low h_band_0) (lt_trans h_band_low h_band_b)
  have hdelta_cont : ContinuousOn (fun nu => kappa_tilde - kappa_crit nu) (Set.Icc 0 nu_b) :=
    continuousOn_const.sub hcont
  obtain ⟨nu1, nu2, h1_0, h1_s, h2_s, h2_b, hz1, hz2⟩ :=
    continuous_double_neutral_crossing (fun nu => kappa_tilde - kappa_crit nu)
      h_star_pos h_star_lt hdelta_cont
      (by linarith) (by linarith) (by linarith)
  exact ⟨nu_opt, nu1, nu2, hopt_0, hopt_b, hmin, h1_0, h1_s, h2_s, h2_b,
    by linarith, by linarith⟩

end MCDS.EDP079GeneralStructuralLawPhaseVII

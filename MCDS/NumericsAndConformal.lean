module

public import Mathlib
public import MCDS.PhysiqueTransmediane

@[expose] public section

namespace PhysiqueTransmediane

-- ============================================================================
-- E.2. DYNAMIQUE DE LYAPUNOV & CONTRACTION EXPONENTIELLE
-- ============================================================================

/-- Fonctionnelle de Lyapunov globale unifiée ℒ(t) = Q(a(t)) + ℐ₀₇₉(t). -/
noncomputable def globalUnifiedLyapunov {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (flow : DynamicRegimicFlow H) (lam : ℕ → ℝ)
    (a : ℝ → ℕ → ℂ) (c : ℝ) (p p_x D_ent : ℝ → ℝ) (t : ℝ) : ℝ :=
  spectralInvariant lam (a t) +
  extendedIndurationCoherenceFunctional
    (flow.R₁ t) (flow.R₂ t) (flow.Φ t) (flow.ψ t) (flow.T₀ t)
    c (p t) (p_x t) (D_ent t)

-- THÉORÈME 3 (Contraction exponentielle globale de ℒ(t) = Q(a(t)) + ℐ₀₇₉(t)) :
-- Si les sous-systèmes spectral et d'induration dissipent avec des taux γ_Q, γ_I ≥ γ_min > 0,
-- alors la fonctionnelle globale ℒ(t) satisfait :
--   0 ≤ ℒ(t) ≤ ℒ(0) · exp(-γ_min · t)   et   lim_{t → +∞} ℒ(t) = 0.
theorem globalUnifiedLyapunov_exponential_contraction {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (flow : DynamicRegimicFlow H)
    {lam : ℕ → ℝ} {lam₀ γ_Q γ_I γ_min c : ℝ}
    (hlam₀ : 0 < lam₀) (hγ_min : 0 < γ_min)
    (hγ_Q : γ_min ≤ γ_Q) (hγ_I : γ_min ≤ γ_I) (hc : 0 < c)
    (hcoerc : ∀ k : ℕ, lam₀ ≤ lam k)
    (a : ℝ → ℕ → ℂ) (p p_x D_ent : ℝ → ℝ)
    (hD : ∀ t : ℝ, 0 ≤ D_ent t)
    (dQ dExt : ℝ → ℝ)
    (h_deriv_Q : ∀ t : ℝ, HasDerivAt (fun s => spectralInvariant lam (a s)) (dQ t) t)
    (h_deriv_Ext : ∀ t : ℝ, HasDerivAt
      (fun s => extendedIndurationCoherenceFunctional
        (flow.R₁ s) (flow.R₂ s) (flow.Φ s) (flow.ψ s) (flow.T₀ s)
        c (p s) (p_x s) (D_ent s))
      (dExt t) t)
    (h_dissip_Q : ∀ t : ℝ, dQ t ≤ -γ_Q * spectralInvariant lam (a t))
    (h_dissip_Ext : ∀ t : ℝ, dExt t ≤ -γ_I *
      extendedIndurationCoherenceFunctional
        (flow.R₁ t) (flow.R₂ t) (flow.Φ t) (flow.ψ t) (flow.T₀ t)
        c (p t) (p_x t) (D_ent t)) :
    (∀ t : ℝ, 0 ≤ t →
      0 ≤ globalUnifiedLyapunov flow lam a c p p_x D_ent t ∧
      globalUnifiedLyapunov flow lam a c p p_x D_ent t ≤
        globalUnifiedLyapunov flow lam a c p p_x D_ent 0 * Real.exp (-γ_min * t)) ∧
    Filter.Tendsto (globalUnifiedLyapunov flow lam a c p p_x D_ent) Filter.atTop (nhds 0) := by
  have hlam_nonneg : ∀ k : ℕ, 0 ≤ lam k := fun k => le_of_lt (lt_of_lt_of_le hlam₀ (hcoerc k))
  have hL_nonneg : ∀ t : ℝ, 0 ≤ globalUnifiedLyapunov flow lam a c p p_x D_ent t := by
    intro t
    unfold globalUnifiedLyapunov extendedIndurationCoherenceFunctional
    have h1 := spectralInvariant_nonneg hlam_nonneg (a t)
    have h2 := masterCoherenceFunctional_nonneg (flow.R₁ t) (flow.R₂ t) (flow.Φ t) (flow.ψ t) (flow.T₀ t)
    have h3 := (indurationGradientEnergy079_nonneg_and_zero_iff hc (p t) (p_x t)).1
    have h4 := hD t
    linarith
  have hL_deriv : ∀ t : ℝ,
      HasDerivAt (globalUnifiedLyapunov flow lam a c p p_x D_ent) (dQ t + dExt t) t :=
    fun t => (h_deriv_Q t).add (h_deriv_Ext t)
  have hL_dissip : ∀ t : ℝ,
      dQ t + dExt t ≤ -γ_min * globalUnifiedLyapunov flow lam a c p p_x D_ent t := by
    intro t
    have hQ_nn : 0 ≤ spectralInvariant lam (a t) := spectralInvariant_nonneg hlam_nonneg (a t)
    have hE_nn : 0 ≤ extendedIndurationCoherenceFunctional
        (flow.R₁ t) (flow.R₂ t) (flow.Φ t) (flow.ψ t) (flow.T₀ t)
        c (p t) (p_x t) (D_ent t) := by
      unfold extendedIndurationCoherenceFunctional
      have h2 := masterCoherenceFunctional_nonneg (flow.R₁ t) (flow.R₂ t) (flow.Φ t) (flow.ψ t) (flow.T₀ t)
      have h3 := (indurationGradientEnergy079_nonneg_and_zero_iff hc (p t) (p_x t)).1
      have h4 := hD t
      linarith
    unfold globalUnifiedLyapunov
    nlinarith [h_dissip_Q t, h_dissip_Ext t]
  let g : ℝ → ℝ := fun s =>
    globalUnifiedLyapunov flow lam a c p p_x D_ent s * Real.exp (γ_min * s)
  have hg_deriv : ∀ s : ℝ,
      HasDerivAt g
        (((dQ s + dExt s) + γ_min * globalUnifiedLyapunov flow lam a c p p_x D_ent s) *
          Real.exp (γ_min * s)) s := by
    intro s
    have h_arg : HasDerivAt (fun u : ℝ => γ_min * u) γ_min s := by
      simpa using (hasDerivAt_id s).const_mul γ_min
    have h_exp : HasDerivAt (fun u : ℝ => Real.exp (γ_min * u)) (Real.exp (γ_min * s) * γ_min) s :=
      h_arg.exp
    convert (hL_deriv s).mul h_exp using 1
    ring
  have hg_diff : Differentiable ℝ g := fun s => (hg_deriv s).differentiableAt
  have hg_anti : AntitoneOn g (Set.Ici (0 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
      hg_diff.continuous.continuousOn hg_diff.differentiableOn ?_
    intro s _
    rw [(hg_deriv s).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hL_dissip s]) (le_of_lt (Real.exp_pos _))
  have h_decay : ∀ t : ℝ, 0 ≤ t →
      0 ≤ globalUnifiedLyapunov flow lam a c p p_x D_ent t ∧
      globalUnifiedLyapunov flow lam a c p p_x D_ent t ≤
        globalUnifiedLyapunov flow lam a c p p_x D_ent 0 * Real.exp (-γ_min * t) := by
    intro t ht
    have h_le0 : g t ≤ g 0 := hg_anti (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr ht) ht
    dsimp [g] at h_le0
    simp only [mul_zero, Real.exp_zero, mul_one] at h_le0
    have h_mul := mul_le_mul_of_nonneg_right h_le0 (le_of_lt (Real.exp_pos (-γ_min * t)))
    have h_cancel :
        globalUnifiedLyapunov flow lam a c p p_x D_ent t * Real.exp (γ_min * t) * Real.exp (-γ_min * t) =
        globalUnifiedLyapunov flow lam a c p p_x D_ent t := by
      rw [mul_assoc, ← Real.exp_add]
      have h_sum : γ_min * t + -γ_min * t = 0 := by ring
      rw [h_sum, Real.exp_zero, mul_one]
    exact ⟨hL_nonneg t, by linarith⟩
  have h_lim : Filter.Tendsto (globalUnifiedLyapunov flow lam a c p p_x D_ent) Filter.atTop (nhds 0) := by
    have h_low : ∀ᶠ t : ℝ in Filter.atTop,
        (0 : ℝ) ≤ globalUnifiedLyapunov flow lam a c p p_x D_ent t :=
      Filter.Eventually.of_forall hL_nonneg
    have h_up : ∀ᶠ t : ℝ in Filter.atTop,
        globalUnifiedLyapunov flow lam a c p p_x D_ent t ≤
          globalUnifiedLyapunov flow lam a c p p_x D_ent 0 * Real.exp (-γ_min * t) := by
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      exact (h_decay t ht).2
    have h_exp_lim :
        Filter.Tendsto
          (fun t : ℝ => globalUnifiedLyapunov flow lam a c p p_x D_ent 0 * Real.exp (-γ_min * t))
          Filter.atTop (nhds 0) := by
      have h_lin : Filter.Tendsto (fun t : ℝ => -γ_min * t) Filter.atTop Filter.atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ_min) Filter.tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp h_lin).const_mul
        (globalUnifiedLyapunov flow lam a c p p_x D_ent 0)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_exp_lim h_low h_up
  exact ⟨h_decay, h_lim⟩

-- THÉORÈME 4 (Amortissement exponentiel du gradient d'induration et de la traînée) :
-- Sous contraction globale de ℒ(t), le gradient d'induration (1/2) c p(t)² p_x(t)² et
-- le défaut d'interface s'amortissent exponentiellement :
--   (1/2) c p(t)² p_x(t)² ≤ ℒ(0) · exp(-γ_min · t).
theorem global_lyapunov_exponential_induration_damping {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (flow : DynamicRegimicFlow H)
    {lam : ℕ → ℝ} {lam₀ γ_min c : ℝ}
    (hlam₀ : 0 < lam₀) (_hc : 0 < c)
    (hcoerc : ∀ k : ℕ, lam₀ ≤ lam k)
    (a : ℝ → ℕ → ℂ) (p p_x D_ent : ℝ → ℝ)
    (hD : ∀ t : ℝ, 0 ≤ D_ent t)
    (h_contr : ∀ t : ℝ, 0 ≤ t →
      globalUnifiedLyapunov flow lam a c p p_x D_ent t ≤
        globalUnifiedLyapunov flow lam a c p p_x D_ent 0 * Real.exp (-γ_min * t))
    {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * c * (p t) ^ 2 * (p_x t) ^ 2 ≤
      globalUnifiedLyapunov flow lam a c p p_x D_ent 0 * Real.exp (-γ_min * t) := by
  have hlam_nonneg : ∀ k : ℕ, 0 ≤ lam k := fun k => le_of_lt (lt_of_lt_of_le hlam₀ (hcoerc k))
  have hQ_nn : 0 ≤ spectralInvariant lam (a t) := spectralInvariant_nonneg hlam_nonneg (a t)
  have hI_nn : 0 ≤ masterCoherenceFunctional (flow.R₁ t) (flow.R₂ t) (flow.Φ t) (flow.ψ t) (flow.T₀ t) :=
    masterCoherenceFunctional_nonneg _ _ _ _ _
  have hD_nn : 0 ≤ D_ent t := hD t
  have h_le_L : (1 / 2 : ℝ) * c * (p t) ^ 2 * (p_x t) ^ 2 ≤
      globalUnifiedLyapunov flow lam a c p p_x D_ent t := by
    unfold globalUnifiedLyapunov extendedIndurationCoherenceFunctional indurationGradientEnergy079
    linarith
  exact le_trans h_le_L (h_contr t ht)

-- THÉORÈME 5 (Témoin constructif de relaxation sur H₂ = ℂ² : Air ↔ Eau) :
-- Instancie le flot stationnaire accordé sur H₂ = ℂ² (Φ_star, T₀ = -2, modes nuls)
-- et certifie l'annulation exacte et permanente de la fonctionnelle de Lyapunov globale
-- ℒ(t) = 0 pour tout t ∈ ℝ.
theorem twoMode_stationary_lyapunov_witness (ψ : TwoModeHilbert) (c : ℝ) :
    let flow : DynamicRegimicFlow TwoModeHilbert := {
      R₁ := fun _ => airMediumRegime2D
      R₂ := fun _ => waterMediumRegime2D
      Φ := fun _ => (twoModeStarEquiv : TwoModeHilbert →L[ℂ] TwoModeHilbert)
      ψ := fun _ => ψ
      T₀ := fun _ => -2
    }
    ∀ t : ℝ,
      globalUnifiedLyapunov flow (fun k : ℕ => (k : ℝ) + 1)
        (fun _ _ => 0) c (fun _ => 0) (fun _ => 0) (fun _ => 0) t = 0 := by
  intro flow t
  unfold globalUnifiedLyapunov spectralInvariant extendedIndurationCoherenceFunctional
    indurationGradientEnergy079
  have hQ0 : (∑' k : ℕ, ((k : ℝ) + 1) * ‖(0 : ℂ)‖ ^ 2) = 0 := by
    simp
  have hM0 : masterCoherenceFunctional airMediumRegime2D waterMediumRegime2D
      (twoModeStarEquiv : TwoModeHilbert →L[ℂ] TwoModeHilbert) ψ (-2) = 0 :=
    (twoMode_transMed_to_specEvol_witness ψ).1
  dsimp [flow]
  rw [hQ0, hM0]
  ring

-- ============================================================================
-- E.3. ANALYSE NUMÉRIQUE CERTIFIÉE : SCHÉMAS DISCRETS
-- ============================================================================

/-- Suite discrète d'états régimiques aux instants t_n = n · Δt (n ∈ ℕ). -/
structure DiscreteRegimicTrajectory (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  R₁ : ℕ → ActiveMediumRegime H
  R₂ : ℕ → ActiveMediumRegime H
  Φ : ℕ → (H →L[ℂ] H)
  ψ : ℕ → H
  T₀ : ℕ → ℝ
  a : ℕ → ℕ → ℂ
  p : ℕ → ℝ
  p_x : ℕ → ℝ
  D_ent : ℕ → ℝ

/-- Évaluation discrète ℒ_n de la fonctionnelle de Lyapunov globale unifiée à l'itération n. -/
noncomputable def discreteUnifiedLyapunov {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (traj : DiscreteRegimicTrajectory H) (lam : ℕ → ℝ) (c : ℝ) (n : ℕ) : ℝ :=
  spectralInvariant lam (traj.a n) +
  extendedIndurationCoherenceFunctional
    (traj.R₁ n) (traj.R₂ n) (traj.Φ n) (traj.ψ n) (traj.T₀ n)
    c (traj.p n) (traj.p_x n) (traj.D_ent n)

-- LEMME AUXILIAIRE : Positivité de l'énergie discrète ℒ_n ≥ 0.
lemma discreteUnifiedLyapunov_nonneg {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (traj : DiscreteRegimicTrajectory H)
    {lam : ℕ → ℝ} (hlam : ∀ k : ℕ, 0 ≤ lam k)
    {c : ℝ} (hc : 0 < c)
    (hD : ∀ n : ℕ, 0 ≤ traj.D_ent n) (n : ℕ) :
    0 ≤ discreteUnifiedLyapunov traj lam c n := by
  unfold discreteUnifiedLyapunov extendedIndurationCoherenceFunctional
  have h1 := spectralInvariant_nonneg hlam (traj.a n)
  have h2 := masterCoherenceFunctional_nonneg
    (traj.R₁ n) (traj.R₂ n) (traj.Φ n) (traj.ψ n) (traj.T₀ n)
  have h3 := (indurationGradientEnergy079_nonneg_and_zero_iff hc (traj.p n) (traj.p_x n)).1
  have h4 := hD n
  linarith

-- THÉORÈME 6 (Contraction inconditionnelle du schéma d'Euler implicite) :
-- Si un schéma discret de pas Δt > 0 vérifie la dissipation implicite
--   (ℒ_{n+1} - ℒ_n) / Δt ≤ -γ_min · ℒ_{n+1}  (avec γ_min > 0),
-- alors pour tout pas Δt > 0 (sans condition CFL restrictive) et tout n ∈ ℕ :
--   0 ≤ ℒ_n ≤ (1 + γ_min · Δt)⁻¹ ^ n · ℒ_0.
theorem implicitEuler_lyapunov_contraction {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (traj : DiscreteRegimicTrajectory H)
    {lam : ℕ → ℝ} (hlam : ∀ k : ℕ, 0 ≤ lam k)
    {c γ_min dt : ℝ} (hc : 0 < c) (hγ : 0 < γ_min) (hdt : 0 < dt)
    (hD : ∀ n : ℕ, 0 ≤ traj.D_ent n)
    (h_imp : ∀ n : ℕ,
      (discreteUnifiedLyapunov traj lam c (n + 1) - discreteUnifiedLyapunov traj lam c n) / dt ≤
        -γ_min * discreteUnifiedLyapunov traj lam c (n + 1)) :
    ∀ n : ℕ,
      0 ≤ discreteUnifiedLyapunov traj lam c n ∧
      discreteUnifiedLyapunov traj lam c n ≤
        ((1 + γ_min * dt)⁻¹) ^ n * discreteUnifiedLyapunov traj lam c 0 := by
  have h_den_pos : 0 < 1 + γ_min * dt := by positivity
  have h_step : ∀ n : ℕ,
      discreteUnifiedLyapunov traj lam c (n + 1) ≤
        (1 + γ_min * dt)⁻¹ * discreteUnifiedLyapunov traj lam c n := by
    intro n
    have h1 := (div_le_iff₀ hdt).mp (h_imp n)
    have h2 : (1 + γ_min * dt) * discreteUnifiedLyapunov traj lam c (n + 1) ≤
        discreteUnifiedLyapunov traj lam c n := by linarith
    rw [inv_mul_eq_div, le_div_iff₀ h_den_pos, mul_comm]
    exact h2
  intro n
  refine ⟨discreteUnifiedLyapunov_nonneg traj hlam hc hD n, ?_⟩
  induction n with
  | zero =>
    simp
  | succ k ih =>
    calc discreteUnifiedLyapunov traj lam c (k + 1)
        ≤ (1 + γ_min * dt)⁻¹ * discreteUnifiedLyapunov traj lam c k := h_step k
      _ ≤ (1 + γ_min * dt)⁻¹ *
            (((1 + γ_min * dt)⁻¹) ^ k * discreteUnifiedLyapunov traj lam c 0) :=
          mul_le_mul_of_nonneg_left ih (inv_nonneg.mpr (le_of_lt h_den_pos))
      _ = ((1 + γ_min * dt)⁻¹) ^ (k + 1) * discreteUnifiedLyapunov traj lam c 0 := by
          rw [pow_succ', mul_assoc]

-- THÉORÈME 7 (Stabilité inconditionnelle d'ordre 2 — Schéma de Crank-Nicolson) :
-- Si un schéma centré vérifie la loi dissipative symétrique
--   (ℒ_{n+1} - ℒ_n) / Δt ≤ -(γ_min / 2) · (ℒ_{n+1} + ℒ_n)
-- avec 0 < γ_min · Δt ≤ 2, alors :
--   ℒ_{n+1} ≤ ((1 - (γ_min * Δt) / 2) / (1 + (γ_min * Δt) / 2)) · ℒ_n ≤ ℒ_n.
theorem crankNicolson_lyapunov_unconditional_stability {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (traj : DiscreteRegimicTrajectory H)
    {lam : ℕ → ℝ} (hlam : ∀ k : ℕ, 0 ≤ lam k)
    {c γ_min dt : ℝ} (hc : 0 < c) (hγ : 0 < γ_min) (hdt : 0 < dt)
    (_h_cfl2 : γ_min * dt ≤ 2)
    (hD : ∀ n : ℕ, 0 ≤ traj.D_ent n)
    (h_cn : ∀ n : ℕ,
      (discreteUnifiedLyapunov traj lam c (n + 1) - discreteUnifiedLyapunov traj lam c n) / dt ≤
        -(γ_min / 2) *
          (discreteUnifiedLyapunov traj lam c (n + 1) + discreteUnifiedLyapunov traj lam c n))
    (n : ℕ) :
    discreteUnifiedLyapunov traj lam c (n + 1) ≤
      ((1 - (γ_min * dt) / 2) / (1 + (γ_min * dt) / 2)) *
        discreteUnifiedLyapunov traj lam c n ∧
    discreteUnifiedLyapunov traj lam c (n + 1) ≤ discreteUnifiedLyapunov traj lam c n := by
  have h1 := (div_le_iff₀ hdt).mp (h_cn n)
  have h_den_pos : 0 < 1 + (γ_min * dt) / 2 := by positivity
  have h_rearr :
      (1 + (γ_min * dt) / 2) * discreteUnifiedLyapunov traj lam c (n + 1) ≤
      (1 - (γ_min * dt) / 2) * discreteUnifiedLyapunov traj lam c n := by
    linarith
  have h_bound :
      discreteUnifiedLyapunov traj lam c (n + 1) ≤
        ((1 - (γ_min * dt) / 2) / (1 + (γ_min * dt) / 2)) *
          discreteUnifiedLyapunov traj lam c n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h_den_pos, mul_comm]
    exact h_rearr
  have h_Ln_nn : 0 ≤ discreteUnifiedLyapunov traj lam c n :=
    discreteUnifiedLyapunov_nonneg traj hlam hc hD n
  have h_ratio_le_one : (1 - (γ_min * dt) / 2) / (1 + (γ_min * dt) / 2) ≤ 1 := by
    rw [div_le_one h_den_pos]
    have h_prod_pos : 0 < γ_min * dt := mul_pos hγ hdt
    linarith
  refine ⟨h_bound, ?_⟩
  have h_step_le :
      ((1 - (γ_min * dt) / 2) / (1 + (γ_min * dt) / 2)) *
        discreteUnifiedLyapunov traj lam c n ≤
      1 * discreteUnifiedLyapunov traj lam c n :=
    mul_le_mul_of_nonneg_right h_ratio_le_one h_Ln_nn
  linarith

-- THÉORÈME 8 (Prévention discrète d'explosion numérique du gradient d'induration) :
-- Le long de toute simulation vérifiant le schéma d'Euler implicite (Théorème 85),
-- l'énergie discrète de gradient d'induration (1/2) c p_n² (p_x)_n² est bornée
-- uniformément à chaque pas n :
--   (1/2) c p_n² (p_x)_n² ≤ (1 + γ_min · Δt)⁻¹ ^ n · ℒ_0.
theorem discrete_induration_blowup_prevention {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (traj : DiscreteRegimicTrajectory H)
    {lam : ℕ → ℝ} (hlam : ∀ k : ℕ, 0 ≤ lam k)
    {c γ_min dt : ℝ} (hc : 0 < c) (hγ : 0 < γ_min) (hdt : 0 < dt)
    (hD : ∀ n : ℕ, 0 ≤ traj.D_ent n)
    (h_imp : ∀ n : ℕ,
      (discreteUnifiedLyapunov traj lam c (n + 1) - discreteUnifiedLyapunov traj lam c n) / dt ≤
        -γ_min * discreteUnifiedLyapunov traj lam c (n + 1))
    (n : ℕ) :
    (1 / 2 : ℝ) * c * (traj.p n) ^ 2 * (traj.p_x n) ^ 2 ≤
      ((1 + γ_min * dt)⁻¹) ^ n * discreteUnifiedLyapunov traj lam c 0 := by
  have hQ_nn : 0 ≤ spectralInvariant lam (traj.a n) := spectralInvariant_nonneg hlam (traj.a n)
  have hI_nn : 0 ≤ masterCoherenceFunctional
      (traj.R₁ n) (traj.R₂ n) (traj.Φ n) (traj.ψ n) (traj.T₀ n) :=
    masterCoherenceFunctional_nonneg _ _ _ _ _
  have hD_nn : 0 ≤ traj.D_ent n := hD n
  have h_le_Ln : (1 / 2 : ℝ) * c * (traj.p n) ^ 2 * (traj.p_x n) ^ 2 ≤
      discreteUnifiedLyapunov traj lam c n := by
    unfold discreteUnifiedLyapunov extendedIndurationCoherenceFunctional indurationGradientEnergy079
    linarith
  exact le_trans h_le_Ln
    (implicitEuler_lyapunov_contraction traj hlam hc hγ hdt hD h_imp n).2

-- THÉORÈME 9 (Cohérence discrète exacte sur ℂ² : préservation de l'équilibre ℒ_n = 0) :
-- Certifie que la trajectoire stationnaire accordée Air ↔ Eau sur H₂ = ℂ²
-- conserve exactement ℒ_n = 0 à toutes les itérations numériques n ∈ ℕ.
theorem twoMode_discrete_step_consistency (ψ : TwoModeHilbert) (c : ℝ) :
    let traj : DiscreteRegimicTrajectory TwoModeHilbert := {
      R₁ := fun _ => airMediumRegime2D
      R₂ := fun _ => waterMediumRegime2D
      Φ := fun _ => (twoModeStarEquiv : TwoModeHilbert →L[ℂ] TwoModeHilbert)
      ψ := fun _ => ψ
      T₀ := fun _ => -2
      a := fun _ _ => 0
      p := fun _ => 0
      p_x := fun _ => 0
      D_ent := fun _ => 0
    }
    ∀ n : ℕ,
      discreteUnifiedLyapunov traj (fun k : ℕ => (k : ℝ) + 1) c n = 0 := by
  intro traj n
  exact twoMode_stationary_lyapunov_witness ψ c (n : ℝ)

-- ============================================================================
-- E.4. GÉOMÉTRIE CONFORME 4D & COUPLAGE TENSORIEL
-- ============================================================================

/-- Signature lorentzienne 4D η_μν = diag(-1, +1, +1, +1) sur `Fin 4`. -/
def minkowskiMetric4D (μ ν : Fin 4) : ℝ :=
  if μ = ν then (if μ = 0 then -1 else 1) else 0

/-- Métrique conforme transmédiane 4D induite par le facteur conforme Ω(x) = μ(x) > 0 :
    g_μν(x) = μ(x)² · η_μν. -/
def conformalMetric4D (μ_val : ℝ) (μ ν : Fin 4) : ℝ :=
  μ_val ^ 2 * minkowskiMetric4D μ ν

/-- Métrique conforme inverse g^μν(x) = μ(x)⁻² · η^μν. -/
noncomputable def inverseConformalMetric4D (μ_val : ℝ) (μ ν : Fin 4) : ℝ :=
  (μ_val ^ 2)⁻¹ * minkowskiMetric4D μ ν

/-- Déterminant lorentzien de la métrique conforme 4D :
    det(g_μν) = -μ(x)⁸  (donc √(-det g) = μ(x)⁴ pour μ(x) > 0). -/
def conformalMetric4DDet (μ_val : ℝ) : ℝ :=
  -(μ_val ^ 8)

-- THÉORÈME 10 (Inversion exacte, signature & élément de volume √(-det g) = μ⁴ en 4D) :
-- Pour tout facteur conforme strictement positif μ(x) > 0 :
--   1. ∑_α g_μα(x) · g^αν(x) = δ_μ^ν (inversion tensorielle exacte en 4D),
--   2. det(g_μν) = -μ(x)⁸ < 0 (préservation du caractère lorentzien),
--   3. √(-det(g_μν)) = μ(x)⁴ (élément de volume invariant conforme 4D).
theorem conformalMetric4D_algebraic_properties {μ_val : ℝ} (hμ : 0 < μ_val) :
    (∀ μ ν : Fin 4,
      (∑ α : Fin 4, conformalMetric4D μ_val μ α * inverseConformalMetric4D μ_val α ν) =
        if μ = ν then 1 else 0) ∧
    conformalMetric4DDet μ_val < 0 ∧
    Real.sqrt (-conformalMetric4DDet μ_val) = μ_val ^ 4 := by
  have hμ_sq_ne : μ_val ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hμ)
  refine ⟨?_, ?_, ?_⟩
  · intro μ ν
    unfold conformalMetric4D inverseConformalMetric4D minkowskiMetric4D
    fin_cases μ <;> fin_cases ν <;>
    · simp only [Fin.sum_univ_four]
      norm_num
      try field_simp [hμ_sq_ne]
  · unfold conformalMetric4DDet
    have h8 : 0 < μ_val ^ 8 := pow_pos hμ 8
    linarith
  · unfold conformalMetric4DDet
    have h_rew : -(-(μ_val ^ 8)) = (μ_val ^ 4) ^ 2 := by ring
    rw [h_rew, Real.sqrt_sq (pow_nonneg (le_of_lt hμ) 4)]

/-- Courbure scalaire conforme en dimension D = 4 pour un facteur conforme Ω = μ(x) :
    R_conf(μ, □μ) = -6 · (□μ) / μ³  (en métrique plate η_μν). -/
noncomputable def conformalScalarCurvature4D (μ_val box_μ : ℝ) : ℝ :=
  -6 * box_μ / μ_val ^ 3

/-- Tenseur d'Einstein conforme diagonal G_μμ^conf(μ, ∇²μ, □μ, Λ) en dimension D = 4 :
    G_μμ^conf = R_μμ^conf - (1/2) g_μμ R_conf + Λ g_μμ. -/
noncomputable def conformalEinsteinComponent4D
    (μ_val R_ric_diag box_μ Λ : ℝ) (α : Fin 4) : ℝ :=
  regimicEinsteinTensor
    R_ric_diag
    (conformalMetric4D μ_val α α)
    (conformalScalarCurvature4D μ_val box_μ)
    Λ

-- THÉORÈME 11 (Annulation de la courbure conforme 4D sur toute onde harmonique □μ = 0) :
-- Si le champ de transmissibilité μ(x) > 0 vérifie l'équation d'onde de d'Alembert
--   □μ = 0  (régime transmédian sans source),
-- alors la courbure scalaire conforme R_conf = 0 s'annule identiquement en 4D.
theorem conformalScalarCurvature4D_vanishes_on_harmonic_medium
    {μ_val box_μ : ℝ} (h_wave : box_μ = 0) :
    conformalScalarCurvature4D μ_val box_μ = 0 := by
  unfold conformalScalarCurvature4D
  rw [h_wave]
  ring

-- THÉORÈME 12 (Couplage exact 4D entre métrique conforme g_μν = μ² η_μν et δT_μν^vac) :
-- Pour toute constante G > 0, tout facteur conforme μ(x) > 0 et toute composante α ∈ Fin 4,
-- la perturbation du tenseur énergie-impulsion du vide actif δT_αα^vac est liée à la
-- géométrie conforme 4D par la loi de réponse élastique :
--   δT_αα^vac = -κ_vac · (R_αα - (1/2) μ² η_αα (-6 □μ / μ³) + Λ μ² η_αα).
-- En particulier, lorsque □μ = 0, Λ = 0 et R_αα = 0, le vide actif 4D est à l'équilibre
-- (δT_αα^vac = 0) quel que soit le contraste de densité μ(x) > 0.
theorem conformal4D_vacuum_tensor_coupling
    {G μ_val R_ric_diag box_μ Λ : ℝ} (hG : 0 < G) (α : Fin 4) :
    activeVacuumTensorPerturbation G
        R_ric_diag
        (conformalMetric4D μ_val α α)
        (conformalScalarCurvature4D μ_val box_μ)
        Λ =
      -vacuumGeometricElasticity G *
        conformalEinsteinComponent4D μ_val R_ric_diag box_μ Λ α ∧
    ((R_ric_diag = 0 ∧ box_μ = 0 ∧ Λ = 0) →
      activeVacuumTensorPerturbation G
        R_ric_diag
        (conformalMetric4D μ_val α α)
        (conformalScalarCurvature4D μ_val box_μ)
        Λ = 0) := by
  refine ⟨?_, ?_⟩
  · exact (vacuum_geometric_elasticity_law hG
      R_ric_diag
      (conformalMetric4D μ_val α α)
      (conformalScalarCurvature4D μ_val box_μ)
      Λ).2.1
  · rintro ⟨hR, hbox, hΛ⟩
    apply vacuum_perturbation_vanishes_at_stabilized_geometry
    unfold regimicEinsteinTensor conformalScalarCurvature4D
    rw [hR, hbox, hΛ]
    ring

-- THÉORÈME 13 (Invariance de la vitesse de phase lumineuse / causale sous g_μν = μ² η_μν) :
-- Pour tout quadrivecteur nul ds²_η = -dt² + dx² + dy² + dz² = 0 et tout μ(x) > 0,
-- l'intervalle conforme 4D ds²_g = μ(x)² · ds²_η s'annule également (ds²_g = 0),
-- garantissant la préservation des cônes de lumière et l'absence de violation causale
-- lors du franchissement d'une interface transmédiane.
theorem conformalMetric4D_preserves_light_cones
    {μ_val dt dx dy dz : ℝ} (hμ : 0 < μ_val)
    (h_null : -dt ^ 2 + dx ^ 2 + dy ^ 2 + dz ^ 2 = 0) :
    μ_val ^ 2 * (-dt ^ 2 + dx ^ 2 + dy ^ 2 + dz ^ 2) = 0 ∧
    (μ_val ^ 2 * (-dt ^ 2 + dx ^ 2 + dy ^ 2 + dz ^ 2) = 0 ↔
      -dt ^ 2 + dx ^ 2 + dy ^ 2 + dz ^ 2 = 0) := by
  have hμ_sq_ne : μ_val ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hμ)
  refine ⟨by rw [h_null, mul_zero], ?_⟩
  exact mul_eq_zero_iff_left hμ_sq_ne

-- ============================================================================
-- E.5. GÉODÉSIQUES 4D & CONSERVATION COVARIANTE
-- ============================================================================

/-- Produit scalaire lorentzien conforme 4D g(u, v) = μ² · (-u₀ v₀ + u₁ v₁ + u₂ v₂ + u₃ v₃). -/
def conformalInner4D (μ_val : ℝ) (u v : Fin 4 → ℝ) : ℝ :=
  ∑ α : Fin 4, ∑ β : Fin 4, conformalMetric4D μ_val α β * u α * v β

/-- Norme lorentzienne conforme carrée g(u, u). -/
def conformalNormSq4D (μ_val : ℝ) (u : Fin 4 → ℝ) : ℝ :=
  conformalInner4D μ_val u u

/-- Vecteur de courbure géodésique conforme 4D avec force de gradient conforme :
    a_geod^ν = du^ν/dτ + Γ^ν_{αβ} u^α u^β - F_conf^ν. -/
def conformalGeodesicResidual4D (du_dtau christoffel_term force_conf : Fin 4 → ℝ) (ν : Fin 4) : ℝ :=
  du_dtau ν + christoffel_term ν - force_conf ν

-- THÉORÈME 14 (Invariant de normalisation des géodésiques massives et nulles en 4D) :
-- Le long de toute courbe 4D x^μ(τ) transportant parallèlement sa quadrivitesse u^μ
-- (d/dτ g(u, u) = 0), la norme conforme g(u, u) est un invariant exact du mouvement :
--   1. Si g(u(0), u(0)) = -μ(0)² (trajectoire massive normalisée), alors g(u(τ), u(τ)) = -μ(0)² ;
--   2. Si g(u(0), u(0)) = 0 (géodésique nulle / photon transmédian), alors g(u(τ), u(τ)) = 0
--      pour tout τ ∈ ℝ (aucune transition d'un mode lumineux vers un mode tachyonique).
theorem conformalGeodesic4D_norm_invariant
    (μ_fn : ℝ → ℝ) (u_fn : ℝ → Fin 4 → ℝ)
    (h_parallel : ∀ τ : ℝ,
      HasDerivAt (fun s => conformalNormSq4D (μ_fn s) (u_fn s)) 0 τ)
    (τ : ℝ) :
    conformalNormSq4D (μ_fn τ) (u_fn τ) = conformalNormSq4D (μ_fn 0) (u_fn 0) := by
  have h_diff : Differentiable ℝ (fun s => conformalNormSq4D (μ_fn s) (u_fn s)) :=
    fun s => (h_parallel s).differentiableAt
  have h_mono : Monotone (fun s => conformalNormSq4D (μ_fn s) (u_fn s)) :=
    monotone_of_deriv_nonneg h_diff (fun s => by rw [(h_parallel s).deriv])
  have h_anti : Antitone (fun s => conformalNormSq4D (μ_fn s) (u_fn s)) :=
    antitone_of_deriv_nonpos h_diff (fun s => by rw [(h_parallel s).deriv])
  rcases le_total τ 0 with h_le | h_ge
  · exact le_antisymm (h_mono h_le) (h_anti h_le)
  · exact le_antisymm (h_anti h_ge) (h_mono h_ge)

-- THÉORÈME 15 (Déviation géodésique conforme & reparamétrisation affine des rayons nuls) :
-- En géométrie conforme 4D g_μν = μ(x)² η_μν, le terme de connexion de Weyl ajoute une
-- accélération conforme proportionnelle au gradient ln μ :
--   F_conf^ν = -2 (u^α ∂_α ln μ) u^ν + g(u, u) g^{να} ∂_α ln μ.
-- Dès que la trajectoire est NULLE (g(u, u) = 0), le terme transverse disparaît
-- identiquement (g(u, u) · grad_term = 0) : la trajectoire spatiale est strictement
-- invariante par changement conforme (reparamétrisation affine pure).
noncomputable def weylConformalForce4D
    (u_dot_grad_lnμ u_norm_sq grad_lnμ_up : ℝ) (u_comp : ℝ) : ℝ :=
  -2 * u_dot_grad_lnμ * u_comp + u_norm_sq * grad_lnμ_up

theorem null_geodesic_conformal_invariance_4D
    (u_dot_grad_lnμ grad_lnμ_up u_comp : ℝ) :
    weylConformalForce4D u_dot_grad_lnμ 0 grad_lnμ_up u_comp =
      (-2 * u_dot_grad_lnμ) * u_comp := by
  unfold weylConformalForce4D
  ring

-- THÉORÈME 16 (Identité de Bianchi contractée & loi de conservation ∇_μ δT^μν_vac = 0) :
-- Puisque δT^μν_vac = -κ_vac · (G^μν + Λ g^μν) avec κ_vac = 1/(8π G) constant :
--   1. La divergence covariante satisfait ∇_μ δT^μν_vac = -κ_vac · (∇_μ G^μν + Λ ∇_μ g^μν) ;
--   2. Par l'identité de Bianchi contractée (∇_μ G^μν = 0) et la compatibilité métrique
--      (∇_μ g^μν = 0), la divergence covariante de la perturbation du vide actif s'annule
--      identiquement : ∇_μ δT^μν_vac = 0 (conservation locale de l'énergie-impulsion 4D).
noncomputable def covariantDivVacuumTensor4D
    (G_grav div_einstein Λ div_metric : ℝ) : ℝ :=
  -vacuumGeometricElasticity G_grav * (div_einstein + Λ * div_metric)

theorem bianchi_implies_vacuum_tensor_conservation_4D
    {G_grav div_einstein Λ div_metric : ℝ}
    (h_bianchi : div_einstein = 0)
    (h_metric_compat : div_metric = 0) :
    covariantDivVacuumTensor4D G_grav div_einstein Λ div_metric = 0 := by
  unfold covariantDivVacuumTensor4D
  rw [h_bianchi, h_metric_compat]
  ring

-- THÉORÈME 17 (Synthèse 4D : Cohérence causale, conservation ∇_μ δT^μν_vac = 0 & vide stabilisé) :
-- Réunit les résultats géométriques 4D pour tout facteur conforme μ(x) > 0 :
--   1. Conservation stricte des cônes de lumière (ds²_g = 0 ↔ ds²_η = 0),
--   2. Préservation des trajectoires nulles sous transformation conforme,
--   3. Conservation covariante locale de l'énergie-impulsion du vide (∇_μ δT^μν_vac = 0),
--   4. Annulation de δT^vac sur tout régime harmonique plat (R = 0, □μ = 0, Λ = 0).
theorem conformal4D_complete_relativistic_synthesis
    {G_grav μ_val dt dx dy dz u_dot_grad grad_up u_comp div_G Λ div_g : ℝ}
    (hG : 0 < G_grav) (hμ : 0 < μ_val)
    (h_null : -dt ^ 2 + dx ^ 2 + dy ^ 2 + dz ^ 2 = 0)
    (h_bianchi : div_G = 0) (h_compat : div_g = 0)
    (α : Fin 4) :
    μ_val ^ 2 * (-dt ^ 2 + dx ^ 2 + dy ^ 2 + dz ^ 2) = 0 ∧
    weylConformalForce4D u_dot_grad 0 grad_up u_comp = (-2 * u_dot_grad) * u_comp ∧
    covariantDivVacuumTensor4D G_grav div_G Λ div_g = 0 ∧
    activeVacuumTensorPerturbation G_grav
      0 (conformalMetric4D μ_val α α) (conformalScalarCurvature4D μ_val 0) 0 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (conformalMetric4D_preserves_light_cones hμ h_null).1
  · exact null_geodesic_conformal_invariance_4D u_dot_grad grad_up u_comp
  · exact bianchi_implies_vacuum_tensor_conservation_4D h_bianchi h_compat
  · exact (conformal4D_vacuum_tensor_coupling hG α).2 ⟨rfl, rfl, rfl⟩

-- ============================================================================
-- E.6. INFÉRENCE BAYÉSIENNE SUR MODÈLES THÉORIQUES
-- ============================================================================

/-- Modèle d'inférence bayésienne comparant la théorie transmédiane H
    au modèle hydrodynamique/relativiste standard H₀ face à une observation E :
    - `prior_H` : probabilité a priori P(H) ∈ (0, 1),
    - `likelihood_H` : vraisemblance P(E | H) des données sous la théorie transmédiane,
    - `likelihood_H0` : vraisemblance P(E | H₀) des données sous le modèle standard. -/
structure BayesianTheoryTest where
  prior_H : ℝ
  likelihood_H : ℝ
  likelihood_H0 : ℝ
  prior_pos : 0 < prior_H
  prior_lt_one : prior_H < 1
  lik_H_pos : 0 < likelihood_H
  lik_H0_pos : 0 < likelihood_H0

/-- Facteur de Bayes B₁₀ = P(E | H) / P(E | H₀) mesurant le gain de preuve empirique. -/
noncomputable def bayesFactor (bt : BayesianTheoryTest) : ℝ :=
  bt.likelihood_H / bt.likelihood_H0

/-- Probabilité a posteriori P(H | E) selon le théorème de Bayes :
    P(H | E) = (P(E | H) · P(H)) / (P(E | H) · P(H) + P(E | H₀) · (1 - P(H))). -/
noncomputable def posteriorProbability (bt : BayesianTheoryTest) : ℝ :=
  (bt.likelihood_H * bt.prior_H) /
    (bt.likelihood_H * bt.prior_H + bt.likelihood_H0 * (1 - bt.prior_H))

-- THÉORÈME 18 (Bornitude et positivité stricte de la probabilité a posteriori) :
-- Pour tout test expérimental non dégénéré, 0 < P(H | E) < 1 :
-- aucune preuve finie n'accorde une certitude absolue (= 1) ni une impossibilité (= 0).
theorem posteriorProbability_bounds (bt : BayesianTheoryTest) :
    0 < posteriorProbability bt ∧ posteriorProbability bt < 1 := by
  have h_one_sub : 0 < 1 - bt.prior_H := sub_pos.mpr bt.prior_lt_one
  have h_num : 0 < bt.likelihood_H * bt.prior_H := mul_pos bt.lik_H_pos bt.prior_pos
  have h_alt : 0 < bt.likelihood_H0 * (1 - bt.prior_H) := mul_pos bt.lik_H0_pos h_one_sub
  have h_den : 0 < bt.likelihood_H * bt.prior_H + bt.likelihood_H0 * (1 - bt.prior_H) :=
    add_pos h_num h_alt
  unfold posteriorProbability
  refine ⟨div_pos h_num h_den, ?_⟩
  rw [div_lt_one h_den]
  linarith

theorem bayesian_plausibility_gain_iff (bt : BayesianTheoryTest) :
    bt.prior_H < posteriorProbability bt ↔ 1 < bayesFactor bt := by
  have h_one_sub : 0 < 1 - bt.prior_H := sub_pos.mpr bt.prior_lt_one
  have h_num : 0 < bt.likelihood_H * bt.prior_H := mul_pos bt.lik_H_pos bt.prior_pos
  have h_alt : 0 < bt.likelihood_H0 * (1 - bt.prior_H) := mul_pos bt.lik_H0_pos h_one_sub
  have h_den : 0 < bt.likelihood_H * bt.prior_H + bt.likelihood_H0 * (1 - bt.prior_H) :=
    add_pos h_num h_alt
  have h_prod_pos : 0 < bt.prior_H * (1 - bt.prior_H) := mul_pos bt.prior_pos h_one_sub
  unfold posteriorProbability bayesFactor
  rw [lt_div_iff₀ h_den, one_lt_div bt.lik_H0_pos]
  constructor
  · intro h_post
    nlinarith
  · intro h_lik
    nlinarith

-- THÉORÈME 19 (Neutralité épistémique de la seule preuve formelle : B₁₀ = 1 ⇒ P(H | E) = P(H)) :
-- Tant qu'aucune donnée expérimentale ne discrimine H de H₀ (P(E | H) = P(E | H₀), B₁₀ = 1),
-- la probabilité physique P(H | E) demeure strictement égale à l'a priori P(H).
theorem formal_proof_alone_leaves_prior_unchanged
    (bt : BayesianTheoryTest) (h_no_data : bt.likelihood_H = bt.likelihood_H0) :
    posteriorProbability bt = bt.prior_H := by
  have h_one_sub : 0 < 1 - bt.prior_H := sub_pos.mpr bt.prior_lt_one
  have h_den : 0 < bt.likelihood_H0 * bt.prior_H + bt.likelihood_H0 * (1 - bt.prior_H) := by
    have : bt.likelihood_H0 * bt.prior_H + bt.likelihood_H0 * (1 - bt.prior_H) = bt.likelihood_H0 := by ring
    rw [this]
    exact bt.lik_H0_pos
  unfold posteriorProbability
  rw [h_no_data]
  have h_simp : bt.likelihood_H0 * bt.prior_H + bt.likelihood_H0 * (1 - bt.prior_H) = bt.likelihood_H0 := by
    ring
  rw [h_simp, mul_div_cancel_left₀ _ (ne_of_gt bt.lik_H0_pos)]

-- THÉORÈME 20 (Seuil de bascule empirique : P(H | E) > 1/2 ⇔ B₁₀ > (1 - P(H)) / P(H)) :
-- Pour qu'une théorie initialement spéculative (P(H) ≪ 1) devienne majoritairement
-- probable (P(H | E) > 0.5), le facteur de Bayes expérimental B₁₀ doit surmonter
-- exactement la cote défavorable initiale (1 - P(H)) / P(H).
theorem bayesian_majority_threshold_iff (bt : BayesianTheoryTest) :
    (1 / 2 : ℝ) < posteriorProbability bt ↔
      (1 - bt.prior_H) / bt.prior_H < bayesFactor bt := by
  have h_one_sub : 0 < 1 - bt.prior_H := sub_pos.mpr bt.prior_lt_one
  have h_num : 0 < bt.likelihood_H * bt.prior_H := mul_pos bt.lik_H_pos bt.prior_pos
  have h_alt : 0 < bt.likelihood_H0 * (1 - bt.prior_H) := mul_pos bt.lik_H0_pos h_one_sub
  have h_den : 0 < bt.likelihood_H * bt.prior_H + bt.likelihood_H0 * (1 - bt.prior_H) :=
    add_pos h_num h_alt
  unfold posteriorProbability bayesFactor
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) h_den,
      div_lt_div_iff₀ bt.prior_pos bt.lik_H0_pos]
  constructor
  · intro h; linarith
  · intro h; linarith

-- ============================================================================
-- E.7. TÉMOINS NUMÉRIQUES DE COUPLAGE ADIMENSIONNEL
-- ============================================================================

-- THÉORÈME 21 (Certificat du banc d'essai MHD en métal liquide Galinstan) :
-- Pour un fluide conducteur de densité ρ = 6440 kg/m³ (Galinstan), conductivité
-- σ = 3.4 × 10⁶ S/m, longueur caractéristique L = 0.20 m et vitesse v = 2.0 m/s,
-- une induction magnétique accessible par aimants permanents B = 0.2 T (200 mT)
-- assure strictement le régime de contrôle de couche limite N_Stuart ≥ 1 (≈ 2.11).
theorem galinstan_mhd_benchmark_witness :
    1 ≤ stuartInteractionNumber (34 * (10 : ℝ) ^ 5) (2 / 10 : ℝ) (1 / 5 : ℝ) 6440 2 := by
  unfold stuartInteractionNumber
  norm_num

-- THÉORÈME 22 (Validation empirique d'une théorie initialement rare : P(H) = 10⁻³) :
-- Même si la théorie transmédiane reçoit une probabilité a priori très faible
-- P(H) = 0.001 (1 chance sur 1000), une expérience mesurant l'extinction de la traînée
-- d'interface avec un facteur de Bayes B₁₀ = 2000 (P(E|H) = 0.8 vs P(E|H₀) = 0.0004)
-- fait basculer la probabilité a posteriori au-dessus de 2/3 (P(H|E) > 0.66).
theorem experimental_bayesian_confirmation_witness :
    let bt : BayesianTheoryTest := {
      prior_H := 1 / 1000
      likelihood_H := 8 / 10
      likelihood_H0 := 4 / 10000
      prior_pos := by norm_num
      prior_lt_one := by norm_num
      lik_H_pos := by norm_num
      lik_H0_pos := by norm_num
    }
    (2 / 3 : ℝ) ≤ posteriorProbability bt := by
  intro bt
  unfold posteriorProbability
  dsimp [bt]
  norm_num

end PhysiqueTransmediane

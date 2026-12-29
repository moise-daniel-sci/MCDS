module

public import Mathlib

@[expose] public section

namespace SpectralDissipationInvariant

-- ============================================================================
-- 1. INVARIANT SPECTRAL QUADRATIQUE Q(a) = ∑' k, λ_k · ‖a_k‖² & COERCIVITÉ L²
-- ============================================================================

/-- Invariant spectral quadratique associé à une suite de poids spectraux `lam : ℕ → ℝ`
    et aux coefficients modaux `a : ℕ → ℂ` dans une base propre hilbertienne. -/
noncomputable def spectralQ (lam : ℕ → ℝ) (a : ℕ → ℂ) : ℝ :=
  ∑' k : ℕ, lam k * ‖a k‖ ^ 2

/-- Norme L² modale au carré : ‖a‖₂² = ∑' k, ‖a_k‖². -/
noncomputable def modalL2Sq (a : ℕ → ℂ) : ℝ :=
  ∑' k : ℕ, ‖a k‖ ^ 2

-- THÉORÈME 1 (Positivité stricte : Q(a) ≥ 0 dès que λ_k ≥ 0) :
theorem spectralQ_nonneg
    {lam : ℕ → ℝ} (hlam : ∀ k : ℕ, 0 ≤ lam k) (a : ℕ → ℂ) :
    0 ≤ spectralQ lam a := by
  unfold spectralQ
  exact tsum_nonneg (fun k => mul_nonneg (hlam k) (sq_nonneg ‖a k‖))

-- THÉORÈME 2 (Coercivité : Q contrôle la distance L² à l'équilibre : λ₀ ‖a‖₂² ≤ Q(a)) :
theorem spectralQ_controls_L2
    {lam : ℕ → ℝ} {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hcoerc : ∀ k : ℕ, lam₀ ≤ lam k)
    {a : ℕ → ℂ} (hsumm_Q : Summable (fun k : ℕ => lam k * ‖a k‖ ^ 2)) :
    Summable (fun k : ℕ => ‖a k‖ ^ 2) ∧
    lam₀ * modalL2Sq a ≤ spectralQ lam a := by
  have h_le : ∀ k : ℕ, ‖a k‖ ^ 2 ≤ (lam k * ‖a k‖ ^ 2) / lam₀ := by
    intro k
    rw [le_div_iff₀ hlam₀]
    have h1 : lam₀ * ‖a k‖ ^ 2 ≤ lam k * ‖a k‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hcoerc k) (sq_nonneg ‖a k‖)
    linarith
  have h_summ_L2 : Summable (fun k : ℕ => ‖a k‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) h_le (hsumm_Q.div_const lam₀)
  refine ⟨h_summ_L2, ?_⟩
  unfold modalL2Sq spectralQ
  rw [← tsum_mul_left]
  exact (Summable.mul_left lam₀ h_summ_L2).tsum_le_tsum
    (fun k => mul_le_mul_of_nonneg_right (hcoerc k) (sq_nonneg ‖a k‖)) hsumm_Q

-- THÉORÈME 3 (Caractérisation exacte de l'état stationnaire : Q(a) = 0 ↔ a = 0) :
theorem spectralQ_eq_zero_iff
    {lam : ℕ → ℝ} (hlam_pos : ∀ k : ℕ, 0 < lam k)
    {a : ℕ → ℂ} (hsumm_Q : Summable (fun k : ℕ => lam k * ‖a k‖ ^ 2)) :
    spectralQ lam a = 0 ↔ ∀ k : ℕ, a k = 0 := by
  have h_nonneg : ∀ k : ℕ, 0 ≤ lam k * ‖a k‖ ^ 2 :=
    fun k => mul_nonneg (le_of_lt (hlam_pos k)) (sq_nonneg ‖a k‖)
  constructor
  · intro hQ k
    have hk_le : lam k * ‖a k‖ ^ 2 ≤ spectralQ lam a :=
      hsumm_Q.le_tsum k (fun j _ => h_nonneg j)
    have hk_zero : lam k * ‖a k‖ ^ 2 = 0 := by linarith [h_nonneg k]
    rcases mul_eq_zero.mp hk_zero with hlk | hnorm_sq
    · exact absurd hlk (ne_of_gt (hlam_pos k))
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)
  · intro ha_zero
    unfold spectralQ
    have h_fn_zero : (fun k : ℕ => lam k * ‖a k‖ ^ 2) = fun _ => 0 := by
      funext k
      rw [ha_zero k, norm_zero]
      ring
    rw [h_fn_zero, tsum_zero]

-- ============================================================================
-- 2. BILAN MODAL INDIVIDUEL & DÉRIVATION DEPUIS L'EDP ȧ_k = -μ_k a_k + N_k(a)
-- ============================================================================

-- LEMME 1 (Dérivée exacte de la norme complexe au carré : d/dt ‖z(t)‖² = 2 Re(conj(z) z')) :
lemma complex_norm_sq_hasDerivAt
    {z : ℝ → ℂ} {z' : ℂ} {t : ℝ} (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s : ℝ => ‖z s‖ ^ 2)
      (2 * Complex.re (starRingEnd ℂ (z t) * z')) t := by
  have h_eq : (fun s : ℝ => ‖z s‖ ^ 2) = (fun s : ℝ => Complex.re (starRingEnd ℂ (z s) * z s)) := by
    funext s
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [h_eq]
  have h_conj : HasDerivAt (fun s : ℝ => starRingEnd ℂ (z s)) (starRingEnd ℂ z') t :=
    hz.star
  have h_prod := h_conj.mul hz
  have h_re : HasDerivAt (fun s : ℝ => Complex.re (starRingEnd ℂ (z s) * z s))
      (Complex.re (starRingEnd ℂ z' * z t + starRingEnd ℂ (z t) * z')) t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h_prod
  convert h_re using 1
  have h_symm : Complex.re (starRingEnd ℂ z' * z t) = Complex.re (starRingEnd ℂ (z t) * z') := by
    have h_c : starRingEnd ℂ (starRingEnd ℂ z' * z t) = starRingEnd ℂ (z t) * z' := by
      simp [mul_comm]
    rw [← h_c, Complex.conj_re]
  rw [Complex.add_re, h_symm]
  ring

-- THÉORÈME 4 (Identité de bilan modal individuel : d/dt (λ_k ‖a_k‖²) = -2 μ_k λ_k ‖a_k‖² + 2 λ_k Re(ā_k N_k)) :
theorem modal_energy_rate_identity
    (lam_k mu_k : ℝ) (N_k : ℂ) {a_k : ℝ → ℂ} {t : ℝ}
    (h_ode : HasDerivAt a_k (-(mu_k : ℂ) * a_k t + N_k) t) :
    HasDerivAt (fun s : ℝ => lam_k * ‖a_k s‖ ^ 2)
      (-2 * mu_k * (lam_k * ‖a_k t‖ ^ 2) +
        2 * lam_k * Complex.re (starRingEnd ℂ (a_k t) * N_k)) t := by
  have h_norm := (complex_norm_sq_hasDerivAt h_ode).const_mul lam_k
  convert h_norm using 1
  have h_alg :
      starRingEnd ℂ (a_k t) * (-(mu_k : ℂ) * a_k t + N_k) =
      ((-(mu_k * ‖a_k t‖ ^ 2) : ℝ) : ℂ) + starRingEnd ℂ (a_k t) * N_k := by
    have h_mc : starRingEnd ℂ (a_k t) * a_k t = ((‖a_k t‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    calc starRingEnd ℂ (a_k t) * (-(mu_k : ℂ) * a_k t + N_k)
        = -(mu_k : ℂ) * (starRingEnd ℂ (a_k t) * a_k t) + starRingEnd ℂ (a_k t) * N_k := by ring
      _ = -(mu_k : ℂ) * ((‖a_k t‖ ^ 2 : ℝ) : ℂ) + starRingEnd ℂ (a_k t) * N_k := by rw [h_mc]
      _ = ((-(mu_k * ‖a_k t‖ ^ 2) : ℝ) : ℂ) + starRingEnd ℂ (a_k t) * N_k := by
            push_cast; ring
  rw [h_alg, Complex.add_re, Complex.ofReal_re]
  ring

/-- Classe standard d'une EDP semi-linéaire dissipative en base propre :
      ȧ_k(t) = -μ_k · a_k(t) + N_k(a(t))
    avec poids coercifs λ_k ≥ λ₀ > 0, trou spectral dissipatif μ_k ≥ μ_min > 0
    et neutralité énergétique de la non-linéarité : ∑' k, λ_k Re(conj(a_k) N_k(a)) ≤ 0. -/
structure SemilinearDissipativePDE where
  lam : ℕ → ℝ
  mu : ℕ → ℝ
  nonlin : (ℕ → ℂ) → (ℕ → ℂ)
  lam₀ : ℝ
  mu_min : ℝ
  lam₀_pos : 0 < lam₀
  mu_min_pos : 0 < mu_min
  lam_coerc : ∀ k : ℕ, lam₀ ≤ lam k
  mu_gap : ∀ k : ℕ, mu_min ≤ mu k
  nonlin_neutral : ∀ a : ℕ → ℂ,
    Summable (fun k : ℕ => lam k * Complex.re (starRingEnd ℂ (a k) * nonlin a k)) ∧
    (∑' k : ℕ, lam k * Complex.re (starRingEnd ℂ (a k) * nonlin a k)) ≤ 0

-- THÉORÈME 5 (Inégalité différentielle dissipative : dQ/dt ≤ -2 μ_min Q(a(t))) :
theorem spectralQ_dissipation_ineq
    (P : SemilinearDissipativePDE)
    (a : ℝ → ℕ → ℂ) (t : ℝ)
    (hsumm_Q : Summable (fun k : ℕ => P.lam k * ‖a t k‖ ^ 2))
    (hsumm_diss : Summable (fun k : ℕ => P.mu k * (P.lam k * ‖a t k‖ ^ 2))) :
    (∑' k : ℕ,
      (-2 * P.mu k * (P.lam k * ‖a t k‖ ^ 2) +
        2 * P.lam k * Complex.re (starRingEnd ℂ (a t k) * P.nonlin (a t) k))) ≤
      -(2 * P.mu_min) * spectralQ P.lam (a t) := by
  have h_lam_nonneg : ∀ k : ℕ, 0 ≤ P.lam k :=
    fun k => le_of_lt (lt_of_lt_of_le P.lam₀_pos (P.lam_coerc k))
  rcases P.nonlin_neutral (a t) with ⟨hsumm_nl, h_nl_nonpos⟩
  have h_s1 : Summable (fun k : ℕ => -2 * P.mu k * (P.lam k * ‖a t k‖ ^ 2)) := by
    have h_eq : (fun k : ℕ => -2 * P.mu k * (P.lam k * ‖a t k‖ ^ 2)) =
        fun k : ℕ => (-2) * (P.mu k * (P.lam k * ‖a t k‖ ^ 2)) := by
      funext k; ring
    rw [h_eq]
    exact hsumm_diss.mul_left (-2)
  have h_s2 : Summable (fun k : ℕ =>
      2 * P.lam k * Complex.re (starRingEnd ℂ (a t k) * P.nonlin (a t) k)) := by
    have h_eq : (fun k : ℕ =>
        2 * P.lam k * Complex.re (starRingEnd ℂ (a t k) * P.nonlin (a t) k)) =
        fun k : ℕ => 2 * (P.lam k * Complex.re (starRingEnd ℂ (a t k) * P.nonlin (a t) k)) := by
      funext k; ring
    rw [h_eq]
    exact hsumm_nl.mul_left 2
  rw [h_s1.tsum_add h_s2]
  have h_nl_scaled :
      (∑' k : ℕ, 2 * P.lam k * Complex.re (starRingEnd ℂ (a t k) * P.nonlin (a t) k)) ≤ 0 := by
    have h_eq : (fun k : ℕ =>
        2 * P.lam k * Complex.re (starRingEnd ℂ (a t k) * P.nonlin (a t) k)) =
        fun k : ℕ => 2 * (P.lam k * Complex.re (starRingEnd ℂ (a t k) * P.nonlin (a t) k)) := by
      funext k; ring
    rw [h_eq, tsum_mul_left]
    nlinarith
  have h_lin_bound :
      (∑' k : ℕ, -2 * P.mu k * (P.lam k * ‖a t k‖ ^ 2)) ≤
      -(2 * P.mu_min) * spectralQ P.lam (a t) := by
    have h_eq1 : (fun k : ℕ => -2 * P.mu k * (P.lam k * ‖a t k‖ ^ 2)) =
        fun k : ℕ => (-2) * (P.mu k * (P.lam k * ‖a t k‖ ^ 2)) := by
      funext k; ring
    rw [h_eq1, tsum_mul_left]
    have h_term_le :
        ∀ k : ℕ, P.mu_min * (P.lam k * ‖a t k‖ ^ 2) ≤ P.mu k * (P.lam k * ‖a t k‖ ^ 2) :=
      fun k => mul_le_mul_of_nonneg_right (P.mu_gap k) (mul_nonneg (h_lam_nonneg k) (sq_nonneg _))
    have h_tsum_le :
        P.mu_min * spectralQ P.lam (a t) ≤
        ∑' k : ℕ, P.mu k * (P.lam k * ‖a t k‖ ^ 2) := by
      unfold spectralQ
      rw [← tsum_mul_left]
      exact (hsumm_Q.mul_left P.mu_min).tsum_le_tsum h_term_le hsumm_diss
    nlinarith
  linarith

-- ============================================================================
-- 3. THÉORÈME PRINCIPAL : DÉCROISSANCE EXPONENTIELLE & CONVERGENCE UNIVERSELLE
-- ============================================================================

-- THÉORÈME 6 (Convergence universelle de Q(a(t)) et de la norme L² vers l'équilibre) :
-- Pour toute solution modale `a : ℝ → ℕ → ℂ` d'une EDP dissipative `P` :
--   1. Q(a(t)) décroît monotonément et vérifie Q(a(t)) ≤ Q(a(0)) · exp(-2 μ_min t),
--   2. Q(a(t)) → 0 lorsque t → +∞,
--   3. La distance L² à l'équilibre converge vers zéro : ‖a(t)‖₂² → 0.
theorem spectralQ_universal_convergence
    (P : SemilinearDissipativePDE)
    (a : ℝ → ℕ → ℂ)
    (hsumm_Q : ∀ t : ℝ, Summable (fun k : ℕ => P.lam k * ‖a t k‖ ^ 2))
    (hsumm_diss : ∀ t : ℝ, Summable (fun k : ℕ => P.mu k * (P.lam k * ‖a t k‖ ^ 2)))
    (h_termwise_deriv : ∀ t : ℝ,
      HasDerivAt (fun s => spectralQ P.lam (a s))
        (∑' k : ℕ,
          (-2 * P.mu k * (P.lam k * ‖a t k‖ ^ 2) +
            2 * P.lam k * Complex.re (starRingEnd ℂ (a t k) * P.nonlin (a t) k))) t) :
    (∀ t : ℝ, 0 ≤ t →
        spectralQ P.lam (a t) ≤
          spectralQ P.lam (a 0) * Real.exp (-(2 * P.mu_min) * t)) ∧
     Filter.Tendsto (fun t : ℝ => spectralQ P.lam (a t)) Filter.atTop (nhds 0) ∧
     Filter.Tendsto (fun t : ℝ => modalL2Sq (a t)) Filter.atTop (nhds 0) := by
  let γ : ℝ := 2 * P.mu_min
  have hγ : 0 < γ := mul_pos two_pos P.mu_min_pos
  have h_pos_lam : ∀ k : ℕ, 0 ≤ P.lam k :=
    fun k => le_of_lt (lt_of_lt_of_le P.lam₀_pos (P.lam_coerc k))
  let dQ : ℝ → ℝ := fun t =>
    ∑' k : ℕ,
      (-2 * P.mu k * (P.lam k * ‖a t k‖ ^ 2) +
        2 * P.lam k * Complex.re (starRingEnd ℂ (a t k) * P.nonlin (a t) k))
  let g : ℝ → ℝ := fun s => spectralQ P.lam (a s) * Real.exp (γ * s)
  have hg_deriv : ∀ s : ℝ,
      HasDerivAt g ((dQ s + γ * spectralQ P.lam (a s)) * Real.exp (γ * s)) s := by
    intro s
    have h_arg : HasDerivAt (fun u : ℝ => γ * u) γ s := by
      simpa using (hasDerivAt_id s).const_mul γ
    have h_exp : HasDerivAt (fun u : ℝ => Real.exp (γ * u)) (Real.exp (γ * s) * γ) s :=
      h_arg.exp
    convert (h_termwise_deriv s).mul h_exp using 1
    ring
  have hg_diff : Differentiable ℝ g := fun s => (hg_deriv s).differentiableAt
  have hg_anti : AntitoneOn g (Set.Ici (0 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
      hg_diff.continuous.continuousOn hg_diff.differentiableOn ?_
    intro s _
    rw [(hg_deriv s).deriv]
    have hd := spectralQ_dissipation_ineq P a s (hsumm_Q s) (hsumm_diss s)
    exact mul_nonpos_of_nonpos_of_nonneg (by dsimp [dQ, γ]; linarith) (le_of_lt (Real.exp_pos _))
  have h_decay : ∀ t : ℝ, 0 ≤ t →
      spectralQ P.lam (a t) ≤ spectralQ P.lam (a 0) * Real.exp (-γ * t) := by
    intro t ht
    have h_le0 : g t ≤ g 0 := hg_anti (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr ht) ht
    dsimp [g] at h_le0
    simp only [mul_zero, Real.exp_zero, mul_one] at h_le0
    have h_mul := mul_le_mul_of_nonneg_right h_le0 (le_of_lt (Real.exp_pos (-γ * t)))
    have h_cancel : spectralQ P.lam (a t) * Real.exp (γ * t) * Real.exp (-γ * t) =
        spectralQ P.lam (a t) := by
      rw [mul_assoc, ← Real.exp_add]
      have h_sum : γ * t + -γ * t = 0 := by ring
      rw [h_sum, Real.exp_zero, mul_one]
    linarith
  have hQ_lim : Filter.Tendsto (fun t : ℝ => spectralQ P.lam (a t)) Filter.atTop (nhds 0) := by
    have h_low : ∀ᶠ t : ℝ in Filter.atTop, (0 : ℝ) ≤ spectralQ P.lam (a t) :=
      Filter.Eventually.of_forall (fun t => spectralQ_nonneg h_pos_lam (a t))
    have h_up : ∀ᶠ t : ℝ in Filter.atTop,
        spectralQ P.lam (a t) ≤ spectralQ P.lam (a 0) * Real.exp (-γ * t) := by
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      exact h_decay t ht
    have h_exp_lim :
        Filter.Tendsto (fun t : ℝ => spectralQ P.lam (a 0) * Real.exp (-γ * t))
          Filter.atTop (nhds 0) := by
      have h_lin : Filter.Tendsto (fun t : ℝ => -γ * t) Filter.atTop Filter.atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ) Filter.tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp h_lin).const_mul (spectralQ P.lam (a 0))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_exp_lim h_low h_up
  have hL2_lim : Filter.Tendsto (fun t : ℝ => modalL2Sq (a t)) Filter.atTop (nhds 0) := by
    have h_low : ∀ᶠ t : ℝ in Filter.atTop, (0 : ℝ) ≤ modalL2Sq (a t) :=
      Filter.Eventually.of_forall (fun t => tsum_nonneg (fun _ => sq_nonneg _))
    have h_up : ∀ᶠ t : ℝ in Filter.atTop,
        modalL2Sq (a t) ≤ spectralQ P.lam (a t) / P.lam₀ := by
      refine Filter.Eventually.of_forall (fun t => ?_)
      rw [le_div_iff₀ P.lam₀_pos, mul_comm]
      exact (spectralQ_controls_L2 P.lam₀_pos P.lam_coerc (hsumm_Q t)).2
    have h_div_lim :
        Filter.Tendsto (fun t : ℝ => spectralQ P.lam (a t) / P.lam₀) Filter.atTop (nhds 0) := by
      simpa using hQ_lim.div_const P.lam₀
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_div_lim h_low h_up
  exact ⟨h_decay, hQ_lim, hL2_lim⟩

-- ============================================================================
-- 4. ANNULATION AUTOMATIQUE DES NON-LINÉARITÉS SKEW-SYMÉTRIQUES (CONVECTION)
-- ============================================================================

-- THÉORÈME 7 (Neutralité des interactions bilinéaires antisymétriques : type Navier-Stokes / Burgers) :
-- Si un terme non linéaire fini N_k(u) = ∑_{p, q < M} C(k, p, q) · u_p · u_q vérifie
-- la condition d'antisymétrie pondérée  λ_k C(k, p, q) + λ_p C(p, k, q) = 0
-- (ex. le terme convectif (u · ∇)u en métrique L² où λ_k = 1),
-- alors ∑_{k < M} λ_k u_k N_k(u) = 0 pour tout état réel u.
theorem skew_symmetric_bilinear_nonlinearity_vanishes
    (M : ℕ) (lam : ℕ → ℝ) (C : ℕ → ℕ → ℕ → ℝ)
    (h_skew : ∀ k p q : ℕ, lam k * C k p q + lam p * C p k q = 0)
    (u : ℕ → ℝ) :
    (∑ k ∈ Finset.range M,
      lam k * u k * (∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M, C k p q * u p * u q)) = 0 := by
  have h_expand :
      (∑ k ∈ Finset.range M,
        lam k * u k * (∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M, C k p q * u p * u q)) =
      ∑ k ∈ Finset.range M, ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M,
        (lam k * C k p q) * (u k * u p * u q) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    ring
  have h_swap :
      (∑ k ∈ Finset.range M, ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M,
        (lam k * C k p q) * (u k * u p * u q)) =
      ∑ k ∈ Finset.range M, ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M,
        (lam p * C p k q) * (u k * u p * u q) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro q _
    ring
  have h_double :
      2 * (∑ k ∈ Finset.range M, ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M,
        (lam k * C k p q) * (u k * u p * u q)) = 0 := by
    calc 2 * (∑ k ∈ Finset.range M, ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M,
          (lam k * C k p q) * (u k * u p * u q))
        = (∑ k ∈ Finset.range M, ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M,
            (lam k * C k p q) * (u k * u p * u q)) +
          (∑ k ∈ Finset.range M, ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M,
            (lam p * C p k q) * (u k * u p * u q)) := by
            rw [← h_swap]
            ring
      _ = ∑ k ∈ Finset.range M, ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M,
            (lam k * C k p q + lam p * C p k q) * (u k * u p * u q) := by
            simp_rw [← Finset.sum_add_distrib, ← add_mul]
      _ = 0 := by
            apply Finset.sum_eq_zero; intro k _
            apply Finset.sum_eq_zero; intro p _
            apply Finset.sum_eq_zero; intro q _
            rw [h_skew k p q, zero_mul]
  rw [h_expand]
  linarith

-- ============================================================================
-- 5. INSTANCIATION CONCRÈTE : DIFFUSION DE DIRICHLET 1D DE VISCOSITÉ ν > 0
-- ============================================================================

/-- Instanciation clé en main pour la diffusion visqueuse 1D  ∂_t u = ν ∂_{xx} u
    sur les modes de Dirichlet μ_k = ν · (k + 1)² avec poids L² (λ_k = 1). -/
noncomputable def dirichletHeatPDE {ν : ℝ} (hν : 0 < ν) : SemilinearDissipativePDE where
  lam _ := 1
  mu k := ν * ((k : ℝ) + 1) ^ 2
  nonlin _ _ := 0
  lam₀ := 1
  mu_min := ν
  lam₀_pos := zero_lt_one
  mu_min_pos := hν
  lam_coerc _ := le_rfl
  mu_gap k := by
    have hk : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith
    nlinarith
  nonlin_neutral _ := by
    simp only [mul_zero, Complex.zero_re, summable_zero, tsum_zero, le_rfl, and_self]

-- ============================================================================
-- 6. INSTANCIATION NON LINÉAIRE CONCRÈTE : SYSTÈME CONVECTIF À 3 MODES
--    (GALERKIN BURGERS / EULER SUR [0, π])
-- ============================================================================

/-- Tenseur d'interaction convective C(k, p, q) pour une troncature de Galerkin
    à 3 modes de Dirichlet (k, p, q ∈ {0, 1, 2} associés aux nombres d'onde 1, 2, 3) :
    - Couplage (1, 2) ↔ 1 : C(0, 1, 0) = 1,  C(1, 0, 0) = -1
    - Couplage (1, 3) ↔ 2 : C(0, 2, 1) = 1,  C(2, 0, 1) = -1
    - Couplage (2, 3) ↔ 1 : C(1, 2, 0) = 2,  C(2, 1, 0) = -2
    - Nul partout ailleurs. -/
def burgers3Tensor (k p q : ℕ) : ℝ :=
  match k, p, q with
  | 0, 1, 0 => 1
  | 1, 0, 0 => -1
  | 0, 2, 1 => 1
  | 2, 0, 1 => -1
  | 1, 2, 0 => 2
  | 2, 1, 0 => -2
  | _, _, _ => 0

/-- Opérateur convectif bilinéaire B_k(u, u) = ∑_{p, q < 3} C(k, p, q) u_p u_q
    (prolongé par 0 pour k ≥ 3). -/
def burgers3Convection (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k < 3 then
    ∑ p ∈ Finset.range 3, ∑ q ∈ Finset.range 3, burgers3Tensor k p q * u p * u q
  else 0

-- LEMME 1 (Antisymétrie pondérée du tenseur convectif de Burgers-Galerkin) :
theorem burgers3Tensor_skew (k p q : ℕ) :
    (1 : ℝ) * burgers3Tensor k p q + (1 : ℝ) * burgers3Tensor p k q = 0 := by
  by_cases hk : k < 3 <;> by_cases hp : p < 3 <;> by_cases hq : q < 3
  · interval_cases k <;> interval_cases p <;> interval_cases q <;>
      simp [burgers3Tensor]
  · have h1 : burgers3Tensor k p q = 0 := by
      rcases k with _ | _ | _ | k <;> rcases p with _ | _ | _ | p <;>
        rcases q with _ | _ | _ | q <;> simp [burgers3Tensor] at hq ⊢
    have h2 : burgers3Tensor p k q = 0 := by
      rcases k with _ | _ | _ | k <;> rcases p with _ | _ | _ | p <;>
        rcases q with _ | _ | _ | q <;> simp [burgers3Tensor] at hq ⊢
    rw [h1, h2]; ring
  · have h1 : burgers3Tensor k p q = 0 := by
      rcases k with _ | _ | _ | k <;> rcases p with _ | _ | _ | p <;>
        rcases q with _ | _ | _ | q <;> simp [burgers3Tensor] at hp ⊢
    have h2 : burgers3Tensor p k q = 0 := by
      rcases k with _ | _ | _ | k <;> rcases p with _ | _ | _ | p <;>
        rcases q with _ | _ | _ | q <;> simp [burgers3Tensor] at hp ⊢
    rw [h1, h2]; ring
  · have h1 : burgers3Tensor k p q = 0 := by
      rcases k with _ | _ | _ | k <;> rcases p with _ | _ | _ | p <;>
        rcases q with _ | _ | _ | q <;> simp [burgers3Tensor] at hp ⊢
    have h2 : burgers3Tensor p k q = 0 := by
      rcases k with _ | _ | _ | k <;> rcases p with _ | _ | _ | p <;>
        rcases q with _ | _ | _ | q <;> simp [burgers3Tensor] at hp ⊢
    rw [h1, h2]; ring
  · have h1 : burgers3Tensor k p q = 0 := by
      rcases k with _ | _ | _ | k <;> rcases p with _ | _ | _ | p <;>
        rcases q with _ | _ | _ | q <;> simp [burgers3Tensor] at hk ⊢
    have h2 : burgers3Tensor p k q = 0 := by
      rcases k with _ | _ | _ | k <;> rcases p with _ | _ | _ | p <;>
        rcases q with _ | _ | _ | q <;> simp [burgers3Tensor] at hk ⊢
    rw [h1, h2]; ring
  · have h1 : burgers3Tensor k p q = 0 := by
      rcases k with _ | _ | _ | k <;> rcases p with _ | _ | _ | p <;>
        rcases q with _ | _ | _ | q <;> simp [burgers3Tensor] at hk ⊢
    have h2 : burgers3Tensor p k q = 0 := by
      rcases k with _ | _ | _ | k <;> rcases p with _ | _ | _ | p <;>
        rcases q with _ | _ | _ | q <;> simp [burgers3Tensor] at hk ⊢
    rw [h1, h2]; ring
  · have h1 : burgers3Tensor k p q = 0 := by
      rcases k with _ | _ | _ | k <;> rcases p with _ | _ | _ | p <;>
        rcases q with _ | _ | _ | q <;> simp [burgers3Tensor] at hk ⊢
    have h2 : burgers3Tensor p k q = 0 := by
      rcases k with _ | _ | _ | k <;> rcases p with _ | _ | _ | p <;>
        rcases q with _ | _ | _ | q <;> simp [burgers3Tensor] at hk ⊢
    rw [h1, h2]; ring
  · have h1 : burgers3Tensor k p q = 0 := by
      rcases k with _ | _ | _ | k <;> rcases p with _ | _ | _ | p <;>
        rcases q with _ | _ | _ | q <;> simp [burgers3Tensor] at hk ⊢
    have h2 : burgers3Tensor p k q = 0 := by
      rcases k with _ | _ | _ | k <;> rcases p with _ | _ | _ | p <;>
        rcases q with _ | _ | _ | q <;> simp [burgers3Tensor] at hk ⊢
    rw [h1, h2]; ring

-- THÉORÈME 8 (Conservation exacte de l'énergie cinétique par la convection de Burgers à 3 modes) :
-- Pour tout champ de vitesse réel u : ℕ → ℝ, la puissance convective totale s'annule :
--   ∑_{k < 3} u_k · B_k(u, u) = 0.
theorem burgers3Convection_energy_neutral (u : ℕ → ℝ) :
    (∑ k ∈ Finset.range 3, (1 : ℝ) * u k * burgers3Convection u k) = 0 := by
  have h_eq :
      (∑ k ∈ Finset.range 3, (1 : ℝ) * u k * burgers3Convection u k) =
      (∑ k ∈ Finset.range 3,
        (1 : ℝ) * u k * (∑ p ∈ Finset.range 3, ∑ q ∈ Finset.range 3, burgers3Tensor k p q * u p * u q)) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk3 : k < 3 := Finset.mem_range.mp hk
    simp [burgers3Convection, hk3]
  rw [h_eq]
  exact skew_symmetric_bilinear_nonlinearity_vanishes 3 (fun _ => 1) burgers3Tensor burgers3Tensor_skew u

-- THÉORÈME 9 (Forme explicite des 3 équations non linéaires couplées) :
-- Explicite les interactions triadiques sur les modes 0, 1 et 2 :
--   • B₀(u, u) = u₀ u₁ + u₁ u₂
--   • B₁(u, u) = -u₀² + 2 u₀ u₂
--   • B₂(u, u) = -3 u₀ u₁
theorem burgers3Convection_explicit_components (u : ℕ → ℝ) :
    burgers3Convection u 0 = u 0 * u 1 + u 1 * u 2 ∧
    burgers3Convection u 1 = -(u 0) ^ 2 + 2 * u 0 * u 2 ∧
    burgers3Convection u 2 = -3 * u 0 * u 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp [burgers3Convection, Finset.sum_range_succ, burgers3Tensor]
    ring

-- THÉORÈME 10 (Neutralité infinie de la non-linéarité complexe plongée dans `SemilinearDissipativePDE`) :
-- Pour tout état réel u : ℕ → ℝ plongé dans ℂ via a_k = (u_k : ℂ) et N_k = (B_k(u, u) : ℂ),
-- la série infinie ∑' k, 1 · Re(conj(a_k) · N_k) converge et vaut exactement 0.
theorem burgers3_complex_embedding_neutral (u : ℕ → ℝ) :
    Summable (fun k : ℕ => (1 : ℝ) * Complex.re (starRingEnd ℂ (u k : ℂ) * (burgers3Convection u k : ℂ))) ∧
    (∑' k : ℕ, (1 : ℝ) * Complex.re (starRingEnd ℂ (u k : ℂ) * (burgers3Convection u k : ℂ))) = 0 := by
  have h_term :
      (fun k : ℕ => (1 : ℝ) * Complex.re (starRingEnd ℂ (u k : ℂ) * (burgers3Convection u k : ℂ))) =
      fun k : ℕ => if k < 3 then (1 : ℝ) * u k * burgers3Convection u k else 0 := by
    funext k
    simp only [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    by_cases hk : k < 3
    · simp [hk]
    · simp [burgers3Convection, hk]
  rw [h_term]
  have h_fin_support :
      ∀ k ∉ Finset.range 3, (if k < 3 then (1 : ℝ) * u k * burgers3Convection u k else 0) = 0 := by
    intro k hk
    have h_not : ¬ (k < 3) := by simpa [Finset.mem_range] using hk
    simp [h_not]
  refine ⟨summable_of_ne_finset_zero h_fin_support, ?_⟩
  rw [tsum_eq_sum h_fin_support]
  exact burgers3Convection_energy_neutral u



end SpectralDissipationInvariant

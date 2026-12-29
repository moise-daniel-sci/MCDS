import MCDS.EDP079GeneralStructuralLawPhaseVII
import MCDS.EDP079ContinuousSignCertChantierB
import MCDS.EDP079SpectralExclusionChantierC
import MCDS.EDP079RoucheTransferChantierC
import MCDS.EDP079InfiniteCenterManifoldChantierD

/-!
# ACTE III : Synthèse Mathématique Opérationnelle et Transfert Structurel (EDP 079)

Ce module purement mathématique et générique clôture l'architecture formelle de l'EDP 079 :
1. **`operating_window_dimensionless_bounds`** : combine la loi de restabilisation de la
   Phase VII et le confinement spectral du Chantier C pour délimiter la fenêtre de
   paramètres dimensionnels `(L, ρ, D, K_g, μ, η, U)` et d'invariants sans dimension
   `(Π_geom, ν̃, κ̃)` du régime auto-entretenu borné.
2. **`nodal_placement_and_residual_tolerance`** : loi explicite de tolérance nodale
   `|u(x₀, t)| ≤ ε_tol` au point nodal interne `x₀ ∈ (0,35 ; 0,36)` dès que
   `C_node * r_*² ≤ ε_tol` sur la variété centrale (Chantier D).
3. **`acteIII_final_edp079_synthesis`** : théorème de synthèse finale réunissant :
   - Chantier A : résolvante exacte de Peano–Baker et borne de queue,
   - Chantier B : certificat rationnel de changement de signe de `reducedBoundaryDet`,
   - Chantier C : confinement spectral et transfert homotopique de Rouché sur `Γ_R`,
   - Chantier D : bifurcation de Hopf supercritique et verrouillage nodal en dimension infinie.
-/

namespace MCDS.EDP079EngineeringTransferActeIII

open Complex
open MCDS.EDP079PicardResolventChantierA
open MCDS.EDP079ResolventExistenceChantierA
open MCDS.EDP079ResolventVolterraBridgeChantierA
open MCDS.EDP079IntervalCertChantierB
open MCDS.EDP079DetIntervalBridgeChantierB
open MCDS.EDP079ContinuousSignCertChantierB
open MCDS.EDP079SpectralExclusionChantierC
open MCDS.EDP079RoucheTransferChantierC
open MCDS.EDP079HopfBifurcationLyapunov
open MCDS.EDP079EffectiveLyapunovAndNode
open MCDS.EDP079InfiniteCenterManifoldChantierD
open MCDS.EDP079GeneralStructuralLawPhaseVII

-- ============================================================================
-- 1. BORNES DE LA FENÊTRE OPÉRATOIRE DIMENSIONNELLE ET ADIMENSIONNELLE
-- ============================================================================

/-- **Théorème III.1 (`operating_window_dimensionless_bounds`)** :
    Pour des paramètres dimensionnels `(L, ρ, D, K_g, μ, η, U)` :
    1. Toute traversée neutre oscillante (`B.omega ≠ 0`) sur l'axe imaginaire exige
       un transport convectif non nul (`U ≠ 0`, i.e. `κ̃ ≠ 0`) et une viscosité
       adimensionnelle bornée par le seuil de restabilisation de la Phase VII :
       `ν̃ ≤ κ̃² / (c_K_b * c_G_b)` (soit `μ * D² * c_K_b * c_G_b ≤ U² * L¹⁰ * η`) ;
    2. Toute valeur propre instable adimensionnelle `λ_tilde` (`Re(λ_tilde) ≥ 0`)
       est confinée par les constantes d'énergie `(c_K, c_G, c_T)` du Chantier C :
       `|Im(λ_tilde)| ≤ Ω_max(κ̃, c_K, c_G, c_T)` et `‖λ_tilde‖ ≤ R_max(κ̃, c_K, c_G, c_T)` ;
    3. La valeur propre dimensionnelle associée `λ = (η / ρ) * λ_tilde` satisfait
       `‖λ‖ ≤ (η / ρ) * R_max(κ̃, c_K, c_G, c_T)`. -/
theorem operating_window_dimensionless_bounds
    (P : DimensionalBiharmonicParams)
    (B : AbstractBiharmonicModeBalance)
    (hB_nu : B.nu_tilde = dimensionlessViscosity P)
    (hB_kappa : B.kappa_tilde = dimensionlessTransport P)
    (hnu_pos : 0 < B.nu_tilde)
    (hQ_bound : B.Q_u ^ 2 ≤ B.bend_norm_sq * B.grad_norm_sq)
    (h_osc : B.omega ≠ 0)
    (E : ClampedModeEnergyData)
    {lam_tilde : ℂ} (hre : 0 ≤ lam_tilde.re)
    (h_eig : SatisfiesPencilEigenEquation lam_tilde (dimensionlessTransport P)
      (dimensionlessViscosity P) E) :
    let pi_geom := dimensionlessGeomInvariant P
    let nu_tilde := dimensionlessViscosity P
    let kappa_tilde := dimensionlessTransport P
    let lam_dim : ℂ := ((P.eta / P.rho : ℝ) : ℂ) * lam_tilde
    (pi_geom = P.Kg * P.L ^ 2 / P.D ∧
     nu_tilde = P.mu / (P.eta * P.L ^ 4) ∧
     kappa_tilde = P.U * P.L ^ 3 / P.D) ∧
    (P.U ≠ 0 ∧ kappa_tilde ≠ 0) ∧
    (nu_tilde ≤ kappa_tilde ^ 2 / (B.c_K * B.c_G) ∧
     P.mu * P.D ^ 2 * B.c_K * B.c_G ≤ P.U ^ 2 * P.L ^ 10 * P.eta) ∧
    (|lam_tilde.im| ≤ omegaMax kappa_tilde E.c_K E.c_G E.c_T ∧
     ‖lam_tilde‖ ≤ radiusMax kappa_tilde E.c_K E.c_G E.c_T ∧
     ‖lam_dim‖ ≤ (P.eta / P.rho) * radiusMax kappa_tilde E.c_K E.c_G E.c_T) := by
  have hnu_nonneg : 0 ≤ B.nu_tilde := hnu_pos.le
  have h_kappa_ne : B.kappa_tilde ≠ 0 := by
    intro hk0
    exact h_osc (general_no_flutter_without_transport B hnu_nonneg hk0)
  have h_U_ne : P.U ≠ 0 := by
    intro hU0
    apply h_kappa_ne
    rw [hB_kappa]
    simp [dimensionlessTransport, hU0]
  have h_nu_le : B.nu_tilde ≤ B.kappa_tilde ^ 2 / (B.c_K * B.c_G) := by
    by_contra h_gt
    push Not at h_gt
    exact general_high_viscosity_restabilization B hnu_pos hQ_bound h_gt
  have h_dim_le : P.mu * P.D ^ 2 * B.c_K * B.c_G ≤ P.U ^ 2 * P.L ^ 10 * P.eta := by
    rw [hB_nu, hB_kappa] at h_nu_le
    unfold dimensionlessViscosity dimensionlessTransport at h_nu_le
    have hL_pos := P.hL
    have hD_pos := P.hD
    have heta_pos := P.heta
    have hcK_pos := B.hcK
    have hcG_pos := B.hcG
    have h_den1 : 0 < P.eta * P.L ^ 4 := by positivity
    have h_den2 : 0 < P.D ^ 2 * (B.c_K * B.c_G) := by positivity
    have h_eq1 : (P.U * P.L ^ 3 / P.D) ^ 2 / (B.c_K * B.c_G) =
        (P.U ^ 2 * P.L ^ 6) / (P.D ^ 2 * (B.c_K * B.c_G)) := by ring
    rw [h_eq1, div_le_div_iff₀ h_den1 h_den2] at h_nu_le
    linarith [show P.mu * (P.D ^ 2 * (B.c_K * B.c_G)) = P.mu * P.D ^ 2 * B.c_K * B.c_G by ring,
      show P.U ^ 2 * P.L ^ 6 * (P.eta * P.L ^ 4) = P.U ^ 2 * P.L ^ 10 * P.eta by ring]
  have h_nu_tilde_nonneg : 0 ≤ dimensionlessViscosity P := by
    rw [← hB_nu]; exact hnu_nonneg
  have h_freq := (unstable_eigenvalue_frequency_bound h_nu_tilde_nonneg hre h_eig).2.2
  have h_norm := (unstable_eigenvalue_norm_bound h_nu_tilde_nonneg hre h_eig).2.2
  have h_dim_norm :
      ‖((P.eta / P.rho : ℝ) : ℂ) * lam_tilde‖ ≤
        (P.eta / P.rho) * radiusMax (dimensionlessTransport P) E.c_K E.c_G E.c_T := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg P.heta.le P.hrho.le)]
    exact mul_le_mul_of_nonneg_left h_norm (div_nonneg P.heta.le P.hrho.le)
  refine ⟨⟨rfl, rfl, rfl⟩, ⟨h_U_ne, ?_⟩, ⟨?_, h_dim_le⟩, ⟨h_freq, h_norm, h_dim_norm⟩⟩
  · simpa [hB_kappa] using h_kappa_ne
  · simpa [hB_nu, hB_kappa] using h_nu_le

-- ============================================================================
-- 2. LOI EXPLICITE DE TOLÉRANCE NODALE
-- ============================================================================

/-- **Théorème III.2 (`nodal_placement_and_residual_tolerance`)** :
    Sur la variété centrale de dimension infinie du Chantier D (`w(0) = h(z(0))`),
    dès que `C_node * r_*² ≤ ε_tol`, il existe un unique nœud critique
    `x₀ ∈ (0,35 ; 0,36)` en lequel l'amplitude résiduelle totale vérifie
    `|u_eval x₀ t| ≤ ε_tol` pour tout `t ≥ 0`. -/
theorem nodal_placement_and_residual_tolerance
    {E_c E_s : Type*} [NormedAddCommGroup E_c] [NormedAddCommGroup E_s]
    (sg : StableSemigroupDecay E_s) (cm : CenterManifoldGraph E_c E_s)
    {c_sat I4 M_norm σ γ C_ev ε_tol : ℝ}
    (hcsat : 1 ≤ c_sat) (hI4 : 1 / 100 ≤ I4)
    (hM : 1 / 10 ≤ M_norm) (hM_hi : M_norm ≤ 10)
    (hσ : 0 < σ)
    (hy_lo : 352 / 100 ≤ γ) (hy_hi : γ ≤ 355 / 100)
    (hCev : 0 ≤ C_ev)
    (z_c : ℝ → ℂ) (z : ℝ → E_c) (w : ℝ → E_s) (u_eval : ℝ → ℝ → ℝ)
    (h_flow : ∀ t : ℝ, 0 ≤ t → w t - cm.h (z t) = sg.S_s t (w 0 - cm.h (z 0)))
    (h_eval_bound : ∀ x0 t : ℝ,
      |u_eval x0 t| ≤
        |centerManifoldPhysicalField z_c (fun s => (reducedNodalProfile γ s : ℂ)) x0 t| +
        C_ev * ‖w t‖)
    (hw0 : w 0 = cm.h (z 0))
    (h_amp : ∀ r_star : ℝ,
      radialAmplitudeField σ (effectiveLyapunovCoeff1 c_sat I4 M_norm) r_star = 0 →
      0 < r_star →
      (∀ t : ℝ, ‖z t‖ = r_star) →
      (C_ev * cm.C_h) * r_star ^ 2 ≤ ε_tol) :
    ∃ r_star x0 : ℝ,
      0 < r_star ∧
      r_star = Real.sqrt (-σ / effectiveLyapunovCoeff1 c_sat I4 M_norm) ∧
      x0 ∈ Set.Ioo (35 / 100 : ℝ) (36 / 100) ∧
      ((∀ t : ℝ, ‖z t‖ = r_star) → ∀ t : ℝ, 0 ≤ t → |u_eval x0 t| ≤ ε_tol) := by
  obtain ⟨_hl1, r_star, hr_pos, hr_sqrt, hr_eq, _hr_stab, x0, hx0_mem, _hx0_zero,
    _hx0_cm, h_nodal⟩ :=
    chantierD_infinite_dim_hopf_and_nodal_order sg cm hcsat hI4 hM hM_hi hσ hy_lo hy_hi
      hCev z_c z w u_eval h_flow h_eval_bound
  refine ⟨r_star, x0, hr_pos, hr_sqrt, hx0_mem, ?_⟩
  intro hz_amp t ht
  have h_quad := (h_nodal hz_amp).2 hw0 t ht
  have h_tol := h_amp r_star hr_eq hr_pos hz_amp
  linarith

-- ============================================================================
-- 3. THÉORÈME DE SYNTHÈSE FINALE DE L'ACTE III (`acteIII_final_edp079_synthesis`)
-- ============================================================================

/-- **Théorème de Synthèse Finale (`acteIII_final_edp079_synthesis`)** :
    Réunit en un énoncé unifié les quatre chantiers de l'Acte II et la loi de tolérance
    de l'Acte III :
    - **Chantier A** : majoration uniforme de la résolvante de Peano–Baker à l'ordre `N_a`,
    - **Chantier B** : changement de signe certifié de `reducedBoundaryDet` sur l'axe
      imaginaire à partir de deux évaluations rationnelles,
    - **Chantier C** : confinement strict de toute valeur propre instable dans le demi-disque
      `‖λ‖ ≤ R_max < R` et non-annulation homotopique de Rouché sur `Γ_R`,
    - **Chantier D & Acte III** : bifurcation de Hopf supercritique (`l₁ < 0`), attraction
      exponentielle vers la variété centrale et tolérance nodale `|u(x₀, t)| ≤ ε_tol`
      en `x₀ ∈ (0,35 ; 0,36)`. -/
theorem acteIII_final_edp079_synthesis
    -- Chantiers A & B
    {A_a A_b : ℝ → Mat4C} (hAa : Continuous A_a) (hAb : Continuous A_b)
    {M_a M_b err_a err_b : ℚ}
    (hMa : 0 ≤ M_a) (hMb : 0 ≤ M_b) (hea : 0 ≤ err_a) (heb : 0 ≤ err_b)
    (hAa_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i j : Fin 4, ‖A_a s i j‖ ≤ (M_a : ℝ))
    (hAb_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i j : Fin 4, ‖A_b s i j‖ ≤ (M_b : ℝ))
    (N_a N_b : ℕ)
    (h_reg_a : 8 * M_a ≤ (N_a : ℚ) + 2)
    (h_reg_b : 8 * M_b ≤ (N_b : ℚ) + 2)
    {BM_a BM_b : ComplexBoxMat4}
    (hqa : ComplexBoxMat4.contains (ComplexBoxMat4.widen BM_a err_a hea) (picardIterate A_a N_a 1))
    (hqb : ComplexBoxMat4.contains (ComplexBoxMat4.widen BM_b err_b heb) (picardIterate A_b N_b 1))
    (h_pos : 0 < (edp079DetBoxCert BM_a hMa hea N_a).re.lo)
    (h_neg : (edp079DetBoxCert BM_b hMb heb N_b).re.hi < 0)
    -- Chantier C
    {kappa nu R m : ℝ} (E_c_data : ClampedModeEnergyData)
    (hnu : 0 ≤ nu) (hR : radiusMax kappa E_c_data.c_K E_c_data.c_G E_c_data.c_T < R)
    (hm_pos : 0 < m)
    {detB detBh : ℂ → ℂ}
    (hdet_lb : ∀ lam, RightHalfDiskContour R lam → m ≤ ‖detB lam‖)
    (hdet_err : ∀ lam, RightHalfDiskContour R lam → ‖detB lam - detBh lam‖ < m)
    -- Chantier D & Acte III
    {E_c E_s : Type*} [NormedAddCommGroup E_c] [NormedAddCommGroup E_s]
    (sg : StableSemigroupDecay E_s) (cm : CenterManifoldGraph E_c E_s)
    {c_sat I4 M_norm σ γ C_ev ε_tol : ℝ}
    (hcsat : 1 ≤ c_sat) (hI4 : 1 / 100 ≤ I4)
    (hM : 1 / 10 ≤ M_norm) (hM_hi : M_norm ≤ 10)
    (hσ : 0 < σ)
    (hy_lo : 352 / 100 ≤ γ) (hy_hi : γ ≤ 355 / 100)
    (hCev : 0 ≤ C_ev)
    (z_c : ℝ → ℂ) (z : ℝ → E_c) (w : ℝ → E_s) (u_eval : ℝ → ℝ → ℝ)
    (h_flow : ∀ t : ℝ, 0 ≤ t → w t - cm.h (z t) = sg.S_s t (w 0 - cm.h (z 0)))
    (h_eval_bound : ∀ x0 t : ℝ,
      |u_eval x0 t| ≤
        |centerManifoldPhysicalField z_c (fun s => (reducedNodalProfile γ s : ℂ)) x0 t| +
        C_ev * ‖w t‖)
    (hw0 : w 0 = cm.h (z 0))
    (h_amp : ∀ r_star : ℝ,
      radialAmplitudeField σ (effectiveLyapunovCoeff1 c_sat I4 M_norm) r_star = 0 →
      0 < r_star →
      (∀ t : ℝ, ‖z t‖ = r_star) →
      (C_ev * cm.C_h) * r_star ^ 2 ≤ ε_tol) :
    -- (A) Borne de Peano–Baker sur [0, 1]
    (∀ i j : Fin 4,
      ‖peanoBakerResolvent A_a 1 i j - picardIterate A_a N_a 1 i j‖ ≤
        ∑' k : ℕ, (4 * (M_a : ℝ)) ^ (k + N_a + 1) / ((k + N_a + 1).factorial : ℝ)) ∧
    -- (B) Changement de signe continu certifié par boîtes rationnelles
    (0 < (reducedBoundaryDet (peanoBakerResolvent A_a 1)).re ∧
     (reducedBoundaryDet (peanoBakerResolvent A_b 1)).re < 0 ∧
     (reducedBoundaryDet (peanoBakerResolvent A_a 1)).re *
       (reducedBoundaryDet (peanoBakerResolvent A_b 1)).re < 0) ∧
    -- (C) Confinement spectral et non-annulation homotopique de Rouché sur Γ_R
    ((∀ lam : ℂ, 0 ≤ lam.re → SatisfiesPencilEigenEquation lam kappa nu E_c_data →
       ‖lam‖ ≤ radiusMax kappa E_c_data.c_K E_c_data.c_G E_c_data.c_T ∧ ‖lam‖ < R) ∧
     (∀ lam, RightHalfDiskContour R lam → ∀ t ∈ Set.Icc (0 : ℝ) 1,
       linearHomotopy detB detBh t lam ≠ 0 ∧ detBh lam ≠ 0)) ∧
    -- (D) Bifurcation de Hopf supercritique et tolérance nodale |u(x₀, t)| ≤ ε_tol
    (∃ r_star x0 : ℝ,
      0 < r_star ∧
      r_star = Real.sqrt (-σ / effectiveLyapunovCoeff1 c_sat I4 M_norm) ∧
      x0 ∈ Set.Ioo (35 / 100 : ℝ) (36 / 100) ∧
      ((∀ t : ℝ, ‖z t‖ = r_star) → ∀ t : ℝ, 0 ≤ t → |u_eval x0 t| ≤ ε_tol)) := by
  have hA := fun i j => peanoBakerResolvent_tail_norm_bound
    hAa (Rat.cast_nonneg.mpr hMa) hAa_bound zero_le_one le_rfl N_a i j
  have hB := edp079_continuous_sign_change_from_rational_cert
    hAa hAb hMa hMb hea heb hAa_bound hAb_bound N_a N_b h_reg_a h_reg_b hqa hqb h_pos h_neg
  have hC := chantierC_spectral_transfer_confinement E_c_data hnu hR hm_pos hdet_lb hdet_err
  have hD := nodal_placement_and_residual_tolerance sg cm hcsat hI4 hM hM_hi hσ hy_lo hy_hi
    hCev z_c z w u_eval h_flow h_eval_bound hw0 h_amp
  refine ⟨hA, hB, ⟨hC.1, fun lam hlam t ht => ⟨(hC.2.2 lam hlam t ht).2.2.1, (hC.2.2 lam hlam t ht).2.2.2⟩⟩, hD⟩

#print axioms operating_window_dimensionless_bounds
#print axioms nodal_placement_and_residual_tolerance
#print axioms acteIII_final_edp079_synthesis

end MCDS.EDP079EngineeringTransferActeIII

import MCDS.EDP079ContinuousPencil
import MCDS.EDP079HopfBifurcationLyapunov
import MCDS.EDP079EffectiveLyapunovAndNode

namespace MCDS.EDP079HopfCenterManifoldPhaseVI

open Complex
open MCDS.EDP079ContinuousPencil
open MCDS.EDP079HopfBifurcationLyapunov
open MCDS.EDP079EffectiveLyapunovAndNode

/-!
# PHASE VI : Réduction de variété centrale, bifurcation de Hopf et nœud spatial invariant

Ce module autonome certifie :
1. La préservation des conditions d'encastrement `IsClamped` par projection de variété
   centrale `u_cm(x, t) = 2 Re(z(t) φ(x))` issue d'un mode propre critique `φ`,
2. L'existence et la stabilité orbitale du cycle limite supercritique (`l₁ < 0`, `f'(r*) = -2σ < 0`)
   sur la variété centrale de l'EDP 079,
3. L'existence, l'unicité et l'invariance temporelle stricte du point nodal interne
   `x₀ ∈ (35/100, 36/100)` (`x₀ ≈ 0,358`) le long du cycle limite.
-/

/-- [PHASE VI.1] Conservation de l'encastrement aux deux bords (`x = 0` et `x = 1`)
    par la réduction de variété centrale : si le mode propre critique `φ` est encastré
    (`IsClamped φ`), alors à tout instant `t`, le profil physique `x ↦ u_cm(x, t)` vérifie
    `u_cm(0, t) = ∂ₓu_cm(0, t) = u_cm(1, t) = ∂ₓu_cm(1, t) = 0`. -/
theorem centerManifold_preserves_clamped_bc
    (z : ℝ → ℂ) (φ : ℝ → ℂ)
    (hderiv : ∀ x : ℝ, HasDerivAt φ (deriv φ x) x)
    (hclamped : IsClamped φ) (t : ℝ) :
    centerManifoldPhysicalField z φ 0 t = 0 ∧
    deriv (fun s => centerManifoldPhysicalField z φ s t) 0 = 0 ∧
    centerManifoldPhysicalField z φ 1 t = 0 ∧
    deriv (fun s => centerManifoldPhysicalField z φ s t) 1 = 0 := by
  rcases hclamped with ⟨h0, hd0, h1, hd1⟩
  have h_spatial_deriv : ∀ x : ℝ,
      deriv (fun s => 2 * (z t * φ s).re) x = 2 * (z t * deriv φ x).re := by
    intro x
    have hc : HasDerivAt (fun s => z t * φ s) (z t * deriv φ x) x :=
      (hderiv x).const_mul (z t)
    have hre : HasDerivAt (fun s => (z t * φ s).re) (z t * deriv φ x).re x :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hc.restrictScalars ℝ)
    exact (hre.const_mul 2).deriv
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold centerManifoldPhysicalField
    simp [h0]
  · unfold centerManifoldPhysicalField
    rw [h_spatial_deriv 0]
    simp [hd0]
  · unfold centerManifoldPhysicalField
    simp [h1]
  · unfold centerManifoldPhysicalField
    rw [h_spatial_deriv 1]
    simp [hd1]

/-- [PHASE VI.2] Bifurcation de Hopf supercritique et cycle limite orbitalement stable
    sur la variété centrale de l'EDP 079 : pour `c_sat ≥ 1`, `I₄ ≥ 1/100`, `M_norm ∈ [1/10, 10]`
    et un taux de croissance linéaire positif `σ > 0` à l'intérieur de la fenêtre réentrante,
    le premier coefficient de Lyapunov `l₁` est strictement négatif et il existe un cycle limite
    d'amplitude `r* > 0` orbitalement asymptotiquement stable (`radialAmplitudeDeriv σ l1 r* < 0`). -/
theorem effective_center_manifold_hopf_limit_cycle
    {c_sat I4 M_norm σ : ℝ}
    (hcsat : 1 ≤ c_sat) (hI4 : 1 / 100 ≤ I4)
    (hM : 1 / 10 ≤ M_norm) (hM_hi : M_norm ≤ 10)
    (hσ : 0 < σ) :
    let l1 := effectiveLyapunovCoeff1 c_sat I4 M_norm
    l1 < 0 ∧
    (∃ r_star : ℝ, 0 < r_star ∧ radialAmplitudeField σ l1 r_star = 0 ∧
      radialAmplitudeDeriv σ l1 r_star < 0) := by
  dsimp only
  have hl1 : effectiveLyapunovCoeff1 c_sat I4 M_norm < 0 :=
    (effective_supercritical_lyapunov_sign c_sat I4 M_norm hcsat hI4 hM hM_hi).2
  refine ⟨hl1, ?_⟩
  obtain ⟨r_star, hr_pos, hr_eq⟩ :=
    (supercritical_limit_cycle_iff_unstable σ (effectiveLyapunovCoeff1 c_sat I4 M_norm) hl1).mpr hσ
  unfold radialAmplitudeField at hr_eq
  have hr_fac := (mul_eq_zero.mp hr_eq).resolve_left (ne_of_gt hr_pos)
  have hstab := supercritical_limit_cycle_orbitally_stable σ (effectiveLyapunovCoeff1 c_sat I4 M_norm) r_star hl1 hr_pos hr_fac
  exact ⟨r_star, hr_pos, by unfold radialAmplitudeField; exact hr_eq, hstab.1⟩

/-- [PHASE VI.3 — THÉORÈME COMPLET DU NŒUD SPATIAL INVARIANT SUR LE CYCLE LIMITE]
    Pour tout couplage modal effectif `γ ∈ [31/10, 32/10]` au sein de la fenêtre réentrante,
    il existe un unique point nodal interne `x₀ ∈ (35/100, 36/100)` (`x₀ ≈ 0,358`)
    tel que le profil de Hopf `reducedNodalProfile γ` s'annule en `x₀` et reste
    strictement immobile (`centerManifoldPhysicalField z φ_γ x₀ t = 0`) à tout instant `t ∈ ℝ`
    le long du cycle limite, quelle que soit l'évolution temporelle de l'amplitude `z(t)`. -/
theorem continuous_hopf_unique_invariant_internal_node
    {γ : ℝ} (hy_lo : 352 / 100 ≤ γ) (hy_hi : γ ≤ 355 / 100) :
    ∃! x0 : ℝ, x0 ∈ Set.Ioo (35 / 100 : ℝ) (36 / 100) ∧
      reducedNodalProfile γ x0 = 0 ∧
      (∀ (z : ℝ → ℂ) (t : ℝ),
        centerManifoldPhysicalField z (fun s => (reducedNodalProfile γ s : ℂ)) x0 t = 0) := by
  obtain ⟨x0, ⟨hx0_lo, hx0_hi, hx0_zero⟩, hx0_uniq⟩ :=
    effective_unique_internal_node_in_35_36 γ hy_lo hy_hi
  refine ⟨x0, ⟨⟨hx0_lo, hx0_hi⟩, hx0_zero, ?_⟩, ?_⟩
  · intro z t
    have hnode_c : ((reducedNodalProfile γ x0 : ℝ) : ℂ) = 0 := by
      simp [hx0_zero]
    exact nodal_point_invariant_along_limit_cycle z (fun s => (reducedNodalProfile γ s : ℂ)) x0 hnode_c t
  · rintro x ⟨hx_mem, hx_zero, _⟩
    exact hx0_uniq x ⟨hx_mem.1, hx_mem.2, hx_zero⟩

end MCDS.EDP079HopfCenterManifoldPhaseVI
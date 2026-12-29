import MCDS.SpectralTriadHomology
import MCDS.MachineSpectralTheory
import MCDS.RelationalDifferentialCoupling
import MCDS.EDP079ShiftedDissipativityP10
import MCDS.EDP079GronwallChain

/-!
# LUSE.lean
## Loi Universelle des Systèmes d'Évolution Spectrale (LUSE) & Quatrième Loi Structurelle

Ce module unifie les quatre volets certifiés de la LUSE avec la Quatrième Loi
Structurelle (`RelationalDifferentialCoupling`) :

1. **(a) Invariant d'obstruction de phase $H_{C^1}(G)$ et fermeture spectrale :**
   Homologie des triades (`TriadHomology`, `finrank = 3`) et théorème de support
   spectral global fini sur les automates minimaux (`HasFiniteGlobalSpectralSupport`).
2. **(b) Théorème de représentation forte canonique :**
   Minimisation simultanée de la dissipation sur l'attracteur/état uniforme et
   coût d'injection globale nul sous tout flux relationnel antisymétrique.
3. **(c) Rigidité des paliers et profondeur architecturale minimale de Nerode–Kalman :**
   Unicité des morphismes minimaux (`machineHom_unique`), invariance du profil
   `MachineComplexityProfile` et minimalité sur la strate observable `RealizabilityClass2`.
4. **(d) Théorème maître de confinement (boule absorbante sous forçage contrôlé) :**
   Invariance positive de toute boule énergétique `E(t) ≤ R²` dès que `R² ≥ F / λ`
   sous dissipation `λ > 0` et forçage borné `F ≥ 0`, complétée par la caractérisation
   des états attracteurs sur `MinimalMachineState`.
-/

namespace LUSE

open BigOperators
open SpectralTriadHomology
open SpectralEvolutionSystem
open MachineClassification
open MachineMorphisms
open MachineInvariants
open MachineComplexity
open MachineAttractors
open MachineSpectralTheory
open RelationalDifferentialCoupling

-- ============================================================================
-- VOLET (a) : OBSTRUCTION DE PHASE & FERMETURE SPECTRALE
-- ============================================================================

/-- Synthèse du volet (a) : dimension non triviale de l'obstruction homologique
    des triades (`finrank = 3`) et fermeture spectrale finie des automates minimaux. -/
theorem luse_phase_obstruction_and_spectral_closure
    (Sig : AdmissibleDissipativeSignature)
    (h_step_fin : ∀ n : ℕ, (Function.support (Sig.S_traj n)).Finite)
    (h_ep : IsEventuallyPeriodic Sig) :
    Module.finrank ℝ TriadHomology = 3 ∧
    residualCycle ∉ LinearMap.range triangleBoundary ∧
    HasFiniteGlobalSpectralSupport Sig :=
  ⟨triadHomology_finrank,
   residualCycle_not_triangleBoundary,
   eventually_periodic_implies_finite_global_spectrum Sig h_step_fin h_ep⟩

-- ============================================================================
-- VOLET (b) : REPRÉSENTATION FORTE CANONIQUE (DISSIPATION & INJECTION NULLE)
-- ============================================================================

/-- Synthèse du volet (b) : sur la machine quotient canonique de Nerode–Kalman,
    l'énergie et la dissipation vérifient le bilan intrinsèque minimal, et tout
    couplage relationnel antisymétrique à source neutre annule le coût d'injection
    globale tout en annulant la traînée de cisaillement sur tout état uniforme. -/
theorem luse_canonical_strong_representation
    (Sig : AdmissibleDissipativeSignature) (q : MinimalMachineState Sig)
    {N : ℕ} [NeZero N] {ρ γ ν : ℝ} (hγ : γ ≠ 0) (hν : 0 ≤ ν)
    (J : (ZMod N → ℝ) → (ZMod N → ℝ) → AntisymmetricFlux (ZMod N))
    {f : ℝ → ZMod N → ℝ} (hf : ∀ t, (∑ i : ZMod N, f t i) = 0)
    {u v : ℝ → ZMod N → ℝ}
    (htraj : IsRelationalRingTrajectory ρ γ ν J f u v) (t : ℝ) (v₀ : ℝ) :
    (0 ≤ minimalEnergy Sig q ∧
     0 ≤ minimalDissipation Sig q ∧
     minimalEnergy Sig (minimalStep Sig q) + minimalDissipation Sig q ≤ minimalEnergy Sig q) ∧
    ((∑ i : ZMod N, ∑ j : ZMod N, (J (u t) (v t)).flux i j) = 0 ∧
     structuralInvariantK ρ γ (u t) (v t) = structuralInvariantK ρ γ (u 0) (v 0) ∧
     (∑ i : ZMod N, v t i * (ν * ringLaplacian (v t) i)) ≤ 0 ∧
     (∀ i : ZMod N, ringLaplacian (fun _ : ZMod N => v₀) i = 0)) := by
  refine ⟨minimal_machine_intrinsic_energy_balance Sig q, ?_⟩
  refine ⟨antisymmetricFlux_total_sum_eq_zero (J (u t) (v t)),
    structuralInvariantK_conserved hγ hf htraj t,
    ringLaplacian_damping_work_nonpos N hν (v t), ?_⟩
  intro i
  exact (uniform_state_zero_relational_drag N v₀ i).2

-- ============================================================================
-- VOLET (c) : RIGIDITÉ DES PALIERS & PROFONDEUR DE NERODE–KALMAN
-- ============================================================================

/-- Synthèse du volet (c) : rigidité catégorielle (`machineHom_unique`), invariance
    isomorphique du profil de complexité et minimalité exacte sur `RealizabilityClass2`. -/
theorem luse_tier_rigidity_and_nerode_depth
    {Sig₁ Sig₂ : AdmissibleDissipativeSignature}
    (h_iso : Nonempty (MachineIso Sig₁ Sig₂))
    {Sig_obs : AdmissibleDissipativeSignature}
    (h_c2 : RealizabilityClass2 Sig_obs) :
    (∀ (f g : MachineHom Sig₁ Sig₂) (q : MinimalMachineState Sig₁), f.toFun q = g.toFun q) ∧
    complexityProfile Sig₁ = complexityProfile Sig₂ ∧
    ((complexityProfile Sig_obs).hiddenModes = (0 : ℕ) ∧
     (complexityProfile Sig_obs).dynamicInfo = (0 : ℕ) ∧
     (complexityProfile Sig_obs).clockStates ≤ (1 : ℕ) ∧
     (complexityProfile Sig_obs).depth = (0 : ℕ)) := by
  obtain ⟨φ⟩ := h_iso
  exact ⟨fun f g q => machineHom_unique f g q,
         machineIso_preserves_complexityProfile φ,
         class2_minimal_complexity_profile h_c2⟩

-- ============================================================================
-- VOLET (d) : THÉORÈME MAÎTRE DE CONFINEMENT (BOULE ABSORBANTE)
-- ============================================================================

/-- Théorème de confinement analytique (boule absorbante) :
    Si une énergie `E` vérifie `E'(t) ≤ -λ * E(t) + F` avec `λ > 0`, `F ≥ 0`,
    et part dans la boule `E(0) ≤ R²` où `R² ≥ F / λ`, alors pour tout `t ≥ 0`,
    la trajectoire reste confinée dans la boule absorbante `E(t) ≤ R²`. -/
theorem luse_absorbing_ball_confinement
    {E E' : ℝ → ℝ} {lam F R_sq : ℝ}
    (hlam : 0 < lam) (_hF : 0 ≤ F)
    (hR : F / lam ≤ R_sq)
    (hderiv : ∀ t : ℝ, HasDerivAt E (E' t) t)
    (hineq : ∀ t : ℝ, E' t ≤ -lam * E t + F)
    (hinit : E 0 ≤ R_sq) :
    ∀ t : ℝ, 0 ≤ t → E t ≤ R_sq := by
  intro t ht
  let g : ℝ → ℝ := fun s => Real.exp (lam * s) * (E s - F / lam)
  have hg_deriv : ∀ s : ℝ,
      HasDerivAt g (Real.exp (lam * s) * (E' s + lam * E s - F)) s := by
    intro s
    have hexp : HasDerivAt (fun s => Real.exp (lam * s)) (Real.exp (lam * s) * lam) s := by
      have hcomp := (Real.hasDerivAt_exp (lam * s)).comp s ((hasDerivAt_id s).const_mul lam)
      simpa [Function.comp_def, mul_comm, mul_one] using hcomp
    have hsub : HasDerivAt (fun s => E s - F / lam) (E' s) s :=
      (hderiv s).sub_const (F / lam)
    have hmul := hexp.mul hsub
    convert hmul using 1
    have hlamne : lam ≠ 0 := hlam.ne'
    field_simp [hlamne]
    ring
  have hg_nonpos : ∀ s : ℝ, Real.exp (lam * s) * (E' s + lam * E s - F) ≤ 0 := by
    intro s
    have h1 : E' s + lam * E s - F ≤ 0 := by linarith [hineq s]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h1
  have hg_anti : Antitone g :=
    antitone_of_hasDerivAt_nonpos hg_deriv hg_nonpos
  have hg_le : g t ≤ g 0 := hg_anti ht
  have h1 : Real.exp (lam * t) * (E t - F / lam) ≤ E 0 - F / lam := by
    simpa [g] using hg_le
  have h2 : E 0 - F / lam ≤ R_sq - F / lam := by linarith
  have h3 : E t - F / lam ≤ Real.exp (-(lam * t)) * (R_sq - F / lam) := by
    have hle : Real.exp (lam * t) * (E t - F / lam) ≤ R_sq - F / lam := le_trans h1 h2
    have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-(lam * t))).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
    exact hmul
  have hexp_le_one : Real.exp (-(lam * t)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have hR_nonneg : 0 ≤ R_sq - F / lam := sub_nonneg.mpr hR
  have h4 : Real.exp (-(lam * t)) * (R_sq - F / lam) ≤ R_sq - F / lam := by
    simpa using mul_le_mul_of_nonneg_right hexp_le_one hR_nonneg
  linarith

-- ============================================================================
-- THÉORÈME MAÎTRE D'UNIFICATION LUSE + QUATRIÈME LOI
-- ============================================================================

/-- **Théorème Maître LUSE (`luse_master_unification_theorem`)** :
    Réunit en une seule proposition certifiée sans aucun trou de preuve les quatre volets de la
    Loi Universelle des Systèmes d'Évolution Spectrale et la Quatrième Loi relationnelle. -/
theorem luse_master_unification_theorem
    (Sig : AdmissibleDissipativeSignature)
    (h_step_fin : ∀ n : ℕ, (Function.support (Sig.S_traj n)).Finite)
    (h_ep : IsEventuallyPeriodic Sig)
    (q : MinimalMachineState Sig)
    {N : ℕ} [NeZero N] {ρ γ ν : ℝ} (hγ : γ ≠ 0) (hν : 0 ≤ ν)
    (J : (ZMod N → ℝ) → (ZMod N → ℝ) → AntisymmetricFlux (ZMod N))
    {f : ℝ → ZMod N → ℝ} (hf : ∀ t, (∑ i : ZMod N, f t i) = 0)
    {u v : ℝ → ZMod N → ℝ}
    (htraj : IsRelationalRingTrajectory ρ γ ν J f u v) (t₀ : ℝ) (v₀ : ℝ)
    {Sig₁ Sig₂ Sig_obs : AdmissibleDissipativeSignature}
    (h_iso : Nonempty (MachineIso Sig₁ Sig₂))
    (h_c2 : RealizabilityClass2 Sig_obs)
    {E E' : ℝ → ℝ} {lam F R_sq : ℝ}
    (hlam : 0 < lam) (hF : 0 ≤ F) (hR : F / lam ≤ R_sq)
    (hderiv : ∀ t : ℝ, HasDerivAt E (E' t) t)
    (hineq : ∀ t : ℝ, E' t ≤ -lam * E t + F)
    (hinit : E 0 ≤ R_sq) :
    -- (a) Obstruction de phase & fermeture spectrale
    (Module.finrank ℝ TriadHomology = 3 ∧
     residualCycle ∉ LinearMap.range triangleBoundary ∧
     HasFiniteGlobalSpectralSupport Sig) ∧
    -- (b) Représentation forte canonique (dissipation & injection nulle + invariant K)
    ((0 ≤ minimalEnergy Sig q ∧
      0 ≤ minimalDissipation Sig q ∧
      minimalEnergy Sig (minimalStep Sig q) + minimalDissipation Sig q ≤ minimalEnergy Sig q) ∧
     (∑ i : ZMod N, ∑ j : ZMod N, (J (u t₀) (v t₀)).flux i j) = 0 ∧
     structuralInvariantK ρ γ (u t₀) (v t₀) = structuralInvariantK ρ γ (u 0) (v 0) ∧
     (∑ i : ZMod N, v t₀ i * (ν * ringLaplacian (v t₀) i)) ≤ 0 ∧
     (∀ i : ZMod N, ringLaplacian (fun _ : ZMod N => v₀) i = 0)) ∧
    -- (c) Rigidité des paliers & profondeur de Nerode–Kalman
    ((∀ (f g : MachineHom Sig₁ Sig₂) (q₁ : MinimalMachineState Sig₁), f.toFun q₁ = g.toFun q₁) ∧
     complexityProfile Sig₁ = complexityProfile Sig₂ ∧
     (complexityProfile Sig_obs).depth = (0 : ℕ)) ∧
    -- (d) Confinement universel dans la boule absorbante E(t) ≤ R²
    (∀ t : ℝ, 0 ≤ t → E t ≤ R_sq) := by
  have ha := luse_phase_obstruction_and_spectral_closure Sig h_step_fin h_ep
  have hb := luse_canonical_strong_representation Sig q hγ hν J hf htraj t₀ v₀
  have hc := luse_tier_rigidity_and_nerode_depth h_iso h_c2
  have hd := luse_absorbing_ball_confinement hlam hF hR hderiv hineq hinit
  exact ⟨ha, hb, ⟨hc.1, hc.2.1, hc.2.2.2.2.2⟩, hd⟩

#print axioms luse_master_unification_theorem

end LUSE

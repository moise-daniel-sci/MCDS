import MCDS.CoupledModalGenerator
import MCDS.HiddenModeEntropyBounce
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

noncomputable section

namespace MCDS.MultiResonatorStarNetwork

open MCDS.CoupledModalGenerator
open MCDS.HiddenModeEntropyBounce
open SpectralEvolutionSystem

-- ============================================================================
-- 1. ÉTAT DU RÉSEAU EN ÉTOILE À M RÉSONATEURS & BUS CACHÉ CENTRAL
-- ============================================================================

/-- État d'un réseau en étoile composé de M résonateurs locaux disjoints
    (es : Fin M → ℝ) couplés à un mode relais caché central (us : ℝ). -/
structure StarNetworkState (M : ℕ) where
  res : Fin M → ℝ
  bus : ℝ

/-- Énergie totale du réseau en étoile : somme des énergies locales et du bus. -/
def starTotalEnergy {M : ℕ} (st : StarNetworkState M) : ℝ :=
  (∑ m : Fin M, (st.res m) ^ 2) + st.bus ^ 2

/-- Couplage élémentaire (rotation de Givens d'angle 	heta) entre le
    résonateur local m et le bus caché central. Tous les autres résonateurs
    j ≠ m restent strictement inchangés. -/
def starResonatorBusStep {M : ℕ} (m : Fin M) (theta : ℝ)
    (st : StarNetworkState M) : StarNetworkState M where
  res := fun j =>
    if j = m then Real.cos theta * st.res m - Real.sin theta * st.bus
    else st.res j
  bus := Real.sin theta * st.res m + Real.cos theta * st.bus

/-- Cycle complet de balayage en étoile sur une liste ordonnée de paires
    (résonateur, angle de couplage). -/
def starCycleStep {M : ℕ} : List (Fin M × ℝ) → StarNetworkState M → StarNetworkState M
  | [], st => st
  | (m, theta) :: rest, st => starCycleStep rest (starResonatorBusStep m theta st)

-- ============================================================================
-- 2. THÉORÈMES DE CONSERVATION & DIFFUSION INTERSUBJECTIVE À M CORPS
-- ============================================================================

/-- **Lemme S1 (Conservation unitaire d'un couplage résonateur-bus)** :
    Chaque interaction locale (m, theta) préserve exactement starTotalEnergy. -/
lemma starResonatorBusStep_preserves_energy {M : ℕ} (m : Fin M) (theta : ℝ)
    (st : StarNetworkState M) :
    starTotalEnergy (starResonatorBusStep m theta st) = starTotalEnergy st := by
  unfold starTotalEnergy starResonatorBusStep
  dsimp only
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
  conv_rhs =>
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
  simp only [↓reduceIte]
  have h_rest :
      ∑ j ∈ Finset.univ.erase m, (if j = m then Real.cos theta * st.res m - Real.sin theta * st.bus else st.res j) ^ 2 =
      ∑ j ∈ Finset.univ.erase m, (st.res j) ^ 2 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j ≠ m := (Finset.mem_erase.mp hj).1
    simp [hjm]
  rw [h_rest]
  have hsc : Real.sin theta ^ 2 + Real.cos theta ^ 2 = 1 := Real.sin_sq_add_cos_sq theta
  calc
    (Real.cos theta * st.res m - Real.sin theta * st.bus) ^ 2 +
    (∑ j ∈ Finset.univ.erase m, (st.res j) ^ 2) +
    (Real.sin theta * st.res m + Real.cos theta * st.bus) ^ 2
      = (Real.sin theta ^ 2 + Real.cos theta ^ 2) * ((st.res m) ^ 2 + st.bus ^ 2) +
        ∑ j ∈ Finset.univ.erase m, (st.res j) ^ 2 := by ring
    _ = 1 * ((st.res m) ^ 2 + st.bus ^ 2) + ∑ j ∈ Finset.univ.erase m, (st.res j) ^ 2 := by rw [hsc]
    _ = (st.res m) ^ 2 + (∑ j ∈ Finset.univ.erase m, (st.res j) ^ 2) + st.bus ^ 2 := by ring

/-- **Lemme S2 (Conservation unitaire sur un cycle complet de M résonateurs)** :
    Tout enchaînement starCycleStep ops st préserve l'énergie totale. -/
theorem starCycleStep_preserves_energy {M : ℕ} (ops : List (Fin M × ℝ))
    (st : StarNetworkState M) :
    starTotalEnergy (starCycleStep ops st) = starTotalEnergy st := by
  induction ops generalizing st with
  | nil => rfl
  | cons hd tl ih =>
    simp only [starCycleStep]
    rw [ih, starResonatorBusStep_preserves_energy]

/-- **Lemme S3 (Injection d'un émetteur m0 vers le bus caché)** :
    Si le bus est initialement silencieux (st.bus = 0) et que le résonateur
    m0 est actif (st.res m0 ≠ 0) avec sin theta_0 ≠ 0, alors le bus
    acquiert une amplitude non nulle après le pas (m0, theta_0). -/
lemma bus_activated_by_emitter {M : ℕ} (m0 : Fin M) (theta0 : ℝ)
    (st : StarNetworkState M)
    (h_bus0 : st.bus = 0) (h_em : st.res m0 ≠ 0) (h_th0 : Real.sin theta0 ≠ 0) :
    (starResonatorBusStep m0 theta0 st).bus ≠ 0 := by
  unfold starResonatorBusStep
  dsimp only
  rw [h_bus0, mul_zero, add_zero]
  exact mul_ne_zero h_th0 h_em

/-- **Lemme S4 (Réception par un observateur distant m1 depuis le bus actif)** :
    Si le résonateur m1 est initialement silencieux (st.res m1 = 0) mais que
    le bus caché porte une amplitude non nulle (st.bus ≠ 0) avec sin theta_1 ≠ 0,
    alors m1 acquiert une énergie strictement positive sans lien direct avec m0. -/
lemma receiver_activated_by_bus {M : ℕ} (m1 : Fin M) (theta1 : ℝ)
    (st : StarNetworkState M)
    (h_rec0 : st.res m1 = 0) (h_bus_act : st.bus ≠ 0) (h_th1 : Real.sin theta1 ≠ 0) :
    0 < ((starResonatorBusStep m1 theta1 st).res m1) ^ 2 := by
  unfold starResonatorBusStep
  dsimp only
  simp only [↓reduceIte, h_rec0, mul_zero, zero_sub]
  rw [neg_sq]
  exact sq_pos_of_ne_zero (mul_ne_zero h_th1 h_bus_act)

-- ============================================================================
-- 3. CERTIFICAT DU PILIER XXXVI : COHÉRENCE COLLECTIVE DU BUS EN ÉTOILE
-- ============================================================================

/-- **Certificat d'Extension (Pilier XXXVI — Réseau en Étoile à M Résonateurs)** :
    Certifie que M observateurs locaux isolés les uns des autres peuvent
    s'intriquer informationnellement en O(M) opérations via un bus caché central :
      1. Conservation unitaire globale sous tout cycle de balayage ops,
      2. Diffusion non-locale garantie de tout émetteur m0 vers tout récepteur
         distant m1 ≠ m0 dès que sin theta0 ≠ 0 et sin theta1 ≠ 0,
      3. Plafonnement cohomologique global par phaseObstructionEntropyCeiling. -/
theorem mcds_pillar_xxxvi_star_network_certificate
    {M : ℕ} (m0 m1 : Fin M) (h_ne : m0 ≠ m1)
    (theta0 theta1 κ_mode : ℝ)
    (h_th0 : Real.sin theta0 ≠ 0) (h_th1 : Real.sin theta1 ≠ 0)
    (hκ_mode : 0 < κ_mode)
    {S : SpectralEvolutionSystem}
    [NormedAddCommGroup S.State] [NormedSpace ℝ S.State] [Fintype S.Mode]
    {G : AbstractSpectralGenerator S} {sig : AdmissibleDissipativeSignature}
    (R : FiniteHiddenEntropyRegister G sig)
    (st0 : StarNetworkState M)
    (h_norm : starTotalEnergy st0 ≤ hiddenModeEntropy R.d_hidden κ_mode)
    (h_bus0 : st0.bus = 0)
    (h_em0 : st0.res m0 ≠ 0)
    (h_rec0 : st0.res m1 = 0) :
    let st_after := starCycleStep [(m0, theta0), (m1, theta1)] st0
    (starTotalEnergy st_after = starTotalEnergy st0) ∧
    (0 < (st_after.res m1) ^ 2) ∧
    (starTotalEnergy st_after ≤ phaseObstructionEntropyCeiling R.d_phase κ_mode) := by
  intro st_after
  refine ⟨?_, ?_, ?_⟩
  · exact starCycleStep_preserves_energy [(m0, theta0), (m1, theta1)] st0
  · dsimp only [st_after, starCycleStep]
    have h_bus1 : (starResonatorBusStep m0 theta0 st0).bus ≠ 0 :=
      bus_activated_by_emitter m0 theta0 st0 h_bus0 h_em0 h_th0
    have h_rec1 : (starResonatorBusStep m0 theta0 st0).res m1 = 0 := by
      unfold starResonatorBusStep
      dsimp only
      have h_ne_sym : m1 ≠ m0 := h_ne.symm
      simp [h_ne_sym, h_rec0]
    exact receiver_activated_by_bus m1 theta1 (starResonatorBusStep m0 theta0 st0)
      h_rec1 h_bus1 h_th1
  · rw [starCycleStep_preserves_energy]
    have h_ent := (hidden_entropy_bounded_by_phase_obstruction R hκ_mode).2.1
    linarith

#print axioms mcds_pillar_xxxvi_star_network_certificate

end MCDS.MultiResonatorStarNetwork
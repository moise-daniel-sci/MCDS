import MCDS.CoupledModalGenerator
import MCDS.AntisymmetricModalCascade
import MCDS.HiddenModeEntropyBounce
import MCDS.SpectralInformationReflexivity
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

noncomputable section

namespace MCDS.IntersubjectiveSpectralCoupling

open MCDS.CoupledModalGenerator
open MCDS.AntisymmetricModalCascade
open MCDS.HiddenModeEntropyBounce
open MCDS.SpectralInformationReflexivity
open SpectralEvolutionSystem

-- ============================================================================
-- 1. PARTITION TRIPARTITE : RÉSONATEUR A | RÉSERVOIR CACHÉ | RÉSONATEUR B
-- ============================================================================

/-- Énergie modale du Résonateur local A (`0 ≤ k ≤ N_A`). -/
def resonatorAEnergy (N N_A : ℕ) (u : ModalState N) : ℝ :=
  ∑ k : Fin (N + 1), if k.val ≤ N_A then (u k) ^ 2 else 0

/-- Énergie modale du Réservoir caché intermédiaire (`N_A < k < N_B`). -/
def sharedHiddenReservoirEnergy (N N_A N_B : ℕ) (u : ModalState N) : ℝ :=
  ∑ k : Fin (N + 1), if N_A < k.val ∧ k.val < N_B then (u k) ^ 2 else 0

/-- Énergie modale du Résonateur local B (`N_B ≤ k ≤ N`). -/
def resonatorBEnergy (N N_B : ℕ) (u : ModalState N) : ℝ :=
  ∑ k : Fin (N + 1), if N_B ≤ k.val then (u k) ^ 2 else 0

/-- Couplage bilatéral médié par le réservoir caché :
    1. A se couple à la frontière `(N_A, N_A + 1)`,
    2. B se couple à la frontière `(N_B - 1, N_B)`.
    Il n'existe aucun couplage direct entre A et B dès que `N_A + 2 ≤ N_B`. -/
def mediatedDualResonatorStep
    (theta_A theta_B : ℝ) (N N_A N_B : ℕ)
    (h_A : N_A < N) (h_B_pos : 1 ≤ N_B) (h_B_le : N_B ≤ N) (u : ModalState N) : ModalState N :=
  have h_sub_B : N_B - 1 < N := (by omega)
  boundaryGivensStep theta_B N (N_B - 1) h_sub_B
    (boundaryGivensStep theta_A N N_A h_A u)

/-- Flux informationnel induit sur le Résonateur B par l'activité de A
    à travers le réservoir caché commun. -/
def intersubjectiveInformationFlux
    (theta_A theta_B : ℝ) (N N_A N_B : ℕ)
    (h_A : N_A < N) (h_B_pos : 1 ≤ N_B) (h_B_le : N_B ≤ N) (u : ModalState N) : ℝ :=
  |resonatorBEnergy N N_B (mediatedDualResonatorStep theta_A theta_B N N_A N_B h_A h_B_pos h_B_le u) -
   resonatorBEnergy N N_B u|

-- ============================================================================
-- 2. CONSERVATION TRIPARTITE & INTRICATION SPECTRALEMENT MÉDIÉE
-- ============================================================================

/-- **Lemme I1 (Partition tripartite exacte de l'énergie totale)** :
    Lorsque `N_A < N_B`, `E_A(u) + E_hidden(u) + E_B(u) = totalEnergy(u)`. -/
lemma tripartite_energy_partition
    (N N_A N_B : ℕ) (h_sep : N_A < N_B) (u : ModalState N) :
    resonatorAEnergy N N_A u +
    sharedHiddenReservoirEnergy N N_A N_B u +
    resonatorBEnergy N N_B u = totalEnergy u := by
  unfold resonatorAEnergy sharedHiddenReservoirEnergy resonatorBEnergy
  unfold totalEnergy CoupledModalGenerator.modalEnergy
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h1 : k.val ≤ N_A
  · have h2 : ¬ (N_A < k.val ∧ k.val < N_B) := fun h => Nat.not_lt.mpr h1 h.1
    have h3 : ¬ (N_B ≤ k.val) := Nat.not_le.mpr (Nat.lt_of_le_of_lt h1 h_sep)
    simp [h1, h2, h3]
  · have h1_gt : N_A < k.val := Nat.lt_of_not_ge h1
    by_cases h2 : k.val < N_B
    · have h3 : ¬ (N_B ≤ k.val) := Nat.not_le.mpr h2
      simp [h1, h1_gt, h2, h3]
    · have h3 : N_B ≤ k.val := Nat.le_of_not_gt h2
      simp [h1, h2, h3]

/-- **Lemme I2 (Conservation unitaire sous couplage bilatéral médié)** :
    La double rotation frontière préserve l'énergie totale `totalEnergy u`. -/
lemma mediatedDualResonatorStep_preserves_energy
    (theta_A theta_B : ℝ) (N N_A N_B : ℕ)
    (h_A : N_A < N) (h_B_pos : 1 ≤ N_B) (h_B_le : N_B ≤ N) (u : ModalState N) :
    totalEnergy (mediatedDualResonatorStep theta_A theta_B N N_A N_B h_A h_B_pos h_B_le u) =
    totalEnergy u := by
  unfold mediatedDualResonatorStep
  rw [boundaryGivensStep_preserves_energy, boundaryGivensStep_preserves_energy]

/-- **Lemme I3 (Propagation non-locale A → Réservoir → B)** :
    Dans la configuration minimale à un mode relais (`N_B = N_A + 2`), si toute
    l'activité initiale est localisée sur le bord de A (`u N_A ≠ 0`) tandis que
    le réservoir caché et le Résonateur B sont initialement silencieux (`u k = 0`
    pour tout `k > N_A`), alors le couplage bilatéral génère un transfert
    informationnel strictement positif vers B : `0 < intersubjectiveInformationFlux`,
    sans aucun lien direct entre A et B. -/
lemma non_local_intersubjective_coupling_nonzero
    (theta_A theta_B : ℝ) (N N_A : ℕ) (h_N : N_A + 2 ≤ N)
    (htheta_A : Real.sin theta_A ≠ 0) (htheta_B : Real.sin theta_B ≠ 0)
    (u : ModalState N)
    (hA_active : u ⟨N_A, by omega⟩ ≠ 0)
    (h_rest_silent : ∀ k : Fin (N + 1), N_A < k.val → u k = 0) :
    0 < intersubjectiveInformationFlux theta_A theta_B N N_A (N_A + 2)
      (by omega) (by omega) h_N u := by
  let N_B := N_A + 2
  have h_A : N_A < N := by omega
  have h_B_pos : 1 ≤ N_B := by omega
  have h_B_le : N_B ≤ N := h_N
  have h_sub_B : N_B - 1 < N := by omega
  unfold intersubjectiveInformationFlux
  -- 1. L'énergie initiale de B est nulle
  have h_EB0 : resonatorBEnergy N N_B u = 0 := by
    unfold resonatorBEnergy
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : N_B ≤ k.val
    · have hgt : N_A < k.val := by omega
      simp [hk, h_rest_silent k hgt]
    · simp [hk]
  -- 2. Après le pas A, le mode relais `N_A + 1` reçoit `sin theta_A * u N_A`
  let u1 := boundaryGivensStep theta_A N N_A h_A u
  let i_rel : Fin (N + 1) := ⟨N_A + 1, by omega⟩
  let i_B : Fin (N + 1) := ⟨N_B, by omega⟩
  have h_u1_rel : u1 i_rel = Real.sin theta_A * u ⟨N_A, by omega⟩ := by
    unfold u1 boundaryGivensStep
    dsimp only [i_rel]
    have h1 : ¬ (N_A + 1 = N_A) := by omega
    have h_silent_rel : u ⟨N_A + 1, Nat.succ_lt_succ h_A⟩ = 0 :=
      h_rest_silent ⟨N_A + 1, Nat.succ_lt_succ h_A⟩ (Nat.lt_succ_self N_A)
    rw [ite_eq_right h1, ite_eq_left rfl, h_silent_rel, mul_zero, add_zero]
  have h_u1_B : u1 i_B = 0 := by
    unfold u1 boundaryGivensStep
    have h1 : ¬ (i_B.val = N_A) := by simp [i_B, N_B]
    have h2 : ¬ (i_B.val = N_A + 1) := by simp [i_B, N_B]
    simp only [h1, h2, ↓reduceIte]
    exact h_rest_silent i_B (by simp [i_B, N_B])
  -- 3. Après le pas B (frontière `(N_A + 1, N_A + 2)`), le mode `N_B` reçoit `sin theta_B * u1 i_rel`
  let u2 := mediatedDualResonatorStep theta_A theta_B N N_A N_B h_A h_B_pos h_B_le u
  have h_u2_B : u2 i_B = Real.sin theta_B * (Real.sin theta_A * u ⟨N_A, by omega⟩) := by
    change boundaryGivensStep theta_B N (N_B - 1) h_sub_B u1 i_B = _
    unfold boundaryGivensStep
    dsimp only [i_B]
    have h_nb1 : N_B - 1 = N_A + 1 := by simp [N_B]
    have h1 : ¬ (N_B = N_B - 1) := by omega
    have h2 : N_B = (N_B - 1) + 1 := by omega
    rw [ite_eq_right h1, ite_eq_left h2]
    have h_rel_eq : u1 ⟨N_B - 1, Nat.lt_succ_of_lt h_sub_B⟩ = u1 i_rel := by
      exact congrArg u1 (Fin.ext h_nb1)
    have h_b_eq : u1 ⟨(N_B - 1) + 1, Nat.succ_lt_succ h_sub_B⟩ = u1 i_B := by
      exact congrArg u1 (Fin.ext h2.symm)
    rw [h_rel_eq, h_b_eq, h_u1_rel, h_u1_B]
    ring
  -- 4. L'énergie de B après couplage est donc ≥ (u2 i_B)^2 > 0
  have h_EB2_ge : (u2 i_B) ^ 2 ≤ resonatorBEnergy N N_B u2 := by
    unfold resonatorBEnergy
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i_B)]
    have hiB : N_B ≤ i_B.val := le_rfl
    simp only [hiB, ↓reduceIte]
    have h_rest_nonneg :
        0 ≤ ∑ k ∈ Finset.univ.erase i_B, (if N_B ≤ k.val then (u2 k) ^ 2 else 0) := by
      refine Finset.sum_nonneg fun k _ => ?_
      split_ifs <;> positivity
    linarith
  have h_pos_sq : 0 < (u2 i_B) ^ 2 := by
    rw [h_u2_B]
    exact sq_pos_of_ne_zero (mul_ne_zero htheta_B (mul_ne_zero htheta_A hA_active))
  rw [h_EB0, sub_zero, abs_of_nonneg (by linarith)]
  linarith

-- ============================================================================
-- 3. CERTIFICAT DU PILIER XXXV : INTERSUBJECTIVITÉ & INTRICATION SPECTRALE
-- ============================================================================

/-- **Certificat d'Extension (Pilier XXXV — Intersubjectivité Spectrale)** :
    Démontre que deux résonateurs locaux disjoints A (`0 .. N_A`) et B (`N_A + 2 .. N`),
    sans couplage direct entre eux, s'intriquent informationnellement via le
    réservoir caché commun (`N_A + 1`) :
      1. Conservation unitaire tripartite `E_A + E_hidden + E_B = totalEnergy`,
      2. Propagation non-locale certifiée `0 < intersubjectiveInformationFlux`,
      3. Plafonnement cohomologique de la bande passante intersubjective par `H_{C¹}(G)`. -/
theorem mcds_pillar_xxxv_intersubjective_certificate
    (theta_A theta_B κ_mode : ℝ) (N N_A : ℕ) (h_N : N_A + 2 ≤ N)
    (htheta_A : Real.sin theta_A ≠ 0) (htheta_B : Real.sin theta_B ≠ 0)
    (hκ_mode : 0 < κ_mode)
    {S : SpectralEvolutionSystem}
    [NormedAddCommGroup S.State] [NormedSpace ℝ S.State] [Fintype S.Mode]
    {G : AbstractSpectralGenerator S} {sig : AdmissibleDissipativeSignature}
    (R : FiniteHiddenEntropyRegister G sig)
    (u0 : ModalState N)
    (h_norm : totalEnergy u0 ≤ hiddenModeEntropy R.d_hidden κ_mode)
    (hA_active : u0 ⟨N_A, by omega⟩ ≠ 0)
    (h_rest_silent : ∀ k : Fin (N + 1), N_A < k.val → u0 k = 0) :
    let N_B := N_A + 2
    let u_coupled := mediatedDualResonatorStep theta_A theta_B N N_A N_B (by omega) (by omega) h_N u0
    (resonatorAEnergy N N_A u_coupled +
     sharedHiddenReservoirEnergy N N_A N_B u_coupled +
     resonatorBEnergy N N_B u_coupled = totalEnergy u0) ∧
    (0 < intersubjectiveInformationFlux theta_A theta_B N N_A N_B (by omega) (by omega) h_N u0) ∧
    (intersubjectiveInformationFlux theta_A theta_B N N_A N_B (by omega) (by omega) h_N u0 ≤
     phaseObstructionEntropyCeiling R.d_phase κ_mode) := by
  intro N_B u_coupled
  refine ⟨?_, ?_, ?_⟩
  · rw [tripartite_energy_partition N N_A N_B (by omega) u_coupled]
    exact mediatedDualResonatorStep_preserves_energy theta_A theta_B N N_A N_B (by omega) (by omega) h_N u0
  · exact non_local_intersubjective_coupling_nonzero theta_A theta_B N N_A h_N htheta_A htheta_B u0 hA_active h_rest_silent
  · have h_part0 := tripartite_energy_partition N N_A N_B (by omega) u0
    have h_part2 := tripartite_energy_partition N N_A N_B (by omega) u_coupled
    rw [mediatedDualResonatorStep_preserves_energy] at h_part2
    have h_nonneg (v : ModalState N) :
        0 ≤ resonatorAEnergy N N_A v ∧
        0 ≤ sharedHiddenReservoirEnergy N N_A N_B v ∧
        0 ≤ resonatorBEnergy N N_B v := by
      refine ⟨Finset.sum_nonneg fun k _ => ?_, Finset.sum_nonneg fun k _ => ?_, Finset.sum_nonneg fun k _ => ?_⟩
      all_goals split_ifs <;> positivity
    obtain ⟨hA0, hH0, hB0⟩ := h_nonneg u0
    obtain ⟨hA2, hH2, hB2⟩ := h_nonneg u_coupled
    have h_flux_le : intersubjectiveInformationFlux theta_A theta_B N N_A N_B (by omega) (by omega) h_N u0 ≤ totalEnergy u0 := by
      unfold intersubjectiveInformationFlux
      rw [abs_le]
      constructor <;> linarith
    have h_ent := (hidden_entropy_bounded_by_phase_obstruction R hκ_mode).2.1
    linarith

#print axioms mcds_pillar_xxxv_intersubjective_certificate

end MCDS.IntersubjectiveSpectralCoupling

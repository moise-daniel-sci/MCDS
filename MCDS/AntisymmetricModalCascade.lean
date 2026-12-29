import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import MCDS.CoupledModalGenerator

namespace MCDS.AntisymmetricModalCascade

open BigOperators
open MCDS.CoupledModalGenerator

-- ============================================================================
-- 1. NOYAU DE TRANSFERT INTER-MODAL ANTISYMETRIQUE J_{k,j}(u) = -J_{j,k}(u)
-- ============================================================================

/-- Coefficient d'interaction antisymétrique entre deux modes `k` et `j`.
    Représente le couplage convectif / dispersif non linéaire de l'EDP 079
    qui échange de l'énergie entre fréquences distinctes sans en créer ni en détruire. -/
noncomputable def antisymmetricCoeff (beta : Real) (N : Nat) (k j : Fin (N + 1)) : Real :=
  beta * ((k.val : Real) - (j.val : Real)) / ((k.val + j.val + 2 : Nat) : Real)

lemma antisymmetricCoeff_skew (beta : Real) (N : Nat) (k j : Fin (N + 1)) :
    antisymmetricCoeff beta N k j = - antisymmetricCoeff beta N j k := by
  unfold antisymmetricCoeff
  have hden : ((k.val + j.val + 2 : Nat) : Real) = ((j.val + k.val + 2 : Nat) : Real) := by
    congr 1; omega
  rw [hden]
  ring

lemma antisymmetricCoeff_diag (beta : Real) (N : Nat) (k : Fin (N + 1)) :
    antisymmetricCoeff beta N k k = 0 := by
  unfold antisymmetricCoeff
  simp

/-- Flux inter-modal conservatif `(J u) k = ∑ j, J_{k,j} * u j`. -/
noncomputable def conservativeModalFlux (beta : Real) (N : Nat) (u : ModalState N) :
    ModalState N :=
  fun k => ∑ j : Fin (N + 1), antisymmetricCoeff beta N k j * u j

-- ============================================================================
-- 2. IDENTITE D'ORTHOGONALITE ENERGETIQUE <J u, u> = 0
-- ============================================================================

/-- **Théorème d'orthogonalité énergétique (Pilier XXXII.1)** :
    Le produit scalaire spectral `∑ k, u k * (J u) k` est identiquement nul
    pour tout état modal `u` et toute intensité de couplage `beta`.
    Le transfert non linéaire redistribue l'énergie entre modes sans perte ni gain. -/
theorem antisymmetric_flux_energy_orthogonal (beta : Real) (N : Nat) (u : ModalState N) :
    ∑ k : Fin (N + 1), u k * conservativeModalFlux beta N u k = 0 := by
  unfold conservativeModalFlux
  have h_expand :
      (∑ k : Fin (N + 1), u k * ∑ j : Fin (N + 1), antisymmetricCoeff beta N k j * u j) =
      ∑ k : Fin (N + 1), ∑ j : Fin (N + 1), u k * antisymmetricCoeff beta N k j * u j := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have h_swap :
      (∑ k : Fin (N + 1), ∑ j : Fin (N + 1), u k * antisymmetricCoeff beta N k j * u j) =
      ∑ j : Fin (N + 1), ∑ k : Fin (N + 1), u k * antisymmetricCoeff beta N k j * u j :=
    Finset.sum_comm
  have h_neg :
      (∑ j : Fin (N + 1), ∑ k : Fin (N + 1), u k * antisymmetricCoeff beta N k j * u j) =
      - (∑ k : Fin (N + 1), ∑ j : Fin (N + 1), u k * antisymmetricCoeff beta N k j * u j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [antisymmetricCoeff_skew beta N j k]
    ring
  linarith

-- ============================================================================
-- 3. PAS DE TRANSFERT CONSERVATIF PAR ROTATION DE GIVENS (MODES 0 ET 1)
-- ============================================================================

/-- Opérateur unitaire (orthogonal) de mélange entre le mode fondamental `0`
    et le premier harmonique `1` d'angle `theta` :
    - Préserve exactement la norme euclidienne `totalEnergy` (cascade conservative),
    - Permet un transfert réel d'énergie vers un mode initialement nul. -/
noncomputable def givensCascadeStep (theta : Real) (N : Nat) (u : ModalState N) : ModalState N :=
  fun k =>
    if hN : 1 ≤ N then
      if k.val = 0 then
        Real.cos theta * u ⟨0, Nat.zero_lt_succ N⟩ - Real.sin theta * u ⟨1, Nat.lt_succ_of_le hN⟩
      else if k.val = 1 then
        Real.sin theta * u ⟨0, Nat.zero_lt_succ N⟩ + Real.cos theta * u ⟨1, Nat.lt_succ_of_le hN⟩
      else
        u k
    else
      u k

/-- L'étape de cascade conservative préserve rigoureusement l'énergie totale `∑ k, (u k)^2`. -/
theorem givensCascadeStep_preserves_energy (theta : Real) (N : Nat) (u : ModalState N) :
    totalEnergy (givensCascadeStep theta N u) = totalEnergy u := by
  unfold totalEnergy modalEnergy givensCascadeStep
  by_cases hN : 1 ≤ N
  · simp only [dite_eq_left hN]
    let i0 : Fin (N + 1) := ⟨0, Nat.zero_lt_succ N⟩
    let i1 : Fin (N + 1) := ⟨1, Nat.lt_succ_of_le hN⟩
    have hi01 : i0 ≠ i1 := by simp [i0, i1]
    have h_pair :
        (Real.cos theta * u i0 - Real.sin theta * u i1) ^ 2 +
        (Real.sin theta * u i0 + Real.cos theta * u i1) ^ 2 =
        (u i0) ^ 2 + (u i1) ^ 2 := by
      have hsc : Real.sin theta ^ 2 + Real.cos theta ^ 2 = 1 := Real.sin_sq_add_cos_sq theta
      calc
        (Real.cos theta * u i0 - Real.sin theta * u i1) ^ 2 +
          (Real.sin theta * u i0 + Real.cos theta * u i1) ^ 2
            = (Real.sin theta ^ 2 + Real.cos theta ^ 2) * ((u i0) ^ 2 + (u i1) ^ 2) := by ring
        _ = 1 * ((u i0) ^ 2 + (u i1) ^ 2) := by rw [hsc]
        _ = (u i0) ^ 2 + (u i1) ^ 2 := one_mul _
    have h_split_lhs := Finset.add_sum_erase Finset.univ
      (fun k : Fin (N + 1) =>
        (if k.val = 0 then Real.cos theta * u i0 - Real.sin theta * u i1
         else if k.val = 1 then Real.sin theta * u i0 + Real.cos theta * u i1
         else u k) ^ 2)
      (Finset.mem_univ i0)
    have h_split_lhs2 := Finset.add_sum_erase (Finset.univ.erase i0)
      (fun k : Fin (N + 1) =>
        (if k.val = 0 then Real.cos theta * u i0 - Real.sin theta * u i1
         else if k.val = 1 then Real.sin theta * u i0 + Real.cos theta * u i1
         else u k) ^ 2)
      (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩)
    have h_split_rhs := Finset.add_sum_erase Finset.univ
      (fun k : Fin (N + 1) => (u k) ^ 2) (Finset.mem_univ i0)
    have h_split_rhs2 := Finset.add_sum_erase (Finset.univ.erase i0)
      (fun k : Fin (N + 1) => (u k) ^ 2)
      (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩)
    rw [← h_split_lhs, ← h_split_lhs2, ← h_split_rhs, ← h_split_rhs2]
    have h_rest :
        ∑ k ∈ (Finset.univ.erase i0).erase i1,
          (if k.val = 0 then Real.cos theta * u i0 - Real.sin theta * u i1
           else if k.val = 1 then Real.sin theta * u i0 + Real.cos theta * u i1
           else u k) ^ 2 =
        ∑ k ∈ (Finset.univ.erase i0).erase i1, (u k) ^ 2 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 : k ≠ i1 := (Finset.mem_erase.mp hk).1
      have hk0 : k ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hk0v : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
      have hk1v : k.val ≠ 1 := fun h => hk1 (Fin.ext h)
      simp [hk0v, hk1v]
    rw [h_rest]
    have hi0_val : i0.val = 0 := rfl
    have hi1_val : i1.val = 1 := rfl
    simp [hi0_val, hi1_val]
    linarith
  · simp [hN]

/-- **Preuve de transfert inter-modal effectif (Pilier XXXII.2)** :
    Si le mode 0 est initialement excité (`u i0 ≠ 0`) et le mode 1 est vide (`u i1 = 0`),
    alors après le pas de cascade (`sin theta ≠ 0`), le mode 1 acquiert une énergie
    strictement positive `0 < (u_next i1)^2`, contrairement à une évolution purement diagonale. -/
theorem intermodal_energy_transfer_nontrivial
    (theta : Real) (N : Nat) (hN : 1 ≤ N) (u : ModalState N)
    (htheta : Real.sin theta ≠ 0)
    (hu0 : u ⟨0, Nat.zero_lt_succ N⟩ ≠ 0)
    (hu1 : u ⟨1, Nat.lt_succ_of_le hN⟩ = 0) :
    0 < (givensCascadeStep theta N u ⟨1, Nat.lt_succ_of_le hN⟩) ^ 2 := by
  unfold givensCascadeStep
  simp only [dite_eq_left hN]
  have h10 : ¬ ((⟨1, Nat.lt_succ_of_le hN⟩ : Fin (N + 1)).val = 0) := by simp
  simp only [h10, ↓reduceIte, hu1, mul_zero, add_zero]
  exact sq_pos_of_ne_zero (mul_ne_zero htheta hu0)

-- ============================================================================
-- 4. DYNAMIQUE COMPLETE CASCADE + DISSIPATION COUPLEE (PILIER XXXII)
-- ============================================================================

/-- Pas complet combinant :
    1. Le transfert conservatif inter-modal `givensCascadeStep theta N`,
    2. L'amortissement spectral non-diagonal `stateDependentPhi` du Pilier XXXI. -/
noncomputable def cascadeDissipativeStep
    (Psi : MCDS.GenerativeReduction.PrimitiveSpinorWaveField)
    (gamma kappa dt theta : Real) (N : Nat) (u : ModalState N) : ModalState N :=
  let u_casc := givensCascadeStep theta N u
  let phi := stateDependentPhi Psi gamma kappa dt N
  fun k => phi u_casc k * u_casc k

/-- Trajectoire discrète complète sous cascade inter-modale et dissipation couplée. -/
noncomputable def cascadeTraj
    (Psi : MCDS.GenerativeReduction.PrimitiveSpinorWaveField)
    (gamma kappa dt theta : Real) (N : Nat) (u0 : ModalState N) : Nat → ModalState N
  | 0 => u0
  | n + 1 => cascadeDissipativeStep Psi gamma kappa dt theta N (cascadeTraj Psi gamma kappa dt theta N u0 n)

/-- Identité élémentaire de bilan énergétique pour tout multiplicateur modal `phi`. -/
lemma multiplier_energy_balance (N : Nat) (phi : ModalState N → ModalState N) (v : ModalState N) :
    totalEnergy (fun k => phi v k * v k) + totalDissipation phi v = totalEnergy v := by
  unfold totalEnergy totalDissipation modalDissipation
  simp only [modalEnergy]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **Bilan énergétique exact & décroissance géométrique sous cascade (Pilier XXXII.3)** :
    La combinaison du transfert conservatif inter-modal et de la dissipation spectrale
    maintient le bilan exact `E(n+1) + D(n) = E(n)` et garantit une décroissance
    géométrique globale `totalEnergy (u n) ≤ rho ^ n * totalEnergy u0` (`0 < rho < 1`). -/

lemma local_coupledModalRate_pos
    (Psi : MCDS.GenerativeReduction.PrimitiveSpinorWaveField)
    (gamma kappa : Real) (hgamma : 0 < gamma) (hkappa : 0 < kappa)
    (N : Nat) (u : ModalState N) (k : Fin (N + 1)) :
    0 < coupledModalRate Psi gamma kappa N u k :=
  (coupled_modal_generator_breaks_spectral_closure Psi gamma kappa hgamma hkappa N).1 u k

theorem cascade_dissipative_balance_and_geometric_rate
    (Psi : MCDS.GenerativeReduction.PrimitiveSpinorWaveField)
    (gamma kappa dt theta : Real) (N : Nat)
    (hgamma : 0 < gamma) (hkappa : 0 < kappa) (hdt : 0 < dt)
    (u0 : ModalState N) :
    (∀ n : Nat,
      let un := cascadeTraj Psi gamma kappa dt theta N u0 n
      let u_casc := givensCascadeStep theta N un
      let phi := stateDependentPhi Psi gamma kappa dt N
      totalEnergy (cascadeTraj Psi gamma kappa dt theta N u0 (n + 1)) +
        totalDissipation phi u_casc = totalEnergy un) ∧
    (∃ rho : Real,
      0 < rho ∧ rho < 1 ∧
      ∀ n : Nat,
        totalEnergy (cascadeTraj Psi gamma kappa dt theta N u0 n) ≤
          rho ^ n * totalEnergy u0) := by
  constructor
  · intro n
    dsimp only [cascadeTraj, cascadeDissipativeStep]
    rw [multiplier_energy_balance]
    exact givensCascadeStep_preserves_energy theta N (cascadeTraj Psi gamma kappa dt theta N u0 n)
  · -- Facteur de contraction maximal uniforme donné par le taux couplé à l'état nul
    let uZero : ModalState N := fun _ => 0
    let q : Fin (N + 1) → Real := fun k =>
      stateDependentPhi Psi gamma kappa dt N uZero k
    let qMax : Real := Finset.univ.sup' Finset.univ_nonempty q
    have hq_pos : ∀ k : Fin (N + 1), 0 < q k := by
      intro k
      dsimp only [q]
      unfold stateDependentPhi
      have hrate := local_coupledModalRate_pos Psi gamma kappa hgamma hkappa N uZero k
      positivity
    have hq_lt : ∀ k : Fin (N + 1), q k < 1 := by
      intro k
      dsimp only [q]
      unfold stateDependentPhi
      have hrate :=  local_coupledModalRate_pos Psi gamma kappa hgamma hkappa N uZero k
      have hk_pos : 0 < dt * coupledModalRate Psi gamma kappa N uZero k := mul_pos hdt hrate
      have h1_lt : (1 : Real) < Real.sqrt (1 + dt * coupledModalRate Psi gamma kappa N uZero k) := by
        calc
          (1 : Real) = Real.sqrt 1 := Real.sqrt_one.symm
          _ < Real.sqrt (1 + dt * coupledModalRate Psi gamma kappa N uZero k) :=
              Real.sqrt_lt_sqrt (by norm_num) (by linarith)
      rw [div_lt_one (by linarith)]
      exact h1_lt
    have hqMax_pos : 0 < qMax :=
      lt_of_lt_of_le (hq_pos ⟨0, Nat.zero_lt_succ N⟩) (Finset.le_sup' q (Finset.mem_univ _))
    have hqMax_lt : qMax < 1 := by
      rw [Finset.sup'_lt_iff]
      intro k _
      exact hq_lt k
    refine ⟨qMax ^ 2, sq_pos_of_pos hqMax_pos, ?_, ?_⟩
    · nlinarith
    · intro n
      induction n with
      | zero =>
        simp [cascadeTraj]
      | succ m ih =>
        have hstep :
            totalEnergy (cascadeTraj Psi gamma kappa dt theta N u0 (m + 1)) ≤
              qMax ^ 2 * totalEnergy (givensCascadeStep theta N (cascadeTraj Psi gamma kappa dt theta N u0 m)) := by
          dsimp only [cascadeTraj, cascadeDissipativeStep, totalEnergy, modalEnergy]
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          set v := givensCascadeStep theta N (cascadeTraj Psi gamma kappa dt theta N u0 m)
          have hphi_pos : 0 < stateDependentPhi Psi gamma kappa dt N v k := by
            unfold stateDependentPhi
            have hrate :=  local_coupledModalRate_pos Psi gamma kappa hgamma hkappa N v k
            positivity
          have hphi_le_qk : stateDependentPhi Psi gamma kappa dt N v k ≤ q k := by
            unfold stateDependentPhi
            dsimp only [q]
            unfold stateDependentPhi
            have hrate_ge :
                coupledModalRate Psi gamma kappa N uZero k ≤
                  coupledModalRate Psi gamma kappa N v k := by
              unfold coupledModalRate
              have hsum_nonneg :
                  0 ≤ ∑ j : Fin (N + 1), modalCouplingKernel k.val j.val * (v j) ^ 2 := by
                refine Finset.sum_nonneg fun j _ => ?_
                unfold modalCouplingKernel
                positivity
              have hzero :
                  ∑ j : Fin (N + 1), modalCouplingKernel k.val j.val * (uZero j) ^ 2 = 0 := by
                simp [uZero]
              rw [hzero]
              nlinarith
            have hden_pos :
                0 < Real.sqrt (1 + dt * coupledModalRate Psi gamma kappa N uZero k) := by
              have hrate := local_coupledModalRate_pos Psi gamma kappa hgamma hkappa N uZero k
              positivity
            have hsqrt_le :
                Real.sqrt (1 + dt * coupledModalRate Psi gamma kappa N uZero k) ≤
                  Real.sqrt (1 + dt * coupledModalRate Psi gamma kappa N v k) :=
              Real.sqrt_le_sqrt (by nlinarith)
            exact one_div_le_one_div_of_le hden_pos hsqrt_le
          have hphi_le_max : stateDependentPhi Psi gamma kappa dt N v k ≤ qMax :=
            le_trans hphi_le_qk (Finset.le_sup' q (Finset.mem_univ k))
          have hsq_le : (stateDependentPhi Psi gamma kappa dt N v k) ^ 2 ≤ qMax ^ 2 := by
            nlinarith
          calc
            (stateDependentPhi Psi gamma kappa dt N v k * v k) ^ 2
              = (stateDependentPhi Psi gamma kappa dt N v k) ^ 2 * (v k) ^ 2 := by ring
            _ ≤ qMax ^ 2 * (v k) ^ 2 := mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
        rw [givensCascadeStep_preserves_energy] at hstep
        calc
          totalEnergy (cascadeTraj Psi gamma kappa dt theta N u0 (m + 1))
            ≤ qMax ^ 2 * totalEnergy (cascadeTraj Psi gamma kappa dt theta N u0 m) := hstep
          _ ≤ qMax ^ 2 * ((qMax ^ 2) ^ m * totalEnergy u0) :=
              mul_le_mul_of_nonneg_left ih (sq_nonneg _)
          _ = (qMax ^ 2) ^ (m + 1) * totalEnergy u0 := by
              rw [pow_succ']
              ring

#print axioms antisymmetric_flux_energy_orthogonal
#print axioms intermodal_energy_transfer_nontrivial
#print axioms cascade_dissipative_balance_and_geometric_rate

end MCDS.AntisymmetricModalCascade

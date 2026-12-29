import MCDS.MultimodalVariationalGenerator
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace MCDS.CoupledModalGenerator

open Finset BigOperators
open Real Filter Topology MeasureTheory Finset BigOperators
open SpectralEvolutionSystem
open MachineSpectralTheory
open MCDS.PhaseObstructionHiddenModesBridge
open MCDS.HiddenModeEntropyBounce
open MCDS.CosmologicalScreeningVariationalP10
open MCDS.CasimirCutoffVacuumP24
open MCDS.EntropicGravityCohomologyP29
open MCDS.ElectroweakVirialHiggsP30
open MCDS.MasterStructuralLaw
open MCDS.GenerativeReduction
open MCDS.VariationalSpectralGenerator
open MCDS.MultimodalVariationalGenerator

-- ============================================================================
-- 1. NOYAU D'INTERACTION NON-DIAGONAL & GENERATEUR MODAL COUPLE
-- ============================================================================

/-- Noyau d'interaction symetrique positif entre les modes. -/
noncomputable def modalCouplingKernel (k j : Nat) : Real :=
  1 / ((k : Real) + (j : Real) + 2)

theorem modal_coupling_kernel_pos (k j : Nat) :
    0 < modalCouplingKernel k j := by
  unfold modalCouplingKernel
  positivity

/-- Taux de relaxation modal couple dependant de l'etat. -/
noncomputable def coupledModalRate
    (Psi : PrimitiveSpinorWaveField) (gamma kappa : Real) (N : Nat)
    (u : Fin (N + 1) -> Real) (k : Fin (N + 1)) : Real :=
  jacobiSpectralDecayRate Psi gamma k.1 +
    kappa * Finset.sum Finset.univ (fun j : Fin (N + 1) =>
      modalCouplingKernel k.1 j.1 * (u j) ^ 2)

noncomputable def coupledModalGenerator
    (Psi : PrimitiveSpinorWaveField) (gamma kappa : Real) (N : Nat) :
    AbstractSpectralGenerator (multimodalJacobiSystem Psi N) where
  rate u k := coupledModalRate Psi gamma kappa N u k

theorem coupled_modal_rate_pos
    (Psi : PrimitiveSpinorWaveField) (gamma kappa : Real) (N : Nat)
    (hgamma : 0 < gamma) (hkappa : 0 < kappa)
    (u : Fin (N + 1) -> Real) (k : Fin (N + 1)) :
    0 < coupledModalRate Psi gamma kappa N u k := by
  unfold coupledModalRate jacobiSpectralDecayRate
  have hOmega : 0 < jacobiOperatorEigenvalue Psi k.1 :=
    (variational_jacobi_operator_derivation Psi k.1 0 0).2.1
  have h_diag : 0 < (2 * gamma) / jacobiOperatorEigenvalue Psi k.1 := by positivity
  have h_sum_nonneg : 0 <= Finset.sum Finset.univ (fun j : Fin (N + 1) =>
      modalCouplingKernel k.1 j.1 * (u j) ^ 2) := by
    apply Finset.sum_nonneg
    intro j _
    have hW := modal_coupling_kernel_pos k.1 j.1
    positivity
  have h_coup_nonneg : 0 <= kappa * Finset.sum Finset.univ (fun j : Fin (N + 1) =>
      modalCouplingKernel k.1 j.1 * (u j) ^ 2) := mul_nonneg (le_of_lt hkappa) h_sum_nonneg
  linarith

theorem coupled_modal_rate_even
    (Psi : PrimitiveSpinorWaveField) (gamma kappa : Real) (N : Nat)
    (u : Fin (N + 1) -> Real) (k : Fin (N + 1)) :
    coupledModalRate Psi gamma kappa N (fun j => -u j) k =
      coupledModalRate Psi gamma kappa N u k := by
  unfold coupledModalRate
  congr 2
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

theorem coupled_modal_generator_breaks_spectral_closure
    (Psi : PrimitiveSpinorWaveField) (gamma kappa : Real)
    (hgamma : 0 < gamma) (hkappa : 0 < kappa) (N : Nat) :
    (forall u k, 0 < (coupledModalGenerator Psi gamma kappa N).rate u k) /\
    Not (IsSpectrallyClosed (coupledModalGenerator Psi gamma kappa N)) := by
  have h_rate_pos : forall u k, 0 < (coupledModalGenerator Psi gamma kappa N).rate u k :=
    fun u k => coupled_modal_rate_pos Psi gamma kappa N hgamma hkappa u k
  refine And.intro h_rate_pos ?h_not_closed
  case h_not_closed =>
    intro h_closed
    let u : (multimodalJacobiSystem Psi N).State := multimodalHarmonicProfile N
    let v : (multimodalJacobiSystem Psi N).State := fun k => -multimodalHarmonicProfile N k
    have h_iso : (multimodalJacobiSystem Psi N).isospectralSetoid.r u v := by
      intro f
      dsimp [SpectralEvolutionSystem.isospectralSetoid,
        SpectralEvolutionSystem.spectralQWeighted,
        SpectralEvolutionSystem.modeEnergy, multimodalJacobiSystem, u, v]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      congr 1
      dsimp [SpectralEvolutionSystem.coeff]
      ring
    have h_flux := h_closed u v h_iso id
    have h_antisymm : spectralFlux (coupledModalGenerator Psi gamma kappa N) id v =
        -spectralFlux (coupledModalGenerator Psi gamma kappa N) id u := by
      dsimp [spectralFlux, coupledModalGenerator, multimodalJacobiSystem, u, v]
      rw [← mul_neg]; congr 1
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have h_even := coupled_modal_rate_even Psi gamma kappa N (multimodalHarmonicProfile N) k
      rw [h_even]
      change _ * (-multimodalHarmonicProfile N k) * _ =
        -(_ * multimodalHarmonicProfile N k * _)
      ring
    rw [h_antisymm] at h_flux
    have h_flux_zero : spectralFlux (coupledModalGenerator Psi gamma kappa N) id u = 0 := by
      linarith
    have h_flux_pos : 0 < spectralFlux (coupledModalGenerator Psi gamma kappa N) id u := by
      dsimp [spectralFlux, coupledModalGenerator, multimodalJacobiSystem, u]
      refine mul_pos (by norm_num) ?_
      apply Finset.sum_pos
      case h =>
        intro k _
        have hOmegak : 0 < jacobiOperatorEigenvalue Psi k.1 :=
          (variational_jacobi_operator_derivation Psi k.1 0 0).2.1
        have huk : 0 < multimodalHarmonicProfile N k := multimodal_harmonic_profile_pos N k
        have hGammak : 0 < coupledModalRate Psi gamma kappa N (multimodalHarmonicProfile N) k :=
          coupled_modal_rate_pos Psi gamma kappa N hgamma hkappa (multimodalHarmonicProfile N) k
        dsimp [SpectralEvolutionSystem.eig, SpectralEvolutionSystem.coeff]
        positivity
      case hs =>
        exact Finset.univ_nonempty
    linarith

-- ============================================================================
-- 2. ATTENUATION EFFECTIVE & BILAN DISSIPATIF
-- ============================================================================

noncomputable def coupledEffectiveDecayRate
    (Psi : PrimitiveSpinorWaveField) (gamma kappa : Real) (N k : Nat) : Real :=
  jacobiSpectralDecayRate Psi gamma k +
    kappa * Finset.sum (Finset.range (N + 1)) (fun j => modalCouplingKernel k j)

theorem coupled_effective_decay_rate_pos
    (Psi : PrimitiveSpinorWaveField) (gamma kappa : Real) (N k : Nat)
    (hgamma : 0 < gamma) (hkappa : 0 < kappa) :
    0 < coupledEffectiveDecayRate Psi gamma kappa N k := by
  unfold coupledEffectiveDecayRate jacobiSpectralDecayRate
  have hOmega : 0 < jacobiOperatorEigenvalue Psi k :=
    (variational_jacobi_operator_derivation Psi k 0 0).2.1
  have h_diag : 0 < (2 * gamma) / jacobiOperatorEigenvalue Psi k := by positivity
  have h_sum_pos : 0 < Finset.sum (Finset.range (N + 1)) (fun j => modalCouplingKernel k j) := by
    apply Finset.sum_pos
    case h =>
      intro j _
      exact modal_coupling_kernel_pos k j
    case hs =>
      exact Finset.nonempty_range_add_one
  have h_coup : 0 < kappa * Finset.sum (Finset.range (N + 1)) (fun j => modalCouplingKernel k j) :=
    mul_pos hkappa h_sum_pos
  linarith

noncomputable def coupledModalAttenuationFactor
    (Psi : PrimitiveSpinorWaveField) (gamma kappa dt : Real) (N k : Nat) : Real :=
  1 / Real.sqrt (1 + dt * coupledEffectiveDecayRate Psi gamma kappa N k)

theorem coupled_modal_attenuation_strictly_contractive
    (Psi : PrimitiveSpinorWaveField) (gamma kappa dt : Real) (N k : Nat)
    (hgamma : 0 < gamma) (hkappa : 0 < kappa) (hdt : 0 < dt) :
    0 < coupledModalAttenuationFactor Psi gamma kappa dt N k /\
    coupledModalAttenuationFactor Psi gamma kappa dt N k < 1 /\
    0 < 1 - (coupledModalAttenuationFactor Psi gamma kappa dt N k) ^ 2 := by
  have hGamma := coupled_effective_decay_rate_pos Psi gamma kappa N k hgamma hkappa
  have h_den_gt1 : 1 < 1 + dt * coupledEffectiveDecayRate Psi gamma kappa N k := by
    have : 0 < dt * coupledEffectiveDecayRate Psi gamma kappa N k := mul_pos hdt hGamma
    linarith
  have h_sqrt_gt1 : 1 < Real.sqrt (1 + dt * coupledEffectiveDecayRate Psi gamma kappa N k) :=
    Real.lt_sqrt_of_sq_lt (by linarith)
  have h_pos : 0 < coupledModalAttenuationFactor Psi gamma kappa dt N k := by
    unfold coupledModalAttenuationFactor
    positivity
  have h_lt1 : coupledModalAttenuationFactor Psi gamma kappa dt N k < 1 := by
    unfold coupledModalAttenuationFactor
    rw [div_lt_one (by linarith)]
    exact h_sqrt_gt1
  refine And.intro h_pos (And.intro h_lt1 ?h_diss)
  case h_diss =>
    nlinarith

noncomputable def coupledSpectrumTraj
    (Psi : PrimitiveSpinorWaveField) (gamma kappa dt E0 : Real) (N n k : Nat) : Real :=
  (coupledModalAttenuationFactor Psi gamma kappa dt N k) ^ (2 * n) *
    multimodalInitialSpectrum N E0 k

noncomputable def coupledEnergyTraj
    (Psi : PrimitiveSpinorWaveField) (gamma kappa dt E0 : Real) (N n : Nat) : Real :=
  Finset.sum (Finset.range (N + 1)) (fun k => coupledSpectrumTraj Psi gamma kappa dt E0 N n k)

noncomputable def coupledDissipationTraj
    (Psi : PrimitiveSpinorWaveField) (gamma kappa dt E0 : Real) (N n : Nat) : Real :=
  Finset.sum (Finset.range (N + 1)) (fun k =>
    (1 - (coupledModalAttenuationFactor Psi gamma kappa dt N k) ^ 2) *
      coupledSpectrumTraj Psi gamma kappa dt E0 N n k)

noncomputable def coupledModalDissipativeSignature
    (Psi : PrimitiveSpinorWaveField) (gamma kappa dt E0 : Real) (N : Nat)
    (hgamma : 0 < gamma) (hkappa : 0 < kappa) (hdt : 0 < dt) (hE0 : 0 < E0) :
    AdmissibleDissipativeSignature where
  E_traj := coupledEnergyTraj Psi gamma kappa dt E0 N
  D_traj := coupledDissipationTraj Psi gamma kappa dt E0 N
  S_traj := coupledSpectrumTraj Psi gamma kappa dt E0 N
  E_nonneg n := by
    unfold coupledEnergyTraj coupledSpectrumTraj multimodalInitialSpectrum
    apply Finset.sum_nonneg
    intro k _
    have hphi :=
      (coupled_modal_attenuation_strictly_contractive Psi gamma kappa dt N k hgamma hkappa hdt).1
    by_cases hk : k <= N
    case pos =>
      simp only [hk, ite_true]
      positivity
    case neg =>
      simp [hk]
  D_nonneg n := by
    unfold coupledDissipationTraj coupledSpectrumTraj multimodalInitialSpectrum
    apply Finset.sum_nonneg
    intro k _
    have hphi :=
      coupled_modal_attenuation_strictly_contractive Psi gamma kappa dt N k hgamma hkappa hdt
    have h1 : 0 < 1 - (coupledModalAttenuationFactor Psi gamma kappa dt N k) ^ 2 := hphi.2.2
    have h2 : 0 < (coupledModalAttenuationFactor Psi gamma kappa dt N k) ^ (2 * n) :=
      pow_pos hphi.1 _
    by_cases hk : k <= N
    case pos =>
      simp only [hk, ite_true]
      positivity
    case neg =>
      simp [hk]
  S_nonneg n k := by
    unfold coupledSpectrumTraj multimodalInitialSpectrum
    have hphi :=
      (coupled_modal_attenuation_strictly_contractive Psi gamma kappa dt N k hgamma hkappa hdt).1
    by_cases hk : k <= N
    case pos =>
      simp only [hk, ite_true]
      positivity
    case neg =>
      simp [hk]
  spec_summable n := by
    apply summable_of_ne_finset_zero (s := Finset.range (N + 1))
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    have hnot : Not (k <= N) := Nat.not_le_of_gt hk
    simp [coupledSpectrumTraj, multimodalInitialSpectrum, hnot]
  energy_is_spectrum_sum n := by
    unfold coupledEnergyTraj
    rw [tsum_eq_sum]
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    have hnot : Not (k <= N) := Nat.not_le_of_gt hk
    simp [coupledSpectrumTraj, multimodalInitialSpectrum, hnot]
  balance_step n := by
    dsimp only [coupledEnergyTraj, coupledDissipationTraj]
    refine le_of_eq (Eq.trans
      (Finset.sum_add_distrib (s := Finset.range (N + 1))
        (f := fun k => coupledSpectrumTraj Psi gamma kappa dt E0 N (n + 1) k)
        (g := fun k => (1 - (coupledModalAttenuationFactor Psi gamma kappa dt N k) ^ 2) *
          coupledSpectrumTraj Psi gamma kappa dt E0 N n k)).symm
      (Finset.sum_congr (g := fun k => coupledSpectrumTraj Psi gamma kappa dt E0 N n k) rfl
        (fun k _ => ?_)))
    unfold coupledSpectrumTraj
    have h_pow : (coupledModalAttenuationFactor Psi gamma kappa dt N k) ^ (2 * (n + 1)) =
        (coupledModalAttenuationFactor Psi gamma kappa dt N k) ^ 2 *
        (coupledModalAttenuationFactor Psi gamma kappa dt N k) ^ (2 * n) := by
      rw [show 2 * (n + 1) = 2 + 2 * n by ring, pow_add]
    rw [h_pow]
    ring

theorem coupled_modal_field_generates_full_dynamics
    (Psi : PrimitiveSpinorWaveField) (gamma kappa dt : Real) (N : Nat)
    (hgamma : 0 < gamma) (hkappa : 0 < kappa) (hdt : 0 < dt) :
    let E0 := Psi.toUnifiedCore.fundamentalEnergyScale
    let sig := coupledModalDissipativeSignature Psi gamma kappa dt E0 N hgamma hkappa hdt
      Psi.toUnifiedCore.fundamentalEnergyScale_pos
    Not (IsSpectrallyClosed (coupledModalGenerator Psi gamma kappa N)) /\
    (forall n : Nat, 0 < sig.D_traj n /\ sig.E_traj (n + 1) + sig.D_traj n = sig.E_traj n) := by
  dsimp only
  set E0 := Psi.toUnifiedCore.fundamentalEnergyScale
  have hE0 : 0 < E0 := Psi.toUnifiedCore.fundamentalEnergyScale_pos
  set sig := coupledModalDissipativeSignature Psi gamma kappa dt E0 N hgamma hkappa hdt hE0
  refine And.intro
    (coupled_modal_generator_breaks_spectral_closure Psi gamma kappa hgamma hkappa N).2 ?h_dyn
  case h_dyn =>
    intro n
    refine And.intro ?h_pos ?h_bal
    case h_pos =>
      dsimp only [sig, coupledModalDissipativeSignature, coupledDissipationTraj,
        coupledSpectrumTraj, multimodalInitialSpectrum]
      apply Finset.sum_pos
      case h =>
        intro k hk
        rw [Finset.mem_range] at hk
        have hle : k <= N := Nat.lt_succ_iff.mp hk
        simp only [hle, ite_true]
        have hphi :=
          coupled_modal_attenuation_strictly_contractive Psi gamma kappa dt N k hgamma hkappa hdt
        have h1 : 0 < 1 - (coupledModalAttenuationFactor Psi gamma kappa dt N k) ^ 2 := hphi.2.2
        have h2 : 0 < (coupledModalAttenuationFactor Psi gamma kappa dt N k) ^ (2 * n) :=
          pow_pos hphi.1 _
        positivity
      case hs =>
        exact Finset.nonempty_range_add_one
    case h_bal =>
      dsimp only [sig, coupledModalDissipativeSignature, coupledEnergyTraj, coupledDissipationTraj]
      refine Eq.trans
        (Finset.sum_add_distrib (s := Finset.range (N + 1))
          (f := fun k => coupledSpectrumTraj Psi gamma kappa dt E0 N (n + 1) k)
          (g := fun k => (1 - (coupledModalAttenuationFactor Psi gamma kappa dt N k) ^ 2) *
            coupledSpectrumTraj Psi gamma kappa dt E0 N n k)).symm
        (Finset.sum_congr (g := fun k => coupledSpectrumTraj Psi gamma kappa dt E0 N n k) rfl
          (fun k _ => ?_))
      unfold coupledSpectrumTraj
      have h_pow : (coupledModalAttenuationFactor Psi gamma kappa dt N k) ^ (2 * (n + 1)) =
          (coupledModalAttenuationFactor Psi gamma kappa dt N k) ^ 2 *
          (coupledModalAttenuationFactor Psi gamma kappa dt N k) ^ (2 * n) := by
        rw [show 2 * (n + 1) = 2 + 2 * n by ring, pow_add]
      rw [h_pow]
      ring

#print axioms coupled_modal_generator_breaks_spectral_closure
#print axioms coupled_modal_field_generates_full_dynamics

-- ============================================================================
-- 3. TRAJECTOIRE GENERALE D'AMPLITUDES
-- ============================================================================

abbrev ModalState (N : Nat) := Fin (N + 1) -> Real

noncomputable def modalEnergy {N : Nat} (u : ModalState N) (k : Fin (N + 1)) : Real :=
  (u k) ^ 2

noncomputable def totalEnergy {N : Nat} (u : ModalState N) : Real :=
  ∑ k : Fin (N + 1), modalEnergy u k

noncomputable def modalDissipation {N : Nat}
    (phi : ModalState N -> Fin (N + 1) -> Real) (u : ModalState N) (k : Fin (N + 1)) : Real :=
  (1 - (phi u k) ^ 2) * modalEnergy u k

noncomputable def totalDissipation {N : Nat}
    (phi : ModalState N -> Fin (N + 1) -> Real) (u : ModalState N) : Real :=
  ∑ k : Fin (N + 1), modalDissipation phi u k

noncomputable def stepAmplitudes {N : Nat}
    (phi : ModalState N -> Fin (N + 1) -> Real) (u : ModalState N) : ModalState N :=
  fun k => phi u k * u k

noncomputable def amplitudeTraj {N : Nat}
    (phi : ModalState N -> Fin (N + 1) -> Real) (u0 : ModalState N) : Nat -> ModalState N
  | 0 => u0
  | n + 1 => stepAmplitudes phi (amplitudeTraj phi u0 n)

/-- Bilan énergétique exact au pas `n` pour l'évolution directe des amplitudes. -/
theorem coupled_energy_balance_step {N : Nat}
    (phi : ModalState N → Fin (N + 1) → Real)
    (u0 : ModalState N) (n : Nat) :
    totalEnergy (amplitudeTraj phi u0 (n + 1)) +
      totalDissipation phi (amplitudeTraj phi u0 n) =
    totalEnergy (amplitudeTraj phi u0 n) := by
  simp only [totalEnergy, totalDissipation,
    modalDissipation, modalEnergy]
  change
    (∑ k : Fin (N + 1),
      (phi (amplitudeTraj phi u0 n) k *
        amplitudeTraj phi u0 n k) ^ 2) +
    (∑ k : Fin (N + 1),
      (1 - (phi (amplitudeTraj phi u0 n) k) ^ 2) *
        (amplitudeTraj phi u0 n k) ^ 2) =
    ∑ k : Fin (N + 1),
      (amplitudeTraj phi u0 n k) ^ 2
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem total_dissipation_pos_of_mode {N : Nat}
    (phi : ModalState N -> Fin (N + 1) -> Real) (u : ModalState N)
    (h_le : ∀ k : Fin (N + 1), (phi u k) ^ 2 ≤ 1)
    (k0 : Fin (N + 1)) (hu : u k0 ≠ 0) (hphi : (phi u k0) ^ 2 < 1) :
    0 < totalDissipation phi u := by
  unfold totalDissipation modalDissipation modalEnergy
  refine Finset.sum_pos' (fun k _ => ?_) ⟨k0, Finset.mem_univ k0, ?_⟩
  · have h1 : 0 ≤ 1 - (phi u k) ^ 2 := sub_nonneg.mpr (h_le k)
    have h2 : 0 ≤ (u k) ^ 2 := sq_nonneg (u k)
    exact mul_nonneg h1 h2
  · have h1 : 0 < 1 - (phi u k0) ^ 2 := sub_pos.mpr hphi
    have h2 : 0 < (u k0) ^ 2 := sq_pos_of_ne_zero hu
    exact mul_pos h1 h2

-- ============================================================================
-- 4. RACCORDEMENT DIRECT AU TAUX NON LINEAIRE
-- ============================================================================

noncomputable def stateDependentPhi
    (Psi : PrimitiveSpinorWaveField)
    (gamma kappa dt : Real) (N : Nat)
    (u : ModalState N) (k : Fin (N + 1)) : Real :=
  1 / Real.sqrt (1 + dt * coupledModalRate Psi gamma kappa N u k)

theorem state_dependent_phi_contractive
    (Psi : PrimitiveSpinorWaveField)
    (gamma kappa dt : Real) (N : Nat)
    (hgamma : 0 < gamma)
    (hkappa : 0 < kappa)
    (hdt : 0 < dt)
    (u : ModalState N) (k : Fin (N + 1)) :
    0 < stateDependentPhi Psi gamma kappa dt N u k ∧
    stateDependentPhi Psi gamma kappa dt N u k < 1 ∧
    (stateDependentPhi Psi gamma kappa dt N u k) ^ 2 < 1 := by
  have hGamma :
      0 < coupledModalRate Psi gamma kappa N u k :=
    coupled_modal_rate_pos Psi gamma kappa N hgamma hkappa u k
  have hden :
      1 < 1 + dt * coupledModalRate Psi gamma kappa N u k := by
    have hp :
        0 < dt * coupledModalRate Psi gamma kappa N u k :=
      mul_pos hdt hGamma
    linarith
  have hsqrt :
      1 < Real.sqrt (1 + dt * coupledModalRate Psi gamma kappa N u k) :=
    Real.lt_sqrt_of_sq_lt (by nlinarith)
  have hpos :
      0 < stateDependentPhi Psi gamma kappa dt N u k := by
    unfold stateDependentPhi
    positivity
  have hlt :
      stateDependentPhi Psi gamma kappa dt N u k < 1 := by
    unfold stateDependentPhi
    rw [div_lt_one (by linarith)]
    exact hsqrt
  refine ⟨hpos, hlt, ?_⟩
  nlinarith

theorem state_dependent_mode_nonzero
    (Psi : PrimitiveSpinorWaveField)
    (gamma kappa dt : Real) (N : Nat)
    (hgamma : 0 < gamma)
    (hkappa : 0 < kappa)
    (hdt : 0 < dt)
    (u0 : ModalState N)
    (k0 : Fin (N + 1))
    (hu0 : u0 k0 ≠ 0) :
    ∀ n : Nat,
      amplitudeTraj
        (stateDependentPhi Psi gamma kappa dt N)
        u0 n k0 ≠ 0 := by
  intro n
  induction n with
  | zero =>
      simpa [amplitudeTraj] using hu0
  | succ n ih =>
      change
        stateDependentPhi Psi gamma kappa dt N
          (amplitudeTraj
            (stateDependentPhi Psi gamma kappa dt N)
            u0 n) k0 *
        amplitudeTraj
          (stateDependentPhi Psi gamma kappa dt N)
          u0 n k0 ≠ 0
      apply mul_ne_zero
      · exact ne_of_gt
          (state_dependent_phi_contractive
            Psi gamma kappa dt N
            hgamma hkappa hdt
            (amplitudeTraj
              (stateDependentPhi Psi gamma kappa dt N)
              u0 n) k0).1
      · exact ih

theorem state_dependent_coupled_full_dissipation
    (Psi : PrimitiveSpinorWaveField)
    (gamma kappa dt : Real) (N : Nat)
    (hgamma : 0 < gamma)
    (hkappa : 0 < kappa)
    (hdt : 0 < dt)
    (u0 : ModalState N)
    (k0 : Fin (N + 1))
    (hu0 : u0 k0 ≠ 0) :
    ∀ n : Nat,
      0 <
        totalDissipation
          (stateDependentPhi Psi gamma kappa dt N)
          (amplitudeTraj
            (stateDependentPhi Psi gamma kappa dt N)
            u0 n) ∧
      totalEnergy
          (amplitudeTraj
            (stateDependentPhi Psi gamma kappa dt N)
            u0 (n + 1)) +
        totalDissipation
          (stateDependentPhi Psi gamma kappa dt N)
          (amplitudeTraj
            (stateDependentPhi Psi gamma kappa dt N)
            u0 n) =
      totalEnergy
        (amplitudeTraj
          (stateDependentPhi Psi gamma kappa dt N)
          u0 n) := by
  intro n
  let phi := stateDependentPhi Psi gamma kappa dt N
  let u := amplitudeTraj phi u0 n
  have hcontract : ∀ k : Fin (N + 1),
      (phi u k) ^ 2 ≤ 1 := by
    intro k
    exact le_of_lt
      (state_dependent_phi_contractive
        Psi gamma kappa dt N
        hgamma hkappa hdt u k).2.2
  have hmode : u k0 ≠ 0 :=
    state_dependent_mode_nonzero
      Psi gamma kappa dt N
      hgamma hkappa hdt u0 k0 hu0 n
  have hphi :
      (phi u k0) ^ 2 < 1 :=
    (state_dependent_phi_contractive
      Psi gamma kappa dt N
      hgamma hkappa hdt u k0).2.2
  have hD :
      0 < totalDissipation phi u :=
    total_dissipation_pos_of_mode
      phi u hcontract k0 hmode hphi
  have hE := coupled_energy_balance_step phi u0 n
  exact ⟨hD, hE⟩

#print axioms state_dependent_phi_contractive
#print axioms state_dependent_mode_nonzero
#print axioms state_dependent_coupled_full_dissipation

-- ============================================================================
-- 5. CONVERGENCE ASYMPTOTIQUE : MINORATION DU TAUX COUPLE
-- ============================================================================

theorem coupled_modal_rate_ge_diagonal
    (Psi : PrimitiveSpinorWaveField)
    (gamma kappa : Real) (N : Nat)
    (hkappa : 0 < kappa)
    (u : ModalState N)
    (k : Fin (N + 1)) :
    jacobiSpectralDecayRate Psi gamma k.1 ≤
      coupledModalRate Psi gamma kappa N u k := by
  unfold coupledModalRate
  have hsum :
      0 ≤ Finset.sum Finset.univ
        (fun j : Fin (N + 1) =>
          modalCouplingKernel k.1 j.1 * (u j) ^ 2) := by
    apply Finset.sum_nonneg
    intro j hj
    have hW := modal_coupling_kernel_pos k.1 j.1
    positivity
  have hcoup :
      0 ≤ kappa * Finset.sum Finset.univ
        (fun j : Fin (N + 1) =>
          modalCouplingKernel k.1 j.1 * (u j) ^ 2) :=
    mul_nonneg hkappa.le hsum
  linarith

theorem state_dependent_energy_strictly_decreasing
    (Psi : PrimitiveSpinorWaveField)
    (gamma kappa dt : Real) (N : Nat)
    (hgamma : 0 < gamma)
    (hkappa : 0 < kappa)
    (hdt : 0 < dt)
    (u0 : ModalState N)
    (k0 : Fin (N + 1))
    (hu0 : u0 k0 ≠ 0) :
    ∀ n : Nat,
      totalEnergy
        (amplitudeTraj
          (stateDependentPhi Psi gamma kappa dt N)
          u0 (n + 1)) <
      totalEnergy
        (amplitudeTraj
          (stateDependentPhi Psi gamma kappa dt N)
          u0 n) := by
  intro n
  have h :=
    state_dependent_coupled_full_dissipation
      Psi gamma kappa dt N
      hgamma hkappa hdt
      u0 k0 hu0 n
  rcases h with ⟨hD, hE⟩
  linarith

#print axioms coupled_modal_rate_ge_diagonal
#print axioms state_dependent_energy_strictly_decreasing

theorem state_dependent_energy_tendsto_zero
    (Psi : PrimitiveSpinorWaveField)
    (gamma kappa dt : Real) (N : Nat)
    (hgamma : 0 < gamma)
    (hkappa : 0 < kappa)
    (hdt : 0 < dt)
    (u0 : ModalState N) :
    Filter.Tendsto
      (fun n : Nat =>
        totalEnergy
          (amplitudeTraj
            (stateDependentPhi Psi gamma kappa dt N)
            u0 n))
      Filter.atTop
      (nhds 0) := by
  let phi := stateDependentPhi Psi gamma kappa dt N
  let q : Fin (N + 1) → Real :=
    fun k => modalAttenuationFactor Psi gamma dt k.1
  obtain ⟨kmax, hmax⟩ := Finite.exists_max q
  let rho : Real := (q kmax) ^ 2
  have hqmax :=
    modal_attenuation_strictly_contractive
      Psi gamma dt hgamma hdt kmax.1
  have hrho_nonneg : 0 ≤ rho := by
    dsimp [rho]
    positivity
  have hrho_lt_one : rho < 1 := by
    dsimp [rho, q]
    linarith [hqmax.2.2]
  have hphi_le :
      ∀ (u : ModalState N) (k : Fin (N + 1)),
        phi u k ≤ q k := by
    intro u k
    have hrate :
        jacobiSpectralDecayRate Psi gamma k.1 ≤
          coupledModalRate Psi gamma kappa N u k :=
      coupled_modal_rate_ge_diagonal
        Psi gamma kappa N hkappa u k
    have hbase :
        0 < 1 + dt * jacobiSpectralDecayRate Psi gamma k.1 := by
      have hOmega :
          0 < jacobiOperatorEigenvalue Psi k.1 :=
        (variational_jacobi_operator_derivation
          Psi k.1 0 0).2.1
      unfold jacobiSpectralDecayRate
      positivity
    have hcomp :
        1 + dt * jacobiSpectralDecayRate Psi gamma k.1 ≤
          1 + dt * coupledModalRate Psi gamma kappa N u k := by
      have hm :=
        mul_le_mul_of_nonneg_left hrate hdt.le
      linarith
    change
      1 / Real.sqrt
        (1 + dt * coupledModalRate Psi gamma kappa N u k) ≤
      1 / Real.sqrt
        (1 + dt * jacobiSpectralDecayRate Psi gamma k.1)
    exact one_div_le_one_div_of_le
      (Real.sqrt_pos.2 hbase)
      (Real.sqrt_le_sqrt hcomp)
  have hfactor :
      ∀ (u : ModalState N) (k : Fin (N + 1)),
        (phi u k) ^ 2 ≤ rho := by
    intro u k
    have hp :
        0 < phi u k :=
      (state_dependent_phi_contractive
        Psi gamma kappa dt N
        hgamma hkappa hdt u k).1
    have hq :
        0 < q kmax := by
      exact hqmax.1
    have hle :
        phi u k ≤ q kmax :=
      le_trans (hphi_le u k) (hmax k)
    have hprod :
        0 ≤ (q kmax - phi u k) *
          (q kmax + phi u k) :=
      mul_nonneg
        (sub_nonneg.mpr hle)
        (add_nonneg hq.le hp.le)
    dsimp [rho]
    nlinarith
  have hstep :
      ∀ u : ModalState N,
        totalEnergy (stepAmplitudes phi u) ≤
          rho * totalEnergy u := by
    intro u
    change
      (∑ k : Fin (N + 1),
        (phi u k * u k) ^ 2) ≤
      rho * (∑ k : Fin (N + 1), (u k) ^ 2)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    calc
      (phi u k * u k) ^ 2 =
          (phi u k) ^ 2 * (u k) ^ 2 := by ring
      _ ≤ rho * (u k) ^ 2 :=
        mul_le_mul_of_nonneg_right
          (hfactor u k) (sq_nonneg (u k))
  have henergy_bound :
      ∀ n : Nat,
        totalEnergy (amplitudeTraj phi u0 n) ≤
          rho ^ n * totalEnergy u0 := by
    intro n
    induction n with
    | zero =>
        simp [amplitudeTraj]
    | succ n ih =>
        calc
          totalEnergy (amplitudeTraj phi u0 (n + 1)) =
              totalEnergy
                (stepAmplitudes phi (amplitudeTraj phi u0 n)) := rfl
          _ ≤ rho * totalEnergy (amplitudeTraj phi u0 n) :=
            hstep (amplitudeTraj phi u0 n)
          _ ≤ rho * (rho ^ n * totalEnergy u0) :=
            mul_le_mul_of_nonneg_left ih hrho_nonneg
          _ = rho ^ (n + 1) * totalEnergy u0 := by
            rw [pow_succ]
            ring
  have henergy_nonneg :
      ∀ n : Nat,
        0 ≤ totalEnergy (amplitudeTraj phi u0 n) := by
    intro n
    unfold totalEnergy
    apply Finset.sum_nonneg
    intro k hk
    unfold modalEnergy
    positivity
  have hgeom :
      Filter.Tendsto
        (fun n : Nat => rho ^ n * totalEnergy u0)
        Filter.atTop (nhds 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        hrho_nonneg hrho_lt_one).mul_const
          (totalEnergy u0)
  change
    Filter.Tendsto
      (fun n : Nat =>
        totalEnergy (amplitudeTraj phi u0 n))
      Filter.atTop (nhds 0)
  exact squeeze_zero
    henergy_nonneg
    henergy_bound
    hgeom

#print axioms state_dependent_energy_tendsto_zero

-- ============================================================================
-- 6. TAUX DE CONVERGENCE GEOMETRIQUE DE L'ENERGIE
-- ============================================================================

theorem state_dependent_energy_geometric_rate
    (Psi : PrimitiveSpinorWaveField)
    (gamma kappa dt : Real) (N : Nat)
    (hgamma : 0 < gamma)
    (hkappa : 0 < kappa)
    (hdt : 0 < dt)
    (u0 : ModalState N) :
    ∃ rho : Real,
      0 < rho ∧
      rho < 1 ∧
      ∀ n : Nat,
        totalEnergy
          (amplitudeTraj
            (stateDependentPhi Psi gamma kappa dt N)
            u0 n) ≤
        rho ^ n * totalEnergy u0 := by
  let phi := stateDependentPhi Psi gamma kappa dt N
  let q : Fin (N + 1) → Real :=
    fun k => modalAttenuationFactor Psi gamma dt k.1
  obtain ⟨kmax, hmax⟩ := Finite.exists_max q
  let rho : Real := (q kmax) ^ 2
  have hqmax :=
    modal_attenuation_strictly_contractive
      Psi gamma dt hgamma hdt kmax.1
  have hrho_pos : 0 < rho := by
    change 0 < (q kmax) ^ 2
    exact pow_pos hqmax.1 2
  have hphi_le :
      ∀ (u : ModalState N) (k : Fin (N + 1)),
        phi u k ≤ q k := by
    intro u k
    have hrate :
        jacobiSpectralDecayRate Psi gamma k.1 ≤
          coupledModalRate Psi gamma kappa N u k :=
      coupled_modal_rate_ge_diagonal
        Psi gamma kappa N hkappa u k
    have hbase :
        0 < 1 + dt * jacobiSpectralDecayRate Psi gamma k.1 := by
      have hOmega :
          0 < jacobiOperatorEigenvalue Psi k.1 :=
        (variational_jacobi_operator_derivation
          Psi k.1 0 0).2.1
      unfold jacobiSpectralDecayRate
      positivity
    have hcomp :
        1 + dt * jacobiSpectralDecayRate Psi gamma k.1 ≤
          1 + dt * coupledModalRate Psi gamma kappa N u k := by
      have hm :=
        mul_le_mul_of_nonneg_left hrate hdt.le
      linarith
    change
      1 / Real.sqrt
        (1 + dt * coupledModalRate Psi gamma kappa N u k) ≤
      1 / Real.sqrt
        (1 + dt * jacobiSpectralDecayRate Psi gamma k.1)
    exact one_div_le_one_div_of_le
      (Real.sqrt_pos.2 hbase)
      (Real.sqrt_le_sqrt hcomp)
  have hfactor :
      ∀ (u : ModalState N) (k : Fin (N + 1)),
        (phi u k) ^ 2 ≤ rho := by
    intro u k
    have hp :
        0 < phi u k :=
      (state_dependent_phi_contractive
        Psi gamma kappa dt N
        hgamma hkappa hdt u k).1
    have hq :
        0 < q kmax := hqmax.1
    have hle :
        phi u k ≤ q kmax :=
      le_trans (hphi_le u k) (hmax k)
    have hprod :
        0 ≤ (q kmax - phi u k) *
          (q kmax + phi u k) :=
      mul_nonneg
        (sub_nonneg.mpr hle)
        (add_nonneg hq.le hp.le)
    dsimp [rho]
    nlinarith
  have hstep :
      ∀ u : ModalState N,
        totalEnergy (stepAmplitudes phi u) ≤
          rho * totalEnergy u := by
    intro u
    change
      (∑ k : Fin (N + 1),
        (phi u k * u k) ^ 2) ≤
      rho * (∑ k : Fin (N + 1), (u k) ^ 2)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    calc
      (phi u k * u k) ^ 2 =
          (phi u k) ^ 2 * (u k) ^ 2 := by ring
      _ ≤ rho * (u k) ^ 2 :=
        mul_le_mul_of_nonneg_right
          (hfactor u k) (sq_nonneg (u k))
  have hRhoStrict : rho < 1 := by
    change (q kmax) ^ 2 < 1
    exact lt_of_sub_pos hqmax.2.2
  refine ⟨rho, hrho_pos, hRhoStrict, ?_⟩
  intro n
  induction n with
  | zero =>
      simp [amplitudeTraj]
  | succ n ih =>
      calc
        totalEnergy (amplitudeTraj phi u0 (n + 1)) =
            totalEnergy
              (stepAmplitudes phi
                (amplitudeTraj phi u0 n)) := rfl
        _ ≤ rho * totalEnergy
              (amplitudeTraj phi u0 n) :=
          hstep (amplitudeTraj phi u0 n)
        _ ≤ rho * (rho ^ n * totalEnergy u0) :=
          mul_le_mul_of_nonneg_left ih hrho_pos.le
        _ = rho ^ (n + 1) * totalEnergy u0 := by
          rw [pow_succ]
          ring

#print axioms state_dependent_energy_geometric_rate

-- ============================================================================
-- 7. LIMITE UV : DEGENERESCENCE DES TAUX DE RELAXATION
-- ============================================================================

noncomputable def highModeState
    (N : Nat) (a : Real) : ModalState N :=
  fun k => if k = Fin.last N then a else 0

theorem high_mode_coupled_rate_eq
    (Psi : PrimitiveSpinorWaveField)
    (gamma kappa a : Real) (N : Nat) :
    coupledModalRate Psi gamma kappa N
      (highModeState N a) (Fin.last N) =
    jacobiSpectralDecayRate Psi gamma N +
      kappa * modalCouplingKernel N N * a ^ 2 := by
  unfold coupledModalRate
  have hsum :
      (∑ j : Fin (N + 1),
        modalCouplingKernel (Fin.last N).1 j.1 *
          (highModeState N a j) ^ 2) =
      modalCouplingKernel N N * a ^ 2 := by
    rw [Finset.sum_eq_single (Fin.last N)]
    · simp [highModeState]
    · intro j hj hne
      simp [highModeState, hne]
    · simp
  rw [hsum]
  simp
  ring

theorem jacobi_eigenvalue_tendsto_atTop
    (Psi : PrimitiveSpinorWaveField) :
    Filter.Tendsto
      (fun N : Nat => jacobiOperatorEigenvalue Psi N)
      Filter.atTop Filter.atTop := by
  have hAlpha : 0 < Psi.stiffness_α :=
    Psi.stiffness_pos
  have hLower :
      ∀ N : Nat,
        Psi.stiffness_α * (N : Real) ≤
          jacobiOperatorEigenvalue Psi N := by
    intro N
    have hn :
        (N : Real) ≤ 1 + (N : Real) ^ 2 := by
      cases N with
      | zero =>
          norm_num
      | succ m =>
          have hm :
              (1 : Real) ≤ ((m + 1 : Nat) : Real) := by
            exact_mod_cast
              Nat.succ_le_succ (Nat.zero_le m)
          have hp :
              0 ≤
                (((m + 1 : Nat) : Real) - 1) *
                ((m + 1 : Nat) : Real) :=
            mul_nonneg
              (sub_nonneg.mpr hm)
              (by positivity)
          nlinarith
    have hMul :
        Psi.stiffness_α * (N : Real) ≤
          Psi.stiffness_α *
            (1 + (N : Real) ^ 2) :=
      mul_le_mul_of_nonneg_left hn hAlpha.le
    unfold jacobiOperatorEigenvalue spatialModeEigenvalue
    have hQuart :
        0 ≤
          Psi.dispersion_β * Psi.uv_scale_ε *
            (1 + (N : Real) ^ 2) ^ 2 := by
      have hBeta := Psi.dispersion_pos
      have hEpsilon := Psi.uv_scale_pos
      positivity
    linarith
  have hNat :
      Filter.Tendsto
        (fun N : Nat => (N : Real))
        Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hBase :
      Filter.Tendsto
        (fun N : Nat =>
          Psi.stiffness_α * (N : Real))
        Filter.atTop Filter.atTop :=
    Filter.Tendsto.pos_mul_atTop
      hAlpha tendsto_const_nhds hNat
  exact Filter.tendsto_atTop_mono hLower hBase

theorem jacobi_diagonal_rate_tendsto_zero
    (Psi : PrimitiveSpinorWaveField)
    (gamma : Real) :
    Filter.Tendsto
      (fun N : Nat => jacobiSpectralDecayRate Psi gamma N)
      Filter.atTop (nhds 0) := by
  have hOmega :=
    jacobi_eigenvalue_tendsto_atTop Psi
  have hInv :
      Filter.Tendsto
        (fun N : Nat =>
          (jacobiOperatorEigenvalue Psi N)⁻¹)
        Filter.atTop (nhds 0) :=
    hOmega.inv_tendsto_atTop
  have hConst :
      Filter.Tendsto
        (fun _ : Nat => (2 * gamma : Real))
        Filter.atTop (nhds (2 * gamma)) :=
    tendsto_const_nhds
  have hMul :
      Filter.Tendsto
        (fun N : Nat =>
          (2 * gamma) *
            (jacobiOperatorEigenvalue Psi N)⁻¹)
        Filter.atTop (nhds 0) := by
    simpa using hConst.mul hInv
  simpa [jacobiSpectralDecayRate, div_eq_mul_inv]
    using hMul

theorem modal_coupling_kernel_diagonal_tendsto_zero :
    Filter.Tendsto
      (fun N : Nat => modalCouplingKernel N N)
      Filter.atTop (nhds 0) := by
  have hEq :
      (fun N : Nat => modalCouplingKernel N N) =
      (fun N : Nat =>
        (1 / 2 : Real) * (1 / ((N : Real) + 1))) := by
    funext N
    unfold modalCouplingKernel
    have hN : 0 < (N : Real) + 1 := by
      positivity
    field_simp
    ring
  rw [hEq]
  have hLimit :
      Filter.Tendsto
        (fun N : Nat => (1 / ((N : Real) + 1)))
        Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hConst :
      Filter.Tendsto
        (fun _ : Nat => (1 / 2 : Real))
        Filter.atTop (nhds (1 / 2 : Real)) :=
    tendsto_const_nhds
  simpa using hConst.mul hLimit

theorem high_mode_coupled_rate_tendsto_zero
    (Psi : PrimitiveSpinorWaveField)
    (gamma kappa a : Real) :
    Filter.Tendsto
      (fun N : Nat =>
        coupledModalRate Psi gamma kappa N
          (highModeState N a) (Fin.last N))
      Filter.atTop (nhds 0) := by
  have hDiag :=
    jacobi_diagonal_rate_tendsto_zero Psi gamma
  have hKernel :=
    modal_coupling_kernel_diagonal_tendsto_zero
  have hConstK :
      Filter.Tendsto
        (fun _ : Nat => kappa)
        Filter.atTop (nhds kappa) :=
    tendsto_const_nhds
  have hConstA :
      Filter.Tendsto
        (fun _ : Nat => a ^ 2)
        Filter.atTop (nhds (a ^ 2)) :=
    tendsto_const_nhds
  have hCoupling :
      Filter.Tendsto
        (fun N : Nat =>
          kappa * modalCouplingKernel N N * a ^ 2)
        Filter.atTop (nhds 0) := by
    simpa using
      (hConstK.mul hKernel).mul hConstA
  have hSum :
      Filter.Tendsto
        (fun N : Nat =>
          jacobiSpectralDecayRate Psi gamma N +
            kappa * modalCouplingKernel N N * a ^ 2)
        Filter.atTop (nhds 0) := by
    simpa using hDiag.add hCoupling
  have hEq :
      (fun N : Nat =>
        coupledModalRate Psi gamma kappa N
          (highModeState N a) (Fin.last N)) =
      (fun N : Nat =>
        jacobiSpectralDecayRate Psi gamma N +
          kappa * modalCouplingKernel N N * a ^ 2) := by
    funext N
    exact high_mode_coupled_rate_eq
      Psi gamma kappa a N
  rw [hEq]
  exact hSum

noncomputable def highModeOneStepFactor
    (Psi : PrimitiveSpinorWaveField)
    (gamma kappa dt a : Real) (N : Nat) : Real :=
  1 /
    (1 + dt *
      coupledModalRate Psi gamma kappa N
        (highModeState N a) (Fin.last N))

theorem high_mode_one_step_factor_tendsto_one
    (Psi : PrimitiveSpinorWaveField)
    (gamma kappa dt a : Real) :
    Filter.Tendsto
      (fun N : Nat =>
        highModeOneStepFactor Psi gamma kappa dt a N)
      Filter.atTop (nhds 1) := by
  have hRate :=
    high_mode_coupled_rate_tendsto_zero
      Psi gamma kappa a
  have hConstOne :
      Filter.Tendsto
        (fun _ : Nat => (1 : Real))
        Filter.atTop (nhds 1) :=
    tendsto_const_nhds
  have hConstDt :
      Filter.Tendsto
        (fun _ : Nat => dt)
        Filter.atTop (nhds dt) :=
    tendsto_const_nhds
  have hProduct :
      Filter.Tendsto
        (fun N : Nat =>
          dt *
            coupledModalRate Psi gamma kappa N
              (highModeState N a) (Fin.last N))
        Filter.atTop (nhds 0) := by
    simpa using hConstDt.mul hRate
  have hDen :
      Filter.Tendsto
        (fun N : Nat =>
          1 + dt *
            coupledModalRate Psi gamma kappa N
              (highModeState N a) (Fin.last N))
        Filter.atTop (nhds 1) := by
    simpa using hConstOne.add hProduct
  have hInv :
      Filter.Tendsto
        (fun N : Nat =>
          (1 + dt *
            coupledModalRate Psi gamma kappa N
              (highModeState N a) (Fin.last N))⁻¹)
        Filter.atTop (nhds 1) := by
    simpa using hDen.inv₀ (by norm_num)
  simpa [highModeOneStepFactor, one_div] using hInv

#print axioms jacobi_eigenvalue_tendsto_atTop
#print axioms jacobi_diagonal_rate_tendsto_zero
#print axioms modal_coupling_kernel_diagonal_tendsto_zero
#print axioms high_mode_coupled_rate_eq
#print axioms high_mode_coupled_rate_tendsto_zero
#print axioms high_mode_one_step_factor_tendsto_one

-- ============================================================================
-- 8. THEOREME B : STABILITE ENERGETIQUE EN DIMENSION INFINIE
-- ============================================================================

abbrev InfiniteModalState := Nat → Real

noncomputable def infiniteCoupledModalRate
    (Psi : PrimitiveSpinorWaveField)
    (gamma kappa : Real)
    (u : InfiniteModalState) (k : Nat) : Real :=
  jacobiSpectralDecayRate Psi gamma k +
    kappa * ∑' j : Nat,
      modalCouplingKernel k j * (u j) ^ 2

noncomputable def infiniteStateDependentPhi
    (Psi : PrimitiveSpinorWaveField)
    (gamma kappa dt : Real)
    (u : InfiniteModalState) (k : Nat) : Real :=
  1 / Real.sqrt
    (1 + dt * infiniteCoupledModalRate Psi gamma kappa u k)

noncomputable def infiniteStepAmplitudes
    (Psi : PrimitiveSpinorWaveField)
    (gamma kappa dt : Real)
    (u : InfiniteModalState) : InfiniteModalState :=
  fun k =>
    infiniteStateDependentPhi Psi gamma kappa dt u k * u k

noncomputable def infiniteAmplitudeTraj
    (Psi : PrimitiveSpinorWaveField)
    (gamma kappa dt : Real)
    (u0 : InfiniteModalState) :
    Nat → InfiniteModalState
  | 0 => u0
  | n + 1 =>
      infiniteStepAmplitudes Psi gamma kappa dt
        (infiniteAmplitudeTraj Psi gamma kappa dt u0 n)

noncomputable def infiniteTotalEnergy
    (u : InfiniteModalState) : Real :=
  ∑' k : Nat, (u k) ^ 2

theorem infinite_coupled_modal_rate_pos
    (Psi : PrimitiveSpinorWaveField)
    (gamma kappa : Real)
    (hgamma : 0 < gamma)
    (hkappa : 0 < kappa)
    (u : InfiniteModalState) (k : Nat) :
    0 < infiniteCoupledModalRate Psi gamma kappa u k := by
  have hOmega :
      0 < jacobiOperatorEigenvalue Psi k :=
    (variational_jacobi_operator_derivation Psi k 0 0).2.1
  have hDiag :
      0 < jacobiSpectralDecayRate Psi gamma k := by
    unfold jacobiSpectralDecayRate
    positivity
  have hSum :
      0 ≤ ∑' j : Nat,
        modalCouplingKernel k j * (u j) ^ 2 := by
    apply tsum_nonneg
    intro j
    have hW := modal_coupling_kernel_pos k j
    positivity
  unfold infiniteCoupledModalRate
  have hCoupling :
      0 ≤ kappa * ∑' j : Nat,
        modalCouplingKernel k j * (u j) ^ 2 :=
    mul_nonneg hkappa.le hSum
  linarith

theorem infinite_phi_contractive
    (Psi : PrimitiveSpinorWaveField)
    (gamma kappa dt : Real)
    (hgamma : 0 < gamma)
    (hkappa : 0 < kappa)
    (hdt : 0 < dt)
    (u : InfiniteModalState) (k : Nat) :
    0 < infiniteStateDependentPhi Psi gamma kappa dt u k ∧
    infiniteStateDependentPhi Psi gamma kappa dt u k < 1 := by
  have hRate :=
    infinite_coupled_modal_rate_pos
      Psi gamma kappa hgamma hkappa u k
  have hDen :
      1 < 1 + dt * infiniteCoupledModalRate
        Psi gamma kappa u k := by
    have hp :
        0 < dt * infiniteCoupledModalRate
          Psi gamma kappa u k :=
      mul_pos hdt hRate
    linarith
  have hSqrt :
      1 < Real.sqrt
        (1 + dt * infiniteCoupledModalRate
          Psi gamma kappa u k) :=
    Real.lt_sqrt_of_sq_lt (by nlinarith)
  constructor
  · unfold infiniteStateDependentPhi
    positivity
  · unfold infiniteStateDependentPhi
    rw [div_lt_one (by linarith)]
    exact hSqrt

theorem infinite_phi_le_diagonal
    (Psi : PrimitiveSpinorWaveField)
    (gamma kappa dt : Real)
    (hgamma : 0 < gamma)
    (hkappa : 0 < kappa)
    (hdt : 0 < dt)
    (u : InfiniteModalState) (k : Nat) :
    infiniteStateDependentPhi Psi gamma kappa dt u k ≤
      modalAttenuationFactor Psi gamma dt k := by
  have hSum :
      0 ≤ ∑' j : Nat,
        modalCouplingKernel k j * (u j) ^ 2 := by
    apply tsum_nonneg
    intro j
    have hW := modal_coupling_kernel_pos k j
    positivity
  have hRate :
      jacobiSpectralDecayRate Psi gamma k ≤
        infiniteCoupledModalRate Psi gamma kappa u k := by
    unfold infiniteCoupledModalRate
    have hc :
        0 ≤ kappa * ∑' j : Nat,
          modalCouplingKernel k j * (u j) ^ 2 :=
      mul_nonneg hkappa.le hSum
    linarith
  have hDiag :
      0 < jacobiSpectralDecayRate Psi gamma k := by
    unfold jacobiSpectralDecayRate
    have hOmega :=
      (variational_jacobi_operator_derivation Psi k 0 0).2.1
    positivity
  have hBase :
      0 < 1 + dt * jacobiSpectralDecayRate Psi gamma k := by
    have hp := mul_pos hdt hDiag
    linarith
  have hComp :
      1 + dt * jacobiSpectralDecayRate Psi gamma k ≤
        1 + dt * infiniteCoupledModalRate
          Psi gamma kappa u k := by
    have hm :=
      mul_le_mul_of_nonneg_left hRate hdt.le
    linarith
  unfold infiniteStateDependentPhi modalAttenuationFactor
  exact one_div_le_one_div_of_le
    (Real.sqrt_pos.2 hBase)
    (Real.sqrt_le_sqrt hComp)

theorem infinite_amplitude_energy_bound
    (Psi : PrimitiveSpinorWaveField)
    (gamma kappa dt : Real)
    (hgamma : 0 < gamma)
    (hkappa : 0 < kappa)
    (hdt : 0 < dt)
    (u0 : InfiniteModalState) :
    ∀ (n k : Nat),
      (infiniteAmplitudeTraj Psi gamma kappa dt u0 n k) ^ 2 ≤
        (modalAttenuationFactor Psi gamma dt k) ^ (2 * n) *
          (u0 k) ^ 2 := by
  intro n
  induction n with
  | zero =>
      intro k
      simp [infiniteAmplitudeTraj]
  | succ n ih =>
      intro k
      let u := infiniteAmplitudeTraj Psi gamma kappa dt u0 n
      let phi := infiniteStateDependentPhi Psi gamma kappa dt u k
      let q := modalAttenuationFactor Psi gamma dt k
      have hp :
          0 < phi :=
        (infinite_phi_contractive
          Psi gamma kappa dt hgamma hkappa hdt u k).1
      have hq :
          0 < q :=
        (modal_attenuation_strictly_contractive
          Psi gamma dt hgamma hdt k).1
      have hle : phi ≤ q :=
        infinite_phi_le_diagonal
          Psi gamma kappa dt hgamma hkappa hdt u k
      have hsq : phi ^ 2 ≤ q ^ 2 := by
        nlinarith
      have hPrev :
          (u k) ^ 2 ≤ q ^ (2 * n) * (u0 k) ^ 2 :=
        ih k
      calc
        (infiniteAmplitudeTraj
          Psi gamma kappa dt u0 (n + 1) k) ^ 2 =
            phi ^ 2 * (u k) ^ 2 := by
              change (phi * u k) ^ 2 =
                phi ^ 2 * (u k) ^ 2
              ring
        _ ≤ q ^ 2 * (u k) ^ 2 :=
          mul_le_mul_of_nonneg_right hsq (sq_nonneg (u k))
        _ ≤ q ^ 2 * (q ^ (2 * n) * (u0 k) ^ 2) :=
          mul_le_mul_of_nonneg_left hPrev (sq_nonneg q)
        _ = q ^ (2 * (n + 1)) * (u0 k) ^ 2 := by
          rw [show 2 * (n + 1) = 2 + 2 * n by ring, pow_add]
          ring

theorem infinite_modal_energy_tendsto_zero
    (Psi : PrimitiveSpinorWaveField)
    (gamma kappa dt : Real)
    (hgamma : 0 < gamma)
    (hkappa : 0 < kappa)
    (hdt : 0 < dt)
    (u0 : InfiniteModalState)
    (_hE0 : Summable (fun k : Nat => (u0 k) ^ 2))
    (k : Nat) :
    Filter.Tendsto
      (fun n : Nat =>
        (infiniteAmplitudeTraj Psi gamma kappa dt u0 n k) ^ 2)
      Filter.atTop (nhds 0) := by
  have hq :=
    modal_attenuation_strictly_contractive
      Psi gamma dt hgamma hdt k
  have hGeom :
      Filter.Tendsto
        (fun n : Nat =>
          (modalAttenuationFactor Psi gamma dt k) ^ (2 * n))
        Filter.atTop (nhds 0) := by
    have hGeomSq :
        Filter.Tendsto
          (fun n : Nat =>
            ((modalAttenuationFactor Psi gamma dt k) ^ 2) ^ n)
          Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one
        (sq_nonneg _)
        (by nlinarith [hq.2.2])
    simpa [pow_mul] using hGeomSq
  have hUpper :
      Filter.Tendsto
        (fun n : Nat =>
          (modalAttenuationFactor Psi gamma dt k) ^ (2 * n) *
            (u0 k) ^ 2)
        Filter.atTop (nhds 0) := by
    simpa using hGeom.mul_const ((u0 k) ^ 2)
  exact squeeze_zero
    (fun n => sq_nonneg
      (infiniteAmplitudeTraj Psi gamma kappa dt u0 n k))
    (fun n =>
      infinite_amplitude_energy_bound
        Psi gamma kappa dt hgamma hkappa hdt u0 n k)
    hUpper

theorem infinite_energy_tendsto_zero
    (Psi : PrimitiveSpinorWaveField)
    (gamma kappa dt : Real)
    (hgamma : 0 < gamma)
    (hkappa : 0 < kappa)
    (hdt : 0 < dt)
    (u0 : InfiniteModalState)
    (hE0 : Summable (fun k : Nat => (u0 k) ^ 2)) :
    Filter.Tendsto
      (fun n : Nat =>
        infiniteTotalEnergy
          (infiniteAmplitudeTraj Psi gamma kappa dt u0 n))
      Filter.atTop (nhds 0) := by
  have hPointwise :
      ∀ k : Nat,
        Filter.Tendsto
          (fun n : Nat =>
            (infiniteAmplitudeTraj
              Psi gamma kappa dt u0 n k) ^ 2)
          Filter.atTop (nhds 0) := by
    intro k
    exact infinite_modal_energy_tendsto_zero
      Psi gamma kappa dt
      hgamma hkappa hdt u0 hE0 k
  have hBound :
      ∀ n k : Nat,
        (infiniteAmplitudeTraj
          Psi gamma kappa dt u0 n k) ^ 2 ≤
        (u0 k) ^ 2 := by
    intro n k
    have hb :=
      infinite_amplitude_energy_bound
        Psi gamma kappa dt hgamma hkappa hdt u0 n k
    have hq :=
      modal_attenuation_strictly_contractive
        Psi gamma dt hgamma hdt k
    have hpow :
        (modalAttenuationFactor Psi gamma dt k) ^
          (2 * n) ≤ 1 := by
      exact pow_le_one₀ hq.1.le hq.2.1.le
    have hm :=
      mul_le_mul_of_nonneg_right hpow (sq_nonneg (u0 k))
    nlinarith
  have hNormBound :
      ∀ n k : Nat,
        ‖(infiniteAmplitudeTraj
          Psi gamma kappa dt u0 n k) ^ 2‖ ≤
        (u0 k) ^ 2 := by
    intro n k
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hBound n k
  have hLimit :=
    tendsto_tsum_of_dominated_convergence
      hE0
      hPointwise
      (Filter.Eventually.of_forall hNormBound)
  simpa [infiniteTotalEnergy] using hLimit

#print axioms infinite_coupled_modal_rate_pos
#print axioms infinite_phi_contractive
#print axioms infinite_phi_le_diagonal
#print axioms infinite_amplitude_energy_bound
#print axioms infinite_modal_energy_tendsto_zero
#print axioms infinite_energy_tendsto_zero

end MCDS.CoupledModalGenerator

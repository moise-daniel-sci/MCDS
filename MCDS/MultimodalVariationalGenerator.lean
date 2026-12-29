import MCDS.VariationalSpectralGenerator

namespace MCDS.MultimodalVariationalGenerator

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

@[reducible] noncomputable def multimodalJacobiSystem
    (Psi : PrimitiveSpinorWaveField) (N : Nat) : SpectralEvolutionSystem where
  State := Fin (N + 1) -> Real
  Mode := Fin (N + 1)
  amplitude u k := u k
  eigenvalue k := jacobiOperatorEigenvalue Psi k.1

noncomputable def multimodalJacobiGenerator
    (Psi : PrimitiveSpinorWaveField) (gamma : Real) (N : Nat) :
    AbstractSpectralGenerator (multimodalJacobiSystem Psi N) where
  rate _ k := jacobiSpectralDecayRate Psi gamma k.1

noncomputable def multimodalHarmonicProfile (N : Nat) : Fin (N + 1) -> Real :=
  fun k => 1 / ((k.1 : Real) + 1)

theorem multimodal_harmonic_profile_pos (N : Nat) (k : Fin (N + 1)) :
    0 < multimodalHarmonicProfile N k := by
  unfold multimodalHarmonicProfile
  positivity

theorem multimodal_jacobi_breaks_spectral_closure
    (Psi : PrimitiveSpinorWaveField) (gamma : Real) (hgamma : 0 < gamma) (N : Nat) :
    (forall u k, 0 < (multimodalJacobiGenerator Psi gamma N).rate u k) /\
    Not (IsSpectrallyClosed (multimodalJacobiGenerator Psi gamma N)) := by
  have h_rate_pos : forall u k, 0 < (multimodalJacobiGenerator Psi gamma N).rate u k := by
    intro _ k
    unfold multimodalJacobiGenerator jacobiSpectralDecayRate
    have hOmega := (variational_jacobi_operator_derivation Psi k.1 0 0).2.1
    positivity
  refine And.intro h_rate_pos ?h_not_closed
  case h_not_closed =>
    intro h_closed
    let u : (multimodalJacobiSystem Psi N).State := multimodalHarmonicProfile N
    let v : (multimodalJacobiSystem Psi N).State := fun k => -multimodalHarmonicProfile N k
    have h_iso : (multimodalJacobiSystem Psi N).isospectralSetoid.r u v := by
      intro f
      dsimp [SpectralEvolutionSystem.isospectralSetoid,
        SpectralEvolutionSystem.spectralQWeighted,
        SpectralEvolutionSystem.modeEnergy,
        SpectralEvolutionSystem.coeff, SpectralEvolutionSystem.eig,
        multimodalJacobiSystem, u, v]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      ring
    have h_flux := h_closed u v h_iso id
    have h_antisymm : spectralFlux (multimodalJacobiGenerator Psi gamma N) id v =
        -spectralFlux (multimodalJacobiGenerator Psi gamma N) id u := by
      dsimp [spectralFlux, multimodalJacobiGenerator,
        SpectralEvolutionSystem.coeff, SpectralEvolutionSystem.eig,
        multimodalJacobiSystem, u, v]
      rw [← mul_neg]; congr 1
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      ring
    rw [h_antisymm] at h_flux
    have h_flux_zero : spectralFlux (multimodalJacobiGenerator Psi gamma N) id u = 0 := by
      linarith
    have h_flux_pos : 0 < spectralFlux (multimodalJacobiGenerator Psi gamma N) id u := by
      dsimp [spectralFlux, multimodalJacobiGenerator,
        SpectralEvolutionSystem.coeff, SpectralEvolutionSystem.eig,
        multimodalJacobiSystem, u]
      refine mul_pos (by norm_num) ?_
      apply Finset.sum_pos
      case h =>
        intro k _
        have hOmegak : 0 < jacobiOperatorEigenvalue Psi k.1 :=
          (variational_jacobi_operator_derivation Psi k.1 0 0).2.1
        have huk : 0 < multimodalHarmonicProfile N k := multimodal_harmonic_profile_pos N k
        have hGammak : 0 < jacobiSpectralDecayRate Psi gamma k.1 := h_rate_pos u k
        positivity
      case hs =>
        exact Finset.univ_nonempty
    linarith

noncomputable def multimodalInitialSpectrum (N : Nat) (E0 : Real) (k : Nat) : Real :=
  if k <= N then E0 / ((N : Real) + 1) else 0

noncomputable def multimodalSpectrumTraj
    (Psi : PrimitiveSpinorWaveField) (gamma dt E0 : Real) (N n k : Nat) : Real :=
  (modalAttenuationFactor Psi gamma dt k) ^ (2 * n) * multimodalInitialSpectrum N E0 k

noncomputable def multimodalEnergyTraj
    (Psi : PrimitiveSpinorWaveField) (gamma dt E0 : Real) (N n : Nat) : Real :=
  Finset.sum (Finset.range (N + 1)) (fun k => multimodalSpectrumTraj Psi gamma dt E0 N n k)

noncomputable def multimodalDissipationTraj
    (Psi : PrimitiveSpinorWaveField) (gamma dt E0 : Real) (N n : Nat) : Real :=
  Finset.sum (Finset.range (N + 1)) (fun k =>
    (1 - (modalAttenuationFactor Psi gamma dt k) ^ 2) * multimodalSpectrumTraj Psi gamma dt E0 N n k)

noncomputable def multimodalJacobiDissipativeSignature
    (Psi : PrimitiveSpinorWaveField) (gamma dt E0 : Real) (N : Nat)
    (hgamma : 0 < gamma) (hdt : 0 < dt) (hE0 : 0 < E0) :
    AdmissibleDissipativeSignature where
  E_traj := multimodalEnergyTraj Psi gamma dt E0 N
  D_traj := multimodalDissipationTraj Psi gamma dt E0 N
  S_traj := multimodalSpectrumTraj Psi gamma dt E0 N
  E_nonneg n := by
    unfold multimodalEnergyTraj multimodalSpectrumTraj multimodalInitialSpectrum
    apply Finset.sum_nonneg
    intro k _
    have hphi := (modal_attenuation_strictly_contractive Psi gamma dt hgamma hdt k).1
    by_cases hk : k <= N
    case pos =>
      simp only [hk, ite_true]
      positivity
    case neg =>
      simp [hk]
  D_nonneg n := by
    unfold multimodalDissipationTraj multimodalSpectrumTraj multimodalInitialSpectrum
    apply Finset.sum_nonneg
    intro k _
    have hphi := modal_attenuation_strictly_contractive Psi gamma dt hgamma hdt k
    have h1 : 0 < 1 - (modalAttenuationFactor Psi gamma dt k) ^ 2 := hphi.2.2
    have h2 : 0 < (modalAttenuationFactor Psi gamma dt k) ^ (2 * n) := pow_pos hphi.1 _
    by_cases hk : k <= N
    case pos =>
      simp only [hk, ite_true]
      positivity
    case neg =>
      simp [hk]
  S_nonneg n k := by
    unfold multimodalSpectrumTraj multimodalInitialSpectrum
    have hphi := (modal_attenuation_strictly_contractive Psi gamma dt hgamma hdt k).1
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
    simp [multimodalSpectrumTraj, multimodalInitialSpectrum, hnot]
  energy_is_spectrum_sum n := by
    unfold multimodalEnergyTraj
    rw [tsum_eq_sum]
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    have hnot : Not (k <= N) := Nat.not_le_of_gt hk
    simp [multimodalSpectrumTraj, multimodalInitialSpectrum, hnot]
  balance_step n := by
    dsimp only [multimodalEnergyTraj, multimodalDissipationTraj]
    refine le_of_eq (Eq.trans (Finset.sum_add_distrib (s := Finset.range (N + 1))
      (f := fun k => multimodalSpectrumTraj Psi gamma dt E0 N (n + 1) k)
      (g := fun k => (1 - (modalAttenuationFactor Psi gamma dt k) ^ 2) *
        multimodalSpectrumTraj Psi gamma dt E0 N n k)).symm
      (Finset.sum_congr (g := fun k => multimodalSpectrumTraj Psi gamma dt E0 N n k) rfl (fun k _ => ?_)))
    unfold multimodalSpectrumTraj
    have h_pow : (modalAttenuationFactor Psi gamma dt k) ^ (2 * (n + 1)) =
        (modalAttenuationFactor Psi gamma dt k) ^ 2 *
        (modalAttenuationFactor Psi gamma dt k) ^ (2 * n) := by
      rw [show 2 * (n + 1) = 2 + 2 * n by ring, pow_add]
    rw [h_pow]
    ring
theorem multimodal_variational_field_generates_full_dynamics
    (Psi : PrimitiveSpinorWaveField) (gamma dt : Real) (N : Nat)
    (hgamma : 0 < gamma) (hdt : 0 < dt) :
    let E0 := Psi.toUnifiedCore.fundamentalEnergyScale
    let sig := multimodalJacobiDissipativeSignature Psi gamma dt E0 N hgamma hdt
      Psi.toUnifiedCore.fundamentalEnergyScale_pos
    Not (IsSpectrallyClosed (multimodalJacobiGenerator Psi gamma N)) /\
    (forall n : Nat, 0 < sig.D_traj n /\ sig.E_traj (n + 1) + sig.D_traj n = sig.E_traj n) := by
  dsimp only
  set E0 := Psi.toUnifiedCore.fundamentalEnergyScale
  have hE0 : 0 < E0 := Psi.toUnifiedCore.fundamentalEnergyScale_pos
  set sig := multimodalJacobiDissipativeSignature Psi gamma dt E0 N hgamma hdt hE0
  refine And.intro (multimodal_jacobi_breaks_spectral_closure Psi gamma hgamma N).2 ?h_dyn
  case h_dyn =>
    intro n
    refine And.intro ?h_pos ?h_bal
    case h_pos =>
      dsimp only [sig, multimodalJacobiDissipativeSignature, multimodalDissipationTraj,
        multimodalSpectrumTraj, multimodalInitialSpectrum]
      apply Finset.sum_pos
      · intro k hk
        rw [Finset.mem_range] at hk
        have hle : k <= N := Nat.lt_succ_iff.mp hk
        simp only [hle, ite_true]
        have hphi := modal_attenuation_strictly_contractive Psi gamma dt hgamma hdt k
        have h1 : 0 < 1 - (modalAttenuationFactor Psi gamma dt k) ^ 2 := hphi.2.2
        have h2 : 0 < (modalAttenuationFactor Psi gamma dt k) ^ (2 * n) := pow_pos hphi.1 _
        positivity
      · exact Finset.nonempty_range_add_one
    case h_bal =>
      dsimp only [sig, multimodalJacobiDissipativeSignature, multimodalEnergyTraj, multimodalDissipationTraj]
      refine Eq.trans (Finset.sum_add_distrib (s := Finset.range (N + 1))
        (f := fun k => multimodalSpectrumTraj Psi gamma dt E0 N (n + 1) k)
        (g := fun k => (1 - (modalAttenuationFactor Psi gamma dt k) ^ 2) *
          multimodalSpectrumTraj Psi gamma dt E0 N n k)).symm
        (Finset.sum_congr rfl (fun k _ => ?_))
      unfold multimodalSpectrumTraj
      have h_pow : (modalAttenuationFactor Psi gamma dt k) ^ (2 * (n + 1)) =
          (modalAttenuationFactor Psi gamma dt k) ^ 2 * (modalAttenuationFactor Psi gamma dt k) ^ (2 * n) := by
        rw [show 2 * (n + 1) = 2 + 2 * n by ring, pow_add]
      rw [h_pow]
      ring

#print axioms multimodal_jacobi_breaks_spectral_closure
#print axioms multimodal_variational_field_generates_full_dynamics
end MCDS.MultimodalVariationalGenerator

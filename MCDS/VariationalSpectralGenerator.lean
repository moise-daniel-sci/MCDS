import MCDS.MCDSGenerativeReduction

namespace MCDS.VariationalSpectralGenerator

open Real Filter Topology MeasureTheory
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

def spatialModeEigenvalue (k : Nat) : Real :=
  1 + (k : Real) ^ 2

def jacobiOperatorEigenvalue (Psi : PrimitiveSpinorWaveField) (k : Nat) : Real :=
  Psi.stiffness_α * spatialModeEigenvalue k +
  Psi.dispersion_β * Psi.uv_scale_ε * (spatialModeEigenvalue k) ^ 2

noncomputable def modalFluctuationLagrangian
    (Psi : PrimitiveSpinorWaveField) (k : Nat) (q qdot : Real) : Real :=
  (1 / 2 : Real) * (qdot ^ 2 - jacobiOperatorEigenvalue Psi k * q ^ 2)

theorem variational_jacobi_operator_derivation
    (Psi : PrimitiveSpinorWaveField) (k : Nat) (q qdot : Real) :
    HasDerivAt (fun s : Real => modalFluctuationLagrangian Psi k (q + s) qdot)
      (-jacobiOperatorEigenvalue Psi k * q) 0 ∧
    0 < jacobiOperatorEigenvalue Psi k ∧
    Psi.dispersion_β * Psi.uv_scale_ε * (k : Real) ^ 4 ≤ jacobiOperatorEigenvalue Psi k := by
  have hα : 0 < Psi.stiffness_α := Psi.stiffness_pos
  have hβ : 0 < Psi.dispersion_β := Psi.dispersion_pos
  have hε : 0 < Psi.uv_scale_ε := Psi.uv_scale_pos
  have hk_sq : 0 ≤ (k : Real) ^ 2 := sq_nonneg (k : Real)
  have hlam_ge1 : 1 ≤ spatialModeEigenvalue k := by
    unfold spatialModeEigenvalue
    linarith
  have h_pos : 0 < jacobiOperatorEigenvalue Psi k := by
    unfold jacobiOperatorEigenvalue
    positivity
  have h_uv : Psi.dispersion_β * Psi.uv_scale_ε * (k : Real) ^ 4 ≤ jacobiOperatorEigenvalue Psi k := by
    unfold jacobiOperatorEigenvalue spatialModeEigenvalue
    have h_alg : (1 + (k : Real) ^ 2) ^ 2 = 1 + 2 * (k : Real) ^ 2 + (k : Real) ^ 4 := by ring
    have h1 : 0 ≤ Psi.stiffness_α * (1 + (k : Real) ^ 2) := by positivity
    have h2 : 0 ≤ Psi.dispersion_β * Psi.uv_scale_ε * (1 + 2 * (k : Real) ^ 2) := by positivity
    nlinarith
  refine ⟨?h_deriv, h_pos, h_uv⟩
  case h_deriv =>
    have h_poly : (fun s : Real => modalFluctuationLagrangian Psi k (q + s) qdot) =
        (fun s : Real => modalFluctuationLagrangian Psi k q qdot +
          (-jacobiOperatorEigenvalue Psi k * q) * s +
          (-(1 / 2 : Real) * jacobiOperatorEigenvalue Psi k) * s ^ 2) := by
      funext s
      unfold modalFluctuationLagrangian
      ring
    rw [h_poly]
    have h0 : HasDerivAt (fun _ : Real => modalFluctuationLagrangian Psi k q qdot) 0 0 :=
      hasDerivAt_const 0 _
    have h1 : HasDerivAt (fun s : Real => (-jacobiOperatorEigenvalue Psi k * q) * s)
        ((-jacobiOperatorEigenvalue Psi k * q) * 1) 0 :=
      (hasDerivAt_id (0 : Real)).const_mul _
    have h2 : HasDerivAt (fun s : Real => (-(1 / 2 : Real) * jacobiOperatorEigenvalue Psi k) * s ^ 2)
        ((-(1 / 2 : Real) * jacobiOperatorEigenvalue Psi k) * ((2 : Nat) * (0 : Real) ^ (2 - 1))) 0 :=
      (hasDerivAt_pow 2 (0 : Real)).const_mul _
    convert (h0.add h1).add h2 using 1
    norm_num

@[reducible] noncomputable def jacobiSpectralSystem
    (Ψ : PrimitiveSpinorWaveField) : SpectralEvolutionSystem where
  State := ℝ
  Mode := Unit
  amplitude u _ := u
  eigenvalue _ := jacobiOperatorEigenvalue Ψ 0

noncomputable def jacobiSpectralDecayRate
    (Ψ : PrimitiveSpinorWaveField) (γ : ℝ) (k : ℕ) : ℝ :=
  (2 * γ) / jacobiOperatorEigenvalue Ψ k

noncomputable def jacobiSpectralGenerator
    (Ψ : PrimitiveSpinorWaveField) (γ : ℝ) :
    AbstractSpectralGenerator (jacobiSpectralSystem Ψ) where
  rate _ _ := jacobiSpectralDecayRate Ψ γ 0

theorem jacobi_generator_breaks_spectral_closure
    (Ψ : PrimitiveSpinorWaveField) (γ : ℝ) (hγ : 0 < γ) :
    (∀ u k, 0 < (jacobiSpectralGenerator Ψ γ).rate u k) ∧
    ¬ IsSpectrallyClosed (jacobiSpectralGenerator Ψ γ) := by
  have h_rate_pos : ∀ u k, 0 < (jacobiSpectralGenerator Ψ γ).rate u k := by
    intro _ _
    unfold jacobiSpectralGenerator jacobiSpectralDecayRate
    have hΩ := (variational_jacobi_operator_derivation Ψ 0 0 0).2.1
    positivity
  refine ⟨h_rate_pos, ?h_not_closed⟩
  case h_not_closed =>
    intro h_closed
    have h_iso : (jacobiSpectralSystem Ψ).isospectralSetoid.r (1 : ℝ) (-1 : ℝ) := by
      intro f
      simp [SpectralEvolutionSystem.spectralQWeighted,
        SpectralEvolutionSystem.modeEnergy,
        SpectralEvolutionSystem.coeff, jacobiSpectralSystem]
    have h_flux := h_closed (1 : ℝ) (-1 : ℝ) h_iso id
    simp [spectralFlux, jacobiSpectralGenerator,
      SpectralEvolutionSystem.coeff, SpectralEvolutionSystem.eig,
      jacobiSpectralSystem] at h_flux
    have hΩ0 : 0 < jacobiOperatorEigenvalue Ψ 0 :=
      (variational_jacobi_operator_derivation Ψ 0 0 0).2.1
    have hΓ0 : 0 < jacobiSpectralDecayRate Ψ γ 0 := h_rate_pos 0 ()
    have h_prod : 0 < jacobiOperatorEigenvalue Ψ 0 * jacobiSpectralDecayRate Ψ γ 0 :=
      mul_pos hΩ0 hΓ0
    linarith

noncomputable def modalAttenuationFactor
    (Ψ : PrimitiveSpinorWaveField) (γ Δt : ℝ) (k : ℕ) : ℝ :=
  1 / Real.sqrt (1 + Δt * jacobiSpectralDecayRate Ψ γ k)

theorem modal_attenuation_strictly_contractive
    (Ψ : PrimitiveSpinorWaveField) (γ Δt : ℝ) (hγ : 0 < γ) (hΔt : 0 < Δt) (k : ℕ) :
    0 < modalAttenuationFactor Ψ γ Δt k ∧
    modalAttenuationFactor Ψ γ Δt k < 1 ∧
    0 < 1 - (modalAttenuationFactor Ψ γ Δt k) ^ 2 := by
  have hΓ : 0 < jacobiSpectralDecayRate Ψ γ k := by
    unfold jacobiSpectralDecayRate
    have hΩ := (variational_jacobi_operator_derivation Ψ k 0 0).2.1
    positivity
  have h_den_gt1 : 1 < 1 + Δt * jacobiSpectralDecayRate Ψ γ k := by
    have : 0 < Δt * jacobiSpectralDecayRate Ψ γ k := mul_pos hΔt hΓ
    linarith
  have h_sqrt_gt1 : 1 < Real.sqrt (1 + Δt * jacobiSpectralDecayRate Ψ γ k) :=
    Real.lt_sqrt_of_sq_lt (by linarith)
  have h_pos : 0 < modalAttenuationFactor Ψ γ Δt k := by
    unfold modalAttenuationFactor
    positivity
  have h_lt1 : modalAttenuationFactor Ψ γ Δt k < 1 := by
    unfold modalAttenuationFactor
    rw [div_lt_one (by linarith)]
    exact h_sqrt_gt1
  refine ⟨h_pos, h_lt1, ?h_diss⟩
  case h_diss =>
    nlinarith

def fundamentalModeInitialSpectrum (E0 : Real) (k : Nat) : Real :=
  if k = 0 then E0 else 0

noncomputable def jacobiSpectrumTraj
    (Psi : PrimitiveSpinorWaveField) (γ Δt E0 : Real) (n k : Nat) : Real :=
  (modalAttenuationFactor Psi γ Δt k) ^ (2 * n) * fundamentalModeInitialSpectrum E0 k

noncomputable def jacobiEnergyTraj
    (Psi : PrimitiveSpinorWaveField) (γ Δt E0 : Real) (n : Nat) : Real :=
  (modalAttenuationFactor Psi γ Δt 0) ^ (2 * n) * E0

noncomputable def jacobiDissipationTraj
    (Psi : PrimitiveSpinorWaveField) (γ Δt E0 : Real) (n : Nat) : Real :=
  (1 - (modalAttenuationFactor Psi γ Δt 0) ^ 2) * jacobiEnergyTraj Psi γ Δt E0 n

noncomputable def jacobiDissipativeSignature
    (Psi : PrimitiveSpinorWaveField) (γ Δt E0 : Real)
    (hγ : 0 < γ) (hΔt : 0 < Δt) (hE0 : 0 < E0) :
    AdmissibleDissipativeSignature where
  E_traj := jacobiEnergyTraj Psi γ Δt E0
  D_traj := jacobiDissipationTraj Psi γ Δt E0
  S_traj := jacobiSpectrumTraj Psi γ Δt E0
  E_nonneg n := by
    unfold jacobiEnergyTraj
    have hϕ := (modal_attenuation_strictly_contractive Psi γ Δt hγ hΔt 0).1
    positivity
  D_nonneg n := by
    unfold jacobiDissipationTraj jacobiEnergyTraj
    have hϕ := modal_attenuation_strictly_contractive Psi γ Δt hγ hΔt 0
    have h1 : 0 < 1 - (modalAttenuationFactor Psi γ Δt 0) ^ 2 := hϕ.2.2
    have h2 : 0 < (modalAttenuationFactor Psi γ Δt 0) ^ (2 * n) := pow_pos hϕ.1 _
    positivity
  S_nonneg n k := by
    unfold jacobiSpectrumTraj fundamentalModeInitialSpectrum
    by_cases hk : k = 0
    case pos =>
      simp only [hk, ite_true]
      have hϕ0 := (modal_attenuation_strictly_contractive Psi γ Δt hγ hΔt 0).1
      exact mul_nonneg (pow_nonneg hϕ0.le (2 * n)) hE0.le
    case neg =>
      simp [hk]
  spec_summable n := by
    apply summable_of_ne_finset_zero (s := {0})
    intro k hk
    simp only [Finset.mem_singleton] at hk
    simp [jacobiSpectrumTraj, fundamentalModeInitialSpectrum, hk]
  energy_is_spectrum_sum n := by
    unfold jacobiEnergyTraj jacobiSpectrumTraj fundamentalModeInitialSpectrum
    rw [tsum_eq_single 0 (fun k hk => by simp [hk])]
    simp
  balance_step n := by
    unfold jacobiDissipationTraj jacobiEnergyTraj
    have h_pow : (modalAttenuationFactor Psi γ Δt 0) ^ (2 * (n + 1)) =
        (modalAttenuationFactor Psi γ Δt 0) ^ 2 * (modalAttenuationFactor Psi γ Δt 0) ^ (2 * n) := by
      rw [show 2 * (n + 1) = 2 + 2 * n by ring, pow_add]
    rw [h_pow]
    linarith [show (modalAttenuationFactor Psi γ Δt 0) ^ 2 *
        (modalAttenuationFactor Psi γ Δt 0) ^ (2 * n) * E0 +
      (1 - (modalAttenuationFactor Psi γ Δt 0) ^ 2) *
        ((modalAttenuationFactor Psi γ Δt 0) ^ (2 * n) * E0) =
      (modalAttenuationFactor Psi γ Δt 0) ^ (2 * n) * E0 by ring]

theorem variational_field_dynamically_generates_spectrum_and_dissipation
    (Psi : PrimitiveSpinorWaveField) (γ Δt : Real)
    (hγ : 0 < γ) (hΔt : 0 < Δt)
    (w : Nat) (hw1 : 1 ≤ w) (hw14 : w ≤ 14)
    (M m r dx B0 : Real)
    (hM : 0 < M) (hm : 0 < m) (hr : 0 < r) (hdx : dx ≠ 0)
    (z : Real) (hz : -1 < z)
    (h_subcrit : normalizedEnergyDensityFourthOrder Psi.toUnifiedCore.cosmoParams z ≤ Psi.Omega_max)
    (I_tot κ_mode : Real) (hI : 0 < I_tot) (hκ_mode : 0 < κ_mode)
    (h_holo_cap : screenBekensteinHawkingEntropy Psi.holo r ≤
      Real.pi + hiddenModeEntropy Psi.inducedEntropyRegister.d_hidden κ_mode) :
    let E0 := Psi.toUnifiedCore.fundamentalEnergyScale
    let sig := jacobiDissipativeSignature Psi γ Δt E0 hγ hΔt Psi.toUnifiedCore.fundamentalEnergyScale_pos
    (∀ k q qdot, HasDerivAt (fun s => modalFluctuationLagrangian Psi k (q + s) qdot)
      (-jacobiOperatorEigenvalue Psi k * q) 0) ∧
    (¬ IsSpectrallyClosed (jacobiSpectralGenerator Psi γ)) ∧
    (∀ n : Nat, 0 < sig.D_traj n ∧ sig.E_traj (n + 1) + sig.D_traj n = sig.E_traj n) ∧
    (0 < electroweakVEV3D Psi.stiffness_α Psi.dispersion_β Psi.uv_scale_ε ∧
     higgsRadialMassSq Psi.stiffness_α (w : Real) = 6 * Psi.stiffness_α * (w : Real) ^ 2) := by
  dsimp only
  set E0 := Psi.toUnifiedCore.fundamentalEnergyScale
  have hE0 : 0 < E0 := Psi.toUnifiedCore.fundamentalEnergyScale_pos
  set sig := jacobiDissipativeSignature Psi γ Δt E0 hγ hΔt hE0
  have h_jac_closed := jacobi_generator_breaks_spectral_closure Psi γ hγ
  have h_law := mcds_master_structural_law.{0, 0, 0} Psi.toUnifiedCore w ⟨hw1, hw14⟩ M m r dx B0
    hM hm hr hdx z hz h_subcrit I_tot κ_mode hI hκ_mode h_holo_cap
  refine ⟨fun k q qdot => (variational_jacobi_operator_derivation Psi k q qdot).1,
          h_jac_closed.2, ?h_diss, h_law.2.2.2.1.2.1, rfl⟩
  case h_diss =>
    intro n
    refine ⟨?h_pos, ?h_bal⟩
    case h_pos =>
      dsimp only [sig, jacobiDissipativeSignature, jacobiDissipationTraj, jacobiEnergyTraj]
      have hphi := modal_attenuation_strictly_contractive Psi γ Δt hγ hΔt 0
      have h1 : 0 < 1 - (modalAttenuationFactor Psi γ Δt 0) ^ 2 := hphi.2.2
      have h2 : 0 < (modalAttenuationFactor Psi γ Δt 0) ^ (2 * n) := pow_pos hphi.1 _
      positivity
    case h_bal =>
      dsimp only [sig, jacobiDissipativeSignature, jacobiDissipationTraj, jacobiEnergyTraj]
      have h_pow : (modalAttenuationFactor Psi γ Δt 0) ^ (2 * (n + 1)) =
          (modalAttenuationFactor Psi γ Δt 0) ^ 2 * (modalAttenuationFactor Psi γ Δt 0) ^ (2 * n) := by
        rw [show 2 * (n + 1) = 2 + 2 * n by ring, pow_add]
      rw [h_pow]
      ring

#print axioms variational_jacobi_operator_derivation
#print axioms jacobi_generator_breaks_spectral_closure
#print axioms modal_attenuation_strictly_contractive
#print axioms variational_field_dynamically_generates_spectrum_and_dissipation

end MCDS.VariationalSpectralGenerator

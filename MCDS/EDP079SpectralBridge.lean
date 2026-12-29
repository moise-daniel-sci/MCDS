module

public import MCDS.SpectralEvolutionSystem
public import MCDS.SpectralPairwiseTransfer
public import MCDS.loi_079

@[expose] public section

open BigOperators SpectralEvolutionSystem

namespace EDP079.SpectralBridge

/-- A nonlinear oscillator in Architecture A, with quartic induration.
Its lifted coordinates below are not claimed to be physical Fourier modes. -/
def architecture (δ : ℝ) : EDP079.ArchitectureA ℝ where
  rho0 := 2
  rho0_pos := by norm_num
  elasticEnergy := fun x => x ^ 2
  indurationEnergy := fun x => x ^ 4
  elasticForce := fun x => 2 * x
  indurationForce := fun x => 4 * x ^ 3
  dampingForce := fun v => δ * v

abbrev system : SpectralEvolutionSystem where
  State := ℝ × ℝ
  Mode := Fin 3
  amplitude z := ![z.2, z.1, z.1 ^ 2]
  eigenvalue k := k.val

noncomputable def generator (δ : ℝ) : AbstractSpectralGenerator system where
  rate z := ![-z.1 - 2 * z.1 ^ 3 - (δ / 2) * z.2,
    z.2, 2 * z.1 * z.2]

theorem energy_eq (δ : ℝ) (z : ℝ × ℝ) :
    infSpectralQWeighted system (fun _ => 1) z =
      (architecture δ).totalEnergy z.1 z.2 := by
  rw [infSpectralQWeighted_eq_spectralQWeighted]
  simp [SpectralEvolutionSystem.spectralQWeighted,
    SpectralEvolutionSystem.modeEnergy, SpectralEvolutionSystem.coeff,
    system, architecture, EDP079.ArchitectureA.totalEnergy,
    EDP079.ArchitectureA.kineticEnergy, EDP079.ArchitectureA.potentialEnergy,
    Fin.sum_univ_succ, Real.norm_eq_abs]
  ring

theorem weighted_flux (δ : ℝ) (ψ : ℝ → ℝ) (z : ℝ × ℝ) :
    spectralFlux (generator δ) ψ z =
      2 * ((ψ 1 - ψ 0) * z.1 * z.2 +
        2 * (ψ 2 - ψ 0) * z.1 ^ 3 * z.2 -
        (δ / 2) * ψ 0 * z.2 ^ 2) := by
  simp [spectralFlux, SpectralEvolutionSystem.coeff,
    SpectralEvolutionSystem.eig, system, generator, Fin.sum_univ_succ]
  ring_nf

theorem flux_eq (δ : ℝ) (z : ℝ × ℝ) :
    infSpectralFlux (generator δ) (fun _ => 1) z = -δ * z.2 ^ 2 := by
  rw [infSpectralFlux_eq_spectralFlux, weighted_flux]
  ring

/-- The pointwise conserved weights of the undamped lifted model are exactly
those assigning the same weight to all three occupied coordinates. -/
theorem conserved_weights_iff (ψ : ℝ → ℝ) :
    (∀ z, spectralFlux (generator 0) ψ z = 0) ↔
      ψ 0 = ψ 1 ∧ ψ 0 = ψ 2 := by
  constructor
  · intro h
    have h1 := h (1, 1)
    have h2 := h (2, 1)
    rw [weighted_flux] at h1 h2
    norm_num at h1 h2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩ z
    rw [weighted_flux]
    rw [← h1, ← h2]
    ring

/-- The lifted coordinates satisfy the modal equations for every classical
solution of the particular Architecture A model above. -/
theorem solution_is_spectral_trajectory
    (δ : ℝ) (sol : (architecture δ).ClassicalSolution) :
    IsSpectralTrajectory (generator δ)
      (fun t => (sol.displacement t, sol.velocity t)) := by
  intro t k
  have heq := sol.equation t
  change (2 : ℝ) • sol.acceleration t +
    (2 * sol.displacement t + 4 * sol.displacement t ^ 3) +
    δ * sol.velocity t = 0 at heq
  have hacc : sol.acceleration t =
      -sol.displacement t - 2 * sol.displacement t ^ 3 -
        (δ / 2) * sol.velocity t := by
    simp only [smul_eq_mul] at heq
    linarith
  fin_cases k
  · simpa [SpectralEvolutionSystem.coeff, system, generator, hacc] using
      sol.velocity_deriv t
  · simpa [SpectralEvolutionSystem.coeff, system, generator] using
      sol.displacement_deriv t
  · convert (sol.displacement_deriv t).pow 2 using 1 <;>
      (simp [SpectralEvolutionSystem.coeff, system, generator]; try ring_nf)
    funext s
    rfl

theorem solution_is_inf_spectral_trajectory
    (δ : ℝ) (sol : (architecture δ).ClassicalSolution) :
    InfIsSpectralTrajectory (generator δ) (fun _ => 1)
      (fun t => (sol.displacement t, sol.velocity t)) := by
  intro t
  have h := universal_spectral_observable_transport (generator δ) (fun _ => 1)
    (solution_is_spectral_trajectory δ sol) t
  simpa only [infSpectralQWeighted_eq_spectralQWeighted,
    infSpectralFlux_eq_spectralFlux] using h

/-- The actual Architecture A energy satisfies the exact nonlinear balance. -/
theorem solution_energy_balance
    (δ : ℝ) (sol : (architecture δ).ClassicalSolution) (t : ℝ) :
    HasDerivAt
      (fun s => (architecture δ).totalEnergy
        (sol.displacement s) (sol.velocity s))
      (-δ * (sol.velocity t) ^ 2) t := by
  have h := solution_is_inf_spectral_trajectory δ sol t
  have henergy :
      (fun s => infSpectralQWeighted system (fun _ => 1)
        (sol.displacement s, sol.velocity s)) =
      (fun s => (architecture δ).totalEnergy
        (sol.displacement s) (sol.velocity s)) :=
    funext (fun s => energy_eq δ _)
  rw [henergy] at h
  simpa only [flux_eq] using h

theorem solution_energy_conserved
    (sol : (architecture 0).ClassicalSolution) (s t : ℝ) :
    (architecture 0).totalEnergy (sol.displacement t) (sol.velocity t) =
      (architecture 0).totalEnergy (sol.displacement s) (sol.velocity s) := by
  have hderiv : ∀ t, HasDerivAt
      (fun r => (architecture 0).totalEnergy (sol.displacement r) (sol.velocity r))
      0 t := by
    intro r
    simpa using solution_energy_balance 0 sol r
  have hanti : Antitone
      (fun r => (architecture 0).totalEnergy (sol.displacement r) (sol.velocity r)) :=
    antitone_of_deriv_nonpos
      (fun r => (hderiv r).differentiableAt)
      (fun r => by rw [(hderiv r).deriv])
  have hmono : Monotone
      (fun r => (architecture 0).totalEnergy (sol.displacement r) (sol.velocity r)) :=
    monotone_of_deriv_nonneg
      (fun r => (hderiv r).differentiableAt)
      (fun r => by rw [(hderiv r).deriv])
  rcases le_total s t with h | h
  · exact le_antisymm (hanti h) (hmono h)
  · exact le_antisymm (hmono h) (hanti h)

/-- Modal velocities of the finite Galerkin family. The constant eigenvalue
is a label: no eigenfunction property is assumed for the family. -/
abbrev galerkinVelocitySystem (n : ℕ) : SpectralEvolutionSystem where
  State := EDP079GalerkinCoefficients n
  Mode := Fin n
  amplitude v k := v k
  eigenvalue _ := 0

/-- For an orthonormal Galerkin family, the physical kinetic energy equals
the weighted spectral energy of its velocity coefficients. -/
theorem galerkin_kinetic_energy
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (horth : edp079GalerkinMassMatrix basis.toGalerkinFamily = 1)
    (ρ₀ : ℝ) (trajectory : EDP079GalerkinTrajectory n) (t : ℝ) :
    (ρ₀ / 2) * (∫ x : ℝ in 0..L,
      (edp079GalerkinFieldT basis.toGalerkinFamily trajectory t x) ^ 2) =
      infSpectralQWeighted (galerkinVelocitySystem n) (fun _ => ρ₀ / 2)
        (trajectory.dVelocity t) := by
  classical
  have hmass :
      edp079GalerkinMassQuadraticForm basis.toGalerkinFamily
          (trajectory.dVelocity t) =
        ∑ k : Fin n, (trajectory.dVelocity t k) ^ 2 := by
    unfold edp079GalerkinMassQuadraticForm
    rw [horth]
    simp [Matrix.one_apply, mul_ite, ite_mul, pow_two]
  rw [infSpectralQWeighted_eq_spectralQWeighted]
  have hphysical :=
    edp079GalerkinApproximation_integral_sq_eq_massQuadraticForm basis
      (trajectory.dVelocity t)
  rw [hmass] at hphysical
  simpa [edp079GalerkinFieldT, SpectralEvolutionSystem.spectralQWeighted,
    SpectralEvolutionSystem.modeEnergy, SpectralEvolutionSystem.coeff,
    galerkinVelocitySystem, Finset.mul_sum] using
    congrArg (fun x : ℝ => (ρ₀ / 2) * x) hphysical

/-- The phase retains displacement as well as velocity, because the projected
acceleration depends on both. The eigenvalue is only a label. -/
abbrev galerkinPhaseVelocitySystem (n : ℕ) : SpectralEvolutionSystem where
  State := EDP079GalerkinState n
  Mode := Fin n
  amplitude state k := state.2 k
  eigenvalue _ := 0

/-- The concrete projected residual is the modal acceleration when the
Galerkin mass matrix is the identity. -/
noncomputable def galerkinPhaseGenerator
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ) :
    AbstractSpectralGenerator (galerkinPhaseVelocitySystem n) where
  rate state k :=
    edp079GalerkinConcreteResidual basis ρ₀ ν γ ε κ c Vprime 0
      state.1 state.2 k

/-- A solution of the actual projected 079 equations satisfies the modal
equations for the velocity observable. -/
theorem galerkin_projected_solution_is_spectral_trajectory
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (horth : edp079GalerkinMassMatrix basis.toGalerkinFamily = 1)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (hρ₀ : ρ₀ ≠ 0) (hVprime : Continuous Vprime)
    (trajectory : EDP079GalerkinTrajectory n)
    (hprojected : EDP079GalerkinTrajectorySystem basis.toGalerkinFamily
      trajectory ρ₀ ν γ ε κ c Vprime) :
    IsSpectralTrajectory (galerkinPhaseGenerator basis ρ₀ ν γ ε κ c Vprime)
      (fun t => (trajectory.d t, trajectory.dVelocity t)) := by
  intro t k
  have hmode :
      ∀ j : Fin n,
        edp079GalerkinModeResidual basis.toGalerkinFamily
          ρ₀ ν γ ε κ c Vprime
          (edp079GalerkinDisplacementField basis (trajectory.d t))
          (edp079GalerkinVelocityField basis (trajectory.dVelocity t))
          (edp079GalerkinApproximation basis.toGalerkinFamily
            (trajectory.dAcceleration t))
          (edp079GalerkinDisplacementFieldX basis (trajectory.d t))
          (edp079GalerkinDisplacementFieldXX basis (trajectory.d t))
          (edp079GalerkinVelocityFieldX basis (trajectory.dVelocity t)) j = 0 := by
    intro j
    exact hprojected t j
  have hmass :=
    edp079GalerkinProjectedSystem_implies_massSystem_of_continuous basis
      ρ₀ ν γ ε κ c Vprime (trajectory.d t) (trajectory.dVelocity t)
      (trajectory.dAcceleration t) 0 hρ₀ hVprime hmode
  have hacc :
      trajectory.dAcceleration t =
        edp079GalerkinConcreteResidual basis ρ₀ ν γ ε κ c Vprime 0
          (trajectory.d t) (trajectory.dVelocity t) := by
    simpa [horth] using hmass
  simpa [SpectralEvolutionSystem.coeff, galerkinPhaseVelocitySystem,
    galerkinPhaseGenerator, hacc] using trajectory.hasDerivAt_dVelocity t k

/-- Full first-order Galerkin phase system: each mode has a displacement
coordinate and a velocity coordinate. The Boolean tag distinguishes them. -/
abbrev galerkinFullPhaseSystem (n : ℕ) : SpectralEvolutionSystem where
  State := EDP079GalerkinState n
  Mode := Fin n × Bool
  amplitude state mode :=
    if mode.2 then state.2 mode.1 else state.1 mode.1
  eigenvalue _ := 0

/-- Generator of the complete first-order Galerkin phase ODE. -/
noncomputable def galerkinFullPhaseGenerator
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ) :
    AbstractSpectralGenerator (galerkinFullPhaseSystem n) where
  rate state mode :=
    if mode.2 then
      (galerkinPhaseGenerator basis ρ₀ ν γ ε κ c Vprime).rate state mode.1
    else
      state.2 mode.1

/-- A solution of the projected Galerkin equations is a spectral trajectory
for both displacement and velocity coordinates of the full phase system. -/
theorem galerkin_projected_solution_is_full_phase_spectral_trajectory
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (horth : edp079GalerkinMassMatrix basis.toGalerkinFamily = 1)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (hρ₀ : ρ₀ ≠ 0) (hVprime : Continuous Vprime)
    (trajectory : EDP079GalerkinTrajectory n)
    (hprojected : EDP079GalerkinTrajectorySystem basis.toGalerkinFamily
      trajectory ρ₀ ν γ ε κ c Vprime) :
    IsSpectralTrajectory
      (galerkinFullPhaseGenerator basis ρ₀ ν γ ε κ c Vprime)
      (fun t => (trajectory.d t, trajectory.dVelocity t)) := by
  intro t mode
  rcases mode with ⟨k, isVelocity⟩
  cases isVelocity
  · change HasDerivAt (fun s => trajectory.d s k)
      (trajectory.dVelocity t k) t
    exact trajectory.hasDerivAt_d t k
  · have hVelocity :=
      galerkin_projected_solution_is_spectral_trajectory
        basis horth ρ₀ ν γ ε κ c Vprime hρ₀ hVprime trajectory hprojected t k
    change HasDerivAt (fun s => trajectory.dVelocity s k)
      ((galerkinPhaseGenerator basis ρ₀ ν γ ε κ c Vprime).rate
        (trajectory.d t, trajectory.dVelocity t) k) t
    exact hVelocity

/-- Resolved full-phase generator for an arbitrary independent Galerkin
family. Unlike `galerkinFullPhaseGenerator`, its velocity rate includes the
inverse mass matrix and does not require an orthonormal family. -/
noncomputable def galerkinFullPhaseResolvedGenerator
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (hL : 0 < L)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ) :
    AbstractSpectralGenerator (galerkinFullPhaseSystem n) where
  rate state mode :=
    if mode.2 then
      (edp079GalerkinConcreteVectorField
        basis hL ρ₀ ν γ ε κ c Vprime 0 state).2 mode.1
    else
      state.2 mode.1

/-- Every global Galerkin trajectory solving the projected residual system
is a spectral trajectory for the resolved first-order phase generator. The
identification uses the mass-system inversion, not an identity-mass shortcut. -/
theorem galerkin_projected_solution_is_full_phase_resolved_spectral_trajectory
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (hL : 0 < L)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (hρ₀ : ρ₀ ≠ 0) (hVprime : Continuous Vprime)
    (trajectory : EDP079GalerkinTrajectory n)
    (hprojected : EDP079GalerkinTrajectorySystem basis.toGalerkinFamily
      trajectory ρ₀ ν γ ε κ c Vprime) :
    IsSpectralTrajectory
      (galerkinFullPhaseResolvedGenerator basis hL ρ₀ ν γ ε κ c Vprime)
      (fun t => (trajectory.d t, trajectory.dVelocity t)) := by
  intro t mode
  rcases mode with ⟨k, isVelocity⟩
  cases isVelocity
  · change HasDerivAt (fun s => trajectory.d s k)
      (trajectory.dVelocity t k) t
    exact trajectory.hasDerivAt_d t k
  · have hmode :
        ∀ j : Fin n,
          edp079GalerkinModeResidual basis.toGalerkinFamily
            ρ₀ ν γ ε κ c Vprime
            (edp079GalerkinDisplacementField basis (trajectory.d t))
            (edp079GalerkinVelocityField basis (trajectory.dVelocity t))
            (edp079GalerkinApproximation basis.toGalerkinFamily
              (trajectory.dAcceleration t))
            (edp079GalerkinDisplacementFieldX basis (trajectory.d t))
            (edp079GalerkinDisplacementFieldXX basis (trajectory.d t))
            (edp079GalerkinVelocityFieldX basis
              (trajectory.dVelocity t)) j = 0 := by
      intro j
      exact hprojected t j
    have hacc :=
      edp079GalerkinProjectedSystem_implies_vectorField_snd_of_continuous
        basis hL ρ₀ ν γ ε κ c Vprime
        (trajectory.d t) (trajectory.dVelocity t)
        (trajectory.dAcceleration t) t hρ₀ hVprime hmode
    have hResidualTime :=
      edp079GalerkinConcreteResidual_time_independent
        basis ρ₀ ν γ ε κ c Vprime t 0
        (trajectory.d t) (trajectory.dVelocity t)
    have hFieldTime :
        (edp079GalerkinConcreteVectorField
          basis hL ρ₀ ν γ ε κ c Vprime t
          (trajectory.d t, trajectory.dVelocity t)).2 =
        (edp079GalerkinConcreteVectorField
          basis hL ρ₀ ν γ ε κ c Vprime 0
          (trajectory.d t, trajectory.dVelocity t)).2 := by
      rw [edp079GalerkinConcreteVectorField_snd,
        edp079GalerkinConcreteVectorField_snd, hResidualTime]
    have hacc0 :
        trajectory.dAcceleration t =
          (edp079GalerkinConcreteVectorField
            basis hL ρ₀ ν γ ε κ c Vprime 0
            (trajectory.d t, trajectory.dVelocity t)).2 := by
      calc
        trajectory.dAcceleration t =
            (edp079GalerkinConcreteVectorField
              basis hL ρ₀ ν γ ε κ c Vprime t
              (trajectory.d t, trajectory.dVelocity t)).2 := hacc
        _ =
            (edp079GalerkinConcreteVectorField
              basis hL ρ₀ ν γ ε κ c Vprime 0
              (trajectory.d t, trajectory.dVelocity t)).2 := hFieldTime
    change HasDerivAt (fun s => trajectory.dVelocity s k)
      ((edp079GalerkinConcreteVectorField
        basis hL ρ₀ ν γ ε κ c Vprime 0
        (trajectory.d t, trajectory.dVelocity t)).2 k) t
    rw [← hacc0]
    exact trajectory.hasDerivAt_dVelocity t k

/-- The universal quadratic-observable transport law instantiated on the
resolved full Galerkin phase system. -/
theorem galerkin_projected_resolved_full_phase_transport
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (hL : 0 < L)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (hρ₀ : ρ₀ ≠ 0) (hVprime : Continuous Vprime)
    (trajectory : EDP079GalerkinTrajectory n)
    (hprojected : EDP079GalerkinTrajectorySystem basis.toGalerkinFamily
      trajectory ρ₀ ν γ ε κ c Vprime)
    (ψ : ℝ → ℝ) (t : ℝ) :
    HasDerivAt
      (fun s =>
        (galerkinFullPhaseSystem n).spectralQWeighted ψ
          (trajectory.d s, trajectory.dVelocity s))
      (spectralFlux
        (galerkinFullPhaseResolvedGenerator basis hL
          ρ₀ ν γ ε κ c Vprime)
        ψ (trajectory.d t, trajectory.dVelocity t)) t :=
  universal_spectral_observable_transport
    (galerkinFullPhaseResolvedGenerator basis hL
      ρ₀ ν γ ε κ c Vprime)
    ψ
    (galerkin_projected_solution_is_full_phase_resolved_spectral_trajectory
      basis hL ρ₀ ν γ ε κ c Vprime hρ₀ hVprime trajectory hprojected)
    t

/-- Exact spectral transport of the physical Galerkin kinetic energy.
This does not identify the potential energy or assert conservation. -/
theorem galerkin_projected_kinetic_balance
    {L : ℝ} {n : ℕ}
    (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (horth : edp079GalerkinMassMatrix basis.toGalerkinFamily = 1)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (hρ₀ : ρ₀ ≠ 0) (hVprime : Continuous Vprime)
    (trajectory : EDP079GalerkinTrajectory n)
    (hprojected : EDP079GalerkinTrajectorySystem basis.toGalerkinFamily
      trajectory ρ₀ ν γ ε κ c Vprime) (t : ℝ) :
    HasDerivAt
      (fun s => (ρ₀ / 2) * (∫ x : ℝ in 0..L,
        (edp079GalerkinFieldT basis.toGalerkinFamily trajectory s x) ^ 2))
      (infSpectralFlux (galerkinPhaseGenerator basis ρ₀ ν γ ε κ c Vprime)
        (fun _ => ρ₀ / 2) (trajectory.d t, trajectory.dVelocity t)) t := by
  have h := universal_spectral_observable_transport
    (galerkinPhaseGenerator basis ρ₀ ν γ ε κ c Vprime) (fun _ => ρ₀ / 2)
    (galerkin_projected_solution_is_spectral_trajectory basis horth
      ρ₀ ν γ ε κ c Vprime hρ₀ hVprime trajectory hprojected) t
  have henergy :
      (fun s => (galerkinPhaseVelocitySystem n).spectralQWeighted
        (fun _ => ρ₀ / 2) (trajectory.d s, trajectory.dVelocity s)) =
      (fun s => (ρ₀ / 2) * (∫ x : ℝ in 0..L,
        (edp079GalerkinFieldT basis.toGalerkinFamily trajectory s x) ^ 2)) := by
    funext s
    rw [galerkin_kinetic_energy basis horth ρ₀ trajectory s,
      infSpectralQWeighted_eq_spectralQWeighted]
    rfl
  rw [henergy] at h
  simpa only [infSpectralFlux_eq_spectralFlux] using h

/-- The two endpoint velocities represent their midpoint through their sum.
Indices are spatial degrees of freedom, not asserted Fourier eigenmodes. -/
abbrev avfMidpointVelocitySystem (N : ℕ) : SpectralEvolutionSystem where
  State := MCDS1DState N × MCDS1DState N
  Mode := Fin N
  amplitude state i := (state.1 + state.2) i
  eigenvalue _ := 0

/-- Effective dissipative rate per AVF step, before multiplication by the
time step. It is not the full AVF evolution field. -/
noncomputable def avfDissipativeGenerator
    {N : ℕ} (ρ₀ γ ν : ℝ) (D2 : MCDS1DState N → MCDS1DState N) :
    AbstractSpectralGenerator (avfMidpointVelocitySystem N) where
  rate state i :=
    -(γ / ρ₀) * (state.1 + state.2) i +
      (2 * ν / ρ₀) *
        (∫ θ : ℝ in 0..1, D2 (edp079AVFVelocityPath state.1 state.2 θ)) i

theorem avf_dissipative_flux
    {N : ℕ} (h ρ₀ γ ν : ℝ) (hρ₀ : ρ₀ ≠ 0)
    (D2 : MCDS1DState N → MCDS1DState N)
    (vNew vOld : MCDS1DState N) :
    spectralFlux (avfDissipativeGenerator ρ₀ γ ν D2)
        (fun _ => ρ₀ * h / 8) (vNew, vOld) =
      -(γ / 4) * mcds079DiscretePairing h (vNew + vOld) (vNew + vOld) +
      (ν / 2) * mcds079DiscretePairing h (vNew + vOld)
        (∫ θ : ℝ in 0..1, D2 (edp079AVFVelocityPath vNew vOld θ)) := by
  classical
  unfold spectralFlux
  rw [Finset.mul_sum]
  calc
    (∑ i : Fin N, 2 * ((ρ₀ * h / 8) * (vNew + vOld) i *
        (avfDissipativeGenerator ρ₀ γ ν D2).rate (vNew, vOld) i)) =
        ∑ i : Fin N,
          (-(γ / 4) * (h * ((vNew + vOld) i * (vNew + vOld) i)) +
          (ν / 2) * (h * ((vNew + vOld) i *
            (∫ θ : ℝ in 0..1, D2 (edp079AVFVelocityPath vNew vOld θ)) i))) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [avfDissipativeGenerator]
      field_simp
      ring
    _ = _ := by
      simp [mcds079DiscretePairing, Finset.sum_add_distrib, Finset.mul_sum]

/-- Exact transport of the complete regularized AVF energy by the effective
dissipative flux; no continuous-time limit or full modal rotation is claimed. -/
theorem avf_total_energy_increment_eq_dissipative_flux
    {N : ℕ}
    (τ h κ c ρ₀ γ ν ε : ℝ) (V Vprime : ℝ → ℝ)
    (D1 D2 D2adj D4 D1adj : MCDS1DState N → MCDS1DState N)
    (uNew uOld vNew vOld : MCDS1DState N)
    (hh : h ≠ 0) (hρ₀ : ρ₀ ≠ 0)
    (hD1 : ∀ u φ (t : ℝ), D1 (u + t • φ) = D1 u + t • D1 φ)
    (hD2 : ∀ u φ (t : ℝ), D2 (u + t • φ) = D2 u + t • D2 φ)
    (hD4 : ∀ u φ (t : ℝ), D4 (u + t • φ) = D4 u + t • D4 φ)
    (hD1adj : IsMCDS079DiscreteAdjoint D1 D1adj)
    (hD2adj : IsMCDS079DiscreteAdjoint D2 D2adj)
    (hD4factor : ∀ u, D4 u = D2adj (D2 u))
    (hV : ∀ s, HasDerivAt V (Vprime s) s)
    (hVprimeContinuous : Continuous Vprime)
    (hD1Continuous : Continuous D1) (hD2Continuous : Continuous D2)
    (hD4Continuous : Continuous D4) (hD1adjContinuous : Continuous D1adj)
    (hD2adjContinuous : Continuous D2adj)
    (hAVF : EDP079NormalizedAVFEvolutionLaw
      τ h κ c ρ₀ γ ν ε Vprime D1 D2 D4 D1adj D2adj
      (uNew, vNew) (uOld, vOld)) :
    edp079DiscreteRegularizedTotalEnergy h κ c ρ₀ ε V D1 D2 uNew vNew -
        edp079DiscreteRegularizedTotalEnergy h κ c ρ₀ ε V D1 D2 uOld vOld =
      τ * spectralFlux (avfDissipativeGenerator ρ₀ γ ν D2)
        (fun _ => ρ₀ * h / 8) (vNew, vOld) := by
  have hbalance :=
    edp079GalerkinAVF_regularizedTotalEnergy_dissipation_identity
      τ h κ c ρ₀ γ ν ε V Vprime D1 D2 D2adj D4 D1adj
      uNew uOld vNew vOld hh hρ₀ hD1 hD2 hD4 hD1adj hD2adj hD4factor
      hV hVprimeContinuous hD1Continuous hD2Continuous hD4Continuous
      hD1adjContinuous hD2adjContinuous hAVF
  rw [avf_dissipative_flux h ρ₀ γ ν hρ₀ D2 vNew vOld]
  linarith

/-- On an admissible dissipative AVF step, the effective spectral flux is
nonpositive and gives the exact decrease of the complete energy. -/
theorem avf_total_energy_contraction
    {N : ℕ}
    (τ h κ c ρ₀ γ ν ε : ℝ) (V Vprime : ℝ → ℝ)
    (D1 D2 D2adj D4 D1adj : MCDS1DState N → MCDS1DState N)
    (uNew uOld vNew vOld : MCDS1DState N)
    (hτ : 0 < τ) (hh : 0 < h) (hρ₀ : 0 < ρ₀)
    (hγ : 0 ≤ γ) (hν : 0 ≤ ν)
    (hD1 : ∀ u φ (t : ℝ), D1 (u + t • φ) = D1 u + t • D1 φ)
    (hD2 : ∀ u φ (t : ℝ), D2 (u + t • φ) = D2 u + t • D2 φ)
    (hD4 : ∀ u φ (t : ℝ), D4 (u + t • φ) = D4 u + t • D4 φ)
    (hD1adj : IsMCDS079DiscreteAdjoint D1 D1adj)
    (hD2adj : IsMCDS079DiscreteAdjoint D2 D2adj)
    (hD4factor : ∀ u, D4 u = D2adj (D2 u))
    (hD2diss : ∀ w, mcds079DiscretePairing h w (D2 w) ≤ 0)
    (hV : ∀ s, HasDerivAt V (Vprime s) s)
    (hVprimeContinuous : Continuous Vprime)
    (hD1Continuous : Continuous D1) (hD2Continuous : Continuous D2)
    (hD4Continuous : Continuous D4) (hD1adjContinuous : Continuous D1adj)
    (hD2adjContinuous : Continuous D2adj)
    (hAVF : EDP079NormalizedAVFEvolutionLaw
      τ h κ c ρ₀ γ ν ε Vprime D1 D2 D4 D1adj D2adj
      (uNew, vNew) (uOld, vOld)) :
    0 ≤ -spectralFlux (avfDissipativeGenerator ρ₀ γ ν D2)
        (fun _ => ρ₀ * h / 8) (vNew, vOld) ∧
      edp079DiscreteRegularizedTotalEnergy h κ c ρ₀ ε V D1 D2 uNew vNew +
          τ * (-spectralFlux (avfDissipativeGenerator ρ₀ γ ν D2)
            (fun _ => ρ₀ * h / 8) (vNew, vOld)) =
        edp079DiscreteRegularizedTotalEnergy h κ c ρ₀ ε V D1 D2 uOld vOld := by
  have hbalance :=
    avf_total_energy_increment_eq_dissipative_flux
      τ h κ c ρ₀ γ ν ε V Vprime D1 D2 D2adj D4 D1adj
      uNew uOld vNew vOld (ne_of_gt hh) (ne_of_gt hρ₀)
      hD1 hD2 hD4 hD1adj hD2adj hD4factor hV hVprimeContinuous
      hD1Continuous hD2Continuous hD4Continuous hD1adjContinuous
      hD2adjContinuous hAVF
  have hmonotone :=
    edp079GalerkinAVF_regularizedTotalEnergy_step_monotone
      τ h κ c ρ₀ γ ν ε V Vprime D1 D2 D2adj D4 D1adj
      uNew uOld vNew vOld hh (le_of_lt hτ) hγ hν (ne_of_gt hρ₀)
      hD1 hD2 hD4 hD1adj hD2adj hD4factor hD2diss hV hVprimeContinuous
      hD1Continuous hD2Continuous hD4Continuous hD1adjContinuous
      hD2adjContinuous hAVF
  have hflux : spectralFlux (avfDissipativeGenerator ρ₀ γ ν D2)
      (fun _ => ρ₀ * h / 8) (vNew, vOld) ≤ 0 := by
    nlinarith
  constructor <;> nlinarith

/-- A continuous linear spatial operator commutes with the AVF average. -/
theorem avf_linear_velocity_average
    {N : ℕ} (D2 : MCDS1DState N →L[ℝ] MCDS1DState N)
    (vNew vOld : MCDS1DState N) :
    (∫ θ : ℝ in 0..1, D2 (edp079AVFVelocityPath vNew vOld θ)) =
      (1 / 2 : ℝ) • D2 (vNew + vOld) := by
  have hpath : Continuous (edp079AVFVelocityPath vNew vOld) := by
    unfold edp079AVFVelocityPath
    exact continuous_const.add (continuous_id.smul continuous_const)
  rw [D2.intervalIntegral_comp_comm (hpath.intervalIntegrable 0 1),
    edp079AVFVelocityPath_integral, D2.map_smul]

/-- Friction and spatial diffusion each have nonpositive weighted flux.
This statement applies to any pair of endpoint velocities. -/
theorem avf_dissipative_flux_components_nonpos
    {N : ℕ} (h γ ν : ℝ)
    (hh : 0 ≤ h) (hγ : 0 ≤ γ) (hν : 0 ≤ ν)
    (D2 : MCDS1DState N →L[ℝ] MCDS1DState N)
    (hD2diss : ∀ w, mcds079DiscretePairing h w (D2 w) ≤ 0)
    (vNew vOld : MCDS1DState N) :
    -(γ / 4) * mcds079DiscretePairing h (vNew + vOld) (vNew + vOld) ≤ 0 ∧
      (ν / 2) * mcds079DiscretePairing h (vNew + vOld)
        (∫ θ : ℝ in 0..1, D2 (edp079AVFVelocityPath vNew vOld θ)) ≤ 0 := by
  have hself :=
    mcds079DiscretePairing_self_nonneg h (vNew + vOld) hh
  have hdiss := hD2diss (vNew + vOld)
  rw [avf_linear_velocity_average D2 vNew vOld, mcds079DiscretePairing_smul_right]
  constructor
  · nlinarith [mul_nonneg hγ hself]
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos hν hdiss]

/-- The effective AVF dissipative field is an unforced spectral law.
The zero conservative part concerns this field only, not the full AVF dynamics. -/
noncomputable def avfDissipativeLaw
    {N : ℕ} (h ρ₀ γ ν : ℝ)
    (hρ₀ : ρ₀ ≠ 0) (hh : 0 ≤ h) (hγ : 0 ≤ γ) (hν : 0 ≤ ν)
    (D2 : MCDS1DState N →L[ℝ] MCDS1DState N)
    (hD2diss : ∀ w, mcds079DiscretePairing h w (D2 w) ≤ 0) :
    ForcedUniversalSpectralPDELaw (avfMidpointVelocitySystem N)
      (fun _ => ρ₀ * h / 8) where
  generator := avfDissipativeGenerator ρ₀ γ ν D2
  conservativePart := fun _ _ => 0
  dissipativePart := (avfDissipativeGenerator ρ₀ γ ν D2).rate
  forcingPart := fun _ _ => 0
  forcingBound := fun _ => 0
  rate_decomp := by intro u k; simp
  conservative_neutral := by intro u; simp
  dissipative_nonpos := by
    intro u
    have hparts := avf_dissipative_flux_components_nonpos h γ ν hh hγ hν
      D2 hD2diss u.1 u.2
    have hflux : spectralFlux (avfDissipativeGenerator ρ₀ γ ν D2)
        (fun _ => ρ₀ * h / 8) u ≤ 0 := by
      rw [avf_dissipative_flux h ρ₀ γ ν hρ₀ D2 u.1 u.2]
      exact add_nonpos hparts.1 hparts.2
    unfold spectralFlux at hflux
    linarith
  forcing_control := by intro u; simp

/-- The law's dissipation is precisely the loss rate in the AVF energy identity. -/
theorem avfDissipativeLaw_dissipation_eq
    {N : ℕ} (h ρ₀ γ ν : ℝ)
    (hρ₀ : ρ₀ ≠ 0) (hh : 0 ≤ h) (hγ : 0 ≤ γ) (hν : 0 ≤ ν)
    (D2 : MCDS1DState N →L[ℝ] MCDS1DState N)
    (hD2diss : ∀ w, mcds079DiscretePairing h w (D2 w) ≤ 0)
    (state : MCDS1DState N × MCDS1DState N) :
    -2 * (∑ k : Fin N, (ρ₀ * h / 8) *
        (avfMidpointVelocitySystem N).coeff state k *
        (avfDissipativeLaw h ρ₀ γ ν hρ₀ hh hγ hν D2 hD2diss).dissipativePart
          state k) =
      -spectralFlux (avfDissipativeGenerator ρ₀ γ ν D2)
        (fun _ => ρ₀ * h / 8) state := by
  simp only [avfDissipativeLaw, spectralFlux]
  ring

/-- The spectral observable is the kinetic energy of the midpoint velocity. -/
theorem avf_midpoint_observable_eq
    {N : ℕ} (h ρ₀ : ℝ) (vNew vOld : MCDS1DState N) :
    (avfMidpointVelocitySystem N).spectralQWeighted
        (fun _ => ρ₀ * h / 8) (vNew, vOld) =
      (ρ₀ / 8) * mcds079DiscretePairing h (vNew + vOld) (vNew + vOld) := by
  simp only [SpectralEvolutionSystem.spectralQWeighted,
    SpectralEvolutionSystem.modeEnergy, SpectralEvolutionSystem.coeff,
    avfMidpointVelocitySystem, mcds079DiscretePairing, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Friction controls the midpoint observable; diffusion can only add
to the energy lost in the AVF step. -/
theorem avf_dissipation_controls_midpoint
    {N : ℕ} (h ρ₀ γ ν : ℝ) (hρ₀ : 0 < ρ₀)
    (hν : 0 ≤ ν)
    (D2 : MCDS1DState N →L[ℝ] MCDS1DState N)
    (hD2diss : ∀ w, mcds079DiscretePairing h w (D2 w) ≤ 0)
    (vNew vOld : MCDS1DState N) :
    (2 * γ / ρ₀) *
        (avfMidpointVelocitySystem N).spectralQWeighted
          (fun _ => ρ₀ * h / 8) (vNew, vOld) ≤
      -spectralFlux (avfDissipativeGenerator ρ₀ γ ν D2)
        (fun _ => ρ₀ * h / 8) (vNew, vOld) := by
  rw [avf_midpoint_observable_eq,
    avf_dissipative_flux h ρ₀ γ ν (ne_of_gt hρ₀) D2,
    avf_linear_velocity_average D2 vNew vOld, mcds079DiscretePairing_smul_right]
  have hdiss := hD2diss (vNew + vOld)
  have hdiff := mul_nonpos_of_nonneg_of_nonpos hν hdiss
  have hcancel : (2 * γ / ρ₀) * (ρ₀ / 8) = γ / 4 := by
    field_simp [ne_of_gt hρ₀]
    ring
  rw [← mul_assoc, hcancel]
  nlinarith

/-- With positive friction, the loss rate vanishes exactly when the midpoint
velocity is zero. This condition alone does not assert an equilibrium. -/
theorem avf_dissipative_flux_eq_zero_iff
    {N : ℕ} (h ρ₀ γ ν : ℝ)
    (hh : 0 < h) (hρ₀ : 0 < ρ₀) (hγ : 0 < γ) (hν : 0 ≤ ν)
    (D2 : MCDS1DState N →L[ℝ] MCDS1DState N)
    (hD2diss : ∀ w, mcds079DiscretePairing h w (D2 w) ≤ 0)
    (vNew vOld : MCDS1DState N) :
    spectralFlux (avfDissipativeGenerator ρ₀ γ ν D2)
        (fun _ => ρ₀ * h / 8) (vNew, vOld) = 0 ↔
      vNew + vOld = 0 := by
  constructor
  · intro hflux
    have hQnonneg : 0 ≤ (avfMidpointVelocitySystem N).spectralQWeighted
        (fun _ => ρ₀ * h / 8) (vNew, vOld) := by
      rw [avf_midpoint_observable_eq]
      exact mul_nonneg (by positivity)
        (mcds079DiscretePairing_self_nonneg h (vNew + vOld) hh.le)
    have hbound := avf_dissipation_controls_midpoint h ρ₀ γ ν hρ₀ hν
      D2 hD2diss vNew vOld
    have hcoef : 0 < 2 * γ / ρ₀ := by positivity
    have hQzero : (avfMidpointVelocitySystem N).spectralQWeighted
        (fun _ => ρ₀ * h / 8) (vNew, vOld) = 0 := by
      rw [hflux] at hbound
      nlinarith
    have hweight : ∀ k : Fin N, 0 <
        (fun _ : ℝ => ρ₀ * h / 8) ((avfMidpointVelocitySystem N).eig k) := by
      intro k
      positivity
    have hcoeff :=
      (spectralQWeighted_eq_zero_iff_coeff_eq_zero
        (avfMidpointVelocitySystem N) (fun _ => ρ₀ * h / 8)
        hweight (vNew, vOld)).mp hQzero
    ext k
    simpa [SpectralEvolutionSystem.coeff, avfMidpointVelocitySystem] using hcoeff k
  · intro hzero
    rw [avf_dissipative_flux h ρ₀ γ ν (ne_of_gt hρ₀) D2]
    simp [hzero, mcds079DiscretePairing]

/-- The kinetic increment left after removing dissipation is exactly the
opposite of the variational and regularization work along the AVF step. -/
theorem avf_conservative_transfer
    {N : ℕ}
    (τ h κ c ρ₀ γ ν ε : ℝ) (V Vprime : ℝ → ℝ)
    (D1 D2 D2adj D4 D1adj : MCDS1DState N → MCDS1DState N)
    (uNew uOld vNew vOld : MCDS1DState N)
    (hh : h ≠ 0) (hρ₀ : ρ₀ ≠ 0)
    (hD1 : ∀ u φ (t : ℝ), D1 (u + t • φ) = D1 u + t • D1 φ)
    (hD2 : ∀ u φ (t : ℝ), D2 (u + t • φ) = D2 u + t • D2 φ)
    (hD4 : ∀ u φ (t : ℝ), D4 (u + t • φ) = D4 u + t • D4 φ)
    (hD1adj : IsMCDS079DiscreteAdjoint D1 D1adj)
    (hD2adj : IsMCDS079DiscreteAdjoint D2 D2adj)
    (hD4factor : ∀ u, D4 u = D2adj (D2 u))
    (hV : ∀ s, HasDerivAt V (Vprime s) s)
    (hVprimeContinuous : Continuous Vprime)
    (hD1Continuous : Continuous D1) (hD2Continuous : Continuous D2)
    (hD4Continuous : Continuous D4) (hD1adjContinuous : Continuous D1adj)
    (hD2adjContinuous : Continuous D2adj)
    (hAVF : EDP079NormalizedAVFEvolutionLaw
      τ h κ c ρ₀ γ ν ε Vprime D1 D2 D4 D1adj D2adj
      (uNew, vNew) (uOld, vOld)) :
    (edp079DiscreteKineticEnergy h ρ₀ vNew -
        edp079DiscreteKineticEnergy h ρ₀ vOld -
        τ * spectralFlux (avfDissipativeGenerator ρ₀ γ ν D2)
          (fun _ => ρ₀ * h / 8) (vNew, vOld)) +
      (∫ θ : ℝ in 0..1, mcds079DiscretePairing 1
        (F079Discrete h κ c Vprime D1 D2 D1adj D2adj
          (uOld + θ • (uNew - uOld))) (uNew - uOld)) +
      ε * mcds079DiscretePairing h
        (D4 (uOld + (1 / 2 : ℝ) • (uNew - uOld))) (uNew - uOld) = 0 := by
  have hF := F079Discrete_continuous h κ c Vprime D1 D2 D1adj D2adj
    hVprimeContinuous hD1Continuous hD2Continuous hD1adjContinuous hD2adjContinuous
  have hu : Continuous (fun θ : ℝ => uOld + θ • (uNew - uOld)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hpair : Continuous (fun θ : ℝ =>
      mcds079DiscretePairing 1
        (F079Discrete h κ c Vprime D1 D2 D1adj D2adj
          (uOld + θ • (uNew - uOld))) (uNew - uOld)) := by
    simp_rw [mcds079DiscretePairing_eq_mul_inner]
    exact continuous_const.mul ((hF.comp hu).inner continuous_const)
  have hinc := edp079GalerkinAVF_regularizedTotalEnergy_increment
    h κ c ρ₀ ε V Vprime D1 D2 D2adj D4 D1adj uNew uOld vNew vOld
    hD1 hD2 hD1adj hD2adj hD4factor hV (hpair.intervalIntegrable 0 1)
  have hbalance := avf_total_energy_increment_eq_dissipative_flux
    τ h κ c ρ₀ γ ν ε V Vprime D1 D2 D2adj D4 D1adj uNew uOld vNew vOld
    hh hρ₀ hD1 hD2 hD4 hD1adj hD2adj hD4factor hV hVprimeContinuous
    hD1Continuous hD2Continuous hD4Continuous hD1adjContinuous hD2adjContinuous hAVF
  have hkin := edp079GalerkinAVF_kinetic_increment h ρ₀ vNew vOld
  linarith

/-- A one-degree-of-freedom check with unit damping and diffusion. It checks
the flux algebra for chosen endpoints, not existence of an AVF trajectory. -/
example :
    let w : MCDS1DState 1 := EuclideanSpace.single 0 (2 : ℝ)
    let D2 : MCDS1DState 1 →L[ℝ] MCDS1DState 1 := -ContinuousLinearMap.id ℝ _
    (avfMidpointVelocitySystem 1).spectralQWeighted
        (fun _ => (1 : ℝ) / 8) (0, w) = 1 / 2 ∧
      -((1 : ℝ) / 4) * mcds079DiscretePairing 1 w w = -1 ∧
      ((1 : ℝ) / 2) * mcds079DiscretePairing 1 w
        (∫ θ : ℝ in 0..1, D2 (edp079AVFVelocityPath 0 w θ)) = -1 ∧
      spectralFlux (avfDissipativeGenerator 1 1 1 D2)
        (fun _ => (1 : ℝ) / 8) (0, w) = -2 := by
  dsimp only
  let w : MCDS1DState 1 := EuclideanSpace.single 0 (2 : ℝ)
  let D2 : MCDS1DState 1 →L[ℝ] MCDS1DState 1 := -ContinuousLinearMap.id ℝ _
  change (avfMidpointVelocitySystem 1).spectralQWeighted
      (fun _ => (1 : ℝ) / 8) (0, w) = 1 / 2 ∧
    -((1 : ℝ) / 4) * mcds079DiscretePairing 1 w w = -1 ∧
    ((1 : ℝ) / 2) * mcds079DiscretePairing 1 w
      (∫ θ : ℝ in 0..1, D2 (edp079AVFVelocityPath 0 w θ)) = -1 ∧
    spectralFlux (avfDissipativeGenerator 1 1 1 D2)
      (fun _ => (1 : ℝ) / 8) (0, w) = -2
  have hpair : mcds079DiscretePairing 1 w w = 4 := by
    norm_num [mcds079DiscretePairing, w, Fin.sum_univ_one, PiLp.single_apply]
  have hD2 : D2 w = -w := by simp [D2]
  have hpairD2 : mcds079DiscretePairing 1 w (D2 w) = -4 := by
    rw [hD2, mcds079DiscretePairing_neg_right, hpair]
  have havg : (∫ θ : ℝ in 0..1, D2 (edp079AVFVelocityPath 0 w θ)) =
      (1 / 2 : ℝ) • D2 w := by
    simpa using avf_linear_velocity_average D2 0 w
  have hflux := avf_dissipative_flux 1 1 1 1 (by norm_num) D2 0 w
  have hQ := avf_midpoint_observable_eq 1 1 (0 : MCDS1DState 1) w
  simp only [zero_add] at hflux hQ
  rw [havg, mcds079DiscretePairing_smul_right, hpair, hpairD2] at hflux
  rw [hpair] at hQ
  rw [havg, mcds079DiscretePairing_smul_right, hpairD2]
  constructor
  · norm_num at hQ ⊢
    exact hQ
  constructor
  · norm_num [hpair]
  constructor
  · norm_num
  · norm_num at hflux ⊢
    exact hflux

/-- A damped one-dimensional harmonic AVF step checks both the conservative
exchange and the two dissipative contributions. This scalar model is not
claimed here to be an instantiated solution of the full 079 scheme. -/
example :
    let vNew : MCDS1DState 1 := EuclideanSpace.single 0 (-(2 : ℝ) / 9)
    let vOld : MCDS1DState 1 := EuclideanSpace.single 0 (2 : ℝ)
    let D2 : MCDS1DState 1 →L[ℝ] MCDS1DState 1 := -ContinuousLinearMap.id ℝ _
    (8 : ℝ) / 9 = (-(2 : ℝ) / 9 + 2) / 2 ∧
      -(2 : ℝ) / 9 - 2 = -(8 / 9) / 2 - (-(2 : ℝ) / 9 + 2) ∧
      spectralFlux (avfDissipativeGenerator 1 1 1 D2)
        (fun _ => (1 : ℝ) / 8) (vNew, vOld) = -128 / 81 ∧
      (edp079DiscreteKineticEnergy 1 1 vNew -
          edp079DiscreteKineticEnergy 1 1 vOld -
          spectralFlux (avfDissipativeGenerator 1 1 1 D2)
            (fun _ => (1 : ℝ) / 8) (vNew, vOld)) +
        ((8 : ℝ) / 9) ^ 2 / 2 = 0 := by
  dsimp only
  let vNew : MCDS1DState 1 := EuclideanSpace.single 0 (-(2 : ℝ) / 9)
  let vOld : MCDS1DState 1 := EuclideanSpace.single 0 (2 : ℝ)
  let D2 : MCDS1DState 1 →L[ℝ] MCDS1DState 1 := -ContinuousLinearMap.id ℝ _
  change (8 : ℝ) / 9 = (-(2 : ℝ) / 9 + 2) / 2 ∧
    -(2 : ℝ) / 9 - 2 = -(8 / 9) / 2 - (-(2 : ℝ) / 9 + 2) ∧
    spectralFlux (avfDissipativeGenerator 1 1 1 D2)
      (fun _ => (1 : ℝ) / 8) (vNew, vOld) = -128 / 81 ∧
    (edp079DiscreteKineticEnergy 1 1 vNew -
        edp079DiscreteKineticEnergy 1 1 vOld -
        spectralFlux (avfDissipativeGenerator 1 1 1 D2)
          (fun _ => (1 : ℝ) / 8) (vNew, vOld)) +
      ((8 : ℝ) / 9) ^ 2 / 2 = 0
  have hpair : mcds079DiscretePairing 1 (vNew + vOld) (vNew + vOld) = 256 / 81 := by
    norm_num [mcds079DiscretePairing, vNew, vOld, Fin.sum_univ_one, PiLp.single_apply]
  have hD2 : D2 (vNew + vOld) = -(vNew + vOld) := by simp [D2]
  have hflux : spectralFlux (avfDissipativeGenerator 1 1 1 D2)
      (fun _ => (1 : ℝ) / 8) (vNew, vOld) = -128 / 81 := by
    have hformula := avf_dissipative_flux 1 1 1 1 (by norm_num) D2 vNew vOld
    simp only [one_mul] at hformula
    rw [hformula, avf_linear_velocity_average D2, mcds079DiscretePairing_smul_right,
      hD2, mcds079DiscretePairing_neg_right, hpair]
    norm_num
  have hnew : edp079DiscreteKineticEnergy 1 1 vNew = 2 / 81 := by
    norm_num [edp079DiscreteKineticEnergy, mcds079DiscretePairing, vNew,
      Fin.sum_univ_one, PiLp.single_apply]
  have hold : edp079DiscreteKineticEnergy 1 1 vOld = 2 := by
    norm_num [edp079DiscreteKineticEnergy, mcds079DiscretePairing, vOld,
      Fin.sum_univ_one, PiLp.single_apply]
  rw [hflux, hnew, hold]
  norm_num

/-- Exact exchange between kinetic energy and the 079 potential plus
regularization, after removing the dissipative AVF flux. -/
theorem avf_kinetic_potential_exchange
    {N : ℕ}
    (τ h κ c ρ₀ γ ν ε : ℝ) (V Vprime : ℝ → ℝ)
    (D1 D2 D2adj D4 D1adj : MCDS1DState N → MCDS1DState N)
    (uNew uOld vNew vOld : MCDS1DState N)
    (hh : h ≠ 0) (hρ₀ : ρ₀ ≠ 0)
    (hD1 : ∀ u φ (t : ℝ), D1 (u + t • φ) = D1 u + t • D1 φ)
    (hD2 : ∀ u φ (t : ℝ), D2 (u + t • φ) = D2 u + t • D2 φ)
    (hD4 : ∀ u φ (t : ℝ), D4 (u + t • φ) = D4 u + t • D4 φ)
    (hD1adj : IsMCDS079DiscreteAdjoint D1 D1adj)
    (hD2adj : IsMCDS079DiscreteAdjoint D2 D2adj)
    (hD4factor : ∀ u, D4 u = D2adj (D2 u))
    (hV : ∀ s, HasDerivAt V (Vprime s) s)
    (hVprimeContinuous : Continuous Vprime)
    (hD1Continuous : Continuous D1) (hD2Continuous : Continuous D2)
    (hD4Continuous : Continuous D4) (hD1adjContinuous : Continuous D1adj)
    (hD2adjContinuous : Continuous D2adj)
    (hAVF : EDP079NormalizedAVFEvolutionLaw
      τ h κ c ρ₀ γ ν ε Vprime D1 D2 D4 D1adj D2adj
      (uNew, vNew) (uOld, vOld)) :
    (edp079DiscreteKineticEnergy h ρ₀ vNew -
        edp079DiscreteKineticEnergy h ρ₀ vOld -
        τ * spectralFlux (avfDissipativeGenerator ρ₀ γ ν D2)
          (fun _ => ρ₀ * h / 8) (vNew, vOld)) +
      (V079Discrete h κ c V D1 D2 uNew -
        V079Discrete h κ c V D1 D2 uOld) +
      (edp079DiscreteRegularizationEnergy h ε D2 uNew -
        edp079DiscreteRegularizationEnergy h ε D2 uOld) = 0 := by
  have hbalance := avf_total_energy_increment_eq_dissipative_flux
    τ h κ c ρ₀ γ ν ε V Vprime D1 D2 D2adj D4 D1adj uNew uOld vNew vOld
    hh hρ₀ hD1 hD2 hD4 hD1adj hD2adj hD4factor hV hVprimeContinuous
    hD1Continuous hD2Continuous hD4Continuous hD1adjContinuous hD2adjContinuous hAVF
  rw [edp079DiscreteRegularizedTotalEnergy_eq,
    edp079DiscreteRegularizedTotalEnergy_eq] at hbalance
  linarith

/-- Two quadratic oscillators, each represented by its position-energy and
velocity coordinates. These labels are not claimed to be 079 Fourier modes. -/
abbrev twoModeQuadraticSystem (ω : Fin 2 → ℝ) : SpectralEvolutionSystem where
  State := (Fin 2 → ℝ) × (Fin 2 → ℝ)
  Mode := Fin 2 × Bool
  amplitude state k := if k.2 then state.2 k.1 else ω k.1 * state.1 k.1
  eigenvalue k := (ω k.1) ^ 2

/-- Conservative oscillator rotation in the lifted energy coordinates. -/
def twoModeRotationGenerator (ω : Fin 2 → ℝ) :
    AbstractSpectralGenerator (twoModeQuadraticSystem ω) where
  rate state k :=
    if k.2 then -(ω k.1) ^ 2 * state.1 k.1 else ω k.1 * state.2 k.1

/-- Each physical oscillator has zero net conservative flux: its two
coordinates exchange energy rather than vanish separately. -/
theorem twoMode_rotation_neutral_per_mode
    (ω : Fin 2 → ℝ) (state : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (k : Fin 2) :
    (∑ b : Bool, (1 / 2 : ℝ) *
      (twoModeQuadraticSystem ω).coeff state (k, b) *
      (twoModeRotationGenerator ω).rate state (k, b)) = 0 := by
  simp [SpectralEvolutionSystem.coeff, twoModeQuadraticSystem,
    twoModeRotationGenerator]
  ring

theorem twoMode_rotation_flux_zero
    (ω : Fin 2 → ℝ) (state : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    spectralFlux (twoModeRotationGenerator ω) (fun _ => (1 / 2 : ℝ)) state = 0 := by
  unfold spectralFlux
  rw [Fintype.sum_prod_type]
  simp only [twoMode_rotation_neutral_per_mode, Finset.sum_const_zero, mul_zero]

/-- The same oscillator rotation with diagonal velocity damping. -/
def twoModeDampedGenerator (ω : Fin 2 → ℝ) (δ : ℝ) :
    AbstractSpectralGenerator (twoModeQuadraticSystem ω) where
  rate state k :=
    if k.2 then -(ω k.1) ^ 2 * state.1 k.1 - δ * state.2 k.1
    else ω k.1 * state.2 k.1

/-- Projection onto the second spatial coordinate in the finite 079 example. -/
noncomputable def twoMode079Projection (u : MCDS1DState 2) : MCDS1DState 2 :=
  EuclideanSpace.single 1 (u 1)

/-- For a quadratic local potential and a diagonal gradient operator, the
actual normalized 079 phase field induces the two-mode damped generator.
This identifies fields; it does not assert existence of an AVF step. -/
theorem twoMode079_phaseField_agrees
    (γ ν : ℝ) (u v : MCDS1DState 2) (k : Fin 2) :
    let field := edp079NormalizedPhaseField 1 3 0 1 γ ν 0 id
      twoMode079Projection (fun w => -w) id twoMode079Projection (fun w => -w) (u, v)
    let state : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (fun i => u i, fun i => v i)
    field.1 k = v k ∧
      field.2 k = (twoModeDampedGenerator ![1, 2] (γ + ν)).rate state (k, true) ∧
      (![1, 2] : Fin 2 → ℝ) k * field.1 k =
        (twoModeDampedGenerator ![1, 2] (γ + ν)).rate state (k, false) := by
  dsimp only
  fin_cases k <;>
    simp [edp079NormalizedPhaseField, edp079NormalizedVariationalForce,
      F079Discrete_apply, twoMode079Projection, twoModeDampedGenerator] <;>
    ring

/-- The quadratic observable in the two-mode model is the physical kinetic
plus potential energy of this particular finite 079 system. -/
theorem twoMode079_energy_eq (u v : MCDS1DState 2) :
    (twoModeQuadraticSystem ![1, 2]).spectralQWeighted
        (fun _ => (1 / 2 : ℝ)) (fun i => u i, fun i => v i) =
      edp079DiscreteKineticEnergy 1 1 v +
        V079Discrete 1 3 0 (fun x => x ^ 2 / 2)
          twoMode079Projection (fun w => -w) u := by
  rw [V079Discrete_eq_sum]
  unfold SpectralEvolutionSystem.spectralQWeighted
  rw [Fintype.sum_prod_type]
  simp [SpectralEvolutionSystem.modeEnergy, SpectralEvolutionSystem.coeff,
    edp079DiscreteKineticEnergy, mcds079DiscretePairing,
    twoMode079Projection, Fin.sum_univ_two]
  ring

/-- In the first mode the two conservative contributions are nonzero and
opposite, so neutrality is an energy exchange rather than a zero field. -/
example :
    let ω : Fin 2 → ℝ := ![1, 2]
    let state : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![4 / 9, 1 / 3], ![8 / 9, 2 / 3])
    (1 / 2 : ℝ) * (twoModeQuadraticSystem ω).coeff state (0, false) *
        (twoModeRotationGenerator ω).rate state (0, false) = 16 / 81 ∧
      (1 / 2 : ℝ) * (twoModeQuadraticSystem ω).coeff state (0, true) *
        (twoModeRotationGenerator ω).rate state (0, true) = -16 / 81 := by
  norm_num [SpectralEvolutionSystem.coeff, twoModeQuadraticSystem, twoModeRotationGenerator]

/-- Two nonzero-frequency oscillators satisfy a midpoint step with damping 2.
The conservative flux is neutral and the complete quadratic energy loss is
the dissipative spectral flux. This is a finite model, not the full 079 AVF law. -/
example :
    let ω : Fin 2 → ℝ := ![1, 2]
    let qOld : Fin 2 → ℝ := ![0, 0]
    let qNew : Fin 2 → ℝ := ![8 / 9, 2 / 3]
    let vOld : Fin 2 → ℝ := ![2, 2]
    let vNew : Fin 2 → ℝ := ![-2 / 9, -2 / 3]
    let mid : (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
      (fun k => (qNew k + qOld k) / 2, fun k => (vNew k + vOld k) / 2)
    (∀ k, qNew k - qOld k = (vNew k + vOld k) / 2 ∧
      vNew k - vOld k = -(ω k) ^ 2 * ((qNew k + qOld k) / 2) -
        2 * ((vNew k + vOld k) / 2)) ∧
    spectralFlux (twoModeRotationGenerator ω) (fun _ => (1 / 2 : ℝ)) mid = 0 ∧
    spectralFlux (twoModeDampedGenerator ω 2) (fun _ => (1 / 2 : ℝ)) mid =
      -200 / 81 ∧
    (twoModeQuadraticSystem ω).spectralQWeighted
        (fun _ => (1 / 2 : ℝ)) (qNew, vNew) -
      (twoModeQuadraticSystem ω).spectralQWeighted
        (fun _ => (1 / 2 : ℝ)) (qOld, vOld) = -200 / 81 := by
  dsimp only
  constructor
  · intro k
    fin_cases k <;> norm_num
  constructor
  · exact twoMode_rotation_flux_zero _ _
  constructor
  · unfold spectralFlux
    rw [Fintype.sum_prod_type]
    norm_num [twoModeDampedGenerator, SpectralEvolutionSystem.coeff,
      twoModeQuadraticSystem, Fintype.sum_bool, Fin.sum_univ_two]
  · unfold SpectralEvolutionSystem.spectralQWeighted
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    norm_num [SpectralEvolutionSystem.modeEnergy, SpectralEvolutionSystem.coeff,
      twoModeQuadraticSystem, Fintype.sum_bool, Fin.sum_univ_two]

/-- The particular two-coordinate 079 phase field is linear. -/
noncomputable def twoMode079PhaseLinear :
    MCDS079PhaseState 2 →ₗ[ℝ] MCDS079PhaseState 2 where
  toFun := edp079NormalizedPhaseField 1 3 0 1 1 1 0 id
    twoMode079Projection (fun w => -w) id twoMode079Projection (fun w => -w)
  map_add' := by
    intro x y
    apply Prod.ext
    · simp [edp079NormalizedPhaseField]
    · ext k
      fin_cases k <;>
        simp [edp079NormalizedPhaseField, edp079NormalizedVariationalForce,
          F079Discrete_apply, twoMode079Projection] <;> ring
  map_smul' := by
    intro a x
    apply Prod.ext
    · simp [edp079NormalizedPhaseField]
    · ext k
      fin_cases k <;>
        simp [edp079NormalizedPhaseField, edp079NormalizedVariationalForce,
          F079Discrete_apply, twoMode079Projection] <;> ring

/-- The AVF average of a continuous linear field is its midpoint value. -/
theorem linear_avf_average
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : E →L[ℝ] E) (xNew xOld : E) :
    avfStateAverage L xNew xOld = L ((1 / 2 : ℝ) • (xNew + xOld)) := by
  unfold avfStateAverage
  have hpath : Continuous (fun θ : ℝ => xOld + θ • (xNew - xOld)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  rw [L.intervalIntegral_comp_comm (hpath.intervalIntegrable 0 1)]
  congr 1
  have hconst : IntervalIntegrable (fun _ : ℝ => xOld) MeasureTheory.volume 0 1 :=
    intervalIntegrable_const
  have hlinear : IntervalIntegrable (fun θ : ℝ => θ • (xNew - xOld))
      MeasureTheory.volume 0 1 :=
    (continuous_id.smul continuous_const).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hconst hlinear,
    intervalIntegral.integral_smul_const]
  simp
  module

/-- The numerical two-mode midpoint step above satisfies the actual
normalized 079 AVF law, not just its coordinate equations. -/
theorem twoMode079_example_is_avf :
    EDP079NormalizedAVFEvolutionLaw 1 1 3 0 1 1 1 0 id
      twoMode079Projection (fun w => -w) id twoMode079Projection (fun w => -w)
      (WithLp.toLp 2 ![(8 : ℝ) / 9, 2 / 3], WithLp.toLp 2 ![-(2 : ℝ) / 9, -2 / 3])
      (0, WithLp.toLp 2 ![(2 : ℝ), 2]) := by
  change _ - _ = (1 : ℝ) • avfStateAverage
    twoMode079PhaseLinear.toContinuousLinearMap _ _
  rw [linear_avf_average]
  apply Prod.ext
  · ext k
    fin_cases k <;>
      norm_num [twoMode079PhaseLinear, edp079NormalizedPhaseField]
  · ext k
    fin_cases k <;>
      norm_num [twoMode079PhaseLinear, edp079NormalizedPhaseField,
        edp079NormalizedVariationalForce, F079Discrete_apply, twoMode079Projection]

/-- The two channels at each spatial index are displacement increment and
discrete force. They are power ports, not asserted Fourier eigenmodes. -/
abbrev avfExchangeSystem (N : ℕ) : SpectralEvolutionSystem where
  State := MCDS1DState N × MCDS1DState N
  Mode := Fin N × Bool
  amplitude state k := if k.2 then state.2 k.1 else state.1 k.1
  eigenvalue _ := 0

/-- Auxiliary skew exchange of the two power-port coordinates. -/
def avfExchangeRotation (N : ℕ) : AbstractSpectralGenerator (avfExchangeSystem N) where
  rate state k := if k.2 then -state.1 k.1 else state.2 k.1

theorem avf_exchange_neutral_per_index
    {N : ℕ} (state : MCDS1DState N × MCDS1DState N) (i : Fin N) :
    (∑ b : Bool, (1 / 2 : ℝ) *
      (avfExchangeSystem N).coeff state (i, b) *
      (avfExchangeRotation N).rate state (i, b)) = 0 := by
  simp [SpectralEvolutionSystem.coeff, avfExchangeSystem, avfExchangeRotation]
  ring

theorem avf_exchange_rotation_flux_zero
    {N : ℕ} (state : MCDS1DState N × MCDS1DState N) :
    spectralFlux (avfExchangeRotation N) (fun _ => (1 / 2 : ℝ)) state = 0 := by
  unfold spectralFlux
  rw [Fintype.sum_prod_type]
  simp only [avf_exchange_neutral_per_index, Finset.sum_const_zero, mul_zero]

theorem avf_exchange_positive_work
    {N : ℕ} (state : MCDS1DState N × MCDS1DState N) :
    2 * (∑ i : Fin N, (1 / 2 : ℝ) *
      (avfExchangeSystem N).coeff state (i, false) *
      (avfExchangeRotation N).rate state (i, false)) =
      ∑ i : Fin N, state.1 i * state.2 i := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [SpectralEvolutionSystem.coeff, avfExchangeSystem, avfExchangeRotation]
  ring

/-- AVF discrete gradient of the full 079 potential and regularization.
The spatial weight is included in this force. -/
noncomputable def avfDiscreteConservativeForce
    {N : ℕ} (h κ c ε : ℝ) (Vprime : ℝ → ℝ)
    (D1 D2 D4 D1adj D2adj : MCDS1DState N → MCDS1DState N)
    (uNew uOld : MCDS1DState N) : MCDS1DState N :=
  (∫ θ : ℝ in 0..1, F079Discrete h κ c Vprime D1 D2 D1adj D2adj
    (edp079AVFDisplacementPath uNew uOld θ)) +
    (h * ε) • D4 (uOld + (1 / 2 : ℝ) • (uNew - uOld))

/-- The conservative force's indexed work is exactly the change of the
physical potential and regularization energy, without dividing by the step. -/
theorem avf_discrete_force_work
    {N : ℕ} (h κ c ε : ℝ) (V Vprime : ℝ → ℝ)
    (D1 D2 D2adj D4 D1adj : MCDS1DState N → MCDS1DState N)
    (uNew uOld : MCDS1DState N)
    (hD1 : ∀ u φ (t : ℝ), D1 (u + t • φ) = D1 u + t • D1 φ)
    (hD2 : ∀ u φ (t : ℝ), D2 (u + t • φ) = D2 u + t • D2 φ)
    (hD1adj : IsMCDS079DiscreteAdjoint D1 D1adj)
    (hD2adj : IsMCDS079DiscreteAdjoint D2 D2adj)
    (hD4factor : ∀ u, D4 u = D2adj (D2 u))
    (hV : ∀ s, HasDerivAt V (Vprime s) s)
    (hVprimeContinuous : Continuous Vprime)
    (hD1Continuous : Continuous D1) (hD2Continuous : Continuous D2)
    (hD1adjContinuous : Continuous D1adj) (hD2adjContinuous : Continuous D2adj) :
    (V079Discrete h κ c V D1 D2 uNew - V079Discrete h κ c V D1 D2 uOld) +
      (edp079DiscreteRegularizationEnergy h ε D2 uNew -
        edp079DiscreteRegularizationEnergy h ε D2 uOld) =
      ∑ i : Fin N, (uNew - uOld) i *
        avfDiscreteConservativeForce h κ c ε Vprime D1 D2 D4 D1adj D2adj
          uNew uOld i := by
  let du : MCDS1DState N := uNew - uOld
  let f : ℝ → MCDS1DState N := fun θ =>
    F079Discrete h κ c Vprime D1 D2 D1adj D2adj
      (edp079AVFDisplacementPath uNew uOld θ)
  let d4 : MCDS1DState N := D4 (uOld + (1 / 2 : ℝ) • du)
  have hpath : Continuous (edp079AVFDisplacementPath uNew uOld) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hF := F079Discrete_continuous h κ c Vprime D1 D2 D1adj D2adj
    hVprimeContinuous hD1Continuous hD2Continuous hD1adjContinuous hD2adjContinuous
  have hfcont : Continuous f := hF.comp hpath
  have hfint : IntervalIntegrable f MeasureTheory.volume 0 1 :=
    hfcont.intervalIntegrable 0 1
  have hpaircont : Continuous (fun θ : ℝ => mcds079DiscretePairing 1 (f θ) du) := by
    simp_rw [mcds079DiscretePairing_eq_mul_inner]
    exact continuous_const.mul (hfcont.inner continuous_const)
  have hpot := edp079GalerkinAVF_energy_increment h κ c V Vprime D1 D2
    D1adj D2adj uNew uOld hD1 hD2 hD1adj hD2adj hV
    (hpaircont.intervalIntegrable 0 1)
  have hreg := edp079DiscreteRegularizationEnergy_increment_eq_biharmonic_work
    h ε D2 D2adj D4 uNew uOld hD2 hD2adj hD4factor
  have hsymm (x y : MCDS1DState N) :
      mcds079DiscretePairing 1 x y = mcds079DiscretePairing 1 y x := by
    unfold mcds079DiscretePairing
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have havg : (∫ θ : ℝ in 0..1, mcds079DiscretePairing 1 (f θ) du) =
      mcds079DiscretePairing 1 du (∫ θ : ℝ in 0..1, f θ) := by
    rw [mcds079DiscretePairing_intervalIntegral_comm 1 du f hfint]
    apply intervalIntegral.integral_congr
    intro θ _
    exact hsymm _ _
  have hforce :
      mcds079DiscretePairing 1 du ((∫ θ : ℝ in 0..1, f θ) + (h * ε) • d4) =
        mcds079DiscretePairing 1 du (∫ θ : ℝ in 0..1, f θ) +
          ε * mcds079DiscretePairing h d4 du := by
    rw [mcds079DiscretePairing_add_right, mcds079DiscretePairing_smul_right]
    unfold mcds079DiscretePairing
    have hsum : (∑ i : Fin N, du i * d4 i) = ∑ i : Fin N, d4 i * du i := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hsum]
    ring
  have hwork :
      (V079Discrete h κ c V D1 D2 uNew - V079Discrete h κ c V D1 D2 uOld) +
        (edp079DiscreteRegularizationEnergy h ε D2 uNew -
          edp079DiscreteRegularizationEnergy h ε D2 uOld) =
        mcds079DiscretePairing 1 du ((∫ θ : ℝ in 0..1, f θ) + (h * ε) • d4) := by
    rw [hforce, hpot, hreg]
    exact congrArg (fun x : ℝ => x + ε * mcds079DiscretePairing h d4 du) havg
  simpa only [mcds079DiscretePairing, one_mul, du, f, d4,
    avfDiscreteConservativeForce] using hwork

/-- Exact 079 step balance in terms of neutral indexed exchange and the
effective dissipative flux. The exchange ports do not assert Fourier modes. -/
theorem avf_rotation_contraction_balance
    {N : ℕ}
    (τ h κ c ρ₀ γ ν ε : ℝ) (V Vprime : ℝ → ℝ)
    (D1 D2 D2adj D4 D1adj : MCDS1DState N → MCDS1DState N)
    (uNew uOld vNew vOld : MCDS1DState N)
    (hh : h ≠ 0) (hρ₀ : ρ₀ ≠ 0)
    (hD1 : ∀ u φ (t : ℝ), D1 (u + t • φ) = D1 u + t • D1 φ)
    (hD2 : ∀ u φ (t : ℝ), D2 (u + t • φ) = D2 u + t • D2 φ)
    (hD4 : ∀ u φ (t : ℝ), D4 (u + t • φ) = D4 u + t • D4 φ)
    (hD1adj : IsMCDS079DiscreteAdjoint D1 D1adj)
    (hD2adj : IsMCDS079DiscreteAdjoint D2 D2adj)
    (hD4factor : ∀ u, D4 u = D2adj (D2 u))
    (hV : ∀ s, HasDerivAt V (Vprime s) s)
    (hVprimeContinuous : Continuous Vprime)
    (hD1Continuous : Continuous D1) (hD2Continuous : Continuous D2)
    (hD4Continuous : Continuous D4) (hD1adjContinuous : Continuous D1adj)
    (hD2adjContinuous : Continuous D2adj)
    (hAVF : EDP079NormalizedAVFEvolutionLaw
      τ h κ c ρ₀ γ ν ε Vprime D1 D2 D4 D1adj D2adj
      (uNew, vNew) (uOld, vOld)) :
    let exchange := (uNew - uOld,
      avfDiscreteConservativeForce h κ c ε Vprime D1 D2 D4 D1adj D2adj uNew uOld)
    (∀ i : Fin N, (∑ b : Bool, (1 / 2 : ℝ) *
      (avfExchangeSystem N).coeff exchange (i, b) *
      (avfExchangeRotation N).rate exchange (i, b)) = 0) ∧
    (edp079DiscreteKineticEnergy h ρ₀ vNew -
        edp079DiscreteKineticEnergy h ρ₀ vOld -
        τ * spectralFlux (avfDissipativeGenerator ρ₀ γ ν D2)
          (fun _ => ρ₀ * h / 8) (vNew, vOld)) +
      2 * (∑ i : Fin N, (1 / 2 : ℝ) *
        (avfExchangeSystem N).coeff exchange (i, false) *
        (avfExchangeRotation N).rate exchange (i, false)) = 0 := by
  dsimp only
  constructor
  · intro i
    exact avf_exchange_neutral_per_index _ i
  · rw [avf_exchange_positive_work]
    have hwork := avf_discrete_force_work h κ c ε V Vprime D1 D2 D2adj D4 D1adj
      uNew uOld hD1 hD2 hD1adj hD2adj hD4factor hV hVprimeContinuous
      hD1Continuous hD2Continuous hD1adjContinuous hD2adjContinuous
    have hbalance := avf_kinetic_potential_exchange τ h κ c ρ₀ γ ν ε V Vprime
      D1 D2 D2adj D4 D1adj uNew uOld vNew vOld hh hρ₀ hD1 hD2 hD4
      hD1adj hD2adj hD4factor hV hVprimeContinuous hD1Continuous
      hD2Continuous hD4Continuous hD1adjContinuous hD2adjContinuous hAVF
    linarith

/-- The quadratic two-mode field is a single unforced universal law with
the physical conservative rotation and diagonal velocity contraction. -/
def twoModeRotationContractionLaw (ω : Fin 2 → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) :
    ForcedUniversalSpectralPDELaw (twoModeQuadraticSystem ω) (fun _ => (1 / 2 : ℝ)) where
  generator := twoModeDampedGenerator ω δ
  conservativePart := (twoModeRotationGenerator ω).rate
  dissipativePart := fun state k => if k.2 then -δ * state.2 k.1 else 0
  forcingPart := fun _ _ => 0
  forcingBound := fun _ => 0
  rate_decomp := by
    intro state k
    rcases k with ⟨i, b⟩
    cases b with
    | false => simp [twoModeDampedGenerator, twoModeRotationGenerator]
    | true =>
      simp [twoModeDampedGenerator, twoModeRotationGenerator]
      ring
  conservative_neutral := by
    intro state
    have h := twoMode_rotation_flux_zero ω state
    unfold spectralFlux at h
    linarith
  dissipative_nonpos := by
    intro state
    rw [Fintype.sum_prod_type]
    simp [SpectralEvolutionSystem.coeff, Fin.sum_univ_two]
    nlinarith [mul_nonneg hδ (sq_nonneg (state.2 0)),
      mul_nonneg hδ (sq_nonneg (state.2 1))]
  forcing_control := by intro state; simp

/-- Two-point real Fourier coordinates: momenta `p, r` and positions `a, b`.
The additional amplitudes lift the quartic interaction into a quadratic
observable; they are not extra physical Fourier modes. -/
abbrev quarticFourierSystem : SpectralEvolutionSystem where
  State := Fin 4 → ℝ
  Mode := Fin 5
  amplitude z := ![z 0, z 1, (z 2) ^ 2, (z 3) ^ 2, z 2 * z 3]
  eigenvalue k := k.val

noncomputable def quarticFourierWeight (x : ℝ) : ℝ :=
  if x = 0 ∨ x = 1 then 1 / 2 else if x = 2 ∨ x = 3 then 1 / 4 else 3 / 2

/-- Conservative cubic force and its induced rates on the lifted amplitudes. -/
def quarticFourierGenerator : AbstractSpectralGenerator quarticFourierSystem where
  rate z := ![-(z 2) ^ 3 - 3 * z 2 * (z 3) ^ 2,
    -(z 3) ^ 3 - 3 * (z 2) ^ 2 * z 3,
    2 * z 2 * z 0, 2 * z 3 * z 1, z 3 * z 0 + z 2 * z 1]

theorem quartic_fourier_energy (z : Fin 4 → ℝ) :
    quarticFourierSystem.spectralQWeighted quarticFourierWeight z =
      (z 0) ^ 2 / 2 + (z 1) ^ 2 / 2 +
        (z 2) ^ 4 / 4 + (z 3) ^ 4 / 4 +
        (3 / 2 : ℝ) * (z 2) ^ 2 * (z 3) ^ 2 := by
  simp [SpectralEvolutionSystem.spectralQWeighted, SpectralEvolutionSystem.modeEnergy,
    SpectralEvolutionSystem.coeff, SpectralEvolutionSystem.eig, quarticFourierSystem,
    quarticFourierWeight, Fin.sum_univ_succ]
  norm_num
  ring

/-- The nonlinear conservative field is neutral only after the interaction
amplitude is included; individual modal energy transfers may be nonzero. -/
theorem quartic_fourier_conservative_flux_zero (z : Fin 4 → ℝ) :
    spectralFlux quarticFourierGenerator quarticFourierWeight z = 0 := by
  simp [spectralFlux, SpectralEvolutionSystem.coeff, SpectralEvolutionSystem.eig,
    quarticFourierSystem, quarticFourierWeight, quarticFourierGenerator, Fin.sum_univ_succ]
  norm_num
  ring

/-- The nonlinear quartic lift is an unforced universal law with a
conservative field and no dissipative contribution. -/
noncomputable def quarticFourierConservativeLaw :
    ForcedUniversalSpectralPDELaw quarticFourierSystem quarticFourierWeight where
  generator := quarticFourierGenerator
  conservativePart := quarticFourierGenerator.rate
  dissipativePart := fun _ _ => 0
  forcingPart := fun _ _ => 0
  forcingBound := fun _ => 0
  rate_decomp := by intro z k; simp
  conservative_neutral := by
    intro z
    have h := quartic_fourier_conservative_flux_zero z
    unfold spectralFlux at h
    linarith
  dissipative_nonpos := by intro z; simp
  forcing_control := by intro z; simp

/-- The lifted invariant is the actual energy of the two-grid-point 079
model with `V(x) = x^4/4`, `h = 1/2` and all derivative terms disabled. -/
theorem quartic_fourier_energy_is_079 (z : Fin 4 → ℝ) :
    let u : MCDS1DState 2 := WithLp.toLp 2 ![z 2 + z 3, z 2 - z 3]
    let v : MCDS1DState 2 := WithLp.toLp 2 ![z 0 + z 1, z 0 - z 1]
    quarticFourierSystem.spectralQWeighted quarticFourierWeight z =
      edp079DiscreteKineticEnergy (1 / 2) 1 v +
        V079Discrete (1 / 2) 0 0 (fun x => x ^ 4 / 4)
          (fun _ => 0) (fun _ => 0) u := by
  dsimp only
  rw [quartic_fourier_energy, V079Discrete_eq_sum]
  simp [edp079DiscreteKineticEnergy, mcds079DiscretePairing, Fin.sum_univ_two]
  ring

/-- The physical 079 phase field induces exactly the cubic rates used in
the Fourier lift. -/
theorem quartic_fourier_field_is_079 (z : Fin 4 → ℝ) :
    let u : MCDS1DState 2 := WithLp.toLp 2 ![z 2 + z 3, z 2 - z 3]
    let v : MCDS1DState 2 := WithLp.toLp 2 ![z 0 + z 1, z 0 - z 1]
    let field := edp079NormalizedPhaseField (1 / 2) 0 0 1 0 0 0
      (fun x => x ^ 3) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (fun _ => 0) (u, v)
    (field.2 0 + field.2 1) / 2 = quarticFourierGenerator.rate z 0 ∧
      (field.2 0 - field.2 1) / 2 = quarticFourierGenerator.rate z 1 ∧
      (field.1 0 + field.1 1) / 2 = z 0 ∧
      (field.1 0 - field.1 1) / 2 = z 1 := by
  simp [edp079NormalizedPhaseField, edp079NormalizedVariationalForce,
    F079Discrete_apply, quarticFourierGenerator]
  constructor <;> try ring

/-- A nontrivial nonlinear two-point 079 AVF step with quartic potential. -/
theorem quartic_fourier_example_is_avf :
    EDP079NormalizedAVFEvolutionLaw 1 (1 / 2) 0 0 1 0 0 0
      (fun x => x ^ 3) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (fun _ => 0)
      (WithLp.toLp 2 ![(3 : ℝ), 1], WithLp.toLp 2 ![-(57 : ℝ) / 8, 7 / 8])
      (WithLp.toLp 2 ![(2 : ℝ), 0], WithLp.toLp 2 ![(73 : ℝ) / 8, 9 / 8]) := by
  let uNew : MCDS1DState 2 := WithLp.toLp 2 ![(3 : ℝ), 1]
  let uOld : MCDS1DState 2 := WithLp.toLp 2 ![(2 : ℝ), 0]
  let vNew : MCDS1DState 2 := WithLp.toLp 2 ![-(57 : ℝ) / 8, 7 / 8]
  let vOld : MCDS1DState 2 := WithLp.toLp 2 ![(73 : ℝ) / 8, 9 / 8]
  let F : MCDS079PhaseState 2 → MCDS079PhaseState 2 :=
    edp079NormalizedPhaseField (1 / 2) 0 0 1 0 0 0
      (fun x => x ^ 3) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (fun _ => 0)
  have hInt : IntervalIntegrable
      (fun θ : ℝ => F ((uOld, vOld) + θ • ((uNew, vNew) - (uOld, vOld))))
      MeasureTheory.volume 0 1 := by
    exact edp079NormalizedPhaseField_AVFPath_intervalIntegrable_of_continuous
      (1 / 2) 0 0 1 0 0 0 (fun x => x ^ 3)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      uNew uOld vNew vOld
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  change (uNew, vNew) - (uOld, vOld) =
    (1 : ℝ) • avfStateAverage F (uNew, vNew) (uOld, vOld)
  simp only [one_smul]
  apply Prod.ext
  · have hmid := edp079NormalizedAVFVelocityAverage_eq_midpoint
      (1 / 2) 0 0 1 0 0 0 (fun x => x ^ 3)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      uNew uOld vNew vOld hInt
    change uNew - uOld =
      edp079NormalizedAVFVelocityAverage (1 / 2) 0 0 1 0 0 0 (fun x => x ^ 3)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
        uNew uOld vNew vOld
    rw [hmid]
    ext i
    fin_cases i <;> norm_num [uNew, uOld, vNew, vOld]
  · ext i
    let P : MCDS079PhaseState 2 →L[ℝ] ℝ :=
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i).comp
        (ContinuousLinearMap.snd ℝ (MCDS1DState 2) (MCDS1DState 2))
    have hcomm := P.intervalIntegral_comp_comm hInt
    change (vNew - vOld) i =
      P (∫ θ : ℝ in 0..1, F ((uOld, vOld) + θ • ((uNew, vNew) - (uOld, vOld))))
    rw [← hcomm]
    fin_cases i
    · have hp : (fun θ : ℝ =>
          P (F ((uOld, vOld) + θ • ((uNew, vNew) - (uOld, vOld))))) =
          fun θ : ℝ => -(2 + θ) ^ 3 := by
        funext θ
        simp [P, F, uNew, uOld, vNew, vOld,
          edp079NormalizedVariationalForce, F079Discrete_apply]
        ring
      have hI : (∫ θ : ℝ in 0..1, (2 + θ) ^ 3) = 65 / 4 := by
        calc
          _ = ∫ θ : ℝ in 2..3, θ ^ 3 := by
            simpa only [add_zero, show (2 : ℝ) + 1 = 3 by norm_num] using
              (intervalIntegral.integral_comp_add_left (fun x : ℝ => x ^ 3)
                (a := 0) (b := 1) 2)
          _ = 65 / 4 := by norm_num
      rw [hp, intervalIntegral.integral_neg, hI]
      norm_num [vNew, vOld]
    · have hp : (fun θ : ℝ =>
          P (F ((uOld, vOld) + θ • ((uNew, vNew) - (uOld, vOld))))) =
          fun θ : ℝ => -θ ^ 3 := by
        funext θ
        simp [P, F, uNew, uOld, vNew, vOld,
          edp079NormalizedVariationalForce, F079Discrete_apply]
      rw [hp, intervalIntegral.integral_neg]
      norm_num [vNew, vOld]

/-- Equal sharing of the quartic interaction between the two real Fourier
coordinates of the two-point grid. -/
noncomputable def quarticFourierModalEnergy0 (u v : MCDS1DState 2) : ℝ :=
  let a := (u 0 + u 1) / 2
  let b := (u 0 - u 1) / 2
  let p := (v 0 + v 1) / 2
  p ^ 2 / 2 + a ^ 4 / 4 + (3 / 4 : ℝ) * a ^ 2 * b ^ 2

noncomputable def quarticFourierModalEnergy1 (u v : MCDS1DState 2) : ℝ :=
  let a := (u 0 + u 1) / 2
  let b := (u 0 - u 1) / 2
  let r := (v 0 - v 1) / 2
  r ^ 2 / 2 + b ^ 4 / 4 + (3 / 4 : ℝ) * a ^ 2 * b ^ 2

theorem quartic_fourier_modal_energies_sum (u v : MCDS1DState 2) :
    quarticFourierModalEnergy0 u v + quarticFourierModalEnergy1 u v =
      edp079DiscreteKineticEnergy (1 / 2) 1 v +
        V079Discrete (1 / 2) 0 0 (fun x => x ^ 4 / 4)
          (fun _ => 0) (fun _ => 0) u := by
  rw [V079Discrete_eq_sum]
  simp [quarticFourierModalEnergy0, quarticFourierModalEnergy1,
    edp079DiscreteKineticEnergy, mcds079DiscretePairing, Fin.sum_univ_two]
  ring

/-- Every AVF step of this nonlinear 079 model conserves the sum of the
two Fourier modal energies, even when the individual energies exchange. -/
theorem quartic_fourier_avf_exchange_balance
    (uNew uOld vNew vOld : MCDS1DState 2)
    (hAVF : EDP079NormalizedAVFEvolutionLaw 1 (1 / 2) 0 0 1 0 0 0
      (fun x => x ^ 3) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (fun _ => 0) (uNew, vNew) (uOld, vOld)) :
    (quarticFourierModalEnergy0 uNew vNew - quarticFourierModalEnergy0 uOld vOld) +
      (quarticFourierModalEnergy1 uNew vNew - quarticFourierModalEnergy1 uOld vOld) = 0 := by
  have hV : ∀ s : ℝ, HasDerivAt (fun x : ℝ => x ^ 4 / 4) (s ^ 3) s := by
    intro s
    convert ((hasDerivAt_id s).pow 4).div_const 4 using 1 <;> simp
  have hbalance := avf_total_energy_increment_eq_dissipative_flux
    1 (1 / 2) 0 0 1 0 0 0 (fun x => x ^ 4 / 4) (fun x => x ^ 3)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    uNew uOld vNew vOld
    (by norm_num) (by norm_num)
    (by intros; simp) (by intros; simp) (by intros; simp)
    (by simp [IsMCDS079DiscreteAdjoint]) (by simp [IsMCDS079DiscreteAdjoint])
    (by intro u; simp) hV (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hAVF
  rw [edp079DiscreteRegularizedTotalEnergy_eq,
    edp079DiscreteRegularizedTotalEnergy_eq] at hbalance
  simp [edp079DiscreteRegularizationEnergy, spectralFlux, avfDissipativeGenerator] at hbalance
  have hNew := quartic_fourier_modal_energies_sum uNew vNew
  have hOld := quartic_fourier_modal_energies_sum uOld vOld
  linarith

/-- In the certified AVF step, the two Fourier modal energies exchange
exactly `9/4` while their sum remains unchanged. -/
theorem quartic_fourier_example_modal_exchange :
    let uNew : MCDS1DState 2 := WithLp.toLp 2 ![(3 : ℝ), 1]
    let uOld : MCDS1DState 2 := WithLp.toLp 2 ![(2 : ℝ), 0]
    let vNew : MCDS1DState 2 := WithLp.toLp 2 ![-(57 : ℝ) / 8, 7 / 8]
    let vOld : MCDS1DState 2 := WithLp.toLp 2 ![(73 : ℝ) / 8, 9 / 8]
    EDP079NormalizedAVFEvolutionLaw 1 (1 / 2) 0 0 1 0 0 0
      (fun x => x ^ 3) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (fun _ => 0) (uNew, vNew) (uOld, vOld) ∧
    quarticFourierModalEnergy0 uNew vNew - quarticFourierModalEnergy0 uOld vOld = -(9 / 4) ∧
    quarticFourierModalEnergy1 uNew vNew - quarticFourierModalEnergy1 uOld vOld = 9 / 4 := by
  dsimp only
  refine ⟨quartic_fourier_example_is_avf, ?_, ?_⟩
  · norm_num [quarticFourierModalEnergy0]
  · norm_num [quarticFourierModalEnergy1]

/-- Modal transfer from Fourier mode 1 to mode 0 during a unit AVF step.
It subtracts the self-interaction from the actual averaged 079 force and
shares the quartic interaction energy equally between the two modes. -/
noncomputable def quarticFourierTransfer01 (uNew uOld : MCDS1DState 2) : ℝ :=
  let aNew := (uNew 0 + uNew 1) / 2
  let aOld := (uOld 0 + uOld 1) / 2
  let bNew := (uNew 0 - uNew 1) / 2
  let bOld := (uOld 0 - uOld 1) / 2
  let force := avfDiscreteConservativeForce (1 / 2) 0 0 0 (fun x => x ^ 3)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) uNew uOld
  let selfForce := (aNew ^ 3 + aNew ^ 2 * aOld + aNew * aOld ^ 2 + aOld ^ 3) / 4
  (-(aNew - aOld)) * (force 0 + force 1 - selfForce) +
    (3 / 4 : ℝ) * (aNew ^ 2 * bNew ^ 2 - aOld ^ 2 * bOld ^ 2)

/-- Antisymmetric transfers indexed by the receiving and sending modes. -/
noncomputable def quarticFourierTransfer
    (uNew uOld : MCDS1DState 2) : Fin 2 → Fin 2 → ℝ :=
  ![![0, quarticFourierTransfer01 uNew uOld],
    ![-quarticFourierTransfer01 uNew uOld, 0]]

noncomputable def quarticFourierModalEnergy (u v : MCDS1DState 2) : Fin 2 → ℝ :=
  ![quarticFourierModalEnergy0 u v, quarticFourierModalEnergy1 u v]

theorem quartic_fourier_transfer_skew (uNew uOld : MCDS1DState 2)
    (i j : Fin 2) :
    quarticFourierTransfer uNew uOld i j =
      -quarticFourierTransfer uNew uOld j i := by
  fin_cases i <;> fin_cases j <;> simp [quarticFourierTransfer]

/-- Every AVF step of the quartic 079 example obeys the explicit
pairwise transfer balance, not just a global conservation identity. -/
theorem quartic_fourier_avf_transfer_balance
    (uNew uOld vNew vOld : MCDS1DState 2)
    (hAVF : EDP079NormalizedAVFEvolutionLaw 1 (1 / 2) 0 0 1 0 0 0
      (fun x => x ^ 3) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (fun _ => 0) (uNew, vNew) (uOld, vOld)) :
    ∀ i : Fin 2, quarticFourierModalEnergy uNew vNew i -
      quarticFourierModalEnergy uOld vOld i =
        ∑ j : Fin 2, quarticFourierTransfer uNew uOld i j := by
  have hkin := edp079NormalizedAVF_kinematic_midpoint_of_continuous
    1 (1 / 2) 0 0 1 0 0 0 (fun x => x ^ 3)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    uNew uOld vNew vOld
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hAVF
  have hvel := edp079NormalizedAVF_velocity_increment
    1 (1 / 2) 0 0 1 0 0 0 (fun x => x ^ 3)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    uNew uOld vNew vOld hAVF
  rw [edp079NormalizedAVFAccelerationAverage_eq
    (1 / 2) 0 0 1 0 0 0 (fun x => x ^ 3)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    uNew uOld vNew vOld
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)] at hvel
  have hforce :
      (∫ θ : ℝ in 0..1, edp079NormalizedVariationalForce (1 / 2) 0 0
        (fun x => x ^ 3) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
        (edp079AVFDisplacementPath uNew uOld θ)) =
      (2 : ℝ) • avfDiscreteConservativeForce (1 / 2) 0 0 0 (fun x => x ^ 3)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) uNew uOld := by
    simp [avfDiscreteConservativeForce, edp079NormalizedVariationalForce,
      intervalIntegral.integral_smul]
  simp only [inv_one, one_smul, zero_smul, sub_zero, add_zero] at hvel
  rw [hforce] at hvel
  let aNew := (uNew 0 + uNew 1) / 2
  let aOld := (uOld 0 + uOld 1) / 2
  let bNew := (uNew 0 - uNew 1) / 2
  let bOld := (uOld 0 - uOld 1) / 2
  let pNew := (vNew 0 + vNew 1) / 2
  let pOld := (vOld 0 + vOld 1) / 2
  let force := avfDiscreteConservativeForce (1 / 2) 0 0 0 (fun x => x ^ 3)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) uNew uOld
  have hq : aNew - aOld = (pNew + pOld) / 2 := by
    have h := congrArg (fun w : MCDS1DState 2 => (w 0 + w 1) / 2) hkin
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h
    dsimp [aNew, aOld, pNew, pOld]
    linarith
  have hp : pNew - pOld = -(force 0 + force 1) := by
    have h := congrArg (fun w : MCDS1DState 2 => (w 0 + w 1) / 2) hvel
    simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at h
    dsimp [pNew, pOld, force]
    linarith
  have hK : pNew ^ 2 / 2 - pOld ^ 2 / 2 =
      -(aNew - aOld) * (force 0 + force 1) := by
    calc
      _ = ((pNew + pOld) / 2) * (pNew - pOld) := by ring
      _ = _ := by rw [← hq, hp]; ring
  have hself : aNew ^ 4 / 4 - aOld ^ 4 / 4 =
      (aNew - aOld) *
        ((aNew ^ 3 + aNew ^ 2 * aOld + aNew * aOld ^ 2 + aOld ^ 3) / 4) := by
    ring
  have hmode0 : quarticFourierModalEnergy0 uNew vNew -
      quarticFourierModalEnergy0 uOld vOld = quarticFourierTransfer01 uNew uOld := by
    dsimp [quarticFourierModalEnergy0, quarticFourierTransfer01,
      aNew, aOld, bNew, bOld, pNew, pOld, force] at hK hself ⊢
    linarith
  have htotal := quartic_fourier_avf_exchange_balance uNew uOld vNew vOld hAVF
  intro i
  fin_cases i
  · simpa [quarticFourierModalEnergy, quarticFourierTransfer, Fin.sum_univ_two] using hmode0
  · simp [quarticFourierModalEnergy, quarticFourierTransfer, Fin.sum_univ_two]
    linarith

/-- The explicit transfer matrix reproduces the nonzero certified exchange. -/
theorem quartic_fourier_example_transfer :
    let uNew : MCDS1DState 2 := WithLp.toLp 2 ![(3 : ℝ), 1]
    let uOld : MCDS1DState 2 := WithLp.toLp 2 ![(2 : ℝ), 0]
    quarticFourierTransfer uNew uOld 0 1 = -(9 / 4) ∧
      quarticFourierTransfer uNew uOld 1 0 = 9 / 4 := by
  dsimp only
  have h := quartic_fourier_avf_transfer_balance
    (WithLp.toLp 2 ![(3 : ℝ), 1]) (WithLp.toLp 2 ![(2 : ℝ), 0])
    (WithLp.toLp 2 ![-(57 : ℝ) / 8, 7 / 8])
    (WithLp.toLp 2 ![(73 : ℝ) / 8, 9 / 8])
    quartic_fourier_example_is_avf 0
  norm_num [quarticFourierModalEnergy, quarticFourierTransfer,
    quarticFourierModalEnergy0, Fin.sum_univ_two] at h
  constructor
  · simpa [quarticFourierTransfer] using h.symm
  · simp [quarticFourierTransfer, ← h]

/-- For two modes, the actual AVF transfer is the unique antisymmetric
representation of its modal energy increments. -/
theorem quartic_fourier_transfer_eq_balanced
    (uNew uOld vNew vOld : MCDS1DState 2)
    (hAVF : EDP079NormalizedAVFEvolutionLaw 1 (1 / 2) 0 0 1 0 0 0
      (fun x => x ^ 3) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (fun _ => 0) (uNew, vNew) (uOld, vOld)) :
    quarticFourierTransfer uNew uOld =
      SpectralPairwiseTransfer.balancedTransfer
        (fun i => quarticFourierModalEnergy uNew vNew i -
          quarticFourierModalEnergy uOld vOld i) := by
  let d : Fin 2 → ℝ := fun i =>
    quarticFourierModalEnergy uNew vNew i - quarticFourierModalEnergy uOld vOld i
  have hbalance := quartic_fourier_avf_transfer_balance uNew uOld vNew vOld hAVF
  have hzero : ∑ i, d i = 0 :=
    (SpectralPairwiseTransfer.zero_sum_iff_pairwise d).2
      ⟨quarticFourierTransfer uNew uOld,
        quartic_fourier_transfer_skew uNew uOld, hbalance⟩
  apply SpectralPairwiseTransfer.pairwise_unique_fin_two
  · exact quartic_fourier_transfer_skew uNew uOld
  · exact SpectralPairwiseTransfer.balancedTransfer_skew d
  · intro i
    rw [SpectralPairwiseTransfer.balancedTransfer_row d hzero]
    exact (hbalance i).symm

/-- For the complete discrete 079 AVF law, any prescribed three-component
energy and dissipative balances leave exactly one cycle of freedom in the
antisymmetric transfer. The components need not be Fourier modes. -/
theorem avf_three_component_transfer_classification
    {N : ℕ}
    (τ h κ c ρ₀ γ ν ε : ℝ) (V Vprime : ℝ → ℝ)
    (D1 D2 D2adj D4 D1adj : MCDS1DState N → MCDS1DState N)
    (uNew uOld vNew vOld : MCDS1DState N)
    (energyNew energyOld loss : Fin 3 → ℝ)
    (hh : h ≠ 0) (hρ₀ : ρ₀ ≠ 0)
    (hD1 : ∀ u φ (t : ℝ), D1 (u + t • φ) = D1 u + t • D1 φ)
    (hD2 : ∀ u φ (t : ℝ), D2 (u + t • φ) = D2 u + t • D2 φ)
    (hD4 : ∀ u φ (t : ℝ), D4 (u + t • φ) = D4 u + t • D4 φ)
    (hD1adj : IsMCDS079DiscreteAdjoint D1 D1adj)
    (hD2adj : IsMCDS079DiscreteAdjoint D2 D2adj)
    (hD4factor : ∀ u, D4 u = D2adj (D2 u))
    (hV : ∀ s, HasDerivAt V (Vprime s) s)
    (hVprimeContinuous : Continuous Vprime)
    (hD1Continuous : Continuous D1) (hD2Continuous : Continuous D2)
    (hD4Continuous : Continuous D4) (hD1adjContinuous : Continuous D1adj)
    (hD2adjContinuous : Continuous D2adj)
    (hAVF : EDP079NormalizedAVFEvolutionLaw
      τ h κ c ρ₀ γ ν ε Vprime D1 D2 D4 D1adj D2adj
      (uNew, vNew) (uOld, vOld))
    (henergyNew : (∑ i, energyNew i) =
      edp079DiscreteRegularizedTotalEnergy h κ c ρ₀ ε V D1 D2 uNew vNew)
    (henergyOld : (∑ i, energyOld i) =
      edp079DiscreteRegularizedTotalEnergy h κ c ρ₀ ε V D1 D2 uOld vOld)
    (hloss : (∑ i, loss i) =
      τ * spectralFlux (avfDissipativeGenerator ρ₀ γ ν D2)
        (fun _ => ρ₀ * h / 8) (vNew, vOld)) :
    let d : Fin 3 → ℝ := fun i => energyNew i - energyOld i - loss i
    ∀ T : Fin 3 → Fin 3 → ℝ,
      ((∀ i j, T i j = -T j i) ∧ (∀ i, d i = ∑ j, T i j)) ↔
        ∃! a : ℝ, ∀ i j,
          T i j = SpectralPairwiseTransfer.balancedTransfer d i j +
            a * SpectralPairwiseTransfer.threeCycle i j := by
  dsimp only
  let d : Fin 3 → ℝ := fun i => energyNew i - energyOld i - loss i
  have hbalance := avf_total_energy_increment_eq_dissipative_flux
    τ h κ c ρ₀ γ ν ε V Vprime D1 D2 D2adj D4 D1adj
    uNew uOld vNew vOld hh hρ₀ hD1 hD2 hD4 hD1adj hD2adj hD4factor
    hV hVprimeContinuous hD1Continuous hD2Continuous hD4Continuous
    hD1adjContinuous hD2adjContinuous hAVF
  have hzero : ∑ i, d i = 0 := by
    dsimp [d]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      henergyNew, henergyOld, hloss]
    linarith
  intro T
  exact SpectralPairwiseTransfer.threeMode_transfer_classification d hzero T

end EDP079.SpectralBridge

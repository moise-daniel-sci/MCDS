module

public import MCDS.EDP079IntrinsicSpectralP9
public import MCDS.EDP079IntrinsicEnergyBalanceP9
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

@[expose] public section

open Filter MeasureTheory
open scoped lp InnerProductSpace

namespace EDP079

/-- A finite window of a primary spectral trajectory is reconstructed
without selecting a strong spatial representative or assuming H4. -/
noncomputable def edp079FiniteSpectralWindow (L ε ρ : ℝ) (K : ℕ)
    (X : ℝ → SpectralPhaseSpace) (t : ℝ) : Fin K × Bool → ℝ :=
  edp079IntrinsicSpectralWindow L ε ρ K X t

/-- The free biharmonic flow preserves the full primary-phase energy and
its finite windows satisfy the exact modal oscillator dynamics. -/
theorem edp079_free_primary_duality
    {L ε ρ : ℝ} (hL : 0 < L) (hε : 0 < ε) (hρ : 0 < ρ)
    (X₀ : SpectralPhaseSpace) (t : ℝ) (K : ℕ) :
    ‖edp079FreeSpectralEvolution (edp079FreeBiharmonicFrequency L ε ρ) X₀ t‖ =
        ‖X₀‖ ∧
      (∀ k < K,
        edp079SpectralAmplitude (L := L) (ε := ε)
            (edp079FreeSpectralEvolution (edp079FreeBiharmonicFrequency L ε ρ) X₀ t) k =
          edp079SpectralAmplitude (L := L) (ε := ε)
            (edp079FreeSpectralEvolution (edp079FreeBiharmonicFrequency L ε ρ) X₀ t) k) ∧
      (∀ k < K,
        HasDerivAt (fun s =>
          edp079SpectralAmplitude (L := L) (ε := ε)
            (edp079FreeSpectralEvolution (edp079FreeBiharmonicFrequency L ε ρ) X₀ s) k)
          (edp079SpectralVelocityAmplitude (ρ := ρ)
            (edp079FreeSpectralEvolution (edp079FreeBiharmonicFrequency L ε ρ) X₀ t) k) t ∧
        HasDerivAt (fun s =>
          edp079SpectralVelocityAmplitude (ρ := ρ)
            (edp079FreeSpectralEvolution (edp079FreeBiharmonicFrequency L ε ρ) X₀ s) k)
          (-(ε * clampedEigenvalue L k / ρ) *
            edp079SpectralAmplitude (L := L) (ε := ε)
              (edp079FreeSpectralEvolution (edp079FreeBiharmonicFrequency L ε ρ) X₀ t) k) t) := by
  constructor
  · exact edp079_free_spectral_evolution_energy
      (edp079FreeBiharmonicFrequency L ε ρ) X₀ t
  constructor
  · intro k hk
    rfl
  · intro k hk
    exact edp079_free_biharmonic_modal_derivatives hL hε hρ X₀ t k

/-- Every differentiable finite-dimensional observable of the free primary
trajectory has the primary-window transport identity; the finite cutoff
does not assume convergence of fourth-derivative fields. -/
theorem edp079_free_duality_cylindrical_transport
    {L ε ρ T : ℝ} (hL : 0 < L) (hε : 0 < ε) (hρ : 0 < ρ)
    (hT : 0 < T) (X₀ : SpectralPhaseSpace) (K : ℕ)
    (Φ : (Fin K × Bool → ℝ) → ℝ) (hΦ : Differentiable ℝ Φ) :
    ∀ᵐ t ∂edp079P4SpaceMeasure T,
      HasDerivAt
        (fun s =>
          Φ (edp079FiniteSpectralWindow L ε ρ K
            (edp079FreeSpectralEvolution (edp079FreeBiharmonicFrequency L ε ρ) X₀) s))
        ((fderiv ℝ Φ
          (edp079FiniteSpectralWindow L ε ρ K
            (edp079FreeSpectralEvolution (edp079FreeBiharmonicFrequency L ε ρ) X₀) t))
          (edp079IntrinsicSpectralWindowRate L ε ρ K
            (edp079FreeSpectralEvolution (edp079FreeBiharmonicFrequency L ε ρ) X₀) t)) t := by
  have hkin :
      EDP079IntrinsicSpectralKinematics L ε ρ T
        (edp079FreeSpectralEvolution (edp079FreeBiharmonicFrequency L ε ρ) X₀) :=
    edp079_free_biharmonic_kinematics hL hε hρ X₀
  exact edp079_intrinsic_cylindrical_transport hT hkin K Φ hΦ

/-- Reconstruction is isometric at the primary state level. This expresses
the EDP-free side of the correspondence for finite and infinite energy
normal sequences, without claiming strong spatial fourth derivatives. -/
theorem edp079_primary_reconstruction_isometric
    {L ε ρ : ℝ} (hL : 0 < L) (hε : 0 < ε) (hρ : 0 < ρ)
    (X : SpectralPhaseSpace) :
    ‖X‖ ^ 2 =
      ε * ‖edp079SpectralCurvature (ε := ε) hL X‖ ^ 2 +
        ρ * ‖edp079SpectralVelocity (ρ := ρ) hL X‖ ^ 2 :=
  edp079_spectral_synthesis_physical_energy hL hε hρ X

/-- Projection–reconstruction direction under P2: a weak P7 realization
induces a primary finite-energy spectral trajectory simultaneously
coincident with all modal coefficients almost everywhere. This theorem
does not assume pointwise fourth derivatives. -/
theorem edp079P7_primary_projection_of_P2
    {T L ρ ν γ ε κ c B K E₀ : ℝ} (hL : 0 < L)
    {a : ∀ n, EDP079GalerkinTrajectory n}
    {P Vprime : ℝ → ℝ} {u₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (hT : 0 < T) (hε : 0 < ε) (hρ : 0 < ρ)
    (M : EDP079P4ModalLimit (edp079ConcreteBiharmonicSpectralFamily hL)
      a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (H : EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
      T ρ ν γ ε κ c Vprime P u₀ u₁ E₀ u p w v q)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField
        (edp079ConcreteBiharmonicSpectralFamily hL) a n (t,x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P4VelocityField
        (edp079ConcreteBiharmonicSpectralFamily hL) a n (t,x) ^ 2) ≤ K) :
    ∃ X : ℝ → SpectralPhaseSpace,
      EDP079IntrinsicSpectralKinematics L ε ρ T X ∧
      ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ k,
        edp079SpectralAmplitude (L := L) (ε := ε) (X t) k =
          edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) u k t ∧
        edp079SpectralVelocityAmplitude (ρ := ρ) (X t) k =
          edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) v k t :=
  edp079P7_intrinsic_trajectory_of_P2 hL hT hε hρ M H hB hK

/-- Complete weak-P7 to primary-phase evolution correspondence under P2.
It packages the coordinate, modal acceleration, induration, transport,
potential and dissipation terms in the intrinsic evolution interface. -/
theorem edp079P7_primary_evolution_of_P2
    {T L ρ ν γ ε κ c B K E₀ : ℝ} (hL : 0 < L)
    {a : ∀ n, EDP079GalerkinTrajectory n}
    {P Vprime : ℝ → ℝ} {u₀ v₀ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (hT : 0 < T) (hε : 0 < ε) (hρ : 0 < ρ)
    (hVprime : Continuous Vprime)
    (M : EDP079P4ModalLimit (edp079ConcreteBiharmonicSpectralFamily hL)
      a hL ρ ν γ ε κ c Vprime u₀ v₀ s u p w v q)
    (H : EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
      T ρ ν γ ε κ c Vprime P u₀ v₀ E₀ u p w v q)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField
        (edp079ConcreteBiharmonicSpectralFamily hL) a n (t,x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P4VelocityField
        (edp079ConcreteBiharmonicSpectralFamily hL) a n (t,x) ^ 2) ≤ K) :
    ∃ X : ℝ → SpectralPhaseSpace,
      IntrinsicSpectralEvolution hL hε hρ ν γ κ c Vprime hVprime T X ∧
      ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ k,
        edp079SpectralAmplitude (L := L) (ε := ε) (X t) k =
          edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) u k t ∧
        edp079SpectralVelocityAmplitude (ρ := ρ) (X t) k =
          edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) v k t :=
  edp079P7_intrinsic_evolution_of_P2 hL hT hε hρ hVprime M H hB hK

/-- Phase-energy version of the weak-P7 to primary correspondence:
viscous domain, dissipation, transport and induration/potential terms are
all bounded or integrated in the primary state. -/
theorem edp079P7_primary_phase_energy_of_P2
    {T L ρ ν γ ε κ c B K E₀ : ℝ} (hL : 0 < L)
    {a : ∀ n, EDP079GalerkinTrajectory n}
    {P Vprime : ℝ → ℝ} {u₀ v₀ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (hT : 0 < T) (hε : 0 < ε) (hρ : 0 < ρ)
    (hP : Continuous P) (hVprime : Continuous Vprime)
    (M : EDP079P4ModalLimit (edp079ConcreteBiharmonicSpectralFamily hL)
      a hL ρ ν γ ε κ c Vprime u₀ v₀ s u p w v q)
    (H : EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
      T ρ ν γ ε κ c Vprime P u₀ v₀ E₀ u p w v q)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField
        (edp079ConcreteBiharmonicSpectralFamily hL) a n (t,x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P4VelocityField
        (edp079ConcreteBiharmonicSpectralFamily hL) a n (t,x) ^ 2) ≤ K) :
    ∃ X : ℝ → SpectralPhaseSpace,
      IntrinsicSpectralEvolution hL hε hρ ν γ κ c Vprime hVprime T X ∧
      (∀ᵐ t ∂edp079P4SpaceMeasure T, edp079SpectralViscousDomain (ρ := ρ) hL (X t)) ∧
      ∀ η : EDP079P5EnergyTest T,
        (∫ t in (0 : ℝ)..T, (-η.eta' t) *
          (‖X t‖ ^ 2 / 2 + edp079SpectralIndurationEnergy (ε := ε) hL c (X t) +
            ∫ x, P (edp079SpectralDisplacement (ε := ε) hL (X t) x)
              ∂edp079P4SpaceMeasure L)) +
          (∫ t in (0 : ℝ)..T, η.eta t *
            (ν * edp079SpectralViscousEnergy (ρ := ρ) hL (X t) +
              γ * (∑' k, edp079SpectralVelocityAmplitude (ρ := ρ) (X t) k ^ 2) +
              κ * (∫ x, edp079SpectralSlopeBounded (ε := ε) hL (X t) x *
                edp079SpectralVelocity (ρ := ρ) hL (X t) x
                ∂edp079P4SpaceMeasure L))) ≤ η.eta 0 * E₀ :=
  edp079P7_intrinsic_evolution_phase_energy_of_P2
    hL hT hε hρ hP hVprime M H hB hK

/-- Primary-to-spatial reconstruction is unique at a fixed state: if a
weak Sobolev triplet has the same displacement coefficients as the primary
state, its displacement, slope and curvature are the canonical synthesis
fields. No pointwise H4 representative is assumed. -/
theorem edp079_primary_spatial_reconstruction_unique
    {L ε : ℝ} (hL : 0 < L) (_hε : 0 < ε)
    (X : SpectralPhaseSpace)
    (u p w : edp079P9SpatialLp L)
    (htriplet : (u, p, w) ∈ (edp079P9SobolevTripletMap hL).range)
    (hcoeff : ∀ k,
      ⟪edp079SpectralValueBasis hL k, u⟫_ℝ =
        edp079SpectralAmplitude (L := L) (ε := ε) X k) :
    u = edp079SpectralDisplacement (ε := ε) hL X ∧
      p = edp079H02CurvatureCompletionToSlopeLp hL
        (edp079SpectralCurvature (ε := ε) hL X) ∧
      w = (edp079SpectralCurvature (ε := ε) hL X : edp079P9SpatialLp L) :=
  edp079_spectral_sobolev_triplet_of_modal_coefficients hL X u p w htriplet hcoeff

/-- Velocity reconstruction is likewise unique once the primary velocity
coefficients are prescribed. -/
theorem edp079_primary_velocity_reconstruction_unique
    {L ρ : ℝ} (hL : 0 < L)
    (X : SpectralPhaseSpace)
    (v : edp079P9SpatialLp L)
    (hcoeff : ∀ k,
      ⟪edp079SpectralValueBasis hL k, v⟫_ℝ =
        edp079SpectralVelocityAmplitude (ρ := ρ) X k) :
    v = edp079SpectralVelocity (ρ := ρ) hL X := by
  apply (edp079SpectralValueBasis hL).repr.injective
  ext k
  have hv : ⟪edp079SpectralValueBasis hL k, v⟫_ℝ =
      ⟪edp079SpectralValueBasis hL k,
        edp079SpectralVelocity (ρ := ρ) hL X⟫_ℝ :=
    hcoeff k |>.trans (edp079_spectral_velocity_coefficient hL X k).symm
  change (edp079SpectralValueBasis hL).repr v k =
    (edp079SpectralValueBasis hL).repr
      (edp079SpectralVelocity (ρ := ρ) hL X) k
  rw [HilbertBasis.repr_apply_apply]
  simpa [HilbertBasis.repr_apply_apply] using hv

/-- Canonical weak five-field reconstruction at one primary state. The
displacement, curvature, velocity and viscous derivative all have exact
basis coefficients; no strong fourth-derivative representative is used. -/
theorem edp079_primary_canonical_weak_slice
    {L ε ρ : ℝ} (hL : 0 < L)
    (X : SpectralPhaseSpace)
    (hX : edp079SpectralViscousDomain (ρ := ρ) hL X) (k : ℕ) :
    ⟪edp079SpectralValueBasis hL k,
      edp079SpectralDisplacement (ε := ε) hL X⟫_ℝ =
        edp079SpectralAmplitude (L := L) (ε := ε) X k ∧
      ⟪edp079SpectralValueBasis hL k,
        edp079SpectralVelocity (ρ := ρ) hL X⟫_ℝ =
        edp079SpectralVelocityAmplitude (ρ := ρ) X k ∧
      ⟪edp079SpectralValueBasis hL k,
        edp079SpectralModalVelocityDerivative (ρ := ρ) hL X hX⟫_ℝ =
        edp079SpectralVelocityDerivativeCoefficient (ρ := ρ) hL X k := by
  constructor
  · exact edp079_spectral_displacement_coefficient hL X k
  constructor
  · exact edp079_spectral_velocity_coefficient hL X k
  · exact edp079_spectral_modal_velocity_derivative_coefficients hL X hX k


#print axioms edp079_free_primary_duality
#print axioms edp079_free_duality_cylindrical_transport
#print axioms edp079_primary_reconstruction_isometric
#print axioms edp079P7_primary_projection_of_P2
#print axioms edp079P7_primary_evolution_of_P2
#print axioms edp079P7_primary_phase_energy_of_P2
#print axioms edp079_primary_spatial_reconstruction_unique
#print axioms edp079_primary_velocity_reconstruction_unique
#print axioms edp079_primary_canonical_weak_slice

end EDP079

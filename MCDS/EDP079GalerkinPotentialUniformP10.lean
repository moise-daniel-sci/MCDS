module

public import MCDS.EDP079GalerkinAccelerationTimeP10
public import MCDS.EDP079GalerkinLyapunov

@[expose] public section

open MeasureTheory

namespace EDP079

/-- A nonnegative potential remainder preserves the kinetic and curvature
coercivity of the quadratic part of the energy. -/
theorem edp079_nonnegative_potential_energy_controls_norms
    {ρ ε E₀ x y W : ℝ} (hρ : 0 < ρ) (hε : 0 < ε)
    (hW : 0 ≤ W)
    (hEnergy : (ρ / 2) * x ^ 2 + (ε / 2) * y ^ 2 + W ≤ E₀) :
    x ^ 2 ≤ 2 * E₀ / ρ ∧ y ^ 2 ≤ 2 * E₀ / ε := by
  have hx : (ρ / 2) * x ^ 2 ≤ E₀ := by
    nlinarith [mul_nonneg (le_of_lt hε) (sq_nonneg y)]
  have hy : (ε / 2) * y ^ 2 ≤ E₀ := by
    nlinarith [mul_nonneg (le_of_lt hρ) (sq_nonneg x)]
  constructor
  · rw [le_div_iff₀ hρ]
    nlinarith [hx]
  · rw [le_div_iff₀ hε]
    nlinarith [hy]

/-- A dimension-independent energy bound, together with a nonnegative
scalar potential and the existing virial smallness condition, supplies
the field bounds needed by the acceleration estimate. The quartic
induration term is retained in `edp079GalerkinEnergy`. -/
theorem edp079_galerkin_acceleration_curvature_dual_uniform_L2_of_energy_bound
    {L T : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c E₀ : ℝ} (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ)
    (hε : 0 < ε) (hc : 0 ≤ c)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hPnonneg : ∀ y, 0 ≤ P y) (hVp : Continuous Vprime)
    (hs : ∀ j t, t ∈ Set.Icc (0 : ℝ) T → ∀ k : Fin j,
      edp079GalerkinTrajectoryModeResidual (family.finite j).toGalerkinFamily (a j)
        ρ ν γ ε κ c Vprime t k = 0)
    (ha : ∀ j, Continuous (a j).dAcceleration)
    (hEnergy : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
      edp079GalerkinEnergy (family.finite j).toGalerkinFamily (a j)
        ρ ε c P t ≤ E₀)
    (hsmall : 4 * |c| * L * (2 * E₀ / ε) * edp079VirialA2Constant < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j,
      (∫ t in (0 : ℝ)..T,
        ‖ρ • ((innerSL ℝ (edp079GalerkinAccelerationLp hL
          (family.finite j).toGalerkinFamily (a j) t)).comp
          (edp079H02CurvatureCompletionToValueLp hL))‖ ^ 2) ≤ B := by
  have hPcont : Continuous P :=
    continuous_iff_continuousAt.mpr fun y => (hP y).continuousAt
  have hU : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXX (family.finite j).toGalerkinFamily (a j) t x) ^ 2) ≤
        2 * E₀ / ε := by
    intro j t ht
    have hfields := edp079GalerkinEnergy_coercive_fields hL.le
      (family.finite j).toEDP079IntervalIndependentGalerkinFamily (a j)
      ρ ε c E₀ P hρ hε hc hPcont hPnonneg t (hEnergy j t ht)
    simpa using hfields.2
  have hV : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (family.finite j).toGalerkinFamily (a j) t x) ^ 2) ≤
        2 * E₀ / ρ := by
    intro j t ht
    have hfields := edp079GalerkinEnergy_coercive_fields hL.le
      (family.finite j).toEDP079IntervalIndependentGalerkinFamily (a j)
      ρ ε c E₀ P hρ hε hc hPcont hPnonneg t (hEnergy j t ht)
    simpa using hfields.1
  exact edp079_galerkin_acceleration_curvature_dual_uniform_L2_virial
    family a hL hT hρ hν hγ hP hVp hs ha hU hV hsmall

/-- Family A: the repository's quartic induration energy is nonnegative
for `c ≥ 0`, so an a priori bound on that energy yields the same
dimension-independent acceleration estimate. The virial smallness
assumption is stated explicitly. -/
theorem edp079_galerkin_quartic_induration_acceleration_uniform_L2
    {L T : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (hL : 0 < L) (hT : 0 ≤ T)
    {ρ ν γ ε κ c E₀ : ℝ} (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ)
    (hε : 0 < ε) (hc : 0 ≤ c)
    (hs : ∀ j t, t ∈ Set.Icc (0 : ℝ) T → ∀ k : Fin j,
      edp079GalerkinTrajectoryModeResidual (family.finite j).toGalerkinFamily (a j)
        ρ ν γ ε κ c (fun _ => 0) t k = 0)
    (ha : ∀ j, Continuous (a j).dAcceleration)
    (hEnergy : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
      edp079GalerkinEnergy (family.finite j).toGalerkinFamily (a j)
        ρ ε c (fun _ => 0) t ≤ E₀)
    (hsmall : 4 * |c| * L * (2 * E₀ / ε) * edp079VirialA2Constant < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j,
      (∫ t in (0 : ℝ)..T,
        ‖ρ • ((innerSL ℝ (edp079GalerkinAccelerationLp hL
          (family.finite j).toGalerkinFamily (a j) t)).comp
          (edp079H02CurvatureCompletionToValueLp hL))‖ ^ 2) ≤ B := by
  have hP : ∀ y : ℝ,
      HasDerivAt (fun _ : ℝ => (0 : ℝ)) (-(fun _ : ℝ => (0 : ℝ)) y) y := by
    intro y
    simpa using (hasDerivAt_const y (0 : ℝ))
  exact edp079_galerkin_acceleration_curvature_dual_uniform_L2_of_energy_bound
    family a hL hT hρ hν hγ hε hc hP (fun _ => le_rfl) continuous_const
    hs ha hEnergy hsmall

#print axioms edp079_galerkin_acceleration_curvature_dual_uniform_L2_of_energy_bound
#print axioms edp079_galerkin_quartic_induration_acceleration_uniform_L2
#print axioms edp079_nonnegative_potential_energy_controls_norms

end EDP079

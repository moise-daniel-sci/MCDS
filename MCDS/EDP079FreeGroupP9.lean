module

public import MCDS.EDP079IntrinsicSpectralP9

@[expose] public section

open scoped lp

namespace EDP079

theorem edp079_free_spectral_evolution_map_add
    (freq : ℕ → ℝ) (t : ℝ) (X Y : SpectralPhaseSpace) :
    edp079FreeSpectralEvolution freq (X + Y) t =
      edp079FreeSpectralEvolution freq X t + edp079FreeSpectralEvolution freq Y t := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · apply lp.ext
    funext k
    change Real.cos (freq k * t) * (X.fst k + Y.fst k) +
      Real.sin (freq k * t) * (X.snd k + Y.snd k) =
      (Real.cos (freq k * t) * X.fst k + Real.sin (freq k * t) * X.snd k) +
        (Real.cos (freq k * t) * Y.fst k + Real.sin (freq k * t) * Y.snd k)
    ring
  · apply lp.ext
    funext k
    change -Real.sin (freq k * t) * (X.fst k + Y.fst k) +
      Real.cos (freq k * t) * (X.snd k + Y.snd k) =
      (-Real.sin (freq k * t) * X.fst k + Real.cos (freq k * t) * X.snd k) +
        (-Real.sin (freq k * t) * Y.fst k + Real.cos (freq k * t) * Y.snd k)
    ring

theorem edp079_free_spectral_evolution_map_smul
    (freq : ℕ → ℝ) (t a : ℝ) (X : SpectralPhaseSpace) :
    edp079FreeSpectralEvolution freq (a • X) t =
      a • edp079FreeSpectralEvolution freq X t := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · apply lp.ext
    funext k
    dsimp [edp079FreeSpectralEvolution, edp079FreeSpectralPosition]
    ring
  · apply lp.ext
    funext k
    dsimp [edp079FreeSpectralEvolution, edp079FreeSpectralVelocity]
    ring

/-- Every fixed-time free rotation is a linear isometric equivalence,
even when the modal frequency sequence is unbounded. -/
noncomputable def edp079FreeSpectralIsometry
    (freq : ℕ → ℝ) (t : ℝ) : SpectralPhaseSpace ≃ₗᵢ[ℝ] SpectralPhaseSpace where
  toFun X := edp079FreeSpectralEvolution freq X t
  invFun X := edp079FreeSpectralEvolution freq X (-t)
  left_inv X := by
    change edp079FreeSpectralEvolution freq (edp079FreeSpectralEvolution freq X t) (-t) = X
    rw [edp079_free_spectral_evolution_add]
    simp [edp079_free_spectral_evolution_zero]
  right_inv X := by
    change edp079FreeSpectralEvolution freq (edp079FreeSpectralEvolution freq X (-t)) t = X
    rw [edp079_free_spectral_evolution_add]
    simp [edp079_free_spectral_evolution_zero]
  map_add' X Y := edp079_free_spectral_evolution_map_add freq t X Y
  map_smul' a X := edp079_free_spectral_evolution_map_smul freq t a X
  norm_map' X := edp079_free_spectral_evolution_energy freq X t

/-- Strong continuity together with isometry gives joint continuity in
time and initial phase, without assuming norm continuity of the group. -/
theorem edp079_free_spectral_evolution_joint_continuous (freq : ℕ → ℝ) :
    Continuous (fun p : ℝ × SpectralPhaseSpace =>
      edp079FreeSpectralEvolution freq p.2 p.1) := by
  apply continuous_prod_of_continuous_lipschitzWith' _ 1
  · intro t
    exact (edp079FreeSpectralIsometry freq t).isometry.lipschitzWith
  · intro X
    exact edp079_free_spectral_evolution_continuous freq X

#print axioms edp079_free_spectral_evolution_map_add
#print axioms edp079_free_spectral_evolution_map_smul
#print axioms edp079_free_spectral_evolution_joint_continuous

end EDP079

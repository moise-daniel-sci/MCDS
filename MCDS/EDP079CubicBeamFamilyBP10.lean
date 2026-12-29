module

public import MCDS.EDP079GalerkinPotentialUniformP10
public import MCDS.EDP079GalerkinForceDualP10
public import MCDS.EDP079GalerkinH02ProjectionP10
public import MCDS.EDP079H02CurvatureP9

@[expose] public section

open InnerProductSpace MeasureTheory
open scoped InnerProductSpace

namespace EDP079

/-- The global Von Kármán potential on the curvature completion:
`c/4 * (∫ |u_x|²)²`, with the slope integral represented by its `L²` norm. -/
noncomputable def edp079CubicBeamPotentialB {L : ℝ} (hL : 0 < L)
    (c : ℝ) (u : edp079H02CurvatureCompletion hL) : ℝ :=
  (c / 4) * (‖edp079H02CurvatureCompletionToSlopeLp hL u‖ ^ 2) ^ 2

/-- The weak Von Kármán force pairing
`c (∫ |u_x|²) ∫ u_x φ_x`, written using the continuous slope map. -/
noncomputable def edp079CubicBeamForcePairingB {L : ℝ} (hL : 0 < L)
    (c : ℝ) (u φ : edp079H02CurvatureCompletion hL) : ℝ :=
  c * ‖edp079H02CurvatureCompletionToSlopeLp hL u‖ ^ 2 *
    ⟪edp079H02CurvatureCompletionToSlopeLp hL u,
      edp079H02CurvatureCompletionToSlopeLp hL φ⟫_ℝ

/-- The Family B weak force as a continuous functional on the curvature
completion, obtained by composing the slope map and the `L²` inner product. -/
noncomputable def edp079CubicBeamForceB {L : ℝ} (hL : 0 < L)
    (c : ℝ) (u : edp079H02CurvatureCompletion hL) :
    edp079H02CurvatureCompletion hL →L[ℝ] ℝ :=
  (c * ‖edp079H02CurvatureCompletionToSlopeLp hL u‖ ^ 2) •
    ((innerSL ℝ (edp079H02CurvatureCompletionToSlopeLp hL u)).comp
      (edp079H02CurvatureCompletionToSlopeLp hL))

theorem edp079_cubic_beam_forceB_apply {L : ℝ} (hL : 0 < L)
    (c : ℝ) (u φ : edp079H02CurvatureCompletion hL) :
    edp079CubicBeamForceB hL c u φ =
      edp079CubicBeamForcePairingB hL c u φ := by
  simp [edp079CubicBeamForceB, edp079CubicBeamForcePairingB,
    innerSL_apply_apply, smul_eq_mul]

/-- The cubic-beam force tested against its own displacement is exactly
four times the global potential. -/
theorem edp079_cubic_beam_forceB_virial_eq_four_potential
    {L : ℝ} (hL : 0 < L) (c : ℝ)
    (u : edp079H02CurvatureCompletion hL) :
    edp079CubicBeamForceB hL c u u =
      4 * edp079CubicBeamPotentialB hL c u := by
  rw [edp079_cubic_beam_forceB_apply]
  unfold edp079CubicBeamForcePairingB edp079CubicBeamPotentialB
  rw [real_inner_self_eq_norm_sq]
  ring

/-- For a nonnegative cubic coefficient the displacement virial is
nonnegative, with no smallness condition on the coefficient. -/
theorem edp079_cubic_beam_forceB_virial_nonneg
    {L : ℝ} (hL : 0 < L) {c : ℝ} (hc : 0 ≤ c)
    (u : edp079H02CurvatureCompletion hL) :
    0 ≤ edp079CubicBeamForceB hL c u u := by
  rw [edp079_cubic_beam_forceB_virial_eq_four_potential]
  unfold edp079CubicBeamPotentialB
  positivity

theorem edp079_cubic_beam_potentialB_nonneg {L : ℝ} (hL : 0 < L)
    (c : ℝ) (hc : 0 ≤ c) (u : edp079H02CurvatureCompletion hL) :
    0 ≤ edp079CubicBeamPotentialB hL c u := by
  unfold edp079CubicBeamPotentialB
  positivity

/-- The weak force is bounded on the curvature completion without any
fourth-derivative norm; the constant follows from the slope-map bound. -/
theorem edp079_cubic_beam_forceB_pairing_bound {L : ℝ} (hL : 0 < L)
    (c : ℝ) (u φ : edp079H02CurvatureCompletion hL) :
    |edp079CubicBeamForcePairingB hL c u φ| ≤
      (|c| * L ^ 4 * ‖u‖ ^ 3) * ‖φ‖ := by
  have hu := edp079H02_curvatureCompletionToSlopeLp_norm_bound hL u
  have hφ := edp079H02_curvatureCompletionToSlopeLp_norm_bound hL φ
  unfold edp079CubicBeamForcePairingB
  rw [abs_mul, abs_mul]
  rw [abs_of_nonneg (sq_nonneg
    (‖edp079H02CurvatureCompletionToSlopeLp hL u‖))]
  calc
    |c| * ‖edp079H02CurvatureCompletionToSlopeLp hL u‖ ^ 2 *
        |⟪edp079H02CurvatureCompletionToSlopeLp hL u,
          edp079H02CurvatureCompletionToSlopeLp hL φ⟫_ℝ| ≤
      |c| * ‖edp079H02CurvatureCompletionToSlopeLp hL u‖ ^ 2 *
        (‖edp079H02CurvatureCompletionToSlopeLp hL u‖ *
          ‖edp079H02CurvatureCompletionToSlopeLp hL φ‖) := by
        gcongr
        exact abs_real_inner_le_norm _ _
    _ ≤ |c| * (L * ‖u‖) ^ 2 * ((L * ‖u‖) * (L * ‖φ‖)) := by
        gcongr
    _ = (|c| * L ^ 4 * ‖u‖ ^ 3) * ‖φ‖ := by ring

theorem edp079_cubic_beam_forceB_dual_norm {L : ℝ} (hL : 0 < L)
    (c : ℝ) (u : edp079H02CurvatureCompletion hL) :
    ‖edp079CubicBeamForceB hL c u‖ ≤ |c| * L ^ 4 * ‖u‖ ^ 3 := by
  apply ContinuousLinearMap.opNorm_le_bound
  · positivity
  · intro φ
    rw [← Real.norm_eq_abs, edp079_cubic_beam_forceB_apply]
    exact edp079_cubic_beam_forceB_pairing_bound hL c u φ

/-- The directional derivative of the global potential is exactly the
weak cubic-beam force pairing. -/
theorem edp079_cubic_beam_forceB_is_potential_derivative {L : ℝ}
    (hL : 0 < L) (c : ℝ)
    (u φ : edp079H02CurvatureCompletion hL) :
    HasDerivAt
      (fun t : ℝ => edp079CubicBeamPotentialB hL c (u + t • φ))
      (edp079CubicBeamForcePairingB hL c u φ) 0 := by
  let S := edp079H02CurvatureCompletionToSlopeLp hL
  let a := ‖S u‖ ^ 2
  let b := 2 * ⟪S u, S φ⟫_ℝ
  let d := ‖S φ‖ ^ 2
  have hts (t : ℝ) : ‖t • S φ‖ ^ 2 = t ^ 2 * ‖S φ‖ ^ 2 := by
    calc
      ‖t • S φ‖ ^ 2 = (|t| * ‖S φ‖) ^ 2 := by
        simp only [norm_smul, Real.norm_eq_abs]
      _ = t ^ 2 * ‖S φ‖ ^ 2 := by rw [← sq_abs t]; ring
  have hsquare (t : ℝ) : ‖S (u + t • φ)‖ ^ 2 = a + b * t + d * t ^ 2 := by
    rw [map_add, map_smul]
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_right,
      real_inner_comm, real_inner_self_eq_norm_sq]
    rw [hts t]
    dsimp [a, b, d]
    ring
  have hpoly :
      HasDerivAt (fun t : ℝ => a + b * t + d * t ^ 2) b 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_mul b).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul d)).add_const a
    convert h using 1
    · funext t
      simp [id]
      ring
    · simp [b, d]
  have hderiv := (hpoly.pow 2).const_mul (c / 4)
  have hfun :
      (fun t : ℝ => edp079CubicBeamPotentialB hL c (u + t • φ)) =
        (fun t => (c / 4) * (a + b * t + d * t ^ 2) ^ 2) := by
    funext t
    change (c / 4) * (‖S (u + t • φ)‖ ^ 2) ^ 2 =
      (c / 4) * (a + b * t + d * t ^ 2) ^ 2
    rw [hsquare t]
  rw [hfun]
  convert hderiv using 1
  · simp [edp079CubicBeamForcePairingB, a, b, d, S]
    ring

/-- Family B energy on the displacement-curvature completion and spatial
velocity space. -/
noncomputable def edp079CubicBeamEnergyB {L : ℝ} (hL : 0 < L)
    (ρ ε c : ℝ) (u : edp079H02CurvatureCompletion hL)
    (v : edp079P9SpatialLp L) : ℝ :=
  (ρ / 2) * ‖v‖ ^ 2 + (ε / 2) * ‖u‖ ^ 2 +
    edp079CubicBeamPotentialB hL c u

/-- Differential energy balance for a differentiable Family B state satisfying
the weak equation tested against its velocity. The forcing is kept as an
abstract work term; the currently encoded modal system is unforced. -/
theorem edp079_cubic_beam_energyB_hasDerivAt_of_weak_balance
    {L : ℝ} (hL : 0 < L)
    (ρ ε ν γ κ c : ℝ)
    (u v a : ℝ → edp079H02CurvatureCompletion hL)
    (f : ℝ → edp079P9SpatialLp L) (t : ℝ)
    (hu : HasDerivAt u (v t) t)
    (hv : HasDerivAt v (a t) t)
    (hbalance :
      ρ * ⟪edp079H02CurvatureCompletionToValueLp hL (a t),
        edp079H02CurvatureCompletionToValueLp hL (v t)⟫_ℝ +
      ε * ⟪u t, v t⟫_ℝ +
      ν * ‖edp079H02CurvatureCompletionToSlopeLp hL (v t)‖ ^ 2 +
      γ * ‖edp079H02CurvatureCompletionToValueLp hL (v t)‖ ^ 2 +
      κ * ⟪edp079H02CurvatureCompletionToSlopeLp hL (u t),
        edp079H02CurvatureCompletionToValueLp hL (v t)⟫_ℝ +
      edp079CubicBeamForcePairingB hL c (u t) (v t) -
      ⟪f t, edp079H02CurvatureCompletionToValueLp hL (v t)⟫_ℝ = 0) :
    HasDerivAt
      (fun s => edp079CubicBeamEnergyB hL ρ ε c (u s)
        (edp079H02CurvatureCompletionToValueLp hL (v s)))
      (-(ν * ‖edp079H02CurvatureCompletionToSlopeLp hL (v t)‖ ^ 2 +
        γ * ‖edp079H02CurvatureCompletionToValueLp hL (v t)‖ ^ 2 +
        κ * ⟪edp079H02CurvatureCompletionToSlopeLp hL (u t),
          edp079H02CurvatureCompletionToValueLp hL (v t)⟫_ℝ) +
        ⟪f t, edp079H02CurvatureCompletionToValueLp hL (v t)⟫_ℝ) t := by
  let J := edp079H02CurvatureCompletionToValueLp hL
  let S := edp079H02CurvatureCompletionToSlopeLp hL
  have hJv : HasDerivAt (fun s => J (v s)) (J (a t)) t :=
    J.hasFDerivAt.comp_hasDerivAt t hv
  have hSu : HasDerivAt (fun s => S (u s)) (S (v t)) t :=
    S.hasFDerivAt.comp_hasDerivAt t hu
  have hkin := hJv.norm_sq.const_mul (ρ / 2)
  have hkin' : HasDerivAt (fun s => (ρ / 2) * ‖J (v s)‖ ^ 2)
      (ρ * ⟪J (v t), J (a t)⟫_ℝ) t := by
    convert hkin using 1
    ring
  have hflex := hu.norm_sq.const_mul (ε / 2)
  have hflex' : HasDerivAt (fun s => (ε / 2) * ‖u s‖ ^ 2)
      (ε * ⟪u t, v t⟫_ℝ) t := by
    convert hflex using 1
    ring
  let q : ℝ → ℝ := fun s => ‖S (u s)‖ ^ 2
  have hq : HasDerivAt q (2 * ⟪S (u t), S (v t)⟫_ℝ) t := by
    simpa [q] using hSu.norm_sq
  have hpotential := (hq.pow 2).const_mul (c / 4)
  have hpotential' :
      HasDerivAt (fun s => edp079CubicBeamPotentialB hL c (u s))
        (edp079CubicBeamForcePairingB hL c (u t) (v t)) t := by
    convert hpotential using 1
    · funext s
      simp [edp079CubicBeamPotentialB, q, S]
    · simp [edp079CubicBeamForcePairingB, q, S]
      ring
  have henergy :
      HasDerivAt
        (fun s => edp079CubicBeamEnergyB hL ρ ε c (u s) (J (v s)))
        (ρ * ⟪J (v t), J (a t)⟫_ℝ +
          ε * ⟪u t, v t⟫_ℝ +
          edp079CubicBeamForcePairingB hL c (u t) (v t)) t := by
    convert hkin'.add (hflex'.add hpotential') using 1
    · funext s
      simp [edp079CubicBeamEnergyB]
      ring
    · ring
  have hcomm :
      ⟪edp079H02CurvatureCompletionToValueLp hL (a t),
        edp079H02CurvatureCompletionToValueLp hL (v t)⟫_ℝ =
      ⟪edp079H02CurvatureCompletionToValueLp hL (v t),
        edp079H02CurvatureCompletionToValueLp hL (a t)⟫_ℝ :=
    real_inner_comm _ _
  have hbalance' := hbalance
  rw [hcomm] at hbalance'
  exact henergy.congr_deriv (by
    nlinarith [hbalance'])

/-- Nonnegative cubic-beam potential leaves the usual kinetic and bending
coercivity intact, uniformly for any family of states. -/
theorem edp079_cubic_beam_energyB_controls_fields {L : ℝ}
    (hL : 0 < L) {ρ ε c E₀ : ℝ} (hρ : 0 < ρ) (hε : 0 < ε)
    (hc : 0 ≤ c) (u : edp079H02CurvatureCompletion hL)
    (v : edp079P9SpatialLp L)
    (hE : edp079CubicBeamEnergyB hL ρ ε c u v ≤ E₀) :
    ‖v‖ ^ 2 ≤ 2 * E₀ / ρ ∧ ‖u‖ ^ 2 ≤ 2 * E₀ / ε := by
  have hV := edp079_cubic_beam_potentialB_nonneg hL c hc u
  have hEnergy' :
      (ρ / 2) * ‖v‖ ^ 2 + (ε / 2) * ‖u‖ ^ 2 +
        edp079CubicBeamPotentialB hL c u ≤ E₀ := by
    simpa [edp079CubicBeamEnergyB] using hE
  exact edp079_nonnegative_potential_energy_controls_norms
    hρ hε hV hEnergy'

theorem edp079_cubic_beam_energyB_nonneg {L : ℝ} (hL : 0 < L)
    {ρ ε c : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) (hc : 0 ≤ c)
    (u : edp079H02CurvatureCompletion hL) (v : edp079P9SpatialLp L) :
    0 ≤ edp079CubicBeamEnergyB hL ρ ε c u v := by
  have hV := edp079_cubic_beam_potentialB_nonneg hL c hc u
  unfold edp079CubicBeamEnergyB
  positivity

theorem edp079_cubic_beam_energyB_uniform_fields {L : ℝ}
    (hL : 0 < L) {ρ ε c E₀ : ℝ} (hρ : 0 < ρ) (hε : 0 < ε)
    (hc : 0 ≤ c) (u : ℕ → ℝ → edp079H02CurvatureCompletion hL)
    (v : ℕ → ℝ → edp079P9SpatialLp L)
    (hE : ∀ n t, edp079CubicBeamEnergyB hL ρ ε c (u n t) (v n t) ≤ E₀) :
    ∀ n t, ‖v n t‖ ^ 2 ≤ 2 * E₀ / ρ ∧
      ‖u n t‖ ^ 2 ≤ 2 * E₀ / ε := by
  intro n t
  exact edp079_cubic_beam_energyB_controls_fields hL hρ hε hc
    (u n t) (v n t) (hE n t)

/-- Uniform energy controls the cubic-beam transport power by an explicit
constant independent of the modal dimension. -/
theorem edp079_cubic_beam_transport_power_bound_from_energyB
    {L : ℝ} (hL : 0 < L) {ρ ε c E₀ : ℝ}
    (hρ : 0 < ρ) (hε : 0 < ε) (hc : 0 ≤ c)
    (u : edp079H02CurvatureCompletion hL)
    (v : edp079P9SpatialLp L)
    (hE : edp079CubicBeamEnergyB hL ρ ε c u v ≤ E₀)
    (κ : ℝ) :
    |κ * ⟪edp079H02CurvatureCompletionToSlopeLp hL u, v⟫_ℝ| ≤
      |κ| * ‖edp079H02CurvatureCompletionToSlopeLp hL‖ *
        √(2 * E₀ / ε) * √(2 * E₀ / ρ) := by
  let S := edp079H02CurvatureCompletionToSlopeLp hL
  let U := √(2 * E₀ / ε)
  let V := √(2 * E₀ / ρ)
  have hfields := edp079_cubic_beam_energyB_controls_fields
    hL hρ hε hc u v hE
  have hU : ‖u‖ ≤ U := by
    have hroot := Real.sqrt_le_sqrt hfields.2
    have hnorm : Real.sqrt (‖u‖ ^ 2) = ‖u‖ := by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    rw [← hnorm]
    exact hroot
  have hV : ‖v‖ ≤ V := by
    have hroot := Real.sqrt_le_sqrt hfields.1
    have hnorm : Real.sqrt (‖v‖ ^ 2) = ‖v‖ := by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    rw [← hnorm]
    exact hroot
  have hSu : ‖S u‖ ≤ ‖S‖ * U := by
    calc
      ‖S u‖ ≤ ‖S‖ * ‖u‖ := S.le_opNorm u
      _ ≤ ‖S‖ * U := mul_le_mul_of_nonneg_left hU (norm_nonneg S)
  calc
    |κ * ⟪S u, v⟫_ℝ| = |κ| * |⟪S u, v⟫_ℝ| := abs_mul _ _
    _ ≤ |κ| * (‖S u‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
    _ ≤ |κ| * ((‖S‖ * U) * V) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact mul_le_mul hSu hV (norm_nonneg _) (mul_nonneg (norm_nonneg S) (Real.sqrt_nonneg _))
    _ = |κ| * ‖S‖ * U * V := by ring

/-- The energy-based transport estimate is linear in the instantaneous
energy, with an explicit Gronwall rate. -/
theorem edp079_cubic_beam_transport_power_le_energyB
    {L : ℝ} (hL : 0 < L) {ρ ε c : ℝ}
    (hρ : 0 < ρ) (hε : 0 < ε) (hc : 0 ≤ c)
    (u : edp079H02CurvatureCompletion hL)
    (v : edp079P9SpatialLp L) (κ : ℝ) :
    |κ| * |⟪edp079H02CurvatureCompletionToSlopeLp hL u, v⟫_ℝ| ≤
      (|κ| * ‖edp079H02CurvatureCompletionToSlopeLp hL‖ *
        (1 / ε + 1 / ρ)) *
        edp079CubicBeamEnergyB hL ρ ε c u v := by
  let E := edp079CubicBeamEnergyB hL ρ ε c u v
  let x := √(2 * E / ε)
  let y := √(2 * E / ρ)
  have hE : 0 ≤ E := edp079_cubic_beam_energyB_nonneg hL hρ hε hc u v
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hx2 : x ^ 2 = 2 * E / ε :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) hE) hε.le)
  have hy2 : y ^ 2 = 2 * E / ρ :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) hE) hρ.le)
  have hAM : x * y ≤ (x ^ 2 + y ^ 2) / 2 := by
    nlinarith [sq_nonneg (x - y)]
  have htransport := edp079_cubic_beam_transport_power_bound_from_energyB
    hL hρ hε hc u v (κ := κ) (E₀ := E) le_rfl
  calc
    |κ| * |⟪edp079H02CurvatureCompletionToSlopeLp hL u, v⟫_ℝ| =
        |κ * ⟪edp079H02CurvatureCompletionToSlopeLp hL u, v⟫_ℝ| := by
          rw [abs_mul]
    _ ≤ |κ| * ‖edp079H02CurvatureCompletionToSlopeLp hL‖ * x * y := by
          simpa [x, y, mul_assoc] using htransport
    _ = |κ| * ‖edp079H02CurvatureCompletionToSlopeLp hL‖ * (x * y) := by
          ring
    _ ≤ |κ| * ‖edp079H02CurvatureCompletionToSlopeLp hL‖ *
        ((x ^ 2 + y ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left hAM
            (mul_nonneg (abs_nonneg κ)
              (norm_nonneg (edp079H02CurvatureCompletionToSlopeLp hL)))
    _ = (|κ| * ‖edp079H02CurvatureCompletionToSlopeLp hL‖ *
        (1 / ε + 1 / ρ)) * E := by
          rw [hx2, hy2]
          dsimp [E]
          field_simp

/-- The unforced Family B weak force: the linear beam and transport terms
from the shared weak formulation, plus the Von Kármán potential force. -/
noncomputable def edp079CubicBeamWeakForceDualB {L : ℝ} (hL : 0 < L)
    (ε ν γ κ c : ℝ) (u : edp079H02CurvatureCompletion hL)
    (v vx : edp079P9SpatialLp L) :
    edp079H02CurvatureCompletion hL →L[ℝ] ℝ :=
  edp079CurvatureWeakForceDual hL ε ν γ κ 0 u v vx 0 +
    edp079CubicBeamForceB hL c u

theorem edp079_cubic_beam_weak_force_dualB_apply {L : ℝ} (hL : 0 < L)
    (ε ν γ κ c : ℝ) (u : edp079H02CurvatureCompletion hL)
    (v vx : edp079P9SpatialLp L) (φ : edp079H02CurvatureCompletion hL) :
    edp079CubicBeamWeakForceDualB hL ε ν γ κ c u v vx φ =
      edp079CurvatureWeakForce hL ε ν γ κ 0 u v vx 0 φ +
        edp079CubicBeamForcePairingB hL c u φ := by
  simp [edp079CubicBeamWeakForceDualB, edp079_curvature_weak_force_dual_apply,
    edp079_cubic_beam_forceB_apply]

theorem edp079_cubic_beam_weak_force_dualB_norm {L : ℝ} (hL : 0 < L)
    (ε ν γ κ c : ℝ) (u : edp079H02CurvatureCompletion hL)
    (v vx : edp079P9SpatialLp L) :
    let J := edp079H02CurvatureCompletionToValueLp hL
    let S := edp079H02CurvatureCompletionToSlopeLp hL
    ‖edp079CubicBeamWeakForceDualB hL ε ν γ κ c u v vx‖ ≤
      |ε| * ‖u‖ + |ν| * ‖S‖ * ‖vx‖ + |γ| * ‖J‖ * ‖v‖ +
        |κ| * ‖S‖ * ‖J‖ * ‖u‖ + |c| * L ^ 4 * ‖u‖ ^ 3 := by
  let J := edp079H02CurvatureCompletionToValueLp hL
  let S := edp079H02CurvatureCompletionToSlopeLp hL
  apply ContinuousLinearMap.opNorm_le_bound
  · positivity
  · intro φ
    rw [← Real.norm_eq_abs, edp079_cubic_beam_weak_force_dualB_apply]
    have hlinear := edp079_curvature_weak_force_bound hL ε ν γ κ 0 u v vx 0 φ
    have hcubic := edp079_cubic_beam_forceB_pairing_bound hL c u φ
    have hlinear' :
        |edp079CurvatureWeakForce hL ε ν γ κ 0 u v vx 0 φ| ≤
          (|ε| * ‖u‖ + |ν| * ‖S‖ * ‖vx‖ + |γ| * ‖J‖ * ‖v‖ +
            |κ| * ‖S‖ * ‖J‖ * ‖u‖) * ‖φ‖ := by
      simpa [edp079CurvatureWeakForce, edp079CurvatureIndurationPairing, J, S]
        using hlinear
    calc
      |edp079CurvatureWeakForce hL ε ν γ κ 0 u v vx 0 φ +
          edp079CubicBeamForcePairingB hL c u φ| ≤
        |edp079CurvatureWeakForce hL ε ν γ κ 0 u v vx 0 φ| +
          |edp079CubicBeamForcePairingB hL c u φ| := abs_add_le _ _
      _ ≤ _ := add_le_add hlinear' hcubic
      _ = _ := by dsimp [J, S]; ring

/-- Coordinate form of the unforced Family B weak Galerkin equation. Each
modal residual is mass times acceleration plus the weak B force. -/
noncomputable def edp079CubicBeamGalerkinModeResidualB {L : ℝ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L) {N : ℕ}
    (a : EDP079GalerkinTrajectory N) (ρ ε ν γ κ c : ℝ) (t : ℝ) (i : Fin N) : ℝ :=
  let basis := (family.finite N).toGalerkinFamily
  let u := edp079GalerkinPhaseCurvature hL basis (a.d t)
  let velocityCurvature := edp079GalerkinPhaseCurvature hL basis (a.dVelocity t)
  ρ * a.dAcceleration t i +
    edp079CubicBeamWeakForceDualB hL ε ν γ κ c u
      (edp079H02CurvatureCompletionToValueLp hL velocityCurvature)
      (edp079H02CurvatureCompletionToSlopeLp hL velocityCurvature)
      (edp079GalerkinModeCurvature hL (basis.mode i))

/-- A Family B Galerkin trajectory solves the finite modal ODE when
all the coordinate residuals vanish. -/
def edp079CubicBeamGalerkinSystemB {L : ℝ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L) {N : ℕ}
    (a : EDP079GalerkinTrajectory N) (ρ ε ν γ κ c : ℝ) : Prop :=
  ∀ t i, edp079CubicBeamGalerkinModeResidualB hL family a ρ ε ν γ κ c t i = 0

/-- The modal Family B ODE transfers exactly to the projected weak-force
identity on the curvature completion. -/
theorem edp079_cubic_beam_galerkin_acceleration_weak_forceB
    {L : ℝ} (hL : 0 < L) (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (a : EDP079GalerkinTrajectory N) (ρ ε ν γ κ c t : ℝ)
    (hs : ∀ i : Fin N,
      edp079CubicBeamGalerkinModeResidualB hL family a ρ ε ν γ κ c t i = 0)
    (φ : edp079H02CurvatureCompletion hL) :
    let basis := (family.finite N).toGalerkinFamily
    let J := edp079H02CurvatureCompletionToValueLp hL
    let S := edp079H02CurvatureCompletionToSlopeLp hL
    let u := edp079GalerkinPhaseCurvature hL basis (a.d t)
    let velocityCurvature := edp079GalerkinPhaseCurvature hL basis (a.dVelocity t)
    ρ * ⟪edp079GalerkinAccelerationLp hL basis a t, J φ⟫_ℝ =
      - edp079CubicBeamWeakForceDualB hL ε ν γ κ c u
        (J velocityCurvature) (S velocityCurvature)
        (edp079GalerkinH02Projection hL family N φ) := by
  dsimp only
  let basis := (family.finite N).toGalerkinFamily
  let J := edp079H02CurvatureCompletionToValueLp hL
  let S := edp079H02CurvatureCompletionToSlopeLp hL
  let u := edp079GalerkinPhaseCurvature hL basis (a.d t)
  let velocityCurvature := edp079GalerkinPhaseCurvature hL basis (a.dVelocity t)
  let G := edp079CubicBeamWeakForceDualB hL ε ν γ κ c u
    (J velocityCurvature) (S velocityCurvature)
  have hprojection :
      G (edp079GalerkinH02Projection hL family N φ) =
        ∑ i : Fin N,
          ⟪J φ, edp079H02ValueLp hL (basis.mode i)⟫_ℝ *
            G (edp079GalerkinModeCurvature hL (basis.mode i)) := by
    rw [edp079_galerkin_h02_projection_apply]
    simp only [edp079GalerkinPhaseCurvature, map_sum, map_smul, smul_eq_mul]
    simp [basis, J]
  rw [edp079_galerkin_acceleration_coordinates_pairing]
  have hcoordinate (i : Fin N) :
      ρ * a.dAcceleration t i +
        G (edp079GalerkinModeCurvature hL (basis.mode i)) = 0 := by
    have hi := hs i
    change ρ * a.dAcceleration t i +
      G (edp079GalerkinModeCurvature hL (basis.mode i)) = 0 at hi
    exact hi
  calc
    ρ * ∑ i : Fin N, a.dAcceleration t i *
        ⟪J φ, edp079H02ValueLp hL (basis.mode i)⟫_ℝ =
      ∑ i : Fin N, (ρ * a.dAcceleration t i) *
        ⟪J φ, edp079H02ValueLp hL (basis.mode i)⟫_ℝ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = -∑ i : Fin N, ⟪J φ, edp079H02ValueLp hL (basis.mode i)⟫_ℝ *
        G (edp079GalerkinModeCurvature hL (basis.mode i)) := by
          have hacc (i : Fin N) :
              ρ * a.dAcceleration t i =
                -G (edp079GalerkinModeCurvature hL (basis.mode i)) := by
            linarith [hcoordinate i]
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro i _
          rw [hacc]
          ring
    _ = -G (edp079GalerkinH02Projection hL family N φ) := by
          rw [hprojection]

private theorem cubic_beam_modal_value_inner {L : ℝ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L) (N : ℕ) (i j : Fin N) :
    ⟪edp079H02ValueLp hL ((family.finite N).toGalerkinFamily.mode i),
      edp079H02ValueLp hL ((family.finite N).toGalerkinFamily.mode j)⟫_ℝ =
      if i = j then 1 else 0 := by
  have hm := congrFun (congrFun (family.finite N).mass_orthonormal i) j
  have hh :
      ⟪edp079H02ValueLp hL ((family.finite N).toGalerkinFamily.mode i),
        edp079H02ValueLp hL ((family.finite N).toGalerkinFamily.mode j)⟫_ℝ =
      ∫ x, ((family.finite N).toGalerkinFamily.mode i).phi x *
        ((family.finite N).toGalerkinFamily.mode j).phi x ∂edp079P4SpaceMeasure L := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [
      (edp079H02ValueMemLp hL
        ((family.finite N).toGalerkinFamily.mode i)).coeFn_toLp,
      (edp079H02ValueMemLp hL
        ((family.finite N).toGalerkinFamily.mode j)).coeFn_toLp] with x hi hj
    simp only [edp079H02ValueLp, Real.inner_apply, hi, hj]
  rw [hh]
  simpa only [edp079GalerkinMassMatrix_apply, edp079GalerkinMassCoefficient,
    Matrix.one_apply, intervalIntegral.integral_of_le hL.le,
    ← integral_Icc_eq_integral_Ioc, edp079P4SpaceMeasure] using hm

private theorem cubic_beam_phase_curvature_projection_eq
    {L : ℝ} (hL : 0 < L) (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (d : EDP079GalerkinCoefficients N) :
    edp079GalerkinH02Projection hL family N
      (edp079GalerkinPhaseCurvature hL
        ((family.finite N).toGalerkinFamily) d) =
      edp079GalerkinPhaseCurvature hL
        ((family.finite N).toGalerkinFamily) d := by
  rw [edp079_galerkin_h02_projection_apply]
  congr 1
  funext i
  have hvalue :
      edp079H02CurvatureCompletionToValueLp hL
        (edp079GalerkinPhaseCurvature hL
          ((family.finite N).toGalerkinFamily) d) =
        ∑ j : Fin N, d j • edp079H02ValueLp hL
          ((family.finite N).toGalerkinFamily.mode j) := by
    simp [edp079GalerkinPhaseCurvature, edp079GalerkinModeCurvature,
      edp079H02_regular_curvatureCompletionToValueLp]
  rw [hvalue]
  simp only [sum_inner, real_inner_smul_left,
    cubic_beam_modal_value_inner hL family N, mul_ite, mul_one, mul_zero]
  simp

/-- The Family B modal residual implies the weak balance tested by the
velocity. The mass projection fixes every finite Galerkin velocity field. -/
theorem edp079_cubic_beam_galerkin_energyB_hasDerivAt
    {L : ℝ} (hL : 0 < L) (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (a : EDP079GalerkinTrajectory N)
    (ρ ε ν γ κ c t : ℝ)
    (hs : ∀ i : Fin N,
      edp079CubicBeamGalerkinModeResidualB hL family a
        ρ ε ν γ κ c t i = 0) :
    HasDerivAt
      (fun s => edp079CubicBeamEnergyB hL ρ ε c
        (edp079GalerkinPhaseCurvature hL
          ((family.finite N).toGalerkinFamily) (a.d s))
        (edp079H02CurvatureCompletionToValueLp hL
          (edp079GalerkinPhaseCurvature hL
            ((family.finite N).toGalerkinFamily) (a.dVelocity s))))
      (-(ν * ‖edp079H02CurvatureCompletionToSlopeLp hL
          (edp079GalerkinPhaseCurvature hL
            ((family.finite N).toGalerkinFamily) (a.dVelocity t))‖ ^ 2 +
        γ * ‖edp079H02CurvatureCompletionToValueLp hL
          (edp079GalerkinPhaseCurvature hL
            ((family.finite N).toGalerkinFamily) (a.dVelocity t))‖ ^ 2 +
        κ * ⟪edp079H02CurvatureCompletionToSlopeLp hL
            (edp079GalerkinPhaseCurvature hL
              ((family.finite N).toGalerkinFamily) (a.d t)),
          edp079H02CurvatureCompletionToValueLp hL
            (edp079GalerkinPhaseCurvature hL
              ((family.finite N).toGalerkinFamily) (a.dVelocity t))⟫_ℝ)) t := by
  let basis := (family.finite N).toGalerkinFamily
  let J := edp079H02CurvatureCompletionToValueLp hL
  let S := edp079H02CurvatureCompletionToSlopeLp hL
  let u := fun s => edp079GalerkinPhaseCurvature hL basis (a.d s)
  let v := fun s => edp079GalerkinPhaseCurvature hL basis (a.dVelocity s)
  let acceleration := fun s =>
    edp079GalerkinPhaseCurvature hL basis (a.dAcceleration s)
  have hu : HasDerivAt u (v t) t := by
    exact edp079_galerkin_phase_curvature_hasDerivAt hL basis a.d
      (a.dVelocity t) t (a.hasDerivAt_d t)
  have hv : HasDerivAt v (acceleration t) t := by
    exact edp079_galerkin_phase_curvature_hasDerivAt hL basis a.dVelocity
      (a.dAcceleration t) t (a.hasDerivAt_dVelocity t)
  have hacc :
      J (acceleration t) = edp079GalerkinAccelerationLp hL basis a t := by
    simp [J, acceleration, edp079GalerkinPhaseCurvature,
      edp079GalerkinAccelerationLp, edp079GalerkinModeCurvature,
      edp079H02_regular_curvatureCompletionToValueLp]
  have hprojection :
      edp079GalerkinH02Projection hL family N (v t) = v t := by
    exact cubic_beam_phase_curvature_projection_eq hL family (a.dVelocity t)
  have hmass := edp079_cubic_beam_galerkin_acceleration_weak_forceB
    hL family a ρ ε ν γ κ c t hs (v t)
  dsimp only [J, S, u, v, basis] at hmass
  rw [hprojection] at hmass
  have hforce :
      edp079CubicBeamWeakForceDualB hL ε ν γ κ c
        (edp079GalerkinPhaseCurvature hL
          ((family.finite N).toGalerkinFamily) (a.d t))
        (J (v t)) (S (v t)) (v t) =
      ε * ⟪edp079GalerkinPhaseCurvature hL
          ((family.finite N).toGalerkinFamily) (a.d t), v t⟫_ℝ +
      ν * ‖S (v t)‖ ^ 2 + γ * ‖J (v t)‖ ^ 2 +
      κ * ⟪S (edp079GalerkinPhaseCurvature hL
          ((family.finite N).toGalerkinFamily) (a.d t)), J (v t)⟫_ℝ +
      edp079CubicBeamForcePairingB hL c
        (edp079GalerkinPhaseCurvature hL
          ((family.finite N).toGalerkinFamily) (a.d t)) (v t) := by
    rw [edp079_cubic_beam_weak_force_dualB_apply]
    simp [edp079CurvatureWeakForce, edp079CurvatureIndurationPairing,
      edp079SpectralIndurationPairing, J, S]
  have hbalance :
      ρ * ⟪J (acceleration t), J (v t)⟫_ℝ +
        ε * ⟪u t, v t⟫_ℝ +
        ν * ‖S (v t)‖ ^ 2 + γ * ‖J (v t)‖ ^ 2 +
        κ * ⟪S (u t), J (v t)⟫_ℝ +
        edp079CubicBeamForcePairingB hL c (u t) (v t) = 0 := by
    have hmass' := hmass
    rw [← hacc, hforce] at hmass'
    dsimp [u, v, acceleration, J, S, basis] at hmass' ⊢
    linarith
  have henergy := edp079_cubic_beam_energyB_hasDerivAt_of_weak_balance
    hL ρ ε ν γ κ c u v acceleration (fun _ => 0) t hu hv
    (by simpa [u, v, acceleration, J, S] using hbalance)
  simpa [u, v, J, S] using henergy

/-- Pointwise dual acceleration bound for Family B. The right-hand side
uses only spatial energy, velocity, and velocity-gradient norms and is
independent of the modal dimension. -/
theorem edp079_cubic_beam_galerkin_acceleration_dual_boundB
    {L : ℝ} (hL : 0 < L) (family : EDP079SpectralEigenGalerkinFamily L)
    {N : ℕ} (a : EDP079GalerkinTrajectory N) (ρ ε ν γ κ c t : ℝ)
    (hs : ∀ i : Fin N,
      edp079CubicBeamGalerkinModeResidualB hL family a ρ ε ν γ κ c t i = 0)
    (φ : edp079H02CurvatureCompletion hL) :
    let basis := (family.finite N).toGalerkinFamily
    let J := edp079H02CurvatureCompletionToValueLp hL
    let S := edp079H02CurvatureCompletionToSlopeLp hL
    let u := edp079GalerkinPhaseCurvature hL basis (a.d t)
    let velocityCurvature := edp079GalerkinPhaseCurvature hL basis (a.dVelocity t)
    |ρ * ⟪edp079GalerkinAccelerationLp hL basis a t, J φ⟫_ℝ| ≤
      (|ε| * ‖u‖ + |ν| * ‖S‖ *
        ‖S velocityCurvature‖ + |γ| * ‖J‖ *
        ‖J velocityCurvature‖ + |κ| * ‖S‖ * ‖J‖ * ‖u‖ +
        |c| * L ^ 4 * ‖u‖ ^ 3) * ‖φ‖ := by
  dsimp only
  let basis := (family.finite N).toGalerkinFamily
  let J := edp079H02CurvatureCompletionToValueLp hL
  let S := edp079H02CurvatureCompletionToSlopeLp hL
  let u := edp079GalerkinPhaseCurvature hL basis (a.d t)
  let velocityCurvature := edp079GalerkinPhaseCurvature hL basis (a.dVelocity t)
  let G := edp079CubicBeamWeakForceDualB hL ε ν γ κ c u
    (J velocityCurvature) (S velocityCurvature)
  have htransfer :=
    edp079_cubic_beam_galerkin_acceleration_weak_forceB hL family a ρ ε ν γ κ c t hs φ
  rw [htransfer, abs_neg, ← Real.norm_eq_abs]
  calc
    ‖G (edp079GalerkinH02Projection hL family N φ)‖ ≤
        ‖G‖ * ‖edp079GalerkinH02Projection hL family N φ‖ := G.le_opNorm _
    _ ≤ (|ε| * ‖u‖ + |ν| * ‖S‖ * ‖S velocityCurvature‖ +
        |γ| * ‖J‖ * ‖J velocityCurvature‖ + |κ| * ‖S‖ * ‖J‖ * ‖u‖ +
        |c| * L ^ 4 * ‖u‖ ^ 3) *
          ‖edp079GalerkinH02Projection hL family N φ‖ := by
      exact mul_le_mul_of_nonneg_right
        (edp079_cubic_beam_weak_force_dualB_norm hL ε ν γ κ c u
          (J velocityCurvature) (S velocityCurvature))
        (norm_nonneg _)
    _ ≤ (|ε| * ‖u‖ + |ν| * ‖S‖ * ‖S velocityCurvature‖ +
        |γ| * ‖J‖ * ‖J velocityCurvature‖ + |κ| * ‖S‖ * ‖J‖ * ‖u‖ +
        |c| * L ^ 4 * ‖u‖ ^ 3) * ‖φ‖ := by
      apply mul_le_mul_of_nonneg_left
        (edp079_galerkin_h02_projection_norm_le hL family N φ)
      positivity

set_option maxHeartbeats 1000000 in
/-- Integrating the pointwise Family B force bound gives a dimension-uniform
L²-in-time acceleration bound from a uniform energy bound and integrated
slope dissipation. The latter remains an explicit hypothesis; it is not
inferred here from the modal ODE. -/
theorem edp079_cubic_beam_acceleration_curvature_dual_uniform_L2_of_bounds
    {L T : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n)
    {ρ ε ν γ κ c E₀ D : ℝ} (hρ : 0 < ρ) (hε : 0 < ε)
    (hc : 0 ≤ c) (hD0 : 0 ≤ D)
    (hs : ∀ j t, t ∈ Set.Icc (0 : ℝ) T → ∀ k : Fin j,
      edp079CubicBeamGalerkinModeResidualB hL family (a j)
        ρ ε ν γ κ c t k = 0)
    (ha : ∀ j, Continuous (a j).dAcceleration)
    (hE : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
      edp079CubicBeamEnergyB hL ρ ε c
        (edp079GalerkinPhaseCurvature hL
          ((family.finite j).toGalerkinFamily) ((a j).d t))
        (edp079H02CurvatureCompletionToValueLp hL
          (edp079GalerkinPhaseCurvature hL
            ((family.finite j).toGalerkinFamily) ((a j).dVelocity t))) ≤ E₀)
    (hD : ∀ j,
      (∫ t in (0 : ℝ)..T,
        ‖edp079H02CurvatureCompletionToSlopeLp hL
          (edp079GalerkinPhaseCurvature hL
            (family.finite j).toGalerkinFamily ((a j).dVelocity t))‖ ^ 2) ≤ D) :
    let J := edp079H02CurvatureCompletionToValueLp hL
    let U := √(2 * E₀ / ε)
    let V := √(2 * E₀ / ρ)
    let C₀ := |ε| * U + |γ| * ‖J‖ * V + |κ| *
      ‖edp079H02CurvatureCompletionToSlopeLp hL‖ * ‖J‖ * U +
      |c| * L ^ 4 * U ^ 3
    let C₁ := |ν| * ‖edp079H02CurvatureCompletionToSlopeLp hL‖
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j,
      (∫ t in (0 : ℝ)..T,
        ‖ρ • ((innerSL ℝ (edp079GalerkinAccelerationLp hL
          (family.finite j).toGalerkinFamily (a j) t)).comp
          (edp079H02CurvatureCompletionToValueLp hL))‖ ^ 2) ≤ B ∧
      B ≤ 2 * T * C₀ ^ 2 + 2 * C₁ ^ 2 * D := by
  dsimp only
  let J := edp079H02CurvatureCompletionToValueLp hL
  let S := edp079H02CurvatureCompletionToSlopeLp hL
  let U := √(2 * E₀ / ε)
  let V := √(2 * E₀ / ρ)
  let C₀ := |ε| * U + |γ| * ‖J‖ * V + |κ| * ‖S‖ * ‖J‖ * U +
    |c| * L ^ 4 * U ^ 3
  let C₁ := |ν| * ‖S‖
  have hU0 : 0 ≤ U := Real.sqrt_nonneg _
  have hV0 : 0 ≤ V := Real.sqrt_nonneg _
  have hC₀ : 0 ≤ C₀ := by positivity
  have hC₁ : 0 ≤ C₁ := by positivity
  refine ⟨2 * T * C₀ ^ 2 + 2 * C₁ ^ 2 * D, ?_, fun j => ?_⟩
  · positivity
  · let basis := (family.finite j).toGalerkinFamily
    let y : ℝ → ℝ := fun t =>
      ‖S (edp079GalerkinPhaseCurvature hL basis ((a j).dVelocity t))‖
    let accelerationDual : ℝ → edp079H02CurvatureCompletion hL →L[ℝ] ℝ :=
      fun t => ρ • ((innerSL ℝ
        (edp079GalerkinAccelerationLp hL basis (a j) t)).comp J)
    have hcurvature :
        Continuous (fun t =>
          edp079GalerkinPhaseCurvature hL basis ((a j).dVelocity t)) := by
      apply continuous_iff_continuousAt.2
      intro t
      exact (edp079_galerkin_phase_curvature_hasDerivAt hL basis
        (a j).dVelocity ((a j).dAcceleration t) t
        ((a j).hasDerivAt_dVelocity t)).continuousAt
    have hy : Continuous y := by
      dsimp [y]
      exact (S.continuous.comp hcurvature).norm
    have haccInt :=
      (edp079_galerkin_acceleration_curvature_dual_time_integrable
        (T := T) hL basis (a j) ρ (ha j)).2
    have hmajorantInt :
        IntervalIntegrable
          (fun t => 2 * C₀ ^ 2 + 2 * C₁ ^ 2 * y t ^ 2)
          volume 0 T := by
      have hcontinuous :
          Continuous (fun t => 2 * C₀ ^ 2 + 2 * C₁ ^ 2 * y t ^ 2) :=
        continuous_const.add (continuous_const.mul (hy.pow 2))
      exact hcontinuous.continuousOn.intervalIntegrable
    have hD' :
        (∫ t in (0 : ℝ)..T, y t ^ 2) ≤ D := by
      simpa [y, S] using hD j
    have hpoint : ∀ t ∈ Set.Icc (0 : ℝ) T,
        ‖accelerationDual t‖ ≤ C₀ + C₁ * y t := by
      intro t ht
      let u := edp079GalerkinPhaseCurvature hL basis ((a j).d t)
      let velocityCurvature :=
        edp079GalerkinPhaseCurvature hL basis ((a j).dVelocity t)
      have hfields := edp079_cubic_beam_energyB_controls_fields
        hL hρ hε hc u (J velocityCurvature) (hE j t ht)
      have hu : ‖u‖ ≤ U := by
        have hroot := Real.sqrt_le_sqrt hfields.2
        have hnorm : Real.sqrt (‖u‖ ^ 2) = ‖u‖ := by
          rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
        rw [← hnorm]
        exact hroot
      have hv : ‖J velocityCurvature‖ ≤ V := by
        have hroot := Real.sqrt_le_sqrt hfields.1
        have hnorm : Real.sqrt (‖J velocityCurvature‖ ^ 2) =
            ‖J velocityCurvature‖ := by
          rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
        rw [← hnorm]
        exact hroot
      have hcoeff :
          |ε| * ‖u‖ + |ν| * ‖S‖ * ‖S velocityCurvature‖ +
            |γ| * ‖J‖ * ‖J velocityCurvature‖ +
            |κ| * ‖S‖ * ‖J‖ * ‖u‖ + |c| * L ^ 4 * ‖u‖ ^ 3 ≤
          C₀ + C₁ * ‖S velocityCurvature‖ := by
        have hε : |ε| * ‖u‖ ≤ |ε| * U :=
          mul_le_mul_of_nonneg_left hu (abs_nonneg ε)
        have hγ : |γ| * ‖J‖ * ‖J velocityCurvature‖ ≤
            |γ| * ‖J‖ * V :=
          mul_le_mul_of_nonneg_left hv
            (mul_nonneg (abs_nonneg γ) (norm_nonneg J))
        have hκ : |κ| * ‖S‖ * ‖J‖ * ‖u‖ ≤
            |κ| * ‖S‖ * ‖J‖ * U := by
          exact mul_le_mul_of_nonneg_left hu
            (mul_nonneg
              (mul_nonneg (abs_nonneg κ) (norm_nonneg S))
              (norm_nonneg J))
        have hU3 : ‖u‖ ^ 3 ≤ U ^ 3 :=
          pow_le_pow_left₀ (norm_nonneg _) hu 3
        have hnonneg : 0 ≤ |c| * L ^ 4 :=
          mul_nonneg (abs_nonneg c) (by positivity)
        have hcubic : |c| * L ^ 4 * ‖u‖ ^ 3 ≤
            |c| * L ^ 4 * U ^ 3 :=
          mul_le_mul_of_nonneg_left hU3 hnonneg
        calc
          _ ≤ |ε| * U + |ν| * ‖S‖ * ‖S velocityCurvature‖ +
              |γ| * ‖J‖ * V + |κ| * ‖S‖ * ‖J‖ * U +
              |c| * L ^ 4 * U ^ 3 := by
            dsimp [u, velocityCurvature] at hε hγ hκ hcubic ⊢
            nlinarith
          _ = C₀ + C₁ * ‖S velocityCurvature‖ := by
            dsimp [C₀, C₁]
            ring
      apply ContinuousLinearMap.opNorm_le_bound (accelerationDual t)
        (by positivity)
      intro φ
      change ‖ρ * ⟪edp079GalerkinAccelerationLp hL basis (a j) t,
        J φ⟫_ℝ‖ ≤ (C₀ + C₁ * y t) * ‖φ‖
      rw [Real.norm_eq_abs]
      have hforceRaw := edp079_cubic_beam_galerkin_acceleration_dual_boundB
        hL family (a j) ρ ε ν γ κ c t (hs j t ht) φ
      have hforce :
          |ρ * ⟪edp079GalerkinAccelerationLp hL basis (a j) t,
              J φ⟫_ℝ| ≤
            (|ε| * ‖u‖ + |ν| * ‖S‖ * ‖S velocityCurvature‖ +
              |γ| * ‖J‖ * ‖J velocityCurvature‖ +
              |κ| * ‖S‖ * ‖J‖ * ‖u‖ + |c| * L ^ 4 * ‖u‖ ^ 3) * ‖φ‖ := by
        simpa [basis, u, velocityCurvature, J, S] using hforceRaw
      calc
        |ρ * ⟪edp079GalerkinAccelerationLp hL basis (a j) t,
            J φ⟫_ℝ| ≤
          (|ε| * ‖u‖ + |ν| * ‖S‖ * ‖S velocityCurvature‖ +
            |γ| * ‖J‖ * ‖J velocityCurvature‖ +
            |κ| * ‖S‖ * ‖J‖ * ‖u‖ + |c| * L ^ 4 * ‖u‖ ^ 3) * ‖φ‖ := hforce
        _ ≤ (C₀ + C₁ * y t) * ‖φ‖ :=
          mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
    have hsq : ∀ t ∈ Set.Icc (0 : ℝ) T,
        ‖accelerationDual t‖ ^ 2 ≤ 2 * C₀ ^ 2 + 2 * C₁ ^ 2 * y t ^ 2 := by
      intro t ht
      have hy0 : 0 ≤ y t := norm_nonneg _
      have hsum : 0 ≤ C₀ + C₁ * y t :=
        add_nonneg hC₀ (mul_nonneg hC₁ hy0)
      have hle := hpoint t ht
      have hleSq :=
        (sq_le_sq₀ (norm_nonneg (accelerationDual t)) hsum).2 hle
      nlinarith [sq_nonneg (C₀ - C₁ * y t)]
    have hIntegral :
        (∫ t in (0 : ℝ)..T, ‖accelerationDual t‖ ^ 2) ≤
          ∫ t in (0 : ℝ)..T, 2 * C₀ ^ 2 + 2 * C₁ ^ 2 * y t ^ 2 :=
      intervalIntegral.integral_mono_on hT haccInt hmajorantInt
        (fun t ht => hsq t ht)
    have hIntegralEq :
        (∫ t in (0 : ℝ)..T, 2 * C₀ ^ 2 + 2 * C₁ ^ 2 * y t ^ 2) =
          2 * T * C₀ ^ 2 + 2 * C₁ ^ 2 *
            (∫ t in (0 : ℝ)..T, y t ^ 2) := by
      have hconst : IntervalIntegrable (fun _ : ℝ => 2 * C₀ ^ 2)
          volume 0 T := intervalIntegrable_const
      have hterm : IntervalIntegrable (fun t : ℝ => 2 * C₁ ^ 2 * y t ^ 2)
          volume 0 T := by
        exact ((hy.pow 2).continuousOn.intervalIntegrable).const_mul _
      rw [intervalIntegral.integral_add hconst hterm]
      simp [intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
      ring
    refine ⟨?_, ?_⟩
    · rw [hIntegralEq] at hIntegral
      calc
        _ ≤ 2 * T * C₀ ^ 2 + 2 * C₁ ^ 2 *
            (∫ t in (0 : ℝ)..T, y t ^ 2) := hIntegral
        _ ≤ 2 * T * C₀ ^ 2 + 2 * C₁ ^ 2 * D := by
          have hmult : 0 ≤ 2 * C₁ ^ 2 := by positivity
          simpa [add_comm] using
            add_le_add_left
              (mul_le_mul_of_nonneg_left hD' hmult) (2 * T * C₀ ^ 2)
    · exact le_rfl

set_option maxHeartbeats 1000000 in
/-- The unforced Family B modal system yields a uniform energy bound and
integrated slope dissipation from a uniform initial-energy bound. The
transport contribution is controlled by the explicit Gronwall rate. -/
theorem edp079_cubic_beam_energyB_uniform_bounds_from_initial_energy
    {L T : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    (family : EDP079SpectralEigenGalerkinFamily L)
    {ρ ε ν γ κ c Einit : ℝ}
    (hρ : 0 < ρ) (hε : 0 < ε) (hν : 0 < ν)
    (hγ : 0 ≤ γ) (hc : 0 ≤ c) (hEinit : 0 ≤ Einit)
    (a : ∀ n, EDP079GalerkinTrajectory n)
    (hs : ∀ j t, t ∈ Set.Icc (0 : ℝ) T → ∀ i : Fin j,
      edp079CubicBeamGalerkinModeResidualB hL family (a j)
        ρ ε ν γ κ c t i = 0)
    (hInitial : ∀ j,
      edp079CubicBeamEnergyB hL ρ ε c
        (edp079GalerkinPhaseCurvature hL
          ((family.finite j).toGalerkinFamily) ((a j).d 0))
        (edp079H02CurvatureCompletionToValueLp hL
          (edp079GalerkinPhaseCurvature hL
            ((family.finite j).toGalerkinFamily) ((a j).dVelocity 0))) ≤ Einit) :
    let S := edp079H02CurvatureCompletionToSlopeLp hL
    let K := |κ| * ‖S‖ * (1 / ε + 1 / ρ)
    let E₀ := Einit * Real.exp (K * T)
    let D := (Einit + K * T * E₀) / ν
    (∀ j t, t ∈ Set.Icc (0 : ℝ) T →
      edp079CubicBeamEnergyB hL ρ ε c
        (edp079GalerkinPhaseCurvature hL
          ((family.finite j).toGalerkinFamily) ((a j).d t))
        (edp079H02CurvatureCompletionToValueLp hL
          (edp079GalerkinPhaseCurvature hL
            ((family.finite j).toGalerkinFamily) ((a j).dVelocity t))) ≤ E₀) ∧
    (∀ j, (∫ t in (0 : ℝ)..T,
      ‖edp079H02CurvatureCompletionToSlopeLp hL
        (edp079GalerkinPhaseCurvature hL
          ((family.finite j).toGalerkinFamily) ((a j).dVelocity t))‖ ^ 2) ≤ D) := by
  dsimp only
  let J := edp079H02CurvatureCompletionToValueLp hL
  let S := edp079H02CurvatureCompletionToSlopeLp hL
  let K := |κ| * ‖S‖ * (1 / ε + 1 / ρ)
  let Ebound := Einit * Real.exp (K * T)
  let Dbound := (Einit + K * T * Ebound) / ν
  let u := fun j t =>
    edp079GalerkinPhaseCurvature hL
      ((family.finite j).toGalerkinFamily) ((a j).d t)
  let v := fun j t =>
    edp079GalerkinPhaseCurvature hL
      ((family.finite j).toGalerkinFamily) ((a j).dVelocity t)
  let energy := fun j t =>
    edp079CubicBeamEnergyB hL ρ ε c (u j t) (J (v j t))
  let dissipation := fun j t =>
    ν * ‖S (v j t)‖ ^ 2 + γ * ‖J (v j t)‖ ^ 2
  let transport := fun j t => ⟪S (u j t), J (v j t)⟫_ℝ
  let energyRate := fun j t => -(dissipation j t + κ * transport j t)
  have hK0 : 0 ≤ K := by positivity
  have hEbound0 : 0 ≤ Ebound := by positivity
  have hDeriv (j : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
      HasDerivAt (energy j) (energyRate j t) t := by
    have h := edp079_cubic_beam_galerkin_energyB_hasDerivAt hL family
      (a j) ρ ε ν γ κ c t (hs j t ht)
    simpa [energy, energyRate, dissipation, transport, u, v, J, S] using h
  have hDissipation (j : ℕ) (t : ℝ) :
      0 ≤ dissipation j t := by
    dsimp [dissipation]
    positivity
  have hTransport (j : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
      |κ| * |transport j t| ≤ K * energy j t := by
    have h := edp079_cubic_beam_transport_power_le_energyB hL hρ hε hc
      (u j t) (J (v j t)) κ
    simpa [K, transport, energy, u, v, J, S] using h
  have hEnergyUniform : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
      energy j t ≤ Ebound := by
    intro j t ht
    have hGronwall := edp079EnergyPath_groenwall_bound_of_transport_on_interval
      hT (energy j) (dissipation j) (transport j)
      (hDeriv j) (fun s hs => hDissipation j s)
      (hTransport j)
    have hPath := hGronwall t ht
    have hInitial' : energy j 0 ≤ Einit := by
      simpa [energy, u, v, J] using hInitial j
    have hAt : energy j t ≤ Einit * Real.exp (K * t) := by
      calc
        energy j t ≤ energy j 0 * Real.exp (K * t) := hPath
        _ ≤ Einit * Real.exp (K * t) :=
          mul_le_mul_of_nonneg_right hInitial' (Real.exp_pos _).le
    have hKt : K * t ≤ K * T :=
      mul_le_mul_of_nonneg_left ht.2 hK0
    calc
      energy j t ≤ Einit * Real.exp (K * t) := hAt
      _ ≤ Ebound :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hKt) hEinit
  refine ⟨?_, ?_⟩
  · intro j t ht
    simpa [energy, Ebound, u, v, J, K, S] using hEnergyUniform j t ht
  · intro j
    let basis := (family.finite j).toGalerkinFamily
    let ySq := fun t => ‖S (v j t)‖ ^ 2
    have huCont : Continuous (u j) := by
      dsimp [u]
      exact edp079_galerkin_phase_curvature_continuous hL basis (a j)
    have hvCont : Continuous (v j) := by
      apply continuous_iff_continuousAt.2
      intro t
      exact (edp079_galerkin_phase_curvature_hasDerivAt hL basis
        (a j).dVelocity ((a j).dAcceleration t) t
        ((a j).hasDerivAt_dVelocity t)).continuousAt
    have hySqCont : Continuous ySq :=
      (S.continuous.comp hvCont).norm.pow 2
    have hJVCont : Continuous (fun t => J (v j t)) :=
      J.continuous.comp hvCont
    have hSUCont : Continuous (fun t => S (u j t)) :=
      S.continuous.comp huCont
    have hTransportCont : Continuous (transport j) := by
      dsimp [transport]
      exact continuous_inner.comp (hSUCont.prodMk hJVCont)
    have hDissCont : Continuous (dissipation j) := by
      dsimp [dissipation]
      exact (continuous_const.mul hySqCont).add
        (continuous_const.mul (hJVCont.norm.pow 2))
    have hRateCont : Continuous (energyRate j) := by
      dsimp [energyRate]
      exact (hDissCont.add (continuous_const.mul hTransportCont)).neg
    have hRateInt : IntervalIntegrable (energyRate j) volume 0 T :=
      hRateCont.continuousOn.intervalIntegrable
    have hySqInt : IntervalIntegrable ySq volume 0 T :=
      hySqCont.continuousOn.intervalIntegrable
    have hLeftCont : Continuous (fun t => energyRate j t + ν * ySq t) :=
      hRateCont.add (continuous_const.mul hySqCont)
    have hLeftInt : IntervalIntegrable
        (fun t => energyRate j t + ν * ySq t) volume 0 T :=
      hLeftCont.continuousOn.intervalIntegrable
    have hRightInt : IntervalIntegrable (fun _ : ℝ => K * Ebound) volume 0 T :=
      intervalIntegrable_const
    have hPoint (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
        energyRate j t + ν * ySq t ≤ K * Ebound := by
      have hIdentity :
          energyRate j t + ν * ySq t =
            -(γ * ‖J (v j t)‖ ^ 2) - κ * transport j t := by
        dsimp [energyRate, dissipation, ySq]
        ring
      have hSigned : -(κ * transport j t) ≤
          |κ| * |transport j t| := by
        calc
          -(κ * transport j t) ≤ |-(κ * transport j t)| := le_abs_self _
          _ = |κ| * |transport j t| := by rw [abs_neg, abs_mul]
      calc
        energyRate j t + ν * ySq t =
            -(γ * ‖J (v j t)‖ ^ 2) - κ * transport j t := hIdentity
        _ ≤ |κ| * |transport j t| := by
          have hγ : 0 ≤ γ * ‖J (v j t)‖ ^ 2 :=
            mul_nonneg hγ (sq_nonneg _)
          calc
            -(γ * ‖J (v j t)‖ ^ 2) - κ * transport j t =
                -(γ * ‖J (v j t)‖ ^ 2) + -(κ * transport j t) := by ring
            _ ≤ 0 + |κ| * |transport j t| :=
              add_le_add (neg_nonpos.mpr hγ) hSigned
            _ = |κ| * |transport j t| := by ring
        _ ≤ K * energy j t := hTransport j t ht
        _ ≤ K * Ebound :=
          mul_le_mul_of_nonneg_left (hEnergyUniform j t ht) hK0
    have hPointIntegral := intervalIntegral.integral_mono_on hT
      hLeftInt hRightInt hPoint
    have hFTC : (∫ t in (0 : ℝ)..T, energyRate j t) =
        energy j T - energy j 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro t ht
        apply hDeriv j t
        simpa [Set.uIcc_of_le hT] using ht
      · exact hRateInt
    have hLeftEq :
        (∫ t in (0 : ℝ)..T, energyRate j t + ν * ySq t) =
          energy j T - energy j 0 +
            ν * (∫ t in (0 : ℝ)..T, ySq t) := by
      calc
        _ = (∫ t in (0 : ℝ)..T, energyRate j t) +
            (∫ t in (0 : ℝ)..T, ν * ySq t) :=
          intervalIntegral.integral_add hRateInt
            ((continuous_const.mul hySqCont).continuousOn.intervalIntegrable)
        _ = energy j T - energy j 0 +
            ν * (∫ t in (0 : ℝ)..T, ySq t) := by
          rw [hFTC, intervalIntegral.integral_const_mul]
    have hRightEq :
        (∫ t in (0 : ℝ)..T, (fun _ : ℝ => K * Ebound) t) =
          T * (K * Ebound) := by
      simp [intervalIntegral.integral_const]
      ring
    rw [hLeftEq, hRightEq] at hPointIntegral
    have hInit' : energy j 0 ≤ Einit := by
      simpa [energy, u, v, J] using hInitial j
    have hEndNonneg : 0 ≤ energy j T := by
      apply edp079_cubic_beam_energyB_nonneg hL hρ hε hc
    have hSlopeBound :
        ν * (∫ t in (0 : ℝ)..T, ySq t) ≤
          Einit + K * T * Ebound := by
      nlinarith [hPointIntegral, hEndNonneg, hInit']
    have hSlopeBound' :
        (∫ t in (0 : ℝ)..T, ySq t) ≤
          (Einit + K * T * Ebound) / ν := by
      calc
        (∫ t in (0 : ℝ)..T, ySq t) =
            (ν * (∫ t in (0 : ℝ)..T, ySq t)) / ν := by
              field_simp [ne_of_gt hν]
        _ ≤ (Einit + K * T * Ebound) / ν :=
          div_le_div_of_nonneg_right hSlopeBound hν.le
    simpa [Dbound, ySq, v, S, J, basis, K, Ebound] using hSlopeBound'

set_option maxHeartbeats 1000000 in
/-- The Family B modal ODE closes the energy-to-acceleration chain: a
uniform initial-energy bound gives explicit uniform energy and slope-
dissipation bounds, which instantiate the dimension-independent temporal
acceleration estimate. -/
theorem edp079_cubic_beam_acceleration_curvature_dual_uniform_L2_from_initial_energy
    {L T : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n)
    {ρ ε ν γ κ c Einit : ℝ} (hρ : 0 < ρ) (hε : 0 < ε)
    (hν : 0 < ν) (hγ : 0 ≤ γ) (hc : 0 ≤ c) (hEinit : 0 ≤ Einit)
    (hs : ∀ j t, t ∈ Set.Icc (0 : ℝ) T → ∀ k : Fin j,
      edp079CubicBeamGalerkinModeResidualB hL family (a j)
        ρ ε ν γ κ c t k = 0)
    (ha : ∀ j, Continuous (a j).dAcceleration)
    (hInitial : ∀ j,
      edp079CubicBeamEnergyB hL ρ ε c
        (edp079GalerkinPhaseCurvature hL
          ((family.finite j).toGalerkinFamily) ((a j).d 0))
        (edp079H02CurvatureCompletionToValueLp hL
          (edp079GalerkinPhaseCurvature hL
            ((family.finite j).toGalerkinFamily) ((a j).dVelocity 0))) ≤ Einit) :
    let S := edp079H02CurvatureCompletionToSlopeLp hL
    let K := |κ| * ‖S‖ * (1 / ε + 1 / ρ)
    let E₀ := Einit * Real.exp (K * T)
    let D := (Einit + K * T * E₀) / ν
    let J := edp079H02CurvatureCompletionToValueLp hL
    let U := √(2 * E₀ / ε)
    let V := √(2 * E₀ / ρ)
    let C₀ := |ε| * U + |γ| * ‖J‖ * V + |κ| * ‖S‖ * ‖J‖ * U +
      |c| * L ^ 4 * U ^ 3
    let C₁ := |ν| * ‖S‖
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j,
      (∫ t in (0 : ℝ)..T,
        ‖ρ • ((innerSL ℝ (edp079GalerkinAccelerationLp hL
          (family.finite j).toGalerkinFamily (a j) t)).comp J)‖ ^ 2) ≤ B ∧
      B ≤ 2 * T * C₀ ^ 2 + 2 * C₁ ^ 2 * D := by
  dsimp only
  let S := edp079H02CurvatureCompletionToSlopeLp hL
  let K := |κ| * ‖S‖ * (1 / ε + 1 / ρ)
  let Ebound := Einit * Real.exp (K * T)
  let Dbound := (Einit + K * T * Ebound) / ν
  let J := edp079H02CurvatureCompletionToValueLp hL
  have hBounds := edp079_cubic_beam_energyB_uniform_bounds_from_initial_energy
    hL hT family hρ hε hν hγ hc hEinit a hs hInitial
  have hE : ∀ j t, t ∈ Set.Icc (0 : ℝ) T →
      edp079CubicBeamEnergyB hL ρ ε c
        (edp079GalerkinPhaseCurvature hL
          ((family.finite j).toGalerkinFamily) ((a j).d t))
        (J (edp079GalerkinPhaseCurvature hL
          ((family.finite j).toGalerkinFamily) ((a j).dVelocity t))) ≤ Ebound := by
    simpa [Ebound, K, J, S] using hBounds.1
  have hD : ∀ j,
      (∫ t in (0 : ℝ)..T,
        ‖S (edp079GalerkinPhaseCurvature hL
          (family.finite j).toGalerkinFamily ((a j).dVelocity t))‖ ^ 2) ≤ Dbound := by
    simpa [Dbound, Ebound, K, J, S] using hBounds.2
  exact edp079_cubic_beam_acceleration_curvature_dual_uniform_L2_of_bounds
    hL hT family a hρ hε hc (by positivity) hs ha hE hD

#print axioms edp079_cubic_beam_potentialB_nonneg
#print axioms edp079_cubic_beam_forceB_pairing_bound
#print axioms edp079_cubic_beam_forceB_dual_norm
#print axioms edp079_cubic_beam_forceB_is_potential_derivative
#print axioms edp079_cubic_beam_energyB_controls_fields
#print axioms edp079_cubic_beam_energyB_uniform_fields
#print axioms edp079_cubic_beam_energyB_hasDerivAt_of_weak_balance
#print axioms edp079_cubic_beam_transport_power_bound_from_energyB
#print axioms edp079_cubic_beam_weak_force_dualB_norm
#print axioms edp079_cubic_beam_galerkin_acceleration_weak_forceB
#print axioms edp079_cubic_beam_galerkin_acceleration_dual_boundB
#print axioms edp079_cubic_beam_forceB_virial_eq_four_potential
#print axioms edp079_cubic_beam_forceB_virial_nonneg
#print axioms edp079_cubic_beam_acceleration_curvature_dual_uniform_L2_of_bounds
#print axioms edp079_cubic_beam_energyB_uniform_bounds_from_initial_energy
#print axioms edp079_cubic_beam_acceleration_curvature_dual_uniform_L2_from_initial_energy

end EDP079

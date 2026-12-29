module

public import MCDS.PDE079VideActif
public import MCDS.EDP079ConcreteBiharmonicP9

@[expose] public section

open MeasureTheory

namespace EDP079

/-- Angular frequency of a separate diagonal tension–bending oscillator.
The term κ * clampedGradientDiag corresponds to the weak form of
`-κ u_xx`, not to the first-order transport `κ u_x` in EDP 079. This is
neither the spectrum of that EDP nor a justified reduction of it. -/
noncomputable def edp079LinearModalAngularFrequency
    (L ρ κ ε : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt ((κ * clampedGradientDiag L k + ε * clampedEigenvalue L k) / ρ)

theorem edp079_linear_modal_frequency_positive
    {L ρ κ ε : ℝ} (hL : 0 < L) (hρ : 0 < ρ)
    (hκ : 0 ≤ κ) (hε : 0 < ε) (k : ℕ) :
    0 < edp079LinearModalAngularFrequency L ρ κ ε k := by
  unfold edp079LinearModalAngularFrequency
  have hg : 0 ≤ clampedGradientDiag L k := clampedGradientDiag_nonneg hL k
  have hl : 0 < clampedEigenvalue L k := clampedEigenvalue_pos hL k
  have hr : 0 < (κ * clampedGradientDiag L k + ε * clampedEigenvalue L k) / ρ :=
    div_pos (add_pos_of_nonneg_of_pos (mul_nonneg hκ hg) (mul_pos hε hl)) hρ
  exact Real.sqrt_pos.2 hr

/-- Strict modal monotonicity from the strictly increasing biharmonic
eigenvalues. The gradient term is allowed to contribute any nonnegative
amount and hence cannot destroy strictness. -/
theorem edp079_linear_modal_frequency_strictMono
    {L ρ κ ε : ℝ} (hL : 0 < L) (hρ : 0 < ρ)
    (hκ : 0 ≤ κ) (hε : 0 < ε)
    (hgrad : ∀ i j, i < j → clampedGradientDiag L i ≤ clampedGradientDiag L j) :
    StrictMono (edp079LinearModalAngularFrequency L ρ κ ε) := by
  intro i j hij
  unfold edp079LinearModalAngularFrequency
  have hlij : clampedEigenvalue L i < clampedEigenvalue L j :=
    clampedEigenvalue_strictMono hL hij
  have hg : 0 ≤ clampedGradientDiag L i := clampedGradientDiag_nonneg hL i
  have htension : κ * clampedGradientDiag L i ≤ κ * clampedGradientDiag L j := by
    exact mul_le_mul_of_nonneg_left (hgrad i j hij) hκ
  have hbend : ε * clampedEigenvalue L i < ε * clampedEigenvalue L j :=
    mul_lt_mul_of_pos_left hlij hε
  have hnum :
      κ * clampedGradientDiag L i + ε * clampedEigenvalue L i <
      κ * clampedGradientDiag L j + ε * clampedEigenvalue L j :=
    add_lt_add_of_le_of_lt htension hbend
  have hratio :
      (κ * clampedGradientDiag L i + ε * clampedEigenvalue L i) / ρ <
      (κ * clampedGradientDiag L j + ε * clampedEigenvalue L j) / ρ :=
    div_lt_div_of_pos_right hnum hρ
  have hfirst :
      0 ≤ κ * clampedGradientDiag L i + ε * clampedEigenvalue L i := by
    exact add_nonneg
      (mul_nonneg hκ (clampedGradientDiag_nonneg hL i))
      (mul_nonneg hε.le (clampedEigenvalue_pos hL i).le)
  exact Real.sqrt_lt_sqrt (div_nonneg hfirst hρ.le) hratio

/-- Modal damping rate of the isolated canonical oscillator. This is an
identity for a diagonal reduction, not a theorem for the nonlinear EDP. -/
noncomputable def edp079LinearModalDampingRate
    (L ρ γ ν : ℝ) (k : ℕ) : ℝ :=
  γ / (2 * ρ) + ν * clampedGradientDiag L k / (2 * ρ)

theorem edp079_linear_modal_damping_nonneg
    {L ρ γ ν : ℝ} (hL : 0 < L) (hρ : 0 < ρ)
    (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (k : ℕ) :
    0 ≤ edp079LinearModalDampingRate L ρ γ ν k := by
  unfold edp079LinearModalDampingRate
  have hg : 0 ≤ clampedGradientDiag L k := clampedGradientDiag_nonneg hL k
  positivity

/-- The diagonal damping coefficient is strictly bounded above by the
sum of the homogeneous damping and Kelvin–Voigt scale when G is bounded
by a prescribed global modal bound. -/
theorem edp079_linear_modal_damping_upper
    {L ρ γ ν Gmax : ℝ} (hρ : 0 < ρ)
    (_hγ : 0 ≤ γ) (hν : 0 ≤ ν) (_hG : 0 ≤ Gmax)
    (k : ℕ) (hbound : clampedGradientDiag L k ≤ Gmax) :
    edp079LinearModalDampingRate L ρ γ ν k ≤
      γ / (2 * ρ) + ν * Gmax / (2 * ρ) := by
  unfold edp079LinearModalDampingRate
  have hterm :
      ν * clampedGradientDiag L k / (2 * ρ) ≤ ν * Gmax / (2 * ρ) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hbound hν) (by positivity)
  rw [add_comm (γ / (2 * ρ)) (ν * clampedGradientDiag L k / (2 * ρ)),
    add_comm (γ / (2 * ρ)) (ν * Gmax / (2 * ρ))]
  exact add_le_add_left hterm _

/-- Galerkin matrix entry for the first-order transport `u_x`. -/
noncomputable def edp079ClampedTransportEntry (L : ℝ) (i j : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..L, clampedPhiX L j x * clampedPhi L i x

/-- Homogeneous displacement traces make the transport matrix
skew-symmetric. This does not imply that its off-diagonal entries vanish. -/
theorem edp079_clamped_transport_skew
    {L : ℝ} (hL : 0 < L) (i j : ℕ) :
    edp079ClampedTransportEntry L i j = -edp079ClampedTransportEntry L j i := by
  let u := clampedTestMode hL i
  let v := clampedTestMode hL j
  have hp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := u.phi) (v := v.phi) (u' := u.phix) (v' := v.phix)
    (fun x _ => u.hasDerivAt_phi x) (fun x _ => v.hasDerivAt_phi x)
    u.phix_continuousOn.intervalIntegrable v.phix_continuousOn.intervalIntegrable
  rw [u.phi_zero_left, u.phi_zero_right, v.phi_zero_left, v.phi_zero_right] at hp
  simp only [zero_mul, sub_zero, zero_sub] at hp
  change (∫ x in (0 : ℝ)..L, v.phix x * u.phi x) =
    -(∫ x in (0 : ℝ)..L, u.phix x * v.phi x)
  convert hp using 1
  congr 1
  ext x
  ring

/-- A single clamped mode has zero diagonal first-order transport.
The transport contribution to an energy balance with velocity as test
need not vanish. -/
theorem edp079_clamped_transport_diagonal_zero
    {L : ℝ} (hL : 0 < L) (k : ℕ) :
    edp079ClampedTransportEntry L k k = 0 := by
  have h := edp079_clamped_transport_skew hL k k
  linarith

/-- Explicit clamped displacement and velocity with nonzero transport
work. Antisymmetry in the displacement test does not remove this work. -/
theorem edp079_clamped_transport_work_nonzero :
    (∀ x : ℝ, HasDerivAt (fun y : ℝ => y ^ 2 * (1 - y) ^ 2)
      (2 * x * (1 - x) * (1 - 2 * x)) x) ∧
    (∀ x : ℝ, HasDerivAt (fun y : ℝ => y ^ 3 * (1 - y) ^ 2)
      (x ^ 2 * (1 - x) * (3 - 5 * x)) x) ∧
    (∫ x in (0 : ℝ)..1,
      (2 * x * (1 - x) * (1 - 2 * x)) * (x ^ 3 * (1 - x) ^ 2)) =
        -(1 / 1260 : ℝ) ∧
    ((0 : ℝ) ^ 2 * (1 - 0) ^ 2 = 0) ∧
    ((1 : ℝ) ^ 2 * (1 - 1) ^ 2 = 0) ∧
    ((0 : ℝ) ^ 3 * (1 - 0) ^ 2 = 0) ∧
    ((1 : ℝ) ^ 3 * (1 - 1) ^ 2 = 0) ∧
    (2 * (0 : ℝ) * (1 - 0) * (1 - 2 * 0) = 0) ∧
    (2 * (1 : ℝ) * (1 - 1) * (1 - 2 * 1) = 0) ∧
    ((0 : ℝ) ^ 2 * (1 - 0) * (3 - 5 * 0) = 0) ∧
    ((1 : ℝ) ^ 2 * (1 - 1) * (3 - 5 * 1) = 0) := by
  have hu (x : ℝ) :
      HasDerivAt (fun y : ℝ => y ^ 2 * (1 - y) ^ 2)
        (2 * x * (1 - x) * (1 - 2 * x)) x := by
    convert ((hasDerivAt_id x).pow 2).mul
      (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow 2) using 1
    · ext y
      simp
    · dsimp
      ring
  have hv (x : ℝ) :
      HasDerivAt (fun y : ℝ => y ^ 3 * (1 - y) ^ 2)
        (x ^ 2 * (1 - x) * (3 - 5 * x)) x := by
    convert ((hasDerivAt_id x).pow 3).mul
      (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow 2) using 1
    · ext y
      simp
    · dsimp
      ring
  have hd (x : ℝ) :
      HasDerivAt (fun y : ℝ =>
        4 * y ^ 9 / 9 - 7 * y ^ 8 / 4 + 18 * y ^ 7 / 7 -
          5 * y ^ 6 / 3 + 2 * y ^ 5 / 5)
        ((2 * x * (1 - x) * (1 - 2 * x)) * (x ^ 3 * (1 - x) ^ 2)) x := by
    have h9 := (((hasDerivAt_id x).pow 9).const_mul 4).div_const 9
    have h8 := (((hasDerivAt_id x).pow 8).const_mul 7).div_const 4
    have h7 := (((hasDerivAt_id x).pow 7).const_mul 18).div_const 7
    have h6 := (((hasDerivAt_id x).pow 6).const_mul 5).div_const 3
    have h5 := (((hasDerivAt_id x).pow 5).const_mul 2).div_const 5
    convert (((h9.sub h8).add h7).sub h6).add h5 using 1
    · ext y
      simp
    · dsimp
      ring
  have hi : IntervalIntegrable (fun x : ℝ =>
      (2 * x * (1 - x) * (1 - 2 * x)) * (x ^ 3 * (1 - x) ^ 2))
      volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hd x) hi
  refine ⟨hu, hv, ?_, ?_⟩
  · norm_num at heq ⊢
    exact heq
  · norm_num

#print axioms edp079_linear_modal_frequency_positive
#print axioms edp079_linear_modal_frequency_strictMono
#print axioms edp079_linear_modal_damping_nonneg
#print axioms edp079_linear_modal_damping_upper
#print axioms edp079_clamped_transport_skew
#print axioms edp079_clamped_transport_diagonal_zero
#print axioms edp079_clamped_transport_work_nonzero

end EDP079

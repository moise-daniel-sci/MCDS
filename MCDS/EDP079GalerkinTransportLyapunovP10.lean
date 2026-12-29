module

public import MCDS.EDP079GalerkinTransportObstructionP10

@[expose] public section

/-!
For the finite-dimensional tangent with S = diag(-1, 3), skew transport
[[0, 2], [-2, 0]], unit mass and damping 4 I, use p=x-y, q=x+y.
The equations become p''+4p'+p=0 and q''+4q'+q=4p.
The certificate below is a Galerkin model, not an EDP realization.
-/

namespace EDP079

def tangentLyapunov (p v q w : ℝ) : ℝ :=
  16 * (5 * p ^ 2 + 2 * p * v + v ^ 2) +
    (5 * q ^ 2 + 2 * q * w + w ^ 2)

theorem tangentLyapunov_bounds (p v q w : ℝ) :
    (p ^ 2 + v ^ 2 + q ^ 2 + w ^ 2) / 2 ≤ tangentLyapunov p v q w ∧
      tangentLyapunov p v q w ≤ 96 * (p ^ 2 + v ^ 2 + q ^ 2 + w ^ 2) := by
  constructor
  · have hid : tangentLyapunov p v q w - (p ^ 2 + v ^ 2 + q ^ 2 + w ^ 2) / 2 =
        16 * ((v + 2 * p) ^ 2 / 2 + 5 * p ^ 2 / 2) +
          ((w + 2 * q) ^ 2 / 2 + 5 * q ^ 2 / 2) +
          15 * (p ^ 2 + v ^ 2) / 2 := by
      unfold tangentLyapunov
      ring
    have h : 0 ≤ tangentLyapunov p v q w - (p ^ 2 + v ^ 2 + q ^ 2 + w ^ 2) / 2 := by
      rw [hid]
      positivity
    linarith
  · have hid : 96 * (p ^ 2 + v ^ 2 + q ^ 2 + w ^ 2) - tangentLyapunov p v q w =
        16 * (p - v) ^ 2 + 64 * v ^ 2 + 90 * q ^ 2 +
          94 * w ^ 2 + (q - w) ^ 2 := by
      unfold tangentLyapunov
      ring
    have h : 0 ≤ 96 * (p ^ 2 + v ^ 2 + q ^ 2 + w ^ 2) -
        tangentLyapunov p v q w := by
      rw [hid]
      positivity
    linarith

theorem tangentLyapunov_decay (p v q w : ℝ) :
    16 * (10 * p * v + 2 * v ^ 2 +
      2 * p * (-4 * v - p) + 2 * v * (-4 * v - p)) +
      (10 * q * w + 2 * w ^ 2 +
      2 * q * (-4 * w - q + 4 * p) +
      2 * w * (-4 * w - q + 4 * p)) ≤
      -(p ^ 2 + v ^ 2 + q ^ 2 + w ^ 2) := by
  have hid :
      -(p ^ 2 + v ^ 2 + q ^ 2 + w ^ 2) -
        (16 * (10 * p * v + 2 * v ^ 2 +
          2 * p * (-4 * v - p) + 2 * v * (-4 * v - p)) +
          (10 * q * w + 2 * w ^ 2 +
          2 * q * (-4 * w - q + 4 * p) +
          2 * w * (-4 * w - q + 4 * p))) =
        (q - 4 * p) ^ 2 + (5 * w - 4 * p) ^ 2 / 5 +
          59 * p ^ 2 / 5 + 95 * v ^ 2 := by ring
  have h : 0 ≤ (q - 4 * p) ^ 2 + (5 * w - 4 * p) ^ 2 / 5 +
      59 * p ^ 2 / 5 + 95 * v ^ 2 := by positivity
  linarith

theorem tangentLyapunov_exp_rate (p v q w : ℝ) :
    16 * (10 * p * v + 2 * v ^ 2 +
      2 * p * (-4 * v - p) + 2 * v * (-4 * v - p)) +
      (10 * q * w + 2 * w ^ 2 +
      2 * q * (-4 * w - q + 4 * p) +
      2 * w * (-4 * w - q + 4 * p)) ≤
      -tangentLyapunov p v q w / 96 := by
  have hdecay := tangentLyapunov_decay p v q w
  have hbound := (tangentLyapunov_bounds p v q w).2
  linarith

/-- Every differentiable trajectory of the transformed system has an
exponentially decaying positive-definite Lyapunov function. -/
theorem tangent_transport_exponential_decay
    (p v q w : ℝ → ℝ)
    (hp : ∀ t, HasDerivAt p (v t) t)
    (hv : ∀ t, HasDerivAt v (-4 * v t - p t) t)
    (hq : ∀ t, HasDerivAt q (w t) t)
    (hw : ∀ t, HasDerivAt w (-4 * w t - q t + 4 * p t) t)
    (t : ℝ) (ht : 0 ≤ t) :
    tangentLyapunov (p t) (v t) (q t) (w t) ≤
      tangentLyapunov (p 0) (v 0) (q 0) (w 0) * Real.exp (-(1 / 96 : ℝ) * t) := by
  let energy : ℝ → ℝ := fun s => tangentLyapunov (p s) (v s) (q s) (w s)
  let rate : ℝ → ℝ := fun s =>
    16 * (10 * p s * v s + 2 * (v s) ^ 2 +
      2 * p s * (-4 * v s - p s) + 2 * v s * (-4 * v s - p s)) +
      (10 * q s * w s + 2 * (w s) ^ 2 +
      2 * q s * (-4 * w s - q s + 4 * p s) +
      2 * w s * (-4 * w s - q s + 4 * p s))
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt energy (rate s) s := by
    intro s _
    have hfirst := (((hp s).pow 2 |>.const_mul 5).add
      (((hp s).mul (hv s)).const_mul 2)).add ((hv s).pow 2)
    have hsecond := (((hq s).pow 2 |>.const_mul 5).add
      (((hq s).mul (hw s)).const_mul 2)).add ((hw s).pow 2)
    convert (hfirst.const_mul 16).add hsecond using 1
    · funext z
      simp [energy, tangentLyapunov]
      ring
    · dsimp [rate]
      ring
  have hineq : ∀ s ∈ Set.Icc (0 : ℝ) t,
      rate s ≤ -(1 / 96 : ℝ) * energy s := by
    intro s _
    have h := tangentLyapunov_exp_rate (p s) (v s) (q s) (w s)
    dsimp [rate, energy]
    linarith
  have h := edp079_energy_groenwall_closed
    (E := energy) (E' := rate) (C := -(1 / 96 : ℝ)) ht hderiv hineq t
    ⟨ht, le_rfl⟩
  exact h

/-- Exponential decay for the original two-mode system, whose symmetric
stiffness has the negative direction `(1,0)`. -/
theorem negative_stiffness_transport_trajectory_decay
    (x y vx vy : ℝ → ℝ)
    (hx : ∀ t, HasDerivAt x (vx t) t)
    (hy : ∀ t, HasDerivAt y (vy t) t)
    (hvx : ∀ t, HasDerivAt vx (x t - 2 * y t - 4 * vx t) t)
    (hvy : ∀ t, HasDerivAt vy (2 * x t - 3 * y t - 4 * vy t) t)
    (t : ℝ) (ht : 0 ≤ t) :
    tangentLyapunov (x t - y t) (vx t - vy t) (x t + y t) (vx t + vy t) ≤
      tangentLyapunov (x 0 - y 0) (vx 0 - vy 0) (x 0 + y 0) (vx 0 + vy 0) *
        Real.exp (-(1 / 96 : ℝ) * t) := by
  have hp : ∀ s, HasDerivAt (fun z => x z - y z) (vx s - vy s) s :=
    fun s => (hx s).sub (hy s)
  have hv : ∀ s, HasDerivAt (fun z => vx z - vy z)
      (-4 * (vx s - vy s) - (x s - y s)) s := by
    intro s
    convert (hvx s).sub (hvy s) using 1; ring
  have hq : ∀ s, HasDerivAt (fun z => x z + y z) (vx s + vy s) s :=
    fun s => (hx s).add (hy s)
  have hw : ∀ s, HasDerivAt (fun z => vx z + vy z)
      (-4 * (vx s + vy s) - (x s + y s) + 4 * (x s - y s)) s := by
    intro s
    convert (hvx s).add (hvy s) using 1; ring
  exact tangent_transport_exponential_decay
    (fun z => x z - y z) (fun z => vx z - vy z)
    (fun z => x z + y z) (fun z => vx z + vy z) hp hv hq hw t ht

#print axioms tangentLyapunov_bounds
#print axioms tangentLyapunov_decay
#print axioms tangentLyapunov_exp_rate
#print axioms tangent_transport_exponential_decay
#print axioms negative_stiffness_transport_trajectory_decay

end EDP079

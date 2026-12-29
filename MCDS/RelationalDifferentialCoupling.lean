module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

open BigOperators

namespace RelationalDifferentialCoupling

/-!
Finite relational exchange conserves K under the stated trajectory equations.
The negative-semidefinite ring Laplacian is dissipative with coefficient +nu.
Its vanishing on constants does not remove the separate local damping -gamma*v,
prove a Fatio-Newton mechanism, or establish the CMOS circuit assumptions.
Antisymmetry alone guarantees zero total exchange, not energy dissipation.
-/

structure AntisymmetricFlux (ι : Type*) where
  flux : ι → ι → ℝ
  skew : ∀ i j, flux i j = -flux j i

theorem antisymmetricFlux_total_sum_eq_zero
    {ι : Type*} [Fintype ι] (J : AntisymmetricFlux ι) :
    (∑ i : ι, ∑ j : ι, J.flux i j) = 0 := by
  have hneg : (∑ i : ι, ∑ j : ι, J.flux i j) =
      -(∑ i : ι, ∑ j : ι, J.flux i j) := by
    calc
      _ = ∑ i : ι, ∑ j : ι, -J.flux j i := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact J.skew i j
      _ = -(∑ i : ι, ∑ j : ι, J.flux j i) := by
        simp only [Finset.sum_neg_distrib]
      _ = -(∑ i : ι, ∑ j : ι, J.flux i j) := by
        rw [Finset.sum_comm]
  linarith

def ringDiff {N : ℕ} (u : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  u (i + 1) - u i

def ringLaplacian {N : ℕ} (u : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  u (i + 1) - 2 * u i + u (i - 1)

theorem sum_ringDiff_eq_zero (N : ℕ) [NeZero N] (u : ZMod N → ℝ) :
    (∑ i : ZMod N, ringDiff u i) = 0 := by
  unfold ringDiff
  rw [Finset.sum_sub_distrib]
  have hshift : (∑ i : ZMod N, u (i + 1)) = ∑ i : ZMod N, u i :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) u
  rw [hshift]
  ring

theorem sum_ringLaplacian_eq_zero (N : ℕ) [NeZero N] (u : ZMod N → ℝ) :
    (∑ i : ZMod N, ringLaplacian u i) = 0 := by
  have hplus : (∑ i : ZMod N, u (i + 1)) = ∑ i : ZMod N, u i :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) u
  have hminus : (∑ i : ZMod N, u (i - 1)) = ∑ i : ZMod N, u i :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) u
  simp only [ringLaplacian, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hplus, hminus]
  ring

theorem uniform_state_zero_relational_drag
    (N : ℕ) (u₀ : ℝ) (i : ZMod N) :
    ringDiff (fun _ : ZMod N => u₀) i = 0 ∧
      ringLaplacian (fun _ : ZMod N => u₀) i = 0 := by
  unfold ringDiff ringLaplacian
  constructor <;> ring

def integratedDisplacement {N : ℕ} [NeZero N] (u : ZMod N → ℝ) : ℝ :=
  ∑ i : ZMod N, u i

def integratedMomentum {N : ℕ} [NeZero N] (v : ZMod N → ℝ) : ℝ :=
  ∑ i : ZMod N, v i

noncomputable def structuralInvariantK
    {N : ℕ} [NeZero N] (ρ γ : ℝ) (u v : ZMod N → ℝ) : ℝ :=
  integratedDisplacement u + (ρ / γ) * integratedMomentum v

def IsRelationalRingTrajectory
    {N : ℕ} [NeZero N] (ρ γ ν : ℝ)
    (J : (ZMod N → ℝ) → (ZMod N → ℝ) → AntisymmetricFlux (ZMod N))
    (f : ℝ → ZMod N → ℝ) (u v : ℝ → ZMod N → ℝ) : Prop :=
  (∀ t i, HasDerivAt (fun s => u s i) (v t i) t) ∧
  (∀ t i, HasDerivAt (fun s => ρ * v s i)
    (-γ * v t i + ν * ringLaplacian (v t) i +
      (∑ j : ZMod N, (J (u t) (v t)).flux i j) + f t i) t)

theorem structuralInvariantK_hasDerivAt_source
    {N : ℕ} [NeZero N] {ρ γ ν : ℝ} (hγ : γ ≠ 0)
    {J : (ZMod N → ℝ) → (ZMod N → ℝ) → AntisymmetricFlux (ZMod N)}
    {f : ℝ → ZMod N → ℝ}
    {u v : ℝ → ZMod N → ℝ}
    (htraj : IsRelationalRingTrajectory ρ γ ν J f u v) (t : ℝ) :
    HasDerivAt (fun s => structuralInvariantK ρ γ (u s) (v s))
      ((∑ i : ZMod N, f t i) / γ) t := by
  rcases htraj with ⟨hu, hv⟩
  have hI : HasDerivAt (fun s => integratedDisplacement (u s))
      (∑ i : ZMod N, v t i) t := by
    simpa only [integratedDisplacement] using
      HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hu t i)
  have hscaled := (HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => hv t i)).const_mul (1 / γ)
  have hfn : (fun s => (1 / γ) * ∑ i : ZMod N, ρ * v s i) =
      (fun s => (ρ / γ) * integratedMomentum (v s)) := by
    funext s
    unfold integratedMomentum
    rw [← Finset.mul_sum]
    ring
  rw [hfn] at hscaled
  have hexpand : (∑ i : ZMod N,
      (-γ * v t i + ν * ringLaplacian (v t) i +
        (∑ j : ZMod N, (J (u t) (v t)).flux i j) + f t i)) =
      -γ * (∑ i : ZMod N, v t i) +
        ν * (∑ i : ZMod N, ringLaplacian (v t) i) +
        (∑ i : ZMod N, ∑ j : ZMod N, (J (u t) (v t)).flux i j) +
        (∑ i : ZMod N, f t i) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hvalue : (∑ i : ZMod N, v t i) + (1 / γ) *
      (∑ i : ZMod N,
        (-γ * v t i + ν * ringLaplacian (v t) i +
          (∑ j : ZMod N, (J (u t) (v t)).flux i j) + f t i)) =
        (∑ i : ZMod N, f t i) / γ := by
    rw [hexpand, sum_ringLaplacian_eq_zero N (v t),
      antisymmetricFlux_total_sum_eq_zero (J (u t) (v t))]
    field_simp [hγ]
    ring
  have hK := hI.add hscaled
  rw [hvalue] at hK
  exact hK

theorem structuralInvariantK_hasDerivAt_zero
    {N : ℕ} [NeZero N] {ρ γ ν : ℝ} (hγ : γ ≠ 0)
    {J : (ZMod N → ℝ) → (ZMod N → ℝ) → AntisymmetricFlux (ZMod N)}
    {f : ℝ → ZMod N → ℝ} (hf : ∀ t, (∑ i : ZMod N, f t i) = 0)
    {u v : ℝ → ZMod N → ℝ}
    (htraj : IsRelationalRingTrajectory ρ γ ν J f u v) (t : ℝ) :
    HasDerivAt (fun s => structuralInvariantK ρ γ (u s) (v s)) 0 t := by
  simpa only [hf t, zero_div] using
    structuralInvariantK_hasDerivAt_source hγ htraj t

theorem structuralInvariantK_conserved
    {N : ℕ} [NeZero N] {ρ γ ν : ℝ} (hγ : γ ≠ 0)
    {J : (ZMod N → ℝ) → (ZMod N → ℝ) → AntisymmetricFlux (ZMod N)}
    {f : ℝ → ZMod N → ℝ} (hf : ∀ t, (∑ i : ZMod N, f t i) = 0)
    {u v : ℝ → ZMod N → ℝ}
    (htraj : IsRelationalRingTrajectory ρ γ ν J f u v) (t : ℝ) :
    structuralInvariantK ρ γ (u t) (v t) = structuralInvariantK ρ γ (u 0) (v 0) := by
  have hd := fun s => structuralInvariantK_hasDerivAt_zero hγ hf htraj s
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0

theorem ringLaplacian_shear_dissipation_identity
    (N : ℕ) [NeZero N] (v : ZMod N → ℝ) :
    (∑ i : ZMod N, v i * ringLaplacian v i) =
      -∑ i : ZMod N, (ringDiff v i) ^ 2 := by
  have hsquare : (∑ i : ZMod N, v (i + 1) ^ 2) = ∑ i : ZMod N, v i ^ 2 :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun i => v i ^ 2)
  have hcross : (∑ i : ZMod N, v i * v (i - 1)) =
      ∑ i : ZMod N, v i * v (i + 1) := by
    have h := Equiv.sum_comp (Equiv.addRight (1 : ZMod N))
      (fun i => v i * v (i - 1))
    calc
      _ = ∑ i : ZMod N, v (i + 1) * v i := by simpa using h.symm
      _ = ∑ i : ZMod N, v i * v (i + 1) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
  have hleft : (∑ i : ZMod N, v i * ringLaplacian v i) =
      (∑ i : ZMod N, v i * v (i + 1)) -
        2 * (∑ i : ZMod N, v i ^ 2) +
        (∑ i : ZMod N, v i * v (i - 1)) := by
    calc
      _ = ∑ i : ZMod N,
          (v i * v (i + 1) - 2 * v i ^ 2 + v i * v (i - 1)) := by
        apply Finset.sum_congr rfl
        intro i _
        unfold ringLaplacian
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hright : (∑ i : ZMod N, (ringDiff v i) ^ 2) =
      (∑ i : ZMod N, v (i + 1) ^ 2) -
        2 * (∑ i : ZMod N, v i * v (i + 1)) + (∑ i : ZMod N, v i ^ 2) := by
    calc
      _ = ∑ i : ZMod N, (v (i + 1) ^ 2 - 2 * (v i * v (i + 1)) + v i ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        unfold ringDiff
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hleft, hright, hsquare, hcross]
  ring

theorem ringLaplacian_damping_work
    (N : ℕ) [NeZero N] (ν : ℝ) (v : ZMod N → ℝ) :
    (∑ i : ZMod N, v i * (ν * ringLaplacian v i)) =
      -ν * ∑ i : ZMod N, (ringDiff v i) ^ 2 := by
  calc
    _ = ν * ∑ i : ZMod N, v i * ringLaplacian v i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [ringLaplacian_shear_dissipation_identity]; ring

theorem ringLaplacian_damping_work_nonpos
    (N : ℕ) [NeZero N] {ν : ℝ} (hν : 0 ≤ ν) (v : ZMod N → ℝ) :
    (∑ i : ZMod N, v i * (ν * ringLaplacian v i)) ≤ 0 := by
  rw [ringLaplacian_damping_work]
  have hs : 0 ≤ ∑ i : ZMod N, (ringDiff v i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  nlinarith [mul_nonneg hν hs]

def weightedRelationalFlux {ι : Type*} (w : ι → ι → ℝ)
    (hw : ∀ i j, w i j = w j i) (v : ι → ℝ) : AntisymmetricFlux ι where
  flux i j := w i j * (v j - v i)
  skew i j := by rw [hw i j]; ring

theorem weightedRelationalFlux_uniform_eq_zero
    {ι : Type*} (w : ι → ι → ℝ) (hw : ∀ i j, w i j = w j i)
    (v₀ : ℝ) (i j : ι) :
    (weightedRelationalFlux w hw (fun _ => v₀)).flux i j = 0 := by
  simp [weightedRelationalFlux]

theorem uniform_velocity_retains_local_damping
    (N : ℕ) (γ ν v₀ : ℝ) (i : ZMod N) :
    -γ * v₀ + ν * ringLaplacian (fun _ : ZMod N => v₀) i = -γ * v₀ := by
  have h := (uniform_state_zero_relational_drag N v₀ i).2
  rw [h]
  ring

def activeTwoSiteFlux : AntisymmetricFlux (Fin 2) where
  flux i j := ((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)
  skew i j := by ring

theorem antisymmetry_does_not_imply_dissipation :
    0 < ∑ i : Fin 2, ((i : ℕ) : ℝ) *
      (∑ j : Fin 2, activeTwoSiteFlux.flux i j) := by
  norm_num [activeTwoSiteFlux, Fin.sum_univ_two]

end RelationalDifferentialCoupling

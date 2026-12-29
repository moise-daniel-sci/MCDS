import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace MCDS.EDP079HomogeneousCharacteristicODE

open Complex

/-- Le polynôme caractéristique du modèle homogène : r⁴ + κ r + μ = 0 -/
def charPoly (κ μ r : ℂ) : ℂ :=
  r ^ 4 + κ * r + μ

/-- Mode exponentiel élémentaire associé à une racine r : x ↦ exp(r * x) -/
noncomputable def expMode (r : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (r * (x : ℂ))

/-- Combinaison linéaire de quatre modes exponentiels -/
noncomputable def expAnsatz (r c : Fin 4 → ℂ) (x : ℝ) : ℂ :=
  ∑ i : Fin 4, c i * expMode (r i) x

/-- L'opérateur différentiel homogène d'ordre 4 : u'''' + κ u' + μ u -/
noncomputable def homogeneousOperator (κ μ : ℂ) (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  deriv^[4] u x + κ * deriv u x + μ * u x

/-- Dérivée d'ordre 1 de x ↦ exp(r * x) -/
lemma deriv_expMode (r : ℂ) :
    deriv (expMode r) = fun x => r * expMode r x := by
  ext x
  unfold expMode
  have h1 : HasDerivAt (fun t : ℝ => r * (t : ℂ)) (r * 1) x :=
    HasDerivAt.const_mul r (Complex.ofRealCLM.hasDerivAt)
  have h2 := HasDerivAt.cexp h1
  simpa [mul_comm, mul_left_comm, mul_assoc] using h2.deriv

/-- Dérivées d'ordre n de x ↦ exp(r * x) par récurrence : (d/dx)^n exp(rx) = r^n exp(rx) -/
lemma iter_deriv_expMode (r : ℂ) (n : ℕ) :
    deriv^[n] (expMode r) = fun x => r ^ n * expMode r x := by
  induction n with
  | zero =>
    ext x
    simp [expMode]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    ext x
    have hconst : deriv (fun t : ℝ => r ^ n * expMode r t) x =
        r ^ n * deriv (expMode r) x :=
      deriv_const_mul (r ^ n) (by
        unfold expMode
        exact (HasDerivAt.cexp (HasDerivAt.const_mul r Complex.ofRealCLM.hasDerivAt)).differentiableAt)
    rw [hconst, deriv_expMode]
    ring

/-- Théorème II.1a : Si r est racine de r⁴ + κ r + μ = 0, alors exp(r x) résout l'EDP homogène -/
theorem expMode_solves_homogeneous_ode (κ μ r : ℂ) (hroot : charPoly κ μ r = 0) (x : ℝ) :
    homogeneousOperator κ μ (expMode r) x = 0 := by
  unfold homogeneousOperator
  have h4 : deriv^[4] (expMode r) x = r ^ 4 * expMode r x :=
    congr_fun (iter_deriv_expMode r 4) x
  have h1 : deriv (expMode r) x = r * expMode r x :=
    congr_fun (deriv_expMode r) x
  rw [h4, h1]
  unfold charPoly at hroot
  linear_combination expMode r x * hroot

/-- Lemme auxiliaire de linéarité de la dérivée n-ième sur une somme finie -/
lemma iter_deriv_sum_expMode (r c : Fin 4 → ℂ) (n : ℕ) :
    deriv^[n] (expAnsatz r c) =
      fun x => ∑ i : Fin 4, c i * deriv^[n] (expMode (r i)) x := by
  induction n with
  | zero =>
    ext x
    simp [expAnsatz]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    ext x
    have hsum_fn : (fun t : ℝ => ∑ i : Fin 4, c i * deriv^[n] (expMode (r i)) t) =
        ∑ i : Fin 4, fun t : ℝ => c i * deriv^[n] (expMode (r i)) t := by
      ext t
      simp
    rw [hsum_fn]
    have hdiff : ∀ i ∈ Finset.univ, DifferentiableAt ℝ
        (fun t : ℝ => c i * deriv^[n] (expMode (r i)) t) x := by
      intro i _
      rw [iter_deriv_expMode]
      refine ((Complex.differentiable_exp.comp
        (Complex.ofRealCLM.differentiable.const_mul (r i))).const_mul _).const_mul _ x
    rw [deriv_sum hdiff]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hd : DifferentiableAt ℝ (deriv^[n] (expMode (r i))) x := by
      rw [iter_deriv_expMode]
      exact ((Complex.differentiable_exp.comp
        (Complex.ofRealCLM.differentiable.const_mul (r i))).const_mul _).differentiableAt
    rw [Function.iterate_succ_apply']
    exact deriv_const_mul (c i) hd

/-- Théorème II.1b : Toute combinaison linéaire de 4 racines résout l'EDP homogène -/
theorem expAnsatz_solves_homogeneous_ode
    (κ μ : ℂ) (r c : Fin 4 → ℂ)
    (hroots : ∀ i : Fin 4, charPoly κ μ (r i) = 0) (x : ℝ) :
    homogeneousOperator κ μ (expAnsatz r c) x = 0 := by
  unfold homogeneousOperator
  have h4 := congr_fun (iter_deriv_sum_expMode r c 4) x
  have h1 : deriv (expAnsatz r c) x =
      ∑ i : Fin 4, c i * deriv (expMode (r i)) x :=
    congr_fun (iter_deriv_sum_expMode r c 1) x
  rw [h4, h1]
  unfold expAnsatz
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  have hmode := expMode_solves_homogeneous_ode κ μ (r i) (hroots i) x
  unfold homogeneousOperator at hmode
  linear_combination c i * hmode

/-- Raccordement direct aux conditions aux limites encastrées en x = 0 et x = 1 -/
theorem expAnsatz_clamped_bc_iff
    (r c : Fin 4 → ℂ) :
    (expAnsatz r c 0 = 0 ∧
     deriv (expAnsatz r c) 0 = 0 ∧
     expAnsatz r c 1 = 0 ∧
     deriv (expAnsatz r c) 1 = 0) ↔
    ((∑ i : Fin 4, c i) = 0 ∧
     (∑ i : Fin 4, c i * r i) = 0 ∧
     (∑ i : Fin 4, c i * Complex.exp (r i)) = 0 ∧
     (∑ i : Fin 4, c i * r i * Complex.exp (r i)) = 0) := by
  have h0 : expAnsatz r c 0 = ∑ i : Fin 4, c i := by
    simp [expAnsatz, expMode]
  have h1_deriv : deriv (expAnsatz r c) = deriv^[1] (expAnsatz r c) := rfl
  have hd0 : deriv (expAnsatz r c) 0 = ∑ i : Fin 4, c i * r i := by
    rw [h1_deriv, congr_fun (iter_deriv_sum_expMode r c 1) 0]
    simp [deriv_expMode, expMode]
  have h1 : expAnsatz r c 1 = ∑ i : Fin 4, c i * Complex.exp (r i) := by
    simp [expAnsatz, expMode]
  have hd1 : deriv (expAnsatz r c) 1 = ∑ i : Fin 4, c i * r i * Complex.exp (r i) := by
    rw [h1_deriv, congr_fun (iter_deriv_sum_expMode r c 1) 1]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [deriv_expMode, expMode]
    ring
  rw [h0, hd0, h1, hd1]

#print axioms expMode_solves_homogeneous_ode
#print axioms expAnsatz_solves_homogeneous_ode
#print axioms expAnsatz_clamped_bc_iff

end MCDS.EDP079HomogeneousCharacteristicODE

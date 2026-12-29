import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace MCDS.EDP079MultipleRootsGeneralizedModes

open Complex

/-- Le polynôme caractéristique du modèle homogène : P(r) = r⁴ + κ r + μ -/
def charPoly (κ μ r : ℂ) : ℂ :=
  r ^ 4 + κ * r + μ

/-- Sa dérivée première par rapport à r : P'(r) = 4 r³ + κ -/
def charPolyDeriv (κ r : ℂ) : ℂ :=
  4 * r ^ 3 + κ

/-- Mode exponentiel simple : u_0(x) = exp(r * x) -/
noncomputable def expMode (r : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (r * (x : ℂ))

/-- Mode généralisé (séculaire) associé à une racine double : u_1(x) = x * exp(r * x) -/
noncomputable def secMode (r : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) * expMode r x

/-- L'opérateur différentiel homogène d'ordre 4 : u'''' + κ u' + μ u -/
noncomputable def homogeneousOperator (κ μ : ℂ) (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  deriv^[4] u x + κ * deriv u x + μ * u x

/-- Dérivée première de exp(r x) -/
lemma deriv_expMode (r : ℂ) :
    deriv (expMode r) = fun t => r * expMode r t := by
  ext t
  unfold expMode
  have h1 : HasDerivAt (fun s : ℝ => r * (s : ℂ)) (r * 1) t :=
    HasDerivAt.const_mul r Complex.ofRealCLM.hasDerivAt
  have h2 := HasDerivAt.cexp h1
  simpa [mul_comm, mul_left_comm, mul_assoc] using h2.deriv

/-- Dérivée première du mode généralisé x * exp(r x) : (1 + r * x) * exp(r x) -/
lemma deriv_secMode (r : ℂ) :
    deriv (secMode r) = fun t : ℝ => (1 + r * (t : ℂ)) * expMode r t := by
  ext t
  have hx : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have he : HasDerivAt (expMode r) (r * expMode r t) t := by
    unfold expMode
    have h1 : HasDerivAt (fun s : ℝ => r * (s : ℂ)) (r * 1) t :=
      HasDerivAt.const_mul r Complex.ofRealCLM.hasDerivAt
    simpa [mul_comm, mul_left_comm, mul_assoc] using HasDerivAt.cexp h1
  have hprod : HasDerivAt (fun s : ℝ => (s : ℂ) * expMode r s)
      (1 * expMode r t + (t : ℂ) * (r * expMode r t)) t := hx.mul he
  unfold secMode
  rw [hprod.deriv]
  ring

/-- Formule générale de la dérivée n-ième de x * exp(r x) :
    (d/dx)^n (x * exp(r x)) = (n * r^(n-1) + r^n * x) * exp(r x) -/
lemma iter_deriv_secMode (r : ℂ) (n : ℕ) :
    deriv^[n] (secMode r) =
      fun t : ℝ => ((n : ℂ) * r ^ (n - 1) + r ^ n * (t : ℂ)) * expMode r t := by
  induction n with
  | zero =>
    ext t
    simp [secMode]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    ext t
    have hlin : HasDerivAt (fun s : ℝ => (n : ℂ) * r ^ (n - 1) + r ^ n * (s : ℂ)) (r ^ n) t := by
      have h1 : HasDerivAt (fun s : ℝ => r ^ n * (s : ℂ)) (r ^ n * 1) t :=
        HasDerivAt.const_mul (r ^ n) Complex.ofRealCLM.hasDerivAt
      simpa using h1.const_add ((n : ℂ) * r ^ (n - 1))
    have he : HasDerivAt (expMode r) (r * expMode r t) t := by
      unfold expMode
      have h1 : HasDerivAt (fun s : ℝ => r * (s : ℂ)) (r * 1) t :=
        HasDerivAt.const_mul r Complex.ofRealCLM.hasDerivAt
      simpa [mul_comm, mul_left_comm, mul_assoc] using HasDerivAt.cexp h1
    have hprod : HasDerivAt (fun s : ℝ => ((n : ℂ) * r ^ (n - 1) + r ^ n * (s : ℂ)) * expMode r s)
        (r ^ n * expMode r t + ((n : ℂ) * r ^ (n - 1) + r ^ n * (t : ℂ)) * (r * expMode r t)) t :=
      hlin.mul he
    rw [hprod.deriv]
    cases n with
    | zero =>
      simp
      ring
    | succ m =>
      push_cast
      simp only [pow_succ]
      ring

/-- Identité fondamentale sur l'opérateur appliqué au mode séculaire x * exp(r x) :
    L(x * exp(r x)) = (x * P(r) + P'(r)) * exp(r x) -/
theorem homogeneousOperator_secMode (κ μ r : ℂ) (x : ℝ) :
    homogeneousOperator κ μ (secMode r) x =
      ((x : ℂ) * charPoly κ μ r + charPolyDeriv κ r) * expMode r x := by
  have h4 := congr_fun (iter_deriv_secMode r 4) x
  have h1 : deriv (secMode r) x = (1 + r * (x : ℂ)) * expMode r x :=
    congr_fun (deriv_secMode r) x
  unfold homogeneousOperator charPoly charPolyDeriv
  rw [h4, h1]
  unfold secMode
  norm_num
  ring

/-- Théorème II.2a : Si r est une racine double (P(r) = 0 et P'(r) = 0),
    alors le mode généralisé x * exp(r x) résout exactement l'EDP homogène -/
theorem double_root_secMode_solves_ode
    (κ μ r : ℂ)
    (hroot : charPoly κ μ r = 0)
    (hderiv : charPolyDeriv κ r = 0)
    (x : ℝ) :
    homogeneousOperator κ μ (secMode r) x = 0 := by
  rw [homogeneousOperator_secMode, hroot, hderiv]
  ring

/-- Théorème II.2b (Combinaison généralisée c_0 e^{rx} + c_1 x e^{rx} + c_2 e^{r_2 x} + c_3 e^{r_3 x}) :
    Toute combinaison linéaire incluant le mode séculaire d'une racine double résout l'EDP -/
theorem generalized_double_root_ansatz_solves_ode
    (κ μ r r2 r3 c0 c1 c2 c3 : ℂ)
    (hr : charPoly κ μ r = 0)
    (hdr : charPolyDeriv κ r = 0)
    (hr2 : charPoly κ μ r2 = 0)
    (hr3 : charPoly κ μ r3 = 0)
    (x : ℝ) :
    c0 * homogeneousOperator κ μ (expMode r) x +
    c1 * homogeneousOperator κ μ (secMode r) x +
    c2 * homogeneousOperator κ μ (expMode r2) x +
    c3 * homogeneousOperator κ μ (expMode r3) x = 0 := by
  have h0 : homogeneousOperator κ μ (expMode r) x = 0 := by
    unfold homogeneousOperator
    unfold charPoly at hr
    have he4 : deriv^[4] (expMode r) x = r ^ 4 * expMode r x := by
      simp [deriv_expMode]
      ring
    rw [he4, congr_fun (deriv_expMode r) x]
    linear_combination expMode r x * hr
  have h2 : homogeneousOperator κ μ (expMode r2) x = 0 := by
    unfold homogeneousOperator
    unfold charPoly at hr2
    have he4 : deriv^[4] (expMode r2) x = r2 ^ 4 * expMode r2 x := by
      simp [deriv_expMode]
      ring
    rw [he4, congr_fun (deriv_expMode r2) x]
    linear_combination expMode r2 x * hr2
  have h3 : homogeneousOperator κ μ (expMode r3) x = 0 := by
    unfold homogeneousOperator
    unfold charPoly at hr3
    have he4 : deriv^[4] (expMode r3) x = r3 ^ 4 * expMode r3 x := by
      simp [deriv_expMode]
      ring
    rw [he4, congr_fun (deriv_expMode r3) x]
    linear_combination expMode r3 x * hr3
  have h1 := double_root_secMode_solves_ode κ μ r hr hdr x
  rw [h0, h1, h2, h3]
  ring

/-- Déterminant de la matrice des conditions aux limites encastrées pour une racine double r
    et deux racines simples r2, r3 (la 2e colonne est la dérivée ∂_r de la 1re colonne) -/
noncomputable def doubleRootBoundaryMatrix (r r2 r3 : ℂ) : Matrix (Fin 4) (Fin 4) ℂ
  | 0, 0 => 1
  | 0, 1 => 0
  | 0, 2 => 1
  | 0, 3 => 1
  | 1, 0 => r
  | 1, 1 => 1
  | 1, 2 => r2
  | 1, 3 => r3
  | 2, 0 => Complex.exp r
  | 2, 1 => Complex.exp r
  | 2, 2 => Complex.exp r2
  | 2, 3 => Complex.exp r3
  | 3, 0 => r * Complex.exp r
  | 3, 1 => (1 + r) * Complex.exp r
  | 3, 2 => r2 * Complex.exp r2
  | 3, 3 => r3 * Complex.exp r3

#print axioms iter_deriv_secMode
#print axioms homogeneousOperator_secMode
#print axioms double_root_secMode_solves_ode
#print axioms generalized_double_root_ansatz_solves_ode

end MCDS.EDP079MultipleRootsGeneralizedModes

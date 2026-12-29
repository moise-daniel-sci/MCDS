import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace MCDS.EDP079BackgroundPolynomialCoefficients

open Complex

/-- Fond pré-contraint polynomial : u₀(x) = x² (1 - x)² -/
def u0 (x : ℝ) : ℝ :=
  x ^ 2 * (1 - x) ^ 2

/-- Dérivée première du fond : p(x) = u₀'(x) = 2 x (1 - x) (1 - 2x) -/
def p (x : ℝ) : ℝ :=
  2 * x * (1 - x) * (1 - 2 * x)

/-- Dérivée seconde du fond : w₀(x) = u₀''(x) = 2 (1 - 6x + 6x²) -/
def w0 (x : ℝ) : ℝ :=
  2 * (1 - 6 * x + 6 * x ^ 2)

/-- Dérivée troisième du fond : w₀'(x) = u₀'''(x) = 12 (2x - 1) -/
def dw0 (x : ℝ) : ℝ :=
  12 * (2 * x - 1)

/-- Coefficient de rigidité de flexion variable : a(x) = 13 + p(x)² -/
def coeffA (x : ℝ) : ℝ :=
  13 + (p x) ^ 2

/-- Dérivée première de a(x) : a'(x) = 2 p(x) w₀(x) -/
def derivCoeffA (x : ℝ) : ℝ :=
  2 * p x * w0 x

/-- Dérivée seconde de a(x) : a''(x) = 2 w₀(x)² + 2 p(x) w₀'(x) -/
def deriv2CoeffA (x : ℝ) : ℝ :=
  2 * (w0 x) ^ 2 + 2 * p x * dw0 x

/-- Coefficient de rigidité de pré-contrainte : b(x) = -w₀(x)² - 2 p(x) w₀'(x) -/
def coeffB (x : ℝ) : ℝ :=
  -(w0 x) ^ 2 - 2 * p x * dw0 x

/-- Dérivée première de b(x) : b'(x) = -4 w₀(x) w₀'(x) - 48 p(x) -/
def derivCoeffB (x : ℝ) : ℝ :=
  -4 * w0 x * dw0 x - 48 * p x

/-- Lemme auxiliaire pour la dérivée du carré d'une fonction réelle -/
lemma hasDerivAt_sq {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ => f t ^ 2) (f' * f x + f x * f') x := by
  have hmul : HasDerivAt (fun t : ℝ => f t * f t) (f' * f x + f x * f') x := hf.mul hf
  simpa only [sq] using hmul

/-- Certification analytique des dérivées successives de u₀, p, w₀, a et b sur ℝ -/
lemma hasDerivAt_u0 (x : ℝ) : HasDerivAt u0 (p x) x := by
  have hx : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have h1x : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
    simpa using hx.const_sub 1
  have hx2 := hasDerivAt_sq hx
  have h1x2 := hasDerivAt_sq h1x
  have h : HasDerivAt (fun t : ℝ => t ^ 2 * (1 - t) ^ 2)
      ((1 * x + x * 1) * (1 - x) ^ 2 + x ^ 2 * ((-1) * (1 - x) + (1 - x) * (-1))) x :=
    hx2.mul h1x2
  have heq : (1 * x + x * 1) * (1 - x) ^ 2 + x ^ 2 * ((-1) * (1 - x) + (1 - x) * (-1)) = p x := by
    unfold p
    ring
  rw [heq] at h
  exact h

lemma hasDerivAt_p (x : ℝ) : HasDerivAt p (w0 x) x := by
  have hx : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by simpa using hx.const_mul 2
  have h2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by simpa using hx.const_sub 1
  have h3 : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) x := by
    simpa using (hx.const_mul 2).const_sub 1
  have h12 : HasDerivAt (fun t : ℝ => 2 * t * (1 - t)) (2 * (1 - x) + 2 * x * (-1)) x :=
    h1.mul h2
  have h : HasDerivAt (fun t : ℝ => 2 * t * (1 - t) * (1 - 2 * t))
      ((2 * (1 - x) + 2 * x * (-1)) * (1 - 2 * x) + (2 * x * (1 - x)) * (-2)) x :=
    h12.mul h3
  have heq : (2 * (1 - x) + 2 * x * (-1)) * (1 - 2 * x) + (2 * x * (1 - x)) * (-2) = w0 x := by
    unfold w0
    ring
  rw [heq] at h
  exact h

lemma hasDerivAt_w0 (x : ℝ) : HasDerivAt w0 (dw0 x) x := by
  have hx : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have hx2 := hasDerivAt_sq hx
  have hlin : HasDerivAt (fun t : ℝ => 1 - 6 * t) (-6) x := by
    simpa using (hx.const_mul 6).const_sub 1
  have hquad : HasDerivAt (fun t : ℝ => 6 * t ^ 2) (6 * (1 * x + x * 1)) x :=
    hx2.const_mul 6
  have h : HasDerivAt (fun t : ℝ => 2 * (1 - 6 * t + 6 * t ^ 2))
      (2 * (-6 + 6 * (1 * x + x * 1))) x :=
    (hlin.add hquad).const_mul 2
  have heq : 2 * (-6 + 6 * (1 * x + x * 1)) = dw0 x := by
    unfold dw0
    ring
  rw [heq] at h
  exact h

lemma hasDerivAt_dw0 (x : ℝ) : HasDerivAt dw0 24 x := by
  have hx : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have h : HasDerivAt (fun t : ℝ => 12 * (2 * t - 1)) (12 * (2 * 1)) x :=
    ((hx.const_mul 2).sub_const 1).const_mul 12
  have heq : 12 * (2 * (1 : ℝ)) = 24 := by norm_num
  rw [heq] at h
  exact h

lemma hasDerivAt_coeffA (x : ℝ) : HasDerivAt coeffA (derivCoeffA x) x := by
  have hp2 := hasDerivAt_sq (hasDerivAt_p x)
  have h : HasDerivAt (fun t : ℝ => 13 + (p t) ^ 2) (w0 x * p x + p x * w0 x) x :=
    hp2.const_add 13
  have heq : w0 x * p x + p x * w0 x = derivCoeffA x := by
    unfold derivCoeffA
    ring
  rw [heq] at h
  exact h

lemma hasDerivAt_derivCoeffA (x : ℝ) : HasDerivAt derivCoeffA (deriv2CoeffA x) x := by
  have hp := (hasDerivAt_p x).const_mul 2
  have hw := hasDerivAt_w0 x
  have h : HasDerivAt (fun t : ℝ => 2 * p t * w0 t)
      (2 * w0 x * w0 x + 2 * p x * dw0 x) x :=
    hp.mul hw
  have heq : 2 * w0 x * w0 x + 2 * p x * dw0 x = deriv2CoeffA x := by
    unfold deriv2CoeffA
    ring
  rw [heq] at h
  exact h

lemma hasDerivAt_coeffB (x : ℝ) : HasDerivAt coeffB (derivCoeffB x) x := by
  have hw2 := hasDerivAt_sq (hasDerivAt_w0 x)
  have hpw : HasDerivAt (fun t : ℝ => 2 * p t * dw0 t)
      (2 * w0 x * dw0 x + 2 * p x * 24) x :=
    ((hasDerivAt_p x).const_mul 2).mul (hasDerivAt_dw0 x)
  have h : HasDerivAt (fun t : ℝ => -(w0 t) ^ 2 - 2 * p t * dw0 t)
      (-(dw0 x * w0 x + w0 x * dw0 x) - (2 * w0 x * dw0 x + 2 * p x * 24)) x :=
    hw2.neg.sub hpw
  have heq : -(dw0 x * w0 x + w0 x * dw0 x) - (2 * w0 x * dw0 x + 2 * p x * 24) = derivCoeffB x := by
    unfold derivCoeffB
    ring
  rw [heq] at h
  exact h

/-- Théorème II.3d (Conditions encastrées exactes du fond u₀) :
    u₀(0) = 0, u₀'(0) = 0, u₀(1) = 0, u₀'(1) = 0. -/
theorem u0_clamped_boundary_conditions :
    u0 0 = 0 ∧ p 0 = 0 ∧ u0 1 = 0 ∧ p 1 = 0 := by
  unfold u0 p
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Théorème II.3e (Ellipticité uniforme du coefficient principal a(x) ≥ 13 > 0) :
    Pour tout x ∈ ℝ, 13 ≤ a(x) et a(x) ≠ 0, garantissant que le système différentiel
    d'ordre 4 de l'EDP 079 est partout non singulier. -/
theorem coeffA_uniformly_elliptic (x : ℝ) :
    13 ≤ coeffA x ∧ coeffA x ≠ 0 := by
  unfold coeffA
  have hsq : 0 ≤ (p x) ^ 2 := sq_nonneg (p x)
  refine ⟨by linarith, by linarith⟩

/-- Théorème II.3f (Symétrie miroir x ↦ 1 - x du fond et des coefficients a(x), b(x)) :
    u₀(1 - x) = u₀(x), p(1 - x) = -p(x), w₀(1 - x) = w₀(x),
    a(1 - x) = a(x) et b(1 - x) = b(x). -/
theorem background_mirror_symmetry (x : ℝ) :
    u0 (1 - x) = u0 x ∧
    p (1 - x) = -p x ∧
    w0 (1 - x) = w0 x ∧
    coeffA (1 - x) = coeffA x ∧
    coeffB (1 - x) = coeffB x := by
  unfold coeffA coeffB u0 p w0 dw0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Coefficients complets de l'opérateur différentiel fort d'ordre 4 de l'EDP 079 :
    α₄(x) u'''' + α₃(x) u''' + α₂(x) u'' + α₁(x) u' + α₀(x) u = 0 -/
noncomputable def edp079Alpha4 (x : ℝ) : ℂ :=
  (coeffA x : ℂ)

noncomputable def edp079Alpha3 (x : ℝ) : ℂ :=
  (2 * derivCoeffA x : ℂ)

noncomputable def edp079Alpha2 (ν : ℝ) (lam : ℂ) (x : ℝ) : ℂ :=
  ((deriv2CoeffA x - coeffB x : ℝ) : ℂ) - (ν : ℂ) * lam

noncomputable def edp079Alpha1 (κ : ℝ) (x : ℝ) : ℂ :=
  ((κ - derivCoeffB x : ℝ) : ℂ)

noncomputable def edp079Alpha0 (lam : ℂ) (_x : ℝ) : ℂ :=
  lam ^ 2 + lam

/-- Théorème II.3g (Forme développée exacte des coefficients variables de l'EDP 079) :
    Vérifie l'identité algébrique reliant (a u'')'' - (b u')' + κ u' - ν λ u'' + (λ² + λ) u
    aux cinq coefficients α₄, α₃, α₂, α₁, α₀. -/
theorem edp079_expanded_jet_identity
    (κ ν : ℝ) (lam : ℂ) (x : ℝ) (u0_val u1_val u2_val u3_val u4_val : ℂ) :
    ((coeffA x : ℂ) * u4_val + (2 * derivCoeffA x : ℂ) * u3_val + (deriv2CoeffA x : ℂ) * u2_val) -
    ((coeffB x : ℂ) * u2_val + (derivCoeffB x : ℂ) * u1_val) +
    (κ : ℂ) * u1_val - (ν : ℂ) * lam * u2_val + (lam ^ 2 + lam) * u0_val =
    edp079Alpha4 x * u4_val +
    edp079Alpha3 x * u3_val +
    edp079Alpha2 ν lam x * u2_val +
    edp079Alpha1 κ x * u1_val +
    edp079Alpha0 lam x * u0_val := by
  unfold edp079Alpha4 edp079Alpha3 edp079Alpha2 edp079Alpha1 edp079Alpha0
  simp only [Complex.ofReal_sub]
  ring

#print axioms hasDerivAt_u0
#print axioms hasDerivAt_coeffA
#print axioms hasDerivAt_coeffB
#print axioms u0_clamped_boundary_conditions
#print axioms coeffA_uniformly_elliptic
#print axioms background_mirror_symmetry
#print axioms edp079_expanded_jet_identity

end MCDS.EDP079BackgroundPolynomialCoefficients

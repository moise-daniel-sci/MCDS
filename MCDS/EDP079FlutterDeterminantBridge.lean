import MCDS.EDP079ContinuousPencil
import MCDS.EDP079ContinuousFlutterDeterminant

namespace MCDS.EDP079FlutterDeterminantBridge

open Complex MeasureTheory
open MCDS.EDP079ContinuousPencil
open MCDS.EDP079ContinuousFlutterDeterminant

/-!
# PHASE II : Raccord du crayon spectral continu au déterminant de flottement

Ce module autonome relie :
1. `weakSpectralPencil` (PHASE I) à `continuousSesquilinearPencil` (`EDP079ContinuousFlutterDeterminant`),
2. Le symbole caractéristique d'ordre 4 de l'opérateur homogène à `charPoly` et `continuousCharacteristicDet`,
3. La décomposition énergétique complexe du crayon sur l'axe imaginaire `λ = i ω`.
-/

/-- [PHASE II.1] Identité exacte entre le crayon faible de la PHASE I (`weakSpectralPencil`)
    et le crayon sesquilinéaire continu (`continuousSesquilinearPencil`) spécialisé en
    (ρ = 1, γ = 1, p = bgSlope, w = bgCurve). -/
theorem weakSpectralPencil_eq_continuousSesquilinearPencil
    (lam : ℂ) (kappa nu : ℝ) (u v : ℝ → ℂ) :
    weakSpectralPencil lam kappa nu u v =
      continuousSesquilinearPencil 1 1 nu kappa lam bgSlope bgCurve u v := by
  unfold weakSpectralPencil continuousSesquilinearPencil continuousSpectralPencil
    spectralPencilWeak massForm gradientDampingForm transportForm tangentStiffnessForm
    stiffnessIntegrand continuousMassForm continuousDampingForm
    continuousTransportForm continuousStiffnessForm
  have hK :
      (∫ x in (0 : ℝ)..1,
        (13 + (bgSlope x : ℂ) ^ 2) * deriv (deriv u) x * star (deriv (deriv v) x) +
        2 * (bgSlope x : ℂ) * (bgCurve x : ℂ) *
          (deriv u x * star (deriv (deriv v) x) + deriv (deriv u) x * star (deriv v x)) +
        (bgCurve x : ℂ) ^ 2 * deriv u x * star (deriv v x)) =
      (∫ x in (0 : ℝ)..1,
        ((13 + (bgSlope x) ^ 2 : ℝ) : ℂ) * deriv (deriv u) x * star (deriv (deriv v) x) +
        ((2 * bgSlope x * bgCurve x : ℝ) : ℂ) *
          (deriv u x * star (deriv (deriv v) x) + deriv (deriv u) x * star (deriv v x)) +
        (((bgCurve x) ^ 2 : ℝ) : ℂ) * deriv u x * star (deriv v x)) := by
    congr 1
    funext x
    push_cast
    ring
  rw [hK]
  push_cast
  ring

/-- [PHASE II.1] Implication des conditions d'encastrement `ClampedDifferentiableField`
    vers `IsClamped`. -/
theorem clampedDifferentiableField_implies_isClamped {u : ℝ → ℂ}
    (hu : ClampedDifferentiableField u) :
    IsClamped u := by
  rcases hu with ⟨_, _, h0, hd0, h1, hd1⟩
  exact ⟨h0, hd0, h1, hd1⟩

/-- Symbole caractéristique complet du crayon continu homogène (p = 0, w = 0)
    évalué sur un mode exponentiel exp(r x). -/
def homogeneousPencilSymbol (lam : ℂ) (kappa nu : ℝ) (r : ℂ) : ℂ :=
  13 * r ^ 4 + ((kappa : ℂ) - (nu : ℂ) * lam) * r ^ 2 +
    (-((kappa : ℂ) * (1 - 1)) + 0) + (lam ^ 2 + lam)

/-- Symbole caractéristique homogène exact de L_{λ,κ,ν}(exp(r x)) lorsque p = 0, w = 0 :
    13 r⁴ - ν λ r² - κ r + (λ² + λ). -/
def homogeneousOperatorSymbol (lam : ℂ) (kappa nu : ℝ) (r : ℂ) : ℂ :=
  13 * r ^ 4 - (nu : ℂ) * lam * r ^ 2 - (kappa : ℂ) * r + (lam ^ 2 + lam)

/-- [PHASE II.2] Réduction sans amortissement de gradient (ν = 0) :
    le symbole homogène coïncide exactement avec la loi d'échelle de `charPoly`
    avec ε = 13, κ_eff = -κ / 13, μ_eff = (λ² + λ) / 13. -/
theorem homogeneousOperatorSymbol_nu_zero_eq_charPoly
    (lam : ℂ) (kappa : ℝ) (r : ℂ) :
    homogeneousOperatorSymbol lam kappa 0 r =
      13 * charPoly (-(kappa : ℂ) / 13) ((lam ^ 2 + lam) / 13) r := by
  unfold homogeneousOperatorSymbol charPoly
  field_simp
  push_cast
  ring

/-- [PHASE II.2] Raccord entre les 4 racines caractéristiques du symbole homogène (ν = 0)
    et l'annulation du déterminant encastré `continuousCharacteristicDet r = 0` :
    s'il existe un mode propre encastré non trivial c ≠ 0 sur exp(r_i x),
    alors `continuousCharacteristicDet r = 0`. -/
theorem homogeneous_clamped_eigenmode_implies_det_zero
    (lam : ℂ) (kappa : ℝ) (r c : Fin 4 → ℂ)
    (_hroots : ∀ i : Fin 4, homogeneousOperatorSymbol lam kappa 0 (r i) = 0)
    (hc : c ≠ 0)
    (h0 : (∑ i : Fin 4, c i) = 0)
    (h1 : (∑ i : Fin 4, c i * r i) = 0)
    (h2 : (∑ i : Fin 4, c i * Complex.exp (r i)) = 0)
    (h3 : (∑ i : Fin 4, c i * r i * Complex.exp (r i)) = 0) :
    continuousCharacteristicDet r = 0 :=
  nontrivial_clamped_mode_implies_det_eq_zero r c hc h0 h1 h2 h3

/-- [PHASE II.3] Décomposition spectrale sur l'axe imaginaire λ = i ω :
    pour des formes diagonales réelles M_u, G_u, K_u et un transport imaginaire pur i Q_u
    (issu de l'antisymétrie Re ⟨T u, u⟩ = 0), la cancellation de P(i ω; κ, ν)[u, u] = 0
    impose simultanément l'équilibre réactif et l'équilibre dissipatif-convectif :
      K_u - ω² M_u = 0   et   ω (M_u + ν G_u) + κ Q_u = 0. -/
theorem imaginary_crossing_balance
    (omega kappa nu M_u G_u K_u Q_u : ℝ)
    (h_pencil :
      let lam : ℂ := Complex.I * (omega : ℂ)
      lam ^ 2 * (M_u : ℂ) +
      lam * ((M_u : ℂ) + (nu : ℂ) * (G_u : ℂ)) +
      (K_u : ℂ) +
      (kappa : ℂ) * (Complex.I * (Q_u : ℂ)) = 0) :
    K_u - omega ^ 2 * M_u = 0 ∧ omega * (M_u + nu * G_u) + kappa * Q_u = 0 := by
  dsimp only at h_pencil
  have h_canon :
      ((K_u - omega ^ 2 * M_u : ℝ) : ℂ) +
        ((omega * (M_u + nu * G_u) + kappa * Q_u : ℝ) : ℂ) * Complex.I = 0 := by
    calc ((K_u - omega ^ 2 * M_u : ℝ) : ℂ) +
          ((omega * (M_u + nu * G_u) + kappa * Q_u : ℝ) : ℂ) * Complex.I
        = (Complex.I * (omega : ℂ)) ^ 2 * (M_u : ℂ) +
          (Complex.I * (omega : ℂ)) * ((M_u : ℂ) + (nu : ℂ) * (G_u : ℂ)) +
          (K_u : ℂ) + (kappa : ℂ) * (Complex.I * (Q_u : ℂ)) := by
            push_cast
            rw [mul_pow, Complex.I_sq]
            ring
      _ = 0 := h_pencil
  have h_re := congr_arg Complex.re h_canon
  have h_im := congr_arg Complex.im h_canon
  simp [-Complex.ofReal_pow] at h_re
  simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im,
    mul_one, zero_mul, add_zero, zero_add] at h_im
  exact ⟨h_re, h_im⟩

/-- [PHASE II.3] Conséquence directe sur le seuil de fréquence critique ω ≠ 0 :
    si M_u > 0, G_u ≥ 0 et ν ≥ 0, alors un franchissement oscillant (ω ≠ 0)
    est impossible sans transport non nul (κ Q_u ≠ 0). -/
theorem flutter_requires_nonzero_transport
    (omega kappa nu M_u G_u K_u Q_u : ℝ)
    (homega : omega ≠ 0)
    (hM : 0 < M_u)
    (hG : 0 ≤ G_u)
    (hnu : 0 ≤ nu)
    (h_pencil :
      let lam : ℂ := Complex.I * (omega : ℂ)
      lam ^ 2 * (M_u : ℂ) +
      lam * ((M_u : ℂ) + (nu : ℂ) * (G_u : ℂ)) +
      (K_u : ℂ) +
      (kappa : ℂ) * (Complex.I * (Q_u : ℂ)) = 0) :
    kappa * Q_u ≠ 0 := by
  have h_bal := (imaginary_crossing_balance omega kappa nu M_u G_u K_u Q_u h_pencil).2
  intro h_zero
  have h_prod : omega * (M_u + nu * G_u) = 0 := by linarith
  rcases mul_eq_zero.mp h_prod with hw0 | h_damp0
  · exact homega hw0
  · have : 0 ≤ nu * G_u := mul_nonneg hnu hG
    linarith

end MCDS.EDP079FlutterDeterminantBridge
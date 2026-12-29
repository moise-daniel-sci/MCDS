import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import MCDS.EDP079FundamentalMatrixBridge

namespace MCDS.EDP079CriticalThresholdPhaseIII

open Complex
open MCDS.EDP079FundamentalMatrixBridge

noncomputable section

/-- Rigidité réduite du mode 1 : K₁ = 72360 / 11. -/
def modalStiffness1 : ℝ := 72360 / 11

/-- Rigidité réduite du mode 2 : K₂ = 670392 / 13. -/
def modalStiffness2 : ℝ := 670392 / 13

/-- Couplage gyroscopique / convectif réduit : Q₀ = 11. -/
def modalTransportCoupling : ℝ := 11

/-- Polynôme caractéristique réduit à viscosité nulle (ν = 0) :
    P₀(z; κ) = (z² + z + K₁)(z² + z + K₂) + κ² · Q₀. -/
def zeroViscosityPencil (kappa : ℝ) (z : ℂ) : ℂ :=
  (z ^ 2 + z + (modalStiffness1 : ℂ)) * (z ^ 2 + z + (modalStiffness2 : ℂ)) +
    ((kappa ^ 2 * modalTransportCoupling : ℝ) : ℂ)

/-- [PHASE III.1] Décomposition exacte de P₀(i ω; κ) en parties réelle et imaginaire :
    Re P₀(i ω; κ) = (K₁ - ω²)(K₂ - ω²) - ω² + κ² Q₀
    Im P₀(i ω; κ) = ω (K₁ + K₂ - 2 ω²). -/
theorem zeroViscosityPencil_imag_axis_parts (kappa omega : ℝ) :
    (zeroViscosityPencil kappa (Complex.I * (omega : ℂ))).re =
      (modalStiffness1 - omega ^ 2) * (modalStiffness2 - omega ^ 2) -
        omega ^ 2 + kappa ^ 2 * modalTransportCoupling ∧
    (zeroViscosityPencil kappa (Complex.I * (omega : ℂ))).im =
      omega * (modalStiffness1 + modalStiffness2 - 2 * omega ^ 2) := by
  have h_canon :
      zeroViscosityPencil kappa (Complex.I * (omega : ℂ)) =
        (((modalStiffness1 - omega ^ 2) * (modalStiffness2 - omega ^ 2) -
          omega ^ 2 + kappa ^ 2 * modalTransportCoupling : ℝ) : ℂ) +
        ((omega * (modalStiffness1 + modalStiffness2 - 2 * omega ^ 2) : ℝ) : ℂ) * Complex.I := by
    unfold zeroViscosityPencil
    push_cast
    rw [mul_pow, Complex.I_sq]
    ring_nf
    simp [Complex.I_sq]
    ring
  refine ⟨?_, ?_⟩
  · have hr := congr_arg Complex.re h_canon
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero] at hr
    linarith
  · have hi := congr_arg Complex.im h_canon
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_add] at hi
    exact hi

/-- [PHASE III.1] Unicité de la fréquence critique oscillante ω_crit > 0 à ν = 0 :
    pour tout ω > 0, l'annulation de Im P₀(i ω; κ) = 0 équivaut exactement à
    ω² = (K₁ + K₂) / 2 = 4157496 / 143, et encadre rationnellement ω_crit ∈ [341/2, 853/5]. -/
theorem zeroViscosity_critical_frequency_unique_and_bracketed
    {kappa omega : ℝ} (homega : 0 < omega)
    (h_neutral : zeroViscosityPencil kappa (Complex.I * (omega : ℂ)) = 0) :
    omega ^ 2 = 4157496 / 143 ∧ (341 / 2 : ℝ) ≤ omega ∧ omega ≤ (853 / 5 : ℝ) := by
  have h_im := (zeroViscosityPencil_imag_axis_parts kappa omega).2
  rw [h_neutral, Complex.zero_im] at h_im
  have h_fac : modalStiffness1 + modalStiffness2 - 2 * omega ^ 2 = 0 :=
    (mul_eq_zero.mp h_im.symm).resolve_left (ne_of_gt homega)
  have hw2 : omega ^ 2 = 4157496 / 143 := by
    unfold modalStiffness1 modalStiffness2 at h_fac
    norm_num at h_fac
    linarith
  refine ⟨hw2, ?_, ?_⟩
  · nlinarith [show (341 / 2 : ℝ) ^ 2 ≤ 4157496 / 143 by norm_num]
  · nlinarith [show (4157496 / 143 : ℝ) ≤ (853 / 5 : ℝ) ^ 2 by norm_num]

/-- [PHASE III.2] Encadrement rationnel strict du premier seuil critique κ_crit à ν = 0 :
    à la fréquence critique ω² = 4157496 / 143, le seuil critique exact vérifie
      κ_crit² = 10348499699784 / 224939
    d'où l'encadrement rationnel certifié :
      6782 ≤ κ_crit ≤ 6783. -/
theorem zeroViscosity_critical_kappa_exact_and_bracketed
    {kappa omega : ℝ} (hkappa : 0 ≤ kappa) (homega : 0 < omega)
    (h_neutral : zeroViscosityPencil kappa (Complex.I * (omega : ℂ)) = 0) :
    kappa ^ 2 = 10348499699784 / 224939 ∧ (6782 : ℝ) ≤ kappa ∧ kappa ≤ (6783 : ℝ) := by
  have hw2 := (zeroViscosity_critical_frequency_unique_and_bracketed homega h_neutral).1
  have h_re := (zeroViscosityPencil_imag_axis_parts kappa omega).1
  rw [h_neutral, Complex.zero_re] at h_re
  have hk2 : kappa ^ 2 = 10348499699784 / 224939 := by
    unfold modalStiffness1 modalStiffness2 modalTransportCoupling at h_re
    rw [hw2] at h_re
    norm_num at h_re
    linarith
  refine ⟨hk2, ?_, ?_⟩
  · nlinarith [show (6782 : ℝ) ^ 2 ≤ 10348499699784 / 224939 by norm_num]
  · nlinarith [show (10348499699784 / 224939 : ℝ) ≤ (6783 : ℝ) ^ 2 by norm_num]

/-- [PHASE III.2] Signe de la partie réelle critique R(κ) = Re P₀(i ω_crit; κ) :
    R(κ) < 0 pour tout 0 ≤ κ ≤ 6782 (régime sous-critique) et 0 < R(κ) pour tout κ ≥ 6783
    (franchissement de la frontière de Routh–Hurwitz). -/
theorem zeroViscosity_critical_real_part_sign_change (kappa : ℝ) :
    (0 ≤ kappa → kappa ≤ 6782 →
      (zeroViscosityPencil kappa (Complex.I * ((4157496 / 143 : ℝ).sqrt : ℂ))).re < 0) ∧
    (6783 ≤ kappa →
      0 < (zeroViscosityPencil kappa (Complex.I * ((4157496 / 143 : ℝ).sqrt : ℂ))).re) := by
  have h_sq : ((4157496 / 143 : ℝ).sqrt) ^ 2 = 4157496 / 143 :=
    Real.sq_sqrt (by norm_num)
  have h_re := (zeroViscosityPencil_imag_axis_parts kappa ((4157496 / 143 : ℝ).sqrt)).1
  rw [h_re, h_sq]
  unfold modalStiffness1 modalStiffness2 modalTransportCoupling
  constructor
  · intro hk0 hk1
    nlinarith [show (0 : ℝ) ≤ kappa ^ 2 by positivity, show kappa ^ 2 ≤ 6782 ^ 2 by nlinarith]
  · intro hk2
    nlinarith [show (6783 : ℝ) ^ 2 ≤ kappa ^ 2 by nlinarith]

/-- [PHASE III.3 — THÉORÈME CONTINU DE LOCALISATION PAR CHANGEMENT DE SIGNE]
    Pour toute famille continue `Delta_re : ℝ → ℝ` sur un intervalle rationnel `[k_minus, k_plus]`,
    si `Delta_re k_minus ≤ 0` et `0 ≤ Delta_re k_plus`, il existe un seuil critique exact
    `k_crit ∈ [k_minus, k_plus]` tel que `Delta_re k_crit = 0`. -/
theorem continuous_threshold_bracket_by_ivt
    (Delta_re : ℝ → ℝ) {k_minus k_plus : ℝ} (hk : k_minus ≤ k_plus)
    (hcont : ContinuousOn Delta_re (Set.Icc k_minus k_plus))
    (h_neg : Delta_re k_minus ≤ 0) (h_pos : 0 ≤ Delta_re k_plus) :
    ∃ k_crit ∈ Set.Icc k_minus k_plus, Delta_re k_crit = 0 :=
  intermediate_value_Icc hk hcont ⟨h_neg, h_pos⟩

end

end MCDS.EDP079CriticalThresholdPhaseIII

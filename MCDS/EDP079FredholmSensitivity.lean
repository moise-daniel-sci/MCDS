import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace MCDS.EDP079FredholmSensitivity

open Complex

/-- Produit déterminant réel 2×2 : Im(conj(z₁) * z₂) = re(z₁)*im(z₂) - im(z₁)*re(z₂) -/
def det2 (z₁ z₂ : ℂ) : ℝ :=
  z₁.re * z₂.im - z₁.im * z₂.re

/-- Relation exacte entre det2 et la partie imaginaire du produit hermitien conj(z₁) * z₂ -/
lemma det2_eq_im_conj_mul (z₁ z₂ : ℂ) :
    det2 z₁ z₂ = (starRingEnd ℂ z₁ * z₂).im := by
  unfold det2
  simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Antisymétrie de det2 -/
lemma det2_skew (z₁ z₂ : ℂ) :
    det2 z₁ z₂ = -det2 z₂ z₁ := by
  unfold det2
  ring

/-- Annulation diagonale de det2 -/
lemma det2_self (z : ℂ) :
    det2 z z = 0 := by
  unfold det2
  ring

/-- Équation de solvabilité de Fredholm au premier ordre le long de la courbe neutre :
    κ' * A + ω' * B + C = 0
    où :
      A = ⟨ψ, T φ⟩                 (sensibilité au transport)
      B = (-2 ω_c + i) ⟨ψ, M φ⟩   (sensibilité fréquentielle inertielle)
      C = i ω_c ⟨ψ, G φ⟩          (forçage dissipatif au premier ordre) -/
def fredholmFirstOrderCondition (A B C : ℂ) (dκ dω : ℝ) : Prop :=
  (dκ : ℂ) * A + (dω : ℂ) * B + C = 0

/-- Décomposition réelle/imaginaire de la condition de Fredholm -/
lemma fredholm_re_im (A B C : ℂ) (dκ dω : ℝ)
    (h : fredholmFirstOrderCondition A B C dκ dω) :
    dκ * A.re + dω * B.re + C.re = 0 ∧
    dκ * A.im + dω * B.im + C.im = 0 := by
  unfold fredholmFirstOrderCondition at h
  have hre := congr_arg Complex.re h
  have him := congr_arg Complex.im h
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.zero_re] at hre
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, Complex.zero_im] at him
  exact ⟨hre, him⟩

/-- Théorème V.1 (Formule analytique exacte de la pente critique κ'_crit(0)) :
    Sous la condition de transversalité det2(B, A) ≠ 0, la pente initiale de la
    frontière de stabilité est donnée de manière unique par :
      dκ/dν(0) = - det2(B, C) / det2(B, A) -/
theorem fredholm_critical_slope_formula
    (A B C : ℂ) (dκ dω : ℝ)
    (htrans : det2 B A ≠ 0)
    (hfred : fredholmFirstOrderCondition A B C dκ dω) :
    dκ = -det2 B C / det2 B A := by
  obtain ⟨hre, him⟩ := fredholm_re_im A B C dκ dω hfred
  -- On élimine dω en combinant B.im * hre - B.re * him = 0
  have helim : dκ * (B.im * A.re - B.re * A.im) + (B.im * C.re - B.re * C.im) = 0 := by
    calc dκ * (B.im * A.re - B.re * A.im) + (B.im * C.re - B.re * C.im)
        = B.im * (dκ * A.re + dω * B.re + C.re) -
          B.re * (dκ * A.im + dω * B.im + C.im) := by ring
      _ = B.im * 0 - B.re * 0 := by rw [hre, him]
      _ = 0 := by ring
  have hdetA : B.im * A.re - B.re * A.im = -det2 B A := by
    unfold det2
    ring
  have hdetC : B.im * C.re - B.re * C.im = -det2 B C := by
    unfold det2
    ring
  rw [hdetA, hdetC] at helim
  have hlin : dκ * det2 B A = -det2 B C := by linarith
  exact eq_div_of_mul_eq htrans hlin

/-- Théorème V.2 (Critère analytique de déstabilisation par dissipation — κ'_crit(0) < 0) :
    Dès que le déterminant de couplage transport-inertie det2(B, A) et le déterminant
    de couplage dissipation-inertie det2(B, C) sont non nuls et de même signe
    (det2(B, A) * det2(B, C) > 0), la pente initiale de la courbe critique est
    strictement négative : dκ/dν(0) < 0. -/
theorem dissipation_induced_destabilization
    (A B C : ℂ) (dκ dω : ℝ)
    (hsign : 0 < det2 B A * det2 B C)
    (hfred : fredholmFirstOrderCondition A B C dκ dω) :
    dκ < 0 := by
  have htrans : det2 B A ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hsign
    exact lt_irrefl 0 hsign
  rw [fredholm_critical_slope_formula A B C dκ dω htrans hfred]
  rw [neg_div, neg_lt_zero]
  exact div_pos_iff.mpr (by
    rcases mul_pos_iff.mp hsign with ⟨hA, hC⟩ | ⟨hA, hC⟩
    · exact Or.inl ⟨hC, hA⟩
    · exact Or.inr ⟨hC, hA⟩)

/-- Forme explicite des coefficients B et C en fonction de ω_c et des formes
    biorthogonales m = ⟨ψ, M φ⟩ et g = ⟨ψ, G φ⟩ -/
noncomputable def inertialCoeff (ω_c : ℝ) (m : ℂ) : ℂ :=
  ((-2 * ω_c : ℝ) + Complex.I) * m

noncomputable def dissipativeCoeff (ω_c : ℝ) (g : ℂ) : ℂ :=
  (Complex.I * (ω_c : ℝ)) * g

/-- Calcul explicite de det2(B, C) en fonction des formes biorthogonales m et g :
    det2(B, C) = ω_c * (Im(conj(m) * g) - 2 ω_c * Re(conj(m) * g)) -/
theorem det2_inertial_dissipative (ω_c : ℝ) (m g : ℂ) :
    det2 (inertialCoeff ω_c m) (dissipativeCoeff ω_c g) =
      ω_c * ((starRingEnd ℂ m * g).im - 2 * ω_c * (starRingEnd ℂ m * g).re) := by
  unfold det2 inertialCoeff dissipativeCoeff
  simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

#print axioms fredholm_critical_slope_formula
#print axioms dissipation_induced_destabilization
#print axioms det2_inertial_dissipative

end MCDS.EDP079FredholmSensitivity

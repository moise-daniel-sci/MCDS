import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace MCDS.EDP079CauchyExistenceContinuous

open Complex Set

/-- Espace d'état de Cauchy d'ordre 4 : Y = (u, u', u'', u''') ∈ Fin 4 → ℂ -/
abbrev State4 := Fin 4 → ℂ

/-- Coefficients réduits du système compagnon Y'(x) = A(x) Y(x) sur,
    obtenus en divisant par le terme principal elliptique a(x) = 13 + p(x)² ≥ 13. -/
structure CompanionCoeffs where
  q0 : ℝ → ℂ   -- - (λ² + λ) / a(x)
  q1 : ℝ → ℂ   -- - (κ - b'(x)) / a(x)
  q2 : ℝ → ℂ   -- - (a''(x) - b(x) - ν λ) / a(x)
  q3 : ℝ → ℂ   -- - (2 a'(x)) / a(x)

/-- Action linéaire de la matrice compagnon A(x) sur un vecteur d'état Y ∈ State4 -/
def companionAction (C : CompanionCoeffs) (x : ℝ) (Y : State4) : State4
  | 0 => Y 1
  | 1 => Y 2
  | 2 => Y 3
  | 3 => C.q0 x * Y 0 + C.q1 x * Y 1 + C.q2 x * Y 2 + C.q3 x * Y 3

/-- Linéarité exacte (additivité et homogénéité) de A(x) sur State4 -/
lemma companionAction_add (C : CompanionCoeffs) (x : ℝ) (Y Z : State4) :
    companionAction C x (Y + Z) = companionAction C x Y + companionAction C x Z := by
  ext i
  fin_cases i <;> simp [companionAction]
  ring

lemma companionAction_smul (C : CompanionCoeffs) (x : ℝ) (c : ℂ) (Y : State4) :
    companionAction C x (c • Y) = c • companionAction C x Y := by
  ext i
  fin_cases i <;> simp [companionAction]
  ring

/-- Continuité de x ↦ A(x) Y sur [0, 1] pour tout Y fixé dès que q₀, q₁, q₂, q₃ sont continus -/
lemma continuousOn_companionAction_fst
    (C : CompanionCoeffs)
    (hq0 : ContinuousOn C.q0 (Icc 0 1))
    (hq1 : ContinuousOn C.q1 (Icc 0 1))
    (hq2 : ContinuousOn C.q2 (Icc 0 1))
    (hq3 : ContinuousOn C.q3 (Icc 0 1))
    (Y : State4) :
    ContinuousOn (fun x => companionAction C x Y) (Icc 0 1) := by
  rw [continuousOn_pi]
  intro i
  fin_cases i
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · simp only [companionAction]
    exact (((hq0.mul continuousOn_const).add (hq1.mul continuousOn_const)).add
      (hq2.mul continuousOn_const)).add (hq3.mul continuousOn_const)

/-- Théorème A.1 (Borne de Lipschitz uniforme de A(x) sur) :
    Si les coefficients réduits q₀, q₁, q₂, q₃ sont uniformément bornés sur [0, 1]
    par une constante M ≥ 0, alors le champ f(x, Y) = A(x) Y est Lipschitzien
    en Y de constante L = max 1 (4 * M) pour tout x ∈. -/
theorem companionAction_lipschitz_on_Icc
    (C : CompanionCoeffs) (M : ℝ) (hM : 0 ≤ M)
    (hq0 : ∀ x ∈ Icc (0 : ℝ) 1, ‖C.q0 x‖ ≤ M)
    (hq1 : ∀ x ∈ Icc (0 : ℝ) 1, ‖C.q1 x‖ ≤ M)
    (hq2 : ∀ x ∈ Icc (0 : ℝ) 1, ‖C.q2 x‖ ≤ M)
    (hq3 : ∀ x ∈ Icc (0 : ℝ) 1, ‖C.q3 x‖ ≤ M)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (Y Z : State4) :
    ‖companionAction C x Y - companionAction C x Z‖ ≤ max 1 (4 * M) * ‖Y - Z‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (norm_nonneg _))]
  intro i
  fin_cases i
  · simp only [companionAction, Pi.sub_apply]
    calc ‖Y 1 - Z 1‖
        ≤ ‖Y - Z‖ := norm_le_pi_norm (Y - Z) 1
      _ = 1 * ‖Y - Z‖ := (one_mul _).symm
      _ ≤ max 1 (4 * M) * ‖Y - Z‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · simp only [companionAction, Pi.sub_apply]
    calc ‖Y 2 - Z 2‖
        ≤ ‖Y - Z‖ := norm_le_pi_norm (Y - Z) 2
      _ = 1 * ‖Y - Z‖ := (one_mul _).symm
      _ ≤ max 1 (4 * M) * ‖Y - Z‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · simp only [companionAction, Pi.sub_apply]
    calc ‖Y 3 - Z 3‖
        ≤ ‖Y - Z‖ := norm_le_pi_norm (Y - Z) 3
      _ = 1 * ‖Y - Z‖ := (one_mul _).symm
      _ ≤ max 1 (4 * M) * ‖Y - Z‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · simp only [companionAction, Pi.sub_apply]
    have hdiff :
        (C.q0 x * Y 0 + C.q1 x * Y 1 + C.q2 x * Y 2 + C.q3 x * Y 3) -
        (C.q0 x * Z 0 + C.q1 x * Z 1 + C.q2 x * Z 2 + C.q3 x * Z 3) =
        C.q0 x * (Y 0 - Z 0) + C.q1 x * (Y 1 - Z 1) +
        C.q2 x * (Y 2 - Z 2) + C.q3 x * (Y 3 - Z 3) := by ring
    rw [hdiff]
    have h0 : ‖C.q0 x * (Y 0 - Z 0)‖ ≤ M * ‖Y - Z‖ := by
      rw [norm_mul]
      exact mul_le_mul (hq0 x hx) (norm_le_pi_norm (Y - Z) 0) (norm_nonneg _) hM
    have h1 : ‖C.q1 x * (Y 1 - Z 1)‖ ≤ M * ‖Y - Z‖ := by
      rw [norm_mul]
      exact mul_le_mul (hq1 x hx) (norm_le_pi_norm (Y - Z) 1) (norm_nonneg _) hM
    have h2 : ‖C.q2 x * (Y 2 - Z 2)‖ ≤ M * ‖Y - Z‖ := by
      rw [norm_mul]
      exact mul_le_mul (hq2 x hx) (norm_le_pi_norm (Y - Z) 2) (norm_nonneg _) hM
    have h3 : ‖C.q3 x * (Y 3 - Z 3)‖ ≤ M * ‖Y - Z‖ := by
      rw [norm_mul]
      exact mul_le_mul (hq3 x hx) (norm_le_pi_norm (Y - Z) 3) (norm_nonneg _) hM
    have hsum : ‖C.q0 x * (Y 0 - Z 0) + C.q1 x * (Y 1 - Z 1) +
        C.q2 x * (Y 2 - Z 2) + C.q3 x * (Y 3 - Z 3)‖ ≤ (4 * M) * ‖Y - Z‖ := by
      calc ‖C.q0 x * (Y 0 - Z 0) + C.q1 x * (Y 1 - Z 1) +
              C.q2 x * (Y 2 - Z 2) + C.q3 x * (Y 3 - Z 3)‖
          ≤ ‖C.q0 x * (Y 0 - Z 0) + C.q1 x * (Y 1 - Z 1) + C.q2 x * (Y 2 - Z 2)‖ +
            ‖C.q3 x * (Y 3 - Z 3)‖ := norm_add_le _ _
        _ ≤ ‖C.q0 x * (Y 0 - Z 0) + C.q1 x * (Y 1 - Z 1)‖ +
            ‖C.q2 x * (Y 2 - Z 2)‖ + ‖C.q3 x * (Y 3 - Z 3)‖ := by
            linarith [norm_add_le (C.q0 x * (Y 0 - Z 0) + C.q1 x * (Y 1 - Z 1)) (C.q2 x * (Y 2 - Z 2))]
        _ ≤ ‖C.q0 x * (Y 0 - Z 0)‖ + ‖C.q1 x * (Y 1 - Z 1)‖ +
            ‖C.q2 x * (Y 2 - Z 2)‖ + ‖C.q3 x * (Y 3 - Z 3)‖ := by
            linarith [norm_add_le (C.q0 x * (Y 0 - Z 0)) (C.q1 x * (Y 1 - Z 1))]
        _ ≤ (4 * M) * ‖Y - Z‖ := by linarith
    exact le_trans hsum (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- Énergie euclidienne au carré sur State4 : E(Y) = ∑ i : Fin 4, normSq (Y i) -/
def stateEnergySq (Y : State4) : ℝ :=
  ∑ i : Fin 4, Complex.normSq (Y i)

lemma stateEnergySq_nonneg (Y : State4) : 0 ≤ stateEnergySq Y :=
  Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (Y i)

/-- Équivalence de normes entre la norme uniforme ‖Y‖ et l'énergie euclidienne E(Y) :
    ‖Y‖² ≤ E(Y) ≤ 4 * ‖Y‖². -/
lemma norm_sq_le_stateEnergySq (Y : State4) :
    ‖Y‖ ^ 2 ≤ stateEnergySq Y := by
  have hle : ‖Y‖ ≤ Real.sqrt (stateEnergySq Y) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [← Real.sqrt_sq (norm_nonneg (Y i))]
    apply Real.sqrt_le_sqrt
    rw [← Complex.normSq_eq_norm_sq]
    exact Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (Y j)) (Finset.mem_univ i)
  calc ‖Y‖ ^ 2 ≤ (Real.sqrt (stateEnergySq Y)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg Y) hle 2
    _ = stateEnergySq Y := Real.sq_sqrt (stateEnergySq_nonneg Y)

#print axioms companionAction_add
#print axioms companionAction_smul
#print axioms continuousOn_companionAction_fst
#print axioms companionAction_lipschitz_on_Icc

end MCDS.EDP079CauchyExistenceContinuous

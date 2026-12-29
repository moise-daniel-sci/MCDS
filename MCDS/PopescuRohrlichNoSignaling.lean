import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Boîtes de Popescu–Rohrlich & Principe de Non-Signalement Causal (MCDS / Advenance)
Module : MCDS.PopescuRohrlichNoSignaling
Auteur : Moïse DANIEL — Décembre 2026
-/

namespace MCDS.PopescuRohrlich

noncomputable def prProb (x y a b : Bool) : ℝ :=
  if (a != b) == (x && y) then (1 / 2 : ℝ) else 0

theorem pr_box_is_valid_probability (x y : Bool) :
    (∀ a b : Bool, 0 ≤ prProb x y a b) ∧
    prProb x y false false + prProb x y false true +
    prProb x y true false + prProb x y true true = 1 := by
  constructor
  · intro a b
    unfold prProb
    split_ifs <;> norm_num
  · cases x <;> cases y <;> unfold prProb <;> simp <;> norm_num

noncomputable def marginalAlice (x y a : Bool) : ℝ :=
  prProb x y a false + prProb x y a true

noncomputable def marginalBob (x y b : Bool) : ℝ :=
  prProb x y false b + prProb x y true b

theorem pr_box_no_signaling_alice (x a : Bool) :
    marginalAlice x false a = 1 / 2 ∧
    marginalAlice x true a = 1 / 2 ∧
    marginalAlice x false a = marginalAlice x true a := by
  cases x <;> cases a <;> unfold marginalAlice prProb <;> simp

theorem pr_box_no_signaling_bob (y b : Bool) :
    marginalBob false y b = 1 / 2 ∧
    marginalBob true y b = 1 / 2 ∧
    marginalBob false y b = marginalBob true y b := by
  cases y <;> cases b <;> unfold marginalBob prProb <;> simp

noncomputable def prCorrelator (x y : Bool) : ℝ :=
  (prProb x y false false + prProb x y true true) -
  (prProb x y false true + prProb x y true false)

theorem pr_box_reaches_algebraic_ceiling_four :
    prCorrelator false false = 1 ∧
    prCorrelator false true = 1 ∧
    prCorrelator true false = 1 ∧
    prCorrelator true true = -1 ∧
    prCorrelator false false + prCorrelator false true +
    prCorrelator true false - prCorrelator true true = 4 := by
  unfold prCorrelator prProb
  simp
  norm_num

#print axioms pr_box_is_valid_probability
#print axioms pr_box_no_signaling_alice
#print axioms pr_box_no_signaling_bob
#print axioms pr_box_reaches_algebraic_ceiling_four

end MCDS.PopescuRohrlich

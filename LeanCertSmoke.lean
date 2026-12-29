module

public import Mathlib.Analysis.Complex.ExponentialBounds

public section

-- Le nom historique est conservé ; la preuve ne dépend plus de la tactique tierce.
theorem leancert_exp_smoke :
    Real.exp 1 < 3 := by
  exact Real.exp_one_lt_three

#print axioms leancert_exp_smoke
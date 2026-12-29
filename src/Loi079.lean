module

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Basic

open Filter Topology

noncomputable def tanhR (x : ℝ) : ℝ :=
  (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x))

lemma tanhR_eq_tanh (x : ℝ) :
  tanhR x = Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  unfold tanhR
  have hden : Real.exp x + Real.exp (-x) ≠ 0 := by positivity
  field_simp [hden]

noncomputable def H_eff (V₀ α β : ℝ) (a : ℝ) : ℝ :=
  if _h : a = 0 then 0
  else (V₀ + (α * tanhR (β * a)) / a) * (1 - Real.exp (-5 * a))

noncomputable def H_envelope (V₀ α β : ℝ) (a : ℝ) : ℝ :=
  (V₀ + α * β) * (5 * a)

lemma tanhR_nonneg_local {x : ℝ} (hx : 0 ≤ x) :
  0 ≤ tanhR x := by
  rw [tanhR_eq_tanh, Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr hx) (Real.cosh_pos x).le

lemma tanhR_le_self_local {x : ℝ} (hx : 0 ≤ x) :
  tanhR x ≤ x := by
  rw [tanhR_eq_tanh, Real.tanh_eq_sinh_div_cosh]
  let f : ℝ → ℝ := fun t => t * Real.cosh t - Real.sinh t
  have hdiff : Differentiable ℝ f := by
    dsimp [f]
    fun_prop
  have hderiv (t : ℝ) :
      HasDerivAt f (t * Real.sinh t) t := by
    have h := ((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)).sub
      (Real.hasDerivAt_sinh t)
    convert h using 1
    · funext z
      rfl
    · simp
  have hmono : MonotoneOn f (Set.Icc (0 : ℝ) x) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hdiff.continuous.continuousOn
      hdiff.differentiableOn (by
        intro t ht
        have htIcc : t ∈ Set.Icc (0 : ℝ) x := interior_subset ht
        rw [(hderiv t).deriv]
        exact mul_nonneg htIcc.1 (Real.sinh_nonneg_iff.mpr htIcc.1))
  have hfx : 0 ≤ f x := by
    have h := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
    simpa [f] using h
  have hineq : Real.sinh x ≤ x * Real.cosh x := by
    dsimp [f] at hfx
    linarith
  exact (div_le_iff₀ (Real.cosh_pos x)).2 hineq

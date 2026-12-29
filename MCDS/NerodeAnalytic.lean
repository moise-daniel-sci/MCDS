module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

open Filter Set
open scoped Topology

namespace SpectralGaugeQuotient

/-- On a connected time domain, analytic scalar observations with matching
derivatives at zero agree throughout the domain. -/
theorem analytic_equal_of_all_derivatives
    (f g : ℝ → ℝ) (U : Set ℝ) (hU : IsPreconnected U) (h0 : 0 ∈ U)
    (hf : AnalyticOnNhd ℝ f U) (hg : AnalyticOnNhd ℝ g U)
    (hjets : ∀ n : ℕ, iteratedDeriv n f 0 = iteratedDeriv n g 0) :
    Set.EqOn f g U := by
  have ha : AnalyticAt ℝ (fun t => f t - g t) 0 :=
    (hf 0 h0).sub (hg 0 h0)
  have horder : analyticOrderAt (fun t => f t - g t) 0 = ⊤ := by
    rw [ENat.eq_top_iff_forall_ge]
    intro n
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).2
    intro i hi
    rw [iteratedDeriv_fun_sub (hf 0 h0).contDiffAt (hg 0 h0).contDiffAt]
    exact sub_eq_zero.mpr (hjets i)
  have hevent : f =ᶠ[𝓝 (0 : ℝ)] g := by
    have h := analyticOrderAt_eq_top.mp horder
    filter_upwards [h] with t ht
    exact sub_eq_zero.mp ht
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hU h0 hevent

#print axioms analytic_equal_of_all_derivatives

end SpectralGaugeQuotient

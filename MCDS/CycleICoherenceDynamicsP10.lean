module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Linarith
public import MCDS.Loi20SaturationP10

@[expose] public section

/-!
# CycleICoherenceDynamicsP10.lean
Formalisation Lean 4 du **Cycle I (Existence, Ouverture, Transition & Effondrement)**
du corpus CSU/RSU (Moïse Daniel, 2026) :
1. **Loi 0 (Sélection des régimes)** : `F(I(R)) = R` et `C ≥ C_min`.
2. **Loi d'Ouverture & Loi Trans-Régime** : `I(R₂) = O(I(R₁))`, `C(R₂) > C(R₁)`,
   et préservation de cohérence `C(R₁) = C(R₂)` sous transition `T`.
3. **Loi d'Effondrement du Vide Actif** : `dC/dt = -K (C(t) - C_min)` (`K > 0`) :
   - solution explicite `C(t) - C_min = (C(0) - C_min) * exp(-K * t)` ;
   - préservation stricte du seuil `C_min ≤ C(t)` de la Loi 0 ;
   - convergence asymptotique `C(t) → C_min` quand `t → +∞`.
-/

namespace DanielCycleI

open Filter Topology
open DanielLoi20

/-- Système de sélection de régimes du Cycle I (Loi 0). -/
structure RegimeSelectionSystem (Regime Inv : Type*) where
  I : Regime → Inv
  F : Inv → Regime
  C : Inv → ℝ
  C_min : ℝ
  C_max : ℝ

/-- Loi 0 (Sélection des régimes) : `F(I(R)) = R` et `C(I(R)) ≥ C_min`. -/
def Law0Selected {Regime Inv : Type*} (sys : RegimeSelectionSystem Regime Inv)
    (R : Regime) : Prop :=
  sys.F (sys.I R) = R ∧ sys.C_min ≤ sys.C (sys.I R)

/-- Loi d'Ouverture : émergence d'un régime supérieur via `O` avec croissance stricte
    de cohérence dans `[C_min, C_max]`. -/
def OpeningTransition {Regime Inv : Type*} (sys : RegimeSelectionSystem Regime Inv)
    (O : Inv → Inv) (R₁ R₂ : Regime) : Prop :=
  Law0Selected sys R₁ ∧
  Law0Selected sys R₂ ∧
  sys.I R₂ = O (sys.I R₁) ∧
  sys.C (sys.I R₁) < sys.C (sys.I R₂) ∧
  sys.C (sys.I R₂) ≤ sys.C_max

/-- Loi Trans-Régime : transition admissible `I(R₂) = T(I(R₁))` préservant la cohérence. -/
def TransRegimeTransition {Regime Inv : Type*} (sys : RegimeSelectionSystem Regime Inv)
    (T : Inv → Inv) (R₁ R₂ : Regime) : Prop :=
  Law0Selected sys R₁ ∧
  Law0Selected sys R₂ ∧
  sys.I R₂ = T (sys.I R₁) ∧
  sys.C (sys.I R₁) = sys.C (sys.I R₂)

-- THÉORÈME 1 (Transitivié de la Loi Trans-Régime) :
theorem transRegime_trans {Regime Inv : Type*} (sys : RegimeSelectionSystem Regime Inv)
    (T₁ T₂ : Inv → Inv) {R₁ R₂ R₃ : Regime}
    (h₁₂ : TransRegimeTransition sys T₁ R₁ R₂)
    (h₂₃ : TransRegimeTransition sys T₂ R₂ R₃) :
    TransRegimeTransition sys (T₂ ∘ T₁) R₁ R₃ := by
  refine ⟨h₁₂.1, h₂₃.2.1, ?_, ?_⟩
  · simp only [Function.comp_apply, ← h₁₂.2.2.1, h₂₃.2.2.1]
  · exact h₁₂.2.2.2.trans h₂₃.2.2.2

-- THÉORÈME 2 (Solution explicite de la Loi d'Effondrement `dC/dt = -K (C - C_min)`) :
theorem collapse_law_explicit_solution
    {C : ℝ → ℝ} {K C_min : ℝ}
    (h_ode : ∀ t : ℝ, HasDerivAt C (-K * (C t - C_min)) t) :
    ∀ t : ℝ, C t - C_min = (C 0 - C_min) * Real.exp (-K * t) := by
  let g : ℝ → ℝ := fun t => (C t - C_min) * Real.exp (K * t)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := by
    intro t
    have h1 : HasDerivAt (fun s => C s - C_min) (-K * (C t - C_min)) t :=
      (h_ode t).sub_const C_min
    have h2 : HasDerivAt (fun s => Real.exp (K * s)) (Real.exp (K * t) * K) t := by
      have hm : HasDerivAt (fun s : ℝ => K * s) K t := by
        simpa using (hasDerivAt_id t).const_mul K
      exact hm.exp
    have hp := h1.mul h2
    convert hp using 1
    ring
  have hg_const : ∀ t : ℝ, g t = g 0 := by
    intro t
    exact is_const_of_deriv_eq_zero (fun s => (hg_deriv s).differentiableAt)
      (fun s => (hg_deriv s).deriv) t 0
  intro t
  have hgt := hg_const t
  dsimp [g] at hgt
  simp only [mul_zero, Real.exp_zero, mul_one] at hgt
  have h_mul : (C t - C_min) * Real.exp (K * t) * Real.exp (-K * t) =
      (C 0 - C_min) * Real.exp (-K * t) := by
    rw [hgt]
  have h_exp_cancel : Real.exp (K * t) * Real.exp (-K * t) = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    C t - C_min = (C t - C_min) * (Real.exp (K * t) * Real.exp (-K * t)) := by
      rw [h_exp_cancel, mul_one]
    _ = (C t - C_min) * Real.exp (K * t) * Real.exp (-K * t) := by ring
    _ = (C 0 - C_min) * Real.exp (-K * t) := h_mul

-- THÉORÈME 3 (Préservation du seuil minimal `C_min ≤ C(t)` de la Loi 0) :
theorem collapse_preserves_c_min
    {C : ℝ → ℝ} {K C_min : ℝ}
    (h_ode : ∀ t : ℝ, HasDerivAt C (-K * (C t - C_min)) t)
    (h0 : C_min ≤ C 0) :
    ∀ t : ℝ, C_min ≤ C t := by
  intro t
  have h_sol := collapse_law_explicit_solution h_ode t
  have h_nonneg : 0 ≤ (C 0 - C_min) * Real.exp (-K * t) :=
    mul_nonneg (sub_nonneg.mpr h0) (Real.exp_pos _).le
  linarith

-- THÉORÈME 4 (Convergence asymptotique vers `C_min` pour `K > 0`) :
theorem collapse_tendsto_c_min
    {C : ℝ → ℝ} {K C_min : ℝ}
    (hK : 0 < K)
    (h_ode : ∀ t : ℝ, HasDerivAt C (-K * (C t - C_min)) t) :
    Tendsto C atTop (𝓝 C_min) := by
  have h_eq : C = fun t => C_min + (C 0 - C_min) * Real.exp (-K * t) := by
    ext t
    linarith [collapse_law_explicit_solution h_ode t]
  rw [h_eq]
  have h_lin : Tendsto (fun t : ℝ => -K * t) atTop atBot := by
    simpa [neg_mul] using (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hK))
  have h_exp : Tendsto (fun t : ℝ => Real.exp (-K * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h_lin
  have h_prod : Tendsto (fun t : ℝ => (C 0 - C_min) * Real.exp (-K * t)) atTop (𝓝 0) := by
    simpa using h_exp.const_mul (C 0 - C_min)
  simpa using h_prod.const_add C_min

#print axioms transRegime_trans
#print axioms collapse_law_explicit_solution
#print axioms collapse_preserves_c_min
#print axioms collapse_tendsto_c_min

end DanielCycleI

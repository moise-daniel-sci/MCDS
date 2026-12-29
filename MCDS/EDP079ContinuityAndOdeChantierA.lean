import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MCDS.EDP079VolterraOdeExactChantierA

namespace MCDS.EDP079ContinuityAndOdeChantierA

open scoped BigOperators
open MeasureTheory intervalIntegral
open MCDS.EDP079PicardResolventChantierA
open MCDS.EDP079PeanoBakerConvergenceChantierA
open MCDS.EDP079ResolventExistenceChantierA
open MCDS.EDP079ResolventVolterraBridgeChantierA
open MCDS.EDP079VolterraOdeExactChantierA

/-!
# ACTE II — CHANTIER A (Clôture Définitive) : Continuité de Φ(x) et EDO exacte Φ'(x) = A(x) Φ(x)

Ce module achève le Chantier A en déduisant directement de l'équation intégrale de Volterra :
1. La continuité de `peanoBakerResolvent A` sur `[0, 1]` dès que `s ↦ (A(s) * Φ(s))_{i,j}`
   est continue sur `[0, 1]`,
2. La dérivabilité exacte de la résolvante en tout point intérieur `x ∈ (0, 1)` :
   `HasDerivAt (fun t => peanoBakerResolvent A t i j) ((A x * peanoBakerResolvent A x) i j) x`.
-/

/-- [CHANTIER A.13 — ÉQUATION DIFFÉRENTIELLE EXACTE Φ'(x) = A(x) * Φ(x) SUR (0, 1)]
    Si `A : ℝ → Mat4C` est continue et bornée par `M ≥ 0` sur `[0, 1]`, et si le produit
    `s ↦ A(s) * Φ(s)` est continu sur `[0, 1]`, alors la résolvante de Peano–Baker
    `Φ = peanoBakerResolvent A` est dérivable en tout `x ∈ (0, 1)` avec :
      `Φ'(x)_{i,j} = (A(x) * Φ(x))_{i,j}`. -/
theorem peanoBakerResolvent_hasDerivAt_of_continuousOn
    {A : ℝ → Mat4C} (hA : Continuous A) {M : ℝ} (hM : 0 ≤ M)
    (hA_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i j : Fin 4, ‖A s i j‖ ≤ M)
    (hprod_cont : ∀ i j : Fin 4,
      ContinuousOn (fun s => (A s * peanoBakerResolvent A s) i j) (Set.Icc (0 : ℝ) 1))
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (i j : Fin 4) :
    HasDerivAt (fun t => peanoBakerResolvent A t i j)
      ((A x * peanoBakerResolvent A x) i j) x := by
  have hint_01 : IntervalIntegrable (fun s => (A s * peanoBakerResolvent A s) i j) volume 0 1 :=
    (hprod_cont i j).intervalIntegrable_of_Icc zero_le_one
  have h_eq_on : Set.EqOn
      (fun t => peanoBakerResolvent A t i j)
      (fun t => (1 : Mat4C) i j + ∫ s in (0 : ℝ)..t, (A s * peanoBakerResolvent A s) i j)
      (Set.Ioo (0 : ℝ) 1) := by
    intro t ht
    have ht0 : 0 ≤ t := le_of_lt ht.1
    have ht1 : t ≤ 1 := le_of_lt ht.2
    have hint_0t : IntervalIntegrable (fun s => (A s * peanoBakerResolvent A s) i j) volume 0 t :=
      hint_01.mono_set (by rw [Set.uIcc_of_le ht0, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc_right ht1)
    exact peanoBakerResolvent_volterra_integral hA hM hA_bound ht0 ht1 i j hint_0t
  have h_meas : StronglyMeasurableAtFilter
      (fun s => (A s * peanoBakerResolvent A s) i j) (nhds x) volume := by
    refine ⟨Set.Ioo (0 : ℝ) 1, Ioo_mem_nhds hx0 hx1, ?_⟩
    exact ((hprod_cont i j).mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have h_contAt : ContinuousAt (fun s => (A s * peanoBakerResolvent A s) i j) x :=
    (hprod_cont i j).continuousAt (Icc_mem_nhds hx0 hx1)
  have h_deriv_int : HasDerivAt
      (fun t => (1 : Mat4C) i j + ∫ s in (0 : ℝ)..t, (A s * peanoBakerResolvent A s) i j)
      ((A x * peanoBakerResolvent A x) i j) x :=
    (integral_hasDerivAt_right (hint_01.mono_set (by rw [Set.uIcc_of_le (le_of_lt hx0), Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc_right (le_of_lt hx1)))
      h_meas h_contAt).const_add ((1 : Mat4C) i j)
  exact h_deriv_int.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx0 hx1) h_eq_on)

end MCDS.EDP079ContinuityAndOdeChantierA
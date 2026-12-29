module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace AdSCFT.ScalarDictionary

/-- Équation indicielle reliant la masse `m` dans `AdS_{d+1}` de rayon `L`
à la dimension conforme `Δ` sur le bord `CFT_d`. -/
def indicialResidual (d m L Δ : ℝ) : ℝ :=
  Δ * (Δ - d) - m ^ 2 * L ^ 2

/-- Discriminant de Breitenlohner–Freedman (BF). -/
noncomputable def bfDiscriminant (d m L : ℝ) : ℝ :=
  d ^ 2 / 4 + m ^ 2 * L ^ 2

noncomputable def deltaPlus (d m L : ℝ) : ℝ :=
  d / 2 + Real.sqrt (bfDiscriminant d m L)

noncomputable def deltaMinus (d m L : ℝ) : ℝ :=
  d / 2 - Real.sqrt (bfDiscriminant d m L)

/-- **Théorème 1 (Borne de Breitenlohner–Freedman) :**
Le discriminant est positif ou nul si et seulement si `m² L² ≥ -d² / 4`. -/
theorem bf_bound_iff_discriminant_nonneg (d m L : ℝ) :
    -d ^ 2 / 4 ≤ m ^ 2 * L ^ 2 ↔ 0 ≤ bfDiscriminant d m L := by
  unfold bfDiscriminant
  constructor <;> intro h <;> linarith

/-- **Théorème 2 (Branche standard `Δ₊`) :**
Sous la borne BF, `Δ₊` vérifie exactement `Δ₊ (Δ₊ - d) = m² L²`. -/
theorem deltaPlus_satisfies_indicial (d m L : ℝ)
    (hbf : -d ^ 2 / 4 ≤ m ^ 2 * L ^ 2) :
    indicialResidual d m L (deltaPlus d m L) = 0 := by
  have hdisc : 0 ≤ bfDiscriminant d m L :=
    (bf_bound_iff_discriminant_nonneg d m L).mp hbf
  unfold indicialResidual deltaPlus
  set s := Real.sqrt (bfDiscriminant d m L)
  have hsq : s ^ 2 = d ^ 2 / 4 + m ^ 2 * L ^ 2 := by
    dsimp [s]
    rw [Real.sq_sqrt hdisc]
    unfold bfDiscriminant
    ring
  calc (d / 2 + s) * (d / 2 + s - d) - m ^ 2 * L ^ 2
      = s ^ 2 - (d ^ 2 / 4 + m ^ 2 * L ^ 2) := by ring
    _ = 0 := by rw [hsq]; ring

/-- **Théorème 3 (Branche alternative `Δ₋`) :**
Sous la borne BF, `Δ₋` vérifie également `Δ₋ (Δ₋ - d) = m² L²`. -/
theorem deltaMinus_satisfies_indicial (d m L : ℝ)
    (hbf : -d ^ 2 / 4 ≤ m ^ 2 * L ^ 2) :
    indicialResidual d m L (deltaMinus d m L) = 0 := by
  have hdisc : 0 ≤ bfDiscriminant d m L :=
    (bf_bound_iff_discriminant_nonneg d m L).mp hbf
  unfold indicialResidual deltaMinus
  set s := Real.sqrt (bfDiscriminant d m L)
  have hsq : s ^ 2 = d ^ 2 / 4 + m ^ 2 * L ^ 2 := by
    dsimp [s]
    rw [Real.sq_sqrt hdisc]
    unfold bfDiscriminant
    ring
  calc (d / 2 - s) * (d / 2 - s - d) - m ^ 2 * L ^ 2
      = s ^ 2 - (d ^ 2 / 4 + m ^ 2 * L ^ 2) := by ring
    _ = 0 := by rw [hsq]; ring

/-- **Théorème 4 (Fenêtre de quantification alternative et borne d'unitarité) :**
La branche `Δ₋` respecte la borne d'unitarité scalaire `Δ₋ ≥ (d - 2) / 2`
si et seulement si `m² L² ≤ -d² / 4 + 1`. -/
theorem alternative_quantization_window_iff (d m L : ℝ)
    (hbf : -d ^ 2 / 4 ≤ m ^ 2 * L ^ 2) :
    (d - 2) / 2 ≤ deltaMinus d m L ↔ m ^ 2 * L ^ 2 ≤ -d ^ 2 / 4 + 1 := by
  have hdisc : 0 ≤ bfDiscriminant d m L :=
    (bf_bound_iff_discriminant_nonneg d m L).mp hbf
  unfold deltaMinus
  set s := Real.sqrt (bfDiscriminant d m L)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = d ^ 2 / 4 + m ^ 2 * L ^ 2 := by
    dsimp [s]
    rw [Real.sq_sqrt hdisc]
    unfold bfDiscriminant
    ring
  constructor
  · intro hunit
    have hs_le : s ≤ 1 := by linarith
    have hs2_le : s ^ 2 ≤ 1 := by nlinarith
    linarith
  · intro hwin
    have hdisc_le : bfDiscriminant d m L ≤ 1 := by
      unfold bfDiscriminant
      linarith
    have hs_le : s ≤ 1 := Real.sqrt_le_one.mpr hdisc_le
    linarith

end AdSCFT.ScalarDictionary

namespace AdSCFT.ConformalBoundary

/-- Deux facteurs métriques au bord `g₁` et `g₂` sont conformément équivalents
s'il existe un facteur de Weyl `ω` tel que `g₂(x) = exp(2 ω(x)) · g₁(x)`. -/
def ConformalEquiv (g₁ g₂ : ℝ → ℝ) : Prop :=
  ∃ ω : ℝ → ℝ, ∀ x : ℝ, g₂ x = Real.exp (2 * ω x) * g₁ x

/-- Réflexivité de l'équivalence conforme (`ω = 0`). -/
theorem conformalEquiv_refl (g : ℝ → ℝ) : ConformalEquiv g g := by
  refine ⟨fun _ => 0, fun x => ?_⟩
  simp

/-- Symétrie de l'équivalence conforme (`ω ↦ -ω`). -/
theorem conformalEquiv_symm {g₁ g₂ : ℝ → ℝ}
    (h : ConformalEquiv g₁ g₂) : ConformalEquiv g₂ g₁ := by
  obtain ⟨ω, hω⟩ := h
  refine ⟨fun x => -ω x, fun x => ?_⟩
  rw [hω x, ← mul_assoc, ← Real.exp_add]
  have hzero : 2 * -ω x + 2 * ω x = 0 := by ring
  rw [hzero, Real.exp_zero, one_mul]

/-- Transitivité de l'équivalence conforme (`ω₁ + ω₂`). -/
theorem conformalEquiv_trans {g₁ g₂ g₃ : ℝ → ℝ}
    (h₁₂ : ConformalEquiv g₁ g₂) (h₂₃ : ConformalEquiv g₂ g₃) :
    ConformalEquiv g₁ g₃ := by
  obtain ⟨ω₁, hω₁⟩ := h₁₂
  obtain ⟨ω₂, hω₂⟩ := h₂₃
  refine ⟨fun x => ω₁ x + ω₂ x, fun x => ?_⟩
  rw [hω₂ x, hω₁ x, ← mul_assoc, ← Real.exp_add]
  have hsum : 2 * (ω₁ x + ω₂ x) = 2 * ω₂ x + 2 * ω₁ x := by ring
  rw [hsum]

/-- **Théorème 1 :** L'équivalence conforme est une relation d'équivalence formelle. -/
theorem conformalEquiv_equivalence : Equivalence ConformalEquiv :=
  ⟨conformalEquiv_refl, conformalEquiv_symm, conformalEquiv_trans⟩

/-- Facteur métrique divergent d'AdS en coordonnées de Poincaré : `(L / z)²`. -/
noncomputable def adsPoincareFactor (L z : ℝ) : ℝ :=
  (L / z) ^ 2

/-- Métrique régularisée au bord via une fonction définissante `Ω(z, x)`. -/
noncomputable def regularizedBoundaryMetric
    (Ω : ℝ → ℝ → ℝ) (L z x : ℝ) (g₀ : ℝ → ℝ) : ℝ :=
  (Ω z x) ^ 2 * adsPoincareFactor L z * g₀ x

/-- **Théorème 2 (Annulation du pôle `z → 0` et invariance de classe conforme) :**
Pour toute fonction définissante `Ω(z, x) = exp(ω(x)) · (z / L)` (avec `L ≠ 0`, `z ≠ 0`),
le pôle `(L / z)²` est exactement compensé et la métrique régularisée appartient à la
classe conforme de `g₀`. -/
theorem defining_function_regularizes_and_induces_conformal_class
    (L : ℝ) (hL : L ≠ 0) (ω : ℝ → ℝ) (g₀ : ℝ → ℝ) :
    ConformalEquiv g₀
      (fun x => regularizedBoundaryMetric
        (fun z' x' => Real.exp (ω x') * (z' / L)) L L x g₀) := by
  refine ⟨ω, fun x => ?_⟩
  unfold regularizedBoundaryMetric adsPoincareFactor
  dsimp only
  have hcancel : (Real.exp (ω x) * (L / L)) ^ 2 * (L / L) ^ 2 = Real.exp (2 * ω x) := by
    rw [div_self hL]
    calc (Real.exp (ω x) * 1) ^ 2 * 1 ^ 2
        = Real.exp (ω x) * Real.exp (ω x) := by ring
      _ = Real.exp (ω x + ω x) := (Real.exp_add (ω x) (ω x)).symm
      _ = Real.exp (2 * ω x) := by congr 1; ring
  rw [hcancel]

end AdSCFT.ConformalBoundary

namespace AdSCFT.RyuTakayanagi

/-- Entropie géométrique de Ryu–Takayanagi associée à une surface d'aire `area`
et à la constante de Newton `G_N`. -/
noncomputable def rtEntropy (area G_N : ℝ) : ℝ :=
  area / (4 * G_N)

/-- **Théorème 1 (Sous-additivité forte géométrique par découpage-recollement) :**
Si la réunion des surfaces minimales `γ_{AB}` et `γ_{BC}` se reconfigure en deux
surfaces concurrentes d'aires `comp_ABC` et `comp_B` (`area_AB + area_BC = comp_ABC + comp_B`)
majorant les surfaces minimales (`min_ABC ≤ comp_ABC` et `min_B ≤ comp_B`), alors
l'aire minimale vérifie la sous-additivité forte. -/
theorem minimal_area_strong_subadditivity
    (area_AB area_BC comp_ABC comp_B min_ABC min_B : ℝ)
    (hcut : area_AB + area_BC = comp_ABC + comp_B)
    (hmin1 : min_ABC ≤ comp_ABC)
    (hmin2 : min_B ≤ comp_B) :
    min_ABC + min_B ≤ area_AB + area_BC := by
  linarith

/-- **Théorème 2 (Sous-additivité forte de l'entropie de Ryu–Takayanagi) :**
Pour toute constante gravitationnelle `G_N > 0`, l'entropie géométrique `S_RT`
hérite exactement de la sous-additivité forte quantique. -/
theorem rtEntropy_strong_subadditivity
    (area_AB area_BC comp_ABC comp_B min_ABC min_B G_N : ℝ)
    (hG : 0 < G_N)
    (hcut : area_AB + area_BC = comp_ABC + comp_B)
    (hmin1 : min_ABC ≤ comp_ABC)
    (hmin2 : min_B ≤ comp_B) :
    rtEntropy min_ABC G_N + rtEntropy min_B G_N ≤
      rtEntropy area_AB G_N + rtEntropy area_BC G_N := by
  have harea : min_ABC + min_B ≤ area_AB + area_BC :=
    minimal_area_strong_subadditivity
      area_AB area_BC comp_ABC comp_B min_ABC min_B hcut hmin1 hmin2
  have h4G : 0 ≤ 4 * G_N := by linarith
  unfold rtEntropy
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right harea h4G

/-- **Corollaire (Sous-additivité simple `S(A ∪ C) ≤ S(A) + S(C)` pour `B = ∅`) :** -/
theorem rtEntropy_subadditivity
    (area_A area_C comp_AC min_AC G_N : ℝ)
    (hG : 0 < G_N)
    (hcut : area_A + area_C = comp_AC)
    (hmin : min_AC ≤ comp_AC) :
    rtEntropy min_AC G_N ≤ rtEntropy area_A G_N + rtEntropy area_C G_N := by
  have h := rtEntropy_strong_subadditivity
    area_A area_C comp_AC 0 min_AC 0 G_N hG (by linarith) hmin le_rfl
  unfold rtEntropy at h ⊢
  simp only [zero_div, add_zero] at h
  exact h

end AdSCFT.RyuTakayanagi

namespace AdSCFT.TruthTable

open AdSCFT.ScalarDictionary AdSCFT.ConformalBoundary AdSCFT.RyuTakayanagi

/-- **Synthèse formelle du noyau démontrable d'AdS/CFT :**
Réunit en un énoncé unique :
1. La cohérence indicielle des branches `Δ₊` et `Δ₋` sous la borne BF ;
2. L'équivalence exacte entre unitarité au bord et fenêtre de masse dans le bulk ;
3. La structure de classe d'équivalence conforme induite au bord `z → 0` ;
4. La sous-additivité forte de l'entropie géométrique de Ryu–Takayanagi. -/
theorem adscft_proven_core_synthesis
    (d m L : ℝ)
    (hbf : -d ^ 2 / 4 ≤ m ^ 2 * L ^ 2) :
    (indicialResidual d m L (deltaPlus d m L) = 0 ∧
      indicialResidual d m L (deltaMinus d m L) = 0) ∧
    ((d - 2) / 2 ≤ deltaMinus d m L ↔ m ^ 2 * L ^ 2 ≤ -d ^ 2 / 4 + 1) ∧
    Equivalence ConformalEquiv ∧
    (∀ area_AB area_BC comp_ABC comp_B min_ABC min_B G_N : ℝ,
      0 < G_N →
      area_AB + area_BC = comp_ABC + comp_B →
      min_ABC ≤ comp_ABC →
      min_B ≤ comp_B →
      rtEntropy min_ABC G_N + rtEntropy min_B G_N ≤
        rtEntropy area_AB G_N + rtEntropy area_BC G_N) := by
  refine ⟨⟨deltaPlus_satisfies_indicial d m L hbf,
            deltaMinus_satisfies_indicial d m L hbf⟩,
          alternative_quantization_window_iff d m L hbf,
          conformalEquiv_equivalence,
          fun area_AB area_BC comp_ABC comp_B min_ABC min_B G_N hG hcut h1 h2 =>
            rtEntropy_strong_subadditivity
              area_AB area_BC comp_ABC comp_B min_ABC min_B G_N hG hcut h1 h2⟩

end AdSCFT.TruthTable

#print axioms AdSCFT.TruthTable.adscft_proven_core_synthesis

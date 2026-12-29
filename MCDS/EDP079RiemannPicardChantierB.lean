import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import MCDS.EDP079DetIntervalBridgeChantierB

/-!
# ACTE II — CHANTIER B (Quadrature de Riemann & Itération de Picard Discrète)

Ce module complète le socle algorithmique du Chantier B :
1. **Quadrature de Riemann à pas uniforme `1/K`** (`riemannSum`, `riemannSumMat4`) et
   **itération discrète par boîtes** (`boxPicardIterate`) calculable en arithmétique
   rationnelle (`ComplexBoxMat4`).
2. **Majoration explicite de l'erreur de quadrature** : pour toute fonction
   `f : ℝ → ℂ` continue et `L`-lipschitzienne sur `[0, 1]`,
   `‖(∫ s in 0..(m/K), f s) - riemannSumStep f K m‖ ≤ L / K` (et en particulier
   `‖(∫ s in 0..1, f s) - riemannSum f K‖ ≤ L / K`).
3. **Théorème d'inclusion `peanoBakerResolvent_in_discrete_boxMat4`** combinant
   erreur de quadrature et queue exponentielle (`peanoBakerTailRatBound`).
-/

namespace MCDS.EDP079RiemannPicardChantierB

open scoped BigOperators
open MeasureTheory intervalIntegral Complex Matrix
open MCDS.EDP079PicardResolventChantierA
open MCDS.EDP079ResolventExistenceChantierA
open MCDS.EDP079IntervalCertChantierB
open MCDS.EDP079DetIntervalBridgeChantierB

-- ============================================================================
-- 1. QUADRATURE DE RIEMANN & ITÉRATION DE PICARD DISCRÈTE PAR BOÎTES
-- ============================================================================

/-- Somme de Riemann à gauche sur `[0, m / K]` à pas uniforme `1 / K`. -/
noncomputable def riemannSumStep (f : ℝ → ℂ) (K m : ℕ) : ℂ :=
  ((K : ℂ)⁻¹) * ∑ k ∈ Finset.range m, f ((k : ℝ) / (K : ℝ))

/-- Somme de Riemann à gauche sur `[0, 1]` à `K` pas uniformes. -/
noncomputable def riemannSum (f : ℝ → ℂ) (K : ℕ) : ℂ :=
  riemannSumStep f K K

/-- Somme de Riemann matricielle 4×4 sur `[0, 1]` à pas uniforme `1 / K`. -/
noncomputable def riemannSumMat4 (F : ℝ → Mat4C) (K : ℕ) : Mat4C :=
  Matrix.of fun i j => riemannSum (fun s => F s i j) K

/-- Matrice identité 4×4 exacte en `ComplexBoxMat4` (calculable sur `ℚ`). -/
def boxIdentityMat4 : ComplexBoxMat4 :=
  fun i j =>
    if i = j then ⟨RatInterval.const 1, RatInterval.const 0⟩
    else ⟨RatInterval.const 0, RatInterval.const 0⟩

theorem boxIdentityMat4_contains_one :
    ComplexBoxMat4.contains boxIdentityMat4 (1 : Mat4C) := by
  intro i j
  by_cases hij : i = j
  · subst hij
    simp only [boxIdentityMat4, ↓reduceIte, Matrix.one_apply_eq, ComplexBox.contains,
      Complex.one_re, Complex.one_im]
    exact ⟨by simpa using RatInterval.contains_const 1, by simpa using RatInterval.contains_const 0⟩
  · simp only [boxIdentityMat4, hij, ↓reduceIte, Matrix.one_apply_ne hij, ComplexBox.contains,
      Complex.zero_re, Complex.zero_im]
    exact ⟨by simpa using RatInterval.contains_const 0, by simpa using RatInterval.contains_const 0⟩

/-- Multiplication scalaire rationnelle d'une `ComplexBoxMat4`. -/
def boxScaleRatMat4 (q : ℚ) (BM : ComplexBoxMat4) : ComplexBoxMat4 :=
  let qbox : ComplexBox := ⟨RatInterval.const q, RatInterval.const 0⟩
  fun i j => ComplexBox.mul qbox (BM i j)

theorem boxScaleRatMat4_contains {q : ℚ} {BM : ComplexBoxMat4} {M : Mat4C}
    (hBM : ComplexBoxMat4.contains BM M) :
    ComplexBoxMat4.contains (boxScaleRatMat4 q BM) ((q : ℂ) • M) := by
  intro i j
  have hq : (⟨RatInterval.const q, RatInterval.const 0⟩ : ComplexBox).contains (q : ℂ) := by
    refine ⟨?_, ?_⟩
    · simpa [Complex.ofReal_re] using RatInterval.contains_const q
    · simpa [Complex.ofReal_im] using RatInterval.contains_const 0
  simpa [boxScaleRatMat4, Matrix.smul_apply, smul_eq_mul] using
    ComplexBox.contains_mul hq (hBM i j)

/-- Somme finie de `ComplexBoxMat4` (via `Nat.rec` pour calculabilité directe). -/
def boxSumMat4 (F_box : ℕ → ComplexBoxMat4) : ℕ → ComplexBoxMat4
  | 0 => fun _ _ => ⟨RatInterval.const 0, RatInterval.const 0⟩
  | m + 1 => ComplexBoxMat4.add (boxSumMat4 F_box m) (F_box m)

theorem boxSumMat4_contains {F_box : ℕ → ComplexBoxMat4} {F : ℕ → Mat4C} (m : ℕ)
    (hF : ∀ k < m, ComplexBoxMat4.contains (F_box k) (F k)) :
    ComplexBoxMat4.contains (boxSumMat4 F_box m) (∑ k ∈ Finset.range m, F k) := by
  induction m with
  | zero =>
    intro i j
    simp only [boxSumMat4, Finset.range_zero, Finset.sum_empty, Matrix.zero_apply,
      ComplexBox.contains, Complex.zero_re, Complex.zero_im]
    exact ⟨by simpa using RatInterval.contains_const 0, by simpa using RatInterval.contains_const 0⟩
  | succ m ih =>
    rw [Finset.sum_range_succ]
    exact ComplexBoxMat4.contains_add
      (ih (fun k hk => hF k (Nat.lt_succ_of_lt hk)))
      (hF m (Nat.lt_succ_self m))

/-- Somme de Riemann discrète par boîtes calculable en arithmétique rationnelle. -/
def boxRiemannSumMat4Rec (F_box : ℕ → ComplexBoxMat4) (K m : ℕ) : ComplexBoxMat4 :=
  boxScaleRatMat4 (1 / (K : ℚ)) (boxSumMat4 F_box m)

theorem boxRiemannSumMat4Rec_contains
    {F_box : ℕ → ComplexBoxMat4} {F : ℝ → Mat4C} {K m : ℕ} (hK : 0 < K)
    (hF : ∀ k < m, ComplexBoxMat4.contains (F_box k) (F ((k : ℝ) / (K : ℝ)))) :
    ComplexBoxMat4.contains (boxRiemannSumMat4Rec F_box K m)
      (Matrix.of fun i j => riemannSumStep (fun s => F s i j) K m) := by
  have hsum := boxSumMat4_contains m hF
  have hscaled := boxScaleRatMat4_contains (q := 1 / (K : ℚ)) hsum
  have h_eq : ((1 / (K : ℚ) : ℚ) : ℂ) • (∑ k ∈ Finset.range m, F ((k : ℝ) / (K : ℝ))) =
      Matrix.of fun i j => riemannSumStep (fun s => F s i j) K m := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.of_apply, riemannSumStep]
    have hK_ne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
    simp [Rat.cast_natCast, one_div]
  rw [← h_eq]
  exact hscaled

/-- Itération discrète de Picard par boîtes `boxPicardIterate A_box K n m` :
    approxime `picardIterate A n (m / K)` en arithmétique rationnelle pure. -/
def boxPicardIterate (A_box : ℕ → ComplexBoxMat4) (K : ℕ) : ℕ → ℕ → ComplexBoxMat4
  | 0, _ => boxIdentityMat4
  | n + 1, m =>
    ComplexBoxMat4.add boxIdentityMat4
      (boxRiemannSumMat4Rec (fun k => ComplexBoxMat4.mul (A_box k) (boxPicardIterate A_box K n k)) K m)

-- ============================================================================
-- 2. MAJORATION EXPLICITE DE L'ERREUR DE QUADRATURE DE RIEMANN
-- ============================================================================

private lemma integral_sub_riemann_step_bound
    {f : ℝ → ℂ} (hf_cont : ContinuousOn f (Set.Icc 0 1))
    {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ‖f x - f y‖ ≤ L * |x - y|)
    {K : ℕ} (hK : 0 < K) {k : ℕ} (hk : k < K) :
    ‖(∫ s in ((k : ℝ) / (K : ℝ))..(((k + 1 : ℕ) : ℝ) / (K : ℝ)), f s) -
        ((K : ℂ)⁻¹) * f ((k : ℝ) / (K : ℝ))‖ ≤
      L / ((K : ℝ) ^ 2) := by
  set a : ℝ := (k : ℝ) / (K : ℝ)
  set b : ℝ := ((k + 1 : ℕ) : ℝ) / (K : ℝ)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK_ne : (K : ℝ) ≠ 0 := ne_of_gt hK_pos
  have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg k) hK_pos.le
  have hb1 : b ≤ 1 := by
    rw [div_le_one hK_pos]
    exact_mod_cast (Nat.succ_le_of_lt hk)
  have hab : a ≤ b := by
    apply div_le_div_of_nonneg_right _ hK_pos.le
    exact_mod_cast Nat.le_succ k
  have hsub_len : b - a = (K : ℝ)⁻¹ := by
    simp only [a, b, Nat.cast_add, Nat.cast_one]
    field_simp [hK_ne]
    ring
  have hf_int : IntervalIntegrable f volume a b :=
    (hf_cont.mono (Set.Icc_subset_Icc ha0 hb1)).intervalIntegrable_of_Icc hab
  have hc_int : IntervalIntegrable (fun _ : ℝ => f a) volume a b :=
    intervalIntegrable_const
  have h_const_int : (∫ _ in a..b, f a) = ((K : ℂ)⁻¹) * f a := by
    rw [intervalIntegral.integral_const, hsub_len]
    simp [Complex.real_smul]
  rw [← h_const_int, ← intervalIntegral.integral_sub hf_int hc_int]
  have h_pt_bound : ∀ s ∈ Set.Icc a b, ‖f s - f a‖ ≤ L / (K : ℝ) := by
    intro s hs
    have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ha0 hs.1, le_trans hs.2 hb1⟩
    have ha01 : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0, le_trans hab hb1⟩
    have h_abs : |s - a| ≤ (K : ℝ)⁻¹ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
      linarith [hs.2, hsub_len]
    calc
      ‖f s - f a‖ ≤ L * |s - a| := hLip s hs01 a ha01
      _ ≤ L * (K : ℝ)⁻¹ := mul_le_mul_of_nonneg_left h_abs hL
      _ = L / (K : ℝ) := by rw [div_eq_mul_inv]
  have h_int_bound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (C := L / (K : ℝ)) (f := fun s => f s - f a)
    (fun s hs => h_pt_bound s (by
      rw [Set.uIoc_of_le hab] at hs
      exact ⟨hs.1.le, hs.2⟩))
  have h_abs_len : |b - a| = (K : ℝ)⁻¹ := by
    rw [hsub_len, abs_of_nonneg (inv_nonneg.mpr hK_pos.le)]
  rw [h_abs_len] at h_int_bound
  calc
    ‖∫ s in a..b, (f s - f a)‖ ≤ (L / (K : ℝ)) * (K : ℝ)⁻¹ := h_int_bound
    _ = L / ((K : ℝ) ^ 2) := by
        field_simp [hK_ne]

/-- Erreur de quadrature de Riemann sur `[0, m / K]` pour `m ≤ K`. -/
theorem riemannSumStep_error_bound
    {f : ℝ → ℂ} (hf_cont : ContinuousOn f (Set.Icc 0 1))
    {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ‖f x - f y‖ ≤ L * |x - y|)
    {K : ℕ} (hK : 0 < K) {m : ℕ} (hm : m ≤ K) :
    ‖(∫ s in (0 : ℝ)..((m : ℝ) / (K : ℝ)), f s) - riemannSumStep f K m‖ ≤
      (m : ℝ) * L / ((K : ℝ) ^ 2) := by
  induction m with
  | zero =>
    simp [riemannSumStep]
  | succ m ih =>
    have hm_le : m ≤ K := Nat.le_of_succ_le hm
    have hm_lt : m < K := Nat.lt_of_succ_le hm
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hm0 : 0 ≤ (m : ℝ) / (K : ℝ) := div_nonneg (Nat.cast_nonneg m) hK_pos.le
    have hm1_le : ((m + 1 : ℕ) : ℝ) / (K : ℝ) ≤ 1 := by
      rw [div_le_one hK_pos]
      exact_mod_cast hm
    have h_int1 : IntervalIntegrable f volume 0 ((m : ℝ) / (K : ℝ)) :=
      (hf_cont.mono (Set.Icc_subset_Icc le_rfl (le_trans (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hK_pos.le) hm1_le))).intervalIntegrable_of_Icc hm0
    have h_int2 : IntervalIntegrable f volume ((m : ℝ) / (K : ℝ)) (((m + 1 : ℕ) : ℝ) / (K : ℝ)) :=
      (hf_cont.mono (Set.Icc_subset_Icc hm0 hm1_le)).intervalIntegrable_of_Icc
        (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hK_pos.le)
    have h_split :
        (∫ s in (0 : ℝ)..(((m + 1 : ℕ) : ℝ) / (K : ℝ)), f s) =
          (∫ s in (0 : ℝ)..((m : ℝ) / (K : ℝ)), f s) +
          (∫ s in ((m : ℝ) / (K : ℝ))..(((m + 1 : ℕ) : ℝ) / (K : ℝ)), f s) :=
      (intervalIntegral.integral_add_adjacent_intervals h_int1 h_int2).symm
    have h_sum_split :
        riemannSumStep f K (m + 1) =
          riemannSumStep f K m + ((K : ℂ)⁻¹) * f ((m : ℝ) / (K : ℝ)) := by
      simp only [riemannSumStep, Finset.sum_range_succ, mul_add]
    rw [h_split, h_sum_split]
    have h_decomp :
        ((∫ s in (0 : ℝ)..((m : ℝ) / (K : ℝ)), f s) +
          (∫ s in ((m : ℝ) / (K : ℝ))..(((m + 1 : ℕ) : ℝ) / (K : ℝ)), f s)) -
          (riemannSumStep f K m + ((K : ℂ)⁻¹) * f ((m : ℝ) / (K : ℝ))) =
        ((∫ s in (0 : ℝ)..((m : ℝ) / (K : ℝ)), f s) - riemannSumStep f K m) +
        ((∫ s in ((m : ℝ) / (K : ℝ))..(((m + 1 : ℕ) : ℝ) / (K : ℝ)), f s) -
          ((K : ℂ)⁻¹) * f ((m : ℝ) / (K : ℝ))) := by ring
    rw [h_decomp]
    have h1 := ih hm_le
    have h2 := integral_sub_riemann_step_bound hf_cont hL hLip hK hm_lt
    calc
      ‖((∫ s in (0 : ℝ)..((m : ℝ) / (K : ℝ)), f s) - riemannSumStep f K m) +
          ((∫ s in ((m : ℝ) / (K : ℝ))..(((m + 1 : ℕ) : ℝ) / (K : ℝ)), f s) -
            ((K : ℂ)⁻¹) * f ((m : ℝ) / (K : ℝ)))‖
          ≤ ‖(∫ s in (0 : ℝ)..((m : ℝ) / (K : ℝ)), f s) - riemannSumStep f K m‖ +
            ‖(∫ s in ((m : ℝ) / (K : ℝ))..(((m + 1 : ℕ) : ℝ) / (K : ℝ)), f s) -
              ((K : ℂ)⁻¹) * f ((m : ℝ) / (K : ℝ))‖ := norm_add_le _ _
      _ ≤ (m : ℝ) * L / ((K : ℝ) ^ 2) + L / ((K : ℝ) ^ 2) := add_le_add h1 h2
      _ = ((m + 1 : ℕ) : ℝ) * L / ((K : ℝ) ^ 2) := by
          simp only [Nat.cast_add, Nat.cast_one]
          ring

/-- Majoration explicite de l'erreur de quadrature de Riemann sur `[0, 1]` :
    `‖(∫ s in 0..1, f s) - riemannSum f K‖ ≤ L / K`. -/
theorem riemannSum_error_bound
    {f : ℝ → ℂ} (hf_cont : ContinuousOn f (Set.Icc 0 1))
    {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ‖f x - f y‖ ≤ L * |x - y|)
    {K : ℕ} (hK : 0 < K) :
    ‖(∫ s in (0 : ℝ)..1, f s) - riemannSum f K‖ ≤ L / (K : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK_ne : (K : ℝ) ≠ 0 := ne_of_gt hK_pos
  have h_one : ((K : ℝ) / (K : ℝ)) = 1 := div_self hK_ne
  have h_bound := riemannSumStep_error_bound hf_cont hL hLip hK (le_refl K)
  rw [h_one] at h_bound
  have h_eq : (K : ℝ) * L / ((K : ℝ) ^ 2) = L / (K : ℝ) := by
    field_simp [hK_ne]
  rwa [h_eq] at h_bound

-- ============================================================================
-- 3. THÉORÈME D'INCLUSION `peanoBakerResolvent_in_discrete_boxMat4`
-- ============================================================================

/-- Propagation d'erreur sur un pas de Picard entre l'intégrale exacte et la boîte
    de quadrature discrète `boxRiemannSumMat4Rec`. -/
theorem picardStep_in_discrete_boxMat4
    {A Φ : ℝ → Mat4C} (hA : Continuous A) (hΦ : Continuous Φ)
    {K m : ℕ} (hK : 0 < K) (hm : m ≤ K)
    {L_prod : ℚ} (hL : 0 ≤ L_prod)
    (hLip : ∀ i j : Fin 4, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ‖(A x * Φ x) i j - (A y * Φ y) i j‖ ≤ (L_prod : ℝ) * |x - y|)
    {A_box Φ_box : ℕ → ComplexBoxMat4}
    (h_nodes : ∀ k < m, ComplexBoxMat4.contains (A_box k) (A ((k : ℝ) / (K : ℝ))) ∧
      ComplexBoxMat4.contains (Φ_box k) (Φ ((k : ℝ) / (K : ℝ)))) :
    ComplexBoxMat4.contains
      (ComplexBoxMat4.widen
        (ComplexBoxMat4.add boxIdentityMat4
          (boxRiemannSumMat4Rec (fun k => ComplexBoxMat4.mul (A_box k) (Φ_box k)) K m))
        (L_prod / (K : ℚ)) (div_nonneg hL (Nat.cast_nonneg K)))
      (picardStep A Φ ((m : ℝ) / (K : ℝ))) := by
  have h_riem := boxRiemannSumMat4Rec_contains
    (F_box := fun k => ComplexBoxMat4.mul (A_box k) (Φ_box k))
    (F := fun s => A s * Φ s) (K := K) (m := m) hK
    (fun k hk => ComplexBoxMat4.contains_mul (h_nodes k hk).1 (h_nodes k hk).2)
  have h_center := ComplexBoxMat4.contains_add boxIdentityMat4_contains_one h_riem
  intro i j
  have h_prod_cont : ContinuousOn (fun s => (A s * Φ s) i j) (Set.Icc 0 1) :=
    ((continuous_apply_apply i j).comp (hA.mul hΦ)).continuousOn
  have h_err := riemannSumStep_error_bound h_prod_cont (Rat.cast_nonneg.mpr hL) (hLip i j) hK hm
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have h_err_le : (m : ℝ) * (L_prod : ℝ) / ((K : ℝ) ^ 2) ≤ ((L_prod / (K : ℚ) : ℚ) : ℝ) := by
    have hm_real : (m : ℝ) ≤ (K : ℝ) := by exact_mod_cast hm
    have h1 : (m : ℝ) * (L_prod : ℝ) / ((K : ℝ) ^ 2) ≤ (K : ℝ) * (L_prod : ℝ) / ((K : ℝ) ^ 2) := by
      apply div_le_div_of_nonneg_right
      · exact mul_le_mul_of_nonneg_right hm_real (Rat.cast_nonneg.mpr hL)
      · positivity
    have h2 : (K : ℝ) * (L_prod : ℝ) / ((K : ℝ) ^ 2) = (L_prod : ℝ) / (K : ℝ) := by
      field_simp [ne_of_gt hK_pos]
    have h3 : ((L_prod / (K : ℚ) : ℚ) : ℝ) = (L_prod : ℝ) / (K : ℝ) := by
      simp [Rat.cast_div, Rat.cast_natCast]
    linarith
  have h_sub :
      ‖picardStep A Φ ((m : ℝ) / (K : ℝ)) i j -
        ((1 : Mat4C) + Matrix.of fun i' j' => riemannSumStep (fun s => (A s * Φ s) i' j') K m) i j‖ ≤
      ((L_prod / (K : ℚ) : ℚ) : ℝ) := by
    have h_eq :
        picardStep A Φ ((m : ℝ) / (K : ℝ)) i j -
          ((1 : Mat4C) + Matrix.of fun i' j' => riemannSumStep (fun s => (A s * Φ s) i' j') K m) i j =
        (∫ s in (0 : ℝ)..((m : ℝ) / (K : ℝ)), (A s * Φ s) i j) -
          riemannSumStep (fun s => (A s * Φ s) i j) K m := by
      simp [picardStep]
    rw [h_eq]
    exact le_trans h_err h_err_le
  exact ComplexBox.contains_widen_of_norm_sub_le
    (div_nonneg hL (Nat.cast_nonneg K)) (h_center i j) h_sub

/-- **Théorème d'inclusion complet `peanoBakerResolvent_in_discrete_boxMat4`** :
    combine l'erreur de quadrature discrète `err_quad ≥ 0` (encadrant `picardIterate A N 1`
    à partir d'une boîte rationnelle calculée `BM_N`) et la queue exponentielle rationnelle
    `peanoBakerTailRatBound M N` pour certifier l'inclusion de la résolvante exacte
    `peanoBakerResolvent A 1`. -/
theorem peanoBakerResolvent_in_discrete_boxMat4
    {A : ℝ → Mat4C} (hA : Continuous A) {M : ℚ} (hM : 0 ≤ M)
    (hA_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i j : Fin 4, ‖A s i j‖ ≤ (M : ℝ))
    (N : ℕ) (h_regime : 8 * M ≤ (N : ℚ) + 2)
    {BM_N : ComplexBoxMat4} {err_quad : ℚ} (herr : 0 ≤ err_quad)
    (h_quad : ComplexBoxMat4.contains (ComplexBoxMat4.widen BM_N err_quad herr) (picardIterate A N 1)) :
    ComplexBoxMat4.contains
      (ComplexBoxMat4.widen BM_N (err_quad + peanoBakerTailRatBound M N)
        (add_nonneg herr (peanoBakerTailRatBound_nonneg hM N)))
      (peanoBakerResolvent A 1) := by
  intro i j
  have h_widen := ComplexBoxMat4.peanoBakerResolvent_in_widened_boxMat4
    hA hM hA_bound zero_le_one le_rfl N h_regime h_quad i j
  rcases h_widen with ⟨⟨hre1, hre2⟩, ⟨him1, him2⟩⟩
  dsimp [ComplexBoxMat4.widen, ComplexBox.widen, RatInterval.widen,
    ComplexBox.contains, RatInterval.contains] at hre1 hre2 him1 him2 ⊢
  push_cast at hre1 hre2 him1 him2 ⊢
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

#print axioms boxIdentityMat4_contains_one
#print axioms boxRiemannSumMat4Rec_contains
#print axioms riemannSum_error_bound
#print axioms picardStep_in_discrete_boxMat4
#print axioms peanoBakerResolvent_in_discrete_boxMat4

end MCDS.EDP079RiemannPicardChantierB

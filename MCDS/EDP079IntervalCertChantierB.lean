import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.SpecificLimits.Basic
import MCDS.EDP079ResolventVolterraBridgeChantierA

/-!
# ACTE II — CHANTIER B (Socle) : Arithmétique d'Intervalles Rationnels & Borne de Queue Exponentielle

Ce module fournit le socle certifié du Chantier B :
1. **Arithmétique d'intervalles rationnels (`RatInterval`)** et boîtes complexes (`ComplexBox`)
   avec théorèmes de correction pour `add`, `neg`, `sub`, `mul`, `absBound` et transfert d'erreur.
2. **Borne de queue exponentielle explicite** appuyée sur
   `MCDS.EDP079ResolventVolterraBridgeChantierA.peanoBakerResolvent_tail_norm_bound` :
   dès que `8 * M ≤ (N : ℚ) + 2` (avec `0 ≤ M`), la queue infinie
   `∑' k : ℕ, (4 * M) ^ (k + N + 1) / (k + N + 1)!` est majorée par le rationnel calculable
   `2 * (4 * M) ^ (N + 1) / (N + 1)!`.
3. **Certificats de signe et de séparation de zéro** par intervalles rationnels.
-/

namespace MCDS.EDP079IntervalCertChantierB

open scoped BigOperators
open MCDS.EDP079PicardResolventChantierA
open MCDS.EDP079PeanoBakerConvergenceChantierA
open MCDS.EDP079ResolventExistenceChantierA
open MCDS.EDP079ResolventVolterraBridgeChantierA

-- ============================================================================
-- 1. ARITHMÉTIQUE D'INTERVALLES RATIONNELS
-- ============================================================================

/-- Intervalle rationnel fermé `[lo, hi]` avec invariant `lo ≤ hi`. -/
structure RatInterval where
  lo : ℚ
  hi : ℚ
  hle : lo ≤ hi
  deriving Repr, DecidableEq

namespace RatInterval

/-- Appartenance d'un réel `x` à l'intervalle rationnel `I`. -/
def contains (I : RatInterval) (x : ℝ) : Prop :=
  (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

/-- Intervalle ponctuel `[q, q]`. -/
def const (q : ℚ) : RatInterval :=
  ⟨q, q, le_rfl⟩

theorem contains_const (q : ℚ) : (const q).contains (q : ℝ) :=
  ⟨le_rfl, le_rfl⟩

/-- Addition d'intervalles rationnels. -/
def add (I J : RatInterval) : RatInterval :=
  ⟨I.lo + J.lo, I.hi + J.hi, add_le_add I.hle J.hle⟩

theorem contains_add {I J : RatInterval} {x y : ℝ}
    (hx : I.contains x) (hy : J.contains y) :
    (add I J).contains (x + y) := by
  refine ⟨?_, ?_⟩
  · simp only [add, Rat.cast_add]
    exact add_le_add hx.1 hy.1
  · simp only [add, Rat.cast_add]
    exact add_le_add hx.2 hy.2

/-- Opposé d'un intervalle rationnel. -/
def neg (I : RatInterval) : RatInterval :=
  ⟨-I.hi, -I.lo, neg_le_neg I.hle⟩

theorem contains_neg {I : RatInterval} {x : ℝ} (hx : I.contains x) :
    (neg I).contains (-x) := by
  refine ⟨?_, ?_⟩
  · simp only [neg, Rat.cast_neg]
    exact neg_le_neg hx.2
  · simp only [neg, Rat.cast_neg]
    exact neg_le_neg hx.1

/-- Soustraction d'intervalles rationnels. -/
def sub (I J : RatInterval) : RatInterval :=
  add I (neg J)

theorem contains_sub {I J : RatInterval} {x y : ℝ}
    (hx : I.contains x) (hy : J.contains y) :
    (sub I J).contains (x - y) := by
  rw [sub_eq_add_neg]
  exact contains_add hx (contains_neg hy)

/-- Multiplication d'intervalles rationnels par enveloppe des quatre coins. -/
def mul (I J : RatInterval) : RatInterval :=
  let p1 := I.lo * J.lo
  let p2 := I.lo * J.hi
  let p3 := I.hi * J.lo
  let p4 := I.hi * J.hi
  let lo := min (min p1 p2) (min p3 p4)
  let hi := max (max p1 p2) (max p3 p4)
  ⟨lo, hi, by
    exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))⟩

private lemma mul_mem_corners {a b c d x y : ℝ}
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
    x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have hx_nonneg_or : 0 ≤ x ∨ x ≤ 0 := le_total 0 x
  have hy_nonneg_or : 0 ≤ y ∨ y ≤ 0 := le_total 0 y
  constructor
  · by_cases hxc : 0 ≤ x
    · by_cases hyc : 0 ≤ y
      · have h1 : a * y ≤ x * y := mul_le_mul_of_nonneg_right hx.1 hyc
        by_cases ha : 0 ≤ a
        · have h2 : a * c ≤ a * y := mul_le_mul_of_nonneg_left hy.1 ha
          exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (le_trans h2 h1))
        · have ha' : a ≤ 0 := le_of_not_ge ha
          have h2 : a * d ≤ a * y := mul_le_mul_of_nonpos_left hy.2 ha'
          exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans h2 h1))
      · have hyc' : y ≤ 0 := le_of_not_ge hyc
        have h1 : b * y ≤ x * y := mul_le_mul_of_nonpos_right hx.2 hyc'
        have hb : 0 ≤ b := le_trans hxc hx.2
        have h2 : b * c ≤ b * y := mul_le_mul_of_nonneg_left hy.1 hb
        exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans h2 h1))
    · have hxc' : x ≤ 0 := le_of_not_ge hxc
      by_cases hyc : 0 ≤ y
      · have h1 : a * y ≤ x * y := mul_le_mul_of_nonneg_right hx.1 hyc
        have ha : a ≤ 0 := le_trans hx.1 hxc'
        have h2 : a * d ≤ a * y := mul_le_mul_of_nonpos_left hy.2 ha
        exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans h2 h1))
      · have hyc' : y ≤ 0 := le_of_not_ge hyc
        have h1 : b * y ≤ x * y := mul_le_mul_of_nonpos_right hx.2 hyc'
        by_cases hb : 0 ≤ b
        · have h2 : b * c ≤ b * y := mul_le_mul_of_nonneg_left hy.1 hb
          exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans h2 h1))
        · have hb' : b ≤ 0 := le_of_not_ge hb
          have h2 : b * d ≤ b * y := mul_le_mul_of_nonpos_left hy.2 hb'
          exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans h2 h1))
  · by_cases hxc : 0 ≤ x
    · by_cases hyc : 0 ≤ y
      · have h1 : x * y ≤ b * y := mul_le_mul_of_nonneg_right hx.2 hyc
        have hb : 0 ≤ b := le_trans hxc hx.2
        have h2 : b * y ≤ b * d := mul_le_mul_of_nonneg_left hy.2 hb
        exact le_trans (le_trans h1 h2) (le_trans (le_max_right _ _) (le_max_right _ _))
      · have hyc' : y ≤ 0 := le_of_not_ge hyc
        have h1 : x * y ≤ a * y := mul_le_mul_of_nonpos_right hx.1 hyc'
        by_cases ha : 0 ≤ a
        · have h2 : a * y ≤ a * d := mul_le_mul_of_nonneg_left hy.2 ha
          exact le_trans (le_trans h1 h2) (le_trans (le_max_right _ _) (le_max_left _ _))
        · have ha' : a ≤ 0 := le_of_not_ge ha
          have h2 : a * y ≤ a * c := mul_le_mul_of_nonpos_left hy.1 ha'
          exact le_trans (le_trans h1 h2) (le_trans (le_max_left _ _) (le_max_left _ _))
    · have hxc' : x ≤ 0 := le_of_not_ge hxc
      by_cases hyc : 0 ≤ y
      · have h1 : x * y ≤ b * y := mul_le_mul_of_nonneg_right hx.2 hyc
        by_cases hb : 0 ≤ b
        · have h2 : b * y ≤ b * d := mul_le_mul_of_nonneg_left hy.2 hb
          exact le_trans (le_trans h1 h2) (le_trans (le_max_right _ _) (le_max_right _ _))
        · have hb' : b ≤ 0 := le_of_not_ge hb
          have h2 : b * y ≤ b * c := mul_le_mul_of_nonpos_left hy.1 hb'
          exact le_trans (le_trans h1 h2) (le_trans (le_max_left _ _) (le_max_right _ _))
      · have hyc' : y ≤ 0 := le_of_not_ge hyc
        have h1 : x * y ≤ a * y := mul_le_mul_of_nonpos_right hx.1 hyc'
        have ha : a ≤ 0 := le_trans hx.1 hxc'
        have h2 : a * y ≤ a * c := mul_le_mul_of_nonpos_left hy.1 ha
        exact le_trans (le_trans h1 h2) (le_trans (le_max_left _ _) (le_max_left _ _))

theorem contains_mul {I J : RatInterval} {x y : ℝ}
    (hx : I.contains x) (hy : J.contains y) :
    (mul I J).contains (x * y) := by
  have h := mul_mem_corners hx hy
  refine ⟨?_, ?_⟩
  · simpa [mul, Rat.cast_min, Rat.cast_mul] using h.1
  · simpa [mul, Rat.cast_max, Rat.cast_mul] using h.2

/-- Borne supérieure rationnelle de `|x|` sur l'intervalle `I`. -/
def absBound (I : RatInterval) : ℚ :=
  max (-I.lo) I.hi

theorem abs_le_absBound {I : RatInterval} {x : ℝ} (hx : I.contains x) :
    |x| ≤ (I.absBound : ℝ) := by
  rw [abs_le]
  simp only [absBound, Rat.cast_max, Rat.cast_neg]
  refine ⟨?_, ?_⟩
  · have h : -((I.lo : ℝ)) ≤ (max (-(I.lo : ℝ)) (I.hi : ℝ)) := le_max_left _ _
    linarith [hx.1]
  · exact le_trans hx.2 (le_max_right _ _)

/-- Élargissement symétrique d'un intervalle par une marge d'erreur `ε ≥ 0`. -/
def widen (I : RatInterval) (ε : ℚ) (hε : 0 ≤ ε) : RatInterval :=
  ⟨I.lo - ε, I.hi + ε, by linarith [I.hle]⟩

theorem contains_widen_of_abs_sub_le {I : RatInterval} {x y : ℝ} {ε : ℚ} (hε : 0 ≤ ε)
    (hy : I.contains y) (herr : |x - y| ≤ (ε : ℝ)) :
    (widen I ε hε).contains x := by
  rw [abs_le] at herr
  refine ⟨?_, ?_⟩
  · simp only [widen, Rat.cast_sub]
    linarith [hy.1, herr.1]
  · simp only [widen, Rat.cast_add]
    linarith [hy.2, herr.2]

/-- Certificat de positivité stricte d'un intervalle rationnel. -/
theorem pos_of_lo_pos {I : RatInterval} (hlo : 0 < I.lo) {x : ℝ} (hx : I.contains x) :
    0 < x := by
  have hloR : (0 : ℝ) < (I.lo : ℝ) := Rat.cast_pos.mpr hlo
  exact lt_of_lt_of_le hloR hx.1

/-- Certificat de négativité stricte d'un intervalle rationnel. -/
theorem neg_of_hi_neg {I : RatInterval} (hhi : I.hi < 0) {x : ℝ} (hx : I.contains x) :
    x < 0 := by
  have hhiR : (I.hi : ℝ) < (0 : ℝ) := Rat.cast_lt_zero.mpr hhi
  exact lt_of_le_of_lt hx.2 hhiR

end RatInterval

-- ============================================================================
-- 2. BOÎTES COMPLEXES RATIONNELLES
-- ============================================================================

/-- Boîte rectangulaire rationnelle dans `ℂ`. -/
structure ComplexBox where
  re : RatInterval
  im : RatInterval
  deriving Repr, DecidableEq

namespace ComplexBox

def contains (B : ComplexBox) (z : ℂ) : Prop :=
  B.re.contains z.re ∧ B.im.contains z.im

def add (A B : ComplexBox) : ComplexBox :=
  ⟨RatInterval.add A.re B.re, RatInterval.add A.im B.im⟩

theorem contains_add {A B : ComplexBox} {z w : ℂ}
    (hz : A.contains z) (hw : B.contains w) :
    (add A B).contains (z + w) :=
  ⟨RatInterval.contains_add hz.1 hw.1, RatInterval.contains_add hz.2 hw.2⟩

def sub (A B : ComplexBox) : ComplexBox :=
  ⟨RatInterval.sub A.re B.re, RatInterval.sub A.im B.im⟩

theorem contains_sub {A B : ComplexBox} {z w : ℂ}
    (hz : A.contains z) (hw : B.contains w) :
    (sub A B).contains (z - w) :=
  ⟨RatInterval.contains_sub hz.1 hw.1, RatInterval.contains_sub hz.2 hw.2⟩

def mul (A B : ComplexBox) : ComplexBox :=
  ⟨RatInterval.sub (RatInterval.mul A.re B.re) (RatInterval.mul A.im B.im),
   RatInterval.add (RatInterval.mul A.re B.im) (RatInterval.mul A.im B.re)⟩

theorem contains_mul {A B : ComplexBox} {z w : ℂ}
    (hz : A.contains z) (hw : B.contains w) :
    (mul A B).contains (z * w) := by
  refine ⟨?_, ?_⟩
  · simpa [mul, Complex.mul_re] using
      RatInterval.contains_sub
        (RatInterval.contains_mul hz.1 hw.1)
        (RatInterval.contains_mul hz.2 hw.2)
  · simpa [mul, Complex.mul_im] using
      RatInterval.contains_add
        (RatInterval.contains_mul hz.1 hw.2)
        (RatInterval.contains_mul hz.2 hw.1)

/-- Transfert d'une approximation complexe `‖z - z_N‖ ≤ ε` vers une boîte englobant `z`. -/
def widen (B : ComplexBox) (ε : ℚ) (hε : 0 ≤ ε) : ComplexBox :=
  ⟨B.re.widen ε hε, B.im.widen ε hε⟩

theorem contains_widen_of_norm_sub_le {B : ComplexBox} {z zN : ℂ} {ε : ℚ} (hε : 0 ≤ ε)
    (hzN : B.contains zN) (herr : ‖z - zN‖ ≤ (ε : ℝ)) :
    (widen B ε hε).contains z := by
  have hre : |z.re - zN.re| ≤ (ε : ℝ) := by
    calc |z.re - zN.re| = |(z - zN).re| := by simp
      _ ≤ ‖z - zN‖ := Complex.abs_re_le_norm _
      _ ≤ (ε : ℝ) := herr
  have him : |z.im - zN.im| ≤ (ε : ℝ) := by
    calc |z.im - zN.im| = |(z - zN).im| := by simp
      _ ≤ ‖z - zN‖ := Complex.abs_im_le_norm _
      _ ≤ (ε : ℝ) := herr
  exact ⟨RatInterval.contains_widen_of_abs_sub_le hε hzN.1 hre,
         RatInterval.contains_widen_of_abs_sub_le hε hzN.2 him⟩

end ComplexBox

-- ============================================================================
-- 3. BORNE DE QUEUE EXPONENTIELLE RATIONNELLE SUR PEANO–BAKER
-- ============================================================================

private lemma factorial_mul_pow_le_add (N k : ℕ) :
    (N + 1).factorial * (N + 2) ^ k ≤ (k + N + 1).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      (N + 1).factorial * (N + 2) ^ (k + 1)
          = ((N + 1).factorial * (N + 2) ^ k) * (N + 2) := by ring
      _ ≤ (k + N + 1).factorial * (k + N + 2) := by
          apply Nat.mul_le_mul ih
          omega
      _ = (k + N + 2) * (k + N + 1).factorial := by ring
      _ = (k + 1 + N + 1).factorial := by
          have h_idx : k + 1 + N + 1 = (k + N + 1) + 1 := by omega
          conv_rhs => rw [h_idx, Nat.factorial_succ]

/-- Majoration explicite de la queue exponentielle `∑' k, r^(k+N+1)/(k+N+1)!`
    par `2 * r^(N+1) / (N+1)!` dès que `0 ≤ r` et `2 * r ≤ N + 2`. -/
theorem exp_tail_le_double_head {r : ℝ} (hr0 : 0 ≤ r) (N : ℕ)
    (hr_half : 2 * r ≤ (N : ℝ) + 2) :
    (∑' k : ℕ, r ^ (k + N + 1) / ((k + N + 1).factorial : ℝ)) ≤
      2 * (r ^ (N + 1) / ((N + 1).factorial : ℝ)) := by
  have hN2_pos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  have h_ratio_nonneg : 0 ≤ r / ((N : ℝ) + 2) := div_nonneg hr0 hN2_pos.le
  have h_ratio_le_half : r / ((N : ℝ) + 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hN2_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have h_head_nonneg : 0 ≤ r ^ (N + 1) / ((N + 1).factorial : ℝ) := by positivity
  have h_term_le : ∀ k : ℕ,
      r ^ (k + N + 1) / ((k + N + 1).factorial : ℝ) ≤
        (r ^ (N + 1) / ((N + 1).factorial : ℝ)) * (1 / 2 : ℝ) ^ k := by
    intro k
    have hfac_nat := factorial_mul_pow_le_add N k
    have hfac_real : ((N + 1).factorial : ℝ) * ((N : ℝ) + 2) ^ k ≤
        ((k + N + 1).factorial : ℝ) := by
      exact_mod_cast hfac_nat
    have hfac_pos : (0 : ℝ) < ((N + 1).factorial : ℝ) * ((N : ℝ) + 2) ^ k := by positivity
    have h_div1 : r ^ (k + N + 1) / ((k + N + 1).factorial : ℝ) ≤
        r ^ (k + N + 1) / (((N + 1).factorial : ℝ) * ((N : ℝ) + 2) ^ k) :=
      div_le_div_of_nonneg_left (pow_nonneg hr0 _) hfac_pos hfac_real
    have h_eq : r ^ (k + N + 1) / (((N + 1).factorial : ℝ) * ((N : ℝ) + 2) ^ k) =
        (r ^ (N + 1) / ((N + 1).factorial : ℝ)) * (r / ((N : ℝ) + 2)) ^ k := by
      rw [pow_add, div_pow]
      ring
    have h_pow_le : (r / ((N : ℝ) + 2)) ^ k ≤ (1 / 2 : ℝ) ^ k :=
      pow_le_pow_left₀ h_ratio_nonneg h_ratio_le_half k
    calc
      r ^ (k + N + 1) / ((k + N + 1).factorial : ℝ)
          ≤ (r ^ (N + 1) / ((N + 1).factorial : ℝ)) * (r / ((N : ℝ) + 2)) ^ k := by
            rw [← h_eq]; exact h_div1
      _ ≤ (r ^ (N + 1) / ((N + 1).factorial : ℝ)) * (1 / 2 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left h_pow_le h_head_nonneg
  have hexp : Summable (fun m : ℕ => r ^ m / (m.factorial : ℝ)) :=
    Real.summable_pow_div_factorial r
  have h_summ_lhs : Summable (fun k : ℕ => r ^ (k + N + 1) / ((k + N + 1).factorial : ℝ)) := by
    have h1 : Summable (fun m : ℕ => r ^ (m + (N + 1)) / ((m + (N + 1)).factorial : ℝ)) :=
      (summable_nat_add_iff (N + 1)).mpr hexp
    refine h1.congr fun k => ?_
    ring_nf
  have h_summ_rhs : Summable (fun k : ℕ => (r ^ (N + 1) / ((N + 1).factorial : ℝ)) * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have h_tsum_le := h_summ_lhs.tsum_le_tsum h_term_le h_summ_rhs
  have h_geom : (∑' k : ℕ, (r ^ (N + 1) / ((N + 1).factorial : ℝ)) * (1 / 2 : ℝ) ^ k) =
      2 * (r ^ (N + 1) / ((N + 1).factorial : ℝ)) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  linarith

/-- Borne de queue rationnelle calculable pour la résolvante de Peano–Baker :
    si `0 ≤ M` et `8 * M ≤ N + 2`, alors
    `‖peanoBakerResolvent A x i j - picardIterate A N x i j‖ ≤ 2 * (4 * M) ^ (N + 1) / (N + 1)!`. -/
def peanoBakerTailRatBound (M : ℚ) (N : ℕ) : ℚ :=
  2 * (4 * M) ^ (N + 1) / ((N + 1).factorial : ℚ)

theorem peanoBakerTailRatBound_nonneg {M : ℚ} (hM : 0 ≤ M) (N : ℕ) :
    0 ≤ peanoBakerTailRatBound M N := by
  unfold peanoBakerTailRatBound
  positivity

theorem peanoBakerResolvent_rat_tail_bound
    {A : ℝ → Mat4C} (hA : Continuous A) {M : ℚ} (hM : 0 ≤ M)
    (hA_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i j : Fin 4, ‖A s i j‖ ≤ (M : ℝ))
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (N : ℕ)
    (h_regime : 8 * M ≤ (N : ℚ) + 2) (i j : Fin 4) :
    ‖peanoBakerResolvent A x i j - picardIterate A N x i j‖ ≤
      (peanoBakerTailRatBound M N : ℝ) := by
  have hM_real : (0 : ℝ) ≤ (M : ℝ) := Rat.cast_nonneg.mpr hM
  have h_tail := peanoBakerResolvent_tail_norm_bound hA hM_real hA_bound hx0 hx1 N i j
  have h_regime_real : 2 * (4 * (M : ℝ)) ≤ (N : ℝ) + 2 := by
    have hr : ((8 * M : ℚ) : ℝ) ≤ (((N : ℚ) + 2 : ℚ) : ℝ) := Rat.cast_le.mpr h_regime
    simp only [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_add, Rat.cast_natCast] at hr
    linarith
  have h_exp := exp_tail_le_double_head (mul_nonneg (by norm_num) hM_real) N h_regime_real
  have h_cast : (peanoBakerTailRatBound M N : ℝ) =
      2 * ((4 * (M : ℝ)) ^ (N + 1) / (((N + 1).factorial : ℕ) : ℝ)) := by
    simp [peanoBakerTailRatBound, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast,
      mul_div_assoc]
  rw [h_cast]
  exact le_trans h_tail h_exp

/-- Transfert certifié d'une boîte contenant l'itéré de Picard `picardIterate A N x i j`
    vers une boîte contenant l'entrée exacte `peanoBakerResolvent A x i j`. -/
theorem peanoBakerResolvent_entry_in_widened_box
    {A : ℝ → Mat4C} (hA : Continuous A) {M : ℚ} (hM : 0 ≤ M)
    (hA_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i j : Fin 4, ‖A s i j‖ ≤ (M : ℝ))
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (N : ℕ)
    (h_regime : 8 * M ≤ (N : ℚ) + 2) (i j : Fin 4)
    {B : ComplexBox} (hB : B.contains (picardIterate A N x i j)) :
    (B.widen (peanoBakerTailRatBound M N) (peanoBakerTailRatBound_nonneg hM N)).contains
      (peanoBakerResolvent A x i j) :=
  ComplexBox.contains_widen_of_norm_sub_le
    (peanoBakerTailRatBound_nonneg hM N) hB
    (peanoBakerResolvent_rat_tail_bound hA hM hA_bound hx0 hx1 N h_regime i j)

#print axioms RatInterval.contains_mul
#print axioms ComplexBox.contains_mul
#print axioms exp_tail_le_double_head
#print axioms peanoBakerResolvent_rat_tail_bound
#print axioms peanoBakerResolvent_entry_in_widened_box

end MCDS.EDP079IntervalCertChantierB

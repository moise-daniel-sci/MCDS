import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace MCDS.KyunguBridge

/-- Coefficient de pondération de la suite de Kyungu : n / (n!)^2. -/
noncomputable def kyunguWeight (n : ℕ) : ℝ :=
  (n : ℝ) / ((Nat.factorial n : ℝ) ^ 2)

/-- Terme général de la série de Kyungu pour la résolvante modale F(p) = 1 / (p + λ),
    où φ(x) = x / (1 + λx) vérifie φ^(n)(0) = n! * (-λ)^(n-1) pour n ≥ 1. -/
noncomputable def kyunguResolventTerm (lam t : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else kyunguWeight n * ((Nat.factorial n : ℝ) * (-lam) ^ (n - 1)) * t ^ (n - 1)

/-- [RÉSULTAT CERTIFIÉ] Réduction factorielle exacte de la suite de Kyungu :
    pour tout m ≥ 0 (avec n = m + 1), le poids (m+1)/((m+1)!)^2 absorbant (m+1)!
    redonne exactement le coefficient de Taylor 1 / m!. -/
theorem kyunguWeight_mul_factorial_succ (m : ℕ) :
    kyunguWeight (m + 1) * (Nat.factorial (m + 1) : ℝ) = 1 / (Nat.factorial m : ℝ) := by
  unfold kyunguWeight
  have hfact_succ : (Nat.factorial (m + 1) : ℝ) = (m + 1 : ℝ) * (Nat.factorial m : ℝ) := by
    exact_mod_cast Nat.factorial_succ m
  have hm_ne : (m + 1 : ℝ) ≠ 0 := by positivity
  have hfact_m_ne : (Nat.factorial m : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero m
  rw [hfact_succ]
  field_simp [hm_ne, hfact_m_ne]
  push_cast
  ring

/-- [RÉSULTAT CERTIFIÉ] Identité terme à terme entre la série KL de Kyungu (décalée d'indice)
    et le terme général de la série exponentielle (-λ t)^m / m!. -/
theorem kyunguResolventTerm_succ_eq (lam t : ℝ) (m : ℕ) :
    kyunguResolventTerm lam t (m + 1) = ((-lam * t) ^ m) / (Nat.factorial m : ℝ) := by
  unfold kyunguResolventTerm
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  calc
    kyunguWeight (m + 1) * ((Nat.factorial (m + 1) : ℝ) * (-lam) ^ m) * t ^ m
        = (kyunguWeight (m + 1) * (Nat.factorial (m + 1) : ℝ)) * ((-lam) ^ m * t ^ m) := by ring
    _ = (1 / (Nat.factorial m : ℝ)) * ((-lam * t) ^ m) := by
        rw [kyunguWeight_mul_factorial_succ m, mul_pow]
    _ = ((-lam * t) ^ m) / (Nat.factorial m : ℝ) := by ring

/-- [RÉSULTAT CERTIFIÉ] Égalité NormedSpace.exp y = Real.exp y pour |y| ≤ 1 via `Real.exp_bound`. -/
theorem normed_exp_eq_real_exp_of_abs_le_one {y : ℝ} (hy : |y| ≤ 1) :
    NormedSpace.exp y = Real.exp y := by
  have h_norm : HasSum (fun m : ℕ => (y ^ m) / (Nat.factorial m : ℝ)) (NormedSpace.exp y) :=
    NormedSpace.expSeries_div_hasSum_exp y
  have h_tendsto_norm := h_norm.tendsto_sum_nat
  have h_majorant : Filter.Tendsto (fun n : ℕ => (|y| ^ n) / (Nat.factorial n : ℝ))
      Filter.atTop (nhds 0) := by
    have h_sum := (NormedSpace.expSeries_div_hasSum_exp |y|).tendsto_sum_nat
    have h_diff := (h_sum.comp (Filter.tendsto_add_atTop_nat 1)).sub h_sum
    simp only [Function.comp_def, Finset.sum_range_succ, add_sub_cancel_left, sub_self] at h_diff
    exact h_diff
  have h_tendsto_real : Filter.Tendsto (fun n : ℕ => ∑ m ∈ Finset.range n, (y ^ m) / (Nat.factorial m : ℝ))
      Filter.atTop (nhds (Real.exp y)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' ?_ ?_ (by simpa using h_majorant.const_mul 2)
    · filter_upwards with n; exact norm_nonneg _
    · filter_upwards [Filter.eventually_gt_atTop 1] with n hn
      have hn_pos_nat : 0 < n := by omega
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos_nat
      have h_ratio : (Nat.succ n : ℝ) / ((n.factorial : ℝ) * (n : ℝ)) ≤ 2 / (n.factorial : ℝ) := by
        have hfact_pos : (0 : ℝ) < n.factorial := by positivity
        rw [div_le_div_iff₀ (mul_pos hfact_pos hn_pos) hfact_pos]
        push_cast; nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast le_of_lt hn]
      calc ‖(∑ m ∈ Finset.range n, y ^ m / (m.factorial : ℝ)) - Real.exp y‖
          = |Real.exp y - ∑ m ∈ Finset.range n, y ^ m / (m.factorial : ℝ)| := by
            rw [Real.norm_eq_abs, abs_sub_comm]
        _ ≤ |y| ^ n * ((Nat.succ n : ℝ) / ((n.factorial : ℝ) * (n : ℝ))) :=
            Real.exp_bound hy hn_pos_nat
        _ ≤ |y| ^ n * (2 / (n.factorial : ℝ)) := by gcongr
        _ = 2 * (|y| ^ n / (n.factorial : ℝ)) := by ring
  exact tendsto_nhds_unique h_tendsto_norm h_tendsto_real

/-- [RÉSULTAT CERTIFIÉ] Convergence globale des sommes partielles de Taylor de Real.exp x
    pour tout x ∈ ℝ par découpage dyadique x = k * (x / k). -/
theorem real_exp_hasSum (x : ℝ) :
    HasSum (fun m : ℕ => (x ^ m) / (Nat.factorial m : ℝ)) (Real.exp x) := by
  have h_norm : HasSum (fun m : ℕ => (x ^ m) / (Nat.factorial m : ℝ)) (NormedSpace.exp x) :=
    NormedSpace.expSeries_div_hasSum_exp x
  suffices h_eq : NormedSpace.exp x = Real.exp x by rwa [← h_eq]
  let k : ℕ := ⌈|x|⌉₊ + 1
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hy_le : |x / k| ≤ 1 := by
    rw [abs_div, abs_of_pos hk_pos, div_le_one hk_pos]
    have : (⌈|x|⌉₊ : ℝ) ≤ k := by dsimp [k]; push_cast; linarith
    linarith [Nat.le_ceil |x|]
  have hx_split : x = (k : ℝ) * (x / k) := (mul_div_cancel₀ x hk_ne).symm
  have h_nat : ∀ m : ℕ, NormedSpace.exp ((m : ℝ) * (x / k)) = (NormedSpace.exp (x / k)) ^ m := by
    intro m
    induction m with
    | zero => simp [NormedSpace.exp_zero]
    | succ m ih =>
      push_cast
      rw [add_mul, one_mul, NormedSpace.exp_add, ih, pow_succ]
  rw [hx_split, h_nat k, Real.exp_nat_mul, normed_exp_eq_real_exp_of_abs_le_one hy_le]

/-- [RÉSULTAT CERTIFIÉ] Convergence exacte de la formule d'inversion de Laplace de Kyungu
    vers le semi-groupe amorti exp(-λ t) de l'EDP 079. -/
theorem kyungu_resolvent_hasSum (lam t : ℝ) :
    HasSum (kyunguResolventTerm lam t) (Real.exp (-lam * t)) := by
  rw [← hasSum_nat_add_iff' 1]
  have h0 : Finset.sum (Finset.range 1) (kyunguResolventTerm lam t) = 0 := by
    simp [kyunguResolventTerm]
  rw [h0, sub_zero]
  have h_eq : (fun m : ℕ => kyunguResolventTerm lam t (m + 1)) =
      (fun m : ℕ => ((-lam * t) ^ m) / (Nat.factorial m : ℝ)) := by
    funext m
    exact kyunguResolventTerm_succ_eq lam t m
  rw [h_eq]
  exact real_exp_hasSum (-lam * t)

/-- [RÉSULTAT CERTIFIÉ] Formule d'Euler–Maclaurin d'ordre 1 sur une maille modale [k, k+1] :
    relie la moyenne trapézoïdale (1/2)*(f(k+1) + f(k)) à l'intégrale continue ∫_k^{k+1} f(t) dt
    et au reste intégral pondéré par le noyau de Bernoulli B₁(t - k) = t - k - 1/2. -/
theorem euler_maclaurin_unit_cell (f f' : ℝ → ℝ) (k : ℕ)
    (hderiv : ∀ t ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ), HasDerivAt f (f' t) t)
    (hint : IntervalIntegrable f' MeasureTheory.volume (k : ℝ) ((k + 1 : ℕ) : ℝ)) :
    (1 / 2 : ℝ) * (f ((k + 1 : ℕ) : ℝ) + f (k : ℝ)) -
        ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f t =
      ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (t - (k : ℝ) - 1 / 2) * f' t := by
  let a : ℝ := (k : ℝ)
  let b : ℝ := ((k + 1 : ℕ) : ℝ)
  have hab : b = a + 1 := by simp [a, b]
  have hd_lin : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun s => s - a - 1 / 2) 1 t := by
    intro t _
    simpa using ((hasDerivAt_id t).sub_const a).sub_const (1 / 2 : ℝ)
  have hint_lin : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume a b :=
    intervalIntegrable_const
  have h_parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hd_lin hderiv hint_lin hint
  simp only [one_mul] at h_parts
  have h_end : (b - a - 1 / 2) * f b - (a - a - 1 / 2) * f a = (1 / 2) * (f b + f a) := by
    rw [hab]; ring
  change (1 / 2 : ℝ) * (f b + f a) - ∫ t in a..b, f t =
    ∫ t in a..b, (t - a - 1 / 2) * f' t
  linarith

/-- [RÉSULTAT CERTIFIÉ] Raccord discret ↔ continu d'Euler–Maclaurin d'ordre 1 sur [0, N] :
    relie la somme discrète des N premiers modes ∑_{k < N} f(k) à l'intégrale continue ∫_0^N f(t) dt,
    au terme de bord (1/2)*(f(0) - f(N)) et à la somme des restes de Bernoulli sur chaque maille. -/
theorem euler_maclaurin_galerkin_bridge (f f' : ℝ → ℝ) (N : ℕ)
    (hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (N : ℝ), HasDerivAt f (f' t) t)
    (hint : IntervalIntegrable f' MeasureTheory.volume (0 : ℝ) (N : ℝ)) :
    (∑ k ∈ Finset.range N, f (k : ℝ)) - ∫ t in (0 : ℝ)..(N : ℝ), f t =
      (1 / 2 : ℝ) * (f 0 - f (N : ℝ)) +
        ∑ k ∈ Finset.range N,
          ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (t - (k : ℝ) - 1 / 2) * f' t := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    have hN_le : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h0_le : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have h_sub1 : Set.uIcc (0 : ℝ) (N : ℝ) ⊆ Set.uIcc (0 : ℝ) ((N + 1 : ℕ) : ℝ) := by
      rw [Set.uIcc_of_le h0_le, Set.uIcc_of_le (le_trans h0_le hN_le)]
      exact Set.Icc_subset_Icc_right hN_le
    have h_sub2 : Set.uIcc (N : ℝ) ((N + 1 : ℕ) : ℝ) ⊆ Set.uIcc (0 : ℝ) ((N + 1 : ℕ) : ℝ) := by
      rw [Set.uIcc_of_le hN_le, Set.uIcc_of_le (le_trans h0_le hN_le)]
      exact Set.Icc_subset_Icc_left h0_le
    have hint1 : IntervalIntegrable f' MeasureTheory.volume (0 : ℝ) (N : ℝ) :=
      hint.mono_set h_sub1
    have hint2 : IntervalIntegrable f' MeasureTheory.volume (N : ℝ) ((N + 1 : ℕ) : ℝ) :=
      hint.mono_set h_sub2
    have hf_cont : ContinuousOn f (Set.uIcc (0 : ℝ) ((N + 1 : ℕ) : ℝ)) :=
      fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    have hf_int : IntervalIntegrable f MeasureTheory.volume (0 : ℝ) ((N + 1 : ℕ) : ℝ) :=
      hf_cont.intervalIntegrable
    have h_int_split :
        (∫ t in (0 : ℝ)..((N + 1 : ℕ) : ℝ), f t) =
          (∫ t in (0 : ℝ)..(N : ℝ), f t) + (∫ t in (N : ℝ)..((N + 1 : ℕ) : ℝ), f t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hf_int.mono_set h_sub1) (hf_int.mono_set h_sub2)).symm
    have h_cell := euler_maclaurin_unit_cell f f' N (fun t ht => hderiv t (h_sub2 ht)) hint2
    have h_ih := ih (fun t ht => hderiv t (h_sub1 ht)) hint1
    rw [Finset.sum_range_succ, Finset.sum_range_succ, h_int_split]
    linarith


/-- [RÉSULTAT CERTIFIÉ] Borne uniforme du noyau de Bernoulli B₁ sur chaque maille [k, k+1] :

    |t - k - 1/2| ≤ 1/2 pour tout t ∈ [k, k+1]. -/
lemma bernoulli1_cell_abs_le_half (k : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) :

    |t - (k : ℝ) - 1 / 2| ≤ 1 / 2 := by
  rw [abs_le]
  have h1 : (k : ℝ) ≤ t := ht.1
  have h2 : t ≤ (k : ℝ) + 1 := by simpa using ht.2
  constructor <;> linarith

/-- [RÉSULTAT CERTIFIÉ] Borne sur le reste intégral d'une maille [k, k+1] par 1/2 * ∫_k^{k+1} |f'(t)| dt. -/
lemma euler_maclaurin_cell_remainder_bound (f' : ℝ → ℝ) (k : ℕ)
    (hint : IntervalIntegrable f' MeasureTheory.volume (k : ℝ) ((k + 1 : ℕ) : ℝ)) :

    |∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (t - (k : ℝ) - 1 / 2) * f' t| ≤
      (1 / 2 : ℝ) * ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), |f' t| := by
  let a : ℝ := (k : ℝ)
  let b : ℝ := ((k + 1 : ℕ) : ℝ)
  have hab : a ≤ b := by simp [a, b]
  have h_abs_int : IntervalIntegrable (fun t => |f' t|) MeasureTheory.volume a b := hint.abs
  have h_le : ∀ t ∈ Set.Ioc a b,
      ‖(t - a - 1 / 2) * f' t‖ ≤ (1 / 2 : ℝ) * |f' t| := by
    intro t ht
    rw [Real.norm_eq_abs, abs_mul]
    have hb1 : |t - a - 1 / 2| ≤ 1 / 2 :=
      bernoulli1_cell_abs_le_half k ⟨le_of_lt ht.1, ht.2⟩
    exact mul_le_mul_of_nonneg_right hb1 (abs_nonneg _)
  calc |∫ t in a..b, (t - a - 1 / 2) * f' t|
      = ‖∫ t in a..b, (t - a - 1 / 2) * f' t‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ t in a..b, (1 / 2 : ℝ) * |f' t| :=
        intervalIntegral.norm_integral_le_of_norm_le hab (MeasureTheory.ae_of_all _ h_le) (h_abs_int.const_mul (1 / 2))
    _ = (1 / 2 : ℝ) * ∫ t in a..b, |f' t| :=
        intervalIntegral.integral_const_mul (1 / 2 : ℝ) (fun t => |f' t|)

/-- [RÉSULTAT CERTIFIÉ] Sommation télescopique des intégrales de |f'| sur [0, N]. -/
lemma sum_range_integral_abs_eq (f' : ℝ → ℝ) (N : ℕ)
    (hint : IntervalIntegrable f' MeasureTheory.volume (0 : ℝ) (N : ℝ)) :
    (∑ k ∈ Finset.range N, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), |f' t|) =
      ∫ t in (0 : ℝ)..(N : ℝ), |f' t| := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hN_le : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h0_le : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have h_sub1 : Set.uIcc (0 : ℝ) (N : ℝ) ⊆ Set.uIcc (0 : ℝ) ((N + 1 : ℕ) : ℝ) := by
      rw [Set.uIcc_of_le h0_le, Set.uIcc_of_le (le_trans h0_le hN_le)]
      exact Set.Icc_subset_Icc_right hN_le
    have h_sub2 : Set.uIcc (N : ℝ) ((N + 1 : ℕ) : ℝ) ⊆ Set.uIcc (0 : ℝ) ((N + 1 : ℕ) : ℝ) := by
      rw [Set.uIcc_of_le hN_le, Set.uIcc_of_le (le_trans h0_le hN_le)]
      exact Set.Icc_subset_Icc_left h0_le
    have hint_abs := hint.abs
    have h_split :
        (∫ t in (0 : ℝ)..((N + 1 : ℕ) : ℝ), |f' t|) =
          (∫ t in (0 : ℝ)..(N : ℝ), |f' t|) + (∫ t in (N : ℝ)..((N + 1 : ℕ) : ℝ), |f' t|) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hint_abs.mono_set h_sub1) (hint_abs.mono_set h_sub2)).symm
    rw [Finset.sum_range_succ, h_split, ih (hint.mono_set h_sub1)]

/-- [RÉSULTAT CERTIFIÉ] Borne d'erreur spectrale Galerkin ↔ continuum (EDP 079) :
    contrôle l'écart |(∑_{k < N} f(k)) - ∫_0^N f(t) dt| par le terme de bord et la variation
    totale ∫_0^N |f'(t)| dt, puis en déduit la borne pure ∫_0^N |f'(t)| dt. -/
theorem euler_maclaurin_galerkin_error_bound (f f' : ℝ → ℝ) (N : ℕ)
    (hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (N : ℝ), HasDerivAt f (f' t) t)
    (hint : IntervalIntegrable f' MeasureTheory.volume (0 : ℝ) (N : ℝ)) :

    |(∑ k ∈ Finset.range N, f (k : ℝ)) - ∫ t in (0 : ℝ)..(N : ℝ), f t| ≤
      (1 / 2 : ℝ) * |f 0 - f (N : ℝ)| + (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..(N : ℝ), |f' t| := by
  rw [euler_maclaurin_galerkin_bridge f f' N hderiv hint]
  have h0_le : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have h_sum_bound :

      |∑ k ∈ Finset.range N, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (t - (k : ℝ) - 1 / 2) * f' t| ≤
        (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..(N : ℝ), |f' t| := by
    calc |∑ k ∈ Finset.range N, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (t - (k : ℝ) - 1 / 2) * f' t|
        ≤ ∑ k ∈ Finset.range N, |∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (t - (k : ℝ) - 1 / 2) * f' t| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range N, (1 / 2 : ℝ) * ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), |f' t| := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk_lt : k < N := Finset.mem_range.mp hk
          have hk_sub : Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ) ⊆ Set.uIcc (0 : ℝ) (N : ℝ) := by
            have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
            rw [Set.uIcc_of_le hk_le, Set.uIcc_of_le h0_le]
            refine Set.Icc_subset_Icc (Nat.cast_nonneg k) ?_
            exact_mod_cast Nat.succ_le_of_lt hk_lt
          exact euler_maclaurin_cell_remainder_bound f' k (hint.mono_set hk_sub)
      _ = (1 / 2 : ℝ) * ∑ k ∈ Finset.range N, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), |f' t| := by
          rw [← Finset.mul_sum]
      _ = (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..(N : ℝ), |f' t| := by
          rw [sum_range_integral_abs_eq f' N hint]
  calc |(1 / 2 : ℝ) * (f 0 - f (N : ℝ)) +
        ∑ k ∈ Finset.range N, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (t - (k : ℝ) - 1 / 2) * f' t|
      ≤ |(1 / 2 : ℝ) * (f 0 - f (N : ℝ))| +

          |∑ k ∈ Finset.range N, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (t - (k : ℝ) - 1 / 2) * f' t| :=
        abs_add_le _ _
    _ = (1 / 2 : ℝ) * |f 0 - f (N : ℝ)| +

          |∑ k ∈ Finset.range N, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (t - (k : ℝ) - 1 / 2) * f' t| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    _ ≤ (1 / 2 : ℝ) * |f 0 - f (N : ℝ)| + (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..(N : ℝ), |f' t| := by
        gcongr

/-- [RÉSULTAT CERTIFIÉ] Corollaire variationnel pur (sans terme de bord explicite) :

    |(∑_{k < N} f(k)) - ∫_0^N f(t) dt| ≤ ∫_0^N |f'(t)| dt. -/
theorem euler_maclaurin_galerkin_variation_bound (f f' : ℝ → ℝ) (N : ℕ)
    (hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (N : ℝ), HasDerivAt f (f' t) t)
    (hint : IntervalIntegrable f' MeasureTheory.volume (0 : ℝ) (N : ℝ)) :

    |(∑ k ∈ Finset.range N, f (k : ℝ)) - ∫ t in (0 : ℝ)..(N : ℝ), f t| ≤
      ∫ t in (0 : ℝ)..(N : ℝ), |f' t| := by
  have h0_le : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have h_ftc : ∫ t in (0 : ℝ)..(N : ℝ), f' t = f (N : ℝ) - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have h_bord : |f 0 - f (N : ℝ)| ≤ ∫ t in (0 : ℝ)..(N : ℝ), |f' t| := by
    calc |f 0 - f (N : ℝ)| = |f (N : ℝ) - f 0| := abs_sub_comm _ _
      _ = |∫ t in (0 : ℝ)..(N : ℝ), f' t| := by rw [← h_ftc]
      _ = ‖∫ t in (0 : ℝ)..(N : ℝ), f' t‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in (0 : ℝ)..(N : ℝ), ‖f' t‖ :=
          intervalIntegral.norm_integral_le_integral_norm h0_le
      _ = ∫ t in (0 : ℝ)..(N : ℝ), |f' t| := by simp [Real.norm_eq_abs]
  have h_err := euler_maclaurin_galerkin_error_bound f f' N hderiv hint
  linarith


/-- [RÉSULTAT CERTIFIÉ] Application concrète de la borne d'Euler–Maclaurin au profil spectral
    amorti f(t) = exp(-λ t) (λ > 0) de l'EDP 079 : contrôle l'écart entre la somme modale
    discrète ∑_{k < N} exp(-λ k) et l'intégrale continue (1 - exp(-λ N)) / λ uniformément en N. -/
theorem euler_maclaurin_exp_profile_bound {lam : ℝ} (hlam : 0 < lam) (N : ℕ) :
    |(∑ k ∈ Finset.range N, Real.exp (-lam * (k : ℝ))) -
        (1 - Real.exp (-lam * (N : ℝ))) / lam| ≤
      1 - Real.exp (-lam * (N : ℝ)) := by
  let f : ℝ → ℝ := fun t => Real.exp (-lam * t)
  let f' : ℝ → ℝ := fun t => -lam * Real.exp (-lam * t)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (N : ℝ), HasDerivAt f (f' t) t := by
    intro t _
    have hlin : HasDerivAt (fun s => -lam * s) (-lam) t := by
      simpa using (hasDerivAt_id t).const_mul (-lam)
    have hexp := Real.hasDerivAt_exp (-lam * t)
    convert hexp.comp t hlin using 1
    · rfl
    · dsimp [f']; ring
  have hf'_cont : Continuous f' :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hint : IntervalIntegrable f' MeasureTheory.volume (0 : ℝ) (N : ℝ) :=
    hf'_cont.intervalIntegrable (0 : ℝ) (N : ℝ)
  have h_int_f : ∫ t in (0 : ℝ)..(N : ℝ), f t = (1 - Real.exp (-lam * (N : ℝ))) / lam := by
    let F : ℝ → ℝ := fun t => -Real.exp (-lam * t) / lam
    have hF_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) (N : ℝ), HasDerivAt F (f t) t := by
      intro t _
      have hlin : HasDerivAt (fun s => -lam * s) (-lam) t := by
        simpa using (hasDerivAt_id t).const_mul (-lam)
      have hexp := (Real.hasDerivAt_exp (-lam * t)).comp t hlin
      have hdiv := hexp.neg.div_const lam
      convert hdiv using 1 <;> (try dsimp [f]; try field_simp [ne_of_gt hlam])
    have hf_cont : Continuous f :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      (hf_cont.intervalIntegrable (0 : ℝ) (N : ℝ))]
    dsimp [F]
    simp only [mul_zero, Real.exp_zero]
    ring
  have h_int_abs : ∫ t in (0 : ℝ)..(N : ℝ), |f' t| = 1 - Real.exp (-lam * (N : ℝ)) := by
    have h_abs_eq : (fun t => |f' t|) = fun t => -f' t := by
      funext t
      dsimp [f']
      have h_nonpos : -lam * Real.exp (-lam * t) ≤ 0 := by
        have : 0 < Real.exp (-lam * t) := Real.exp_pos _
        nlinarith
      rw [abs_of_nonpos h_nonpos]
    rw [h_abs_eq, intervalIntegral.integral_neg]
    have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [h_ftc]
    dsimp [f]
    simp only [mul_zero, Real.exp_zero]
    ring
  have h_var := euler_maclaurin_galerkin_variation_bound f f' N hderiv hint
  dsimp [f] at h_var
  rwa [h_int_f, h_int_abs] at h_var

/-- [RÉSULTAT CERTIFIÉ] Décroissance exponentielle explicite de la queue de troncature Galerkin
    entre les rangs N et M (N ≤ M) pour un spectre amorti exp(-λ k) (λ > 0) :
    ∑_{k = N}^{M - 1} exp(-λ k) ≤ (1 + 1/λ) * exp(-λ N). -/
theorem galerkin_exp_tail_bound {lam : ℝ} (hlam : 0 < lam) {N M : ℕ} (hNM : N ≤ M) :
    (∑ k ∈ Finset.Ico N M, Real.exp (-lam * (k : ℝ))) ≤
      (1 + 1 / lam) * Real.exp (-lam * (N : ℝ)) := by
  have h_telescop : ∀ m : ℕ,
      (∑ k ∈ Finset.Ico (N + 1) (N + 1 + m), Real.exp (-lam * (k : ℝ))) ≤
        (Real.exp (-lam * (N : ℝ)) - Real.exp (-lam * ((N + m : ℕ) : ℝ))) / lam := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      have h_le_step : N + 1 ≤ N + 1 + m := Nat.le_add_right (N + 1) m
      rw [← Nat.add_assoc, Finset.sum_Ico_succ_top h_le_step]
      have hc :
          Real.exp (-lam * ((N + 1 + m : ℕ) : ℝ)) ≤
            (Real.exp (-lam * ((N + m : ℕ) : ℝ)) - Real.exp (-lam * ((N + (m + 1) : ℕ) : ℝ))) / lam := by
        have h_pos_e : 0 < Real.exp (-lam * ((N + 1 + m : ℕ) : ℝ)) := Real.exp_pos _
        have h_idx_eq : ((N + (m + 1) : ℕ) : ℝ) = ((N + 1 + m : ℕ) : ℝ) := by
          push_cast; ring
        have h_eq2 : Real.exp (-lam * ((N + m : ℕ) : ℝ)) =
            Real.exp (-lam * ((N + 1 + m : ℕ) : ℝ)) * Real.exp lam := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        have h_eg : 1 + lam ≤ Real.exp lam := by linarith [Real.add_one_le_exp lam]
        have h_mul := mul_le_mul_of_nonneg_left h_eg (le_of_lt h_pos_e)
        have h_dist : Real.exp (-lam * ((N + 1 + m : ℕ) : ℝ)) * (1 + lam) =
            Real.exp (-lam * ((N + 1 + m : ℕ) : ℝ)) +
              Real.exp (-lam * ((N + 1 + m : ℕ) : ℝ)) * lam := by ring
        rw [h_idx_eq, le_div_iff₀ hlam, h_eq2]
        linarith
      have h_alg :
          (Real.exp (-lam * (N : ℝ)) - Real.exp (-lam * ((N + m : ℕ) : ℝ))) / lam +
            (Real.exp (-lam * ((N + m : ℕ) : ℝ)) - Real.exp (-lam * ((N + (m + 1) : ℕ) : ℝ))) / lam =
          (Real.exp (-lam * (N : ℝ)) - Real.exp (-lam * ((N + (m + 1) : ℕ) : ℝ))) / lam := by ring
      linarith
  rcases eq_or_lt_of_le hNM with rfl | hlt
  · simp only [Finset.Ico_self, Finset.sum_empty]
    have : 0 < Real.exp (-lam * (N : ℝ)) := Real.exp_pos _
    have : 0 < 1 + 1 / lam := by positivity
    positivity
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
    rw [Finset.sum_eq_sum_Ico_succ_bot hlt]
    have ht := h_telescop m
    have h_pos_end : 0 ≤ Real.exp (-lam * ((N + m : ℕ) : ℝ)) / lam := by positivity
    have h_rhs :
        Real.exp (-lam * (N : ℝ)) +
          (Real.exp (-lam * (N : ℝ)) - Real.exp (-lam * ((N + m : ℕ) : ℝ))) / lam ≤
        (1 + 1 / lam) * Real.exp (-lam * (N : ℝ)) := by
      have :
          Real.exp (-lam * (N : ℝ)) +
            (Real.exp (-lam * (N : ℝ)) - Real.exp (-lam * ((N + m : ℕ) : ℝ))) / lam =
          (1 + 1 / lam) * Real.exp (-lam * (N : ℝ)) -
            Real.exp (-lam * ((N + m : ℕ) : ℝ)) / lam := by ring
      linarith
    linarith

end MCDS.KyunguBridge
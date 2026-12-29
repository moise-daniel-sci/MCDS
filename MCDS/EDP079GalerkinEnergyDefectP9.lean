module

public import MCDS.EDP079GalerkinP5Energy
public import MCDS.EDP079GalerkinVirial
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

open Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace EDP079

/-- For a weakly convergent field, convergence of a weighted quadratic term
is equivalent to disappearance of its weighted squared-error defect. -/
theorem edp079P5_weighted_square_defect_iff
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} {v : Lp ℝ 2 μ} {b : Ω → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hv : EDP079P4WeakLimit μ f v)
    (hb : MemLp b ⊤ μ) :
    Tendsto (fun n => ∫ x, b x * f n x ^ 2 ∂μ) atTop
        (nhds (∫ x, b x * v x ^ 2 ∂μ)) ↔
      Tendsto (fun n => ∫ x, b x * (f n x - v x) ^ 2 ∂μ) atTop (nhds 0) := by
  let C := ∫ x, b x * v x ^ 2 ∂μ
  let A : ℕ → ℝ := fun n => ∫ x, b x * f n x ^ 2 ∂μ
  let D : ℕ → ℝ := fun n => ∫ x, b x * (f n x - v x) ^ 2 ∂μ
  let H : ℕ → ℝ := fun n => ∫ x, f n x * (b x * v x) ∂μ
  have ht : MemLp (fun x => b x * v x) 2 μ := hb.mul (Lp.memLp v)
  have hvpair : (∫ x, v x * (b x * v x) ∂μ) = C := by
    dsimp [C]
    congr 1
    funext x
    ring
  have hH : Tendsto H atTop (nhds C) := by
    simpa only [H, hvpair] using hv (fun x => b x * v x) ht
  have hC : Integrable (fun x => b x * v x ^ 2) μ :=
    hb.integrable_mul (memLp_one_iff_integrable.2 (Lp.memLp v).integrable_sq)
  have hA (n : ℕ) : Integrable (fun x => b x * f n x ^ 2) μ :=
    hb.integrable_mul (memLp_one_iff_integrable.2 (hf n).integrable_sq)
  have hpair (n : ℕ) : Integrable (fun x => f n x * (b x * v x)) μ :=
    (hf n).integrable_mul ht
  have hidentity (n : ℕ) : D n = A n - 2 * H n + C := by
    dsimp only [D, A, H, C]
    have heq : (fun x => b x * (f n x - v x) ^ 2) =
        fun x => (b x * f n x ^ 2 - 2 * (f n x * (b x * v x))) +
          b x * v x ^ 2 := by
      funext x
      ring
    rw [heq]
    change (∫ x, ((fun x => b x * f n x ^ 2) -
        (fun x => 2 * (f n x * (b x * v x)))) x +
          (fun x => b x * v x ^ 2) x ∂μ) = _
    rw [integral_add ((hA n).sub ((hpair n).const_mul 2)) hC]
    simp only [Pi.sub_apply]
    rw [integral_sub (hA n) ((hpair n).const_mul 2), integral_const_mul]
  constructor
  · intro hA'
    have h := (hA'.sub (hH.const_mul 2)).add_const C
    have hlim : C - 2 * C + C = 0 := by ring
    rw [hlim] at h
    exact h.congr (fun n => (hidentity n).symm)
  · intro hD'
    have h := (hD'.add (hH.const_mul 2)).sub_const C
    have hlim : 0 + 2 * C - C = C := by ring
    rw [hlim] at h
    apply h.congr
    intro n
    change D n + 2 * H n - C = A n
    rw [hidentity n]
    ring

/-- The limit of a weighted quadratic term gives the exact limiting
weighted squared-error defect, not merely its vanishing criterion. -/
theorem edp079P5_weighted_square_defect_limit
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} {v : Lp ℝ 2 μ} {b : Ω → ℝ} {A : ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hv : EDP079P4WeakLimit μ f v)
    (hb : MemLp b ⊤ μ)
    (hA : Tendsto (fun n => ∫ x, b x * f n x ^ 2 ∂μ) atTop (nhds A)) :
    Tendsto (fun n => ∫ x, b x * (f n x - v x) ^ 2 ∂μ) atTop
      (nhds (A - ∫ x, b x * v x ^ 2 ∂μ)) := by
  let C := ∫ x, b x * v x ^ 2 ∂μ
  let D : ℕ → ℝ := fun n => ∫ x, b x * (f n x - v x) ^ 2 ∂μ
  let H : ℕ → ℝ := fun n => ∫ x, f n x * (b x * v x) ∂μ
  have ht : MemLp (fun x => b x * v x) 2 μ := hb.mul (Lp.memLp v)
  have hvpair : (∫ x, v x * (b x * v x) ∂μ) = C := by
    dsimp [C]
    congr 1
    funext x
    ring
  have hH : Tendsto H atTop (nhds C) := by
    simpa only [H, hvpair] using hv (fun x => b x * v x) ht
  have hC : Integrable (fun x => b x * v x ^ 2) μ :=
    hb.integrable_mul (memLp_one_iff_integrable.2 (Lp.memLp v).integrable_sq)
  have hAint (n : ℕ) : Integrable (fun x => b x * f n x ^ 2) μ :=
    hb.integrable_mul (memLp_one_iff_integrable.2 (hf n).integrable_sq)
  have hpair (n : ℕ) : Integrable (fun x => f n x * (b x * v x)) μ :=
    (hf n).integrable_mul ht
  have hidentity (n : ℕ) :
      D n = (∫ x, b x * f n x ^ 2 ∂μ) - 2 * H n + C := by
    dsimp only [D, H, C]
    have heq : (fun x => b x * (f n x - v x) ^ 2) =
        fun x => (b x * f n x ^ 2 - 2 * (f n x * (b x * v x))) +
          b x * v x ^ 2 := by
      funext x
      ring
    rw [heq]
    change (∫ x, ((fun x => b x * f n x ^ 2) -
        (fun x => 2 * (f n x * (b x * v x)))) x +
          (fun x => b x * v x ^ 2) x ∂μ) = _
    rw [integral_add ((hAint n).sub ((hpair n).const_mul 2)) hC]
    simp only [Pi.sub_apply]
    rw [integral_sub (hAint n) ((hpair n).const_mul 2), integral_const_mul]
  have hlim := (hA.sub (hH.const_mul 2)).add_const C
  have hconst : A - 2 * C + C = A - C := by ring
  rw [hconst] at hlim
  exact hlim.congr fun n => (hidentity n).symm

/-- On the modal Galerkin subsequence, any limit of the viscous squares
determines the exact residual H2 defect relative to the weak limit `q`. -/
theorem edp079P5_modal_velocityX_defect_limit
    {L T ρ ν γ ε κ c : ℝ} (hL : 0 < L)
    (F : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n)
    {Vprime : ℝ → ℝ} {u₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    {A : ℝ}
    (hsq : Tendsto (fun j => ∫ z,
      (edp079P4VelocityXField F a (s j) z) ^ 2
        ∂edp079P3SpacetimeMeasure T L) atTop (nhds A)) :
    Tendsto (fun j => ∫ z,
      (edp079P4VelocityXField F a (s j) z - q z) ^ 2
        ∂edp079P3SpacetimeMeasure T L) atTop
      (nhds (A - ∫ z, q z ^ 2 ∂edp079P3SpacetimeMeasure T L)) := by
  have h := edp079P5_weighted_square_defect_limit
    (μ := edp079P3SpacetimeMeasure T L)
    (f := fun j => edp079P4VelocityXField F a (s j))
    (v := q) (b := fun _ : ℝ × ℝ => (1 : ℝ))
    (hf := fun j => edp079P4_velocityX_mem F a T (s j))
    M.velocityX (memLp_top_const (μ := edp079P3SpacetimeMeasure T L) (1 : ℝ))
    (by simpa using hsq)
  simpa using h

/-- The coordinate unit vectors in `ℓ²` converge weakly to zero while their
quadratic norms remain one. This is an abstract obstruction, not a Galerkin
trajectory counterexample. -/
theorem edp079P5_l2_weak_sequence_no_square_recovery :
    (∀ z : lp (fun _ : ℕ => ℝ) 2,
      Tendsto (fun n : ℕ =>
        ⟪lp.single (E := fun _ : ℕ => ℝ) 2 n (1 : ℝ), z⟫_ℝ) atTop (nhds 0)) ∧
    ∀ n : ℕ, ‖(lp.single (E := fun _ : ℕ => ℝ) 2 n (1 : ℝ) :
      lp (fun _ : ℕ => ℝ) 2)‖ ^ 2 = 1 := by
  constructor
  · intro z
    have hsum : Summable (fun n : ℕ => ‖z n‖ ^ (2 : ℝ)) := by
      have h := (lp.memℓp z).summable
        (by norm_num : 0 < (2 : ENNReal).toReal)
      simpa using h
    have hnormsq : Tendsto (fun n : ℕ => ‖z n‖ ^ 2) atTop (nhds 0) := by
      simpa using hsum.tendsto_atTop_zero
    have hnorm : Tendsto (fun n : ℕ => ‖z n‖) atTop (nhds 0) := by
      have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto).comp hnormsq
      have hcont : Tendsto (fun n : ℕ => Real.sqrt (‖z n‖ ^ 2))
          atTop (nhds 0) := by
        change Tendsto (fun n : ℕ => Real.sqrt (‖z n‖ ^ 2))
          atTop (nhds (Real.sqrt 0)) at hsqrt
        simpa using hsqrt
      exact hcont.congr fun n => Real.sqrt_sq (norm_nonneg (z n))
    have hz : Tendsto (fun n : ℕ => z n) atTop (nhds 0) := by
      exact (tendsto_iff_norm_sub_tendsto_zero).2 (by simpa using hnorm)
    simpa only [lp.inner_single_left, Real.inner_apply, one_mul] using hz
  · intro n
    rw [lp.norm_single (E := fun _ : ℕ => ℝ) (p := (2 : ENNReal))
      (by norm_num) n (1 : ℝ)]
    norm_num

/-- Under weak convergence, recovery of the unweighted kinetic or viscous
square forces strong convergence of the corresponding `L²` field. -/
theorem edp079P5_strong_of_weak_and_square_convergence
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} {v : Lp ℝ 2 μ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hv : EDP079P4WeakLimit μ f v)
    (hsq : Tendsto (fun n => ∫ x, f n x ^ 2 ∂μ) atTop
      (nhds (∫ x, v x ^ 2 ∂μ))) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (nhds v) := by
  have hdefect := (edp079P5_weighted_square_defect_iff hf hv
    (memLp_top_const (μ := μ) (1 : ℝ))).1 (by simpa using hsq)
  have hsquares : Tendsto (fun n => ‖(hf n).toLp (f n) - v‖ ^ 2)
      atTop (nhds 0) := by
    have heq (n : ℕ) :
        ‖(hf n).toLp (f n) - v‖ ^ 2 = ∫ x, (f n x - v x) ^ 2 ∂μ := by
      have h := edp079_memLp_norm_sq_integral ((hf n).sub (Lp.memLp v))
      change ‖((hf n).sub (Lp.memLp v)).toLp (f n - (v : Ω → ℝ))‖ ^ 2 =
        ∫ x, (f n x - v x) ^ 2 ∂μ at h
      rw [MemLp.toLp_sub (hf n) (Lp.memLp v), Lp.toLp_coeFn] at h
      exact h
    simp only [one_mul] at hdefect
    simpa only [heq] using hdefect
  have hnorm := hsquares.sqrt
  simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at hnorm
  exact tendsto_iff_norm_sub_tendsto_zero.2 hnorm

/-- A one-sided limsup bound on the quadratic terms suffices for exact
recovery under weak convergence; the lower bound is supplied by the weak
quadratic minorant. -/
theorem edp079P5_strong_of_weak_and_square_upper_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} {v : Lp ℝ 2 μ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hv : EDP079P4WeakLimit μ f v)
    (hupper : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      ∫ x, f n x ^ 2 ∂μ ≤ ∫ x, v x ^ 2 ∂μ + ε) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (nhds v) := by
  let C := ∫ x, v x ^ 2 ∂μ
  let A : ℕ → ℝ := fun n => ∫ x, f n x ^ 2 ∂μ
  obtain ⟨m, hm, hminorant⟩ :=
    edp079P5_weighted_square_minorant hf hv
      (memLp_top_const (μ := μ) (1 : ℝ))
      (by filter_upwards [] with _; norm_num)
  have hA : Tendsto A atTop (nhds C) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    have hε2 : 0 < ε / 2 := by linarith
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hm (ε / 2) hε2
    obtain ⟨Nu, hNu⟩ :=
      Filter.eventually_atTop.1 (hupper (ε / 2) hε2)
    refine ⟨max N Nu, ?_⟩
    intro n hn
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hnNu : Nu ≤ n := le_trans (le_max_right _ _) hn
    have hn' := hN n hnN
    have hu := hNu n hnNu
    have hm' : |m n - C| < ε / 2 := by
      simpa only [Real.dist_eq, C, one_mul] using hn'
    have hlower : C - ε / 2 < A n := by
      have h := (abs_lt.mp hm').1
      have hmn : m n ≤ A n := by simpa [A] using hminorant n
      exact lt_of_lt_of_le (by linarith) hmn
    have hupper' : A n ≤ C + ε / 2 := by
      simpa only [A, C] using hu
    have hbounds : -ε < A n - C ∧ A n - C < ε := by
      constructor <;> linarith
    change dist (A n) C < ε
    simpa only [Real.dist_eq] using (abs_lt.mpr hbounds)
  exact edp079P5_strong_of_weak_and_square_convergence hf hv (by
    simpa only [A, C] using hA)

/-- If an exact balance splits a convergent total into two terms and each
limit is a lower bound for its approximating term, then neither term has a
defect. This is the abstract recovery step for energy and dissipation. -/
theorem edp079P5_exact_balance_eliminates_two_defects
    {A B D : ℕ → ℝ} {a b d : ℝ}
    (hA : Tendsto A atTop (nhds a))
    (hB : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, b ≤ B n + ε)
    (hD : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, d ≤ D n + ε)
    (hbalance : ∀ n, A n = B n + D n) (hlimit : a = b + d) :
    Tendsto B atTop (nhds b) ∧ Tendsto D atTop (nhds d) := by
  have hB_tendsto : Tendsto B atTop (nhds b) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    let δ := ε / 3
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hδeps : 3 * δ = ε := by dsimp [δ]; ring
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hA δ hδ
    obtain ⟨NB, hNB⟩ := Filter.eventually_atTop.1 (hB δ hδ)
    obtain ⟨ND, hND⟩ := Filter.eventually_atTop.1 (hD δ hδ)
    refine ⟨max N (max NB ND), ?_⟩
    intro n hn
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hnB : NB ≤ n :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hnD : ND ≤ n :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have hclose : |A n - a| < δ := by
      simpa only [Real.dist_eq] using hN n hnN
    have hBlower : b - δ ≤ B n := by linarith [hNB n hnB]
    have hDlower : d - δ ≤ D n := by linarith [hND n hnD]
    have hBform : B n - b = (A n - a) - (D n - d) := by
      rw [hbalance n, hlimit]
      ring
    have hBupper : B n - b < ε := by
      rw [hBform]
      have hAupper : A n - a < δ := (abs_lt.mp hclose).2
      linarith
    have hBlower' : -ε < B n - b := by linarith
    change dist (B n) b < ε
    rw [Real.dist_eq]
    exact abs_lt.mpr ⟨hBlower', hBupper⟩
  have hD_tendsto : Tendsto D atTop (nhds d) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    let δ := ε / 3
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hδeps : 3 * δ = ε := by dsimp [δ]; ring
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hA δ hδ
    obtain ⟨NB, hNB⟩ := Filter.eventually_atTop.1 (hB δ hδ)
    obtain ⟨ND, hND⟩ := Filter.eventually_atTop.1 (hD δ hδ)
    refine ⟨max N (max NB ND), ?_⟩
    intro n hn
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hnB : NB ≤ n :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hnD : ND ≤ n :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have hclose : |A n - a| < δ := by
      simpa only [Real.dist_eq] using hN n hnN
    have hBlower : b - δ ≤ B n := by linarith [hNB n hnB]
    have hDlower : d - δ ≤ D n := by linarith [hND n hnD]
    have hDform : D n - d = (A n - a) - (B n - b) := by
      rw [hbalance n, hlimit]
      ring
    have hDupper : D n - d < ε := by
      rw [hDform]
      have hAupper : A n - a < δ := (abs_lt.mp hclose).2
      linarith
    have hDlower' : -ε < D n - d := by linarith
    change dist (D n) d < ε
    rw [Real.dist_eq]
    exact abs_lt.mpr ⟨hDlower', hDupper⟩
  exact ⟨hB_tendsto, hD_tendsto⟩

/-- Uniformly small terminal energy drops transfer interior convergence of the
Galerkin energy to its terminal value, provided the limiting energy has a
left trace and the opposite drop is controlled by a linear drift. -/
theorem edp079P5_terminal_energy_tendsto_of_uniform_drop
    {T C A : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (E : ℕ → ℝ → ℝ) (limitEnergy : ℝ → ℝ)
    (hInterior : ∀ s, 0 ≤ s → s < T →
      Tendsto (fun n => E n s) atTop (nhds (limitEnergy s)))
    (hDrop : ∀ ε > 0, ∃ δ > 0, ∀ n s,
      0 ≤ s → s ≤ T → T - s < δ → E n s - E n T < ε)
    (hLower : ∀ n s, 0 ≤ s → s ≤ T →
      -(C * (T - s)) ≤ E n s - E n T)
    (hTrace : ∀ ε > 0, ∃ δ > 0, ∀ s,
      0 ≤ s → s ≤ T → T - s < δ → |limitEnergy s - A| < ε) :
    Tendsto (fun n => E n T) atTop (nhds A) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let δ := ε / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδε : 4 * δ = ε := by dsimp [δ]; ring
  obtain ⟨δDrop, hδDrop, hDrop'⟩ := hDrop δ hδ
  obtain ⟨δTrace, hδTrace, hTrace'⟩ := hTrace δ hδ
  let tau := min δDrop (min δTrace (δ / (C + 1)))
  have htau : 0 < tau := by
    dsimp [tau]
    positivity
  let r := min (tau / 2) (T / 2)
  let s := T - r
  have hrpos : 0 < r := by
    dsimp [r]
    positivity
  have hrsT : r ≤ T / 2 := min_le_right _ _
  have hs0 : 0 ≤ s := by
    dsimp [s]
    linarith
  have hsT : s ≤ T := by
    dsimp [s]
    linarith [le_of_lt hrpos]
  have hst : s < T := by
    dsimp [s]
    linarith [hrpos]
  have htime : T - s < tau := by
    dsimp [s]
    calc
      T - (T - r) = r := by ring
      _ ≤ tau / 2 := min_le_left _ _
      _ < tau := by linarith
  have htimeDrop : T - s < δDrop :=
    lt_of_lt_of_le htime (min_le_left _ _)
  have htimeTrace : T - s < δTrace :=
    lt_of_lt_of_le htime (le_trans (min_le_right _ _) (min_le_left _ _))
  have htimeSmall : T - s < δ / (C + 1) :=
    lt_of_lt_of_le htime (le_trans (min_le_right _ _) (min_le_right _ _))
  have hnear : |limitEnergy s - A| < δ :=
    hTrace' s hs0 hsT htimeTrace
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hInterior s hs0 hst) δ hδ
  refine ⟨N, ?_⟩
  intro n hn
  have hclose : |E n s - limitEnergy s| < δ := by
    simpa only [Real.dist_eq] using hN n hn
  have hdrop := hDrop' n s hs0 hsT htimeDrop
  have hlower := hLower n s hs0 hsT
  have hdrift : C * (T - s) < δ := by
    have hmul : C * (T - s) ≤ (C + 1) * (T - s) :=
      mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hsT)
    have hmul' : (C + 1) * (T - s) <
        (C + 1) * (δ / (C + 1)) :=
      mul_lt_mul_of_pos_left htimeSmall (by positivity)
    have heq : (C + 1) * (δ / (C + 1)) = δ := by
      field_simp
    linarith
  have hsplit : E n T - A =
      (E n T - E n s) + (E n s - limitEnergy s) + (limitEnergy s - A) := by ring
  rw [Real.dist_eq, hsplit]
  apply abs_lt.mpr
  constructor
  · have hleft : -δ < E n T - E n s := by linarith
    have hmid : -δ < E n s - limitEnergy s := by
      linarith [(abs_lt.mp hclose).1]
    have hright : -δ < limitEnergy s - A := by
      linarith [(abs_lt.mp hnear).1]
    linarith
  · have hleft : E n T - E n s < δ := by linarith [hlower, hdrift]
    have hmid : E n s - limitEnergy s < δ := (abs_lt.mp hclose).2
    have hright : limitEnergy s - A < δ := (abs_lt.mp hnear).2
    linarith [hδε]

/-- The virial estimates instantiate the abstract endpoint-energy recovery
criterion for a Galerkin family. The only endpoint inputs left are interior
energy convergence, a left trace for its limit, and uniform vanishing of the
terminal viscous dissipation. -/
theorem edp079P5_galerkin_terminal_energy_tendsto_of_uniform_dissipation
    {L T ρ ν γ ε κ c U V A : ℝ} (hL : 0 < L) (hT : 0 < T)
    (hν : 0 < ν) (hγ : 0 ≤ γ)
    (F : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n)
    {P Vprime : ℝ → ℝ}
    (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    (hs : ∀ n t, t ∈ Set.Icc (0 : ℝ) T → ∀ k : Fin n,
      edp079GalerkinTrajectoryModeResidual (F.finite n).toGalerkinFamily
        (a n) ρ ν γ ε κ c Vprime t k = 0)
    (ha : ∀ n, Continuous (a n).dAcceleration)
    (hU : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXX (F.finite n).toGalerkinFamily (a n) t x) ^ 2) ≤ U)
    (hV : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (F.finite n).toGalerkinFamily (a n) t x) ^ 2) ≤ V)
    (limitEnergy : ℝ → ℝ)
    (hInterior : ∀ s, 0 ≤ s → s < T →
      Tendsto (fun n => edp079GalerkinEnergy
        (F.finite n).toGalerkinFamily (a n) ρ ε c P s) atTop
          (nhds (limitEnergy s)))
    (hTrace : ∀ ε' > 0, ∃ δ > 0, ∀ s,
      0 ≤ s → s ≤ T → T - s < δ → |limitEnergy s - A| < ε')
    (hDissipation : ∀ η > 0, ∃ δ > 0, ∀ n s,
      0 ≤ s → s ≤ T → T - s < δ →
        (∫ t in s..T, ∫ x in (0 : ℝ)..L,
          (edp079GalerkinFieldXT
            (F.finite n).toGalerkinFamily (a n) t x) ^ 2) < η) :
    Tendsto (fun n => edp079GalerkinEnergy
      (F.finite n).toGalerkinFamily (a n) ρ ε c P T) atTop (nhds A) := by
  let E : ℕ → ℝ → ℝ := fun n t =>
    edp079GalerkinEnergy (F.finite n).toGalerkinFamily (a n) ρ ε c P t
  let C := |κ| * √(L ^ 2 * U) * √V
  have hU_nonneg : 0 ≤ U :=
    le_trans (intervalIntegral.integral_nonneg hL.le
      (fun x _ => sq_nonneg
        (edp079GalerkinFieldXX (F.finite 0).toGalerkinFamily (a 0) 0 x)))
      (hU 0 0 ⟨le_rfl, le_of_lt hT⟩)
  have hV_nonneg : 0 ≤ V :=
    le_trans (intervalIntegral.integral_nonneg hL.le
      (fun x _ => sq_nonneg
        (edp079GalerkinFieldT (F.finite 0).toGalerkinFamily (a 0) 0 x)))
      (hV 0 0 ⟨le_rfl, le_of_lt hT⟩)
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hDrop : ∀ ε' > 0, ∃ δ > 0, ∀ n s,
      0 ≤ s → s ≤ T → T - s < δ → E n s - E n T < ε' := by
    have hiff := edp079Virial_terminal_dissipation_iff_energy_drop
      (L := L) (T := T) F a hL (le_of_lt hT) hν hγ hP hVp hs ha
      (fun n t ht => by simpa using hU n t ht)
      (fun n t ht => by simpa using hV n t ht)
    intro ε' hε'
    have h := hiff.mp hDissipation ε' hε'
    simpa only [E] using h
  have hLower : ∀ n s, 0 ≤ s → s ≤ T →
      -(C * (T - s)) ≤ E n s - E n T := by
    intro n s hs₀ hsT
    have hdiss := edp079Virial_dissipation_bound_between
      (family := F) (a := a) (n := n) (L := L) (T := T) hL (le_of_lt hT)
      hs₀ hsT hν hγ hP hVp (hs n) (ha n)
      (fun t ht => by simpa using hU n t ht)
      (fun t ht => by simpa using hV n t ht)
    have hnonneg : 0 ≤
        ∫ t in s..T, ∫ x in (0 : ℝ)..L,
          (edp079GalerkinFieldXT
            (F.finite n).toGalerkinFamily (a n) t x) ^ 2 := by
      apply intervalIntegral.integral_nonneg hsT
      intro t _
      exact intervalIntegral.integral_nonneg hL.le
        (fun x _ => sq_nonneg
          (edp079GalerkinFieldXT (F.finite n).toGalerkinFamily (a n) t x))
    have hquot : 0 ≤
        (E n s - E n T + (T - s) * C) / ν := by
      apply le_trans hnonneg
      simpa only [E, C] using hdiss
    have hnumerator : 0 ≤ E n s - E n T + (T - s) * C := by
      have h := (le_div_iff₀ hν).1 hquot
      nlinarith
    dsimp only [E] at hnumerator ⊢
    dsimp only [C] at hnumerator
    nlinarith
  exact edp079P5_terminal_energy_tendsto_of_uniform_drop
    hT hC E limitEnergy hInterior hDrop hLower hTrace

/-- Total dissipation recovery, interior recovery, and vanishing limit tails
give an asymptotic uniform terminal-tail bound. This isolates the remaining
H3 step from the endpoint energy lower-semicontinuity needed for total recovery. -/
theorem edp079P5_terminal_tail_from_total_and_interior_recovery
    {A : ℕ → ℝ} {B : ℕ → ℕ → ℝ} {a : ℝ} {b : ℕ → ℝ}
    (hA : Tendsto A atTop (nhds a))
    (hB : ∀ k, Tendsto (fun n => B n k) atTop (nhds (b k)))
    (htail : Tendsto (fun k => a - b k) atTop (nhds 0)) :
    ∀ ε > 0, ∃ k N, ∀ n ≥ N, A n - B n k < ε := by
  intro ε hε
  let δ := ε / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδε : 3 * δ = ε := by dsimp [δ]; ring
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp htail δ hδ
  have hlimitTail : |a - b k| < δ := by
    simpa only [Real.dist_eq, sub_zero] using hk k (le_refl k)
  obtain ⟨NA, hNA⟩ := Metric.tendsto_atTop.mp hA δ hδ
  obtain ⟨NB, hNB⟩ := Metric.tendsto_atTop.mp (hB k) δ hδ
  refine ⟨k, max NA NB, ?_⟩
  intro n hn
  have hnA : NA ≤ n := le_trans (le_max_left _ _) hn
  have hnB : NB ≤ n := le_trans (le_max_right _ _) hn
  have hAclose : |A n - a| < δ := by
    simpa only [Real.dist_eq] using hNA n hnA
  have hBclose : |B n k - b k| < δ := by
    simpa only [Real.dist_eq] using hNB n hnB
  have hAupper : A n - a < δ := (abs_lt.mp hAclose).2
  have hlimitUpper : a - b k < δ := (abs_lt.mp hlimitTail).2
  have hBupper : b k - B n k < δ := by linarith [(abs_lt.mp hBclose).1]
  have hsplit : A n - B n k =
      (A n - a) + (a - b k) + (b k - B n k) := by ring
  rw [hsplit]
  linarith [hAupper, hlimitUpper, hBupper, hδε]

/-- Local strong convergence and asymptotically uniform control of the
complementary square energy imply global strong convergence. The complements
need only have measures tending to zero; no weak convergence is required. -/
theorem edp079P5_strong_of_local_error_and_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} {v : Lp ℝ 2 μ}
    (hf : ∀ n, MemLp (f n) 2 μ)
    (A : ℕ → Set Ω) (hA : ∀ k, MeasurableSet (A k))
    (hmeasure : Tendsto (fun k => μ (A k)ᶜ) atTop (nhds 0))
    (hlocal : ∀ k, Tendsto (fun n => ∫ x in A k,
      (f n x - v x) ^ 2 ∂μ) atTop (nhds 0))
    (htail : ∀ ε > 0, ∃ K N, ∀ k ≥ K, ∀ n ≥ N,
      ∫ x in (A k)ᶜ, (f n x) ^ 2 ∂μ < ε) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (nhds v) := by
  have hvTail : Tendsto (fun k => ∫ x in (A k)ᶜ, (v x) ^ 2 ∂μ)
      atTop (nhds 0) :=
    (Lp.memLp v).integrable_sq.tendsto_setIntegral_nhds_zero hmeasure
  have herror : Tendsto (fun n => ∫ x, (f n x - v x) ^ 2 ∂μ)
      atTop (nhds 0) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    have hε8 : 0 < ε / 8 := by positivity
    obtain ⟨K, N, htail'⟩ := htail (ε / 8) hε8
    obtain ⟨Kv, hKv⟩ := Metric.tendsto_atTop.mp hvTail (ε / 8) hε8
    let k := max K Kv
    have hkK : K ≤ k := le_max_left _ _
    have hkv : Kv ≤ k := le_max_right _ _
    have hvsmall : (∫ x in (A k)ᶜ, (v x) ^ 2 ∂μ) < ε / 8 := by
      have h := hKv k hkv
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (integral_nonneg fun _ => sq_nonneg _)] at h
      exact h
    obtain ⟨Nlocal, hNlocal⟩ := Metric.tendsto_atTop.mp (hlocal k) (ε / 4) (by positivity)
    refine ⟨max N Nlocal, ?_⟩
    intro n hn
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hnlocal : Nlocal ≤ n := le_trans (le_max_right _ _) hn
    have hlocal' : (∫ x in A k, (f n x - v x) ^ 2 ∂μ) < ε / 4 := by
      have h := hNlocal n hnlocal
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (integral_nonneg fun _ => sq_nonneg _)] at h
      exact h
    have ht := htail' k hkK n hnN
    have hcomp :
        (∫ x in (A k)ᶜ, (f n x - v x) ^ 2 ∂μ) ≤
          2 * (∫ x in (A k)ᶜ, (f n x) ^ 2 ∂μ) +
            2 * (∫ x in (A k)ᶜ, (v x) ^ 2 ∂μ) := by
      have hi := ((hf n).sub (Lp.memLp v)).integrable_sq
      have hf2 := (hf n).integrable_sq
      have hv2 := (Lp.memLp v).integrable_sq
      have hbound :
          (∫ x in (A k)ᶜ, (f n x - v x) ^ 2 ∂μ) ≤
            ∫ x in (A k)ᶜ, (2 * (f n x) ^ 2 + 2 * (v x) ^ 2) ∂μ :=
        integral_mono_ae hi.integrableOn
          ((hf2.const_mul 2).add (hv2.const_mul 2)).integrableOn
          (.of_forall fun x => by
            change (f n x - v x) ^ 2 ≤ 2 * (f n x) ^ 2 + 2 * (v x) ^ 2
            nlinarith [sq_nonneg (f n x + v x)])
      rw [integral_add (hf2.const_mul 2).integrableOn
          (hv2.const_mul 2).integrableOn, integral_const_mul, integral_const_mul] at hbound
      exact hbound
    have hsplit := integral_add_compl (hA k)
      (((hf n).sub (Lp.memLp v)).integrable_sq)
    simp only [Pi.sub_apply] at hsplit
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (integral_nonneg fun _ => sq_nonneg _)]
    linarith
  apply (tendsto_iff_dist_tendsto_zero).2
  have hsqrt := herror.sqrt
  simp only [Real.sqrt_zero] at hsqrt
  convert hsqrt using 1
  ext n
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg ((hf n).toLp (f n) - v))]
  congr 1
  have hnorm : ‖(hf n).toLp (f n) - v‖ ^ 2 =
      ‖((hf n).sub (Lp.memLp v)).toLp (fun x => f n x - v x)‖ ^ 2 := by
    change ‖(hf n).toLp (f n) - v‖ ^ 2 =
      ‖((hf n).sub (Lp.memLp v)).toLp (f n - (v : Ω → ℝ))‖ ^ 2
    rw [MemLp.toLp_sub (hf n) (Lp.memLp v), Lp.toLp_coeFn]
  rw [hnorm, edp079_memLp_norm_sq_integral]

/-- Global strong convergence makes the square energy uniformly small on
every sufficiently small complementary set, eventually in the sequence. -/
theorem edp079P5_tail_of_strong
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} {v : Lp ℝ 2 μ}
    (hf : ∀ n, MemLp (f n) 2 μ) (A : ℕ → Set Ω)
    (hmeasure : Tendsto (fun k => μ (A k)ᶜ) atTop (nhds 0))
    (hstrong : Tendsto (fun n => (hf n).toLp (f n)) atTop (nhds v)) :
    ∀ ε > 0, ∃ K N, ∀ k ≥ K, ∀ n ≥ N,
      ∫ x in (A k)ᶜ, (f n x) ^ 2 ∂μ < ε := by
  have hvTail := (Lp.memLp v).integrable_sq.tendsto_setIntegral_nhds_zero hmeasure
  have hnorm (n : ℕ) :
      ‖(hf n).toLp (f n) - v‖ ^ 2 = ∫ x, (f n x - v x) ^ 2 ∂μ := by
    have heq : ‖(hf n).toLp (f n) - v‖ ^ 2 =
        ‖((hf n).sub (Lp.memLp v)).toLp (fun x => f n x - v x)‖ ^ 2 := by
      change ‖(hf n).toLp (f n) - v‖ ^ 2 =
        ‖((hf n).sub (Lp.memLp v)).toLp (f n - (v : Ω → ℝ))‖ ^ 2
      rw [MemLp.toLp_sub (hf n) (Lp.memLp v), Lp.toLp_coeFn]
    rw [heq, edp079_memLp_norm_sq_integral]
  have herror : Tendsto (fun n => ∫ x, (f n x - v x) ^ 2 ∂μ)
      atTop (nhds 0) := by
    have h := (tendsto_iff_dist_tendsto_zero.1 hstrong).pow 2
    simpa only [dist_eq_norm, hnorm, zero_pow (by decide : 2 ≠ 0)] using h
  intro ε hε
  have hε8 : 0 < ε / 8 := by positivity
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hvTail (ε / 8) hε8
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp herror (ε / 8) hε8
  refine ⟨K, N, ?_⟩
  intro k hk n hn
  have hvsmall : (∫ x in (A k)ᶜ, (v x) ^ 2 ∂μ) < ε / 8 := by
    have h := hK k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (integral_nonneg fun _ => sq_nonneg _)] at h
    exact h
  have hesmall : (∫ x, (f n x - v x) ^ 2 ∂μ) < ε / 8 := by
    have h := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (integral_nonneg fun _ => sq_nonneg _)] at h
    exact h
  have hi := ((hf n).sub (Lp.memLp v)).integrable_sq
  simp only [Pi.sub_apply] at hi
  have hv2 := (Lp.memLp v).integrable_sq
  have hf2 := (hf n).integrable_sq
  have hbound :
      (∫ x in (A k)ᶜ, (f n x) ^ 2 ∂μ) ≤
        ∫ x in (A k)ᶜ, (2 * (f n x - v x) ^ 2 + 2 * (v x) ^ 2) ∂μ :=
    integral_mono_ae hf2.integrableOn
      ((hi.const_mul 2).add (hv2.const_mul 2)).integrableOn
      (.of_forall fun x => by
        change (f n x) ^ 2 ≤ 2 * (f n x - v x) ^ 2 + 2 * (v x) ^ 2
        nlinarith [sq_nonneg (f n x - 2 * v x)])
  rw [integral_add (hi.const_mul 2).integrableOn
    (hv2.const_mul 2).integrableOn, integral_const_mul, integral_const_mul] at hbound
  have hsub := setIntegral_le_integral (s := (A k)ᶜ) hi
    (.of_forall fun x => sq_nonneg (f n x - v x))
  linarith

/-- Finite initial indices do not affect uniform smallness on sets whose
measures vanish: their square integrals are absolutely continuous. -/
theorem edp079P5_tail_all_of_asymptotic
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} (hf : ∀ n, MemLp (f n) 2 μ)
    (A : ℕ → Set Ω)
    (hmeasure : Tendsto (fun k => μ (A k)ᶜ) atTop (nhds 0))
    (htail : ∀ ε > 0, ∃ K N, ∀ k ≥ K, ∀ n ≥ N,
      ∫ x in (A k)ᶜ, (f n x) ^ 2 ∂μ < ε) :
    ∀ ε > 0, ∃ K, ∀ k ≥ K, ∀ n,
      ∫ x in (A k)ᶜ, (f n x) ^ 2 ∂μ < ε := by
  intro ε hε
  obtain ⟨K, N, htail'⟩ := htail ε hε
  have hfinite : ∀ᶠ k : ℕ in atTop, ∀ n ∈ {n : ℕ | n < N},
      ∫ x in (A k)ᶜ, (f n x) ^ 2 ∂μ < ε := by
    apply (Filter.eventually_all_finite (Set.finite_lt_nat N)).2
    intro n _
    have h := (hf n).integrable_sq.tendsto_setIntegral_nhds_zero hmeasure
    exact h.eventually (Iio_mem_nhds hε)
  obtain ⟨Kfinite, hKfinite⟩ := Filter.eventually_atTop.1 hfinite
  refine ⟨max K Kfinite, ?_⟩
  intro k hk n
  by_cases hn : n < N
  · exact hKfinite k (le_trans (le_max_right _ _) hk) n hn
  · exact htail' k (le_trans (le_max_left _ _) hk) n (Nat.le_of_not_gt hn)

/-- An upper bound on the limiting Galerkin viscous square by the weak-limit
square forces exact H2 recovery and strong convergence on the modal indices. -/
theorem edp079P5_modal_velocityX_strong_of_square_upper_bound
    {L T ρ ν γ ε κ c : ℝ} (hL : 0 < L)
    (F : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n)
    {Vprime : ℝ → ℝ} {u₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    {A : ℝ}
    (hsq : Tendsto (fun j => ∫ z,
      (edp079P4VelocityXField F a (s j) z) ^ 2
        ∂edp079P3SpacetimeMeasure T L) atTop (nhds A))
    (hupper : A ≤ ∫ z, q z ^ 2 ∂edp079P3SpacetimeMeasure T L) :
    Tendsto (fun j => (edp079P4_velocityX_mem F a T (s j)).toLp
      (edp079P4VelocityXField F a (s j))) atTop (nhds q) := by
  have hdefect := edp079P5_modal_velocityX_defect_limit hL F a M hsq
  have hnonneg : 0 ≤ A - ∫ z, q z ^ 2 ∂edp079P3SpacetimeMeasure T L := by
    apply le_of_tendsto_of_tendsto'
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0))
      hdefect
    intro j
    exact integral_nonneg fun _ => sq_nonneg _
  have hA : A = ∫ z, q z ^ 2 ∂edp079P3SpacetimeMeasure T L :=
    le_antisymm hupper (sub_nonneg.mp hnonneg)
  exact edp079P5_strong_of_weak_and_square_convergence
    (fun j => edp079P4_velocityX_mem F a T (s j)) M.velocityX
    (by simpa only [hA] using hsq)

/-- Poincaré transfers strong convergence of the viscous derivative to the
velocity on the same Galerkin indices. -/
theorem edp079P5_velocity_strong_of_velocityX_strong
    {L T : ℝ} (hL : 0 ≤ L)
    (F : EDP079SpectralEigenGalerkinFamily L) (a : ∀ n, EDP079GalerkinTrajectory n)
    (s : ℕ → ℕ) (v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hv : EDP079P4WeakLimit (edp079P3SpacetimeMeasure T L)
      (fun j => edp079P4VelocityField F a (s j)) v)
    (hq : Tendsto (fun j =>
      (edp079P4_velocityX_mem F a T (s j)).toLp
        (edp079P4VelocityXField F a (s j))) atTop (nhds q)) :
    Tendsto (fun j =>
      (edp079P4_velocity_mem F a T (s j)).toLp
        (edp079P4VelocityField F a (s j))) atTop (nhds v) := by
  let V : ℕ → Lp ℝ 2 (edp079P3SpacetimeMeasure T L) := fun j =>
    (edp079P4_velocity_mem F a T (s j)).toLp (edp079P4VelocityField F a (s j))
  let Q : ℕ → Lp ℝ 2 (edp079P3SpacetimeMeasure T L) := fun j =>
    (edp079P4_velocityX_mem F a T (s j)).toLp (edp079P4VelocityXField F a (s j))
  have hdist (n m : ℕ) : dist (V n) (V m) ≤ L * dist (Q n) (Q m) := by
    apply edp079P3_poincare_difference hL
      (fun j => edp079P4_velocity_mem F a T (s j))
      (fun j => edp079P4_velocityX_mem F a T (s j))
    · intro j t
      exact edp079GalerkinApproximationX_continuousOn
        (F.finite (s j)).toEDP079IntervalIndependentGalerkinFamily ((a (s j)).dVelocity t)
    · intro j t x
      change HasDerivAt
        (fun y : ℝ => ∑ i : Fin (s j),
          (a (s j)).dVelocity t i * ((F.finite (s j)).mode i).phi y)
        (∑ i : Fin (s j),
          (a (s j)).dVelocity t i * ((F.finite (s j)).mode i).phix x) x
      exact HasDerivAt.fun_sum fun i _ =>
        (((F.finite (s j)).mode i).hasDerivAt_phi x).const_mul ((a (s j)).dVelocity t i)
    · intro j t
      exact edp079GalerkinApproximation_zero_left
        (F.finite (s j)).toGalerkinFamily ((a (s j)).dVelocity t)
  have hc : CauchySeq V := by
    have hqc : CauchySeq Q := hq.cauchySeq
    rw [cauchySeq_iff_tendsto_dist_atTop_0] at hqc ⊢
    exact squeeze_zero (fun _ => dist_nonneg) (fun i => hdist i.1 i.2)
      (by simpa only [mul_zero] using hqc.const_mul L)
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
  have hyweak := EDP079P4WeakLimit.of_strong
    (fun j => edp079P4_velocity_mem F a T (s j)) hy
  have hpair := tendsto_nhds_unique
    (hv ((v - y : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)) : ℝ × ℝ → ℝ)
      (Lp.memLp (v - y)))
    (hyweak ((v - y : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)) : ℝ × ℝ → ℝ)
      (Lp.memLp (v - y)))
  have hinner : ⟪v, v - y⟫_ℝ = ⟪y, v - y⟫_ℝ := by
    simpa only [L2.inner_def, Real.inner_apply] using hpair
  have hzero : ⟪v - y, v - y⟫_ℝ = 0 := by rw [inner_sub_left, hinner, sub_self]
  have heq : y = v := (sub_eq_zero.mp (inner_self_eq_zero.mp hzero)).symm
  simpa only [heq] using hy

/-- A limsup bound for the viscous squares recovers both the viscous field
and, by Poincare, the velocity on the same Galerkin subsequence. -/
theorem edp079P5_modal_velocity_pair_strong_of_square_limsup
    {L T ρ ν γ ε κ c : ℝ} (hL : 0 < L)
    (F : EDP079SpectralEigenGalerkinFamily L) (a : ∀ n, EDP079GalerkinTrajectory n)
    {Vprime : ℝ → ℝ} {u₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (hupper : ∀ δ > 0, ∀ᶠ j : ℕ in atTop,
      ∫ z, edp079P4VelocityXField F a (s j) z ^ 2
        ∂edp079P3SpacetimeMeasure T L ≤
      ∫ z, q z ^ 2 ∂edp079P3SpacetimeMeasure T L + δ) :
    Tendsto (fun j =>
      (edp079P4_velocityX_mem F a T (s j)).toLp
        (edp079P4VelocityXField F a (s j))) atTop (nhds q) ∧
    Tendsto (fun j =>
      (edp079P4_velocity_mem F a T (s j)).toLp
        (edp079P4VelocityField F a (s j))) atTop (nhds v) := by
  have hq := edp079P5_strong_of_weak_and_square_upper_bound
    (fun j => edp079P4_velocityX_mem F a T (s j)) M.velocityX hupper
  exact ⟨hq, edp079P5_velocity_strong_of_velocityX_strong
    hL.le F a s v q M.velocity hq⟩

/-- Recovery of the kinetic and viscous squares suffices for the exact
weighted energy balance; their recovery is an explicit hypothesis. -/
theorem edp079_limit_energy_equality_of_square_recovery
    {L T ρ ν γ ε κ c B K E₀ : ℝ} (hL : 0 < L) (hT : 0 ≤ T) (hρ : 0 < ρ)
    (F : EDP079SpectralEigenGalerkinFamily L) (a : ∀ n, EDP079GalerkinTrajectory n)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    (hs : ∀ n t, t ∈ Set.Icc 0 T → ∀ k : Fin n,
      edp079GalerkinTrajectoryModeResidual (F.finite n).toGalerkinFamily
        (a n) ρ ν γ ε κ c Vprime t k = 0)
    (ha : ∀ n, Continuous (a n).dAcceleration)
    (hB : ∀ n t, t ∈ Set.Icc 0 T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField F a n (t,x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc 0 T →
      (∫ x in (0 : ℝ)..L, edp079P4VelocityField F a n (t,x) ^ 2) ≤ K)
    {u₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)} {s : ℕ → ℕ}
    {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (hV : Tendsto (fun j => ∫ z, edp079P4VelocityField F a (s j) z ^ 2
        ∂edp079P3SpacetimeMeasure T L) atTop
      (nhds (∫ z, v z ^ 2 ∂edp079P3SpacetimeMeasure T L)))
    (hQ : Tendsto (fun j => ∫ z, edp079P4VelocityXField F a (s j) z ^ 2
        ∂edp079P3SpacetimeMeasure T L) atTop
      (nhds (∫ z, q z ^ 2 ∂edp079P3SpacetimeMeasure T L)))
    (hinit : Tendsto (fun j => edp079GalerkinEnergy
        (F.finite (s j)).toGalerkinFamily (a (s j)) ρ ε c P 0) atTop (nhds E₀))
    (η : EDP079P5EnergyTest T) :
    edp079P5Energy (edp079P3SpacetimeMeasure T L) (fun z => -η.eta' z.1)
        ρ ε c P u p w v +
      edp079P5DissipationWork (edp079P3SpacetimeMeasure T L)
        (fun z => η.eta z.1) ν γ κ p v q = η.eta 0 * E₀ := by
  have hvLp := edp079P5_strong_of_weak_and_square_convergence
    (fun j => edp079P4_velocity_mem F a T (s j)) M.velocity hV
  have hqLp := edp079P5_strong_of_weak_and_square_convergence
    (fun j => edp079P4_velocityX_mem F a T (s j)) M.velocityX hQ
  have hv := EDP079P4StrongLimit.of_Lp hvLp
    (fun j => (edp079P4_velocity_mem F a T (s j)).coeFn_toLp) EventuallyEq.rfl
  have hq := EDP079P4StrongLimit.of_Lp hqLp
    (fun j => (edp079P4_velocityX_mem F a T (s j)).coeFn_toLp) EventuallyEq.rfl
  exact edp079_limit_energy_equality_on_interval F a hL hT hρ hP hVp hs ha hB hK M hv hq hinit η

/-- A one-sided bound on the limiting viscous squares is enough to close
the full weighted energy identity: weak convergence supplies the lower
bound, while Poincare transfers viscous recovery to the velocity. -/
theorem edp079_limit_energy_equality_of_square_limsup
    {L T ρ ν γ ε κ c B K E₀ : ℝ} (hL : 0 < L) (hT : 0 ≤ T) (hρ : 0 < ρ)
    (F : EDP079SpectralEigenGalerkinFamily L) (a : ∀ n, EDP079GalerkinTrajectory n)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    (hs : ∀ n t, t ∈ Set.Icc 0 T → ∀ k : Fin n,
      edp079GalerkinTrajectoryModeResidual (F.finite n).toGalerkinFamily
        (a n) ρ ν γ ε κ c Vprime t k = 0)
    (ha : ∀ n, Continuous (a n).dAcceleration)
    (hB : ∀ n t, t ∈ Set.Icc 0 T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField F a n (t,x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc 0 T →
      (∫ x in (0 : ℝ)..L, edp079P4VelocityField F a n (t,x) ^ 2) ≤ K)
    {u₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)} {s : ℕ → ℕ}
    {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (hupper : ∀ δ > 0, ∀ᶠ j : ℕ in atTop,
      ∫ z, edp079P4VelocityXField F a (s j) z ^ 2
        ∂edp079P3SpacetimeMeasure T L ≤
      ∫ z, q z ^ 2 ∂edp079P3SpacetimeMeasure T L + δ)
    (hinit : Tendsto (fun j => edp079GalerkinEnergy
        (F.finite (s j)).toGalerkinFamily (a (s j)) ρ ε c P 0) atTop (nhds E₀))
    (η : EDP079P5EnergyTest T) :
    edp079P5Energy (edp079P3SpacetimeMeasure T L) (fun z => -η.eta' z.1)
        ρ ε c P u p w v +
      edp079P5DissipationWork (edp079P3SpacetimeMeasure T L)
        (fun z => η.eta z.1) ν γ κ p v q = η.eta 0 * E₀ := by
  have hpair := edp079P5_modal_velocity_pair_strong_of_square_limsup
    hL F a M hupper
  have hv := EDP079P4StrongLimit.of_Lp hpair.2
    (fun j => (edp079P4_velocity_mem F a T (s j)).coeFn_toLp) EventuallyEq.rfl
  have hq := EDP079P4StrongLimit.of_Lp hpair.1
    (fun j => (edp079P4_velocityX_mem F a T (s j)).coeFn_toLp) EventuallyEq.rfl
  exact edp079_limit_energy_equality_on_interval F a hL hT hρ hP hVp
    hs ha hB hK M hv hq hinit η

/-- Under clamped boundary conditions, recovery of the viscous square alone
implies the exact weighted energy balance. -/
theorem edp079_limit_energy_equality_of_viscous_square_recovery
    {L T ρ ν γ ε κ c B K E₀ : ℝ} (hL : 0 < L) (hT : 0 ≤ T) (hρ : 0 < ρ)
    (F : EDP079SpectralEigenGalerkinFamily L) (a : ∀ n, EDP079GalerkinTrajectory n)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    (hs : ∀ n t, t ∈ Set.Icc 0 T → ∀ k : Fin n,
      edp079GalerkinTrajectoryModeResidual (F.finite n).toGalerkinFamily
        (a n) ρ ν γ ε κ c Vprime t k = 0)
    (ha : ∀ n, Continuous (a n).dAcceleration)
    (hB : ∀ n t, t ∈ Set.Icc 0 T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField F a n (t,x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc 0 T →
      (∫ x in (0 : ℝ)..L, edp079P4VelocityField F a n (t,x) ^ 2) ≤ K)
    {u₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)} {s : ℕ → ℕ}
    {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (hQ : Tendsto (fun j => ∫ z, edp079P4VelocityXField F a (s j) z ^ 2
        ∂edp079P3SpacetimeMeasure T L) atTop
      (nhds (∫ z, q z ^ 2 ∂edp079P3SpacetimeMeasure T L)))
    (hinit : Tendsto (fun j => edp079GalerkinEnergy
        (F.finite (s j)).toGalerkinFamily (a (s j)) ρ ε c P 0) atTop (nhds E₀))
    (η : EDP079P5EnergyTest T) :
    edp079P5Energy (edp079P3SpacetimeMeasure T L) (fun z => -η.eta' z.1)
        ρ ε c P u p w v +
      edp079P5DissipationWork (edp079P3SpacetimeMeasure T L)
        (fun z => η.eta z.1) ν γ κ p v q = η.eta 0 * E₀ := by
  have hqLp := edp079P5_strong_of_weak_and_square_convergence
    (fun j => edp079P4_velocityX_mem F a T (s j)) M.velocityX hQ
  have hvLp := edp079P5_velocity_strong_of_velocityX_strong hL.le F a s v q M.velocity hqLp
  have hv := EDP079P4StrongLimit.of_Lp hvLp
    (fun j => (edp079P4_velocity_mem F a T (s j)).coeFn_toLp) EventuallyEq.rfl
  have hq := EDP079P4StrongLimit.of_Lp hqLp
    (fun j => (edp079P4_velocityX_mem F a T (s j)).coeFn_toLp) EventuallyEq.rfl
  exact edp079_limit_energy_equality_on_interval F a hL hT hρ hP hVp hs ha hB hK M hv hq hinit η

/-- Recovery of the combined nonnegative dissipation implies recovery of
the viscous square whenever viscosity is strictly positive. -/
theorem edp079P5_viscous_square_of_combined_recovery
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : ℕ → Ω → ℝ} {q v : Lp ℝ 2 μ} {ν γ : ℝ}
    (hν : 0 < ν) (hγ : 0 ≤ γ)
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : ∀ n, MemLp (g n) 2 μ)
    (hq : EDP079P4WeakLimit μ f q) (hv : EDP079P4WeakLimit μ g v)
    (hcombined : Tendsto (fun n => ν * ∫ z, f n z ^ 2 ∂μ +
      γ * ∫ z, g n z ^ 2 ∂μ) atTop
      (nhds (ν * ∫ z, q z ^ 2 ∂μ + γ * ∫ z, v z ^ 2 ∂μ))) :
    Tendsto (fun n => ∫ z, f n z ^ 2 ∂μ) atTop
      (nhds (∫ z, q z ^ 2 ∂μ)) := by
  obtain ⟨mq, hmq, hqle⟩ := edp079P5_weighted_square_minorant hf hq
    (memLp_top_const (μ := μ) (1 : ℝ)) (.of_forall fun _ => zero_le_one)
  obtain ⟨mv, hmv, hvle⟩ := edp079P5_weighted_square_minorant hg hv
    (memLp_top_const (μ := μ) (1 : ℝ)) (.of_forall fun _ => zero_le_one)
  simp only [one_mul] at hmq hqle hmv hvle
  have hu := (hcombined.sub (hmv.const_mul γ)).div_const ν
  have heq : (ν * (∫ z, q z ^ 2 ∂μ) + γ * (∫ z, v z ^ 2 ∂μ) -
      γ * (∫ z, v z ^ 2 ∂μ)) / ν = ∫ z, q z ^ 2 ∂μ := by
    field_simp
    ring
  rw [heq] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmq hu
    (.of_forall hqle) (.of_forall fun n => ?_)
  apply (le_div_iff₀ hν).2
  nlinarith [mul_le_mul_of_nonneg_left (hvle n) hγ]

/-- On clamped Galerkin sequences, total dissipation recovery is equivalent
to viscous-square recovery when viscosity is positive and drag nonnegative. -/
theorem edp079P5_combined_dissipation_recovery_iff
    {L T ν γ : ℝ} (hL : 0 ≤ L) (hν : 0 < ν) (hγ : 0 ≤ γ)
    (F : EDP079SpectralEigenGalerkinFamily L) (a : ∀ n, EDP079GalerkinTrajectory n)
    (s : ℕ → ℕ) (v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hv : EDP079P4WeakLimit (edp079P3SpacetimeMeasure T L)
      (fun j => edp079P4VelocityField F a (s j)) v)
    (hq : EDP079P4WeakLimit (edp079P3SpacetimeMeasure T L)
      (fun j => edp079P4VelocityXField F a (s j)) q) :
    Tendsto (fun j =>
      ν * ∫ z, edp079P4VelocityXField F a (s j) z ^ 2
        ∂edp079P3SpacetimeMeasure T L +
      γ * ∫ z, edp079P4VelocityField F a (s j) z ^ 2
        ∂edp079P3SpacetimeMeasure T L) atTop
      (nhds (ν * ∫ z, q z ^ 2 ∂edp079P3SpacetimeMeasure T L +
        γ * ∫ z, v z ^ 2 ∂edp079P3SpacetimeMeasure T L)) ↔
    Tendsto (fun j => ∫ z, edp079P4VelocityXField F a (s j) z ^ 2
      ∂edp079P3SpacetimeMeasure T L) atTop
      (nhds (∫ z, q z ^ 2 ∂edp079P3SpacetimeMeasure T L)) := by
  constructor
  · exact edp079P5_viscous_square_of_combined_recovery hν hγ
      (fun j => edp079P4_velocityX_mem F a T (s j))
      (fun j => edp079P4_velocity_mem F a T (s j)) hq hv
  · intro hQ
    have hqLp := edp079P5_strong_of_weak_and_square_convergence
      (fun j => edp079P4_velocityX_mem F a T (s j)) hq hQ
    have hvLp := edp079P5_velocity_strong_of_velocityX_strong hL F a s v q hv hqLp
    have hv2 : Tendsto (fun j => ∫ z, edp079P4VelocityField F a (s j) z ^ 2
        ∂edp079P3SpacetimeMeasure T L) atTop
        (nhds (∫ z, v z ^ 2 ∂edp079P3SpacetimeMeasure T L)) := by
      have h := hvLp.norm.pow 2
      have hvnorm := edp079_memLp_norm_sq_integral (Lp.memLp v)
      rw [Lp.toLp_coeFn] at hvnorm
      simpa only [edp079_memLp_norm_sq_integral, hvnorm] using h
    exact (hQ.const_mul ν).add (hv2.const_mul γ)

/-- Recovery of the combined viscous and drag work, under positive viscosity
and nonnegative drag, yields the weighted limiting energy equality. -/
theorem edp079_limit_energy_equality_of_combined_dissipation_recovery
    {L T ρ ν γ ε κ c B K E₀ : ℝ} (hL : 0 < L) (hT : 0 ≤ T) (hρ : 0 < ρ)
    (hν : 0 < ν) (hγ : 0 ≤ γ)
    (F : EDP079SpectralEigenGalerkinFamily L) (a : ∀ n, EDP079GalerkinTrajectory n)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    (hs : ∀ n t, t ∈ Set.Icc 0 T → ∀ k : Fin n,
      edp079GalerkinTrajectoryModeResidual (F.finite n).toGalerkinFamily
        (a n) ρ ν γ ε κ c Vprime t k = 0)
    (ha : ∀ n, Continuous (a n).dAcceleration)
    (hB : ∀ n t, t ∈ Set.Icc 0 T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField F a n (t,x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc 0 T →
      (∫ x in (0 : ℝ)..L, edp079P4VelocityField F a n (t,x) ^ 2) ≤ K)
    {u₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)} {s : ℕ → ℕ}
    {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (hD : Tendsto (fun j =>
      ν * ∫ z, edp079P4VelocityXField F a (s j) z ^ 2
        ∂edp079P3SpacetimeMeasure T L +
      γ * ∫ z, edp079P4VelocityField F a (s j) z ^ 2
        ∂edp079P3SpacetimeMeasure T L) atTop
      (nhds (ν * ∫ z, q z ^ 2 ∂edp079P3SpacetimeMeasure T L +
        γ * ∫ z, v z ^ 2 ∂edp079P3SpacetimeMeasure T L)))
    (hinit : Tendsto (fun j => edp079GalerkinEnergy
        (F.finite (s j)).toGalerkinFamily (a (s j)) ρ ε c P 0) atTop (nhds E₀))
    (η : EDP079P5EnergyTest T) :
    edp079P5Energy (edp079P3SpacetimeMeasure T L) (fun z => -η.eta' z.1)
        ρ ε c P u p w v +
      edp079P5DissipationWork (edp079P3SpacetimeMeasure T L)
        (fun z => η.eta z.1) ν γ κ p v q = η.eta 0 * E₀ := by
  have hQ := edp079P5_viscous_square_of_combined_recovery hν hγ
    (fun j => edp079P4_velocityX_mem F a T (s j))
    (fun j => edp079P4_velocity_mem F a T (s j)) M.velocityX M.velocity hD
  exact edp079_limit_energy_equality_of_viscous_square_recovery hL hT hρ
    F a hP hVp hs ha hB hK M hQ hinit η

/-- Recovery with a nonnegative weight implies local squared-error recovery
where that weight is bounded below by a positive constant. -/
theorem edp079P5_local_error_of_weighted_square_recovery
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} {v : Lp ℝ 2 μ} {b : Ω → ℝ} {A : Set Ω} {δ : ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hv : EDP079P4WeakLimit μ f v)
    (hb : MemLp b ⊤ μ) (hbpos : ∀ᵐ z ∂μ, 0 ≤ b z)
    (hδ : 0 < δ) (hA : ∀ᵐ z ∂μ.restrict A, δ ≤ b z)
    (hsq : Tendsto (fun n => ∫ z, b z * f n z ^ 2 ∂μ) atTop
      (nhds (∫ z, b z * v z ^ 2 ∂μ))) :
    Tendsto (fun n => ∫ z in A, (f n z - v z) ^ 2 ∂μ) atTop (nhds 0) := by
  have hdefect := (edp079P5_weighted_square_defect_iff hf hv hb).1 hsq
  have hbound (n : ℕ) :
      (∫ z in A, (f n z - v z) ^ 2 ∂μ) ≤
        (∫ z, b z * (f n z - v z) ^ 2 ∂μ) / δ := by
    have hs : Integrable (fun z => (f n z - v z) ^ 2) μ :=
      ((hf n).sub (Lp.memLp v)).integrable_sq
    have hw : Integrable (fun z => b z * (f n z - v z) ^ 2) μ :=
      hb.integrable_mul (memLp_one_iff_integrable.2 hs)
    have h₁ : (∫ z in A, δ * (f n z - v z) ^ 2 ∂μ) ≤
        ∫ z in A, b z * (f n z - v z) ^ 2 ∂μ := by
      apply integral_mono_ae (hs.const_mul δ).integrableOn hw.integrableOn
      filter_upwards [hA] with z hz
      exact mul_le_mul_of_nonneg_right hz (sq_nonneg _)
    have h₂ := setIntegral_le_integral (s := A) hw
      (hbpos.mono fun z hz => mul_nonneg hz (sq_nonneg _))
    rw [integral_const_mul] at h₁
    apply (le_div_iff₀ hδ).2
    nlinarith
  exact squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _)
    hbound (by simpa using hdefect.div_const δ)

/-- Exact balance with weight `T-t` eliminates the viscous defect on every
strictly earlier time interval. -/
theorem edp079P5_local_viscous_error_of_energy_equality
    {L T T' ρ ν γ ε κ c B K E₀ : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    (hT' : T' < T) (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ)
    (F : EDP079SpectralEigenGalerkinFamily L) (a : ∀ n, EDP079GalerkinTrajectory n)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    (hs : ∀ n t, t ∈ Set.Icc 0 T → ∀ k : Fin n,
      edp079GalerkinTrajectoryModeResidual (F.finite n).toGalerkinFamily
        (a n) ρ ν γ ε κ c Vprime t k = 0)
    (ha : ∀ n, Continuous (a n).dAcceleration)
    (hB : ∀ n t, t ∈ Set.Icc 0 T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField F a n (t,x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc 0 T →
      (∫ x in (0 : ℝ)..L, edp079P4VelocityField F a n (t,x) ^ 2) ≤ K)
    {u₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)} {s : ℕ → ℕ}
    {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (hinit : Tendsto (fun j => edp079GalerkinEnergy
        (F.finite (s j)).toGalerkinFamily (a (s j)) ρ ε c P 0) atTop (nhds E₀))
    (heq : let η : EDP079P5EnergyTest T :=
        edp079P5EnergyTestOfWeight (fun _ => 1) continuous_const (fun _ _ => zero_le_one)
      edp079P5Energy (edp079P3SpacetimeMeasure T L) (fun z => -η.eta' z.1)
          ρ ε c P u p w v +
        edp079P5DissipationWork (edp079P3SpacetimeMeasure T L)
          (fun z => η.eta z.1) ν γ κ p v q = η.eta 0 * E₀) :
    Tendsto (fun j => ∫ z in Prod.fst ⁻¹' Set.Icc (0 : ℝ) T',
      (edp079P4VelocityXField F a (s j) z - q z) ^ 2
        ∂edp079P3SpacetimeMeasure T L) atTop (nhds 0) := by
  let η : EDP079P5EnergyTest T :=
    edp079P5EnergyTestOfWeight (fun _ => 1) continuous_const (fun _ _ => zero_le_one)
  let μ := edp079P3SpacetimeMeasure T L
  let A : Set (ℝ × ℝ) := Prod.fst ⁻¹' Set.Icc (0 : ℝ) T'
  have hb : MemLp (fun z : ℝ × ℝ => η.eta z.1) ⊤ μ :=
    (edp079P4_interval_memLp η.hc ⊤).comp_fst (edp079P4SpaceMeasure L)
  have hbpos : ∀ᵐ z ∂μ, 0 ≤ η.eta z.1 := by
    have hbox : ∀ᵐ z ∂μ, z ∈ Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) L := by
      dsimp [μ, edp079P3SpacetimeMeasure]
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
    exact hbox.mono fun z hz => η.nonneg z.1 hz.1
  have hA : ∀ᵐ z ∂μ.restrict A, T - T' ≤ η.eta z.1 := by
    filter_upwards [ae_restrict_mem (μ := μ) (measurable_fst measurableSet_Icc)] with z hz
    change z.1 ∈ Set.Icc (0 : ℝ) T' at hz
    simp only [η, edp079P5EnergyTestOfWeight, intervalIntegral.integral_const,
      smul_eq_mul, mul_one]
    linarith [hz.2]
  have hsq := edp079P5_weighted_viscous_recovery_of_energy_equality F a hL hT hρ hν hγ
    hP hVp hs ha hB hK M hinit η heq
  exact edp079P5_local_error_of_weighted_square_recovery
    (fun j => edp079P4_velocityX_mem F a T (s j)) M.velocityX hb hbpos
    (sub_pos.2 hT') hA hsq

theorem edp079P5_rect_restrict {L T T' : ℝ} (hT : T' ≤ T) :
    edp079P3SpacetimeMeasure T' L =
      (edp079P3SpacetimeMeasure T L).restrict
        (Prod.fst ⁻¹' Set.Icc (0 : ℝ) T') := by
  unfold edp079P3SpacetimeMeasure
  rw [Measure.prod_restrict, Measure.prod_restrict,
    Measure.restrict_restrict (measurable_fst measurableSet_Icc)]
  congr 1
  ext ⟨t, x⟩
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_Icc]
  constructor
  · rintro ⟨ht, hx⟩
    exact ⟨ht, ⟨ht.1, ht.2.trans hT⟩, hx⟩
  · rintro ⟨ht, _, hx⟩
    exact ⟨ht, hx⟩

private theorem edp079P5_weak_restrict {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Set Ω} (hA : MeasurableSet A) {f : ℕ → Ω → ℝ} {v : Lp ℝ 2 μ}
    (hv : EDP079P4WeakLimit μ f v) :
    EDP079P4WeakLimit (μ.restrict A) f ((Lp.memLp v).restrict A |>.toLp v) := by
  intro ψ hψ
  have hψ' : MemLp (A.indicator ψ) 2 μ :=
    (memLp_indicator_iff_restrict hA.nullMeasurableSet).2 hψ
  have h := hv (A.indicator ψ) hψ'
  have heq (g : Ω → ℝ) :
      (∫ z, g z * A.indicator ψ z ∂μ) = ∫ z in A, g z * ψ z ∂μ := by
    rw [← integral_indicator hA]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by
      by_cases hz : z ∈ A <;> simp [hz]
  simp_rw [heq] at h
  have he : (∫ z in A, v z * ψ z ∂μ) =
      ∫ z in A, ((Lp.memLp v).restrict A |>.toLp v) z * ψ z ∂μ := by
    apply integral_congr_ae
    filter_upwards [((Lp.memLp v).restrict A).coeFn_toLp] with z hz
    rw [hz]
  simpa only [he] using h

private theorem edp079P5_strong_restrict {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Set Ω} {f : ℕ → Ω → ℝ} {v : Lp ℝ 2 μ}
    (hf : ∀ n, MemLp (f n) 2 μ)
    (h : Tendsto (fun n => ∫ z in A, (f n z - v z) ^ 2 ∂μ) atTop (nhds 0)) :
    Tendsto (fun n => ((hf n).restrict A).toLp (f n)) atTop
      (nhds (((Lp.memLp v).restrict A).toLp v)) := by
  have hsquares : Tendsto (fun n =>
      ‖((hf n).restrict A).toLp (f n) - ((Lp.memLp v).restrict A).toLp v‖ ^ 2)
      atTop (nhds 0) := by
    have heq (n : ℕ) :
        ‖((hf n).restrict A).toLp (f n) - ((Lp.memLp v).restrict A).toLp v‖ ^ 2 =
        ∫ z in A, (f n z - v z) ^ 2 ∂μ := by
      have hh := edp079_memLp_norm_sq_integral (((hf n).restrict A).sub ((Lp.memLp v).restrict A))
      change ‖(((hf n).restrict A).sub ((Lp.memLp v).restrict A)).toLp
        (f n - (v : Ω → ℝ))‖ ^ 2 = _ at hh
      rw [MemLp.toLp_sub] at hh
      exact hh
    simpa only [heq] using h
  have hnorm := hsquares.sqrt
  simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at hnorm
  exact tendsto_iff_norm_sub_tendsto_zero.2 hnorm

private theorem edp079P5_transfer_weak_restrict {Ω : Type*} [MeasurableSpace Ω]
    {μ μ' : Measure Ω} {A : Set Ω} (hμ : μ' = μ.restrict A)
    {f : ℕ → Ω → ℝ} {v : Lp ℝ 2 μ}
    (hA : MeasurableSet A) (hv : EDP079P4WeakLimit μ f v) :
    EDP079P4WeakLimit μ' f
      (((Lp.memLp v).mono_measure (hμ.le.trans Measure.restrict_le_self)).toLp v) := by
  subst μ'
  exact edp079P5_weak_restrict hA hv

private theorem edp079P5_transfer_strong_restrict {Ω : Type*} [MeasurableSpace Ω]
    {μ μ' : Measure Ω} {A : Set Ω} (hμ : μ' = μ.restrict A)
    {f : ℕ → Ω → ℝ} {v : Lp ℝ 2 μ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hf' : ∀ n, MemLp (f n) 2 μ')
    (h : Tendsto (fun n => ∫ z in A, (f n z - v z) ^ 2 ∂μ) atTop (nhds 0)) :
    Tendsto (fun n => (hf' n).toLp (f n)) atTop
      (nhds (((Lp.memLp v).mono_measure (hμ.le.trans Measure.restrict_le_self)).toLp v)) := by
  subst μ'
  exact edp079P5_strong_restrict hf h

/-- Local H2 recovery for the velocity gradient transfers to the velocity
on the same indices and every interior cylinder. -/
theorem edp079P5_local_velocity_of_viscous_error
    {L T T' : ℝ} (hL : 0 ≤ L) (hT' : T' ≤ T)
    (F : EDP079SpectralEigenGalerkinFamily L) (a : ∀ n, EDP079GalerkinTrajectory n)
    (s : ℕ → ℕ) (v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hv : EDP079P4WeakLimit (edp079P3SpacetimeMeasure T L)
      (fun j => edp079P4VelocityField F a (s j)) v)
    (hq : Tendsto (fun j =>
      ∫ z in Prod.fst ⁻¹' Set.Icc (0 : ℝ) T',
        (edp079P4VelocityXField F a (s j) z - q z) ^ 2
          ∂edp079P3SpacetimeMeasure T L) atTop (nhds 0)) :
    Tendsto (fun j =>
      ((edp079P4_velocity_mem F a T (s j)).restrict
        (Prod.fst ⁻¹' Set.Icc (0 : ℝ) T')).toLp (edp079P4VelocityField F a (s j)))
      atTop (nhds (((Lp.memLp v).restrict (Prod.fst ⁻¹' Set.Icc (0 : ℝ) T')).toLp v)) := by
  let A : Set (ℝ × ℝ) := Prod.fst ⁻¹' Set.Icc (0 : ℝ) T'
  have hμ : edp079P3SpacetimeMeasure T' L =
      (edp079P3SpacetimeMeasure T L).restrict A := edp079P5_rect_restrict hT'
  have hle : edp079P3SpacetimeMeasure T' L ≤ edp079P3SpacetimeMeasure T L :=
    hμ.le.trans Measure.restrict_le_self
  let v' := ((Lp.memLp v).mono_measure hle).toLp v
  let q' := ((Lp.memLp q).mono_measure hle).toLp q
  have hvT : EDP079P4WeakLimit (edp079P3SpacetimeMeasure T' L)
      (fun j => edp079P4VelocityField F a (s j)) v' := by
    dsimp only [v']
    exact edp079P5_transfer_weak_restrict hμ (measurable_fst measurableSet_Icc) hv
  have hqT : Tendsto (fun j =>
      (edp079P4_velocityX_mem F a T' (s j)).toLp
        (edp079P4VelocityXField F a (s j))) atTop (nhds q') := by
    dsimp only [q']
    exact edp079P5_transfer_strong_restrict hμ
      (fun j => edp079P4_velocityX_mem F a T (s j))
      (fun j => edp079P4_velocityX_mem F a T' (s j)) hq
  have h := edp079P5_velocity_strong_of_velocityX_strong hL F a s v' q' hvT hqT
  have htransfer : ∀ (μ' : Measure (ℝ × ℝ)) (he : μ' = (edp079P3SpacetimeMeasure T L).restrict A)
      (hm : ∀ j, MemLp (edp079P4VelocityField F a (s j)) 2 μ'),
      Tendsto (fun j => (hm j).toLp (edp079P4VelocityField F a (s j))) atTop
        (nhds (((Lp.memLp v).mono_measure (he.le.trans Measure.restrict_le_self)).toLp v)) →
      Tendsto (fun j => ((edp079P4_velocity_mem F a T (s j)).restrict A).toLp
        (edp079P4VelocityField F a (s j))) atTop
        (nhds (((Lp.memLp v).restrict A).toLp v)) := by
    intro μ' he hm hh
    subst μ'
    exact hh
  exact htransfer _ hμ (fun j => edp079P4_velocity_mem F a T' (s j)) h

/-- The local velocity recovery is also expressed as vanishing kinetic
squared error on the original space-time measure. -/
theorem edp079P5_local_velocity_error_of_viscous_error
    {L T T' : ℝ} (hL : 0 ≤ L) (hT' : T' ≤ T)
    (F : EDP079SpectralEigenGalerkinFamily L) (a : ∀ n, EDP079GalerkinTrajectory n)
    (s : ℕ → ℕ) (v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hv : EDP079P4WeakLimit (edp079P3SpacetimeMeasure T L)
      (fun j => edp079P4VelocityField F a (s j)) v)
    (hq : Tendsto (fun j =>
      ∫ z in Prod.fst ⁻¹' Set.Icc (0 : ℝ) T',
        (edp079P4VelocityXField F a (s j) z - q z) ^ 2
          ∂edp079P3SpacetimeMeasure T L) atTop (nhds 0)) :
    Tendsto (fun j =>
      ∫ z in Prod.fst ⁻¹' Set.Icc (0 : ℝ) T',
        (edp079P4VelocityField F a (s j) z - v z) ^ 2
          ∂edp079P3SpacetimeMeasure T L) atTop (nhds 0) := by
  let A : Set (ℝ × ℝ) := Prod.fst ⁻¹' Set.Icc (0 : ℝ) T'
  let V := ((Lp.memLp v).restrict A).toLp v
  let Vj := fun j => ((edp079P4_velocity_mem F a T (s j)).restrict A).toLp
    (edp079P4VelocityField F a (s j))
  have h := edp079P5_local_velocity_of_viscous_error hL hT' F a s v q hv hq
  change Tendsto Vj atTop (nhds V) at h
  have hn := (tendsto_iff_norm_sub_tendsto_zero.1 h).pow 2
  have heq (j : ℕ) :
      ‖Vj j - V‖ ^ 2 =
      ∫ z in A, (edp079P4VelocityField F a (s j) z - v z) ^ 2
        ∂edp079P3SpacetimeMeasure T L := by
    have hh := edp079_memLp_norm_sq_integral
      (((edp079P4_velocity_mem F a T (s j)).restrict A).sub ((Lp.memLp v).restrict A))
    change ‖(((edp079P4_velocity_mem F a T (s j)).restrict A).sub
      ((Lp.memLp v).restrict A)).toLp
        (edp079P4VelocityField F a (s j) - (v : ℝ × ℝ → ℝ))‖ ^ 2 = _ at hh
    rw [MemLp.toLp_sub] at hh
    exact hh
  simpa [heq, A] using hn

/-- The interior weighted balance recovers both viscous and kinetic fields
locally, without a terminal-tail hypothesis. -/
theorem edp079P5_local_velocity_error_of_energy_equality
    {L T T' ρ ν γ ε κ c B K E₀ : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    (hT' : T' < T) (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ)
    (F : EDP079SpectralEigenGalerkinFamily L) (a : ∀ n, EDP079GalerkinTrajectory n)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    (hs : ∀ n t, t ∈ Set.Icc 0 T → ∀ k : Fin n,
      edp079GalerkinTrajectoryModeResidual (F.finite n).toGalerkinFamily
        (a n) ρ ν γ ε κ c Vprime t k = 0)
    (ha : ∀ n, Continuous (a n).dAcceleration)
    (hB : ∀ n t, t ∈ Set.Icc 0 T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField F a n (t,x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc 0 T →
      (∫ x in (0 : ℝ)..L, edp079P4VelocityField F a n (t,x) ^ 2) ≤ K)
    {u₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)} {s : ℕ → ℕ}
    {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (hinit : Tendsto (fun j => edp079GalerkinEnergy
        (F.finite (s j)).toGalerkinFamily (a (s j)) ρ ε c P 0) atTop (nhds E₀))
    (heq : let η : EDP079P5EnergyTest T :=
        edp079P5EnergyTestOfWeight (fun _ => 1) continuous_const (fun _ _ => zero_le_one)
      edp079P5Energy (edp079P3SpacetimeMeasure T L) (fun z => -η.eta' z.1)
          ρ ε c P u p w v +
        edp079P5DissipationWork (edp079P3SpacetimeMeasure T L)
          (fun z => η.eta z.1) ν γ κ p v q = η.eta 0 * E₀) :
    Tendsto (fun j =>
      ∫ z in Prod.fst ⁻¹' Set.Icc (0 : ℝ) T',
        (edp079P4VelocityField F a (s j) z - v z) ^ 2
          ∂edp079P3SpacetimeMeasure T L) atTop (nhds 0) :=
  edp079P5_local_velocity_error_of_viscous_error hL.le hT'.le F a s v q M.velocity
    (edp079P5_local_viscous_error_of_energy_equality hL hT hT' hρ hν hγ
      F a hP hVp hs ha hB hK M hinit heq)

/-- The finite-dimensional energy identity at a fixed time, with all
dissipation and transport terms retained. -/
theorem edp079P5_finite_pointwise_energy_balance
    {L T ρ ν γ ε κ c : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    (F : EDP079SpectralEigenGalerkinFamily L) (a : ∀ n, EDP079GalerkinTrajectory n)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    (n : ℕ)
    (hs : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ k : Fin n,
      edp079GalerkinTrajectoryModeResidual (F.finite n).toGalerkinFamily
        (a n) ρ ν γ ε κ c Vprime t k = 0)
    (ha : Continuous (a n).dAcceleration) :
    edp079GalerkinEnergy (F.finite n).toGalerkinFamily (a n) ρ ε c P T =
      edp079GalerkinEnergy (F.finite n).toGalerkinFamily (a n) ρ ε c P 0 -
        ∫ z, (ν * edp079P4VelocityXField F a n z ^ 2 +
          γ * edp079P4VelocityField F a n z ^ 2 +
          κ * (edp079P3SlopeField F a n z * edp079P4VelocityField F a n z))
            ∂edp079P3SpacetimeMeasure T L := by
  let E := edp079GalerkinEnergy (F.finite n).toGalerkinFamily (a n) ρ ε c P
  let d (z : ℝ × ℝ) := ν * edp079P4VelocityXField F a n z ^ 2 +
    γ * edp079P4VelocityField F a n z ^ 2 +
    κ * (edp079P3SlopeField F a n z * edp079P4VelocityField F a n z)
  let box := Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) L
  obtain ⟨_, hp, _, hv, hq⟩ := edp079P5_fields_continuousOn (T := T) F a hL.le n
  have hd : ContinuousOn d box := by dsimp [d]; fun_prop
  have hdi : Integrable d (edp079P3SpacetimeMeasure T L) := by
    rw [edp079P3SpacetimeMeasure, Measure.prod_restrict]
    exact hd.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have rate (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      HasDerivAt E (-(∫ x, d (t,x) ∂edp079P4SpaceMeasure L)) t := by
    have sl {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g box) :
        Integrable (fun x => g (t,x)) (edp079P4SpaceMeasure L) :=
      (hg.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hx => ⟨ht,hx⟩)).integrableOn_compact isCompact_Icc
    have hqint := sl (hq.pow 2)
    have hvint := sl (hv.pow 2)
    have hpint := sl (hp.mul hv)
    change Integrable (fun x => edp079P4VelocityXField F a n (t,x) ^ 2) _ at hqint
    change Integrable (fun x => edp079P4VelocityField F a n (t,x) ^ 2) _ at hvint
    change Integrable (fun x => edp079P3SlopeField F a n (t,x) *
      edp079P4VelocityField F a n (t,x)) _ at hpint
    have hh := edp079GalerkinEnergyIntegralPath_hasDerivAt_of_mode_residual_at t hL.le
      (F.finite n).toGalerkinFamily (a n) ρ ν γ ε κ c P Vprime hP hVp
      (hs t ht) (fun j => ((continuous_apply j).comp ha).continuousOn)
    have he : (∫ x, d (t,x) ∂edp079P4SpaceMeasure L) =
        ν * (∫ x in (0 : ℝ)..L, edp079P4VelocityXField F a n (t,x) ^ 2) +
        (γ * (∫ x in (0 : ℝ)..L, edp079P4VelocityField F a n (t,x) ^ 2) +
          κ * ∫ x in (0 : ℝ)..L,
            edp079P3SlopeField F a n (t,x) * edp079P4VelocityField F a n (t,x)) := by
      dsimp only [d]
      change (∫ x, ((fun x => ν * edp079P4VelocityXField F a n (t,x) ^ 2) +
        (fun x => γ * edp079P4VelocityField F a n (t,x) ^ 2)) x +
        κ * (edp079P3SlopeField F a n (t,x) *
          edp079P4VelocityField F a n (t,x)) ∂edp079P4SpaceMeasure L) = _
      rw [integral_add ((hqint.const_mul ν).add (hvint.const_mul γ)) (hpint.const_mul κ)]
      simp only [Pi.add_apply]
      rw [integral_add (hqint.const_mul ν) (hvint.const_mul γ)]
      simp only [integral_const_mul, intervalIntegral.integral_of_le hL.le,
        ← integral_Icc_eq_integral_Ioc, edp079P4SpaceMeasure]
      ring
    change HasDerivAt E (-(ν * (∫ x in (0 : ℝ)..L, edp079P4VelocityXField F a n (t,x) ^ 2) +
        (γ * (∫ x in (0 : ℝ)..L, edp079P4VelocityField F a n (t,x) ^ 2) +
          κ * ∫ x in (0 : ℝ)..L,
            edp079P3SlopeField F a n (t,x) * edp079P4VelocityField F a n (t,x)))) t at hh
    simpa only [he] using hh
  have hi : IntervalIntegrable (fun t => -(∫ x, d (t,x) ∂edp079P4SpaceMeasure L))
      volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2 hdi.integral_prod_left.neg
  have hi' := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => rate t (by simpa [Set.uIcc_of_le hT] using ht)) hi
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_of_le hT,
    ← integral_Icc_eq_integral_Ioc] at hi'
  have hprod := integral_prod d hdi
  dsimp only [edp079P3SpacetimeMeasure, edp079P4SpaceMeasure] at hprod hi'
  change E T = E 0 - ∫ z, d z ∂edp079P3SpacetimeMeasure T L
  rw [edp079P3SpacetimeMeasure]
  linarith

private theorem edp079P5_local_pair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Set Ω} {f g : ℕ → Ω → ℝ} {u v : Lp ℝ 2 μ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : ∀ n, MemLp (g n) 2 μ)
    (hu : Tendsto (fun n => ∫ z in A, (f n z - u z) ^ 2 ∂μ) atTop (nhds 0))
    (hv : Tendsto (fun n => ∫ z in A, (g n z - v z) ^ 2 ∂μ) atTop (nhds 0)) :
    Tendsto (fun n => ∫ z in A, f n z * g n z ∂μ) atTop
      (nhds (∫ z in A, u z * v z ∂μ)) := by
  have h := (edp079P5_strong_restrict hf hu).inner (𝕜 := ℝ) (edp079P5_strong_restrict hg hv)
  have he (n : ℕ) :
      ⟪((hf n).restrict A).toLp (f n), ((hg n).restrict A).toLp (g n)⟫_ℝ =
        ∫ z in A, f n z * g n z ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [((hf n).restrict A).coeFn_toLp, ((hg n).restrict A).coeFn_toLp] with z hz hz'
    simp only [Real.inner_apply, hz, hz']
  have he' :
      ⟪((Lp.memLp u).restrict A).toLp u, ((Lp.memLp v).restrict A).toLp v⟫_ℝ =
        ∫ z in A, u z * v z ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [((Lp.memLp u).restrict A).coeFn_toLp,
      ((Lp.memLp v).restrict A).coeFn_toLp] with z hz hz'
    simp only [Real.inner_apply, hz, hz']
  simpa only [he, he'] using h

private theorem edp079P5_local_error_of_strong {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Set Ω} {f : ℕ → Ω → ℝ} {v : Lp ℝ 2 μ}
    (hf : ∀ n, MemLp (f n) 2 μ)
    (h : Tendsto (fun n => (hf n).toLp (f n)) atTop (nhds v)) :
    Tendsto (fun n => ∫ z in A, (f n z - v z) ^ 2 ∂μ) atTop (nhds 0) := by
  have hsquares : Tendsto (fun n => ∫ z, (f n z - v z) ^ 2 ∂μ) atTop (nhds 0) := by
    have hn := (tendsto_iff_norm_sub_tendsto_zero.1 h).pow 2
    have he (n : ℕ) :
        ‖(hf n).toLp (f n) - v‖ ^ 2 = ∫ z, (f n z - v z) ^ 2 ∂μ := by
      have hh := edp079_memLp_norm_sq_integral ((hf n).sub (Lp.memLp v))
      change ‖((hf n).sub (Lp.memLp v)).toLp (f n - (v : Ω → ℝ))‖ ^ 2 = _ at hh
      rw [MemLp.toLp_sub (hf n) (Lp.memLp v), Lp.toLp_coeFn] at hh
      exact hh
    simpa [he] using hn
  apply squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) ?_ hsquares
  intro n
  exact setIntegral_le_integral ((hf n).sub (Lp.memLp v)).integrable_sq
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)

private theorem edp079P5_local_work_tendsto
    {L T t ρ ν γ ε κ c : ℝ} (hL : 0 < L) (ht : t ≤ T)
    (F : EDP079SpectralEigenGalerkinFamily L) (a : ∀ n, EDP079GalerkinTrajectory n)
    {Vprime : ℝ → ℝ} {u₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)} {s : ℕ → ℕ}
    {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (hq : Tendsto (fun j => ∫ z in Prod.fst ⁻¹' Set.Icc (0 : ℝ) t,
      (edp079P4VelocityXField F a (s j) z - q z) ^ 2
        ∂edp079P3SpacetimeMeasure T L) atTop (nhds 0)) :
    Tendsto (fun j => ν * (∫ z in Prod.fst ⁻¹' Set.Icc (0 : ℝ) t,
        edp079P4VelocityXField F a (s j) z ^ 2 ∂edp079P3SpacetimeMeasure T L) +
      γ * (∫ z in Prod.fst ⁻¹' Set.Icc (0 : ℝ) t,
        edp079P4VelocityField F a (s j) z ^ 2 ∂edp079P3SpacetimeMeasure T L) +
      κ * (∫ z in Prod.fst ⁻¹' Set.Icc (0 : ℝ) t,
        edp079P3SlopeField F a (s j) z * edp079P4VelocityField F a (s j) z
          ∂edp079P3SpacetimeMeasure T L)) atTop
      (nhds (ν * (∫ z in Prod.fst ⁻¹' Set.Icc (0 : ℝ) t, q z ^ 2
          ∂edp079P3SpacetimeMeasure T L) +
        γ * (∫ z in Prod.fst ⁻¹' Set.Icc (0 : ℝ) t, v z ^ 2
          ∂edp079P3SpacetimeMeasure T L) +
        κ * (∫ z in Prod.fst ⁻¹' Set.Icc (0 : ℝ) t, p z * v z
          ∂edp079P3SpacetimeMeasure T L))) := by
  have hv := edp079P5_local_velocity_error_of_viscous_error hL.le ht F a s v q M.velocity hq
  have hp := edp079P5_local_error_of_strong (A := Prod.fst ⁻¹' Set.Icc (0 : ℝ) t)
    (fun j => edp079P3SlopeField_memLp F a T (s j)) M.slope
  have hqq := edp079P5_local_pair
    (fun j => edp079P4_velocityX_mem F a T (s j))
    (fun j => edp079P4_velocityX_mem F a T (s j)) hq hq
  have hvv := edp079P5_local_pair
    (fun j => edp079P4_velocity_mem F a T (s j))
    (fun j => edp079P4_velocity_mem F a T (s j)) hv hv
  have hpv := edp079P5_local_pair
    (fun j => edp079P3SlopeField_memLp F a T (s j))
    (fun j => edp079P4_velocity_mem F a T (s j)) hp hv
  simpa only [pow_two] using (hqq.const_mul ν |>.add (hvv.const_mul γ) |>.add (hpv.const_mul κ))

/-- Local H2 recovery and prepared initial energy determine the Galerkin
energy limit at the same fixed interior time. -/
theorem edp079P5_interior_energy_of_local_viscous_error
    {L T t ρ ν γ ε κ c E₀ : ℝ} (hL : 0 < L) (ht₀ : 0 ≤ t) (ht : t ≤ T)
    (F : EDP079SpectralEigenGalerkinFamily L) (a : ∀ n, EDP079GalerkinTrajectory n)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    (hs : ∀ n r, r ∈ Set.Icc (0 : ℝ) T → ∀ k : Fin n,
      edp079GalerkinTrajectoryModeResidual (F.finite n).toGalerkinFamily
        (a n) ρ ν γ ε κ c Vprime r k = 0)
    (ha : ∀ n, Continuous (a n).dAcceleration)
    {u₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)} {s : ℕ → ℕ}
    {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (hinit : Tendsto (fun j => edp079GalerkinEnergy
        (F.finite (s j)).toGalerkinFamily (a (s j)) ρ ε c P 0) atTop (nhds E₀))
    (hq : Tendsto (fun j => ∫ z in Prod.fst ⁻¹' Set.Icc (0 : ℝ) t,
      (edp079P4VelocityXField F a (s j) z - q z) ^ 2
        ∂edp079P3SpacetimeMeasure T L) atTop (nhds 0)) :
    Tendsto (fun j => edp079GalerkinEnergy (F.finite (s j)).toGalerkinFamily
      (a (s j)) ρ ε c P t) atTop
      (nhds (E₀ - (ν * (∫ z in Prod.fst ⁻¹' Set.Icc (0 : ℝ) t, q z ^ 2
          ∂edp079P3SpacetimeMeasure T L) +
        γ * (∫ z in Prod.fst ⁻¹' Set.Icc (0 : ℝ) t, v z ^ 2
          ∂edp079P3SpacetimeMeasure T L) +
        κ * (∫ z in Prod.fst ⁻¹' Set.Icc (0 : ℝ) t, p z * v z
          ∂edp079P3SpacetimeMeasure T L)))) := by
  have hw := edp079P5_local_work_tendsto hL ht F a M hq
  have h := hinit.sub hw
  apply h.congr
  intro j
  have hb := edp079P5_finite_pointwise_energy_balance (T := t) hL ht₀ F a hP hVp (s j)
    (fun r hr => hs (s j) r ⟨hr.1, hr.2.trans ht⟩) (ha (s j))
  rw [edp079P5_rect_restrict ht] at hb
  let A : Set (ℝ × ℝ) := Prod.fst ⁻¹' Set.Icc (0 : ℝ) t
  have hqint := ((edp079P4_velocityX_mem F a T (s j)).restrict A).integrable_sq
  have hvint := ((edp079P4_velocity_mem F a T (s j)).restrict A).integrable_sq
  have hpint := ((edp079P3SlopeField_memLp F a T (s j)).restrict A).integrable_mul
    ((edp079P4_velocity_mem F a T (s j)).restrict A)
  change Integrable (fun z => edp079P3SlopeField F a (s j) z *
    edp079P4VelocityField F a (s j) z) _ at hpint
  have he : (∫ z in A,
      (ν * edp079P4VelocityXField F a (s j) z ^ 2 +
        γ * edp079P4VelocityField F a (s j) z ^ 2 +
        κ * (edp079P3SlopeField F a (s j) z * edp079P4VelocityField F a (s j) z))
        ∂edp079P3SpacetimeMeasure T L) =
      ν * (∫ z in A, edp079P4VelocityXField F a (s j) z ^ 2 ∂edp079P3SpacetimeMeasure T L) +
      γ * (∫ z in A, edp079P4VelocityField F a (s j) z ^ 2 ∂edp079P3SpacetimeMeasure T L) +
      κ * (∫ z in A, edp079P3SlopeField F a (s j) z * edp079P4VelocityField F a (s j) z
        ∂edp079P3SpacetimeMeasure T L) := by
    change (∫ z in A, ((fun z => ν * edp079P4VelocityXField F a (s j) z ^ 2) +
      (fun z => γ * edp079P4VelocityField F a (s j) z ^ 2)) z +
      κ * (edp079P3SlopeField F a (s j) z * edp079P4VelocityField F a (s j) z)
        ∂edp079P3SpacetimeMeasure T L) = _
    rw [integral_add ((hqint.const_mul ν).add (hvint.const_mul γ)) (hpint.const_mul κ)]
    simp only [Pi.add_apply]
    rw [integral_add (hqint.const_mul ν) (hvint.const_mul γ)]
    simp only [integral_const_mul]
  rw [he] at hb
  exact hb.symm

/-- Energy obtained by integrating the limiting viscous, drag and transport
work from the prepared initial energy. -/
noncomputable def edp079P5_balance_energy
    {L T : ℝ} (E₀ ν γ κ : ℝ)
    (p v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)) (t : ℝ) : ℝ :=
  E₀ - (ν * (∫ z in Prod.fst ⁻¹' Set.Icc (0 : ℝ) t, q z ^ 2
        ∂edp079P3SpacetimeMeasure T L) +
    γ * (∫ z in Prod.fst ⁻¹' Set.Icc (0 : ℝ) t, v z ^ 2
        ∂edp079P3SpacetimeMeasure T L) +
    κ * (∫ z in Prod.fst ⁻¹' Set.Icc (0 : ℝ) t, p z * v z
        ∂edp079P3SpacetimeMeasure T L))

/-- The interior energy convergence required for H3 follows from the
single weighted weak identity; no terminal-tail assumption is used. -/
theorem edp079P5_interior_energy_of_energy_equality
    {L T ρ ν γ ε κ c B K E₀ : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ)
    (F : EDP079SpectralEigenGalerkinFamily L) (a : ∀ n, EDP079GalerkinTrajectory n)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    (hs : ∀ n t, t ∈ Set.Icc 0 T → ∀ k : Fin n,
      edp079GalerkinTrajectoryModeResidual (F.finite n).toGalerkinFamily
        (a n) ρ ν γ ε κ c Vprime t k = 0)
    (ha : ∀ n, Continuous (a n).dAcceleration)
    (hB : ∀ n t, t ∈ Set.Icc 0 T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField F a n (t,x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc 0 T →
      (∫ x in (0 : ℝ)..L, edp079P4VelocityField F a n (t,x) ^ 2) ≤ K)
    {u₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)} {s : ℕ → ℕ}
    {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (hinit : Tendsto (fun j => edp079GalerkinEnergy
        (F.finite (s j)).toGalerkinFamily (a (s j)) ρ ε c P 0) atTop (nhds E₀))
    (heq : let η : EDP079P5EnergyTest T :=
        edp079P5EnergyTestOfWeight (fun _ => 1) continuous_const (fun _ _ => zero_le_one)
      edp079P5Energy (edp079P3SpacetimeMeasure T L) (fun z => -η.eta' z.1)
          ρ ε c P u p w v +
        edp079P5DissipationWork (edp079P3SpacetimeMeasure T L)
          (fun z => η.eta z.1) ν γ κ p v q = η.eta 0 * E₀) :
    ∀ t, 0 ≤ t → t < T → Tendsto (fun j => edp079GalerkinEnergy
      (F.finite (s j)).toGalerkinFamily (a (s j)) ρ ε c P t) atTop
        (nhds (edp079P5_balance_energy E₀ ν γ κ p v q t)) := by
  intro t ht₀ ht
  apply edp079P5_interior_energy_of_local_viscous_error hL ht₀ ht.le
    F a hP hVp hs ha M hinit
  exact edp079P5_local_viscous_error_of_energy_equality hL hT ht hρ hν hγ
    F a hP hVp hs ha hB hK M hinit heq

private theorem edp079P5_cylinder_integral_continuous {T L : ℝ} (hT : 0 ≤ T)
    {f : ℝ × ℝ → ℝ} (hf : Integrable f (edp079P3SpacetimeMeasure T L)) :
    ContinuousOn (fun t => ∫ z in Prod.fst ⁻¹' Set.Icc (0 : ℝ) t, f z
      ∂edp079P3SpacetimeMeasure T L) (Set.Icc 0 T) := by
  let g : ℝ → ℝ := fun t => ∫ x, f (t,x) ∂edp079P4SpaceMeasure L
  have hg : IntegrableOn g (Set.Icc (0 : ℝ) T) volume := hf.integral_prod_left
  have hc : ContinuousOn (fun t => ∫ r in (0 : ℝ)..t, g r) (Set.Icc 0 T) := by
    rw [← Set.uIcc_of_le hT]
    apply intervalIntegral.continuousOn_primitive_interval
    rwa [Set.uIcc_of_le hT]
  apply hc.congr
  intro t ht
  have hμ := edp079P5_rect_restrict (L := L) ht.2
  have hf' : Integrable f (edp079P3SpacetimeMeasure t L) := by
    rw [hμ]
    exact hf.integrableOn
  have hp := integral_prod f hf'
  change (∫ z, f z ∂edp079P3SpacetimeMeasure t L) =
    ∫ r in Set.Icc (0 : ℝ) t, g r at hp
  rw [hμ] at hp
  change (∫ z in Prod.fst ⁻¹' Set.Icc (0 : ℝ) t, f z
      ∂edp079P3SpacetimeMeasure T L) = ∫ r in (0 : ℝ)..t, g r
  rw [intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
  exact hp

/-- The interior energy limit has a continuous extension to `T`, determined
by the full limiting work and dissipation. -/
theorem edp079P5_balance_energy_continuous {T L : ℝ} (hT : 0 ≤ T) (E₀ ν γ κ : ℝ)
    (p v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)) :
    ContinuousOn (edp079P5_balance_energy E₀ ν γ κ p v q) (Set.Icc 0 T) := by
  have hq := edp079P5_cylinder_integral_continuous hT (Lp.memLp q).integrable_sq
  have hv := edp079P5_cylinder_integral_continuous hT (Lp.memLp v).integrable_sq
  have hpv := edp079P5_cylinder_integral_continuous hT ((Lp.memLp p).integrable_mul (Lp.memLp v))
  change ContinuousOn (fun t => ∫ z in Prod.fst ⁻¹' Set.Icc (0 : ℝ) t, p z * v z
    ∂edp079P3SpacetimeMeasure T L) (Set.Icc 0 T) at hpv
  change ContinuousOn (fun t => E₀ - (ν * (∫ z in Prod.fst ⁻¹' Set.Icc (0 : ℝ) t,
      q z ^ 2 ∂edp079P3SpacetimeMeasure T L) +
    γ * (∫ z in Prod.fst ⁻¹' Set.Icc (0 : ℝ) t, v z ^ 2 ∂edp079P3SpacetimeMeasure T L) +
    κ * (∫ z in Prod.fst ⁻¹' Set.Icc (0 : ℝ) t, p z * v z ∂edp079P3SpacetimeMeasure T L)))
      (Set.Icc 0 T)
  exact continuousOn_const.sub ((continuousOn_const.mul hq).add (continuousOn_const.mul hv) |>.add
    (continuousOn_const.mul hpv))

/-- Quantitative left trace of the balance energy at the terminal time. -/
theorem edp079P5_balance_energy_terminal_trace {T L : ℝ} (hT : 0 ≤ T) (E₀ ν γ κ : ℝ)
    (p v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)) :
    ∀ η > 0, ∃ δ > 0, ∀ t, 0 ≤ t → t ≤ T → T - t < δ →
      |edp079P5_balance_energy E₀ ν γ κ p v q t -
        edp079P5_balance_energy E₀ ν γ κ p v q T| < η := by
  intro η hη
  obtain ⟨δ, hδ, hδc⟩ :=
    (Metric.continuousWithinAt_iff.1
      ((edp079P5_balance_energy_continuous hT E₀ ν γ κ p v q) T ⟨hT, le_rfl⟩)) η hη
  refine ⟨δ, hδ, ?_⟩
  intro t ht₀ htT ht
  have hd : dist t T < δ := by
    simpa [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 htT), neg_sub] using ht
  simpa only [Real.dist_eq] using hδc ⟨ht₀, htT⟩ hd

/-- Increasing interior time cutoffs converging to `T` exhaust the
space-time measure, since its terminal time slice has measure zero. -/
theorem edp079P5_cutoff_complement_measure_tendsto
    {L T : ℝ} (r : ℕ → ℝ) (hrmono : Monotone r)
    (hr : Tendsto r atTop (nhds T)) :
    Tendsto (fun k => edp079P3SpacetimeMeasure T L
      (Prod.fst ⁻¹' Set.Icc (0 : ℝ) (r k))ᶜ) atTop (nhds 0) := by
  let μ := edp079P3SpacetimeMeasure T L
  let A : ℕ → Set (ℝ × ℝ) := fun k =>
    (Prod.fst ⁻¹' Set.Icc (0 : ℝ) (r k))ᶜ
  have hmeas : ∀ k, MeasurableSet (A k) := fun _ =>
    (measurable_fst measurableSet_Icc).compl
  have hanti : Antitone A := by
    intro i j hij z hz
    change z.1 ∉ Set.Icc (0 : ℝ) (r j) at hz
    change z.1 ∉ Set.Icc (0 : ℝ) (r i)
    intro hi
    exact hz ⟨hi.1, hi.2.trans (hrmono hij)⟩
  have hbox : ∀ᵐ z ∂μ, z ∈ Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) L := by
    dsimp [μ, edp079P3SpacetimeMeasure]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  have hend : μ (Prod.fst ⁻¹' ({T} : Set ℝ)) = 0 := by
    have hset : (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' ({T} : Set ℝ) =
        ({T} : Set ℝ) ×ˢ (Set.univ : Set ℝ) := by
      ext z
      simp
    rw [hset]
    dsimp only [μ, edp079P3SpacetimeMeasure]
    rw [Measure.prod_prod]
    have hsingle : (volume.restrict (Set.Icc (0 : ℝ) T)) ({T} : Set ℝ) = 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton T)]
      apply measure_mono_null (Set.inter_subset_left)
      simp
    rw [hsingle, zero_mul]
  have hzero : μ (⋂ k, A k) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem] at hend ⊢
    filter_upwards [hbox, hend] with z hz hzT
    intro hzall
    have hge : T ≤ z.1 := by
      apply le_of_tendsto hr
      apply Filter.Eventually.of_forall
      intro k
      have hk := Set.mem_iInter.mp hzall k
      change z.1 ∉ Set.Icc (0 : ℝ) (r k) at hk
      by_contra hn
      exact hk ⟨hz.1.1, le_of_not_ge hn⟩
    apply hzT
    change z.1 ∈ ({T} : Set ℝ)
    exact Set.mem_singleton_iff.mpr (le_antisymm hz.1.2 hge)
  have hfinite : ∃ k, μ (A k) ≠ ⊤ := by
    have : IsFiniteMeasure μ := by
      dsimp [μ, edp079P3SpacetimeMeasure]
      infer_instance
    exact ⟨0, measure_ne_top μ _⟩
  have h := tendsto_measure_iInter_atTop
    (μ := μ) (fun k => (hmeas k).nullMeasurableSet) hanti hfinite
  rw [hzero] at h
  change Tendsto (fun k => μ (A k)) atTop (nhds 0) at h
  exact h

/-- Every positive time horizon admits increasing nonnegative interior
cutoffs converging to the endpoint. -/
theorem edp079P5_exists_interior_time_cutoffs {T : ℝ} (hT : 0 < T) :
    ∃ r : ℕ → ℝ, (∀ k, 0 ≤ r k) ∧ (∀ k, r k < T) ∧
      Monotone r ∧ Tendsto r atTop (nhds T) := by
  let r : ℕ → ℝ := fun k => T - T / ((k : ℝ) + 1)
  refine ⟨r, ?_, ?_, ?_, ?_⟩
  · intro k
    dsimp [r]
    have hd : 0 < (k : ℝ) + 1 := by positivity
    have hle : T / ((k : ℝ) + 1) ≤ T := by
      apply (div_le_iff₀ hd).2
      nlinarith
    linarith
  · intro k
    dsimp [r]
    have hd : 0 < T / ((k : ℝ) + 1) := by positivity
    linarith
  · intro i j hij
    dsimp [r]
    have hd : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
    have hdiv := div_le_div_of_nonneg_left hT.le (show 0 < (i : ℝ) + 1 by positivity) hd
    linarith
  · have hsmall := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul T
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => T) atTop (nhds T)).sub hsmall
    simpa only [r, mul_one_div, mul_zero, sub_zero] using h

/-- Endpoint energy recovery, interior energy convergence and a left trace
exclude asymptotic terminal dissipation, under a Galerkin-type energy bound
and monotonicity of the terminal dissipation. -/
theorem edp079P5_terminal_tail_of_endpoint_energy
    {T ν C A : ℝ} (hT : 0 < T) (hν : 0 < ν)
    (E Q : ℕ → ℝ → ℝ) (limitEnergy : ℝ → ℝ)
    (hInterior : ∀ t, 0 ≤ t → t < T →
      Tendsto (fun j => E j t) atTop (nhds (limitEnergy t)))
    (hEndpoint : Tendsto (fun j => E j T) atTop (nhds A))
    (hTrace : ∀ ε > 0, ∃ δ > 0, ∀ t,
      0 ≤ t → t ≤ T → T - t < δ → |limitEnergy t - A| < ε)
    (hbound : ∀ j t, 0 ≤ t → t ≤ T →
      ν * Q j t ≤ E j t - E j T + C * (T - t))
    (hmono : ∀ j r t, 0 ≤ r → r ≤ t → t ≤ T → Q j t ≤ Q j r) :
    ∀ η > 0, ∃ δ > 0, ∃ N, ∀ j ≥ N, ∀ t,
      0 ≤ t → t ≤ T → T - t < δ → Q j t < η := by
  intro η hη
  let e := ν * η / 5
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨δ, hδ, htrace⟩ := hTrace e he
  obtain ⟨r, hr₀, hrT, _hrmono, hrlimit⟩ := edp079P5_exists_interior_time_cutoffs hT
  have hwidth : Tendsto (fun k => T - r k) atTop (nhds 0) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => T) atTop (nhds T)).sub hrlimit
    simpa only [sub_self] using h
  have hwidthSmall := hwidth.eventually (Iio_mem_nhds hδ)
  have hdrift : Tendsto (fun k => C * (T - r k)) atTop (nhds 0) := by
    simpa only [mul_zero] using hwidth.const_mul C
  have hdriftSmall := hdrift.eventually (Iio_mem_nhds he)
  obtain ⟨k, hkδ, hkdrift⟩ := (hwidthSmall.and hdriftSmall).exists
  have hnear := htrace (r k) (hr₀ k) (le_of_lt (hrT k)) hkδ
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
    (hInterior (r k) (hr₀ k) (hrT k)) e he
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hEndpoint e he
  refine ⟨T - r k, sub_pos.mpr (hrT k), max N₁ N₂, ?_⟩
  intro j hj t _ht₀ htT ht
  have hj₁ : N₁ ≤ j := le_trans (le_max_left _ _) hj
  have hj₂ : N₂ ≤ j := le_trans (le_max_right _ _) hj
  have hlocal : |E j (r k) - limitEnergy (r k)| < e := by
    simpa only [Real.dist_eq] using hN₁ j hj₁
  have hfinal : |E j T - A| < e := by
    simpa only [Real.dist_eq] using hN₂ j hj₂
  have hrt : r k ≤ t := by linarith
  have hq := hmono j (r k) t (hr₀ k) hrt htT
  have hb := hbound j (r k) (hr₀ k) (le_of_lt (hrT k))
  have hqν := mul_le_mul_of_nonneg_left hq hν.le
  have heq : 5 * e = ν * η := by dsimp [e]; ring
  nlinarith [(abs_lt.mp hnear).2, (abs_lt.mp hlocal).2, (abs_lt.mp hfinal).1]

/-- For terminal-tail exclusion, the endpoint energy only needs an
asymptotic lower bound; its upper bound is not used. -/
theorem edp079P5_terminal_tail_of_endpoint_energy_lower
    {T ν C A : ℝ} (hT : 0 < T) (hν : 0 < ν)
    (E Q : ℕ → ℝ → ℝ) (limitEnergy : ℝ → ℝ)
    (hInterior : ∀ t, 0 ≤ t → t < T →
      Tendsto (fun j => E j t) atTop (nhds (limitEnergy t)))
    (hEndpointLower : ∀ ε > 0, ∀ᶠ j in atTop, A - ε < E j T)
    (hTrace : ∀ ε > 0, ∃ δ > 0, ∀ t,
      0 ≤ t → t ≤ T → T - t < δ → |limitEnergy t - A| < ε)
    (hbound : ∀ j t, 0 ≤ t → t ≤ T →
      ν * Q j t ≤ E j t - E j T + C * (T - t))
    (hmono : ∀ j r t, 0 ≤ r → r ≤ t → t ≤ T → Q j t ≤ Q j r) :
    ∀ η > 0, ∃ δ > 0, ∃ N, ∀ j ≥ N, ∀ t,
      0 ≤ t → t ≤ T → T - t < δ → Q j t < η := by
  intro η hη
  let e := ν * η / 5
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨δ, hδ, htrace⟩ := hTrace e he
  obtain ⟨r, hr₀, hrT, _hrmono, hrlimit⟩ := edp079P5_exists_interior_time_cutoffs hT
  have hwidth : Tendsto (fun k => T - r k) atTop (nhds 0) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => T) atTop (nhds T)).sub hrlimit
    simpa only [sub_self] using h
  have hdrift : Tendsto (fun k => C * (T - r k)) atTop (nhds 0) := by
    simpa only [mul_zero] using hwidth.const_mul C
  obtain ⟨k, hkδ, hkdrift⟩ :=
    ((hwidth.eventually (Iio_mem_nhds hδ)).and
      (hdrift.eventually (Iio_mem_nhds he))).exists
  have hnear := htrace (r k) (hr₀ k) (le_of_lt (hrT k)) hkδ
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
    (hInterior (r k) (hr₀ k) (hrT k)) e he
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 (hEndpointLower e he)
  refine ⟨T - r k, sub_pos.mpr (hrT k), max N₁ N₂, ?_⟩
  intro j hj t _ht₀ htT ht
  have hlocal : |E j (r k) - limitEnergy (r k)| < e := by
    simpa only [Real.dist_eq] using hN₁ j (le_trans (le_max_left _ _) hj)
  have hfinal := hN₂ j (le_trans (le_max_right _ _) hj)
  have hrt : r k ≤ t := by linarith
  have hq := hmono j (r k) t (hr₀ k) hrt htT
  have hb := hbound j (r k) (hr₀ k) (le_of_lt (hrT k))
  have hqν := mul_le_mul_of_nonneg_left hq hν.le
  have heq : 5 * e = ν * η := by dsimp [e]; ring
  nlinarith [(abs_lt.mp hnear).2, (abs_lt.mp hlocal).2]

/-- The complementary space-time square is exactly the physical viscous
integral over the terminal interval. -/
theorem edp079P5_velocityX_terminal_complement_integral
    {L T r : ℝ} (hL : 0 ≤ L) (hr₀ : 0 ≤ r) (hrT : r ≤ T)
    (F : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (n : ℕ) :
    (∫ z in (Prod.fst ⁻¹' Set.Icc (0 : ℝ) r)ᶜ,
      (edp079P4VelocityXField F a n z) ^ 2
        ∂edp079P3SpacetimeMeasure T L) =
    ∫ t in r..T, ∫ x in (0 : ℝ)..L,
      (edp079GalerkinFieldXT (F.finite n).toGalerkinFamily (a n) t x) ^ 2 := by
  let f : ℝ × ℝ → ℝ := fun z => (edp079P4VelocityXField F a n z) ^ 2
  let A : Set (ℝ × ℝ) := (Prod.fst ⁻¹' Set.Icc (0 : ℝ) r)ᶜ
  have hA : MeasurableSet A := (measurable_fst measurableSet_Icc).compl
  have hset : A ∩ (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) L) =
      Set.Ioc r T ×ˢ Set.Icc (0 : ℝ) L := by
    ext z
    simp only [A, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage,
      Set.mem_prod, Set.mem_Icc, Set.mem_Ioc]
    constructor
    · rintro ⟨hn, ⟨⟨h0, hT⟩, hx⟩⟩
      have hrt : r < z.1 := by
        by_contra hnrt
        exact hn ⟨h0, le_of_not_gt hnrt⟩
      exact ⟨⟨hrt, hT⟩, hx⟩
    · rintro ⟨⟨hrt, hT⟩, hx⟩
      refine ⟨?_, ⟨⟨le_trans hr₀ (le_of_lt hrt), hT⟩, hx⟩⟩
      intro hz
      exact (not_le_of_gt hrt) hz.2
  have hμ : (edp079P3SpacetimeMeasure T L).restrict A =
      (volume.restrict (Set.Ioc r T)).prod (volume.restrict (Set.Icc (0 : ℝ) L)) := by
    rw [edp079P3SpacetimeMeasure, Measure.prod_restrict,
      Measure.restrict_restrict hA, hset, ← Measure.prod_restrict]
  have hi : Integrable f ((volume.restrict (Set.Ioc r T)).prod
      (volume.restrict (Set.Icc (0 : ℝ) L))) := by
    rw [← hμ]
    exact (edp079P4_velocityX_mem F a T n).integrable_sq.integrableOn
  change (∫ z, f z ∂(edp079P3SpacetimeMeasure T L).restrict A) = _
  rw [hμ, integral_prod f hi, intervalIntegral.integral_of_le hrT]
  simp only [f, edp079P4VelocityXField, intervalIntegral.integral_of_le hL,
    ← integral_Icc_eq_integral_Ioc]

/-- Viscous dissipation on nested terminal intervals is monotone. -/
theorem edp079P5_velocityX_terminal_integral_mono
    {L T r t : ℝ} (hL : 0 ≤ L) (hr₀ : 0 ≤ r) (hrt : r ≤ t) (htT : t ≤ T)
    (F : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (n : ℕ) :
    (∫ τ in t..T, ∫ x in (0 : ℝ)..L,
      (edp079GalerkinFieldXT (F.finite n).toGalerkinFamily (a n) τ x) ^ 2) ≤
    ∫ τ in r..T, ∫ x in (0 : ℝ)..L,
      (edp079GalerkinFieldXT (F.finite n).toGalerkinFamily (a n) τ x) ^ 2 := by
  have hsubset :
      (Prod.fst ⁻¹' Set.Icc (0 : ℝ) t : Set (ℝ × ℝ))ᶜ ⊆
        (Prod.fst ⁻¹' Set.Icc (0 : ℝ) r : Set (ℝ × ℝ))ᶜ := by
    intro z hz hmem
    exact hz ⟨hmem.1, hmem.2.trans hrt⟩
  have hbound := setIntegral_mono_set
    ((edp079P4_velocityX_mem F a T n).integrable_sq.integrableOn)
    (.of_forall fun z => sq_nonneg (edp079P4VelocityXField F a n z))
    (.of_forall fun z hz => hsubset hz)
  rw [edp079P5_velocityX_terminal_complement_integral hL (hr₀.trans hrt) htT,
    edp079P5_velocityX_terminal_complement_integral hL hr₀ (hrt.trans htT)] at hbound
  exact hbound

/-- Asymptotic uniform terminal dissipation is equivalent to the cutoff-tail
condition used by the local-to-global H2 criterion. -/
theorem edp079P5_terminal_tail_on_cutoffs_iff
    {L T : ℝ} (hL : 0 ≤ L) (F : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (s : ℕ → ℕ)
    (r : ℕ → ℝ) (hr₀ : ∀ k, 0 ≤ r k) (hrT : ∀ k, r k < T)
    (hrlimit : Tendsto r atTop (nhds T)) :
    (∀ η > 0, ∃ δ > 0, ∃ N, ∀ j ≥ N, ∀ t,
      0 ≤ t → t ≤ T → T - t < δ →
      (∫ τ in t..T, ∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXT
          (F.finite (s j)).toGalerkinFamily (a (s j)) τ x) ^ 2) < η) ↔
    ∀ η > 0, ∃ K N, ∀ k ≥ K, ∀ j ≥ N,
      (∫ t in r k..T, ∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXT
          (F.finite (s j)).toGalerkinFamily (a (s j)) t x) ^ 2) < η := by
  constructor
  · intro htail η hη
    obtain ⟨δ, hδ, N, hN⟩ := htail η hη
    have hwidth : Tendsto (fun k => T - r k) atTop (nhds 0) := by
      have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => T) atTop (nhds T)).sub hrlimit
      simpa only [sub_self] using h
    have hsmall := hwidth.eventually (Iio_mem_nhds hδ)
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 hsmall
    exact ⟨K, N, fun k hk j hj =>
      hN j hj (r k) (hr₀ k) (le_of_lt (hrT k)) (hK k hk)⟩
  · intro htail η hη
    obtain ⟨K, N, hN⟩ := htail η hη
    refine ⟨T - r K, sub_pos.mpr (hrT K), N, ?_⟩
    intro j hj t _ht₀ htT ht
    have hrt : r K ≤ t := by linarith
    exact lt_of_le_of_lt
      (edp079P5_velocityX_terminal_integral_mono hL (hr₀ K) hrt htT F a (s j))
      (hN K le_rfl j hj)

/-- On a fixed Galerkin subsequence, asymptotic terminal tightness is
equivalent to terminal tightness for all of its indices. -/
theorem edp079P5_terminal_tail_asymptotic_iff_uniform
    {L T : ℝ} (hL : 0 ≤ L) (hT : 0 < T)
    (F : EDP079SpectralEigenGalerkinFamily L) (a : ∀ n, EDP079GalerkinTrajectory n)
    (s : ℕ → ℕ) :
    (∀ η > 0, ∃ δ > 0, ∃ N, ∀ j ≥ N, ∀ t,
      0 ≤ t → t ≤ T → T - t < δ →
      (∫ τ in t..T, ∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXT
          (F.finite (s j)).toGalerkinFamily (a (s j)) τ x) ^ 2) < η) ↔
    (∀ η > 0, ∃ δ > 0, ∀ j t,
      0 ≤ t → t ≤ T → T - t < δ →
      (∫ τ in t..T, ∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXT
          (F.finite (s j)).toGalerkinFamily (a (s j)) τ x) ^ 2) < η) := by
  constructor
  · intro hasym
    obtain ⟨r, hr₀, hrT, hrmono, hrlimit⟩ := edp079P5_exists_interior_time_cutoffs hT
    let A : ℕ → Set (ℝ × ℝ) := fun k => Prod.fst ⁻¹' Set.Icc (0 : ℝ) (r k)
    have hcut := (edp079P5_terminal_tail_on_cutoffs_iff
      hL F a s r hr₀ hrT hrlimit).1 hasym
    have hsets : ∀ η > 0, ∃ K N, ∀ k ≥ K, ∀ j ≥ N,
        ∫ z in (A k)ᶜ, (edp079P4VelocityXField F a (s j) z) ^ 2
          ∂edp079P3SpacetimeMeasure T L < η := by
      intro η hη
      obtain ⟨K, N, hN⟩ := hcut η hη
      refine ⟨K, N, ?_⟩
      intro k hk j hj
      dsimp only [A]
      rw [edp079P5_velocityX_terminal_complement_integral hL (hr₀ k) (le_of_lt (hrT k))]
      exact hN k hk j hj
    have hall := edp079P5_tail_all_of_asymptotic
      (fun j => edp079P4_velocityX_mem F a T (s j)) A
      (edp079P5_cutoff_complement_measure_tendsto r hrmono hrlimit) hsets
    intro η hη
    obtain ⟨K, hK⟩ := hall η hη
    refine ⟨T - r K, sub_pos.mpr (hrT K), ?_⟩
    intro j t _ht₀ htT ht
    have hrt : r K ≤ t := by linarith
    have hsmall := hK K le_rfl j
    dsimp only [A] at hsmall
    rw [edp079P5_velocityX_terminal_complement_integral
      hL (hr₀ K) (le_of_lt (hrT K))] at hsmall
    exact lt_of_le_of_lt
      (edp079P5_velocityX_terminal_integral_mono hL (hr₀ K) hrt htT F a (s j)) hsmall
  · intro hall η hη
    obtain ⟨δ, hδ, hδall⟩ := hall η hη
    exact ⟨δ, hδ, 0, fun j _ t ht₀ htT ht => hδall j t ht₀ htT ht⟩

/-- Given local viscous convergence, global H2 recovery is equivalent to
absence of asymptotic terminal concentration on the same extracted indices. -/
theorem edp079P5_velocityX_strong_iff_terminal_tail_of_local_error
    {L T : ℝ} (hL : 0 ≤ L)
    (F : EDP079SpectralEigenGalerkinFamily L) (a : ∀ n, EDP079GalerkinTrajectory n)
    (s : ℕ → ℕ) (q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (r : ℕ → ℝ) (hr₀ : ∀ k, 0 ≤ r k) (hrT : ∀ k, r k ≤ T)
    (hrmono : Monotone r) (hrlimit : Tendsto r atTop (nhds T))
    (hlocal : ∀ k, Tendsto (fun j =>
      ∫ z in Prod.fst ⁻¹' Set.Icc (0 : ℝ) (r k),
        (edp079P4VelocityXField F a (s j) z - q z) ^ 2
          ∂edp079P3SpacetimeMeasure T L) atTop (nhds 0)) :
    Tendsto (fun j => (edp079P4_velocityX_mem F a T (s j)).toLp
      (edp079P4VelocityXField F a (s j))) atTop (nhds q) ↔
    ∀ δ > 0, ∃ K N, ∀ k ≥ K, ∀ j ≥ N,
      (∫ t in r k..T, ∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXT
          (F.finite (s j)).toGalerkinFamily (a (s j)) t x) ^ 2) < δ := by
  let A : ℕ → Set (ℝ × ℝ) := fun k => Prod.fst ⁻¹' Set.Icc (0 : ℝ) (r k)
  have hmeasure : Tendsto (fun k => edp079P3SpacetimeMeasure T L (A k)ᶜ)
      atTop (nhds 0) :=
    edp079P5_cutoff_complement_measure_tendsto r hrmono hrlimit
  constructor
  · intro hstrong δ hδ
    obtain ⟨K, N, htail⟩ := edp079P5_tail_of_strong
      (fun j => edp079P4_velocityX_mem F a T (s j)) A hmeasure hstrong δ hδ
    refine ⟨K, N, ?_⟩
    intro k hk j hj
    have h := htail k hk j hj
    dsimp only [A] at h
    rw [edp079P5_velocityX_terminal_complement_integral hL (hr₀ k) (hrT k)] at h
    exact h
  · intro htail
    apply edp079P5_strong_of_local_error_and_tail
      (fun j => edp079P4_velocityX_mem F a T (s j)) A
      (fun _ => measurable_fst measurableSet_Icc) hmeasure hlocal
    intro δ hδ
    obtain ⟨K, N, htail'⟩ := htail δ hδ
    refine ⟨K, N, ?_⟩
    intro k hk j hj
    dsimp only [A]
    rw [edp079P5_velocityX_terminal_complement_integral hL (hr₀ k) (hrT k)]
    exact htail' k hk j hj

/-- Once convergence holds on every strict interior interval, exact H2
recovery is equivalent to asymptotic uniform terminal dissipation (H3). -/
theorem edp079P5_velocityX_strong_iff_uniform_terminal_tail_of_local_error
    {L T : ℝ} (hL : 0 ≤ L) (hT : 0 < T)
    (F : EDP079SpectralEigenGalerkinFamily L) (a : ∀ n, EDP079GalerkinTrajectory n)
    (s : ℕ → ℕ) (q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hlocal : ∀ t, t < T → Tendsto (fun j =>
      ∫ z in Prod.fst ⁻¹' Set.Icc (0 : ℝ) t,
        (edp079P4VelocityXField F a (s j) z - q z) ^ 2
          ∂edp079P3SpacetimeMeasure T L) atTop (nhds 0)) :
    Tendsto (fun j => (edp079P4_velocityX_mem F a T (s j)).toLp
      (edp079P4VelocityXField F a (s j))) atTop (nhds q) ↔
    ∀ η > 0, ∃ δ > 0, ∃ N, ∀ j ≥ N, ∀ t,
      0 ≤ t → t ≤ T → T - t < δ →
      (∫ τ in t..T, ∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXT
          (F.finite (s j)).toGalerkinFamily (a (s j)) τ x) ^ 2) < η := by
  obtain ⟨r, hr₀, hrT, hrmono, hrlimit⟩ := edp079P5_exists_interior_time_cutoffs hT
  have hcut := edp079P5_velocityX_strong_iff_terminal_tail_of_local_error
    hL F a s q r hr₀ (fun k => le_of_lt (hrT k)) hrmono hrlimit
    (fun k => hlocal (r k) (hrT k))
  exact hcut.trans (edp079P5_terminal_tail_on_cutoffs_iff
    hL F a s r hr₀ hrT hrlimit).symm

/-- Interior viscous convergence reduces global H2 exactly to the
uniform terminal-tail condition H3 on the extracted Galerkin sequence. -/
theorem edp079P5_velocityX_strong_iff_full_terminal_tail_of_local_error
    {L T : ℝ} (hL : 0 ≤ L) (hT : 0 < T)
    (F : EDP079SpectralEigenGalerkinFamily L) (a : ∀ n, EDP079GalerkinTrajectory n)
    (s : ℕ → ℕ) (q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hlocal : ∀ t, t < T → Tendsto (fun j =>
      ∫ z in Prod.fst ⁻¹' Set.Icc (0 : ℝ) t,
        (edp079P4VelocityXField F a (s j) z - q z) ^ 2
          ∂edp079P3SpacetimeMeasure T L) atTop (nhds 0)) :
    Tendsto (fun j => (edp079P4_velocityX_mem F a T (s j)).toLp
      (edp079P4VelocityXField F a (s j))) atTop (nhds q) ↔
    ∀ η > 0, ∃ δ > 0, ∀ j t,
      0 ≤ t → t ≤ T → T - t < δ →
      (∫ τ in t..T, ∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXT
          (F.finite (s j)).toGalerkinFamily (a (s j)) τ x) ^ 2) < η :=
  (edp079P5_velocityX_strong_iff_uniform_terminal_tail_of_local_error
    hL hT F a s q hlocal).trans
      (edp079P5_terminal_tail_asymptotic_iff_uniform hL hT F a s)

/-- On any prescribed Galerkin subsequence, the physical terminal
dissipation is uniformly small exactly when the terminal energy drop is. -/
theorem edp079P5_subsequence_terminal_dissipation_iff_energy_drop
    {L T ρ ν γ ε κ c B K : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    (hν : 0 < ν) (hγ : 0 ≤ γ)
    (F : EDP079SpectralEigenGalerkinFamily L) (a : ∀ n, EDP079GalerkinTrajectory n)
    (s : ℕ → ℕ)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    (hs : ∀ n t, t ∈ Set.Icc 0 T → ∀ k : Fin n,
      edp079GalerkinTrajectoryModeResidual (F.finite n).toGalerkinFamily
        (a n) ρ ν γ ε κ c Vprime t k = 0)
    (ha : ∀ n, Continuous (a n).dAcceleration)
    (hB : ∀ n t, t ∈ Set.Icc 0 T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField F a n (t,x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc 0 T →
      (∫ x in (0 : ℝ)..L, edp079P4VelocityField F a n (t,x) ^ 2) ≤ K) :
    (∀ η > 0, ∃ δ > 0, ∀ j t,
      0 ≤ t → t ≤ T → T - t < δ →
      (∫ τ in t..T, ∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXT
          (F.finite (s j)).toGalerkinFamily (a (s j)) τ x) ^ 2) < η) ↔
    (∀ η > 0, ∃ δ > 0, ∀ j t,
      0 ≤ t → t ≤ T → T - t < δ →
      edp079GalerkinEnergy (F.finite (s j)).toGalerkinFamily
          (a (s j)) ρ ε c P t -
        edp079GalerkinEnergy (F.finite (s j)).toGalerkinFamily
          (a (s j)) ρ ε c P T < η) := by
  apply edp079_terminal_dissipation_iff_energy_drop hν
    (A := |κ| * √(L ^ 2 * B) * √K)
    (B := γ * K + |κ| * √(L ^ 2 * B) * √K)
  · intro j t ht₀ htT
    have h := edp079Virial_dissipation_bound_between F a (s j) hL hT ht₀ htT
      hν hγ hP hVp (hs (s j)) (ha (s j))
      (fun r hr => by simpa [edp079P3CurvatureField] using hB (s j) r hr)
      (fun r hr => by simpa [edp079P4VelocityField] using hK (s j) r hr)
    have h' := (le_div_iff₀ hν).1 h
    linarith
  · intro j t ht₀ htT
    exact edp079Virial_energy_drop_bound_between F a (s j) hL hT ht₀ htT
      hγ hP hVp (hs (s j)) (ha (s j))
      (fun r hr => by simpa [edp079P3CurvatureField] using hB (s j) r hr)
      (fun r hr => by simpa [edp079P4VelocityField] using hK (s j) r hr)

/-- With interior energy convergence and a left energy trace, endpoint
energy recovery is equivalent to uniform terminal dissipation on the same
Galerkin subsequence. -/
theorem edp079P5_endpoint_energy_iff_uniform_terminal_dissipation
    {L T ρ ν γ ε κ c B K A : ℝ} (hL : 0 < L) (hT : 0 < T)
    (hν : 0 < ν) (hγ : 0 ≤ γ)
    (F : EDP079SpectralEigenGalerkinFamily L) (a : ∀ n, EDP079GalerkinTrajectory n)
    (s : ℕ → ℕ)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    (hs : ∀ n t, t ∈ Set.Icc 0 T → ∀ k : Fin n,
      edp079GalerkinTrajectoryModeResidual (F.finite n).toGalerkinFamily
        (a n) ρ ν γ ε κ c Vprime t k = 0)
    (ha : ∀ n, Continuous (a n).dAcceleration)
    (hB : ∀ n t, t ∈ Set.Icc 0 T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField F a n (t,x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc 0 T →
      (∫ x in (0 : ℝ)..L, edp079P4VelocityField F a n (t,x) ^ 2) ≤ K)
    (limitEnergy : ℝ → ℝ)
    (hInterior : ∀ t, 0 ≤ t → t < T → Tendsto (fun j =>
      edp079GalerkinEnergy (F.finite (s j)).toGalerkinFamily
        (a (s j)) ρ ε c P t) atTop (nhds (limitEnergy t)))
    (hTrace : ∀ η > 0, ∃ δ > 0, ∀ t,
      0 ≤ t → t ≤ T → T - t < δ → |limitEnergy t - A| < η) :
    Tendsto (fun j => edp079GalerkinEnergy (F.finite (s j)).toGalerkinFamily
      (a (s j)) ρ ε c P T) atTop (nhds A) ↔
    ∀ η > 0, ∃ δ > 0, ∀ j t,
      0 ≤ t → t ≤ T → T - t < δ →
      (∫ τ in t..T, ∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXT
          (F.finite (s j)).toGalerkinFamily (a (s j)) τ x) ^ 2) < η := by
  let E : ℕ → ℝ → ℝ := fun j t =>
    edp079GalerkinEnergy (F.finite (s j)).toGalerkinFamily
      (a (s j)) ρ ε c P t
  let Q : ℕ → ℝ → ℝ := fun j t =>
    ∫ τ in t..T, ∫ x in (0 : ℝ)..L,
      (edp079GalerkinFieldXT
        (F.finite (s j)).toGalerkinFamily (a (s j)) τ x) ^ 2
  let C := |κ| * √(L ^ 2 * B) * √K
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbound : ∀ j t, 0 ≤ t → t ≤ T →
      ν * Q j t ≤ E j t - E j T + C * (T - t) := by
    intro j t ht₀ htT
    have h := edp079Virial_dissipation_bound_between F a (s j) hL hT.le ht₀ htT
      hν hγ hP hVp (hs (s j)) (ha (s j))
      (fun r hr => by simpa [edp079P3CurvatureField] using hB (s j) r hr)
      (fun r hr => by simpa [edp079P4VelocityField] using hK (s j) r hr)
    have h' := (le_div_iff₀ hν).1 h
    dsimp only [E, Q, C]
    nlinarith
  have hmono : ∀ j r t, 0 ≤ r → r ≤ t → t ≤ T → Q j t ≤ Q j r := by
    intro j r t hr₀ hrt htT
    exact edp079P5_velocityX_terminal_integral_mono hL.le hr₀ hrt htT F a (s j)
  have hQnonneg : ∀ j t, t ≤ T → 0 ≤ Q j t := by
    intro j t htT
    apply intervalIntegral.integral_nonneg htT
    intro τ _
    exact intervalIntegral.integral_nonneg hL.le (fun x _ => sq_nonneg _)
  constructor
  · intro hEndpoint
    have hasym := edp079P5_terminal_tail_of_endpoint_energy hT hν E Q limitEnergy
      hInterior hEndpoint hTrace hbound hmono
    exact (edp079P5_terminal_tail_asymptotic_iff_uniform hL.le hT F a s).1 hasym
  · intro htail
    have hdrop := (edp079P5_subsequence_terminal_dissipation_iff_energy_drop
      hL hT.le hν hγ F a s hP hVp hs ha hB hK).1 htail
    have hlower : ∀ j t, 0 ≤ t → t ≤ T → -(C * (T - t)) ≤ E j t - E j T := by
      intro j t ht₀ htT
      have h := hbound j t ht₀ htT
      have hn := mul_nonneg hν.le (hQnonneg j t htT)
      nlinarith
    exact edp079P5_terminal_energy_tendsto_of_uniform_drop
      hT hC E limitEnergy hInterior hdrop hlower hTrace

/-- Under the same interior and trace assumptions, terminal dissipation is
excluded exactly when the endpoint energy has the correct lower bound. -/
theorem edp079P5_endpoint_energy_lower_iff_uniform_terminal_dissipation
    {L T ρ ν γ ε κ c B K A : ℝ} (hL : 0 < L) (hT : 0 < T)
    (hν : 0 < ν) (hγ : 0 ≤ γ)
    (F : EDP079SpectralEigenGalerkinFamily L) (a : ∀ n, EDP079GalerkinTrajectory n)
    (s : ℕ → ℕ)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    (hs : ∀ n t, t ∈ Set.Icc 0 T → ∀ k : Fin n,
      edp079GalerkinTrajectoryModeResidual (F.finite n).toGalerkinFamily
        (a n) ρ ν γ ε κ c Vprime t k = 0)
    (ha : ∀ n, Continuous (a n).dAcceleration)
    (hB : ∀ n t, t ∈ Set.Icc 0 T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField F a n (t,x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc 0 T →
      (∫ x in (0 : ℝ)..L, edp079P4VelocityField F a n (t,x) ^ 2) ≤ K)
    (limitEnergy : ℝ → ℝ)
    (hInterior : ∀ t, 0 ≤ t → t < T → Tendsto (fun j =>
      edp079GalerkinEnergy (F.finite (s j)).toGalerkinFamily
        (a (s j)) ρ ε c P t) atTop (nhds (limitEnergy t)))
    (hTrace : ∀ η > 0, ∃ δ > 0, ∀ t,
      0 ≤ t → t ≤ T → T - t < δ → |limitEnergy t - A| < η) :
    (∀ η > 0, ∀ᶠ j in atTop, A - η <
      edp079GalerkinEnergy (F.finite (s j)).toGalerkinFamily
        (a (s j)) ρ ε c P T) ↔
    ∀ η > 0, ∃ δ > 0, ∀ j t,
      0 ≤ t → t ≤ T → T - t < δ →
      (∫ τ in t..T, ∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXT
          (F.finite (s j)).toGalerkinFamily (a (s j)) τ x) ^ 2) < η := by
  let E : ℕ → ℝ → ℝ := fun j t =>
    edp079GalerkinEnergy (F.finite (s j)).toGalerkinFamily
      (a (s j)) ρ ε c P t
  let Q : ℕ → ℝ → ℝ := fun j t =>
    ∫ τ in t..T, ∫ x in (0 : ℝ)..L,
      (edp079GalerkinFieldXT
        (F.finite (s j)).toGalerkinFamily (a (s j)) τ x) ^ 2
  let C := |κ| * √(L ^ 2 * B) * √K
  have hbound : ∀ j t, 0 ≤ t → t ≤ T →
      ν * Q j t ≤ E j t - E j T + C * (T - t) := by
    intro j t ht₀ htT
    have h := edp079Virial_dissipation_bound_between F a (s j) hL hT.le ht₀ htT
      hν hγ hP hVp (hs (s j)) (ha (s j))
      (fun r hr => by simpa [edp079P3CurvatureField] using hB (s j) r hr)
      (fun r hr => by simpa [edp079P4VelocityField] using hK (s j) r hr)
    have h' := (le_div_iff₀ hν).1 h
    dsimp only [E, Q, C]
    nlinarith
  have hmono : ∀ j r t, 0 ≤ r → r ≤ t → t ≤ T → Q j t ≤ Q j r := by
    intro j r t hr₀ hrt htT
    exact edp079P5_velocityX_terminal_integral_mono hL.le hr₀ hrt htT F a (s j)
  constructor
  · intro hlower
    have hasym := edp079P5_terminal_tail_of_endpoint_energy_lower
      hT hν E Q limitEnergy hInterior hlower hTrace hbound hmono
    exact (edp079P5_terminal_tail_asymptotic_iff_uniform hL.le hT F a s).1 hasym
  · intro htail η hη
    have hend := (edp079P5_endpoint_energy_iff_uniform_terminal_dissipation
      hL hT hν hγ F a s hP hVp hs ha hB hK limitEnergy hInterior hTrace).2 htail
    exact hend.eventually (Ioi_mem_nhds (by linarith : A - η < A))

/-- A single exact interior-weight balance and an asymptotically uniform
terminal viscous tail recover both viscous and velocity fields on the same
extracted indices, and yield every admissible weighted energy identity. -/
theorem edp079P5_viscous_strong_of_energy_equality_and_terminal_tail
    {L T ρ ν γ ε κ c B K E₀ : ℝ} (hL : 0 < L) (hT : 0 < T)
    (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ)
    (F : EDP079SpectralEigenGalerkinFamily L) (a : ∀ n, EDP079GalerkinTrajectory n)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    (hs : ∀ n t, t ∈ Set.Icc 0 T → ∀ k : Fin n,
      edp079GalerkinTrajectoryModeResidual (F.finite n).toGalerkinFamily
        (a n) ρ ν γ ε κ c Vprime t k = 0)
    (ha : ∀ n, Continuous (a n).dAcceleration)
    (hB : ∀ n t, t ∈ Set.Icc 0 T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField F a n (t,x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc 0 T →
      (∫ x in (0 : ℝ)..L, edp079P4VelocityField F a n (t,x) ^ 2) ≤ K)
    {u₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)} {s : ℕ → ℕ}
    {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (hinit : Tendsto (fun j => edp079GalerkinEnergy
        (F.finite (s j)).toGalerkinFamily (a (s j)) ρ ε c P 0) atTop (nhds E₀))
    (heq : let η : EDP079P5EnergyTest T :=
        edp079P5EnergyTestOfWeight (fun _ => 1) continuous_const (fun _ _ => zero_le_one)
      edp079P5Energy (edp079P3SpacetimeMeasure T L) (fun z => -η.eta' z.1)
          ρ ε c P u p w v +
        edp079P5DissipationWork (edp079P3SpacetimeMeasure T L)
          (fun z => η.eta z.1) ν γ κ p v q = η.eta 0 * E₀)
    (htail : ∀ η > 0, ∃ δ > 0, ∃ N, ∀ j ≥ N, ∀ t,
      0 ≤ t → t ≤ T → T - t < δ →
      (∫ τ in t..T, ∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXT
          (F.finite (s j)).toGalerkinFamily (a (s j)) τ x) ^ 2) < η) :
    Tendsto (fun j => (edp079P4_velocityX_mem F a T (s j)).toLp
      (edp079P4VelocityXField F a (s j))) atTop (nhds q) ∧
    Tendsto (fun j => (edp079P4_velocity_mem F a T (s j)).toLp
      (edp079P4VelocityField F a (s j))) atTop (nhds v) ∧
    ∀ η : EDP079P5EnergyTest T,
      edp079P5Energy (edp079P3SpacetimeMeasure T L) (fun z => -η.eta' z.1)
          ρ ε c P u p w v +
        edp079P5DissipationWork (edp079P3SpacetimeMeasure T L)
          (fun z => η.eta z.1) ν γ κ p v q = η.eta 0 * E₀ := by
  have hq : Tendsto (fun j => (edp079P4_velocityX_mem F a T (s j)).toLp
      (edp079P4VelocityXField F a (s j))) atTop (nhds q) := by
    apply (edp079P5_velocityX_strong_iff_uniform_terminal_tail_of_local_error
      hL.le hT F a s q ?_).2 htail
    intro t ht
    exact edp079P5_local_viscous_error_of_energy_equality hL hT.le ht
      hρ hν hγ F a hP hVp hs ha hB hK M hinit heq
  have hv := edp079P5_velocity_strong_of_velocityX_strong hL.le F a s v q M.velocity hq
  refine ⟨hq, hv, ?_⟩
  intro η
  have hv' := EDP079P4StrongLimit.of_Lp hv
    (fun j => (edp079P4_velocity_mem F a T (s j)).coeFn_toLp) EventuallyEq.rfl
  have hq' := EDP079P4StrongLimit.of_Lp hq
    (fun j => (edp079P4_velocityX_mem F a T (s j)).coeFn_toLp) EventuallyEq.rfl
  exact edp079_limit_energy_equality_on_interval F a hL hT.le hρ hP hVp
    hs ha hB hK M hv' hq' hinit η

/-- On the common Galerkin subsequence, exact H2 recovery is equivalent to
one `T-t` energy identity together with uniform terminal dissipation H3. -/
theorem edp079P5_viscous_strong_iff_energy_equality_and_terminal_tail
    {L T ρ ν γ ε κ c B K E₀ : ℝ} (hL : 0 < L) (hT : 0 < T)
    (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ)
    (F : EDP079SpectralEigenGalerkinFamily L) (a : ∀ n, EDP079GalerkinTrajectory n)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    (hs : ∀ n t, t ∈ Set.Icc 0 T → ∀ k : Fin n,
      edp079GalerkinTrajectoryModeResidual (F.finite n).toGalerkinFamily
        (a n) ρ ν γ ε κ c Vprime t k = 0)
    (ha : ∀ n, Continuous (a n).dAcceleration)
    (hB : ∀ n t, t ∈ Set.Icc 0 T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField F a n (t,x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc 0 T →
      (∫ x in (0 : ℝ)..L, edp079P4VelocityField F a n (t,x) ^ 2) ≤ K)
    {u₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)} {s : ℕ → ℕ}
    {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (hinit : Tendsto (fun j => edp079GalerkinEnergy
        (F.finite (s j)).toGalerkinFamily (a (s j)) ρ ε c P 0) atTop (nhds E₀)) :
    Tendsto (fun j => (edp079P4_velocityX_mem F a T (s j)).toLp
      (edp079P4VelocityXField F a (s j))) atTop (nhds q) ↔
    (let η : EDP079P5EnergyTest T :=
        edp079P5EnergyTestOfWeight (fun _ => 1) continuous_const (fun _ _ => zero_le_one);
      edp079P5Energy (edp079P3SpacetimeMeasure T L) (fun z => -η.eta' z.1)
          ρ ε c P u p w v +
        edp079P5DissipationWork (edp079P3SpacetimeMeasure T L)
          (fun z => η.eta z.1) ν γ κ p v q = η.eta 0 * E₀) ∧
    (∀ η > 0, ∃ δ > 0, ∀ j t,
      0 ≤ t → t ≤ T → T - t < δ →
      (∫ τ in t..T, ∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXT
          (F.finite (s j)).toGalerkinFamily (a (s j)) τ x) ^ 2) < η) := by
  constructor
  · intro hq
    have hv := edp079P5_velocity_strong_of_velocityX_strong hL.le F a s v q M.velocity hq
    have hv' := EDP079P4StrongLimit.of_Lp hv
      (fun j => (edp079P4_velocity_mem F a T (s j)).coeFn_toLp) EventuallyEq.rfl
    have hq' := EDP079P4StrongLimit.of_Lp hq
      (fun j => (edp079P4_velocityX_mem F a T (s j)).coeFn_toLp) EventuallyEq.rfl
    let η : EDP079P5EnergyTest T :=
      edp079P5EnergyTestOfWeight (fun _ => 1) continuous_const (fun _ _ => zero_le_one)
    have heq := edp079_limit_energy_equality_on_interval F a hL hT.le hρ hP hVp
      hs ha hB hK M hv' hq' hinit η
    refine ⟨heq, ?_⟩
    apply (edp079P5_velocityX_strong_iff_full_terminal_tail_of_local_error
      hL.le hT F a s q ?_).1 hq
    intro t ht
    exact edp079P5_local_viscous_error_of_energy_equality hL hT.le ht
      hρ hν hγ F a hP hVp hs ha hB hK M hinit heq
  · rintro ⟨heq, htail⟩
    have htail' : ∀ η > 0, ∃ δ > 0, ∃ N, ∀ j ≥ N, ∀ t,
        0 ≤ t → t ≤ T → T - t < δ →
        (∫ τ in t..T, ∫ x in (0 : ℝ)..L,
          (edp079GalerkinFieldXT
            (F.finite (s j)).toGalerkinFamily (a (s j)) τ x) ^ 2) < η := by
      intro η hη
      obtain ⟨δ, hδ, hδall⟩ := htail η hη
      exact ⟨δ, hδ, 0, fun j _ t ht₀ htT ht => hδall j t ht₀ htT ht⟩
    exact (edp079P5_viscous_strong_of_energy_equality_and_terminal_tail
      hL hT hρ hν hγ F a hP hVp hs ha hB hK M hinit heq htail').1

/-- Under interior energy convergence and a left trace, H2 is equivalent to
one weighted energy identity and recovery of the terminal Galerkin energy. -/
theorem edp079P5_viscous_strong_iff_energy_equality_and_endpoint_recovery
    {L T ρ ν γ ε κ c B K E₀ A : ℝ} (hL : 0 < L) (hT : 0 < T)
    (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ)
    (F : EDP079SpectralEigenGalerkinFamily L) (a : ∀ n, EDP079GalerkinTrajectory n)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y) (hVp : Continuous Vprime)
    (hs : ∀ n t, t ∈ Set.Icc 0 T → ∀ k : Fin n,
      edp079GalerkinTrajectoryModeResidual (F.finite n).toGalerkinFamily
        (a n) ρ ν γ ε κ c Vprime t k = 0)
    (ha : ∀ n, Continuous (a n).dAcceleration)
    (hB : ∀ n t, t ∈ Set.Icc 0 T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField F a n (t,x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc 0 T →
      (∫ x in (0 : ℝ)..L, edp079P4VelocityField F a n (t,x) ^ 2) ≤ K)
    {u₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)} {s : ℕ → ℕ}
    {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (hinit : Tendsto (fun j => edp079GalerkinEnergy
        (F.finite (s j)).toGalerkinFamily (a (s j)) ρ ε c P 0) atTop (nhds E₀))
    (limitEnergy : ℝ → ℝ)
    (hInterior : ∀ t, 0 ≤ t → t < T → Tendsto (fun j =>
      edp079GalerkinEnergy (F.finite (s j)).toGalerkinFamily
        (a (s j)) ρ ε c P t) atTop (nhds (limitEnergy t)))
    (hTrace : ∀ η > 0, ∃ δ > 0, ∀ t,
      0 ≤ t → t ≤ T → T - t < δ → |limitEnergy t - A| < η) :
    Tendsto (fun j => (edp079P4_velocityX_mem F a T (s j)).toLp
      (edp079P4VelocityXField F a (s j))) atTop (nhds q) ↔
    (let η : EDP079P5EnergyTest T :=
        edp079P5EnergyTestOfWeight (fun _ => 1) continuous_const (fun _ _ => zero_le_one);
      edp079P5Energy (edp079P3SpacetimeMeasure T L) (fun z => -η.eta' z.1)
          ρ ε c P u p w v +
        edp079P5DissipationWork (edp079P3SpacetimeMeasure T L)
          (fun z => η.eta z.1) ν γ κ p v q = η.eta 0 * E₀) ∧
    Tendsto (fun j => edp079GalerkinEnergy (F.finite (s j)).toGalerkinFamily
      (a (s j)) ρ ε c P T) atTop (nhds A) := by
  have hstrong := edp079P5_viscous_strong_iff_energy_equality_and_terminal_tail
    hL hT hρ hν hγ F a hP hVp hs ha hB hK M hinit
  have hterminal := edp079P5_endpoint_energy_iff_uniform_terminal_dissipation
    hL hT hν hγ F a s hP hVp hs ha hB hK limitEnergy hInterior hTrace
  exact hstrong.trans (and_congr_right fun _ => hterminal.symm)

/-- Bounded scalar energy with a terminal layer. This is not a Galerkin
trajectory or a solution of EDP 079. -/
def edp079P5TerminalLayerEnergy (n : ℕ) (t : ℝ) : ℝ :=
  min 1 (max 0 (((n : ℝ) + 1) * (1 - t)))

/-- Bounded continuous energies may converge at every interior time to a
continuous limiting trace while losing one unit of energy at the endpoint.
Their associated cumulative dissipation `1 - E` satisfies an exact balance.
Thus these scalar assumptions alone cannot establish endpoint recovery or H3. -/
theorem edp079P5_terminal_energy_layer_obstruction :
    (∀ n, Continuous (edp079P5TerminalLayerEnergy n)) ∧
    (∀ n t, 0 ≤ edp079P5TerminalLayerEnergy n t ∧
      edp079P5TerminalLayerEnergy n t ≤ 1) ∧
    (∀ n t, edp079P5TerminalLayerEnergy n t +
      (1 - edp079P5TerminalLayerEnergy n t) = 1) ∧
    (∀ n, edp079P5TerminalLayerEnergy n 0 = 1) ∧
    (∀ n t u, t ≤ u →
      edp079P5TerminalLayerEnergy n u ≤ edp079P5TerminalLayerEnergy n t) ∧
    (∀ t < (1 : ℝ), Tendsto (fun n => edp079P5TerminalLayerEnergy n t)
      atTop (nhds 1)) ∧
    (∀ n, edp079P5TerminalLayerEnergy n 1 = 0) ∧
    ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ 1 - t < δ ∧
      edp079P5TerminalLayerEnergy n t - edp079P5TerminalLayerEnergy n 1 = 1 := by
  have hwidth : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    unfold edp079P5TerminalLayerEnergy
    fun_prop
  · intro n t
    constructor
    · exact le_min zero_le_one (le_max_left _ _)
    · exact min_le_left _ _
  · intro n t
    ring
  · intro n
    unfold edp079P5TerminalLayerEnergy
    simp only [sub_zero, mul_one]
    rw [min_eq_left]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact le_trans (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1) (le_max_right _ _)
  · intro n t u htu
    unfold edp079P5TerminalLayerEnergy
    apply min_le_min_left
    apply max_le_max_left
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · intro t ht
    have hsmall : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < 1 - t :=
      hwidth.eventually (Iio_mem_nhds (by linarith))
    have hevent : (fun n => edp079P5TerminalLayerEnergy n t) =ᶠ[atTop]
        fun _ => (1 : ℝ) := by
      filter_upwards [hsmall] with n hn
      have hk : 0 < (n : ℝ) + 1 := by positivity
      have hmul := (div_lt_iff₀ hk).1 hn
      unfold edp079P5TerminalLayerEnergy
      rw [min_eq_left]
      exact le_trans (le_of_lt (by nlinarith : 1 < ((n : ℝ) + 1) * (1 - t)))
        (le_max_right _ _)
    exact tendsto_const_nhds.congr' hevent.symm
  · intro n
    simp [edp079P5TerminalLayerEnergy]
  · intro δ hδ
    have hsmall : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < δ :=
      hwidth.eventually (Iio_mem_nhds hδ)
    filter_upwards [hsmall] with n hn
    let k : ℝ := (n : ℝ) + 1
    let t : ℝ := 1 - 1 / k
    have hk : 0 < k := by dsimp [k]; positivity
    have hkone : 1 ≤ k := by dsimp [k]; have := Nat.cast_nonneg (α := ℝ) n; linarith
    have hwidthle : 1 / k ≤ 1 := by
      apply (div_le_iff₀ hk).2
      linarith
    have ht0 : 0 ≤ t := by dsimp [t]; linarith
    have ht1 : t ≤ 1 := by
      dsimp [t]
      have h := div_nonneg (show (0 : ℝ) ≤ 1 by norm_num) hk.le
      linarith
    have hnear : 1 - t < δ := by dsimp [t, k]; linarith
    have hE : edp079P5TerminalLayerEnergy n t = 1 := by
      have hprod : k * (1 - t) = 1 := by
        dsimp [t]
        field_simp
        ring
      simp only [edp079P5TerminalLayerEnergy, ← show k = (n : ℝ) + 1 by rfl,
        hprod, max_eq_right zero_le_one, min_self]
    refine ⟨t, ht0, ht1, hnear, ?_⟩
    rw [hE]
    simp [edp079P5TerminalLayerEnergy]

/-- On `[0,1]`, the energy is exactly the remaining mass of a nonnegative
constant dissipation density supported on the shrinking terminal layer. -/
theorem edp079P5_terminal_layer_energy_eq_dissipation
    (n : ℕ) {t : ℝ} (ht₁ : t ≤ 1) :
    edp079P5TerminalLayerEnergy n t =
      ((n : ℝ) + 1) *
        (∫ _τ in max t (1 - 1 / ((n : ℝ) + 1))..(1 : ℝ), (1 : ℝ)) := by
  let k : ℝ := (n : ℝ) + 1
  have hk : 0 < k := by dsimp [k]; positivity
  have hkne : k ≠ 0 := ne_of_gt hk
  have htpos : 0 ≤ k * (1 - t) := mul_nonneg hk.le (by linarith)
  have hunit : k * (1 - (1 - 1 / k)) = 1 := by
    field_simp
    ring
  change min 1 (max 0 (k * (1 - t))) =
    k * (∫ _τ in max t (1 - 1 / k)..(1 : ℝ), (1 : ℝ))
  rw [max_eq_right htpos, intervalIntegral.integral_const]
  simp only [smul_eq_mul, mul_one]
  by_cases h : t ≤ 1 - 1 / k
  · rw [max_eq_right h, min_eq_left]
    · exact hunit.symm
    · nlinarith
  · have hh : 1 - 1 / k ≤ t := le_of_not_ge h
    rw [max_eq_left hh, min_eq_right]
    nlinarith

/-- No subsequence escaping to infinity removes the terminal layer. -/
theorem edp079P5_terminal_layer_no_subsequence_uniform_drop
    (s : ℕ → ℕ) (hs : Tendsto s atTop atTop) :
    ¬ (∀ η > 0, ∃ δ > 0, ∀ j t,
      0 ≤ t → t ≤ 1 → 1 - t < δ →
      edp079P5TerminalLayerEnergy (s j) t -
        edp079P5TerminalLayerEnergy (s j) 1 < η) := by
  intro htail
  obtain ⟨δ, hδ, hsmall⟩ := htail (1 / 2) (by norm_num)
  obtain ⟨_, _, _, _, _, _, _, hlayer⟩ := edp079P5_terminal_energy_layer_obstruction
  obtain ⟨j, hj⟩ := (hs.eventually (hlayer δ hδ)).exists
  obtain ⟨t, ht₀, ht₁, htδ, hdrop⟩ := hj
  have h := hsmall j t ht₀ ht₁ htδ
  linarith

/-- A unit mass concentrated on a terminal interval has vanishing
`1-t`-weighted mass. This is a scalar example, not a Galerkin solution. -/
theorem edp079P5_endpoint_concentration (n : ℕ) :
    let k : ℝ := n + 1
    k * (∫ _t in (1 - 1 / k)..(1 : ℝ), (1 : ℝ)) = 1 ∧
      k * (∫ t in (1 - 1 / k)..(1 : ℝ), 1 - t) = 1 / (2 * k) := by
  let k : ℝ := n + 1
  have hk : 0 < k := by dsimp [k]; positivity
  have hki : k ≠ 0 := ne_of_gt hk
  constructor
  · simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    field_simp
    ring
  · rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun t : ℝ => t)
        (intervalIntegrable_const)
        (continuous_id.intervalIntegrable _ _), intervalIntegral.integral_const,
      integral_id]
    simp only [smul_eq_mul, mul_one]
    field_simp
    ring

theorem edp079P5_endpoint_concentration_weight_tendsto :
    Tendsto (fun n : ℕ =>
      ((n : ℝ) + 1) * (∫ t in (1 - 1 / ((n : ℝ) + 1))..(1 : ℝ), 1 - t))
      atTop (nhds 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2 : ℝ)
  have heq : (fun n : ℕ =>
      ((n : ℝ) + 1) * (∫ t in (1 - 1 / ((n : ℝ) + 1))..(1 : ℝ), 1 - t)) =
      fun n : ℕ => (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1)) := by
    funext n
    rw [(edp079P5_endpoint_concentration n).2]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [heq]
  simpa using h

/-- The unit-mass terminal layers eventually lie inside every fixed
neighborhood of `T = 1`, while their `1-t`-weighted mass vanishes. Thus
vanishing-terminal-weight tests alone cannot provide uniform tail control. -/
theorem edp079P5_endpoint_concentration_obstructs_uniform_tail :
    (∀ n : ℕ, let k : ℝ := n + 1
      k * (∫ _t in (1 - 1 / k)..(1 : ℝ), (1 : ℝ)) = 1) ∧
    Tendsto (fun n : ℕ =>
      ((n : ℝ) + 1) *
        (∫ t in (1 - 1 / ((n : ℝ) + 1))..(1 : ℝ), 1 - t))
      atTop (nhds 0) ∧
    ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      1 - 1 / ((n : ℝ) + 1) ∈ Set.Icc (1 - δ) 1 := by
  refine ⟨?_, edp079P5_endpoint_concentration_weight_tendsto, ?_⟩
  · intro n
    exact (edp079P5_endpoint_concentration n).1
  · intro δ hδ
    have hsmall : ∀ᶠ n : ℕ in atTop,
        1 / ((n : ℝ) + 1) < δ :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (Iio_mem_nhds hδ)
    filter_upwards [hsmall] with n hn
    change 1 - δ ≤ 1 - 1 / ((n : ℝ) + 1) ∧
      1 - 1 / ((n : ℝ) + 1) ≤ 1
    constructor
    · linarith
    · have hpos : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
      linarith

/-- A unit of kinetic energy moving to a fresh mode at each index. This is an
abstract modal sequence, not a Galerkin solution. -/
def edp079P5MovingModeCoefficient (n k : ℕ) : ℝ :=
  if k = n then 1 else 0

/-- Uniform modal-energy bounds and convergence of every fixed coordinate do
not by themselves imply uniform high-frequency tail control. -/
theorem edp079P5_moving_mode_energy_concentration :
    (∀ k, Tendsto (fun n => edp079P5MovingModeCoefficient n k)
      atTop (nhds 0)) ∧
    (∀ n, (∑ k ∈ Finset.range (n + 1),
      (edp079P5MovingModeCoefficient n k) ^ 2) = 1) ∧
    (∀ K, ∀ᶠ n : ℕ in atTop,
      (∑ k ∈ Finset.Ico K (n + 1),
        (edp079P5MovingModeCoefficient n k) ^ 2) = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    have hzero :
        (fun n => edp079P5MovingModeCoefficient n k) =ᶠ[atTop]
          fun _ => (0 : ℝ) := by
      filter_upwards [eventually_gt_atTop k] with n hn
      simp [edp079P5MovingModeCoefficient, Nat.ne_of_lt hn]
    exact tendsto_const_nhds.congr' hzero.symm
  · intro n
    rw [Finset.sum_eq_single n]
    · simp [edp079P5MovingModeCoefficient]
    · intro k hk hkn
      simp [edp079P5MovingModeCoefficient, hkn]
    · intro hnot
      exact (hnot (by simp)).elim
  · intro K
    filter_upwards [eventually_ge_atTop K] with n hn
    rw [Finset.sum_eq_single n]
    · simp [edp079P5MovingModeCoefficient]
    · intro k hk hkn
      simp [edp079P5MovingModeCoefficient, hkn]
    · intro hnot
      exact (hnot (Finset.mem_Ico.mpr ⟨hn, by omega⟩)).elim

#print axioms edp079P5_weighted_square_defect_iff
#print axioms edp079P5_weighted_square_defect_limit
#print axioms edp079P5_modal_velocityX_defect_limit
#print axioms edp079P5_l2_weak_sequence_no_square_recovery
#print axioms edp079P5_strong_of_weak_and_square_convergence
#print axioms edp079P5_strong_of_weak_and_square_upper_bound
#print axioms edp079P5_exact_balance_eliminates_two_defects
#print axioms edp079P5_terminal_energy_tendsto_of_uniform_drop
#print axioms edp079P5_terminal_tail_from_total_and_interior_recovery
#print axioms edp079P5_terminal_tail_of_endpoint_energy
#print axioms edp079P5_terminal_tail_of_endpoint_energy_lower
#print axioms edp079P5_strong_of_local_error_and_tail
#print axioms edp079P5_tail_of_strong
#print axioms edp079P5_tail_all_of_asymptotic
#print axioms edp079P5_modal_velocityX_strong_of_square_upper_bound
#print axioms edp079P5_velocity_strong_of_velocityX_strong
#print axioms edp079P5_modal_velocity_pair_strong_of_square_limsup
#print axioms edp079_limit_energy_equality_of_square_recovery
#print axioms edp079_limit_energy_equality_of_square_limsup
#print axioms edp079_limit_energy_equality_of_viscous_square_recovery
#print axioms edp079P5_viscous_square_of_combined_recovery
#print axioms edp079P5_combined_dissipation_recovery_iff
#print axioms edp079_limit_energy_equality_of_combined_dissipation_recovery
#print axioms edp079P5_local_error_of_weighted_square_recovery
#print axioms edp079P5_local_viscous_error_of_energy_equality
#print axioms edp079P5_cutoff_complement_measure_tendsto
#print axioms edp079P5_exists_interior_time_cutoffs
#print axioms edp079P5_velocityX_terminal_complement_integral
#print axioms edp079P5_velocityX_terminal_integral_mono
#print axioms edp079P5_terminal_tail_on_cutoffs_iff
#print axioms edp079P5_terminal_tail_asymptotic_iff_uniform
#print axioms edp079P5_velocityX_strong_iff_terminal_tail_of_local_error
#print axioms edp079P5_velocityX_strong_iff_uniform_terminal_tail_of_local_error
#print axioms edp079P5_velocityX_strong_iff_full_terminal_tail_of_local_error
#print axioms edp079P5_subsequence_terminal_dissipation_iff_energy_drop
#print axioms edp079P5_endpoint_energy_iff_uniform_terminal_dissipation
#print axioms edp079P5_endpoint_energy_lower_iff_uniform_terminal_dissipation
#print axioms edp079P5_viscous_strong_of_energy_equality_and_terminal_tail
#print axioms edp079P5_viscous_strong_iff_energy_equality_and_terminal_tail
#print axioms edp079P5_viscous_strong_iff_energy_equality_and_endpoint_recovery
#print axioms edp079P5_terminal_energy_layer_obstruction
#print axioms edp079P5_terminal_layer_energy_eq_dissipation
#print axioms edp079P5_terminal_layer_no_subsequence_uniform_drop
#print axioms edp079P5_endpoint_concentration
#print axioms edp079P5_endpoint_concentration_weight_tendsto
#print axioms edp079P5_endpoint_concentration_obstructs_uniform_tail
#print axioms edp079P5_moving_mode_energy_concentration

end EDP079

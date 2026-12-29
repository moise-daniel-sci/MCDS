module

public import MCDS.EDP079SpectralEigenGalerkin
public import MCDS.EDP079SpectralFractionH1

@[expose] public section

open Filter Topology MeasureTheory

namespace EDP079

/-- The uniform lower `A^(1/4)`-to-`H¹` comparison. -/
def EDP079SpectralQuarterH1LowerBound
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L) (c : ℝ) : Prop :=
  0 < c ∧ ∀ N (v : EDP079GalerkinCoefficients N),
    c * (∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) * v i ^ 2) ≤
      ∫ x in (0 : ℝ)..L,
        (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily v x) ^ 2

/-- The dyadic construction gives a positive lower constant independent of `N`. -/
theorem edp079P3_quarter_lower_dyadic
    {L : ℝ} (hL : 0 < L) (family : EDP079SpectralEigenGalerkinFamily L) :
    EDP079SpectralQuarterH1LowerBound family
      (1 / (1 + 5 * (4 * (1 + Real.pi ^ 4) / Real.pi ^ 2 +
        (6053 / 105 : ℝ) * (2 * Real.sqrt 2 / (Real.sqrt 2 - 1))))) := by
  have hsqrt : 1 < Real.sqrt 2 := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hn := Real.sqrt_nonneg 2
    nlinarith
  let C : ℝ := 1 + 5 * (4 * (1 + Real.pi ^ 4) / Real.pi ^ 2 +
    (6053 / 105 : ℝ) * (2 * Real.sqrt 2 / (Real.sqrt 2 - 1)))
  have hC : 0 < C := by dsimp [C]; positivity
  change EDP079SpectralQuarterH1LowerBound family (1 / C)
  refine ⟨by positivity, ?_⟩
  intro N v
  have h := edp079FractionH1_quarter_spectral_le_gradient L hL family v
  change _ ≤ C * _ at h
  calc
    (1 / C) * (∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) * v i ^ 2) =
        (∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) * v i ^ 2) / C := by ring
    _ ≤ _ := (div_le_iff₀ hC).2 (by simpa [mul_comm] using h)

/-- The same dyadic constant controls the inertial form by viscous dissipation. -/
theorem edp079P3_half_H1_coupling_dyadic
    {L : ℝ} (hL : 0 < L) (family : EDP079SpectralEigenGalerkinFamily L) :
    EDP079SpectralHalfH1Coupling family
      (1 + 5 * (4 * (1 + Real.pi ^ 4) / Real.pi ^ 2 +
        (6053 / 105 : ℝ) * (2 * Real.sqrt 2 / (Real.sqrt 2 - 1)))) := by
  have hsqrt : 1 < Real.sqrt 2 := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hn := Real.sqrt_nonneg 2
    nlinarith
  exact ⟨by positivity, fun _ v =>
    edp079FractionH1_quarter_spectral_le_gradient L hL family v⟩

/-- Modal prefix truncation inside a finite Galerkin space. -/
def edp079P3_truncateCoefficients {N : ℕ} (m : ℕ)
    (v : EDP079GalerkinCoefficients N) : EDP079GalerkinCoefficients N :=
  fun i => if i.val < m then v i else 0

/-- Every modal prefix projection is bounded in the physical `H¹` seminorm
with a constant independent of both the prefix and Galerkin dimensions. -/
theorem edp079P3_truncation_gradient_bound {L : ℝ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L) {N : ℕ}
    (m : ℕ) (v : EDP079GalerkinCoefficients N) :
    (∫ x in (0 : ℝ)..L,
      (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily
        (edp079P3_truncateCoefficients m v) x) ^ 2) ≤
      (1 + 5 * (4 * (1 + Real.pi ^ 4) / Real.pi ^ 2 +
        (6053 / 105 : ℝ) * (2 * Real.sqrt 2 / (Real.sqrt 2 - 1)))) *
        ∫ x in (0 : ℝ)..L,
          (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily v x) ^ 2 := by
  have hprefix :
      (∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) *
        (edp079P3_truncateCoefficients m v i) ^ 2) ≤
      ∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) * v i ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i.val < m
    · simp [edp079P3_truncateCoefficients, hi]
    · simpa [edp079P3_truncateCoefficients, hi] using
        (mul_nonneg (Real.sqrt_nonneg (family.eigenvalue i.val)) (sq_nonneg (v i)))
  exact (edp079SpectralEigen_gradient_le_half_spectral hL family
    (edp079P3_truncateCoefficients m v)).trans
      (hprefix.trans ((edp079P3_half_H1_coupling_dyadic hL family).2 N v))

#print axioms edp079P3_truncation_gradient_bound

/-- Integral-discretized instance of the uniform lower comparison, with
`c₁ = π / (2 (1 + 3C))`. -/
theorem edp079P3_quarter_lower_dyadic_integral
    {L : ℝ} (hL : 0 < L) (family : EDP079SpectralEigenGalerkinFamily L) :
    EDP079SpectralQuarterH1LowerBound family
      (Real.pi / (2 * (1 + 3 * (4 * (1 + Real.pi ^ 4) / Real.pi ^ 2 +
        (6053 / 105 : ℝ) * (2 * Real.sqrt 2 / (Real.sqrt 2 - 1)))))) := by
  have hsqrt : 1 < Real.sqrt 2 := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hn := Real.sqrt_nonneg 2
    nlinarith
  let C : ℝ := 1 + 3 * (4 * (1 + Real.pi ^ 4) / Real.pi ^ 2 +
    (6053 / 105 : ℝ) * (2 * Real.sqrt 2 / (Real.sqrt 2 - 1)))
  have hC : 0 < C := by dsimp [C]; positivity
  change EDP079SpectralQuarterH1LowerBound family (Real.pi / (2 * C))
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨by positivity, ?_⟩
  intro N v
  have h := edp079FractionH1_quarter_spectral_integral_le_gradient L hL family v
  change _ ≤ C * _ at h
  calc
    Real.pi / (2 * C) * (∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) * v i ^ 2) =
        ((Real.pi / 2) * ∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) * v i ^ 2) / C := by
      field_simp
    _ ≤ _ := (div_le_iff₀ hC).2 (by simpa [mul_comm] using h)

/-- An integrable K-cost controlled uniformly by the gradient yields the
quarter-spectral lower bound. Constructing that cost is an explicit premise. -/
theorem edp079P3_quarter_lower_of_integrable_K_cost
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    {C : ℝ} (hC : 0 < C)
    (hcost : ∀ N (a : EDP079GalerkinCoefficients N), ∃ g : ℝ → ℝ,
      IntegrableOn g (Set.Ioi 0) ∧
      (∀ t ∈ Set.Ioi (0 : ℝ),
        (∑ i : Fin N, (t ^ 2 * family.eigenvalue i.val /
          (1 + t ^ 2 * family.eigenvalue i.val)) * a i ^ 2) ≤ t ^ 2 * g t) ∧
      (∫ t in Set.Ioi (0 : ℝ), g t) ≤ C *
        ∫ x in (0 : ℝ)..L,
          (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily a x) ^ 2) :
    EDP079SpectralQuarterH1LowerBound family (Real.pi / (2 * C)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨by positivity, ?_⟩
  intro N a
  obtain ⟨g, hg, hpoint, hintegral⟩ := hcost N a
  have h := edp079FractionH1K_energy_le_integrable_cost family a g hg hpoint
  have hfactor : 0 ≤ 2 / Real.pi := by positivity
  have hm := mul_le_mul_of_nonneg_left hintegral hfactor
  have hd : 0 < 2 * C := by positivity
  have hh := h.trans hm
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hd).2
  have hmul := mul_le_mul_of_nonneg_left hh hpi.le
  have hre : Real.pi * (2 / Real.pi *
      (C * ∫ x in (0 : ℝ)..L,
        (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily a x) ^ 2)) =
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily a x) ^ 2) * (2 * C) := by
    field_simp
  rw [hre] at hmul
  exact hmul

/-- Under the explicit lower assumption, both finite-dimensional
quarter-spectral and `H¹` energies are uniformly equivalent. -/
theorem edp079P3_quarter_H1_energy_equivalence
    {L : ℝ} (hL : 0 < L) (family : EDP079SpectralEigenGalerkinFamily L)
    {c₁ : ℝ} (hquarter : EDP079SpectralQuarterH1LowerBound family c₁) :
    0 < c₁ ∧ ∀ N (v : EDP079GalerkinCoefficients N),
      c₁ * (∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) * v i ^ 2) ≤
        (∫ x in (0 : ℝ)..L,
          (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily v x) ^ 2) ∧
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinApproximationX (family.finite N).toGalerkinFamily v x) ^ 2) ≤
        ∑ i : Fin N, Real.sqrt (family.eigenvalue i.val) * v i ^ 2 := by
  refine ⟨hquarter.1, fun N v => ⟨hquarter.2 N v, ?_⟩⟩
  exact edp079SpectralEigen_gradient_le_half_spectral hL family v

/-- Uniform time-integrated half-spectral energy from the conditional
small-energy virial balance and the explicit velocity dissipation bound. -/
theorem edp079P3_uniform_virial_bound
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    (trajectory : ∀ N, EDP079GalerkinTrajectory N)
    (T ε c C E A η R D ρ c₁ : ℝ)
    (J Jdot X M I G : ℕ → ℝ → ℝ)
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hη : 0 < η) (hρ : 0 ≤ ρ)
    (hsmall : |c| * C * E + η < ε)
    (hquarter : EDP079SpectralQuarterH1LowerBound family c₁)
    (hJcont : ∀ n, ContinuousOn (J n) (Set.Icc (0 : ℝ) T))
    (hJderiv : ∀ n (t : ℝ), t ∈ Set.Ioo (0 : ℝ) T → HasDerivAt (J n) (Jdot n t) t)
    (hJint : ∀ n, IntervalIntegrable (Jdot n) volume 0 T)
    (hXint : ∀ n, IntervalIntegrable (fun t => X n t ^ 2) volume 0 T)
    (hIint : ∀ n, IntervalIntegrable (I n) volume 0 T)
    (hGint : ∀ n, IntervalIntegrable (G n) volume 0 T)
    (hVint : ∀ n, IntervalIntegrable (fun t => ρ * ∑ i : Fin n,
      Real.sqrt (family.eigenvalue i.val) * (trajectory n).dVelocity t i ^ 2) volume 0 T)
    (hDint : ∀ n, IntervalIntegrable (fun t => ∫ x in (0 : ℝ)..L,
      (edp079GalerkinFieldXT (family.finite n).toGalerkinFamily (trajectory n) t x) ^ 2)
      volume 0 T)
    (hbalance : ∀ n (t : ℝ), t ∈ Set.Icc (0 : ℝ) T →
      Jdot n t = ρ * (∑ i : Fin n,
        Real.sqrt (family.eigenvalue i.val) * (trajectory n).dVelocity t i ^ 2) -
        (ε * X n t ^ 2 + I n t) - G n t)
    (hX : ∀ n (t : ℝ), t ∈ Set.Icc (0 : ℝ) T → 0 ≤ X n t)
    (hM : ∀ n (t : ℝ), t ∈ Set.Icc (0 : ℝ) T → M n t ^ 2 ≤ E)
    (hflux : ∀ n (t : ℝ), t ∈ Set.Icc (0 : ℝ) T →
      -I n t ≤ A * X n t * Real.sqrt (X n t) +
        (|c| * C * M n t ^ 2) * X n t ^ 2)
    (hdiss : ∀ n,
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXT (family.finite n).toGalerkinFamily (trajectory n) t x) ^ 2)
        ≤ D)
    (hremaining : ∀ n, -(∫ t in (0 : ℝ)..T, G n t) + J n 0 - J n T ≤ R) :
    ∀ n, (∫ t in (0 : ℝ)..T, X n t ^ 2) ≤
      (ρ * (1 / c₁) * D + R + T * (A ^ 4 / (8 * η ^ 3))) /
        (ε - |c| * C * E - η) := by
  intro n
  have hCvel : EDP079SpectralHalfH1Coupling family (1 / c₁) :=
    edp079SpectralHalfH1Coupling_of_normalized_lower family hquarter.1
      ((edp079SpectralNormalized_lower_iff family c₁).mpr hquarter.2)
  let V : ℝ → ℝ := fun t => ρ * ∑ i : Fin n,
    Real.sqrt (family.eigenvalue i.val) * (trajectory n).dVelocity t i ^ 2
  let Q : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..L,
    (edp079GalerkinFieldXT (family.finite n).toGalerkinFamily (trajectory n) t x) ^ 2
  have hvel : ∀ t ∈ Set.Icc (0 : ℝ) T, V t ≤ (ρ * (1 / c₁)) * Q t := by
    intro t ht
    have h := edp079SpectralHalf_velocity_control family (trajectory n) (1 / c₁) t hCvel
    dsimp [V, Q]
    nlinarith
  have hVbound : (∫ t in (0 : ℝ)..T, V t) ≤ ρ * (1 / c₁) * D := by
    have hm := intervalIntegral.integral_mono_on hT (hVint n)
      ((hDint n).const_mul (ρ * (1 / c₁))) hvel
    have hm' : (∫ t in (0 : ℝ)..T, V t) ≤
        (ρ * (1 / c₁)) * ∫ t in (0 : ℝ)..T, Q t := by
      calc
        _ ≤ ∫ t in (0 : ℝ)..T, (ρ * (1 / c₁)) * Q t := hm
        _ = _ := intervalIntegral.integral_const_mul _ _
    exact hm'.trans (mul_le_mul_of_nonneg_left (hdiss n)
      (mul_nonneg hρ (one_div_nonneg.mpr hquarter.1.le)))
  have hcontrol : (∫ t in (0 : ℝ)..T, V t) -
      (∫ t in (0 : ℝ)..T, G n t) + J n 0 - J n T ≤
      ρ * (1 / c₁) * D + R := by linarith [hremaining n]
  have h := edp079SpectralHalf_integrated_small_energy_bound
    T ε c C E A η (ρ * (1 / c₁) * D + R) (J n) (Jdot n) (X n) (M n)
    (I n) V (G n) hT hC hη hsmall (hJcont n) (hJderiv n) (hJint n)
    (hXint n) (hIint n) (hVint n) (hGint n) (hbalance n) (hX n)
    (hM n) (hflux n) hcontrol
  apply (le_div_iff₀ h.1).2
  simpa only [mul_comm] using h.2

/-- A uniform spectral tail and compact low-frequency trajectories yield an
actual strongly convergent subsequence in the complete target space. -/
theorem edp079P3_subsequence_of_spectral_tail
    {H : Type*} [NormedAddCommGroup H] [CompleteSpace H]
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    (v : ℕ → H) (low : ℕ → ℕ → H) {B : ℝ}
    (hlow : ∀ k, TotallyBounded (Set.range (fun n => low n k)))
    (htail : ∀ n k, ‖v n - low n k‖ ^ 2 ≤
      B / Real.sqrt (family.eigenvalue k)) :
    ∃ (limit : H) (s : ℕ → ℕ), StrictMono s ∧
      Tendsto (fun n => v (s n)) atTop (𝓝 limit) := by
  have hsqrt : Tendsto (fun k : ℕ => Real.sqrt (family.eigenvalue k)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp family.eigenvalue_tendsto
  have htotal : TotallyBounded (Set.range v) := by
    apply Metric.totallyBounded_iff.mpr
    intro ε hε
    have hε2 : 0 < (ε / 2) ^ 2 := sq_pos_of_pos (by positivity)
    obtain ⟨k, hk⟩ := Filter.eventually_atTop.1
      ((tendsto_atTop.1 hsqrt) (B / (ε / 2) ^ 2 + 1))
    have hlarge : B / (ε / 2) ^ 2 < Real.sqrt (family.eigenvalue k) := by
      have h := hk k le_rfl
      linarith
    have hden : 0 < Real.sqrt (family.eigenvalue k) :=
      Real.sqrt_pos.mpr (family.eigenvalue_pos k)
    have hratio : B / Real.sqrt (family.eigenvalue k) < (ε / 2) ^ 2 := by
      apply (div_lt_iff₀ hden).2
      have h := (div_lt_iff₀ hε2).1 hlarge
      nlinarith
    obtain ⟨centers, hfinite, hcover⟩ :=
      (Metric.totallyBounded_iff.mp (hlow k)) (ε / 2) (by positivity)
    refine ⟨centers, hfinite, ?_⟩
    rintro x ⟨n, rfl⟩
    have hpn : low n k ∈ ⋃ y ∈ centers, Metric.ball y (ε / 2) :=
      hcover ⟨n, rfl⟩
    simp only [Set.mem_iUnion] at hpn ⊢
    obtain ⟨y, hy, hdist⟩ := hpn
    refine ⟨y, hy, ?_⟩
    have hsq := (htail n k).trans_lt hratio
    have hnorm : ‖v n - low n k‖ < ε / 2 := by
      have hn := norm_nonneg (v n - low n k)
      nlinarith
    have hdist' : dist (v n) (low n k) < ε / 2 := by
      simpa only [dist_eq_norm] using hnorm
    have hdist'' : dist (low n k) y < ε / 2 := hdist
    have htri := dist_triangle (v n) (low n k) y
    change dist (v n) y < ε
    linarith
  have hc : IsCompact (closure (Set.range v)) :=
    htotal.closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨z, hz, s, hs, hconv⟩ :=
    hc.tendsto_subseq (fun n => subset_closure ⟨n, rfl⟩)
  exact ⟨z, s, hs, hconv⟩

/-- Curvature energy in the modes at or above the cutoff. -/
noncomputable def edp079P3CurvatureTail
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    (trajectory : ∀ N, EDP079GalerkinTrajectory N) (n k : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => k ≤ i.val),
    family.eigenvalue i.val * (trajectory n).d t i ^ 2

/-- The integrated `λ^(3/2)` energy controls modal curvature tails by
`B / sqrt(λ_k)`. -/
theorem edp079P3_modal_tail_energy_bound
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    (trajectory : ∀ N, EDP079GalerkinTrajectory N)
    (T : ℝ) (X : ℕ → ℝ → ℝ)
    {B : ℝ} (hT : 0 ≤ T)
    (hXint : ∀ n, IntervalIntegrable (fun t => X n t ^ 2) volume 0 T)
    (htailint : ∀ n k, IntervalIntegrable (edp079P3CurvatureTail family trajectory n k) volume 0 T)
    (hweight : ∀ n (t : ℝ), t ∈ Set.Icc (0 : ℝ) T →
      X n t ^ 2 = ∑ i : Fin n,
        (family.eigenvalue i.val * Real.sqrt (family.eigenvalue i.val)) *
          (trajectory n).d t i ^ 2)
    (hbound : ∀ n, (∫ t in (0 : ℝ)..T, X n t ^ 2) ≤ B) :
    ∀ n k, (∫ t in (0 : ℝ)..T, edp079P3CurvatureTail family trajectory n k t) ≤
      B / Real.sqrt (family.eigenvalue k) := by
  intro n k
  have hr : 0 < Real.sqrt (family.eigenvalue k) :=
    Real.sqrt_pos.mpr (family.eigenvalue_pos k)
  have hpoint : ∀ t ∈ Set.Icc (0 : ℝ) T,
      Real.sqrt (family.eigenvalue k) * edp079P3CurvatureTail family trajectory n k t ≤ X n t ^ 2 := by
    intro t ht
    rw [hweight n t ht]
    dsimp [edp079P3CurvatureTail]
    rw [Finset.mul_sum]
    calc
      (∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => k ≤ i.val),
        Real.sqrt (family.eigenvalue k) *
          (family.eigenvalue i.val * (trajectory n).d t i ^ 2)) ≤
        ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => k ≤ i.val),
          (family.eigenvalue i.val * Real.sqrt (family.eigenvalue i.val)) *
            (trajectory n).d t i ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hki : k ≤ i.val := (Finset.mem_filter.mp hi).2
        have hmono := Real.sqrt_le_sqrt (family.eigenvalue_strictMono.monotone hki)
        have hpos : 0 ≤ family.eigenvalue i.val * (trajectory n).d t i ^ 2 :=
          mul_nonneg (family.eigenvalue_pos i.val).le (sq_nonneg _)
        nlinarith
      _ ≤ ∑ i : Fin n,
          (family.eigenvalue i.val * Real.sqrt (family.eigenvalue i.val)) *
            (trajectory n).d t i ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i _ _ => mul_nonneg
            (mul_nonneg (family.eigenvalue_pos i.val).le (Real.sqrt_nonneg _)) (sq_nonneg _))
  have hm := intervalIntegral.integral_mono_on hT
    ((htailint n k).const_mul (Real.sqrt (family.eigenvalue k))) (hXint n) hpoint
  rw [intervalIntegral.integral_const_mul] at hm
  have htotal := hbound n
  apply (le_div_iff₀ hr).2
  nlinarith

/-- A spatial representation of the curvature tail transfers the modal bound
to the norm of the projected field. -/
theorem edp079P3_integrated_curvature_tail
    {H : Type*} [NormedAddCommGroup H]
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    (trajectory : ∀ N, EDP079GalerkinTrajectory N)
    (T : ℝ) (X : ℕ → ℝ → ℝ) (v : ℕ → H) (projection : ℕ → H → H)
    {B : ℝ} (hT : 0 ≤ T)
    (hXint : ∀ n, IntervalIntegrable (fun t => X n t ^ 2) volume 0 T)
    (htailint : ∀ n k, IntervalIntegrable (edp079P3CurvatureTail family trajectory n k) volume 0 T)
    (hweight : ∀ n (t : ℝ), t ∈ Set.Icc (0 : ℝ) T →
      X n t ^ 2 = ∑ i : Fin n,
        (family.eigenvalue i.val * Real.sqrt (family.eigenvalue i.val)) *
          (trajectory n).d t i ^ 2)
    (hbound : ∀ n, (∫ t in (0 : ℝ)..T, X n t ^ 2) ≤ B)
    (htail : ∀ n k, ‖v n - projection k (v n)‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..T, edp079P3CurvatureTail family trajectory n k t) :
    ∀ n k, ‖v n - projection k (v n)‖ ^ 2 ≤
      B / Real.sqrt (family.eigenvalue k) := by
  intro n k
  exact (htail n k).trans (edp079P3_modal_tail_energy_bound family trajectory T X
    hT hXint htailint hweight hbound n k)

/-- The integrated spectral estimate and compactness of the low modes yield
strong subsequential convergence; the field/tail representation is explicit. -/
theorem edp079P3_subsequence_of_integrated_spectral_bound
    {H : Type*} [NormedAddCommGroup H] [CompleteSpace H]
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    (trajectory : ∀ N, EDP079GalerkinTrajectory N)
    (T : ℝ) (X : ℕ → ℝ → ℝ) (v : ℕ → H) (projection : ℕ → H → H)
    {B : ℝ} (hT : 0 ≤ T)
    (hXint : ∀ n, IntervalIntegrable (fun t => X n t ^ 2) volume 0 T)
    (htailint : ∀ n k, IntervalIntegrable (edp079P3CurvatureTail family trajectory n k) volume 0 T)
    (hweight : ∀ n (t : ℝ), t ∈ Set.Icc (0 : ℝ) T →
      X n t ^ 2 = ∑ i : Fin n,
        (family.eigenvalue i.val * Real.sqrt (family.eigenvalue i.val)) *
          (trajectory n).d t i ^ 2)
    (hbound : ∀ n, (∫ t in (0 : ℝ)..T, X n t ^ 2) ≤ B)
    (htail : ∀ n k, ‖v n - projection k (v n)‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..T, edp079P3CurvatureTail family trajectory n k t)
    (hlow : ∀ k, TotallyBounded (Set.range (fun n => projection k (v n)))) :
    ∃ (limit : H) (s : ℕ → ℕ), StrictMono s ∧
      Tendsto (fun n => v (s n)) atTop (𝓝 limit) :=
  edp079P3_subsequence_of_spectral_tail family v (fun n k => projection k (v n)) hlow
    (edp079P3_integrated_curvature_tail family trajectory T X v projection hT hXint htailint
      hweight hbound htail)

/-- Conditional P3 assembly: the virial estimate, viscosity control, spectral
tail representation and compact low modes yield a common strong subsequence.
No compactness in time or lower quarter-spectral bound is implicit. -/
theorem edp079P3_virial_to_strong_subsequence
    {H : Type*} [NormedAddCommGroup H] [CompleteSpace H]
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    (trajectory : ∀ N, EDP079GalerkinTrajectory N)
    (T ε c C E A η R D ρ c₁ : ℝ)
    (J Jdot X M I G : ℕ → ℝ → ℝ) (v : ℕ → H) (projection : ℕ → H → H)
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hη : 0 < η) (hρ : 0 ≤ ρ)
    (hsmall : |c| * C * E + η < ε)
    (hquarter : EDP079SpectralQuarterH1LowerBound family c₁)
    (hJcont : ∀ n, ContinuousOn (J n) (Set.Icc (0 : ℝ) T))
    (hJderiv : ∀ n (t : ℝ), t ∈ Set.Ioo (0 : ℝ) T → HasDerivAt (J n) (Jdot n t) t)
    (hJint : ∀ n, IntervalIntegrable (Jdot n) volume 0 T)
    (hXint : ∀ n, IntervalIntegrable (fun t => X n t ^ 2) volume 0 T)
    (hIint : ∀ n, IntervalIntegrable (I n) volume 0 T)
    (hGint : ∀ n, IntervalIntegrable (G n) volume 0 T)
    (hVint : ∀ n, IntervalIntegrable (fun t => ρ * ∑ i : Fin n,
      Real.sqrt (family.eigenvalue i.val) * (trajectory n).dVelocity t i ^ 2) volume 0 T)
    (hDint : ∀ n, IntervalIntegrable (fun t => ∫ x in (0 : ℝ)..L,
      (edp079GalerkinFieldXT (family.finite n).toGalerkinFamily (trajectory n) t x) ^ 2)
      volume 0 T)
    (hbalance : ∀ n (t : ℝ), t ∈ Set.Icc (0 : ℝ) T →
      Jdot n t = ρ * (∑ i : Fin n,
        Real.sqrt (family.eigenvalue i.val) * (trajectory n).dVelocity t i ^ 2) -
        (ε * X n t ^ 2 + I n t) - G n t)
    (hX : ∀ n (t : ℝ), t ∈ Set.Icc (0 : ℝ) T → 0 ≤ X n t)
    (hM : ∀ n (t : ℝ), t ∈ Set.Icc (0 : ℝ) T → M n t ^ 2 ≤ E)
    (hflux : ∀ n (t : ℝ), t ∈ Set.Icc (0 : ℝ) T →
      -I n t ≤ A * X n t * Real.sqrt (X n t) +
        (|c| * C * M n t ^ 2) * X n t ^ 2)
    (hdiss : ∀ n,
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXT (family.finite n).toGalerkinFamily (trajectory n) t x) ^ 2)
        ≤ D)
    (hremaining : ∀ n, -(∫ t in (0 : ℝ)..T, G n t) + J n 0 - J n T ≤ R)
    (htailint : ∀ n k, IntervalIntegrable (edp079P3CurvatureTail family trajectory n k) volume 0 T)
    (hweight : ∀ n (t : ℝ), t ∈ Set.Icc (0 : ℝ) T →
      X n t ^ 2 = ∑ i : Fin n,
        (family.eigenvalue i.val * Real.sqrt (family.eigenvalue i.val)) *
          (trajectory n).d t i ^ 2)
    (htail : ∀ n k, ‖v n - projection k (v n)‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..T, edp079P3CurvatureTail family trajectory n k t)
    (hlow : ∀ k, TotallyBounded (Set.range (fun n => projection k (v n)))) :
    (∀ n, (∫ t in (0 : ℝ)..T, X n t ^ 2) ≤
      (ρ * (1 / c₁) * D + R + T * (A ^ 4 / (8 * η ^ 3))) /
        (ε - |c| * C * E - η)) ∧
    ∃ (limit : H) (s : ℕ → ℕ), StrictMono s ∧
      Tendsto (fun n => v (s n)) atTop (𝓝 limit) := by
  have hbound := edp079P3_uniform_virial_bound family trajectory T ε c C E A η R D ρ c₁
    J Jdot X M I G hT hC hη hρ hsmall hquarter hJcont hJderiv hJint hXint
    hIint hGint hVint hDint hbalance hX hM hflux hdiss hremaining
  exact ⟨hbound,
    edp079P3_subsequence_of_integrated_spectral_bound family trajectory T X v projection
      hT hXint htailint hweight hbound htail hlow⟩

/-- Space-time measure on the Galerkin rectangle. -/
noncomputable def edp079P3SpacetimeMeasure (T L : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Icc (0 : ℝ) T)).prod (volume.restrict (Set.Icc (0 : ℝ) L))

/-- The actual Galerkin curvature as a space-time function. -/
def edp079P3CurvatureField
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    (trajectory : ∀ N, EDP079GalerkinTrajectory N) (n : ℕ) (z : ℝ × ℝ) : ℝ :=
  edp079GalerkinFieldXX (family.finite n).toGalerkinFamily (trajectory n) z.1 z.2

/-- Every finite Galerkin curvature is square-integrable on the rectangle. -/
theorem edp079P3CurvatureField_memLp {L : ℝ} (hL : 0 ≤ L)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (trajectory : ∀ N, EDP079GalerkinTrajectory N) (T : ℝ) (n : ℕ) :
    MemLp (edp079P3CurvatureField family trajectory n) 2 (edp079P3SpacetimeMeasure T L) := by
  let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) L
  have hcont : ContinuousOn (edp079P3CurvatureField family trajectory n) S := by
    change ContinuousOn (fun z : ℝ × ℝ => ∑ i : Fin n,
      (trajectory n).d z.1 i * ((family.finite n).toGalerkinFamily.mode i).phixx z.2) S
    apply continuousOn_finsetSum Finset.univ
    intro i hi
    have hc : Continuous (fun t : ℝ => (trajectory n).d t i) :=
      continuous_iff_continuousAt.mpr fun t => ((trajectory n).hasDerivAt_d t i).continuousAt
    have hs : ContinuousOn (fun z : ℝ × ℝ =>
        ((family.finite n).toGalerkinFamily.mode i).phixx z.2) S :=
      ((family.finite n).toGalerkinFamily.mode i).phixx_continuousOn.comp
        continuous_snd.continuousOn (by
          intro z hz
          simpa only [Set.uIcc_of_le hL] using hz.2)
    exact (hc.comp continuous_fst).continuousOn.mul hs
  have hmeas : AEStronglyMeasurable (edp079P3CurvatureField family trajectory n)
      ((volume.prod volume).restrict S) :=
    hcont.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)
  have hi := (hcont.pow 2).integrableOn_compact (μ := volume.prod volume)
    ((isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) T)).prod
      (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) L)))
  have hm := (memLp_two_iff_integrable_sq hmeas).2 hi
  simpa only [edp079P3SpacetimeMeasure, Measure.prod_restrict, S, IntegrableOn] using hm

/-- The Galerkin curvature as an element of space-time `L²`. -/
noncomputable def edp079P3CurvatureLp
    {L : ℝ} (hL : 0 ≤ L) (family : EDP079SpectralEigenGalerkinFamily L)
    (trajectory : ∀ N, EDP079GalerkinTrajectory N) (T : ℝ) (n : ℕ) :
    Lp ℝ 2 (edp079P3SpacetimeMeasure T L) :=
  (edp079P3CurvatureField_memLp hL family trajectory T n).toLp
    (edp079P3CurvatureField family trajectory n)

/-- The abstract spectral-tail extraction instantiated with the actual
Galerkin curvature in space-time `L²`. The tail representation and low-mode
time compactness are still required explicitly. -/
theorem edp079P3_curvature_L2_subsequence
    {L : ℝ} (hL : 0 ≤ L) (family : EDP079SpectralEigenGalerkinFamily L)
    (trajectory : ∀ N, EDP079GalerkinTrajectory N) (T : ℝ) (X : ℕ → ℝ → ℝ)
    (projection : ℕ → Lp ℝ 2 (edp079P3SpacetimeMeasure T L) →
      Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    {B : ℝ} (hT : 0 ≤ T)
    (hXint : ∀ n, IntervalIntegrable (fun t => X n t ^ 2) volume 0 T)
    (htailint : ∀ n k, IntervalIntegrable (edp079P3CurvatureTail family trajectory n k) volume 0 T)
    (hweight : ∀ n (t : ℝ), t ∈ Set.Icc (0 : ℝ) T →
      X n t ^ 2 = ∑ i : Fin n,
        (family.eigenvalue i.val * Real.sqrt (family.eigenvalue i.val)) *
          (trajectory n).d t i ^ 2)
    (hbound : ∀ n, (∫ t in (0 : ℝ)..T, X n t ^ 2) ≤ B)
    (htail : ∀ n k,
      ‖edp079P3CurvatureLp hL family trajectory T n -
        projection k (edp079P3CurvatureLp hL family trajectory T n)‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..T, edp079P3CurvatureTail family trajectory n k t)
    (hlow : ∀ k, TotallyBounded (Set.range (fun n =>
      projection k (edp079P3CurvatureLp hL family trajectory T n)))) :
    ∃ (limit : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)) (s : ℕ → ℕ),
      StrictMono s ∧ Tendsto
        (fun n => edp079P3CurvatureLp hL family trajectory T (s n))
        atTop (𝓝 limit) :=
  edp079P3_subsequence_of_integrated_spectral_bound family trajectory T X
    (edp079P3CurvatureLp hL family trajectory T)
    projection hT hXint htailint hweight hbound htail hlow

end EDP079

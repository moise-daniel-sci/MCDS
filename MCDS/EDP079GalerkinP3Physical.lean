module

public import MCDS.EDP079GalerkinP3Assembly

@[expose] public section

open Filter Topology MeasureTheory

namespace EDP079

/-- Galerkin coefficients of the high-frequency curvature tail. -/
def edp079P3TailCoefficients
    (trajectory : ∀ N, EDP079GalerkinTrajectory N)
    (n k : ℕ) (t : ℝ) : EDP079GalerkinCoefficients n :=
  fun i => if k ≤ i.val then (trajectory n).d t i else 0

/-- The high-frequency curvature tail in space-time. -/
def edp079P3TailField
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    (trajectory : ∀ N, EDP079GalerkinTrajectory N) (n k : ℕ) (z : ℝ × ℝ) : ℝ :=
  edp079GalerkinApproximationXX (family.finite n).toGalerkinFamily
    (edp079P3TailCoefficients trajectory n k z.1) z.2

/-- The finite high-frequency field is square-integrable. -/
theorem edp079P3TailField_memLp {L : ℝ} (hL : 0 ≤ L)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (trajectory : ∀ N, EDP079GalerkinTrajectory N) (T : ℝ) (n k : ℕ) :
    MemLp (edp079P3TailField family trajectory n k) 2 (edp079P3SpacetimeMeasure T L) := by
  let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) L
  have hcont : ContinuousOn (edp079P3TailField family trajectory n k) S := by
    change ContinuousOn (fun z : ℝ × ℝ => ∑ i : Fin n,
      (if k ≤ i.val then (trajectory n).d z.1 i else 0) *
        ((family.finite n).toGalerkinFamily.mode i).phixx z.2) S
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
    by_cases hki : k ≤ i.val
    · convert (hc.comp continuous_fst).continuousOn.mul hs using 1
      funext z
      simp [hki]
    · simpa only [hki, ↓reduceIte, zero_mul] using
        (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ => (0 : ℝ)) S)
  have hmeas : AEStronglyMeasurable (edp079P3TailField family trajectory n k)
      ((volume.prod volume).restrict S) :=
    hcont.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)
  have hi := (hcont.pow 2).integrableOn_compact (μ := volume.prod volume)
    ((isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) T)).prod
      (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) L)))
  have hm := (memLp_two_iff_integrable_sq hmeas).2 hi
  simpa only [edp079P3SpacetimeMeasure, Measure.prod_restrict, S, IntegrableOn] using hm

/-- The high-frequency field represented in space-time `L²`. -/
noncomputable def edp079P3TailLp {L : ℝ} (hL : 0 ≤ L)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (trajectory : ∀ N, EDP079GalerkinTrajectory N) (T : ℝ) (n k : ℕ) :
    Lp ℝ 2 (edp079P3SpacetimeMeasure T L) :=
  (edp079P3TailField_memLp hL family trajectory T n k).toLp
    (edp079P3TailField family trajectory n k)

/-- Exact Parseval identity for the time-integrated curvature tail. -/
theorem edp079P3TailLp_norm_sq {L : ℝ} (hL : 0 ≤ L)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (trajectory : ∀ N, EDP079GalerkinTrajectory N)
    (T : ℝ) (hT : 0 ≤ T) (n k : ℕ) :
    ‖edp079P3TailLp hL family trajectory T n k‖ ^ 2 =
      ∫ t in (0 : ℝ)..T, edp079P3CurvatureTail family trajectory n k t := by
  rw [edp079P3TailLp, edp079_memLp_norm_sq_integral]
  have hint := (edp079P3TailField_memLp hL family trajectory T n k).integrable_sq
  rw [edp079P3SpacetimeMeasure, MeasureTheory.integral_prod _ hint]
  rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards with t
  have hs : (∫ x in Set.Icc (0 : ℝ) L, (edp079P3TailField family trajectory n k (t, x)) ^ 2) =
      ∫ x in (0 : ℝ)..L,
        (edp079GalerkinApproximationXX (family.finite n).toGalerkinFamily
          (edp079P3TailCoefficients trajectory n k t) x) ^ 2 := by
    rw [intervalIntegral.integral_of_le hL, ← integral_Icc_eq_integral_Ioc]
    rfl
  rw [hs, edp079SpectralEigen_curvature_energy]
  dsimp [edp079P3TailCoefficients, edp079P3CurvatureTail]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  split <;> simp_all

/-- Finite modal tail energies are continuous in time and integrable. -/
theorem edp079P3CurvatureTail_intervalIntegrable {L : ℝ}
    (family : EDP079SpectralEigenGalerkinFamily L)
    (trajectory : ∀ N, EDP079GalerkinTrajectory N) (T : ℝ) (n k : ℕ) :
    IntervalIntegrable (edp079P3CurvatureTail family trajectory n k) volume 0 T := by
  apply ContinuousOn.intervalIntegrable
  change ContinuousOn (fun t : ℝ =>
    ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => k ≤ i.val),
      family.eigenvalue i.val * (trajectory n).d t i ^ 2) _
  apply continuousOn_finsetSum
  intro i hi
  have hc : Continuous (fun t : ℝ => (trajectory n).d t i) :=
    continuous_iff_continuousAt.mpr fun t => ((trajectory n).hasDerivAt_d t i).continuousAt
  exact (hc.pow 2).continuousOn.const_mul _

/-- Square root of the physical half-spectral curvature energy. -/
noncomputable def edp079P3SpectralX
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    (trajectory : ∀ N, EDP079GalerkinTrajectory N) (n : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n,
    (family.eigenvalue i.val * Real.sqrt (family.eigenvalue i.val)) *
      (trajectory n).d t i ^ 2)

theorem edp079P3SpectralX_nonneg
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    (trajectory : ∀ N, EDP079GalerkinTrajectory N) (n : ℕ) (t : ℝ) :
    0 ≤ edp079P3SpectralX family trajectory n t :=
  Real.sqrt_nonneg _

theorem edp079P3SpectralX_sq
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    (trajectory : ∀ N, EDP079GalerkinTrajectory N) (n : ℕ) (t : ℝ) :
    (edp079P3SpectralX family trajectory n t) ^ 2 =
      ∑ i : Fin n, (family.eigenvalue i.val * Real.sqrt (family.eigenvalue i.val)) *
        (trajectory n).d t i ^ 2 := by
  apply Real.sq_sqrt
  apply Finset.sum_nonneg
  intro i hi
  exact mul_nonneg (mul_nonneg (family.eigenvalue_pos i.val).le (Real.sqrt_nonneg _))
    (sq_nonneg _)

theorem edp079P3SpectralX_sq_intervalIntegrable
    {L : ℝ} (family : EDP079SpectralEigenGalerkinFamily L)
    (trajectory : ∀ N, EDP079GalerkinTrajectory N) (T : ℝ) (n : ℕ) :
    IntervalIntegrable (fun t => (edp079P3SpectralX family trajectory n t) ^ 2)
      volume 0 T := by
  have heq : (fun t => (edp079P3SpectralX family trajectory n t) ^ 2) =
      fun t => ∑ i : Fin n,
        (family.eigenvalue i.val * Real.sqrt (family.eigenvalue i.val)) *
          (trajectory n).d t i ^ 2 := by
    funext t
    exact edp079P3SpectralX_sq family trajectory n t
  rw [heq]
  apply ContinuousOn.intervalIntegrable
  apply continuousOn_finsetSum
  intro i hi
  have hc : Continuous (fun t : ℝ => (trajectory n).d t i) :=
    continuous_iff_continuousAt.mpr fun t => ((trajectory n).hasDerivAt_d t i).continuousAt
  exact (hc.pow 2).continuousOn.const_mul _

/-- The retained low-frequency curvature in space-time `L²`. -/
noncomputable def edp079P3LowCurvatureLp
    {L : ℝ} (hL : 0 ≤ L) (family : EDP079SpectralEigenGalerkinFamily L)
    (trajectory : ∀ N, EDP079GalerkinTrajectory N) (T : ℝ) (n k : ℕ) :
    Lp ℝ 2 (edp079P3SpacetimeMeasure T L) :=
  edp079P3CurvatureLp hL family trajectory T n - edp079P3TailLp hL family trajectory T n k

/-- The actual Galerkin curvatures have a strongly convergent subsequence
under the integrated half-spectral bound and compactness of each low-mode
trajectory. No tail representation or time-integrability is assumed. -/
theorem edp079P3_curvature_subsequence_of_low_mode_compactness
    {L : ℝ} (hL : 0 ≤ L) (family : EDP079SpectralEigenGalerkinFamily L)
    (trajectory : ∀ N, EDP079GalerkinTrajectory N) (T : ℝ) (X : ℕ → ℝ → ℝ)
    {B : ℝ} (hT : 0 ≤ T)
    (hXint : ∀ n, IntervalIntegrable (fun t => X n t ^ 2) volume 0 T)
    (hweight : ∀ n (t : ℝ), t ∈ Set.Icc (0 : ℝ) T →
      X n t ^ 2 = ∑ i : Fin n,
        (family.eigenvalue i.val * Real.sqrt (family.eigenvalue i.val)) *
          (trajectory n).d t i ^ 2)
    (hbound : ∀ n, (∫ t in (0 : ℝ)..T, X n t ^ 2) ≤ B)
    (hlow : ∀ k, TotallyBounded (Set.range (fun n =>
      edp079P3LowCurvatureLp hL family trajectory T n k))) :
    ∃ (limit : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)) (s : ℕ → ℕ),
      StrictMono s ∧ Tendsto
        (fun n => edp079P3CurvatureLp hL family trajectory T (s n))
        atTop (𝓝 limit) := by
  apply edp079P3_subsequence_of_spectral_tail family
    (edp079P3CurvatureLp hL family trajectory T)
    (edp079P3LowCurvatureLp hL family trajectory T) hlow
  intro n k
  have heq : edp079P3CurvatureLp hL family trajectory T n -
      edp079P3LowCurvatureLp hL family trajectory T n k =
      edp079P3TailLp hL family trajectory T n k := by
    dsimp [edp079P3LowCurvatureLp]
    abel
  rw [heq, edp079P3TailLp_norm_sq hL family trajectory T hT]
  exact edp079P3_modal_tail_energy_bound family trajectory T X hT hXint
    (edp079P3CurvatureTail_intervalIntegrable family trajectory T) hweight hbound n k

/-- Conditional levels B and C for the physical curvature: the virial
estimate controls the exact modal tail, and compact low modes yield a strong
`L²(Q_T)` subsequence. -/
theorem edp079P3_virial_to_curvature_L2_subsequence
    {L : ℝ} (hL : 0 ≤ L) (family : EDP079SpectralEigenGalerkinFamily L)
    (trajectory : ∀ N, EDP079GalerkinTrajectory N)
    (T ε c C E A η R D ρ c₁ : ℝ) (J Jdot X M I G : ℕ → ℝ → ℝ)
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
    (hweight : ∀ n (t : ℝ), t ∈ Set.Icc (0 : ℝ) T →
      X n t ^ 2 = ∑ i : Fin n,
        (family.eigenvalue i.val * Real.sqrt (family.eigenvalue i.val)) *
          (trajectory n).d t i ^ 2)
    (hlow : ∀ k, TotallyBounded (Set.range (fun n =>
      edp079P3LowCurvatureLp hL family trajectory T n k))) :
    (∀ n, (∫ t in (0 : ℝ)..T, X n t ^ 2) ≤
      (ρ * (1 / c₁) * D + R + T * (A ^ 4 / (8 * η ^ 3))) /
        (ε - |c| * C * E - η)) ∧
    ∃ (limit : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)) (s : ℕ → ℕ),
      StrictMono s ∧ Tendsto
        (fun n => edp079P3CurvatureLp hL family trajectory T (s n))
        atTop (𝓝 limit) := by
  have hbound := edp079P3_uniform_virial_bound family trajectory T ε c C E A η R D ρ c₁
    J Jdot X M I G hT hC hη hρ hsmall hquarter hJcont hJderiv hJint hXint
    hIint hGint hVint hDint hbalance hX hM hflux hdiss hremaining
  exact ⟨hbound, edp079P3_curvature_subsequence_of_low_mode_compactness hL family trajectory
    T X hT hXint hweight hbound hlow⟩

/-- Levels B and C with the finite A1 lower comparison discharged by the
integral dyadic discretization, `c₁ = π / (2 (1 + 3 C₀))`. The virial balance,
flux bounds, smallness, dissipation bound and low-mode compactness remain
explicit premises. -/
theorem edp079P3_virial_to_curvature_L2_subsequence_dyadic
    {L : ℝ} (hL : 0 < L) (family : EDP079SpectralEigenGalerkinFamily L)
    (trajectory : ∀ N, EDP079GalerkinTrajectory N)
    (T ε c C E A η R D ρ : ℝ) (J Jdot X M I G : ℕ → ℝ → ℝ)
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hη : 0 < η) (hρ : 0 ≤ ρ)
    (hsmall : |c| * C * E + η < ε)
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
    (hweight : ∀ n (t : ℝ), t ∈ Set.Icc (0 : ℝ) T →
      X n t ^ 2 = ∑ i : Fin n,
        (family.eigenvalue i.val * Real.sqrt (family.eigenvalue i.val)) *
          (trajectory n).d t i ^ 2)
    (hlow : ∀ k, TotallyBounded (Set.range (fun n =>
      edp079P3LowCurvatureLp hL.le family trajectory T n k))) :
    (∀ n, (∫ t in (0 : ℝ)..T, X n t ^ 2) ≤
      (ρ * ((2 * (1 + 3 * (4 * (1 + Real.pi ^ 4) / Real.pi ^ 2 +
        (6053 / 105 : ℝ) * (2 * Real.sqrt 2 / (Real.sqrt 2 - 1))))) / Real.pi) * D +
        R + T * (A ^ 4 / (8 * η ^ 3))) /
        (ε - |c| * C * E - η)) ∧
    ∃ (limit : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)) (s : ℕ → ℕ),
      StrictMono s ∧ Tendsto
        (fun n => edp079P3CurvatureLp hL.le family trajectory T (s n))
        atTop (𝓝 limit) := by
  have h := edp079P3_virial_to_curvature_L2_subsequence hL.le family trajectory
    T ε c C E A η R D ρ
    (Real.pi / (2 * (1 + 3 * (4 * (1 + Real.pi ^ 4) / Real.pi ^ 2 +
      (6053 / 105 : ℝ) * (2 * Real.sqrt 2 / (Real.sqrt 2 - 1))))))
    J Jdot X M I G hT hC hη hρ hsmall (edp079P3_quarter_lower_dyadic_integral hL family)
    hJcont hJderiv hJint hXint hIint hGint hVint hDint hbalance hX hM hflux hdiss
    hremaining hweight hlow
  rw [one_div_div] at h
  exact h

open scoped BoundedContinuousFunction

/-- The trace of one displacement coefficient on the time segment, padded by
zero when the trajectory does not contain this mode. -/
noncomputable def edp079P3ModalTrace (T : ℝ)
    (trajectory : ∀ n, EDP079GalerkinTrajectory n) (n i : ℕ) :
    Set.Icc (0 : ℝ) T →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun t => edp079GalerkinTrajectoryPaddedMode id trajectory i n t, by
      by_cases hi : i < n
      · have hc : Continuous (fun t => (trajectory n).d t ⟨i, hi⟩) :=
          continuous_iff_continuousAt.2 fun t => ((trajectory n).hasDerivAt_d t _).continuousAt
        simpa [Function.comp_def, edp079GalerkinTrajectoryPaddedMode, hi] using
          hc.comp (continuous_subtype_val : Continuous ((↑) : Set.Icc (0 : ℝ) T → ℝ))
      · simp [edp079GalerkinTrajectoryPaddedMode, hi, continuous_const]⟩

/-- Arzelà–Ascoli on each component, then a finite product in the uniform norm. -/
theorem edp079P3_modal_block_precompact {T : ℝ}
    (trajectory : ∀ n, EDP079GalerkinTrajectory n) (K : ℕ)
    (hb : ∀ i : Fin K, ∃ U : ℝ, ∀ n t, |edp079P3ModalTrace T trajectory n i t| ≤ U)
    (he : ∀ i : Fin K, Equicontinuous
      (fun n => (edp079P3ModalTrace T trajectory n i : Set.Icc 0 T → ℝ))) :
    IsCompact (closure (Set.range (fun n (i : Fin K) => edp079P3ModalTrace T trajectory n i))) := by
  let b := edp079P3ModalTrace T trajectory
  have hc (i : Fin K) : IsCompact (closure (Set.range (fun n => b n i))) := by
    obtain ⟨U, hU⟩ := hb i
    apply BoundedContinuousFunction.arzela_ascoli (Set.Icc (-U) U) isCompact_Icc
    · rintro _ t ⟨n, rfl⟩
      exact abs_le.mp (hU n t)
    · let idx := fun f : Set.range (fun n => b n i) => f.property.choose
      have hrepr (f : Set.range (fun n => b n i)) : b (idx f) i = f.val :=
        f.property.choose_spec
      have h := (he i).comp idx
      change Equicontinuous (fun f : Set.range (fun n => b n i) => ⇑(b (idx f) i)) at h
      simpa only [hrepr] using h
  apply (isCompact_univ_pi hc).closure_of_subset
  rintro _ ⟨n, rfl⟩ i _
  exact subset_closure ⟨n, rfl⟩

section LowSynthesis

variable {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (family : EDP079SpectralEigenGalerkinFamily L)
  {K : ℕ}

private noncomputable def blockField (b : Fin K → Set.Icc (0 : ℝ) T →ᵇ ℝ) (z : ℝ × ℝ) : ℝ :=
  edp079GalerkinApproximationXX (family.finite K).toGalerkinFamily
    (fun i => b i (Set.projIcc 0 T hT z.1)) z.2

include hL in
private theorem blockMemLp (b : Fin K → Set.Icc (0 : ℝ) T →ᵇ ℝ) :
    MemLp (blockField hT family b) 2 (edp079P3SpacetimeMeasure T L) := by
  let S := Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) L
  have hc : ContinuousOn (blockField hT family b) S := by
    unfold blockField edp079GalerkinApproximationXX
    apply continuousOn_finsetSum
    intro i _
    apply ContinuousOn.mul
    · exact ((b i).continuous.comp (continuous_projIcc.comp continuous_fst)).continuousOn
    · apply ((family.finite K).toGalerkinFamily.mode i).phixx_continuousOn.comp
        continuous_snd.continuousOn
      exact fun _ hz => by simpa only [Set.uIcc_of_le hL] using hz.2
  rw [edp079P3SpacetimeMeasure, Measure.prod_restrict]
  exact (memLp_two_iff_integrable_sq
    (hc.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc))).2
      ((hc.pow 2).integrableOn_compact (isCompact_Icc.prod isCompact_Icc))

private noncomputable def blockLp (b : Fin K → Set.Icc (0 : ℝ) T →ᵇ ℝ) :=
  (blockMemLp hL hT family b).toLp (blockField hT family b)

/-- Exact space-time distance between two synthesized low-frequency blocks. -/
private theorem block_dist_sq (b d : Fin K → Set.Icc (0 : ℝ) T →ᵇ ℝ) :
    dist (blockLp hL hT family b) (blockLp hL hT family d) ^ 2 =
      ∫ t in (0 : ℝ)..T, ∑ i : Fin K, family.eigenvalue i.val *
        (b i (Set.projIcc 0 T hT t) - d i (Set.projIcc 0 T hT t)) ^ 2 := by
  have hf := (blockMemLp hL hT family b).sub (blockMemLp hL hT family d)
  rw [dist_eq_norm, blockLp, blockLp, ← MemLp.toLp_sub, edp079_memLp_norm_sq_integral hf,
    edp079P3SpacetimeMeasure, integral_prod _ hf.integrable_sq,
    intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards with t
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL,
    ← edp079SpectralEigen_curvature_energy family (fun i : Fin K =>
      b i (Set.projIcc 0 T hT t) - d i (Set.projIcc 0 T hT t))]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [Pi.sub_apply, blockField, edp079GalerkinApproximationXX, sub_mul, Finset.sum_sub_distrib]

private theorem block_continuous :
    Continuous (blockLp hL hT family (K := K)) := by
  let W := ∑ i : Fin K, family.eigenvalue i.val
  have hW : 0 ≤ W := Finset.sum_nonneg fun i _ => (family.eigenvalue_pos i.val).le
  apply LipschitzWith.continuous (K := ⟨Real.sqrt (T * W), Real.sqrt_nonneg _⟩)
  apply LipschitzWith.of_dist_le_mul
  intro b d
  let r := dist b d
  have hr : 0 ≤ r := dist_nonneg
  have hpoint (t : ℝ) : (∑ i : Fin K, family.eigenvalue i.val *
        (b i (Set.projIcc 0 T hT t) - d i (Set.projIcc 0 T hT t)) ^ 2) ≤ W * r ^ 2 := by
    rw [show W * r ^ 2 = ∑ i : Fin K, family.eigenvalue i.val * r ^ 2 from Finset.sum_mul ..]
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (family.eigenvalue_pos _).le
    apply sq_le_sq.mpr
    rw [abs_of_nonneg hr, ← Real.dist_eq]
    exact ((b i).dist_coe_le_dist (g := d i) _).trans (dist_le_pi_dist b d i)
  have hc : Continuous (fun t => ∑ i : Fin K, family.eigenvalue i.val *
      (b i (Set.projIcc 0 T hT t) - d i (Set.projIcc 0 T hT t)) ^ 2) := by
    fun_prop
  have hi := intervalIntegral.integral_mono_on hT (hc.intervalIntegrable (μ := volume) _ _)
    (intervalIntegrable_const (c := W * r ^ 2)) (fun t _ => hpoint t)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← block_dist_sq hL hT family] at hi
  change _ ≤ Real.sqrt (T * W) * r
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hT hW)]
  exact hi.trans_eq (mul_assoc ..).symm

private theorem block_eq_low (trajectory : ∀ n, EDP079GalerkinTrajectory n) (n : ℕ) :
    blockLp hL hT family (fun i : Fin K => edp079P3ModalTrace T trajectory n i) =
      edp079P3LowCurvatureLp hL family trajectory T n K := by
  let b := fun i : Fin K => edp079P3ModalTrace T trajectory n i
  unfold edp079P3LowCurvatureLp edp079P3CurvatureLp edp079P3TailLp blockLp
  rw [← MemLp.toLp_sub]
  apply MemLp.toLp_congr
  have hrect : ∀ᵐ z ∂edp079P3SpacetimeMeasure T L,
      z ∈ Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) L := by
    rw [edp079P3SpacetimeMeasure, Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  filter_upwards [hrect] with z hz
  let q (j : ℕ) := ((family.finite (j+1)).toGalerkinFamily.mode ⟨j, by omega⟩).phixx z.2
  have hq {m} (i : Fin m) : ((family.finite m).toGalerkinFamily.mode i).phixx z.2 = q i := by
    rw [family.mode_compatible m (i.val+1) i ⟨i.val, by omega⟩ rfl]
  let F (j : ℕ) := edp079GalerkinTrajectoryPaddedMode id trajectory j n z.1 * q j
  have hleft : blockField hT family b z = ∑ j ∈ Finset.range K, F j := by
    rw [← Fin.sum_univ_eq_sum_range F]
    unfold blockField edp079GalerkinApproximationXX
    apply Finset.sum_congr rfl
    intro i _
    rw [hq, Set.projIcc_of_mem _ hz.1]
    rfl
  have hright : (edp079P3CurvatureField family trajectory n -
      edp079P3TailField family trajectory n K) z =
      ∑ j ∈ Finset.range n, if j < K then F j else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => if j < K then F j else 0)]
    change (∑ i : Fin n, (trajectory n).d z.1 i * ((family.finite n).toGalerkinFamily.mode i).phixx z.2) -
      (∑ i : Fin n, edp079P3TailCoefficients trajectory n K z.1 i *
        ((family.finite n).toGalerkinFamily.mode i).phixx z.2) = _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hq]
    by_cases h : i.val < K <;>
      simp [F, edp079P3TailCoefficients, edp079GalerkinTrajectoryPaddedMode, i.isLt, h,
        Nat.le_of_not_gt, Nat.not_le.mpr]
  change blockField hT family b z = _
  rw [hleft, hright, ← Finset.sum_filter]
  have hsub : (Finset.range n).filter (· < K) ⊆ Finset.range K := fun j hj =>
    Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
  symm
  apply Finset.sum_subset hsub
  intro j hj hn
  have hjK := Finset.mem_range.mp hj
  have hjn : ¬ j < n := fun h => hn (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h, hjK⟩)
  simp [F, edp079GalerkinTrajectoryPaddedMode, hjn]

end LowSynthesis

/-- Uniform boundedness and equicontinuity of the individual time traces imply
total boundedness of the *physical* low-frequency curvatures on the rectangle. -/
theorem edp079P3_low_frequency_compactness {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (trajectory : ∀ n, EDP079GalerkinTrajectory n) (K : ℕ)
    (hb : ∀ i : Fin K, ∃ U : ℝ, ∀ n t, |edp079P3ModalTrace T trajectory n i t| ≤ U)
    (he : ∀ i : Fin K, Equicontinuous
      (fun n => (edp079P3ModalTrace T trajectory n i : Set.Icc 0 T → ℝ))) :
    TotallyBounded (Set.range (fun n => edp079P3LowCurvatureLp hL family trajectory T n K)) := by
  have hc := (edp079P3_modal_block_precompact trajectory K hb he).image
    (block_continuous hL hT family)
  apply hc.totallyBounded.subset
  rintro _ ⟨n, rfl⟩
  exact ⟨_, subset_closure ⟨n, rfl⟩, block_eq_low hL hT family trajectory n⟩

/-- Local-in-time P2 bounds on the physical squared velocity and curvature
supply the two Arzelà–Ascoli inputs. No virial estimate is used. -/
theorem edp079P3_low_frequency_compactness_of_P2 {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (trajectory : ∀ n, EDP079GalerkinTrajectory n) {U V : ℝ}
    (hU : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXX (family.finite n).toGalerkinFamily (trajectory n) t x) ^ 2) ≤ U)
    (hV : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (family.finite n).toGalerkinFamily (trajectory n) t x) ^ 2) ≤ V)
    (K : ℕ) :
    TotallyBounded (Set.range (fun n => edp079P3LowCurvatureLp hL family trajectory T n K)) := by
  apply edp079P3_low_frequency_compactness hL hT family trajectory K
  · intro j
    refine ⟨Real.sqrt (U / family.eigenvalue j.val), ?_⟩
    intro n t
    by_cases hj : j.val < n
    · let i : Fin n := ⟨j.val, hj⟩
      have h := hU n t t.2
      change (∫ x in (0 : ℝ)..L, (edp079GalerkinApproximationXX _ ((trajectory n).d t) x) ^ 2) ≤ U at h
      rw [edp079SpectralEigen_curvature_energy] at h
      have hi := (Finset.single_le_sum (f := fun l : Fin n =>
        family.eigenvalue l.val * (trajectory n).d t l ^ 2)
        (fun l _ => mul_nonneg (family.eigenvalue_pos _).le (sq_nonneg _))
        (Finset.mem_univ i)).trans h
      apply Real.le_sqrt_of_sq_le
      change |edp079GalerkinTrajectoryPaddedMode id trajectory j.val n t| ^ 2 ≤ _
      simp only [edp079GalerkinTrajectoryPaddedMode, id_eq, dite_eq_left hj, sq_abs]
      exact (le_div_iff₀ (family.eigenvalue_pos _)).2 (by simpa [i, mul_comm] using hi)
    · simp [edp079P3ModalTrace, edp079GalerkinTrajectoryPaddedMode, hj]
  · intro j
    apply (LipschitzWith.uniformEquicontinuous _ (Real.toNNReal (Real.sqrt V)) ?_).equicontinuous
    intro n
    apply LipschitzWith.of_dist_le_mul
    intro t s
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg V)]
    by_cases hj : j.val < n
    · let i : Fin n := ⟨j.val, hj⟩
      have hv (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) T) : ‖(trajectory n).dVelocity r i‖ ≤ Real.sqrt V := by
        have h := hV n r hr
        change (∫ x in (0 : ℝ)..L,
          (edp079GalerkinApproximation (family.finite n).toGalerkinFamily ((trajectory n).dVelocity r) x) ^ 2) ≤ V at h
        rw [edp079GalerkinApproximation_integral_sq_eq_massQuadraticForm] at h
        unfold edp079GalerkinMassQuadraticForm at h
        rw [(family.finite n).mass_orthonormal] at h
        simp only [Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
        apply Real.le_sqrt_of_sq_le
        rw [Real.norm_eq_abs, sq_abs]
        apply le_trans (Finset.single_le_sum (fun (l : Fin n) _ => sq_nonneg ((trajectory n).dVelocity r l))
          (Finset.mem_univ i))
        simpa [pow_two] using h
      have h := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r _ => ((trajectory n).hasDerivAt_d r i).hasDerivWithinAt) hv s.2 t.2
      simpa [edp079P3ModalTrace, edp079GalerkinTrajectoryPaddedMode, hj, i,
        Real.dist_eq, Real.norm_eq_abs, Subtype.dist_eq] using h
    · simp [edp079P3ModalTrace, edp079GalerkinTrajectoryPaddedMode, hj,
        mul_nonneg (Real.sqrt_nonneg _) dist_nonneg]

/-- P2 controls the low modes; only the additional integrated half-spectral
estimate is needed for the high modes. -/
theorem edp079P3_curvature_subsequence_of_P2_and_integrated_bound
    {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (family : EDP079SpectralEigenGalerkinFamily L)
    (trajectory : ∀ n, EDP079GalerkinTrajectory n) {U V B : ℝ}
    (hU : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXX (family.finite n).toGalerkinFamily (trajectory n) t x) ^ 2) ≤ U)
    (hV : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (family.finite n).toGalerkinFamily (trajectory n) t x) ^ 2) ≤ V)
    (hB : ∀ n, (∫ t in (0 : ℝ)..T, (edp079P3SpectralX family trajectory n t) ^ 2) ≤ B) :
    ∃ (w : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)) (s : ℕ → ℕ), StrictMono s ∧
      Tendsto (fun n => edp079P3CurvatureLp hL family trajectory T (s n)) atTop (𝓝 w) :=
  edp079P3_curvature_subsequence_of_low_mode_compactness hL family trajectory T _ hT
    (edp079P3SpectralX_sq_intervalIntegrable family trajectory T)
    (fun n t _ => edp079P3SpectralX_sq family trajectory n t) hB
    (edp079P3_low_frequency_compactness_of_P2 hL hT family trajectory hU hV)

end EDP079

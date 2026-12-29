module

public import MCDS.EDP079GalerkinCompactness

@[expose] public section

open Filter Topology MeasureTheory

namespace EDP079.HighFrequencyCounterexample

noncomputable def sineMode (m : ℕ) :
    EDP079RegularClampedTest (2 * Real.pi) where
  phi x := Real.sin ((m + 2 : ℝ) * x) - (m + 2 : ℝ) * Real.sin x
  phix x := (m + 2 : ℝ) * (Real.cos ((m + 2 : ℝ) * x) - Real.cos x)
  phixx x := -((m + 2 : ℝ) ^ 2) * Real.sin ((m + 2 : ℝ) * x) +
    (m + 2 : ℝ) * Real.sin x
  phi_continuousOn := by fun_prop
  phix_continuousOn := by fun_prop
  phixx_continuousOn := by fun_prop
  hasDerivAt_phi := by
    intro x
    have h := ((Real.hasDerivAt_sin ((m + 2 : ℝ) * x)).comp x
      ((hasDerivAt_id x).const_mul (m + 2 : ℝ))).sub
      ((Real.hasDerivAt_sin x).const_mul (m + 2 : ℝ))
    change HasDerivAt (fun y => Real.sin ((m + 2 : ℝ) * y) -
      (m + 2 : ℝ) * Real.sin y) _ x at h
    convert h using 1
    ring
  hasDerivAt_phix := by
    intro x
    have h := (((Real.hasDerivAt_cos ((m + 2 : ℝ) * x)).comp x
      ((hasDerivAt_id x).const_mul (m + 2 : ℝ))).sub
      (Real.hasDerivAt_cos x)).const_mul (m + 2 : ℝ)
    change HasDerivAt (fun y => (m + 2 : ℝ) *
      (Real.cos ((m + 2 : ℝ) * y) - Real.cos y)) _ x at h
    convert h using 1
    ring
  phi_zero_left := by simp
  phi_zero_right := by
    have hs : Real.sin ((m + 2 : ℝ) * (2 * Real.pi)) = 0 := by
      simpa using Real.sin_add_nat_mul_two_pi 0 (m + 2)
    simp [hs]
  phix_zero_left := by simp
  phix_zero_right := by
    have hc : Real.cos ((m + 2 : ℝ) * (2 * Real.pi)) = 1 := by
      simpa using Real.cos_nat_mul_two_pi (m + 2)
    simp [hc]

theorem sin_integer_integral (k : ℤ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), Real.sin ((k : ℝ) * x)) = 0 := by
  by_cases hk : k = 0
  · simp [hk]
  have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hc : Real.cos ((k : ℝ) * (2 * Real.pi)) = 1 := by
    simp
  rw [intervalIntegral.integral_comp_mul_left Real.sin hkr, integral_sin]
  simp [hc]

theorem cos_sin_orthogonal (n m : ℕ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
      Real.cos ((n : ℝ) * x) * Real.sin ((m : ℝ) * x)) = 0 := by
  have h1 := sin_integer_integral ((m : ℤ) + (n : ℤ))
  have h2 := sin_integer_integral ((m : ℤ) - (n : ℤ))
  have hexpand :
      (fun x : ℝ => Real.cos ((n : ℝ) * x) * Real.sin ((m : ℝ) * x)) =
      fun x => (Real.sin (((m : ℤ) + (n : ℤ) : ℤ) * x) +
        Real.sin (((m : ℤ) - (n : ℤ) : ℤ) * x)) / 2 := by
    funext x
    push_cast
    have hsub : ((m : ℝ) - (n : ℝ)) * x = (m : ℝ) * x - (n : ℝ) * x := by ring
    have hadd : ((m : ℝ) + (n : ℝ)) * x = (m : ℝ) * x + (n : ℝ) * x := by ring
    rw [hsub, hadd, Real.sin_sub, Real.sin_add]
    ring
  have hcont1 : IntervalIntegrable
      (fun x : ℝ => Real.sin (((m : ℤ) + (n : ℤ) : ℤ) * x))
      volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hcont2 : IntervalIntegrable
      (fun x : ℝ => Real.sin (((m : ℤ) - (n : ℤ) : ℤ) * x))
      volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [hexpand, intervalIntegral.integral_div, intervalIntegral.integral_add hcont1 hcont2, h1, h2]
  norm_num

theorem mode_sin_orthogonal (n k : ℕ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
      (edp079HighFrequencyMode n).phi x * Real.sin ((k : ℝ) * x)) = 0 := by
  have hs : IntervalIntegrable (fun x : ℝ => Real.sin ((k : ℝ) * x))
      volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hc : IntervalIntegrable (fun x : ℝ => Real.cos ((n + 1 : ℝ) * x) *
      Real.sin ((k : ℝ) * x)) volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hexpand :
      (fun x : ℝ => (edp079HighFrequencyMode n).phi x * Real.sin ((k : ℝ) * x)) =
      fun x => (Real.sin ((k : ℝ) * x) -
        Real.cos ((n + 1 : ℝ) * x) * Real.sin ((k : ℝ) * x)) /
        (n + 1 : ℝ) ^ 2 := by
    funext x
    dsimp [edp079HighFrequencyMode]
    ring
  have hz : (∫ x in (0 : ℝ)..(2 * Real.pi), Real.sin ((k : ℝ) * x)) = 0 := by
    simpa using sin_integer_integral (k : ℤ)
  have hz2 : (∫ x in (0 : ℝ)..(2 * Real.pi),
      Real.cos ((n + 1 : ℝ) * x) * Real.sin ((k : ℝ) * x)) = 0 := by
    simpa using cos_sin_orthogonal (n + 1) k
  rw [hexpand, intervalIntegral.integral_div, intervalIntegral.integral_sub hs hc, hz, hz2]
  simp

theorem mass_orthogonal (n m : ℕ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
      (edp079HighFrequencyMode n).phi x * (sineMode m).phi x) = 0 := by
  have hphi := (edp079HighFrequencyMode n).phi_continuousOn
  have hs1 : ContinuousOn (fun x : ℝ => Real.sin ((m + 2 : ℝ) * x))
      (Set.uIcc (0 : ℝ) (2 * Real.pi)) := by fun_prop
  have hs2 : ContinuousOn Real.sin (Set.uIcc (0 : ℝ) (2 * Real.pi)) := by fun_prop
  have ha : IntervalIntegrable (fun x => (edp079HighFrequencyMode n).phi x *
      Real.sin ((m + 2 : ℝ) * x)) volume 0 (2 * Real.pi) :=
    (hphi.mul hs1).intervalIntegrable
  have hb : IntervalIntegrable (fun x => (m + 2 : ℝ) *
      ((edp079HighFrequencyMode n).phi x * Real.sin x)) volume 0 (2 * Real.pi) :=
    ((hphi.mul hs2).intervalIntegrable).const_mul _
  have hexpand :
      (fun x : ℝ => (edp079HighFrequencyMode n).phi x * (sineMode m).phi x) =
      fun x => (edp079HighFrequencyMode n).phi x * Real.sin ((m + 2 : ℝ) * x) -
        (m + 2 : ℝ) * ((edp079HighFrequencyMode n).phi x * Real.sin x) := by
    funext x
    dsimp [sineMode]
    ring
  rw [hexpand, intervalIntegral.integral_sub ha hb, intervalIntegral.integral_const_mul]
  have h1 := mode_sin_orthogonal n (m + 2)
  have h2 := mode_sin_orthogonal n 1
  simp only [Nat.cast_add, Nat.cast_ofNat] at h1
  simp only [Nat.cast_one, one_mul] at h2
  rw [h1, h2]
  ring

theorem bending_orthogonal (n m : ℕ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
      (edp079HighFrequencyMode n).phixx x * (sineMode m).phixx x) = 0 := by
  have ha : IntervalIntegrable (fun x : ℝ => -((m + 2 : ℝ) ^ 2) *
      (Real.cos ((n + 1 : ℝ) * x) * Real.sin ((m + 2 : ℝ) * x)))
      volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hb : IntervalIntegrable (fun x : ℝ => (m + 2 : ℝ) *
      (Real.cos ((n + 1 : ℝ) * x) * Real.sin x))
      volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hexpand :
      (fun x : ℝ => (edp079HighFrequencyMode n).phixx x * (sineMode m).phixx x) =
      fun x => -((m + 2 : ℝ) ^ 2) *
        (Real.cos ((n + 1 : ℝ) * x) * Real.sin ((m + 2 : ℝ) * x)) +
        (m + 2 : ℝ) * (Real.cos ((n + 1 : ℝ) * x) * Real.sin x) := by
    funext x
    dsimp [sineMode, edp079HighFrequencyMode]
    ring
  have h1 := cos_sin_orthogonal (n + 1) (m + 2)
  have h2 := cos_sin_orthogonal (n + 1) 1
  simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h1 h2
  simp only [one_mul] at h2
  rw [hexpand, intervalIntegral.integral_add ha hb,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h1, h2]
  ring

noncomputable def extendedBasis (n : ℕ) :
    EDP079GalerkinFamily (2 * Real.pi) (n + 1) :=
  ⟨fun i => if i = 0 then edp079HighFrequencyMode n else sineMode (i.val - 1)⟩

noncomputable def extendedTrajectory (n : ℕ) : EDP079GalerkinTrajectory (n + 1) where
  d t i := if i = 0 then (edp079HighFrequencyTrajectory n).d t 0 else 0
  dVelocity t i := if i = 0 then (edp079HighFrequencyTrajectory n).dVelocity t 0 else 0
  dAcceleration t i := if i = 0 then (edp079HighFrequencyTrajectory n).dAcceleration t 0 else 0
  hasDerivAt_d t i := by
    by_cases hi : i = 0
    · simpa [hi] using (edp079HighFrequencyTrajectory n).hasDerivAt_d t 0
    · simpa [hi] using hasDerivAt_const t (0 : ℝ)
  hasDerivAt_dVelocity t i := by
    by_cases hi : i = 0
    · simpa [hi] using (edp079HighFrequencyTrajectory n).hasDerivAt_dVelocity t 0
    · simpa [hi] using hasDerivAt_const t (0 : ℝ)

theorem fieldT_eq (n : ℕ) (t x : ℝ) :
    edp079GalerkinFieldT (extendedBasis n) (extendedTrajectory n) t x =
      edp079GalerkinFieldT (edp079HighFrequencyBasis n)
        (edp079HighFrequencyTrajectory n) t x := by
  simp [edp079GalerkinFieldT, edp079GalerkinApproximation,
    extendedBasis, extendedTrajectory, edp079HighFrequencyBasis]

theorem fieldTT_eq (n : ℕ) (t x : ℝ) :
    edp079GalerkinFieldTT (extendedBasis n) (extendedTrajectory n) t x =
      edp079GalerkinFieldTT (edp079HighFrequencyBasis n)
        (edp079HighFrequencyTrajectory n) t x := by
  simp [edp079GalerkinFieldTT, edp079GalerkinApproximation,
    extendedBasis, extendedTrajectory, edp079HighFrequencyBasis]

theorem fieldXX_eq (n : ℕ) (t x : ℝ) :
    edp079GalerkinFieldXX (extendedBasis n) (extendedTrajectory n) t x =
      edp079GalerkinFieldXX (edp079HighFrequencyBasis n)
        (edp079HighFrequencyTrajectory n) t x := by
  simp [edp079GalerkinFieldXX, edp079GalerkinApproximationXX,
    extendedBasis, extendedTrajectory, edp079HighFrequencyBasis]

/-- The extended trajectories meet the acceleration-continuity hypothesis
of the Galerkin Lyapunov theorem. -/
theorem extended_acceleration_continuous (n : ℕ) (i : Fin (n + 1)) :
    Continuous (fun t => (extendedTrajectory n).dAcceleration t i) := by
  by_cases hi : i = 0
  · simp only [extendedTrajectory, hi, ↓reduceIte,
      edp079HighFrequencyTrajectory, edp079HighFrequencyAcceleration]
    fun_prop
  · simp only [extendedTrajectory, hi, ↓reduceIte]
    exact continuous_const

theorem extended_system (n : ℕ) :
    EDP079GalerkinTrajectorySystem (extendedBasis n) (extendedTrajectory n)
      1 0 1 1 0 0 (fun _ => 0) := by
  intro t k
  have hT : edp079GalerkinFieldT (extendedBasis n) (extendedTrajectory n) t =
      edp079GalerkinFieldT (edp079HighFrequencyBasis n)
        (edp079HighFrequencyTrajectory n) t := funext (fieldT_eq n t)
  have hTT : edp079GalerkinFieldTT (extendedBasis n) (extendedTrajectory n) t =
      edp079GalerkinFieldTT (edp079HighFrequencyBasis n)
        (edp079HighFrequencyTrajectory n) t := funext (fieldTT_eq n t)
  have hXX : edp079GalerkinFieldXX (extendedBasis n) (extendedTrajectory n) t =
      edp079GalerkinFieldXX (edp079HighFrequencyBasis n)
        (edp079HighFrequencyTrajectory n) t := funext (fieldXX_eq n t)
  by_cases hk : k = 0
  · subst k
    have h := edp079HighFrequency_galerkin_system n t 0
    simp only [edp079GalerkinTrajectoryModeResidual, edp079GalerkinModeResidual]
    rw [hTT, hT, hXX]
    simpa only [edp079GalerkinTrajectoryModeResidual, edp079GalerkinModeResidual,
      edp079ContinuousWeakResidual, edp079ContinuousWeakResidualDensity,
      edp079ContinuousIndurationFirstVariationDensity, one_mul, zero_mul,
      sub_zero, add_zero,
      extendedBasis, edp079HighFrequencyBasis, ↓reduceIte] using h
  · let m := k.val - 1
    have htest : (extendedBasis n).mode k = sineMode m := by
      simp [extendedBasis, hk, m]
    have hp : IntervalIntegrable (fun x => (edp079HighFrequencyMode n).phi x *
        (sineMode m).phi x) volume 0 (2 * Real.pi) :=
      ((edp079HighFrequencyMode n).phi_continuousOn.mul
        (sineMode m).phi_continuousOn).intervalIntegrable
    have hpp : IntervalIntegrable (fun x => (edp079HighFrequencyMode n).phixx x *
        (sineMode m).phixx x) volume 0 (2 * Real.pi) :=
      ((edp079HighFrequencyMode n).phixx_continuousOn.mul
        (sineMode m).phixx_continuousOn).intervalIntegrable
    have heq :
        edp079GalerkinTrajectoryModeResidual (extendedBasis n)
          (extendedTrajectory n) 1 0 1 1 0 0 (fun _ => 0) t k =
        (∫ x in (0 : ℝ)..(2 * Real.pi),
          (((edp079HighFrequencyTrajectory n).dAcceleration t 0 +
            (edp079HighFrequencyTrajectory n).dVelocity t 0) *
              ((edp079HighFrequencyMode n).phi x * (sineMode m).phi x) +
            (edp079HighFrequencyTrajectory n).d t 0 *
              ((edp079HighFrequencyMode n).phixx x * (sineMode m).phixx x))) := by
      simp only [edp079GalerkinTrajectoryModeResidual, edp079GalerkinModeResidual]
      rw [hTT, hT, hXX]
      simp only [
        edp079ContinuousWeakResidual, edp079ContinuousWeakResidualDensity,
        edp079ContinuousIndurationFirstVariationDensity, one_mul, zero_mul,
        sub_zero, add_zero, htest,
        edp079GalerkinFieldTT, edp079GalerkinFieldT, edp079GalerkinFieldXX,
        edp079GalerkinApproximation, edp079GalerkinApproximationXX,
        edp079HighFrequencyBasis, Fin.sum_univ_one]
      apply intervalIntegral.integral_congr
      intro x hx
      ring
    rw [heq, intervalIntegral.integral_add (hp.const_mul _) (hpp.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      mass_orthogonal n m, bending_orthogonal n m]
    ring

/-- The enlarged Galerkin families preserve the common initial energy. -/
theorem extended_initial_energy (n : ℕ) :
    edp079GalerkinEnergy (extendedBasis n) (extendedTrajectory n)
      1 1 0 (fun _ => 0) 0 = Real.pi / 2 := by
  have heq : edp079GalerkinEnergy (extendedBasis n) (extendedTrajectory n)
      1 1 0 (fun _ => 0) 0 =
      edp079GalerkinEnergy (edp079HighFrequencyBasis n)
        (edp079HighFrequencyTrajectory n) 1 1 0 (fun _ => 0) 0 := by
    unfold edp079GalerkinEnergy
    apply congrArg (fun f : ℝ → ℝ => ∫ x in (0 : ℝ)..(2 * Real.pi), f x)
    funext x
    change (1 / 2 : ℝ) * (edp079GalerkinFieldT (extendedBasis n)
        (extendedTrajectory n) 0 x) ^ 2 +
      (1 / 2 : ℝ) * (edp079GalerkinFieldXX (extendedBasis n)
        (extendedTrajectory n) 0 x) ^ 2 +
      (0 / 2 : ℝ) * (edp079GalerkinFieldX (extendedBasis n)
        (extendedTrajectory n) 0 x) ^ 2 *
        (edp079GalerkinFieldXX (extendedBasis n) (extendedTrajectory n) 0 x) ^ 2 + 0 =
      (1 / 2 : ℝ) * (edp079GalerkinFieldT (edp079HighFrequencyBasis n)
        (edp079HighFrequencyTrajectory n) 0 x) ^ 2 +
      (1 / 2 : ℝ) * (edp079GalerkinFieldXX (edp079HighFrequencyBasis n)
        (edp079HighFrequencyTrajectory n) 0 x) ^ 2 +
      (0 / 2 : ℝ) * (edp079GalerkinFieldX (edp079HighFrequencyBasis n)
        (edp079HighFrequencyTrajectory n) 0 x) ^ 2 *
        (edp079GalerkinFieldXX (edp079HighFrequencyBasis n)
          (edp079HighFrequencyTrajectory n) 0 x) ^ 2 + 0
    simp only [zero_div, zero_mul, add_zero]
    rw [fieldT_eq, fieldXX_eq]
  rw [heq, edp079HighFrequency_initial_energy]

/-- The counterexample parameters admit a common Lyapunov parameter. -/
theorem compatible_parameters :
    ∃ α : ℝ, 0 < α ∧
      α * max 1 (((1 + 1) * (2 * Real.pi) ^ 4 + 0 * (2 * Real.pi) ^ 2) / 1) < 1 ∧
      α * 1 + ((0 : ℝ) ^ 2 * (2 * Real.pi) ^ 2) / (2 * α * 1) < 1 := by
  have hM : 0 < max (1 : ℝ) (((1 + 1) * (2 * Real.pi) ^ 4 +
      0 * (2 * Real.pi) ^ 2) / 1) :=
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hκ : (0 : ℝ) ^ 2 * (2 * Real.pi) ^ 2 <
      min (1 / (2 * 1)) (1 / (2 * max 1
        (((1 + 1) * (2 * Real.pi) ^ 4 + 0 * (2 * Real.pi) ^ 2) / 1))) * 1 * 1 := by
    have hmin : 0 < min (1 / (2 : ℝ)) (1 / (2 * max 1
        (((1 + 1) * (2 * Real.pi) ^ 4 + 0 * (2 * Real.pi) ^ 2) / 1))) :=
      lt_min (by norm_num) (by positivity)
    have hzero : (0 : ℝ) ^ 2 * (2 * Real.pi) ^ 2 = 0 := by norm_num
    rw [hzero]
    simp only [mul_one]
    exact hmin
  exact edp079_lyapunov_compatible_alpha
    (L := 2 * Real.pi) (ρ₀ := 1) (ε := 1) (γ := 1) (ν := 0) (κ := 0)
    (by norm_num) (by norm_num) (by norm_num) hκ

/-- The counterexample satisfies the existing dimension-uniform exponential
energy estimate, with the same `α` for every Galerkin family. -/
theorem extended_uniform_decay :
    ∃ α : ℝ, 0 < α ∧
      α * max 1 (((1 + 1) * (2 * Real.pi) ^ 4 + 0 * (2 * Real.pi) ^ 2) / 1) < 1 ∧
      α * 1 + ((0 : ℝ) ^ 2 * (2 * Real.pi) ^ 2) / (2 * α * 1) < 1 ∧
      ∀ n t, t ∈ Set.Icc (0 : ℝ) 1 →
        edp079GalerkinEnergy (extendedBasis n) (extendedTrajectory n)
          1 1 0 (fun _ => 0) t ≤
        let M := max 1 (((1 + 1) * (2 * Real.pi) ^ 4 + 0 * (2 * Real.pi) ^ 2) / 1)
        let c₁ := 1 - α * M
        let c₂ := 1 + α * M
        let cd := min ((2 / 1) * (1 - α * 1 -
          ((0 : ℝ) ^ 2 * (2 * Real.pi) ^ 2) / (2 * α * 1))) (min α (α * 1))
        (c₂ / c₁) * (Real.pi / 2) * Real.exp (-(cd / c₂) * t) := by
  obtain ⟨α, hα, hsmall, hsub⟩ := compatible_parameters
  have hP : ∀ y : ℝ, HasDerivAt (fun _ : ℝ => (0 : ℝ))
      (-(fun _ : ℝ => (0 : ℝ)) y) y := by
    intro y
    simpa using hasDerivAt_const y (0 : ℝ)
  have hacc : ∀ n t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ j : Fin (n + 1),
      ContinuousOn (fun s => (extendedTrajectory n).dAcceleration s j)
        (Set.Icc (t - 1) (t + 1)) := by
    intro n t ht j
    exact (extended_acceleration_continuous n j).continuousOn
  have hinit : ∀ n, edp079GalerkinEnergy (extendedBasis n) (extendedTrajectory n)
      1 1 0 (fun _ => 0) 0 ≤ Real.pi / 2 := by
    intro n
    rw [extended_initial_energy]
  refine ⟨α, hα, hsmall, hsub, ?_⟩
  exact edp079GalerkinLyapunov_uniform_energy_decay
    (by positivity) (by norm_num) (fun n => n + 1) extendedBasis extendedTrajectory
    1 0 1 1 0 0 α 1 (Real.pi / 2) (fun _ => 0) (fun _ => 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hα (by norm_num) hsmall hsub hP (by intro y; norm_num)
    (by intro y; norm_num) continuous_const extended_system hacc hinit

/-- In the growing families, the curvature fields have no space-time
Cauchy subsequence under the squared-integral criterion. -/
theorem extended_no_spacetime_cauchy_subsequence :
    ¬ ∃ s : ℕ → ℕ, StrictMono s ∧
      ∀ ε > 0, ∃ N, ∀ i ≥ N, ∀ j ≥ N,
        (∫ t in (0 : ℝ)..1, ∫ x in (0 : ℝ)..(2 * Real.pi),
          (edp079GalerkinFieldXX (extendedBasis (s i))
              (extendedTrajectory (s i)) t x -
           edp079GalerkinFieldXX (extendedBasis (s j))
              (extendedTrajectory (s j)) t x) ^ 2) < ε := by
  rintro ⟨s, hs, hcauchy⟩
  apply edp079HighFrequency_no_spacetime_cauchy_subsequence
  refine ⟨s, hs, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := hcauchy ε hε
  refine ⟨N, ?_⟩
  intro i hi j hj
  simpa only [fieldXX_eq] using hN i hi j hj

/-- The `L²` class used in the compactness obstruction represents the
curvature of the extended Galerkin trajectory. -/
theorem extended_spacetimeLp_representation (n : ℕ) :
    edp079HighFrequencySpacetimeLp n =ᵐ[edp079HighFrequencySpacetimeMeasure]
      fun z => edp079GalerkinFieldXX (extendedBasis n) (extendedTrajectory n) z.1 z.2 := by
  have h := (edp079HighFrequencySpacetimeField_memLp n).coeFn_toLp
  filter_upwards [h] with z hz
  change edp079HighFrequencySpacetimeLp n z = edp079HighFrequencySpacetimeField n z at hz
  rw [hz, fieldXX_eq, edp079HighFrequency_fieldXX]
  rfl

/-- The growing Galerkin family has common initial energy and no Cauchy
subsequence of its curvature classes in space-time `L²`. -/
theorem growing_galerkin_Lp_counterexample :
    (∀ n, EDP079GalerkinTrajectorySystem (extendedBasis n) (extendedTrajectory n)
      1 0 1 1 0 0 (fun _ => 0)) ∧
    (∀ n, edp079GalerkinEnergy (extendedBasis n) (extendedTrajectory n)
      1 1 0 (fun _ => 0) 0 = Real.pi / 2) ∧
    (∀ n, edp079HighFrequencySpacetimeLp n =ᵐ[edp079HighFrequencySpacetimeMeasure]
      fun z => edp079GalerkinFieldXX (extendedBasis n) (extendedTrajectory n) z.1 z.2) ∧
    ¬ ∃ s : ℕ → ℕ, StrictMono s ∧
      CauchySeq (fun k => edp079HighFrequencySpacetimeLp (s k)) :=
  ⟨extended_system, extended_initial_energy, extended_spacetimeLp_representation,
    edp079HighFrequencySpacetimeLp_no_cauchy_subsequence⟩

/-- Growing Galerkin families can solve the projected equations and have
identical initial energy while their curvatures have no space-time Cauchy
subsequence in the iterated squared-integral criterion. -/
theorem growing_galerkin_counterexample :
    (∀ n, EDP079GalerkinTrajectorySystem (extendedBasis n) (extendedTrajectory n)
      1 0 1 1 0 0 (fun _ => 0)) ∧
    (∀ n, edp079GalerkinEnergy (extendedBasis n) (extendedTrajectory n)
      1 1 0 (fun _ => 0) 0 = Real.pi / 2) ∧
    ¬ ∃ s : ℕ → ℕ, StrictMono s ∧
      ∀ ε > 0, ∃ N, ∀ i ≥ N, ∀ j ≥ N,
        (∫ t in (0 : ℝ)..1, ∫ x in (0 : ℝ)..(2 * Real.pi),
          (edp079GalerkinFieldXX (extendedBasis (s i))
              (extendedTrajectory (s i)) t x -
           edp079GalerkinFieldXX (extendedBasis (s j))
              (extendedTrajectory (s j)) t x) ^ 2) < ε :=
  ⟨extended_system, extended_initial_energy, extended_no_spacetime_cauchy_subsequence⟩

end EDP079.HighFrequencyCounterexample

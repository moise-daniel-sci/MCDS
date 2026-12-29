module

public import MCDS.EDP079GalerkinCompactness

@[expose] public section

open Filter Topology MeasureTheory

namespace EDP079

/-- Clamped velocity profiles whose slopes remain bounded at high frequency. -/
noncomputable def edp079VelocityObstruction (n : ℕ) (x : ℝ) : ℝ :=
  (n + 1 : ℝ) * (edp079HighFrequencyMode n).phi x

noncomputable def edp079VelocityObstructionX (n : ℕ) (x : ℝ) : ℝ :=
  (n + 1 : ℝ) * (edp079HighFrequencyMode n).phix x

noncomputable def edp079VelocityObstructionXX (n : ℕ) (x : ℝ) : ℝ :=
  (n + 1 : ℝ) * (edp079HighFrequencyMode n).phixx x

theorem edp079VelocityObstruction_derivatives (n : ℕ) (x : ℝ) :
    HasDerivAt (edp079VelocityObstruction n) (edp079VelocityObstructionX n x) x ∧
    HasDerivAt (edp079VelocityObstructionX n) (edp079VelocityObstructionXX n x) x := by
  exact ⟨((edp079HighFrequencyMode n).hasDerivAt_phi x).const_mul _,
    ((edp079HighFrequencyMode n).hasDerivAt_phix x).const_mul _⟩

theorem edp079VelocityObstruction_clamped (n : ℕ) :
    edp079VelocityObstruction n 0 = 0 ∧
    edp079VelocityObstruction n (2 * Real.pi) = 0 ∧
    edp079VelocityObstructionX n 0 = 0 ∧
    edp079VelocityObstructionX n (2 * Real.pi) = 0 := by
  simp [edp079VelocityObstruction, edp079VelocityObstructionX,
    (edp079HighFrequencyMode n).phi_zero_left,
    (edp079HighFrequencyMode n).phi_zero_right,
    (edp079HighFrequencyMode n).phix_zero_left,
    (edp079HighFrequencyMode n).phix_zero_right]

theorem edp079VelocityObstruction_integrals (n : ℕ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), edp079VelocityObstruction n x ^ 2) =
        3 * Real.pi / (n + 1 : ℝ) ^ 2 ∧
    (∫ x in (0 : ℝ)..(2 * Real.pi), edp079VelocityObstructionX n x ^ 2) =
        Real.pi ∧
    (∫ x in (0 : ℝ)..(2 * Real.pi), edp079VelocityObstructionXX n x ^ 2) =
        (n + 1 : ℝ) ^ 2 * Real.pi := by
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have hs : Real.sin ((n + 1 : ℝ) * (2 * Real.pi)) = 0 := by
    simpa using Real.sin_add_nat_mul_two_pi 0 (n + 1)
  have hsin : (∫ x in (0 : ℝ)..(2 * Real.pi),
      Real.sin ((n + 1 : ℝ) * x) ^ 2) = Real.pi := by
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x ^ 2) hn,
      integral_sin_sq]
    simp only [mul_zero, Real.sin_zero, Real.cos_zero, sub_zero, hs,
      zero_mul, zero_add, smul_eq_mul]
    field_simp
  constructor
  · have heq : (fun x => edp079VelocityObstruction n x ^ 2) =
        fun x => (n + 1 : ℝ) ^ 2 * (edp079HighFrequencyMode n).phi x ^ 2 := by
      funext x
      simp only [edp079VelocityObstruction]
      ring
    rw [heq, intervalIntegral.integral_const_mul, edp079HighFrequency_mass_integral]
    field_simp
  constructor
  · have heq : (fun x => edp079VelocityObstructionX n x ^ 2) =
        fun x => Real.sin ((n + 1 : ℝ) * x) ^ 2 := by
      funext x
      simp only [edp079VelocityObstructionX, edp079HighFrequencyMode]
      field_simp
    rw [heq, hsin]
  · have heq : (fun x => edp079VelocityObstructionXX n x ^ 2) =
        fun x => (n + 1 : ℝ) ^ 2 * (edp079HighFrequencyMode n).phixx x ^ 2 := by
      funext x
      simp only [edp079VelocityObstructionXX]
      ring
    rw [heq, intervalIntegral.integral_const_mul, edp079HighFrequency_curvature_integral]

/-- Energy- and dissipation-level bounds do not control velocity curvature. -/
theorem edp079VelocityObstruction_unbounded (R : ℝ) :
    ∃ n : ℕ,
      (∫ x in (0 : ℝ)..(2 * Real.pi), edp079VelocityObstruction n x ^ 2) ≤ 3 * Real.pi ∧
      (∫ x in (0 : ℝ)..(2 * Real.pi), edp079VelocityObstructionX n x ^ 2) = Real.pi ∧
      R < (∫ x in (0 : ℝ)..(2 * Real.pi), edp079VelocityObstructionXX n x ^ 2) := by
  obtain ⟨n, hn⟩ := edp079HighFrequency_third_derivative_unbounded R
  refine ⟨n, ?_, ?_, ?_⟩
  · rw [(edp079VelocityObstruction_integrals n).1]
    have hden : 1 ≤ (n + 1 : ℝ) ^ 2 := by
      have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    exact div_le_self (by positivity) hden
  · exact (edp079VelocityObstruction_integrals n).2.1
  · rw [(edp079VelocityObstruction_integrals n).2.2]
    simpa only [edp079HighFrequency_third_derivative_integral] using hn

/-- A kinematic family with small displacement curvature and fast time oscillation. -/
noncomputable def edp079OscillatoryDisplacement (n : ℕ) (t x : ℝ) : ℝ :=
  (Real.sin ((n + 1 : ℝ) ^ 2 * t) / (n + 1 : ℝ) ^ 2) *
    edp079VelocityObstruction n x

noncomputable def edp079OscillatoryVelocity (n : ℕ) (t x : ℝ) : ℝ :=
  Real.cos ((n + 1 : ℝ) ^ 2 * t) * edp079VelocityObstruction n x

theorem edp079OscillatoryDisplacement_time_derivative (n : ℕ) (t x : ℝ) :
    HasDerivAt (fun s => edp079OscillatoryDisplacement n s x)
      (edp079OscillatoryVelocity n t x) t := by
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have h := (((Real.hasDerivAt_sin ((n + 1 : ℝ) ^ 2 * t)).comp t
    ((hasDerivAt_id t).const_mul ((n + 1 : ℝ) ^ 2))).div_const
      ((n + 1 : ℝ) ^ 2)).mul_const (edp079VelocityObstruction n x)
  convert h using 1 <;> simp [edp079OscillatoryDisplacement, edp079OscillatoryVelocity, hn]

theorem edp079Oscillatory_spatial_derivatives (n : ℕ) (t x : ℝ) :
    HasDerivAt (fun y => edp079OscillatoryDisplacement n t y)
      (Real.sin ((n + 1 : ℝ) ^ 2 * t) / (n + 1 : ℝ) ^ 2 *
        edp079VelocityObstructionX n x) x ∧
    HasDerivAt (fun y => Real.sin ((n + 1 : ℝ) ^ 2 * t) / (n + 1 : ℝ) ^ 2 *
        edp079VelocityObstructionX n y)
      (Real.sin ((n + 1 : ℝ) ^ 2 * t) / (n + 1 : ℝ) ^ 2 *
        edp079VelocityObstructionXX n x) x ∧
    HasDerivAt (fun y => edp079OscillatoryVelocity n t y)
      (Real.cos ((n + 1 : ℝ) ^ 2 * t) * edp079VelocityObstructionX n x) x ∧
    HasDerivAt (fun y => Real.cos ((n + 1 : ℝ) ^ 2 * t) *
        edp079VelocityObstructionX n y)
      (Real.cos ((n + 1 : ℝ) ^ 2 * t) * edp079VelocityObstructionXX n x) x := by
  have h := edp079VelocityObstruction_derivatives n x
  exact ⟨h.1.const_mul _, h.2.const_mul _, h.1.const_mul _, h.2.const_mul _⟩

theorem edp079Oscillatory_pointwise_energy_bounds (n : ℕ) (t : ℝ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), edp079OscillatoryVelocity n t x ^ 2) ≤
      3 * Real.pi ∧
    (∫ x in (0 : ℝ)..(2 * Real.pi),
      (Real.sin ((n + 1 : ℝ) ^ 2 * t) / (n + 1 : ℝ) ^ 2 *
        edp079VelocityObstructionXX n x) ^ 2) ≤ Real.pi := by
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have hden : 1 ≤ (n + 1 : ℝ) ^ 2 := by
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hspace (a : ℝ) (f : ℝ → ℝ) :
      (∫ x in (0 : ℝ)..(2 * Real.pi), (a * f x) ^ 2) =
        a ^ 2 * (∫ x in (0 : ℝ)..(2 * Real.pi), f x ^ 2) := by
    simp only [mul_pow, intervalIntegral.integral_const_mul]
  constructor
  · simp only [edp079OscillatoryVelocity, hspace, (edp079VelocityObstruction_integrals n).1]
    have hmass : 3 * Real.pi / (n + 1 : ℝ) ^ 2 ≤ 3 * Real.pi :=
      div_le_self (by positivity) hden
    have hcos := Real.cos_sq_le_one ((n + 1 : ℝ) ^ 2 * t)
    have hmass0 : 0 ≤ 3 * Real.pi / (n + 1 : ℝ) ^ 2 := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr hcos) hmass0]
  · rw [hspace, (edp079VelocityObstruction_integrals n).2.2]
    have heq : (Real.sin ((n + 1 : ℝ) ^ 2 * t) / (n + 1 : ℝ) ^ 2) ^ 2 *
        ((n + 1 : ℝ) ^ 2 * Real.pi) =
        Real.sin ((n + 1 : ℝ) ^ 2 * t) ^ 2 *
          (Real.pi / (n + 1 : ℝ) ^ 2) := by
      field_simp
    rw [heq]
    have hbase : Real.pi / (n + 1 : ℝ) ^ 2 ≤ Real.pi :=
      div_le_self Real.pi_pos.le hden
    have hsin := Real.sin_sq_le_one ((n + 1 : ℝ) ^ 2 * t)
    have hbase0 : 0 ≤ Real.pi / (n + 1 : ℝ) ^ 2 := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr hsin) hbase0]

/-- Exact space-time energies over one common period. These are kinematic
profiles, not asserted to solve the Galerkin equations. -/
theorem edp079Oscillatory_spacetime_integrals (n : ℕ) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), ∫ x in (0 : ℝ)..(2 * Real.pi),
      (Real.sin ((n + 1 : ℝ) ^ 2 * t) / (n + 1 : ℝ) ^ 2 *
        edp079VelocityObstructionXX n x) ^ 2) =
          Real.pi ^ 2 / (n + 1 : ℝ) ^ 2 ∧
    (∫ t in (0 : ℝ)..(2 * Real.pi), ∫ x in (0 : ℝ)..(2 * Real.pi),
      (Real.cos ((n + 1 : ℝ) ^ 2 * t) *
        edp079VelocityObstructionX n x) ^ 2) = Real.pi ^ 2 ∧
    (∫ t in (0 : ℝ)..(2 * Real.pi), ∫ x in (0 : ℝ)..(2 * Real.pi),
      (Real.cos ((n + 1 : ℝ) ^ 2 * t) *
        edp079VelocityObstructionXX n x) ^ 2) =
          (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 := by
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have hn2 : (n + 1 : ℝ) ^ 2 ≠ 0 := pow_ne_zero _ hn
  have hs : Real.sin ((n + 1 : ℝ) ^ 2 * (2 * Real.pi)) = 0 := by
    have h := Real.sin_add_nat_mul_two_pi 0 ((n + 1) ^ 2)
    push_cast at h
    simpa using h
  have hc : Real.cos ((n + 1 : ℝ) ^ 2 * (2 * Real.pi)) = 1 := by
    have h := Real.cos_nat_mul_two_pi ((n + 1) ^ 2)
    push_cast at h
    simpa using h
  have hsin : (∫ t in (0 : ℝ)..(2 * Real.pi),
      Real.sin ((n + 1 : ℝ) ^ 2 * t) ^ 2) = Real.pi := by
    rw [intervalIntegral.integral_comp_mul_left (fun t => Real.sin t ^ 2) hn2,
      integral_sin_sq]
    simp only [mul_zero, Real.sin_zero, Real.cos_zero, sub_zero, hs,
      zero_mul, zero_add, smul_eq_mul]
    field_simp
  have hcos : (∫ t in (0 : ℝ)..(2 * Real.pi),
      Real.cos ((n + 1 : ℝ) ^ 2 * t) ^ 2) = Real.pi := by
    rw [intervalIntegral.integral_comp_mul_left (fun t => Real.cos t ^ 2) hn2,
      integral_cos_sq]
    simp only [mul_zero, Real.cos_zero, Real.sin_zero, sub_zero, hs, hc,
      zero_add, smul_eq_mul]
    field_simp
  have hspace (a : ℝ) (f : ℝ → ℝ) :
      (∫ x in (0 : ℝ)..(2 * Real.pi), (a * f x) ^ 2) =
        a ^ 2 * (∫ x in (0 : ℝ)..(2 * Real.pi), f x ^ 2) := by
    simp only [mul_pow, intervalIntegral.integral_const_mul]
  constructor
  · simp_rw [hspace, (edp079VelocityObstruction_integrals n).2.2]
    have heq : (fun t : ℝ => (Real.sin ((n + 1 : ℝ) ^ 2 * t) /
        (n + 1 : ℝ) ^ 2) ^ 2 * ((n + 1 : ℝ) ^ 2 * Real.pi)) =
        fun t => (Real.pi / (n + 1 : ℝ) ^ 2) *
          Real.sin ((n + 1 : ℝ) ^ 2 * t) ^ 2 := by
      funext t
      field_simp
    rw [heq, intervalIntegral.integral_const_mul, hsin]
    ring
  constructor
  · simp_rw [hspace, (edp079VelocityObstruction_integrals n).2.1]
    rw [intervalIntegral.integral_mul_const, hcos]
    ring
  · simp_rw [hspace, (edp079VelocityObstruction_integrals n).2.2]
    rw [intervalIntegral.integral_mul_const, hcos]
    ring

theorem edp079Oscillatory_curvature_energy_tendsto_zero :
    Tendsto (fun n : ℕ =>
      ∫ t in (0 : ℝ)..(2 * Real.pi), ∫ x in (0 : ℝ)..(2 * Real.pi),
        (Real.sin ((n + 1 : ℝ) ^ 2 * t) / (n + 1 : ℝ) ^ 2 *
          edp079VelocityObstructionXX n x) ^ 2) atTop (nhds 0) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hsquare := (h.mul h).const_mul (Real.pi ^ 2)
  have heq : (fun n : ℕ =>
      ∫ t in (0 : ℝ)..(2 * Real.pi), ∫ x in (0 : ℝ)..(2 * Real.pi),
        (Real.sin ((n + 1 : ℝ) ^ 2 * t) / (n + 1 : ℝ) ^ 2 *
          edp079VelocityObstructionXX n x) ^ 2) =
      fun n : ℕ => Real.pi ^ 2 * ((1 / ((n : ℝ) + 1)) * (1 / ((n : ℝ) + 1))) := by
    funext n
    rw [(edp079Oscillatory_spacetime_integrals n).1]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [heq]
  simpa using hsquare

/-- Displacement curvature can become arbitrarily small in space-time while
velocity curvature becomes arbitrarily large, despite bounded dissipation. -/
theorem edp079Oscillatory_small_curvature_large_rate (δ R : ℝ) (hδ : 0 < δ) :
    ∃ n : ℕ,
      (∫ t in (0 : ℝ)..(2 * Real.pi), ∫ x in (0 : ℝ)..(2 * Real.pi),
        (Real.sin ((n + 1 : ℝ) ^ 2 * t) / (n + 1 : ℝ) ^ 2 *
          edp079VelocityObstructionXX n x) ^ 2) < δ ∧
      (∫ t in (0 : ℝ)..(2 * Real.pi), ∫ x in (0 : ℝ)..(2 * Real.pi),
        (Real.cos ((n + 1 : ℝ) ^ 2 * t) *
          edp079VelocityObstructionX n x) ^ 2) = Real.pi ^ 2 ∧
      R < (∫ t in (0 : ℝ)..(2 * Real.pi), ∫ x in (0 : ℝ)..(2 * Real.pi),
        (Real.cos ((n + 1 : ℝ) ^ 2 * t) *
          edp079VelocityObstructionXX n x) ^ 2) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (Real.pi ^ 2 / δ) (R / Real.pi ^ 2))
  have hn1 : Real.pi ^ 2 / δ < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
  have hn2 : R / Real.pi ^ 2 < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hk : (n : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
  have hkpos : 0 < (n + 1 : ℝ) ^ 2 := by positivity
  have hpi : 0 < Real.pi ^ 2 := by positivity
  refine ⟨n, ?_, (edp079Oscillatory_spacetime_integrals n).2.1, ?_⟩
  · rw [(edp079Oscillatory_spacetime_integrals n).1]
    apply (div_lt_iff₀ hkpos).2
    have h := (div_lt_iff₀ hδ).1 hn1
    nlinarith
  · rw [(edp079Oscillatory_spacetime_integrals n).2.2]
    have h := (div_lt_iff₀ hpi).1 hn2
    nlinarith

#print axioms edp079VelocityObstruction_derivatives
#print axioms edp079VelocityObstruction_clamped
#print axioms edp079VelocityObstruction_integrals
#print axioms edp079VelocityObstruction_unbounded
#print axioms edp079OscillatoryDisplacement_time_derivative
#print axioms edp079Oscillatory_spatial_derivatives
#print axioms edp079Oscillatory_pointwise_energy_bounds
#print axioms edp079Oscillatory_spacetime_integrals
#print axioms edp079Oscillatory_curvature_energy_tendsto_zero
#print axioms edp079Oscillatory_small_curvature_large_rate

end EDP079

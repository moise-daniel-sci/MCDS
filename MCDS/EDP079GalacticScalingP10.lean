module

public import MCDS.EDP079IntrinsicIndurationRegularityP9
public import MCDS.EDP079SpectralDimensionP10

@[expose] public section

open MeasureTheory
open Filter
open scoped BigOperators
open scoped Topology

namespace EDP079

/-- The spatial quartic induration integral in the intrinsic phase-space
representation. -/
noncomputable def edp079GalacticIndurationIntegral
    {L ε : ℝ} (hL : 0 < L) (X : SpectralPhaseSpace) : ℝ :=
  ∫ x, (edp079SpectralSlopeBounded (ε := ε) hL X x) ^ 2 *
    (((edp079SpectralCurvature (ε := ε) hL X :
      edp079H02CurvatureCompletion hL) :
      Lp ℝ 2 (edp079P4SpaceMeasure L)) x) ^ 2
    ∂edp079P4SpaceMeasure L

/-- A bound on the actual EDP 079 mechanical energy controls the integral
of slope squared times curvature squared. The repository's induration
energy coefficient is `c / 2`, yielding this stronger constant. -/
theorem edp079_galactic_induration_integral_le_of_mechanical_energy_bound
    {L ε c E₀ : ℝ} (hL : 0 < L) (hc : 0 < c)
    (X : SpectralPhaseSpace)
    (hEnergy :
      edp079SpectralMechanicalEnergy (ε := ε) hL c X ≤ E₀) :
    edp079GalacticIndurationIntegral (ε := ε) hL X ≤ 2 * E₀ / c := by
  have hI : 0 ≤ edp079GalacticIndurationIntegral (ε := ε) hL X := by
    unfold edp079GalacticIndurationIntegral
    exact integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hMechanical :
      ‖X‖ ^ 2 / 2 +
        c / 2 * edp079GalacticIndurationIntegral (ε := ε) hL X ≤ E₀ := by
    simpa [edp079SpectralMechanicalEnergy, edp079SpectralIndurationEnergy,
      edp079GalacticIndurationIntegral] using hEnergy
  have hProduct :
      edp079GalacticIndurationIntegral (ε := ε) hL X * c ≤ 2 * E₀ := by
    nlinarith [hMechanical, hI, sq_nonneg ‖X‖]
  exact (le_div_iff₀ hc).2 hProduct

/-- The requested `6 E₀ / c` cap follows as a weaker consequence; the
certified repository energy in fact gives `2 E₀ / c`. -/
theorem edp079_galactic_induration_integral_le_six_over_c
    {L ε c E₀ : ℝ} (hL : 0 < L) (hc : 0 < c) (hE₀ : 0 < E₀)
    (X : SpectralPhaseSpace)
    (hEnergy :
      edp079SpectralMechanicalEnergy (ε := ε) hL c X ≤ E₀) :
    edp079GalacticIndurationIntegral (ε := ε) hL X ≤ 6 * E₀ / c := by
  calc
    edp079GalacticIndurationIntegral (ε := ε) hL X ≤ 2 * E₀ / c :=
      edp079_galactic_induration_integral_le_of_mechanical_energy_bound
        hL hc X hEnergy
    _ ≤ 6 * E₀ / c := by
        exact (div_le_div_iff_of_pos_right hc).2 (by nlinarith [hE₀.le])

/-- Bending energy controls the canonical clamped slope pointwise and in
the one-half Hölder modulus, including for completed curvature states. -/
theorem edp079_galactic_slope_bounds_of_bending_energy
    {L ε E₀ : ℝ} (hL : 0 < L) (hε : 0 < ε) (hE₀ : 0 ≤ E₀)
    (X : SpectralPhaseSpace)
    (hEnergy : ε / 2 *
      ‖(edp079SpectralCurvature (ε := ε) hL X :
        Lp ℝ 2 (edp079P4SpaceMeasure L))‖ ^ 2 ≤ E₀) :
    (∀ x : Set.Icc (0 : ℝ) L,
      |edp079SpectralSlopeOnInterval (ε := ε) hL X x| ≤
        Real.sqrt (2 * L * E₀ / ε)) ∧
    (∀ x y : Set.Icc (0 : ℝ) L,
      |edp079SpectralSlopeOnInterval (ε := ε) hL X y -
        edp079SpectralSlopeOnInterval (ε := ε) hL X x| ≤
        Real.sqrt (2 * E₀ / ε) * Real.sqrt |y.1 - x.1|) := by
  let z := edp079SpectralCurvature (ε := ε) hL X
  have hsq : ‖(z : Lp ℝ 2 (edp079P4SpaceMeasure L))‖ ^ 2 ≤ 2 * E₀ / ε := by
    apply (le_div_iff₀ hε).2
    dsimp [z]
    nlinarith [hEnergy]
  have hnorm : ‖(z : Lp ℝ 2 (edp079P4SpaceMeasure L))‖ ≤ Real.sqrt (2 * E₀ / ε) := by
    calc
      ‖(z : Lp ℝ 2 (edp079P4SpaceMeasure L))‖ =
          Real.sqrt (‖(z : Lp ℝ 2 (edp079P4SpaceMeasure L))‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (2 * E₀ / ε) := Real.sqrt_le_sqrt hsq
  obtain ⟨u, v, hu0, hv0, hvbound, hvmod, humod, hvprimitive, huprimitive⟩ :=
    edp079H02_curvatureCompletion_representatives_have_moduli hL z
  have hv : v = edp079SpectralSlopeOnInterval (ε := ε) hL X :=
    edp079_spectral_slope_eq_of_primitive hL X v hvprimitive
  rw [hv] at hvbound hvmod
  constructor
  · intro x
    calc
      |edp079SpectralSlopeOnInterval (ε := ε) hL X x| ≤
          ‖(z : Lp ℝ 2 (edp079P4SpaceMeasure L))‖ * Real.sqrt L := hvbound x
      _ ≤ Real.sqrt (2 * E₀ / ε) * Real.sqrt L :=
        mul_le_mul_of_nonneg_right hnorm (Real.sqrt_nonneg _)
      _ = Real.sqrt (2 * L * E₀ / ε) := by
        rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * E₀ / ε)]
        congr 1
        ring
  · intro x y
    rcases le_total x.1 y.1 with hxy | hyx
    · calc
        |edp079SpectralSlopeOnInterval (ε := ε) hL X y -
            edp079SpectralSlopeOnInterval (ε := ε) hL X x| ≤
            ‖(z : Lp ℝ 2 (edp079P4SpaceMeasure L))‖ *
              Real.sqrt (y.1 - x.1) := hvmod x y hxy
        _ ≤ Real.sqrt (2 * E₀ / ε) * Real.sqrt (y.1 - x.1) :=
          mul_le_mul_of_nonneg_right hnorm (Real.sqrt_nonneg _)
        _ = Real.sqrt (2 * E₀ / ε) * Real.sqrt |y.1 - x.1| := by
          rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    · have h := hvmod y x hyx
      rw [abs_sub_comm] at h
      calc
        |edp079SpectralSlopeOnInterval (ε := ε) hL X y -
            edp079SpectralSlopeOnInterval (ε := ε) hL X x| ≤
            ‖(z : Lp ℝ 2 (edp079P4SpaceMeasure L))‖ *
              Real.sqrt (x.1 - y.1) := h
        _ ≤ Real.sqrt (2 * E₀ / ε) * Real.sqrt (x.1 - y.1) :=
          mul_le_mul_of_nonneg_right hnorm (Real.sqrt_nonneg _)
        _ = Real.sqrt (2 * E₀ / ε) * Real.sqrt |y.1 - x.1| := by
          rw [abs_of_nonpos (sub_nonpos.mpr hyx)]
          congr 2
          ring

/-- Normalized algebraic band-pass envelope, independently of any
physical interpretation of its parameter. -/
noncomputable def edp079GalacticWindow (ν : ℝ) : ℝ :=
  2 * ν / (1 + ν ^ 2)

/-- The envelope has its unique maximum at one. -/
theorem edp079_galactic_window_unique_maximum {ν : ℝ} (hν : 0 < ν) :
    0 ≤ edp079GalacticWindow ν ∧ edp079GalacticWindow ν ≤ 1 ∧
      (edp079GalacticWindow ν = 1 ↔ ν = 1) := by
  have hd : 0 < 1 + ν ^ 2 := by positivity
  have hnonneg : 0 ≤ edp079GalacticWindow ν := by
    unfold edp079GalacticWindow
    positivity
  have hmax : edp079GalacticWindow ν ≤ 1 := by
    unfold edp079GalacticWindow
    apply (div_le_one hd).2
    nlinarith [sq_nonneg (ν - 1)]
  refine ⟨hnonneg, hmax, ?_⟩
  constructor
  · intro h
    have heq : 2 * ν = 1 + ν ^ 2 := (div_eq_one_iff_eq hd.ne').1 h
    nlinarith [sq_nonneg (ν - 1)]
  · intro h
    subst ν
    norm_num [edp079GalacticWindow]

/-- Exact half-power window for the normalized envelope. -/
theorem edp079_galactic_window_half_power_iff {ν : ℝ} :
    1 / Real.sqrt 2 ≤ edp079GalacticWindow ν ↔
      Real.sqrt 2 - 1 ≤ ν ∧ ν ≤ Real.sqrt 2 + 1 := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd : 0 < 1 + ν ^ 2 := by positivity
  unfold edp079GalacticWindow
  rw [div_le_div_iff₀ hs hd]
  constructor
  · intro h
    constructor <;> nlinarith [sq_nonneg (ν - Real.sqrt 2 + 1),
      sq_nonneg (ν - Real.sqrt 2 - 1)]
  · rintro ⟨hl, hu⟩
    have hp := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)
    nlinarith

/-- Both tails vanish at rates bounded by twice the small parameter and
twice its reciprocal, respectively. -/
theorem edp079_galactic_window_tail_bounds {ν : ℝ} (hν : 0 < ν) :
    edp079GalacticWindow ν ≤ 2 * ν ∧ edp079GalacticWindow ν ≤ 2 / ν := by
  have hd : 0 < 1 + ν ^ 2 := by positivity
  unfold edp079GalacticWindow
  constructor
  · apply (div_le_iff₀ hd).2
    nlinarith [mul_nonneg hν.le (sq_nonneg ν)]
  · apply (div_le_div_iff₀ hd hν).2
    nlinarith

/-- Conditional effective expansion ratio for the prescribed window. -/
noncomputable def edp079HubbleRatio (η ν : ℝ) : ℝ :=
  Real.sqrt (1 + η * edp079GalacticWindow ν)

noncomputable def edp079HubbleEffective (Hcmb η ν : ℝ) : ℝ :=
  Hcmb * edp079HubbleRatio η ν

theorem edp079_hubble_effective_squared {Hcmb η ν : ℝ}
    (hη : 0 ≤ η) (hν : 0 < ν) :
    edp079HubbleEffective Hcmb η ν ^ 2 =
      Hcmb ^ 2 * (1 + η * edp079GalacticWindow ν) := by
  have hw := (edp079_galactic_window_unique_maximum hν).1
  unfold edp079HubbleEffective edp079HubbleRatio
  rw [mul_pow, Real.sq_sqrt (by positivity)]

/-- Positivity and the exact upper bound hold for the assumed relation. -/
theorem edp079_hubble_ratio_bounds {Hcmb η ν : ℝ}
    (hH : 0 < Hcmb) (hη : 0 ≤ η) (hν : 0 < ν) :
    1 ≤ edp079HubbleEffective Hcmb η ν / Hcmb ∧
      edp079HubbleEffective Hcmb η ν / Hcmb = edp079HubbleRatio η ν ∧
      edp079HubbleEffective Hcmb η ν / Hcmb ≤ Real.sqrt (1 + η) := by
  have hw := edp079_galactic_window_unique_maximum hν
  have hlow : 1 ≤ edp079HubbleRatio η ν := by
    unfold edp079HubbleRatio
    have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤
      1 + η * edp079GalacticWindow ν by nlinarith [mul_nonneg hη hw.1])
    simpa using h
  have hhigh : edp079HubbleRatio η ν ≤ Real.sqrt (1 + η) := by
    unfold edp079HubbleRatio
    apply Real.sqrt_le_sqrt
    nlinarith [mul_le_mul_of_nonneg_left hw.2.1 hη]
  have heq : edp079HubbleEffective Hcmb η ν / Hcmb = edp079HubbleRatio η ν := by
    unfold edp079HubbleEffective
    field_simp
  exact ⟨heq ▸ hlow, heq, heq ▸ hhigh⟩

/-- The shift is maximal at one; uniqueness is not asserted when η = 0. -/
theorem edp079_hubble_shift_maximum {η ν : ℝ} (hη : 0 ≤ η) (hν : 0 < ν) :
    edp079HubbleRatio η ν - 1 ≤ edp079HubbleRatio η 1 - 1 ∧
      edp079HubbleRatio η 1 - 1 = Real.sqrt (1 + η) - 1 := by
  have hmax := (edp079_hubble_ratio_bounds (Hcmb := 1) (ν := ν) (by norm_num) hη hν).2.2
  have hone : edp079HubbleRatio η 1 = Real.sqrt (1 + η) := by
    norm_num [edp079HubbleRatio, edp079GalacticWindow]
  rw [hone]
  constructor
  · have heq : edp079HubbleEffective 1 η ν / 1 = edp079HubbleRatio η ν := by
      simp [edp079HubbleEffective]
    rw [heq] at hmax
    linarith
  · rfl

/-- Quantitative bilateral tail bounds for the relative shift. -/
theorem edp079_hubble_shift_tail_bounds {η ν : ℝ} (hη : 0 ≤ η) (hν : 0 < ν) :
    0 ≤ edp079HubbleRatio η ν - 1 ∧
      edp079HubbleRatio η ν - 1 ≤ 2 * η * ν ∧
      edp079HubbleRatio η ν - 1 ≤ 2 * η / ν := by
  have hw := edp079_galactic_window_unique_maximum hν
  have ht := edp079_galactic_window_tail_bounds hν
  have hx : 0 ≤ η * edp079GalacticWindow ν := mul_nonneg hη hw.1
  have hroot : edp079HubbleRatio η ν ≤ 1 + η * edp079GalacticWindow ν := by
    unfold edp079HubbleRatio
    exact Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
  have hnonneg : 0 ≤ edp079HubbleRatio η ν - 1 := by
    have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤
      1 + η * edp079GalacticWindow ν by linarith)
    simp only [Real.sqrt_one] at h
    dsimp [edp079HubbleRatio]
    linarith
  have hlow := mul_le_mul_of_nonneg_left ht.1 hη
  have hhigh := mul_le_mul_of_nonneg_left ht.2 hη
  refine ⟨hnonneg, ?_, ?_⟩
  · nlinarith
  · have heq : η * (2 / ν) = 2 * η / ν := by ring
    rw [heq] at hhigh
    linarith

/-- The window tends to zero at zero and at positive infinity. -/
theorem edp079_galactic_window_tendsto_zero :
    Tendsto edp079GalacticWindow (𝓝 0) (𝓝 0) ∧
      Tendsto edp079GalacticWindow atTop (𝓝 0) := by
  constructor
  · have hcont : ContinuousAt edp079GalacticWindow 0 := by
      unfold edp079GalacticWindow
      fun_prop (disch := positivity)
    simpa [edp079GalacticWindow] using hcont.tendsto
  · have hbound : Tendsto (fun ν : ℝ => 2 / ν) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.const_mul (2 : ℝ))
    apply squeeze_zero' _ _ hbound
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν
      exact (edp079_galactic_window_unique_maximum hν).1
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν
      exact (edp079_galactic_window_tail_bounds hν).2

/-- The relative shift tends to zero at both ends of the window. -/
theorem edp079_hubble_shift_tendsto_zero (η : ℝ) :
    Tendsto (fun ν => edp079HubbleRatio η ν - 1) (𝓝 0) (𝓝 0) ∧
      Tendsto (fun ν => edp079HubbleRatio η ν - 1) atTop (𝓝 0) := by
  have aux {F : Filter ℝ} (hw : Tendsto edp079GalacticWindow F (𝓝 0)) :
      Tendsto (fun ν => edp079HubbleRatio η ν - 1) F (𝓝 0) := by
    have hi : Tendsto (fun ν => 1 + η * edp079GalacticWindow ν) F (𝓝 1) := by
      simpa using (tendsto_const_nhds.add (hw.const_mul η))
    have hr := (Real.continuous_sqrt.tendsto 1).comp hi
    have hc : Tendsto (fun _ : ℝ => (1 : ℝ)) F (𝓝 1) := tendsto_const_nhds
    simpa [edp079HubbleRatio] using hr.sub hc
  exact ⟨aux edp079_galactic_window_tendsto_zero.1,
    aux edp079_galactic_window_tendsto_zero.2⟩

/-- Dimensionless monopole scale parameter. -/
noncomputable def edp079GalacticMassNu (G a₀ R M : ℝ) : ℝ :=
  Real.sqrt (G * M / (a₀ * R ^ 2))

/-- Lower half-power threshold for a monopole of mass `M` at radius `R`. -/
noncomputable def edp079GalacticCriticalMass (G a₀ R : ℝ) : ℝ :=
  (Real.sqrt 2 - 1) ^ 2 * (a₀ * R ^ 2) / G

theorem edp079_galactic_critical_mass_exact (G a₀ R : ℝ) :
    edp079GalacticCriticalMass G a₀ R =
      (3 - 2 * Real.sqrt 2) * (a₀ * R ^ 2) / G := by
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcoef : (Real.sqrt 2 - 1) ^ 2 = 3 - 2 * Real.sqrt 2 := by nlinarith
  unfold edp079GalacticCriticalMass
  rw [hcoef]

/-- The strict lower-window condition is exactly a strict mass bound. -/
theorem edp079_galactic_mass_nu_lt_iff
    {G a₀ R M : ℝ} (hG : 0 < G) (ha₀ : 0 < a₀) (hR : 0 < R)
    (hM : 0 ≤ M) :
    edp079GalacticMassNu G a₀ R M < Real.sqrt 2 - 1 ↔
      M < edp079GalacticCriticalMass G a₀ R := by
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hq : 0 ≤ Real.sqrt 2 - 1 := by nlinarith
  have hd : 0 < a₀ * R ^ 2 := by positivity
  have hnu : 0 ≤ edp079GalacticMassNu G a₀ R M := Real.sqrt_nonneg _
  have hsq :
      (edp079GalacticMassNu G a₀ R M) ^ 2 = G * M / (a₀ * R ^ 2) := by
    unfold edp079GalacticMassNu
    rw [Real.sq_sqrt (by positivity)]
  have hrel :
      G * M = (edp079GalacticMassNu G a₀ R M) ^ 2 * (a₀ * R ^ 2) := by
    rw [hsq]
    field_simp
  have hcrit :
      G * edp079GalacticCriticalMass G a₀ R =
        (Real.sqrt 2 - 1) ^ 2 * (a₀ * R ^ 2) := by
    unfold edp079GalacticCriticalMass
    field_simp
  constructor
  · intro h
    have hsq_lt : (edp079GalacticMassNu G a₀ R M) ^ 2 <
        (Real.sqrt 2 - 1) ^ 2 := by
      apply sq_lt_sq.mpr
      simpa [abs_of_nonneg hnu, abs_of_nonneg hq] using h
    have hprod := mul_lt_mul_of_pos_right hsq_lt hd
    nlinarith
  · intro h
    have hprod := mul_lt_mul_of_pos_left h hG
    have hsq_lt : (edp079GalacticMassNu G a₀ R M) ^ 2 <
        (Real.sqrt 2 - 1) ^ 2 := by nlinarith
    have habs := sq_lt_sq.mp hsq_lt
    simpa [abs_of_nonneg hnu, abs_of_nonneg hq] using habs

/-- Below the mass threshold the window is sub-half-power and bounded
above by a constant times `sqrt M`, including at zero mass. -/
theorem edp079_galactic_subcritical_mass_window
    {G a₀ R M : ℝ} (hG : 0 < G) (ha₀ : 0 < a₀) (hR : 0 < R)
    (hM : 0 ≤ M) (hcrit : M < edp079GalacticCriticalMass G a₀ R) :
    edp079GalacticWindow (edp079GalacticMassNu G a₀ R M) < 1 / Real.sqrt 2 ∧
      edp079GalacticWindow (edp079GalacticMassNu G a₀ R M) ≤
        2 * Real.sqrt (G / (a₀ * R ^ 2)) * Real.sqrt M := by
  have hnu := (edp079_galactic_mass_nu_lt_iff hG ha₀ hR hM).2 hcrit
  have hnonneg : 0 ≤ edp079GalacticMassNu G a₀ R M := Real.sqrt_nonneg _
  have hbound :
      edp079GalacticWindow (edp079GalacticMassNu G a₀ R M) ≤
        2 * edp079GalacticMassNu G a₀ R M := by
    by_cases hz : edp079GalacticMassNu G a₀ R M = 0
    · simp [hz, edp079GalacticWindow]
    · have hpositive : 0 < edp079GalacticMassNu G a₀ R M :=
        lt_of_le_of_ne hnonneg (Ne.symm hz)
      exact (edp079_galactic_window_tail_bounds hpositive).1
  constructor
  · apply lt_of_not_ge
    intro h
    have hwindow := (edp079_galactic_window_half_power_iff.mp h).1
    linarith
  · have hfactor :
        edp079GalacticMassNu G a₀ R M =
          Real.sqrt (G / (a₀ * R ^ 2)) * Real.sqrt M := by
      unfold edp079GalacticMassNu
      have heq : G * M / (a₀ * R ^ 2) = (G / (a₀ * R ^ 2)) * M := by ring
      rw [heq, Real.sqrt_mul (by positivity)]
    calc
      edp079GalacticWindow (edp079GalacticMassNu G a₀ R M) ≤
          2 * edp079GalacticMassNu G a₀ R M := hbound
      _ = 2 * Real.sqrt (G / (a₀ * R ^ 2)) * Real.sqrt M := by
          rw [hfactor]
          ring

/-- On the subcritical interval the same square-root dependence is also
a lower bound, so the upper estimate is order-sharp. -/
theorem edp079_galactic_subcritical_mass_window_lower
    {G a₀ R M : ℝ} (hG : 0 < G) (ha₀ : 0 < a₀) (hR : 0 < R)
    (hM : 0 ≤ M) (hcrit : M < edp079GalacticCriticalMass G a₀ R) :
    Real.sqrt (G / (a₀ * R ^ 2)) * Real.sqrt M ≤
      edp079GalacticWindow (edp079GalacticMassNu G a₀ R M) := by
  have hnu := (edp079_galactic_mass_nu_lt_iff hG ha₀ hR hM).2 hcrit
  have hnonneg : 0 ≤ edp079GalacticMassNu G a₀ R M := Real.sqrt_nonneg _
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hsmall : edp079GalacticMassNu G a₀ R M ≤ 1 := by nlinarith
  have hsquare : (edp079GalacticMassNu G a₀ R M) ^ 2 ≤ 1 := by nlinarith
  have hlower : edp079GalacticMassNu G a₀ R M ≤
      edp079GalacticWindow (edp079GalacticMassNu G a₀ R M) := by
    unfold edp079GalacticWindow
    apply (le_div_iff₀ (by positivity)).2
    have hp := mul_nonneg hnonneg (sub_nonneg.mpr hsquare)
    nlinarith
  have hfactor :
      edp079GalacticMassNu G a₀ R M =
        Real.sqrt (G / (a₀ * R ^ 2)) * Real.sqrt M := by
    unfold edp079GalacticMassNu
    have heq : G * M / (a₀ * R ^ 2) = (G / (a₀ * R ^ 2)) * M := by ring
    rw [heq, Real.sqrt_mul (by positivity)]
  simpa only [hfactor] using hlower

/-- Two equal equatorial energies and `n` equal residual energies. -/
noncomputable def edp079PlanarModalEnergies (n : ℕ) (p : ℝ) : Fin (2 + n) → ℝ :=
  Fin.addCases (fun _ : Fin 2 => p / 2) (fun _ : Fin n => (1 - p) / n)

/-- Inverse participation ratio for the explicit modal energy distribution.
Here `n` is the number of residual modes, so the total is `2+n`. -/
theorem edp079_planar_spectral_dimension_formula
    (n : ℕ) (hn : 0 < n) (p : ℝ) :
    edp079EffectiveSpectralDimension (edp079PlanarModalEnergies n p) =
      1 / (p ^ 2 / 2 + (1 - p) ^ 2 / (n : ℝ)) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  have hsum : (∑ i, edp079PlanarModalEnergies n p i) = 1 := by
    simp [edp079PlanarModalEnergies, Fin.sum_univ_add]
    field_simp
    ring
  have hsum_sq : (∑ i, (edp079PlanarModalEnergies n p i) ^ 2) =
      p ^ 2 / 2 + (1 - p) ^ 2 / (n : ℝ) := by
    simp [edp079PlanarModalEnergies, Fin.sum_univ_add]
    field_simp
  simp [edp079EffectiveSpectralDimension, hsum, hsum_sq]

theorem edp079_planar_spectral_dimension_pure (n : ℕ) (hn : 0 < n) :
    edp079EffectiveSpectralDimension (edp079PlanarModalEnergies n 1) = 2 := by
  rw [edp079_planar_spectral_dimension_formula n hn]
  norm_num

/-- At least 95% of the energy in the two modes gives the explicit bound. -/
theorem edp079_planar_spectral_dimension_high_fraction
    (n : ℕ) (hn : 0 < n) {p : ℝ} (hp : (19 : ℝ) / 20 ≤ p) :
    edp079EffectiveSpectralDimension (edp079PlanarModalEnergies n p) ≤
      (800 : ℝ) / 361 ∧ (800 : ℝ) / 361 < (111 : ℝ) / 50 := by
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hres : 0 ≤ (1 - p) ^ 2 / (n : ℝ) :=
    div_nonneg (sq_nonneg _) hnpos.le
  have hp2 : ((19 : ℝ) / 20) ^ 2 ≤ p ^ 2 := by nlinarith
  have hden : 0 < p ^ 2 / 2 + (1 - p) ^ 2 / (n : ℝ) := by nlinarith
  constructor
  · rw [edp079_planar_spectral_dimension_formula n hn]
    apply (div_le_iff₀ hden).2
    nlinarith
  · norm_num

/-- A prescribed algebraic interpolation, not a derivation of a physical RAR. -/
noncomputable def edp079RARAcceleration (a₀ g : ℝ) : ℝ :=
  g + Real.sqrt (a₀ * g)

/-- The Newtonian relative correction is exactly the square-root ratio. -/
theorem edp079_rar_newtonian_bounds {a₀ g : ℝ} (ha : 0 < a₀) (hg : 0 < g) :
    1 < edp079RARAcceleration a₀ g / g ∧
      edp079RARAcceleration a₀ g / g = 1 + Real.sqrt (a₀ / g) ∧
      edp079RARAcceleration a₀ g / g ≤ 1 + Real.sqrt (a₀ / g) := by
  have hs : Real.sqrt (a₀ * g) / g = Real.sqrt (a₀ / g) := by
    rw [Real.sqrt_mul ha.le, Real.sqrt_div ha.le]
    have hroot : 0 < Real.sqrt g := Real.sqrt_pos.2 hg
    have hsq : (Real.sqrt g) ^ 2 = g := Real.sq_sqrt hg.le
    field_simp
    nlinarith
  have heq : edp079RARAcceleration a₀ g / g = 1 + Real.sqrt (a₀ / g) := by
    unfold edp079RARAcceleration
    rw [add_div, div_self hg.ne', hs]
  refine ⟨?_, heq, le_of_eq heq⟩
  rw [heq]
  have : 0 < Real.sqrt (a₀ / g) := Real.sqrt_pos.2 (div_pos ha hg)
  linarith

/-- In the low-acceleration normalization the correction is explicit. -/
theorem edp079_rar_deep_bounds {a₀ g : ℝ} (ha : 0 < a₀) (hg : 0 < g) :
    Real.sqrt (a₀ * g) ≤ edp079RARAcceleration a₀ g ∧
      edp079RARAcceleration a₀ g / Real.sqrt (a₀ * g) =
        1 + Real.sqrt (g / a₀) := by
  have hr : 0 < Real.sqrt (a₀ * g) := Real.sqrt_pos.2 (mul_pos ha hg)
  have hs : g / Real.sqrt (a₀ * g) = Real.sqrt (g / a₀) := by
    rw [Real.sqrt_mul ha.le, Real.sqrt_div hg.le]
    have hroota : 0 < Real.sqrt a₀ := Real.sqrt_pos.2 ha
    have hrootg : 0 < Real.sqrt g := Real.sqrt_pos.2 hg
    have hsq : (Real.sqrt g) ^ 2 = g := Real.sq_sqrt hg.le
    field_simp
    nlinarith
  constructor
  · unfold edp079RARAcceleration
    linarith
  · unfold edp079RARAcceleration
    rw [add_div, div_self hr.ne', hs]
    ring

/-- Explicit epsilon bounds express both normalized asymptotic regimes. -/
theorem edp079_rar_asymptotic_error_bounds {a₀ g ε : ℝ}
    (ha : 0 < a₀) (hg : 0 < g) (hε : 0 ≤ ε) :
    (a₀ / g ≤ ε ^ 2 → edp079RARAcceleration a₀ g / g ≤ 1 + ε) ∧
      (g / a₀ ≤ ε ^ 2 →
        edp079RARAcceleration a₀ g / Real.sqrt (a₀ * g) ≤ 1 + ε) := by
  constructor
  · intro h
    rw [(edp079_rar_newtonian_bounds ha hg).2.1]
    have hs := Real.sqrt_le_sqrt h
    rw [Real.sqrt_sq hε] at hs
    linarith
  · intro h
    rw [(edp079_rar_deep_bounds ha hg).2]
    have hs := Real.sqrt_le_sqrt h
    rw [Real.sqrt_sq hε] at hs
    linarith

/-- Time for a prescribed exponential to reach a larger amplitude. -/
noncomputable def edp079ExponentialAmplificationTime (δ₀ δsat γ : ℝ) : ℝ :=
  Real.log (δsat / δ₀) / γ

/-- Exponential reference amplitude with a constant growth rate. -/
noncomputable def edp079ExponentialAmplitude (δ₀ γ t : ℝ) : ℝ :=
  δ₀ * Real.exp (γ * t)

theorem edp079_exponential_amplification_hits_threshold
    {δ₀ δsat γ : ℝ} (hδ₀ : 0 < δ₀) (hδ : δ₀ < δsat) (hγ : 0 < γ) :
    edp079ExponentialAmplitude δ₀ γ (edp079ExponentialAmplificationTime δ₀ δsat γ) =
      δsat := by
  have hratio : 0 < δsat / δ₀ := div_pos (lt_trans hδ₀ hδ) hδ₀
  unfold edp079ExponentialAmplitude edp079ExponentialAmplificationTime
  have htime : γ * (Real.log (δsat / δ₀) / γ) = Real.log (δsat / δ₀) := by
    field_simp
  rw [htime, Real.exp_log hratio]
  field_simp

/-- Faster positive exponential growth reaches the same threshold sooner.
This conditional identity does not prove a cosmological growth mechanism. -/
theorem edp079_faster_exponential_amplification
    {δ₀ δsat γJ γM : ℝ} (hδ₀ : 0 < δ₀) (hδ : δ₀ < δsat)
    (hγJ : 0 < γJ) (hγ : γJ < γM) :
    1 < γM / γJ ∧
      edp079ExponentialAmplificationTime δ₀ δsat γM =
        edp079ExponentialAmplificationTime δ₀ δsat γJ / (γM / γJ) ∧
      edp079ExponentialAmplificationTime δ₀ δsat γM <
        edp079ExponentialAmplificationTime δ₀ δsat γJ ∧
      edp079ExponentialAmplificationTime δ₀ δsat γJ -
          edp079ExponentialAmplificationTime δ₀ δsat γM =
        (1 - 1 / (γM / γJ)) *
          edp079ExponentialAmplificationTime δ₀ δsat γJ ∧
      0 < edp079ExponentialAmplificationTime δ₀ δsat γJ -
        edp079ExponentialAmplificationTime δ₀ δsat γM := by
  have hγM : 0 < γM := lt_trans hγJ hγ
  have hlog : 0 < Real.log (δsat / δ₀) :=
    Real.log_pos ((one_lt_div hδ₀).2 hδ)
  have hlt : edp079ExponentialAmplificationTime δ₀ δsat γM <
      edp079ExponentialAmplificationTime δ₀ δsat γJ := by
    unfold edp079ExponentialAmplificationTime
    exact div_lt_div_of_pos_left hlog hγJ hγ
  refine ⟨(one_lt_div hγJ).2 hγ, ?_, hlt, ?_, sub_pos.mpr hlt⟩
  · unfold edp079ExponentialAmplificationTime
    field_simp
  · unfold edp079ExponentialAmplificationTime
    field_simp

/-- The nonnegative real fourth root used by the conditional quartic balance. -/
noncomputable def edp079QuarticBalanceVelocity
    (α β M_b : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt ((β / α) * M_b))

/-- Solving the algebraic order-four balance determines its nonnegative
velocity. This is an algebraic implication, not a physical derivation of the
balance equation. -/
theorem edp079_quartic_balance_velocity_of_identity
    {α β v M_b : ℝ} (hα : 0 < α) (_hβ : 0 < β)
    (_hM : 0 ≤ M_b) (hv : 0 ≤ v)
    (hBalance : α * v ^ 4 = β * M_b) :
    v = edp079QuarticBalanceVelocity α β M_b := by
  have hFourth :
      v ^ 4 = (β / α) * M_b := by
    calc
      v ^ 4 = (α * v ^ 4) / α := by
        field_simp [ne_of_gt hα]
      _ = (β * M_b) / α := by rw [hBalance]
      _ = (β / α) * M_b := by ring
  have hInner :
      Real.sqrt ((β / α) * M_b) = v ^ 2 := by
    calc
      Real.sqrt ((β / α) * M_b) = Real.sqrt (v ^ 4) := by rw [hFourth]
      _ = Real.sqrt ((v ^ 2) ^ 2) := by congr 1; ring
      _ = |v ^ 2| := Real.sqrt_sq_eq_abs _
      _ = v ^ 2 := abs_of_nonneg (sq_nonneg v)
  unfold edp079QuarticBalanceVelocity
  rw [hInner, Real.sqrt_sq_eq_abs, abs_of_nonneg hv]

/-- Fourth-root factorization of the balance velocity. -/
theorem edp079_quartic_balance_velocity_factorization
    {α β M_b : ℝ} (hα : 0 < α) (hβ : 0 < β) (_hM : 0 ≤ M_b) :
    edp079QuarticBalanceVelocity α β M_b =
      Real.sqrt (Real.sqrt (β / α)) * Real.sqrt (Real.sqrt M_b) := by
  have hβα : 0 ≤ β / α := (div_pos hβ hα).le
  unfold edp079QuarticBalanceVelocity
  rw [Real.sqrt_mul hβα, Real.sqrt_mul (Real.sqrt_nonneg (β / α))]

/-- Under positive mass rescaling, the quartic-balance velocity scales with
the fourth root of that rescaling factor. -/
theorem edp079_quartic_balance_velocity_scale
    {α β M_b r : ℝ} (_hα : 0 < α) (_hβ : 0 < β)
    (_hM : 0 ≤ M_b) (hr : 0 < r) :
    edp079QuarticBalanceVelocity α β (r * M_b) =
      Real.sqrt (Real.sqrt r) *
        edp079QuarticBalanceVelocity α β M_b := by
  have hProduct :
      (β / α) * (r * M_b) = r * ((β / α) * M_b) := by ring
  unfold edp079QuarticBalanceVelocity
  rw [hProduct, Real.sqrt_mul hr.le,
    Real.sqrt_mul (Real.sqrt_nonneg r)]

#print axioms edp079_galactic_induration_integral_le_of_mechanical_energy_bound
#print axioms edp079_galactic_induration_integral_le_six_over_c
#print axioms edp079_galactic_slope_bounds_of_bending_energy
#print axioms edp079_galactic_window_unique_maximum
#print axioms edp079_galactic_window_half_power_iff
#print axioms edp079_galactic_window_tail_bounds
#print axioms edp079_hubble_effective_squared
#print axioms edp079_hubble_ratio_bounds
#print axioms edp079_hubble_shift_maximum
#print axioms edp079_hubble_shift_tail_bounds
#print axioms edp079_galactic_window_tendsto_zero
#print axioms edp079_hubble_shift_tendsto_zero
#print axioms edp079_galactic_critical_mass_exact
#print axioms edp079_galactic_mass_nu_lt_iff
#print axioms edp079_galactic_subcritical_mass_window
#print axioms edp079_galactic_subcritical_mass_window_lower
#print axioms edp079_planar_spectral_dimension_formula
#print axioms edp079_planar_spectral_dimension_pure
#print axioms edp079_planar_spectral_dimension_high_fraction
#print axioms edp079_rar_newtonian_bounds
#print axioms edp079_rar_deep_bounds
#print axioms edp079_rar_asymptotic_error_bounds
#print axioms edp079_exponential_amplification_hits_threshold
#print axioms edp079_faster_exponential_amplification
#print axioms edp079_quartic_balance_velocity_of_identity
#print axioms edp079_quartic_balance_velocity_factorization
#print axioms edp079_quartic_balance_velocity_scale

end EDP079

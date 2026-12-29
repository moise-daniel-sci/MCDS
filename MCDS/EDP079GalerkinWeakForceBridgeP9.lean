module

public import MCDS.EDP079GalerkinPhaseBridgeP9
public import MCDS.EDP079GalerkinP5Energy
public import MCDS.EDP079SpectralClassificationP9

@[expose] public section

open Filter Topology MeasureTheory

namespace EDP079

/-- The slope reconstructed from a normalized finite phase has the same
energy scaling as the physical Galerkin slope. -/
theorem edp079_galerkin_normalized_phase_slope_ae {L : ℝ} (hL : 0 < L)
    (ε ρ : ℝ) {n : ℕ} (basis : EDP079GalerkinFamily L n)
    (a : EDP079GalerkinTrajectory n) (t : ℝ) :
    ∀ᵐ x ∂edp079P4SpaceMeasure L,
      edp079H02CurvatureCompletionToSlopeLp hL
        (edp079GalerkinNormalizedPhase hL ε ρ basis a t).fst x =
          Real.sqrt ε * edp079GalerkinFieldX basis a t x := by
  have h := edp079_galerkin_phase_slope_ae hL basis (a.d t)
  have hs := Lp.coeFn_smul (Real.sqrt ε)
    (edp079H02CurvatureCompletionToSlopeLp hL
      (edp079GalerkinPhaseCurvature hL basis (a.d t)))
  filter_upwards [h, hs] with x hx hsx
  change edp079H02CurvatureCompletionToSlopeLp hL
    (Real.sqrt ε • edp079GalerkinPhaseCurvature hL basis (a.d t)) x = _
  rw [map_smul, hsx]
  change Real.sqrt ε * _ = _
  exact congrArg (fun y : ℝ => Real.sqrt ε * y) hx

/-- A P3 slope limit is also the slope reconstructed from any almost-everywhere
time limit of the normalized curvature phases on the same indices. -/
theorem edp079_galerkin_slope_projection_of_P3
    {L ε ρ T : ℝ} (hL : 0 < L)
    (family : EDP079SpectralEigenGalerkinFamily L)
    (a : ∀ n, EDP079GalerkinTrajectory n) (s r : ℕ → ℕ) (hr : StrictMono r)
    (p : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
    (hp : Tendsto (fun n => edp079P3SlopeLp family a T (s n)) atTop (nhds p))
    (z : Lp (edp079H02CurvatureCompletion hL) 2
      (volume.restrict (Set.Icc (0 : ℝ) T)))
    (hz : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      Tendsto (fun n => (edp079GalerkinNormalizedPhase hL ε ρ
        (family.finite (s (r n))).toGalerkinFamily (a (s (r n))) t).fst)
        atTop (nhds (z t))) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      ∀ᵐ x ∂edp079P4SpaceMeasure L,
        edp079H02CurvatureCompletionToSlopeLp hL (z t) x =
          Real.sqrt ε * p (t, x) := by
  let μ := volume.restrict (Set.Icc (0 : ℝ) T)
  have hslope : TendstoInMeasure (edp079P3SpacetimeMeasure T L)
      (fun n => edp079P3SlopeField family a (s (r n))) atTop p :=
    TendstoInMeasure.congr
      (fun n => (edp079P3SlopeField_memLp family a T (s (r n))).coeFn_toLp)
      EventuallyEq.rfl (tendstoInMeasure_of_tendsto_Lp (hp.comp hr.tendsto_atTop))
  obtain ⟨j, hj, hjlim⟩ := hslope.exists_seq_tendsto_ae
  have hslices : ∀ᵐ t ∂μ, ∀ᵐ x ∂edp079P4SpaceMeasure L,
      Tendsto (fun n => edp079P3SlopeField family a (s (r (j n))) (t,x))
        atTop (nhds (p (t,x))) :=
    Measure.ae_ae_of_ae_prod (μ := μ) (ν := edp079P4SpaceMeasure L) hjlim
  filter_upwards [hz, hslices] with t ht hxt
  let b : ℕ → edp079P9SpatialLp L := fun n =>
    edp079H02CurvatureCompletionToSlopeLp hL
      (edp079GalerkinNormalizedPhase hL ε ρ
        (family.finite (s (r (j n)))).toGalerkinFamily (a (s (r (j n)))) t).fst
  have hb : Tendsto b atTop (nhds (edp079H02CurvatureCompletionToSlopeLp hL (z t))) :=
    (edp079H02CurvatureCompletionToSlopeLp hL).continuous.continuousAt.tendsto.comp
      (ht.comp hj.tendsto_atTop)
  obtain ⟨k, hk, hklim⟩ := (tendstoInMeasure_of_tendsto_Lp hb).exists_seq_tendsto_ae
  have hreps : ∀ᵐ x ∂edp079P4SpaceMeasure L, ∀ n,
      b n x = Real.sqrt ε * edp079P3SlopeField family a (s (r (j n))) (t,x) := by
    apply ae_all_iff.2
    intro n
    exact edp079_galerkin_normalized_phase_slope_ae hL ε ρ _ _ t
  filter_upwards [hxt, hklim, hreps] with x hx hbx hrep
  have hphysical : Tendsto (fun n => Real.sqrt ε *
      edp079P3SlopeField family a (s (r (j (k n)))) (t,x))
      atTop (nhds (Real.sqrt ε * p (t,x))) :=
    (hx.comp hk.tendsto_atTop).const_mul (Real.sqrt ε)
  have hbx' : Tendsto (fun n => Real.sqrt ε *
      edp079P3SlopeField family a (s (r (j (k n)))) (t,x))
      atTop (nhds (edp079H02CurvatureCompletionToSlopeLp hL (z t) x)) := by
    simpa only [hrep] using hbx
  exact tendsto_nhds_unique hbx' hphysical

/-- At an identified curvature and slope slice, the intrinsic force agrees
with the physical cubic variation on every regular clamped test. -/
theorem edp079_induration_force_eq_physical_slice
    {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) (c : ℝ)
    (z : edp079H02CurvatureCompletion hL) (p w : ℝ → ℝ)
    (hp : ∀ᵐ x ∂edp079P4SpaceMeasure L,
      edp079H02CurvatureCompletionToSlopeLp hL z x = Real.sqrt ε * p x)
    (hw : ∀ᵐ x ∂edp079P4SpaceMeasure L,
      (z : edp079P9SpatialLp L) x = Real.sqrt ε * w x)
    (φ : EDP079RegularClampedTest L) :
    edp079SpectralIndurationTestForce (ε := ε) hL c
      ((edp079SpectralSynthesis hL).symm
        (WithLp.toLp 2 (z, (0 : edp079P9SpatialLp L))))
      (edp079SpectralRegularTestState (ε := ε) hL φ) =
        c * ((∫ x, (p x * φ.phix x) * w x ^ 2 ∂edp079P4SpaceMeasure L) +
          ∫ x, p x ^ 2 * (w x * φ.phixx x) ∂edp079P4SpaceMeasure L) := by
  let X := (edp079SpectralSynthesis hL).symm
    (WithLp.toLp 2 (z, (0 : edp079P9SpatialLp L)))
  let Y := edp079SpectralRegularTestState (ε := ε) hL φ
  have he : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.2 hε).ne'
  have hcurv : edp079SpectralCurvature (ε := ε) hL X =
      (Real.sqrt ε)⁻¹ • z := by
    simp [X, edp079SpectralCurvature]
  have hw' : ∀ᵐ x ∂edp079P4SpaceMeasure L,
      ((edp079SpectralCurvature (ε := ε) hL X :
        edp079H02CurvatureCompletion hL) : edp079P9SpatialLp L) x = w x := by
    rw [hcurv]
    have hs := Lp.coeFn_smul (Real.sqrt ε)⁻¹ (z : edp079P9SpatialLp L)
    filter_upwards [hw, hs] with x hx hsx
    change ((Real.sqrt ε)⁻¹ • (z : edp079P9SpatialLp L)) x = w x
    rw [hsx]
    change (Real.sqrt ε)⁻¹ * (z : edp079P9SpatialLp L) x = w x
    rw [hx]
    field_simp
  have hp' : ∀ᵐ x ∂edp079P4SpaceMeasure L,
      edp079SpectralSlopeBounded (ε := ε) hL X x = p x := by
    have hs := edp079_spectral_slope_bounded_ae (ε := ε) hL X
    rw [hcurv, map_smul] at hs
    have hsmul := Lp.coeFn_smul (Real.sqrt ε)⁻¹
      (edp079H02CurvatureCompletionToSlopeLp hL z)
    filter_upwards [hp, hs, hsmul] with x hx hsx hsmulx
    rw [hsmulx] at hsx
    change (Real.sqrt ε)⁻¹ * edp079H02CurvatureCompletionToSlopeLp hL z x =
      edp079SpectralSlopeBounded (ε := ε) hL X x at hsx
    rw [hx] at hsx
    have heq : (Real.sqrt ε)⁻¹ * (Real.sqrt ε * p x) = p x := by field_simp
    exact hsx.symm.trans heq
  have htest := edp079_spectral_regular_test_projections_ae hL hε φ
  change edp079SpectralIndurationTestForce (ε := ε) hL c X Y = _
  rw [edp079_spectral_induration_test_force_apply, edp079SpectralIndurationPairing]
  congr 1
  congr 1
  · apply integral_congr_ae
    filter_upwards [hp', hw', htest] with x hx hwx ht
    rw [hx, hwx, ← ht.1]
  · apply integral_congr_ae
    filter_upwards [hp', hw', htest] with x hx hwx ht
    rw [hx, hwx, ← ht.2]

/-- A P5 energy solution and its intrinsic cubic force arise on the same
Galerkin subsequence. The energy statement is an inequality, and no
strong phase-rate limit is asserted. -/
theorem edp079_concrete_weak_energy_force_of_virial_smallness
    {L T ρ ν γ ε κ c B K : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 ≤ γ) (hε : 0 < ε)
    (a : ∀ n, EDP079GalerkinTrajectory n)
    {P Vprime : ℝ → ℝ} (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hVp : Continuous Vprime)
    (hs : ∀ n, EDP079GalerkinTrajectorySystem
      ((edp079ConcreteBiharmonicSpectralFamily hL).finite n).toGalerkinFamily
      (a n) ρ ν γ ε κ c Vprime)
    (hB : ∀ n t, t ∈ Set.Icc 0 T →
      (∫ x in (0 : ℝ)..L,
        edp079P3CurvatureField (edp079ConcreteBiharmonicSpectralFamily hL) a n (t,x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc 0 T →
      (∫ x in (0 : ℝ)..L,
        edp079P4VelocityField (edp079ConcreteBiharmonicSpectralFamily hL) a n (t,x) ^ 2) ≤ K)
    (hsmall : 4 * |c| * L * B * edp079VirialA2Constant < ε)
    {u₀ p₀ w₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    (I : EDP079P5PreparedData (edp079ConcreteBiharmonicSpectralFamily hL) a u₀ p₀ w₀ u₁) :
    ∃ (s : ℕ → ℕ) (u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L))
      (z : Lp (edp079H02CurvatureCompletion hL) 2
        (volume.restrict (Set.Icc (0 : ℝ) T))),
      EDP079P4ModalLimit (edp079ConcreteBiharmonicSpectralFamily hL) a
        hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q ∧
      EDP079P4WeakSolution T L ρ ν γ ε κ c Vprime u₀ u₁ u p w v q ∧
      (∀ η : EDP079P5EnergyTest T,
        edp079P5Energy (edp079P3SpacetimeMeasure T L) (fun x => -η.eta' x.1)
            ρ ε c P u p w v +
          edp079P5DissipationWork (edp079P3SpacetimeMeasure T L)
            (fun x => η.eta x.1) ν γ κ p v q ≤
          η.eta 0 * edp079ExactTotalEnergy L ρ ε c P u₀ p₀ w₀ u₁) ∧
      Tendsto (fun n => ∫ t,
        ‖edp079SpectralIndurationTestForce (ε := ε) hL c
            ((edp079SpectralSynthesis hL).symm
              (edp079GalerkinNormalizedPhase hL ε ρ
                ((edp079ConcreteBiharmonicSpectralFamily hL).finite (s n)).toGalerkinFamily
                (a (s n)) t)) -
          edp079SpectralIndurationTestForce (ε := ε) hL c
            ((edp079SpectralSynthesis hL).symm
              (WithLp.toLp 2 (z t, (0 : edp079P9SpatialLp L))))‖
          ∂(volume.restrict (Set.Icc (0 : ℝ) T))) atTop (nhds 0) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
        ∀ᵐ x ∂edp079P4SpaceMeasure L,
          ((z t : edp079H02CurvatureCompletion hL) : edp079P9SpatialLp L) x =
            Real.sqrt ε * w (t, x)) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
        ∀ᵐ x ∂edp079P4SpaceMeasure L,
          edp079H02CurvatureCompletionToSlopeLp hL (z t) x =
            Real.sqrt ε * p (t, x)) ∧
      ∀ φ : EDP079RegularClampedTest L,
        ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
          edp079SpectralIndurationTestForce (ε := ε) hL c
            ((edp079SpectralSynthesis hL).symm
              (WithLp.toLp 2 (z t, (0 : edp079P9SpatialLp L))))
            (edp079SpectralRegularTestState (ε := ε) hL φ) =
              c * ((∫ x, (p (t,x) * φ.phix x) * w (t,x) ^ 2
                  ∂edp079P4SpaceMeasure L) +
                ∫ x, p (t,x) ^ 2 * (w (t,x) * φ.phixx x)
                  ∂edp079P4SpaceMeasure L) := by
  obtain ⟨s, u, p, w, v, q, M, H, henergy⟩ :=
    edp079_energy_solution_of_virial_smallness
      (edp079ConcreteBiharmonicSpectralFamily hL) a hL hT hρ hν hγ hP hVp hs hB hK
      hsmall I (edp079P9_spatialDensity hL)
  obtain ⟨z, hforce, hz⟩ :=
    edp079_galerkin_force_integral_of_P3 (ρ := ρ) hL hε.le hT c
      (edp079ConcreteBiharmonicSpectralFamily hL) a s w M.curvature hB
  obtain ⟨z', r, hr, _, hphase, hz'⟩ :=
    edp079_galerkin_curvature_phase_limit_of_P3 (ρ := ρ) hL hε.le
      (edp079ConcreteBiharmonicSpectralFamily hL) a s w M.curvature
  have hsame : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), z t = z' t := by
    filter_upwards [hz, hz'] with t ht ht'
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [ht, ht'] with x hx hx'
    exact hx.trans hx'.symm
  have hslope := edp079_galerkin_slope_projection_of_P3 (ρ := ρ) hL
    (edp079ConcreteBiharmonicSpectralFamily hL) a s r hr p M.slope z' hphase
  have hslope' : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      ∀ᵐ x ∂edp079P4SpaceMeasure L,
        edp079H02CurvatureCompletionToSlopeLp hL (z t) x =
          Real.sqrt ε * p (t,x) := by
    filter_upwards [hsame, hslope] with t ht hslope
    simpa only [ht] using hslope
  refine ⟨s, u, p, w, v, q, z, M, H, henergy, hforce, hz, hslope', ?_⟩
  intro φ
  filter_upwards [hz, hslope'] with t ht hslope
  exact edp079_induration_force_eq_physical_slice hL hε c (z t)
    (fun x => p (t,x)) (fun x => w (t,x)) hslope ht φ

#print axioms edp079_galerkin_normalized_phase_slope_ae
#print axioms edp079_galerkin_slope_projection_of_P3
#print axioms edp079_induration_force_eq_physical_slice
#print axioms edp079_concrete_weak_energy_force_of_virial_smallness

end EDP079

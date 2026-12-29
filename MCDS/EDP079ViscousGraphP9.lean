module

public import MCDS.EDP079MildKinematicsP9
public import MCDS.EDP079IntrinsicEnergyBalanceP9

@[expose] public section

open Filter MeasureTheory Set
open scoped InnerProductSpace lp

namespace EDP079

/-- Every fixed viscous derivative coefficient is a continuous linear
functional of the primary phase; no global bound in the mode index is
asserted. -/
noncomputable def edp079SpectralVelocityDerivativeCoefficientCLM
    {L ρ : ℝ} (hL : 0 < L) (k : ℕ) : SpectralPhaseSpace →L[ℝ] ℝ :=
  (-1 : ℝ) •
    (innerSL ℝ ((edp079P4_interval_memLp
      ((clampedTestMode hL k).phix_continuousOn.mono Set.Icc_subset_uIcc) 2).toLp
        (clampedTestMode hL k).phix)).comp
      (((Real.sqrt ρ)⁻¹ •
        (WithLp.sndL (p := 2) (𝕜 := ℝ)
          (α := edp079H02CurvatureCompletion hL) (β := edp079P9SpatialLp L))).comp
        (edp079SpectralSynthesis hL).toLinearIsometry.toContinuousLinearMap)

theorem edp079_spectral_velocity_derivative_coefficient_clm
    {L ρ : ℝ} (hL : 0 < L) (X : SpectralPhaseSpace) (k : ℕ) :
    edp079SpectralVelocityDerivativeCoefficientCLM (ρ := ρ) hL k X =
      edp079SpectralVelocityDerivativeCoefficient (ρ := ρ) hL X k := by
  let m := edp079P4_interval_memLp
    ((clampedTestMode hL k).phix_continuousOn.mono Set.Icc_subset_uIcc) 2
  simp only [edp079SpectralVelocityDerivativeCoefficientCLM, neg_one_smul]
  change -⟪m.toLp (clampedTestMode hL k).phix, edp079SpectralVelocity (ρ := ρ) hL X⟫_ℝ =
    -(∫ x, edp079SpectralVelocity (ρ := ρ) hL X x *
      (clampedTestMode hL k).phix x ∂edp079P4SpaceMeasure L)
  congr 1
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [m.coeFn_toLp] with x hx
  simp [hx]

/-- The square-summable modal derivative domain is a linear subspace.
It does not encode the homogeneous velocity trace. -/
noncomputable def edp079SpectralViscousSubmodule
    {L ρ : ℝ} (hL : 0 < L) : Submodule ℝ SpectralPhaseSpace where
  carrier := {X | edp079SpectralViscousDomain (ρ := ρ) hL X}
  zero_mem' := by
    change edp079SpectralViscousDomain (ρ := ρ) hL 0
    rw [edp079_spectral_viscous_domain_iff_modal_derivative]
    refine ⟨0, ?_⟩
    intro k
    rw [← edp079_spectral_velocity_derivative_coefficient_clm]
    simp
  add_mem' := by
    intro X Y hX hY
    obtain ⟨Q, hQ⟩ := (edp079_spectral_viscous_domain_iff_modal_derivative hL X).1 hX
    obtain ⟨R, hR⟩ := (edp079_spectral_viscous_domain_iff_modal_derivative hL Y).1 hY
    apply (edp079_spectral_viscous_domain_iff_modal_derivative hL (X + Y)).2
    refine ⟨Q + R, ?_⟩
    intro k
    rw [inner_add_right, hQ, hR]
    simp only [← edp079_spectral_velocity_derivative_coefficient_clm, map_add]
  smul_mem' := by
    intro a X hX
    obtain ⟨Q, hQ⟩ := (edp079_spectral_viscous_domain_iff_modal_derivative hL X).1 hX
    apply (edp079_spectral_viscous_domain_iff_modal_derivative hL (a • X)).2
    refine ⟨a • Q, ?_⟩
    intro k
    rw [real_inner_smul_right, hQ]
    simp only [← edp079_spectral_velocity_derivative_coefficient_clm, map_smul,
      smul_eq_mul]

/-- The reconstructed modal derivative is linear on its explicit
square-summability domain. -/
noncomputable def edp079SpectralModalVelocityDerivativeLinear
    {L ρ : ℝ} (hL : 0 < L) :
    edp079SpectralViscousSubmodule (ρ := ρ) hL →ₗ[ℝ] edp079P9SpatialLp L where
  toFun X := edp079SpectralModalVelocityDerivative (ρ := ρ) hL X.val X.property
  map_add' X Y := by
    have hX : edp079SpectralViscousDomain (ρ := ρ) hL X.val := X.property
    have hY : edp079SpectralViscousDomain (ρ := ρ) hL Y.val := Y.property
    have hXY : edp079SpectralViscousDomain (ρ := ρ) hL (X + Y).val := (X + Y).property
    apply (edp079_spectral_modal_velocity_derivative_unique (ρ := ρ) hL (X + Y).val
      hXY
      (edp079SpectralModalVelocityDerivative (ρ := ρ) hL X.val hX +
        edp079SpectralModalVelocityDerivative (ρ := ρ) hL Y.val hY) ?_).symm
    intro k
    rw [inner_add_right, edp079_spectral_modal_velocity_derivative_coefficients (ρ := ρ),
      edp079_spectral_modal_velocity_derivative_coefficients (ρ := ρ)]
    simp only [← edp079_spectral_velocity_derivative_coefficient_clm]
    change edp079SpectralVelocityDerivativeCoefficientCLM (ρ := ρ) hL k X.val +
        edp079SpectralVelocityDerivativeCoefficientCLM (ρ := ρ) hL k Y.val =
      edp079SpectralVelocityDerivativeCoefficientCLM (ρ := ρ) hL k (X.val + Y.val)
    exact (map_add (edp079SpectralVelocityDerivativeCoefficientCLM (ρ := ρ) hL k)
      X.val Y.val).symm
  map_smul' a X := by
    have hX : edp079SpectralViscousDomain (ρ := ρ) hL X.val := X.property
    have haX : edp079SpectralViscousDomain (ρ := ρ) hL (a • X).val := (a • X).property
    apply (edp079_spectral_modal_velocity_derivative_unique (ρ := ρ) hL (a • X).val
      haX
      (a • edp079SpectralModalVelocityDerivative (ρ := ρ) hL X.val hX) ?_).symm
    intro k
    rw [real_inner_smul_right, edp079_spectral_modal_velocity_derivative_coefficients (ρ := ρ)]
    simp only [← edp079_spectral_velocity_derivative_coefficient_clm]
    change a * edp079SpectralVelocityDerivativeCoefficientCLM (ρ := ρ) hL k X.val =
      edp079SpectralVelocityDerivativeCoefficientCLM (ρ := ρ) hL k (a • X.val)
    simpa only [smul_eq_mul] using
      (map_smul (edp079SpectralVelocityDerivativeCoefficientCLM (ρ := ρ) hL k) a X.val).symm

/-- The viscous energy is a quadratic form on the modal domain; the cross
term is the spatial inner product of the reconstructed derivatives. -/
theorem edp079_spectral_viscous_energy_add
    {L ρ : ℝ} (hL : 0 < L)
    (X Y : edp079SpectralViscousSubmodule (ρ := ρ) hL) :
    edp079SpectralViscousEnergy (ρ := ρ) hL (X + Y).val =
      edp079SpectralViscousEnergy (ρ := ρ) hL X.val +
        2 * ⟪edp079SpectralModalVelocityDerivativeLinear hL X,
          edp079SpectralModalVelocityDerivativeLinear hL Y⟫_ℝ +
        edp079SpectralViscousEnergy (ρ := ρ) hL Y.val := by
  rw [← edp079_spectral_modal_velocity_derivative_energy (ρ := ρ) hL (X + Y).val
      (X + Y).property,
    ← edp079_spectral_modal_velocity_derivative_energy (ρ := ρ) hL X.val X.property,
    ← edp079_spectral_modal_velocity_derivative_energy (ρ := ρ) hL Y.val Y.property]
  change ‖edp079SpectralModalVelocityDerivativeLinear hL (X + Y)‖ ^ 2 =
    ‖edp079SpectralModalVelocityDerivativeLinear hL X‖ ^ 2 +
      2 * ⟪edp079SpectralModalVelocityDerivativeLinear hL X,
        edp079SpectralModalVelocityDerivativeLinear hL Y⟫_ℝ +
      ‖edp079SpectralModalVelocityDerivativeLinear hL Y‖ ^ 2
  rw [map_add, norm_add_sq_real]

/-- The graph records the modal derivative, not a velocity boundary
condition or the Kelvin--Voigt generator. -/
def edp079SpectralModalVelocityDerivativeGraph
    {L ρ : ℝ} (hL : 0 < L) : Set (SpectralPhaseSpace × edp079P9SpatialLp L) :=
  {p | ∃ h : edp079SpectralViscousDomain (ρ := ρ) hL p.1,
    p.2 = edp079SpectralModalVelocityDerivative (ρ := ρ) hL p.1 h}

theorem edp079_spectral_modal_velocity_derivative_graph_iff
    {L ρ : ℝ} (hL : 0 < L) (X : SpectralPhaseSpace) (Q : edp079P9SpatialLp L) :
    (X, Q) ∈ edp079SpectralModalVelocityDerivativeGraph (ρ := ρ) hL ↔
      ∀ k, ⟪edp079SpectralValueBasis hL k, Q⟫_ℝ =
        edp079SpectralVelocityDerivativeCoefficientCLM (ρ := ρ) hL k X := by
  constructor
  · rintro ⟨hX, hQ⟩ k
    change Q = edp079SpectralModalVelocityDerivative (ρ := ρ) hL X hX at hQ
    rw [hQ]
    rw [edp079_spectral_velocity_derivative_coefficient_clm]
    exact edp079_spectral_modal_velocity_derivative_coefficients hL X hX k
  · intro hQ
    have hQ' : ∀ k, ⟪edp079SpectralValueBasis hL k, Q⟫_ℝ =
        edp079SpectralVelocityDerivativeCoefficient (ρ := ρ) hL X k := by
      intro k
      rw [← edp079_spectral_velocity_derivative_coefficient_clm]
      exact hQ k
    have hX := (edp079_spectral_viscous_domain_iff_modal_derivative hL X).2 ⟨Q, hQ'⟩
    exact ⟨hX, edp079_spectral_modal_velocity_derivative_unique hL X hX Q hQ'⟩

/-- Every distributional `L²` velocity derivative belongs to the modal
graph and is exactly the reconstructed modal derivative. -/
theorem edp079_spectral_distributional_derivative_in_modal_graph
    {L ρ : ℝ} (hL : 0 < L) (X : SpectralPhaseSpace) (Q : edp079P9SpatialLp L)
    (hweak : EDP079DistributionalDerivative (edp079SpectralVelocity (ρ := ρ) hL X) Q) :
    (X, Q) ∈ edp079SpectralModalVelocityDerivativeGraph (ρ := ρ) hL := by
  rw [edp079_spectral_modal_velocity_derivative_graph_iff]
  intro k
  rw [edp079_spectral_velocity_derivative_coefficient_clm,
    edp079_spectralValueBasis_apply, L2.inner_def]
  have hinner :
      (∫ x, ⟪edp079H02ValueLp hL (clampedTestMode hL k) x, Q x⟫_ℝ
        ∂edp079P4SpaceMeasure L) =
      ∫ x, Q x * (clampedTestMode hL k).phi x ∂edp079P4SpaceMeasure L := by
    apply integral_congr_ae
    filter_upwards [(edp079H02ValueMemLp hL (clampedTestMode hL k)).coeFn_toLp] with x hx
    change edp079H02ValueLp hL (clampedTestMode hL k) x =
      (clampedTestMode hL k).phi x at hx
    rw [Real.inner_apply, hx, mul_comm]
  rw [hinner]
  have hw := edp079P9_distributional_derivative_regular_test hL hweak
    (clampedTestMode hL k)
  unfold edp079SpectralVelocityDerivativeCoefficient
  linarith

/-- Physical viscous phase domain: velocity has a distributional `L²`
derivative and its canonical continuous representative has zero endpoint
traces. This does not impose a domain on the full generator. -/
def edp079SpectralPhysicalViscousDomain {L ρ : ℝ} (hL : 0 < L)
    (X : SpectralPhaseSpace) : Prop :=
  ∃ (Q : edp079P9SpatialLp L)
    (hweak : EDP079DistributionalDerivative (edp079SpectralVelocity (ρ := ρ) hL X) Q),
    let V := edp079P9DistributionalRepresentative hL
      (edp079SpectralVelocity (ρ := ρ) hL X) Q hweak
    V 0 = 0 ∧ V L = 0

theorem edp079_spectral_physical_viscous_domain_in_modal_domain
    {L ρ : ℝ} (hL : 0 < L) (X : SpectralPhaseSpace)
    (hX : edp079SpectralPhysicalViscousDomain (ρ := ρ) hL X) :
    ∃ (hmodal : edp079SpectralViscousDomain (ρ := ρ) hL X)
      (hweak : EDP079DistributionalDerivative (edp079SpectralVelocity (ρ := ρ) hL X)
        (edp079SpectralModalVelocityDerivative (ρ := ρ) hL X hmodal)),
      let V := edp079P9DistributionalRepresentative hL
        (edp079SpectralVelocity (ρ := ρ) hL X)
        (edp079SpectralModalVelocityDerivative (ρ := ρ) hL X hmodal) hweak
      V 0 = 0 ∧ V L = 0 := by
  obtain ⟨Q, hweak, h0, hL0⟩ := hX
  obtain ⟨hmodal, hQ⟩ :=
    edp079_spectral_distributional_derivative_in_modal_graph hL X Q hweak
  change Q = edp079SpectralModalVelocityDerivative (ρ := ρ) hL X hmodal at hQ
  have hweak' : EDP079DistributionalDerivative (edp079SpectralVelocity (ρ := ρ) hL X)
      (edp079SpectralModalVelocityDerivative (ρ := ρ) hL X hmodal) := hQ ▸ hweak
  have hspec := edp079P9_distributionalRepresentative_spec hL
    (edp079SpectralVelocity (ρ := ρ) hL X) Q hweak
  have heq := edp079P9_distributionalRepresentative_eqOn hL
    (edp079SpectralVelocity (ρ := ρ) hL X)
    (edp079SpectralModalVelocityDerivative (ρ := ρ) hL X hmodal) hweak'
    hspec.1 hspec.2.2.1
  refine ⟨hmodal, hweak', ?_, ?_⟩
  · exact (heq ⟨le_rfl, hL.le⟩).trans h0
  · exact (heq ⟨hL.le, le_rfl⟩).trans hL0

/-- Every velocity in the clamped `H²` core belongs to the physical
viscous domain, with its completed slope as distributional derivative. -/
theorem edp079_spectral_clamped_velocity_in_physical_viscous_domain
    {L ρ : ℝ} (hL : 0 < L) (X : SpectralPhaseSpace)
    (z : edp079H02CurvatureCompletion hL)
    (hv : edp079SpectralVelocity (ρ := ρ) hL X =
      edp079H02CurvatureCompletionToValueLp hL z) :
    edp079SpectralPhysicalViscousDomain (ρ := ρ) hL X := by
  have hm : (edp079H02CurvatureCompletionToValueLp hL z,
      edp079H02CurvatureCompletionToSlopeLp hL z, (z : edp079P9SpatialLp L)) ∈
      EDP079SobolevH02 hL := by
    exact ⟨z, rfl⟩
  have ht := (edp079P9_sobolevH02_iff_distributional_clamped hL _).1 hm
  obtain ⟨hweak, _, h0, hL0, _, _⟩ := ht
  unfold edp079SpectralPhysicalViscousDomain
  rw [hv]
  exact ⟨edp079H02CurvatureCompletionToSlopeLp hL z, hweak, h0, hL0⟩

/-- The physical viscous domain is dense in the finite-energy phase space.
The proof uses the dense clamped `H²` velocity core and does not assert
density in the graph norm of the full Kelvin--Voigt generator. -/
theorem edp079_spectral_physical_viscous_domain_dense
    {L ρ : ℝ} (hL : 0 < L) :
    Dense {X : SpectralPhaseSpace | edp079SpectralPhysicalViscousDomain (ρ := ρ) hL X} := by
  let D : Set SpectralPhaseSpace :=
    {X | edp079SpectralPhysicalViscousDomain (ρ := ρ) hL X}
  apply dense_iff_closure_eq.mpr
  change closure D = Set.univ
  apply Set.eq_univ_of_forall
  intro X
  let S := edp079SpectralSynthesis hL
  let F : edp079P9SpatialLp L → SpectralPhaseSpace :=
    fun v => S.symm (WithLp.toLp 2 ((S X).fst, v))
  have hF : Continuous F :=
    S.symm.continuous.comp
      ((WithLp.prod_continuous_toLp 2 _ _).comp (continuous_const.prodMk continuous_id))
  have hclosed : IsClosed {v : edp079P9SpatialLp L | F v ∈ closure D} :=
    isClosed_closure.preimage hF
  have hcore (z : edp079H02CurvatureCompletion hL) :
      F (edp079H02CurvatureCompletionToValueLp hL z) ∈ closure D := by
    apply subset_closure
    change edp079SpectralPhysicalViscousDomain (ρ := ρ) hL
      (F (edp079H02CurvatureCompletionToValueLp hL z))
    apply edp079_spectral_clamped_velocity_in_physical_viscous_domain hL _
      ((Real.sqrt ρ)⁻¹ • z)
    simp [F, S, edp079SpectralVelocity]
  have hx : F (S X).snd ∈ closure D :=
    (edp079H02_curvatureCompletionToValueLp_denseRange hL).induction_on
    (S X).snd hclosed hcore
  have he : WithLp.toLp 2 ((S X).fst, (S X).snd) = S X := by
    change WithLp.toLp 2 (WithLp.ofLp (S X)) = S X
    exact WithLp.toLp_ofLp 2 (S X)
  simpa [F, he] using hx

/-- The closed modal derivative is densely defined in the phase norm. -/
theorem edp079_spectral_viscous_domain_dense
    {L ρ : ℝ} (hL : 0 < L) :
    Dense {X : SpectralPhaseSpace | edp079SpectralViscousDomain (ρ := ρ) hL X} := by
  apply (edp079_spectral_physical_viscous_domain_dense (ρ := ρ) hL).mono
  intro X hX
  exact (edp079_spectral_physical_viscous_domain_in_modal_domain hL X hX).choose

/-- A zero velocity satisfies the distributional derivative and both
homogeneous velocity traces. -/
theorem edp079_spectral_zero_velocity_in_physical_viscous_domain
    {L ρ : ℝ} (hL : 0 < L) (X : SpectralPhaseSpace)
    (hv : edp079SpectralVelocity (ρ := ρ) hL X = 0) :
    edp079SpectralPhysicalViscousDomain (ρ := ρ) hL X := by
  have hz : (fun x : ℝ => (0 : edp079P9SpatialLp L) x) =ᵐ[edp079P4SpaceMeasure L]
      fun _ => (0 : ℝ) := Lp.coeFn_zero ℝ 2 (edp079P4SpaceMeasure L)
  have hweak : EDP079DistributionalDerivative
      (edp079SpectralVelocity (ρ := ρ) hL X) 0 := by
    rw [hv]
    apply edp079P9_ac_representative_distributional_derivative hL
      (F := fun _ => 0)
    · exact (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
    · exact hz.symm
    · filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hz] with x hx hxI
      have hx' : (0 : edp079P9SpatialLp L) x = 0 := hx hxI
      simpa only [hx'] using hasDerivAt_const x (0 : ℝ)
  have hV : (fun _ : ℝ => (0 : ℝ)) =ᵐ[edp079P4SpaceMeasure L]
      edp079SpectralVelocity (ρ := ρ) hL X := by
    rw [hv]
    exact hz.symm
  have heq := edp079P9_distributionalRepresentative_eqOn hL
    (edp079SpectralVelocity (ρ := ρ) hL X) 0 hweak continuous_const hV
  exact ⟨0, hweak, heq ⟨le_rfl, hL.le⟩, heq ⟨hL.le, le_rfl⟩⟩

/-- The modal graph alone is strictly larger than the trace-constrained
physical domain: a constant velocity has nonzero boundary traces. -/
theorem edp079_spectral_constant_velocity_not_physical_viscous
    {L : ℝ} (hL : 0 < L) :
    ¬ edp079SpectralPhysicalViscousDomain (ρ := 1) hL
      (edp079SpectralConstantVelocityState hL) := by
  rintro ⟨Q, hweak, h0, _⟩
  have hone : (fun _ : ℝ => (1 : ℝ)) =ᵐ[edp079P4SpaceMeasure L]
      edp079SpectralVelocity (ρ := 1) hL (edp079SpectralConstantVelocityState hL) := by
    filter_upwards [edp079_spectral_constant_velocity_ae hL] with x hx
    exact hx.symm
  have heq := edp079P9_distributionalRepresentative_eqOn hL
    (edp079SpectralVelocity (ρ := 1) hL (edp079SpectralConstantVelocityState hL))
    Q hweak continuous_const hone
  have h := heq ⟨le_rfl, hL.le⟩
  rw [h0] at h
  norm_num at h

/-- The modal derivative is a closed operator in the product of the
finite-energy phase and spatial L², with no trace assertion. -/
theorem edp079_spectral_modal_velocity_derivative_graph_closed
    {L ρ : ℝ} (hL : 0 < L) :
    IsClosed (edp079SpectralModalVelocityDerivativeGraph (ρ := ρ) hL) := by
  have heq : edp079SpectralModalVelocityDerivativeGraph (ρ := ρ) hL =
      ⋂ k : ℕ, {p : SpectralPhaseSpace × edp079P9SpatialLp L |
        ⟪edp079SpectralValueBasis hL k, p.2⟫_ℝ =
          edp079SpectralVelocityDerivativeCoefficientCLM (ρ := ρ) hL k p.1} := by
    ext ⟨X, Q⟩
    simp only [mem_iInter, mem_ofPred_eq,
      edp079_spectral_modal_velocity_derivative_graph_iff]
  rw [heq]
  apply isClosed_iInter
  intro k
  exact isClosed_eq ((innerSL ℝ (edp079SpectralValueBasis hL k)).continuous.comp continuous_snd)
    ((edp079SpectralVelocityDerivativeCoefficientCLM (ρ := ρ) hL k).continuous.comp
      continuous_fst)

/-- Dissipation vanishes for every zero-velocity phase, independently of
its displacement and of any boundary conditions on that displacement. -/
theorem edp079_spectral_zero_velocity_viscous_energy
    {L ρ : ℝ} (hL : 0 < L) (X : SpectralPhaseSpace)
    (hv : edp079SpectralVelocity (ρ := ρ) hL X = 0) :
    edp079SpectralViscousDomain (ρ := ρ) hL X ∧
      edp079SpectralViscousEnergy (ρ := ρ) hL X = 0 := by
  have hc (k : ℕ) :
      edp079SpectralVelocityDerivativeCoefficient (ρ := ρ) hL X k = 0 := by
    rw [← edp079_spectral_velocity_derivative_coefficient_clm]
    simp only [edp079SpectralVelocityDerivativeCoefficientCLM, neg_one_smul]
    change -⟪_, edp079SpectralVelocity (ρ := ρ) hL X⟫_ℝ = 0
    simp [hv]
  simp [edp079SpectralViscousDomain, edp079SpectralViscousEnergy, hc]

/-- A nonzero clamped displacement with zero velocity is a finite-energy
phase with no viscous dissipation, regardless of the value of `ρ`. -/
theorem edp079_spectral_nonzero_displacement_zero_viscous_energy
    {L ρ : ℝ} (hL : 0 < L) :
    ∃ X : SpectralPhaseSpace, X ≠ 0 ∧
      edp079SpectralVelocity (ρ := ρ) hL X = 0 ∧
      edp079SpectralViscousDomain (ρ := ρ) hL X ∧
      edp079SpectralViscousEnergy (ρ := ρ) hL X = 0 := by
  let z := edp079SpectralCurvatureBasis hL 0
  let X := (edp079SpectralSynthesis hL).symm (WithLp.toLp 2 (z, 0))
  have hz : z ≠ 0 := (edp079SpectralCurvatureBasis hL).orthonormal.ne_zero 0
  have hX : X ≠ 0 := by
    intro h
    have heq : WithLp.toLp 2 (z, (0 : edp079P9SpatialLp L)) = 0 := by
      have hs := congrArg (edp079SpectralSynthesis hL) h
      simpa [X] using hs
    have hz0 := congrArg (fun p => p.fst) heq
    exact hz (by simpa using hz0)
  have hv : edp079SpectralVelocity (ρ := ρ) hL X = 0 := by
    simp [edp079SpectralVelocity, X]
  exact ⟨X, hX, hv, edp079_spectral_zero_velocity_viscous_energy hL X hv⟩

/-- Instantaneous viscous dissipation cannot control the entire phase even
on the physical velocity domain with zero endpoint traces. -/
theorem edp079_spectral_physical_viscous_energy_not_phase_coercive
    {L ρ : ℝ} (hL : 0 < L) {a : ℝ} (ha : 0 < a) :
    ∃ X : SpectralPhaseSpace, edp079SpectralPhysicalViscousDomain (ρ := ρ) hL X ∧
      0 < ‖X‖ ∧ edp079SpectralViscousEnergy (ρ := ρ) hL X < a * ‖X‖ ^ 2 := by
  obtain ⟨X, hne, hv, _, henergy⟩ :=
    edp079_spectral_nonzero_displacement_zero_viscous_energy (ρ := ρ) hL
  have hn : 0 < ‖X‖ := norm_pos_iff.mpr hne
  refine ⟨X, edp079_spectral_zero_velocity_in_physical_viscous_domain hL X hv, hn, ?_⟩
  rw [henergy]
  exact mul_pos ha (sq_pos_of_pos hn)

/-- On the physical zero-trace domain, viscous energy controls the velocity
in `L²`; this does not control the displacement component of the phase. -/
theorem edp079_spectral_physical_velocity_poincare
    {L ρ : ℝ} (hL : 0 < L) (X : SpectralPhaseSpace)
    (hX : edp079SpectralPhysicalViscousDomain (ρ := ρ) hL X) :
    ‖edp079SpectralVelocity (ρ := ρ) hL X‖ ^ 2 ≤
      L ^ 2 * edp079SpectralViscousEnergy (ρ := ρ) hL X := by
  obtain ⟨hmodal, hweak, h0, _⟩ :=
    edp079_spectral_physical_viscous_domain_in_modal_domain hL X hX
  let V := edp079SpectralVelocity (ρ := ρ) hL X
  let Q := edp079SpectralModalVelocityDerivative (ρ := ρ) hL X hmodal
  let F := edp079P9DistributionalRepresentative hL V Q hweak
  have hs := edp079P9_distributionalRepresentative_spec hL V Q hweak
  have hprimitive : (fun x => V x) =ᵐ[edp079P4SpaceMeasure L]
      fun x => ∫ y in (0 : ℝ)..x, Q y := by
    filter_upwards [hs.2.2.1, ae_restrict_mem (μ := volume) measurableSet_Icc]
      with x hx hxI
    have hsub : Set.uIcc (0 : ℝ) x ⊆ Set.uIcc (0 : ℝ) L := by
      simp only [Set.uIcc_of_le hxI.1, Set.uIcc_of_le hL.le]
      exact Set.Icc_subset_Icc le_rfl hxI.2
    have hFTC := (hs.2.1.mono hsub).integral_deriv_eq_sub
    have heq : (∫ y in (0 : ℝ)..x, Q y) =
        ∫ y in (0 : ℝ)..x, deriv F y := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hs.2.2.2] with y hy hyx
      have hmem : y ∈ Set.Icc (0 : ℝ) L := by
        have h := hsub (Set.uIoc_subset_uIcc hyx)
        simpa [Set.uIcc_of_le hL.le] using h
      exact (hy hmem).deriv.symm
    change F x = V x at hx
    rw [heq, hFTC, h0, sub_zero]
    exact hx.symm
  have hp := (edp079P6_clamped_poincare hL.le (Lp.memLp Q) hprimitive).2
  have hVnorm : ‖V‖ ^ 2 = ∫ x, V x ^ 2 ∂edp079P4SpaceMeasure L := by
    simpa using edp079_memLp_norm_sq_integral (Lp.memLp V)
  have hQnorm : ‖Q‖ ^ 2 = ∫ x, Q x ^ 2 ∂edp079P4SpaceMeasure L := by
    simpa using edp079_memLp_norm_sq_integral (Lp.memLp Q)
  rw [← hVnorm, ← hQnorm, edp079_spectral_modal_velocity_derivative_energy] at hp
  exact hp

/-- The physical trace condition removes a state present in the modal domain. -/
theorem edp079_spectral_modal_domain_strictly_larger
    {L : ℝ} (hL : 0 < L) :
    ∃ X : SpectralPhaseSpace, edp079SpectralViscousDomain (ρ := 1) hL X ∧
      ¬ edp079SpectralPhysicalViscousDomain (ρ := 1) hL X :=
  ⟨edp079SpectralConstantVelocityState hL,
    edp079_spectral_constant_velocity_in_viscous_domain hL,
    edp079_spectral_constant_velocity_not_physical_viscous hL⟩

/-- The constant-velocity counterexample is a nonzero phase with zero
modal viscous energy. It does not satisfy the homogeneous velocity trace. -/
theorem edp079_spectral_constant_velocity_nonzero_zero_viscous_energy
    {L : ℝ} (hL : 0 < L) :
    edp079SpectralConstantVelocityState hL ≠ 0 ∧
      edp079SpectralViscousEnergy (ρ := 1) hL
        (edp079SpectralConstantVelocityState hL) = 0 := by
  have hv : (∫ x, edp079SpectralVelocity (ρ := 1) hL
      (edp079SpectralConstantVelocityState hL) x ∂edp079P4SpaceMeasure L) = L := by
    calc
      _ = ∫ _ : ℝ, (1 : ℝ) ∂edp079P4SpaceMeasure L := by
        apply integral_congr_ae
        exact edp079_spectral_constant_velocity_ae hL
      _ = L := by simp [edp079P4SpaceMeasure, hL.le]
  have hzero : (∫ x, (0 : edp079P9SpatialLp L) x ∂edp079P4SpaceMeasure L) = 0 := by
    calc
      _ = ∫ _ : ℝ, (0 : ℝ) ∂edp079P4SpaceMeasure L := by
        apply integral_congr_ae
        exact Lp.coeFn_zero ℝ 2 (edp079P4SpaceMeasure L)
      _ = 0 := by simp
  constructor
  · intro hX
    have hV : edp079SpectralVelocity (ρ := 1) hL
        (edp079SpectralConstantVelocityState hL) = 0 := by
      rw [hX]
      simp [edp079SpectralVelocity]
    rw [hV, hzero] at hv
    linarith
  · simp [edp079SpectralViscousEnergy,
      edp079_spectral_constant_velocity_derivative_coefficient hL]

/-- No positive multiple of the phase norm can be controlled by modal
viscous energy on the trace-free modal domain alone. -/
theorem edp079_spectral_modal_viscous_energy_not_coercive
    {L : ℝ} (hL : 0 < L) {a : ℝ} (ha : 0 < a) :
    ∃ X : SpectralPhaseSpace, edp079SpectralViscousDomain (ρ := 1) hL X ∧
      0 < ‖X‖ ∧ edp079SpectralViscousEnergy (ρ := 1) hL X < a * ‖X‖ ^ 2 := by
  obtain ⟨hne, henergy⟩ := edp079_spectral_constant_velocity_nonzero_zero_viscous_energy hL
  have hn : 0 < ‖edp079SpectralConstantVelocityState hL‖ := norm_pos_iff.mpr hne
  refine ⟨edp079SpectralConstantVelocityState hL,
    edp079_spectral_constant_velocity_in_viscous_domain hL, hn, ?_⟩
  rw [henergy]
  exact mul_pos ha (sq_pos_of_pos hn)

#print axioms edp079_spectral_velocity_derivative_coefficient_clm
#print axioms edp079SpectralViscousSubmodule
#print axioms edp079SpectralModalVelocityDerivativeLinear
#print axioms edp079_spectral_viscous_energy_add
#print axioms edp079_spectral_modal_velocity_derivative_graph_iff
#print axioms edp079_spectral_distributional_derivative_in_modal_graph
#print axioms edp079_spectral_physical_viscous_domain_in_modal_domain
#print axioms edp079_spectral_clamped_velocity_in_physical_viscous_domain
#print axioms edp079_spectral_physical_viscous_domain_dense
#print axioms edp079_spectral_viscous_domain_dense
#print axioms edp079_spectral_zero_velocity_in_physical_viscous_domain
#print axioms edp079_spectral_constant_velocity_not_physical_viscous
#print axioms edp079_spectral_modal_velocity_derivative_graph_closed
#print axioms edp079_spectral_zero_velocity_viscous_energy
#print axioms edp079_spectral_nonzero_displacement_zero_viscous_energy
#print axioms edp079_spectral_physical_viscous_energy_not_phase_coercive
#print axioms edp079_spectral_physical_velocity_poincare
#print axioms edp079_spectral_modal_domain_strictly_larger
#print axioms edp079_spectral_constant_velocity_nonzero_zero_viscous_energy
#print axioms edp079_spectral_modal_viscous_energy_not_coercive

end EDP079

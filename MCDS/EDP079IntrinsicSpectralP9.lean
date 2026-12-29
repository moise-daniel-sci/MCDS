module

public import MCDS.EDP079SpectralClassificationP9
public import MCDS.EDP079DistributionalSobolevP9
public import MCDS.EDP079MasterSESInstanceP8
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

open Filter MeasureTheory Topology
open scoped BoundedContinuousFunction ContDiff InnerProductSpace Real lp

namespace EDP079

local instance (L : ℝ) (hL : 0 < L) :
    CompleteSpace (edp079H02CurvatureCompletion hL) :=
  edp079H02_curvatureCompletion_complete hL

/-- Energy-normalized displacement and velocity sequences. The space itself
does not depend on a spatial representative or on a choice of interval. -/
abbrev SpectralPhaseSpace :=
  WithLp 2 (ℓ²(ℕ, ℝ) × ℓ²(ℕ, ℝ))

noncomputable def edp079SpectralCurvatureBasis {L : ℝ} (hL : 0 < L) :
    HilbertBasis ℕ ℝ (edp079H02CurvatureCompletion hL) :=
  HilbertBasis.mk (edp079P9_normalizedCurvatureMode_orthonormal hL) (by
    rw [edp079P9_normalizedCurvatureMode_span,
      (edp079P9_modal_density_of_classical_regularity hL
        (edp079P9_greenEigenvectorClassicalRegularity hL)).2])

noncomputable def edp079SpectralValueBasis {L : ℝ} (hL : 0 < L) :
    HilbertBasis ℕ ℝ (edp079P9SpatialLp L) := by
  let e : ℕ → edp079P9SpatialLp L :=
    fun k => edp079H02ValueLp hL (clampedTestMode hL k)
  have ho : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro i j
    simpa [e, edp079H02ValueLp, clampedTestMode] using
      edp079H02_Lp_inner_eq_intervalIntegral hL
        (edp079H02ValueMemLp hL (clampedTestMode hL i))
        (edp079H02ValueMemLp hL (clampedTestMode hL j)) |>.trans
      (clampedPhi_orthonormal hL i j)
  have hd : (Submodule.span ℝ (Set.range e)).topologicalClosure = ⊤ :=
    (edp079P9_modal_density_of_classical_regularity hL
      (edp079P9_greenEigenvectorClassicalRegularity hL)).1
  exact HilbertBasis.mk ho (by rw [hd])

theorem edp079_spectralCurvatureBasis_apply {L : ℝ} (hL : 0 < L) (k : ℕ) :
    edp079SpectralCurvatureBasis hL k = edp079P9NormalizedCurvatureMode hL k := by
  simp [edp079SpectralCurvatureBasis, HilbertBasis.coe_mk]

theorem edp079_spectralValueBasis_apply {L : ℝ} (hL : 0 < L) (k : ℕ) :
    edp079SpectralValueBasis hL k = edp079H02ValueLp hL (clampedTestMode hL k) := by
  simp [edp079SpectralValueBasis, HilbertBasis.coe_mk]

/-- Physical phase space with the curvature and velocity scaled by the
square roots of their energy coefficients. -/
abbrev EDP079ScaledPhysicalPhase {L : ℝ} (hL : 0 < L) :=
  WithLp 2 (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L)

/-- Complete modal synthesis is an isometric linear equivalence. -/
noncomputable def edp079SpectralSynthesis {L : ℝ} (hL : 0 < L) :
    SpectralPhaseSpace ≃ₗᵢ[ℝ] EDP079ScaledPhysicalPhase hL :=
  LinearIsometryEquiv.withLpProdCongr 2
    (edp079SpectralCurvatureBasis hL).repr.symm
    (edp079SpectralValueBasis hL).repr.symm

/-- Unscaled curvature coordinate of a spectral state. -/
noncomputable def edp079SpectralCurvature {L ε : ℝ} (hL : 0 < L)
    (X : SpectralPhaseSpace) : edp079H02CurvatureCompletion hL :=
  (Real.sqrt ε)⁻¹ • (edp079SpectralSynthesis hL X).fst

/-- The spatial displacement is the compact projection of the unscaled
curvature component of the primary spectral state. -/
noncomputable def edp079SpectralDisplacement {L ε : ℝ} (hL : 0 < L)
    (X : SpectralPhaseSpace) : edp079P9SpatialLp L :=
  edp079H02CurvatureCompletionToValueLp hL (edp079SpectralCurvature (ε := ε) hL X)

/-- Velocity projection of a primary spectral state. -/
noncomputable def edp079SpectralVelocity {L ρ : ℝ} (hL : 0 < L)
    (X : SpectralPhaseSpace) : edp079P9SpatialLp L :=
  (Real.sqrt ρ)⁻¹ • (edp079SpectralSynthesis hL X).snd

/-- Unscaled displacement and velocity amplitudes of an energy-normalized
spectral state. -/
noncomputable def edp079SpectralAmplitude {L ε : ℝ}
    (X : SpectralPhaseSpace) (k : ℕ) : ℝ :=
  (Real.sqrt ε * Real.sqrt (clampedEigenvalue L k))⁻¹ * X.fst k

noncomputable def edp079SpectralVelocityAmplitude {ρ : ℝ}
    (X : SpectralPhaseSpace) (k : ℕ) : ℝ :=
  (Real.sqrt ρ)⁻¹ * X.snd k

/-- Every spectral state has the claimed weighted energy, and no
fourth-order summability assumption is needed. -/
theorem edp079_spectral_phase_has_energy {L ε ρ : ℝ} (hL : 0 < L)
    (hε : 0 < ε) (hρ : 0 < ρ) (X : SpectralPhaseSpace) :
    HasSum (fun k => ε * clampedEigenvalue L k *
      edp079SpectralAmplitude (L := L) (ε := ε) X k ^ 2 +
      ρ * edp079SpectralVelocityAmplitude (ρ := ρ) X k ^ 2) (‖X‖ ^ 2) := by
  have hsum (x : ℓ²(ℕ, ℝ)) : HasSum (fun k => x k ^ 2) (‖x‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs] using
      lp.hasSum_inner (𝕜 := ℝ) x x
  have hεsqrt : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have hρsqrt : 0 < Real.sqrt ρ := Real.sqrt_pos.2 hρ
  have hsε := Real.sq_sqrt hε.le
  have hsρ := Real.sq_sqrt hρ.le
  rw [WithLp.prod_norm_sq_eq_of_L2]
  convert (hsum X.fst).add (hsum X.snd) using 1
  funext k
  have hlambda := clampedEigenvalue_pos hL k
  have hlambdaSqrt : 0 < Real.sqrt (clampedEigenvalue L k) := Real.sqrt_pos.2 hlambda
  have hslambda := Real.sq_sqrt hlambda.le
  simp only [edp079SpectralAmplitude, edp079SpectralVelocityAmplitude]
  field_simp
  rw [← hsε, ← hsρ, ← hslambda]
  simp only [Real.sqrt_sq_eq_abs, abs_of_nonneg hεsqrt.le,
    abs_of_nonneg hρsqrt.le, abs_of_nonneg hlambdaSqrt.le]
  ring

/-- Parseval for the normalized phase, independently of any spatial field. -/
theorem edp079_spectral_phase_coordinate_energy (X : SpectralPhaseSpace) :
    HasSum (fun k => X.fst k ^ 2 + X.snd k ^ 2) (‖X‖ ^ 2) := by
  have hsum (x : ℓ²(ℕ, ℝ)) : HasSum (fun k => x k ^ 2) (‖x‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs] using
      lp.hasSum_inner (𝕜 := ℝ) x x
  rw [WithLp.prod_norm_sq_eq_of_L2]
  exact (hsum X.fst).add (hsum X.snd)

/-- Modal rotations of the normalized displacement and velocity. Arbitrary
frequencies are permitted, including an unbounded sequence. -/
noncomputable def edp079FreeSpectralPosition (freq : ℕ → ℝ)
    (X : SpectralPhaseSpace) (t : ℝ) (k : ℕ) : ℝ :=
  Real.cos (freq k * t) * X.fst k + Real.sin (freq k * t) * X.snd k

noncomputable def edp079FreeSpectralVelocity (freq : ℕ → ℝ)
    (X : SpectralPhaseSpace) (t : ℝ) (k : ℕ) : ℝ :=
  -Real.sin (freq k * t) * X.fst k + Real.cos (freq k * t) * X.snd k

theorem edp079_free_spectral_mode_energy
    (freq : ℕ → ℝ) (X : SpectralPhaseSpace) (t : ℝ) (k : ℕ) :
    edp079FreeSpectralPosition freq X t k ^ 2 +
      edp079FreeSpectralVelocity freq X t k ^ 2 =
    X.fst k ^ 2 + X.snd k ^ 2 := by
  dsimp [edp079FreeSpectralPosition, edp079FreeSpectralVelocity]
  nlinarith [Real.sin_sq_add_cos_sq (freq k * t)]

theorem edp079_free_spectral_position_mem
    (freq : ℕ → ℝ) (X : SpectralPhaseSpace) (t : ℝ) :
    Memℓp (edp079FreeSpectralPosition freq X t) (2 : ENNReal) := by
  have hsum : Summable (fun k => edp079FreeSpectralPosition freq X t k ^ 2) :=
    Summable.of_nonneg_of_le (fun k => sq_nonneg _)
      (fun k => by
        have h := edp079_free_spectral_mode_energy freq X t k
        nlinarith [sq_nonneg (edp079FreeSpectralVelocity freq X t k)])
      (edp079_spectral_phase_coordinate_energy X).summable
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs]
  convert hsum using 1
  funext k
  change |edp079FreeSpectralPosition freq X t k| ^ (2 : ℝ) =
    edp079FreeSpectralPosition freq X t k ^ 2
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]

theorem edp079_free_spectral_velocity_mem
    (freq : ℕ → ℝ) (X : SpectralPhaseSpace) (t : ℝ) :
    Memℓp (edp079FreeSpectralVelocity freq X t) (2 : ENNReal) := by
  have hsum : Summable (fun k => edp079FreeSpectralVelocity freq X t k ^ 2) :=
    Summable.of_nonneg_of_le (fun k => sq_nonneg _)
      (fun k => by
        have h := edp079_free_spectral_mode_energy freq X t k
        nlinarith [sq_nonneg (edp079FreeSpectralPosition freq X t k)])
      (edp079_spectral_phase_coordinate_energy X).summable
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs]
  convert hsum using 1
  funext k
  change |edp079FreeSpectralVelocity freq X t k| ^ (2 : ℝ) =
    edp079FreeSpectralVelocity freq X t k ^ 2
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]

/-- Primary spectral evolution of the free oscillator family on the entire
finite-energy phase space, with no fourth-order summability assumption. -/
noncomputable def edp079FreeSpectralEvolution (freq : ℕ → ℝ)
    (X : SpectralPhaseSpace) (t : ℝ) : SpectralPhaseSpace :=
  WithLp.toLp 2
    (⟨edp079FreeSpectralPosition freq X t, edp079_free_spectral_position_mem freq X t⟩,
     ⟨edp079FreeSpectralVelocity freq X t, edp079_free_spectral_velocity_mem freq X t⟩)

theorem edp079_free_spectral_evolution_energy
    (freq : ℕ → ℝ) (X : SpectralPhaseSpace) (t : ℝ) :
    ‖edp079FreeSpectralEvolution freq X t‖ = ‖X‖ := by
  have hnew := edp079_spectral_phase_coordinate_energy (edp079FreeSpectralEvolution freq X t)
  have hold := edp079_spectral_phase_coordinate_energy X
  have hsame : (fun k => (edp079FreeSpectralEvolution freq X t).fst k ^ 2 +
        (edp079FreeSpectralEvolution freq X t).snd k ^ 2) =
      fun k => X.fst k ^ 2 + X.snd k ^ 2 := by
    funext k
    exact edp079_free_spectral_mode_energy freq X t k
  rw [hsame] at hnew
  have heq : ‖edp079FreeSpectralEvolution freq X t‖ ^ 2 = ‖X‖ ^ 2 :=
    hnew.unique hold
  nlinarith [norm_nonneg (edp079FreeSpectralEvolution freq X t), norm_nonneg X]

/-- At zero time every normalized spectral coordinate is unchanged. -/
theorem edp079_free_spectral_evolution_zero
    (freq : ℕ → ℝ) (X : SpectralPhaseSpace) :
    edp079FreeSpectralEvolution freq X 0 = X := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · apply lp.ext
    funext k
    simp [edp079FreeSpectralEvolution, edp079FreeSpectralPosition]
  · apply lp.ext
    funext k
    simp [edp079FreeSpectralEvolution, edp079FreeSpectralVelocity]

/-- The coordinate rotations form a group for arbitrary frequencies. -/
theorem edp079_free_spectral_evolution_add
    (freq : ℕ → ℝ) (X : SpectralPhaseSpace) (s t : ℝ) :
    edp079FreeSpectralEvolution freq (edp079FreeSpectralEvolution freq X s) t =
      edp079FreeSpectralEvolution freq X (s + t) := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · apply lp.ext
    funext k
    change edp079FreeSpectralPosition freq (edp079FreeSpectralEvolution freq X s) t k =
      edp079FreeSpectralPosition freq X (s + t) k
    dsimp [edp079FreeSpectralEvolution, edp079FreeSpectralPosition,
      edp079FreeSpectralVelocity]
    rw [show freq k * (s + t) = freq k * s + freq k * t by ring,
      Real.cos_add, Real.sin_add]
    ring
  · apply lp.ext
    funext k
    change edp079FreeSpectralVelocity freq (edp079FreeSpectralEvolution freq X s) t k =
      edp079FreeSpectralVelocity freq X (s + t) k
    dsimp [edp079FreeSpectralEvolution, edp079FreeSpectralPosition,
      edp079FreeSpectralVelocity]
    rw [show freq k * (s + t) = freq k * s + freq k * t by ring,
      Real.cos_add, Real.sin_add]
    ring

/-- Every normalized coordinate obeys the oscillator equations, even when
the frequency sequence is unbounded. -/
theorem edp079_free_spectral_coordinate_derivatives
    (freq : ℕ → ℝ) (X : SpectralPhaseSpace) (t : ℝ) (k : ℕ) :
    HasDerivAt (fun s => (edp079FreeSpectralEvolution freq X s).fst k)
      (freq k * (edp079FreeSpectralEvolution freq X t).snd k) t ∧
    HasDerivAt (fun s => (edp079FreeSpectralEvolution freq X s).snd k)
      (-freq k * (edp079FreeSpectralEvolution freq X t).fst k) t := by
  have hlin : HasDerivAt (fun s => freq k * s) (freq k) t := by
    simpa using (hasDerivAt_id t).const_mul (freq k)
  have hc := (hlin.cos.mul_const (X.fst k)).add (hlin.sin.mul_const (X.snd k))
  have hs := (hlin.sin.neg.mul_const (X.fst k)).add (hlin.cos.mul_const (X.snd k))
  constructor
  · convert hc using 1
    · rfl
    · dsimp [edp079FreeSpectralEvolution, edp079FreeSpectralVelocity]
      ring
  · convert hs using 1
    · rfl
    · dsimp [edp079FreeSpectralEvolution, edp079FreeSpectralPosition]
      ring

/-- The free spectral group is strongly continuous on every finite-energy
state, without assuming that frequency-weighted coordinates are summable. -/
theorem edp079_free_spectral_evolution_continuous
    (freq : ℕ → ℝ) (X : SpectralPhaseSpace) :
    Continuous (edp079FreeSpectralEvolution freq X) := by
  apply continuous_iff_continuousAt.2
  intro t₀
  let d : ℝ → ℕ → ℝ := fun t k =>
    (edp079FreeSpectralPosition freq X t k - edp079FreeSpectralPosition freq X t₀ k) ^ 2 +
    (edp079FreeSpectralVelocity freq X t k - edp079FreeSpectralVelocity freq X t₀ k) ^ 2
  have hsum (t : ℝ) : HasSum (d t)
      (‖edp079FreeSpectralEvolution freq X t -
        edp079FreeSpectralEvolution freq X t₀‖ ^ 2) := by
    have h := edp079_spectral_phase_coordinate_energy
      (edp079FreeSpectralEvolution freq X t - edp079FreeSpectralEvolution freq X t₀)
    convert h using 1
    funext k
    rfl
  have hdom : Summable (fun k => 4 * (X.fst k ^ 2 + X.snd k ^ 2)) :=
    (edp079_spectral_phase_coordinate_energy X).summable.mul_left 4
  have hpoint (k : ℕ) : Tendsto (fun t => d t k) (𝓝 t₀) (𝓝 0) := by
    have hc : Continuous (fun t => d t k) := by
      dsimp [d, edp079FreeSpectralPosition, edp079FreeSpectralVelocity]
      fun_prop
    simpa [d] using hc.continuousAt.tendsto (x := t₀)
  have hbound : ∀ t k, ‖d t k‖ ≤ 4 * (X.fst k ^ 2 + X.snd k ^ 2) := by
    intro t k
    have ht := edp079_free_spectral_mode_energy freq X t k
    have h₀ := edp079_free_spectral_mode_energy freq X t₀ k
    have hn : 0 ≤ d t k := by dsimp [d]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    dsimp [d]
    nlinarith [sq_nonneg (edp079FreeSpectralPosition freq X t k +
        edp079FreeSpectralPosition freq X t₀ k),
      sq_nonneg (edp079FreeSpectralVelocity freq X t k +
        edp079FreeSpectralVelocity freq X t₀ k)]
  have hseries := tendsto_tsum_of_dominated_convergence hdom hpoint
    (Filter.Eventually.of_forall hbound)
  have hsq : Tendsto (fun t => ‖edp079FreeSpectralEvolution freq X t -
        edp079FreeSpectralEvolution freq X t₀‖ ^ 2) (𝓝 t₀) (𝓝 0) := by
    have hseries' : Tendsto (fun t => ∑' k, d t k) (𝓝 t₀) (𝓝 0) := by
      simpa using hseries
    apply hseries'.congr'
    exact Filter.Eventually.of_forall fun t => (hsum t).tsum_eq
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hroot := Real.continuous_sqrt.tendsto 0 |>.comp hsq
  change Tendsto (fun t => Real.sqrt (‖edp079FreeSpectralEvolution freq X t -
    edp079FreeSpectralEvolution freq X t₀‖ ^ 2)) (𝓝 t₀) (𝓝 (Real.sqrt 0)) at hroot
  simpa only [Real.sqrt_zero, Real.sqrt_sq_eq_abs, abs_norm] using hroot

/-- Strong-generator domain: both frequency-weighted phase coordinates
are square-summable. Its exact identification with strong differentiability
of the free group is proved below. -/
def edp079FreeSpectralGeneratorDomain (freq : ℕ → ℝ) :
    Submodule ℝ SpectralPhaseSpace where
  carrier := {X |
    Memℓp (fun k => freq k * X.fst k) 2 ∧
      Memℓp (fun k => freq k * X.snd k) 2}
  zero_mem' := by
    change Memℓp (fun k : ℕ => freq k * (0 : ℝ)) 2 ∧
      Memℓp (fun k : ℕ => freq k * (0 : ℝ)) 2
    have hz : (fun k : ℕ => freq k * (0 : ℝ)) = (0 : ℕ → ℝ) := by
      ext k
      simp
    rw [hz]
    exact ⟨zero_memℓp, zero_memℓp⟩
  add_mem' := by
    intro X Y hX hY
    change Memℓp (fun k => freq k * (X.fst k + Y.fst k)) 2 ∧
      Memℓp (fun k => freq k * (X.snd k + Y.snd k)) 2
    constructor
    · convert hX.1.add hY.1 using 1
      ext k
      simp [mul_add]
    · convert hX.2.add hY.2 using 1
      ext k
      simp [mul_add]
  smul_mem' := by
    intro a X hX
    change Memℓp (fun k => freq k * (a * X.fst k)) 2 ∧
      Memℓp (fun k => freq k * (a * X.snd k)) 2
    constructor
    · convert hX.1.const_mul a using 1
      ext k
      simp [mul_left_comm]
    · convert hX.2.const_mul a using 1
      ext k
      simp [mul_left_comm]

/-- Every finite modal pair belongs to the candidate domain. -/
theorem edp079_free_spectral_generator_single_mem
    (freq : ℕ → ℝ) (i : ℕ) (a b : ℝ) :
    WithLp.toLp 2 (lp.single 2 i a, lp.single 2 i b) ∈
      edp079FreeSpectralGeneratorDomain freq := by
  have hw (c : ℝ) : (fun k => freq k * (lp.single 2 i c : ℓ²(ℕ, ℝ)) k) =
      (lp.single 2 i (freq i * c) : ℓ²(ℕ, ℝ)) := by
    funext k
    by_cases h : k = i
    · subst k
      simp
    · simp [lp.single_apply, h]
  change Memℓp (fun k => freq k * (lp.single 2 i a : ℓ²(ℕ, ℝ)) k) 2 ∧
    Memℓp (fun k => freq k * (lp.single 2 i b : ℓ²(ℕ, ℝ)) k) 2
  rw [hw a, hw b]
  exact ⟨lp.memℓp _, lp.memℓp _⟩

/-- The weighted domain is dense for every real frequency sequence,
including unbounded ones. -/
theorem edp079_free_spectral_generator_domain_dense (freq : ℕ → ℝ) :
    (edp079FreeSpectralGeneratorDomain freq).topologicalClosure = ⊤ := by
  apply top_unique
  intro X _
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ (ℓ²(ℕ, ℝ)) (ℓ²(ℕ, ℝ))).symm
  have hs : HasSum (fun i => WithLp.toLp 2
      (lp.single 2 i (X.fst i), lp.single 2 i (X.snd i))) X := by
    have h := ((lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) X.fst).prodMk
      (lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) X.snd)).mapL
      e.toContinuousLinearMap
    have he : WithLp.toLp 2 (X.fst, X.snd) = X := by
      change WithLp.toLp 2 (WithLp.ofLp X) = X
      exact WithLp.toLp_ofLp 2 X
    simpa [e, he] using h
  rw [← hs.tsum_eq]
  exact tsum_mem (edp079FreeSpectralGeneratorDomain freq).isClosed_topologicalClosure
    (fun i => (edp079FreeSpectralGeneratorDomain freq).le_topologicalClosure
      (edp079_free_spectral_generator_single_mem freq i (X.fst i) (X.snd i)))

/-- Modal rotation field on the weighted strong-generator domain. -/
noncomputable def edp079FreeSpectralGenerator
    (freq : ℕ → ℝ) (X : edp079FreeSpectralGeneratorDomain freq) :
    SpectralPhaseSpace :=
  WithLp.toLp 2
    (⟨fun k => freq k * X.val.snd k, X.property.2⟩,
     ⟨fun k => -(freq k * X.val.fst k), X.property.1.neg⟩)

theorem edp079_free_spectral_generator_components
    (freq : ℕ → ℝ) (X : edp079FreeSpectralGeneratorDomain freq) (k : ℕ) :
    (edp079FreeSpectralGenerator freq X).fst k = freq k * X.val.snd k ∧
      (edp079FreeSpectralGenerator freq X).snd k = -(freq k * X.val.fst k) := by
  exact ⟨rfl, rfl⟩

theorem edp079_free_spectral_generator_sub
    (freq : ℕ → ℝ) (X Y : edp079FreeSpectralGeneratorDomain freq) :
    edp079FreeSpectralGenerator freq (X - Y) =
      edp079FreeSpectralGenerator freq X - edp079FreeSpectralGenerator freq Y := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · apply lp.ext
    funext k
    change freq k * (X.val.snd k - Y.val.snd k) =
      freq k * X.val.snd k - freq k * Y.val.snd k
    ring
  · apply lp.ext
    funext k
    change -(freq k * (X.val.fst k - Y.val.fst k)) =
      -(freq k * X.val.fst k) - -(freq k * Y.val.fst k)
    ring

/-- The free generator performs no quadratic-energy work. -/
theorem edp079_free_spectral_generator_energy_zero
    (freq : ℕ → ℝ) (X : edp079FreeSpectralGeneratorDomain freq) :
    ⟪X.val, edp079FreeSpectralGenerator freq X⟫_ℝ = 0 := by
  rw [WithLp.prod_inner_apply]
  have h1 := lp.hasSum_inner (𝕜 := ℝ) X.val.fst
    (edp079FreeSpectralGenerator freq X).fst
  have h2 := lp.hasSum_inner (𝕜 := ℝ) X.val.snd
    (edp079FreeSpectralGenerator freq X).snd
  have hzero : (fun k : ℕ =>
      ⟪X.val.fst k, (edp079FreeSpectralGenerator freq X).fst k⟫_ℝ +
      ⟪X.val.snd k, (edp079FreeSpectralGenerator freq X).snd k⟫_ℝ) = 0 := by
    funext k
    simp only [Real.inner_apply, edp079_free_spectral_generator_components,
      Pi.zero_apply]
    change X.val.fst k * (freq k * X.val.snd k) +
      X.val.snd k * (-(freq k * X.val.fst k)) = 0
    ring
  have hs := h1.add h2
  rw [hzero] at hs
  exact hs.unique (hasSum_zero)

/-- The candidate rotation field commutes coordinatewise with the free
flow, even for an unbounded frequency sequence. -/
theorem edp079_free_spectral_generator_evolution_coordinates
    (freq : ℕ → ℝ) (X : edp079FreeSpectralGeneratorDomain freq) (t : ℝ) (k : ℕ) :
    (edp079FreeSpectralEvolution freq (edp079FreeSpectralGenerator freq X) t).fst k =
      freq k * (edp079FreeSpectralEvolution freq X.val t).snd k ∧
    (edp079FreeSpectralEvolution freq (edp079FreeSpectralGenerator freq X) t).snd k =
      -freq k * (edp079FreeSpectralEvolution freq X.val t).fst k := by
  constructor <;>
    dsimp [edp079FreeSpectralEvolution, edp079FreeSpectralPosition,
      edp079FreeSpectralVelocity, edp079FreeSpectralGenerator] <;> ring

/-- Integral identity for the free group on the weighted domain. -/
theorem edp079_free_spectral_generator_integral
    (freq : ℕ → ℝ) (X : edp079FreeSpectralGeneratorDomain freq) (t : ℝ) :
    edp079FreeSpectralEvolution freq X.val t =
      X.val + ∫ s in (0 : ℝ)..t,
        edp079FreeSpectralEvolution freq (edp079FreeSpectralGenerator freq X) s := by
  let F : ℝ → SpectralPhaseSpace :=
    edp079FreeSpectralEvolution freq (edp079FreeSpectralGenerator freq X)
  have hf : Continuous F := edp079_free_spectral_evolution_continuous freq _
  have hi : IntervalIntegrable F volume 0 t := hf.intervalIntegrable _ _
  apply WithLp.ofLp_injective
  apply Prod.ext
  · apply lp.ext
    funext k
    let ev : SpectralPhaseSpace →L[ℝ] ℝ :=
      (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 k).comp
        (WithLp.fstL (p := 2) (𝕜 := ℝ) (α := ℓ²(ℕ, ℝ)) (β := ℓ²(ℕ, ℝ)))
    have hc (s : ℝ) : ev (F s) =
        freq k * (edp079FreeSpectralEvolution freq X.val s).snd k :=
      (edp079_free_spectral_generator_evolution_coordinates freq X s k).1
    have hi' : IntervalIntegrable
        (fun s => freq k * (edp079FreeSpectralEvolution freq X.val s).snd k)
        volume 0 t := by
      have hev : IntervalIntegrable (ev ∘ F) volume 0 t :=
        (ev.continuous.comp hf).intervalIntegrable 0 t
      convert hev using 1
      funext s
      exact (hc s).symm
    have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => (edp079_free_spectral_coordinate_derivatives freq X.val s k).1)
      hi'
    have hmap := ev.intervalIntegral_comp_comm hi
    simp_rw [hc] at hmap
    rw [hd, edp079_free_spectral_evolution_zero] at hmap
    change (edp079FreeSpectralEvolution freq X.val t).fst k =
      X.val.fst k + ev (∫ s in (0 : ℝ)..t, F s)
    linarith
  · apply lp.ext
    funext k
    let ev : SpectralPhaseSpace →L[ℝ] ℝ :=
      (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 k).comp
        (WithLp.sndL (p := 2) (𝕜 := ℝ) (α := ℓ²(ℕ, ℝ)) (β := ℓ²(ℕ, ℝ)))
    have hc (s : ℝ) : ev (F s) =
        -freq k * (edp079FreeSpectralEvolution freq X.val s).fst k :=
      (edp079_free_spectral_generator_evolution_coordinates freq X s k).2
    have hi' : IntervalIntegrable
        (fun s => -freq k * (edp079FreeSpectralEvolution freq X.val s).fst k)
        volume 0 t := by
      have hev : IntervalIntegrable (ev ∘ F) volume 0 t :=
        (ev.continuous.comp hf).intervalIntegrable 0 t
      convert hev using 1
      funext s
      exact (hc s).symm
    have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => (edp079_free_spectral_coordinate_derivatives freq X.val s k).2)
      hi'
    have hmap := ev.intervalIntegral_comp_comm hi
    simp_rw [hc] at hmap
    rw [hd, edp079_free_spectral_evolution_zero] at hmap
    change (edp079FreeSpectralEvolution freq X.val t).snd k =
      X.val.snd k + ev (∫ s in (0 : ℝ)..t, F s)
    linarith

/-- The free modal group is strongly differentiable at every time on the
weighted domain, with derivative given by the evolved rotation field. -/
theorem edp079_free_spectral_evolution_hasDerivAt
    (freq : ℕ → ℝ) (X : edp079FreeSpectralGeneratorDomain freq) (t : ℝ) :
    HasDerivAt (edp079FreeSpectralEvolution freq X.val)
      (edp079FreeSpectralEvolution freq (edp079FreeSpectralGenerator freq X) t) t := by
  let F : ℝ → SpectralPhaseSpace :=
    edp079FreeSpectralEvolution freq (edp079FreeSpectralGenerator freq X)
  have hf : Continuous F := edp079_free_spectral_evolution_continuous freq _
  have hd := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hd' := (hasDerivAt_const t X.val).add hd
  convert hd' using 1
  · funext s
    exact edp079_free_spectral_generator_integral freq X s
  · simp [F]

/-- Conversely, a strong derivative at zero forces both weighted modal
sequences to lie in `ℓ²`. -/
theorem edp079_free_spectral_generator_domain_of_hasDerivAt
    (freq : ℕ → ℝ) (X V : SpectralPhaseSpace)
    (h : HasDerivAt (edp079FreeSpectralEvolution freq X) V 0) :
    X ∈ edp079FreeSpectralGeneratorDomain freq := by
  have hfst (k : ℕ) : V.fst k = freq k * X.snd k := by
    let ev : SpectralPhaseSpace →L[ℝ] ℝ :=
      (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 k).comp
        (WithLp.fstL (p := 2) (𝕜 := ℝ) (α := ℓ²(ℕ, ℝ)) (β := ℓ²(ℕ, ℝ)))
    have hd := ev.hasFDerivAt.comp_hasDerivAt 0 h
    have hm := (edp079_free_spectral_coordinate_derivatives freq X 0 k).1
    rw [edp079_free_spectral_evolution_zero] at hm
    exact hd.unique hm
  have hsnd (k : ℕ) : V.snd k = -(freq k * X.fst k) := by
    let ev : SpectralPhaseSpace →L[ℝ] ℝ :=
      (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 k).comp
        (WithLp.sndL (p := 2) (𝕜 := ℝ) (α := ℓ²(ℕ, ℝ)) (β := ℓ²(ℕ, ℝ)))
    have hd := ev.hasFDerivAt.comp_hasDerivAt 0 h
    have hm := (edp079_free_spectral_coordinate_derivatives freq X 0 k).2
    rw [edp079_free_spectral_evolution_zero] at hm
    change ev V = -(freq k * X.fst k)
    simpa only [neg_mul] using hd.unique hm
  change Memℓp (fun k => freq k * X.fst k) 2 ∧
    Memℓp (fun k => freq k * X.snd k) 2
  constructor
  · have heq : (fun k => freq k * X.fst k) = (fun k => -V.snd k) := by
      funext k
      rw [hsnd]
      simp
    rw [heq]
    exact (lp.memℓp V.snd).neg
  · have heq : (fun k => freq k * X.snd k) = V.fst := by
      funext k
      exact (hfst k).symm
    rw [heq]
    exact lp.memℓp V.fst

/-- Exact domain of the strong infinitesimal generator of the free group. -/
theorem edp079_free_spectral_generator_domain_iff
    (freq : ℕ → ℝ) (X : SpectralPhaseSpace) :
    X ∈ edp079FreeSpectralGeneratorDomain freq ↔
      ∃ V, HasDerivAt (edp079FreeSpectralEvolution freq X) V 0 := by
  constructor
  · intro hX
    refine ⟨edp079FreeSpectralGenerator freq ⟨X, hX⟩, ?_⟩
    simpa only [edp079_free_spectral_evolution_zero] using
      edp079_free_spectral_evolution_hasDerivAt freq ⟨X, hX⟩ 0
  · rintro ⟨V, hV⟩
    exact edp079_free_spectral_generator_domain_of_hasDerivAt freq X V hV

/-- The free group preserves the strong-generator domain. -/
theorem edp079_free_spectral_generator_domain_invariant
    (freq : ℕ → ℝ) (X : edp079FreeSpectralGeneratorDomain freq) (t : ℝ) :
    edp079FreeSpectralEvolution freq X.val t ∈ edp079FreeSpectralGeneratorDomain freq := by
  have hbase : HasDerivAt (edp079FreeSpectralEvolution freq X.val)
      (edp079FreeSpectralEvolution freq (edp079FreeSpectralGenerator freq X) t)
      (t + 0) := by
    simpa using edp079_free_spectral_evolution_hasDerivAt freq X t
  have hshift : HasDerivAt (fun s : ℝ => t + s) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add t
  have hd := hbase.scomp 0 hshift
  have hd' : HasDerivAt
      (edp079FreeSpectralEvolution freq (edp079FreeSpectralEvolution freq X.val t))
      (edp079FreeSpectralEvolution freq (edp079FreeSpectralGenerator freq X) t) 0 := by
    convert hd using 1
    · funext s
      exact edp079_free_spectral_evolution_add freq X.val t s
    · simp
  exact edp079_free_spectral_generator_domain_of_hasDerivAt freq _ _ hd'

/-- On its invariant domain, the strong generator commutes with the free
group. -/
theorem edp079_free_spectral_generator_evolution_commute
    (freq : ℕ → ℝ) (X : edp079FreeSpectralGeneratorDomain freq) (t : ℝ) :
    edp079FreeSpectralGenerator freq
      ⟨edp079FreeSpectralEvolution freq X.val t,
        edp079_free_spectral_generator_domain_invariant freq X t⟩ =
    edp079FreeSpectralEvolution freq (edp079FreeSpectralGenerator freq X) t := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · apply lp.ext
    funext k
    exact (edp079_free_spectral_generator_evolution_coordinates freq X t k).1.symm
  · apply lp.ext
    funext k
    change -(freq k * (edp079FreeSpectralEvolution freq X.val t).fst k) =
      (edp079FreeSpectralEvolution freq (edp079FreeSpectralGenerator freq X) t).snd k
    simpa only [neg_mul] using
      (edp079_free_spectral_generator_evolution_coordinates freq X t k).2.symm

/-- Frequencies of the undamped, uncoupled biharmonic oscillator. -/
noncomputable def edp079FreeBiharmonicFrequency (L ε ρ : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt ε * Real.sqrt (clampedEigenvalue L k) / Real.sqrt ρ

/-- In physical coordinates the free rotations satisfy the biharmonic modal
equations at every time, independently of any strong spatial regularity. -/
theorem edp079_free_biharmonic_modal_derivatives {L ε ρ : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hρ : 0 < ρ)
    (X : SpectralPhaseSpace) (t : ℝ) (k : ℕ) :
    HasDerivAt (fun s => edp079SpectralAmplitude (L := L) (ε := ε)
      (edp079FreeSpectralEvolution (edp079FreeBiharmonicFrequency L ε ρ) X s) k)
      (edp079SpectralVelocityAmplitude (ρ := ρ)
        (edp079FreeSpectralEvolution (edp079FreeBiharmonicFrequency L ε ρ) X t) k) t ∧
    HasDerivAt (fun s => edp079SpectralVelocityAmplitude (ρ := ρ)
      (edp079FreeSpectralEvolution (edp079FreeBiharmonicFrequency L ε ρ) X s) k)
      (-(ε * clampedEigenvalue L k / ρ) *
        edp079SpectralAmplitude (L := L) (ε := ε)
          (edp079FreeSpectralEvolution (edp079FreeBiharmonicFrequency L ε ρ) X t) k) t := by
  have he : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.2 hε).ne'
  have hr : Real.sqrt ρ ≠ 0 := (Real.sqrt_pos.2 hρ).ne'
  have hl : Real.sqrt (clampedEigenvalue L k) ≠ 0 :=
    (Real.sqrt_pos.2 (clampedEigenvalue_pos hL k)).ne'
  have h := edp079_free_spectral_coordinate_derivatives
    (edp079FreeBiharmonicFrequency L ε ρ) X t k
  constructor
  · convert h.1.const_mul (Real.sqrt ε * Real.sqrt (clampedEigenvalue L k))⁻¹ using 1
    · rfl
    · dsimp [edp079FreeBiharmonicFrequency, edp079SpectralVelocityAmplitude]
      field_simp
  · convert h.2.const_mul (Real.sqrt ρ)⁻¹ using 1
    · rfl
    · dsimp [edp079FreeBiharmonicFrequency, edp079SpectralAmplitude]
      field_simp
      simp only [Real.sq_sqrt hε.le, Real.sq_sqrt hρ.le,
        Real.sq_sqrt (clampedEigenvalue_pos hL k).le]
      ring

/-- Analysis and synthesis are mutually inverse without assuming any
pointwise regularity of the spatial field. -/
theorem edp079_spectral_analysis_synthesis {L : ℝ} (hL : 0 < L) :
    Function.Bijective (edp079SpectralSynthesis hL) :=
  (edp079SpectralSynthesis hL).bijective

/-- The synthesis preserves the energy norm of the normalized phase. -/
theorem edp079_spectral_synthesis_isometric {L : ℝ} (hL : 0 < L)
    (X : SpectralPhaseSpace) :
    ‖edp079SpectralSynthesis hL X‖ = ‖X‖ :=
  (edp079SpectralSynthesis hL).norm_map X

/-- The spatial energy-phase projection of the free flow is strongly
continuous, including for unbounded frequencies. -/
theorem edp079_free_spectral_synthesis_continuous {L : ℝ} (hL : 0 < L)
    (freq : ℕ → ℝ) (X : SpectralPhaseSpace) :
    Continuous (fun t => edp079SpectralSynthesis hL (edp079FreeSpectralEvolution freq X t)) :=
  (edp079SpectralSynthesis hL).continuous.comp
    (edp079_free_spectral_evolution_continuous freq X)

/-- Synthesis is an isometry for the physical weighted energy norm. -/
theorem edp079_spectral_synthesis_physical_energy {L ε ρ : ℝ} (hL : 0 < L)
    (hε : 0 < ε) (hρ : 0 < ρ) (X : SpectralPhaseSpace) :
    ‖X‖ ^ 2 = ε * ‖edp079SpectralCurvature (ε := ε) hL X‖ ^ 2 +
      ρ * ‖edp079SpectralVelocity (ρ := ρ) hL X‖ ^ 2 := by
  have he : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have hr : 0 < Real.sqrt ρ := Real.sqrt_pos.2 hρ
  have hcurv : ‖(edp079SpectralSynthesis hL X).fst‖ =
      Real.sqrt ε * ‖edp079SpectralCurvature (ε := ε) hL X‖ := by
    rw [edp079SpectralCurvature, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr he.le)]
    field_simp
  have hvel : ‖(edp079SpectralSynthesis hL X).snd‖ =
      Real.sqrt ρ * ‖edp079SpectralVelocity (ρ := ρ) hL X‖ := by
    rw [edp079SpectralVelocity, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le)]
    field_simp
  have h := (edp079SpectralSynthesis hL).norm_map X
  have hn := WithLp.prod_norm_sq_eq_of_L2 (edp079SpectralSynthesis hL X)
  rw [h, hcurv, hvel, mul_pow, mul_pow, Real.sq_sqrt hε.le, Real.sq_sqrt hρ.le] at hn
  exact hn

/-- The two synthesis components are limits of their normalized modal sums. -/
theorem edp079_spectral_synthesis_hasSum {L : ℝ} (hL : 0 < L)
    (X : SpectralPhaseSpace) :
    HasSum (fun k => X.fst k • edp079P9NormalizedCurvatureMode hL k)
      ((edp079SpectralCurvatureBasis hL).repr.symm X.fst) ∧
    HasSum (fun k => X.snd k •
      edp079H02ValueLp hL (clampedTestMode hL k))
      ((edp079SpectralValueBasis hL).repr.symm X.snd) := by
  constructor
  · simpa only [edp079_spectralCurvatureBasis_apply] using
      (edp079SpectralCurvatureBasis hL).hasSum_repr_symm X.fst
  · simpa only [edp079_spectralValueBasis_apply] using
      (edp079SpectralValueBasis hL).hasSum_repr_symm X.snd

/-- Every pair of finite-energy physical modal sequences determines a
normalized spectral state with exactly those amplitudes. -/
theorem edp079_spectral_phase_of_modal_sequences {L ε ρ : ℝ} (hL : 0 < L)
    (hε : 0 < ε) (hρ : 0 < ρ) (a b : ℕ → ℝ)
    (ha : Summable (fun k => clampedEigenvalue L k * a k ^ 2))
    (hb : Summable (fun k => b k ^ 2)) :
    ∃ X : SpectralPhaseSpace, ∀ k,
      edp079SpectralAmplitude (L := L) (ε := ε) X k = a k ∧
      edp079SpectralVelocityAmplitude (ρ := ρ) X k = b k := by
  have hx : Memℓp (fun k => Real.sqrt ε * Real.sqrt (clampedEigenvalue L k) * a k)
      (2 : ENNReal) := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs]
    convert ha.mul_left ε using 1
    funext k
    change |Real.sqrt ε * Real.sqrt (clampedEigenvalue L k) * a k| ^ (2 : ℝ) =
      ε * (clampedEigenvalue L k * a k ^ 2)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs,
      mul_pow, mul_pow, Real.sq_sqrt hε.le,
      Real.sq_sqrt (clampedEigenvalue_pos hL k).le]
    ring
  have hy : Memℓp (fun k => Real.sqrt ρ * b k) (2 : ENNReal) := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs]
    convert hb.mul_left ρ using 1
    funext k
    change |Real.sqrt ρ * b k| ^ (2 : ℝ) = ρ * b k ^ 2
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs,
      mul_pow, Real.sq_sqrt hρ.le]
  let x : ℓ²(ℕ, ℝ) := ⟨_, hx⟩
  let y : ℓ²(ℕ, ℝ) := ⟨_, hy⟩
  refine ⟨WithLp.toLp 2 (x, y), ?_⟩
  intro k
  have he : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.2 hε).ne'
  have hr : Real.sqrt ρ ≠ 0 := (Real.sqrt_pos.2 hρ).ne'
  have hl : Real.sqrt (clampedEigenvalue L k) ≠ 0 :=
    (Real.sqrt_pos.2 (clampedEigenvalue_pos hL k)).ne'
  constructor
  · change (Real.sqrt ε * Real.sqrt (clampedEigenvalue L k))⁻¹ *
      (Real.sqrt ε * Real.sqrt (clampedEigenvalue L k) * a k) = a k
    field_simp
  · change (Real.sqrt ρ)⁻¹ * (Real.sqrt ρ * b k) = b k
    field_simp

/-- Coordinate regularity and kinematics of a primary spectral trajectory.
This alone does not assert a closed equation for the acceleration. -/
structure EDP079IntrinsicSpectralKinematics (L ε ρ T : ℝ)
    (X : ℝ → SpectralPhaseSpace) : Prop where
  displacement_ac : ∀ k, AbsolutelyContinuousOnInterval
    (fun t => edp079SpectralAmplitude (L := L) (ε := ε) (X t) k) 0 T
  velocity_ac : ∀ k, AbsolutelyContinuousOnInterval
    (fun t => edp079SpectralVelocityAmplitude (ρ := ρ) (X t) k) 0 T
  kinematics : ∀ k t, t ∈ Set.Ioo (0 : ℝ) T →
    HasDerivAt (fun s => edp079SpectralAmplitude (L := L) (ε := ε) (X s) k)
      (edp079SpectralVelocityAmplitude (ρ := ρ) (X t) k) t

/-- The free biharmonic flow satisfies the intrinsic kinematic interface on
every finite time interval. -/
theorem edp079_free_biharmonic_kinematics {L ε ρ T : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hρ : 0 < ρ) (X : SpectralPhaseSpace) :
    EDP079IntrinsicSpectralKinematics L ε ρ T
      (edp079FreeSpectralEvolution (edp079FreeBiharmonicFrequency L ε ρ) X) := by
  constructor
  · intro k
    apply ContDiffOn.absolutelyContinuousOnInterval
    dsimp [edp079SpectralAmplitude, edp079FreeSpectralEvolution,
      edp079FreeSpectralPosition]
    fun_prop
  · intro k
    apply ContDiffOn.absolutelyContinuousOnInterval
    dsimp [edp079SpectralVelocityAmplitude, edp079FreeSpectralEvolution,
      edp079FreeSpectralVelocity]
    fun_prop
  · intro k t _
    exact (edp079_free_biharmonic_modal_derivatives hL hε hρ X t k).1

/-- Finite-energy modal representatives with the kinematic identity assemble
into an intrinsic trajectory on the time interval. No regularity is claimed
outside that interval. -/
theorem edp079_intrinsic_trajectory_of_modal_representatives
    {L ε ρ T : ℝ} (hL : 0 < L) (hε : 0 < ε) (hρ : 0 < ρ) (hT : 0 < T)
    (A B : ℕ → ℝ → ℝ)
    (hA : ∀ k, AbsolutelyContinuousOnInterval (A k) 0 T)
    (hB : ∀ k, AbsolutelyContinuousOnInterval (B k) 0 T)
    (hkin : ∀ k t, t ∈ Set.Ioo (0 : ℝ) T → HasDerivAt (A k) (B k t) t)
    (henergy : ∀ t ∈ Set.Icc (0 : ℝ) T,
      Summable (fun k => clampedEigenvalue L k * A k t ^ 2) ∧
      Summable (fun k => B k t ^ 2)) :
    ∃ X : ℝ → SpectralPhaseSpace,
      EDP079IntrinsicSpectralKinematics L ε ρ T X ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ k,
        edp079SpectralAmplitude (L := L) (ε := ε) (X t) k = A k t ∧
        edp079SpectralVelocityAmplitude (ρ := ρ) (X t) k = B k t := by
  have hex (t : ℝ) : ∃ X : SpectralPhaseSpace,
      t ∈ Set.Icc (0 : ℝ) T → ∀ k,
        edp079SpectralAmplitude (L := L) (ε := ε) X k = A k t ∧
        edp079SpectralVelocityAmplitude (ρ := ρ) X k = B k t := by
    by_cases ht : t ∈ Set.Icc (0 : ℝ) T
    · exact edp079_spectral_phase_of_modal_sequences hL hε hρ
        (fun k => A k t) (fun k => B k t) (henergy t ht).1 (henergy t ht).2
        |>.imp fun _ h _ => h
    · exact ⟨0, fun h => (ht h).elim⟩
  choose X hX using hex
  refine ⟨X, ?_, hX⟩
  constructor
  · intro k
    apply (hA k).congr
    intro t ht
    exact ((hX t) (by simpa only [Set.uIcc_of_le hT.le] using ht) k).1.symm
  · intro k
    apply (hB k).congr
    intro t ht
    exact ((hX t) (by simpa only [Set.uIcc_of_le hT.le] using ht) k).2.symm
  · intro k t ht
    have heq : A k =ᶠ[𝓝 t]
        (fun s => edp079SpectralAmplitude (L := L) (ε := ε) (X s) k) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact ((hX s) ⟨hs.1.le, hs.2.le⟩ k).1.symm
    have hvel := ((hX t) ⟨ht.1.le, ht.2.le⟩ k).2
    rw [hvel]
    exact (hkin k t ht).congr_of_eventuallyEq heq.symm

/-- A P7 realization with P2 bounds induces a primary spectral trajectory;
its amplitudes agree simultaneously almost everywhere with the spatial
modal coefficients. -/
theorem edp079P7_intrinsic_trajectory_of_P2
    {T L ρ ν γ ε κ c B K E₀ : ℝ} (hL : 0 < L)
    {a : ∀ n, EDP079GalerkinTrajectory n}
    {P Vprime : ℝ → ℝ} {u₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (hT : 0 < T) (hε : 0 < ε) (hρ : 0 < ρ)
    (M : EDP079P4ModalLimit (edp079ConcreteBiharmonicSpectralFamily hL)
      a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (H : EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
      T ρ ν γ ε κ c Vprime P u₀ u₁ E₀ u p w v q)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField
        (edp079ConcreteBiharmonicSpectralFamily hL) a n (t,x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P4VelocityField
        (edp079ConcreteBiharmonicSpectralFamily hL) a n (t,x) ^ 2) ≤ K) :
    ∃ X : ℝ → SpectralPhaseSpace,
      EDP079IntrinsicSpectralKinematics L ε ρ T X ∧
      ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ k,
        edp079SpectralAmplitude (L := L) (ε := ε) (X t) k =
          edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) u k t ∧
        edp079SpectralVelocityAmplitude (ρ := ρ) (X t) k =
          edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) v k t := by
  obtain ⟨A, V, hreg, hae, hkin, henergy⟩ :=
    edp079P7_modal_representatives_bounded_of_P2 hT M H hB hK
  have hsum t (ht : t ∈ Set.Icc (0 : ℝ) T) :
      Summable (fun k => clampedEigenvalue L k * A k t ^ 2) ∧
      Summable (fun k => V k t ^ 2) :=
    ⟨(henergy t ht).2.2.1, (henergy t ht).1⟩
  obtain ⟨X, hX, hcoords⟩ := edp079_intrinsic_trajectory_of_modal_representatives
    hL hε hρ hT A V (fun k => (hreg k).1) (fun k => (hreg k).2.1) hkin hsum
  refine ⟨X, hX, ?_⟩
  filter_upwards [hae, ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht htI
  intro k
  exact ⟨((hcoords t htI k).1).trans (ht k).1.symm,
    ((hcoords t htI k).2).trans (ht k).2.symm⟩

/-- The P7 modal acceleration transfers to the spectral trajectory almost
everywhere. The exchange term still refers to the weak spatial fields. -/
theorem edp079P7_intrinsic_modal_rate
    {T L ρ ν γ ε κ c E₀ : ℝ} (hL : 0 < L)
    {P Vprime : ℝ → ℝ} {u₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (hT : 0 < T)
    (H : EDP079P7SpectralRealization (edp079ConcreteBiharmonicSpectralFamily hL)
      T ρ ν γ ε κ c Vprime P u₀ u₁ E₀ u p w v q)
    {X : ℝ → SpectralPhaseSpace} (hX : EDP079IntrinsicSpectralKinematics L ε ρ T X)
    (hcoeff : ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ k,
      edp079SpectralAmplitude (L := L) (ε := ε) (X t) k =
        edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) u k t ∧
      edp079SpectralVelocityAmplitude (ρ := ρ) (X t) k =
        edp079P7Coeff (edp079ConcreteBiharmonicSpectralFamily hL) v k t) :
    ∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ k,
      HasDerivAt (fun s => edp079SpectralVelocityAmplitude (ρ := ρ) (X s) k)
        (-(ρ⁻¹ * (γ * edp079SpectralVelocityAmplitude (ρ := ρ) (X t) k +
          ε * (clampedEigenvalue L k *
            edp079SpectralAmplitude (L := L) (ε := ε) (X t) k) +
          edp079P7ModalExchange (edp079ConcreteBiharmonicSpectralFamily hL)
            ν κ c Vprime u p w q k t))) t := by
  choose V hV _ hVe hVr using H.rate
  have hpoint (k : ℕ) : Set.EqOn
      (fun t => edp079SpectralVelocityAmplitude (ρ := ρ) (X t) k) (V k)
      (Set.Icc (0 : ℝ) T) := by
    apply Measure.eqOn_Icc_of_ae_eq (μ := volume) (ne_of_lt hT)
    · filter_upwards [hcoeff, hVe k] with t ht hv
      exact (ht k).2.trans hv
    · simpa only [Set.uIcc_of_le hT.le] using (hX.velocity_ac k).continuousOn
    · simpa only [Set.uIcc_of_le hT.le] using (hV k).continuousOn
  have hinside : ∀ᵐ t ∂edp079P4SpaceMeasure T, t ∈ Set.Ioo (0 : ℝ) T := by
    apply (ae_restrict_iff' measurableSet_Icc).2
    filter_upwards [volume.ae_ne (0 : ℝ), volume.ae_ne T] with t ht0 htT ht
    exact ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 htT⟩
  filter_upwards [hinside, hcoeff, ae_all_iff.2 hVr] with t ht hc hr
  intro k
  have heq : (fun s => edp079SpectralVelocityAmplitude (ρ := ρ) (X s) k) =ᶠ[𝓝 t]
      V k := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact hpoint k ⟨hs.1.le, hs.2.le⟩
  have hd := (hr k).congr_of_eventuallyEq heq
  convert hd using 1
  rw [(hc k).1, (hc k).2]
  simp only [edp079P7ModalExchange, edp079ConcreteBiharmonicSpectralFamily]
  ring

/-- Finite observation of the infinite spectral phase, with no spatial slices. -/
noncomputable def edp079IntrinsicSpectralWindow (L ε ρ : ℝ) (K : ℕ)
    (X : ℝ → SpectralPhaseSpace) (t : ℝ) : Fin K × Bool → ℝ
  | (k, false) => edp079SpectralAmplitude (L := L) (ε := ε) (X t) k
  | (k, true) => edp079SpectralVelocityAmplitude (ρ := ρ) (X t) k

/-- Intrinsic time tangent of a finite spectral observation. -/
noncomputable def edp079IntrinsicSpectralWindowRate (_L _ε ρ : ℝ) (K : ℕ)
    (X : ℝ → SpectralPhaseSpace) (t : ℝ) : Fin K × Bool → ℝ
  | (k, false) => edp079SpectralVelocityAmplitude (ρ := ρ) (X t) k
  | (k, true) => deriv (fun s => edp079SpectralVelocityAmplitude (ρ := ρ) (X s) k) t

/-- Every differentiable cylindrical observable obeys an intrinsic transport
law almost everywhere along a kinematically admissible spectral trajectory. -/
theorem edp079_intrinsic_cylindrical_transport {L ε ρ T : ℝ} (hT : 0 < T)
    {X : ℝ → SpectralPhaseSpace} (H : EDP079IntrinsicSpectralKinematics L ε ρ T X)
    (K : ℕ) (Φ : (Fin K × Bool → ℝ) → ℝ) (hΦ : Differentiable ℝ Φ) :
    ∀ᵐ t ∂edp079P4SpaceMeasure T,
      HasDerivAt (fun s => Φ (edp079IntrinsicSpectralWindow L ε ρ K X s))
        ((fderiv ℝ Φ (edp079IntrinsicSpectralWindow L ε ρ K X t))
          (edp079IntrinsicSpectralWindowRate L ε ρ K X t)) t := by
  have hv (k : ℕ) : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      HasDerivAt (fun s => edp079SpectralVelocityAmplitude (ρ := ρ) (X s) k)
        (deriv (fun s => edp079SpectralVelocityAmplitude (ρ := ρ) (X s) k) t) t := by
    apply (ae_restrict_iff' measurableSet_Icc).2
    filter_upwards [(H.velocity_ac k).ae_differentiableAt] with t ht htI
    exact (ht (by simpa only [Set.uIcc_of_le hT.le] using htI)).hasDerivAt
  have hinside : ∀ᵐ t ∂edp079P4SpaceMeasure T, t ∈ Set.Ioo (0 : ℝ) T := by
    apply (ae_restrict_iff' measurableSet_Icc).2
    filter_upwards [volume.ae_ne (0 : ℝ), volume.ae_ne T] with t ht0 htT ht
    exact ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 htT⟩
  filter_upwards [hinside, ae_all_iff.2 hv] with t ht hd
  have hwindow : HasDerivAt (fun s => edp079IntrinsicSpectralWindow L ε ρ K X s)
      (edp079IntrinsicSpectralWindowRate L ε ρ K X t) t := by
    apply hasDerivAt_pi.2
    intro i
    rcases i with ⟨k, b⟩
    cases b
    · exact H.kinematics k t ht
    · exact hd k
  exact (hΦ _).hasFDerivAt.comp_hasDerivAt t hwindow

#print axioms edp079_spectral_analysis_synthesis
#print axioms edp079_spectral_synthesis_isometric
#print axioms edp079_spectral_phase_has_energy
#print axioms edp079_spectral_phase_coordinate_energy
#print axioms edp079_free_spectral_evolution_energy
#print axioms edp079_free_spectral_evolution_zero
#print axioms edp079_free_spectral_evolution_add
#print axioms edp079_free_spectral_coordinate_derivatives
#print axioms edp079_free_spectral_evolution_continuous
#print axioms edp079_free_spectral_generator_single_mem
#print axioms edp079_free_spectral_generator_domain_dense
#print axioms edp079_free_spectral_generator_components
#print axioms edp079_free_spectral_generator_sub
#print axioms edp079_free_spectral_generator_energy_zero
#print axioms edp079_free_spectral_generator_evolution_coordinates
#print axioms edp079_free_spectral_generator_integral
#print axioms edp079_free_spectral_evolution_hasDerivAt
#print axioms edp079_free_spectral_generator_domain_of_hasDerivAt
#print axioms edp079_free_spectral_generator_domain_iff
#print axioms edp079_free_spectral_generator_domain_invariant
#print axioms edp079_free_spectral_generator_evolution_commute
#print axioms edp079_free_biharmonic_modal_derivatives
#print axioms edp079_free_biharmonic_kinematics
#print axioms edp079_free_spectral_synthesis_continuous
#print axioms edp079_spectral_synthesis_physical_energy
#print axioms edp079_spectral_synthesis_hasSum
#print axioms edp079_spectral_phase_of_modal_sequences
#print axioms edp079_intrinsic_trajectory_of_modal_representatives
#print axioms edp079P7_intrinsic_trajectory_of_P2
#print axioms edp079P7_intrinsic_modal_rate
#print axioms edp079_intrinsic_cylindrical_transport

end EDP079

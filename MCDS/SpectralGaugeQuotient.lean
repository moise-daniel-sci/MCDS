module

public import MCDS.SpectralPairwiseTransfer
public import MCDS.SpectralTriadHomology

@[expose] public section

open BigOperators SpectralEvolutionSystem

namespace SpectralGaugeQuotient

variable {R C₀ C₁ C₂ : Type*}
variable [CommRing R] [AddCommGroup C₀] [AddCommGroup C₁] [AddCommGroup C₂]
variable [Module R C₀] [Module R C₁] [Module R C₂]

/-- A three-term linear chain complex of modal profiles, transfers and faces. -/
structure TransferComplex (R C₀ C₁ C₂ : Type*)
    [CommRing R] [AddCommGroup C₀] [AddCommGroup C₁] [AddCommGroup C₂]
    [Module R C₀] [Module R C₁] [Module R C₂] where
  boundary₁ : C₁ →ₗ[R] C₀
  boundary₂ : C₂ →ₗ[R] C₁
  boundary_comp : boundary₁.comp boundary₂ = 0

variable (C : TransferComplex R C₀ C₁ C₂)

abbrev GaugeSpace := LinearMap.ker C.boundary₁

/-- Gauge-equivalent transfers have the same modal divergence. -/
def GaugeEquiv (T U : C₁) : Prop := T - U ∈ GaugeSpace C

theorem gaugeEquiv_iff_boundary_eq (T U : C₁) :
    GaugeEquiv C T U ↔ C.boundary₁ T = C.boundary₁ U := by
  simp [GaugeEquiv, LinearMap.mem_ker, map_sub, sub_eq_zero]

theorem gaugeEquiv_iff_projection_eq (T U : C₁) :
    GaugeEquiv C T U ↔ (GaugeSpace C).mkQ T = (GaugeSpace C).mkQ U := by
  exact (Submodule.Quotient.eq (GaugeSpace C)).symm

def gaugeSetoid : Setoid C₁ where
  r := GaugeEquiv C
  iseqv := ⟨
    fun T => (gaugeEquiv_iff_boundary_eq C T T).2 rfl,
    fun h => (gaugeEquiv_iff_boundary_eq C _ _).2
      ((gaugeEquiv_iff_boundary_eq C _ _).1 h).symm,
    fun h₁ h₂ => (gaugeEquiv_iff_boundary_eq C _ _).2
      (((gaugeEquiv_iff_boundary_eq C _ _).1 h₁).trans
        ((gaugeEquiv_iff_boundary_eq C _ _).1 h₂))⟩

abbrev ObsSpace := C₁ ⧸ GaugeSpace C

/-- The observable quotient is canonically the image of the divergence. -/
noncomputable def obsEquivRange : ObsSpace C ≃ₗ[R] LinearMap.range C.boundary₁ :=
  C.boundary₁.quotKerEquivRange

theorem obsEquivRange_projection (T : C₁) :
    ((obsEquivRange C ((GaugeSpace C).mkQ T)) : C₀) = C.boundary₁ T := by
  exact C.boundary₁.quotKerEquivRange_apply_mk T

/-- Any function of the modal divergence is gauge invariant; it need not be
linear. -/
theorem observable_invariant {A : Type*} (F : C₀ → A) {T U : C₁}
    (h : GaugeEquiv C T U) :
    F (C.boundary₁ T) = F (C.boundary₁ U) :=
  congrArg F ((gaugeEquiv_iff_boundary_eq C T U).1 h)

/-- A face boundary is a cycle, so it defines a map into the cycle space. -/
def boundaryIntoCycles : C₂ →ₗ[R] GaugeSpace C :=
  C.boundary₂.codRestrict (GaugeSpace C) (by
    intro a
    change C.boundary₁ (C.boundary₂ a) = 0
    exact LinearMap.congr_fun C.boundary_comp a)

abbrev FirstHomology := GaugeSpace C ⧸ LinearMap.range (boundaryIntoCycles C)

/-- Homological equivalence of edge chains is finer than gauge equivalence. -/
def HomologyEquiv (T U : C₁) : Prop := T - U ∈ LinearMap.range C.boundary₂

theorem homologyEquiv_iff_quotient_eq (T U : C₁) :
    HomologyEquiv C T U ↔
      (LinearMap.range C.boundary₂).mkQ T = (LinearMap.range C.boundary₂).mkQ U := by
  exact (Submodule.Quotient.eq (LinearMap.range C.boundary₂)).symm

def homologySetoid : Setoid C₁ where
  r := HomologyEquiv C
  iseqv := ⟨
    fun T => (homologyEquiv_iff_quotient_eq C T T).2 rfl,
    fun h => (homologyEquiv_iff_quotient_eq C _ _).2
      ((homologyEquiv_iff_quotient_eq C _ _).1 h).symm,
    fun h₁ h₂ => (homologyEquiv_iff_quotient_eq C _ _).2
      (((homologyEquiv_iff_quotient_eq C _ _).1 h₁).trans
        ((homologyEquiv_iff_quotient_eq C _ _).1 h₂))⟩

theorem homologyEquiv_implies_gaugeEquiv {T U : C₁} (h : HomologyEquiv C T U) :
    GaugeEquiv C T U := by
  obtain ⟨a, ha⟩ := h
  change C.boundary₁ (T - U) = 0
  rw [← ha]
  exact LinearMap.congr_fun C.boundary_comp a

/-- A linear transfer dynamics descends precisely when it preserves cycles. -/
def IsGaugeClosed (X : C₁ →ₗ[R] C₁) : Prop :=
  Submodule.map X (GaugeSpace C) ≤ GaugeSpace C

theorem gaugeClosed_iff_preserves_gauge (X : C₁ →ₗ[R] C₁) :
    IsGaugeClosed C X ↔
      ∀ T U, GaugeEquiv C T U → GaugeEquiv C (X T) (X U) := by
  constructor
  · intro h T U hTU
    have h' := (Submodule.map_le_iff_le_comap.mp h) hTU
    simpa [GaugeEquiv, ← map_sub] using h'
  · intro h
    apply Submodule.map_le_iff_le_comap.mpr
    intro x hx
    have h' := h x 0 (by simpa [GaugeEquiv] using hx)
    simpa [GaugeEquiv] using h'

def inducedQuotientGenerator (X : C₁ →ₗ[R] C₁) (h : IsGaugeClosed C X) :
    ObsSpace C →ₗ[R] ObsSpace C :=
  (GaugeSpace C).mapQ (GaugeSpace C) X (Submodule.map_le_iff_le_comap.mp h)

theorem inducedQuotientGenerator_commutes (X : C₁ →ₗ[R] C₁)
    (h : IsGaugeClosed C X) :
    (inducedQuotientGenerator C X h).comp (GaugeSpace C).mkQ =
      (GaugeSpace C).mkQ.comp X :=
  Submodule.mapQ_mkQ (GaugeSpace C) (GaugeSpace C) X

theorem quotient_dynamics_unique (X : C₁ →ₗ[R] C₁)
    (A B : ObsSpace C →ₗ[R] ObsSpace C)
    (hA : A.comp (GaugeSpace C).mkQ = (GaugeSpace C).mkQ.comp X)
    (hB : B.comp (GaugeSpace C).mkQ = (GaugeSpace C).mkQ.comp X) :
    A = B := by
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := (GaugeSpace C).mkQ_surjective q
  have ha := LinearMap.congr_fun hA x
  have hb := LinearMap.congr_fun hB x
  exact ha.trans hb.symm

theorem exists_unique_quotient_dynamics_iff (X : C₁ →ₗ[R] C₁) :
    (∃! A : ObsSpace C →ₗ[R] ObsSpace C,
      A.comp (GaugeSpace C).mkQ = (GaugeSpace C).mkQ.comp X) ↔
      IsGaugeClosed C X := by
  constructor
  · rintro ⟨A, hA, _⟩
    apply Submodule.map_le_iff_le_comap.mpr
    intro x hx
    change X x ∈ GaugeSpace C
    have hxzero : (GaugeSpace C).mkQ x = 0 := by
      exact (Submodule.Quotient.mk_eq_zero (GaugeSpace C)).2 hx
    have h := LinearMap.congr_fun hA x
    have hyzero : (GaugeSpace C).mkQ (X x) = 0 := by
      simpa [hxzero] using h.symm
    exact (Submodule.Quotient.mk_eq_zero (GaugeSpace C)).1 hyzero
  · intro h
    refine ⟨inducedQuotientGenerator C X h, inducedQuotientGenerator_commutes C X h, ?_⟩
    intro A hA
    exact quotient_dynamics_unique C X A (inducedQuotientGenerator C X h)
      hA (inducedQuotientGenerator_commutes C X h)

theorem exists_quotient_dynamics_iff (X : C₁ →ₗ[R] C₁) :
    (∃ A : ObsSpace C →ₗ[R] ObsSpace C,
      A.comp (GaugeSpace C).mkQ = (GaugeSpace C).mkQ.comp X) ↔
      IsGaugeClosed C X := by
  constructor
  · rintro ⟨A, hA⟩
    apply (exists_unique_quotient_dynamics_iff C X).1
    refine ⟨A, hA, ?_⟩
    intro B hB
    exact quotient_dynamics_unique C X B A hB hA
  · intro h
    exact ⟨inducedQuotientGenerator C X h, inducedQuotientGenerator_commutes C X h⟩

section SpectralObservables

variable {S : SpectralEvolutionSystem} [Fintype S.Mode]
variable {E F : Type*} [AddCommGroup E] [AddCommGroup F] [Module ℝ E] [Module ℝ F]
variable (C : TransferComplex ℝ (S.Mode → ℝ) E F)

def weightedBoundary (ψ : ℝ → ℝ) (T : E) : ℝ :=
  ∑ k, ψ (S.eig k) * C.boundary₁ T k

theorem weightedBoundary_gauge_invariant (ψ : ℝ → ℝ) {T U : E}
    (h : GaugeEquiv C T U) :
    weightedBoundary C ψ T = weightedBoundary C ψ U := by
  unfold weightedBoundary
  rw [(gaugeEquiv_iff_boundary_eq C T U).1 h]

theorem spectralQWeighted_eq_weightedBoundary (ψ : ℝ → ℝ) (u : S.State) (T : E)
    (h : ∀ k, C.boundary₁ T k = S.modeEnergy u k) :
    S.spectralQWeighted ψ u = weightedBoundary C ψ T := by
  simp [spectralQWeighted, weightedBoundary, h]

theorem spectralFlux_eq_weightedBoundary (G : AbstractSpectralGenerator S)
    (ψ : ℝ → ℝ) (u : S.State) (T : E)
    (h : ∀ k, C.boundary₁ T k = 2 * S.coeff u k * G.rate u k) :
    spectralFlux G ψ u = weightedBoundary C ψ T := by
  unfold spectralFlux weightedBoundary
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [h k]
  ring

/-- When a transfer represents the modal energy profile, every gauge-equivalent
transfer represents the same spectral observable. -/
theorem spectralQWeighted_gauge_invariant (ψ : ℝ → ℝ) (u : S.State) {T U : E}
    (hprofile : ∀ k, C.boundary₁ T k = S.modeEnergy u k)
    (hgauge : GaugeEquiv C T U) :
    S.spectralQWeighted ψ u = weightedBoundary C ψ U := by
  rw [spectralQWeighted_eq_weightedBoundary C ψ u T hprofile]
  exact weightedBoundary_gauge_invariant C ψ hgauge

/-- The same conditional identification applies to the actual spectral flux. -/
theorem spectralFlux_gauge_invariant (G : AbstractSpectralGenerator S)
    (ψ : ℝ → ℝ) (u : S.State) {T U : E}
    (hprofile : ∀ k, C.boundary₁ T k = 2 * S.coeff u k * G.rate u k)
    (hgauge : GaugeEquiv C T U) :
    spectralFlux G ψ u = weightedBoundary C ψ U := by
  rw [spectralFlux_eq_weightedBoundary C G ψ u T hprofile]
  exact weightedBoundary_gauge_invariant C ψ hgauge

end SpectralObservables

section TriadExample

open SpectralTriadHomology

/-- The four-face cooccurrence complex used for the reduced 2D triad. -/
def triadComplex :
    TransferComplex ℝ (Fin 6 → ℝ) (Fin 12 → ℝ) (Fin 4 → ℝ) where
  boundary₁ := vertexBoundary
  boundary₂ := (LinearMap.ker vertexBoundary).subtype.comp triangleBoundary
  boundary_comp := by
    apply LinearMap.ext
    intro a
    exact (triangleBoundary a).2

theorem triad_boundaryIntoCycles :
    boundaryIntoCycles triadComplex = triangleBoundary := by
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  rfl

theorem triad_firstHomology_finrank :
    Module.finrank ℝ (FirstHomology triadComplex) = 3 := by
  change Module.finrank ℝ
    (CycleSpace ⧸ LinearMap.range (boundaryIntoCycles triadComplex)) = 3
  rw [triad_boundaryIntoCycles]
  exact triadHomology_finrank

/-- Identity transfer dynamics are gauge closed. -/
theorem triad_identity_gauge_closed :
    IsGaugeClosed triadComplex (LinearMap.id : (Fin 12 → ℝ) →ₗ[ℝ] (Fin 12 → ℝ)) := by
  simp [IsGaugeClosed]

/-- A projection onto one edge is a concrete non-closed linear dynamics. -/
def edgeZeroProjection : (Fin 12 → ℝ) →ₗ[ℝ] (Fin 12 → ℝ) where
  toFun x := ![x 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  map_add' _ _ := by
    ext i
    fin_cases i <;> simp
  map_smul' _ _ := by
    ext i
    fin_cases i <;> simp

theorem triad_edgeZeroProjection_not_gauge_closed :
    ¬ IsGaugeClosed triadComplex edgeZeroProjection := by
  intro h
  have hmap := Submodule.map_le_iff_le_comap.mp h
  have hcycle : residualCycle.1 ∈ GaugeSpace triadComplex := residualCycle.2
  have hbad := hmap hcycle
  change vertexBoundary (edgeZeroProjection residualCycle.1) = 0 at hbad
  have hzero := congrFun hbad 0
  norm_num [edgeZeroProjection, residualCycle, vertexBoundary] at hzero

/-- Type B does not admit any compatible quotient generator. -/
theorem triad_edgeZeroProjection_no_quotient :
    ¬ ∃ A : ObsSpace triadComplex →ₗ[ℝ] ObsSpace triadComplex,
      A.comp (GaugeSpace triadComplex).mkQ =
        (GaugeSpace triadComplex).mkQ.comp edgeZeroProjection := by
  rintro ⟨A, hA⟩
  apply triad_edgeZeroProjection_not_gauge_closed
  apply (exists_unique_quotient_dynamics_iff triadComplex edgeZeroProjection).1
  refine ⟨A, hA, ?_⟩
  intro B hB
  exact quotient_dynamics_unique triadComplex edgeZeroProjection B A hB hA

/-- A positive constant modal-energy profile cannot be the divergence of a
transfer on this closed graph. -/
theorem triad_unit_profile_not_boundary :
    ¬ ∃ x : Fin 12 → ℝ, vertexBoundary x = fun _ => 1 := by
  rintro ⟨x, hx⟩
  have h := vertexBoundary_sum_zero x
  rw [hx] at h
  norm_num at h

end TriadExample

end SpectralGaugeQuotient

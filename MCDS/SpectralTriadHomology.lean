module

public import MCDS.SpectralEvolutionSystem

@[expose] public section

open BigOperators SpectralEvolutionSystem

namespace SpectralTriadHomology

/-- Real and imaginary coordinates of one triad, ordered by wave slot. -/
def triadVertex {M : ℕ} (t : Fin M) : Fin 6 → NS2DTriadMode M :=
  ![(t, 0, false), (t, 0, true), (t, 1, false),
    (t, 1, true), (t, 2, false), (t, 2, true)]

/-- The four cubic interactions on the real coordinates are supported on
the triples 024, 035, 125 and 134. -/
def triadNonlinearRate (c : ℝ) (a : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![-c * (a 2 * a 4 + a 3 * a 5),
    -c * (a 2 * a 5 - a 3 * a 4),
    -c * (a 0 * a 4 + a 1 * a 5),
    -c * (a 0 * a 5 - a 1 * a 4),
    2 * c * (a 0 * a 2 - a 1 * a 3),
    2 * c * (a 0 * a 3 + a 1 * a 2)]

theorem triadNonlinearRate_eq_generator {M : ℕ} (t : Fin M)
    (ω : NS2DTriadMode M → ℝ) (v : Fin 6) :
    (ns2dFourierGenerator M 0).rate ω (triadVertex t v) =
      triadNonlinearRate (ns2dInteractionCoeff t)
        (fun k => ω (triadVertex t k)) v := by
  fin_cases v <;> simp [triadVertex, triadNonlinearRate, ns2dFourierGenerator]

/-- Oriented edges are 02, 03, 04, 05, 12, 13, 14, 15, 24, 25, 34, 35.
This is the graph K₂,₂,₂, with the three real/imaginary pairs as parts. -/
def vertexBoundary : (Fin 12 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun x :=
    ![x 0 + x 1 + x 2 + x 3,
      x 4 + x 5 + x 6 + x 7,
      -x 0 - x 4 + x 8 + x 9,
      -x 1 - x 5 + x 10 + x 11,
      -x 2 - x 6 - x 8 - x 10,
      -x 3 - x 7 - x 9 - x 11]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring

abbrev CycleSpace := LinearMap.ker vertexBoundary

/-- Seven free edge values determine a divergence-free graph flow. -/
def cycleRestriction : CycleSpace →ₗ[ℝ] (Fin 7 → ℝ) where
  toFun x := ![x.1 1, x.1 2, x.1 3, x.1 5, x.1 7, x.1 8, x.1 9]
  map_add' _ _ := by
    ext i
    fin_cases i <;> simp
  map_smul' _ _ := by
    ext i
    fin_cases i <;> simp

theorem cycleRestriction_injective : Function.Injective cycleRestriction := by
  intro x y h
  have e1 : x.1 1 = y.1 1 := by simpa [cycleRestriction] using congrFun h 0
  have e2 : x.1 2 = y.1 2 := by simpa [cycleRestriction] using congrFun h 1
  have e3 : x.1 3 = y.1 3 := by simpa [cycleRestriction] using congrFun h 2
  have e5 : x.1 5 = y.1 5 := by simpa [cycleRestriction] using congrFun h 3
  have e7 : x.1 7 = y.1 7 := by simpa [cycleRestriction] using congrFun h 4
  have e8 : x.1 8 = y.1 8 := by simpa [cycleRestriction] using congrFun h 5
  have e9 : x.1 9 = y.1 9 := by simpa [cycleRestriction] using congrFun h 6
  have x0 := congrFun x.2 0
  have x1 := congrFun x.2 1
  have x2 := congrFun x.2 2
  have x3 := congrFun x.2 3
  have x4 := congrFun x.2 4
  have y0 := congrFun y.2 0
  have y1 := congrFun y.2 1
  have y2 := congrFun y.2 2
  have y3 := congrFun y.2 3
  have y4 := congrFun y.2 4
  simp [vertexBoundary] at x0 x1 x2 x3 x4 y0 y1 y2 y3 y4
  apply Subtype.ext
  funext i
  fin_cases i <;> norm_num <;> linarith

theorem cycleRestriction_surjective : Function.Surjective cycleRestriction := by
  intro a
  let x : Fin 12 → ℝ :=
    ![-a 0 - a 1 - a 2, a 0, a 1, a 2,
      a 0 + a 1 + a 2 + a 5 + a 6,
      a 3, -a 0 - a 1 - a 2 - a 3 - a 4 - a 5 - a 6, a 4,
      a 5, a 6, a 0 + a 2 + a 3 + a 4 + a 6, -a 2 - a 4 - a 6]
  have hx : vertexBoundary x = 0 := by
    ext i
    fin_cases i <;> simp [vertexBoundary, x] <;> ring
  refine ⟨⟨x, hx⟩, ?_⟩
  funext i
  fin_cases i <;> simp [cycleRestriction, x]

noncomputable def cycleCoordinates : CycleSpace ≃ₗ[ℝ] (Fin 7 → ℝ) :=
  LinearEquiv.ofBijective cycleRestriction
    ⟨cycleRestriction_injective, cycleRestriction_surjective⟩

theorem cycleSpace_finrank : Module.finrank ℝ CycleSpace = 7 := by
  simpa using cycleCoordinates.finrank_eq

/-- The boundaries of the four interaction triples, with oriented edges. -/
def triangleBoundary : (Fin 4 → ℝ) →ₗ[ℝ] CycleSpace where
  toFun a := ⟨![a 0, a 1, -a 0, -a 1, a 2, a 3,
    -a 3, -a 2, a 0, a 2, a 3, a 1], by
      ext i
      fin_cases i <;> simp [vertexBoundary]
      ring⟩
  map_add' a b := by
    apply Subtype.ext
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' c a := by
    apply Subtype.ext
    funext i
    fin_cases i <;> simp

theorem triangleBoundary_injective : Function.Injective triangleBoundary := by
  intro a b h
  have h' := congrArg Subtype.val h
  have h0 : a 0 = b 0 := by simpa [triangleBoundary] using congrFun h' 0
  have h1 : a 1 = b 1 := by simpa [triangleBoundary] using congrFun h' 1
  have h2 : a 2 = b 2 := by simpa [triangleBoundary] using congrFun h' 4
  have h3 : a 3 = b 3 := by simpa [triangleBoundary] using congrFun h' 5
  funext i
  fin_cases i <;> assumption

theorem triangleBoundary_finrank :
    Module.finrank ℝ (LinearMap.range triangleBoundary) = 4 := by
  rw [LinearMap.finrank_range_of_inj triangleBoundary_injective]
  simp

/-- The 025 cycle uses graph edges but is not a boundary of the four
interaction triangles. -/
def residualCycle : CycleSpace :=
  ⟨![1, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0], by
    ext i
    fin_cases i <;> norm_num [vertexBoundary]⟩

theorem residualCycle_not_triangleBoundary :
    residualCycle ∉ LinearMap.range triangleBoundary := by
  rintro ⟨a, ha⟩
  have h := congrArg Subtype.val ha
  have h1 := congrFun h 1
  have h3 := congrFun h 3
  simp [triangleBoundary, residualCycle] at h1 h3
  linarith

/-- First homology of the four-face complex, over the reals. -/
abbrev TriadHomology := CycleSpace ⧸ LinearMap.range triangleBoundary

theorem triadHomology_finrank : Module.finrank ℝ TriadHomology = 3 := by
  have h := (LinearMap.range triangleBoundary).finrank_quotient_add_finrank
  rw [triangleBoundary_finrank, cycleSpace_finrank] at h
  change Module.finrank ℝ (CycleSpace ⧸ LinearMap.range triangleBoundary) = 3
  omega

/-- Every graph transfer has a globally neutral vertex profile. -/
theorem vertexBoundary_sum_zero (x : Fin 12 → ℝ) :
    ∑ v, vertexBoundary x v = 0 := by
  simp [vertexBoundary, Fin.sum_univ_succ]
  ring

/-- Every neutral profile admits a transfer supported on the cooccurrence
graph. The witness uses the edges 02, 03, 04, 05 and 12. -/
theorem exists_transfer_iff_zero_sum (d : Fin 6 → ℝ) :
    (∃ x : Fin 12 → ℝ, vertexBoundary x = d) ↔ ∑ v, d v = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact vertexBoundary_sum_zero x
  · intro h
    let x : Fin 12 → ℝ :=
      ![-d 2 - d 1, -d 3, -d 4, -d 5, d 1, 0, 0, 0, 0, 0, 0, 0]
    refine ⟨x, ?_⟩
    simp [Fin.sum_univ_succ] at h
    ext v
    fin_cases v <;> simp [vertexBoundary, x]
    linarith

/-- A circulation leaves every weighted total of the vertex profile
unchanged, not just its unweighted sum. -/
theorem circulation_preserves_weighted_profile
    (x : Fin 12 → ℝ) (z : CycleSpace) (w : Fin 6 → ℝ) :
    (∑ v, w v * vertexBoundary (x + z.1) v) =
      ∑ v, w v * vertexBoundary x v := by
  rw [map_add, z.2, add_zero]

/-- For each invariant one may independently add a representative of any
homology class without changing either modal profile. -/
theorem homology_classes_preserve_two_profiles
    (dZ dE : Fin 6 → ℝ) (xZ xE : Fin 12 → ℝ)
    (hZ : vertexBoundary xZ = dZ) (hE : vertexBoundary xE = dE)
    (classZ classE : TriadHomology) :
    ∃ z e : CycleSpace,
      (LinearMap.range triangleBoundary).mkQ z = classZ ∧
      (LinearMap.range triangleBoundary).mkQ e = classE ∧
      vertexBoundary (xZ + z.1) = dZ ∧
      vertexBoundary (xE + e.1) = dE := by
  obtain ⟨z, hz⟩ := (LinearMap.range triangleBoundary).mkQ_surjective classZ
  obtain ⟨e, he⟩ := (LinearMap.range triangleBoundary).mkQ_surjective classE
  refine ⟨z, e, hz, he, ?_, ?_⟩
  · rw [map_add, z.2, add_zero, hZ]
  · rw [map_add, e.2, add_zero, hE]

/-- Modal enstrophy production for the actual inviscid reduced generator. -/
noncomputable def triadEnstrophyProfile {M : ℕ} (t : Fin M)
    (ω : NS2DTriadMode M → ℝ) (v : Fin 6) : ℝ :=
  2 * ω (triadVertex t v) * (ns2dFourierGenerator M 0).rate ω (triadVertex t v)

/-- Modal kinetic-energy production, with the physical inverse-wave-number
weight used by `ns2dFourierKineticEnergy`. -/
noncomputable def triadKineticProfile {M : ℕ} (t : Fin M)
    (ω : NS2DTriadMode M → ℝ) (v : Fin 6) : ℝ :=
  (ns2dWaveNormSq (triadVertex t v))⁻¹ * triadEnstrophyProfile t ω v

theorem triadEnstrophyProfile_sum_zero {M : ℕ} (t : Fin M)
    (ω : NS2DTriadMode M → ℝ) :
    ∑ v, triadEnstrophyProfile t ω v = 0 := by
  simp only [triadEnstrophyProfile, triadNonlinearRate_eq_generator]
  simp [Fin.sum_univ_succ, triadNonlinearRate]
  ring

/-- Simultaneous neutrality is exactly the condition for two graph-supported
transfers, one for each weighted modal profile. -/
theorem triad_two_invariant_transfers_iff {M : ℕ} (t : Fin M)
    (ω : NS2DTriadMode M → ℝ) :
    (∃ xZ xE : Fin 12 → ℝ,
      vertexBoundary xZ = triadEnstrophyProfile t ω ∧
      vertexBoundary xE = triadKineticProfile t ω) ↔
      ∑ v, triadKineticProfile t ω v = 0 := by
  constructor
  · rintro ⟨_, xE, _, hE⟩
    exact (exists_transfer_iff_zero_sum _).1 ⟨xE, hE⟩
  · intro hE
    obtain ⟨xZ, hxZ⟩ :=
      (exists_transfer_iff_zero_sum _).2 (triadEnstrophyProfile_sum_zero t ω)
    obtain ⟨xE, hxE⟩ := (exists_transfer_iff_zero_sum _).2 hE
    exact ⟨xZ, xE, hxZ, hxE⟩

/-- On every state with neutral kinetic-energy flux, every pair of
homological changes is compatible with both actual modal profiles. -/
theorem triad_two_invariant_homology_classes {M : ℕ} (t : Fin M)
    (ω : NS2DTriadMode M → ℝ)
    (hE : ∑ v, triadKineticProfile t ω v = 0)
    (classZ classE : TriadHomology) :
    ∃ (xZ xE : Fin 12 → ℝ) (z e : CycleSpace),
      (LinearMap.range triangleBoundary).mkQ z = classZ ∧
      (LinearMap.range triangleBoundary).mkQ e = classE ∧
      vertexBoundary (xZ + z.1) = triadEnstrophyProfile t ω ∧
      vertexBoundary (xE + e.1) = triadKineticProfile t ω := by
  obtain ⟨xZ, xE, hxZ, hxE⟩ :=
    (triad_two_invariant_transfers_iff t ω).2 hE
  obtain ⟨z, e, hz, he, hZ, hE'⟩ :=
    homology_classes_preserve_two_profiles _ _ xZ xE hxZ hxE classZ classE
  exact ⟨xZ, xE, z, e, hz, he, hZ, hE'⟩

/-- A state on the first triad, in real/imaginary coordinate order. -/
def triadState (a : Fin 6 → ℝ) : NS2DTriadMode 1 → ℝ := fun m =>
  match m.2.1, m.2.2 with
  | 0, false => a 0
  | 0, true => a 1
  | 1, false => a 2
  | 1, true => a 3
  | 2, false => a 4
  | 2, true => a 5

theorem triadState_vertex (a : Fin 6 → ℝ) (v : Fin 6) :
    triadState a (triadVertex 0 v) = a v := by
  fin_cases v <;> simp [triadState, triadVertex]

/-- Nontrivial actual dynamics can have both quadratic profiles neutral. -/
theorem simultaneous_neutral_example :
    let ω := triadState ![1, 1, 1, 0, -1, 1]
    (∑ v, triadEnstrophyProfile 0 ω v = 0) ∧
    (∑ v, triadKineticProfile 0 ω v = 0) ∧
    triadEnstrophyProfile 0 ω 0 = 3 := by
  simp [triadEnstrophyProfile, triadKineticProfile, triadVertex, triadState,
    ns2dFourierGenerator, ns2dWaveNormSq, ns2dInteractionCoeff, Fin.sum_univ_succ]
  norm_num

/-- The known kinetic-energy counterexample rules out a compatible
energy transfer on this graph. -/
theorem counterexample_no_kinetic_graph_transfer :
    let ω := triadState ![-1, 0, -1, 0, -1, 0]
    ¬ ∃ x : Fin 12 → ℝ, vertexBoundary x = triadKineticProfile 0 ω := by
  intro ω h
  have hzero := (exists_transfer_iff_zero_sum _).1 h
  norm_num [ω, triadKineticProfile, triadEnstrophyProfile, triadVertex, triadState,
    ns2dFourierGenerator, ns2dWaveNormSq, ns2dInteractionCoeff,
    Fin.sum_univ_succ] at hzero

end SpectralTriadHomology

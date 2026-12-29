module

public import MCDS.EDP079TransportInstabilityP10

@[expose] public section

open MeasureTheory

namespace EDP079

noncomputable def edp079ZieglerPhysicalPencil (ν : ℝ) (z : ℂ) : ℂ :=
  (z ^ 2 * (∫ x in (0 : ℝ)..1, edp079PolyPhi1 x * edp079PolyPhi1 x : ℝ) +
    z * ((∫ x in (0 : ℝ)..1, edp079PolyPhi1 x * edp079PolyPhi1 x : ℝ) +
      ν * (∫ x in (0 : ℝ)..1, edp079PolySlope1 x * edp079PolySlope1 x : ℝ)) +
    (∫ x in (0 : ℝ)..1, 13 * edp079PolyCurve1 x * edp079PolyCurve1 x +
      edp079IndurationTangentDensity 1 edp079PolySlope1 edp079PolyCurve1
        edp079PolySlope1 edp079PolyCurve1 edp079PolySlope1 edp079PolyCurve1 x : ℝ)) *
  (z ^ 2 * (∫ x in (0 : ℝ)..1, edp079PolyPhi2 x * edp079PolyPhi2 x : ℝ) +
    z * ((∫ x in (0 : ℝ)..1, edp079PolyPhi2 x * edp079PolyPhi2 x : ℝ) +
      ν * (∫ x in (0 : ℝ)..1, edp079PolySlope2 x * edp079PolySlope2 x : ℝ)) +
    (∫ x in (0 : ℝ)..1, 13 * edp079PolyCurve2 x * edp079PolyCurve2 x +
      edp079IndurationTangentDensity 1 edp079PolySlope1 edp079PolyCurve1
        edp079PolySlope2 edp079PolyCurve2 edp079PolySlope2 edp079PolyCurve2 x : ℝ)) +
  (6500 * (∫ x in (0 : ℝ)..1, edp079PolyPhi1 x * edp079PolySlope2 x : ℝ) : ℂ) ^ 2

noncomputable def edp079ZieglerPencil (ν : ℝ) (z : ℂ) : ℂ :=
  (z ^ 2 + (1 + 12 * ν : ℝ) * z + 72360 / 11) *
    (z ^ 2 + (1 + 44 * ν : ℝ) * z + 670392 / 13) + 464750000

theorem edp079_ziegler_physical_pencil_identity (ν : ℝ) (z : ℂ) :
    edp079ZieglerPhysicalPencil ν z * (630 * 6930) = edp079ZieglerPencil ν z := by
  obtain ⟨m11, _, m22, _, g12, _, _, d11, _, d22, k11, _, k22⟩ :=
    edp079_poly_physical_integrals
  unfold edp079ZieglerPhysicalPencil edp079ZieglerPencil
  rw [m11, m22, g12, d11, d22, k11, k22]
  push_cast
  ring

theorem edp079_ziegler_zero_viscosity_stable :
    ∀ z : ℂ, 0 ≤ z.re → edp079ZieglerPencil 0 z ≠ 0 := by
  intro z hz h
  let q : ℂ := z ^ 2 + z
  have h' : (q + 72360 / 11) * (q + 670392 / 13) + 464750000 = 0 := by
    simpa [edp079ZieglerPencil, q] using h
  have hr := congrArg Complex.re h'
  have hi := congrArg Complex.im h'
  simp [Complex.mul_re, Complex.mul_im] at hr hi
  have hqr : q.re = z.re ^ 2 - z.im ^ 2 + z.re := by
    dsimp [q]
    simp [pow_two, Complex.mul_re]
  have hqi : q.im = (2 * z.re + 1) * z.im := by
    dsimp [q]
    simp [pow_two, Complex.mul_im]
    ring
  have hfactor : (2 * q.re + 72360 / 11 + 670392 / 13) * q.im = 0 := by
    nlinarith [hi]
  rcases mul_eq_zero.mp hfactor with hmean | him
  · have hy : (72360 / 11 + 670392 / 13 : ℝ) / 2 ≤ z.im ^ 2 := by
      rw [hqr] at hmean
      nlinarith [sq_nonneg z.re]
    have hfactor2 : (1 : ℝ) ≤ (2 * z.re + 1) ^ 2 := by nlinarith [sq_nonneg z.re]
    have hprod := mul_le_mul hfactor2 hy
      (by positivity : 0 ≤ (72360 / 11 + 670392 / 13 : ℝ) / 2)
      (by positivity : 0 ≤ (2 * z.re + 1) ^ 2)
    have hqbound : (72360 / 11 + 670392 / 13 : ℝ) / 2 ≤ q.im ^ 2 := by
      rw [hqi, mul_pow]
      nlinarith
    have hnum :
        (464750000 : ℝ) <
          (72360 / 11 - 670392 / 13) ^ 2 / 4 +
            (72360 / 11 + 670392 / 13) / 2 := by norm_num
    nlinarith [sq_nonneg (q.re + (72360 / 11 + 670392 / 13) / 2)]
  · have hfac : 2 * z.re + 1 ≠ 0 := by linarith
    have hzi : z.im = 0 := by
      rw [hqi] at him
      exact (mul_eq_zero.mp him).resolve_left hfac
    have hqpos : 0 ≤ q.re := by
      rw [hqr, hzi]
      nlinarith [sq_nonneg z.re]
    nlinarith

theorem edp079_ziegler_positive_viscosity_unstable :
    ∃ z : ℂ, 0 < z.re ∧ edp079ZieglerPencil (1 / 10) z = 0 := by
  let a : ℝ := 72360 / 11
  let b : ℝ := 670392 / 13
  let d : ℝ := 11 / 5
  let e : ℝ := 27 / 5
  let A : ℝ → ℝ := fun s => 2 * s + d
  let B : ℝ → ℝ := fun s => 2 * s + e
  let T : ℝ → ℝ := fun s => A s + B s
  let N : ℝ → ℝ := fun s => T s * s ^ 2 +
    (B s * d + A s * e) * s + B s * a + A s * b
  let F : ℝ → ℝ := fun s => A s * B s *
    (T s * N s + ((d - e) * s + a - b) ^ 2) - 464750000 * (T s) ^ 2
  have hF : Continuous F := by dsimp [F, A, B, T, N]; fun_prop
  have hF0 : F 0 < 0 := by dsimp [F, A, B, T, N, a, b, d, e]; norm_num
  have hF2 : 0 < F 2 := by dsimp [F, A, B, T, N, a, b, d, e]; norm_num
  obtain ⟨s, hs, hFs⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2) hF.continuousOn ⟨hF0.le, hF2.le⟩
  have hspos : 0 < s := by
    by_contra h
    have hs0 : s = 0 := by linarith [hs.1]
    rw [hs0] at hFs
    linarith
  have hT : T s ≠ 0 := by dsimp [T, A, B, d, e]; linarith
  let q : ℝ := N s / T s
  have hq : 0 ≤ q := by
    dsimp [q, N, T, A, B, a, b, d, e]
    positivity
  let y := Real.sqrt q
  have hy : y ^ 2 = q := Real.sq_sqrt hq
  have hreal :
      (s ^ 2 + d * s - q + a) * (s ^ 2 + e * s - q + b) -
        A s * B s * q + 464750000 = -F s / (T s) ^ 2 := by
    dsimp only [q, F, N]
    field_simp [hT]
    dsimp [T, A, B]
    ring
  have himag :
      (s ^ 2 + d * s - q + a) * B s +
        (s ^ 2 + e * s - q + b) * A s = 0 := by
    dsimp only [q, N]
    field_simp [hT]
    dsimp [T, A, B]
    ring
  let z : ℂ := ⟨s, y⟩
  refine ⟨z, hspos, ?_⟩
  unfold edp079ZieglerPencil
  apply Complex.ext
  · simp [z, pow_two, Complex.mul_re, Complex.mul_im]
    simp only [← pow_two, hy]
    dsimp [a, b, d, e, A, B] at hreal
    rw [hFs] at hreal
    norm_num at hreal
    nlinarith [hreal]
  · simp [z, pow_two, Complex.mul_re, Complex.mul_im]
    simp only [← pow_two, hy]
    dsimp [a, b, d, e, A, B] at himag
    have hi0 := congrArg (fun r : ℝ => y * r) himag
    nlinarith [hi0]

/-- The same projected physical pencil is stable at ν=0 and unstable at
ν=1/10, with κ fixed at 6500. -/
theorem edp079_ziegler_physical_damping_destabilizes :
    (∀ z : ℂ, 0 ≤ z.re → edp079ZieglerPhysicalPencil 0 z ≠ 0) ∧
      ∃ z : ℂ, 0 < z.re ∧ edp079ZieglerPhysicalPencil (1 / 10) z = 0 := by
  constructor
  · intro z hz h
    have hid := edp079_ziegler_physical_pencil_identity 0 z
    rw [h, zero_mul] at hid
    exact edp079_ziegler_zero_viscosity_stable z hz hid.symm
  · obtain ⟨z, hz, h⟩ := edp079_ziegler_positive_viscosity_unstable
    refine ⟨z, hz, ?_⟩
    have hid := edp079_ziegler_physical_pencil_identity (1 / 10) z
    rw [h] at hid
    exact (mul_eq_zero.mp hid).resolve_right (by norm_num)

#print axioms edp079_ziegler_physical_pencil_identity
#print axioms edp079_ziegler_zero_viscosity_stable
#print axioms edp079_ziegler_positive_viscosity_unstable
#print axioms edp079_ziegler_physical_damping_destabilizes

end EDP079

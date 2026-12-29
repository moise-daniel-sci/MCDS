module

public import MCDS.EDP079ComplexPhaseP10

@[expose] public section

open InnerProductSpace MeasureTheory
open scoped InnerProductSpace

namespace EDP079

local instance (L : ℝ) (hL : 0 < L) :
    CompleteSpace (edp079H02CurvatureCompletion hL) :=
  edp079H02_curvatureCompletion_complete hL

/-- Exact energy balance on the weak phase graph. No sign assumptions on
the inertia or damping coefficients are needed for this identity. -/
theorem edp079_transport_phase_energy_identity {L : ℝ} (hL : 0 < L)
    (ε c κ ρ γ ν : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (x q : edp079H02CurvatureCompletion hL × edp079P9SpatialLp L)
    (hgraph : (x, q) ∈ edp079TransportPhaseGraph hL ε c κ ρ γ ν p w) :
    edp079CompletedTangentForm hL ε c p w q.1 x.1 +
        ρ * ⟪q.2, x.2⟫_ℝ =
      -κ * ⟪edp079H02CurvatureCompletionToSlopeLp hL x.1, x.2⟫_ℝ -
        ν * ‖edp079H02CurvatureCompletionToSlopeLp hL q.1‖ ^ 2 -
        γ * ‖x.2‖ ^ 2 := by
  obtain ⟨v, hv, hq, hbalance⟩ := hgraph
  have h := hbalance v
  change ρ * ⟪q.2, edp079H02CurvatureCompletionToValueLp hL v⟫_ℝ =
    -(edp079CompletedTangentForm hL ε c p w x.1 v +
      edp079CompletedTransportForm hL κ x.1 v +
      ν * ⟪edp079H02CurvatureCompletionToSlopeLp hL v,
        edp079H02CurvatureCompletionToSlopeLp hL v⟫_ℝ +
      γ * ⟪x.2, edp079H02CurvatureCompletionToValueLp hL v⟫_ℝ) at h
  rw [← hv, edp079_completed_transport_form_apply, ← hv,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  have hsym : edp079CompletedTangentForm hL ε c p w v x.1 =
      edp079CompletedTangentForm hL ε c p w x.1 v := by
    simp only [edp079_completed_tangent_form_apply, real_inner_comm]
  rw [hq, hsym]
  linarith

/-- Shifted energy inequality with the explicit coercivity and inertia
dependence. The nonnegative damping assumptions are the same as for the
coercive real pencil. -/
theorem edp079_transport_phase_shifted_energy_le {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ γ ν : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε)
    (hρ : 0 < ρ) (hγ : 0 ≤ γ) (hν : 0 ≤ ν)
    (x q : edp079H02CurvatureCompletion hL × edp079P9SpatialLp L)
    (hgraph : (x, q) ∈ edp079TransportPhaseGraph hL ε c κ ρ γ ν p w) :
    edp079CompletedTangentForm hL ε c p w q.1 x.1 +
        ρ * ⟪q.2, x.2⟫_ℝ ≤
      (|κ| * L * ((ε - 3 * c * P ^ 2)⁻¹ + ρ⁻¹)) *
        (edp079CompletedTangentForm hL ε c p w x.1 x.1 + ρ * ‖x.2‖ ^ 2) := by
  let α := ε - 3 * c * P ^ 2
  let C := |κ| * L
  let B := edp079CompletedTangentForm hL ε c p w x.1 x.1
  let a := ‖x.1‖
  let b := ‖x.2‖
  have hα : 0 < α := sub_pos.mpr hsmall
  have hC : 0 ≤ C := mul_nonneg (abs_nonneg κ) hL.le
  have hB : α * a ^ 2 ≤ B := by
    have h := edp079_completed_tangent_form_lower_bound hL ε c P p w hc hp x.1
    change (ε - 3 * c * P ^ 2) * ‖x.1‖ ^ 2 ≤
      edp079CompletedTangentForm hL ε c p w x.1 x.1
    simpa only [pow_two, mul_assoc] using h
  have hB0 : 0 ≤ B := le_trans (by positivity) hB
  have ha : a ^ 2 ≤ α⁻¹ * B := by
    have h := mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr hα.le)
    rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul] at h
    exact h
  have hb : b ^ 2 = ρ⁻¹ * (ρ * b ^ 2) := by
    rw [← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul]
  have hcross : -κ * ⟪edp079H02CurvatureCompletionToSlopeLp hL x.1, x.2⟫_ℝ ≤
      C * a * b := by
    calc
      _ ≤ |κ * ⟪edp079H02CurvatureCompletionToSlopeLp hL x.1, x.2⟫_ℝ| := by
        have h := neg_le_abs (κ *
          ⟪edp079H02CurvatureCompletionToSlopeLp hL x.1, x.2⟫_ℝ)
        simpa using h
      _ = |κ| * |⟪edp079H02CurvatureCompletionToSlopeLp hL x.1, x.2⟫_ℝ| :=
        abs_mul _ _
      _ ≤ |κ| * (‖edp079H02CurvatureCompletionToSlopeLp hL x.1‖ * b) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg κ)
      _ ≤ C * a * b := by
        have h := edp079H02_curvatureCompletionToSlopeLp_norm_bound hL x.1
        have h' := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h (norm_nonneg x.2)) (abs_nonneg κ)
        change |κ| * (‖edp079H02CurvatureCompletionToSlopeLp hL x.1‖ * b) ≤
          (|κ| * L) * ‖x.1‖ * b
        simpa only [mul_assoc] using h'
  have hsquares : a * b ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have hsum : a * b ≤ (α⁻¹ + ρ⁻¹) * (B + ρ * b ^ 2) := by
    have h₁ : 0 ≤ α⁻¹ * (ρ * b ^ 2) := by positivity
    have h₂ : 0 ≤ ρ⁻¹ * B := mul_nonneg (inv_nonneg.mpr hρ.le) hB0
    rw [hb] at hsquares
    nlinarith
  have hbound := mul_le_mul_of_nonneg_left hsum hC
  have henergy := edp079_transport_phase_energy_identity hL ε c κ ρ γ ν p w x q hgraph
  have hdν : 0 ≤ ν * ‖edp079H02CurvatureCompletionToSlopeLp hL q.1‖ ^ 2 :=
    mul_nonneg hν (sq_nonneg _)
  have hdγ : 0 ≤ γ * ‖x.2‖ ^ 2 := mul_nonneg hγ (sq_nonneg _)
  change _ ≤ (C * (α⁻¹ + ρ⁻¹)) * (B + ρ * b ^ 2)
  nlinarith

/-- The real part of the energy pairing on the real-imaginary realization. -/
theorem edp079_complex_transport_phase_shifted_energy_le {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ γ ν : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε)
    (hρ : 0 < ρ) (hγ : 0 ≤ γ) (hν : 0 ≤ ν)
    (x y q r : edp079H02CurvatureCompletion hL × edp079P9SpatialLp L)
    (hx : (x, q) ∈ edp079TransportPhaseGraph hL ε c κ ρ γ ν p w)
    (hy : (y, r) ∈ edp079TransportPhaseGraph hL ε c κ ρ γ ν p w) :
    (edp079CompletedTangentForm hL ε c p w q.1 x.1 + ρ * ⟪q.2, x.2⟫_ℝ) +
        (edp079CompletedTangentForm hL ε c p w r.1 y.1 + ρ * ⟪r.2, y.2⟫_ℝ) ≤
      (|κ| * L * ((ε - 3 * c * P ^ 2)⁻¹ + ρ⁻¹)) *
        ((edp079CompletedTangentForm hL ε c p w x.1 x.1 + ρ * ‖x.2‖ ^ 2) +
          (edp079CompletedTangentForm hL ε c p w y.1 y.1 + ρ * ‖y.2‖ ^ 2)) := by
  have hx' := edp079_transport_phase_shifted_energy_le hL ε c P κ ρ γ ν p w
    hc hp hsmall hρ hγ hν x q hx
  have hy' := edp079_transport_phase_shifted_energy_le hL ε c P κ ρ γ ν p w
    hc hp hsmall hρ hγ hν y r hy
  nlinarith

/-- The energy pairing on the curvature--velocity phase space. -/
noncomputable def edp079PhaseEnergyForm {L : ℝ} (hL : 0 < L)
    (ε c ρ : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L)) :
    LinearMap.BilinForm ℝ (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) where
  toFun x :=
    { toFun := fun y => edp079CompletedTangentForm hL ε c p w x.1 y.1 +
        ρ * ⟪x.2, y.2⟫_ℝ
      map_add' := by
        intro y z
        simp only [Prod.fst_add, Prod.snd_add, map_add, inner_add_right, mul_add]
        ring
      map_smul' := by
        intro a y
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul,
          real_inner_smul_right, smul_eq_mul, RingHom.id_apply]
        ring }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    change edp079CompletedTangentForm hL ε c p w (x + y).1 z.1 +
      ρ * ⟪(x + y).2, z.2⟫_ℝ =
        (edp079CompletedTangentForm hL ε c p w x.1 z.1 + ρ * ⟪x.2, z.2⟫_ℝ) +
        (edp079CompletedTangentForm hL ε c p w y.1 z.1 + ρ * ⟪y.2, z.2⟫_ℝ)
    simp only [Prod.fst_add, Prod.snd_add, map_add, add_apply, inner_add_left]
    ring
  map_smul' := by
    intro a x
    apply LinearMap.ext
    intro y
    change edp079CompletedTangentForm hL ε c p w (a • x).1 y.1 +
      ρ * ⟪(a • x).2, y.2⟫_ℝ =
        a * (edp079CompletedTangentForm hL ε c p w x.1 y.1 + ρ * ⟪x.2, y.2⟫_ℝ)
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_apply,
      real_inner_smul_left, smul_eq_mul]
    ring

theorem edp079_phase_energy_form_symm {L : ℝ} (hL : 0 < L)
    (ε c ρ : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (x y : edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) :
    edp079PhaseEnergyForm hL ε c ρ p w x y =
      edp079PhaseEnergyForm hL ε c ρ p w y x := by
  simp only [edp079PhaseEnergyForm, LinearMap.coe_mk, AddHom.coe_mk,
    edp079_completed_tangent_form_apply, real_inner_comm]

theorem edp079_phase_energy_nonneg {L : ℝ} (hL : 0 < L)
    (ε c P ρ : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε) (hρ : 0 < ρ)
    (x : edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) :
    0 ≤ edp079PhaseEnergyForm hL ε c ρ p w x x := by
  change 0 ≤ edp079CompletedTangentForm hL ε c p w x.1 x.1 + ρ * ⟪x.2, x.2⟫_ℝ
  rw [real_inner_self_eq_norm_sq]
  have h := edp079_completed_tangent_form_lower_bound hL ε c P p w hc hp x.1
  have hα : 0 < ε - 3 * c * P ^ 2 := sub_pos.mpr hsmall
  have hpos : 0 ≤ (ε - 3 * c * P ^ 2) * ‖x.1‖ * ‖x.1‖ := by positivity
  have hv : 0 ≤ ρ * ‖x.2‖ ^ 2 := by positivity
  linarith

/-- The norm induced by the positive definite energy form, not the
pre-existing maximum norm on the product. -/
noncomputable def edp079PhaseEnergyNorm {L : ℝ} (hL : 0 < L)
    (ε c ρ : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (x : edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) : ℝ :=
  Real.sqrt (edp079PhaseEnergyForm hL ε c ρ p w x x)

theorem edp079_phase_energy_cauchy_schwarz {L : ℝ} (hL : 0 < L)
    (ε c P ρ : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε) (hρ : 0 < ρ)
    (x y : edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) :
    |edp079PhaseEnergyForm hL ε c ρ p w x y| ≤
      edp079PhaseEnergyNorm hL ε c ρ p w x *
        edp079PhaseEnergyNorm hL ε c ρ p w y := by
  let B := edp079PhaseEnergyForm hL ε c ρ p w
  have hpos := edp079_phase_energy_nonneg hL ε c P ρ p w hc hp hsmall hρ
  have hsym : LinearMap.IsSymm B := ⟨fun x y =>
    edp079_phase_energy_form_symm hL ε c ρ p w x y⟩
  have hsq := B.apply_sq_le_of_symm hpos hsym x y
  have h := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (hpos x)] at h
  exact h

theorem edp079_phase_energy_norm_eq_zero_iff {L : ℝ} (hL : 0 < L)
    (ε c P ρ : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε) (hρ : 0 < ρ)
    (x : edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) :
    edp079PhaseEnergyNorm hL ε c ρ p w x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have hE : edp079PhaseEnergyForm hL ε c ρ p w x x = 0 := by
      have hsq := Real.sq_sqrt
        (edp079_phase_energy_nonneg hL ε c P ρ p w hc hp hsmall hρ x)
      change edp079PhaseEnergyNorm hL ε c ρ p w x ^ 2 = _ at hsq
      simpa [hx] using hsq.symm
    change edp079CompletedTangentForm hL ε c p w x.1 x.1 +
      ρ * ⟪x.2, x.2⟫_ℝ = 0 at hE
    rw [real_inner_self_eq_norm_sq] at hE
    have hco := edp079_completed_tangent_form_lower_bound hL ε c P p w hc hp x.1
    have hα : 0 < ε - 3 * c * P ^ 2 := sub_pos.mpr hsmall
    have hz : 0 ≤ (ε - 3 * c * P ^ 2) * ‖x.1‖ * ‖x.1‖ := by positivity
    have hv : 0 ≤ ρ * ‖x.2‖ ^ 2 := by positivity
    have hfirst : ‖x.1‖ = 0 := by
      by_contra h
      have hn : 0 < ‖x.1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
      have hpos := mul_pos (mul_pos hα hn) hn
      linarith
    have hsecond : ‖x.2‖ = 0 := by
      have : ρ * ‖x.2‖ ^ 2 = 0 := by linarith
      exact (sq_eq_zero_iff).mp ((mul_eq_zero.mp this).resolve_left hρ.ne')
    exact Prod.ext (norm_eq_zero.mp hfirst) (norm_eq_zero.mp hsecond)
  · rintro rfl
    simp [edp079PhaseEnergyNorm, edp079PhaseEnergyForm]

theorem edp079_phase_energy_norm_smul {L : ℝ} (hL : 0 < L)
    (ε c ρ a : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (x : edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) :
    edp079PhaseEnergyNorm hL ε c ρ p w (a • x) =
      |a| * edp079PhaseEnergyNorm hL ε c ρ p w x := by
  unfold edp079PhaseEnergyNorm
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

theorem edp079_phase_energy_norm_add_le {L : ℝ} (hL : 0 < L)
    (ε c P ρ : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε) (hρ : 0 < ρ)
    (x y : edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) :
    edp079PhaseEnergyNorm hL ε c ρ p w (x + y) ≤
      edp079PhaseEnergyNorm hL ε c ρ p w x + edp079PhaseEnergyNorm hL ε c ρ p w y := by
  let B := edp079PhaseEnergyForm hL ε c ρ p w
  let n := edp079PhaseEnergyNorm hL ε c ρ p w
  have hsq (z) : n z ^ 2 = B z z := Real.sq_sqrt
    (edp079_phase_energy_nonneg hL ε c P ρ p w hc hp hsmall hρ z)
  have hcs := (le_abs_self (B x y)).trans
    (edp079_phase_energy_cauchy_schwarz hL ε c P ρ p w hc hp hsmall hρ x y)
  have hsym : B y x = B x y := edp079_phase_energy_form_symm hL ε c ρ p w y x
  have hadd : B (x + y) (x + y) = B x x + B x y + B y x + B y y := by
    simp only [map_add, LinearMap.add_apply]
    ring
  have hn (z) : 0 ≤ n z := Real.sqrt_nonneg _
  change n (x + y) ≤ n x + n y
  nlinarith [hsq x, hsq y, hsq (x + y), hn x, hn y, hn (x + y)]

/-- The energy pairing of the residual uses the graph output itself;
no extension of the unbounded operator outside its domain is involved. -/
theorem edp079_phase_energy_residual_identity {L : ℝ} (hL : 0 < L)
    (ε c ρ s : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (x q : edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) :
    edp079PhaseEnergyForm hL ε c ρ p w (s • x - q) x =
      s * (edp079CompletedTangentForm hL ε c p w x.1 x.1 + ρ * ‖x.2‖ ^ 2) -
        (edp079CompletedTangentForm hL ε c p w q.1 x.1 + ρ * ⟪q.2, x.2⟫_ℝ) := by
  rw [map_sub, map_smul]
  change s * (edp079CompletedTangentForm hL ε c p w x.1 x.1 + ρ * ⟪x.2, x.2⟫_ℝ) -
    (edp079CompletedTangentForm hL ε c p w q.1 x.1 + ρ * ⟪q.2, x.2⟫_ℝ) = _
  rw [real_inner_self_eq_norm_sq]

/-- A priori real resolvent bound in the energy norm on the exact weak graph. -/
theorem edp079_transport_phase_real_resolvent_energy_bound {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ γ ν s : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε)
    (hρ : 0 < ρ) (hγ : 0 ≤ γ) (hν : 0 ≤ ν)
    (x q : edp079H02CurvatureCompletion hL × edp079P9SpatialLp L)
    (hgraph : (x, q) ∈ edp079TransportPhaseGraph hL ε c κ ρ γ ν p w) :
    (s - |κ| * L * ((ε - 3 * c * P ^ 2)⁻¹ + ρ⁻¹)) *
        edp079PhaseEnergyNorm hL ε c ρ p w x ≤
      edp079PhaseEnergyNorm hL ε c ρ p w (s • x - q) := by
  let B := edp079PhaseEnergyForm hL ε c ρ p w
  let n := edp079PhaseEnergyNorm hL ε c ρ p w x
  let m := edp079PhaseEnergyNorm hL ε c ρ p w (s • x - q)
  let ω := |κ| * L * ((ε - 3 * c * P ^ 2)⁻¹ + ρ⁻¹)
  have hn : 0 ≤ n := Real.sqrt_nonneg _
  have hsq : n ^ 2 = B x x := Real.sq_sqrt
    (edp079_phase_energy_nonneg hL ε c P ρ p w hc hp hsmall hρ x)
  have hd := edp079_transport_phase_shifted_energy_le hL ε c P κ ρ γ ν p w
    hc hp hsmall hρ hγ hν x q hgraph
  have hi := edp079_phase_energy_residual_identity hL ε c ρ s p w x q
  have hcs := (le_abs_self (B (s • x - q) x)).trans
    (edp079_phase_energy_cauchy_schwarz hL ε c P ρ p w
      hc hp hsmall hρ (s • x - q) x)
  have hlower : (s - ω) * n ^ 2 ≤ B (s • x - q) x := by
    have hE : B x x =
        edp079CompletedTangentForm hL ε c p w x.1 x.1 + ρ * ‖x.2‖ ^ 2 := by
      change _ + ρ * ⟪x.2, x.2⟫_ℝ = _
      rw [real_inner_self_eq_norm_sq]
    rw [hsq, hE]
    dsimp only [ω]
    linarith
  change (s - ω) * n ≤ m
  rcases eq_or_lt_of_le hn with hz | hnpos
  · rw [← hz, mul_zero]
    exact Real.sqrt_nonneg _
  · have h := hlower.trans hcs
    change (s - ω) * n ^ 2 ≤ m * n at h
    rw [pow_two, ← mul_assoc] at h
    exact (mul_le_mul_iff_left₀ hnpos).mp h

theorem edp079_transport_phase_real_resolvent_kernel_zero {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ γ ν s : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε)
    (hρ : 0 < ρ) (hγ : 0 ≤ γ) (hν : 0 ≤ ν)
    (hs : |κ| * L * ((ε - 3 * c * P ^ 2)⁻¹ + ρ⁻¹) < s)
    (x q : edp079H02CurvatureCompletion hL × edp079P9SpatialLp L)
    (hgraph : (x, q) ∈ edp079TransportPhaseGraph hL ε c κ ρ γ ν p w)
    (hzero : s • x - q = 0) : x = 0 := by
  have h := edp079_transport_phase_real_resolvent_energy_bound hL ε c P κ ρ γ ν s p w
    hc hp hsmall hρ hγ hν x q hgraph
  rw [hzero] at h
  have hnormzero : edp079PhaseEnergyNorm hL ε c ρ p w 0 = 0 := by
    simp [edp079PhaseEnergyNorm, edp079PhaseEnergyForm]
  rw [hnormzero] at h
  have hn : edp079PhaseEnergyNorm hL ε c ρ p w x = 0 := by
    have hnonneg : 0 ≤ edp079PhaseEnergyNorm hL ε c ρ p w x := Real.sqrt_nonneg _
    have hpositive := sub_pos.mpr hs
    nlinarith
  exact (edp079_phase_energy_norm_eq_zero_iff hL ε c P ρ p w
    hc hp hsmall hρ x).mp hn

/-- Subtraction preserves the exact weak graph, including the velocity lift. -/
theorem edp079_transport_phase_graph_sub {L : ℝ} (hL : 0 < L)
    (ε c κ ρ γ ν : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (x y q r : edp079H02CurvatureCompletion hL × edp079P9SpatialLp L)
    (hx : (x, q) ∈ edp079TransportPhaseGraph hL ε c κ ρ γ ν p w)
    (hy : (y, r) ∈ edp079TransportPhaseGraph hL ε c κ ρ γ ν p w) :
    (x - y, q - r) ∈ edp079TransportPhaseGraph hL ε c κ ρ γ ν p w := by
  obtain ⟨v, hv, hq, hbalance⟩ := hx
  obtain ⟨z, hz, hr, hbalance'⟩ := hy
  change x.2 = edp079H02CurvatureCompletionToValueLp hL v at hv
  change y.2 = edp079H02CurvatureCompletionToValueLp hL z at hz
  change q.1 = v at hq
  change r.1 = z at hr
  refine ⟨v - z, ?_, ?_, ?_⟩
  · simp only [Prod.snd_sub, map_sub, hv, hz]
  · simp only [Prod.fst_sub, hq, hr]
  · intro φ
    have h := hbalance φ
    have h' := hbalance' φ
    simp only [Prod.snd_sub, Prod.fst_sub, map_sub, sub_apply, inner_sub_left]
    linarith

/-- Equal real residuals on the graph imply equal states. -/
theorem edp079_transport_phase_real_resolvent_injective {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ γ ν s : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε)
    (hρ : 0 < ρ) (hγ : 0 ≤ γ) (hν : 0 ≤ ν)
    (hs : |κ| * L * ((ε - 3 * c * P ^ 2)⁻¹ + ρ⁻¹) < s)
    (x y q r : edp079H02CurvatureCompletion hL × edp079P9SpatialLp L)
    (hx : (x, q) ∈ edp079TransportPhaseGraph hL ε c κ ρ γ ν p w)
    (hy : (y, r) ∈ edp079TransportPhaseGraph hL ε c κ ρ γ ν p w)
    (heq : s • x - q = s • y - r) : x = y := by
  apply sub_eq_zero.mp
  apply edp079_transport_phase_real_resolvent_kernel_zero hL ε c P κ ρ γ ν s p w
    hc hp hsmall hρ hγ hν hs (x - y) (q - r)
    (edp079_transport_phase_graph_sub hL ε c κ ρ γ ν p w x y q r hx hy)
  rw [smul_sub]
  calc
    s • x - s • y - (q - r) = (s • x - q) - (s • y - r) := by abel
    _ = 0 := sub_eq_zero.mpr heq

/-- At a real parameter above the energy shift, both components of any
complex eigenpair vanish. The real-imaginary graph already provides the
required scalar embedding by setting the imaginary parameter to zero. -/
theorem edp079_transport_phase_real_eigenpair_zero {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ γ ν s : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε)
    (hρ : 0 < ρ) (hγ : 0 ≤ γ) (hν : 0 ≤ ν)
    (hs : |κ| * L * ((ε - 3 * c * P ^ 2)⁻¹ + ρ⁻¹) < s)
    (x : (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) ×
      (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L))
    (hx : edp079ComplexPhaseEigenpair hL ε c κ ρ γ ν s 0 p w x) : x = 0 := by
  have hx₁ : (x.1, s • x.1) ∈ edp079TransportPhaseGraph hL ε c κ ρ γ ν p w := by
    simpa only [zero_smul, sub_zero] using hx.1
  have hx₂ : (x.2, s • x.2) ∈ edp079TransportPhaseGraph hL ε c κ ρ γ ν p w := by
    simpa only [zero_smul, zero_add] using hx.2
  apply Prod.ext
  · exact edp079_transport_phase_real_resolvent_kernel_zero hL ε c P κ ρ γ ν s p w
      hc hp hsmall hρ hγ hν hs x.1 (s • x.1) hx₁ (sub_self _)
  · exact edp079_transport_phase_real_resolvent_kernel_zero hL ε c P κ ρ γ ν s p w
      hc hp hsmall hρ hγ hν hs x.2 (s • x.2) hx₂ (sub_self _)

/-- Fredholm's alternative selects the bijective pencil branch on the
real half-line above the energy shift. -/
theorem edp079_transport_phase_real_pencil_bijective {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ γ ν s : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε)
    (hρ : 0 < ρ) (hγ : 0 ≤ γ) (hν : 0 ≤ ν)
    (hs : |κ| * L * ((ε - 3 * c * P ^ 2)⁻¹ + ρ⁻¹) < s) :
    Function.Bijective (ContinuousLinearMap.id ℝ
      ((edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) ×
        (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L)) -
      edp079ComplexPairMap
        (-edp079TransportPhaseZeroInverse hL ε c P κ ρ γ ν p w hc hp hsmall) s 0) := by
  rcases edp079_complex_phase_fredholm_alternative
    hL ε c P κ ρ γ ν s 0 p w hc hp hsmall with he | hb
  · obtain ⟨x, hn, hx⟩ := he
    exact (hn (edp079_transport_phase_real_eigenpair_zero hL ε c P κ ρ γ ν s p w
      hc hp hsmall hρ hγ hν hs x hx)).elim
  · exact hb

/-- Restrict the certified pair resolvent to real forcing and take its
real component. No new inverse or domain is postulated. -/
noncomputable def edp079TransportPhaseRealResolvent {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ γ ν s : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε)
    (hρ : 0 < ρ) (hγ : 0 ≤ γ) (hν : 0 ≤ ν)
    (hs : |κ| * L * ((ε - 3 * c * P ^ 2)⁻¹ + ρ⁻¹) < s) :
    (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) →L[ℝ]
      (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) :=
  let E := edp079H02CurvatureCompletion hL × edp079P9SpatialLp L
  (ContinuousLinearMap.fst ℝ E E).comp
    ((edp079ComplexPairResolvent
      (edp079TransportPhaseZeroInverse hL ε c P κ ρ γ ν p w hc hp hsmall) s 0
      (edp079_transport_phase_real_pencil_bijective hL ε c P κ ρ γ ν s p w
        hc hp hsmall hρ hγ hν hs)).comp (ContinuousLinearMap.inl ℝ E E))

theorem edp079_transport_phase_real_resolvent_solves {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ γ ν s : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε)
    (hρ : 0 < ρ) (hγ : 0 ≤ γ) (hν : 0 ≤ ν)
    (hs : |κ| * L * ((ε - 3 * c * P ^ 2)⁻¹ + ρ⁻¹) < s)
    (f : edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) :
    let x := edp079TransportPhaseRealResolvent hL ε c P κ ρ γ ν s p w
      hc hp hsmall hρ hγ hν hs f
    (x, s • x - f) ∈ edp079TransportPhaseGraph hL ε c κ ρ γ ν p w := by
  have h := edp079_complex_phase_resolvent_solves hL ε c P κ ρ γ ν s 0 p w
    hc hp hsmall
    (edp079_transport_phase_real_pencil_bijective hL ε c P κ ρ γ ν s p w
      hc hp hsmall hρ hγ hν hs) (f, 0)
  simpa only [edp079TransportPhaseRealResolvent, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.inl_apply, zero_smul, sub_zero]
    using h.1

/-- Every real forcing has exactly one solution in the exact weak domain. -/
theorem edp079_transport_phase_real_resolvent_unique {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ γ ν s : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε)
    (hρ : 0 < ρ) (hγ : 0 ≤ γ) (hν : 0 ≤ ν)
    (hs : |κ| * L * ((ε - 3 * c * P ^ 2)⁻¹ + ρ⁻¹) < s)
    (f : edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) :
    ∃! x : edp079H02CurvatureCompletion hL × edp079P9SpatialLp L,
      (x, s • x - f) ∈ edp079TransportPhaseGraph hL ε c κ ρ γ ν p w := by
  let R := edp079TransportPhaseRealResolvent hL ε c P κ ρ γ ν s p w
    hc hp hsmall hρ hγ hν hs
  have hR := edp079_transport_phase_real_resolvent_solves hL ε c P κ ρ γ ν s p w
    hc hp hsmall hρ hγ hν hs f
  refine ⟨R f, hR, ?_⟩
  intro y hy
  exact edp079_transport_phase_real_resolvent_injective hL ε c P κ ρ γ ν s p w
    hc hp hsmall hρ hγ hν hs y (R f) (s • y - f) (s • R f - f)
    hy hR (by abel)

/-- The constructed real resolvent is also a left inverse on the graph domain. -/
theorem edp079_transport_phase_real_resolvent_left_inverse {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ γ ν s : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε)
    (hρ : 0 < ρ) (hγ : 0 ≤ γ) (hν : 0 ≤ ν)
    (hs : |κ| * L * ((ε - 3 * c * P ^ 2)⁻¹ + ρ⁻¹) < s)
    (x q : edp079H02CurvatureCompletion hL × edp079P9SpatialLp L)
    (hgraph : (x, q) ∈ edp079TransportPhaseGraph hL ε c κ ρ γ ν p w) :
    edp079TransportPhaseRealResolvent hL ε c P κ ρ γ ν s p w
      hc hp hsmall hρ hγ hν hs (s • x - q) = x := by
  let R := edp079TransportPhaseRealResolvent hL ε c P κ ρ γ ν s p w
    hc hp hsmall hρ hγ hν hs
  have hR := edp079_transport_phase_real_resolvent_solves hL ε c P κ ρ γ ν s p w
    hc hp hsmall hρ hγ hν hs (s • x - q)
  exact edp079_transport_phase_real_resolvent_injective hL ε c P κ ρ γ ν s p w
    hc hp hsmall hρ hγ hν hs (R (s • x - q)) x
    (s • R (s • x - q) - (s • x - q)) q hR hgraph (by abel)

/-- Energy operator bound for the inverse: the norm of every image is at
most the reciprocal real spectral gap times the norm of its forcing. -/
theorem edp079_transport_phase_real_resolvent_inverse_energy_bound {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ γ ν s : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε)
    (hρ : 0 < ρ) (hγ : 0 ≤ γ) (hν : 0 ≤ ν)
    (hs : |κ| * L * ((ε - 3 * c * P ^ 2)⁻¹ + ρ⁻¹) < s)
    (f : edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) :
    edp079PhaseEnergyNorm hL ε c ρ p w
        (edp079TransportPhaseRealResolvent hL ε c P κ ρ γ ν s p w
          hc hp hsmall hρ hγ hν hs f) ≤
      (s - |κ| * L * ((ε - 3 * c * P ^ 2)⁻¹ + ρ⁻¹))⁻¹ *
        edp079PhaseEnergyNorm hL ε c ρ p w f := by
  let R := edp079TransportPhaseRealResolvent hL ε c P κ ρ γ ν s p w
    hc hp hsmall hρ hγ hν hs
  have hR := edp079_transport_phase_real_resolvent_solves hL ε c P κ ρ γ ν s p w
    hc hp hsmall hρ hγ hν hs f
  have h := edp079_transport_phase_real_resolvent_energy_bound hL ε c P κ ρ γ ν s p w
    hc hp hsmall hρ hγ hν (R f) (s • R f - f) hR
  have heq : s • R f - (s • R f - f) = f := by abel
  rw [heq] at h
  have hdiv : edp079PhaseEnergyNorm hL ε c ρ p w (R f) ≤
      edp079PhaseEnergyNorm hL ε c ρ p w f /
        (s - |κ| * L * ((ε - 3 * c * P ^ 2)⁻¹ + ρ⁻¹)) :=
    (le_div_iff₀ (sub_pos.mpr hs)).2 (by simpa only [mul_comm] using h)
  simpa only [div_eq_mul_inv, mul_comm] using hdiv

#print axioms edp079_transport_phase_energy_identity
#print axioms edp079_transport_phase_shifted_energy_le
#print axioms edp079_complex_transport_phase_shifted_energy_le
#print axioms edp079_phase_energy_cauchy_schwarz
#print axioms edp079_phase_energy_norm_eq_zero_iff
#print axioms edp079_phase_energy_norm_smul
#print axioms edp079_phase_energy_norm_add_le
#print axioms edp079_phase_energy_residual_identity
#print axioms edp079_transport_phase_real_resolvent_energy_bound
#print axioms edp079_transport_phase_real_resolvent_kernel_zero
#print axioms edp079_transport_phase_graph_sub
#print axioms edp079_transport_phase_real_resolvent_injective
#print axioms edp079_transport_phase_real_eigenpair_zero
#print axioms edp079_transport_phase_real_pencil_bijective
#print axioms edp079TransportPhaseRealResolvent
#print axioms edp079_transport_phase_real_resolvent_solves
#print axioms edp079_transport_phase_real_resolvent_unique
#print axioms edp079_transport_phase_real_resolvent_left_inverse
#print axioms edp079_transport_phase_real_resolvent_inverse_energy_bound

end EDP079

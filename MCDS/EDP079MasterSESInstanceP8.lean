module

public import MCDS.EDP079SpectralRealizationP7
public import MCDS.EDP079GalerkinP6Uniqueness
public import MCDS.SpectralEvolutionSystem

@[expose] public section

open Filter Topology MeasureTheory SpectralEvolutionSystem
open scoped Real InnerProductSpace

namespace EDP079

/-- The Galerkin P2 bounds pass to the actual curvature and velocity slices
of a P4 modal limit, without assuming bounds on the limit itself. -/
theorem EDP079P4ModalLimit.energy_slice_bounds_of_P2
    {T L ρ ν γ ε κ c B K : ℝ} {hL : 0 < L}
    {F : EDP079SpectralEigenGalerkinFamily L} {a : ∀ n, EDP079GalerkinTrajectory n}
    {Vprime : ℝ → ℝ} {u₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField F a n (t,x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P4VelocityField F a n (t,x) ^ 2) ≤ K) :
    ∀ᵐ t ∂edp079P4SpaceMeasure T,
      (∫ x, v (t,x) ^ 2 ∂edp079P4SpaceMeasure L) ≤ K ∧
      (∫ x, w (t,x) ^ 2 ∂edp079P4SpaceMeasure L) ≤ B := by
  have hm n := edp079P3CurvatureField_memLp hL.le F a T (s n)
  have hw := (EDP079P4WeakLimit.of_strong hm M.curvature).slice_square_bound hm
    (fun n => (ae_restrict_mem (μ := volume) measurableSet_Icc).mono fun t ht => by
      simpa only [intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc]
        using hB (s n) t ht)
  have hv := M.velocity.slice_square_bound (fun n => edp079P4_velocity_mem F a T (s n))
    (fun n => (ae_restrict_mem (μ := volume) measurableSet_Icc).mono fun t ht => by
      simpa only [intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc]
        using hK (s n) t ht)
  exact hv.and hw

/-- P2 bounds and a P7 realization give modal energy representatives bounded
at every time, not merely almost everywhere. -/
theorem edp079P7_modal_representatives_bounded_of_P2
    {T L ρ ν γ ε κ c B K E₀ : ℝ} {hL : 0 < L}
    {F : EDP079SpectralEigenGalerkinFamily L} {a : ∀ n, EDP079GalerkinTrajectory n}
    {P Vprime : ℝ → ℝ} {u₀ u₁ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {s : ℕ → ℕ} {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (hT : 0 < T)
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ u₁ s u p w v q)
    (H : EDP079P7SpectralRealization F T ρ ν γ ε κ c Vprime P u₀ u₁ E₀ u p w v q)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField F a n (t,x) ^ 2) ≤ B)
    (hK : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P4VelocityField F a n (t,x) ^ 2) ≤ K) :
    ∃ A V : ℕ → ℝ → ℝ,
      (∀ k, AbsolutelyContinuousOnInterval (A k) 0 T ∧
        AbsolutelyContinuousOnInterval (V k) 0 T ∧
        A k 0 = (∫ x, u₀ x * (edp079P4Mode F k).phi x ∂edp079P4SpaceMeasure L) ∧
        V k 0 = (∫ x, u₁ x * (edp079P4Mode F k).phi x ∂edp079P4SpaceMeasure L)) ∧
      (∀ᵐ t ∂edp079P4SpaceMeasure T, ∀ k,
        edp079P7Coeff F u k t = A k t ∧ edp079P7Coeff F v k t = V k t) ∧
      (∀ k t, t ∈ Set.Ioo (0 : ℝ) T → HasDerivAt (A k) (V k t) t) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        Summable (fun k => V k t ^ 2) ∧ (∑' k, V k t ^ 2) ≤ K ∧
        Summable (fun k => F.eigenvalue k * A k t ^ 2) ∧
        (∑' k, F.eigenvalue k * A k t ^ 2) ≤ B := by
  obtain ⟨A, V, hreg, hae, henergy⟩ :=
    edp079P7_modal_representatives_energy_bounded F hT H
      (M.energy_slice_bounds_of_P2 hB hK)
  refine ⟨A, V, hreg, hae, ?_, henergy⟩
  exact edp079P7_modal_representatives_kinematics F a M hT A V
    (fun k => (hreg k).1) (fun k => (hreg k).2.1) hae

/-- Infinite-dimensional phase-space `SpectralEvolutionSystem` for PDE 079 on `ℕ × Bool`:
`(k, false)` encodes displacement `a_k` with stiffness weight `ε * λ_k`, and `(k, true)`
encodes velocity `b_k` with inertial weight `ρ`. -/
abbrev edp079SpectralSystem
    {L : ℝ} (F : EDP079SpectralEigenGalerkinFamily L) (ρ ε : ℝ) :
    SpectralEvolutionSystem where
  State := ℕ × Bool → ℝ
  Mode := ℕ × Bool
  amplitude X m := X m
  eigenvalue m := if m.2 then ρ else ε * F.eigenvalue m.1

/-- Modal phase-space state `t ↦ X(t)` extracted from a P7 realization. -/
noncomputable def edp079P7PhaseState
    {L : ℝ} (F : EDP079SpectralEigenGalerkinFamily L)
    (u v : ℝ × ℝ → ℝ) (t : ℝ) : ℕ × Bool → ℝ
  | (k, false) => edp079P7Coeff F u k t
  | (k, true)  => edp079P7Coeff F v k t

/-- Half-identity weight `ψ(x) = x / 2` turning `infSpectralQWeighted` on `edp079SpectralSystem`
into the physical mechanical energy `∑' k, (ρ / 2 * b_k^2 + ε * λ_k / 2 * a_k^2)`. -/
noncomputable def edp079HalfWeight (x : ℝ) : ℝ := x / 2

theorem edp079_infSpectralQWeighted_eq_phase_energy
    {L ρ ε : ℝ} (hρ : 0 ≤ ρ) (hε : 0 ≤ ε)
    (F : EDP079SpectralEigenGalerkinFamily L)
    (u v : ℝ × ℝ → ℝ) (t : ℝ)
    (h_kin : Summable (fun k : ℕ => ρ / 2 * edp079P7Coeff F v k t ^ 2))
    (h_bend : Summable (fun k : ℕ => ε * F.eigenvalue k / 2 * edp079P7Coeff F u k t ^ 2)) :
    infSpectralQWeighted (edp079SpectralSystem F ρ ε) edp079HalfWeight
      (edp079P7PhaseState F u v t) =
      (∑' k : ℕ, ρ / 2 * edp079P7Coeff F v k t ^ 2) +
      (∑' k : ℕ, ε * F.eigenvalue k / 2 * edp079P7Coeff F u k t ^ 2) := by
  unfold infSpectralQWeighted SpectralEvolutionSystem.modeEnergy
    SpectralEvolutionSystem.coeff SpectralEvolutionSystem.eig
    edp079SpectralSystem edp079HalfWeight
  dsimp only
  have h_sum_prod :
      Summable (fun m : ℕ × Bool =>
        ((if m.2 then ρ else ε * F.eigenvalue m.1) / 2) *
          (edp079P7PhaseState F u v t m) ^ 2) := by
    rw [summable_prod_of_nonneg]
    · refine ⟨fun k => Summable.of_finite, ?_⟩
      have h_eq :
          (fun k : ℕ => ∑' b : Bool,
            ((if b then ρ else ε * F.eigenvalue k) / 2) *
              (edp079P7PhaseState F u v t (k, b)) ^ 2) =
          (fun k : ℕ =>
            ρ / 2 * edp079P7Coeff F v k t ^ 2 +
            ε * F.eigenvalue k / 2 * edp079P7Coeff F u k t ^ 2) := by
        ext k
        rw [tsum_fintype]
        simp [edp079P7PhaseState]
      rw [h_eq]
      exact h_kin.add h_bend
    · intro ⟨k, b⟩
      cases b <;> dsimp [edp079P7PhaseState]
      · exact mul_nonneg (div_nonneg (mul_nonneg hε (F.eigenvalue_pos k).le) (by norm_num)) (sq_nonneg _)
      · exact mul_nonneg (div_nonneg hρ (by norm_num)) (sq_nonneg _)
  rw [h_sum_prod.tsum_prod]
  have h_sum_bool :
      ∀ k : ℕ,
        (∑' b : Bool,
          ((if b then ρ else ε * F.eigenvalue k) / 2) *
            (edp079P7PhaseState F u v t (k, b)) ^ 2) =
        ρ / 2 * edp079P7Coeff F v k t ^ 2 +
        ε * F.eigenvalue k / 2 * edp079P7Coeff F u k t ^ 2 := by
    intro k
    rw [tsum_fintype]
    simp [edp079P7PhaseState]
  simp_rw [h_sum_bool]
  exact h_kin.tsum_add h_bend

/-- A P7 realization identifies the infinite SES quadratic energy with the
physical kinetic and bending energies for almost every time. -/
theorem edp079P7_phase_energy_ae
    {T L ρ ν γ ε κ c E₀ : ℝ} {F : EDP079SpectralEigenGalerkinFamily L}
    {P Vprime : ℝ → ℝ} {u₀ v₀ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (hρ : 0 ≤ ρ) (hε : 0 ≤ ε)
    (hP7 : EDP079P7SpectralRealization F T ρ ν γ ε κ c Vprime P u₀ v₀ E₀ u p w v q) :
    ∀ᵐ t ∂edp079P4SpaceMeasure T,
      infSpectralQWeighted (edp079SpectralSystem F ρ ε) edp079HalfWeight
        (edp079P7PhaseState F u v t) =
        ρ / 2 * (∫ x, v (t, x) ^ 2 ∂edp079P4SpaceMeasure L) +
        ε / 2 * (∫ x, w (t, x) ^ 2 ∂edp079P4SpaceMeasure L) := by
  filter_upwards [hP7.parseval] with t ht
  have hkin : Summable (fun k : ℕ => ρ / 2 * edp079P7Coeff F v k t ^ 2) :=
    ht.1.summable.mul_left (ρ / 2)
  have hbend : Summable (fun k : ℕ => ε * F.eigenvalue k / 2 * edp079P7Coeff F u k t ^ 2) := by
    convert ht.2.1.summable.mul_left (ε / 2) using 1
    ext k
    ring
  rw [edp079_infSpectralQWeighted_eq_phase_energy hρ hε F u v t hkin hbend]
  have hs : (∑' k : ℕ, ρ / 2 * edp079P7Coeff F v k t ^ 2) =
      ρ / 2 * (∫ x, v (t, x) ^ 2 ∂edp079P4SpaceMeasure L) := by
    rw [tsum_mul_left, ht.1.tsum_eq]
  have hb : (∑' k : ℕ, ε * F.eigenvalue k / 2 * edp079P7Coeff F u k t ^ 2) =
      ε / 2 * (∫ x, w (t, x) ^ 2 ∂edp079P4SpaceMeasure L) := by
    calc
      _ = ∑' k : ℕ, (ε / 2) * (F.eigenvalue k * edp079P7Coeff F u k t ^ 2) := by
        congr 1
        ext k
        ring
      _ = _ := by rw [tsum_mul_left, ht.2.1.tsum_eq]
  rw [hs, hb]

/-- Weak / integrated energy inequality on `[0, T]` against nonnegative smooth test functions
vanishing at `T`, matching the regularity of P5/P7 weak solutions. -/
def IsWeakIntegratedSpectralTrajectory
    {S : SpectralEvolutionSystem} [Countable S.Mode]
    (ψ : ℝ → ℝ) (T : ℝ) (E₀ : ℝ) (D : ℝ → ℝ)
    (u : ℝ → S.State) : Prop :=
  ∀ η : EDP079P5EnergyTest T,
    (∫ t in (0 : ℝ)..T, (-η.eta' t) * infSpectralQWeighted S ψ (u t)) +
      (∫ t in (0 : ℝ)..T, η.eta t * D t) ≤
    η.eta 0 * E₀

/-- An integrated trajectory is insensitive to an isolated change of state,
whereas the pointwise infinite transport law is not. -/
theorem edp079_weak_integrated_does_not_imply_pointwise_transport
    {S : SpectralEvolutionSystem} [Countable S.Mode]
    (G : AbstractSpectralGenerator S) (ψ : ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (a b : S.State) (hne : infSpectralQWeighted S ψ a ≠ infSpectralQWeighted S ψ b) :
    ∃ X : ℝ → S.State,
      IsWeakIntegratedSpectralTrajectory ψ T (infSpectralQWeighted S ψ a) (fun _ => 0) X ∧
      ¬ InfIsSpectralTrajectory G ψ X := by
  classical
  let t₀ : ℝ := T / 2
  let X : ℝ → S.State := Function.update (fun _ => a) t₀ b
  refine ⟨X, ?_, ?_⟩
  · intro η
    have hQ : (∫ t in (0 : ℝ)..T, (-η.eta' t) * infSpectralQWeighted S ψ (X t)) =
        ∫ t in (0 : ℝ)..T, (-η.eta' t) * infSpectralQWeighted S ψ a := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [volume.ae_ne t₀] with t ht _
      simp [X, Function.update_of_ne ht]
    have hη : ContinuousOn η.eta' (Set.uIcc (0 : ℝ) T) := by
      simpa only [Set.uIcc_of_le hT] using η.hdc
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
      η.hc η.deriv hη.intervalIntegrable
    rw [hQ]
    simp only [mul_zero, intervalIntegral.integral_zero, add_zero,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_neg, hFTC, η.zero_T]
    simp
  · intro h
    have hQ : (fun t => infSpectralQWeighted S ψ (X t)) =
        Function.update (fun _ : ℝ => infSpectralQWeighted S ψ a) t₀
          (infSpectralQWeighted S ψ b) := by
      funext t
      by_cases ht : t = t₀
      · subst t
        simp [X]
      · simp [X, Function.update_of_ne ht]
    have hc := (h t₀).continuousAt
    rw [hQ, continuousAt_update_same] at hc
    exact hne (tendsto_nhds_unique tendsto_const_nhds hc)

private theorem weighted_modal_integrable {T L : ℝ} {e : ℝ → ℝ}
    (he : ContinuousOn e (Set.Icc 0 T))
    (f : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)) (g : ℝ → ℝ)
    (h : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      (∫ x, f (t, x) ^ 2 ∂edp079P4SpaceMeasure L) = g t) :
    Integrable (fun t => e t * g t) (edp079P4SpaceMeasure T) := by
  have hf := (Lp.memLp f).integrable_sq
  have hp : Integrable (fun z : ℝ × ℝ => e z.1 * f z ^ 2)
      ((edp079P4SpaceMeasure T).prod (edp079P4SpaceMeasure L)) := by
    change Integrable (fun z : ℝ × ℝ => e z.1 * f z ^ 2) (edp079P3SpacetimeMeasure T L)
    exact ((edp079P4_interval_memLp he ⊤).comp_fst (edp079P4SpaceMeasure L)).integrable_mul
      (memLp_one_iff_integrable.2 hf)
  have hi := hp.integral_prod_left
  apply hi.congr
  filter_upwards [h] with t ht
  rw [integral_const_mul, ht]

/-- P7 implies the integrated SES quadratic energy inequality with the
nonquadratic energy and signed transport terms retained explicitly. -/
theorem edp079P7_ses_corrected_energy_inequality
    {T L ρ ν γ ε κ c E₀ : ℝ} {F : EDP079SpectralEigenGalerkinFamily L}
    {P Vprime : ℝ → ℝ} {u₀ v₀ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (hT : 0 ≤ T) (hρ : 0 ≤ ρ) (hε : 0 ≤ ε)
    (hP7 : EDP079P7SpectralRealization F T ρ ν γ ε κ c Vprime P u₀ v₀ E₀ u p w v q)
    (η : EDP079P5EnergyTest T) :
    (∫ t in (0 : ℝ)..T, (-η.eta' t) *
      infSpectralQWeighted (edp079SpectralSystem F ρ ε) edp079HalfWeight
        (edp079P7PhaseState F u v t)) +
      c / 2 * edp079P5Pair (edp079P3SpacetimeMeasure T L)
        (fun z => -η.eta' z.1) (fun z => p z ^ 2 * w z ^ 2) +
      edp079P5Pair (edp079P3SpacetimeMeasure T L)
        (fun z => -η.eta' z.1) (fun z => P (u z)) +
      (ν * (∫ t, η.eta t * ∑' i, edp079P7ViscousCoeff F q i t ^ 2 ∂edp079P4SpaceMeasure T) +
        γ * (∫ t, η.eta t * ∑' k, edp079P7Coeff F v k t ^ 2 ∂edp079P4SpaceMeasure T) +
        κ * edp079P5Pair (edp079P3SpacetimeMeasure T L)
          (fun z => η.eta z.1) (fun z => p z * v z)) ≤ η.eta 0 * E₀ := by
  let kv : ℝ → ℝ := fun t => ∑' k, edp079P7Coeff F v k t ^ 2
  let kw : ℝ → ℝ := fun t => ∑' k, F.eigenvalue k * edp079P7Coeff F u k t ^ 2
  have hv : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      (∫ x, v (t, x) ^ 2 ∂edp079P4SpaceMeasure L) = kv t := by
    filter_upwards [hP7.parseval] with t ht
    exact ht.1.tsum_eq.symm
  have hw : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      (∫ x, w (t, x) ^ 2 ∂edp079P4SpaceMeasure L) = kw t := by
    filter_upwards [hP7.parseval] with t ht
    exact ht.2.1.tsum_eq.symm
  have hiv : Integrable (fun t => -η.eta' t * kv t) (edp079P4SpaceMeasure T) := by
    simpa only [Pi.neg_apply] using weighted_modal_integrable η.hdc.neg v kv hv
  have hiw : Integrable (fun t => -η.eta' t * kw t) (edp079P4SpaceMeasure T) := by
    simpa only [Pi.neg_apply] using weighted_modal_integrable η.hdc.neg w kw hw
  have henergy :
      (∫ t in (0 : ℝ)..T, (-η.eta' t) *
        infSpectralQWeighted (edp079SpectralSystem F ρ ε) edp079HalfWeight
          (edp079P7PhaseState F u v t)) =
      ρ / 2 * (∫ t, -η.eta' t * kv t ∂edp079P4SpaceMeasure T) +
      ε / 2 * (∫ t, -η.eta' t * kw t ∂edp079P4SpaceMeasure T) := by
    rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
    change (∫ t, -η.eta' t *
      infSpectralQWeighted (edp079SpectralSystem F ρ ε) edp079HalfWeight
        (edp079P7PhaseState F u v t) ∂edp079P4SpaceMeasure T) = _
    have hae : (fun t => -η.eta' t *
        infSpectralQWeighted (edp079SpectralSystem F ρ ε) edp079HalfWeight
          (edp079P7PhaseState F u v t)) =ᵐ[edp079P4SpaceMeasure T]
        fun t => (ρ / 2) * (-η.eta' t * kv t) +
          (ε / 2) * (-η.eta' t * kw t) := by
      filter_upwards [edp079P7_phase_energy_ae hρ hε hP7, hv, hw] with t ht htv htw
      rw [ht, htv, htw]
      ring
    rw [integral_congr_ae hae, integral_add (hiv.const_mul (ρ / 2)) (hiw.const_mul (ε / 2)),
      integral_const_mul, integral_const_mul]
  rw [henergy]
  exact hP7.inequality η

/-- Modal viscous plus damping dissipation in the quadratic regime. -/
noncomputable def edp079P7QuadraticDissipation {T L : ℝ}
    (F : EDP079SpectralEigenGalerkinFamily L) (ν γ : ℝ)
    (v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)) (t : ℝ) : ℝ :=
  ν * (∑' i, edp079P7ViscousCoeff F q i t ^ 2) +
    γ * (∑' k, edp079P7Coeff F v k t ^ 2)

theorem edp079P7_quadraticDissipation_nonneg {T L : ℝ}
    (F : EDP079SpectralEigenGalerkinFamily L) {ν γ : ℝ}
    (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)) (t : ℝ) :
    0 ≤ edp079P7QuadraticDissipation F ν γ v q t := by
  exact add_nonneg (mul_nonneg hν (tsum_nonneg fun _ => sq_nonneg _))
    (mul_nonneg hγ (tsum_nonneg fun _ => sq_nonneg _))

/-- Nonquadratic contribution to the spatial energy at a fixed time. -/
noncomputable def edp079P7EnergyCorrection {T L : ℝ}
    (c : ℝ) (P : ℝ → ℝ)
    (u p w : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)) (t : ℝ) : ℝ :=
  c / 2 * (∫ x, p (t, x) ^ 2 * w (t, x) ^ 2 ∂edp079P4SpaceMeasure L) +
    ∫ x, P (u (t, x)) ∂edp079P4SpaceMeasure L

/-- Signed transport work; it is not assumed to be dissipative. -/
noncomputable def edp079P7TransportWork {T L : ℝ} (κ : ℝ)
    (p v : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)) (t : ℝ) : ℝ :=
  κ * (∫ x, p (t, x) * v (t, x) ∂edp079P4SpaceMeasure L)

/-- Integrated spectral energy inequality including nonlinear energy and signed work. -/
def EDP079P7FullIntegratedEnergy {T L : ℝ}
    (F : EDP079SpectralEigenGalerkinFamily L) (ρ ν γ ε κ c E₀ : ℝ)
    (P : ℝ → ℝ) (u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)) : Prop :=
  ∀ η : EDP079P5EnergyTest T,
    (∫ t in (0 : ℝ)..T, (-η.eta' t) *
      (infSpectralQWeighted (edp079SpectralSystem F ρ ε) edp079HalfWeight
        (edp079P7PhaseState F u v t) + edp079P7EnergyCorrection c P u p w t)) +
      (∫ t in (0 : ℝ)..T, η.eta t *
        (edp079P7QuadraticDissipation F ν γ v q t + edp079P7TransportWork κ p v t)) ≤
      η.eta 0 * E₀

private theorem weighted_slice_integrable {T L : ℝ} {e : ℝ → ℝ}
    (he : ContinuousOn e (Set.Icc 0 T)) {f : ℝ × ℝ → ℝ}
    (hf : Integrable f (edp079P3SpacetimeMeasure T L)) :
    Integrable (fun t => e t * (∫ x, f (t, x) ∂edp079P4SpaceMeasure L))
      (edp079P4SpaceMeasure T) := by
  have hw : Integrable (fun z : ℝ × ℝ => e z.1 * f z)
      ((edp079P4SpaceMeasure T).prod (edp079P4SpaceMeasure L)) := by
    change Integrable (fun z : ℝ × ℝ => e z.1 * f z) (edp079P3SpacetimeMeasure T L)
    exact ((edp079P4_interval_memLp he ⊤).comp_fst (edp079P4SpaceMeasure L)).integrable_mul
      (memLp_one_iff_integrable.2 hf)
  simpa only [integral_const_mul] using hw.integral_prod_left

/-- P7 gives the integrated energy law with the full nonlinear energy and
the signed transport work, provided both nonlinear energy densities are integrable. -/
theorem edp079P7_full_integrated_energy_inequality
    {T L ρ ν γ ε κ c E₀ : ℝ} {F : EDP079SpectralEigenGalerkinFamily L}
    {P Vprime : ℝ → ℝ} {u₀ v₀ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (hT : 0 ≤ T) (hρ : 0 ≤ ρ) (hε : 0 ≤ ε)
    (hP7 : EDP079P7SpectralRealization F T ρ ν γ ε κ c Vprime P u₀ v₀ E₀ u p w v q)
    (hind : Integrable (fun z => p z ^ 2 * w z ^ 2) (edp079P3SpacetimeMeasure T L))
    (hpot : Integrable (fun z => P (u z)) (edp079P3SpacetimeMeasure T L))
    (η : EDP079P5EnergyTest T) :
    (∫ t in (0 : ℝ)..T, (-η.eta' t) *
      (infSpectralQWeighted (edp079SpectralSystem F ρ ε) edp079HalfWeight
        (edp079P7PhaseState F u v t) + edp079P7EnergyCorrection c P u p w t)) +
      (∫ t in (0 : ℝ)..T, η.eta t *
        (edp079P7QuadraticDissipation F ν γ v q t + edp079P7TransportWork κ p v t)) ≤
      η.eta 0 * E₀ := by
  let kv : ℝ → ℝ := fun t => ∑' k, edp079P7Coeff F v k t ^ 2
  let kw : ℝ → ℝ := fun t => ∑' k, F.eigenvalue k * edp079P7Coeff F u k t ^ 2
  let kq : ℝ → ℝ := fun t => ∑' i, edp079P7ViscousCoeff F q i t ^ 2
  have hv : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      (∫ x, v (t, x) ^ 2 ∂edp079P4SpaceMeasure L) = kv t := by
    filter_upwards [hP7.parseval] with t ht
    exact ht.1.tsum_eq.symm
  have hw : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      (∫ x, w (t, x) ^ 2 ∂edp079P4SpaceMeasure L) = kw t := by
    filter_upwards [hP7.parseval] with t ht
    exact ht.2.1.tsum_eq.symm
  have hq : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      (∫ x, q (t, x) ^ 2 ∂edp079P4SpaceMeasure L) = kq t := by
    filter_upwards [hP7.parseval] with t ht
    exact ht.2.2.tsum_eq.symm
  have hiv := weighted_modal_integrable η.hdc.neg v kv hv
  have hiw := weighted_modal_integrable η.hdc.neg w kw hw
  have hdv := weighted_modal_integrable η.hc v kv hv
  have hdq := weighted_modal_integrable η.hc q kq hq
  have hit := weighted_slice_integrable η.hdc.neg hind
  have hip := weighted_slice_integrable η.hdc.neg hpot
  simp only [Pi.neg_apply] at hiv hiw hit hip
  have hpv : Integrable (fun z => p z * v z) (edp079P3SpacetimeMeasure T L) :=
    (Lp.memLp p).integrable_mul (Lp.memLp v)
  have hid := weighted_slice_integrable η.hc hpv
  have heq : (fun t => -η.eta' t *
      (infSpectralQWeighted (edp079SpectralSystem F ρ ε) edp079HalfWeight
        (edp079P7PhaseState F u v t) + edp079P7EnergyCorrection c P u p w t)) =ᵐ[edp079P4SpaceMeasure T]
      fun t => ρ / 2 * (-η.eta' t * kv t) + ε / 2 * (-η.eta' t * kw t) +
        c / 2 * (-η.eta' t * (∫ x, p (t,x) ^ 2 * w (t,x) ^ 2 ∂edp079P4SpaceMeasure L)) +
        -η.eta' t * (∫ x, P (u (t,x)) ∂edp079P4SpaceMeasure L) := by
    filter_upwards [edp079P7_phase_energy_ae hρ hε hP7, hv, hw] with t ht hv' hw'
    rw [ht, hv', hw']
    dsimp [edp079P7EnergyCorrection]
    ring
  have hdEq : (fun t => η.eta t *
      (edp079P7QuadraticDissipation F ν γ v q t + edp079P7TransportWork κ p v t)) =
      fun t => ν * (η.eta t * kq t) + γ * (η.eta t * kv t) +
        κ * (η.eta t * (∫ x, p (t,x) * v (t,x) ∂edp079P4SpaceMeasure L)) := by
    funext t
    dsimp [edp079P7QuadraticDissipation, edp079P7TransportWork, kv, kq]
    ring
  have h := edp079P7_ses_corrected_energy_inequality hT hρ hε hP7 η
  have hpi := edp079P4_time_weight_pair η.hdc.neg hind
  have hpp := edp079P4_time_weight_pair η.hdc.neg hpot
  simp only [Pi.neg_apply] at hpi hpp
  simp only [edp079P5Pair, hpi, hpp, edp079P4_time_weight_pair η.hc hpv] at h
  rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc] at h
  have hquadratic :
      (∫ t, -η.eta' t *
        infSpectralQWeighted (edp079SpectralSystem F ρ ε) edp079HalfWeight
          (edp079P7PhaseState F u v t) ∂edp079P4SpaceMeasure T) =
        ρ / 2 * (∫ t, -η.eta' t * kv t ∂edp079P4SpaceMeasure T) +
        ε / 2 * (∫ t, -η.eta' t * kw t ∂edp079P4SpaceMeasure T) := by
    have hae : (fun t => -η.eta' t *
        infSpectralQWeighted (edp079SpectralSystem F ρ ε) edp079HalfWeight
          (edp079P7PhaseState F u v t)) =ᵐ[edp079P4SpaceMeasure T]
        fun t => ρ / 2 * (-η.eta' t * kv t) + ε / 2 * (-η.eta' t * kw t) := by
      filter_upwards [edp079P7_phase_energy_ae hρ hε hP7, hv, hw] with t ht hv' hw'
      rw [ht, hv', hw']
      ring
    rw [integral_congr_ae hae,
      integral_add (hiv.const_mul (ρ / 2)) (hiw.const_mul (ε / 2)),
      integral_const_mul, integral_const_mul]
  rw [hquadratic] at h
  rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
  change (∫ t, _ ∂edp079P4SpaceMeasure T) + (∫ t, _ ∂edp079P4SpaceMeasure T) ≤ _
  have he1 := integral_add (((hiv.const_mul (ρ / 2)).add (hiw.const_mul (ε / 2))).add
    (hit.const_mul (c / 2))) hip
  have he2 := integral_add ((hiv.const_mul (ρ / 2)).add (hiw.const_mul (ε / 2)))
    (hit.const_mul (c / 2))
  have he3 := integral_add (hiv.const_mul (ρ / 2)) (hiw.const_mul (ε / 2))
  have hd1 := integral_add ((hdq.const_mul ν).add (hdv.const_mul γ)) (hid.const_mul κ)
  have hd2 := integral_add (hdq.const_mul ν) (hdv.const_mul γ)
  simp only [Pi.add_apply] at he1 he2 he3 hd1 hd2
  rw [integral_congr_ae heq, hdEq, he1, he2, he3, hd1, hd2]
  simp only [integral_const_mul]
  linarith

/-- The P4 curvature bound supplies the nonlinear integrability needed for
the full integrated spectral energy law. -/
theorem edp079P7_full_integrated_energy_of_modal_limit
    {T L ρ ν γ ε κ c B E₀ : ℝ} {F : EDP079SpectralEigenGalerkinFamily L}
    {P Vprime : ℝ → ℝ} {u₀ v₀ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    {a : ∀ n, EDP079GalerkinTrajectory n} {s : ℕ → ℕ}
    (hL : 0 < L) (hT : 0 ≤ T) (hρ : 0 ≤ ρ) (hε : 0 ≤ ε) (hP : Continuous P)
    (hB : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L, edp079P3CurvatureField F a n (t,x) ^ 2) ≤ B)
    (M : EDP079P4ModalLimit F a hL ρ ν γ ε κ c Vprime u₀ v₀ s u p w v q)
    (hP7 : EDP079P7SpectralRealization F T ρ ν γ ε κ c Vprime P u₀ v₀ E₀ u p w v q)
    (η : EDP079P5EnergyTest T) :
    (∫ t in (0 : ℝ)..T, (-η.eta' t) *
      (infSpectralQWeighted (edp079SpectralSystem F ρ ε) edp079HalfWeight
        (edp079P7PhaseState F u v t) + edp079P7EnergyCorrection c P u p w t)) +
      (∫ t in (0 : ℝ)..T, η.eta t *
        (edp079P7QuadraticDissipation F ν γ v q t + edp079P7TransportWork κ p v t)) ≤
      η.eta 0 * E₀ := by
  obtain ⟨hind, hpot⟩ := edp079P5_limit_energy_terms_integrable F a hL hP hB M
  exact edp079P7_full_integrated_energy_inequality hT hρ hε hP7 hind hpot η

/-- In the purely quadratic regime, P7 supplies the integrated SES trajectory
inequality rather than assuming it. -/
theorem edp079P7_quadratic_integrated_ses
    {T L ρ ν γ ε E₀ : ℝ} {F : EDP079SpectralEigenGalerkinFamily L}
    {Vprime : ℝ → ℝ} {u₀ v₀ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (hT : 0 ≤ T) (hρ : 0 ≤ ρ) (hε : 0 ≤ ε)
    (hP7 : EDP079P7SpectralRealization F T ρ ν γ ε 0 0 Vprime (fun _ => 0)
      u₀ v₀ E₀ u p w v q) :
    IsWeakIntegratedSpectralTrajectory (S := edp079SpectralSystem F ρ ε) edp079HalfWeight T E₀
      (edp079P7QuadraticDissipation F ν γ v q) (edp079P7PhaseState F u v) := by
  intro η
  let kv : ℝ → ℝ := fun t => ∑' k, edp079P7Coeff F v k t ^ 2
  let kq : ℝ → ℝ := fun t => ∑' i, edp079P7ViscousCoeff F q i t ^ 2
  have hv : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      (∫ x, v (t, x) ^ 2 ∂edp079P4SpaceMeasure L) = kv t := by
    filter_upwards [hP7.parseval] with t ht
    exact ht.1.tsum_eq.symm
  have hq : ∀ᵐ t ∂edp079P4SpaceMeasure T,
      (∫ x, q (t, x) ^ 2 ∂edp079P4SpaceMeasure L) = kq t := by
    filter_upwards [hP7.parseval] with t ht
    exact ht.2.2.tsum_eq.symm
  have hiv : Integrable (fun t => η.eta t * kv t) (edp079P4SpaceMeasure T) :=
    weighted_modal_integrable η.hc v kv hv
  have hiq : Integrable (fun t => η.eta t * kq t) (edp079P4SpaceMeasure T) :=
    weighted_modal_integrable η.hc q kq hq
  have hdis :
      (∫ t in (0 : ℝ)..T, η.eta t * edp079P7QuadraticDissipation F ν γ v q t) =
      ν * (∫ t, η.eta t * kq t ∂edp079P4SpaceMeasure T) +
      γ * (∫ t, η.eta t * kv t ∂edp079P4SpaceMeasure T) := by
    rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
    change (∫ t, η.eta t * edp079P7QuadraticDissipation F ν γ v q t
      ∂edp079P4SpaceMeasure T) = _
    have heq : (fun t => η.eta t * edp079P7QuadraticDissipation F ν γ v q t) =
      (fun t => ν * (η.eta t * kq t) + γ * (η.eta t * kv t)) := by
      funext t
      dsimp [edp079P7QuadraticDissipation, kv, kq]
      ring
    rw [heq, integral_add (hiq.const_mul ν) (hiv.const_mul γ),
      integral_const_mul, integral_const_mul]
  have h := edp079P7_ses_corrected_energy_inequality hT hρ hε hP7 η
  simp only [zero_div, zero_mul, mul_zero, add_zero, edp079P5Pair, integral_zero] at h
  rw [hdis]
  exact h

/-- Combined Master Theorem: pairs the pointwise differential `UniversalPDEMasterTheorem`
from `SpectralEvolutionSystem.lean` with its weak integrated energy counterpart on `[0, T]`
for systems whose trajectories satisfy integrated test-function inequalities rather than
everywhere `HasDerivAt`. -/
structure WeakIntegralPDEMasterTheorem : Prop where
  pointwise_master : UniversalPDEMasterTheorem.{0, 0, 0}
  weak_integrated_bound :
    ∀ {S : SpectralEvolutionSystem.{0, 0}} [Countable S.Mode]
      (ψ : ℝ → ℝ) (T E₀ : ℝ) (D : ℝ → ℝ) (u : ℝ → S.State),
      IsWeakIntegratedSpectralTrajectory ψ T E₀ D u →
      ∀ η : EDP079P5EnergyTest T,
        (∫ t in (0 : ℝ)..T, (-η.eta' t) * infSpectralQWeighted S ψ (u t)) +
          (∫ t in (0 : ℝ)..T, η.eta t * D t) ≤
        η.eta 0 * E₀

/-- Proof of the combined Master Theorem from `grand_universal_pde_law_theorem`. -/
theorem weak_integral_universal_pde_law_theorem :
    WeakIntegralPDEMasterTheorem where
  pointwise_master := grand_universal_pde_law_theorem.{0, 0, 0}
  weak_integrated_bound := fun _ _ _ _ _ h_weak η => h_weak η

/-- Any supplied P7 realization can be paired with the weak integral master theorem. -/
theorem edp079_master_ses_instance
    {T L ρ ν γ ε κ c E₀ : ℝ} {F : EDP079SpectralEigenGalerkinFamily L}
    {P Vprime : ℝ → ℝ} {u₀ v₀ : Lp ℝ 2 (edp079P4SpaceMeasure L)}
    {u p w v q : Lp ℝ 2 (edp079P3SpacetimeMeasure T L)}
    (hP7 : EDP079P7SpectralRealization F T ρ ν γ ε κ c Vprime P u₀ v₀ E₀ u p w v q) :
    WeakIntegralPDEMasterTheorem ∧
    EDP079P7SpectralRealization F T ρ ν γ ε κ c Vprime P u₀ v₀ E₀ u p w v q :=
  ⟨weak_integral_universal_pde_law_theorem, hP7⟩

#print axioms EDP079P4ModalLimit.energy_slice_bounds_of_P2
#print axioms edp079P7_modal_representatives_bounded_of_P2
#print axioms edp079P7_phase_energy_ae
#print axioms edp079_weak_integrated_does_not_imply_pointwise_transport
#print axioms edp079P7_ses_corrected_energy_inequality
#print axioms edp079P7_quadraticDissipation_nonneg
#print axioms edp079P7_full_integrated_energy_inequality
#print axioms edp079P7_full_integrated_energy_of_modal_limit
#print axioms edp079P7_quadratic_integrated_ses

end EDP079
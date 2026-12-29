module

public import MCDS.EDP079KelvinVoigtP9
public import MCDS.EDP079IntrinsicIndurationRegularityP9

@[expose] public section

open InnerProductSpace MeasureTheory
open scoped InnerProductSpace

namespace EDP079

/-- The spectral displacement test associated with a normalized velocity
test. The factor `k` converts velocity curvature to displacement rate. -/
noncomputable def edp079KelvinVoigtIndurationTest {L : ℝ} (hL : 0 < L)
    (k : ℝ) (w : edp079H02CurvatureCompletion hL) : SpectralPhaseSpace :=
  (edp079SpectralSynthesis hL).symm (WithLp.toLp 2 (k • w, 0))

/-- Weak forced Kelvin--Voigt dynamics with the quartic-energy differential.
The acceleration and the nonlinear term are combined in the weak identity;
an individual `L²` representative for the latter is not assumed. -/
def edp079KelvinVoigtIndurationGraph {L ε : ℝ} (hL : 0 < L)
    (k d e c : ℝ) (f : edp079P9SpatialLp L) :
    Set (EDP079ScaledPhysicalPhase hL × EDP079ScaledPhysicalPhase hL) :=
  {pq | ∃ z : edp079H02CurvatureCompletion hL,
    pq.1.snd = edp079H02CurvatureCompletionToValueLp hL z ∧
    pq.2.fst = k • z ∧
    ∀ w : edp079H02CurvatureCompletion hL,
      ⟪pq.2.snd, edp079H02CurvatureCompletionToValueLp hL w⟫_ℝ =
        ⟪f, edp079H02CurvatureCompletionToValueLp hL w⟫_ℝ -
        (k * ⟪pq.1.fst, w⟫_ℝ +
          d * ⟪edp079H02CurvatureCompletionToSlopeLp hL z,
            edp079H02CurvatureCompletionToSlopeLp hL w⟫_ℝ +
          e * ⟪edp079H02CurvatureCompletionToValueLp hL z,
            edp079H02CurvatureCompletionToValueLp hL w⟫_ℝ +
          edp079SpectralIndurationTestForce (ε := ε) hL c
            ((edp079SpectralSynthesis hL).symm pq.1)
            (edp079KelvinVoigtIndurationTest hL k w))}

theorem edp079_kelvin_voigt_induration_force_zero_coefficient
    {L ε : ℝ} (hL : 0 < L) (X : SpectralPhaseSpace) :
    edp079SpectralIndurationTestForce (ε := ε) hL 0 X = 0 := by
  apply norm_eq_zero.mp
  apply le_antisymm
  · simpa using edp079_spectral_induration_test_force_norm_le (ε := ε) hL 0 X
  · exact norm_nonneg _

/-- Without pumping or induration, the new weak graph is exactly the
previous linear Kelvin--Voigt graph. -/
theorem edp079_kelvin_voigt_induration_graph_zero_coefficient
    {L ε : ℝ} (hL : 0 < L) (k d e : ℝ) :
    edp079KelvinVoigtIndurationGraph (ε := ε) hL k d e 0 0 =
      edp079KelvinVoigtGraph hL k d e := by
  ext pq
  simp only [edp079KelvinVoigtIndurationGraph, edp079KelvinVoigtGraph,
    edp079_kelvin_voigt_induration_force_zero_coefficient, zero_apply,
    inner_zero_left, zero_sub, add_zero]

theorem edp079_kelvin_voigt_induration_force_zero_state
    {L ε : ℝ} (hL : 0 < L) (c : ℝ) :
    edp079SpectralIndurationTestForce (ε := ε) hL c 0 = 0 := by
  apply norm_eq_zero.mp
  apply le_antisymm
  · simpa using edp079_spectral_induration_test_force_norm_le (ε := ε) hL c 0
  · exact norm_nonneg _

/-- The nonlinear, unforced graph contains the zero equilibrium for any
induration coefficient. -/
theorem edp079_kelvin_voigt_induration_graph_zero
    {L ε : ℝ} (hL : 0 < L) (k d e c : ℝ) :
    ((0 : EDP079ScaledPhysicalPhase hL), 0) ∈
      edp079KelvinVoigtIndurationGraph (ε := ε) hL k d e c 0 := by
  refine ⟨0, ?_, ?_, ?_⟩ <;>
    simp [edp079_kelvin_voigt_induration_force_zero_state]

/-- Arbitrary spatial forcing gives an explicit acceleration at zero state,
including when the nonlinear coefficient is nonzero. -/
theorem edp079_kelvin_voigt_induration_graph_forced_zero_state
    {L ε : ℝ} (hL : 0 < L) (k d e c : ℝ) (f : edp079P9SpatialLp L) :
    ((0 : EDP079ScaledPhysicalPhase hL), WithLp.toLp 2 (0, f)) ∈
      edp079KelvinVoigtIndurationGraph (ε := ε) hL k d e c f := by
  refine ⟨0, ?_, ?_, ?_⟩ <;>
    simp [edp079_kelvin_voigt_induration_force_zero_state]

/-- The induration differential ignores the velocity coordinate of a test. -/
theorem edp079_kelvin_voigt_induration_force_kinematic
    {L ε : ℝ} (hL : 0 < L) (k c : ℝ)
    (X : SpectralPhaseSpace) (q : EDP079ScaledPhysicalPhase hL)
    (z : edp079H02CurvatureCompletion hL) (hq : q.fst = k • z) :
    edp079SpectralIndurationTestForce (ε := ε) hL c X
        ((edp079SpectralSynthesis hL).symm q) =
      edp079SpectralIndurationTestForce (ε := ε) hL c X
        (edp079KelvinVoigtIndurationTest hL k z) := by
  let S := edp079SpectralSynthesis hL
  let Y := S.symm q - edp079KelvinVoigtIndurationTest hL k z
  have hcurv : edp079SpectralCurvature (ε := ε) hL Y = 0 := by
    simp [Y, edp079SpectralCurvature, edp079KelvinVoigtIndurationTest,
      S, map_sub, hq]
  have hz : edp079SpectralIndurationTestForce (ε := ε) hL c X Y = 0 := by
    rw [edp079_spectral_induration_test_force_apply]
    exact edp079_spectral_induration_pairing_eq_zero_of_curvature_zero hL c X Y hcurv
  change edp079SpectralIndurationTestForce (ε := ε) hL c X
    (S.symm q - edp079KelvinVoigtIndurationTest hL k z) = 0 at hz
  rw [map_sub] at hz
  exact sub_eq_zero.mp hz

/-- The weak nonlinear graph has at most one acceleration at each state and
forcing, even when the induration force has no separate `L²` representative. -/
theorem edp079_kelvin_voigt_induration_graph_single_valued
    {L ε : ℝ} (hL : 0 < L) (k d e c : ℝ) (f : edp079P9SpatialLp L)
    {p q₁ q₂ : EDP079ScaledPhysicalPhase hL}
    (h₁ : (p, q₁) ∈ edp079KelvinVoigtIndurationGraph (ε := ε) hL k d e c f)
    (h₂ : (p, q₂) ∈ edp079KelvinVoigtIndurationGraph (ε := ε) hL k d e c f) :
    q₁ = q₂ := by
  obtain ⟨z₁, hv₁, hq₁, hf₁⟩ := h₁
  obtain ⟨z₂, hv₂, hq₂, hf₂⟩ := h₂
  have hz : z₁ = z₂ :=
    (edp079H02_curvatureCompletionToValueLp_injective hL) (hv₁.symm.trans hv₂)
  subst z₂
  have hfst : q₁.fst = q₂.fst := hq₁.trans hq₂.symm
  have hrange (w : edp079H02CurvatureCompletion hL) :
      ⟪q₁.snd - q₂.snd, edp079H02CurvatureCompletionToValueLp hL w⟫_ℝ = 0 := by
    rw [inner_sub_left, hf₁ w, hf₂ w, sub_self]
  have hcont : Continuous (fun y : edp079P9SpatialLp L => ⟪q₁.snd - q₂.snd, y⟫_ℝ) :=
    continuous_inner.comp (continuous_const.prodMk continuous_id)
  have hclosed : IsClosed {y : edp079P9SpatialLp L | ⟪q₁.snd - q₂.snd, y⟫_ℝ = 0} :=
    isClosed_eq hcont continuous_const
  have hforall (y : edp079P9SpatialLp L) : ⟪q₁.snd - q₂.snd, y⟫_ℝ = 0 :=
    (edp079H02_curvatureCompletionToValueLp_denseRange hL).induction_on y hclosed hrange
  have hsnd : q₁.snd = q₂.snd :=
    sub_eq_zero.mp (inner_self_eq_zero.mp (hforall (q₁.snd - q₂.snd)))
  apply WithLp.ofLp_injective 2
  exact Prod.ext hfst hsnd

/-- If the nonlinear weak force has an `L²` representative at a state,
then a linear graph element lifts to the forced nonlinear graph. -/
theorem edp079_kelvin_voigt_induration_graph_of_representative
    {L ε : ℝ} (hL : 0 < L) (k d e c : ℝ)
    {p q : EDP079ScaledPhysicalPhase hL} (f g : edp079P9SpatialLp L)
    (hlinear : (p, q) ∈ edp079KelvinVoigtGraph hL k d e)
    (hrep : ∀ w : edp079H02CurvatureCompletion hL,
      edp079SpectralIndurationTestForce (ε := ε) hL c
          ((edp079SpectralSynthesis hL).symm p)
          (edp079KelvinVoigtIndurationTest hL k w) =
        ⟪g, edp079H02CurvatureCompletionToValueLp hL w⟫_ℝ) :
    (p, q + WithLp.toLp 2 (0, f - g)) ∈
      edp079KelvinVoigtIndurationGraph (ε := ε) hL k d e c f := by
  obtain ⟨z, hv, hq, hform⟩ := hlinear
  refine ⟨z, hv, ?_, ?_⟩
  · change q.fst + 0 = k • z
    simpa using hq
  · intro w
    change ⟪q.snd + (f - g), edp079H02CurvatureCompletionToValueLp hL w⟫_ℝ = _
    rw [inner_add_left, inner_sub_left, hform w, hrep w]
    ring

/-- Conversely, if the cubic force has an `L²` representative, removing
the source and adding that representative recovers the linear graph. -/
theorem edp079_kelvin_voigt_linear_graph_of_induration_representative
    {L ε : ℝ} (hL : 0 < L) (k d e c : ℝ)
    {p q : EDP079ScaledPhysicalPhase hL} (f g : edp079P9SpatialLp L)
    (hgraph : (p, q) ∈ edp079KelvinVoigtIndurationGraph (ε := ε) hL k d e c f)
    (hrep : ∀ w : edp079H02CurvatureCompletion hL,
      edp079SpectralIndurationTestForce (ε := ε) hL c
          ((edp079SpectralSynthesis hL).symm p)
          (edp079KelvinVoigtIndurationTest hL k w) =
        ⟪g, edp079H02CurvatureCompletionToValueLp hL w⟫_ℝ) :
    (p, q + WithLp.toLp 2 (0, g - f)) ∈ edp079KelvinVoigtGraph hL k d e := by
  obtain ⟨z, hv, hq, hform⟩ := hgraph
  refine ⟨z, hv, ?_, ?_⟩
  · change q.fst + 0 = k • z
    simpa using hq
  · intro w
    change ⟪q.snd + (g - f), edp079H02CurvatureCompletionToValueLp hL w⟫_ℝ = _
    rw [inner_add_left, inner_sub_left, hform w, hrep w]
    ring

/-- Conditional continuous dependence for two nonlinear trajectories with
right derivatives and the same forcing. The `L²` representatives must
satisfy the displayed Lipschitz bound along the two trajectories; this is
not implied by the dual-space Lipschitz estimate. -/
theorem edp079_kelvin_voigt_induration_strong_stability
    {L ε : ℝ} (hL : 0 < L) {k d e c K : ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e)
    (P Q V W : ℝ → EDP079ScaledPhysicalPhase hL)
    (F G H : ℝ → edp079P9SpatialLp L) (a b t : ℝ)
    (hPc : ContinuousOn P (Set.Icc a b))
    (hQc : ContinuousOn Q (Set.Icc a b))
    (hP : ∀ s ∈ Set.Ico a b, HasDerivWithinAt P (V s) (Set.Ici s) s)
    (hQ : ∀ s ∈ Set.Ico a b, HasDerivWithinAt Q (W s) (Set.Ici s) s)
    (hgraphP : ∀ s ∈ Set.Ico a b,
      (P s, V s) ∈ edp079KelvinVoigtIndurationGraph (ε := ε) hL k d e c (F s))
    (hgraphQ : ∀ s ∈ Set.Ico a b,
      (Q s, W s) ∈ edp079KelvinVoigtIndurationGraph (ε := ε) hL k d e c (F s))
    (hrepP : ∀ s ∈ Set.Ico a b, ∀ w : edp079H02CurvatureCompletion hL,
      edp079SpectralIndurationTestForce (ε := ε) hL c ((edp079SpectralSynthesis hL).symm (P s))
        (edp079KelvinVoigtIndurationTest hL k w) =
      ⟪G s, edp079H02CurvatureCompletionToValueLp hL w⟫_ℝ)
    (hrepQ : ∀ s ∈ Set.Ico a b, ∀ w : edp079H02CurvatureCompletion hL,
      edp079SpectralIndurationTestForce (ε := ε) hL c ((edp079SpectralSynthesis hL).symm (Q s))
        (edp079KelvinVoigtIndurationTest hL k w) =
      ⟪H s, edp079H02CurvatureCompletionToValueLp hL w⟫_ℝ)
    (hLip : ∀ s ∈ Set.Ico a b, ‖G s - H s‖ ≤ K * ‖P s - Q s‖)
    (ht : t ∈ Set.Icc a b) :
    ‖P t - Q t‖ ^ 2 ≤ ‖P a - Q a‖ ^ 2 * Real.exp (2 * K * (t - a)) := by
  let D := fun s => P s - Q s
  let E := fun s => ‖D s‖ ^ 2
  let E' := fun s => 2 * ⟪D s, V s - W s⟫_ℝ
  have hderiv (s : ℝ) (hs : s ∈ Set.Ico a b) :
      HasDerivWithinAt E (E' s) (Set.Ici s) s := by
    simpa [E, E', D] using ((hP s hs).sub (hQ s hs)).norm_sq
  have hbound (s : ℝ) (hs : s ∈ Set.Ico a b) : E' s ≤ 2 * K * E s + 0 := by
    have h₁ := edp079_kelvin_voigt_linear_graph_of_induration_representative (ε := ε)
      hL k d e c (F s) (G s) (hgraphP s hs) (hrepP s hs)
    have h₂ := edp079_kelvin_voigt_linear_graph_of_induration_representative (ε := ε)
      hL k d e c (F s) (H s) (hgraphQ s hs) (hrepQ s hs)
    have hdiss := edp079_kelvin_voigt_graph_dissipative hL hd he
      (edp079_kelvin_voigt_graph_sub hL k d e h₁ h₂)
    have hwork : ⟪D s, V s - W s⟫_ℝ ≤ ‖D s‖ * ‖G s - H s‖ := by
      have hinner := abs_real_inner_le_norm (D s).snd (G s - H s)
      have hsnd := WithLp.norm_snd_le _ (D s)
      have hm := mul_le_mul_of_nonneg_right hsnd (norm_nonneg (G s - H s))
      change ⟪P s - Q s,
        (V s + WithLp.toLp 2 (0, G s - F s)) -
          (W s + WithLp.toLp 2 (0, H s - F s))⟫_ℝ ≤ 0 at hdiss
      have hJ (y : edp079P9SpatialLp L) :
          ⟪P s - Q s, WithLp.toLp 2 (0, y)⟫_ℝ = ⟪(P s - Q s).snd, y⟫_ℝ := by
        rw [WithLp.prod_inner_apply]
        simp
      rw [inner_sub_right, inner_add_right, inner_add_right, hJ, hJ] at hdiss
      have heq : ⟪(P s - Q s).snd, G s - F s⟫_ℝ -
          ⟪(P s - Q s).snd, H s - F s⟫_ℝ =
          ⟪(P s - Q s).snd, G s - H s⟫_ℝ := by
        simp only [inner_sub_right]
        ring
      change ⟪D s, V s - W s⟫_ℝ ≤ _
      change |⟪(P s - Q s).snd, G s - H s⟫_ℝ| ≤ _ at hinner
      change ‖(P s - Q s).snd‖ ≤ ‖D s‖ at hsnd
      have hder := inner_sub_right (𝕜 := ℝ) (P s - Q s) (V s) (W s)
      linarith [neg_le_abs ⟪(P s - Q s).snd, G s - H s⟫_ℝ]
    have hmul := mul_le_mul_of_nonneg_left (hLip s hs) (norm_nonneg (D s))
    change 2 * ⟪D s, V s - W s⟫_ℝ ≤ 2 * K * ‖D s‖ ^ 2 + 0
    nlinarith
  have hg := le_gronwallBound_of_liminf_deriv_right_le
    (f := E) (f' := E') (δ := E a) (K := 2 * K) (ε := 0) (a := a) (b := b)
    (by
      change ContinuousOn (fun s => ‖P s - Q s‖ ^ 2) (Set.Icc a b)
      exact ((continuous_id : Continuous (fun x : ℝ => x)).pow 2).comp_continuousOn
        (hPc.sub hQc).norm)
    (fun s hs r hr => (hderiv s hs).liminf_right_slope_le hr)
    (le_refl _) hbound t ht
  simpa [E, D, gronwallBound_ε0] using hg

/-- Exact nonlinear power identity for every pair in the weak graph. -/
theorem edp079_kelvin_voigt_induration_graph_power
    {L ε : ℝ} (hL : 0 < L) {k d e c : ℝ} {f : edp079P9SpatialLp L}
    {p q : EDP079ScaledPhysicalPhase hL}
    (h : (p, q) ∈ edp079KelvinVoigtIndurationGraph (ε := ε) hL k d e c f) :
    ∃ z : edp079H02CurvatureCompletion hL,
      p.snd = edp079H02CurvatureCompletionToValueLp hL z ∧
      ⟪p, q⟫_ℝ +
          edp079SpectralIndurationTestForce (ε := ε) hL c
            ((edp079SpectralSynthesis hL).symm p)
            ((edp079SpectralSynthesis hL).symm q) =
        ⟪f, p.snd⟫_ℝ -
          (d * ‖edp079H02CurvatureCompletionToSlopeLp hL z‖ ^ 2 +
            e * ‖p.snd‖ ^ 2) := by
  obtain ⟨z, hv, hq, hform⟩ := h
  refine ⟨z, hv, ?_⟩
  change ∀ w, ⟪q.snd, edp079H02CurvatureCompletionToValueLp hL w⟫_ℝ =
    ⟪f, edp079H02CurvatureCompletionToValueLp hL w⟫_ℝ -
      (k * ⟪(p.fst : edp079P9SpatialLp L), (w : edp079P9SpatialLp L)⟫_ℝ +
        d * ⟪edp079H02CurvatureCompletionToSlopeLp hL z,
          edp079H02CurvatureCompletionToSlopeLp hL w⟫_ℝ +
        e * ⟪edp079H02CurvatureCompletionToValueLp hL z,
          edp079H02CurvatureCompletionToValueLp hL w⟫_ℝ +
        edp079SpectralIndurationTestForce (ε := ε) hL c
          ((edp079SpectralSynthesis hL).symm p)
          (edp079KelvinVoigtIndurationTest hL k w)) at hform
  have hforce := edp079_kelvin_voigt_induration_force_kinematic (ε := ε)
    hL k c ((edp079SpectralSynthesis hL).symm p) q z hq
  rw [hforce, WithLp.prod_inner_apply]
  change ⟪p.fst, q.fst⟫_ℝ + ⟪p.snd, q.snd⟫_ℝ + _ = _
  rw [hq, hv]
  change ⟪(p.fst : edp079P9SpatialLp L), k • (z : edp079P9SpatialLp L)⟫_ℝ +
    ⟪edp079H02CurvatureCompletionToValueLp hL z, q.snd⟫_ℝ + _ = _
  rw [real_inner_smul_right,
    real_inner_comm q.snd (edp079H02CurvatureCompletionToValueLp hL z), hform z]
  simp only [real_inner_self_eq_norm_sq]
  ring

/-- Conditional energy balance at one time for a strongly differentiable
spectral trajectory satisfying the nonlinear weak graph. -/
theorem edp079_kelvin_voigt_induration_energy_hasDerivAt
    {L ε : ℝ} (hL : 0 < L) (k d e c : ℝ)
    (X : ℝ → SpectralPhaseSpace) (t : ℝ) (V : SpectralPhaseSpace)
    (f : edp079P9SpatialLp L) (z : edp079H02CurvatureCompletion hL)
    (hX : HasDerivAt X V t)
    (hv : (edp079SpectralSynthesis hL (X t)).snd =
      edp079H02CurvatureCompletionToValueLp hL z)
    (hgraph : (edp079SpectralSynthesis hL (X t), edp079SpectralSynthesis hL V) ∈
      edp079KelvinVoigtIndurationGraph (ε := ε) hL k d e c f) :
    HasDerivAt (fun s => edp079SpectralMechanicalEnergy (ε := ε) hL c (X s))
      (⟪f, (edp079SpectralSynthesis hL (X t)).snd⟫_ℝ -
        (d * ‖edp079H02CurvatureCompletionToSlopeLp hL z‖ ^ 2 +
          e * ‖(edp079SpectralSynthesis hL (X t)).snd‖ ^ 2)) t := by
  obtain ⟨z', hz', hpower⟩ :=
    edp079_kelvin_voigt_induration_graph_power hL hgraph
  have hz : z' = z :=
    (edp079H02_curvatureCompletionToValueLp_injective hL) (hz'.symm.trans hv)
  subst z'
  have henergy := edp079_spectral_mechanical_energy_hasDerivAt (ε := ε) hL c X t V hX
  have hsynthesis : ⟪edp079SpectralSynthesis hL (X t),
      edp079SpectralSynthesis hL V⟫_ℝ = ⟪X t, V⟫_ℝ := by
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
    have hadd := (edp079SpectralSynthesis hL).map_add (X t) V
    rw [← hadd]
    simp only [LinearIsometryEquiv.norm_map]
  simp only [LinearIsometryEquiv.symm_apply_apply] at hpower
  rw [← hsynthesis, hpower] at henergy
  exact henergy

/-- Integrated forced balance; strong differentiability and integrability of
the displayed power are hypotheses, not consequences of the weak graph. -/
theorem edp079_kelvin_voigt_induration_energy_integrated
    {L ε : ℝ} (hL : 0 < L) (k d e c : ℝ)
    (X V : ℝ → SpectralPhaseSpace) (F : ℝ → edp079P9SpatialLp L)
    (Z : ℝ → edp079H02CurvatureCompletion hL) (a b : ℝ)
    (hX : ∀ t ∈ Set.uIcc a b, HasDerivAt X (V t) t)
    (hv : ∀ t ∈ Set.uIcc a b, (edp079SpectralSynthesis hL (X t)).snd =
      edp079H02CurvatureCompletionToValueLp hL (Z t))
    (hgraph : ∀ t ∈ Set.uIcc a b,
      (edp079SpectralSynthesis hL (X t), edp079SpectralSynthesis hL (V t)) ∈
        edp079KelvinVoigtIndurationGraph (ε := ε) hL k d e c (F t))
    (hint : IntervalIntegrable (fun t =>
      ⟪F t, (edp079SpectralSynthesis hL (X t)).snd⟫_ℝ -
        (d * ‖edp079H02CurvatureCompletionToSlopeLp hL (Z t)‖ ^ 2 +
          e * ‖(edp079SpectralSynthesis hL (X t)).snd‖ ^ 2)) volume a b) :
    edp079SpectralMechanicalEnergy (ε := ε) hL c (X b) -
        edp079SpectralMechanicalEnergy (ε := ε) hL c (X a) =
      ∫ t in a..b, ⟪F t, (edp079SpectralSynthesis hL (X t)).snd⟫_ℝ -
        (d * ‖edp079H02CurvatureCompletionToSlopeLp hL (Z t)‖ ^ 2 +
          e * ‖(edp079SpectralSynthesis hL (X t)).snd‖ ^ 2) := by
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => edp079_kelvin_voigt_induration_energy_hasDerivAt (ε := ε) hL k d e c X t
      (V t) (F t) (Z t) (hX t ht) (hv t ht) (hgraph t ht)) hint

/-- Unforced strong trajectories have nonincreasing mechanical energy.
No integrability assumption on the dissipative power is needed. -/
theorem edp079_kelvin_voigt_induration_energy_nonincreasing
    {L ε : ℝ} (hL : 0 < L) (k d e c : ℝ) (hd : 0 ≤ d) (he : 0 ≤ e)
    (X V : ℝ → SpectralPhaseSpace) (Z : ℝ → edp079H02CurvatureCompletion hL)
    (a b : ℝ) (hab : a ≤ b)
    (hX : ∀ t ∈ Set.Icc a b, HasDerivAt X (V t) t)
    (hv : ∀ t ∈ Set.Icc a b, (edp079SpectralSynthesis hL (X t)).snd =
      edp079H02CurvatureCompletionToValueLp hL (Z t))
    (hgraph : ∀ t ∈ Set.Icc a b,
      (edp079SpectralSynthesis hL (X t), edp079SpectralSynthesis hL (V t)) ∈
        edp079KelvinVoigtIndurationGraph (ε := ε) hL k d e c 0) :
    edp079SpectralMechanicalEnergy (ε := ε) hL c (X b) ≤
      edp079SpectralMechanicalEnergy (ε := ε) hL c (X a) := by
  let E := fun t => edp079SpectralMechanicalEnergy (ε := ε) hL c (X t)
  let P := fun t => -(d * ‖edp079H02CurvatureCompletionToSlopeLp hL (Z t)‖ ^ 2 +
    e * ‖(edp079SpectralSynthesis hL (X t)).snd‖ ^ 2)
  have hderiv (t : ℝ) (ht : t ∈ Set.Icc a b) : HasDerivAt E (P t) t := by
    simpa [E, P] using edp079_kelvin_voigt_induration_energy_hasDerivAt (ε := ε)
      hL k d e c X t (V t) 0 (Z t) (hX t ht) (hv t ht) (hgraph t ht)
  have hcont : ContinuousOn E (Set.Icc a b) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hanti : AntitoneOn E (Set.Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hcont
      (fun t ht => (hderiv t (interior_subset ht)).hasDerivWithinAt)
      (fun t _ => by dsimp [P]; apply neg_nonpos.mpr; positivity)
  exact hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- For a nonnegative induration coefficient, the initial mechanical energy
controls the phase norm along an unforced strong trajectory. -/
theorem edp079_kelvin_voigt_induration_phase_bound
    {L ε : ℝ} (hL : 0 < L) (k d e c : ℝ)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hc : 0 ≤ c)
    (X V : ℝ → SpectralPhaseSpace) (Z : ℝ → edp079H02CurvatureCompletion hL)
    (a b : ℝ) (hab : a ≤ b)
    (hX : ∀ t ∈ Set.Icc a b, HasDerivAt X (V t) t)
    (hv : ∀ t ∈ Set.Icc a b, (edp079SpectralSynthesis hL (X t)).snd =
      edp079H02CurvatureCompletionToValueLp hL (Z t))
    (hgraph : ∀ t ∈ Set.Icc a b,
      (edp079SpectralSynthesis hL (X t), edp079SpectralSynthesis hL (V t)) ∈
        edp079KelvinVoigtIndurationGraph (ε := ε) hL k d e c 0) :
    ‖X b‖ ^ 2 / 2 ≤ edp079SpectralMechanicalEnergy (ε := ε) hL c (X a) := by
  have hn := edp079_spectral_induration_energy_nonneg (ε := ε) hL c hc (X b)
  have hm := edp079_kelvin_voigt_induration_energy_nonincreasing hL k d e c hd he
    X V Z a b hab hX hv hgraph
  change ‖X b‖ ^ 2 / 2 + edp079SpectralIndurationEnergy (ε := ε) hL c (X b) ≤ _ at hm
  linarith

#print axioms edp079_kelvin_voigt_induration_force_kinematic
#print axioms edp079_kelvin_voigt_induration_force_zero_coefficient
#print axioms edp079_kelvin_voigt_induration_graph_zero_coefficient
#print axioms edp079_kelvin_voigt_induration_force_zero_state
#print axioms edp079_kelvin_voigt_induration_graph_zero
#print axioms edp079_kelvin_voigt_induration_graph_forced_zero_state
#print axioms edp079_kelvin_voigt_induration_graph_single_valued
#print axioms edp079_kelvin_voigt_induration_graph_of_representative
#print axioms edp079_kelvin_voigt_linear_graph_of_induration_representative
#print axioms edp079_kelvin_voigt_induration_strong_stability
#print axioms edp079_kelvin_voigt_induration_graph_power
#print axioms edp079_kelvin_voigt_induration_energy_hasDerivAt
#print axioms edp079_kelvin_voigt_induration_energy_integrated
#print axioms edp079_kelvin_voigt_induration_energy_nonincreasing
#print axioms edp079_kelvin_voigt_induration_phase_bound

end EDP079

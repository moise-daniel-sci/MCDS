module

public import MCDS.EDP079AcousticMetricP10
public import MCDS.EDP079FrozenTangentP10

@[expose] public section

open MeasureTheory

namespace EDP079

/-! An explicitly forced, clamped stationary polynomial background. No
stability or physical interpretation is asserted. -/

def edp079StationaryU (L a x : ℝ) : ℝ := a * x ^ 2 * (L - x) ^ 2
def edp079StationaryP (L a x : ℝ) : ℝ := 2 * a * x * (L - x) * (L - 2 * x)
def edp079StationaryW (L a x : ℝ) : ℝ := 2 * a * (L ^ 2 - 6 * L * x + 6 * x ^ 2)
def edp079StationaryR (L a x : ℝ) : ℝ := 2 * a * (-6 * L + 12 * x)
def edp079StationaryS (_L a _x : ℝ) : ℝ := 24 * a

theorem edp079_stationary_derivatives (L a x : ℝ) :
    HasDerivAt (edp079StationaryU L a) (edp079StationaryP L a x) x ∧
    HasDerivAt (edp079StationaryP L a) (edp079StationaryW L a x) x ∧
    HasDerivAt (edp079StationaryW L a) (edp079StationaryR L a x) x ∧
    HasDerivAt (edp079StationaryR L a) (edp079StationaryS L a x) x := by
  constructor
  · convert (((hasDerivAt_id x).pow 2).mul
      (((hasDerivAt_const x L).sub (hasDerivAt_id x)).pow 2)).const_mul a using 1
    · ext y
      simp [edp079StationaryU, mul_assoc]
    · dsimp [edp079StationaryP]
      ring
  constructor
  · convert (((((hasDerivAt_id x).const_mul (2 * a)).mul
      ((hasDerivAt_const x L).sub (hasDerivAt_id x))).mul
      ((hasDerivAt_const x L).sub ((hasDerivAt_id x).const_mul 2)))) using 1
    · ext y
      simp [edp079StationaryP]
    · dsimp [edp079StationaryW]
      ring
  constructor
  · convert (((((hasDerivAt_const x (L ^ 2)).sub
      ((hasDerivAt_id x).const_mul (6 * L))).add
      (((hasDerivAt_id x).pow 2).const_mul 6)).const_mul (2 * a))) using 1
    · ext y
      simp [edp079StationaryW]
    · dsimp [edp079StationaryR]
      ring
  · convert (((hasDerivAt_const x (-6 * L)).add
      ((hasDerivAt_id x).const_mul 12)).const_mul (2 * a)) using 1
    · ext y
      simp [edp079StationaryR]
    · dsimp [edp079StationaryS]
      ring

theorem edp079_stationary_clamped (L a : ℝ) :
    edp079StationaryU L a 0 = 0 ∧ edp079StationaryU L a L = 0 ∧
    edp079StationaryP L a 0 = 0 ∧ edp079StationaryP L a L = 0 := by
  simp [edp079StationaryU, edp079StationaryP]

theorem edp079_stationary_nontrivial {L a : ℝ} (hL : 0 < L) (ha : a ≠ 0) :
    edp079StationaryU L a (L / 2) ≠ 0 := by
  simp only [edp079StationaryU]
  have h : L / 2 ≠ 0 := ne_of_gt (by positivity)
  have h' : L - L / 2 ≠ 0 := ne_of_gt (by linarith)
  exact mul_ne_zero (mul_ne_zero ha (pow_ne_zero _ h)) (pow_ne_zero _ h')

/-- Source for the full static strong residual, with the sign convention of
`edp079ContinuousWeakResidualDensity`. -/
def edp079StationarySource (L a ε κ c : ℝ) (Vprime : ℝ → ℝ) (x : ℝ) : ℝ :=
  ε * edp079StationaryS L a x + κ * edp079StationaryP L a x -
    Vprime (edp079StationaryU L a x) +
    c * ((edp079StationaryW L a x) ^ 3 +
      4 * edp079StationaryP L a x * edp079StationaryW L a x *
        edp079StationaryR L a x +
      (edp079StationaryP L a x) ^ 2 * edp079StationaryS L a x)

theorem edp079_stationary_source_continuous (L a ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (hV : Continuous Vprime) :
    Continuous (edp079StationarySource L a ε κ c Vprime) := by
  unfold edp079StationarySource edp079StationaryU edp079StationaryP
    edp079StationaryW edp079StationaryR edp079StationaryS
  fun_prop

theorem edp079_stationary_source_square_integrable (L a ε κ c : ℝ)
    (Vprime : ℝ → ℝ) (hV : Continuous Vprime) :
    IntervalIntegrable (fun x => (edp079StationarySource L a ε κ c Vprime x) ^ 2)
      volume 0 L :=
  ((edp079_stationary_source_continuous L a ε κ c Vprime hV).pow 2).intervalIntegrable 0 L

/-- One nonzero source instance with positive bending and induration. -/
theorem edp079_stationary_source_example :
    edp079StationarySource 1 1 1 0 1 (fun _ => 0) 0 = 32 := by
  norm_num [edp079StationarySource, edp079StationaryU, edp079StationaryP,
    edp079StationaryW, edp079StationaryR, edp079StationaryS]

def edp079StationaryFluxF (L a c x : ℝ) : ℝ :=
  c * edp079StationaryP L a x * (edp079StationaryW L a x) ^ 2

def edp079StationaryFluxF₁ (L a c x : ℝ) : ℝ :=
  c * ((edp079StationaryW L a x) ^ 3 +
    2 * edp079StationaryP L a x * edp079StationaryW L a x *
      edp079StationaryR L a x)

def edp079StationaryFluxG (L a ε c x : ℝ) : ℝ :=
  ε * edp079StationaryW L a x +
    c * (edp079StationaryP L a x) ^ 2 * edp079StationaryW L a x

def edp079StationaryFluxG₁ (L a ε c x : ℝ) : ℝ :=
  ε * edp079StationaryR L a x +
    c * (2 * edp079StationaryP L a x * (edp079StationaryW L a x) ^ 2 +
      (edp079StationaryP L a x) ^ 2 * edp079StationaryR L a x)

def edp079StationaryFluxG₂ (L a ε c x : ℝ) : ℝ :=
  ε * edp079StationaryS L a x +
    c * (2 * (edp079StationaryW L a x) ^ 3 +
      6 * edp079StationaryP L a x * edp079StationaryW L a x *
        edp079StationaryR L a x +
      (edp079StationaryP L a x) ^ 2 * edp079StationaryS L a x)

theorem edp079_stationary_flux_derivatives (L a ε c x : ℝ) :
    HasDerivAt (edp079StationaryFluxF L a c) (edp079StationaryFluxF₁ L a c x) x ∧
    HasDerivAt (edp079StationaryFluxG L a ε c) (edp079StationaryFluxG₁ L a ε c x) x ∧
    HasDerivAt (edp079StationaryFluxG₁ L a ε c) (edp079StationaryFluxG₂ L a ε c x) x := by
  obtain ⟨_, hp, hw, hr⟩ := edp079_stationary_derivatives L a x
  constructor
  · convert ((hp.const_mul c).mul (hw.pow 2)) using 1
    · ext y
      simp [edp079StationaryFluxF]
    · dsimp [edp079StationaryFluxF₁]
      ring
  constructor
  · convert (hw.const_mul ε).add (((hp.pow 2).const_mul c).mul hw) using 1
    · ext y
      simp [edp079StationaryFluxG]
    · dsimp [edp079StationaryFluxG₁]
      ring
  · convert (hr.const_mul ε).add
      ((((hp.const_mul 2).mul (hw.pow 2)).add ((hp.pow 2).mul hr)).const_mul c) using 1
    · ext y
      simp [edp079StationaryFluxG₁, mul_assoc]
    · dsimp [edp079StationaryFluxG₂]
      ring

/-- Strong form: the source is exactly the stationary EDP 079 residual. -/
theorem edp079_stationary_strong_equation (L a ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (x : ℝ) :
    -deriv (edp079StationaryFluxF L a c) x +
      deriv (deriv (edp079StationaryFluxG L a ε c)) x +
      κ * edp079StationaryP L a x - Vprime (edp079StationaryU L a x) =
        edp079StationarySource L a ε κ c Vprime x := by
  have hf := (edp079_stationary_flux_derivatives L a ε c x).1
  have hg (y : ℝ) := (edp079_stationary_flux_derivatives L a ε c y).2.1
  have hg' : deriv (edp079StationaryFluxG L a ε c) =
      edp079StationaryFluxG₁ L a ε c := by
    funext y
    exact (hg y).deriv
  rw [hf.deriv, hg', (edp079_stationary_flux_derivatives L a ε c x).2.2.deriv]
  dsimp [edp079StationarySource, edp079StationaryFluxF₁, edp079StationaryFluxG₂]
  ring

/-- The profile is independent of time, including its acceleration. -/
theorem edp079_stationary_time_derivatives (L a t x : ℝ) :
    HasDerivAt (fun _ : ℝ => edp079StationaryU L a x) 0 t ∧
    HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t :=
  ⟨hasDerivAt_const t _, hasDerivAt_const t _⟩

/-- Weak spatial equation for globally smooth clamped tests. The forcing is
an external term; the unforced P4 theorem is not being invoked. -/
theorem edp079_stationary_forced_weak_equation
    (L a ρ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ) (hV : Continuous Vprime)
    (φ φ₁ φ₂ : ℝ → ℝ)
    (hφ : ∀ x, HasDerivAt φ (φ₁ x) x)
    (hφ₁ : ∀ x, HasDerivAt φ₁ (φ₂ x) x)
    (hφ₂ : Continuous φ₂)
    (hφ0 : φ 0 = 0) (hφL : φ L = 0)
    (hφ₁0 : φ₁ 0 = 0) (hφ₁L : φ₁ L = 0) :
    (∫ x in (0 : ℝ)..L,
      edp079ContinuousWeakResidualDensity ρ ν γ ε κ c Vprime
        (edp079StationaryU L a) (fun _ => 0) (fun _ => 0)
        (edp079StationaryP L a) (edp079StationaryW L a) (fun _ => 0)
        φ φ₁ φ₂ x) =
    ∫ x in (0 : ℝ)..L, edp079StationarySource L a ε κ c Vprime x * φ x := by
  have hF₁ : Continuous (edp079StationaryFluxF₁ L a c) := by
    unfold edp079StationaryFluxF₁ edp079StationaryP edp079StationaryW edp079StationaryR
    fun_prop
  have hG₂ : Continuous (edp079StationaryFluxG₂ L a ε c) := by
    unfold edp079StationaryFluxG₂ edp079StationaryP edp079StationaryW
      edp079StationaryR edp079StationaryS
    fun_prop
  have hflux := edp079_acoustic_weak_strong_flux L
    (edp079StationaryFluxF L a c) (edp079StationaryFluxF₁ L a c)
    (edp079StationaryFluxG L a ε c) (edp079StationaryFluxG₁ L a ε c)
    (edp079StationaryFluxG₂ L a ε c) φ φ₁ φ₂
    (fun x => (edp079_stationary_flux_derivatives L a ε c x).1)
    (fun x => (edp079_stationary_flux_derivatives L a ε c x).2.1)
    (fun x => (edp079_stationary_flux_derivatives L a ε c x).2.2)
    hφ hφ₁ hF₁ hG₂ hφ₂ hφ0 hφL hφ₁0 hφ₁L
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun x => (hφ x).continuousAt
  have hφ₁c : Continuous φ₁ := continuous_iff_continuousAt.2 fun x => (hφ₁ x).continuousAt
  have hFc : Continuous (edp079StationaryFluxF L a c) :=
    continuous_iff_continuousAt.2 fun x =>
      ((edp079_stationary_flux_derivatives L a ε c x).1).continuousAt
  have hGc : Continuous (edp079StationaryFluxG L a ε c) :=
    continuous_iff_continuousAt.2 fun x =>
      ((edp079_stationary_flux_derivatives L a ε c x).2.1).continuousAt
  have hPc : Continuous (edp079StationaryP L a) := by
    unfold edp079StationaryP
    fun_prop
  have hUc : Continuous (edp079StationaryU L a) := by
    unfold edp079StationaryU
    fun_prop
  let rest : ℝ → ℝ := fun x => (κ * edp079StationaryP L a x -
    Vprime (edp079StationaryU L a x)) * φ x
  have hi : IntervalIntegrable
      (fun x => edp079StationaryFluxF L a c x * φ₁ x +
        edp079StationaryFluxG L a ε c x * φ₂ x) volume 0 L :=
    ((hFc.mul hφ₁c).add (hGc.mul hφ₂)).intervalIntegrable 0 L
  have hir : IntervalIntegrable rest volume 0 L :=
    (((hPc.const_mul κ).sub (hV.comp hUc)).mul hφc).intervalIntegrable 0 L
  have his : IntervalIntegrable
      (fun x => φ x * (-edp079StationaryFluxF₁ L a c x +
        edp079StationaryFluxG₂ L a ε c x)) volume 0 L :=
    (hφc.mul (hF₁.neg.add hG₂)).intervalIntegrable 0 L
  calc
    _ = ∫ x in (0 : ℝ)..L,
        (edp079StationaryFluxF L a c x * φ₁ x +
          edp079StationaryFluxG L a ε c x * φ₂ x) + rest x := by
      apply intervalIntegral.integral_congr
      intro x _
      simp only [edp079ContinuousWeakResidualDensity_apply, mul_zero, zero_mul,
        zero_add, edp079StationaryFluxF, edp079StationaryFluxG, rest]
      ring
    _ = (∫ x in (0 : ℝ)..L,
        edp079StationaryFluxF L a c x * φ₁ x +
          edp079StationaryFluxG L a ε c x * φ₂ x) +
        ∫ x in (0 : ℝ)..L, rest x := intervalIntegral.integral_add hi hir
    _ = (∫ x in (0 : ℝ)..L,
        φ x * (-edp079StationaryFluxF₁ L a c x +
          edp079StationaryFluxG₂ L a ε c x)) +
        ∫ x in (0 : ℝ)..L, rest x := by rw [hflux]
    _ = ∫ x in (0 : ℝ)..L,
        φ x * (-edp079StationaryFluxF₁ L a c x +
          edp079StationaryFluxG₂ L a ε c x) + rest x :=
      (intervalIntegral.integral_add his hir).symm
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro x _
      dsimp [rest, edp079StationarySource, edp079StationaryFluxF₁,
        edp079StationaryFluxG₂]
      ring

/-- A single forced clamped background simultaneously realizes the strong
stationary equation, positive local acoustic stiffness and a coercive
frozen spatial symbol. This is not a stability theorem. -/
theorem edp079_stationary_forced_frozen_example :
    edp079StationaryU 1 1 (1 / 2) ≠ 0 ∧
    edp079StationarySource 1 1 1 0 1 (fun _ => 0) 0 = 32 ∧
    (∀ x : ℝ, -deriv (edp079StationaryFluxF 1 1 1) x +
      deriv (deriv (edp079StationaryFluxG 1 1 1 1)) x =
      edp079StationarySource 1 1 1 0 1 (fun _ => 0) x) ∧
    0 < -(3 * (edp079StationaryW 1 1 (1 / 4)) ^ 2 +
      4 * edp079StationaryP 1 1 (1 / 4) * edp079StationaryR 1 1 (1 / 4)) ∧
    ∃ μ : ℝ, 0 < μ ∧ ∀ ξ : ℝ,
      μ * (ξ ^ 2 + ξ ^ 4) ≤
        edp079AcousticA 1 (edp079StationaryW 1 1 (1 / 4)) * ξ ^ 2 +
          edp079AcousticD 1 1 (edp079StationaryP 1 1 (1 / 4)) * ξ ^ 4 := by
  have hw : edp079StationaryW 1 1 (1 / 4) ≠ 0 := by
    norm_num [edp079StationaryW]
  refine ⟨edp079_stationary_nontrivial (by norm_num) (by norm_num),
    edp079_stationary_source_example, ?_, ?_, ?_⟩
  · intro x
    simpa using edp079_stationary_strong_equation 1 1 1 0 1 (fun _ => 0) x
  · norm_num [edp079StationaryP, edp079StationaryW, edp079StationaryR]
  · exact edp079_frozen_tangent_symbol_coercive 1 1 (edp079StationaryP 1 1)
      (edp079StationaryW 1 1) (1 / 4) (by norm_num) (by norm_num) hw

#print axioms edp079_stationary_nontrivial
#print axioms edp079_stationary_source_square_integrable
#print axioms edp079_stationary_source_example
#print axioms edp079_stationary_strong_equation
#print axioms edp079_stationary_forced_weak_equation
#print axioms edp079_stationary_forced_frozen_example

end EDP079

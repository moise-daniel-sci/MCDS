module

public import MCDS.EDP079GalerkinLimit
public import MCDS.EDP079GronwallChain

@[expose] public section

open MeasureTheory

namespace EDP079

noncomputable def edp079GalerkinEnergy
    {L : ℝ} {n : ℕ} (basis : EDP079GalerkinFamily L n)
    (trajectory : EDP079GalerkinTrajectory n)
    (ρ₀ ε c : ℝ) (P : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L,
    edp079ExactEnergyDensity ρ₀ ε c P
      (edp079GalerkinField basis trajectory t)
      (edp079GalerkinFieldX basis trajectory t)
      (edp079GalerkinFieldXX basis trajectory t)
      (edp079GalerkinFieldT basis trajectory t) x

noncomputable def edp079GalerkinVirial
    {L : ℝ} {n : ℕ} (basis : EDP079GalerkinFamily L n)
    (trajectory : EDP079GalerkinTrajectory n)
    (ρ₀ γ ν : ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L,
    ρ₀ * (edp079GalerkinField basis trajectory t x *
      edp079GalerkinFieldT basis trajectory t x) +
    (γ / 2) * (edp079GalerkinField basis trajectory t x) ^ 2 +
    (ν / 2) * (edp079GalerkinFieldX basis trajectory t x) ^ 2

/-- The spatial derivative of a Galerkin displacement is its represented
first derivative. -/
theorem edp079GalerkinField_spatial_hasDerivAt
    {L : ℝ} {n : ℕ} (basis : EDP079GalerkinFamily L n)
    (trajectory : EDP079GalerkinTrajectory n) (t x : ℝ) :
    HasDerivAt (edp079GalerkinField basis trajectory t)
      (edp079GalerkinFieldX basis trajectory t x) x := by
  change HasDerivAt
    (fun y : ℝ => ∑ j : Fin n, trajectory.d t j * (basis.mode j).phi y)
    (∑ j : Fin n, trajectory.d t j * (basis.mode j).phix x) x
  simpa using
    (HasDerivAt.fun_sum
      (u := Finset.univ)
      (A := fun j y => trajectory.d t j * (basis.mode j).phi y)
      (A' := fun j => trajectory.d t j * (basis.mode j).phix x)
      (fun j _ => (basis.mode j).hasDerivAt_phi x |>.const_mul (trajectory.d t j)))

/-- Homogeneous displacement traces eliminate the virial transport term. -/
theorem edp079Galerkin_transport_self_eq_zero
    {L : ℝ} {n : ℕ} (hL : 0 ≤ L)
    (basis : EDP079GalerkinFamily L n)
    (trajectory : EDP079GalerkinTrajectory n) (t : ℝ) :
    (∫ x in (0 : ℝ)..L,
      edp079GalerkinFieldX basis trajectory t x *
        edp079GalerkinField basis trajectory t x) = 0 := by
  have hu : ContinuousOn (edp079GalerkinField basis trajectory t) (Set.Icc 0 L) :=
    fun x _ => (edp079GalerkinField_spatial_hasDerivAt basis trajectory t x).continuousAt.continuousWithinAt
  have hux : ContinuousOn (edp079GalerkinFieldX basis trajectory t) (Set.Icc 0 L) :=
    fun x _ => (edp079GalerkinApproximationX_hasDerivAt basis
      (trajectory.d t) x).continuousAt.continuousWithinAt
  exact edp079_blockA_integral_ux_u_eq_zero hL hu hux
    (fun x _ => edp079GalerkinField_spatial_hasDerivAt basis trajectory t x)
    (edp079GalerkinField_zero_left basis trajectory t)
    (edp079GalerkinField_zero_right basis trajectory t)

/-- The exact Galerkin virial balance with the clamped transport term removed. -/
theorem edp079GalerkinVirial_hasDerivAt_clamped
    {L : ℝ} {n : ℕ} (t : ℝ) (hL : 0 ≤ L)
    (basis : EDP079GalerkinFamily L n)
    (trajectory : EDP079GalerkinTrajectory n)
    (ρ₀ ν γ ε κ c : ℝ) (Vprime : ℝ → ℝ)
    (hVprime : Continuous Vprime)
    (hSystem :
      EDP079GalerkinTrajectorySystem basis trajectory ρ₀ ν γ ε κ c Vprime)
    (hAcceleration :
      ∀ j : Fin n,
        ContinuousOn (fun s => trajectory.dAcceleration s j)
          (Set.Icc (t - 1) (t + 1))) :
    HasDerivAt (edp079GalerkinVirial basis trajectory ρ₀ γ ν)
      (ρ₀ * (∫ x in (0 : ℝ)..L, (edp079GalerkinFieldT basis trajectory t x) ^ 2) -
        ε * (∫ x in (0 : ℝ)..L, (edp079GalerkinFieldXX basis trajectory t x) ^ 2) -
        2 * c * (∫ x in (0 : ℝ)..L,
          (edp079GalerkinFieldX basis trajectory t x) ^ 2 *
            (edp079GalerkinFieldXX basis trajectory t x) ^ 2) +
        (∫ x in (0 : ℝ)..L,
          Vprime (edp079GalerkinField basis trajectory t x) *
            edp079GalerkinField basis trajectory t x)) t := by
  let u := edp079GalerkinField basis trajectory t
  let v := edp079GalerkinFieldT basis trajectory t
  let ux := edp079GalerkinFieldX basis trajectory t
  let uxx := edp079GalerkinFieldXX basis trajectory t
  have hJoint := edp079GalerkinEnergyFields_jointContinuousOn
    t hL basis trajectory hAcceleration
  have ht : t ∈ Set.Icc (t - 1) (t + 1) := by constructor <;> linarith
  have hu : ContinuousOn u (Set.uIcc 0 L) := by
    simpa only [Set.uIcc_of_le hL] using edp079ContinuousOn_prod_slice hJoint.1 ht
  have hv : ContinuousOn v (Set.uIcc 0 L) := by
    simpa only [Set.uIcc_of_le hL] using edp079ContinuousOn_prod_slice hJoint.2.1 ht
  have hux : ContinuousOn ux (Set.uIcc 0 L) := by
    simpa only [Set.uIcc_of_le hL] using edp079ContinuousOn_prod_slice hJoint.2.2.2.1 ht
  have huxx : ContinuousOn uxx (Set.uIcc 0 L) := by
    simpa only [Set.uIcc_of_le hL] using edp079ContinuousOn_prod_slice hJoint.2.2.2.2.1 ht
  let A := fun x => ρ₀ * (v x) ^ 2
  let B := fun x => ε * (uxx x) ^ 2
  let C := fun x => (2 * c) * ((ux x) ^ 2 * (uxx x) ^ 2)
  let D := fun x => Vprime (u x) * u x
  let K := fun x => κ * (ux x * u x)
  have hA : IntervalIntegrable A volume 0 L := ((hv.pow 2).const_mul ρ₀).intervalIntegrable
  have hB : IntervalIntegrable B volume 0 L := ((huxx.pow 2).const_mul ε).intervalIntegrable
  have hC : IntervalIntegrable C volume 0 L :=
    (((hux.pow 2).mul (huxx.pow 2)).const_mul (2 * c)).intervalIntegrable
  have hD : IntervalIntegrable D volume 0 L :=
    ((hVprime.continuousOn.comp hu (by intro x hx; exact Set.mem_univ _)).mul hu).intervalIntegrable
  have hK : IntervalIntegrable K volume 0 L := ((hux.mul hu).const_mul κ).intervalIntegrable
  have htransport : (∫ x in (0 : ℝ)..L, K x) = 0 := by
    change (∫ x in (0 : ℝ)..L, κ * (ux x * u x)) = 0
    rw [intervalIntegral.integral_const_mul,
      edp079Galerkin_transport_self_eq_zero hL basis trajectory t, mul_zero]
  have hRate :
      (∫ x in (0 : ℝ)..L, A x - B x - C x + D x - K x) =
        ρ₀ * (∫ x in (0 : ℝ)..L, (v x) ^ 2) -
          ε * (∫ x in (0 : ℝ)..L, (uxx x) ^ 2) -
          2 * c * (∫ x in (0 : ℝ)..L, (ux x) ^ 2 * (uxx x) ^ 2) +
          (∫ x in (0 : ℝ)..L, D x) := by
    rw [intervalIntegral.integral_sub (((hA.sub hB).sub hC).add hD) hK,
      intervalIntegral.integral_add ((hA.sub hB).sub hC) hD,
      intervalIntegral.integral_sub (hA.sub hB) hC,
      intervalIntegral.integral_sub hA hB, htransport, sub_zero]
    simp only [A, B, C, intervalIntegral.integral_const_mul]
  have hDeriv := edp079GalerkinVirial_hasDerivAt_of_trajectorySystem
    t hL basis trajectory ρ₀ ν γ ε κ c Vprime hVprime hSystem hAcceleration
  have hIntegrand : (fun x => A x - B x - C x + D x - K x) =
      (fun x =>
        ρ₀ * (v x) ^ 2 - ε * (uxx x) ^ 2 -
          2 * c * (ux x) ^ 2 * (uxx x) ^ 2 +
          Vprime (u x) * u x - κ * ux x * u x) := by
    funext x
    dsimp [A, B, C, D, K]
    ring
  change HasDerivAt (edp079GalerkinVirial basis trajectory ρ₀ γ ν)
    (∫ x in (0 : ℝ)..L,
      ρ₀ * (v x) ^ 2 - ε * (uxx x) ^ 2 -
        2 * c * (ux x) ^ 2 * (uxx x) ^ 2 +
        Vprime (u x) * u x - κ * ux x * u x) t at hDeriv
  rw [← hIntegrand] at hDeriv
  rw [hRate] at hDeriv
  exact hDeriv

/-- Coercivity and strict dissipation for the same corrected Galerkin energy. -/
theorem edp079GalerkinLyapunov_coercive_and_dissipative_at
    {L : ℝ} {n : ℕ} (t : ℝ) (hL : 0 ≤ L)
    (basis : EDP079GalerkinFamily L n)
    (trajectory : EDP079GalerkinTrajectory n)
    (ρ₀ ν γ ε κ c α μP : ℝ) (P Vprime : ℝ → ℝ)
    (hρ : 0 < ρ₀) (hε : 0 < ε) (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hc : 0 ≤ c)
    (hα : 0 < α) (hμP : 0 < μP)
    (hsmall : α * max 1 (((ρ₀ + γ) * L ^ 4 + ν * L ^ 2) / ε) < 1)
    (hsub : α * ρ₀ + (κ ^ 2 * L ^ 2) / (2 * α * ε) < γ)
    (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hPnonneg : ∀ y, 0 ≤ P y)
    (hPvirial : ∀ y, μP * P y ≤ (-Vprime y) * y)
    (hVprime : Continuous Vprime)
    (hSystem :
      EDP079GalerkinTrajectorySystem basis trajectory ρ₀ ν γ ε κ c Vprime)
    (hAcceleration :
      ∀ j : Fin n,
        ContinuousOn (fun s => trajectory.dAcceleration s j)
          (Set.Icc (t - 1) (t + 1))) :
    let E := edp079GalerkinEnergy basis trajectory ρ₀ ε c P
    let Φ := edp079GalerkinVirial basis trajectory ρ₀ γ ν
    let Eα := fun s => E s + α * Φ s
    let M := max 1 (((ρ₀ + γ) * L ^ 4 + ν * L ^ 2) / ε)
    let c₁ := 1 - α * M
    let c₂ := 1 + α * M
    let cd := min ((2 / ρ₀) * (γ - α * ρ₀ -
      (κ ^ 2 * L ^ 2) / (2 * α * ε))) (min α (α * μP))
    DifferentiableAt ℝ Eα t ∧
      0 < c₁ ∧ c₁ * E t ≤ Eα t ∧ Eα t ≤ c₂ * E t ∧
      0 < cd ∧ deriv Eα t ≤ -cd * E t := by
  let u := edp079GalerkinField basis trajectory t
  let v := edp079GalerkinFieldT basis trajectory t
  let ux := edp079GalerkinFieldX basis trajectory t
  let uxx := edp079GalerkinFieldXX basis trajectory t
  let uxt := edp079GalerkinFieldXT basis trajectory t
  let E := edp079GalerkinEnergy basis trajectory ρ₀ ε c P
  let Φ := edp079GalerkinVirial basis trajectory ρ₀ γ ν
  let Eα := fun s => E s + α * Φ s
  let M := max 1 (((ρ₀ + γ) * L ^ 4 + ν * L ^ 2) / ε)
  let cd := min ((2 / ρ₀) * (γ - α * ρ₀ -
    (κ ^ 2 * L ^ 2) / (2 * α * ε))) (min α (α * μP))
  have hJoint := edp079GalerkinEnergyFields_jointContinuousOn
    t hL basis trajectory hAcceleration
  have ht : t ∈ Set.Icc (t - 1) (t + 1) := by constructor <;> linarith
  have hu : ContinuousOn u (Set.Icc 0 L) :=
    edp079ContinuousOn_prod_slice hJoint.1 ht
  have hv : ContinuousOn v (Set.Icc 0 L) :=
    edp079ContinuousOn_prod_slice hJoint.2.1 ht
  have hux : ContinuousOn ux (Set.Icc 0 L) :=
    edp079ContinuousOn_prod_slice hJoint.2.2.2.1 ht
  have huxx : ContinuousOn uxx (Set.Icc 0 L) :=
    edp079ContinuousOn_prod_slice hJoint.2.2.2.2.1 ht
  have hPcont : Continuous P :=
    continuous_iff_continuousAt.mpr (fun y => (hP y).continuousAt)
  have hPotCont : ContinuousOn (fun x => P (u x)) (Set.Icc 0 L) :=
    hPcont.continuousOn.comp hu (by intro x hx; exact Set.mem_univ _)
  have hPotDerivCont :
      ContinuousOn (fun x => (-Vprime (u x)) * u x) (Set.Icc 0 L) :=
    ((hVprime.neg.continuousOn.comp hu (by intro x hx; exact Set.mem_univ _)).mul hu)
  have hCoercive := edp079_lyapunov_coercive_equivalence
    (E := E t) (Φ := Φ t) (Eα := Eα t)
    (u := u) (ux := ux) (uxx := uxx) (ut := v)
    hL hρ hε hγ hν hc hα (fun x hx => hPnonneg (u x))
    hu hux huxx hv hPotCont
    (fun x hx => edp079GalerkinField_spatial_hasDerivAt basis trajectory t x)
    (fun x hx => edp079GalerkinApproximationX_hasDerivAt basis (trajectory.d t) x)
    (edp079GalerkinField_zero_left basis trajectory t)
    (edp079GalerkinFieldX_zero_left basis trajectory t)
    rfl rfl rfl hsmall
  have hAbsorb := edp079_transport_absorption
    (κ := κ) hL hε hα hux huxx hv
    (fun x hx => edp079GalerkinApproximationX_hasDerivAt basis (trajectory.d t) x)
    (edp079GalerkinFieldX_zero_left basis trajectory t)
  let D :=
    -ν * (∫ x in (0 : ℝ)..L, (uxt x) ^ 2) -
    (γ - α * ρ₀) * (∫ x in (0 : ℝ)..L, (v x) ^ 2) -
    (α * ε) * (∫ x in (0 : ℝ)..L, (uxx x) ^ 2) -
    (2 * α * c) * (∫ x in (0 : ℝ)..L, (ux x) ^ 2 * (uxx x) ^ 2) -
    α * (∫ x in (0 : ℝ)..L, (-Vprime (u x)) * u x) -
    κ * (∫ x in (0 : ℝ)..L, ux x * v x)
  have hEderiv := edp079GalerkinEnergyIntegralPath_hasDerivAt_of_trajectorySystem
    t hL basis trajectory ρ₀ ν γ ε κ c P Vprime hP hVprime hSystem hAcceleration
  have hΦderiv := edp079GalerkinVirial_hasDerivAt_clamped
    t hL basis trajectory ρ₀ ν γ ε κ c Vprime hVprime hSystem hAcceleration
  have hPotInt :
      (∫ x in (0 : ℝ)..L, (-Vprime (u x)) * u x) =
        -(∫ x in (0 : ℝ)..L, Vprime (u x) * u x) := by
    simp only [neg_mul, intervalIntegral.integral_neg]
  have hDeriv : HasDerivAt Eα D t := by
    have h := hEderiv.add (hΦderiv.const_mul α)
    change HasDerivAt Eα _ t at h
    convert h using 1
    dsimp [D]
    rw [hPotInt]
    ring
  have hDiss := edp079_lyapunov_strict_dissipation
    (E := E t) (Eα' := D)
    (u := u) (ux := ux) (uxx := uxx) (ut := v) (uxt := uxt)
    (P := P) (P' := fun y => -Vprime y)
    hL hρ hε hν hc hα hμP hsub
    (fun x hx => hPnonneg (u x)) (fun x hx => hPvirial (u x))
    hv hux huxx hPotCont hPotDerivCont rfl rfl hAbsorb
  dsimp only at hCoercive hDiss
  refine ⟨hDeriv.differentiableAt, hCoercive.1, hCoercive.2.1,
    hCoercive.2.2, hDiss.1, ?_⟩
  rw [hDeriv.deriv]
  exact hDiss.2

/-- Exponential decay of both the corrected and physical Galerkin energies.
All constants depend only on the displayed parameters, not on the dimension. -/
theorem edp079GalerkinLyapunov_exponential_decay
    {L T : ℝ} {n : ℕ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    (basis : EDP079GalerkinFamily L n)
    (trajectory : EDP079GalerkinTrajectory n)
    (ρ₀ ν γ ε κ c α μP : ℝ) (P Vprime : ℝ → ℝ)
    (hρ : 0 < ρ₀) (hε : 0 < ε) (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hc : 0 ≤ c)
    (hα : 0 < α) (hμP : 0 < μP)
    (hsmall : α * max 1 (((ρ₀ + γ) * L ^ 4 + ν * L ^ 2) / ε) < 1)
    (hsub : α * ρ₀ + (κ ^ 2 * L ^ 2) / (2 * α * ε) < γ)
    (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hPnonneg : ∀ y, 0 ≤ P y)
    (hPvirial : ∀ y, μP * P y ≤ (-Vprime y) * y)
    (hVprime : Continuous Vprime)
    (hSystem :
      EDP079GalerkinTrajectorySystem basis trajectory ρ₀ ν γ ε κ c Vprime)
    (hAcceleration :
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ j : Fin n,
        ContinuousOn (fun s => trajectory.dAcceleration s j)
          (Set.Icc (t - 1) (t + 1))) :
    let E := edp079GalerkinEnergy basis trajectory ρ₀ ε c P
    let Φ := edp079GalerkinVirial basis trajectory ρ₀ γ ν
    let Eα := fun s => E s + α * Φ s
    let M := max 1 (((ρ₀ + γ) * L ^ 4 + ν * L ^ 2) / ε)
    let c₁ := 1 - α * M
    let c₂ := 1 + α * M
    let cd := min ((2 / ρ₀) * (γ - α * ρ₀ -
      (κ ^ 2 * L ^ 2) / (2 * α * ε))) (min α (α * μP))
    0 < c₁ ∧ 0 < c₂ ∧ 0 < cd ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        (c₁ * E t ≤ Eα t ∧ Eα t ≤ c₂ * E t) ∧
        Eα t ≤ Eα 0 * Real.exp (-(cd / c₂) * t) ∧
        E t ≤ (c₂ / c₁) * E 0 * Real.exp (-(cd / c₂) * t) := by
  let E := edp079GalerkinEnergy basis trajectory ρ₀ ε c P
  let Φ := edp079GalerkinVirial basis trajectory ρ₀ γ ν
  let Eα := fun s => E s + α * Φ s
  let M := max 1 (((ρ₀ + γ) * L ^ 4 + ν * L ^ 2) / ε)
  let c₁ := 1 - α * M
  let c₂ := 1 + α * M
  let cd := min ((2 / ρ₀) * (γ - α * ρ₀ -
    (κ ^ 2 * L ^ 2) / (2 * α * ε))) (min α (α * μP))
  have hPoint (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) T) :
      DifferentiableAt ℝ Eα s ∧
        0 < c₁ ∧ c₁ * E s ≤ Eα s ∧ Eα s ≤ c₂ * E s ∧
        0 < cd ∧ deriv Eα s ≤ -cd * E s :=
    edp079GalerkinLyapunov_coercive_and_dissipative_at
      s hL basis trajectory ρ₀ ν γ ε κ c α μP P Vprime
      hρ hε hγ hν hc hα hμP hsmall hsub hP hPnonneg hPvirial
      hVprime hSystem (hAcceleration s hs)
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hc₁ : 0 < c₁ := (hPoint 0 h0).2.1
  have hcd : 0 < cd := (hPoint 0 h0).2.2.2.2.1
  have hc₂ : 0 < c₂ := by
    have hM : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    dsimp [c₂]
    positivity
  have hDeriv : ∀ s ∈ Set.Icc (0 : ℝ) T, HasDerivAt Eα (deriv Eα s) s :=
    fun s hs => (hPoint s hs).1.hasDerivAt
  have hCoercive : ∀ s ∈ Set.Icc (0 : ℝ) T,
      c₁ * E s ≤ Eα s ∧ Eα s ≤ c₂ * E s := by
    intro s hs
    exact ⟨(hPoint s hs).2.2.1, (hPoint s hs).2.2.2.1⟩
  have hDiss : ∀ s ∈ Set.Icc (0 : ℝ) T,
      deriv Eα s ≤ -cd * E s := fun s hs => (hPoint s hs).2.2.2.2.2
  have hAlpha : ∀ s ∈ Set.Icc (0 : ℝ) T,
      deriv Eα s ≤ (-(cd / c₂)) * Eα s := by
    intro s hs
    have hEnergy : Eα s / c₂ ≤ E s :=
      (div_le_iff₀ hc₂).2 (by nlinarith [(hCoercive s hs).2])
    calc
      deriv Eα s ≤ -cd * E s := hDiss s hs
      _ ≤ -cd * (Eα s / c₂) :=
        mul_le_mul_of_nonpos_left hEnergy (by linarith)
      _ = (-(cd / c₂)) * Eα s := by ring
  refine ⟨hc₁, hc₂, hcd, ?_⟩
  intro t ht
  exact ⟨hCoercive t ht,
    edp079_energy_groenwall_closed hT hDeriv hAlpha t ht,
    edp079_exponential_decay_closed hT hc₁ hc₂ hcd hDeriv hCoercive hDiss t ht⟩

/-- A common initial-energy bound gives a dimension-independent exponential
bound for a family of Galerkin solutions. -/
theorem edp079GalerkinLyapunov_uniform_energy_decay
    {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    (modeCount : ℕ → ℕ)
    (basis : ∀ n, EDP079GalerkinFamily L (modeCount n))
    (trajectory : ∀ n, EDP079GalerkinTrajectory (modeCount n))
    (ρ₀ ν γ ε κ c α μP E₀ : ℝ) (P Vprime : ℝ → ℝ)
    (hρ : 0 < ρ₀) (hε : 0 < ε) (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hc : 0 ≤ c)
    (hα : 0 < α) (hμP : 0 < μP)
    (hsmall : α * max 1 (((ρ₀ + γ) * L ^ 4 + ν * L ^ 2) / ε) < 1)
    (hsub : α * ρ₀ + (κ ^ 2 * L ^ 2) / (2 * α * ε) < γ)
    (hP : ∀ y, HasDerivAt P (-Vprime y) y)
    (hPnonneg : ∀ y, 0 ≤ P y)
    (hPvirial : ∀ y, μP * P y ≤ (-Vprime y) * y)
    (hVprime : Continuous Vprime)
    (hSystem :
      ∀ n, EDP079GalerkinTrajectorySystem (basis n) (trajectory n)
        ρ₀ ν γ ε κ c Vprime)
    (hAcceleration :
      ∀ n t, t ∈ Set.Icc (0 : ℝ) T → ∀ j : Fin (modeCount n),
        ContinuousOn (fun s => (trajectory n).dAcceleration s j)
          (Set.Icc (t - 1) (t + 1)))
    (hInitial :
      ∀ n, edp079GalerkinEnergy (basis n) (trajectory n) ρ₀ ε c P 0 ≤ E₀) :
    let M := max 1 (((ρ₀ + γ) * L ^ 4 + ν * L ^ 2) / ε)
    let c₁ := 1 - α * M
    let c₂ := 1 + α * M
    let cd := min ((2 / ρ₀) * (γ - α * ρ₀ -
      (κ ^ 2 * L ^ 2) / (2 * α * ε))) (min α (α * μP))
    ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      edp079GalerkinEnergy (basis n) (trajectory n) ρ₀ ε c P t ≤
        (c₂ / c₁) * E₀ * Real.exp (-(cd / c₂) * t) := by
  intro M c₁ c₂ cd n t ht
  have hDecay := edp079GalerkinLyapunov_exponential_decay
    hL hT (basis n) (trajectory n) ρ₀ ν γ ε κ c α μP P Vprime
    hρ hε hγ hν hc hα hμP hsmall hsub hP hPnonneg hPvirial
    hVprime (hSystem n) (hAcceleration n)
  have hRatio : 0 ≤ c₂ / c₁ := div_nonneg (le_of_lt hDecay.2.1) (le_of_lt hDecay.1)
  calc
    edp079GalerkinEnergy (basis n) (trajectory n) ρ₀ ε c P t ≤
        (c₂ / c₁) *
          edp079GalerkinEnergy (basis n) (trajectory n) ρ₀ ε c P 0 *
            Real.exp (-(cd / c₂) * t) := (hDecay.2.2.2 t ht).2.2
    _ ≤ (c₂ / c₁) * E₀ * Real.exp (-(cd / c₂) * t) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hInitial n) hRatio) (Real.exp_pos _).le

/-- The Galerkin energy controls velocity and curvature with constants
independent of the number of modes. -/
theorem edp079GalerkinEnergy_coercive_fields
    {L : ℝ} {n : ℕ} (hL : 0 ≤ L)
    (basis : EDP079IntervalIndependentGalerkinFamily L n)
    (trajectory : EDP079GalerkinTrajectory n)
    (ρ₀ ε c Ebound : ℝ) (P : ℝ → ℝ)
    (hρ : 0 < ρ₀) (hε : 0 < ε) (hc : 0 ≤ c)
    (hPcont : Continuous P) (hPnonneg : ∀ y, 0 ≤ P y)
    (t : ℝ)
    (hEnergy :
      edp079GalerkinEnergy basis.toGalerkinFamily trajectory ρ₀ ε c P t ≤ Ebound) :
    (∫ x in (0 : ℝ)..L,
      (edp079GalerkinFieldT basis.toGalerkinFamily trajectory t x) ^ 2) ≤
        2 * Ebound / ρ₀ ∧
    (∫ x in (0 : ℝ)..L,
      (edp079GalerkinFieldXX basis.toGalerkinFamily trajectory t x) ^ 2) ≤
        2 * Ebound / ε := by
  have hPotential :
      ContinuousOn
        (fun x => P (edp079GalerkinDisplacementField basis (trajectory.d t) x))
        (Set.uIcc 0 L) :=
    hPcont.continuousOn.comp
      (edp079GalerkinDisplacementField_continuousOn basis (trajectory.d t))
      (by intro x hx; exact Set.mem_univ _)
  have hDiscrete :
      edp079GalerkinDiscreteEnergy basis ρ₀ ε c P
        (trajectory.d t) (trajectory.dVelocity t) ≤ Ebound := by
    convert hEnergy using 1
    rfl
  exact edp079Galerkin_coercive_L2_bounds basis ρ₀ ε c Ebound P
    (trajectory.d t) (trajectory.dVelocity t) hL hρ hε hc hPotential
    (fun x => hPnonneg _) hDiscrete

/-- A dimension-independent energy bound yields dimension-independent
velocity and curvature bounds at every time. -/
theorem edp079GalerkinEnergy_uniform_coercive_fields
    {L T : ℝ} (hL : 0 ≤ L)
    (modeCount : ℕ → ℕ)
    (basis : ∀ n, EDP079IntervalIndependentGalerkinFamily L (modeCount n))
    (trajectory : ∀ n, EDP079GalerkinTrajectory (modeCount n))
    (ρ₀ ε c : ℝ) (P : ℝ → ℝ) (Ebound : ℝ → ℝ)
    (hρ : 0 < ρ₀) (hε : 0 < ε) (hc : 0 ≤ c)
    (hPcont : Continuous P) (hPnonneg : ∀ y, 0 ≤ P y)
    (hEnergy : ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      edp079GalerkinEnergy (basis n).toGalerkinFamily (trajectory n)
        ρ₀ ε c P t ≤ Ebound t) :
    ∀ n t, t ∈ Set.Icc (0 : ℝ) T →
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldT (basis n).toGalerkinFamily (trajectory n) t x) ^ 2) ≤
          2 * Ebound t / ρ₀ ∧
      (∫ x in (0 : ℝ)..L,
        (edp079GalerkinFieldXX (basis n).toGalerkinFamily (trajectory n) t x) ^ 2) ≤
          2 * Ebound t / ε := by
  intro n t ht
  exact edp079GalerkinEnergy_coercive_fields hL (basis n) (trajectory n)
    ρ₀ ε c (Ebound t) P hρ hε hc hPcont hPnonneg t (hEnergy n t ht)

example {n : ℕ} (basis : EDP079GalerkinFamily 1 n)
    (trajectory : EDP079GalerkinTrajectory n)
    (hSystem :
      EDP079GalerkinTrajectorySystem basis trajectory
        1 0 1 1 (1 / 10) 1 (fun y => -y))
    (hAcceleration :
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j : Fin n,
        ContinuousOn (fun s => trajectory.dAcceleration s j)
          (Set.Icc (t - 1) (t + 1)))
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    edp079GalerkinEnergy basis trajectory 1 1 1 (fun y => y ^ 2 / 2) t ≤
      (3 / 2 : ℝ) *
        edp079GalerkinEnergy basis trajectory 1 1 1 (fun y => y ^ 2 / 2) 0 *
          Real.exp (-(1 / 12 : ℝ) * t) := by
  have hP : ∀ y : ℝ, HasDerivAt (fun z : ℝ => z ^ 2 / 2) (-(-y)) y := by
    intro y
    convert ((hasDerivAt_id y).pow 2).div_const 2 using 1
    · funext z
      simp [div_eq_mul_inv]
    · simp
  have hNonneg : ∀ y : ℝ, 0 ≤ y ^ 2 / 2 := by intro y; positivity
  have hVirial : ∀ y : ℝ, (1 : ℝ) * (y ^ 2 / 2) ≤ (-(-y)) * y := by
    intro y
    nlinarith [sq_nonneg y]
  have h := edp079GalerkinLyapunov_exponential_decay
    (L := 1) (T := 1) (by norm_num) (by norm_num) basis trajectory
    1 0 1 1 (1 / 10) 1 (1 / 10) 1 (fun y => y ^ 2 / 2) (fun y => -y)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hP hNonneg hVirial continuous_id.neg hSystem hAcceleration
  have hFinal := (h.2.2.2 t ht).2.2
  norm_num at hFinal ⊢
  exact hFinal

end EDP079

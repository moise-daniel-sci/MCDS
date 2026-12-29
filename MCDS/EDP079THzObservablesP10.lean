module

public import MCDS.EDP079AcousticMetricP10
public import MCDS.EDP079IntrinsicSpectralP9
public import MCDS.PDE079VideActif

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators

namespace EDP079

/-- Positive numerical parameters for a chosen SI convention. The physical
interpretation of the parameters must be supplied independently. -/
structure EDP079PhysicalCalibration where
  L : ℝ
  ρ : ℝ
  ε : ℝ
  κ : ℝ
  ν : ℝ
  γ : ℝ
  c : ℝ
  hL : 0 < L
  hρ : 0 < ρ
  hε : 0 < ε
  hκ : 0 < κ
  hν : 0 < ν
  hγ : 0 < γ
  hc : 0 < c

/-- Frequency in hertz of the undamped, uncoupled biharmonic reference,
not the spectrum of the full damped, transported nonlinear system. -/
noncomputable def edp079ReferenceFrequencyHz (P : EDP079PhysicalCalibration) (k : ℕ) : ℝ :=
  edp079FreeBiharmonicFrequency P.L P.ε P.ρ k / (2 * Real.pi)

theorem edp079_reference_frequency_positive (P : EDP079PhysicalCalibration) (k : ℕ) :
    0 < edp079ReferenceFrequencyHz P k := by
  unfold edp079ReferenceFrequencyHz edp079FreeBiharmonicFrequency
  exact div_pos
    (div_pos (mul_pos (Real.sqrt_pos.2 P.hε)
      (Real.sqrt_pos.2 (clampedEigenvalue_pos P.hL k))) (Real.sqrt_pos.2 P.hρ))
    (by positivity)

theorem edp079_reference_frequency_strictMono (P : EDP079PhysicalCalibration) :
    StrictMono (edp079ReferenceFrequencyHz P) := by
  intro i j hij
  unfold edp079ReferenceFrequencyHz edp079FreeBiharmonicFrequency
  have hs : Real.sqrt (clampedEigenvalue P.L i) <
      Real.sqrt (clampedEigenvalue P.L j) :=
    Real.sqrt_lt_sqrt (clampedEigenvalue_pos P.hL i).le
      (clampedEigenvalue_strictMono P.hL hij)
  exact div_lt_div_of_pos_right
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hs (Real.sqrt_pos.2 P.hε))
      (Real.sqrt_pos.2 P.hρ)) (by positivity)

/-- Diagonal single-mode quality-factor proxy: its interpretation as a
resonance quality factor requires an independently justified modal reduction. -/
noncomputable def edp079ReferenceQualityFactor (P : EDP079PhysicalCalibration) (k : ℕ) : ℝ :=
  P.ρ * edp079FreeBiharmonicFrequency P.L P.ε P.ρ k /
    (P.γ + P.ν * clampedGradientDiag P.L k)

theorem edp079_reference_quality_positive (P : EDP079PhysicalCalibration) (k : ℕ) :
    0 < edp079ReferenceQualityFactor P k := by
  have hf : 0 < edp079FreeBiharmonicFrequency P.L P.ε P.ρ k := by
    unfold edp079FreeBiharmonicFrequency
    exact div_pos (mul_pos (Real.sqrt_pos.2 P.hε)
      (Real.sqrt_pos.2 (clampedEigenvalue_pos P.hL k))) (Real.sqrt_pos.2 P.hρ)
  have hg := clampedGradientDiag_nonneg P.hL k
  exact div_pos (mul_pos P.hρ hf)
    (add_pos_of_pos_of_nonneg P.hγ (mul_nonneg P.hν.le hg))

/-- Bending/transport crossover scale for the convention in which κ
multiplies the first spatial derivative, not a tension term. -/
noncomputable def edp079BendingTransportScale (P : EDP079PhysicalCalibration) : ℝ :=
  (P.ε / P.κ) ^ (1 / 3 : ℝ)

theorem edp079_bending_transport_scale_positive (P : EDP079PhysicalCalibration) :
    0 < edp079BendingTransportScale P :=
  Real.rpow_pos_of_pos (div_pos P.hε P.hκ) _

/-- Modal projection of an external spatial source. A modal window condition
must be established separately for the chosen source and modes. -/
noncomputable def edp079SpatialPumpCoefficient
    (L : ℝ) (F : ℝ → ℝ → ℝ) (φ : ℕ → ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, F t x * φ k x

/-- The source coefficients vanish outside the prescribed finite modal
window. The interval is an index window, not automatically a THz band. -/
def EDP079PumpWindow (kmin kmax : ℕ) (F : ℕ → ℝ → ℝ) : Prop :=
  ∀ k t, (k < kmin ∨ kmax < k) → F k t = 0

/-- On the stated window, the work of the pump is exactly its finite sum
over selected coordinates. -/
theorem edp079_pump_window_power
    (N kmin kmax : ℕ) (F V : ℕ → ℝ → ℝ) (t : ℝ)
    (hF : EDP079PumpWindow kmin kmax F) :
    (∑ k ∈ Finset.range N, F k t * V k t) =
      ∑ k ∈ (Finset.range N).filter (fun k => kmin ≤ k ∧ k ≤ kmax),
        F k t * V k t := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k hk
  split_ifs with h
  · rfl
  · have hz : F k t = 0 := hF k t (by omega)
    simp [hz]

/-- The quadratic free part of a finite modal energy. Other forces are
accounted for explicitly in the power balance below. -/
noncomputable def edp079PumpedModalEnergy
    (N : ℕ) (ρ ε : ℝ) (lam : ℕ → ℝ) (A V : ℕ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, (ρ * (V k t) ^ 2 + ε * lam k * (A k t) ^ 2) / 2

/-- Exact finite-dimensional power balance, allowing a full viscosity
matrix and arbitrary nonlinear/transport forces. The latter are not
silently treated as conservative. -/
theorem edp079_pumped_modal_energy_derivative
    (N : ℕ) (ρ ε ν γ : ℝ) (lam : ℕ → ℝ) (G : ℕ → ℕ → ℝ)
    (A V W F R : ℕ → ℝ → ℝ) (t : ℝ)
    (hA : ∀ k ∈ Finset.range N, HasDerivAt (A k) (V k t) t)
    (hV : ∀ k ∈ Finset.range N, HasDerivAt (V k) (W k t) t)
    (hode : ∀ k ∈ Finset.range N,
      ρ * W k t + ε * lam k * A k t + γ * V k t +
        ν * (∑ j ∈ Finset.range N, G k j * V j t) + R k t = F k t) :
    HasDerivAt (edp079PumpedModalEnergy N ρ ε lam A V)
      (∑ k ∈ Finset.range N, V k t *
        (F k t - γ * V k t -
          ν * (∑ j ∈ Finset.range N, G k j * V j t) - R k t)) t := by
  unfold edp079PumpedModalEnergy
  apply HasDerivAt.fun_sum
  intro k hk
  have hd := (((hV k hk).pow 2).const_mul ρ).add
    ((((hA k hk).pow 2).const_mul (ε * lam k)))
  convert hd.div_const 2 using 1
  rw [← hode k hk]
  ring

/-- Integrated version of the finite modal balance, assuming the displayed
power is interval-integrable. -/
theorem edp079_pumped_modal_energy_integrated
    (N : ℕ) (ρ ε ν γ : ℝ) (lam : ℕ → ℝ) (G : ℕ → ℕ → ℝ)
    (A V W F R : ℕ → ℝ → ℝ) (a b : ℝ)
    (hA : ∀ s ∈ Set.uIcc a b, ∀ k ∈ Finset.range N,
      HasDerivAt (A k) (V k s) s)
    (hV : ∀ s ∈ Set.uIcc a b, ∀ k ∈ Finset.range N,
      HasDerivAt (V k) (W k s) s)
    (hode : ∀ s ∈ Set.uIcc a b, ∀ k ∈ Finset.range N,
      ρ * W k s + ε * lam k * A k s + γ * V k s +
        ν * (∑ j ∈ Finset.range N, G k j * V j s) + R k s = F k s)
    (hint : IntervalIntegrable (fun s =>
      ∑ k ∈ Finset.range N, V k s *
        (F k s - γ * V k s -
          ν * (∑ j ∈ Finset.range N, G k j * V j s) - R k s)) volume a b) :
    edp079PumpedModalEnergy N ρ ε lam A V b -
        edp079PumpedModalEnergy N ρ ε lam A V a =
      ∫ s in a..b, ∑ k ∈ Finset.range N, V k s *
        (F k s - γ * V k s -
          ν * (∑ j ∈ Finset.range N, G k j * V j s) - R k s) := by
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => edp079_pumped_modal_energy_derivative N ρ ε ν γ lam G A V W F R s
      (hA s hs) (hV s hs) (hode s hs)) hint

/-- A positive-semidefinite viscosity Gram matrix gives nonnegative
dissipation; no diagonalization assumption is made. -/
theorem edp079_pumped_modal_dissipation_nonnegative
    (N : ℕ) (ν γ : ℝ) (G : ℕ → ℕ → ℝ) (v : ℕ → ℝ)
    (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (hG : 0 ≤ ∑ k ∈ Finset.range N, v k *
      (∑ j ∈ Finset.range N, G k j * v j)) :
    0 ≤ γ * (∑ k ∈ Finset.range N, (v k) ^ 2) +
      ν * (∑ k ∈ Finset.range N, v k *
        (∑ j ∈ Finset.range N, G k j * v j)) := by
  positivity

/-- The actual second-order coefficient extracted from the background jets. -/
def edp079BackgroundAcousticStiffness (c : ℝ) (p w r : ℝ → ℝ) (x : ℝ) : ℝ :=
  -c * (3 * (w x) ^ 2 + 4 * p x * r x)

theorem edp079_background_stiffness_from_linearization
    (c : ℝ) (p w r : ℝ → ℝ) (x : ℝ) :
    edp079AcousticStiffness (edp079AcousticA c (w x))
        (2 * c * ((w x) ^ 2 + p x * r x))
        (2 * c * ((w x) ^ 2 + p x * r x)) =
      edp079BackgroundAcousticStiffness c p w r x :=
  edp079_acoustic_background_stiffness c (p x) (w x) (r x)

noncomputable def edp079AcousticSpeed (ρ : ℝ) (C : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.sqrt (C x / ρ)

/-- Frozen-background ray transit time. This is a geometric-acoustics
observable, not an exact travel time for the fourth-order damped PDE. -/
noncomputable def edp079AcousticTransitTime (a b ρ : ℝ) (C : ℝ → ℝ) : ℝ :=
  ∫ x in a..b, (edp079AcousticSpeed ρ C x)⁻¹

noncomputable def edp079AcousticTransitShift
    (a b ρ τref : ℝ) (C : ℝ → ℝ) : ℝ :=
  edp079AcousticTransitTime a b ρ C - τref

/-- The zero set is a degeneracy of the acoustic cone; identifying an
event horizon of the full dispersive PDE requires further hypotheses. -/
def EDP079AcousticDegeneracy (c : ℝ) (p w r : ℝ → ℝ) : Set ℝ :=
  {x | edp079BackgroundAcousticStiffness c p w r x = 0}

theorem edp079_acoustic_degeneracy_speed_zero
    (ρ c : ℝ) (p w r : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ EDP079AcousticDegeneracy c p w r) :
    edp079AcousticSpeed ρ (edp079BackgroundAcousticStiffness c p w r) x = 0 := by
  change edp079BackgroundAcousticStiffness c p w r x = 0 at hx
  simp [edp079AcousticSpeed, hx]

theorem edp079_acoustic_degeneracy_exists
    {a b c : ℝ} {u p w r : ℝ → ℝ}
    (hab : a < b) (hc : 0 ≤ c) (hu : ContinuousOn u (Set.Icc a b))
    (heq : u a = u b) (hup : ∀ x ∈ Set.Ioo a b, HasDerivAt u (p x) x)
    (hC : ContinuousOn (edp079BackgroundAcousticStiffness c p w r) (Set.Ioo a b))
    (hpos : ∃ y ∈ Set.Ioo a b, 0 < edp079BackgroundAcousticStiffness c p w r y) :
    ∃ x ∈ Set.Ioo a b, x ∈ EDP079AcousticDegeneracy c p w r := by
  obtain ⟨x, hx, hzero⟩ :=
    edp079_acoustic_equal_endpoints_degeneracy hab hc hu heq hup hC hpos
  exact ⟨x, hx, hzero⟩

/-- Exact transit time for a uniform acoustic patch. Its interpretation
as a physical transit requires strictly positive stiffness and density. -/
theorem edp079_acoustic_uniform_transit_time (a b ρ C : ℝ) :
    edp079AcousticTransitTime a b ρ (fun _ => C) =
      (b - a) / Real.sqrt (C / ρ) := by
  simp [edp079AcousticTransitTime, edp079AcousticSpeed,
    intervalIntegral.integral_const, div_eq_mul_inv]

/-- Pointwise speed bounds imply bounds on the frozen-background transit
time and its shift. Both the domain and continuity are explicit. -/
theorem edp079_acoustic_transit_shift_bounds
    {a b ρ Cmin Cmax τref : ℝ} {C : ℝ → ℝ}
    (hab : a ≤ b) (hρ : 0 < ρ) (hmin : 0 < Cmin)
    (hC : ContinuousOn C (Set.Icc a b))
    (hbounds : ∀ x ∈ Set.Icc a b, Cmin ≤ C x ∧ C x ≤ Cmax) :
    (b - a) / Real.sqrt (Cmax / ρ) - τref ≤
        edp079AcousticTransitShift a b ρ τref C ∧
      edp079AcousticTransitShift a b ρ τref C ≤
        (b - a) / Real.sqrt (Cmin / ρ) - τref := by
  have hCpos : ∀ x ∈ Set.Icc a b, 0 < C x :=
    fun x hx => lt_of_lt_of_le hmin (hbounds x hx).1
  have hmax : 0 < Cmax := lt_of_lt_of_le hmin (hbounds a ⟨le_rfl, hab⟩).1 |>.trans_le
    (hbounds a ⟨le_rfl, hab⟩).2
  have hs : ContinuousOn (fun x => (edp079AcousticSpeed ρ C x)⁻¹) (Set.Icc a b) := by
    apply ((hC.div_const ρ).sqrt).inv₀
    intro x hx
    exact (Real.sqrt_pos.2 (div_pos (hCpos x hx) hρ)).ne'
  have hi : IntervalIntegrable (fun x => (edp079AcousticSpeed ρ C x)⁻¹) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hs.integrableOn_Icc
  have hlo : ∀ x ∈ Set.Icc a b,
      (Real.sqrt (Cmax / ρ))⁻¹ ≤ (edp079AcousticSpeed ρ C x)⁻¹ := by
    intro x hx
    change (Real.sqrt (Cmax / ρ))⁻¹ ≤ (Real.sqrt (C x / ρ))⁻¹
    apply inv_le_inv₀ (Real.sqrt_pos.2 (div_pos hmax hρ))
      (Real.sqrt_pos.2 (div_pos (hCpos x hx) hρ)) |>.2
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hbounds x hx).2 hρ.le)
  have hhi : ∀ x ∈ Set.Icc a b,
      (edp079AcousticSpeed ρ C x)⁻¹ ≤ (Real.sqrt (Cmin / ρ))⁻¹ := by
    intro x hx
    change (Real.sqrt (C x / ρ))⁻¹ ≤ (Real.sqrt (Cmin / ρ))⁻¹
    apply inv_le_inv₀ (Real.sqrt_pos.2 (div_pos (hCpos x hx) hρ))
      (Real.sqrt_pos.2 (div_pos hmin hρ)) |>.2
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hbounds x hx).1 hρ.le)
  have hlow := intervalIntegral.integral_mono_on hab intervalIntegrable_const hi hlo
  have hhigh := intervalIntegral.integral_mono_on hab hi intervalIntegrable_const hhi
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hlow hhigh
  unfold edp079AcousticTransitShift edp079AcousticTransitTime
  simp only [div_eq_mul_inv] at hlow hhigh ⊢
  constructor <;> linarith

/-- An observed shift outside the certified interval enlarged by the
stated error tolerance rejects that conditional acoustic prediction. -/
theorem edp079_acoustic_shift_refuted
    {a b ρ Cmin Cmax τref observed tolerance : ℝ} {C : ℝ → ℝ}
    (hab : a ≤ b) (hρ : 0 < ρ) (hmin : 0 < Cmin)
    (hC : ContinuousOn C (Set.Icc a b))
    (hbounds : ∀ x ∈ Set.Icc a b, Cmin ≤ C x ∧ C x ≤ Cmax)
    (houtside : observed + tolerance <
        (b - a) / Real.sqrt (Cmax / ρ) - τref ∨
      (b - a) / Real.sqrt (Cmin / ρ) - τref < observed - tolerance) :
    ¬ |observed - edp079AcousticTransitShift a b ρ τref C| ≤ tolerance := by
  have hrange := edp079_acoustic_transit_shift_bounds (τref := τref) hab hρ hmin hC hbounds
  intro hclose
  have habs := abs_le.mp hclose
  rcases houtside with h | h <;> linarith [hrange.1, hrange.2, habs.1, habs.2]

#print axioms edp079_reference_frequency_positive
#print axioms edp079_reference_frequency_strictMono
#print axioms edp079_reference_quality_positive
#print axioms edp079_bending_transport_scale_positive
#print axioms edp079_pump_window_power
#print axioms edp079_pumped_modal_energy_derivative
#print axioms edp079_pumped_modal_energy_integrated
#print axioms edp079_pumped_modal_dissipation_nonnegative
#print axioms edp079_background_stiffness_from_linearization
#print axioms edp079_acoustic_degeneracy_speed_zero
#print axioms edp079_acoustic_degeneracy_exists
#print axioms edp079_acoustic_uniform_transit_time
#print axioms edp079_acoustic_transit_shift_bounds
#print axioms edp079_acoustic_shift_refuted

end EDP079

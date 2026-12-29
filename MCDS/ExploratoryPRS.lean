import MCDS.EDP079ShiftedDissipativityP10
import MCDS.CoupledModalGenerator
import MCDS.CoupledModalGenerator

open MeasureTheory
open EDP079
open MCDS.CoupledModalGenerator
open MCDS.GenerativeReduction
open MCDS.VariationalSpectralGenerator

namespace MCDS.ExploratoryPRS


/-- Seuil de décalage énergétique ω(ρ) d'EDP 079 : encode l'inertie rythmique ρ⁻¹
et le couplage de transport |κ|L. -/
noncomputable def edp079RhythmicShift (L ε c P κ ρ : ℝ) : ℝ :=

  |κ| * L * ((ε - 3 * c * P ^ 2)⁻¹ + ρ⁻¹)

/-- Déviation rythmique non signée (|Δt|) sur le graphe faible exact d'EDP 079. -/
noncomputable def edp079RhythmicDeviation {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ s : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (x q : edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) : ℝ :=
  (edp079PhaseEnergyNorm hL ε c ρ p w (s • x - q) /
    edp079PhaseEnergyNorm hL ε c ρ p w x) -
    (s - edp079RhythmicShift L ε c P κ ρ)

/-- Théorème 1 : Positivité de l'amplitude de déviation sur le graphe faible réel. -/
theorem edp079_rhythmic_deviation_nonneg {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ γ ν s : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε)
    (hρ : 0 < ρ) (hγ : 0 ≤ γ) (hν : 0 ≤ ν)
    (x q : edp079H02CurvatureCompletion hL × edp079P9SpatialLp L)
    (hx0 : x ≠ 0)
    (hgraph : (x, q) ∈ edp079TransportPhaseGraph hL ε c κ ρ γ ν p w) :
    0 ≤ edp079RhythmicDeviation hL ε c P κ ρ s p w x q := by
  have hnorm_ne : edp079PhaseEnergyNorm hL ε c ρ p w x ≠ 0 :=
    mt (edp079_phase_energy_norm_eq_zero_iff hL ε c P ρ p w hc hp hsmall hρ x).mp hx0
  have hnorm_pos : 0 < edp079PhaseEnergyNorm hL ε c ρ p w x :=
    lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hnorm_ne)
  have hapriori := edp079_transport_phase_real_resolvent_energy_bound hL ε c P κ ρ γ ν s p w
    hc hp hsmall hρ hγ hν x q hgraph
  unfold edp079RhythmicDeviation edp079RhythmicShift
  have hdiv : s - |κ| * L * ((ε - 3 * c * P ^ 2)⁻¹ + ρ⁻¹) ≤
      edp079PhaseEnergyNorm hL ε c ρ p w (s • x - q) /
        edp079PhaseEnergyNorm hL ε c ρ p w x :=
    (le_div_iff₀ hnorm_pos).mpr hapriori
  linarith

/-- Théorème 2 : Expression explicite de la déviation rythmique sur la résolvante réelle. -/
theorem edp079_rhythmic_deviation_resolvent_eq {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ γ ν s : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (hc : 0 ≤ c) (hp : ‖p‖ ≤ P) (hsmall : 3 * c * P ^ 2 < ε)
    (hρ : 0 < ρ) (hγ : 0 ≤ γ) (hν : 0 ≤ ν)
    (hs : edp079RhythmicShift L ε c P κ ρ < s)
    (f : edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) :
    let x := edp079TransportPhaseRealResolvent hL ε c P κ ρ γ ν s p w
      hc hp hsmall hρ hγ hν hs f
    edp079RhythmicDeviation hL ε c P κ ρ s p w x (s • x - f) =
      (edp079PhaseEnergyNorm hL ε c ρ p w f /
        edp079PhaseEnergyNorm hL ε c ρ p w x) -
        (s - edp079RhythmicShift L ε c P κ ρ) := by
  intro x
  unfold edp079RhythmicDeviation
  have hres : s • x - (s • x - f) = f := by abel
  rw [hres]

/-! ### Phase signée (Δt > 0 retard vs Δt < 0 avance) et conjugaison (+t ↔ -t) -/

/-- Lemme auxiliaire : négation du graphe faible réel. -/
theorem edp079_transport_phase_graph_neg {L : ℝ} (hL : 0 < L)
    (ε c κ ρ γ ν : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (x q : edp079H02CurvatureCompletion hL × edp079P9SpatialLp L)
    (hgraph : (x, q) ∈ edp079TransportPhaseGraph hL ε c κ ρ γ ν p w) :
    (-x, -q) ∈ edp079TransportPhaseGraph hL ε c κ ρ γ ν p w := by
  have h0 : ((0 : edp079H02CurvatureCompletion hL × edp079P9SpatialLp L),
      (0 : edp079H02CurvatureCompletion hL × edp079P9SpatialLp L)) ∈
      edp079TransportPhaseGraph hL ε c κ ρ γ ν p w :=
    ⟨0, by simp, by simp, fun φ => by simp⟩
  have hsub := edp079_transport_phase_graph_sub hL ε c κ ρ γ ν p w 0 x 0 q h0 hgraph
  simpa using hsub

/-- Théorème 3 (Conjugaison temporelle PRS : +t ↔ -t) :
Toute paire propre complexe (x.1, x.2) associée à la fréquence (a + ib)
admet une paire conjuguée (x.1, -x.2) associée à (a - ib). -/
theorem edp079_complex_phase_conjugate_symmetry {L : ℝ} (hL : 0 < L)
    (ε c κ ρ γ ν a b : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (x : (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) ×
      (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L))
    (heig : edp079ComplexPhaseEigenpair hL ε c κ ρ γ ν a b p w x) :
    edp079ComplexPhaseEigenpair hL ε c κ ρ γ ν a (-b) p w (x.1, -x.2) := by
  rcases heig with ⟨h₁, h₂⟩
  constructor
  · have h₁' : (x.1, a • x.1 - (-b) • (-x.2)) ∈
        edp079TransportPhaseGraph hL ε c κ ρ γ ν p w := by
      simpa [smul_neg] using h₁
    simpa using h₁'
  · have h₂_neg := edp079_transport_phase_graph_neg hL ε c κ ρ γ ν p w x.2 (b • x.1 + a • x.2) h₂
    have heq : (-x.2, -(b • x.1 + a • x.2)) = (-x.2, (-b) • x.1 + a • (-x.2)) := by
      congr 1
      module
    rw [heq] at h₂_neg
    simpa using h₂_neg

/-- Déviation rythmique signée (Δt_signed) :
porte le signe de la fréquence imaginaire b (retard b > 0 vs avance b < 0)
pondéré par le désajustement énergétique réel de la composante. -/
noncomputable def edp079SignedRhythmicDeviation {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ s a b : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (x : (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) ×
      (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L)) : ℝ :=
  b * edp079RhythmicDeviation hL ε c P κ ρ s p w x.1 (a • x.1 - b • x.2)

/-- Théorème 4 (Régimes de PRS : synchronisation pure, retard et avance de phase) :
1. Lorsque b = 0 (absence de composante imaginaire), Δt_signed = 0 (synchronisation pure).
2. Sous conjugaison (+t ↔ -t), la déviation signée s'inverse exactement :
   Δt_signed(x.1, -x.2, -b) = -Δt_signed(x.1, x.2, b). -/
theorem edp079_signed_rhythmic_deviation_zero_of_pure_real {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ s a : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (x : (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) ×
      (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L)) :
    edp079SignedRhythmicDeviation hL ε c P κ ρ s a 0 p w x = 0 := by
  simp [edp079SignedRhythmicDeviation]

theorem edp079_signed_rhythmic_deviation_conjugate_neg {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ s a b : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (x : (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) ×
      (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L)) :
    edp079SignedRhythmicDeviation hL ε c P κ ρ s a (-b) p w (x.1, -x.2) =
      -edp079SignedRhythmicDeviation hL ε c P κ ρ s a b p w x := by
  unfold edp079SignedRhythmicDeviation edp079RhythmicDeviation
  have h1 : a • x.1 - (-b) • (-x.2) = a • x.1 - b • x.2 := by
    simp [neg_smul, smul_neg]
  rw [h1]
  ring

/-- Théorème 5 (Dichotomie de signe pour un mode propre complexe non trivial) :
Si x.1 ≠ 0 et si l'écart de désajustement réel est strictement positif, alors :
- b > 0 entraîne Δt_signed > 0 (retard de phase / inertie massique positive),
- b < 0 entraîne Δt_signed < 0 (avance de phase / inertie massique négative). -/
theorem edp079_signed_rhythmic_deviation_lag_pos {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ s a b : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (x : (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) ×
      (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L))
    (hb : 0 < b)
    (hdev : 0 < edp079RhythmicDeviation hL ε c P κ ρ s p w x.1 (a • x.1 - b • x.2)) :
    0 < edp079SignedRhythmicDeviation hL ε c P κ ρ s a b p w x :=
  mul_pos hb hdev

theorem edp079_signed_rhythmic_deviation_lead_neg {L : ℝ} (hL : 0 < L)
    (ε c P κ ρ s a b : ℝ) (p w : Lp ℝ ⊤ (edp079P4SpaceMeasure L))
    (x : (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L) ×
      (edp079H02CurvatureCompletion hL × edp079P9SpatialLp L))
    (hb : b < 0)
    (hdev : 0 < edp079RhythmicDeviation hL ε c P κ ρ s p w x.1 (a • x.1 - b • x.2)) :
    edp079SignedRhythmicDeviation hL ε c P κ ρ s a b p w x < 0 :=
  mul_neg_of_neg_of_pos hb hdev

/-! ### Volet II : Couplage préspatial de synchronisation (Pilier XXXI) -/

/-- Désajustement préspatial de synchronisation Δ_sync(u, k) :
mesure l'excès du taux de relaxation couplé par rapport au taux diagonal isolé,
porté par le noyau non-diagonal K(k, j) = 1 / (k + j + 2) sur `InfiniteModalState`. -/
noncomputable def prespatialSyncMismatch
    (Psi : PrimitiveSpinorWaveField) (gamma kappa : Real)
    (u : InfiniteModalState) (k : Nat) : Real :=
  infiniteCoupledModalRate Psi gamma kappa u k -
    jacobiSpectralDecayRate Psi gamma k

/-- Identité explicite : le désajustement préspatial est égal au couplage
non-diagonal pondéré par le noyau 1/(k + j + 2). -/
theorem prespatial_sync_mismatch_eq_kernel_sum
    (Psi : PrimitiveSpinorWaveField) (gamma kappa : Real)
    (u : InfiniteModalState) (k : Nat) :
    prespatialSyncMismatch Psi gamma kappa u k =
      kappa * ∑' j : Nat, modalCouplingKernel k j * (u j) ^ 2 := by
  unfold prespatialSyncMismatch infiniteCoupledModalRate
  ring

/-- Théorème 6 (Positivité du désajustement préspatial) :
Pour κ > 0, l'interaction non-diagonale entre modes engendre un désajustement ≥ 0. -/
theorem prespatial_sync_mismatch_nonneg
    (Psi : PrimitiveSpinorWaveField) (gamma kappa : Real)
    (hkappa : 0 < kappa) (u : InfiniteModalState) (k : Nat) :
    0 ≤ prespatialSyncMismatch Psi gamma kappa u k := by
  rw [prespatial_sync_mismatch_eq_kernel_sum]
  apply mul_nonneg hkappa.le
  apply tsum_nonneg
  intro j
  have hW := modal_coupling_kernel_pos k j
  positivity

/-- Théorème 7 (Majoration universelle par l'énergie totale) :
Pour tout état d'énergie finie, le désajustement préspatial de chaque mode k
est borné par (κ / 2) * E_total(u). -/
theorem prespatial_sync_mismatch_le_half_energy
    (Psi : PrimitiveSpinorWaveField) (gamma kappa : Real)
    (hkappa : 0 < kappa) (u : InfiniteModalState)
    (hE : Summable (fun j : Nat => (u j) ^ 2)) (k : Nat) :
    prespatialSyncMismatch Psi gamma kappa u k ≤
      (kappa / 2) * infiniteTotalEnergy u := by
  rw [prespatial_sync_mismatch_eq_kernel_sum]
  have hterm : ∀ j : Nat,
      modalCouplingKernel k j * (u j) ^ 2 ≤ (1 / 2 : Real) * (u j) ^ 2 := by
    intro j
    have hK : modalCouplingKernel k j ≤ 1 / 2 := by
      unfold modalCouplingKernel
      have hden : (2 : Real) ≤ (k : Real) + (j : Real) + 2 := by
        have hk : (0 : Real) ≤ k := Nat.cast_nonneg k
        have hj : (0 : Real) ≤ j := Nat.cast_nonneg j
        linarith
      exact one_div_le_one_div_of_le (by norm_num) hden
    exact mul_le_mul_of_nonneg_right hK (sq_nonneg (u j))
  have hsum_le :
      (∑' j : Nat, modalCouplingKernel k j * (u j) ^ 2) ≤
        ∑' j : Nat, (1 / 2 : Real) * (u j) ^ 2 := by
    refine Summable.tsum_le_tsum hterm ?_ (hE.mul_left (1 / 2 : Real))
    exact Summable.of_nonneg_of_le
      (fun j => mul_nonneg (modal_coupling_kernel_pos k j).le (sq_nonneg (u j)))
      hterm
      (hE.mul_left (1 / 2 : Real))
  rw [tsum_mul_left] at hsum_le
  have hmul := mul_le_mul_of_nonneg_left hsum_le hkappa.le
  unfold infiniteTotalEnergy
  linarith

/-- Théorème 8 (Relaxation asymptotique vers la synchronisation préspatiale) :
Sous dynamique couplée de dimension infinie, le désajustement préspatial
Δ_sync(u_n, k) de chaque mode k converge vers 0 lorsque n → ∞. -/
theorem prespatial_sync_mismatch_tendsto_zero
    (Psi : PrimitiveSpinorWaveField) (gamma kappa dt : Real)
    (hgamma : 0 < gamma) (hkappa : 0 < kappa) (hdt : 0 < dt)
    (u0 : InfiniteModalState)
    (hE0 : Summable (fun j : Nat => (u0 j) ^ 2)) (k : Nat) :
    Filter.Tendsto
      (fun n : Nat =>
        prespatialSyncMismatch Psi gamma kappa
          (infiniteAmplitudeTraj Psi gamma kappa dt u0 n) k)
      Filter.atTop (nhds 0) := by
  have hEnergy :=
    infinite_energy_tendsto_zero Psi gamma kappa dt hgamma hkappa hdt u0 hE0
  have hUpper :
      Filter.Tendsto
        (fun n : Nat =>
          (kappa / 2) *
            infiniteTotalEnergy (infiniteAmplitudeTraj Psi gamma kappa dt u0 n))
        Filter.atTop (nhds 0) := by
    simpa using hEnergy.const_mul (kappa / 2)
  refine squeeze_zero
    (fun n => prespatial_sync_mismatch_nonneg Psi gamma kappa hkappa _ k)
    (fun n => ?_)
    hUpper
  apply prespatial_sync_mismatch_le_half_energy Psi gamma kappa hkappa _ _ k
  refine Summable.of_nonneg_of_le
    (fun j => sq_nonneg _)
    (fun j => ?_)
    hE0
  have hb := infinite_amplitude_energy_bound Psi gamma kappa dt hgamma hkappa hdt u0 n j
  have hq := modal_attenuation_strictly_contractive Psi gamma dt hgamma hdt j
  have hpow : (modalAttenuationFactor Psi gamma dt j) ^ (2 * n) ≤ 1 :=
    pow_le_one₀ hq.1.le hq.2.1.le
  nlinarith [sq_nonneg (u0 j)]

end MCDS.ExploratoryPRS

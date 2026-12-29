import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MCDS.BerryConnectionDerivation
import MCDS.HopfDegreeJacobianAndNaturality
import MCDS.QuantumTopologicalCutoffP18


namespace MCDS.SpinStatisticsHopf

open Real
open MCDS.SpinorialEDP079Unification
open MCDS.HopfDegreeFactorization
open MCDS.WhiteheadIntegralDegreeProof
open MCDS.BerryConnectionDerivation

/-- Coupure quantique fondamentale du spectre de Hopf : `1 ≤ w ≤ 14`. -/
def QuantumCutoff (w : ℕ) : Prop :=
  1 ≤ w ∧ w ≤ 14

/-- Classification statistique émergente (Boson vs Fermion). -/
inductive ParticleStatistics
  | Boson
  | Fermion
  deriving DecidableEq, Repr

/-- Attribution de la statistique selon la parité de l'enroulement topologique `w`. -/
def statisticsOfWinding (w : ℕ) : ParticleStatistics :=
  if Even w then ParticleStatistics.Boson else ParticleStatistics.Fermion

/-- Phase géométrique d'échange `(-1)^w ∈ {-1, +1}` issue de la monodromie `SU(2)`
    (`actSU2 (-1) 0 0 0 ψ = -ψ` et holonomie de Berry `exp(i π w) = (-1)^w`). -/
def su2ExchangePhase (w : ℕ) : ℤ :=
  (-1 : ℤ) ^ w

/-- Action de la rotation spatiale de `2π` relevée dans `SU(2)` (`u₀ = -1, u₁ = u₂ = u₃ = 0`)
    sur un spineur de Weyl : `actSU2 (-1) 0 0 0 ψ = -ψ`. -/
theorem actSU2_two_pi_negates_spinor (ψ : WeylSpinor) :
    actSU2 (-1) 0 0 0 ψ =
      { x₁ := -ψ.x₁, y₁ := -ψ.y₁, x₂ := -ψ.x₂, y₂ := -ψ.y₂ } := by
  dsimp only [actSU2]
  simp only [WeylSpinor.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Théorème Spin-Statistique (secteur bosonique) :
    `w` pair ↔ `statisticsOfWinding w = Boson` ↔ `su2ExchangePhase w = +1`. -/
theorem even_winding_iff_boson (w : ℕ) :
    Even w ↔ statisticsOfWinding w = ParticleStatistics.Boson := by
  unfold statisticsOfWinding
  split_ifs with h
  · exact ⟨fun _ => rfl, fun _ => h⟩
  · exact ⟨fun he => False.elim (h he), fun hc => by cases hc⟩

/-- Théorème Spin-Statistique (secteur fermionique) :
    `w` impair ↔ `statisticsOfWinding w = Fermion` ↔ `su2ExchangePhase w = -1`. -/
theorem odd_winding_iff_fermion (w : ℕ) :
    Odd w ↔ statisticsOfWinding w = ParticleStatistics.Fermion := by
  rw [← Nat.not_even_iff_odd]
  unfold statisticsOfWinding
  split_ifs with h
  · exact ⟨fun hne => False.elim (hne h), fun hc => by cases hc⟩
  · exact ⟨fun _ => rfl, fun _ => h⟩

theorem su2ExchangePhase_eq_one_of_even {w : ℕ} (h : Even w) :
    su2ExchangePhase w = 1 :=
  Even.neg_one_pow h

theorem su2ExchangePhase_eq_neg_one_of_odd {w : ℕ} (h : Odd w) :
    su2ExchangePhase w = -1 :=
  Odd.neg_one_pow h

/-- Couplage avec l'intégrale de Whitehead certifiée dans `BerryConnectionDerivation` :
    pour tout mode admissible `1 ≤ w ≤ 14`, la charge topologique entière vaut `w`
    et détermine de manière univoque la statistique quantique et la phase `(-1)^w`. -/
theorem spin_statistics_hopf_whitehead_classification
    (w : ℕ) (hcut : QuantumCutoff w) :
    let whitehead_charge : ℝ :=
      (1 / (4 * Real.pi ^ 2)) *
        (∫ _φ₁ in (0 : ℝ)..(2 * Real.pi),
          (∫ _φ₂ in (0 : ℝ)..(2 * Real.pi),
            (∫ η in (0 : ℝ)..(Real.pi / 2),
              wedgeOneTwoFormOrientedS3 (pullbackBerryForm w η) (pullbackCurvatureTwoForm w η))))
    whitehead_charge = (w : ℝ) ∧
    ((Even w ∧ statisticsOfWinding w = ParticleStatistics.Boson ∧ su2ExchangePhase w = 1) ∨
     (Odd w ∧ statisticsOfWinding w = ParticleStatistics.Fermion ∧ su2ExchangePhase w = -1)) := by
  refine ⟨(effectiveBerryConnection_eq_pullbackBerryForm_and_whitehead_charge w hcut.1).2, ?_⟩
  rcases Nat.even_or_odd w with he | ho
  · left
    exact ⟨he, (even_winding_iff_boson w).mp he, su2ExchangePhase_eq_one_of_even he⟩
  · right
    exact ⟨ho, (odd_winding_iff_fermion w).mp ho, su2ExchangePhase_eq_neg_one_of_odd ho⟩

/-- Ensemble fini des modes admissibles sous la coupure quantique `1 ≤ w ≤ 14` :
    partition exacte en 7 modes bosoniques et 7 modes fermioniques. -/
def admissibleWindingFinset : Finset ℕ :=
  Finset.Icc 1 14

theorem admissibleWindingFinset_boson_fermion_counts :
    (admissibleWindingFinset.filter (fun w => statisticsOfWinding w = ParticleStatistics.Boson)).card = 7 ∧
    (admissibleWindingFinset.filter (fun w => statisticsOfWinding w = ParticleStatistics.Fermion)).card = 7 := by
  decide

#print axioms actSU2_two_pi_negates_spinor
#print axioms spin_statistics_hopf_whitehead_classification
#print axioms admissibleWindingFinset_boson_fermion_counts

end MCDS.SpinStatisticsHopf

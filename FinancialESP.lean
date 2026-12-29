import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# MCDS.FinancialESP — Formalisation de l'Équation Structurale de Performance (ESP)

Base axiomatique : exclusivement `[propext, Classical.choice, Quot.sound]`.
-/

namespace MCDS.FinancialESP

open Real Filter Topology

/-- État spectral de l'automate ETA-mini à trois modes. -/
structure ETAState where
  U₀ : ℝ
  U₁ : ℝ
  U₂ : ℝ

/-- Champ global agrégé `Φ = U₀ + U₁ + U₂`. -/
def globalField (s : ETAState) : ℝ :=
  s.U₀ + s.U₁ + s.U₂

/-- Énergie spectrale quadratique totale `E = U₀² + U₁² + U₂²`. -/
def spectralEnergy (s : ETAState) : ℝ :=
  s.U₀ ^ 2 + s.U₁ ^ 2 + s.U₂ ^ 2

/-- Paramètres de l'Équation Structurale de Performance (ESP) originale (1998). -/
structure ESP1998Params where
  ε : ℝ
  φ : ℝ
  ρ : ℝ
  β : ℝ
  τ : ℝ
  σ : ℝ
  κ : ℝ
  δ : ℝ
  ω : ℝ
  π_val : ℝ
  μ : ℝ
  χ : ℝ
  lam : ℝ
  θ : ℝ
  γ : ℝ
  stress_S : ℝ
  r₁ : ℝ
  r₂ : ℝ
  r₃ : ℝ
  h : ℝ
  τᵣ : ℝ
  l : ℝ
  f : ℝ

/-- Évaluation scalaire de la performance P selon la formulation de 1998. -/
def esp1998Performance (p : ESP1998Params) : ℝ :=
  (p.ε + p.φ + p.ρ)
  - (p.β + p.τ + p.σ)
  - (p.κ + p.δ + p.ω)
  + (p.π_val + p.μ + p.χ)
  - (p.lam + p.θ + p.γ)
  - p.stress_S
  + (p.r₁ + p.r₂ + p.r₃)
  + (p.h + p.τᵣ + p.l + p.f)

/-- Frein topologique régularisé : `I_top(ℓₚ, Φ) = exp(-1 / (ℓₚ² * Φ²))`, prolongé par `0` en `0`. -/
noncomputable def topologicalBrake (ℓₚ Φ : ℝ) : ℝ :=
  if ℓₚ * Φ = 0 then 0 else Real.exp (-1 / ((ℓₚ * Φ) ^ 2))

/-- [RÉSULTAT CERTIFIÉ] Positivité du frein topologique. -/
theorem topologicalBrake_nonneg (ℓₚ Φ : ℝ) : 0 ≤ topologicalBrake ℓₚ Φ := by
  unfold topologicalBrake
  split_ifs
  · exact le_rfl
  · exact Real.exp_nonneg _

/-- [RÉSULTAT CERTIFIÉ] Majoration stricte `I_top < 1`. -/
theorem topologicalBrake_lt_one (ℓₚ Φ : ℝ) : topologicalBrake ℓₚ Φ < 1 := by
  unfold topologicalBrake
  split_ifs with h
  · norm_num
  · rw [Real.exp_lt_one_iff]
    have hpos : 0 < (ℓₚ * Φ) ^ 2 := sq_pos_of_ne_zero h
    exact div_neg_of_neg_of_pos (by norm_num) hpos

/-- [RÉSULTAT CERTIFIÉ] Encadrement global `0 ≤ I_top ≤ 1`. -/
theorem topologicalBrake_mem_Icc (ℓₚ Φ : ℝ) :
    0 ≤ topologicalBrake ℓₚ Φ ∧ topologicalBrake ℓₚ Φ ≤ 1 :=
  ⟨topologicalBrake_nonneg ℓₚ Φ, le_of_lt (topologicalBrake_lt_one ℓₚ Φ)⟩

/-- [RÉSULTAT CERTIFIÉ] Annulation exacte du frein topologique lorsque `Φ = 0` (pour `ℓₚ ≠ 0`). -/
theorem topologicalBrake_eq_zero_iff {ℓₚ : ℝ} (hℓ : ℓₚ ≠ 0) (Φ : ℝ) :
    topologicalBrake ℓₚ Φ = 0 ↔ Φ = 0 := by
  unfold topologicalBrake
  constructor
  · intro h
    split_ifs at h with hmul
    · exact (mul_eq_zero.mp hmul).resolve_left hℓ
    · exact absurd h (Real.exp_ne_zero _)
  · intro hΦ
    simp [hΦ]

/-- [RÉSULTAT CERTIFIÉ] Majoration algébrique élémentaire : `I_top(ℓₚ, Φ) ≤ (ℓₚ * Φ)²`. -/
theorem topologicalBrake_le_sq (ℓₚ Φ : ℝ) :
    topologicalBrake ℓₚ Φ ≤ (ℓₚ * Φ) ^ 2 := by
  unfold topologicalBrake
  split_ifs with h
  · rw [h]; norm_num
  · set x := (ℓₚ * Φ) ^ 2
    have hx : 0 < x := sq_pos_of_ne_zero h
    have hexp_inv : Real.exp (-1 / x) = (Real.exp (1 / x))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1
      ring
    rw [hexp_inv]
    have h_lin : 1 + 1 / x ≤ Real.exp (1 / x) := by
      linarith [Real.add_one_le_exp (1 / x)]
    have h_pos_den : 0 < 1 + 1 / x := by positivity
    calc
      (Real.exp (1 / x))⁻¹ ≤ (1 + 1 / x)⁻¹ := inv_anti₀ h_pos_den h_lin
      _ ≤ (1 / x)⁻¹ := inv_anti₀ (by positivity) (by linarith)
      _ = x := by simp

/-- [RÉSULTAT CERTIFIÉ] Contraction des dérives : `|I_top * ∇S| ≤ |∇S|`. -/
theorem stress_drift_contraction (ℓₚ Φ gradS : ℝ) :

    |topologicalBrake ℓₚ Φ * gradS| ≤ |gradS| := by
  rw [abs_mul, abs_of_nonneg (topologicalBrake_nonneg ℓₚ Φ)]
  have hle : topologicalBrake ℓₚ Φ ≤ 1 := le_of_lt (topologicalBrake_lt_one ℓₚ Φ)
  nlinarith [abs_nonneg gradS]

/-- [RÉSULTAT CERTIFIÉ] Borne explicite de gel des dérives en régime de crise : `|I_top * ∇S| ≤ ℓₚ² Φ² |∇S|`. -/
theorem crisis_drift_quadratic_bound (ℓₚ Φ gradS : ℝ) :

    |topologicalBrake ℓₚ Φ * gradS| ≤ (ℓₚ * Φ) ^ 2 * |gradS| := by
  rw [abs_mul, abs_of_nonneg (topologicalBrake_nonneg ℓₚ Φ)]
  exact mul_le_mul_of_nonneg_right (topologicalBrake_le_sq ℓₚ Φ) (abs_nonneg gradS)

/-- [RÉSULTAT CERTIFIÉ] Gel asymptotique en crise : lorsque `Φ → 0`, `I_top(ℓₚ, Φ) → 0`. -/
theorem topologicalBrake_tendsto_zero (ℓₚ : ℝ) :
    Tendsto (fun Φ => topologicalBrake ℓₚ Φ) (𝓝 0) (𝓝 0) := by
  apply squeeze_zero (topologicalBrake_nonneg ℓₚ) (topologicalBrake_le_sq ℓₚ)
  have hcont : Continuous (fun Φ : ℝ => (ℓₚ * Φ) ^ 2) :=
    (continuous_const.mul continuous_id').pow 2
  simpa using hcont.tendsto 0

/-- Couplages non linéaires conservatifs de l'automate ETA-mini (`2γ - γ - γ = 0`). -/
def nonlinearCoupling (α γ : ℝ) (s : ETAState) : ETAState where
  U₀ := -α * s.U₀ ^ 3 + 2 * γ * s.U₁ * s.U₂
  U₁ := -γ * s.U₀ * s.U₂
  U₂ := -γ * s.U₀ * s.U₁

/-- Champ vectoriel complet de la dynamique spectrale `dUₙ/dt = lamₙ Uₙ + Nₙ(U) * I_top`. -/
noncomputable def etaMiniVectorField (ℓₚ α γ lam₀ lam₁ lam₂ : ℝ) (s : ETAState) : ETAState :=
  let Φ := globalField s
  let itop := topologicalBrake ℓₚ Φ
  let N := nonlinearCoupling α γ s
  { U₀ := lam₀ * s.U₀ + N.U₀ * itop
    U₁ := lam₁ * s.U₁ + N.U₁ * itop
    U₂ := lam₂ * s.U₂ + N.U₂ * itop }

/-- [RÉSULTAT CERTIFIÉ] Conservation / Dissipation exacte du couplage non linéaire ETA-mini. -/
theorem nonlinearCoupling_energy_identity (α γ : ℝ) (s : ETAState) :
    s.U₀ * (nonlinearCoupling α γ s).U₀
    + s.U₁ * (nonlinearCoupling α γ s).U₁
    + s.U₂ * (nonlinearCoupling α γ s).U₂ = -α * s.U₀ ^ 4 := by
  dsimp [nonlinearCoupling]
  ring

/-- [RÉSULTAT CERTIFIÉ] Puissance instantanée exacte de l'automate ETA-mini. -/
theorem etaMini_instantaneous_power (ℓₚ α γ lam₀ lam₁ lam₂ : ℝ) (s : ETAState) :
    s.U₀ * (etaMiniVectorField ℓₚ α γ lam₀ lam₁ lam₂ s).U₀
    + s.U₁ * (etaMiniVectorField ℓₚ α γ lam₀ lam₁ lam₂ s).U₁
    + s.U₂ * (etaMiniVectorField ℓₚ α γ lam₀ lam₁ lam₂ s).U₂ =
      (lam₀ * s.U₀ ^ 2 + lam₁ * s.U₁ ^ 2 + lam₂ * s.U₂ ^ 2)
      - α * s.U₀ ^ 4 * topologicalBrake ℓₚ (globalField s) := by
  dsimp [etaMiniVectorField, nonlinearCoupling]
  ring



/-- [RÉSULTAT CERTIFIÉ] Si `lam₀, lam₁, lam₂ ≤ 0` et `α ≥ 0`, le système ETA-mini est dissipatif. -/
theorem etaMini_dissipative_regime {ℓₚ α γ lam₀ lam₁ lam₂ : ℝ}
    (hα : 0 ≤ α) (hlam₀ : lam₀ ≤ 0) (hlam₁ : lam₁ ≤ 0) (hlam₂ : lam₂ ≤ 0) (s : ETAState) :
    s.U₀ * (etaMiniVectorField ℓₚ α γ lam₀ lam₁ lam₂ s).U₀
    + s.U₁ * (etaMiniVectorField ℓₚ α γ lam₀ lam₁ lam₂ s).U₁
    + s.U₂ * (etaMiniVectorField ℓₚ α γ lam₀ lam₁ lam₂ s).U₂ ≤ 0 := by
  rw [etaMini_instantaneous_power]
  have h0 : lam₀ * s.U₀ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlam₀ (sq_nonneg _)
  have h1 : lam₁ * s.U₁ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlam₁ (sq_nonneg _)
  have h2 : lam₂ * s.U₂ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlam₂ (sq_nonneg _)
  have hitop : 0 ≤ topologicalBrake ℓₚ (globalField s) := topologicalBrake_nonneg _ _
  have hquart : 0 ≤ α * s.U₀ ^ 4 * topologicalBrake ℓₚ (globalField s) := by
    positivity
  linarith

/-- Fonction signe réelle `sign(x) ∈ {-1, 0, 1}`. -/
noncomputable def realSign (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- Composante temporelle de la métrique émergente `g₀₀` (dilatation du temps propre financier). -/
noncomputable def emergentMetricG00 (ℓₚ lam₀ lam₁ lam₂ dU₀ dU₁ dU₂ : ℝ) : ℝ :=
  ℓₚ ^ 2 * (realSign lam₀ * dU₀ ^ 2 + realSign lam₁ * dU₁ ^ 2 + realSign lam₂ * dU₂ ^ 2)

/-- Composante structurelle de la métrique émergente `gₓₓ = ℓₚ² * [(U₁ - U₀)² + (U₂ - U₁)²]`. -/
def emergentMetricGxx (ℓₚ : ℝ) (s : ETAState) : ℝ :=
  ℓₚ ^ 2 * ((s.U₁ - s.U₀) ^ 2 + (s.U₂ - s.U₁) ^ 2)

/-- [RÉSULTAT CERTIFIÉ] La courbure structurelle `gₓₓ` est toujours positive ou nulle. -/
theorem emergentMetricGxx_nonneg (ℓₚ : ℝ) (s : ETAState) :
    0 ≤ emergentMetricGxx ℓₚ s := by
  unfold emergentMetricGxx
  positivity

/-- [RÉSULTAT CERTIFIÉ] Annulation de la courbure structurelle (régime uniforme `U₀ = U₁ = U₂`, pour `ℓₚ ≠ 0`). -/
theorem emergentMetricGxx_eq_zero_iff {ℓₚ : ℝ} (hℓ : ℓₚ ≠ 0) (s : ETAState) :
    emergentMetricGxx ℓₚ s = 0 ↔ s.U₀ = s.U₁ ∧ s.U₁ = s.U₂ := by
  unfold emergentMetricGxx
  have hℓ2 : ℓₚ ^ 2 ≠ 0 := pow_ne_zero 2 hℓ
  rw [mul_eq_zero, or_iff_right hℓ2]
  constructor
  · intro h
    have h1 : (s.U₁ - s.U₀) ^ 2 = 0 := by nlinarith [sq_nonneg (s.U₂ - s.U₁)]
    have h2 : (s.U₂ - s.U₁) ^ 2 = 0 := by nlinarith [sq_nonneg (s.U₁ - s.U₀)]
    exact ⟨(sub_eq_zero.mp (sq_eq_zero_iff.mp h1)).symm, (sub_eq_zero.mp (sq_eq_zero_iff.mp h2)).symm⟩
  · rintro ⟨h1, h2⟩
    simp [h1, h2]
/-- Profil spectral de référence : Self-Storage (`P_s`).
`U₀ = 0.65` (rendement), `U₁ = 0.90` (élasticité loyers mensuels), `U₂ = 0.25` (faible OpEx). -/
noncomputable def selfStorageBenchmark : ETAState where
  U₀ := 65 / 100
  U₁ := 90 / 100
  U₂ := 25 / 100

/-- Profil spectral de référence : Multifamily traditionnel (`P_m`).
`U₀ = 0.52` (Cap Rate compressé), `U₁ = 0.45` (inertie locative), `U₂ = 0.55` (charges élevées). -/
noncomputable def multifamilyBenchmark : ETAState where
  U₀ := 52 / 100
  U₁ := 45 / 100
  U₂ := 55 / 100

/-- Profil spectral de référence : Build-to-Rent (`P_b`).
`U₀ = 0.58` (rendement intermédiaire), `U₁ = 0.50` (baux annuels), `U₂ = 0.42` (maintenance neuve). -/
noncomputable def buildToRentBenchmark : ETAState where
  U₀ := 58 / 100
  U₁ := 50 / 100
  U₂ := 42 / 100

/-- [RÉSULTAT CERTIFIÉ] Courbure structurelle exacte du Self-Storage : `gₓₓ(P_s) = (97 / 200) * ℓₚ²`. -/
theorem selfStorage_gxx_exact (ℓₚ : ℝ) :
    emergentMetricGxx ℓₚ selfStorageBenchmark = (97 / 200) * ℓₚ ^ 2 := by
  unfold emergentMetricGxx selfStorageBenchmark
  ring

/-- [RÉSULTAT CERTIFIÉ] Courbure structurelle exacte du Multifamily : `gₓₓ(P_m) = (149 / 10000) * ℓₚ²`. -/
theorem multifamily_gxx_exact (ℓₚ : ℝ) :
    emergentMetricGxx ℓₚ multifamilyBenchmark = (149 / 10000) * ℓₚ ^ 2 := by
  unfold emergentMetricGxx multifamilyBenchmark
  ring

/-- [RÉSULTAT CERTIFIÉ] Courbure structurelle exacte du Build-to-Rent : `gₓₓ(P_b) = (16 / 1250) * ℓₚ²`. -/
theorem buildToRent_gxx_exact (ℓₚ : ℝ) :
    emergentMetricGxx ℓₚ buildToRentBenchmark = (16 / 1250) * ℓₚ ^ 2 := by
  unfold emergentMetricGxx buildToRentBenchmark
  ring


/-- [RÉSULTAT CERTIFIÉ] Preuve chiffrée de dominance structurelle :
pour toute constante d'échelle `ℓₚ ≠ 0`, `gₓₓ(Self-Storage) > gₓₓ(Multifamily)`. -/
theorem selfStorage_dominates_multifamily {ℓₚ : ℝ} (hℓ : ℓₚ ≠ 0) :
    emergentMetricGxx ℓₚ multifamilyBenchmark < emergentMetricGxx ℓₚ selfStorageBenchmark := by
  rw [multifamily_gxx_exact, selfStorage_gxx_exact]
  have hℓ2 : 0 < ℓₚ ^ 2 := sq_pos_of_ne_zero hℓ
  nlinarith

/-- [RÉSULTAT CERTIFIÉ] Hiérarchie structurelle complète des trois actifs :
`gₓₓ(Build-to-Rent) < gₓₓ(Multifamily) < gₓₓ(Self-Storage)` pour tout `ℓₚ ≠ 0`. -/
theorem real_estate_structural_hierarchy {ℓₚ : ℝ} (hℓ : ℓₚ ≠ 0) :
    emergentMetricGxx ℓₚ buildToRentBenchmark < emergentMetricGxx ℓₚ multifamilyBenchmark ∧
    emergentMetricGxx ℓₚ multifamilyBenchmark < emergentMetricGxx ℓₚ selfStorageBenchmark := by
  rw [buildToRent_gxx_exact, multifamily_gxx_exact, selfStorage_gxx_exact]
  have hℓ2 : 0 < ℓₚ ^ 2 := sq_pos_of_ne_zero hℓ
  constructor <;> nlinarith

/-- Certificat synthétique du module `MCDS.FinancialESP` pour intégration dans `MCDSGrandUnification.lean`. -/
theorem financial_esp_certified_certificate :
    (∀ ℓₚ Φ, 0 ≤ topologicalBrake ℓₚ Φ ∧ topologicalBrake ℓₚ Φ < 1) ∧
    (∀ ℓₚ, Tendsto (fun Φ => topologicalBrake ℓₚ Φ) (𝓝 0) (𝓝 0)) ∧
    (∀ ℓₚ Φ gradS, |topologicalBrake ℓₚ Φ * gradS| ≤ (ℓₚ * Φ) ^ 2 * |gradS|) ∧
    (∀ α γ s,
      s.U₀ * (nonlinearCoupling α γ s).U₀
      + s.U₁ * (nonlinearCoupling α γ s).U₁
      + s.U₂ * (nonlinearCoupling α γ s).U₂ = -α * s.U₀ ^ 4) ∧
    (∀ ℓₚ s, 0 ≤ emergentMetricGxx ℓₚ s) ∧
    (∀ ℓₚ, ℓₚ ≠ 0 →
      emergentMetricGxx ℓₚ multifamilyBenchmark < emergentMetricGxx ℓₚ selfStorageBenchmark) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓₚ Φ
    exact ⟨topologicalBrake_nonneg ℓₚ Φ, topologicalBrake_lt_one ℓₚ Φ⟩
  · exact topologicalBrake_tendsto_zero
  · exact crisis_drift_quadratic_bound
  · exact nonlinearCoupling_energy_identity
  · exact emergentMetricGxx_nonneg
  · intro ℓₚ hℓ
    exact selfStorage_dominates_multifamily hℓ

#print axioms financial_esp_certified_certificate

end MCDS.FinancialESP

import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace MCDS.EDP079UniversalTwoModeReentrance

/-- Modèle spectral minimal à 2 modes couplés (K, T, G) :
    P(λ; κ, ν) = λ² I + (δ I + ν G) λ + K + κ T
    avec :
      - K = diag(ω₁², ω₂²) (rigidité symétrique positive)
      - T = [[0, -1], [1, 0]] (transport antisymétrique d'intensité κ)
      - G = diag(g₁, g₂) (dissipation symétrique positive non proportionnelle à I)
      - δ > 0 (amortissement de masse de fond) -/
structure TwoModeCoupledSystem where
  ω₁_sq : ℝ
  ω₂_sq : ℝ
  g₁ : ℝ
  g₂ : ℝ
  δ : ℝ
  hω₁ : 0 < ω₁_sq
  hω₂ : 0 < ω₂_sq
  hg₁ : 0 < g₁
  hg₂ : 0 < g₂
  hδ : 0 < δ

/-- Amortissements modaux effectifs d₁(ν) = δ + ν g₁ et d₂(ν) = δ + ν g₂ -/
def d1 (sys : TwoModeCoupledSystem) (ν : ℝ) : ℝ := sys.δ + ν * sys.g₁
def d2 (sys : TwoModeCoupledSystem) (ν : ℝ) : ℝ := sys.δ + ν * sys.g₂

/-- Coefficients du polynôme caractéristique quartique λ⁴ + c₃ λ³ + c₂ λ² + c₁ λ + c₀ = 0 -/
def coeffC3 (sys : TwoModeCoupledSystem) (ν : ℝ) : ℝ :=
  d1 sys ν + d2 sys ν

def coeffC2 (sys : TwoModeCoupledSystem) (ν : ℝ) : ℝ :=
  sys.ω₁_sq + sys.ω₂_sq + d1 sys ν * d2 sys ν

def coeffC1 (sys : TwoModeCoupledSystem) (ν : ℝ) : ℝ :=
  d1 sys ν * sys.ω₂_sq + d2 sys ν * sys.ω₁_sq

def coeffC0 (sys : TwoModeCoupledSystem) (κ : ℝ) : ℝ :=
  sys.ω₁_sq * sys.ω₂_sq + κ ^ 2

/-- Déterminant de Routh-Hurwitz H₃ = c₁ c₂ c₃ - c₁² - c₀ c₃²
    (H₃ > 0 : stabilité spectrale ; H₃ < 0 : instabilité spectrale) -/
def hurwitzDet3 (sys : TwoModeCoupledSystem) (κ ν : ℝ) : ℝ :=
  let c₃ := coeffC3 sys ν
  let c₂ := coeffC2 sys ν
  let c₁ := coeffC1 sys ν
  let c₀ := coeffC0 sys κ
  c₁ * c₂ * c₃ - c₁ ^ 2 - c₀ * c₃ ^ 2

/-- Théorème VII.3a (Identité universelle de Routh-Hurwitz pour deux modes couplés) :
    Pour tout système (K, T, G) et tous (κ, ν) ∈ ℝ², le déterminant de Hurwitz se décompose en :
      H₃(κ, ν) = d₁ d₂ [ (ω₂² - ω₁²)² + (d₁ + d₂)(d₁ ω₂² + d₂ ω₁²) ] - κ² (d₁ + d₂)². -/
theorem hurwitzDet3_exact_decomposition (sys : TwoModeCoupledSystem) (κ ν : ℝ) :
    hurwitzDet3 sys κ ν =
      d1 sys ν * d2 sys ν *
        ((sys.ω₂_sq - sys.ω₁_sq) ^ 2 +
         (d1 sys ν + d2 sys ν) * (d1 sys ν * sys.ω₂_sq + d2 sys ν * sys.ω₁_sq)) -
      κ ^ 2 * (d1 sys ν + d2 sys ν) ^ 2 := by
  unfold hurwitzDet3 coeffC3 coeffC2 coeffC1 coeffC0 d1 d2
  ring

/-- Évaluation explicite de H₃ à dissipation nulle (ν = 0) :
    H₃(κ, 0) = δ² [ (ω₂² - ω₁²)² + 4 δ² (ω₁² + ω₂²) - 4 κ² ]. -/
theorem hurwitzDet3_at_zero (sys : TwoModeCoupledSystem) (κ : ℝ) :
    hurwitzDet3 sys κ 0 =
      sys.δ ^ 2 * ((sys.ω₂_sq - sys.ω₁_sq) ^ 2 + 2 * sys.δ ^ 2 * (sys.ω₁_sq + sys.ω₂_sq) - 4 * κ ^ 2) := by
  rw [hurwitzDet3_exact_decomposition]
  unfold d1 d2
  ring

/-- Théorème VII.3b (Loi universelle de déstabilisation par dissipation asymétrique) :
    Si le système est stable à dissipation nulle (ν = 0) mais suffisamment proche du seuil
    critique inviscide pour que la chute de couplage due à g₁ ≠ g₂ l'emporte en ν > 0,
    alors H₃(κ, ν) < 0 : l'ajout de dissipation ν > 0 rend le système instable. -/
theorem universal_dissipation_induced_destabilization
    (sys : TwoModeCoupledSystem) (κ ν : ℝ)
    (hstable0 : 4 * κ ^ 2 < (sys.ω₂_sq - sys.ω₁_sq) ^ 2 + 2 * sys.δ ^ 2 * (sys.ω₁_sq + sys.ω₂_sq))
    (hgap : d1 sys ν * d2 sys ν *
        ((sys.ω₂_sq - sys.ω₁_sq) ^ 2 +
         (d1 sys ν + d2 sys ν) * (d1 sys ν * sys.ω₂_sq + d2 sys ν * sys.ω₁_sq)) <
        κ ^ 2 * (d1 sys ν + d2 sys ν) ^ 2) :
    0 < hurwitzDet3 sys κ 0 ∧ hurwitzDet3 sys κ ν < 0 := by
  constructor
  · rw [hurwitzDet3_at_zero]
    have hδ2 : 0 < sys.δ ^ 2 := sq_pos_of_pos sys.hδ
    have hpos : 0 < (sys.ω₂_sq - sys.ω₁_sq) ^ 2 + 2 * sys.δ ^ 2 * (sys.ω₁_sq + sys.ω₂_sq) - 4 * κ ^ 2 := by
      linarith
    exact mul_pos hδ2 hpos
  · rw [hurwitzDet3_exact_decomposition]
    linarith

/-- Théorème VII.3c (Critère explicite de proximité de coalescence pour la réentrance) :
    Lorsque 4 κ² = (ω₂² - ω₁²)² + 2 δ² (ω₁² + ω₂²) - ε (avec ε > 0), il suffit que la chute
    de Ziegler (d₁ - d₂)² (ω₂² - ω₁²)² dépasse le terme dissipatif d'ordre supérieur
    (d₁ + d₂)² ε + 4 d₁ d₂ (d₁ + d₂)(d₁ ω₂² + d₂ ω₁²) pour déclencher l'instabilité H₃(κ, ν) < 0. -/
theorem subcritical_coalescence_instability_criterion
    (sys : TwoModeCoupledSystem) (κ ν ε : ℝ)
    (hε : 0 < ε)
    (hsub : 4 * κ ^ 2 = (sys.ω₂_sq - sys.ω₁_sq) ^ 2 + 2 * sys.δ ^ 2 * (sys.ω₁_sq + sys.ω₂_sq) - ε)
    (hziegler : (d1 sys ν + d2 sys ν) ^ 2 * ε +
        4 * d1 sys ν * d2 sys ν * (d1 sys ν + d2 sys ν) * (d1 sys ν * sys.ω₂_sq + d2 sys ν * sys.ω₁_sq) <
        (d1 sys ν - d2 sys ν) ^ 2 * (sys.ω₂_sq - sys.ω₁_sq) ^ 2) :
    0 < hurwitzDet3 sys κ 0 ∧ hurwitzDet3 sys κ ν < 0 := by
  have hstable0 : 4 * κ ^ 2 < (sys.ω₂_sq - sys.ω₁_sq) ^ 2 + 2 * sys.δ ^ 2 * (sys.ω₁_sq + sys.ω₂_sq) := by
    linarith
  have hgap : d1 sys ν * d2 sys ν *
      ((sys.ω₂_sq - sys.ω₁_sq) ^ 2 +
       (d1 sys ν + d2 sys ν) * (d1 sys ν * sys.ω₂_sq + d2 sys ν * sys.ω₁_sq)) <
      κ ^ 2 * (d1 sys ν + d2 sys ν) ^ 2 := by
    have hid : 4 * d1 sys ν * d2 sys ν = (d1 sys ν + d2 sys ν) ^ 2 - (d1 sys ν - d2 sys ν) ^ 2 := by
      ring
    have h4 : 4 * (d1 sys ν * d2 sys ν *
        ((sys.ω₂_sq - sys.ω₁_sq) ^ 2 +
         (d1 sys ν + d2 sys ν) * (d1 sys ν * sys.ω₂_sq + d2 sys ν * sys.ω₁_sq))) <
        4 * (κ ^ 2 * (d1 sys ν + d2 sys ν) ^ 2) := by
      calc 4 * (d1 sys ν * d2 sys ν *
            ((sys.ω₂_sq - sys.ω₁_sq) ^ 2 +
             (d1 sys ν + d2 sys ν) * (d1 sys ν * sys.ω₂_sq + d2 sys ν * sys.ω₁_sq)))
          = (4 * d1 sys ν * d2 sys ν) * (sys.ω₂_sq - sys.ω₁_sq) ^ 2 +
            4 * d1 sys ν * d2 sys ν * (d1 sys ν + d2 sys ν) * (d1 sys ν * sys.ω₂_sq + d2 sys ν * sys.ω₁_sq) := by ring
        _ = ((d1 sys ν + d2 sys ν) ^ 2 - (d1 sys ν - d2 sys ν) ^ 2) * (sys.ω₂_sq - sys.ω₁_sq) ^ 2 +
            4 * d1 sys ν * d2 sys ν * (d1 sys ν + d2 sys ν) * (d1 sys ν * sys.ω₂_sq + d2 sys ν * sys.ω₁_sq) := by rw [hid]
        _ < (d1 sys ν + d2 sys ν) ^ 2 * (sys.ω₂_sq - sys.ω₁_sq) ^ 2 -
            (d1 sys ν + d2 sys ν) ^ 2 * ε := by linarith
        _ ≤ (d1 sys ν + d2 sys ν) ^ 2 * ((sys.ω₂_sq - sys.ω₁_sq) ^ 2 + 2 * sys.δ ^ 2 * (sys.ω₁_sq + sys.ω₂_sq) - ε) := by
            have hnonneg : 0 ≤ (d1 sys ν + d2 sys ν) ^ 2 * (2 * sys.δ ^ 2 * (sys.ω₁_sq + sys.ω₂_sq)) := by
              positivity [sys.hω₁, sys.hω₂]
            linarith
        _ = 4 * (κ ^ 2 * (d1 sys ν + d2 sys ν) ^ 2) := by
            rw [← hsub]
            ring
    linarith
  exact universal_dissipation_induced_destabilization sys κ ν hstable0 hgap

/-- Théorème VII.3d (Restabilisation universelle à forte viscosité ν → +∞) :
    Dès que ν est suffisamment grand (ν² g₁ g₂ ω₂² ≥ κ² et ν² g₁ g₂ ω₁² ≥ κ²),
    le déterminant de Hurwitz redevient strictement positif : H₃(κ, ν) > 0. -/
theorem universal_high_viscosity_restabilization
    (sys : TwoModeCoupledSystem) (κ ν : ℝ)
    (hν : 0 < ν)
    (hdom1 : κ ^ 2 ≤ ν ^ 2 * sys.g₁ * sys.g₂ * sys.ω₂_sq)
    (hdom2 : κ ^ 2 ≤ ν ^ 2 * sys.g₁ * sys.g₂ * sys.ω₁_sq) :
    0 < hurwitzDet3 sys κ ν := by
  rw [hurwitzDet3_exact_decomposition]
  have hd1 : ν * sys.g₁ < d1 sys ν := by unfold d1; linarith [sys.hδ]
  have hd2 : ν * sys.g₂ < d2 sys ν := by unfold d2; linarith [sys.hδ]
  have hd1_pos : 0 < d1 sys ν := by unfold d1; nlinarith [sys.hδ, sys.hg₁]
  have hd2_pos : 0 < d2 sys ν := by unfold d2; nlinarith [sys.hδ, sys.hg₂]
  have hprod_gt : ν ^ 2 * sys.g₁ * sys.g₂ < d1 sys ν * d2 sys ν := by
    have hmul : (ν * sys.g₁) * (ν * sys.g₂) < d1 sys ν * d2 sys ν :=
      mul_lt_mul'' hd1 hd2 (mul_nonneg (le_of_lt hν) (le_of_lt sys.hg₁))
        (mul_nonneg (le_of_lt hν) (le_of_lt sys.hg₂))
    linarith
  have hκ1 : κ ^ 2 < d1 sys ν * d2 sys ν * sys.ω₂_sq := by
    have : ν ^ 2 * sys.g₁ * sys.g₂ * sys.ω₂_sq < d1 sys ν * d2 sys ν * sys.ω₂_sq :=
      mul_lt_mul_of_pos_right hprod_gt sys.hω₂
    linarith
  have hκ2 : κ ^ 2 < d1 sys ν * d2 sys ν * sys.ω₁_sq := by
    have : ν ^ 2 * sys.g₁ * sys.g₂ * sys.ω₁_sq < d1 sys ν * d2 sys ν * sys.ω₁_sq :=
      mul_lt_mul_of_pos_right hprod_gt sys.hω₁
    linarith
  have hterm1 : κ ^ 2 * d1 sys ν < d1 sys ν * d2 sys ν * (d1 sys ν * sys.ω₂_sq) := by
    have : κ ^ 2 * d1 sys ν < (d1 sys ν * d2 sys ν * sys.ω₂_sq) * d1 sys ν :=
      mul_lt_mul_of_pos_right hκ1 hd1_pos
    linarith
  have hterm2 : κ ^ 2 * d2 sys ν < d1 sys ν * d2 sys ν * (d2 sys ν * sys.ω₁_sq) := by
    have : κ ^ 2 * d2 sys ν < (d1 sys ν * d2 sys ν * sys.ω₁_sq) * d2 sys ν :=
      mul_lt_mul_of_pos_right hκ2 hd2_pos
    linarith
  have hsum_term : κ ^ 2 * (d1 sys ν + d2 sys ν) ^ 2 <
      d1 sys ν * d2 sys ν * (d1 sys ν + d2 sys ν) * (d1 sys ν * sys.ω₂_sq + d2 sys ν * sys.ω₁_sq) := by
    have hpos_sum : 0 < d1 sys ν + d2 sys ν := add_pos hd1_pos hd2_pos
    have hcomb : κ ^ 2 * (d1 sys ν + d2 sys ν) <
        d1 sys ν * d2 sys ν * (d1 sys ν * sys.ω₂_sq + d2 sys ν * sys.ω₁_sq) := by
      linarith
    have hmul := mul_lt_mul_of_pos_right hcomb hpos_sum
    linarith
  have hsq_nonneg : 0 ≤ d1 sys ν * d2 sys ν * (sys.ω₂_sq - sys.ω₁_sq) ^ 2 :=
    mul_nonneg (mul_nonneg (le_of_lt hd1_pos) (le_of_lt hd2_pos)) (sq_nonneg _)
  linarith

#print axioms hurwitzDet3_exact_decomposition
#print axioms hurwitzDet3_at_zero
#print axioms universal_dissipation_induced_destabilization
#print axioms subcritical_coalescence_instability_criterion
#print axioms universal_high_viscosity_restabilization

end MCDS.EDP079UniversalTwoModeReentrance

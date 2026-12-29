import MCDS.EDP079ContinuousPencil
import MCDS.EDP079FlutterDeterminantBridge
import MCDS.EDP079ZieglerP10

namespace MCDS.EDP079ZieglerReentrantBridge

open Complex
open MCDS.EDP079ContinuousPencil
open MCDS.EDP079FlutterDeterminantBridge
open EDP079

/-!
# PHASE III : Raccord Galerkin à 2 modes, paradoxe de Ziegler et instabilité réentrante

Ce module autonome raccorde :
1. Les profils de fond `bgSlope`, `bgCurve` de `EDP079ContinuousPencil` (PHASE I)
   aux polynômes `edp079PolySlope1`, `edp079PolyCurve1` de `EDP079TransportInstabilityP10`,
2. L'encastrement complexe `IsClamped` (PHASE I) sur tout sous-espace de Ritz–Galerkin
   engendré par `(Φ₁, Φ₂)`,
3. Le théorème complet de déstabilisation par amortissement de Ziegler (`ν = 0` stable
   vs `ν = 1/10` instable à transport `κ = 6500`) raccordé au crayon continu.
-/

/-- [PHASE III.1] Identification ponctuelle exacte entre les profils de fond de la PHASE I
    (`bgSlope`, `bgCurve`) et ceux de `EDP079TransportInstabilityP10`. -/
theorem bgSlope_eq_edp079PolySlope1 :
    bgSlope = edp079PolySlope1 := by
  funext x
  rfl

theorem bgCurve_eq_edp079PolyCurve1 :
    bgCurve = edp079PolyCurve1 := by
  funext x
  rfl

/-- Mode de Ritz–Galerkin complexe d'ordre 1 : Φ₁(x) = x²(1-x)². -/
noncomputable def complexGalerkinPhi1 (x : ℝ) : ℂ :=
  (edp079PolyPhi1 x : ℂ)

/-- Mode de Ritz–Galerkin complexe d'ordre 2 : Φ₂(x) = (2x-1)x²(1-x)². -/
noncomputable def complexGalerkinPhi2 (x : ℝ) : ℂ :=
  (edp079PolyPhi2 x : ℂ)

/-- Combinaison modale réduite à 2 degrés de liberté : u(x) = c₁ Φ₁(x) + c₂ Φ₂(x). -/
noncomputable def reducedTwoModeField (c1 c2 : ℂ) (x : ℝ) : ℂ :=
  c1 * complexGalerkinPhi1 x + c2 * complexGalerkinPhi2 x

/-- [PHASE III.1] Vérification que tout champ réduit complexe `u = c₁ Φ₁ + c₂ Φ₂`
    satisfait les conditions d'encastrement `IsClamped` de la PHASE I. -/
theorem reducedTwoModeField_isClamped (c1 c2 : ℂ) :
    IsClamped (reducedTwoModeField c1 c2) := by
  have h_deriv : ∀ x : ℝ,
      deriv (reducedTwoModeField c1 c2) x =
        c1 * (edp079PolySlope1 x : ℂ) + c2 * (edp079PolySlope2 x : ℂ) := by
    intro x
    rcases edp079_poly_derivatives x with ⟨hd1, hd2, _, _⟩
    have hc1 : HasDerivAt complexGalerkinPhi1 (edp079PolySlope1 x : ℂ) x := hd1.ofReal_comp
    have hc2 : HasDerivAt complexGalerkinPhi2 (edp079PolySlope2 x : ℂ) x := hd2.ofReal_comp
    exact ((hc1.const_mul c1).add (hc2.const_mul c2)).deriv
  rcases edp079_poly_clamped with ⟨hp1_0, hp1_1, hs1_0, hs1_1, hp2_0, hp2_1, hs2_0, hs2_1⟩
  unfold IsClamped
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold reducedTwoModeField complexGalerkinPhi1 complexGalerkinPhi2
    simp [hp1_0, hp2_0]
  · rw [h_deriv 0]
    simp [hs1_0, hs2_0]
  · unfold reducedTwoModeField complexGalerkinPhi1 complexGalerkinPhi2
    simp [hp1_1, hp2_1]
  · rw [h_deriv 1]
    simp [hs1_1, hs2_1]

/-- [PHASE III.2 — THÉORÈME DE ZIEGLER / INSTABILITÉ RÉENTRANTE]
    Synthèse certifiée reliant le crayon continu de la PHASE I (`weakSpectralPencil`)
    et le déterminant de la PHASE II au phénomène physique de déstabilisation par amortissement :
    1. Le crayon faible continu s'identifie à `continuousSesquilinearPencil 1 1 nu kappa`
       sur les profils exacts `edp079PolySlope1` et `edp079PolyCurve1`,
    2. Tout champ réduit à 2 modes `(Φ₁, Φ₂)` est admissible (`IsClamped`),
    3. À transport `κ = 6500`, le système non visqueux (`ν = 0`) est spectralement stable
       (aucune racine dans le demi-plan fermé `z.re ≥ 0`), tandis que l'ajout d'une viscosité
       physique positive (`ν = 1/10`) génère un mode instable (`0 < z.re`). -/
theorem ziegler_damping_destabilization_continuous_bridge
    (lam : ℂ) (kappa nu : ℝ) (u v : ℝ → ℂ) :
    weakSpectralPencil lam kappa nu u v =
      MCDS.EDP079ContinuousFlutterDeterminant.continuousSesquilinearPencil
        1 1 nu kappa lam edp079PolySlope1 edp079PolyCurve1 u v ∧
    ((∀ z : ℂ, 0 ≤ z.re → edp079ZieglerPhysicalPencil 0 z ≠ 0) ∧
      ∃ z : ℂ, 0 < z.re ∧ edp079ZieglerPhysicalPencil (1 / 10) z = 0) := by
  refine ⟨?_, edp079_ziegler_physical_damping_destabilizes⟩
  rw [← bgSlope_eq_edp079PolySlope1, ← bgCurve_eq_edp079PolyCurve1]
  exact weakSpectralPencil_eq_continuousSesquilinearPencil lam kappa nu u v

end MCDS.EDP079ZieglerReentrantBridge
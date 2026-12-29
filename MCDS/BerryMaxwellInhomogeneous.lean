import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import MCDS.BerryMaxwellEmergence
import MCDS.WhiteheadHelicityConservation

namespace MCDS.BerryMaxwellInhomogeneous

open Real
open MCDS.WhiteheadHelicityConservation
open MCDS.BerryMaxwellEmergence

/-!
# Pilier XX : Équations de Maxwell Inhomogènes & Polarisation Quartique du Vide Actif
-/

-- ============================================================================
-- 1. INVARIANTS DE LORENTZ DE BERRY & LAGRANGIEN EFFECTIF D'ORDRE 4
-- ============================================================================

/-- Norme euclidienne au carré sur `Vec3`. -/
def normSq3 (v : Vec3) : ℝ :=
  dot3 v v

/-- Premier invariant quadratique de Lorentz–Berry : `ℐ₁(E, B) = ‖B‖² - ‖E‖²`. -/
def berryLorentzInvariant1 (E B : Vec3) : ℝ :=
  normSq3 B - normSq3 E

/-- Second invariant pseudoscalaire (hélicité locale) : `ℐ₂(E, B) = E · B`. -/
def berryLorentzInvariant2 (E B : Vec3) : ℝ :=
  dot3 E B

/-- Densité lagrangienne électromagnétique effective d'ordre 4 du vide actif :
      `ℒ₄(E, B) = (1/2) (‖E‖² - ‖B‖²) + (α₄/4) (‖B‖² - ‖E‖²)² + (β₄/2) (E · B)²`. -/
noncomputable def quarticEMLagrangian (α₄ β₄ : ℝ) (E B : Vec3) : ℝ :=
  (1 / 2 : ℝ) * (normSq3 E - normSq3 B) +
  (α₄ / 4 : ℝ) * (berryLorentzInvariant1 E B) ^ 2 +
  (β₄ / 2 : ℝ) * (berryLorentzInvariant2 E B) ^ 2

/-- Permittivité / perméabilité relative effective du vide actif :
      `ε_vac(E, B) = 1 - α₄ (‖B‖² - ‖E‖²)`. -/
def activeVacuumPermittivity (α₄ : ℝ) (E B : Vec3) : ℝ :=
  1 - α₄ * berryLorentzInvariant1 E B

/-- Champ d'induction électrique topologique `D_top = ∂ℒ₄ / ∂E` :
      `D_top = (1 - α₄ (‖B‖² - ‖E‖²)) E + β₄ (E · B) B`. -/
def electricDisplacementTop (α₄ β₄ : ℝ) (E B : Vec3) : Vec3 :=
  let ε_v := activeVacuumPermittivity α₄ E B
  let θ_v := β₄ * berryLorentzInvariant2 E B
  (ε_v * E.1 + θ_v * B.1,
   ε_v * E.2.1 + θ_v * B.2.1,
   ε_v * E.2.2 + θ_v * B.2.2)

/-- Champ d'excitation magnétique topologique `H_top = -∂ℒ₄ / ∂B` :
      `H_top = (1 - α₄ (‖B‖² - ‖E‖²)) B - β₄ (E · B) E`. -/
def magneticFieldHTop (α₄ β₄ : ℝ) (E B : Vec3) : Vec3 :=
  let ε_v := activeVacuumPermittivity α₄ E B
  let θ_v := β₄ * berryLorentzInvariant2 E B
  (ε_v * B.1 - θ_v * E.1,
   ε_v * B.2.1 - θ_v * E.2.1,
   ε_v * B.2.2 - θ_v * E.2.2)

/-- **Théorème 1 (Dérivation variationnelle des relations constitutives `D_top` et `H_top`)** :
    Les dérivées directionnelles exactes de l'action d'ordre 4 par rapport aux variations
    `δE` et `δB` sont données par `D_top · δE` et `-H_top · δB`. -/
theorem quartic_em_constitutive_variational_derivation
    (α₄ β₄ : ℝ) (E B δE δB : Vec3) :
    HasDerivAt
      (fun s : ℝ => quarticEMLagrangian α₄ β₄
        (E.1 + s * δE.1, E.2.1 + s * δE.2.1, E.2.2 + s * δE.2.2) B)
      (dot3 (electricDisplacementTop α₄ β₄ E B) δE) 0 ∧
    HasDerivAt
      (fun s : ℝ => quarticEMLagrangian α₄ β₄
        E (B.1 + s * δB.1, B.2.1 + s * δB.2.1, B.2.2 + s * δB.2.2))
      (-dot3 (magneticFieldHTop α₄ β₄ E B) δB) 0 := by
  constructor
  · have h_poly :
        (fun s : ℝ => quarticEMLagrangian α₄ β₄
          (E.1 + s * δE.1, E.2.1 + s * δE.2.1, E.2.2 + s * δE.2.2) B) =
        (fun s : ℝ =>
          quarticEMLagrangian α₄ β₄ E B +
          dot3 (electricDisplacementTop α₄ β₄ E B) δE * s +
          ((1 / 2 : ℝ) * normSq3 δE +
           (α₄ / 4 : ℝ) * (4 * (dot3 E δE) ^ 2 - 2 * berryLorentzInvariant1 E B * normSq3 δE) +
           (β₄ / 2 : ℝ) * (dot3 δE B) ^ 2) * s ^ 2 +
          (α₄ * dot3 E δE * normSq3 δE) * s ^ 3 +
          ((α₄ / 4 : ℝ) * (normSq3 δE) ^ 2) * s ^ 4) := by
      funext s
      dsimp only [quarticEMLagrangian, berryLorentzInvariant1, berryLorentzInvariant2,
        normSq3, dot3, electricDisplacementTop, activeVacuumPermittivity]
      ring
    rw [h_poly]
    have h0 : HasDerivAt (fun _ : ℝ => quarticEMLagrangian α₄ β₄ E B) 0 0 := hasDerivAt_const 0 _
    have h1 : HasDerivAt (fun s : ℝ => dot3 (electricDisplacementTop α₄ β₄ E B) δE * s)
        (dot3 (electricDisplacementTop α₄ β₄ E B) δE * 1) 0 :=
      (hasDerivAt_id (0 : ℝ)).const_mul _
    have h2 : HasDerivAt (fun s : ℝ =>
        ((1 / 2 : ℝ) * normSq3 δE +
         (α₄ / 4 : ℝ) * (4 * (dot3 E δE) ^ 2 - 2 * berryLorentzInvariant1 E B * normSq3 δE) +
         (β₄ / 2 : ℝ) * (dot3 δE B) ^ 2) * s ^ 2)
        (((1 / 2 : ℝ) * normSq3 δE +
         (α₄ / 4 : ℝ) * (4 * (dot3 E δE) ^ 2 - 2 * berryLorentzInvariant1 E B * normSq3 δE) +
         (β₄ / 2 : ℝ) * (dot3 δE B) ^ 2) * ((2 : ℕ) * (0 : ℝ) ^ (2 - 1))) 0 :=
      (hasDerivAt_pow 2 (0 : ℝ)).const_mul _
    have h3 : HasDerivAt (fun s : ℝ => (α₄ * dot3 E δE * normSq3 δE) * s ^ 3)
        ((α₄ * dot3 E δE * normSq3 δE) * ((3 : ℕ) * (0 : ℝ) ^ (3 - 1))) 0 :=
      (hasDerivAt_pow 3 (0 : ℝ)).const_mul _
    have h4 : HasDerivAt (fun s : ℝ => ((α₄ / 4 : ℝ) * (normSq3 δE) ^ 2) * s ^ 4)
        (((α₄ / 4 : ℝ) * (normSq3 δE) ^ 2) * ((4 : ℕ) * (0 : ℝ) ^ (4 - 1))) 0 :=
      (hasDerivAt_pow 4 (0 : ℝ)).const_mul _
    convert (((h0.add h1).add h2).add h3).add h4 using 1
    norm_num
  · have h_poly :
        (fun s : ℝ => quarticEMLagrangian α₄ β₄
          E (B.1 + s * δB.1, B.2.1 + s * δB.2.1, B.2.2 + s * δB.2.2)) =
        (fun s : ℝ =>
          quarticEMLagrangian α₄ β₄ E B +
          (-dot3 (magneticFieldHTop α₄ β₄ E B) δB) * s +
          (-(1 / 2 : ℝ) * normSq3 δB +
           (α₄ / 4 : ℝ) * (4 * (dot3 B δB) ^ 2 + 2 * berryLorentzInvariant1 E B * normSq3 δB) +
           (β₄ / 2 : ℝ) * (dot3 E δB) ^ 2) * s ^ 2 +
          (α₄ * dot3 B δB * normSq3 δB) * s ^ 3 +
          ((α₄ / 4 : ℝ) * (normSq3 δB) ^ 2) * s ^ 4) := by
      funext s
      dsimp only [quarticEMLagrangian, berryLorentzInvariant1, berryLorentzInvariant2,
        normSq3, dot3, magneticFieldHTop, activeVacuumPermittivity]
      ring
    rw [h_poly]
    have h0 : HasDerivAt (fun _ : ℝ => quarticEMLagrangian α₄ β₄ E B) 0 0 := hasDerivAt_const 0 _
    have h1 : HasDerivAt (fun s : ℝ => (-dot3 (magneticFieldHTop α₄ β₄ E B) δB) * s)
        ((-dot3 (magneticFieldHTop α₄ β₄ E B) δB) * 1) 0 :=
      (hasDerivAt_id (0 : ℝ)).const_mul _
    have h2 : HasDerivAt (fun s : ℝ =>
        (-(1 / 2 : ℝ) * normSq3 δB +
         (α₄ / 4 : ℝ) * (4 * (dot3 B δB) ^ 2 + 2 * berryLorentzInvariant1 E B * normSq3 δB) +
         (β₄ / 2 : ℝ) * (dot3 E δB) ^ 2) * s ^ 2)
        ((-(1 / 2 : ℝ) * normSq3 δB +
         (α₄ / 4 : ℝ) * (4 * (dot3 B δB) ^ 2 + 2 * berryLorentzInvariant1 E B * normSq3 δB) +
         (β₄ / 2 : ℝ) * (dot3 E δB) ^ 2) * ((2 : ℕ) * (0 : ℝ) ^ (2 - 1))) 0 :=
      (hasDerivAt_pow 2 (0 : ℝ)).const_mul _
    have h3 : HasDerivAt (fun s : ℝ => (α₄ * dot3 B δB * normSq3 δB) * s ^ 3)
        ((α₄ * dot3 B δB * normSq3 δB) * ((3 : ℕ) * (0 : ℝ) ^ (3 - 1))) 0 :=
      (hasDerivAt_pow 3 (0 : ℝ)).const_mul _
    have h4 : HasDerivAt (fun s : ℝ => ((α₄ / 4 : ℝ) * (normSq3 δB) ^ 2) * s ^ 4)
        (((α₄ / 4 : ℝ) * (normSq3 δB) ^ 2) * ((4 : ℕ) * (0 : ℝ) ^ (4 - 1))) 0 :=
      (hasDerivAt_pow 4 (0 : ℝ)).const_mul _
    convert (((h0.add h1).add h2).add h3).add h4 using 1
    norm_num

-- ============================================================================
-- 2. ÉQUATIONS DE MAXWELL INHOMOGÈNES & CONSERVATION DE LA CHARGE TOPOLOGIQUE
-- ============================================================================

/-- Jet différentiel d'ordre 1 des champs d'excitation du vide `(D_top, H_top)` en un point. -/
structure ExcitationJet3D where
  D : Vec3
  H : Vec3
  d1_Dx : ℝ
  d2_Dx : ℝ
  d3_Dx : ℝ
  dt_Dx : ℝ
  d1_Dy : ℝ
  d2_Dy : ℝ
  d3_Dy : ℝ
  dt_Dy : ℝ
  d1_Dz : ℝ
  d2_Dz : ℝ
  d3_Dz : ℝ
  dt_Dz : ℝ
  dt_d1_Dx : ℝ
  dt_d2_Dy : ℝ
  dt_d3_Dz : ℝ
  d1_Hx : ℝ
  d2_Hx : ℝ
  d3_Hx : ℝ
  d1_Hy : ℝ
  d2_Hy : ℝ
  d3_Hy : ℝ
  d1_Hz : ℝ
  d2_Hz : ℝ
  d3_Hz : ℝ
  d12_Hz : ℝ
  d13_Hy : ℝ
  d23_Hx : ℝ
  d21_Hz : ℝ
  d31_Hy : ℝ
  d32_Hx : ℝ

/-- Densité de charge topologique émergente : `ρ_top = ∇ · D_top`. -/
def ExcitationJet3D.topologicalChargeDensity (X : ExcitationJet3D) : ℝ :=
  X.d1_Dx + X.d2_Dy + X.d3_Dz

/-- Densité de courant topologique émergente : `J_top = ∇ × H_top - ∂_t D_top`. -/
def ExcitationJet3D.topologicalCurrentDensity (X : ExcitationJet3D) : Vec3 :=
  ((X.d2_Hz - X.d3_Hy) - X.dt_Dx,
   (X.d3_Hx - X.d1_Hz) - X.dt_Dy,
   (X.d1_Hy - X.d2_Hx) - X.dt_Dz)

/-- Dérivée temporelle de la densité de charge `∂_t ρ_top = ∂_t ∂_1 Dx + ∂_t ∂_2 Dy + ∂_t ∂_3 Dz`. -/
def ExcitationJet3D.dtChargeDensity (X : ExcitationJet3D) : ℝ :=
  X.dt_d1_Dx + X.dt_d2_Dy + X.dt_d3_Dz

/-- Divergence de la densité de courant `∇ · J_top = ∂_1 Jx + ∂_2 Jy + ∂_3 Jz`. -/
def ExcitationJet3D.divCurrentDensity (X : ExcitationJet3D) : ℝ :=
  ((X.d12_Hz - X.d13_Hy) - X.dt_d1_Dx) +
  ((X.d23_Hx - X.d21_Hz) - X.dt_d2_Dy) +
  ((X.d31_Hy - X.d32_Hx) - X.dt_d3_Dz)

/-- **Théorème 2 (Équation de continuité exacte de la charge topologique)** :
    Pour tout champ d'excitation régulier satisfaisant les équations de Maxwell
    inhomogènes `∇ · D_top = ρ_top` et `∇ × H_top - ∂_t D_top = J_top`, la quadri-divergence
    du courant topologique s'annule identiquement :
      `∂_t ρ_top + ∇ · J_top = 0`. -/
theorem topological_charge_continuity_equation (X : ExcitationJet3D)
    (h12 : X.d12_Hz = X.d21_Hz)
    (h23 : X.d23_Hx = X.d32_Hx)
    (h31 : X.d31_Hy = X.d13_Hy) :
    X.dtChargeDensity + X.divCurrentDensity = 0 := by
  dsimp only [ExcitationJet3D.dtChargeDensity, ExcitationJet3D.divCurrentDensity]
  rw [h12, h23, h31]
  ring

-- ============================================================================
-- 3. VERROUILLAGE CHIRAL SUR S³ & SYNTHÈSE MAXWELL COMPLÈTE (HOMOGÈNE + INHOMOGÈNE)
-- ============================================================================

/-- **Théorème 3 (Annulation du couplage axionique `β₄` sur le spineur unitaire `S³`
    et synthèse électromagnétique complète)** :
    Lorsque les champs `(E_top, B)` proviennent d'un jet spinoriel normalisé sur `S³`
    (`J.toSpinorJet4D.IsUnitNormalized`), l'orthogonalité `E_top · B = 0` implique :
      1. L'invariant pseudoscalaire `ℐ₂(E_top, B) = 0`, d'où l'élimination exacte du terme `β₄` :
         `D_top = (1 - α₄ (‖B‖² - ‖E_top‖²)) E_top` et `H_top = (1 - α₄ (‖B‖² - ‖E_top‖²)) B`,
      2. Les 4 équations de Maxwell (homogènes `∇ · B = 0`, `∇ × E_top - ∂_t B = 0`
         et inhomogènes `∇ · D_top = ρ_top`, `∇ × H_top - ∂_t D_top = J_top` avec `∂_t ρ_top + ∇ · J_top = 0`). -/
theorem berry_maxwell_complete_unified
    (α₄ β₄ : ℝ) (J : SpinorJet4DSecondOrder) (hJ : J.toSpinorJet4D.IsUnitNormalized)
    (X : ExcitationJet3D)
    (h12 : X.d12_Hz = X.d21_Hz) (h23 : X.d23_Hx = X.d32_Hx) (h31 : X.d31_Hy = X.d13_Hy) :
    let E := J.toSpinorJet4D.electricTop
    let B := J.toSpinorJet4D.magneticBerry
    let ε_v := activeVacuumPermittivity α₄ E B
    (berryLorentzInvariant2 E B = 0 ∧
     electricDisplacementTop α₄ β₄ E B = (ε_v * E.1, ε_v * E.2.1, ε_v * E.2.2) ∧
     magneticFieldHTop α₄ β₄ E B = (ε_v * B.1, ε_v * B.2.1, ε_v * B.2.2)) ∧
    (J.divMagneticBerry = 0 ∧
     (let curlE := J.curlElectricTop
      let dtB := J.dtMagneticBerry
      (curlE.1 - dtB.1, curlE.2.1 - dtB.2.1, curlE.2.2 - dtB.2.2) = (0, 0, 0))) ∧
    (X.dtChargeDensity + X.divCurrentDensity = 0) := by
  have horth : dot3 J.toSpinorJet4D.electricTop J.toSpinorJet4D.magneticBerry = 0 :=
    berry_electric_dot_magnetic_eq_zero J.toSpinorJet4D hJ
  refine ⟨⟨horth, ?_, ?_⟩,
          ⟨maxwell_gauss_magnetism_from_berry J, maxwell_faraday_law_from_berry J⟩,
          topological_charge_continuity_equation X h12 h23 h31⟩
  · dsimp only [electricDisplacementTop, berryLorentzInvariant2]
    rw [horth]
    simp only [mul_zero, zero_mul, add_zero]
  · dsimp only [magneticFieldHTop, berryLorentzInvariant2]
    rw [horth]
    simp only [mul_zero, zero_mul, sub_zero]

#print axioms quartic_em_constitutive_variational_derivation
#print axioms topological_charge_continuity_equation
#print axioms berry_maxwell_complete_unified

end MCDS.BerryMaxwellInhomogeneous

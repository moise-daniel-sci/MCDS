import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import MCDS.SpinorialEDP079Unification

namespace MCDS.SpatialHopfionField3D

open MCDS.SpinorialEDP079Unification

def normSqR3 (x₁ x₂ x₃ : ℝ) : ℝ :=
  x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2

def complexPowReIm (u v : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | n + 1 =>
      let prev := complexPowReIm u v n
      (prev.1 * u - prev.2 * v, prev.1 * v + prev.2 * u)

lemma complexPowReIm_normSq (u v : ℝ) (w : ℕ) :
    (complexPowReIm u v w).1 ^ 2 + (complexPowReIm u v w).2 ^ 2 =
      (u ^ 2 + v ^ 2) ^ w := by
  induction w with
  | zero => simp [complexPowReIm]
  | succ n ih =>
      simp only [complexPowReIm]
      calc ((complexPowReIm u v n).1 * u - (complexPowReIm u v n).2 * v) ^ 2 +
           ((complexPowReIm u v n).1 * v + (complexPowReIm u v n).2 * u) ^ 2
          = ((complexPowReIm u v n).1 ^ 2 + (complexPowReIm u v n).2 ^ 2) *
            (u ^ 2 + v ^ 2) := by ring
        _ = (u ^ 2 + v ^ 2) ^ n * (u ^ 2 + v ^ 2) := by rw [ih]
        _ = (u ^ 2 + v ^ 2) ^ (n + 1) := by ring

def hopfionSpinor1 (R x₁ x₂ x₃ : ℝ) : WeylSpinor :=
  { x₁ := R ^ 2 - normSqR3 x₁ x₂ x₃
    y₁ := 2 * R * x₃
    x₂ := 2 * R * x₁
    y₂ := 2 * R * x₂ }

def hopfionSpinorW (w : ℕ) (R x₁ x₂ x₃ : ℝ) : WeylSpinor :=
  let zw := complexPowReIm (2 * R * x₁) (2 * R * x₂) w
  let denomPow := (R ^ 2 + normSqR3 x₁ x₂ x₃) ^ (w - 1)
  { x₁ := denomPow * (R ^ 2 - normSqR3 x₁ x₂ x₃)
    y₁ := denomPow * (2 * R * x₃)
    x₂ := zw.1
    y₂ := zw.2 }

theorem hopfionSpinor1_normSq_exact (R x₁ x₂ x₃ : ℝ) :
    (hopfionSpinor1 R x₁ x₂ x₃).normSq = (R ^ 2 + normSqR3 x₁ x₂ x₃) ^ 2 := by
  dsimp only [hopfionSpinor1, WeylSpinor.normSq, normSqR3]
  ring

theorem hopfionSpinorW_nonvanishing
    (w : ℕ) (hw : 1 ≤ w) (R x₁ x₂ x₃ : ℝ) (hR : 0 < R) :
    0 < (hopfionSpinorW w R x₁ x₂ x₃).normSq := by
  dsimp only [hopfionSpinorW, WeylSpinor.normSq]
  have hzw := complexPowReIm_normSq (2 * R * x₁) (2 * R * x₂) w
  have h_decomp :
      ((R ^ 2 + normSqR3 x₁ x₂ x₃) ^ (w - 1) * (R ^ 2 - normSqR3 x₁ x₂ x₃)) ^ 2 +
      ((R ^ 2 + normSqR3 x₁ x₂ x₃) ^ (w - 1) * (2 * R * x₃)) ^ 2 +
      (complexPowReIm (2 * R * x₁) (2 * R * x₂) w).1 ^ 2 +
      (complexPowReIm (2 * R * x₁) (2 * R * x₂) w).2 ^ 2 =
      ((R ^ 2 + normSqR3 x₁ x₂ x₃) ^ (w - 1)) ^ 2 *
        ((R ^ 2 - normSqR3 x₁ x₂ x₃) ^ 2 + (2 * R * x₃) ^ 2) +
      ((2 * R * x₁) ^ 2 + (2 * R * x₂) ^ 2) ^ w := by
    calc ((R ^ 2 + normSqR3 x₁ x₂ x₃) ^ (w - 1) * (R ^ 2 - normSqR3 x₁ x₂ x₃)) ^ 2 +
         ((R ^ 2 + normSqR3 x₁ x₂ x₃) ^ (w - 1) * (2 * R * x₃)) ^ 2 +
         (complexPowReIm (2 * R * x₁) (2 * R * x₂) w).1 ^ 2 +
         (complexPowReIm (2 * R * x₁) (2 * R * x₂) w).2 ^ 2
        = ((R ^ 2 + normSqR3 x₁ x₂ x₃) ^ (w - 1)) ^ 2 *
            ((R ^ 2 - normSqR3 x₁ x₂ x₃) ^ 2 + (2 * R * x₃) ^ 2) +
          ((complexPowReIm (2 * R * x₁) (2 * R * x₂) w).1 ^ 2 +
           (complexPowReIm (2 * R * x₁) (2 * R * x₂) w).2 ^ 2) := by ring
      _ = ((R ^ 2 + normSqR3 x₁ x₂ x₃) ^ (w - 1)) ^ 2 *
            ((R ^ 2 - normSqR3 x₁ x₂ x₃) ^ 2 + (2 * R * x₃) ^ 2) +
          ((2 * R * x₁) ^ 2 + (2 * R * x₂) ^ 2) ^ w := by rw [hzw]
  rw [h_decomp]
  have hD_pos : 0 < R ^ 2 + normSqR3 x₁ x₂ x₃ := by
    dsimp only [normSqR3]; positivity
  have h_t1_nonneg : 0 ≤ ((R ^ 2 + normSqR3 x₁ x₂ x₃) ^ (w - 1)) ^ 2 *
      ((R ^ 2 - normSqR3 x₁ x₂ x₃) ^ 2 + (2 * R * x₃) ^ 2) := by positivity
  have h_t2_nonneg : 0 ≤ ((2 * R * x₁) ^ 2 + (2 * R * x₂) ^ 2) ^ w := by positivity
  by_cases h_perp : (2 * R * x₁) ^ 2 + (2 * R * x₂) ^ 2 = 0
  · have h1 : 2 * R * x₁ = 0 := by nlinarith [sq_nonneg (2 * R * x₁), sq_nonneg (2 * R * x₂), h_perp]
    have h2 : 2 * R * x₂ = 0 := by nlinarith [sq_nonneg (2 * R * x₁), sq_nonneg (2 * R * x₂), h_perp]
    have hx1 : x₁ = 0 := (mul_eq_zero.mp h1).resolve_left (mul_ne_zero two_ne_zero hR.ne')
    have hx2 : x₂ = 0 := (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero hR.ne')
    by_cases hx3 : x₃ = 0
    · simp only [normSqR3, hx1, hx2, hx3]
      norm_num
      have h0w : (0 : ℝ) ^ w = 0 := zero_pow (by omega)
      rw [h0w, add_zero]
      exact mul_pos (pow_pos (pow_pos (pow_pos hR 2) (w - 1)) 2) (pow_pos (pow_pos hR 2) 2)

    · have h2rx3 : 0 < (2 * R * x₃) ^ 2 :=
        sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hR.ne') hx3)
      have h_sum : 0 < (R ^ 2 - normSqR3 x₁ x₂ x₃) ^ 2 + (2 * R * x₃) ^ 2 := by
        linarith [sq_nonneg (R ^ 2 - normSqR3 x₁ x₂ x₃)]
      have h_t1_pos : 0 < ((R ^ 2 + normSqR3 x₁ x₂ x₃) ^ (w - 1)) ^ 2 *
          ((R ^ 2 - normSqR3 x₁ x₂ x₃) ^ 2 + (2 * R * x₃) ^ 2) :=
        mul_pos (pow_pos (pow_pos hD_pos _) 2) h_sum
      linarith
  · have h_perp_pos : 0 < (2 * R * x₁) ^ 2 + (2 * R * x₂) ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm h_perp)
    have h_t2_pos : 0 < ((2 * R * x₁) ^ 2 + (2 * R * x₂) ^ 2) ^ w := pow_pos h_perp_pos w
    linarith
theorem hopfionSpinorW_core_ring_south_pole
    (w : ℕ) (R x₁ x₂ : ℝ) (hR : 0 < R) (hcore : x₁ ^ 2 + x₂ ^ 2 = R ^ 2) :
    hopfVectorNormalized (hopfionSpinorW w R x₁ x₂ 0) = (0, 0, -1) := by
  dsimp only [hopfVectorNormalized, hopfVectorRaw, hopfionSpinorW, WeylSpinor.normSq, normSqR3]
  have hzw := complexPowReIm_normSq (2 * R * x₁) (2 * R * x₂) w
  have h_perp : (2 * R * x₁) ^ 2 + (2 * R * x₂) ^ 2 = 4 * R ^ 4 := by
    calc (2 * R * x₁) ^ 2 + (2 * R * x₂) ^ 2
        = 4 * R ^ 2 * (x₁ ^ 2 + x₂ ^ 2) := by ring
      _ = 4 * R ^ 2 * R ^ 2 := by rw [hcore]
      _ = 4 * R ^ 4 := by ring
  have hzw_pos : 0 < (complexPowReIm (2 * R * x₁) (2 * R * x₂) w).1 ^ 2 +
      (complexPowReIm (2 * R * x₁) (2 * R * x₂) w).2 ^ 2 := by
    rw [hzw, h_perp]
    positivity
  have hzw_ne : (complexPowReIm (2 * R * x₁) (2 * R * x₂) w).1 ^ 2 +
      (complexPowReIm (2 * R * x₁) (2 * R * x₂) w).2 ^ 2 ≠ 0 := hzw_pos.ne'
  simp [hcore]
  rw [div_eq_iff hzw_ne]
  ring

#print axioms hopfionSpinor1_normSq_exact
#print axioms hopfionSpinorW_nonvanishing
#print axioms hopfionSpinorW_core_ring_south_pole

/-- Lemme de De Moivre récursif :
    `complexPowReIm (ρ * cos θ) (ρ * sin θ) w = (ρ^w * cos (w * θ), ρ^w * sin (w * θ))` -/
lemma complexPowReIm_polar (ρ θ : ℝ) (w : ℕ) :
    complexPowReIm (ρ * Real.cos θ) (ρ * Real.sin θ) w =
      (ρ ^ w * Real.cos ((w : ℝ) * θ), ρ ^ w * Real.sin ((w : ℝ) * θ)) := by
  induction w with
  | zero =>
      simp [complexPowReIm]
  | succ n ih =>
      simp only [complexPowReIm, ih]
      refine Prod.ext ?_ ?_
      · calc (ρ ^ n * Real.cos ((n : ℝ) * θ)) * (ρ * Real.cos θ) -
             (ρ ^ n * Real.sin ((n : ℝ) * θ)) * (ρ * Real.sin θ)
            = ρ ^ (n + 1) *
              (Real.cos ((n : ℝ) * θ) * Real.cos θ - Real.sin ((n : ℝ) * θ) * Real.sin θ) := by
                ring
          _ = ρ ^ (n + 1) * Real.cos ((n : ℝ) * θ + θ) := by
                rw [← Real.cos_add]
          _ = ρ ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * θ) := by
                push_cast
                ring_nf
      · calc (ρ ^ n * Real.cos ((n : ℝ) * θ)) * (ρ * Real.sin θ) +
             (ρ ^ n * Real.sin ((n : ℝ) * θ)) * (ρ * Real.cos θ)
            = ρ ^ (n + 1) *
              (Real.sin ((n : ℝ) * θ) * Real.cos θ + Real.cos ((n : ℝ) * θ) * Real.sin θ) := by
                ring
          _ = ρ ^ (n + 1) * Real.sin ((n : ℝ) * θ + θ) := by
                rw [← Real.sin_add]
          _ = ρ ^ (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * θ) := by
                push_cast
                ring_nf

/-- Théorème 4 (Quantification azimutale exacte d'ordre `w` du vecteur de Hopf) :
    Sur tout cercle horizontal `(x₁, x₂, x₃) = (r cos θ, r sin θ, 0)` du plan équatorial,
    les composantes horizontales `(n₁, n₂)` du vecteur de Hopf normalisé `n_w(x; R) ∈ S²`
    tournent **exactement `w` fois** autour de l'axe polaire (`(n₁, n₂) = A_w(r, R) (cos(wθ), sin(wθ))`),
    avec une amplitude radiale `A_w(r, R)` indépendante de `θ` et strictement non nulle pour `r ≠ R`. -/
theorem hopfionSpinorW_azimuthal_winding_w
    (w : ℕ) (R r θ : ℝ) :
    let x₁ := r * Real.cos θ
    let x₂ := r * Real.sin θ
    let n := hopfVectorNormalized (hopfionSpinorW w R x₁ x₂ 0)
    let D := (R ^ 2 + r ^ 2) ^ (w - 1) * (R ^ 2 - r ^ 2)
    let M := (2 * R * r) ^ w
    let amp := (2 * D * M) / (D ^ 2 + M ^ 2)
    n.1 = amp * Real.cos ((w : ℝ) * θ) ∧
    n.2.1 = amp * Real.sin ((w : ℝ) * θ) := by
  dsimp only [hopfVectorNormalized, hopfVectorRaw, hopfionSpinorW, WeylSpinor.normSq, normSqR3]
  have h_r2 : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 + 0 ^ 2 = r ^ 2 := by
    calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 + 0 ^ 2
        = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = r ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = r ^ 2 := mul_one _
  have h_mul_cos : 2 * R * (r * Real.cos θ) = (2 * R * r) * Real.cos θ := by ring
  have h_mul_sin : 2 * R * (r * Real.sin θ) = (2 * R * r) * Real.sin θ := by ring
  rw [h_r2, h_mul_cos, h_mul_sin, complexPowReIm_polar]
  have h_den :
      ((R ^ 2 + r ^ 2) ^ (w - 1) * (R ^ 2 - r ^ 2)) ^ 2 +
      ((R ^ 2 + r ^ 2) ^ (w - 1) * (2 * R * 0)) ^ 2 +
      ((2 * R * r) ^ w * Real.cos ((w : ℝ) * θ)) ^ 2 +
      ((2 * R * r) ^ w * Real.sin ((w : ℝ) * θ)) ^ 2 =
      ((R ^ 2 + r ^ 2) ^ (w - 1) * (R ^ 2 - r ^ 2)) ^ 2 + ((2 * R * r) ^ w) ^ 2 := by
    calc ((R ^ 2 + r ^ 2) ^ (w - 1) * (R ^ 2 - r ^ 2)) ^ 2 +
         ((R ^ 2 + r ^ 2) ^ (w - 1) * (2 * R * 0)) ^ 2 +
         ((2 * R * r) ^ w * Real.cos ((w : ℝ) * θ)) ^ 2 +
         ((2 * R * r) ^ w * Real.sin ((w : ℝ) * θ)) ^ 2
        = ((R ^ 2 + r ^ 2) ^ (w - 1) * (R ^ 2 - r ^ 2)) ^ 2 +
          ((2 * R * r) ^ w) ^ 2 *
            (Real.cos ((w : ℝ) * θ) ^ 2 + Real.sin ((w : ℝ) * θ) ^ 2) := by ring
      _ = ((R ^ 2 + r ^ 2) ^ (w - 1) * (R ^ 2 - r ^ 2)) ^ 2 +
          ((2 * R * r) ^ w) ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = ((R ^ 2 + r ^ 2) ^ (w - 1) * (R ^ 2 - r ^ 2)) ^ 2 + ((2 * R * r) ^ w) ^ 2 := by ring
  rw [h_den]
  refine ⟨?_, ?_⟩ <;> ring

#print axioms hopfionSpinorW_azimuthal_winding_w

/-- Théorème 5 (Non-annulation stricte de l'amplitude azimutale `A_w(r, R) ≠ 0`) :
    Sur tout cercle horizontal `x₃ = 0` de rayon `r > 0` distinct de la fibre du pôle sud (`r ≠ R`),
    l'amplitude radiale `amp = 2 D M / (D² + M²)` du vecteur de Hopf est strictement non nulle
    (`amp > 0` à l'intérieur du tore `0 < r < R`, et `amp < 0` à l'extérieur `r > R`),
    garantissant que la trajectoire `(n₁(θ), n₂(θ))` est un véritable lacet d'indice `w` autour de `0`. -/
theorem hopfionSpinorW_azimuthal_amplitude_ne_zero
    (w : ℕ) (R r : ℝ) (hR : 0 < R) (hr : 0 < r) (hrR : r ≠ R) :
    let D := (R ^ 2 + r ^ 2) ^ (w - 1) * (R ^ 2 - r ^ 2)
    let M := (2 * R * r) ^ w
    (2 * D * M) / (D ^ 2 + M ^ 2) ≠ 0 := by
  dsimp only
  have hD_ne : (R ^ 2 + r ^ 2) ^ (w - 1) * (R ^ 2 - r ^ 2) ≠ 0 := by
    apply mul_ne_zero
    · exact pow_ne_zero _ (by positivity)
    · intro hsub
      have hsq : r ^ 2 = R ^ 2 := by linarith
      have habs : r = R := by nlinarith
      exact hrR habs
  have hM_ne : (2 * R * r) ^ w ≠ 0 := pow_ne_zero w (by positivity)
  have h_num_ne : 2 * ((R ^ 2 + r ^ 2) ^ (w - 1) * (R ^ 2 - r ^ 2)) * (2 * R * r) ^ w ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hD_ne) hM_ne
  have h_den_pos : 0 < ((R ^ 2 + r ^ 2) ^ (w - 1) * (R ^ 2 - r ^ 2)) ^ 2 + ((2 * R * r) ^ w) ^ 2 := by
    have hM2_pos : 0 < ((2 * R * r) ^ w) ^ 2 := sq_pos_of_ne_zero hM_ne
    linarith [sq_nonneg ((R ^ 2 + r ^ 2) ^ (w - 1) * (R ^ 2 - r ^ 2))]
  exact div_ne_zero h_num_ne h_den_pos.ne'

#print axioms hopfionSpinorW_azimuthal_amplitude_ne_zero


end MCDS.SpatialHopfionField3D

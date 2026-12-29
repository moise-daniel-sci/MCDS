import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace MCDS.HopfTopologicalAttractor3D

/-!
# Volet B : Dissipation Monotone de l'Énergie et Attracteur Topologique R_{s,3D}(w)
Ce module formalise la sélection dynamique du soliton de charge topologique entière `w ≥ 1`
au sein de la dynamique radiale dissipative de l'EDP 079 :
1. **Fonctionnelle d'énergie effective `E_w(R)` :**
   `E_w(R) = C_bih / R^4 + C_grad / R^2 + (1/2) α w^2 R^2`
   avec `C_bih > 0` (barrière biharmonique `81/16`), `C_grad ≥ 0` et `α > 0`.
2. **Coercivité et barrière anti-effondrement (`R(t) ≥ R_min > 0`) :**
   Toute trajectoire d'énergie bornée `E_w(R) ≤ E₀` reste strictement éloignée de `0`
   (`C_bih / E₀ ≤ R^4`) et bornée à l'infini (`R^2 ≤ 2 E₀ / (α w^2)`), préservant la
   non-annulation globale du spineur `Ψ_w(x; R(t))` et verrouillant la charge `w`.
3. **Convexités strictes et unicité du rayon d'équilibre `R_{s,3D}(w)` :**
   `E''_w(R) > 0` pour tout `R > 0`, d'où la stricte croissance de `E'_w(R)` et l'unicité
   du point critique `R_{s,3D}(w) > 0`.
4. **Dissipation monotone de l'énergie totale (`d/dt E_tot(t) = -2 Γ R'(t)^2 ≤ 0`) :**
   L'amortissement dissipatif `Γ > 0` dissipe l'énergie radiale tout en conservant `w`.
-/

/-- Énergie potentielle effective d'un hopfion de charge `w` et de rayon `R > 0` -/
noncomputable def hopfEffectiveEnergy (C_bih C_grad α : ℝ) (w : ℕ) (R : ℝ) : ℝ :=
  C_bih / R ^ 4 + C_grad / R ^ 2 + (1 / 2 : ℝ) * α * (w : ℝ) ^ 2 * R ^ 2

/-- Dérivée première `E'_w(R) = -4 C_bih / R^5 - 2 C_grad / R^3 + α w^2 R` -/
noncomputable def hopfEffectiveEnergyDeriv (C_bih C_grad α : ℝ) (w : ℕ) (R : ℝ) : ℝ :=
  -4 * C_bih / R ^ 5 - 2 * C_grad / R ^ 3 + α * (w : ℝ) ^ 2 * R

/-- Dérivée seconde `E''_w(R) = 20 C_bih / R^6 + 6 C_grad / R^4 + α w^2` -/
noncomputable def hopfEffectiveEnergySecondDeriv (C_bih C_grad α : ℝ) (w : ℕ) (R : ℝ) : ℝ :=
  20 * C_bih / R ^ 6 + 6 * C_grad / R ^ 4 + α * (w : ℝ) ^ 2

/-- Lemme 1 (Dérivabilité exacte de `E_w` sur `R ≠ 0`) -/
lemma hopfEffectiveEnergy_hasDerivAt
    (C_bih C_grad α : ℝ) (w : ℕ) (R : ℝ) (hR : R ≠ 0) :
    HasDerivAt (hopfEffectiveEnergy C_bih C_grad α w)
      (hopfEffectiveEnergyDeriv C_bih C_grad α w R) R := by
  unfold hopfEffectiveEnergy hopfEffectiveEnergyDeriv
  have h1 : HasDerivAt (fun r : ℝ => C_bih / r ^ 4) (-4 * C_bih / R ^ 5) R := by
    have hp : HasDerivAt (fun r : ℝ => r ^ 4) (4 * R ^ 3) R := by
      simpa using (hasDerivAt_pow 4 R)
    have hd := (hasDerivAt_const R C_bih).div hp (pow_ne_zero 4 hR)
    convert hd using 1
    field_simp [hR]
    ring
  have h2 : HasDerivAt (fun r : ℝ => C_grad / r ^ 2) (-2 * C_grad / R ^ 3) R := by
    have hp : HasDerivAt (fun r : ℝ => r ^ 2) (2 * R) R := by
      simpa using (hasDerivAt_pow 2 R)
    have hd := (hasDerivAt_const R C_grad).div hp (pow_ne_zero 2 hR)
    convert hd using 1
    field_simp [hR]
    ring
  have h3 : HasDerivAt (fun r : ℝ => (1 / 2 : ℝ) * α * (w : ℝ) ^ 2 * r ^ 2)
      (α * (w : ℝ) ^ 2 * R) R := by
    have hp : HasDerivAt (fun r : ℝ => r ^ 2) (2 * R) R := by
      simpa using (hasDerivAt_pow 2 R)
    convert hp.const_mul ((1 / 2 : ℝ) * α * (w : ℝ) ^ 2) using 1
    ring
  convert (h1.add h2).add h3 using 1
  ring

/-- Théorème 1 (Coercivité et barrière anti-effondrement `R(t) ≥ R_min > 0`) :
    Pour `C_bih > 0`, `C_grad ≥ 0`, `α > 0`, `w ≥ 1` et tout rayon `R > 0` vérifiant `E_w(R) ≤ E₀`
    (avec `E₀ > 0`), le rayon est strictement minoré et majoré :
      `C_bih / E₀ ≤ R^4` (non-effondrement topologique) et `R^2 ≤ 2 E₀ / (α w^2)`. -/
theorem hopfEffectiveEnergy_coercive_bounds
    (C_bih C_grad α E₀ R : ℝ) (w : ℕ)
    (hC_bih : 0 < C_bih) (hC_grad : 0 ≤ C_grad) (hα : 0 < α)
    (hw : 1 ≤ w) (hR : 0 < R) (hE₀ : 0 < E₀)
    (h_energy : hopfEffectiveEnergy C_bih C_grad α w R ≤ E₀) :
    C_bih / E₀ ≤ R ^ 4 ∧ R ^ 2 ≤ (2 * E₀) / (α * (w : ℝ) ^ 2) := by
  unfold hopfEffectiveEnergy at h_energy
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_t1 : 0 < C_bih / R ^ 4 := div_pos hC_bih (pow_pos hR 4)
  have h_t2 : 0 ≤ C_grad / R ^ 2 := div_nonneg hC_grad (sq_nonneg R)
  have h_t3 : 0 < (1 / 2 : ℝ) * α * (w : ℝ) ^ 2 * R ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · have h_le1 : C_bih / R ^ 4 ≤ E₀ := by linarith
    rw [div_le_iff₀ hE₀]
    have h_mul : C_bih ≤ E₀ * R ^ 4 := (div_le_iff₀ (pow_pos hR 4)).mp h_le1
    linarith
  · have h_le3 : (1 / 2 : ℝ) * α * (w : ℝ) ^ 2 * R ^ 2 ≤ E₀ := by linarith
    have h_aw_pos : 0 < α * (w : ℝ) ^ 2 := by positivity
    rw [le_div_iff₀ h_aw_pos]
    linarith

/-- Théorème 2 (Strictement convexe sur `(0, +∞)` et unicité absolue du rayon d'équilibre
    `R_{s,3D}(w)`) :
    1. Pour tout `R > 0`, `E''_w(R) > 0`,
    2. La dérivée `E'_w(R)` est strictement croissante sur `(0, +∞)`,
    3. Il existe au plus un rayon d'équilibre `R_s > 0` tel que `E'_w(R_s) = 0`. -/
theorem hopfEffectiveEnergy_unique_equilibrium
    (C_bih C_grad α : ℝ) (w : ℕ)
    (hC_bih : 0 < C_bih) (hC_grad : 0 ≤ C_grad) (hα : 0 < α) (hw : 1 ≤ w) :
    (∀ R : ℝ, 0 < R → 0 < hopfEffectiveEnergySecondDeriv C_bih C_grad α w R) ∧
    (∀ R₁ R₂ : ℝ, 0 < R₁ → R₁ < R₂ →
      hopfEffectiveEnergyDeriv C_bih C_grad α w R₁ <
      hopfEffectiveEnergyDeriv C_bih C_grad α w R₂) ∧
    (∀ R₁ R₂ : ℝ, 0 < R₁ → 0 < R₂ →
      hopfEffectiveEnergyDeriv C_bih C_grad α w R₁ = 0 →
      hopfEffectiveEnergyDeriv C_bih C_grad α w R₂ = 0 → R₁ = R₂) := by
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_pos_d2 : ∀ R : ℝ, 0 < R → 0 < hopfEffectiveEnergySecondDeriv C_bih C_grad α w R := by
    intro R hR
    unfold hopfEffectiveEnergySecondDeriv
    have h1 : 0 < 20 * C_bih / R ^ 6 := div_pos (by linarith) (pow_pos hR 6)
    have h2 : 0 ≤ 6 * C_grad / R ^ 4 := div_nonneg (by linarith) (pow_pos hR 4).le
    have h3 : 0 < α * (w : ℝ) ^ 2 := by positivity
    linarith
  have h_strict_mono : ∀ R₁ R₂ : ℝ, 0 < R₁ → R₁ < R₂ →
      hopfEffectiveEnergyDeriv C_bih C_grad α w R₁ <
      hopfEffectiveEnergyDeriv C_bih C_grad α w R₂ := by
    intro R₁ R₂ hR₁ hlt
    have hR₂ : 0 < R₂ := lt_trans hR₁ hlt
    unfold hopfEffectiveEnergyDeriv
    have h_p5 : R₁ ^ 5 < R₂ ^ 5 := pow_lt_pow_left₀ hlt hR₁.le (by decide)
    have h_p3 : R₁ ^ 3 < R₂ ^ 3 := pow_lt_pow_left₀ hlt hR₁.le (by decide)
    have h_t1 : -4 * C_bih / R₁ ^ 5 < -4 * C_bih / R₂ ^ 5 := by
      rw [div_lt_div_iff₀ (pow_pos hR₁ 5) (pow_pos hR₂ 5)]
      nlinarith
    have h_t2 : -(2 * C_grad / R₁ ^ 3) ≤ -(2 * C_grad / R₂ ^ 3) := by
      have h_pos_div : 2 * C_grad / R₂ ^ 3 ≤ 2 * C_grad / R₁ ^ 3 := by
        rw [div_le_div_iff₀ (pow_pos hR₂ 3) (pow_pos hR₁ 3)]
        nlinarith
      linarith
    have h_t3 : α * (w : ℝ) ^ 2 * R₁ < α * (w : ℝ) ^ 2 * R₂ :=
      mul_lt_mul_of_pos_left hlt (by positivity)
    have h_sub_eq : -4 * C_bih / R₁ ^ 5 - 2 * C_grad / R₁ ^ 3 =
        -4 * C_bih / R₁ ^ 5 + -(2 * C_grad / R₁ ^ 3) := sub_eq_add_neg _ _
    have h_sub_eq2 : -4 * C_bih / R₂ ^ 5 - 2 * C_grad / R₂ ^ 3 =
        -4 * C_bih / R₂ ^ 5 + -(2 * C_grad / R₂ ^ 3) := sub_eq_add_neg _ _
    linarith
  refine ⟨h_pos_d2, h_strict_mono, ?_⟩
  intro R₁ R₂ hR₁ hR₂ h0₁ h0₂
  rcases lt_trichotomy R₁ R₂ with hlt | rfl | hgt
  · have := h_strict_mono R₁ R₂ hR₁ hlt
    linarith
  · rfl
  · have := h_strict_mono R₂ R₁ hR₂ hgt
    linarith

theorem hopfRadialDynamics_energy_dissipation
    (M Γ C_bih C_grad α : ℝ) (w : ℕ) (hΓ : 0 ≤ Γ)
    (R v : ℝ → ℝ) (a_t : ℝ)
    (hR_pos : ∀ t : ℝ, 0 < R t)
    (hR_deriv : ∀ t : ℝ, HasDerivAt R (v t) t)
    (hv_deriv : ∀ t : ℝ, HasDerivAt v a_t t)
    (h_eom : ∀ t : ℝ, M * a_t + 2 * Γ * v t + hopfEffectiveEnergyDeriv C_bih C_grad α w (R t) = 0)
    (t : ℝ) :

    let E_tot : ℝ → ℝ := fun τ =>
      (1 / 2 : ℝ) * M * (v τ) ^ 2 + hopfEffectiveEnergy C_bih C_grad α w (R τ)
    HasDerivAt E_tot (-2 * Γ * (v t) ^ 2) t ∧ -2 * Γ * (v t) ^ 2 ≤ 0 := by
  dsimp only
  have h_kin : HasDerivAt (fun τ => (1 / 2 : ℝ) * M * (v τ) ^ 2) (M * v t * a_t) t := by
    have hv2 : HasDerivAt (fun τ => (v τ) ^ 2) (2 * v t * a_t) t := by
      have h1 := (hasDerivAt_pow 2 (v t)).comp t (hv_deriv t)
      convert h1 using 1
      · rfl
      · norm_num;
    convert hv2.const_mul ((1 / 2 : ℝ) * M) using 1
    ring

  have h_pot : HasDerivAt (fun τ => hopfEffectiveEnergy C_bih C_grad α w (R τ))
      (hopfEffectiveEnergyDeriv C_bih C_grad α w (R t) * v t) t :=
    (hopfEffectiveEnergy_hasDerivAt C_bih C_grad α w (R t) (hR_pos t).ne').comp t (hR_deriv t)
  have h_sum := h_kin.add h_pot
  have h_alg : M * v t * a_t + hopfEffectiveEnergyDeriv C_bih C_grad α w (R t) * v t =
      -2 * Γ * (v t) ^ 2 := by
    have he := h_eom t
    calc M * v t * a_t + hopfEffectiveEnergyDeriv C_bih C_grad α w (R t) * v t
        = v t * (M * a_t + 2 * Γ * v t + hopfEffectiveEnergyDeriv C_bih C_grad α w (R t)) -
          2 * Γ * (v t) ^ 2 := by ring
      _ = v t * 0 - 2 * Γ * (v t) ^ 2 := by rw [he]
      _ = -2 * Γ * (v t) ^ 2 := by ring
  rw [h_alg] at h_sum
  refine ⟨h_sum, ?_⟩
  have hv2_nonneg : 0 ≤ (v t) ^ 2 := sq_nonneg (v t)
  nlinarith

#print axioms hopfEffectiveEnergy_coercive_bounds
#print axioms hopfEffectiveEnergy_unique_equilibrium
#print axioms hopfRadialDynamics_energy_dissipation

end MCDS.HopfTopologicalAttractor3D

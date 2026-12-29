import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import MCDS.SpinorialEDP079Unification

namespace MCDS.EDP079SpinorFlowRepresentation

open Real MCDS.SpinorialEDP079Unification

/-!
# Représentation Dynamique Exacte du Flot de l'EDP 079 sur le Spineur de Hopf
Nous démontrons le théorème de passage du générateur différentiel `A` de l'EDP 079
à l'évolution spinorielle `evolveSpinorAdapted` :
1. **Conjugaison différentielle :** Si `(q, v)` vérifie `q' = v` et `v' = -K q - 2 G v`
   avec `K = Ω² + G²` (`Ω ≠ 0`), alors les coordonnées complexes adaptées
   `x = q` et `y = (v + G q) / Ω` vérifient `x' = -G x + Ω y` et `y' = -Ω x - G y`.
2. **Intégration exacte du flot :** Par redressement unitaire `e^{G t} R(-Ω t)`, on prouve
   sans axiome supplémentaire que pour tout `t : ℝ` :
     `Φ(q(t), v(t)) = evolveSpinorAdapted (exp (-G * t) * cos (Ω * t)) (-exp (-G * t) * sin (Ω * t)) (Φ(q(0), v(0)))`.
3. **Loi de conservation dynamique de Hopf :** Toute trajectoire non nulle d'un doublet
   invariant de l'EDP 079 conserve exactement son vecteur de Hopf `n(t) = n(0) ∈ S²`
   pour tout `t : ℝ`, malgré la dissipation `G > 0`.
-/

/-- Application de passage canonique de l'espace des phases réel du doublet `(q₁, v₁, q₂, v₂)`
    vers le spineur de Weyl adapté à la structure complexe dissipative `J_D` -/
noncomputable def phaseToAdaptedSpinor (G Ω q₁ v₁ q₂ v₂ : ℝ) : WeylSpinor :=
  { x₁ := q₁
    y₁ := (v₁ + G * q₁) / Ω
    x₂ := q₂
    y₂ := (v₂ + G * q₂) / Ω }

/-- Lemme 1 (Conjugaison différentielle d'un mode sous-amorti de l'EDP 079) :
    Si `q' = v` et `v' = -(Ω² + G²) q - 2 G v`, alors `x = q` et `y = (v + G q) / Ω`
    obéissent au système complexe linéaire `x' = -G x + Ω y` et `y' = -Ω x - G y`. -/
lemma mode_adapted_coordinates_deriv
    (G Ω : ℝ) (hΩ : Ω ≠ 0) (q v : ℝ → ℝ)
    (hq : ∀ t, HasDerivAt q (v t) t)
    (hv : ∀ t, HasDerivAt v (-(Ω ^ 2 + G ^ 2) * q t - 2 * G * v t) t) (t : ℝ) :
    let x : ℝ → ℝ := q
    let y : ℝ → ℝ := fun s => (v s + G * q s) / Ω
    HasDerivAt x (-G * x t + Ω * y t) t ∧
    HasDerivAt y (-Ω * x t - G * y t) t := by
  dsimp only
  refine ⟨?_, ?_⟩
  · have h_alg : v t = -G * q t + Ω * ((v t + G * q t) / Ω) := by
      field_simp [hΩ]
      ring
    rw [← h_alg]
    exact hq t
  · have h_num : HasDerivAt (fun s => v s + G * q s)
        ((-(Ω ^ 2 + G ^ 2) * q t - 2 * G * v t) + G * v t) t :=
      (hv t).add ((hq t).const_mul G)
    have h_div := h_num.div_const Ω
    have h_alg : ((-(Ω ^ 2 + G ^ 2) * q t - 2 * G * v t) + G * v t) / Ω =
        -Ω * q t - G * ((v t + G * q t) / Ω) := by
      field_simp [hΩ]
      ring
    rwa [h_alg] at h_div

/-- Lemme 2 (Intégration exacte par redressement unitaire `e^{G t} R(-Ω t)`) :
    Toute solution de `x' = -G x + Ω y`, `y' = -Ω x - G y` s'écrit exactement sous la forme
    `x(t) = c(t) x(0) - s(t) y(0)`, `y(t) = s(t) x(0) + c(t) y(0)` avec
    `c(t) = exp(-G t) cos(Ω t)` et `s(t) = -exp(-G t) sin(Ω t)`. -/
lemma damped_rotation_exact_flow
    (G Ω : ℝ) (x y : ℝ → ℝ)
    (hx : ∀ t, HasDerivAt x (-G * x t + Ω * y t) t)
    (hy : ∀ t, HasDerivAt y (-Ω * x t - G * y t) t) (t : ℝ) :
    let c := Real.exp (-G * t) * Real.cos (Ω * t)
    let s := -Real.exp (-G * t) * Real.sin (Ω * t)
    x t = c * x 0 - s * y 0 ∧ y t = s * x 0 + c * y 0 := by
  dsimp only
  let u : ℝ → ℝ := fun τ =>
    Real.exp (G * τ) * (Real.cos (Ω * τ) * x τ - Real.sin (Ω * τ) * y τ)
  let w : ℝ → ℝ := fun τ =>
    Real.exp (G * τ) * (Real.sin (Ω * τ) * x τ + Real.cos (Ω * τ) * y τ)
  have hE : ∀ τ, HasDerivAt (fun τ => Real.exp (G * τ)) (Real.exp (G * τ) * G) τ := by
    intro τ
    have h1 : HasDerivAt (fun τ => G * τ) G τ := by
      simpa using (hasDerivAt_id' τ).const_mul G
    exact (Real.hasDerivAt_exp (G * τ)).comp τ h1
  have hC : ∀ τ, HasDerivAt (fun τ => Real.cos (Ω * τ)) (-Real.sin (Ω * τ) * Ω) τ := by
    intro τ
    have h1 : HasDerivAt (fun τ => Ω * τ) Ω τ := by
      simpa using (hasDerivAt_id' τ).const_mul Ω
    exact (Real.hasDerivAt_cos (Ω * τ)).comp τ h1
  have hS : ∀ τ, HasDerivAt (fun τ => Real.sin (Ω * τ)) (Real.cos (Ω * τ) * Ω) τ := by
    intro τ
    have h1 : HasDerivAt (fun τ => Ω * τ) Ω τ := by
      simpa using (hasDerivAt_id' τ).const_mul Ω
    exact (Real.hasDerivAt_sin (Ω * τ)).comp τ h1
  have hu_deriv : ∀ τ, HasDerivAt u 0 τ := by
    intro τ
    have h_inner : HasDerivAt (fun τ => Real.cos (Ω * τ) * x τ - Real.sin (Ω * τ) * y τ)
        ((-Real.sin (Ω * τ) * Ω) * x τ + Real.cos (Ω * τ) * (-G * x τ + Ω * y τ) -
         ((Real.cos (Ω * τ) * Ω) * y τ + Real.sin (Ω * τ) * (-Ω * x τ - G * y τ))) τ :=
      ((hC τ).mul (hx τ)).sub ((hS τ).mul (hy τ))
    have h_prod := (hE τ).mul h_inner
    have h_zero :
        (Real.exp (G * τ) * G) * (Real.cos (Ω * τ) * x τ - Real.sin (Ω * τ) * y τ) +
        Real.exp (G * τ) *
          ((-Real.sin (Ω * τ) * Ω) * x τ + Real.cos (Ω * τ) * (-G * x τ + Ω * y τ) -
           ((Real.cos (Ω * τ) * Ω) * y τ + Real.sin (Ω * τ) * (-Ω * x τ - G * y τ))) = 0 := by
      ring
    rwa [h_zero] at h_prod
  have hw_deriv : ∀ τ, HasDerivAt w 0 τ := by
    intro τ
    have h_inner : HasDerivAt (fun τ => Real.sin (Ω * τ) * x τ + Real.cos (Ω * τ) * y τ)
        ((Real.cos (Ω * τ) * Ω) * x τ + Real.sin (Ω * τ) * (-G * x τ + Ω * y τ) +
         ((-Real.sin (Ω * τ) * Ω) * y τ + Real.cos (Ω * τ) * (-Ω * x τ - G * y τ))) τ :=
      ((hS τ).mul (hx τ)).add ((hC τ).mul (hy τ))
    have h_prod := (hE τ).mul h_inner
    have h_zero :
        (Real.exp (G * τ) * G) * (Real.sin (Ω * τ) * x τ + Real.cos (Ω * τ) * y τ) +
        Real.exp (G * τ) *
          ((Real.cos (Ω * τ) * Ω) * x τ + Real.sin (Ω * τ) * (-G * x τ + Ω * y τ) +
           ((-Real.sin (Ω * τ) * Ω) * y τ + Real.cos (Ω * τ) * (-Ω * x τ - G * y τ))) = 0 := by
      ring
    rwa [h_zero] at h_prod
  have h_const_of_zero : ∀ f : ℝ → ℝ, (∀ τ, HasDerivAt f 0 τ) → f t = f 0 := by
    intro f hf
    have hdiff : Differentiable ℝ f := fun τ => (hf τ).differentiableAt
    have hderiv : ∀ τ, deriv f τ = 0 := fun τ => (hf τ).deriv
    rcases le_total 0 t with ht | ht
    · rcases eq_or_lt_of_le ht with rfl | hlt
      · rfl
      · obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope f hlt hdiff.continuous.continuousOn hdiff.differentiableOn
        rw [hderiv c] at hc
        exact sub_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right (by linarith))
    · rcases eq_or_lt_of_le ht with rfl | hlt
      · rfl
      · obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope f hlt hdiff.continuous.continuousOn hdiff.differentiableOn
        rw [hderiv c] at hc
        exact (sub_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right (by linarith))).symm
  have hu_const : u t = u 0 := h_const_of_zero u hu_deriv
  have hw_const : w t = w 0 := h_const_of_zero w hw_deriv
  have hu0 : u 0 = x 0 := by simp [u]
  have hw0 : w 0 = y 0 := by simp [w]
  rw [hu0] at hu_const
  rw [hw0] at hw_const
  have h_id_trig : Real.cos (Ω * t) ^ 2 + Real.sin (Ω * t) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (Ω * t)
  have h_exp_prod : Real.exp (-G * t) * Real.exp (G * t) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  refine ⟨?_, ?_⟩
  · calc x t = (Real.exp (-G * t) * Real.exp (G * t)) *
               (Real.cos (Ω * t) ^ 2 + Real.sin (Ω * t) ^ 2) * x t := by
                 rw [h_exp_prod, h_id_trig]; ring
      _ = Real.exp (-G * t) * Real.cos (Ω * t) * u t +
          Real.exp (-G * t) * Real.sin (Ω * t) * w t := by
            dsimp only [u, w]; ring
      _ = Real.exp (-G * t) * Real.cos (Ω * t) * x 0 +
          Real.exp (-G * t) * Real.sin (Ω * t) * y 0 := by
            rw [hu_const, hw_const]
      _ = Real.exp (-G * t) * Real.cos (Ω * t) * x 0 -
          (-Real.exp (-G * t) * Real.sin (Ω * t)) * y 0 := by ring
  · calc y t = (Real.exp (-G * t) * Real.exp (G * t)) *
               (Real.cos (Ω * t) ^ 2 + Real.sin (Ω * t) ^ 2) * y t := by
                 rw [h_exp_prod, h_id_trig]; ring
      _ = -Real.exp (-G * t) * Real.sin (Ω * t) * u t +
          Real.exp (-G * t) * Real.cos (Ω * t) * w t := by
            dsimp only [u, w]; ring
      _ = -Real.exp (-G * t) * Real.sin (Ω * t) * x 0 +
          Real.exp (-G * t) * Real.cos (Ω * t) * y 0 := by
            rw [hu_const, hw_const]

/-- Théorème Principal (Représentation dynamique exacte du flot de l'EDP 079 et conservation
    temporelle du vecteur de Hopf `n(t) = n(0)`) :
    Pour toute solution différentiable `(q₁, v₁, q₂, v₂)` d'un doublet invariant de l'EDP 079
    gouverné par le générateur `A` (`qₖ' = vₖ`, `vₖ' = -K qₖ - 2 G vₖ` avec `K = Ω² + G²`, `Ω ≠ 0`) :
      1. Le spineur adapté `ψ(t) = phaseToAdaptedSpinor G Ω (q₁ t) (v₁ t) (q₂ t) (v₂ t)` est
         **exactement** la représentation du flot dissipatif `evolveSpinorAdapted c(t) s(t) (ψ 0)`,
      2. Tant que l'état initial est non nul (`(ψ 0).normSq ≠ 0`), le vecteur de Hopf normalisé
         `n(ψ(t)) ∈ S²` est **strictement constant pour tout `t : ℝ`**. -/

theorem edp079_doublet_flow_represents_spinor_and_preserves_hopf
    (K G Ω : ℝ) (hΩ : Ω ≠ 0) (hK : K = Ω ^ 2 + G ^ 2)
    (q₁ v₁ q₂ v₂ : ℝ → ℝ)
    (hq₁ : ∀ t, HasDerivAt q₁ (v₁ t) t)
    (hv₁ : ∀ t, HasDerivAt v₁ (-K * q₁ t - 2 * G * v₁ t) t)
    (hq₂ : ∀ t, HasDerivAt q₂ (v₂ t) t)
    (hv₂ : ∀ t, HasDerivAt v₂ (-K * q₂ t - 2 * G * v₂ t) t) :
    let ψ : ℝ → WeylSpinor := fun t => phaseToAdaptedSpinor G Ω (q₁ t) (v₁ t) (q₂ t) (v₂ t)
    (∀ t : ℝ, ψ t = evolveSpinorAdapted
      (Real.exp (-G * t) * Real.cos (Ω * t))
      (-Real.exp (-G * t) * Real.sin (Ω * t)) (ψ 0)) ∧
    ((ψ 0).normSq ≠ 0 → ∀ t : ℝ, hopfVectorNormalized (ψ t) = hopfVectorNormalized (ψ 0)) := by
  dsimp only
  have hv₁' : ∀ t, HasDerivAt v₁ (-(Ω ^ 2 + G ^ 2) * q₁ t - 2 * G * v₁ t) t := by
    intro t; simpa [hK] using hv₁ t
  have hv₂' : ∀ t, HasDerivAt v₂ (-(Ω ^ 2 + G ^ 2) * q₂ t - 2 * G * v₂ t) t := by
    intro t; simpa [hK] using hv₂ t
  have h_flow : ∀ t : ℝ,
      phaseToAdaptedSpinor G Ω (q₁ t) (v₁ t) (q₂ t) (v₂ t) =
      evolveSpinorAdapted
        (Real.exp (-G * t) * Real.cos (Ω * t))
        (-Real.exp (-G * t) * Real.sin (Ω * t))
        (phaseToAdaptedSpinor G Ω (q₁ 0) (v₁ 0) (q₂ 0) (v₂ 0)) := by
    intro t
    have hd1 := fun τ => mode_adapted_coordinates_deriv G Ω hΩ q₁ v₁ hq₁ hv₁' τ
    have hd2 := fun τ => mode_adapted_coordinates_deriv G Ω hΩ q₂ v₂ hq₂ hv₂' τ
    have hf1 := damped_rotation_exact_flow G Ω q₁ (fun s => (v₁ s + G * q₁ s) / Ω)
      (fun τ => (hd1 τ).1) (fun τ => (hd1 τ).2) t
    have hf2 := damped_rotation_exact_flow G Ω q₂ (fun s => (v₂ s + G * q₂ s) / Ω)
      (fun τ => (hd2 τ).1) (fun τ => (hd2 τ).2) t
    dsimp only [phaseToAdaptedSpinor, evolveSpinorAdapted]
    simp only [WeylSpinor.mk.injEq]
    exact ⟨hf1.1, hf1.2, hf2.1, hf2.2⟩
  refine ⟨h_flow, fun hψ0 t => ?_⟩
  rw [h_flow t]
  have hcs :
      (Real.exp (-G * t) * Real.cos (Ω * t)) ^ 2 +
      (-Real.exp (-G * t) * Real.sin (Ω * t)) ^ 2 ≠ 0 := by
    have h_eq :
        (Real.exp (-G * t) * Real.cos (Ω * t)) ^ 2 +
        (-Real.exp (-G * t) * Real.sin (Ω * t)) ^ 2 =
        Real.exp (-G * t) ^ 2 * (Real.cos (Ω * t) ^ 2 + Real.sin (Ω * t) ^ 2) := by
      ring
    rw [h_eq, Real.cos_sq_add_sin_sq, mul_one]
    exact pow_ne_zero 2 (Real.exp_ne_zero _)
  exact hopf_vector_invariant_under_dissipative_flow _ _ hcs _ hψ0

#print axioms edp079_doublet_flow_represents_spinor_and_preserves_hopf

end MCDS.EDP079SpinorFlowRepresentation

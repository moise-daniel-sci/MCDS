import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import MCDS.HopfParametrizationBridge

namespace MCDS.BerryConnectionDerivation

open Real MCDS.SpinorialEDP079Unification MCDS.HopfDegreeFactorization
open MCDS.WhiteheadIntegralDegreeProof MCDS.HopfParametrizationBridge

/-- Spineur normalisé `s_w(η, φ₁, φ₂) = F_w(Z) / ‖F_w(Z)‖ ∈ S³` -/
noncomputable def normalizedHopfSpinor (w : ℕ) (η φ₁ φ₂ : ℝ) : WeylSpinor :=
  let F := windingEndoRaw w (toroidalSpinorS3 η φ₁ φ₂)
  let N := Real.sqrt F.normSq
  { x₁ := F.x₁ / N
    y₁ := F.y₁ / N
    x₂ := F.x₂ / N
    y₂ := F.y₂ / N }

/-- Produit symplectique `Im(s† · ds) = (x₁ dy₁ - y₁ dx₁) + (x₂ dy₂ - y₂ dx₂)` -/
def berryInnerIm (s ds : WeylSpinor) : ℝ :=
  (s.x₁ * ds.y₁ - s.y₁ * ds.x₁) + (s.x₂ * ds.y₂ - s.y₂ * ds.x₂)

/-- Connexion de Berry effective `A_eff = (Im(s† ∂_η s), Im(s† ∂_{φ₁} s), Im(s† ∂_{φ₂} s))` -/
noncomputable def effectiveBerryConnection (w : ℕ) (η φ₁ φ₂ : ℝ) : ℝ × ℝ × ℝ :=
  let s := normalizedHopfSpinor w η φ₁ φ₂
  let dη := WeylSpinor.mk
    (deriv (fun t => (normalizedHopfSpinor w t φ₁ φ₂).x₁) η)
    (deriv (fun t => (normalizedHopfSpinor w t φ₁ φ₂).y₁) η)
    (deriv (fun t => (normalizedHopfSpinor w t φ₁ φ₂).x₂) η)
    (deriv (fun t => (normalizedHopfSpinor w t φ₁ φ₂).y₂) η)
  let dφ₁ := WeylSpinor.mk
    (deriv (fun t => (normalizedHopfSpinor w η t φ₂).x₁) φ₁)
    (deriv (fun t => (normalizedHopfSpinor w η t φ₂).y₁) φ₁)
    (deriv (fun t => (normalizedHopfSpinor w η t φ₂).x₂) φ₁)
    (deriv (fun t => (normalizedHopfSpinor w η t φ₂).y₂) φ₁)
  let dφ₂ := WeylSpinor.mk
    (deriv (fun t => (normalizedHopfSpinor w η φ₁ t).x₁) φ₂)
    (deriv (fun t => (normalizedHopfSpinor w η φ₁ t).y₁) φ₂)
    (deriv (fun t => (normalizedHopfSpinor w η φ₁ t).x₂) φ₂)
    (deriv (fun t => (normalizedHopfSpinor w η φ₁ t).y₂) φ₂)
  (berryInnerIm s dη, berryInnerIm s dφ₁, berryInnerIm s dφ₂)

/-- Lemme 1 (Positivité stricte de `u_w(η)` et `1 - u_w(η)` sur `(0, π/2)`) -/
lemma hopfRadialProfile_pos_and_lt_one (w : ℕ) (η : ℝ)
    (hη0 : 0 < η) (hηpi : η < Real.pi / 2) :
    0 < hopfRadialProfile w η ∧ 0 < 1 - hopfRadialProfile w η := by
  have hsin : 0 < Real.sin η := Real.sin_pos_of_pos_of_lt_pi hη0 (by linarith)
  have hcos : 0 < Real.cos η := Real.cos_pos_of_mem_Ioo ⟨by linarith, hηpi⟩
  have hD : 0 < (Real.cos η) ^ 2 + (Real.sin η) ^ (2 * w) := hopfRadialProfile_denom_pos w η
  unfold hopfRadialProfile
  refine ⟨div_pos (pow_pos hsin _) hD, ?_⟩
  have h_sub : 1 - Real.sin η ^ (2 * w) / (Real.cos η ^ 2 + Real.sin η ^ (2 * w)) =
      Real.cos η ^ 2 / (Real.cos η ^ 2 + Real.sin η ^ (2 * w)) := by
    field_simp [hD.ne']
    ring
  rw [h_sub]
  exact div_pos (sq_pos_of_ne_zero hcos.ne') hD

/-- Lemme 2 (Composante radiale nulle de la connexion effective : `Im(s_w† ∂_η s_w) = 0`) -/
theorem effectiveBerryConnection_eta_eq_zero
    (w : ℕ) (η φ₁ φ₂ : ℝ) (hη0 : 0 < η) (hηpi : η < Real.pi / 2) :
    (effectiveBerryConnection w η φ₁ φ₂).1 = 0 := by
  have hsin : 0 < Real.sin η := Real.sin_pos_of_pos_of_lt_pi hη0 (by linarith)
  have hcos : 0 < Real.cos η := Real.cos_pos_of_mem_Ioo ⟨by linarith, hηpi⟩
  obtain ⟨hu_pos, h1u_pos⟩ := hopfRadialProfile_pos_and_lt_one w η hη0 hηpi
  have ha_deriv : ∃ a' : ℝ, HasDerivAt (fun t => Real.sqrt (1 - hopfRadialProfile w t)) a' η := by
    have h1 : HasDerivAt (fun t => 1 - hopfRadialProfile w t) (-hopfRadialProfileDeriv w η) η := by
      convert (hasDerivAt_const η (1 : ℝ)).sub (hopfRadialProfile_hasDerivAt w η) using 1
      ring
    have h_eq : (fun t => Real.sqrt (1 - hopfRadialProfile w t)) =
        (fun t => (1 - hopfRadialProfile w t) ^ ((1 / 2 : ℝ))) := by
      ext t; exact Real.sqrt_eq_rpow _
    rw [h_eq]
    refine ⟨(1 / 2 : ℝ) * (1 - hopfRadialProfile w η) ^ ((1 / 2 : ℝ) - 1) *
      (-hopfRadialProfileDeriv w η), ?_⟩
    convert (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl h1u_pos.ne')).comp η h1 using 1; rfl
  have hb_deriv : ∃ b' : ℝ, HasDerivAt (fun t => Real.sqrt (hopfRadialProfile w t)) b' η := by
    have h1 := hopfRadialProfile_hasDerivAt w η
    have h_eq : (fun t => Real.sqrt (hopfRadialProfile w t)) =
        (fun t => (hopfRadialProfile w t) ^ ((1 / 2 : ℝ))) := by
      ext t; exact Real.sqrt_eq_rpow _
    rw [h_eq]
    refine ⟨(1 / 2 : ℝ) * (hopfRadialProfile w η) ^ ((1 / 2 : ℝ) - 1) *
      (hopfRadialProfileDeriv w η), ?_⟩
    convert (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hu_pos.ne')).comp η h1 using 1; rfl
  obtain ⟨a', ha'⟩ := ha_deriv
  obtain ⟨b', hb'⟩ := hb_deriv
  have h_loc_eq : ∀ᶠ t in nhds η,
      normalizedHopfSpinor w t φ₁ φ₂ =
      WeylSpinor.mk
        (Real.sqrt (1 - hopfRadialProfile w t) * Real.cos φ₁)
        (Real.sqrt (1 - hopfRadialProfile w t) * Real.sin φ₁)
        (Real.sqrt (hopfRadialProfile w t) * Real.cos ((w : ℝ) * φ₂))
        (Real.sqrt (hopfRadialProfile w t) * Real.sin ((w : ℝ) * φ₂)) := by
    have h_open : Set.Ioo 0 (Real.pi / 2) ∈ nhds η := Ioo_mem_nhds hη0 hηpi
    filter_upwards [h_open] with t ⟨ht0, htpi⟩
    have hcs := windingEndoRaw_normalized_eq_whitehead_ansatz w t φ₁ φ₂
      (Real.cos_pos_of_mem_Ioo ⟨by linarith, htpi⟩).le
      (Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith)).le
    dsimp only [normalizedHopfSpinor]
    congr 1
    · exact hcs.1
    · exact hcs.2.1
    · exact hcs.2.2.1
    · exact hcs.2.2.2
  have hx1 : deriv (fun t => (normalizedHopfSpinor w t φ₁ φ₂).x₁) η = a' * Real.cos φ₁ := by
    have hcongr : (fun t => (normalizedHopfSpinor w t φ₁ φ₂).x₁) =ᶠ[nhds η]
        (fun t => Real.sqrt (1 - hopfRadialProfile w t) * Real.cos φ₁) :=
      h_loc_eq.mono (fun t ht => congrArg WeylSpinor.x₁ ht)
    rw [hcongr.deriv_eq]
    exact (ha'.mul_const (Real.cos φ₁)).deriv
  have hy1 : deriv (fun t => (normalizedHopfSpinor w t φ₁ φ₂).y₁) η = a' * Real.sin φ₁ := by
    have hcongr : (fun t => (normalizedHopfSpinor w t φ₁ φ₂).y₁) =ᶠ[nhds η]
        (fun t => Real.sqrt (1 - hopfRadialProfile w t) * Real.sin φ₁) :=
      h_loc_eq.mono (fun t ht => congrArg WeylSpinor.y₁ ht)
    rw [hcongr.deriv_eq]
    exact (ha'.mul_const (Real.sin φ₁)).deriv
  have hx2 : deriv (fun t => (normalizedHopfSpinor w t φ₁ φ₂).x₂) η = b' * Real.cos ((w : ℝ) * φ₂) := by
    have hcongr : (fun t => (normalizedHopfSpinor w t φ₁ φ₂).x₂) =ᶠ[nhds η]
        (fun t => Real.sqrt (hopfRadialProfile w t) * Real.cos ((w : ℝ) * φ₂)) :=
      h_loc_eq.mono (fun t ht => congrArg WeylSpinor.x₂ ht)
    rw [hcongr.deriv_eq]
    exact (hb'.mul_const (Real.cos ((w : ℝ) * φ₂))).deriv
  have hy2 : deriv (fun t => (normalizedHopfSpinor w t φ₁ φ₂).y₂) η = b' * Real.sin ((w : ℝ) * φ₂) := by
    have hcongr : (fun t => (normalizedHopfSpinor w t φ₁ φ₂).y₂) =ᶠ[nhds η]
        (fun t => Real.sqrt (hopfRadialProfile w t) * Real.sin ((w : ℝ) * φ₂)) :=
      h_loc_eq.mono (fun t ht => congrArg WeylSpinor.y₂ ht)
    rw [hcongr.deriv_eq]
    exact (hb'.mul_const (Real.sin ((w : ℝ) * φ₂))).deriv
  have hcs0 := windingEndoRaw_normalized_eq_whitehead_ansatz w η φ₁ φ₂ hcos.le hsin.le
  dsimp only [effectiveBerryConnection, berryInnerIm, normalizedHopfSpinor] at *
  rw [hx1, hy1, hx2, hy2, hcs0.1, hcs0.2.1, hcs0.2.2.1, hcs0.2.2.2]
  ring

/-- Lemme 3 (Composantes angulaires exactes de la connexion effective) -/
theorem effectiveBerryConnection_angular_eq
    (w : ℕ) (η φ₁ φ₂ : ℝ) (hcos : 0 ≤ Real.cos η) (hsin : 0 ≤ Real.sin η) :
    (effectiveBerryConnection w η φ₁ φ₂).2.1 = 1 - hopfRadialProfile w η ∧
    (effectiveBerryConnection w η φ₁ φ₂).2.2 = (w : ℝ) * hopfRadialProfile w η := by
  have h_id_φ₁ : ∀ t : ℝ,
      normalizedHopfSpinor w η t φ₂ =
      WeylSpinor.mk
        (Real.sqrt (1 - hopfRadialProfile w η) * Real.cos t)
        (Real.sqrt (1 - hopfRadialProfile w η) * Real.sin t)
        (Real.sqrt (hopfRadialProfile w η) * Real.cos ((w : ℝ) * φ₂))
        (Real.sqrt (hopfRadialProfile w η) * Real.sin ((w : ℝ) * φ₂)) := by
    intro t
    have hcs := windingEndoRaw_normalized_eq_whitehead_ansatz w η t φ₂ hcos hsin
    dsimp only [normalizedHopfSpinor]
    congr 1
    · exact hcs.1
    · exact hcs.2.1
    · exact hcs.2.2.1
    · exact hcs.2.2.2
  have h_id_φ₂ : ∀ t : ℝ,
      normalizedHopfSpinor w η φ₁ t =
      WeylSpinor.mk
        (Real.sqrt (1 - hopfRadialProfile w η) * Real.cos φ₁)
        (Real.sqrt (1 - hopfRadialProfile w η) * Real.sin φ₁)
        (Real.sqrt (hopfRadialProfile w η) * Real.cos ((w : ℝ) * t))
        (Real.sqrt (hopfRadialProfile w η) * Real.sin ((w : ℝ) * t)) := by
    intro t
    have hcs := windingEndoRaw_normalized_eq_whitehead_ansatz w η φ₁ t hcos hsin
    dsimp only [normalizedHopfSpinor]
    congr 1
    · exact hcs.1
    · exact hcs.2.1
    · exact hcs.2.2.1
    · exact hcs.2.2.2
  have h_dcos_w : HasDerivAt (fun t => Real.cos ((w : ℝ) * t)) (-Real.sin ((w : ℝ) * φ₂) * (w : ℝ)) φ₂ := by
    have h1 : HasDerivAt (fun t => (w : ℝ) * t) (w : ℝ) φ₂ := by
      simpa using (hasDerivAt_id' φ₂).const_mul (w : ℝ)
    exact (Real.hasDerivAt_cos ((w : ℝ) * φ₂)).comp φ₂ h1
  have h_dsin_w : HasDerivAt (fun t => Real.sin ((w : ℝ) * t)) (Real.cos ((w : ℝ) * φ₂) * (w : ℝ)) φ₂ := by
    have h1 : HasDerivAt (fun t => (w : ℝ) * t) (w : ℝ) φ₂ := by
      simpa using (hasDerivAt_id' φ₂).const_mul (w : ℝ)
    exact (Real.hasDerivAt_sin ((w : ℝ) * φ₂)).comp φ₂ h1
  have h1u_nonneg : 0 ≤ 1 - hopfRadialProfile w η := by
    unfold hopfRadialProfile
    have hD := hopfRadialProfile_denom_pos w η
    have h_sub : 1 - Real.sin η ^ (2 * w) / (Real.cos η ^ 2 + Real.sin η ^ (2 * w)) =
        Real.cos η ^ 2 / (Real.cos η ^ 2 + Real.sin η ^ (2 * w)) := by
      field_simp [hD.ne']; ring
    rw [h_sub]; positivity
  have hu_nonneg : 0 ≤ hopfRadialProfile w η := by
    unfold hopfRadialProfile
    have hD := hopfRadialProfile_denom_pos w η
    positivity
  refine ⟨?_, ?_⟩
  · dsimp only [effectiveBerryConnection, berryInnerIm]
    simp only [h_id_φ₁, deriv_const, deriv_const_mul_field', Real.deriv_cos, Real.deriv_sin]
    calc (Real.sqrt (1 - hopfRadialProfile w η) * Real.cos φ₁) *
           (Real.sqrt (1 - hopfRadialProfile w η) * Real.cos φ₁) -
         (Real.sqrt (1 - hopfRadialProfile w η) * Real.sin φ₁) *
           (Real.sqrt (1 - hopfRadialProfile w η) * -Real.sin φ₁) +
         (Real.sqrt (hopfRadialProfile w η) * Real.cos ((w : ℝ) * φ₂) * 0 -
          Real.sqrt (hopfRadialProfile w η) * Real.sin ((w : ℝ) * φ₂) * 0)
        = (Real.sqrt (1 - hopfRadialProfile w η)) ^ 2 *
          (Real.cos φ₁ ^ 2 + Real.sin φ₁ ^ 2) := by ring
      _ = (1 - hopfRadialProfile w η) * 1 := by
            rw [Real.sq_sqrt h1u_nonneg, Real.cos_sq_add_sin_sq]
      _ = 1 - hopfRadialProfile w η := mul_one _
  · dsimp only [effectiveBerryConnection, berryInnerIm]
    simp only [h_id_φ₂, deriv_const, deriv_const_mul_field']
    rw [h_dcos_w.deriv, h_dsin_w.deriv]
    calc (Real.sqrt (1 - hopfRadialProfile w η) * Real.cos φ₁ * 0 -
          Real.sqrt (1 - hopfRadialProfile w η) * Real.sin φ₁ * 0) +
         ((Real.sqrt (hopfRadialProfile w η) * Real.cos ((w : ℝ) * φ₂)) *
            (Real.sqrt (hopfRadialProfile w η) * (Real.cos ((w : ℝ) * φ₂) * (w : ℝ))) -
          (Real.sqrt (hopfRadialProfile w η) * Real.sin ((w : ℝ) * φ₂)) *
            (Real.sqrt (hopfRadialProfile w η) * (-Real.sin ((w : ℝ) * φ₂) * (w : ℝ))))
        = (w : ℝ) * (Real.sqrt (hopfRadialProfile w η)) ^ 2 *
          (Real.cos ((w : ℝ) * φ₂) ^ 2 + Real.sin ((w : ℝ) * φ₂) ^ 2) := by ring
      _ = (w : ℝ) * hopfRadialProfile w η * 1 := by
            rw [Real.sq_sqrt hu_nonneg, Real.cos_sq_add_sin_sq]
      _ = (w : ℝ) * hopfRadialProfile w η := mul_one _

/-- Théorème Principal (Identification géométrique complète de la connexion effective à
    `pullbackBerryForm` et certification de `Hopf(H ∘ f_w) = w`) -/
theorem effectiveBerryConnection_eq_pullbackBerryForm_and_whitehead_charge
    (w : ℕ) (hw : 1 ≤ w) :
    (∀ η φ₁ φ₂ : ℝ, 0 < η → η < Real.pi / 2 →
      effectiveBerryConnection w η φ₁ φ₂ = pullbackBerryForm w η) ∧
    (1 / (4 * Real.pi ^ 2)) *
      (∫ _φ₁ in (0 : ℝ)..(2 * Real.pi),
        (∫ _φ₂ in (0 : ℝ)..(2 * Real.pi),
          (∫ η in (0 : ℝ)..(Real.pi / 2),
            wedgeOneTwoFormOrientedS3 (pullbackBerryForm w η) (pullbackCurvatureTwoForm w η)))) =
    (w : ℝ) := by
  refine ⟨fun η φ₁ φ₂ hη0 hηpi => ?_, whitehead_charge_of_constructed_map_equals_w w hw⟩
  have hcos : 0 ≤ Real.cos η := (Real.cos_pos_of_mem_Ioo ⟨by linarith, hηpi⟩).le
  have hsin : 0 ≤ Real.sin η := (Real.sin_pos_of_pos_of_lt_pi hη0 (by linarith)).le
  have h_eta := effectiveBerryConnection_eta_eq_zero w η φ₁ φ₂ hη0 hηpi
  obtain ⟨h_phi1, h_phi2⟩ := effectiveBerryConnection_angular_eq w η φ₁ φ₂ hcos hsin
  dsimp only [pullbackBerryForm]
  exact Prod.ext h_eta (Prod.ext h_phi1 h_phi2)

#print axioms effectiveBerryConnection_eta_eq_zero
#print axioms effectiveBerryConnection_angular_eq
#print axioms effectiveBerryConnection_eq_pullbackBerryForm_and_whitehead_charge

end MCDS.BerryConnectionDerivation

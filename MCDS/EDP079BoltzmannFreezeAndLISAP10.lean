import MCDS.EDP079TopologicalSolitonsAndEtaBP10
import MCDS.EDP079DynamicalBaryoDerivationP10

/-! # Gel cinétique de Boltzmann et spectre d'ondes gravitationnelles LISA (EDP 079)

Ce module lève deux verrous complémentaires :
1. **Gel cinétique de Boltzmann (`boltzmannFreezeFactor`)** :
   `f_freeze(τ) = (1 - exp(-τ)) / τ` pour `τ > 0`.
   - `boltzmannFreezeFactor_pos` : `0 < f_freeze(τ)` ;
   - `boltzmannFreezeFactor_lt_one` : `f_freeze(τ) < 1` ;
   - `boltzmannFreezeFactor_strictAnti` : stricte décroissance sur `(0, +∞)` ;
   - `boltzmann_baryon_asymmetry_pos` : positivité de `abInitioEtaB`.
2. **Spectre d'ondes gravitationnelles stochastiques LISA** :
   - `lisaPeakFrequency` et loi d'échelle linéaire avec `T_ew` ;
   - `gwSpectralEnvelope` et borne infrarouge causale en `f³` (`gwSpectralEnvelope_causal_ir_bound`).
-/

namespace EDP079

/-- Efficacité de gel cinétique de Boltzmann à opacité intégrée `τ_wash > 0` :
`f_freeze(τ_wash) = (1 - exp(-τ_wash)) / τ_wash`. -/
noncomputable def boltzmannFreezeFactor (τ_wash : ℝ) : ℝ :=
  (1 - Real.exp (-τ_wash)) / τ_wash

theorem boltzmannFreezeFactor_pos {τ_wash : ℝ} (hτ : 0 < τ_wash) :
    0 < boltzmannFreezeFactor τ_wash := by
  unfold boltzmannFreezeFactor
  have hexp : Real.exp (-τ_wash) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hnum : 0 < 1 - Real.exp (-τ_wash) := sub_pos.mpr hexp
  exact div_pos hnum hτ

theorem boltzmannFreezeFactor_lt_one {τ_wash : ℝ} (hτ : 0 < τ_wash) :
    boltzmannFreezeFactor τ_wash < 1 := by
  unfold boltzmannFreezeFactor
  rw [div_lt_one hτ]
  have h_exp_gt : -τ_wash + 1 < Real.exp (-τ_wash) :=
    Real.add_one_lt_exp (neg_ne_zero.mpr (ne_of_gt hτ))
  linarith

theorem boltzmannFreezeFactor_strictAnti :
    StrictAntiOn boltzmannFreezeFactor (Set.Ioi (0 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ))
  · intro x hx
    have hx_pos : 0 < x := hx
    have h1 : ContinuousAt (fun t => 1 - Real.exp (-t)) x :=
      continuous_const.sub (Real.continuous_exp.comp continuous_neg) |>.continuousAt
    exact (h1.div continuousAt_id (ne_of_gt hx_pos)).continuousWithinAt
  · intro x hx
    have hx_pos : 0 < x := Set.mem_Ioi.mp (interior_Ioi (a := (0 : ℝ)) ▸ hx)
    have h_exp : HasDerivAt (fun t => 1 - Real.exp (-t)) (Real.exp (-x)) x := by
      have h_neg : HasDerivAt (fun t => -t) (-1) x := (hasDerivAt_id x).neg
      have h_comp := (Real.hasDerivAt_exp (-x)).comp x h_neg
      convert (hasDerivAt_const x (1 : ℝ)).sub h_comp using 1
      · ext t; simp
      · ring
    have h_div : HasDerivAt boltzmannFreezeFactor
        ((Real.exp (-x) * x - (1 - Real.exp (-x)) * 1) / x ^ 2) x :=
      h_exp.div (hasDerivAt_id x) (ne_of_gt hx_pos)
    rw [h_div.deriv]
    have h_num_neg : Real.exp (-x) * x - (1 - Real.exp (-x)) * 1 < 0 := by
      have h_add : x + 1 < Real.exp x := Real.add_one_lt_exp (ne_of_gt hx_pos)
      have h_pos_exp : 0 < Real.exp x := Real.exp_pos x
      have h_inv : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
      rw [h_inv]
      have h_mul : ((Real.exp x)⁻¹ * x - (1 - (Real.exp x)⁻¹) * 1) * Real.exp x =
          x + 1 - Real.exp x := by
        field_simp [ne_of_gt h_pos_exp]
        ring
      have h_lt0 : x + 1 - Real.exp x < 0 := sub_neg.mpr h_add
      by_contra h_ge
      push Not at h_ge
      have h_prod := mul_nonneg h_ge h_pos_exp.le
      linarith
    exact div_neg_of_neg_of_pos h_num_neg (sq_pos_of_pos hx_pos)

theorem boltzmann_baryon_asymmetry_pos
    {eps_conv τ_wash g_star : ℝ}
    (heps : 0 < eps_conv) (hτ : 0 < τ_wash) (hg : 0 < g_star) :
    0 < abInitioEtaB eps_conv (boltzmannFreezeFactor τ_wash) g_star :=
  abInitioEtaB_pos heps (boltzmannFreezeFactor_pos hτ) hg

/-- Fréquence de pic observée aujourd'hui pour les ondes gravitationnelles
produites à la température électrofaible `T_ew`. -/
noncomputable def lisaPeakFrequency (f_ref T_ew T_ref mode_ratio : ℝ) : ℝ :=
  f_ref * (T_ew / T_ref) * mode_ratio

theorem lisaPeakFrequency_pos
    {f_ref T_ew T_ref mode_ratio : ℝ}
    (hf : 0 < f_ref) (hT : 0 < T_ew) (hTref : 0 < T_ref) (hm : 0 < mode_ratio) :
    0 < lisaPeakFrequency f_ref T_ew T_ref mode_ratio := by
  unfold lisaPeakFrequency
  positivity

theorem lisaPeakFrequency_scale_T
    (f_ref T_ew T_ref mode_ratio α : ℝ) :
    lisaPeakFrequency f_ref (α * T_ew) T_ref mode_ratio =
      α * lisaPeakFrequency f_ref T_ew T_ref mode_ratio := by
  unfold lisaPeakFrequency
  ring

/-- Enveloppe spectrale cassée en loi de puissance :
`Ω_GW(f) = Ω_peak * (f / f_peak)³ / (1 + (f / f_peak)⁴)`. -/
noncomputable def gwSpectralEnvelope (Ω_peak f f_peak : ℝ) : ℝ :=
  Ω_peak * (f / f_peak) ^ 3 / (1 + (f / f_peak) ^ 4)

theorem gwSpectralEnvelope_pos
    {Ω_peak f f_peak : ℝ}
    (hΩ : 0 < Ω_peak) (hf : 0 < f) (hfp : 0 < f_peak) :
    0 < gwSpectralEnvelope Ω_peak f f_peak := by
  unfold gwSpectralEnvelope
  have h4 : 0 ≤ (f / f_peak) ^ 4 := by positivity
  have hden : 0 < 1 + (f / f_peak) ^ 4 := by linarith
  positivity

/-- Comportement asymptotique infrarouge causal en `f³` :
`gwSpectralEnvelope Ω_peak f f_peak ≤ Ω_peak * (f / f_peak)³`. -/
theorem gwSpectralEnvelope_causal_ir_bound
    {Ω_peak f f_peak : ℝ}
    (hΩ : 0 ≤ Ω_peak) (hf : 0 ≤ f) (hfp : 0 < f_peak) :
    gwSpectralEnvelope Ω_peak f f_peak ≤ Ω_peak * (f / f_peak) ^ 3 := by
  unfold gwSpectralEnvelope
  have h4 : 0 ≤ (f / f_peak) ^ 4 := by positivity
  have hden : 1 ≤ 1 + (f / f_peak) ^ 4 := by linarith
  have hnum : 0 ≤ Ω_peak * (f / f_peak) ^ 3 := by positivity
  exact div_le_self hnum hden

#print axioms boltzmannFreezeFactor_pos
#print axioms boltzmannFreezeFactor_lt_one
#print axioms boltzmannFreezeFactor_strictAnti
#print axioms boltzmann_baryon_asymmetry_pos
#print axioms lisaPeakFrequency_pos
#print axioms lisaPeakFrequency_scale_T
#print axioms gwSpectralEnvelope_pos
#print axioms gwSpectralEnvelope_causal_ir_bound

end EDP079

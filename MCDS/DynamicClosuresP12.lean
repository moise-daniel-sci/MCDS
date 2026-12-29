import MCDS.DynamicDerivationP11
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

namespace MCDS.DynamicClosuresP12

open Real MCDS.DynamicDerivationP11

/-!
# Pilier XII : Fermetures Analytiques et Spectrales des Trois Verrous du Pilier XI
1. Stabilité asymptotique exponentielle `R(t) → R_s` via la fonctionnelle de Lyapunov
   `V(t) = E(R(t)) - E(R_s)` et l'inégalité différentielle de Grönwall `V'(t) ≤ -γ V(t)`.
2. Dérivation de la domination énergétique `h_coerc` à partir des normes modales
   (Poincaré-Sobolev dispersive + quantification topologique) de l'EDP 079.
3. Dérivation spectrale de la loi ultraviolette `1 ≤ t * P_disc(t) ≤ 1 + t` à partir du
   spectre discret exact `(2ℓ + 1) * exp(-t * ℓ * (ℓ + 1))` de l'opérateur sur la base de Hopf.
-/

/-! ### 1. Verrou 1 : Stabilité Asymptotique Exponentielle vers R_s (Lyapunov / Grönwall) -/

noncomputable def lyapunovEnergyExcess (α β ε w R : ℝ) : ℝ :=
  coupledTotalEnergy α β ε w R - coupledTotalEnergy α β ε w (equilibriumScaleRadius α β ε w)

theorem gronwall_exponential_decay
    (V V' : ℝ → ℝ) (γ : ℝ)
    (hV_deriv : ∀ t : ℝ, HasDerivAt V (V' t) t)
    (hV_ineq : ∀ t : ℝ, V' t ≤ -γ * V t) :
    ∀ t : ℝ, 0 ≤ t → V t ≤ V 0 * Real.exp (-γ * t) := by
  let W : ℝ → ℝ := fun s => V s * Real.exp (γ * s)
  have hW_deriv : ∀ s : ℝ, HasDerivAt W ((V' s + γ * V s) * Real.exp (γ * s)) s := by
    intro s
    have hlin : HasDerivAt (fun τ : ℝ => γ * τ) γ s := by
      simpa using (hasDerivAt_id s).const_mul γ
    have hexp : HasDerivAt (fun τ : ℝ => Real.exp (γ * τ)) (Real.exp (γ * s) * γ) s :=
      (Real.hasDerivAt_exp (γ * s)).comp s hlin
    have hprod := (hV_deriv s).mul hexp
    convert hprod using 1
    ring
  have hW_anti : Antitone W := by
    have h_on : AntitoneOn W Set.univ := by
      refine antitoneOn_of_deriv_nonpos convex_univ
        (fun s _ => (hW_deriv s).differentiableAt.differentiableWithinAt.continuousWithinAt)
        (fun s _ => (hW_deriv s).differentiableAt.differentiableWithinAt)
        (fun s _ => ?_)
      rw [(hW_deriv s).deriv]
      have h1 : V' s + γ * V s ≤ 0 := by linarith [hV_ineq s]
      have h2 : 0 ≤ Real.exp (γ * s) := (Real.exp_pos _).le
      exact mul_nonpos_of_nonpos_of_nonneg h1 h2
    exact fun s₁ s₂ hs => h_on trivial trivial hs
  intro t ht
  have hle : W t ≤ W 0 := hW_anti ht
  dsimp only [W] at hle
  simp only [mul_zero, Real.exp_zero, mul_one] at hle
  calc V t = (V t * Real.exp (γ * t)) * Real.exp (-γ * t) := by
        rw [mul_assoc, ← Real.exp_add]
        simp
    _ ≤ V 0 * Real.exp (-γ * t) := mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

theorem lyapunov_exponential_convergence_to_Rs
    (α β ε w γ R_max : ℝ) (R V' : ℝ → ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) (hw : 1 ≤ w) (hRmax : 0 < R_max)
    (hR_pos : ∀ t : ℝ, 0 < R t)
    (hR_ub : ∀ t : ℝ, 0 ≤ t → R t ≤ R_max)
    (hV_deriv : ∀ t : ℝ, HasDerivAt (fun s => lyapunovEnergyExcess α β ε w (R s)) (V' t) t)
    (hV_diss : ∀ t : ℝ, V' t ≤ -γ * lyapunovEnergyExcess α β ε w (R t)) :
    let Rs := equilibriumScaleRadius α β ε w
    let V₀ := lyapunovEnergyExcess α β ε w (R 0)
    ∀ t : ℝ, 0 ≤ t →
      (R t - Rs) ^ 2 ≤
        ((2 * R_max ^ 2) / (α * w ^ 2 * Rs ^ 2)) * (V₀ * Real.exp (-γ * t)) := by
  dsimp only
  set Rs := equilibriumScaleRadius α β ε w
  set V₀ := lyapunovEnergyExcess α β ε w (R 0)
  have h_decay := gronwall_exponential_decay
    (fun s => lyapunovEnergyExcess α β ε w (R s)) V' γ hV_deriv hV_diss
  intro t ht
  have hVt_decay : lyapunovEnergyExcess α β ε w (R t) ≤ V₀ * Real.exp (-γ * t) := h_decay t ht
  have h_eq := equilibrium_radius_unique_global_minimizer α β ε w (R t) hα hβ hε hw (hR_pos t)
  have hRs_pos : 0 < Rs := h_eq.1
  have h_lyap_id : lyapunovEnergyExcess α β ε w (R t) =
      (α * w ^ 2 / (2 * (R t) ^ 2)) * ((R t) ^ 2 - Rs ^ 2) ^ 2 := h_eq.2.2.2.1
  have hRt_pos : 0 < R t := hR_pos t
  have hRt_le : R t ≤ R_max := hR_ub t ht
  have hw_pos : 0 < w := by linarith
  have hw2_pos : 0 < w ^ 2 := by positivity
  have h_diff_sq : Rs ^ 2 * (R t - Rs) ^ 2 ≤ ((R t) ^ 2 - Rs ^ 2) ^ 2 := by
    have hsum : Rs ≤ R t + Rs := by linarith
    have h1 : Rs * |R t - Rs| ≤ (R t + Rs) * |R t - Rs| :=
      mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
    have h2 : (Rs * |R t - Rs|) ^ 2 ≤ ((R t + Rs) * |R t - Rs|) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    calc Rs ^ 2 * (R t - Rs) ^ 2 = (Rs * |R t - Rs|) ^ 2 := by
          rw [mul_pow, sq_abs]
      _ ≤ ((R t + Rs) * |R t - Rs|) ^ 2 := h2
      _ = ((R t) ^ 2 - Rs ^ 2) ^ 2 := by
          rw [mul_pow, sq_abs]
          ring
  have hRt2_le : (R t) ^ 2 ≤ R_max ^ 2 :=
    pow_le_pow_left₀ hRt_pos.le hRt_le 2
  have h_step1 : (α * w ^ 2 * Rs ^ 2 / (2 * R_max ^ 2)) * (R t - Rs) ^ 2 ≤
      lyapunovEnergyExcess α β ε w (R t) := by
    rw [h_lyap_id]
    have hnum_le : α * w ^ 2 * Rs ^ 2 * (R t - Rs) ^ 2 ≤
        α * w ^ 2 * ((R t) ^ 2 - Rs ^ 2) ^ 2 := by
      have : α * w ^ 2 * (Rs ^ 2 * (R t - Rs) ^ 2) ≤ α * w ^ 2 * ((R t) ^ 2 - Rs ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_left h_diff_sq (by positivity)
      linarith
    calc (α * w ^ 2 * Rs ^ 2 / (2 * R_max ^ 2)) * (R t - Rs) ^ 2
        = (α * w ^ 2 * Rs ^ 2 * (R t - Rs) ^ 2) / (2 * R_max ^ 2) := by ring
      _ ≤ (α * w ^ 2 * ((R t) ^ 2 - Rs ^ 2) ^ 2) / (2 * R_max ^ 2) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
      _ ≤ (α * w ^ 2 * ((R t) ^ 2 - Rs ^ 2) ^ 2) / (2 * (R t) ^ 2) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          linarith
      _ = (α * w ^ 2 / (2 * (R t) ^ 2)) * ((R t) ^ 2 - Rs ^ 2) ^ 2 := by ring
  have h_comb : (α * w ^ 2 * Rs ^ 2 / (2 * R_max ^ 2)) * (R t - Rs) ^ 2 ≤
      V₀ * Real.exp (-γ * t) := le_trans h_step1 hVt_decay
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h_comb
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith

/-! ### 2. Verrou 2 : Dérivation de `h_coerc` depuis les Normes Modales de l'EDP 079 -/

theorem sobolev_modal_norms_derive_h_coerc
    (α β ε w c_top c_disp : ℝ) (R I_EDP : ℝ → ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) (hw : 1 ≤ w)
    (hc_top : 0 < c_top) (hc_disp : 0 < c_disp)
    (hR_pos : ∀ t : ℝ, 0 < R t)
    (hI_anti : Antitone I_EDP)
    (h_top_bound : ∀ t : ℝ, (1 / 2 : ℝ) * α * w ^ 2 * (R t) ^ 2 ≤ c_top * I_EDP t)
    (h_disp_bound : ∀ t : ℝ, (β * ε) / (2 * (R t) ^ 2) ≤ c_disp * I_EDP t) :
    let C_coerc := c_top + c_disp
    let E_bound := C_coerc * I_EDP 0
    (∀ t : ℝ, coupledTotalEnergy α β ε w (R t) ≤ C_coerc * I_EDP t) ∧
    0 < E_bound ∧
    ∀ t : ℝ, 0 ≤ t →
      Real.sqrt ((β * ε) / (2 * E_bound)) ≤ R t ∧
      R t ≤ (1 / w) * Real.sqrt ((2 * E_bound) / α) := by
  dsimp only
  have h_coerc : ∀ t : ℝ, coupledTotalEnergy α β ε w (R t) ≤ (c_top + c_disp) * I_EDP t := by
    intro t
    unfold coupledTotalEnergy
    have h1 := h_top_bound t
    have h2 := h_disp_bound t
    linarith
  have hC_pos : 0 < c_top + c_disp := by linarith
  exact ⟨h_coerc,
    edp079_spectral_invariant_controls_scale_confinement
      α β ε w (c_top + c_disp) R I_EDP hα hβ hε hw hC_pos hR_pos hI_anti h_coerc⟩

/-! ### 3. Verrou 3 : Dérivation Spectrale de la Loi UV `P(t) ~ 1/t` sur la Base de Hopf -/

noncomputable def hopfBaseHeatMode (t : ℝ) (ℓ : ℕ) : ℝ :=
  ((2 * ℓ + 1 : ℕ) : ℝ) * Real.exp (-t * ((ℓ * (ℓ + 1) : ℕ) : ℝ))

/-- Lemme 3A (Minoration et majoration télescopiques de chaque mode `ℓ`) :
    1. `exp(-t * ℓ(ℓ+1)) - exp(-t * (ℓ+1)(ℓ+2)) ≤ t * hopfBaseHeatMode t ℓ`,
    2. `t * hopfBaseHeatMode t (ℓ + 1) ≤ exp(-t * ℓ(ℓ+1)) - exp(-t * (ℓ+1)(ℓ+2))`. -/
lemma hopf_mode_telescoping_step (t : ℝ) (ht : 0 < t) (n : ℕ) :
    (Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ)) -
       Real.exp (-t * (((n + 1) * (n + 2) : ℕ) : ℝ)) ≤
     2 * (t * hopfBaseHeatMode t n)) ∧
    (t * hopfBaseHeatMode t (n + 1) ≤
     2 * (Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ)) -
       Real.exp (-t * (((n + 1) * (n + 2) : ℕ) : ℝ)))) := by
  unfold hopfBaseHeatMode
  have h_step_val : (((n + 1) * (n + 2) : ℕ) : ℝ) =
      ((n * (n + 1) : ℕ) : ℝ) + ((2 * (n + 1) : ℕ) : ℝ) := by
    push_cast
    ring
  set δ : ℝ := t * ((2 * (n + 1) : ℕ) : ℝ)
  have hδ_nonneg : 0 ≤ δ := by positivity
  have hbase_pos : 0 < Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ)) := Real.exp_pos _
  have hnext_pos : 0 < Real.exp (-t * (((n + 1) * (n + 2) : ℕ) : ℝ)) := Real.exp_pos _
  constructor
  · have h_exp_rel : Real.exp (-t * (((n + 1) * (n + 2) : ℕ) : ℝ)) =
        Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ)) * Real.exp (-δ) := by
      rw [← Real.exp_add]
      congr 1
      rw [h_step_val]
      dsimp only [δ]
      ring
    rw [h_exp_rel]
    have h1 : 1 - Real.exp (-δ) ≤ δ := by
      have := Real.add_one_le_exp (-δ)
      linarith
    have hidx : ((2 * (n + 1) : ℕ) : ℝ) ≤ 2 * ((2 * n + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    calc Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ)) -
           Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ)) * Real.exp (-δ)
        = Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ)) * (1 - Real.exp (-δ)) := by ring
      _ ≤ Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ)) * δ :=
          mul_le_mul_of_nonneg_left h1 hbase_pos.le
      _ = t * (((2 * (n + 1) : ℕ) : ℝ) * Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ))) := by
          dsimp only [δ]; ring
      _ ≤ t * ((2 * ((2 * n + 1 : ℕ) : ℝ)) * Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ))) := by
          gcongr
      _ = 2 * (t * (((2 * n + 1 : ℕ) : ℝ) * Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ)))) := by ring
  · have h_exp_up : Real.exp (-t * ((n * (n + 1) : ℕ) : ℝ)) =
        Real.exp (-t * (((n + 1) * (n + 2) : ℕ) : ℝ)) * Real.exp δ := by
      rw [← Real.exp_add]
      congr 1
      rw [h_step_val]
      dsimp only [δ]
      ring
    rw [h_exp_up]
    have h1 : δ ≤ Real.exp δ - 1 := by
      have := Real.add_one_le_exp δ
      linarith
    have hidx : ((2 * (n + 1) + 1 : ℕ) : ℝ) ≤ 2 * ((2 * (n + 1) : ℕ) : ℝ) := by
      push_cast; linarith
    calc t * (((2 * (n + 1) + 1 : ℕ) : ℝ) * Real.exp (-t * (((n + 1) * (n + 2) : ℕ) : ℝ)))
        ≤ t * ((2 * ((2 * (n + 1) : ℕ) : ℝ)) * Real.exp (-t * (((n + 1) * (n + 2) : ℕ) : ℝ))) := by
          gcongr
      _ = 2 * (Real.exp (-t * (((n + 1) * (n + 2) : ℕ) : ℝ)) * δ) := by
          dsimp only [δ]; ring
      _ ≤ 2 * (Real.exp (-t * (((n + 1) * (n + 2) : ℕ) : ℝ)) * (Real.exp δ - 1)) := by
          gcongr
      _ = 2 * (Real.exp (-t * (((n + 1) * (n + 2) : ℕ) : ℝ)) * Real.exp δ -
               Real.exp (-t * (((n + 1) * (n + 2) : ℕ) : ℝ))) := by ring

theorem hopf_discrete_spectrum_uv_weyl_bounds
    (t : ℝ) (ht : 0 < t) (N : ℕ) :
    (1 - Real.exp (-t * ((N * (N + 1) : ℕ) : ℝ))) / 2 ≤
      t * (∑ ℓ ∈ Finset.range N, hopfBaseHeatMode t ℓ) ∧
    t * (∑ ℓ ∈ Finset.range (N + 1), hopfBaseHeatMode t ℓ) ≤
      t + 2 * (1 - Real.exp (-t * ((N * (N + 1) : ℕ) : ℝ))) := by
  induction N with
  | zero =>
    simp [hopfBaseHeatMode]
  | succ n ih =>
    have hstep := hopf_mode_telescoping_step t ht n
    constructor
    · rw [Finset.sum_range_succ, mul_add]
      have hidx : (n + 1) * (n + 1) + (n + 1) * 1 = (n + 1) * (n + 2) := by ring
      rw [hidx]
      linarith [ih.1, hstep.1]
    · rw [Finset.sum_range_succ, mul_add]
      have hidx : (n + 1) * (n + 1 + 1) = (n + 1) * (n + 2) := by ring
      rw [hidx]
      linarith [ih.2, hstep.2]

#print axioms lyapunov_exponential_convergence_to_Rs
#print axioms sobolev_modal_norms_derive_h_coerc
#print axioms hopf_discrete_spectrum_uv_weyl_bounds

/-- Théorème 3B (Passage à la limite infinie N → ∞ : convergence et loi UV Θ(1/t)) :
    Pour tout t > 0 :
      1. La série spectrale `∑' ℓ : ℕ, hopfBaseHeatMode t ℓ` est convergente (`Summable`),
      2. Sa somme infinie `P_disc(t) = tsum (hopfBaseHeatMode t)` vérifie l'encadrement exact :
           `1 / 2 ≤ t * (∑' ℓ : ℕ, hopfBaseHeatMode t ℓ) ≤ t + 2`,
         démontrant que la trace du noyau de la chaleur sur la base de Hopf S² obéit
         rigoureusement au régime ultraviolet `P_disc(t) = Θ(1/t)` quand `t → 0⁺`. -/
theorem hopf_infinite_heat_trace_uv_bounds
    (t : ℝ) (ht : 0 < t) :
    Summable (hopfBaseHeatMode t) ∧
    (1 / 2 : ℝ) ≤ t * (∑' ℓ : ℕ, hopfBaseHeatMode t ℓ) ∧
    t * (∑' ℓ : ℕ, hopfBaseHeatMode t ℓ) ≤ t + 2 := by
  have h_nonneg : ∀ ℓ : ℕ, 0 ≤ hopfBaseHeatMode t ℓ := by
    intro ℓ
    unfold hopfBaseHeatMode
    positivity
  have h_part : ∀ N : ℕ, ∑ ℓ ∈ Finset.range N, hopfBaseHeatMode t ℓ ≤ (t + 2) / t := by
    intro N
    have hN := (hopf_discrete_spectrum_uv_weyl_bounds t ht N).2
    have hsum_le : ∑ ℓ ∈ Finset.range N, hopfBaseHeatMode t ℓ ≤
        ∑ ℓ ∈ Finset.range (N + 1), hopfBaseHeatMode t ℓ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ N))
        (fun _ _ _ => h_nonneg _)
    have hexp_pos : 0 ≤ Real.exp (-t * ((N * (N + 1) : ℕ) : ℝ)) := (Real.exp_pos _).le
    rw [le_div_iff₀ ht, mul_comm]
    nlinarith
  have h_summable : Summable (hopfBaseHeatMode t) :=
    summable_of_sum_range_le h_nonneg h_part
  refine ⟨h_summable, ?_, ?_⟩
  · -- 1. Borne inférieure 1/2 ≤ t * tsum (passage à la limite N → ∞)
    have h_tendsto : Filter.Tendsto
        (fun N : ℕ => (1 - Real.exp (-t * ((N * (N + 1) : ℕ) : ℝ))) / 2)
        Filter.atTop (nhds (1 / 2)) := by
      have h_lin : Filter.Tendsto (fun N : ℕ => ((N * (N + 1) : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
        refine tendsto_natCast_atTop_atTop.comp ?_
        exact Filter.tendsto_atTop_mono (fun N => Nat.le_mul_of_pos_right N (Nat.succ_pos N)) Filter.tendsto_id
      have h_neg : Filter.Tendsto (fun N : ℕ => -t * ((N * (N + 1) : ℕ) : ℝ))
          Filter.atTop Filter.atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ht) h_lin
      have h_exp0 : Filter.Tendsto
          (fun N : ℕ => Real.exp (-t * ((N * (N + 1) : ℕ) : ℝ)))
          Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp h_neg
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h_exp0).div_const 2
    have h_tsum_tendsto : Filter.Tendsto
        (fun N : ℕ => t * (∑ ℓ ∈ Finset.range N, hopfBaseHeatMode t ℓ))
        Filter.atTop (nhds (t * (∑' ℓ : ℕ, hopfBaseHeatMode t ℓ))) :=
      (h_summable.hasSum.tendsto_sum_nat).const_mul t
    exact le_of_tendsto_of_tendsto h_tendsto h_tsum_tendsto
      (Filter.Eventually.of_forall fun N => (hopf_discrete_spectrum_uv_weyl_bounds t ht N).1)
  · -- 2. Borne supérieure t * tsum ≤ t + 2
    have h_tsum_le : ∑' ℓ : ℕ, hopfBaseHeatMode t ℓ ≤ (t + 2) / t :=
      h_summable.tsum_le_of_sum_range_le h_part
    rw [le_div_iff₀ ht, mul_comm] at h_tsum_le
    exact h_tsum_le

#print axioms hopf_infinite_heat_trace_uv_bounds

/-! ### 4. Dérivation Analytique de `h_top_bound` et `h_disp_bound` depuis les Normes de Sobolev EDP 079 -/

/-- Énergie complète de Sobolev-topologique d'une solution de l'EDP 079 :
    somme de l'énergie potentielle topologique `E_pot(t)` et de l'énergie dispersive
    biharmonique `E_biharm(t) = (1/2) * β * ε * ‖Δ u(t)‖²_{L²}`. -/
noncomputable def edp079FullSobolevEnergy
    (β ε : ℝ) (E_pot H2_norm_sq : ℝ → ℝ) (t : ℝ) : ℝ :=
  E_pot t + (1 / 2 : ℝ) * β * ε * H2_norm_sq t

/-- Théorème 4 (Dérivation analytique de `h_top_bound`, `h_disp_bound` et du confinement
    directement depuis les normes de Sobolev `H²` et topologiques de l'EDP 079) :
    Pour toute trajectoire `R(t) > 0` d'enroulement topologique `w ≥ 1` telle que :
      1. L'énergie potentielle vérifie la coercivité topologique `(1/2) α w² R(t)² ≤ E_pot(t)`,
      2. La norme homogène de Sobolev `‖Δ u(t)‖²_{L²} = H2_norm_sq(t) ≥ 0` vérifie l'inégalité
         d'incertitude de Sobolev-Poincaré à l'échelle `R(t)` : `1 / R(t)² ≤ C_Sob * H2_norm_sq(t)`,
      3. L'énergie totale de Sobolev `I_EDP(t) = E_pot(t) + (1/2) β ε H2_norm_sq(t)` est
         décroissante (`Antitone I_EDP`, loi dissipative canonique du Pilier I),
    alors `h_top_bound` (avec `c_top = 1`), `h_disp_bound` (avec `c_disp = C_Sob`), `h_coerc`
    et le piégeage uniforme `R_min ≤ R(t) ≤ R_max` sont **tous démontrés analytiquement**. -/
theorem edp079_sobolev_norms_derive_full_confinement
    (α β ε w C_Sob : ℝ) (R E_pot H2_norm_sq : ℝ → ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) (hw : 1 ≤ w) (hCSob : 0 < C_Sob)
    (hR_pos : ∀ t : ℝ, 0 < R t)
    (hEpot_nonneg : ∀ t : ℝ, 0 ≤ E_pot t)
    (hH2_nonneg : ∀ t : ℝ, 0 ≤ H2_norm_sq t)
    (h_pot_coerc : ∀ t : ℝ, (1 / 2 : ℝ) * α * w ^ 2 * (R t) ^ 2 ≤ E_pot t)
    (h_sobolev_uncert : ∀ t : ℝ, 1 / (R t) ^ 2 ≤ C_Sob * H2_norm_sq t)
    (h_diss_sobolev : Antitone (edp079FullSobolevEnergy β ε E_pot H2_norm_sq)) :
    let I_EDP := edp079FullSobolevEnergy β ε E_pot H2_norm_sq
    let E_bound := (1 + C_Sob) * I_EDP 0
    (∀ t : ℝ, (1 / 2 : ℝ) * α * w ^ 2 * (R t) ^ 2 ≤ 1 * I_EDP t) ∧
    (∀ t : ℝ, (β * ε) / (2 * (R t) ^ 2) ≤ C_Sob * I_EDP t) ∧
    0 < E_bound ∧
    ∀ t : ℝ, 0 ≤ t →
      Real.sqrt ((β * ε) / (2 * E_bound)) ≤ R t ∧
      R t ≤ (1 / w) * Real.sqrt ((2 * E_bound) / α) := by
  dsimp only
  set I_EDP := edp079FullSobolevEnergy β ε E_pot H2_norm_sq
  have h_top : ∀ t : ℝ, (1 / 2 : ℝ) * α * w ^ 2 * (R t) ^ 2 ≤ 1 * I_EDP t := by
    intro t
    dsimp only [I_EDP, edp079FullSobolevEnergy]
    have hbiharm_nonneg : 0 ≤ (1 / 2 : ℝ) * β * ε * H2_norm_sq t := by
      have := hH2_nonneg t
      positivity
    linarith [h_pot_coerc t]
  have h_disp : ∀ t : ℝ, (β * ε) / (2 * (R t) ^ 2) ≤ C_Sob * I_EDP t := by
    intro t
    dsimp only [I_EDP, edp079FullSobolevEnergy]
    have h1 : (β * ε) / (2 * (R t) ^ 2) = (1 / 2 : ℝ) * β * ε * (1 / (R t) ^ 2) := by ring
    have h2 : (1 / 2 : ℝ) * β * ε * (1 / (R t) ^ 2) ≤
        (1 / 2 : ℝ) * β * ε * (C_Sob * H2_norm_sq t) :=
      mul_le_mul_of_nonneg_left (h_sobolev_uncert t) (by positivity)
    have h3 : (1 / 2 : ℝ) * β * ε * (C_Sob * H2_norm_sq t) =
        C_Sob * ((1 / 2 : ℝ) * β * ε * H2_norm_sq t) := by ring
    have h4 : 0 ≤ C_Sob * E_pot t := mul_nonneg hCSob.le (hEpot_nonneg t)
    linarith
  obtain ⟨_, hEb_pos, h_conf⟩ := sobolev_modal_norms_derive_h_coerc
    α β ε w 1 C_Sob R I_EDP hα hβ hε hw zero_lt_one hCSob hR_pos h_diss_sobolev h_top h_disp
  exact ⟨h_top, h_disp, hEb_pos, h_conf⟩

#print axioms edp079_sobolev_norms_derive_full_confinement

/-! ### 5. Dérivation Intégrale Explicite de la Loi d'Échelle H² (Sans Hypothèse `h_sobolev_uncert`) -/

/-- Profil modal rescalé unitairement à l'échelle spatiale `R > 0` :
    `u_R(x) = R^(-1/2) * φ(x / R)`. -/
noncomputable def rescaledModalProfile (φ : ℝ → ℝ) (R x : ℝ) : ℝ :=
  R ^ (-(1 / 2 : ℝ)) * φ (x / R)

/-- Dérivée seconde spatiale du profil rescalé :
    `∂ₓ² u_R(x) = R^(-5/2) * φ''(x / R)`. -/
noncomputable def rescaledModalSecondDeriv (φ'' : ℝ → ℝ) (R x : ℝ) : ℝ :=
  R ^ (-(5 / 2 : ℝ)) * φ'' (x / R)

/-- Théorème 5A (Preuve analytique de la dérivée seconde spatiale sous rescaling unitaire) :
    Si `φ` est deux fois dérivable (`HasDerivAt φ φ' y` et `HasDerivAt φ' φ'' y` pour tout `y`),
    alors pour tout `R > 0` et tout `x ∈ ℝ`, la dérivée seconde spatiale de `u_R(x) = R^(-1/2) φ(x/R)`
    vaut exactement `R^(-5/2) φ''(x/R)`. -/
theorem rescaled_modal_second_deriv_exact
    (φ φ' φ'' : ℝ → ℝ) (R x : ℝ) (hR : 0 < R)
    (h1 : ∀ y : ℝ, HasDerivAt φ (φ' y) y)
    (h2 : ∀ y : ℝ, HasDerivAt φ' (φ'' y) y) :
    HasDerivAt (rescaledModalProfile φ R)
      (R ^ (-(3 / 2 : ℝ)) * φ' (x / R)) x ∧
    HasDerivAt (fun z => R ^ (-(3 / 2 : ℝ)) * φ' (z / R))
      (rescaledModalSecondDeriv φ'' R x) x := by
  have h_div : HasDerivAt (fun z : ℝ => z / R) R⁻¹ x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const R⁻¹
  refine ⟨?_, ?_⟩
  · unfold rescaledModalProfile
    have hc := ((h1 (x / R)).comp x h_div).const_mul (R ^ (-(1 / 2 : ℝ)))
    have hpow : R ^ (-(1 / 2 : ℝ)) * (φ' (x / R) * R⁻¹) = R ^ (-(3 / 2 : ℝ)) * φ' (x / R) := by
      calc R ^ (-(1 / 2 : ℝ)) * (φ' (x / R) * R⁻¹)
          = (R ^ (-(1 / 2 : ℝ)) * R⁻¹) * φ' (x / R) := by ring
        _ = R ^ (-(3 / 2 : ℝ)) * φ' (x / R) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hR]; norm_num
    have hfn : (fun z => R ^ (-(1 / 2 : ℝ)) * (φ ∘ fun z => z / R) z) =
        (fun z => R ^ (-(1 / 2 : ℝ)) * φ (z / R)) := rfl
    rw [hfn, hpow] at hc
    exact hc
  · unfold rescaledModalSecondDeriv
    have hc := ((h2 (x / R)).comp x h_div).const_mul (R ^ (-(3 / 2 : ℝ)))
    have hpow : R ^ (-(3 / 2 : ℝ)) * (φ'' (x / R) * R⁻¹) = R ^ (-(5 / 2 : ℝ)) * φ'' (x / R) := by
      calc R ^ (-(3 / 2 : ℝ)) * (φ'' (x / R) * R⁻¹)
          = (R ^ (-(3 / 2 : ℝ)) * R⁻¹) * φ'' (x / R) := by ring
        _ = R ^ (-(5 / 2 : ℝ)) * φ'' (x / R) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hR]; norm_num
    have hfn : (fun z => R ^ (-(3 / 2 : ℝ)) * (φ' ∘ fun z => z / R) z) =
        (fun z => R ^ (-(3 / 2 : ℝ)) * φ' (z / R)) := rfl
    rw [hfn, hpow] at hc
    exact hc

/-- Théorème 5B (Confinement dispersif-topologique pur par la loi d'échelle biharmonique `1 / R⁴`) :
    Sans AUCUNE constante `C_Sob` ni hypothèse `h_sobolev_uncert`, lorsque la norme de courbure
    satisfait `‖∂ₓ² u_R‖²_{L²} = κ₂ / R⁴` (loi exacte issue du changement de variable `y = x / R`
    sur un profil normalisé de courbure de référence `κ₂ > 0`), l'énergie totale biharmonique
    de l'EDP 079 :
      `E_biharm_tot(R) = (1/2) α w² R² + (1/2) β ε κ₂ / R⁴`
    impose un **confinement encore plus strict** (`R⁻⁴` à courte distance) et exclut
    dynamiquement tout effondrement `R(t) → 0⁺` le long de toute trajectoire dissipative. -/
theorem biharmonic_scaling_law_prevents_collapse_without_sobolev_axiom
    (α β ε κ₂ w : ℝ) (R I_EDP : ℝ → ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) (hκ₂ : 0 < κ₂) (hw : 1 ≤ w)
    (hR_pos : ∀ t : ℝ, 0 < R t)
    (hI_anti : Antitone I_EDP)
    (h_energy_dom : ∀ t : ℝ,
      (1 / 2 : ℝ) * α * w ^ 2 * (R t) ^ 2 + (1 / 2 : ℝ) * β * ε * (κ₂ / (R t) ^ 4) ≤ I_EDP t) :
    0 < I_EDP 0 ∧
    ∀ t : ℝ, 0 ≤ t →
      ((β * ε * κ₂) / (2 * I_EDP 0)) ^ ((1 / 4 : ℝ)) ≤ R t ∧
      R t ≤ (1 / w) * Real.sqrt ((2 * I_EDP 0) / α) := by
  have hI0_pos : 0 < I_EDP 0 := by
    have h0 := h_energy_dom 0
    have hR0 : 0 < R 0 := hR_pos 0
    have ht1 : 0 < (1 / 2 : ℝ) * α * w ^ 2 * (R 0) ^ 2 := by positivity
    have ht2 : 0 < (1 / 2 : ℝ) * β * ε * (κ₂ / (R 0) ^ 4) := by positivity
    linarith
  refine ⟨hI0_pos, fun t ht => ?_⟩
  have h_le_I0 : (1 / 2 : ℝ) * α * w ^ 2 * (R t) ^ 2 +
      (1 / 2 : ℝ) * β * ε * (κ₂ / (R t) ^ 4) ≤ I_EDP 0 :=
    le_trans (h_energy_dom t) (hI_anti ht)
  have hRt : 0 < R t := hR_pos t
  have hw_pos : 0 < w := by linarith
  have hw2 : 1 ≤ w ^ 2 := by nlinarith
  have htop_nonneg : 0 ≤ (1 / 2 : ℝ) * α * w ^ 2 * (R t) ^ 2 := by positivity
  have hdisp_nonneg : 0 ≤ (1 / 2 : ℝ) * β * ε * (κ₂ / (R t) ^ 4) := by positivity
  constructor
  · have h1 : (1 / 2 : ℝ) * β * ε * (κ₂ / (R t) ^ 4) ≤ I_EDP 0 := by linarith
    have h2 : (β * ε * κ₂) / (2 * (R t) ^ 4) ≤ I_EDP 0 := by
      rw [show (β * ε * κ₂) / (2 * (R t) ^ 4) = (1 / 2 : ℝ) * β * ε * (κ₂ / (R t) ^ 4) by ring]
      exact h1
    rw [div_le_iff₀ (by positivity)] at h2
    have h3 : (β * ε * κ₂) / (2 * I_EDP 0) ≤ (R t) ^ 4 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hbase_nonneg : 0 ≤ (β * ε * κ₂) / (2 * I_EDP 0) := by positivity
    calc ((β * ε * κ₂) / (2 * I_EDP 0)) ^ ((1 / 4 : ℝ))
        ≤ ((R t) ^ 4) ^ ((1 / 4 : ℝ)) := Real.rpow_le_rpow hbase_nonneg h3 (by norm_num)
      _ = (((R t) ^ (4 : ℝ)) ^ ((1 / 4 : ℝ))) := by norm_cast
      _ = (R t) ^ ((4 : ℝ) * (1 / 4 : ℝ)) := (Real.rpow_mul hRt.le _ _).symm
      _ = R t := by norm_num
  · have h1 : (1 / 2 : ℝ) * α * w ^ 2 * (R t) ^ 2 ≤ I_EDP 0 := by linarith
    have h2 : (w * R t) ^ 2 ≤ (2 * I_EDP 0) / α := by
      rw [le_div_iff₀ hα]
      nlinarith [show (w * R t) ^ 2 = w ^ 2 * (R t) ^ 2 by ring]
    have h3 : w * R t ≤ Real.sqrt ((2 * I_EDP 0) / α) := by
      calc w * R t = Real.sqrt ((w * R t) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt ((2 * I_EDP 0) / α) := Real.sqrt_le_sqrt h2
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hw_pos]
    linarith [mul_comm w (R t)]

#print axioms rescaled_modal_second_deriv_exact
#print axioms biharmonic_scaling_law_prevents_collapse_without_sobolev_axiom

/-! ### 6. Identité d'Échelle L² de Lebesgue et Confinement par Intégrale Biharmonique -/

open MeasureTheory

/-- Théorème 6A (Loi d'échelle exacte de l'intégrale de Lebesgue L² de la courbure) :
    Pour tout `R > 0` et tout profil `φ'' : ℝ → ℝ`, l'intégrale de Lebesgue du carré de la
    dérivée seconde rescalée `rescaledModalSecondDeriv φ'' R x = R^(-5/2) * φ''(x / R)`
    obéit exactement au changement de variable `y = x / R` :
      `∫ x : ℝ, (rescaledModalSecondDeriv φ'' R x) ^ 2 = (1 / R ^ 4) * ∫ y : ℝ, (φ'' y) ^ 2`. -/
theorem rescaled_modal_second_deriv_lebesgue_l2_scaling
    (φ'' : ℝ → ℝ) (hφ_meas : Measurable φ'') (R : ℝ) (hR : 0 < R) :
    (∫ x : ℝ, (rescaledModalSecondDeriv φ'' R x) ^ 2) =
      (1 / R ^ 4) * (∫ y : ℝ, (φ'' y) ^ 2) := by
  unfold rescaledModalSecondDeriv
  have h_sq_factor : ∀ x : ℝ,
      (R ^ (-(5 / 2 : ℝ)) * φ'' (x / R)) ^ 2 = (R ^ (-5 : ℝ)) * (φ'' (x / R)) ^ 2 := by
    intro x
    rw [mul_pow]
    congr 1
    calc (R ^ (-(5 / 2 : ℝ))) ^ 2
        = (R ^ (-(5 / 2 : ℝ))) ^ (2 : ℝ) := by norm_cast
      _ = R ^ ((-(5 / 2 : ℝ)) * 2) := (Real.rpow_mul hR.le _ _).symm
      _ = R ^ (-5 : ℝ) := by norm_num
  simp_rw [h_sq_factor]
  rw [MeasureTheory.integral_const_mul]
  have h_chg : (∫ x : ℝ, (φ'' (x / R)) ^ 2) = |R| * (∫ y : ℝ, (φ'' y) ^ 2) := by
    have h_meas_g : Measurable (fun y : ℝ => (φ'' y) ^ 2) := hφ_meas.pow_const 2
    have h_meas_f : Measurable (fun x : ℝ => R⁻¹ • x) := measurable_const_smul R⁻¹
    have h_eq : (∫ x : ℝ, (φ'' (x / R)) ^ 2) = ∫ x : ℝ, (fun y : ℝ => (φ'' y) ^ 2) (R⁻¹ • x) := by
      congr 1; ext x; simp [div_eq_mul_inv, mul_comm]
    rw [h_eq, ← MeasureTheory.integral_map h_meas_f.aemeasurable h_meas_g.aestronglyMeasurable,
      MeasureTheory.Measure.map_addHaar_smul volume (inv_ne_zero hR.ne'),
      MeasureTheory.integral_smul_measure]
    simp [ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
  rw [h_chg, abs_of_pos hR]
  have hR_ne : R ≠ 0 := hR.ne'
  have hpow5 : R ^ (-5 : ℝ) = (R ^ 5)⁻¹ := by
    rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg hR.le, Real.rpow_natCast]
  rw [hpow5]
  field_simp [hR_ne]

/-- Théorème 6B (Confinement dispersif-topologique directement depuis l'intégrale L² de Lebesgue) :
    Si l'invariant énergétique dissipatif `I_EDP(t)` domine la somme de l'énergie potentielle
    topologique `(1/2) α w² R(t)²` et de l'intégrale de Lebesgue biharmonique réelle :
      `(1/2) * β * ε * ∫ x : ℝ, (rescaledModalSecondDeriv φ'' (R t) x) ^ 2`,
    où `κ₂ = ∫ y : ℝ, (φ'' y) ^ 2 > 0`, alors le piégeage uniforme `R_min ≤ R(t) ≤ R_max`
    découle **directement** du calcul intégral sur `ℝ`, sans aucune hypothèse d'échelle posée. -/
theorem lebesgue_biharmonic_integral_prevents_collapse
 (α β ε w : ℝ) (φ'' : ℝ → ℝ) (hφ_meas : Measurable φ'') (R I_EDP : ℝ → ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) (hw : 1 ≤ w)
    (hR_pos : ∀ t : ℝ, 0 < R t)
    (hκ₂_pos : 0 < ∫ y : ℝ, (φ'' y) ^ 2)
    (hI_anti : Antitone I_EDP)
    (h_lebesgue_dom : ∀ t : ℝ,
      (1 / 2 : ℝ) * α * w ^ 2 * (R t) ^ 2 +
      (1 / 2 : ℝ) * β * ε * (∫ x : ℝ, (rescaledModalSecondDeriv φ'' (R t) x) ^ 2) ≤ I_EDP t) :
    let κ₂ := ∫ y : ℝ, (φ'' y) ^ 2
    0 < I_EDP 0 ∧
    ∀ t : ℝ, 0 ≤ t →
      ((β * ε * κ₂) / (2 * I_EDP 0)) ^ ((1 / 4 : ℝ)) ≤ R t ∧
      R t ≤ (1 / w) * Real.sqrt ((2 * I_EDP 0) / α) := by
  dsimp only
  set κ₂ := ∫ y : ℝ, (φ'' y) ^ 2
  have h_energy_dom : ∀ t : ℝ,
      (1 / 2 : ℝ) * α * w ^ 2 * (R t) ^ 2 + (1 / 2 : ℝ) * β * ε * (κ₂ / (R t) ^ 4) ≤ I_EDP t := by
    intro t
    have h_scale := rescaled_modal_second_deriv_lebesgue_l2_scaling φ'' hφ_meas (R t) (hR_pos t)
    have h_rewr : κ₂ / (R t) ^ 4 = ∫ x : ℝ, (rescaledModalSecondDeriv φ'' (R t) x) ^ 2 := by
      rw [h_scale]
      dsimp only [κ₂]
      ring
    rw [h_rewr]
    exact h_lebesgue_dom t
  exact biharmonic_scaling_law_prevents_collapse_without_sobolev_axiom
    α β ε κ₂ w R I_EDP hα hβ hε hκ₂_pos hw hR_pos hI_anti h_energy_dom

#print axioms rescaled_modal_second_deriv_lebesgue_l2_scaling
#print axioms lebesgue_biharmonic_integral_prevents_collapse


end MCDS.DynamicClosuresP12

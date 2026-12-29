import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import MCDS.EDP079HopfCenterManifoldPhaseVI
import MCDS.EDP079RoucheTransferChantierC

/-!
# ACTE II — CHANTIER D : Variété Centrale en Dimension Infinie dans H₀²(0, 1)

Ce module clôt l'Acte II en formalisant la réduction de variété centrale en dimension infinie :
1. **Décomposition directe biorthogonale `E = E_c ⊕ E_s`** via un projecteur spectral borné `P_c`
   (`SpectralProjectionSplit`, `spectral_direct_sum_decomposition`).
2. **Décroissance exponentielle du semi-groupe stable & attraction sur la variété centrale** :
   `‖S_s(t) w‖ ≤ C_s * exp(-α_s * t) * ‖w‖` (`α_s > 0`) et
   `w(t) = h(z(t)) + O(exp(-α_s * t))` sous borne quadratique `‖h(z)‖ ≤ C_h * ‖z‖²`
   (`center_manifold_exponential_attraction`).
3. **Théorème récapitulatif final de l'Acte II (`chantierD_infinite_dim_hopf_and_nodal_order`)** :
   relie la projection de Fredholm supercritique (`l₁ < 0`, `r_* = √(-σ / l₁)`),
   l'attraction exponentielle vers la variété centrale et le verrouillage nodal d'ordre
   quadratique `|u(x₀, t)| ≤ C_node * r_*²` au point nodal critique `x₀ ∈ (0,35 ; 0,36)`.
-/

namespace MCDS.EDP079InfiniteCenterManifoldChantierD

open Filter Topology
open MCDS.EDP079ContinuousPencil
open MCDS.EDP079HopfBifurcationLyapunov
open MCDS.EDP079EffectiveLyapunovAndNode
open MCDS.EDP079HopfCenterManifoldPhaseVI

-- ============================================================================
-- 1. DÉCOMPOSITION DIRECTE BIORTHOGONALE `E = E_c ⊕ E_s`
-- ============================================================================

/-- Scindage spectral continu sur un espace normé réel `E` via un projecteur
    linéaire borné `P_c : E →L[ℝ] E`. -/
structure SpectralProjectionSplit (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  P_c : E →L[ℝ] E
  idem : ∀ u : E, P_c (P_c u) = P_c u

namespace SpectralProjectionSplit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Projecteur complémentaire sur le sous-espace stable `E_s = ker(P_c)`. -/
def P_s (S : SpectralProjectionSplit E) (u : E) : E :=
  u - S.P_c u

/-- Sous-espace central `E_c = Im(P_c)`. -/
def inCenter (S : SpectralProjectionSplit E) (u : E) : Prop :=
  S.P_c u = u

/-- Sous-espace stable `E_s = ker(P_c)`. -/
def inStable (S : SpectralProjectionSplit E) (u : E) : Prop :=
  S.P_c u = 0

/-- **Théorème D.1 (Décomposition directe biorthogonale `E = E_c ⊕ E_s`)** :
    Tout état `u : E` se décompose de manière unique sous la forme `u = u_c + u_s`
    avec `u_c ∈ E_c` et `u_s ∈ E_s`, donnée par `u_c = P_c u` et `u_s = P_s u`.
    De plus `P_s` est idempotent et borné (`‖P_s u‖ ≤ (1 + ‖P_c‖) * ‖u‖`). -/
theorem spectral_direct_sum_decomposition (S : SpectralProjectionSplit E) (u : E) :
    (u = S.P_c u + S.P_s u) ∧
    S.inCenter (S.P_c u) ∧
    S.inStable (S.P_s u) ∧
    (∀ u_c u_s : E, S.inCenter u_c → S.inStable u_s → u = u_c + u_s →
      u_c = S.P_c u ∧ u_s = S.P_s u) ∧
    ‖S.P_s u‖ ≤ (1 + ‖S.P_c‖) * ‖u‖ := by
  have h_decomp : u = S.P_c u + S.P_s u := by
    unfold P_s
    abel
  have h_in_c : S.inCenter (S.P_c u) := S.idem u
  have h_in_s : S.inStable (S.P_s u) := by
    unfold inStable P_s
    rw [map_sub, S.idem, sub_self]
  have h_uniq : ∀ u_c u_s : E, S.inCenter u_c → S.inStable u_s → u = u_c + u_s →
      u_c = S.P_c u ∧ u_s = S.P_s u := by
    intro u_c u_s hc hs heq
    have hPc : S.P_c u = u_c := by
      rw [heq, map_add, hc, hs, add_zero]
    refine ⟨hPc.symm, ?_⟩
    unfold P_s
    rw [hPc, heq]
    abel
  have h_norm : ‖S.P_s u‖ ≤ (1 + ‖S.P_c‖) * ‖u‖ := by
    unfold P_s
    calc
      ‖u - S.P_c u‖ ≤ ‖u‖ + ‖S.P_c u‖ := norm_sub_le u (S.P_c u)
      _ ≤ ‖u‖ + ‖S.P_c‖ * ‖u‖ := add_le_add_right (S.P_c.le_opNorm u) ‖u‖
      _ = (1 + ‖S.P_c‖) * ‖u‖ := by ring
  exact ⟨h_decomp, h_in_c, h_in_s, h_uniq, h_norm⟩

end SpectralProjectionSplit

-- ============================================================================
-- 2. SEMI-GROUPE STABLE & ATTRACTION EXPONENTIELLE SUR LA VARIÉTÉ CENTRALE
-- ============================================================================

/-- Semi-groupe stable `S_s(t)` sur `E_s` vérifiant une décroissance exponentielle
    uniforme `‖S_s(t) w‖ ≤ C_s * exp(-α_s * t) * ‖w‖` avec `α_s > 0`. -/
structure StableSemigroupDecay (E_s : Type*) [NormedAddCommGroup E_s] where
  S_s : ℝ → E_s → E_s
  C_s : ℝ
  α_s : ℝ
  hCs_nonneg : 0 ≤ C_s
  hαs_pos : 0 < α_s
  decay : ∀ t : ℝ, 0 ≤ t → ∀ w : E_s, ‖S_s t w‖ ≤ C_s * Real.exp (-α_s * t) * ‖w‖

/-- Graphe local de variété centrale `h : E_c → E_s` vérifiant la tangence
    quadratique `‖h(z)‖ ≤ C_h * ‖z‖²`. -/
structure CenterManifoldGraph
    (E_c E_s : Type*) [NormedAddCommGroup E_c] [NormedAddCommGroup E_s] where
  h : E_c → E_s
  C_h : ℝ
  hCh_nonneg : 0 ≤ C_h
  quad_bound : ∀ z : E_c, ‖h z‖ ≤ C_h * ‖z‖ ^ 2

/-- **Théorème D.2 (Attraction exponentielle vers la variété centrale)** :
    Si l'écart à la variété centrale est gouverné par le semi-groupe stable
    `w(t) - h(z(t)) = S_s(t) (w(0) - h(z(0)))`, alors pour tout `t ≥ 0` :
    1. `‖w(t) - h(z(t))‖ ≤ C_s * exp(-α_s * t) * ‖w(0) - h(z(0))‖`,
    2. `‖w(t)‖ ≤ C_h * ‖z(t)‖² + C_s * exp(-α_s * t) * ‖w(0) - h(z(0))‖`,
    3. `‖w(t) - h(z(t))‖ → 0` lorsque `t → +∞`. -/
theorem center_manifold_exponential_attraction
    {E_c E_s : Type*} [NormedAddCommGroup E_c] [NormedAddCommGroup E_s]
    (sg : StableSemigroupDecay E_s) (cm : CenterManifoldGraph E_c E_s)
    (z : ℝ → E_c) (w : ℝ → E_s)
    (h_flow : ∀ t : ℝ, 0 ≤ t → w t - cm.h (z t) = sg.S_s t (w 0 - cm.h (z 0))) :
    (∀ t : ℝ, 0 ≤ t →
      ‖w t - cm.h (z t)‖ ≤ sg.C_s * Real.exp (-sg.α_s * t) * ‖w 0 - cm.h (z 0)‖) ∧
    (∀ t : ℝ, 0 ≤ t →
      ‖w t‖ ≤ cm.C_h * ‖z t‖ ^ 2 +
        sg.C_s * Real.exp (-sg.α_s * t) * ‖w 0 - cm.h (z 0)‖) ∧
    Tendsto (fun t => ‖w t - cm.h (z t)‖) atTop (nhds 0) := by
  have h_diff : ∀ t : ℝ, 0 ≤ t →
      ‖w t - cm.h (z t)‖ ≤ sg.C_s * Real.exp (-sg.α_s * t) * ‖w 0 - cm.h (z 0)‖ := by
    intro t ht
    rw [h_flow t ht]
    exact sg.decay t ht (w 0 - cm.h (z 0))
  have h_w_bound : ∀ t : ℝ, 0 ≤ t →
      ‖w t‖ ≤ cm.C_h * ‖z t‖ ^ 2 +
        sg.C_s * Real.exp (-sg.α_s * t) * ‖w 0 - cm.h (z 0)‖ := by
    intro t ht
    have h_tri : ‖w t‖ ≤ ‖cm.h (z t)‖ + ‖w t - cm.h (z t)‖ := by
      have h_eq : w t = cm.h (z t) + (w t - cm.h (z t)) := by abel
      calc
        ‖w t‖ = ‖cm.h (z t) + (w t - cm.h (z t))‖ := by rw [← h_eq]
        _ ≤ ‖cm.h (z t)‖ + ‖w t - cm.h (z t)‖ := norm_add_le _ _
    exact le_trans h_tri (add_le_add (cm.quad_bound (z t)) (h_diff t ht))
  have h_tendsto : Tendsto (fun t => ‖w t - cm.h (z t)‖) atTop (nhds 0) := by
    have h_exp_tendsto : Tendsto (fun t : ℝ => sg.C_s * Real.exp (-sg.α_s * t) * ‖w 0 - cm.h (z 0)‖)
        atTop (nhds 0) := by
      have h_neg : Tendsto (fun t : ℝ => -sg.α_s * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr sg.hαs_pos) tendsto_id
      have h_e : Tendsto (fun t : ℝ => Real.exp (-sg.α_s * t)) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp h_neg
      have h_mul := (h_e.const_mul sg.C_s).mul_const ‖w 0 - cm.h (z 0)‖
      simpa using h_mul
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_exp_tendsto ?_ ?_
    · exact Filter.Eventually.of_forall (fun t => norm_nonneg _)
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      exact h_diff t ht
  exact ⟨h_diff, h_w_bound, h_tendsto⟩

-- ============================================================================
-- 3. THÉORÈME RÉCAPITULATIF FINAL DE L'ACTE II
-- ============================================================================

/-- **Théorème récapitulatif final de l'Acte II (`chantierD_infinite_dim_hopf_and_nodal_order`)** :
    Relie pour la dynamique infini-dimensionnelle de l'EDP 079 :
    1. La bifurcation de Hopf supercritique de la Phase VI (`l₁ < 0`, rayon limite
       `r_* = √(-σ / l₁)` avec `radialAmplitudeField σ l₁ r_* = 0` et `f'(r_*) < 0`),
    2. L'unicité et l'invariance du point nodal critique `x₀ ∈ (0,35 ; 0,36)` pour
       la composante centrale `u_cm(x₀, t) = 0`,
    3. L'attraction exponentielle vers la variété centrale `h` dans `E = E_c ⊕ E_s`,
    4. Le **verrouillage nodal d'ordre quadratique** : pour toute trajectoire sur le
       cycle limite (`‖z(t)‖ = r_*`), si l'évaluation ponctuelle en `x₀` satisfait
       `|u(x₀, t)| ≤ |u_cm(x₀, t)| + C_ev * ‖w(t)‖` (`C_ev ≥ 0`), alors :
       - avec reste transitoire :
         `|u(x₀, t)| ≤ (C_ev * C_h) * r_*² + C_ev * C_s * exp(-α_s * t) * ‖w(0) - h(z(0))‖`,
       - et sur la variété centrale (`w(0) = h(z(0))`), exactement `|u(x₀, t)| ≤ C_node * r_*²`. -/
theorem chantierD_infinite_dim_hopf_and_nodal_order
    {E_c E_s : Type*} [NormedAddCommGroup E_c] [NormedAddCommGroup E_s]
    (sg : StableSemigroupDecay E_s) (cm : CenterManifoldGraph E_c E_s)
    {c_sat I4 M_norm σ γ C_ev : ℝ}
    (hcsat : 1 ≤ c_sat) (hI4 : 1 / 100 ≤ I4)
    (hM : 1 / 10 ≤ M_norm) (hM_hi : M_norm ≤ 10)
    (hσ : 0 < σ)
    (hy_lo : 352 / 100 ≤ γ) (hy_hi : γ ≤ 355 / 100)
    (hCev : 0 ≤ C_ev)
    (z_c : ℝ → ℂ) (z : ℝ → E_c) (w : ℝ → E_s) (u_eval : ℝ → ℝ → ℝ)
    (h_flow : ∀ t : ℝ, 0 ≤ t → w t - cm.h (z t) = sg.S_s t (w 0 - cm.h (z 0)))
    (h_eval_bound : ∀ x0 t : ℝ,
      |u_eval x0 t| ≤
        |centerManifoldPhysicalField z_c (fun s => (reducedNodalProfile γ s : ℂ)) x0 t| +
        C_ev * ‖w t‖) :
    let l1 := effectiveLyapunovCoeff1 c_sat I4 M_norm
    let C_node := C_ev * cm.C_h
    l1 < 0 ∧
    (∃ r_star : ℝ,
      0 < r_star ∧
      r_star = Real.sqrt (-σ / l1) ∧
      radialAmplitudeField σ l1 r_star = 0 ∧
      radialAmplitudeDeriv σ l1 r_star < 0 ∧
      (∃ x0 : ℝ,
        x0 ∈ Set.Ioo (35 / 100 : ℝ) (36 / 100) ∧
        reducedNodalProfile γ x0 = 0 ∧
        (∀ t : ℝ,
          centerManifoldPhysicalField z_c (fun s => (reducedNodalProfile γ s : ℂ)) x0 t = 0) ∧
        ((∀ t : ℝ, ‖z t‖ = r_star) →
          (∀ t : ℝ, 0 ≤ t →
            |u_eval x0 t| ≤ C_node * r_star ^ 2 +
              C_ev * sg.C_s * Real.exp (-sg.α_s * t) * ‖w 0 - cm.h (z 0)‖) ∧
          (w 0 = cm.h (z 0) → ∀ t : ℝ, 0 ≤ t →
            |u_eval x0 t| ≤ C_node * r_star ^ 2)))) := by
  obtain ⟨hl1, ⟨r_star, hr_pos, hr_eq, hr_stab⟩⟩ :=
    effective_center_manifold_hopf_limit_cycle hcsat hI4 hM hM_hi hσ
  have hr_sqrt : r_star = Real.sqrt (-σ / effectiveLyapunovCoeff1 c_sat I4 M_norm) := by
    have h_mul : r_star * (σ + effectiveLyapunovCoeff1 c_sat I4 M_norm * r_star ^ 2) = 0 := by
      simpa [radialAmplitudeField] using hr_eq
    have h_fac : σ + effectiveLyapunovCoeff1 c_sat I4 M_norm * r_star ^ 2 = 0 :=
      (mul_eq_zero.mp h_mul).resolve_left (ne_of_gt hr_pos)
    have hl1_ne : effectiveLyapunovCoeff1 c_sat I4 M_norm ≠ 0 := ne_of_lt hl1
    have hr_sq : r_star ^ 2 = -σ / effectiveLyapunovCoeff1 c_sat I4 M_norm := by
      field_simp [hl1_ne]
      linarith
    rw [← Real.sqrt_sq hr_pos.le, hr_sq]
  obtain ⟨x0, ⟨hx0_mem, hx0_zero, hx0_inv⟩, _⟩ :=
    continuous_hopf_unique_invariant_internal_node hy_lo hy_hi
  have h_attract := center_manifold_exponential_attraction sg cm z w h_flow
  refine ⟨hl1, r_star, hr_pos, hr_sqrt, hr_eq, hr_stab, x0, hx0_mem, hx0_zero,
    fun t => hx0_inv z_c t, ?_⟩
  intro hz_amp
  have h_full : ∀ t : ℝ, 0 ≤ t →
      |u_eval x0 t| ≤ (C_ev * cm.C_h) * r_star ^ 2 +
        C_ev * sg.C_s * Real.exp (-sg.α_s * t) * ‖w 0 - cm.h (z 0)‖ := by
    intro t ht
    have h_ev := h_eval_bound x0 t
    rw [hx0_inv z_c t, abs_zero, zero_add] at h_ev
    have hw_t := h_attract.2.1 t ht
    rw [hz_amp t] at hw_t
    have h_mul := mul_le_mul_of_nonneg_left hw_t hCev
    calc
      |u_eval x0 t| ≤ C_ev * ‖w t‖ := h_ev
      _ ≤ C_ev * (cm.C_h * r_star ^ 2 +
            sg.C_s * Real.exp (-sg.α_s * t) * ‖w 0 - cm.h (z 0)‖) := h_mul
      _ = (C_ev * cm.C_h) * r_star ^ 2 +
            C_ev * sg.C_s * Real.exp (-sg.α_s * t) * ‖w 0 - cm.h (z 0)‖ := by ring
  refine ⟨h_full, ?_⟩
  intro hw0 t ht
  have h_t := h_full t ht
  rw [hw0, sub_self, norm_zero, mul_zero, add_zero] at h_t
  exact h_t

#print axioms SpectralProjectionSplit.spectral_direct_sum_decomposition
#print axioms center_manifold_exponential_attraction
#print axioms chantierD_infinite_dim_hopf_and_nodal_order

end MCDS.EDP079InfiniteCenterManifoldChantierD

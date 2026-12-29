import MCDS.KyunguBridge
import MCDS.CoupledModalGenerator

namespace MCDS.KyunguCoupledBridge

open MCDS.KyunguBridge
open MCDS.CoupledModalGenerator

/-- Terme général de la formule d'inversion de Laplace de Kyungu pour le noyau dispersif
    F(p) = (1/p) * exp(-α / p), où φ(x) = x * exp(-α x) vérifie φ^(n)(0) = n * (-α)^(n-1)
    pour tout n ≥ 1. -/
noncomputable def kyunguBesselDispersiveTerm (alpha t : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else kyunguWeight n * ((n : ℝ) * (-alpha) ^ (n - 1)) * t ^ (n - 1)

/-- [RÉSULTAT CERTIFIÉ] Réduction factorielle exacte de la suite de Kyungu pour le noyau
    dispersif J₀(2√(α t)) : pour tout m ≥ 0 (avec n = m + 1), le poids (m+1)/((m+1)!)²
    multiplié par (m+1) redonne exactement 1 / (m!)². -/
theorem kyunguBesselTerm_succ_eq (alpha t : ℝ) (m : ℕ) :
    kyunguBesselDispersiveTerm alpha t (m + 1) =
      ((-alpha * t) ^ m) / ((Nat.factorial m : ℝ) ^ 2) := by
  unfold kyunguBesselDispersiveTerm kyunguWeight
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  have hfact_succ : (Nat.factorial (m + 1) : ℝ) = (m + 1 : ℝ) * (Nat.factorial m : ℝ) := by
    exact_mod_cast Nat.factorial_succ m
  have hm_ne : (m + 1 : ℝ) ≠ 0 := by positivity
  have hfact_m_ne : (Nat.factorial m : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero m
  rw [hfact_succ]
  field_simp [hm_ne, hfact_m_ne]
  push_cast
  ring

/-- [RÉSULTAT CERTIFIÉ] Contrôle explicite de la queue d'énergie tronquée de `CoupledModalGenerator` :
    pour tout état modal infini `u : InfiniteModalState` vérifiant la décroissance exponentielle
    `(u k)^2 ≤ C * exp(-λ k)` (C ≥ 0, λ > 0), l'énergie résiduelle entre les rangs N et M (N ≤ M)
    est bornée par `C * (1 + 1 / λ) * exp(-λ N)`. -/
theorem coupled_modal_energy_tail_bound
    (u : InfiniteModalState) {C lam : ℝ} (hC : 0 ≤ C) (hlam : 0 < lam)
    (hdecay : ∀ k : ℕ, (u k) ^ 2 ≤ C * Real.exp (-lam * (k : ℝ)))
    {N M : ℕ} (hNM : N ≤ M) :
    (∑ k ∈ Finset.Ico N M, (u k) ^ 2) ≤
      C * (1 + 1 / lam) * Real.exp (-lam * (N : ℝ)) := by
  calc
    (∑ k ∈ Finset.Ico N M, (u k) ^ 2)
        ≤ ∑ k ∈ Finset.Ico N M, C * Real.exp (-lam * (k : ℝ)) :=
          Finset.sum_le_sum fun k _ => hdecay k
    _ = C * ∑ k ∈ Finset.Ico N M, Real.exp (-lam * (k : ℝ)) := by
          rw [← Finset.mul_sum]
    _ ≤ C * ((1 + 1 / lam) * Real.exp (-lam * (N : ℝ))) :=
          mul_le_mul_of_nonneg_left (galerkin_exp_tail_bound hlam hNM) hC
    _ = C * (1 + 1 / lam) * Real.exp (-lam * (N : ℝ)) := by ring

/-- [RÉSULTAT CERTIFIÉ] Passage continu ↔ discret pour la densité d'énergie modale exponentielle
    dans `CoupledModalGenerator` : l'écart entre la somme discrète des N premiers modes
    et l'intégrale spectrale continue `C * (1 - exp(-λ N)) / λ` est uniformément borné par `C`. -/
theorem coupled_modal_euler_maclaurin_energy_bound
    {C lam : ℝ} (hC : 0 ≤ C) (hlam : 0 < lam) (N : ℕ) :
    |(∑ k ∈ Finset.range N, C * Real.exp (-lam * (k : ℝ))) -
        C * (1 - Real.exp (-lam * (N : ℝ))) / lam| ≤
      C * (1 - Real.exp (-lam * (N : ℝ))) := by
  have h_alg :
      (∑ k ∈ Finset.range N, C * Real.exp (-lam * (k : ℝ))) -
        C * (1 - Real.exp (-lam * (N : ℝ))) / lam =
      C * ((∑ k ∈ Finset.range N, Real.exp (-lam * (k : ℝ))) -
        (1 - Real.exp (-lam * (N : ℝ))) / lam) := by
    rw [← Finset.mul_sum]
    ring
  rw [h_alg, abs_mul, abs_of_nonneg hC]
  exact mul_le_mul_of_nonneg_left (euler_maclaurin_exp_profile_bound hlam N) hC


/-- [RÉSULTAT CERTIFIÉ] Sommabilité de l'énergie modale infinie `infiniteTotalEnergy u`
    sous décroissance exponentielle `(u k)^2 ≤ C * exp(-λ k)` (C ≥ 0, λ > 0). -/
theorem coupled_modal_energy_summable
    (u : InfiniteModalState) {C lam : ℝ} (hC : 0 ≤ C) (hlam : 0 < lam)
    (hdecay : ∀ k : ℕ, (u k) ^ 2 ≤ C * Real.exp (-lam * (k : ℝ))) :
    Summable (fun k : ℕ => (u k) ^ 2) := by
  refine summable_of_sum_range_le (c := C * (1 + 1 / lam)) (fun k => sq_nonneg (u k)) fun n => ?_
  have h0 := coupled_modal_energy_tail_bound u hC hlam hdecay (Nat.zero_le n)
  simpa using h0

/-- [RÉSULTAT CERTIFIÉ] Contrôle exponentiel de la queue infinie (`tsum`) de l'énergie modale
    à partir du rang N : ∑' k, (u (N + k))^2 ≤ C * (1 + 1/λ) * exp(-λ N). -/
theorem coupled_modal_infinite_tail_tsum_bound
    (u : InfiniteModalState) {C lam : ℝ} (hC : 0 ≤ C) (hlam : 0 < lam)
    (hdecay : ∀ k : ℕ, (u k) ^ 2 ≤ C * Real.exp (-lam * (k : ℝ))) (N : ℕ) :
    (∑' k : ℕ, (u (N + k)) ^ 2) ≤ C * (1 + 1 / lam) * Real.exp (-lam * (N : ℝ)) := by
  have h_summ : Summable (fun k : ℕ => (u (N + k)) ^ 2) :=
    (coupled_modal_energy_summable u hC hlam hdecay).comp_injective (add_right_injective N)
  refine h_summ.tsum_le_of_sum_range_le fun m => ?_
  have h_shift : (∑ k ∈ Finset.range m, (u (N + k)) ^ 2) =
      ∑ j ∈ Finset.Ico N (N + m), (u j) ^ 2 := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp
  rw [h_shift]
  exact coupled_modal_energy_tail_bound u hC hlam hdecay (Nat.le_add_right N m)

/-- [RÉSULTAT CERTIFIÉ] Erreur exacte de troncature Galerkin de `infiniteTotalEnergy u` au rang N :
    0 ≤ infiniteTotalEnergy u - ∑_{k < N} (u k)^2 ≤ C * (1 + 1/λ) * exp(-λ N). -/
theorem infiniteTotalEnergy_galerkin_truncation_bound
    (u : InfiniteModalState) {C lam : ℝ} (hC : 0 ≤ C) (hlam : 0 < lam)
    (hdecay : ∀ k : ℕ, (u k) ^ 2 ≤ C * Real.exp (-lam * (k : ℝ))) (N : ℕ) :
    0 ≤ infiniteTotalEnergy u - (∑ k ∈ Finset.range N, (u k) ^ 2) ∧
    infiniteTotalEnergy u - (∑ k ∈ Finset.range N, (u k) ^ 2) ≤
      C * (1 + 1 / lam) * Real.exp (-lam * (N : ℝ)) := by
  have h_summ := coupled_modal_energy_summable u hC hlam hdecay
  have h_split :
      (∑ k ∈ Finset.range N, (u k) ^ 2) + (∑' k : ℕ, (u (N + k)) ^ 2) =
        infiniteTotalEnergy u := by
    unfold infiniteTotalEnergy
    simpa [Nat.add_comm] using h_summ.sum_add_tsum_nat_add N
  have h_diff :
      infiniteTotalEnergy u - (∑ k ∈ Finset.range N, (u k) ^ 2) =
        ∑' k : ℕ, (u (N + k)) ^ 2 := by
    linarith
  rw [h_diff]
  refine ⟨tsum_nonneg fun k => sq_nonneg (u (N + k)), ?_⟩
  exact coupled_modal_infinite_tail_tsum_bound u hC hlam hdecay N

end MCDS.KyunguCoupledBridge

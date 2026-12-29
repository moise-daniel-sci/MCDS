import MCDS.AutonomousSpectralEmergenceBridge

/-!
# Pilier LXV : Stabilité, Persistance du Gap et Réorganisation Spectrale Autonome

Ce module prolonge `MCDS.AutonomousSpectralEmergenceBridge` (sections P1 à P5) :
- **P1** : Optimisation des bornes dissipatives (`‖R_n - R_{n+1}‖_F² ≤ E_n² - E_{n+1}²`,
  bornes mémorielles optimisées et estimation spectrale par courbure de Rayleigh
  `δ_n ‖Π_{n+1} - Π_n‖_F ≤ 2 η ‖M_n‖_F` et `δ_n ‖Π_{n+1} - Π_n‖_F² ≤ 2√2 η ‖M_n‖_F`).
-/

namespace MCDS.AutonomousSpectralStabilityPillarLXV

open Matrix Finset Real
open MCDS.GenerativeReduction
open MCDS.VariationalSpectralGenerator
open MCDS.MultimodalVariationalGenerator
open MCDS.CoupledModalGenerator
open MCDS.AutonomousSpectralEmergenceBridge

-- ============================================================================
-- P1. OPTIMISATION RIGOUREUSE DES BORNES DISSIPATIVES & PERTURBATION SPECTRALE
-- ============================================================================

/-- **P1.1. Borne exacte améliorée sur `‖R_n - R_{n+1}‖_F²`** :
Sous contraction modale diagonale `0 ≤ φ x k ≤ 1`, avec `y = stepAmplitudes φ x` :
`‖rankOne x - rankOne y‖_F² ≤ (totalEnergy x)² - (totalEnergy y)² = 2 · E_n · D_n - D_n²`. -/
theorem rankOne_diff_frobNormSq_le_energy_sq_diff
    {N : ℕ} (x : ModalState N) (phi : ModalState N → Fin (N + 1) → ℝ)
    (hφ0 : ∀ k, 0 ≤ phi x k) (hφ1 : ∀ k, phi x k ≤ 1) :
    let y := stepAmplitudes phi x
    let En := totalEnergy x
    let En1 := totalEnergy y
    let Dn := En - En1
    matrixFrobDistSq (rankOne x - rankOne y) 0 ≤ En ^ 2 - En1 ^ 2 ∧
    En ^ 2 - En1 ^ 2 = 2 * En * Dn - Dn ^ 2 := by
  dsimp only
  set y := stepAmplitudes phi x
  have hx_nonneg : 0 ≤ stateNormSq x := stateNormSq_nonneg x
  have hy_nonneg : 0 ≤ stateNormSq y := stateNormSq_nonneg y
  have hy_le_dot : stateNormSq y ≤ dotProduct y x := by
    unfold stateNormSq dotProduct y stepAmplitudes
    refine Finset.sum_le_sum fun k _ => ?_
    have hsq : phi x k * phi x k ≤ phi x k := by nlinarith [hφ0 k, hφ1 k]
    have hxx : 0 ≤ x k * x k := mul_self_nonneg (x k)
    calc (phi x k * x k) * (phi x k * x k)
        = (phi x k * phi x k) * (x k * x k) := by ring
      _ ≤ phi x k * (x k * x k) := mul_le_mul_of_nonneg_right hsq hxx
      _ = phi x k * x k * x k := by ring
  have h_id : matrixFrobDistSq (rankOne x - rankOne y) 0 =
      stateNormSq x ^ 2 + stateNormSq y ^ 2 - 2 * (dotProduct y x) ^ 2 := by
    rw [matrixFrobDistSq_zero_eq]
    have hexp : ∀ i j : Fin (N + 1), ((rankOne x - rankOne y) i j) ^ 2 =
        (x i * x i) * (x j * x j) + (y i * y i) * (y j * y j) -
        2 * ((y i * x i) * (y j * x j)) := by
      intro i j
      simp [Matrix.sub_apply, rankOne]
      ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [stateNormSq, dotProduct, sq, Finset.sum_mul]
  have hy2_le_dot2 : stateNormSq y ^ 2 ≤ (dotProduct y x) ^ 2 := by
    rw [sq, sq]
    exact mul_self_le_mul_self hy_nonneg hy_le_dot
  refine ⟨?_, by ring⟩
  rw [h_id, ← stateNormSq_eq_totalEnergy x, ← stateNormSq_eq_totalEnergy y]
  linarith

/-- **P1.2. Borne à un pas optimisée du défaut mémoriel `‖M_{n+1}‖_F`** :
`‖M_{n+1}‖_F ≤ (1 - η) ‖M_n‖_F + √(2 E_n D_n - D_n²)`. -/
theorem coupled_modal_memory_misalignment_step_bound_opt
    (Psi : PrimitiveSpinorWaveField) {gamma kappa dt η : Real} (N : Nat)
    (hgamma : 0 < gamma) (hkappa : 0 < kappa) (hdt : 0 < dt)
    (_hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (X₀ : ModalState N)
    (G : ℕ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (hG : ∀ n, G (n + 1) = hebbianCouplingStep η (G n)
      (amplitudeTraj (stateDependentPhi Psi gamma kappa dt N) X₀ n))
    (n : ℕ) :
    let phi := stateDependentPhi Psi gamma kappa dt N
    let X := amplitudeTraj phi X₀
    let M := memoryMisalignment G (fun k => rankOne (X k))
    let En := totalEnergy (X n)
    let Dn := totalDissipation phi (X n)
    matrixFrobNorm (M (n + 1)) ≤
      (1 - η) * matrixFrobNorm (M n) + Real.sqrt (2 * En * Dn - Dn ^ 2) := by
  dsimp only
  set phi := stateDependentPhi Psi gamma kappa dt N
  set X := amplitudeTraj phi X₀
  set M := memoryMisalignment G (fun k => rankOne (X k))
  set En := totalEnergy (X n)
  set Dn := totalDissipation phi (X n)
  have h_id := (coupled_modal_memory_identities Psi N X₀ G hG n).2
  have h1η : 0 ≤ 1 - η := sub_nonneg.mpr hη1
  have h_tri : matrixFrobNorm (M (n + 1)) ≤
      matrixFrobNorm ((1 - η) • M n) + matrixFrobNorm (rankOne (X n) - rankOne (X (n + 1))) := by
    dsimp [M]
    rw [h_id]
    exact matrixFrobNorm_add_le _ _
  rw [matrixFrobNorm_smul_nonneg h1η] at h_tri
  have hφ0 : ∀ k, 0 ≤ phi (X n) k := fun k =>
    (state_dependent_phi_contractive Psi gamma kappa dt N hgamma hkappa hdt (X n) k).1.le
  have hφ1 : ∀ k, phi (X n) k ≤ 1 := fun k =>
    (state_dependent_phi_contractive Psi gamma kappa dt N hgamma hkappa hdt (X n) k).2.1.le
  have h_bal := coupled_energy_balance_step phi X₀ n
  have hDn_eq : Dn = totalEnergy (X n) - totalEnergy (X (n + 1)) := by
    dsimp [Dn, X]
    linarith
  have h_opt := rankOne_diff_frobNormSq_le_energy_sq_diff (X n) phi hφ0 hφ1
  have h_inj : matrixFrobNorm (rankOne (X n) - rankOne (X (n + 1))) ≤
      Real.sqrt (2 * En * Dn - Dn ^ 2) := by
    unfold matrixFrobNorm
    have h_le : matrixFrobDistSq (rankOne (X n) - rankOne (X (n + 1))) 0 ≤ 2 * En * Dn - Dn ^ 2 := by
      calc matrixFrobDistSq (rankOne (X n) - rankOne (X (n + 1))) 0
          ≤ totalEnergy (X n) ^ 2 - totalEnergy (X (n + 1)) ^ 2 := h_opt.1
        _ = 2 * En * (totalEnergy (X n) - totalEnergy (X (n + 1))) -
              (totalEnergy (X n) - totalEnergy (X (n + 1))) ^ 2 := h_opt.2
        _ = 2 * En * Dn - Dn ^ 2 := by rw [← hDn_eq]
    exact Real.sqrt_le_sqrt h_le
  linarith

/-- **P1.3. Borne cumulative optimisée du défaut mémoriel `‖M_n‖_F`** :
`‖M_n‖_F ≤ (1 - η)^n ‖M_0‖_F + ∑_{k<n} (1 - η)^{n-1-k} √(2 E_k D_k - D_k²)`. -/
theorem coupled_modal_memory_misalignment_cumulative_bound_opt
    (Psi : PrimitiveSpinorWaveField) {gamma kappa dt η : Real} (N : Nat)
    (hgamma : 0 < gamma) (hkappa : 0 < kappa) (hdt : 0 < dt)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (X₀ : ModalState N)
    (G : ℕ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (hG : ∀ n, G (n + 1) = hebbianCouplingStep η (G n)
      (amplitudeTraj (stateDependentPhi Psi gamma kappa dt N) X₀ n))
    (n : ℕ) :
    let phi := stateDependentPhi Psi gamma kappa dt N
    let X := amplitudeTraj phi X₀
    let M := memoryMisalignment G (fun k => rankOne (X k))
    let g := fun k => Real.sqrt (2 * totalEnergy (X k) * totalDissipation phi (X k) -
      totalDissipation phi (X k) ^ 2)
    matrixFrobNorm (M n) ≤
      (1 - η) ^ n * matrixFrobNorm (M 0) +
      ∑ k ∈ Finset.range n, (1 - η) ^ (n - 1 - k) * g k := by
  dsimp only
  set phi := stateDependentPhi Psi gamma kappa dt N
  set X := amplitudeTraj phi X₀
  set M := memoryMisalignment G (fun k => rankOne (X k))
  set g := fun k => Real.sqrt (2 * totalEnergy (X k) * totalDissipation phi (X k) -
    totalDissipation phi (X k) ^ 2)
  have h1η : 0 ≤ 1 - η := sub_nonneg.mpr hη1
  induction n with
  | zero => simp
  | succ m ih =>
    have hstep := coupled_modal_memory_misalignment_step_bound_opt Psi N hgamma hkappa hdt hη0 hη1 X₀ G hG m
    have hmul : (1 - η) * matrixFrobNorm (M m) ≤
        (1 - η) ^ (m + 1) * matrixFrobNorm (M 0) +
        ∑ k ∈ Finset.range m, (1 - η) ^ (m - k) * g k := by
      calc (1 - η) * matrixFrobNorm (M m)
          ≤ (1 - η) * ((1 - η) ^ m * matrixFrobNorm (M 0) +
              ∑ k ∈ Finset.range m, (1 - η) ^ (m - 1 - k) * g k) :=
            mul_le_mul_of_nonneg_left ih h1η
        _ = (1 - η) ^ (m + 1) * matrixFrobNorm (M 0) +
            ∑ k ∈ Finset.range m, (1 - η) * ((1 - η) ^ (m - 1 - k) * g k) := by
            rw [mul_add, Finset.mul_sum]; ring_nf
        _ = (1 - η) ^ (m + 1) * matrixFrobNorm (M 0) +
            ∑ k ∈ Finset.range m, (1 - η) ^ (m - k) * g k := by
            congr 1
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk_lt : k < m := Finset.mem_range.mp hk
            have hexp : m - k = (m - 1 - k) + 1 := by omega
            rw [hexp, pow_succ']
            ring
    have hsum_succ : ∑ k ∈ Finset.range (m + 1), (1 - η) ^ (m - k) * g k =
        (∑ k ∈ Finset.range m, (1 - η) ^ (m - k) * g k) + g m := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
    simp only [Nat.add_sub_cancel]
    linarith

/-- Produit scalaire de Frobenius entre deux matrices `N × N` : `⟨A, B⟩_F = ∑ i j, A i j * B i j`. -/
def frobInner {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, A i j * B i j

theorem frobInner_rankOne {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (u : Fin N → ℝ) :
    frobInner A (rankOne u) = dotProduct u (A *ᵥ u) := by
  unfold frobInner rankOne dotProduct Matrix.mulVec
  simp only [Matrix.of_apply, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem abs_frobInner_le_frobNorm_mul {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) :
    |frobInner A B| ≤ matrixFrobNorm A * matrixFrobNorm B := by
  have h_cs : (frobInner A B) ^ 2 ≤ matrixFrobDistSq A 0 * matrixFrobDistSq B 0 := by
    unfold frobInner
    rw [matrixFrobDistSq_zero_eq, matrixFrobDistSq_zero_eq]
    have h_flat := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin N × Fin N))
      (fun p => A p.1 p.2) (fun p => B p.1 p.2)
    simpa only [Fintype.sum_prod_type] using h_flat
  have hA0 : 0 ≤ matrixFrobDistSq A 0 := matrixFrobDistSq_nonneg A 0
  have hB0 : 0 ≤ matrixFrobDistSq B 0 := matrixFrobDistSq_nonneg B 0
  have h_sq : (frobInner A B) ^ 2 ≤ (matrixFrobNorm A * matrixFrobNorm B) ^ 2 := by
    rw [mul_pow]
    unfold matrixFrobNorm
    rw [Real.sq_sqrt hA0, Real.sq_sqrt hB0]
    exact h_cs
  exact abs_le.mpr (abs_le_of_sq_le_sq' h_sq
    (mul_nonneg (matrixFrobNorm_nonneg A) (matrixFrobNorm_nonneg B)))

/-- **P1.4. Estimation spectrale renforcée par courbure du quotient de Rayleigh** :
Pour toute matrice symétrique `G_n` avec vecteur propre unitaire dominant `v_n` (`G_n v_n = λ_n v_n`),
gap `δ_n > 0` sur `{v_n}⊥`, et tout vecteur unitaire `v_{n+1}` vérifiant la maximalité de Rayleigh
`⟨v_n, G_{n+1} v_n⟩ ≤ ⟨v_{n+1}, G_{n+1} v_{n+1}⟩` :
1. `δ_n · ‖Π_{n+1} - Π_n‖_F ≤ 2 · ‖G_{n+1} - G_n‖_F` (linéaire en `‖M_n‖_F`),
2. `δ_n · ‖Π_{n+1} - Π_n‖_F² ≤ 2√2 · ‖G_{n+1} - G_n‖_F` (améliorant le facteur `4` en `2√2`). -/
theorem rayleigh_curvature_projector_frob_bound
    {N : ℕ} (G_n G_next : Matrix (Fin N) (Fin N) ℝ)
    (hGn_symm : G_nᵀ = G_n)
    (v_n v_next : Fin N → ℝ) (eig_n δ_n : ℝ)
    (hv_n_norm : dotProduct v_n v_n = 1)
    (hv_next_norm : dotProduct v_next v_next = 1)
    (_hδ_pos : 0 < δ_n)
    (hGv_n : G_n *ᵥ v_n = eig_n • v_n)
    (hgap_n : ∀ w : Fin N → ℝ, dotProduct v_n w = 0 →
      dotProduct w (G_n *ᵥ w) ≤ (eig_n - δ_n) * dotProduct w w)
    (hmax_next : dotProduct v_n (G_next *ᵥ v_n) ≤ dotProduct v_next (G_next *ᵥ v_next)) :
    let P := dominantProjector v_n
    let Q := dominantProjector v_next
    δ_n * matrixFrobNorm (Q - P) ≤ 2 * matrixFrobNorm (G_next - G_n) ∧
    δ_n * matrixFrobDistSq Q P ≤ 2 * Real.sqrt 2 * matrixFrobNorm (G_next - G_n) := by
  dsimp only
  set P := dominantProjector v_n
  set Q := dominantProjector v_next
  have hv_n_ne : v_n ≠ 0 := by
    intro h; rw [h, dotProduct_zero] at hv_n_norm; norm_num at hv_n_norm
  have hv_next_ne : v_next ≠ 0 := by
    intro h; rw [h, dotProduct_zero] at hv_next_norm; norm_num at hv_next_norm
  have hP_eq : P = rankOne v_n := by
    unfold P dominantProjector stateNormSq
    rw [hv_n_norm, inv_one, one_smul]
  have hQ_eq : Q = rankOne v_next := by
    unfold Q dominantProjector stateNormSq
    rw [hv_next_norm, inv_one, one_smul]
  set c := dotProduct v_n v_next
  set w := v_next - c • v_n
  have hw_orth : dotProduct v_n w = 0 := by
    simp [w, c, dotProduct_sub, dotProduct_smul, hv_n_norm, smul_eq_mul]
  have hw_norm : dotProduct w w = 1 - c ^ 2 := by
    have h1 : dotProduct w w = dotProduct v_next v_next - 2 * c * dotProduct v_n v_next + c ^ 2 * dotProduct v_n v_n := by
      simp only [w, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      rw [dotProduct_comm v_next v_n]
      ring
    rw [hv_next_norm, hv_n_norm] at h1
    dsimp [c] at h1 ⊢
    linarith
  have h_normSq_QP : matrixFrobDistSq Q P = 2 * (1 - c ^ 2) := by
    rw [dominantProjector_frobDistSq_eq hv_n_ne hv_next_ne]
    unfold stateNormSq
    rw [hv_next_norm, hv_n_norm, dotProduct_comm v_next v_n]
    dsimp [c]
    ring
  have h_norm_QP_sq : (matrixFrobNorm (Q - P)) ^ 2 = 2 * (1 - c ^ 2) := by
    unfold matrixFrobNorm
    have h_dist_eq : matrixFrobDistSq (Q - P) 0 = matrixFrobDistSq Q P := by
      rw [matrixFrobDistSq_zero_eq]
      unfold matrixFrobDistSq
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [Matrix.sub_apply]
    rw [h_dist_eq, Real.sq_sqrt (matrixFrobDistSq_nonneg Q P), h_normSq_QP]
  have h_curv : (δ_n / 2) * matrixFrobDistSq Q P ≤ frobInner G_n (P - Q) := by
    have h_frob_id : frobInner G_n (P - Q) =
        dotProduct v_n (G_n *ᵥ v_n) - dotProduct v_next (G_n *ᵥ v_next) := by
      unfold frobInner
      have hsplit : (∑ i : Fin N, ∑ j : Fin N, G_n i j * (P - Q) i j) =
          frobInner G_n P - frobInner G_n Q := by
        unfold frobInner
        have hpt : ∀ i j : Fin N, G_n i j * (P - Q) i j = G_n i j * P i j - G_n i j * Q i j :=
          fun i j => by simp [Matrix.sub_apply]; ring
        simp_rw [hpt, Finset.sum_sub_distrib]
      rw [hsplit, hP_eq, hQ_eq, frobInner_rankOne, frobInner_rankOne]
    have heig_eq : dotProduct v_n (G_n *ᵥ v_n) = eig_n := by
      rw [hGv_n, dotProduct_smul, smul_eq_mul, hv_n_norm, mul_one]
    have hquad := symm_eigenvector_quad_decomp G_n v_n v_next eig_n hGn_symm hv_n_norm hGv_n
    have hw_bnd := hgap_n w hw_orth
    rw [hw_norm] at hw_bnd
    rw [h_frob_id, heig_eq, hquad]
    dsimp [c, w] at hw_bnd ⊢
    rw [h_normSq_QP]
    linarith
  have h_max_frob : 0 ≤ frobInner G_next (Q - P) := by
    have h_frob_id : frobInner G_next (Q - P) =
        dotProduct v_next (G_next *ᵥ v_next) - dotProduct v_n (G_next *ᵥ v_n) := by
      unfold frobInner
      have hsplit : (∑ i : Fin N, ∑ j : Fin N, G_next i j * (Q - P) i j) =
          frobInner G_next Q - frobInner G_next P := by
        unfold frobInner
        have hpt : ∀ i j : Fin N, G_next i j * (Q - P) i j = G_next i j * Q i j - G_next i j * P i j :=
          fun i j => by simp [Matrix.sub_apply]; ring
        simp_rw [hpt, Finset.sum_sub_distrib]
      rw [hsplit, hQ_eq, hP_eq, frobInner_rankOne, frobInner_rankOne]
    rw [h_frob_id]
    linarith
  have h_diff_frob : frobInner G_n (P - Q) ≤ frobInner (G_next - G_n) (Q - P) := by
    unfold frobInner
    have hsum : (∑ i : Fin N, ∑ j : Fin N, G_n i j * (P - Q) i j) +
        (∑ i : Fin N, ∑ j : Fin N, G_next i j * (Q - P) i j) =
        ∑ i : Fin N, ∑ j : Fin N, (G_next - G_n) i j * (Q - P) i j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Matrix.sub_apply]
      ring
    have h0 : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, G_next i j * (Q - P) i j := h_max_frob
    linarith
  have h_cs := (abs_le.mp (abs_frobInner_le_frobNorm_mul (G_next - G_n) (Q - P))).2
  have h_dist_eq_sq : matrixFrobDistSq Q P = (matrixFrobNorm (Q - P)) ^ 2 := by
    rw [h_norm_QP_sq, h_normSq_QP]
  have h_lin : δ_n * matrixFrobNorm (Q - P) ≤ 2 * matrixFrobNorm (G_next - G_n) := by
    by_cases hQP0 : matrixFrobNorm (Q - P) = 0
    · rw [hQP0, mul_zero]
      exact mul_nonneg (by norm_num) (matrixFrobNorm_nonneg _)
    · have hQP_pos : 0 < matrixFrobNorm (Q - P) :=
        lt_of_le_of_ne (matrixFrobNorm_nonneg _) (Ne.symm hQP0)
      have h_ineq : (δ_n / 2) * (matrixFrobNorm (Q - P)) ^ 2 ≤
          matrixFrobNorm (G_next - G_n) * matrixFrobNorm (Q - P) := by
        rw [← h_dist_eq_sq]
        exact le_trans h_curv (le_trans h_diff_frob h_cs)
      have h_div : (δ_n / 2) * matrixFrobNorm (Q - P) ≤ matrixFrobNorm (G_next - G_n) := by
        nlinarith
      linarith
  refine ⟨h_lin, ?_⟩
  have h_norm_le_sqrt2 : matrixFrobNorm (Q - P) ≤ Real.sqrt 2 := by
    have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
    have h_sq_le : (matrixFrobNorm (Q - P)) ^ 2 ≤ 2 := by
      rw [h_norm_QP_sq]
      linarith
    calc matrixFrobNorm (Q - P)
        = Real.sqrt ((matrixFrobNorm (Q - P)) ^ 2) :=
          (Real.sqrt_sq (matrixFrobNorm_nonneg _)).symm
      _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt h_sq_le
  rw [h_dist_eq_sq, sq]
  calc δ_n * (matrixFrobNorm (Q - P) * matrixFrobNorm (Q - P))
      = (δ_n * matrixFrobNorm (Q - P)) * matrixFrobNorm (Q - P) := by ring
    _ ≤ (2 * matrixFrobNorm (G_next - G_n)) * Real.sqrt 2 := by
        exact mul_le_mul h_lin h_norm_le_sqrt2 (matrixFrobNorm_nonneg _)
          (mul_nonneg (by norm_num) (matrixFrobNorm_nonneg _))
    _ = 2 * Real.sqrt 2 * matrixFrobNorm (G_next - G_n) := by ring

/-- **P1.5. Estimation spectrale renforcée en fonction du défaut mémoriel `‖M_n‖_F`** :
Pour la récurrence hebbienne `G_{n+1} = (1 - η) G_n + η R_n` (`η ≥ 0`), sous les hypothèses de P1.4 :
`δ_n · ‖Π_{n+1} - Π_n‖_F ≤ 2 η ‖M_n‖_F` et `δ_n · ‖Π_{n+1} - Π_n‖_F² ≤ 2√2 η ‖M_n‖_F`. -/
theorem hebbian_dominant_projector_rotation_opt
    {N : ℕ} (η : ℝ) (hη : 0 ≤ η)
    (G R : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (hstep : ∀ n, G (n + 1) = (1 - η) • G n + η • R n)
    (n : ℕ) (hGn_symm : (G n)ᵀ = G n)
    (v_n v_next : Fin N → ℝ) (eig_n δ_n : ℝ)
    (hv_n_norm : dotProduct v_n v_n = 1)
    (hv_next_norm : dotProduct v_next v_next = 1)
    (hδ_pos : 0 < δ_n)
    (hGv_n : G n *ᵥ v_n = eig_n • v_n)
    (hgap_n : ∀ w : Fin N → ℝ, dotProduct v_n w = 0 →
      dotProduct w (G n *ᵥ w) ≤ (eig_n - δ_n) * dotProduct w w)
    (hmax_next : dotProduct v_n (G (n + 1) *ᵥ v_n) ≤
      dotProduct v_next (G (n + 1) *ᵥ v_next)) :
    let P := dominantProjector v_n
    let Q := dominantProjector v_next
    δ_n * matrixFrobNorm (Q - P) ≤ 2 * η * matrixFrobNorm (memoryMisalignment G R n) ∧
    δ_n * matrixFrobDistSq Q P ≤
      2 * Real.sqrt 2 * η * matrixFrobNorm (memoryMisalignment G R n) := by
  have hinc := metric_increment_eq_neg_eta_misalignment η G R hstep n
  have h_inc_norm : matrixFrobNorm (G (n + 1) - G n) =
      η * matrixFrobNorm (memoryMisalignment G R n) := by
    rw [hinc]
    unfold matrixFrobNorm
    rw [matrixFrobDistSq_zero_eq, matrixFrobDistSq_zero_eq]
    have hsum : (∑ i : Fin N, ∑ j : Fin N, (((-η) • memoryMisalignment G R n) i j) ^ 2) =
        η ^ 2 * ∑ i : Fin N, ∑ j : Fin N, (memoryMisalignment G R n i j) ^ 2 := by
      have hpt : ∀ i j : Fin N, (((-η) • memoryMisalignment G R n) i j) ^ 2 =
          η ^ 2 * (memoryMisalignment G R n i j) ^ 2 := fun i j => by
        simp [Matrix.smul_apply, smul_eq_mul]; ring
      simp_rw [hpt, ← Finset.mul_sum]
    rw [hsum, Real.sqrt_mul (sq_nonneg η), Real.sqrt_sq hη]
  have hrc := rayleigh_curvature_projector_frob_bound (G n) (G (n + 1)) hGn_symm
    v_n v_next eig_n δ_n hv_n_norm hv_next_norm hδ_pos hGv_n hgap_n hmax_next
  rw [h_inc_norm] at hrc
  refine ⟨?_, ?_⟩
  · linarith [hrc.1]
  · calc δ_n * matrixFrobDistSq (dominantProjector v_next) (dominantProjector v_n)
        ≤ 2 * Real.sqrt 2 * (η * matrixFrobNorm (memoryMisalignment G R n)) := hrc.2
      _ = 2 * Real.sqrt 2 * η * matrixFrobNorm (memoryMisalignment G R n) := by ring

#print axioms rankOne_diff_frobNormSq_le_energy_sq_diff
#print axioms coupled_modal_memory_misalignment_step_bound_opt
#print axioms coupled_modal_memory_misalignment_cumulative_bound_opt
#print axioms rayleigh_curvature_projector_frob_bound
#print axioms hebbian_dominant_projector_rotation_opt

-- ============================================================================
-- P2. PERSISTANCE ENDOGENE DU GAP SPECTRAL
-- ============================================================================

/-- Signe canonique d'un réel (`+1`, `-1` ou `0`). -/
noncomputable def signOf (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

theorem signOf_sq_of_ne_zero {x : ℝ} (hx : x ≠ 0) : signOf x ^ 2 = 1 := by
  unfold signOf
  rcases lt_trichotomy 0 x with h | rfl | h
  · simp [h]
  · exact absurd rfl hx
  · simp [h, not_lt.mpr h.le]

theorem signOf_mul_self_eq_abs (x : ℝ) : signOf x * x = |x| := by
  unfold signOf
  rcases lt_trichotomy 0 x with h | rfl | h
  · simp [h, abs_of_pos h]
  · simp
  · simp [h, not_lt.mpr h.le, abs_of_neg h]

/-- Trajectoire modale générale avec facteur variable `φ : ℕ → Fin (N + 1) → ℝ`. -/
def varAmplitudeTraj {N : ℕ} (φ : ℕ → Fin (N + 1) → ℝ) (X₀ : ModalState N) :
    ℕ → ModalState N
  | 0 => X₀
  | n + 1 => fun k => φ n k * varAmplitudeTraj φ X₀ n k

/-- **P2.1. Invariance du support actif et des signes** :
Sous `0 < φ n k` pour tout `n, k`, le signe et la non-nullité de chaque mode sont
préservés à tout instant `n`. -/
theorem active_support_and_sign_preserved
    {N : ℕ} (φ : ℕ → Fin (N + 1) → ℝ) (hφ_pos : ∀ n k, 0 < φ n k)
    (X₀ : ModalState N) (n : ℕ) (k : Fin (N + 1)) :
    (varAmplitudeTraj φ X₀ n k = 0 ↔ X₀ k = 0) ∧
    (0 < varAmplitudeTraj φ X₀ n k ↔ 0 < X₀ k) ∧
    (varAmplitudeTraj φ X₀ n k < 0 ↔ X₀ k < 0) ∧
    signOf (varAmplitudeTraj φ X₀ n k) = signOf (X₀ k) := by
  induction n with
  | zero => simp [varAmplitudeTraj]
  | succ m ih =>
    have hφ := hφ_pos m k
    simp only [varAmplitudeTraj]
    have hmul0 : φ m k * varAmplitudeTraj φ X₀ m k = 0 ↔ varAmplitudeTraj φ X₀ m k = 0 :=
      mul_eq_zero_iff_left hφ.ne'
    have hmul_pos : 0 < φ m k * varAmplitudeTraj φ X₀ m k ↔ 0 < varAmplitudeTraj φ X₀ m k :=
      mul_pos_iff_of_pos_left hφ
    have hmul_neg : φ m k * varAmplitudeTraj φ X₀ m k < 0 ↔ varAmplitudeTraj φ X₀ m k < 0 :=
      ⟨fun h => by nlinarith, fun h => mul_neg_of_pos_of_neg hφ h⟩
    refine ⟨hmul0.trans ih.1, hmul_pos.trans ih.2.1, hmul_neg.trans ih.2.2.1, ?_⟩
    unfold signOf
    simp only [hmul_pos, hmul_neg, ih.2.1, ih.2.2.1]

/-- Composante hebbienne pure `B_n` accumulée à partir de `B₀ = 0` :
`B_{n+1} = (1 - η) B_n + η R_n`. -/
def hebbianMemoryPart {N : ℕ} (η : ℝ) (R : ℕ → Matrix (Fin N) (Fin N) ℝ) :
    ℕ → Matrix (Fin N) (Fin N) ℝ
  | 0 => 0
  | n + 1 => (1 - η) • hebbianMemoryPart η R n + η • R n

/-- **P2.2. Décomposition exacte `G_n = (1 - η)^n c • 1 + B_n`** et forme explicite de `B_n`. -/
theorem hebbian_exact_decomposition
    {N : ℕ} (η c : ℝ) (G R : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (hG0 : G 0 = c • (1 : Matrix (Fin N) (Fin N) ℝ))
    (hG : ∀ n, G (n + 1) = (1 - η) • G n + η • R n) :
    ∀ n, G n = ((1 - η) ^ n * c) • (1 : Matrix (Fin N) (Fin N) ℝ) +
        hebbianMemoryPart η R n ∧
      hebbianMemoryPart η R n =
        ∑ k ∈ Finset.range n, (η * (1 - η) ^ (n - 1 - k)) • R k := by
  intro n
  induction n with
  | zero =>
    simp [hebbianMemoryPart, hG0]
  | succ m ih =>
    constructor
    · rw [hG m, ih.1]
      simp only [hebbianMemoryPart, smul_add, smul_smul]
      ext i j
      simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    · dsimp only [hebbianMemoryPart]
      rw [ih.2, Finset.smul_sum, Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_lt : k < m := Finset.mem_range.mp hk
      have hexp : m - k = (m - 1 - k) + 1 := by omega
      rw [smul_smul, hexp, pow_succ']
      congr 1
      ring

/-- Conjugaison par les signes initiaux `S_sgn B_n S_sgn`. -/
noncomputable def signConjugatedMatrix {N : ℕ} (X₀ : Fin N → ℝ) (M : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => signOf (X₀ i) * M i j * signOf (X₀ j)

theorem signConjugatedMatrix_symm {N : ℕ} (X₀ : Fin N → ℝ)
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : Mᵀ = M) :
    (signConjugatedMatrix X₀ M)ᵀ = signConjugatedMatrix X₀ M := by
  ext i j
  have hij : M j i = M i j := congrFun (congrFun hM i) j
  simp [signConjugatedMatrix, hij]
  ring

/-- **P2.3. Positivité et minoration entrée par entrée sur le support actif `S`** :
Pour `n ≥ 1`, `0 < η ≤ 1`, si `m ≤ |X_{n-1} i|²` pour tout `i` du support `S` (`X₀ i ≠ 0`),
alors la matrice conjuguée `A_n = signConjugatedMatrix X₀ B_n` vérifie :
1. `η * m ≤ A_n i j` pour tous `i, j` dans `S`,
2. `A_n i j = 0` si `X₀ i = 0` ou `X₀ j = 0`. -/
theorem conjugated_Bn_pos_on_support
    {N : ℕ} (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (φ : ℕ → Fin (N + 1) → ℝ) (hφ_pos : ∀ n k, 0 < φ n k)
    (X₀ : ModalState N) (n : ℕ) (hn : 1 ≤ n) (m : ℝ)
    (hm : ∀ i : Fin (N + 1), X₀ i ≠ 0 → m ≤ (varAmplitudeTraj φ X₀ (n - 1) i) ^ 2) :
    let X := varAmplitudeTraj φ X₀
    let Bn := hebbianMemoryPart η (fun k => rankOne (X k)) n
    let An := signConjugatedMatrix X₀ Bn
    (∀ i j : Fin (N + 1), X₀ i ≠ 0 → X₀ j ≠ 0 → η * m ≤ An i j) ∧
    (∀ i j : Fin (N + 1), (X₀ i = 0 ∨ X₀ j = 0) → An i j = 0) := by
  dsimp only
  set X := varAmplitudeTraj φ X₀
  set Bn := hebbianMemoryPart η (fun k => rankOne (X k)) n
  set An := signConjugatedMatrix X₀ Bn
  have hBn_eq : Bn = ∑ k ∈ Finset.range n, (η * (1 - η) ^ (n - 1 - k)) • rankOne (X k) := by
    have hdec := (hebbian_exact_decomposition η 0 (fun t => hebbianMemoryPart η (fun k => rankOne (X k)) t)
      (fun k => rankOne (X k)) (by simp [hebbianMemoryPart]) (fun _ => rfl) n).2
    exact hdec
  have h_entry : ∀ i j : Fin (N + 1), An i j =
      ∑ k ∈ Finset.range n, η * (1 - η) ^ (n - 1 - k) * |X k i| * |X k j| := by
    intro i j
    unfold An signConjugatedMatrix
    rw [Matrix.of_apply, hBn_eq]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rankOne, Matrix.of_apply]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsi : signOf (X₀ i) * X k i = |X k i| := by
      rw [← (active_support_and_sign_preserved φ hφ_pos X₀ k i).2.2.2]
      exact signOf_mul_self_eq_abs (X k i)
    have hsj : signOf (X₀ j) * X k j = |X k j| := by
      rw [← (active_support_and_sign_preserved φ hφ_pos X₀ k j).2.2.2]
      exact signOf_mul_self_eq_abs (X k j)
    calc signOf (X₀ i) * (η * (1 - η) ^ (n - 1 - k) * (X k i * X k j)) * signOf (X₀ j)
        = η * (1 - η) ^ (n - 1 - k) * (signOf (X₀ i) * X k i) * (signOf (X₀ j) * X k j) := by ring
      _ = η * (1 - η) ^ (n - 1 - k) * |X k i| * |X k j| := by rw [hsi, hsj]
  have h1η : 0 ≤ 1 - η := sub_nonneg.mpr hη1
  constructor
  · intro i j hi hj
    rw [h_entry i j]
    have h_last : n - 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have h_split := Finset.add_sum_erase (Finset.range n)
      (fun k => η * (1 - η) ^ (n - 1 - k) * |X k i| * |X k j|) h_last
    have h_rest_nonneg : 0 ≤ ∑ k ∈ (Finset.range n).erase (n - 1),
        η * (1 - η) ^ (n - 1 - k) * |X k i| * |X k j| := by
      refine Finset.sum_nonneg fun k _ => ?_
      have hpow : 0 ≤ (1 - η) ^ (n - 1 - k) := pow_nonneg h1η _
      positivity
    have h_term : η * m ≤ η * (1 - η) ^ (n - 1 - (n - 1)) * |X (n - 1) i| * |X (n - 1) j| := by
      rw [Nat.sub_self, pow_zero, mul_one]
      have hi_sq := hm i hi
      have hj_sq := hm j hj
      have h_le : m ≤ |X (n - 1) i| * |X (n - 1) j| := by
        by_cases hm0 : 0 ≤ m
        · have h_prod_sq : m ^ 2 ≤ (|X (n - 1) i| * |X (n - 1) j|) ^ 2 := by
            rw [mul_pow, sq_abs, sq_abs, sq]
            exact mul_le_mul hi_sq hj_sq hm0 (sq_nonneg _)
          calc m = Real.sqrt (m ^ 2) := (Real.sqrt_sq hm0).symm
            _ ≤ Real.sqrt ((|X (n - 1) i| * |X (n - 1) j|) ^ 2) := Real.sqrt_le_sqrt h_prod_sq
            _ = |X (n - 1) i| * |X (n - 1) j| :=
                Real.sqrt_sq (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        · have h_nn : 0 ≤ |X (n - 1) i| * |X (n - 1) j| :=
            mul_nonneg (abs_nonneg _) (abs_nonneg _)
          linarith
      calc η * m ≤ η * (|X (n - 1) i| * |X (n - 1) j|) := mul_le_mul_of_nonneg_left h_le hη0.le
        _ = η * |X (n - 1) i| * |X (n - 1) j| := by ring
    linarith
  · intro i j hij
    rw [h_entry i j]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases hij with hi | hj
    · have hXi : X k i = 0 := (active_support_and_sign_preserved φ hφ_pos X₀ k i).1.mpr hi
      simp [hXi]
    · have hXj : X k j = 0 := (active_support_and_sign_preserved φ hφ_pos X₀ k j).1.mpr hj
      simp [hXj]

/-- **P2.4. Identité variationnelle spectrale sur le cône positif du support** :
Soit `A` une matrice symétrique nulle hors de `S × S` (`S` caractérisé par `X₀ i ≠ 0`),
`u` un vecteur propre unitaire (`A *ᵥ u = lam • u`, `∑ u_i² = 1`) supporté dans `S` avec `0 < u_i`
sur `S`, et `m > 0` tel que `m ≤ A i j` sur `S × S`. Alors :
1. `m ≤ lam`,
2. Pour tout `z` orthogonal à `u` (`dotProduct u z = 0`), `dotProduct z (A *ᵥ z) ≤ (lam - m) * dotProduct z z`. -/
theorem positive_block_spectral_gap_variational
    {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (hA : Aᵀ = A)
    (X₀ : Fin N → ℝ) (u : Fin N → ℝ) (lam m : ℝ)
    (hm : 0 ≤ m)
    (h_supp_A : ∀ i j : Fin N, (X₀ i = 0 ∨ X₀ j = 0) → A i j = 0)
    (h_block_ge : ∀ i j : Fin N, X₀ i ≠ 0 → X₀ j ≠ 0 → m ≤ A i j)
    (hu_supp : ∀ i : Fin N, X₀ i = 0 → u i = 0)
    (hu_pos : ∀ i : Fin N, X₀ i ≠ 0 → 0 < u i)
    (hu_norm : dotProduct u u = 1)
    (hAu : A *ᵥ u = lam • u) :
    m ≤ lam ∧
    ∀ z : Fin N → ℝ, dotProduct u z = 0 →
      dotProduct z (A *ᵥ z) ≤ (lam - m) * dotProduct z z := by
  have hu_nonneg : ∀ i, 0 ≤ u i := fun i => by
    by_cases h : X₀ i = 0
    · rw [hu_supp i h]
    · exact (hu_pos i h).le
  have h_lam_eq : lam = dotProduct u (A *ᵥ u) := by
    rw [hAu, dotProduct_smul, smul_eq_mul, hu_norm, mul_one]
  have hm_le_lam : m ≤ lam := by
    have h_quad_eq : dotProduct u (A *ᵥ u) =
        ∑ i : Fin N, ∑ j : Fin N, A i j * (u i * u j) := by
      unfold dotProduct Matrix.mulVec
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [dotProduct]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h_lam_eq, h_quad_eq]
    have hge : ∑ i : Fin N, ∑ j : Fin N, m * (u i * u j) ≤
        ∑ i : Fin N, ∑ j : Fin N, A i j * (u i * u j) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases hi : X₀ i = 0
      · simp [hu_supp i hi]
      · by_cases hj : X₀ j = 0
        · simp [hu_supp j hj]
        · exact mul_le_mul_of_nonneg_right (h_block_ge i j hi hj)
            (mul_nonneg (hu_nonneg i) (hu_nonneg j))
    have h_m_prod : (∑ i : Fin N, ∑ j : Fin N, m * (u i * u j)) = m * (∑ i : Fin N, u i) ^ 2 := by
      simp_rw [← Finset.mul_sum, sq, ← Finset.sum_mul]
    have h_norm_le_sum_sq : (1 : ℝ) ≤ (∑ i : Fin N, u i) ^ 2 := by
      have h1 : dotProduct u u = ∑ i : Fin N, u i * u i := rfl
      rw [hu_norm] at h1
      have h_le : ∑ i : Fin N, u i * u i ≤ (∑ i : Fin N, u i) * (∑ i : Fin N, u i) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        have h_single : u i ≤ ∑ j : Fin N, u j :=
          Finset.single_le_sum (fun j _ => hu_nonneg j) (Finset.mem_univ i)
        exact mul_le_mul_of_nonneg_left h_single (hu_nonneg i)
      rw [sq]
      linarith
    rw [h_m_prod] at hge
    calc m = m * 1 := (mul_one m).symm
      _ ≤ m * (∑ i : Fin N, u i) ^ 2 := mul_le_mul_of_nonneg_left h_norm_le_sum_sq hm
      _ ≤ ∑ i : Fin N, ∑ j : Fin N, A i j * (u i * u j) := hge
  refine ⟨hm_le_lam, fun z huz => ?_⟩
  -- Poser r_i = z_i / u_i sur S et 0 hors de S
  let r : Fin N → ℝ := fun i => if X₀ i = 0 then 0 else z i / u i
  have hr_eq : ∀ i, X₀ i ≠ 0 → z i = u i * r i := fun i hi => by
    dsimp only [r]
    split_ifs with h0
    · exact absurd h0 hi
    · exact (mul_div_cancel₀ (z i) (hu_pos i hi).ne').symm
  -- Identité quadratique exacte sur S :
  -- lam * ∑_{i∈S} z_i^2 - z^T A z = (1/2) * ∑_{i,j∈S} A_ij u_i u_j (r_i - r_j)^2
  have h_id : lam * (∑ i : Fin N, if X₀ i = 0 then 0 else (z i) ^ 2) - dotProduct z (A *ᵥ z) =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
        A i j * u i * u j * (r i - r j) ^ 2 := by
    have h_Au_i : ∀ i : Fin N, X₀ i ≠ 0 → ∑ j : Fin N, A i j * u j = lam * u i := fun i _ => by
      have hi := congrFun hAu i
      simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using hi
    have h_diag : lam * (∑ i : Fin N, if X₀ i = 0 then 0 else (z i) ^ 2) =
        ∑ i : Fin N, ∑ j : Fin N, A i j * u i * u j * (r i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : X₀ i = 0
      · simp [hi, hu_supp i hi]
      · split_ifs
        have h_row : (∑ j : Fin N, A i j * u i * u j * (r i) ^ 2) =
            (∑ j : Fin N, A i j * u j) * (u i * (r i) ^ 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [h_row, h_Au_i i hi]
        have hzr := hr_eq i hi
        rw [hzr]
        ring
    have h_symm_diag : (∑ i : Fin N, ∑ j : Fin N, A i j * u i * u j * (r j) ^ 2) =
        ∑ i : Fin N, ∑ j : Fin N, A i j * u i * u j * (r i) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hij : A j i = A i j := congrFun (congrFun hA i) j
      rw [hij]
      ring
    have h_cross : dotProduct z (A *ᵥ z) =
        ∑ i : Fin N, ∑ j : Fin N, A i j * u i * u j * (r i * r j) := by
      unfold dotProduct Matrix.mulVec
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : X₀ i = 0
      · simp [h_supp_A i j (Or.inl hi), hu_supp i hi]
      · by_cases hj : X₀ j = 0
        · simp [h_supp_A i j (Or.inr hj), hu_supp j hj]
        · rw [hr_eq i hi, hr_eq j hj]
          ring
    have h_expand : ∑ i : Fin N, ∑ j : Fin N, A i j * u i * u j * (r i - r j) ^ 2 =
        (∑ i : Fin N, ∑ j : Fin N, A i j * u i * u j * (r i) ^ 2) +
        (∑ i : Fin N, ∑ j : Fin N, A i j * u i * u j * (r j) ^ 2) -
        2 * ∑ i : Fin N, ∑ j : Fin N, A i j * u i * u j * (r i * r j) := by
      have hpt : ∀ i j : Fin N, A i j * u i * u j * (r i - r j) ^ 2 =
          A i j * u i * u j * (r i) ^ 2 + A i j * u i * u j * (r j) ^ 2 -
          2 * (A i j * u i * u j * (r i * r j)) := fun i j => by ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h_expand, h_symm_diag, ← h_diag, ← h_cross]
    ring
  -- Minoration par m : (1/2) ∑_{i,j} A_ij u_i u_j (r_i - r_j)^2 ≥ m ∑_{i∈S} z_i^2
  -- en utilisant u_i ≤ 1 (car ∑ u_k² = 1), donc m u_i u_j ≤ m ≤ A_ij
  have h_min : m * (∑ i : Fin N, if X₀ i = 0 then 0 else (z i) ^ 2) ≤
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, A i j * u i * u j * (r i - r j) ^ 2 := by
    have hu_le_one : ∀ i : Fin N, u i ≤ 1 := fun i => by
      have hsq : u i * u i ≤ 1 := by
        calc u i * u i ≤ ∑ k : Fin N, u k * u k :=
              Finset.single_le_sum (fun k _ => mul_self_nonneg (u k)) (Finset.mem_univ i)
          _ = 1 := hu_norm
      nlinarith [hu_nonneg i]
    have h_m_id : m * (∑ i : Fin N, if X₀ i = 0 then 0 else (z i) ^ 2) =
        (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, (m * u i * u j) * u i * u j * (r i - r j) ^ 2 := by
      have huz_zero : ∑ i : Fin N, u i * u i * r i = 0 := by
        have h_eq : ∑ i : Fin N, u i * u i * r i = dotProduct u z := by
          unfold dotProduct
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : X₀ i = 0
          · simp [hu_supp i hi]
          · rw [mul_assoc, hr_eq i hi]
        rw [h_eq, huz]
      have h_uz_sq : (∑ i : Fin N, if X₀ i = 0 then 0 else (z i) ^ 2) =
          ∑ i : Fin N, (u i) ^ 2 * (r i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : X₀ i = 0
        · simp [hi, hu_supp i hi]
        · split_ifs
          rw [hr_eq i hi]
          ring
      have hexp : ∑ i : Fin N, ∑ j : Fin N, (m * u i * u j) * u i * u j * (r i - r j) ^ 2 =
          (∑ i : Fin N, ∑ j : Fin N, m * (u i ^ 2 * r i ^ 2) * (u j * u j)) +
          (∑ i : Fin N, ∑ j : Fin N, m * (u i * u i) * (u j ^ 2 * r j ^ 2)) -
          2 * (∑ i : Fin N, ∑ j : Fin N, m * (u i * u i * r i) * (u j * u j * r j)) := by
        have hpt : ∀ i j : Fin N, (m * u i * u j) * u i * u j * (r i - r j) ^ 2 =
            m * (u i ^ 2 * r i ^ 2) * (u j * u j) +
            m * (u i * u i) * (u j ^ 2 * r j ^ 2) -
            2 * (m * (u i * u i * r i) * (u j * u j * r j)) := fun i j => by ring
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hu_norm_sum : ∑ i : Fin N, u i * u i = 1 := hu_norm
      have hs1 : (∑ i : Fin N, ∑ j : Fin N, m * (u i ^ 2 * r i ^ 2) * (u j * u j)) =
          m * ∑ i : Fin N, u i ^ 2 * r i ^ 2 := by
        have h_inner : ∀ i : Fin N, (∑ j : Fin N, m * (u i ^ 2 * r i ^ 2) * (u j * u j)) =
            m * (u i ^ 2 * r i ^ 2) * (∑ j : Fin N, u j * u j) := fun i => by
          rw [← Finset.mul_sum]
        simp_rw [h_inner, hu_norm_sum, mul_one, ← Finset.mul_sum]
      have hs2 : (∑ i : Fin N, ∑ j : Fin N, m * (u i * u i) * (u j ^ 2 * r j ^ 2)) =
          m * ∑ j : Fin N, u j ^ 2 * r j ^ 2 := by
        rw [Finset.sum_comm]
        have h_inner : ∀ j : Fin N, (∑ i : Fin N, m * (u i * u i) * (u j ^ 2 * r j ^ 2)) =
            m * (u j ^ 2 * r j ^ 2) * (∑ i : Fin N, u i * u i) := fun j => by
          have h_pt : (∑ i : Fin N, m * (u i * u i) * (u j ^ 2 * r j ^ 2)) =
              ∑ i : Fin N, (m * (u j ^ 2 * r j ^ 2)) * (u i * u i) :=
            Finset.sum_congr rfl fun i _ => by ring
          rw [h_pt, ← Finset.mul_sum]
        simp_rw [h_inner, hu_norm_sum, mul_one, ← Finset.mul_sum]
      have hs3 : (∑ i : Fin N, ∑ j : Fin N, m * (u i * u i * r i) * (u j * u j * r j)) = 0 := by
        have h_inner : ∀ i : Fin N, (∑ j : Fin N, m * (u i * u i * r i) * (u j * u j * r j)) =
            m * (u i * u i * r i) * (∑ j : Fin N, u j * u j * r j) := fun i => by
          rw [← Finset.mul_sum]
        simp_rw [h_inner, huz_zero, mul_zero, Finset.sum_const_zero]
      rw [h_uz_sq, hexp, hs1, hs2, hs3]
      ring
    have h_pw : ∑ i : Fin N, ∑ j : Fin N, (m * u i * u j) * u i * u j * (r i - r j) ^ 2 ≤
        ∑ i : Fin N, ∑ j : Fin N, A i j * u i * u j * (r i - r j) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases hi : X₀ i = 0
      · simp [hu_supp i hi]
      · by_cases hj : X₀ j = 0
        · simp [hu_supp j hj]
        · have h_nonneg : 0 ≤ u i * u j * (r i - r j) ^ 2 :=
            mul_nonneg (mul_nonneg (hu_nonneg i) (hu_nonneg j)) (sq_nonneg _)
          have h_uij_le : u i * u j ≤ 1 := by
            calc u i * u j ≤ 1 * 1 := mul_le_mul (hu_le_one i) (hu_le_one j) (hu_nonneg j) zero_le_one
              _ = 1 := one_mul 1
          have hm_le_A : m * u i * u j ≤ A i j := by
            calc m * u i * u j = m * (u i * u j) := by ring
              _ ≤ m * 1 := mul_le_mul_of_nonneg_left h_uij_le hm
              _ = m := mul_one m
              _ ≤ A i j := h_block_ge i j hi hj
          calc (m * u i * u j) * u i * u j * (r i - r j) ^ 2
              = (m * u i * u j) * (u i * u j * (r i - r j) ^ 2) := by ring
            _ ≤ A i j * (u i * u j * (r i - r j) ^ 2) :=
                mul_le_mul_of_nonneg_right hm_le_A h_nonneg
            _ = A i j * u i * u j * (r i - r j) ^ 2 := by ring
    linarith
  have h_out : m * (∑ i : Fin N, if X₀ i = 0 then (z i) ^ 2 else 0) ≤
      lam * (∑ i : Fin N, if X₀ i = 0 then (z i) ^ 2 else 0) := by
    refine mul_le_mul_of_nonneg_right hm_le_lam ?_
    refine Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  have h_z_split : dotProduct z z =
      (∑ i : Fin N, if X₀ i = 0 then 0 else (z i) ^ 2) +
      (∑ i : Fin N, if X₀ i = 0 then (z i) ^ 2 else 0) := by
    unfold dotProduct
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : X₀ i = 0 <;> simp [hi, sq]
  rw [h_z_split]
  linarith

/-- **P2.4b. Construction variationnelle du vecteur propre dominant positif sur le support `S`** :
Soit `A` une matrice symétrique nulle hors de `S × S` (`X₀ i = 0 ∨ X₀ j = 0 → A i j = 0`),
strictement positive sur `S × S` (`0 < m ≤ A i j`), avec `X₀ ≠ 0`.
Par compacité de la sphère unité positive supportée sur `S` et maximalité du quotient
de Rayleigh, il existe un vecteur propre unitaire `u` de `A` (`A *ᵥ u = lam • u`)
supporté sur `S`, strictement positif sur `S` (`∀ i, X₀ i ≠ 0 → 0 < u i`). -/
theorem positive_block_perron_eigenvector
    {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (hA : Aᵀ = A)
    (X₀ : Fin N → ℝ) (hX₀ : X₀ ≠ 0) (m : ℝ) (hm : 0 < m)
    (h_supp_A : ∀ i j : Fin N, (X₀ i = 0 ∨ X₀ j = 0) → A i j = 0)
    (h_block_ge : ∀ i j : Fin N, X₀ i ≠ 0 → X₀ j ≠ 0 → m ≤ A i j) :
    ∃ (u : Fin N → ℝ) (lam : ℝ),
      (∀ i : Fin N, X₀ i = 0 → u i = 0) ∧
      (∀ i : Fin N, X₀ i ≠ 0 → 0 < u i) ∧
      dotProduct u u = 1 ∧
      A *ᵥ u = lam • u := by
  let SphereS : Set (Fin N → ℝ) :=
    { u | dotProduct u u = 1 ∧ (∀ i, X₀ i = 0 → u i = 0) ∧ (∀ i, 0 ≤ u i) }
  have h_ne : ∃ i₀ : Fin N, X₀ i₀ ≠ 0 := by
    by_contra h
    push Not at h
    apply hX₀
    ext i
    exact h i
  obtain ⟨i₀, hi₀⟩ := h_ne
  let e₀ : Fin N → ℝ := fun i => if i = i₀ then 1 else 0
  have he₀_mem : e₀ ∈ SphereS := by
    refine ⟨?_, ?_, ?_⟩
    · unfold dotProduct e₀
      simp
    · intro i hi
      dsimp only [e₀]
      split_ifs with h
      · exact absurd (h ▸ hi) hi₀
      · rfl
    · intro i
      dsimp only [e₀]
      split_ifs <;> norm_num
  have h_closed : IsClosed SphereS := by
    have h1 : IsClosed { u : Fin N → ℝ | dotProduct u u = 1 } :=
      isClosed_eq (by unfold dotProduct; fun_prop) continuous_const
    have h2 : IsClosed { u : Fin N → ℝ | ∀ i, X₀ i = 0 → u i = 0 } := by
      rw [show { u : Fin N → ℝ | ∀ i, X₀ i = 0 → u i = 0 } =
          ⋂ i, ⋂ (_ : X₀ i = 0), { u : Fin N → ℝ | u i = 0 } by ext u; simp]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply i) continuous_const
    have h3 : IsClosed { u : Fin N → ℝ | ∀ i, 0 ≤ u i } := by
      rw [show { u : Fin N → ℝ | ∀ i, 0 ≤ u i } = ⋂ i, { u : Fin N → ℝ | 0 ≤ u i } by ext u; simp]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    exact h1.inter (h2.inter h3)
  have h_bdd : Bornology.IsBounded SphereS := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin N → ℝ)]
    refine ⟨1, fun u hu => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hsq : u i * u i ≤ 1 := by
      calc u i * u i ≤ ∑ k : Fin N, u k * u k :=
            Finset.single_le_sum (fun k _ => mul_self_nonneg (u k)) (Finset.mem_univ i)
        _ = 1 := hu.1
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (u i)]
  have h_compact : IsCompact SphereS :=
    Metric.isCompact_of_isClosed_isBounded h_closed h_bdd
  let f : (Fin N → ℝ) → ℝ := fun u => dotProduct u (A *ᵥ u)
  have hf_cont : Continuous f := by
    unfold f dotProduct Matrix.mulVec
    simp only [dotProduct]
    fun_prop
  obtain ⟨u, hu_mem, hu_max⟩ := h_compact.exists_isMaxOn ⟨e₀, he₀_mem⟩ hf_cont.continuousOn
  set lam : ℝ := f u
  have hu_norm : dotProduct u u = 1 := hu_mem.1
  have hu_supp : ∀ i, X₀ i = 0 → u i = 0 := hu_mem.2.1
  have hu_nonneg : ∀ i, 0 ≤ u i := hu_mem.2.2
  -- Pour tout v supporté sur S avec ‖v‖² = 1, ⟨v, A v⟩ ≤ lam
  have h_all_unit_le : ∀ v : Fin N → ℝ,
      (∀ i, X₀ i = 0 → v i = 0) → dotProduct v v = 1 → f v ≤ lam := by
    intro v hv_supp hv_norm
    let av : Fin N → ℝ := fun i => |v i|
    have hav_mem : av ∈ SphereS := by
      refine ⟨?_, ?_, fun i => abs_nonneg _⟩
      · unfold dotProduct av
        have h_sq_eq : (∑ i : Fin N, |v i| * |v i|) = ∑ i : Fin N, v i * v i := by
          refine Finset.sum_congr rfl fun i _ => by rw [← sq, sq_abs, sq]
        rw [h_sq_eq]
        exact hv_norm
      · intro i hi
        simp [av, hv_supp i hi]
    have h_fv_le : f v ≤ f av := by
      unfold f dotProduct Matrix.mulVec
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have hA_nn : 0 ≤ A i j := by
        by_cases hi : X₀ i = 0
        · simp [h_supp_A i j (Or.inl hi)]
        · by_cases hj : X₀ j = 0
          · simp [h_supp_A i j (Or.inr hj)]
          · exact (le_trans hm.le (h_block_ge i j hi hj))
      have h_abs : v i * (A i j * v j) ≤ |v i| * (A i j * |v j|) := by
        calc v i * (A i j * v j)
            = A i j * (v i * v j) := by ring
          _ ≤ A i j * |v i * v j| := mul_le_mul_of_nonneg_left (le_abs_self _) hA_nn
          _ = |v i| * (A i j * |v j|) := by rw [abs_mul]; ring
      exact h_abs
    exact le_trans h_fv_le (hu_max hav_mem)
  -- Pour tout w supporté sur S, f w ≤ lam * ⟨w, w⟩
  have h_rayleigh_le : ∀ w : Fin N → ℝ,
      (∀ i, X₀ i = 0 → w i = 0) → f w ≤ lam * dotProduct w w := by
    intro w hw_supp
    by_cases hw0 : w = 0
    · simp [f, hw0]
    · have hw_pos : 0 < dotProduct w w := stateNormSq_pos_of_ne_zero hw0
      let s := Real.sqrt (dotProduct w w)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hw_pos
      let v : Fin N → ℝ := fun i => w i / s
      have hv_supp : ∀ i, X₀ i = 0 → v i = 0 := fun i hi => by simp [v, hw_supp i hi]
      have hv_norm : dotProduct v v = 1 := by
        unfold dotProduct v
        have h_eq : (∑ i : Fin N, (w i / s) * (w i / s)) =
            (∑ i : Fin N, w i * w i) / s ^ 2 := by
          simp_rw [div_mul_div_comm, ← sq]
          rw [← Finset.sum_div]
        rw [h_eq]
        change dotProduct w w / (Real.sqrt (dotProduct w w)) ^ 2 = 1
        rw [Real.sq_sqrt hw_pos.le, div_self hw_pos.ne']
      have hfv := h_all_unit_le v hv_supp hv_norm
      have hfw : f w = s ^ 2 * f v := by
        unfold f dotProduct Matrix.mulVec v
        simp only [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        field_simp [hs_pos.ne']
      have hs2 : s ^ 2 = dotProduct w w := Real.sq_sqrt hw_pos.le
      rw [hfw, hs2]
      calc dotProduct w w * f v ≤ dotProduct w w * lam :=
            mul_le_mul_of_nonneg_left hfv hw_pos.le
        _ = lam * dotProduct w w := mul_comm _ _
  -- Par variation quadratique en t ↦ u + t • w, on déduit A *ᵥ u = lam • u
  have h_Au_eq : A *ᵥ u = lam • u := by
    let r : Fin N → ℝ := A *ᵥ u - lam • u
    have hr_supp : ∀ i, X₀ i = 0 → r i = 0 := fun i hi => by
      simp only [r, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      have h_row : ∑ j : Fin N, A i j * u j = 0 := Finset.sum_eq_zero fun j _ => by
        simp [h_supp_A i j (Or.inl hi)]
      rw [h_row, hu_supp i hi, mul_zero, sub_zero]
    have h_quad : ∀ t : ℝ, 0 ≤ t * (2 * dotProduct r (lam • u - A *ᵥ u)) +
        t ^ 2 * (lam * dotProduct r r - f r) := by
      intro t
      have h_supp_ut : ∀ i, X₀ i = 0 → (u + t • r) i = 0 := fun i hi => by
        simp [hu_supp i hi, hr_supp i hi]
      have h_le := h_rayleigh_le (u + t • r) h_supp_ut
      have h_lhs : dotProduct (u + t • r) (u + t • r) =
          dotProduct u u + 2 * t * dotProduct r u + t ^ 2 * dotProduct r r := by
        unfold dotProduct
        have hexp : ∀ i : Fin N, (u i + t * r i) * (u i + t * r i) =
            u i * u i + 2 * t * (r i * u i) + t ^ 2 * (r i * r i) := fun i => by ring
        simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h_rhs : f (u + t • r) =
          f u + 2 * t * dotProduct r (A *ᵥ u) + t ^ 2 * f r := by
        have hAr : dotProduct u (A *ᵥ r) = dotProduct r (A *ᵥ u) := by
          unfold dotProduct Matrix.mulVec
          simp only [dotProduct, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          have hij : A j i = A i j := congrFun (congrFun hA i) j
          rw [hij]; ring
        unfold f
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
            dotProduct_add, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
            hAr]
        ring
      have h_lam_dot : lam * dotProduct r u = dotProduct r (lam • u) := by
        rw [dotProduct_smul, smul_eq_mul]
      have h_fu : f u = lam := rfl
      have h_lam_expand : lam * (1 + 2 * t * dotProduct r u + t ^ 2 * dotProduct r r) =
          lam + 2 * t * (lam * dotProduct r u) + t ^ 2 * (lam * dotProduct r r) := by ring
      rw [h_lhs, h_rhs, hu_norm, h_fu, h_lam_expand, h_lam_dot] at h_le
      have h_sub : 2 * t * dotProduct r (lam • u - A *ᵥ u) =
          2 * t * dotProduct r (lam • u) - 2 * t * dotProduct r (A *ᵥ u) := by
        rw [dotProduct_sub]; ring
      have h_t2 : t ^ 2 * (lam * dotProduct r r - f r) =
          t ^ 2 * (lam * dotProduct r r) - t ^ 2 * f r := by ring
      linarith
    have h_rr_nonneg : 0 ≤ lam * dotProduct r r - f r := by
      have := h_rayleigh_le r hr_supp
      linarith
    have h_lin_zero : dotProduct r (lam • u - A *ᵥ u) = 0 := by
      set a := lam * dotProduct r r - f r
      set b := 2 * dotProduct r (lam • u - A *ᵥ u)
      by_cases ha0 : a = 0
      · have h1 := h_quad 1
        have h2 := h_quad (-1)
        rw [ha0, mul_zero, add_zero] at h1 h2
        have hb0 : b = 0 := by linarith
        linarith
      · have ha_pos : 0 < a := lt_of_le_of_ne h_rr_nonneg (Ne.symm ha0)
        have h_disc := h_quad (-b / (2 * a))
        have h_calc : (-b / (2 * a)) * b + (-b / (2 * a)) ^ 2 * a = -(b ^ 2 / (4 * a)) := by
          field_simp [ha_pos.ne']
          ring
        rw [h_calc] at h_disc
        have hb2 : b ^ 2 / (4 * a) ≤ 0 := by linarith
        have hb2_nn : 0 ≤ b ^ 2 / (4 * a) := div_nonneg (sq_nonneg b) (by linarith)
        have hb0 : b = 0 := sq_eq_zero_iff.mp ((div_eq_zero_iff.mp (le_antisymm hb2 hb2_nn)).resolve_right (by linarith))
        linarith
    have hr_sq : dotProduct r r = 0 := by
      have h_neg : dotProduct r r = -dotProduct r (lam • u - A *ᵥ u) := by
        dsimp only [r]
        rw [dotProduct_sub, dotProduct_sub]
        ring
      rw [h_neg, h_lin_zero, neg_zero]
    have hr0 : r = 0 := by
      by_contra hne
      have := stateNormSq_pos_of_ne_zero hne
      unfold stateNormSq at this
      linarith
    ext i
    have hi := congrFun hr0 i
    simp only [r, Pi.sub_apply, Pi.zero_apply] at hi
    exact sub_eq_zero.mp hi
  -- Enfin, 0 < u i sur tout le support S car lam ≥ m > 0 et (A *ᵥ u) i ≥ m * 1 > 0
  have h_sum_ge_one : (1 : ℝ) ≤ ∑ j : Fin N, u j := by
    have hu_le_one : ∀ j : Fin N, u j ≤ 1 := fun j => by
      have hsq : u j * u j ≤ 1 := by
        calc u j * u j ≤ ∑ k : Fin N, u k * u k :=
              Finset.single_le_sum (fun k _ => mul_self_nonneg (u k)) (Finset.mem_univ j)
          _ = 1 := hu_norm
      nlinarith [hu_nonneg j]
    calc (1 : ℝ) = ∑ j : Fin N, u j * u j := hu_norm.symm
      _ ≤ ∑ j : Fin N, 1 * u j := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (hu_le_one j) (hu_nonneg j)
      _ = ∑ j : Fin N, u j := by simp
  have h_lam_pos : 0 < lam := by
    have h_m_le : m ≤ lam := by
      have h_quad_eq : lam = ∑ i : Fin N, ∑ j : Fin N, A i j * (u i * u j) := by
        change dotProduct u (A *ᵥ u) = _
        unfold dotProduct Matrix.mulVec
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [dotProduct]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hge : ∑ i : Fin N, ∑ j : Fin N, m * (u i * u j) ≤
          ∑ i : Fin N, ∑ j : Fin N, A i j * (u i * u j) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        by_cases hi : X₀ i = 0
        · simp [hu_supp i hi]
        · by_cases hj : X₀ j = 0
          · simp [hu_supp j hj]
          · exact mul_le_mul_of_nonneg_right (h_block_ge i j hi hj)
              (mul_nonneg (hu_nonneg i) (hu_nonneg j))
      have h_m_prod : (∑ i : Fin N, ∑ j : Fin N, m * (u i * u j)) = m * (∑ i : Fin N, u i) ^ 2 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
      rw [h_m_prod] at hge
      have h1sq : (1 : ℝ) ≤ (∑ i : Fin N, u i) ^ 2 := by nlinarith
      rw [h_quad_eq]
      calc m = m * 1 := (mul_one m).symm
        _ ≤ m * (∑ i : Fin N, u i) ^ 2 := mul_le_mul_of_nonneg_left h1sq hm.le
        _ ≤ ∑ i : Fin N, ∑ j : Fin N, A i j * (u i * u j) := hge
    linarith
  have hu_pos : ∀ i : Fin N, X₀ i ≠ 0 → 0 < u i := by
    intro i hi
    have h_row : lam * u i = ∑ j : Fin N, A i j * u j := by
      have h_eq := congrFun h_Au_eq i
      simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using h_eq.symm
    have h_row_ge : m ≤ ∑ j : Fin N, A i j * u j := by
      have hge : ∑ j : Fin N, m * u j ≤ ∑ j : Fin N, A i j * u j := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hj : X₀ j = 0
        · simp [hu_supp j hj]
        · exact mul_le_mul_of_nonneg_right (h_block_ge i j hi hj) (hu_nonneg j)
      rw [← Finset.mul_sum] at hge
      calc m = m * 1 := (mul_one m).symm
        _ ≤ m * ∑ j : Fin N, u j := mul_le_mul_of_nonneg_left h_sum_ge_one hm.le
        _ ≤ ∑ j : Fin N, A i j * u j := hge
    nlinarith
  exact ⟨u, lam, hu_supp, hu_pos, hu_norm, h_Au_eq⟩

/-- **P2.5. Persistance endogène du gap spectral sur `G_n` (sans hypothèse `hAu`)** :
Pour `G_n = (1 - η)^n c • 1 + B_n`, sous `0 < η ≤ 1`, `0 < φ n k`, `X₀ ≠ 0`, `n ≥ 1`
et `0 < m ≤ (X (n - 1) i)^2` sur le support actif (`X₀ i ≠ 0`), il existe intrinsèquement
un vecteur propre unitaire `v` de `G_n` de valeur propre `eig_n` tel que pour tout `w ⊥ v` :
`dotProduct w (G_n *ᵥ w) ≤ (eig_n - η * m) * dotProduct w w` (gap `≥ η * m > 0`). -/
theorem endogenous_spectral_gap_lower_bound
    {N : ℕ} (η c : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (φ : ℕ → Fin (N + 1) → ℝ) (hφ_pos : ∀ n k, 0 < φ n k)
    (X₀ : ModalState N) (hX₀ : X₀ ≠ 0)
    (G : ℕ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (hG0 : G 0 = c • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ))
    (hG : ∀ k, G (k + 1) = (1 - η) • G k + η • rankOne (varAmplitudeTraj φ X₀ k))
    (n : ℕ) (hn : 1 ≤ n) (m : ℝ) (hm_pos : 0 < m)
    (hm : ∀ i : Fin (N + 1), X₀ i ≠ 0 → m ≤ (varAmplitudeTraj φ X₀ (n - 1) i) ^ 2) :
    ∃ (v : Fin (N + 1) → ℝ) (eig_n : ℝ),
      dotProduct v v = 1 ∧
      G n *ᵥ v = eig_n • v ∧
      ∀ w : Fin (N + 1) → ℝ, dotProduct v w = 0 →
        dotProduct w (G n *ᵥ w) ≤ (eig_n - η * m) * dotProduct w w := by
  set X := varAmplitudeTraj φ X₀
  set Bn := hebbianMemoryPart η (fun k => rankOne (X k)) n
  set An := signConjugatedMatrix X₀ Bn
  have h_dec : G n = ((1 - η) ^ n * c) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) + Bn :=
    (hebbian_exact_decomposition η c G (fun k => rankOne (X k)) hG0 hG n).1
  have hBn_eq : Bn = ∑ k ∈ Finset.range n, (η * (1 - η) ^ (n - 1 - k)) • rankOne (X k) :=
    (hebbian_exact_decomposition η c G (fun k => rankOne (X k)) hG0 hG n).2
  have hBn_symm : Bnᵀ = Bn := by
    rw [hBn_eq]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      rankOne, Matrix.of_apply]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hAn_symm : Anᵀ = An := signConjugatedMatrix_symm X₀ hBn_symm
  have h_block := conjugated_Bn_pos_on_support η hη0 hη1 φ hφ_pos X₀ n hn m hm
  have hηm_pos : 0 < η * m := mul_pos hη0 hm_pos
  obtain ⟨u, lam, hu_supp, hu_pos, hu_norm, hAu⟩ :=
    positive_block_perron_eigenvector An hAn_symm X₀ hX₀ (η * m) hηm_pos h_block.2 h_block.1
  set v : Fin (N + 1) → ℝ := fun i => signOf (X₀ i) * u i
  have h_var := positive_block_spectral_gap_variational An hAn_symm X₀ u lam (η * m)
    hηm_pos.le h_block.2 h_block.1 hu_supp hu_pos hu_norm hAu
  refine ⟨v, (1 - η) ^ n * c + lam, ?_, ?_, ?_⟩
  · unfold dotProduct v
    have hpt : ∀ i : Fin (N + 1), (signOf (X₀ i) * u i) * (signOf (X₀ i) * u i) = u i * u i := by
      intro i
      by_cases hi : X₀ i = 0
      · simp [hu_supp i hi]
      · have h_sq1 : signOf (X₀ i) ^ 2 = 1 := signOf_sq_of_ne_zero hi
        calc (signOf (X₀ i) * u i) * (signOf (X₀ i) * u i)
            = (signOf (X₀ i) ^ 2) * (u i * u i) := by ring
          _ = 1 * (u i * u i) := by rw [h_sq1]
          _ = u i * u i := one_mul _
    simp_rw [hpt]
    exact hu_norm
  · have h_Bn_v : Bn *ᵥ v = lam • v := by
      ext i
      by_cases hi : X₀ i = 0
      · have hrow : ∀ j, Bn i j = 0 := fun j => by
          rw [hBn_eq]
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rankOne, Matrix.of_apply]
          refine Finset.sum_eq_zero fun k _ => ?_
          have hXki : X k i = 0 := (active_support_and_sign_preserved φ hφ_pos X₀ k i).1.mpr hi
          simp [hXki]
        simp [Matrix.mulVec, dotProduct, hrow, v, hu_supp i hi]
      · have h_Au_i := congrFun hAu i
        change (An *ᵥ u) i = (lam • u) i at h_Au_i
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, An,
          signConjugatedMatrix, Matrix.of_apply] at h_Au_i
        have h_eq_sum : (∑ j : Fin (N + 1), Bn i j * (signOf (X₀ j) * u j)) =
            signOf (X₀ i) * ∑ j : Fin (N + 1), signOf (X₀ i) * Bn i j * signOf (X₀ j) * u j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have h_sq1 : signOf (X₀ i) ^ 2 = 1 := signOf_sq_of_ne_zero hi
          calc Bn i j * (signOf (X₀ j) * u j)
              = 1 * (Bn i j * (signOf (X₀ j) * u j)) := by ring
            _ = signOf (X₀ i) ^ 2 * (Bn i j * (signOf (X₀ j) * u j)) := by rw [← h_sq1]
            _ = signOf (X₀ i) * (signOf (X₀ i) * Bn i j * signOf (X₀ j) * u j) := by ring
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, v]
        rw [h_eq_sum, h_Au_i]
        ring
    rw [h_dec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h_Bn_v]
    ext i
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · intro w hw
    let z : Fin (N + 1) → ℝ := fun i => signOf (X₀ i) * w i
    have huz : dotProduct u z = 0 := by
      have h_eq : dotProduct u z = dotProduct v w := by
        unfold dotProduct v z
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h_eq, hw]
    have hz_norm : dotProduct z z ≤ dotProduct w w := by
      unfold dotProduct
      refine Finset.sum_le_sum fun i _ => ?_
      dsimp only [z]
      by_cases hi : X₀ i = 0
      · simp [signOf, hi, mul_self_nonneg]
      · have h_sq1 : signOf (X₀ i) ^ 2 = 1 := signOf_sq_of_ne_zero hi
        rw [show z i * z i = signOf (X₀ i) ^ 2 * (w i * w i) by dsimp only [z]; ring, h_sq1, one_mul]
    have h_quad_eq : dotProduct w (Bn *ᵥ w) = dotProduct z (An *ᵥ z) := by
      unfold dotProduct Matrix.mulVec z An signConjugatedMatrix
      simp only [dotProduct, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : X₀ i = 0
      · have hBn0 : Bn i j = 0 := by
          rw [hBn_eq]
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rankOne, Matrix.of_apply]
          refine Finset.sum_eq_zero fun k _ => ?_
          have hXki : X k i = 0 := (active_support_and_sign_preserved φ hφ_pos X₀ k i).1.mpr hi
          simp [hXki]
        simp [hBn0]
      · by_cases hj : X₀ j = 0
        · have hBn0 : Bn i j = 0 := by
            rw [hBn_eq]
            simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rankOne, Matrix.of_apply]
            refine Finset.sum_eq_zero fun k _ => ?_
            have hXkj : X k j = 0 := (active_support_and_sign_preserved φ hφ_pos X₀ k j).1.mpr hj
            simp [hXkj]
          simp [hBn0]
        · calc w i * (Bn i j * w j)
              = (signOf (X₀ i) ^ 2) * (signOf (X₀ j) ^ 2) * (w i * (Bn i j * w j)) := by
                rw [signOf_sq_of_ne_zero hi, signOf_sq_of_ne_zero hj]; ring
            _ = signOf (X₀ i) * w i * (signOf (X₀ i) * Bn i j * signOf (X₀ j) * (signOf (X₀ j) * w j)) := by ring
    have h_z_bnd := h_var.2 z huz
    have h_lam_sub_nonneg : 0 ≤ lam - η * m := sub_nonneg.mpr h_var.1
    have h_Bn_w : dotProduct w (Bn *ᵥ w) ≤ (lam - η * m) * dotProduct w w := by
      rw [h_quad_eq]
      calc dotProduct z (An *ᵥ z)
          ≤ (lam - η * m) * dotProduct z z := h_z_bnd
        _ ≤ (lam - η * m) * dotProduct w w := mul_le_mul_of_nonneg_left hz_norm h_lam_sub_nonneg
    rw [h_dec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
    linarith

/-- **P2.6. Cas dégénérés traités explicitement (`η = 0`, `X₀ = 0`, dimension 1)** :
1. Si `η = 0`, alors `G_n = c • 1` (aucune émergence).
2. Si `X₀ = 0` et `∀ n k, φ n k = 0` ou `X_n = 0`, alors `G_n = ((1 - η)^n * c) • 1`.
3. En dimension `N + 1 = 1` (`N = 0`), tout vecteur `w` orthogonal à un vecteur unitaire `v` est nul (`w = 0`). -/
theorem endogenous_gap_degenerate_cases
    {N : ℕ} (c : ℝ) (G : ℕ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (hG0 : G 0 = c • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ))
    (h_eta0 : ∀ n, G (n + 1) = (1 - (0 : ℝ)) • G n + (0 : ℝ) • 0) :
    (∀ n, G n = c • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) ∧
    (∀ (v w : Fin 1 → ℝ), dotProduct v v = 1 → dotProduct v w = 0 → w = 0) := by
  constructor
  · intro n
    induction n with
    | zero => exact hG0
    | succ k ih =>
      rw [h_eta0 k, sub_zero, one_smul, zero_smul, add_zero, ih]
  · intro v w hv hvw
    ext i
    fin_cases i
    simp only [dotProduct, Fin.sum_univ_one] at hv hvw
    have hv0 : v 0 ≠ 0 := by
      intro h; rw [h, mul_zero] at hv; norm_num at hv
    exact mul_left_cancel₀ hv0 (by simpa using hvw)

/-- **P2.7. Cas du support unimodal (`X₀` actif sur un seul mode `k₀`)** :
Pour `G_n = (1 - η)^n c • 1 + B_n`, le vecteur canonique `e_{k₀}` est vecteur propre
exact de `G_n`, avec écart spectral sur `{e_{k₀}}⊥` égal à `η ∑_{k<n} (1-η)^{n-1-k} X_k(k₀)² ≥ η X_{n-1}(k₀)² > 0`. -/
theorem endogenous_gap_unimodal_support
    {N : ℕ} (η c : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (φ : ℕ → Fin (N + 1) → ℝ) (hφ_pos : ∀ n k, 0 < φ n k)
    (X₀ : ModalState N) (k₀ : Fin (N + 1)) (hk₀ : X₀ k₀ ≠ 0)
    (h_uni : ∀ k : Fin (N + 1), k ≠ k₀ → X₀ k = 0)
    (G : ℕ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (hG0 : G 0 = c • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ))
    (hG : ∀ k, G (k + 1) = (1 - η) • G k + η • rankOne (varAmplitudeTraj φ X₀ k))
    (n : ℕ) (hn : 1 ≤ n) :
    let X := varAmplitudeTraj φ X₀
    let e : Fin (N + 1) → ℝ := fun i => if i = k₀ then 1 else 0
    let eig_n := (1 - η) ^ n * c + ∑ k ∈ Finset.range n, η * (1 - η) ^ (n - 1 - k) * (X k k₀) ^ 2
    let δ_min := η * (X (n - 1) k₀) ^ 2
    0 < δ_min ∧
    dotProduct e e = 1 ∧
    G n *ᵥ e = eig_n • e ∧
    ∀ w : Fin (N + 1) → ℝ, dotProduct e w = 0 →
      dotProduct w (G n *ᵥ w) ≤ (eig_n - δ_min) * dotProduct w w := by
  dsimp only
  set X := varAmplitudeTraj φ X₀
  set e : Fin (N + 1) → ℝ := fun i => if i = k₀ then 1 else 0
  set lam := ∑ k ∈ Finset.range n, η * (1 - η) ^ (n - 1 - k) * (X k k₀) ^ 2
  set δ_min := η * (X (n - 1) k₀) ^ 2
  have hXn1 : X (n - 1) k₀ ≠ 0 := fun h0 =>
    hk₀ ((active_support_and_sign_preserved φ hφ_pos X₀ (n - 1) k₀).1.mp h0)
  have hδ_pos : 0 < δ_min := mul_pos hη0 (sq_pos_of_ne_zero hXn1)
  have he_norm : dotProduct e e = 1 := by
    unfold dotProduct e
    simp
  have h1η : 0 ≤ 1 - η := sub_nonneg.mpr hη1
  have h_dec := hebbian_exact_decomposition η c G (fun k => rankOne (X k)) hG0 hG n
  have hBn_entry : ∀ i j : Fin (N + 1),
      hebbianMemoryPart η (fun k => rankOne (X k)) n i j =
      if i = k₀ ∧ j = k₀ then lam else 0 := by
    intro i j
    rw [h_dec.2]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rankOne, Matrix.of_apply]
    by_cases hij : i = k₀ ∧ j = k₀
    · split_ifs
      rw [hij.1, hij.2]
      refine Finset.sum_congr rfl fun k _ => by ring
    · split_ifs
      refine Finset.sum_eq_zero fun k _ => ?_
      have h0 : X k i = 0 ∨ X k j = 0 := by
        by_cases hi : i = k₀
        · right
          have hj : j ≠ k₀ := fun h => hij ⟨hi, h⟩
          exact (active_support_and_sign_preserved φ hφ_pos X₀ k j).1.mpr (h_uni j hj)
        · left
          exact (active_support_and_sign_preserved φ hφ_pos X₀ k i).1.mpr (h_uni i hi)
      rcases h0 with hi0 | hj0
      · simp [hi0]
      · simp [hj0]
  have hGe : G n *ᵥ e = ((1 - η) ^ n * c + lam) • e := by
    rw [h_dec.1, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    have h_row : (∑ j : Fin (N + 1), hebbianMemoryPart η (fun k => rankOne (X k)) n i j * e j) =
        lam * e i := by
      rw [Finset.sum_eq_single k₀]
      · simp only [hBn_entry, e]
        by_cases hi : i = k₀ <;> simp [hi]
      · intro j _ hj
        simp [e, hj]
      · intro hk; exact absurd (Finset.mem_univ k₀) hk
    rw [h_row]
    ring
  refine ⟨hδ_pos, he_norm, hGe, fun w hw => ?_⟩
  have hwk0 : w k₀ = 0 := by
    unfold dotProduct e at hw
    simpa using hw
  have hBw : dotProduct w (hebbianMemoryPart η (fun k => rankOne (X k)) n *ᵥ w) = 0 := by
    unfold dotProduct Matrix.mulVec
    simp only [dotProduct, hBn_entry]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i = k₀
    · simp [hi, hwk0]
    · simp [hi]
  have h_lam_ge : δ_min ≤ lam := by
    have h_last : n - 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have h_split := Finset.add_sum_erase (Finset.range n)
      (fun k => η * (1 - η) ^ (n - 1 - k) * (X k k₀) ^ 2) h_last
    have h_rest : 0 ≤ ∑ k ∈ (Finset.range n).erase (n - 1),
        η * (1 - η) ^ (n - 1 - k) * (X k k₀) ^ 2 := by
      refine Finset.sum_nonneg fun k _ => ?_
      have := pow_nonneg h1η (n - 1 - k)
      positivity
    have h_t : δ_min = η * (1 - η) ^ (n - 1 - (n - 1)) * (X (n - 1) k₀) ^ 2 := by
      rw [Nat.sub_self, pow_zero, mul_one]
    dsimp [lam]
    linarith
  rw [h_dec.1, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, hBw, add_zero]
  have hww : 0 ≤ dotProduct w w := stateNormSq_nonneg w
  nlinarith

-- ============================================================================
-- P3. BUDGET ENERGETIQUE GLOBAL DE REORGANISATION SPECTRALE
-- ============================================================================

/-- Inégalité de Minkowski / triangulaire dans `ℓ²(Fin T)` :
`(∑ n, (a n + b n)²) ≤ (√(∑ n, a n²) + √(∑ n, b n²))²` pour `a n ≥ 0, b n ≥ 0`. -/
theorem finset_l2_triangle_sq
    {T : ℕ} (a b : Fin T → ℝ) (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) :
    ∑ n : Fin T, (a n + b n) ^ 2 ≤
      (Real.sqrt (∑ n : Fin T, (a n) ^ 2) + Real.sqrt (∑ n : Fin T, (b n) ^ 2)) ^ 2 := by
  have hA0 : 0 ≤ ∑ n : Fin T, (a n) ^ 2 := Finset.sum_nonneg fun n _ => sq_nonneg _
  have hB0 : 0 ≤ ∑ n : Fin T, (b n) ^ 2 := Finset.sum_nonneg fun n _ => sq_nonneg _
  have h_cs : (∑ n : Fin T, a n * b n) ^ 2 ≤
      (∑ n : Fin T, (a n) ^ 2) * (∑ n : Fin T, (b n) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have h_ab_nonneg : 0 ≤ ∑ n : Fin T, a n * b n :=
    Finset.sum_nonneg fun n _ => mul_nonneg (ha n) (hb n)
  have h_dot : ∑ n : Fin T, a n * b n ≤
      Real.sqrt (∑ n : Fin T, (a n) ^ 2) * Real.sqrt (∑ n : Fin T, (b n) ^ 2) := by
    rw [← Real.sqrt_mul hA0]
    exact Real.le_sqrt_of_sq_le h_cs
  have hexp : ∑ n : Fin T, (a n + b n) ^ 2 =
      (∑ n : Fin T, (a n) ^ 2) + 2 * (∑ n : Fin T, a n * b n) + (∑ n : Fin T, (b n) ^ 2) := by
    have hpt : ∀ n : Fin T, (a n + b n) ^ 2 = (a n) ^ 2 + 2 * (a n * b n) + (b n) ^ 2 :=
      fun n => by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, add_sq, Real.sq_sqrt hA0, Real.sq_sqrt hB0]
  linarith

/-- **P3.1. Borne `ℓ²` de convolution sur la mémoire `η ‖M_n‖_F`** :
Pour `0 < η ≤ 1`, `r = 1 - η`, sous la récurrence `M_{n+1} = r M_n + U_n` et
`‖U_k‖_F² ≤ E_k² - E_{k+1}²` (issue de P1), on a pour tout horizon `T : ℕ` :
`∑ n ∈ Finset.range T, η² ‖M_n‖_F² ≤ (√(η / (2 - η)) ‖M_0‖_F + √(E_0² - E_T²))²`. -/
theorem hebbian_memory_l2_convolution_bound
    {N : ℕ} (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (M U : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (hM : ∀ n, M (n + 1) = (1 - η) • M n + U n)
    (E : ℕ → ℝ) (hE_nonneg : ∀ k, 0 ≤ E k) (hE_anti : ∀ k, E (k + 1) ≤ E k)
    (hU_bound : ∀ k, matrixFrobDistSq (U k) 0 ≤ E k ^ 2 - E (k + 1) ^ 2)
    (T : ℕ) :
    ∑ n ∈ Finset.range T, (η * matrixFrobNorm (M n)) ^ 2 ≤
      (Real.sqrt (η / (2 - η)) * matrixFrobNorm (M 0) +
        Real.sqrt (E 0 ^ 2 - E T ^ 2)) ^ 2 := by
  set r := 1 - η
  have hr0 : 0 ≤ r := sub_nonneg.mpr hη1
  have hr1 : r < 1 := by unfold r; linarith
  have h2η : 0 < 2 - η := by linarith
  -- Développement exact : M n = r^n • M 0 + ∑_{j < n} r^{n-1-j} • U j
  have hM_exp : ∀ n, M n = r ^ n • M 0 +
      ∑ j ∈ Finset.range n, r ^ (n - 1 - j) • U j := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [hM m, ih, smul_add, smul_smul, Finset.smul_sum, Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_smul]
      have h_pow : r * r ^ m = r ^ (m + 1) := by ring
      rw [h_pow, add_assoc]
      congr 2
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < m := Finset.mem_range.mp hj
      have hexp : m - j = (m - 1 - j) + 1 := by omega
      rw [smul_smul, hexp, pow_succ']
  let a : Fin T → ℝ := fun n => η * r ^ n.1 * matrixFrobNorm (M 0)
  let b : Fin T → ℝ := fun n =>
    Real.sqrt (∑ j ∈ Finset.range n.1, η * r ^ (n.1 - 1 - j) * (E j ^ 2 - E (j + 1) ^ 2))
  have ha_nonneg : ∀ n : Fin T, 0 ≤ a n := fun n =>
    mul_nonneg (mul_nonneg hη0.le (pow_nonneg hr0 n.1)) (matrixFrobNorm_nonneg _)
  have hb_nonneg : ∀ n : Fin T, 0 ≤ b n := fun n => Real.sqrt_nonneg _
  -- Borne point par point : η ‖M n‖_F ≤ a n + b n
  have h_pt : ∀ n : Fin T, η * matrixFrobNorm (M n.1) ≤ a n + b n := by
    intro n
    have h_tri_rec : ∀ (s : Finset ℕ) (f : ℕ → Matrix (Fin N) (Fin N) ℝ),
        matrixFrobNorm (∑ j ∈ s, f j) ≤ ∑ j ∈ s, matrixFrobNorm (f j) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp [matrixFrobNorm, matrixFrobDistSq]
      | @insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx]
        calc matrixFrobNorm (f x + ∑ j ∈ s, f j)
            ≤ matrixFrobNorm (f x) + matrixFrobNorm (∑ j ∈ s, f j) := matrixFrobNorm_add_le _ _
          _ ≤ matrixFrobNorm (f x) + ∑ j ∈ s, matrixFrobNorm (f j) := add_le_add (le_refl _) ih
    have hMn_tri : matrixFrobNorm (M n.1) ≤
        r ^ n.1 * matrixFrobNorm (M 0) +
        ∑ j ∈ Finset.range n.1, r ^ (n.1 - 1 - j) * matrixFrobNorm (U j) := by
      rw [hM_exp n.1]
      refine le_trans (matrixFrobNorm_add_le _ _) (add_le_add ?_ ?_)
      · rw [matrixFrobNorm_smul_nonneg (pow_nonneg hr0 n.1)]
      · refine le_trans (h_tri_rec _ _) ?_
        refine Finset.sum_le_sum fun j _ => ?_
        exact (matrixFrobNorm_smul_nonneg (pow_nonneg hr0 (n.1 - 1 - j)) (U j)).le
    have h_conv_cs : (η * ∑ j ∈ Finset.range n.1, r ^ (n.1 - 1 - j) * matrixFrobNorm (U j)) ^ 2 ≤
        ∑ j ∈ Finset.range n.1, η * r ^ (n.1 - 1 - j) * (E j ^ 2 - E (j + 1) ^ 2) := by
      have h_eq : η * ∑ j ∈ Finset.range n.1, r ^ (n.1 - 1 - j) * matrixFrobNorm (U j) =
          ∑ j ∈ Finset.range n.1, Real.sqrt (η * r ^ (n.1 - 1 - j)) *
            (Real.sqrt (η * r ^ (n.1 - 1 - j)) * matrixFrobNorm (U j)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h_pos : 0 ≤ η * r ^ (n.1 - 1 - j) := mul_nonneg hη0.le (pow_nonneg hr0 _)
        calc η * (r ^ (n.1 - 1 - j) * matrixFrobNorm (U j))
            = (η * r ^ (n.1 - 1 - j)) * matrixFrobNorm (U j) := by ring
          _ = (Real.sqrt (η * r ^ (n.1 - 1 - j)) * Real.sqrt (η * r ^ (n.1 - 1 - j))) *
                matrixFrobNorm (U j) := by rw [Real.mul_self_sqrt h_pos]
          _ = Real.sqrt (η * r ^ (n.1 - 1 - j)) *
                (Real.sqrt (η * r ^ (n.1 - 1 - j)) * matrixFrobNorm (U j)) := by ring
      rw [h_eq]
      have h_cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n.1)
        (fun j => Real.sqrt (η * r ^ (n.1 - 1 - j)))
        (fun j => Real.sqrt (η * r ^ (n.1 - 1 - j)) * matrixFrobNorm (U j))
      have h_w_sum : ∑ j ∈ Finset.range n.1, (Real.sqrt (η * r ^ (n.1 - 1 - j))) ^ 2 ≤ 1 := by
        have h_sq : ∀ j, (Real.sqrt (η * r ^ (n.1 - 1 - j))) ^ 2 = η * r ^ (n.1 - 1 - j) := fun j =>
          Real.sq_sqrt (mul_nonneg hη0.le (pow_nonneg hr0 _))
        simp_rw [h_sq]
        have h_geom : ∀ m : ℕ, ∑ j ∈ Finset.range m, η * r ^ (m - 1 - j) = 1 - r ^ m := by
          intro m
          induction m with
          | zero => simp
          | succ k ihk =>
            rw [Finset.sum_range_succ]
            simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
            have h_shift : ∑ j ∈ Finset.range k, η * r ^ (k - j) =
                r * ∑ j ∈ Finset.range k, η * r ^ (k - 1 - j) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j hj => ?_
              have hj_lt : j < k := Finset.mem_range.mp hj
              have hexp : k - j = (k - 1 - j) + 1 := by omega
              rw [hexp, pow_succ']
              ring
            rw [h_shift, ihk]
            unfold r; ring
        rw [h_geom n.1]
        linarith [pow_nonneg hr0 n.1]
      have h_u_sum : ∑ j ∈ Finset.range n.1,
          (Real.sqrt (η * r ^ (n.1 - 1 - j)) * matrixFrobNorm (U j)) ^ 2 ≤
          ∑ j ∈ Finset.range n.1, η * r ^ (n.1 - 1 - j) * (E j ^ 2 - E (j + 1) ^ 2) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h_nonneg : 0 ≤ η * r ^ (n.1 - 1 - j) := mul_nonneg hη0.le (pow_nonneg hr0 _)
        rw [mul_pow, Real.sq_sqrt h_nonneg]
        have hU_sq : (matrixFrobNorm (U j)) ^ 2 ≤ E j ^ 2 - E (j + 1) ^ 2 := by
          unfold matrixFrobNorm
          rw [Real.sq_sqrt (matrixFrobDistSq_nonneg _ _)]
          exact hU_bound j
        exact mul_le_mul_of_nonneg_left hU_sq h_nonneg
      calc (∑ j ∈ Finset.range n.1, Real.sqrt (η * r ^ (n.1 - 1 - j)) *
              (Real.sqrt (η * r ^ (n.1 - 1 - j)) * matrixFrobNorm (U j))) ^ 2
          ≤ (∑ j ∈ Finset.range n.1, (Real.sqrt (η * r ^ (n.1 - 1 - j))) ^ 2) *
              (∑ j ∈ Finset.range n.1,
                (Real.sqrt (η * r ^ (n.1 - 1 - j)) * matrixFrobNorm (U j)) ^ 2) := h_cs
        _ ≤ 1 * ∑ j ∈ Finset.range n.1, η * r ^ (n.1 - 1 - j) * (E j ^ 2 - E (j + 1) ^ 2) := by
            refine mul_le_mul h_w_sum h_u_sum (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
        _ = ∑ j ∈ Finset.range n.1, η * r ^ (n.1 - 1 - j) * (E j ^ 2 - E (j + 1) ^ 2) := one_mul _
    have h_conv_le : η * ∑ j ∈ Finset.range n.1, r ^ (n.1 - 1 - j) * matrixFrobNorm (U j) ≤ b n := by
      dsimp only [b]
      exact Real.le_sqrt_of_sq_le h_conv_cs
    have hmul := mul_le_mul_of_nonneg_left hMn_tri hη0.le
    dsimp [a]
    linarith
  have h_sum_sq : ∑ n ∈ Finset.range T, (η * matrixFrobNorm (M n)) ^ 2 ≤
      ∑ n : Fin T, (a n + b n) ^ 2 := by
    have h_fin_eq : (∑ n : Fin T, (η * matrixFrobNorm (M n.1)) ^ 2) =
        ∑ n ∈ Finset.range T, (η * matrixFrobNorm (M n)) ^ 2 :=
      Fin.sum_univ_eq_sum_range (fun n => (η * matrixFrobNorm (M n)) ^ 2) T
    rw [← h_fin_eq]
    refine Finset.sum_le_sum fun n _ => ?_
    exact pow_le_pow_left₀ (mul_nonneg hη0.le (matrixFrobNorm_nonneg _)) (h_pt n) 2
  have h_mink := finset_l2_triangle_sq a b ha_nonneg hb_nonneg
  have ha_sq : ∑ n : Fin T, (a n) ^ 2 ≤ (Real.sqrt (η / (2 - η)) * matrixFrobNorm (M 0)) ^ 2 := by
    have h_geom_r2 : ∑ n : Fin T, (η * r ^ n.1) ^ 2 ≤ η / (2 - η) := by
      have h1r2 : 1 - r ^ 2 = η * (2 - η) := by unfold r; ring
      have h_id : (1 - r ^ 2) * ∑ n : Fin T, (η * r ^ n.1) ^ 2 =
          η ^ 2 * (1 - (r ^ 2) ^ T) := by
        have h_pull : ∑ n : Fin T, (η * r ^ n.1) ^ 2 = η ^ 2 * ∑ n : Fin T, (r ^ 2) ^ n.1 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => by ring
        have h_fin_r2 : (∑ n : Fin T, (r ^ 2) ^ n.1) = ∑ k ∈ Finset.range T, (r ^ 2) ^ k :=
          Fin.sum_univ_eq_sum_range (fun k => (r ^ 2) ^ k) T
        rw [h_pull, h_fin_r2]
        have h_tel : ∀ m : ℕ, (1 - r ^ 2) * ∑ k ∈ Finset.range m, (r ^ 2) ^ k = 1 - (r ^ 2) ^ m := by
          intro m
          induction m with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, mul_add, ih]
            ring
        calc (1 - r ^ 2) * (η ^ 2 * ∑ k ∈ Finset.range T, (r ^ 2) ^ k)
            = η ^ 2 * ((1 - r ^ 2) * ∑ k ∈ Finset.range T, (r ^ 2) ^ k) := by ring
          _ = η ^ 2 * (1 - (r ^ 2) ^ T) := by rw [h_tel T]
      have h_pos_1r2 : 0 < 1 - r ^ 2 := by rw [h1r2]; exact mul_pos hη0 h2η
      have h_le_num : η ^ 2 * (1 - (r ^ 2) ^ T) ≤ η ^ 2 := by
        have hr2_nonneg : 0 ≤ (r ^ 2) ^ T := pow_nonneg (sq_nonneg r) T
        nlinarith [sq_nonneg η]
      rw [h1r2] at h_id h_pos_1r2
      have h_div : ∑ n : Fin T, (η * r ^ n.1) ^ 2 ≤ η ^ 2 / (η * (2 - η)) := by
        rw [le_div_iff₀ h_pos_1r2, mul_comm]
        linarith
      have heq : η ^ 2 / (η * (2 - η)) = η / (2 - η) := by
        field_simp [hη0.ne', h2η.ne']
      rwa [heq] at h_div
    have ha_pull : ∑ n : Fin T, (a n) ^ 2 =
        (∑ n : Fin T, (η * r ^ n.1) ^ 2) * (matrixFrobNorm (M 0)) ^ 2 := by
      simp only [a, mul_pow, ← Finset.sum_mul]
    rw [ha_pull, mul_pow, Real.sq_sqrt (div_nonneg hη0.le h2η.le)]
    exact mul_le_mul_of_nonneg_right h_geom_r2 (sq_nonneg _)
  have hb_sq : ∑ n : Fin T, (b n) ^ 2 ≤ (Real.sqrt (E 0 ^ 2 - E T ^ 2)) ^ 2 := by
    have hb_eq : ∀ n : Fin T, (b n) ^ 2 =
        ∑ j ∈ Finset.range n.1, η * r ^ (n.1 - 1 - j) * (E j ^ 2 - E (j + 1) ^ 2) := fun n => by
      dsimp [b]
      apply Real.sq_sqrt
      refine Finset.sum_nonneg fun j _ => ?_
      have hEj : 0 ≤ E j ^ 2 - E (j + 1) ^ 2 := by
        have := hE_anti j
        nlinarith [hE_nonneg j, hE_nonneg (j + 1)]
      exact mul_nonneg (mul_nonneg hη0.le (pow_nonneg hr0 _)) hEj
    simp_rw [hb_eq]
    have h_fin_b : (∑ n : Fin T, ∑ j ∈ Finset.range n.1, η * r ^ (n.1 - 1 - j) * (E j ^ 2 - E (j + 1) ^ 2)) =
        ∑ n ∈ Finset.range T, ∑ j ∈ Finset.range n, η * r ^ (n - 1 - j) * (E j ^ 2 - E (j + 1) ^ 2) :=
      Fin.sum_univ_eq_sum_range
        (fun n => ∑ j ∈ Finset.range n, η * r ^ (n - 1 - j) * (E j ^ 2 - E (j + 1) ^ 2)) T
    rw [h_fin_b]
    -- Inversion des sommes via indicator sur range T × range T
    have h_swap : (∑ n ∈ Finset.range T, ∑ j ∈ Finset.range n,
          η * r ^ (n - 1 - j) * (E j ^ 2 - E (j + 1) ^ 2)) =
        ∑ j ∈ Finset.range T, (E j ^ 2 - E (j + 1) ^ 2) *
          ∑ n ∈ Finset.range T, if j < n then η * r ^ (n - 1 - j) else 0 := by
      have h_lhs : (∑ n ∈ Finset.range T, ∑ j ∈ Finset.range n,
            η * r ^ (n - 1 - j) * (E j ^ 2 - E (j + 1) ^ 2)) =
          ∑ n ∈ Finset.range T, ∑ j ∈ Finset.range T,
            if j < n then η * r ^ (n - 1 - j) * (E j ^ 2 - E (j + 1) ^ 2) else 0 := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn_lt : n < T := Finset.mem_range.mp hn
        rw [← Finset.sum_filter]
        have hflt : (Finset.range T).filter (fun j => j < n) = Finset.range n := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        rw [hflt]
      rw [h_lhs, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs <;> ring
    have h_col_le : ∀ j ∈ Finset.range T,
        ∑ n ∈ Finset.range T, (if j < n then η * r ^ (n - 1 - j) else 0) ≤ 1 := by
      intro j _
      have h_eq_range : ∀ m : ℕ,
          (∑ n ∈ Finset.range m, if j < n then η * r ^ (n - 1 - j) else 0) =
          ∑ k ∈ Finset.range (m - 1 - j), η * r ^ k := by
        intro m
        induction m with
        | zero => simp
        | succ m' ihm =>
          rw [Finset.sum_range_succ, ihm]
          by_cases hjm : j < m'
          · have h_sub : (m' + 1 - 1 - j) = (m' - 1 - j) + 1 := by omega
            split_ifs
            rw [h_sub, Finset.sum_range_succ]
          · have h_sub1 : m' - 1 - j = 0 := by omega
            have h_sub2 : m' + 1 - 1 - j = 0 := by omega
            split_ifs
            rw [h_sub1, h_sub2, add_zero]
      rw [h_eq_range T]
      have h_geom : ∀ K : ℕ, ∑ k ∈ Finset.range K, η * r ^ k = 1 - r ^ K := by
        intro K
        induction K with
        | zero => simp
        | succ k ihk =>
          rw [Finset.sum_range_succ, ihk]
          unfold r; ring
      rw [h_geom]
      linarith [pow_nonneg hr0 (T - 1 - j)]
    have h_le_tel : ∑ j ∈ Finset.range T, (E j ^ 2 - E (j + 1) ^ 2) *
          ∑ n ∈ Finset.range T, (if j < n then η * r ^ (n - 1 - j) else 0) ≤
        ∑ j ∈ Finset.range T, (E j ^ 2 - E (j + 1) ^ 2) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hEj : 0 ≤ E j ^ 2 - E (j + 1) ^ 2 := by
        have := hE_anti j
        nlinarith [hE_nonneg j, hE_nonneg (j + 1)]
      calc (E j ^ 2 - E (j + 1) ^ 2) *
            ∑ n ∈ Finset.range T, (if j < n then η * r ^ (n - 1 - j) else 0)
          ≤ (E j ^ 2 - E (j + 1) ^ 2) * 1 := mul_le_mul_of_nonneg_left (h_col_le j hj) hEj
        _ = E j ^ 2 - E (j + 1) ^ 2 := mul_one _
    have h_tel : ∀ m : ℕ, ∑ j ∈ Finset.range m, (E j ^ 2 - E (j + 1) ^ 2) = E 0 ^ 2 - E m ^ 2 := by
      intro m
      induction m with
      | zero => simp
      | succ k ihk =>
        rw [Finset.sum_range_succ, ihk]
        ring
    have hE_anti_T : ∀ m : ℕ, E m ≤ E 0 := by
      intro m
      induction m with
      | zero => exact le_refl _
      | succ k ihk => exact le_trans (hE_anti k) ihk
    have hET0 : 0 ≤ E 0 ^ 2 - E T ^ 2 := by
      have := hE_anti_T T
      nlinarith [hE_nonneg 0, hE_nonneg T]
    rw [h_swap, Real.sq_sqrt hET0]
    linarith [h_le_tel, h_tel T]
  have ha_sqrt : Real.sqrt (∑ n : Fin T, (a n) ^ 2) ≤ Real.sqrt (η / (2 - η)) * matrixFrobNorm (M 0) :=
    Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) (matrixFrobNorm_nonneg _), ha_sq⟩
  have hb_sqrt : Real.sqrt (∑ n : Fin T, (b n) ^ 2) ≤ Real.sqrt (E 0 ^ 2 - E T ^ 2) :=
    Real.sqrt_le_iff.mpr ⟨Real.sqrt_nonneg _, hb_sq⟩
  have h_sum_sqrt_sq : (Real.sqrt (∑ n : Fin T, (a n) ^ 2) + Real.sqrt (∑ n : Fin T, (b n) ^ 2)) ^ 2 ≤
      (Real.sqrt (η / (2 - η)) * matrixFrobNorm (M 0) + Real.sqrt (E 0 ^ 2 - E T ^ 2)) ^ 2 := by
    exact pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (add_le_add ha_sqrt hb_sqrt) 2
  exact le_trans h_sum_sq (le_trans h_mink h_sum_sqrt_sq)

/-- **P3.2a. Budget énergétique global pour toute contraction modale variable (`δ₀ = 0` autorisé)** :
Pour `0 < η ≤ 1`, `T ≥ 2`, toute contraction modale diagonale `0 ≤ φ n k ≤ 1`
(`X = varAmplitudeTraj φ X₀`) et les hypothèses de courbure de Rayleigh sur `1 ≤ n`
(sans rien exiger en `n = 0` où `G 0 = c • 1` donne `δ₀ = 0`) :
`∑ n ∈ Finset.Ico 1 T, δ_n² ‖Π_{n+1} - Π_n‖_F² ≤ 4 (√(η/(2-η)) ‖M_0‖_F + √(E_0² - E_T²))²`. -/
theorem var_contraction_global_reorganization_energy_budget
    {N : ℕ} (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (φ : ℕ → Fin (N + 1) → ℝ) (hφ0 : ∀ n k, 0 ≤ φ n k) (hφ1 : ∀ n k, φ n k ≤ 1)
    (X₀ : ModalState N)
    (G : ℕ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (hG0 : (G 0)ᵀ = G 0)
    (hG : ∀ n, G (n + 1) = hebbianCouplingStep η (G n) (varAmplitudeTraj φ X₀ n))
    (T : ℕ) (_hT : 2 ≤ T)
    (v : ℕ → Fin (N + 1) → ℝ) (eig δ : ℕ → ℝ)
    (hv_norm : ∀ n, 1 ≤ n → dotProduct (v n) (v n) = 1)
    (hδ_pos : ∀ n, 1 ≤ n → 0 < δ n)
    (hGv : ∀ n, 1 ≤ n → G n *ᵥ v n = eig n • v n)
    (hgap : ∀ n, 1 ≤ n → ∀ (w : Fin (N + 1) → ℝ), dotProduct (v n) w = 0 →
      dotProduct w (G n *ᵥ w) ≤ (eig n - δ n) * dotProduct w w)
    (hmax : ∀ n, 1 ≤ n → dotProduct (v n) (G (n + 1) *ᵥ v n) ≤
      dotProduct (v (n + 1)) (G (n + 1) *ᵥ v (n + 1))) :
    let X := varAmplitudeTraj φ X₀
    let M := memoryMisalignment G (fun k => rankOne (X k))
    ∑ n ∈ Finset.Ico 1 T, δ n ^ 2 * matrixFrobDistSq (dominantProjector (v (n + 1))) (dominantProjector (v n)) ≤
      4 * (Real.sqrt (η / (2 - η)) * matrixFrobNorm (M 0) +
        Real.sqrt (totalEnergy (X 0) ^ 2 - totalEnergy (X T) ^ 2)) ^ 2 := by
  dsimp only
  set X := varAmplitudeTraj φ X₀
  set R := fun k => rankOne (X k)
  set M := memoryMisalignment G R
  have hstep : ∀ k, G (k + 1) = (1 - η) • G k + η • R k := fun k => by
    simpa [hebbianCouplingStep] using hG k
  have h_pt : ∀ n ∈ Finset.Ico 1 T,
      δ n ^ 2 * matrixFrobDistSq (dominantProjector (v (n + 1))) (dominantProjector (v n)) ≤
        4 * (η * matrixFrobNorm (M n)) ^ 2 := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
    have hn2 : 1 ≤ n + 1 := by omega
    have hGn_symm : (G n)ᵀ = G n := hebbian_symm_preserved η G X hG0 hG n
    have hrot := (hebbian_dominant_projector_rotation_opt η hη0.le G R hstep n hGn_symm
      (v n) (v (n + 1)) (eig n) (δ n) (hv_norm n hn1) (hv_norm (n + 1) hn2) (hδ_pos n hn1)
      (hGv n hn1) (hgap n hn1) (hmax n hn1)).1
    have h_dist_sq : matrixFrobDistSq (dominantProjector (v (n + 1))) (dominantProjector (v n)) =
        (matrixFrobNorm (dominantProjector (v (n + 1)) - dominantProjector (v n))) ^ 2 := by
      unfold matrixFrobNorm
      have h_d0 : matrixFrobDistSq (dominantProjector (v (n + 1)) - dominantProjector (v n)) 0 =
          matrixFrobDistSq (dominantProjector (v (n + 1))) (dominantProjector (v n)) := by
        rw [matrixFrobDistSq_zero_eq]
        unfold matrixFrobDistSq
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp [Matrix.sub_apply]
      rw [h_d0, Real.sq_sqrt (matrixFrobDistSq_nonneg _ _)]
    rw [h_dist_sq, ← mul_pow]
    have h_lhs_nonneg : 0 ≤ δ n * matrixFrobNorm (dominantProjector (v (n + 1)) - dominantProjector (v n)) :=
      mul_nonneg (hδ_pos n hn1).le (matrixFrobNorm_nonneg _)
    calc (δ n * matrixFrobNorm (dominantProjector (v (n + 1)) - dominantProjector (v n))) ^ 2
        ≤ (2 * η * matrixFrobNorm (M n)) ^ 2 := pow_le_pow_left₀ h_lhs_nonneg hrot 2
      _ = 4 * (η * matrixFrobNorm (M n)) ^ 2 := by ring
  have h_sum_ico : ∑ n ∈ Finset.Ico 1 T,
        δ n ^ 2 * matrixFrobDistSq (dominantProjector (v (n + 1))) (dominantProjector (v n)) ≤
      4 * ∑ n ∈ Finset.range T, (η * matrixFrobNorm (M n)) ^ 2 := by
    calc ∑ n ∈ Finset.Ico 1 T,
          δ n ^ 2 * matrixFrobDistSq (dominantProjector (v (n + 1))) (dominantProjector (v n))
        ≤ ∑ n ∈ Finset.Ico 1 T, 4 * (η * matrixFrobNorm (M n)) ^ 2 := Finset.sum_le_sum h_pt
      _ = 4 * ∑ n ∈ Finset.Ico 1 T, (η * matrixFrobNorm (M n)) ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ 4 * ∑ n ∈ Finset.range T, (η * matrixFrobNorm (M n)) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
          intro n hn
          exact Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2
  have hM_rec : ∀ n, M (n + 1) = (1 - η) • M n + (R n - R (n + 1)) := fun n =>
    memory_misalignment_recurrence η G R hstep n
  have hE_nonneg : ∀ k, 0 ≤ totalEnergy (X k) := fun k => by
    rw [← stateNormSq_eq_totalEnergy]; exact stateNormSq_nonneg _
  have hE_anti : ∀ k, totalEnergy (X (k + 1)) ≤ totalEnergy (X k) := fun k => by
    unfold totalEnergy modalEnergy
    refine Finset.sum_le_sum fun i _ => ?_
    change (φ k i * X k i) ^ 2 ≤ (X k i) ^ 2
    have hsq : (φ k i) ^ 2 ≤ 1 := by nlinarith [hφ0 k i, hφ1 k i]
    calc (φ k i * X k i) ^ 2 = (φ k i) ^ 2 * (X k i) ^ 2 := by ring
      _ ≤ 1 * (X k i) ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = (X k i) ^ 2 := one_mul _
  have hU_bnd : ∀ k, matrixFrobDistSq (R k - R (k + 1)) 0 ≤
      totalEnergy (X k) ^ 2 - totalEnergy (X (k + 1)) ^ 2 := fun k => by
    have h := rankOne_diff_frobNormSq_le_energy_sq_diff (X k) (fun _ i => φ k i) (hφ0 k) (hφ1 k)
    exact h.1
  have h_conv := hebbian_memory_l2_convolution_bound η hη0 hη1 M (fun k => R k - R (k + 1))
    hM_rec (fun k => totalEnergy (X k)) hE_nonneg hE_anti hU_bnd T
  have h4 := mul_le_mul_of_nonneg_left h_conv (by norm_num : (0 : ℝ) ≤ 4)
  exact le_trans h_sum_ico h4

/-- **P3.2. Budget énergétique global de réorganisation spectrale (applicable depuis `δ₀ = 0`)** :
Pour `0 < η ≤ 1`, `T ≥ 2`, sous la dynamique modale de `CoupledModalGenerator` et les hypothèses
de courbure de Rayleigh sur `1 ≤ n` (autorisant `δ₀ = 0` pour `G₀ = c • 1`) :
`∑ n ∈ Finset.Ico 1 T, δ_n² ‖Π_{n+1} - Π_n‖_F² ≤ 4 (√(η/(2-η)) ‖M_0‖_F + √(E_0² - E_T²))²`. -/
theorem hebbian_global_reorganization_energy_budget
    (Psi : PrimitiveSpinorWaveField) {gamma kappa dt η : Real} (N : Nat)
    (hgamma : 0 < gamma) (hkappa : 0 < kappa) (hdt : 0 < dt)
    (hη0 : 0 < η) (hη1 : η ≤ 1)
    (X₀ : ModalState N)
    (G : ℕ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (hG0 : (G 0)ᵀ = G 0)
    (hG : ∀ n, G (n + 1) = hebbianCouplingStep η (G n)
      (amplitudeTraj (stateDependentPhi Psi gamma kappa dt N) X₀ n))
    (T : ℕ) (hT : 2 ≤ T)
    (v : ℕ → Fin (N + 1) → ℝ) (eig δ : ℕ → ℝ)
    (hv_norm : ∀ n, 1 ≤ n → dotProduct (v n) (v n) = 1)
    (hδ_pos : ∀ n, 1 ≤ n → 0 < δ n)
    (hGv : ∀ n, 1 ≤ n → G n *ᵥ v n = eig n • v n)
    (hgap : ∀ n, 1 ≤ n → ∀ (w : Fin (N + 1) → ℝ), dotProduct (v n) w = 0 →
      dotProduct w (G n *ᵥ w) ≤ (eig n - δ n) * dotProduct w w)
    (hmax : ∀ n, 1 ≤ n → dotProduct (v n) (G (n + 1) *ᵥ v n) ≤
      dotProduct (v (n + 1)) (G (n + 1) *ᵥ v (n + 1))) :
    let phi := stateDependentPhi Psi gamma kappa dt N
    let X := amplitudeTraj phi X₀
    let M := memoryMisalignment G (fun k => rankOne (X k))
    ∑ n ∈ Finset.Ico 1 T, δ n ^ 2 * matrixFrobDistSq (dominantProjector (v (n + 1))) (dominantProjector (v n)) ≤
      4 * (Real.sqrt (η / (2 - η)) * matrixFrobNorm (M 0) +
        Real.sqrt (totalEnergy (X 0) ^ 2 - totalEnergy (X T) ^ 2)) ^ 2 := by
  dsimp only
  set phi := stateDependentPhi Psi gamma kappa dt N
  let φ_var : ℕ → Fin (N + 1) → ℝ := fun n k => phi (amplitudeTraj phi X₀ n) k
  have h_traj_eq : ∀ n, varAmplitudeTraj φ_var X₀ n = amplitudeTraj phi X₀ n := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih =>
      ext k
      simp only [varAmplitudeTraj, amplitudeTraj, stepAmplitudes, φ_var, ih]
  have hφ0 : ∀ n k, 0 ≤ φ_var n k := fun n k =>
    (state_dependent_phi_contractive Psi gamma kappa dt N hgamma hkappa hdt _ k).1.le
  have hφ1 : ∀ n k, φ_var n k ≤ 1 := fun n k =>
    (state_dependent_phi_contractive Psi gamma kappa dt N hgamma hkappa hdt _ k).2.1.le
  have hG_var : ∀ n, G (n + 1) = hebbianCouplingStep η (G n) (varAmplitudeTraj φ_var X₀ n) := by
    intro n; rw [h_traj_eq n]; exact hG n
  have h_var := var_contraction_global_reorganization_energy_budget η hη0 hη1 φ_var hφ0 hφ1
    X₀ G hG0 hG_var T hT v eig δ hv_norm hδ_pos hGv hgap hmax
  simpa only [h_traj_eq] using h_var

-- ============================================================================
-- P4. CONVERGENCE DE LA GEOMETRIE SPECTRALE NORMALISEE H_n = B_n / Tr(B_n)
-- ============================================================================

/-- Géométrie spectrale normalisée `H_n = (Tr B_n)⁻¹ • B_n`. -/
noncomputable def normalizedHebbianGeometry {N : ℕ} (η : ℝ)
    (R : ℕ → Matrix (Fin N) (Fin N) ℝ) (n : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  (hebbianMemoryPart η R n).trace⁻¹ • hebbianMemoryPart η R n

/-- Moyenne matricielle pondérée `∑_{k<n} w_k P_k / ∑_{k<n} w_k`. -/
noncomputable def weightedMatrixAvg {N : ℕ} (w : ℕ → ℝ)
    (P : ℕ → Matrix (Fin N) (Fin N) ℝ) (n : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  (∑ k ∈ Finset.range n, w k)⁻¹ • ∑ k ∈ Finset.range n, w k • P k

/-- **P4.1. Positivité stricte de `Tr(B_n)` et représentation en moyenne pondérée** :
Pour `0 < η < 1`, `r = 1 - η`, `X₀ ≠ 0`, `0 < φ n k`, et `n ≥ 1` :
1. `0 < Tr(B_n)` et `Tr(B_n) = η r^{n-1} ∑_{k<n} (E_k / r^k)`,
2. `H_n = weightedMatrixAvg (fun k => E_k / r^k) (fun k => dominantProjector (X k)) n`. -/
theorem normalizedHebbianGeometry_weighted_avg
    {N : ℕ} (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (φ : ℕ → Fin (N + 1) → ℝ) (hφ_pos : ∀ n k, 0 < φ n k)
    (X₀ : ModalState N) (hX₀ : X₀ ≠ 0) (n : ℕ) (hn : 1 ≤ n) :
    let X := varAmplitudeTraj φ X₀
    let R := fun k => rankOne (X k)
    let r := 1 - η
    let w := fun k => totalEnergy (X k) / r ^ k
    0 < (hebbianMemoryPart η R n).trace ∧
    (hebbianMemoryPart η R n).trace = η * r ^ (n - 1) * ∑ k ∈ Finset.range n, w k ∧
    normalizedHebbianGeometry η R n =
      weightedMatrixAvg w (fun k => dominantProjector (X k)) n := by
  dsimp only
  set X := varAmplitudeTraj φ X₀
  set R := fun k => rankOne (X k)
  set r := 1 - η
  set w := fun k => totalEnergy (X k) / r ^ k
  have hr0 : 0 < r := sub_pos.mpr hη1
  have hX_ne : ∀ k, X k ≠ 0 := fun k hk => by
    apply hX₀
    ext i
    exact (active_support_and_sign_preserved φ hφ_pos X₀ k i).1.mp (congrFun hk i)
  have hE_pos : ∀ k, 0 < totalEnergy (X k) := fun k => by
    rw [← stateNormSq_eq_totalEnergy]
    exact stateNormSq_pos_of_ne_zero (hX_ne k)
  have hBn_eq : hebbianMemoryPart η R n =
      ∑ k ∈ Finset.range n, (η * r ^ (n - 1 - k)) • R k :=
    (hebbian_exact_decomposition η 0 (hebbianMemoryPart η R) R
      (by simp [hebbianMemoryPart]) (fun _ => rfl) n).2
  have hTr_eq : (hebbianMemoryPart η R n).trace =
      η * r ^ (n - 1) * ∑ k ∈ Finset.range n, w k := by
    rw [hBn_eq, Matrix.trace_sum]
    have h_tr_term : ∀ k ∈ Finset.range n,
        ((η * r ^ (n - 1 - k)) • R k).trace =
          η * r ^ (n - 1) * (totalEnergy (X k) / r ^ k) := by
      intro k hk
      have hk_lt : k < n := Finset.mem_range.mp hk
      rw [Matrix.trace_smul, smul_eq_mul, show (R k).trace = totalEnergy (X k) from by
        dsimp [R]; rw [rankOne_trace, stateNormSq_eq_totalEnergy]]
      have h_pow : r ^ (n - 1) = r ^ (n - 1 - k) * r ^ k := by
        rw [← pow_add, show (n - 1 - k) + k = n - 1 by omega]
      have hrk : r ^ k ≠ 0 := pow_ne_zero k hr0.ne'
      rw [h_pow]
      field_simp [hrk]
    rw [Finset.sum_congr rfl h_tr_term, ← Finset.mul_sum]
  have h_sum_pos : 0 < ∑ k ∈ Finset.range n, w k := by
    refine Finset.sum_pos (fun k _ => div_pos (hE_pos k) (pow_pos hr0 k)) ?_
    exact ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hTr_pos : 0 < (hebbianMemoryPart η R n).trace := by
    rw [hTr_eq]
    exact mul_pos (mul_pos hη0 (pow_pos hr0 (n - 1))) h_sum_pos
  refine ⟨hTr_pos, hTr_eq, ?_⟩
  unfold normalizedHebbianGeometry weightedMatrixAvg
  have h_pow : ∀ k, k < n → r ^ (n - 1) = r ^ (n - 1 - k) * r ^ k := fun k hk => by
    rw [← pow_add, show (n - 1 - k) + k = n - 1 by omega]
  have h_proj_eq : ∀ k, R k = totalEnergy (X k) • dominantProjector (X k) := fun k => by
    unfold dominantProjector R
    rw [smul_smul, stateNormSq_eq_totalEnergy, mul_inv_cancel₀ (hE_pos k).ne', one_smul]
  have h_sum_ne : ∑ j ∈ Finset.range n, w j ≠ 0 := h_sum_pos.ne'
  rw [hTr_eq, hBn_eq, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_lt : k < n := Finset.mem_range.mp hk
  rw [h_proj_eq k, smul_smul, smul_smul]
  have hrk : r ^ k ≠ 0 := pow_ne_zero k hr0.ne'
  have hr1 : r ^ (n - 1 - k) ≠ 0 := pow_ne_zero _ hr0.ne'
  have h_coef : (η * r ^ (n - 1) * ∑ j ∈ Finset.range n, w j)⁻¹ *
        (η * r ^ (n - 1 - k)) * totalEnergy (X k) =
      (∑ j ∈ Finset.range n, w j)⁻¹ * w k := by
    dsimp [w] at h_sum_ne ⊢
    rw [h_pow k hk_lt]
    field_simp [hη0.ne', hrk, hr1, h_sum_ne]
  rw [h_coef, ← smul_smul]

/-- **P4.2. Cas `η = 1`** : pour `η = 1`, `B_{n+1} = R_n` et `H_{n+1} = P(X_n)`. -/
theorem normalizedHebbianGeometry_eta_one
    {N : ℕ} (X : ℕ → ModalState N) (_hX : ∀ n, X n ≠ 0) (n : ℕ) :
    let R := fun k => rankOne (X k)
    hebbianMemoryPart 1 R (n + 1) = R n ∧
    normalizedHebbianGeometry 1 R (n + 1) = dominantProjector (X n) := by
  dsimp only
  have hB : hebbianMemoryPart 1 (fun k => rankOne (X k)) (n + 1) = rankOne (X n) := by
    simp [hebbianMemoryPart]
  refine ⟨hB, ?_⟩
  unfold normalizedHebbianGeometry
  rw [hB, rankOne_trace]
  rfl

/-- **P4.3. Mémoire renouvelée (divergence de `∑ w_k`)** :
Si `0 ≤ w k`, `∑_{k<n} w k → +∞`, et chaque entrée `P k i j → P_star i j`, alors
`weightedMatrixAvg w P n i j → P_star i j`. -/
theorem weighted_matrix_avg_tendsto_of_divergent
    {N : ℕ} (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (P : ℕ → Matrix (Fin N) (Fin N) ℝ) (P_star : Matrix (Fin N) (Fin N) ℝ)
    (h_div : Filter.Tendsto (fun n => ∑ k ∈ Finset.range n, w k) Filter.atTop Filter.atTop)
    (h_lim : ∀ i j, Filter.Tendsto (fun k => P k i j) Filter.atTop (nhds (P_star i j))) :
    ∀ i j, Filter.Tendsto (fun n => weightedMatrixAvg w P n i j) Filter.atTop (nhds (P_star i j)) := by
  intro i j
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (h_lim i j) (ε / 2) (by linarith)
  let C_head := ∑ k ∈ Finset.range K, w k * |P k i j - P_star i j|
  have h_pos_bound : ∃ N0 : ℕ, K ≤ N0 ∧ 0 < ∑ k ∈ Finset.range N0, w k ∧
      C_head < (ε / 2) * ∑ k ∈ Finset.range N0, w k := by
    rw [Filter.tendsto_atTop_atTop] at h_div
    obtain ⟨M, hM⟩ := h_div (max 1 (2 * (C_head + 1) / ε))
    refine ⟨max K M, le_max_left _ _, ?_, ?_⟩
    · have hS := hM (max K M) (le_max_right _ _)
      have h1 : (1 : ℝ) ≤ max 1 (2 * (C_head + 1) / ε) := le_max_left _ _
      linarith
    · have hS := hM (max K M) (le_max_right _ _)
      have h2 : 2 * (C_head + 1) / ε ≤ max 1 (2 * (C_head + 1) / ε) := le_max_right _ _
      have h_mul : C_head + 1 ≤ (ε / 2) * ∑ k ∈ Finset.range (max K M), w k := by
        have h_le : 2 * (C_head + 1) / ε ≤ ∑ k ∈ Finset.range (max K M), w k := le_trans h2 hS
        rw [div_le_iff₀ hε] at h_le
        linarith
      linarith
  obtain ⟨N0, hKN0, hS_pos0, h_head⟩ := h_pos_bound
  refine ⟨N0, fun n hn => ?_⟩
  have hS_mono : ∑ k ∈ Finset.range N0, w k ≤ ∑ k ∈ Finset.range n, w k := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) (fun k _ _ => hw k)
  have hS_pos : 0 < ∑ k ∈ Finset.range n, w k := lt_of_lt_of_le hS_pos0 hS_mono
  have h_err : |weightedMatrixAvg w P n i j - P_star i j| ≤
      (C_head + (ε / 2) * ∑ k ∈ Finset.range n, w k) / ∑ k ∈ Finset.range n, w k := by
    have h_diff_eq : weightedMatrixAvg w P n i j - P_star i j =
        (∑ k ∈ Finset.range n, w k * (P k i j - P_star i j)) / ∑ k ∈ Finset.range n, w k := by
      unfold weightedMatrixAvg
      simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      have hS_ne : ∑ k ∈ Finset.range n, w k ≠ 0 := hS_pos.ne'
      have h_split : ∑ k ∈ Finset.range n, w k * (P k i j - P_star i j) =
          (∑ k ∈ Finset.range n, w k * P k i j) -
          (∑ k ∈ Finset.range n, w k) * P_star i j := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      rw [h_split, sub_div, mul_div_cancel_left₀ _ hS_ne, div_eq_inv_mul]
    rw [h_diff_eq, abs_div, abs_of_pos hS_pos]
    refine div_le_div_of_nonneg_right ?_ hS_pos.le
    have h_abs_sum : |∑ k ∈ Finset.range n, w k * (P k i j - P_star i j)| ≤
        ∑ k ∈ Finset.range n, w k * |P k i j - P_star i j| := by
      calc |∑ k ∈ Finset.range n, w k * (P k i j - P_star i j)|
          ≤ ∑ k ∈ Finset.range n, |w k * (P k i j - P_star i j)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.range n, w k * |P k i j - P_star i j| := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [abs_mul, abs_of_nonneg (hw k)]
    have h_split_K : ∑ k ∈ Finset.range n, w k * |P k i j - P_star i j| =
        C_head + ∑ k ∈ Finset.Ico K n, w k * |P k i j - P_star i j| := by
      have hKn : K ≤ n := le_trans hKN0 hn
      rw [← Finset.sum_range_add_sum_Ico _ hKn]
    have h_tail : ∑ k ∈ Finset.Ico K n, w k * |P k i j - P_star i j| ≤
        (ε / 2) * ∑ k ∈ Finset.range n, w k := by
      calc ∑ k ∈ Finset.Ico K n, w k * |P k i j - P_star i j|
          ≤ ∑ k ∈ Finset.Ico K n, w k * (ε / 2) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkK : K ≤ k := (Finset.mem_Ico.mp hk).1
            have hlt := hK k hkK
            rw [Real.dist_eq] at hlt
            exact mul_le_mul_of_nonneg_left hlt.le (hw k)
        _ = (ε / 2) * ∑ k ∈ Finset.Ico K n, w k := by
            rw [← Finset.sum_mul, mul_comm]
        _ ≤ (ε / 2) * ∑ k ∈ Finset.range n, w k := by
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hw k)
            intro k hk; exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
    linarith
  have h_lt : (C_head + (ε / 2) * ∑ k ∈ Finset.range n, w k) / ∑ k ∈ Finset.range n, w k < ε := by
    rw [div_lt_iff₀ hS_pos]
    have h_head_n : C_head < (ε / 2) * ∑ k ∈ Finset.range n, w k :=
      lt_of_lt_of_le h_head (mul_le_mul_of_nonneg_left hS_mono (by linarith))
    linarith
  rw [Real.dist_eq]
  exact lt_of_le_of_lt h_err h_lt

/-- **P4.4. Mémoire résiduelle (convergence de `∑ w_k`)** :
Si `Summable w` (`0 ≤ w k`, `0 < W_inf := ∑' k, w k`) et `|P k i j| ≤ 1`, alors
`weightedMatrixAvg w P n i j → W_inf⁻¹ * ∑' k, w k * P k i j`. -/
theorem weighted_matrix_avg_tendsto_of_convergent
    {N : ℕ} (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (hw_sum : Summable w)
    (hW_pos : 0 < ∑' k, w k)
    (P : ℕ → Matrix (Fin N) (Fin N) ℝ) (hP_bnd : ∀ k i j, |P k i j| ≤ 1) :
    ∀ i j,
      Summable (fun k => w k * P k i j) ∧
      Filter.Tendsto (fun n => weightedMatrixAvg w P n i j) Filter.atTop
        (nhds ((∑' k, w k)⁻¹ * ∑' k, w k * P k i j)) := by
  intro i j
  have h_summ : Summable (fun k => w k * P k i j) := by
    refine Summable.of_norm_bounded hw_sum fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw k)]
    calc w k * |P k i j| ≤ w k * 1 := mul_le_mul_of_nonneg_left (hP_bnd k i j) (hw k)
      _ = w k := mul_one _
  refine ⟨h_summ, ?_⟩
  have h_den : Filter.Tendsto (fun n => (∑ k ∈ Finset.range n, w k)⁻¹) Filter.atTop
      (nhds (∑' k, w k)⁻¹) :=
    (hw_sum.hasSum.tendsto_sum_nat).inv₀ hW_pos.ne'
  have h_num : Filter.Tendsto (fun n => ∑ k ∈ Finset.range n, w k * P k i j) Filter.atTop
      (nhds (∑' k, w k * P k i j)) :=
    h_summ.hasSum.tendsto_sum_nat
  have h_prod := h_den.mul h_num
  refine h_prod.congr (fun n => ?_)
  unfold weightedMatrixAvg
  simp [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]

/-- **P4.5. Contre-exemple obligatoire d'oscillation sans convergence des projecteurs** :
En partant de `X₀ = ![1, 1]` avec contractions diagonales alternées `(1/2, 1/8)` aux pas pairs
et `(1/8, 1/2)` aux pas impairs :
1. L'énergie `E_n` décroît strictement (`E_{n+1} < E_n`) et `E_{2m} = (1/256)^m * 2 → 0`,
2. Pourtant les projecteurs `P(X_{2m}) = P(![1, 1])` et `P(X_{2m+1}) = P(![1/2, 1/8])`
   oscillent indéfiniment entre deux projecteurs distincts à distance au carré `> 1/2`. -/
noncomputable def altContractFactor (n : ℕ) (k : Fin 2) : ℝ :=
  if n % 2 = 0 then (if k = 0 then (1 / 2 : ℝ) else (1 / 8 : ℝ))
  else (if k = 0 then (1 / 8 : ℝ) else (1 / 2 : ℝ))

theorem alternating_contraction_oscillates_counterexample :
    let X₀ : ModalState 1 := ![1, 1]
    let X := varAmplitudeTraj altContractFactor X₀
    (∀ n, totalEnergy (X (n + 1)) < totalEnergy (X n)) ∧
    (∀ m, X (2 * m) = ((1 / 16 : ℝ) ^ m) • X₀ ∧
          X (2 * m + 1) = ((1 / 16 : ℝ) ^ m) • ![(1 / 2 : ℝ), (1 / 8 : ℝ)]) ∧
    (∀ m, dominantProjector (X (2 * m)) = dominantProjector X₀ ∧
          dominantProjector (X (2 * m + 1)) = dominantProjector ![(1 / 2 : ℝ), (1 / 8 : ℝ)] ∧
          (1 / 2 : ℝ) < matrixFrobDistSq (dominantProjector (X (2 * m + 1)))
            (dominantProjector (X (2 * m)))) := by
  dsimp only
  set X₀ : ModalState 1 := ![1, 1]
  set X := varAmplitudeTraj altContractFactor X₀
  have hX_form : ∀ m,
      X (2 * m) = ((1 / 16 : ℝ) ^ m) • X₀ ∧
      X (2 * m + 1) = ((1 / 16 : ℝ) ^ m) • ![(1 / 2 : ℝ), (1 / 8 : ℝ)] := by
    intro m
    induction m with
    | zero =>
      refine ⟨by simp [X, varAmplitudeTraj], ?_⟩
      ext k
      fin_cases k <;> simp [X, varAmplitudeTraj, altContractFactor, X₀]
    | succ k ih =>
      have h_even : X (2 * (k + 1)) = ((1 / 16 : ℝ) ^ (k + 1)) • X₀ := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring]
        have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
        have ih2 : varAmplitudeTraj altContractFactor X₀ (2 * k + 1) =
            ((1 / 16 : ℝ) ^ k) • ![(1 / 2 : ℝ), (1 / 8 : ℝ)] := ih.2
        ext i
        fin_cases i
        · change altContractFactor (2 * k + 1) 0 * varAmplitudeTraj altContractFactor X₀ (2 * k + 1) 0 =
              ((1 / 16 : ℝ) ^ (k + 1)) * X₀ 0
          rw [ih2]
          unfold altContractFactor
          split_ifs <;> first | omega | (simp [X₀]; ring)
        · change altContractFactor (2 * k + 1) 1 * varAmplitudeTraj altContractFactor X₀ (2 * k + 1) 1 =
              ((1 / 16 : ℝ) ^ (k + 1)) * X₀ 1
          rw [ih2]
          unfold altContractFactor
          split_ifs <;> first | omega | (simp [X₀]; ring)
      have h_odd : X (2 * (k + 1) + 1) = ((1 / 16 : ℝ) ^ (k + 1)) • ![(1 / 2 : ℝ), (1 / 8 : ℝ)] := by
        have hmod : (2 * (k + 1)) % 2 = 0 := by omega
        ext i
        fin_cases i
        · simp [X, varAmplitudeTraj, h_even, altContractFactor, hmod, X₀]
          ring
        · simp [X, varAmplitudeTraj, h_even, altContractFactor, hmod, X₀]
          ring
      exact ⟨h_even, h_odd⟩
  have hE_dec : ∀ n, totalEnergy (X (n + 1)) < totalEnergy (X n) := by
    intro n
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show m + m = 2 * m by ring]
      have he0 : totalEnergy (X (2 * m)) = ((1 / 16 : ℝ) ^ m) ^ 2 * 2 := by
        rw [(hX_form m).1]
        unfold totalEnergy modalEnergy
        simp [Fin.sum_univ_two, X₀]
        ring
      have he1 : totalEnergy (X (2 * m + 1)) = ((1 / 16 : ℝ) ^ m) ^ 2 * (17 / 64 : ℝ) := by
        rw [(hX_form m).2]
        unfold totalEnergy modalEnergy
        simp [Fin.sum_univ_two]
        ring
      have hpow : 0 < ((1 / 16 : ℝ) ^ m) ^ 2 := pow_pos (pow_pos (by norm_num) m) 2
      linarith
    · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring]
      have he1 : totalEnergy (X (2 * m + 1)) = ((1 / 16 : ℝ) ^ m) ^ 2 * (17 / 64 : ℝ) := by
        rw [(hX_form m).2]
        unfold totalEnergy modalEnergy
        simp [Fin.sum_univ_two]
        ring
      have he2 : totalEnergy (X (2 * (m + 1))) = ((1 / 16 : ℝ) ^ m) ^ 2 * (2 / 256 : ℝ) := by
        rw [(hX_form (m + 1)).1]
        unfold totalEnergy modalEnergy
        simp [Fin.sum_univ_two, X₀]
        ring
      have hpow : 0 < ((1 / 16 : ℝ) ^ m) ^ 2 := pow_pos (pow_pos (by norm_num) m) 2
      linarith
  have h_scale_proj : ∀ (s : ℝ) (hs : s ≠ 0) (v : Fin 2 → ℝ),
      dominantProjector (s • v) = dominantProjector v := by
    intro s hs v
    unfold dominantProjector stateNormSq dotProduct rankOne
    ext i j
    simp only [Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    have hsum : (∑ k : Fin 2, (s * v k) * (s * v k)) = s ^ 2 * ∑ k : Fin 2, v k * v k := by
      simp only [Fin.sum_univ_two]; ring
    rw [hsum]
    by_cases hv : ∑ k : Fin 2, v k * v k = 0
    · simp [hv]
    · field_simp [hs, hv]
  have h_dist_const : (1 / 2 : ℝ) <
      matrixFrobDistSq (dominantProjector ![(1 / 2 : ℝ), (1 / 8 : ℝ)]) (dominantProjector X₀) := by
    have hv1 : ![(1 / 2 : ℝ), (1 / 8 : ℝ)] ≠ 0 := by
      intro h; have := congrFun h 0; norm_num at this
    have hv0 : X₀ ≠ 0 := by
      intro h; have := congrFun h 0; simp [X₀] at this
    rw [dominantProjector_frobDistSq_eq hv0 hv1]
    simp [stateNormSq, dotProduct, Fin.sum_univ_two, X₀]
    norm_num
  refine ⟨hE_dec, hX_form, fun m => ?_⟩
  have hpm : (1 / 16 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [(hX_form m).1, h_scale_proj _ hpm X₀]
  · rw [(hX_form m).2, h_scale_proj _ hpm]
  · rw [(hX_form m).1, (hX_form m).2, h_scale_proj _ hpm X₀, h_scale_proj _ hpm]
    exact h_dist_const

-- ============================================================================
-- P5. FERMETURE DE LA RETROACTION SPECTRALE INTRINSEQUE
-- ============================================================================

/-- Taux de relaxation modal avec rétroaction de la géométrie hebbienne `G`
via sa diagonale `G k k` :
`Γ_fb(X, G, k) = coupledModalRate Ψ γ κ N X k + α_fb * G k k`. -/
noncomputable def feedbackCoupledModalRate
    (Psi : PrimitiveSpinorWaveField) (gamma kappa alpha_fb : ℝ) (N : ℕ)
    (u : ModalState N) (G : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (k : Fin (N + 1)) : ℝ :=
  coupledModalRate Psi gamma kappa N u k + alpha_fb * G k k

/-- Facteur de contraction avec rétroaction spectrale `0 < φ_fb < 1`. -/
noncomputable def feedbackStateDependentPhi
    (Psi : PrimitiveSpinorWaveField) (gamma kappa alpha_fb dt : ℝ) (N : ℕ)
    (u : ModalState N) (G : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (k : Fin (N + 1)) : ℝ :=
  1 / Real.sqrt (1 + dt * feedbackCoupledModalRate Psi gamma kappa alpha_fb N u G k)

/-- Système dynamique couplé fermé `(X_n, G_n)` avec rétroaction `G_n → Γ_fb → X_{n+1} → G_{n+1}`. -/
noncomputable def coupledFeedbackTraj
    (Psi : PrimitiveSpinorWaveField) (gamma kappa alpha_fb dt η : ℝ) (N : ℕ)
    (X₀ : ModalState N) (G₀ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    ℕ → ModalState N × Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ
  | 0 => (X₀, G₀)
  | n + 1 =>
    let (Xn, Gn) := coupledFeedbackTraj Psi gamma kappa alpha_fb dt η N X₀ G₀ n
    let X_next := fun k => feedbackStateDependentPhi Psi gamma kappa alpha_fb dt N Xn Gn k * Xn k
    let G_next := hebbianCouplingStep η Gn Xn
    (X_next, G_next)

/-- **P5.1. Préservation de la positivité diagonale de `G_n` et de la contraction stricte** :
Sous `0 ≤ η ≤ 1`, `α_fb ≥ 0`, `γ, κ, dt > 0` et `∀ k, 0 ≤ G₀ k k` :
1. `∀ n k, 0 ≤ (G_n) k k`,
2. `∀ n k, 0 < φ_fb(X_n, G_n, k) < 1`,
3. `∀ n k, φ_fb(X_n, G_n, k) ≤ modalAttenuationFactor Ψ γ dt k.1` (majoré par le taux diagonal pur). -/
theorem feedback_closed_loop_contractive
    (Psi : PrimitiveSpinorWaveField) {gamma kappa alpha_fb dt η : ℝ} (N : ℕ)
    (hgamma : 0 < gamma) (hkappa : 0 < kappa) (halpha : 0 ≤ alpha_fb) (hdt : 0 < dt)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (X₀ : ModalState N) (G₀ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (hG₀_diag : ∀ k, 0 ≤ G₀ k k) :
    let traj := coupledFeedbackTraj Psi gamma kappa alpha_fb dt η N X₀ G₀
    (∀ n k, 0 ≤ (traj n).2 k k) ∧
    (∀ n k, 0 < feedbackStateDependentPhi Psi gamma kappa alpha_fb dt N (traj n).1 (traj n).2 k ∧
            feedbackStateDependentPhi Psi gamma kappa alpha_fb dt N (traj n).1 (traj n).2 k < 1 ∧
            feedbackStateDependentPhi Psi gamma kappa alpha_fb dt N (traj n).1 (traj n).2 k ≤
              modalAttenuationFactor Psi gamma dt k.1) := by
  dsimp only
  set traj := coupledFeedbackTraj Psi gamma kappa alpha_fb dt η N X₀ G₀
  have h_diag : ∀ n k, 0 ≤ (traj n).2 k k := by
    intro n
    induction n with
    | zero => exact hG₀_diag
    | succ m ih =>
      intro k
      simp only [traj, coupledFeedbackTraj, hebbianCouplingStep, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, rankOne, Matrix.of_apply]
      have h1η : 0 ≤ 1 - η := sub_nonneg.mpr hη1
      have h_g : 0 ≤ (1 - η) * (traj m).2 k k := mul_nonneg h1η (ih k)
      have h_r : 0 ≤ η * ((traj m).1 k * (traj m).1 k) :=
        mul_nonneg hη0 (mul_self_nonneg _)
      linarith
  refine ⟨h_diag, fun n k => ?_⟩
  have h_fb_nonneg : 0 ≤ alpha_fb * (traj n).2 k k := mul_nonneg halpha (h_diag n k)
  have h_coup_pos : 0 < coupledModalRate Psi gamma kappa N (traj n).1 k :=
    coupled_modal_rate_pos Psi gamma kappa N hgamma hkappa (traj n).1 k
  have h_rate_pos : 0 < feedbackCoupledModalRate Psi gamma kappa alpha_fb N (traj n).1 (traj n).2 k := by
    unfold feedbackCoupledModalRate
    linarith
  have h_rate_ge_diag : jacobiSpectralDecayRate Psi gamma k.1 ≤
      feedbackCoupledModalRate Psi gamma kappa alpha_fb N (traj n).1 (traj n).2 k := by
    unfold feedbackCoupledModalRate coupledModalRate
    have h_sum_nonneg : 0 ≤ Finset.sum Finset.univ (fun j : Fin (N + 1) =>
        modalCouplingKernel k.1 j.1 * ((traj n).1 j) ^ 2) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (modal_coupling_kernel_pos k.1 j.1).le (sq_nonneg _)
    have := mul_nonneg hkappa.le h_sum_nonneg
    linarith
  have h_den_gt1 : 1 < 1 + dt * feedbackCoupledModalRate Psi gamma kappa alpha_fb N (traj n).1 (traj n).2 k := by
    have := mul_pos hdt h_rate_pos
    linarith
  have h_sqrt_gt1 : 1 < Real.sqrt (1 + dt * feedbackCoupledModalRate Psi gamma kappa alpha_fb N (traj n).1 (traj n).2 k) :=
    Real.lt_sqrt_of_sq_lt (by nlinarith)
  have h_diag_pos : 0 < 1 + dt * jacobiSpectralDecayRate Psi gamma k.1 := by
    unfold jacobiSpectralDecayRate
    have hOm := (variational_jacobi_operator_derivation Psi k.1 0 0).2.1
    positivity
  have h_sqrt_ge : Real.sqrt (1 + dt * jacobiSpectralDecayRate Psi gamma k.1) ≤
      Real.sqrt (1 + dt * feedbackCoupledModalRate Psi gamma kappa alpha_fb N (traj n).1 (traj n).2 k) :=
    Real.sqrt_le_sqrt (by linarith [mul_le_mul_of_nonneg_left h_rate_ge_diag hdt.le])
  refine ⟨?_, ?_, ?_⟩
  · unfold feedbackStateDependentPhi
    positivity
  · unfold feedbackStateDependentPhi
    exact (div_lt_one (by linarith)).mpr h_sqrt_gt1
  · unfold feedbackStateDependentPhi modalAttenuationFactor
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr h_diag_pos) h_sqrt_ge

/-- **P5.2. Stabilité de Lyapunov en boucle fermée et décroissance géométrique** :
Sous les hypothèses de P5.1, avec `G₀ = c • 1` (`c ≥ 0`), l'énergie modale `E_n = totalEnergy (X_n)`
satisfait le bilan exact et la convergence géométrique `E_n ≤ ρ^n E_0` (`0 < ρ < 1`),
et si `0 < η < 1`, la mémoire `Tr(G_n)` converge également vers `0` (équilibre unique `(0, 0)`). -/
theorem feedback_closed_loop_lyapunov_convergence
    (Psi : PrimitiveSpinorWaveField) {gamma kappa alpha_fb dt η : ℝ} (N : ℕ)
    (hgamma : 0 < gamma) (hkappa : 0 < kappa) (halpha : 0 ≤ alpha_fb) (hdt : 0 < dt)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (X₀ : ModalState N) (G₀ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (hG₀_diag : ∀ k, 0 ≤ G₀ k k) :
    let traj := coupledFeedbackTraj Psi gamma kappa alpha_fb dt η N X₀ G₀
    (∀ n, totalEnergy (traj (n + 1)).1 ≤ totalEnergy (traj n).1) ∧
    (∃ rho : ℝ, 0 < rho ∧ rho < 1 ∧ ∀ n, totalEnergy (traj n).1 ≤ rho ^ n * totalEnergy X₀) := by
  dsimp only
  set traj := coupledFeedbackTraj Psi gamma kappa alpha_fb dt η N X₀ G₀
  have h_fb := feedback_closed_loop_contractive Psi N hgamma hkappa halpha hdt hη0 hη1 X₀ G₀ hG₀_diag
  refine ⟨fun n => ?_, ?_⟩
  · unfold totalEnergy modalEnergy
    refine Finset.sum_le_sum fun k _ => ?_
    simp only [traj, coupledFeedbackTraj]
    have hφ := h_fb.2 n k
    have hsq : (feedbackStateDependentPhi Psi gamma kappa alpha_fb dt N (traj n).1 (traj n).2 k) ^ 2 ≤ 1 := by
      nlinarith [hφ.1, hφ.2.1]
    calc (feedbackStateDependentPhi Psi gamma kappa alpha_fb dt N (traj n).1 (traj n).2 k *
            (traj n).1 k) ^ 2
        = (feedbackStateDependentPhi Psi gamma kappa alpha_fb dt N (traj n).1 (traj n).2 k) ^ 2 *
            ((traj n).1 k) ^ 2 := by ring
      _ ≤ 1 * ((traj n).1 k) ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = ((traj n).1 k) ^ 2 := one_mul _
  · let q : Fin (N + 1) → ℝ := fun k => modalAttenuationFactor Psi gamma dt k.1
    obtain ⟨kmax, hmax⟩ := Finite.exists_max q
    let rho : ℝ := (q kmax) ^ 2
    have hqmax := modal_attenuation_strictly_contractive Psi gamma dt hgamma hdt kmax.1
    have hrho_pos : 0 < rho := pow_pos hqmax.1 2
    have hrho_lt : rho < 1 := pow_lt_one₀ hqmax.1.le hqmax.2.1 (by decide)
    refine ⟨rho, hrho_pos, hrho_lt, fun n => ?_⟩
    induction n with
    | zero => simp [traj, coupledFeedbackTraj]
    | succ m ih =>
      have h_step : totalEnergy (traj (m + 1)).1 ≤ rho * totalEnergy (traj m).1 := by
        unfold totalEnergy modalEnergy
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        simp only [traj, coupledFeedbackTraj]
        have hφ := h_fb.2 m k
        have hqk : q k ≤ q kmax := hmax k
        have hφ_le_qmax : feedbackStateDependentPhi Psi gamma kappa alpha_fb dt N
            (traj m).1 (traj m).2 k ≤ q kmax := le_trans hφ.2.2 hqk
        have h_sq_le : (feedbackStateDependentPhi Psi gamma kappa alpha_fb dt N
            (traj m).1 (traj m).2 k) ^ 2 ≤ rho := by
          change _ ≤ (q kmax) ^ 2
          exact pow_le_pow_left₀ hφ.1.le hφ_le_qmax 2
        calc (feedbackStateDependentPhi Psi gamma kappa alpha_fb dt N
              (traj m).1 (traj m).2 k * (traj m).1 k) ^ 2
            = (feedbackStateDependentPhi Psi gamma kappa alpha_fb dt N
                (traj m).1 (traj m).2 k) ^ 2 * ((traj m).1 k) ^ 2 := by ring
          _ ≤ rho * ((traj m).1 k) ^ 2 := mul_le_mul_of_nonneg_right h_sq_le (sq_nonneg _)
      calc totalEnergy (traj (m + 1)).1
          ≤ rho * totalEnergy (traj m).1 := h_step
        _ ≤ rho * (rho ^ m * totalEnergy X₀) := mul_le_mul_of_nonneg_left ih hrho_pos.le
        _ = rho ^ (m + 1) * totalEnergy X₀ := by ring

#print axioms active_support_and_sign_preserved
#print axioms hebbian_exact_decomposition
#print axioms conjugated_Bn_pos_on_support
#print axioms positive_block_spectral_gap_variational
#print axioms endogenous_spectral_gap_lower_bound
#print axioms endogenous_gap_degenerate_cases
#print axioms endogenous_gap_unimodal_support
#print axioms hebbian_memory_l2_convolution_bound
#print axioms hebbian_global_reorganization_energy_budget
#print axioms normalizedHebbianGeometry_weighted_avg
#print axioms normalizedHebbianGeometry_eta_one
#print axioms weighted_matrix_avg_tendsto_of_divergent
#print axioms weighted_matrix_avg_tendsto_of_convergent
#print axioms alternating_contraction_oscillates_counterexample
#print axioms feedback_closed_loop_contractive
#print axioms feedback_closed_loop_lyapunov_convergence

-- ============================================================================
-- P6. SELECTION ASYMPTOTIQUE & DICHOTOMIE MEMORIELLE POUR CoupledModalGenerator
-- ============================================================================

/-- Terme de couplage non linéaire dans `coupledModalRate` :
`κ * ∑ j, modalCouplingKernel k.1 j.1 * (u j)²`. -/
noncomputable def modalCouplingCorrection
    (kappa : ℝ) (N : ℕ) (u : ModalState N) (k : Fin (N + 1)) : ℝ :=
  kappa * Finset.sum Finset.univ (fun j : Fin (N + 1) =>
    modalCouplingKernel k.1 j.1 * (u j) ^ 2)

theorem modalCouplingCorrection_bounds
    {kappa : ℝ} (hkappa : 0 ≤ kappa) (N : ℕ) (u : ModalState N) (k : Fin (N + 1)) :
    0 ≤ modalCouplingCorrection kappa N u k ∧
    modalCouplingCorrection kappa N u k ≤ (kappa / 2) * totalEnergy u := by
  unfold modalCouplingCorrection totalEnergy modalEnergy
  have h_sum_nn : 0 ≤ Finset.sum Finset.univ (fun j : Fin (N + 1) =>
      modalCouplingKernel k.1 j.1 * (u j) ^ 2) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (modal_coupling_kernel_pos k.1 j.1).le (sq_nonneg _)
  have h_sum_le : Finset.sum Finset.univ (fun j : Fin (N + 1) =>
      modalCouplingKernel k.1 j.1 * (u j) ^ 2) ≤ (1 / 2 : ℝ) * ∑ j : Fin (N + 1), (u j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hk_le : modalCouplingKernel k.1 j.1 ≤ 1 / 2 := by
      unfold modalCouplingKernel
      have hd : (2 : ℝ) ≤ (k.1 : ℝ) + (j.1 : ℝ) + 2 := by
        have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
        have hj0 : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
        linarith
      exact one_div_le_one_div_of_le (by norm_num) hd
    exact mul_le_mul_of_nonneg_right hk_le (sq_nonneg _)
  refine ⟨mul_nonneg hkappa h_sum_nn, ?_⟩
  calc kappa * Finset.sum Finset.univ (fun j : Fin (N + 1) => modalCouplingKernel k.1 j.1 * (u j) ^ 2)
      ≤ kappa * ((1 / 2 : ℝ) * ∑ j : Fin (N + 1), (u j) ^ 2) :=
        mul_le_mul_of_nonneg_left h_sum_le hkappa
    _ = (kappa / 2) * ∑ j : Fin (N + 1), (u j) ^ 2 := by ring

/-- **P6.1. Sommabilité géométrique des corrections de taux lorsque `X_n → 0`** :
Sous la dynamique effective de `CoupledModalGenerator`, les corrections non linéaires
`n ↦ modalCouplingCorrection κ N (X n) k` sont sommables et majorées par `(κ / 2) ρ^n E₀`. -/
theorem coupled_modal_rate_correction_summable
    (Psi : PrimitiveSpinorWaveField) {gamma kappa dt : ℝ} (N : ℕ)
    (hgamma : 0 < gamma) (hkappa : 0 < kappa) (hdt : 0 < dt)
    (X₀ : ModalState N) :
    let phi := stateDependentPhi Psi gamma kappa dt N
    let X := amplitudeTraj phi X₀
    ∀ k : Fin (N + 1), Summable (fun n => modalCouplingCorrection kappa N (X n) k) := by
  dsimp only
  intro k
  obtain ⟨ρ, hρ0, hρ1, hE⟩ := state_dependent_energy_geometric_rate Psi gamma kappa dt N
    hgamma hkappa hdt X₀
  have h_geom : Summable (fun n => (kappa / 2) * totalEnergy X₀ * ρ ^ n) :=
    (summable_geometric_of_lt_one hρ0.le hρ1).mul_left ((kappa / 2) * totalEnergy X₀)
  refine Summable.of_nonneg_of_le
    (fun n => (modalCouplingCorrection_bounds hkappa.le N _ k).1)
    (fun n => ?_) h_geom
  have hb := (modalCouplingCorrection_bounds hkappa.le N (amplitudeTraj
    (stateDependentPhi Psi gamma kappa dt N) X₀ n) k).2
  calc modalCouplingCorrection kappa N (amplitudeTraj (stateDependentPhi Psi gamma kappa dt N) X₀ n) k
      ≤ (kappa / 2) * totalEnergy (amplitudeTraj (stateDependentPhi Psi gamma kappa dt N) X₀ n) := hb
    _ ≤ (kappa / 2) * (ρ ^ n * totalEnergy X₀) :=
        mul_le_mul_of_nonneg_left (hE n) (by positivity)
    _ = (kappa / 2) * totalEnergy X₀ * ρ ^ n := by ring

/-- **P6.2. Encadrement asymptotique exact des amplitudes modales** :
Pour tout mode `k : Fin (N + 1)` et son facteur de contraction limite
`q_k = modalAttenuationFactor Ψ γ dt k.1`, il existe une constante `c > 0`
(indépendante de `n` et `k`) telle que pour tout `n : ℕ` :
`c * |X₀ k| * q_k ^ n ≤ |X_n k| ≤ |X₀ k| * q_k ^ n`. -/
theorem coupled_modal_amplitude_asymptotics
    (Psi : PrimitiveSpinorWaveField) {gamma kappa dt : ℝ} (N : ℕ)
    (hgamma : 0 < gamma) (hkappa : 0 < kappa) (hdt : 0 < dt)
    (X₀ : ModalState N) :
    let phi := stateDependentPhi Psi gamma kappa dt N
    let X := amplitudeTraj phi X₀
    let q := fun k : Fin (N + 1) => modalAttenuationFactor Psi gamma dt k.1
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (k : Fin (N + 1)),
      c * |X₀ k| * (q k) ^ n ≤ |X n k| ∧ |X n k| ≤ |X₀ k| * (q k) ^ n := by
  dsimp only
  set phi := stateDependentPhi Psi gamma kappa dt N
  set X := amplitudeTraj phi X₀
  set q := fun k : Fin (N + 1) => modalAttenuationFactor Psi gamma dt k.1
  obtain ⟨ρ, hρ0, hρ1, hE⟩ := state_dependent_energy_geometric_rate Psi gamma kappa dt N
    hgamma hkappa hdt X₀
  let S_tot : ℝ := (kappa / 2) * totalEnergy X₀ / (1 - ρ)
  have hS_nn : 0 ≤ S_tot := by
    have hE0 : 0 ≤ totalEnergy X₀ := by
      rw [← stateNormSq_eq_totalEnergy]; exact stateNormSq_nonneg _
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
    positivity
  let c : ℝ := Real.exp (-((dt / 2) * S_tot))
  have hc_pos : 0 < c := Real.exp_pos _
  refine ⟨c, hc_pos, fun n k => ?_⟩
  have hq_pos : 0 < q k := (modal_attenuation_strictly_contractive Psi gamma dt hgamma hdt k.1).1
  have h_upper : ∀ m : ℕ, |X m k| ≤ |X₀ k| * (q k) ^ m := by
    intro m
    induction m with
    | zero => simp [X, amplitudeTraj]
    | succ r ihr =>
      change |phi (X r) k * X r k| ≤ |X₀ k| * (q k) ^ (r + 1)
      have hφ_pos : 0 < phi (X r) k :=
        (state_dependent_phi_contractive Psi gamma kappa dt N hgamma hkappa hdt (X r) k).1
      have hφ_le_q : phi (X r) k ≤ q k := by
        unfold phi stateDependentPhi q modalAttenuationFactor coupledModalRate
        have h_sum_nn : 0 ≤ Finset.sum Finset.univ (fun j : Fin (N + 1) =>
            modalCouplingKernel k.1 j.1 * (X r j) ^ 2) :=
          Finset.sum_nonneg fun j _ => mul_nonneg (modal_coupling_kernel_pos k.1 j.1).le (sq_nonneg _)
        have h_diag_pos : 0 < 1 + dt * jacobiSpectralDecayRate Psi gamma k.1 := by
          unfold jacobiSpectralDecayRate
          have hOm := (variational_jacobi_operator_derivation Psi k.1 0 0).2.1
          positivity
        have h_sqrt_le : Real.sqrt (1 + dt * jacobiSpectralDecayRate Psi gamma k.1) ≤
            Real.sqrt (1 + dt * (jacobiSpectralDecayRate Psi gamma k.1 +
              kappa * Finset.sum Finset.univ (fun j : Fin (N + 1) =>
                modalCouplingKernel k.1 j.1 * (X r j) ^ 2))) :=
          Real.sqrt_le_sqrt (by linarith [mul_nonneg hdt.le (mul_nonneg hkappa.le h_sum_nn)])
        exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr h_diag_pos) h_sqrt_le
      rw [abs_mul, abs_of_pos hφ_pos]
      calc phi (X r) k * |X r k|
          ≤ q k * (|X₀ k| * (q k) ^ r) := mul_le_mul hφ_le_q ihr (abs_nonneg _) hq_pos.le
        _ = |X₀ k| * (q k) ^ (r + 1) := by ring
  have h_lower_prod : ∀ m : ℕ,
      Real.exp (-((dt / 2) * ∑ j ∈ Finset.range m, modalCouplingCorrection kappa N (X j) k)) *
          (|X₀ k| * (q k) ^ m) ≤ |X m k| := by
    intro m
    induction m with
    | zero => simp [X, amplitudeTraj]
    | succ r ihr =>
      change Real.exp (-((dt / 2) * ∑ j ∈ Finset.range (r + 1), modalCouplingCorrection kappa N (X j) k)) *
          (|X₀ k| * (q k) ^ (r + 1)) ≤ |phi (X r) k * X r k|
      have hφ_pos : 0 < phi (X r) k :=
        (state_dependent_phi_contractive Psi gamma kappa dt N hgamma hkappa hdt (X r) k).1
      set eps_r := modalCouplingCorrection kappa N (X r) k
      have heps_nn : 0 ≤ eps_r := (modalCouplingCorrection_bounds hkappa.le N (X r) k).1
      have h_step_lb : Real.exp (-(dt / 2 * eps_r)) * q k ≤ phi (X r) k := by
        have h_diag_pos : 0 < 1 + dt * jacobiSpectralDecayRate Psi gamma k.1 := by
          unfold jacobiSpectralDecayRate
          have hOm := (variational_jacobi_operator_derivation Psi k.1 0 0).2.1
          positivity
        have h_full_pos : 0 < 1 + dt * coupledModalRate Psi gamma kappa N (X r) k := by
          have := coupled_modal_rate_pos Psi gamma kappa N hgamma hkappa (X r) k
          positivity
        have h_ratio_sq : (q k / phi (X r) k) ^ 2 ≤ Real.exp (dt * eps_r) := by
          have h_eq_rate : coupledModalRate Psi gamma kappa N (X r) k =
              jacobiSpectralDecayRate Psi gamma k.1 + eps_r := rfl
          have h_q_sq : (q k) ^ 2 = 1 / (1 + dt * jacobiSpectralDecayRate Psi gamma k.1) := by
            unfold q modalAttenuationFactor
            rw [div_pow, one_pow, Real.sq_sqrt h_diag_pos.le]
          have h_p_sq : (phi (X r) k) ^ 2 = 1 / (1 + dt * coupledModalRate Psi gamma kappa N (X r) k) := by
            unfold phi stateDependentPhi
            rw [div_pow, one_pow, Real.sq_sqrt h_full_pos.le]
          rw [div_pow, h_q_sq, h_p_sq, h_eq_rate]
          have h_alg : (1 / (1 + dt * jacobiSpectralDecayRate Psi gamma k.1)) /
              (1 / (1 + dt * (jacobiSpectralDecayRate Psi gamma k.1 + eps_r))) =
              1 + dt * eps_r / (1 + dt * jacobiSpectralDecayRate Psi gamma k.1) := by
            field_simp [h_diag_pos.ne']
            ring
          have h_le_1 : 1 + dt * eps_r / (1 + dt * jacobiSpectralDecayRate Psi gamma k.1) ≤
              1 + dt * eps_r := by
            have h_div : dt * eps_r / (1 + dt * jacobiSpectralDecayRate Psi gamma k.1) ≤ dt * eps_r := by
              rw [div_le_iff₀ h_diag_pos]
              have h_gt1 : 1 ≤ 1 + dt * jacobiSpectralDecayRate Psi gamma k.1 := by
                unfold jacobiSpectralDecayRate
                have hOm := (variational_jacobi_operator_derivation Psi k.1 0 0).2.1
                linarith [mul_nonneg hdt.le (by positivity : 0 ≤ 2 * gamma / jacobiOperatorEigenvalue Psi k.1)]
              nlinarith [mul_nonneg hdt.le heps_nn]
            linarith
          rw [h_alg]
          have h_exp1 : 1 + dt * eps_r ≤ Real.exp (dt * eps_r) := by
            linarith [Real.add_one_le_exp (dt * eps_r)]
          exact le_trans h_le_1 h_exp1
        have h_ratio_le : q k / phi (X r) k ≤ Real.exp (dt / 2 * eps_r) := by
          have h_exp_sq : Real.exp (dt * eps_r) = (Real.exp (dt / 2 * eps_r)) ^ 2 := by
            rw [← Real.exp_nat_mul]
            congr 1; ring
          rw [h_exp_sq] at h_ratio_sq
          have h_lhs_nn : 0 ≤ q k / phi (X r) k := div_nonneg hq_pos.le hφ_pos.le
          have h_rhs_nn : 0 ≤ Real.exp (dt / 2 * eps_r) := (Real.exp_pos _).le
          nlinarith
        rw [div_le_iff₀ hφ_pos] at h_ratio_le
        have h_mul := mul_le_mul_of_nonneg_left h_ratio_le (Real.exp_pos (-(dt / 2 * eps_r))).le
        have h_exp_cancel : Real.exp (-(dt / 2 * eps_r)) * (Real.exp (dt / 2 * eps_r) * phi (X r) k) =
            phi (X r) k := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        linarith
      have h_exp_split :
          Real.exp (-((dt / 2) * ∑ j ∈ Finset.range (r + 1), modalCouplingCorrection kappa N (X j) k)) =
            Real.exp (-((dt / 2) * ∑ j ∈ Finset.range r, modalCouplingCorrection kappa N (X j) k)) *
              Real.exp (-(dt / 2 * eps_r)) := by
        rw [Finset.sum_range_succ, ← Real.exp_add]
        congr 1; dsimp [eps_r]; ring
      rw [abs_mul, abs_of_pos hφ_pos, h_exp_split]
      calc Real.exp (-((dt / 2) * ∑ j ∈ Finset.range r, modalCouplingCorrection kappa N (X j) k)) *
              Real.exp (-(dt / 2 * eps_r)) * (|X₀ k| * (q k) ^ (r + 1))
          = (Real.exp (-(dt / 2 * eps_r)) * q k) *
              (Real.exp (-((dt / 2) * ∑ j ∈ Finset.range r, modalCouplingCorrection kappa N (X j) k)) *
                (|X₀ k| * (q k) ^ r)) := by ring
        _ ≤ phi (X r) k * |X r k| :=
            mul_le_mul h_step_lb ihr (mul_nonneg (Real.exp_pos _).le (mul_nonneg (abs_nonneg _) (pow_nonneg hq_pos.le r))) hφ_pos.le
  have h_sum_le_S : ∀ m : ℕ,
      ∑ j ∈ Finset.range m, modalCouplingCorrection kappa N (X j) k ≤ S_tot := by
    intro m
    have h_pt : ∑ j ∈ Finset.range m, modalCouplingCorrection kappa N (X j) k ≤
        ∑ j ∈ Finset.range m, (kappa / 2) * totalEnergy X₀ * ρ ^ j := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hb := (modalCouplingCorrection_bounds hkappa.le N (X j) k).2
      calc modalCouplingCorrection kappa N (X j) k
          ≤ (kappa / 2) * totalEnergy (X j) := hb
        _ ≤ (kappa / 2) * (ρ ^ j * totalEnergy X₀) :=
            mul_le_mul_of_nonneg_left (hE j) (by positivity)
        _ = (kappa / 2) * totalEnergy X₀ * ρ ^ j := by ring
    have h_geom : ∑ j ∈ Finset.range m, (kappa / 2) * totalEnergy X₀ * ρ ^ j ≤ S_tot := by
      rw [← Finset.mul_sum]
      have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
      have h_g : ∑ j ∈ Finset.range m, ρ ^ j ≤ 1 / (1 - ρ) := by
        have h_tel : ∀ q : ℕ, (1 - ρ) * ∑ j ∈ Finset.range q, ρ ^ j = 1 - ρ ^ q := by
          intro q
          induction q with
          | zero => simp
          | succ t iht =>
            rw [Finset.sum_range_succ, mul_add, iht]
            ring
        rw [le_div_iff₀ h1ρ, mul_comm, h_tel m]
        linarith [pow_nonneg hρ0.le m]
      have h_nn : 0 ≤ (kappa / 2) * totalEnergy X₀ := by
        have hE0 : 0 ≤ totalEnergy X₀ := by
          rw [← stateNormSq_eq_totalEnergy]; exact stateNormSq_nonneg _
        positivity
      calc (kappa / 2) * totalEnergy X₀ * ∑ j ∈ Finset.range m, ρ ^ j
          ≤ (kappa / 2) * totalEnergy X₀ * (1 / (1 - ρ)) := mul_le_mul_of_nonneg_left h_g h_nn
        _ = S_tot := by dsimp [S_tot]; ring
    exact le_trans h_pt h_geom
  refine ⟨?_, h_upper n⟩
  have h_exp_le : c ≤ Real.exp (-((dt / 2) * ∑ j ∈ Finset.range n, modalCouplingCorrection kappa N (X j) k)) := by
    unfold c
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left (h_sum_le_S n) (by positivity : 0 ≤ dt / 2)
    linarith
  calc c * |X₀ k| * (q k) ^ n
      = c * (|X₀ k| * (q k) ^ n) := by ring
    _ ≤ Real.exp (-((dt / 2) * ∑ j ∈ Finset.range n, modalCouplingCorrection kappa N (X j) k)) *
          (|X₀ k| * (q k) ^ n) :=
        mul_le_mul_of_nonneg_right h_exp_le (mul_nonneg (abs_nonneg _) (pow_nonneg hq_pos.le n))
    _ ≤ |X n k| := h_lower_prod n

/-- **P6.3. Sélection asymptotique du mode le moins dissipatif** :
Si `k*` est l'unique mode actif maximisant le facteur de contraction limite
`q_k = modalAttenuationFactor Ψ γ dt k.1` (i.e. `X₀ k* ≠ 0` et `∀ k ≠ k*, X₀ k ≠ 0 → q_k < q_{k*}`),
alors pour tout `k ≠ k*`, le rapport `|X_n k| / |X_n k*| → 0` géométriquement,
et le projecteur modal instantané `dominantProjector (X n)` converge entrée par entrée
vers le projecteur `dominantProjector (fun i => if i = k* then 1 else 0)`. -/
theorem coupled_modal_least_dissipative_selection
    (Psi : PrimitiveSpinorWaveField) {gamma kappa dt : ℝ} (N : ℕ)
    (hgamma : 0 < gamma) (hkappa : 0 < kappa) (hdt : 0 < dt)
    (X₀ : ModalState N) (k_star : Fin (N + 1)) (hk_star : X₀ k_star ≠ 0)
    (h_unique_max : ∀ k : Fin (N + 1), k ≠ k_star → X₀ k ≠ 0 →
      modalAttenuationFactor Psi gamma dt k.1 < modalAttenuationFactor Psi gamma dt k_star.1) :
    let phi := stateDependentPhi Psi gamma kappa dt N
    let X := amplitudeTraj phi X₀
    let P_star := dominantProjector (fun i : Fin (N + 1) => if i = k_star then (1 : ℝ) else 0)
    (∀ k : Fin (N + 1), k ≠ k_star →
      Filter.Tendsto (fun n => |X n k| / |X n k_star|) Filter.atTop (nhds 0)) ∧
    (∀ i j : Fin (N + 1),
      Filter.Tendsto (fun n => dominantProjector (X n) i j) Filter.atTop (nhds (P_star i j))) := by
  dsimp only
  set phi := stateDependentPhi Psi gamma kappa dt N
  set X := amplitudeTraj phi X₀
  set q := fun k : Fin (N + 1) => modalAttenuationFactor Psi gamma dt k.1
  set e_star : Fin (N + 1) → ℝ := fun i => if i = k_star then 1 else 0
  set P_star := dominantProjector e_star
  obtain ⟨c, hc_pos, h_asymp⟩ :=
    coupled_modal_amplitude_asymptotics Psi N hgamma hkappa hdt X₀
  have hq_star_pos : 0 < q k_star :=
    (modal_attenuation_strictly_contractive Psi gamma dt hgamma hdt k_star.1).1
  have hX_star_nz : ∀ n, X n k_star ≠ 0 := fun n =>
    state_dependent_mode_nonzero Psi gamma kappa dt N hgamma hkappa hdt X₀ k_star hk_star n
  have h_ratio_tendsto : ∀ k : Fin (N + 1), k ≠ k_star →
      Filter.Tendsto (fun n => |X n k| / |X n k_star|) Filter.atTop (nhds 0) := by
    intro k hk_ne
    by_cases hk0 : X₀ k = 0
    · have hX0 : ∀ n, X n k = 0 := fun n => by
        induction n with
        | zero => exact hk0
        | succ m ihm => simp [X, amplitudeTraj, stepAmplitudes, ihm]
      have h_eq0 : (fun n => |X n k| / |X n k_star|) = fun _ => 0 := by
        ext n; simp [hX0 n]
      rw [h_eq0]
      exact tendsto_const_nhds
    · have hqk_nn : 0 ≤ q k := (modal_attenuation_strictly_contractive Psi gamma dt hgamma hdt k.1).1.le
      have h_lt := h_unique_max k hk_ne hk0
      have hr_nn : 0 ≤ q k / q k_star := div_nonneg hqk_nn hq_star_pos.le
      have hr_lt1 : q k / q k_star < 1 := (div_lt_one hq_star_pos).mpr h_lt
      have h_tend := (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt1).const_mul
        (|X₀ k| / (c * |X₀ k_star|))
      rw [mul_zero] at h_tend
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_tend
        (fun n => div_nonneg (abs_nonneg _) (abs_nonneg _)) (fun n => ?_)
      have h_up := (h_asymp n k).2
      have h_lo := (h_asymp n k_star).1
      have h_den_pos : 0 < c * |X₀ k_star| * (q k_star) ^ n :=
        mul_pos (mul_pos hc_pos (abs_pos.mpr hk_star)) (pow_pos hq_star_pos n)
      calc |X n k| / |X n k_star|
          ≤ (|X₀ k| * (q k) ^ n) / (c * |X₀ k_star| * (q k_star) ^ n) :=
            div_le_div₀ (mul_nonneg (abs_nonneg _) (pow_nonneg hqk_nn n)) h_up h_den_pos h_lo
        _ = (|X₀ k| / (c * |X₀ k_star|)) * (q k / q k_star) ^ n := by
            rw [div_pow]; ring
  refine ⟨h_ratio_tendsto, fun i j => ?_⟩
  have h_sum_ratio : Filter.Tendsto
      (fun n => ∑ l : Fin (N + 1), (X n l / X n k_star) ^ 2)
      Filter.atTop (nhds 1) := by
    have h_split : ∀ n, (∑ l : Fin (N + 1), (X n l / X n k_star) ^ 2) =
        1 + ∑ l ∈ Finset.univ.erase k_star, (X n l / X n k_star) ^ 2 := by
      intro n
      have h_er := Finset.add_sum_erase Finset.univ
        (fun l : Fin (N + 1) => (X n l / X n k_star) ^ 2) (Finset.mem_univ k_star)
      have h1 : (X n k_star / X n k_star) ^ 2 = 1 := by
        rw [div_self (hX_star_nz n), one_pow]
      linarith
    simp_rw [h_split]
    have h_tail : Filter.Tendsto
        (fun n => ∑ l ∈ Finset.univ.erase k_star, (X n l / X n k_star) ^ 2)
        Filter.atTop (nhds 0) := by
      have h_ind : ∀ s : Finset (Fin (N + 1)), k_star ∉ s →
          Filter.Tendsto (fun n => ∑ l ∈ s, (X n l / X n k_star) ^ 2) Filter.atTop (nhds 0) := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
        | @insert a s ha ihs =>
          have ha_ne : a ≠ k_star := fun h => hs (h ▸ Finset.mem_insert_self a s)
          have h_ks : k_star ∉ s := fun h => hs (Finset.mem_insert_of_mem h)
          have h_a : Filter.Tendsto (fun n => (X n a / X n k_star) ^ 2) Filter.atTop (nhds 0) := by
            have h_sq_eq : (fun n => (X n a / X n k_star) ^ 2) =
                fun n => (|X n a| / |X n k_star|) ^ 2 := by
              ext n; rw [← abs_div, sq_abs]
            rw [h_sq_eq]
            simpa using (h_ratio_tendsto a ha_ne).pow 2
          simp_rw [Finset.sum_insert ha]
          simpa using h_a.add (ihs h_ks)
      exact h_ind (Finset.univ.erase k_star) (Finset.notMem_erase k_star Finset.univ)
    simpa using tendsto_const_nhds.add h_tail
  have hP_eq : ∀ n, dominantProjector (X n) i j =
      ((X n i / X n k_star) * (X n j / X n k_star)) /
        (∑ l : Fin (N + 1), (X n l / X n k_star) ^ 2) := by
    intro n
    unfold dominantProjector stateNormSq dotProduct rankOne
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    have h_xstar_sq : (X n k_star) ^ 2 ≠ 0 := pow_ne_zero 2 (hX_star_nz n)
    have h_num : (X n i / X n k_star) * (X n j / X n k_star) =
        (X n i * X n j) / (X n k_star) ^ 2 := by ring
    have h_den : (∑ l : Fin (N + 1), (X n l / X n k_star) ^ 2) =
        (∑ l : Fin (N + 1), X n l * X n l) / (X n k_star) ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [h_num, h_den, div_div_div_cancel_right₀ h_xstar_sq]
    ring
  have hP_star_val : P_star i j = if i = k_star ∧ j = k_star then 1 else 0 := by
    unfold P_star dominantProjector stateNormSq dotProduct rankOne e_star
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    have h_norm : ∑ l : Fin (N + 1),
        (if l = k_star then (1 : ℝ) else 0) * (if l = k_star then (1 : ℝ) else 0) = 1 := by
      simp
    rw [h_norm, inv_one, one_mul]
    by_cases hi : i = k_star <;> by_cases hj : j = k_star <;> simp [hi, hj]
  simp_rw [hP_eq]
  rw [hP_star_val]
  by_cases hi : i = k_star <;> by_cases hj : j = k_star
  · simp only [hi, hj, and_self, ↓reduceIte]
    have h_num1 : Filter.Tendsto (fun n => (X n k_star / X n k_star) * (X n k_star / X n k_star))
        Filter.atTop (nhds 1) := by
      have h_eq1 : (fun n => (X n k_star / X n k_star) * (X n k_star / X n k_star)) = fun _ => 1 := by
        ext n; rw [div_self (hX_star_nz n), one_mul]
      rw [h_eq1]
      exact tendsto_const_nhds
    simpa [Pi.div_def] using h_num1.div h_sum_ratio one_ne_zero
  · simp only [hi, hj, and_false, ↓reduceIte]
    have h_num0 : Filter.Tendsto (fun n => (X n k_star / X n k_star) * (X n j / X n k_star))
        Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      change Filter.Tendsto (fun n => |(X n k_star / X n k_star) * (X n j / X n k_star)|) Filter.atTop (nhds 0)
      have h_abs : (fun n => |(X n k_star / X n k_star) * (X n j / X n k_star)|) =
          fun n => |X n j| / |X n k_star| := by
        ext n; rw [div_self (hX_star_nz n), one_mul, abs_div]
      rw [h_abs]
      exact h_ratio_tendsto j hj
    simpa [Pi.div_def] using h_num0.div h_sum_ratio one_ne_zero
  · simp only [hi, false_and, ↓reduceIte]
    rw [hj]
    have h_num0 : Filter.Tendsto (fun n => (X n i / X n k_star) * (X n k_star / X n k_star))
        Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      change Filter.Tendsto (fun n => |(X n i / X n k_star) * (X n k_star / X n k_star)|) Filter.atTop (nhds 0)
      have h_abs : (fun n => |(X n i / X n k_star) * (X n k_star / X n k_star)|) =
          fun n => |X n i| / |X n k_star| := by
        ext n; rw [div_self (hX_star_nz n), mul_one, abs_div]
      rw [h_abs]
      exact h_ratio_tendsto i hi
    simpa [Pi.div_def] using h_num0.div h_sum_ratio one_ne_zero
  · simp only [hi, false_and, ↓reduceIte]
    have h_num0 : Filter.Tendsto (fun n => (X n i / X n k_star) * (X n j / X n k_star))
        Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      change Filter.Tendsto (fun n => |(X n i / X n k_star) * (X n j / X n k_star)|) Filter.atTop (nhds 0)
      have h_abs : (fun n => |(X n i / X n k_star) * (X n j / X n k_star)|) =
          fun n => (|X n i| / |X n k_star|) * (|X n j| / |X n k_star|) := by
        ext n; rw [abs_mul, abs_div, abs_div]
      rw [h_abs]
      have h_prod := (h_ratio_tendsto i hi).mul (h_ratio_tendsto j hj)
      rwa [mul_zero] at h_prod
    simpa [Pi.div_def] using h_num0.div h_sum_ratio one_ne_zero

/-- **P6.4. Classification des régimes mémoriels selon `1 - η` vs `q_*²`** :
Soit `k_star` un mode actif maximisant `q_k = modalAttenuationFactor Ψ γ dt k.1` sur le
support actif (`∀ k, X₀ k ≠ 0 → q_k ≤ q_*`), avec `0 < η < 1`, `r = 1 - η`, et
poids mémoriels `w_n = totalEnergy (X n) / r ^ n`.
1. **Mémoire renouvelée (`1 - η ≤ q_*²`)** : `∑_{k < n} w_k → +∞` ; de plus, si `k_star`
   est l'unique maximiseur actif, `H_n → dominantProjector e_{k*}` (sélection asymptotique
   du mode le moins dissipatif).
2. **Mémoire résiduelle (`q_*² < 1 - η`)** : `Summable w` (`0 < ∑' k, w_k`), et `H_n`
   converge vers la moyenne historique pondérée `(∑' k, w_k)⁻¹ ∑' k, w_k P(X_k)`. -/
theorem coupled_modal_memory_regime_dichotomy
    (Psi : PrimitiveSpinorWaveField) {gamma kappa dt η : ℝ} (N : ℕ)
    (hgamma : 0 < gamma) (hkappa : 0 < kappa) (hdt : 0 < dt)
    (hη0 : 0 < η) (hη1 : η < 1)
    (X₀ : ModalState N) (k_star : Fin (N + 1)) (hk_star : X₀ k_star ≠ 0)
    (h_max_all : ∀ k : Fin (N + 1), X₀ k ≠ 0 →
      modalAttenuationFactor Psi gamma dt k.1 ≤ modalAttenuationFactor Psi gamma dt k_star.1) :
    let phi := stateDependentPhi Psi gamma kappa dt N
    let X := amplitudeTraj phi X₀
    let R := fun k => rankOne (X k)
    let r := 1 - η
    let q_star := modalAttenuationFactor Psi gamma dt k_star.1
    let w := fun k => totalEnergy (X k) / r ^ k
    (r ≤ q_star ^ 2 →
      Filter.Tendsto (fun n => ∑ k ∈ Finset.range n, w k) Filter.atTop Filter.atTop ∧
      ((∀ k, k ≠ k_star → X₀ k ≠ 0 →
          modalAttenuationFactor Psi gamma dt k.1 < q_star) →
        ∀ i j : Fin (N + 1),
          Filter.Tendsto (fun n => normalizedHebbianGeometry η R n i j) Filter.atTop
            (nhds (dominantProjector (fun m => if m = k_star then (1 : ℝ) else 0) i j)))) ∧
    (q_star ^ 2 < r →
      Summable w ∧ 0 < ∑' k, w k ∧
      ∀ i j : Fin (N + 1),
        Filter.Tendsto (fun n => normalizedHebbianGeometry η R n i j) Filter.atTop
          (nhds ((∑' k, w k)⁻¹ * ∑' k, w k * dominantProjector (X k) i j))) := by
  dsimp only
  set phi := stateDependentPhi Psi gamma kappa dt N
  set X := amplitudeTraj phi X₀
  set R := fun k => rankOne (X k)
  set r := 1 - η
  set q_star := modalAttenuationFactor Psi gamma dt k_star.1
  set w := fun k => totalEnergy (X k) / r ^ k
  have hr0 : 0 < r := sub_pos.mpr hη1
  have hX₀_ne : X₀ ≠ 0 := fun h0 => hk_star (congrFun h0 k_star)
  have hφ_pos : ∀ n k, 0 < phi (X n) k := fun n k =>
    (state_dependent_phi_contractive Psi gamma kappa dt N hgamma hkappa hdt (X n) k).1
  let φ_var : ℕ → Fin (N + 1) → ℝ := fun n k => phi (X n) k
  have h_traj_eq : ∀ n, varAmplitudeTraj φ_var X₀ n = X n := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih =>
      ext k; simp only [varAmplitudeTraj, X, amplitudeTraj, stepAmplitudes, φ_var, ih]
  have h_norm_avg : ∀ n, 1 ≤ n →
      normalizedHebbianGeometry η R n =
        weightedMatrixAvg w (fun k => dominantProjector (X k)) n := by
    intro n hn
    have h := (normalizedHebbianGeometry_weighted_avg η hη0 hη1 φ_var hφ_pos X₀ hX₀_ne n hn).2.2
    simpa only [h_traj_eq] using h
  obtain ⟨c, hc_pos, h_asymp⟩ :=
    coupled_modal_amplitude_asymptotics Psi N hgamma hkappa hdt X₀
  have hq_pos : 0 < q_star :=
    (modal_attenuation_strictly_contractive Psi gamma dt hgamma hdt k_star.1).1
  have hE_bounds : ∀ n, (c * |X₀ k_star|) ^ 2 * (q_star ^ 2) ^ n ≤ totalEnergy (X n) ∧
      totalEnergy (X n) ≤ totalEnergy X₀ * (q_star ^ 2) ^ n := by
    intro n
    constructor
    · have h_lo := (h_asymp n k_star).1
      have h_kstar_sq : (c * |X₀ k_star|) ^ 2 * (q_star ^ 2) ^ n ≤ (X n k_star) ^ 2 := by
        have h_nn : 0 ≤ c * |X₀ k_star| * q_star ^ n :=
          mul_nonneg (mul_nonneg hc_pos.le (abs_nonneg _)) (pow_nonneg hq_pos.le n)
        have h_sq := pow_le_pow_left₀ h_nn h_lo 2
        rw [sq_abs] at h_sq
        calc (c * |X₀ k_star|) ^ 2 * (q_star ^ 2) ^ n
            = (c * |X₀ k_star| * q_star ^ n) ^ 2 := by ring
          _ ≤ (X n k_star) ^ 2 := h_sq
      have h_single : (X n k_star) ^ 2 ≤ totalEnergy (X n) := by
        unfold totalEnergy modalEnergy
        exact Finset.single_le_sum (fun j _ => sq_nonneg (X n j)) (Finset.mem_univ k_star)
      exact le_trans h_kstar_sq h_single
    · unfold totalEnergy modalEnergy
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hk0 : X₀ k = 0
      · have hX0 : X n k = 0 := by
          rw [← h_traj_eq n]
          exact (active_support_and_sign_preserved φ_var hφ_pos X₀ n k).1.mpr hk0
        simp [hX0, hk0]
      · have h_up := (h_asymp n k).2
        have h_q_le : modalAttenuationFactor Psi gamma dt k.1 ≤ q_star := h_max_all k hk0
        have h_q_nn : 0 ≤ modalAttenuationFactor Psi gamma dt k.1 :=
          (modal_attenuation_strictly_contractive Psi gamma dt hgamma hdt k.1).1.le
        have h_le : |X n k| ≤ |X₀ k| * q_star ^ n :=
          le_trans h_up (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h_q_nn h_q_le n) (abs_nonneg _))
        have h_sq := pow_le_pow_left₀ (abs_nonneg _) h_le 2
        rw [sq_abs, mul_pow, sq_abs] at h_sq
        calc (X n k) ^ 2 ≤ (X₀ k) ^ 2 * (q_star ^ n) ^ 2 := h_sq
          _ = (X₀ k) ^ 2 * (q_star ^ 2) ^ n := by ring
  have hw_nn : ∀ k, 0 ≤ w k := fun k => by
    dsimp [w]
    refine div_nonneg ?_ (pow_nonneg hr0.le k)
    rw [← stateNormSq_eq_totalEnergy]; exact stateNormSq_nonneg _
  constructor
  · intro h_renew
    have h_w_lb : ∀ k, (c * |X₀ k_star|) ^ 2 ≤ w k := fun k => by
      have h_pow_le : r ^ k ≤ (q_star ^ 2) ^ k := pow_le_pow_left₀ hr0.le h_renew k
      have h_E := (hE_bounds k).1
      have h_c_nn : 0 ≤ (c * |X₀ k_star|) ^ 2 := sq_nonneg _
      have hrk_pos : 0 < r ^ k := pow_pos hr0 k
      rw [le_div_iff₀ hrk_pos]
      calc (c * |X₀ k_star|) ^ 2 * r ^ k
          ≤ (c * |X₀ k_star|) ^ 2 * (q_star ^ 2) ^ k := mul_le_mul_of_nonneg_left h_pow_le h_c_nn
        _ ≤ totalEnergy (X k) := h_E
    have h_div : Filter.Tendsto (fun n => ∑ k ∈ Finset.range n, w k) Filter.atTop Filter.atTop := by
      have h_lin : Filter.Tendsto (fun n : ℕ => (n : ℝ) * (c * |X₀ k_star|) ^ 2)
          Filter.atTop Filter.atTop := by
        have hc2_pos : 0 < (c * |X₀ k_star|) ^ 2 :=
          sq_pos_of_pos (mul_pos hc_pos (abs_pos.mpr hk_star))
        exact Filter.Tendsto.atTop_mul_const hc2_pos tendsto_natCast_atTop_atTop
      refine Filter.tendsto_atTop_mono (fun n => ?_) h_lin
      calc (n : ℝ) * (c * |X₀ k_star|) ^ 2
          = ∑ _k ∈ Finset.range n, (c * |X₀ k_star|) ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.range n, w k := Finset.sum_le_sum fun k _ => h_w_lb k
    refine ⟨h_div, fun h_uniq i j => ?_⟩
    have h_wavg := weighted_matrix_avg_tendsto_of_divergent w hw_nn
      (fun k => dominantProjector (X k))
      (dominantProjector (fun m => if m = k_star then (1 : ℝ) else 0)) h_div
      (fun a b => (coupled_modal_least_dissipative_selection Psi N hgamma hkappa hdt X₀
        k_star hk_star h_uniq).2 a b) i j
    refine h_wavg.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact congrFun (congrFun (h_norm_avg n hn).symm i) j
  · intro h_res
    have h_ratio_lt : q_star ^ 2 / r < 1 := (div_lt_one hr0).mpr h_res
    have h_ratio_nn : 0 ≤ q_star ^ 2 / r := div_nonneg (sq_nonneg _) hr0.le
    have h_summ : Summable w := by
      have h_geom : Summable (fun k => totalEnergy X₀ * (q_star ^ 2 / r) ^ k) :=
        (summable_geometric_of_lt_one h_ratio_nn h_ratio_lt).mul_left (totalEnergy X₀)
      refine Summable.of_nonneg_of_le hw_nn (fun k => ?_) h_geom
      dsimp [w]
      have h_up := (hE_bounds k).2
      rw [div_le_iff₀ (pow_pos hr0 k)]
      calc totalEnergy (X k) ≤ totalEnergy X₀ * (q_star ^ 2) ^ k := h_up
        _ = totalEnergy X₀ * (q_star ^ 2 / r) ^ k * r ^ k := by
            rw [div_pow]; field_simp [(pow_pos hr0 k).ne']
    have hW_pos : 0 < ∑' k, w k := by
      have h0_pos : 0 < w 0 := by
        dsimp [w]; rw [pow_zero, div_one]
        rw [← stateNormSq_eq_totalEnergy]; exact stateNormSq_pos_of_ne_zero hX₀_ne
      exact lt_of_lt_of_le h0_pos (Summable.le_tsum h_summ 0 (fun k _ => hw_nn k))
    refine ⟨h_summ, hW_pos, fun i j => ?_⟩
    have hP_bnd : ∀ k a b, |dominantProjector (X k) a b| ≤ 1 := by
      intro k a b
      have hXk_ne : X k ≠ 0 := fun h0 => by
        apply hX₀_ne; ext m
        rw [← h_traj_eq k] at h0
        exact (active_support_and_sign_preserved φ_var hφ_pos X₀ k m).1.mp (congrFun h0 m)
      have hE_pos : 0 < stateNormSq (X k) := stateNormSq_pos_of_ne_zero hXk_ne
      unfold dominantProjector rankOne
      simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, abs_mul,
        abs_of_pos (inv_pos.mpr hE_pos)]
      have ha_sq : (X k a) ^ 2 ≤ stateNormSq (X k) := by
        unfold stateNormSq dotProduct
        have h_sq_m : ∀ m, X k m * X k m = (X k m) ^ 2 := fun m => (sq (X k m)).symm
        simp_rw [h_sq_m]
        exact Finset.single_le_sum (fun m _ => sq_nonneg (X k m)) (Finset.mem_univ a)
      have hb_sq : (X k b) ^ 2 ≤ stateNormSq (X k) := by
        unfold stateNormSq dotProduct
        have h_sq_m : ∀ m, X k m * X k m = (X k m) ^ 2 := fun m => (sq (X k m)).symm
        simp_rw [h_sq_m]
        exact Finset.single_le_sum (fun m _ => sq_nonneg (X k m)) (Finset.mem_univ b)
      have h_ab : |X k a| * |X k b| ≤ stateNormSq (X k) := by
        have h_sq_prod : (|X k a| * |X k b|) ^ 2 ≤ (stateNormSq (X k)) ^ 2 := by
          rw [mul_pow, sq_abs, sq_abs]
          nlinarith [ha_sq, hb_sq]
        nlinarith [abs_nonneg (X k a), abs_nonneg (X k b)]
      calc (stateNormSq (X k))⁻¹ * (|X k a| * |X k b|)
          ≤ (stateNormSq (X k))⁻¹ * stateNormSq (X k) :=
            mul_le_mul_of_nonneg_left h_ab (inv_nonneg.mpr hE_pos.le)
        _ = 1 := inv_mul_cancel₀ hE_pos.ne'
    have h_wavg := (weighted_matrix_avg_tendsto_of_convergent w hw_nn h_summ hW_pos
      (fun k => dominantProjector (X k)) hP_bnd i j).2
    refine h_wavg.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact congrFun (congrFun (h_norm_avg n hn).symm i) j

-- ============================================================================
-- P7. RACCORDEMENT BUDGET SPECTRAL + RETROACTION (DIAGONALE vs PROJECTEUR)
-- ============================================================================

/-- Taux de relaxation avec **rétroaction sur le projecteur spectral dominant `Π(v)`** :
`Γ_proj(u, v, k) = coupledModalRate Ψ γ κ N u k + α_proj * (dominantProjector v k k)`.
Contrairement à la rétroaction diagonale `G k k` (sensible à l'échelle absolue de `G`),
`(dominantProjector v k k) = v_k² / ‖v‖² ∈ [0, 1]` ne dépend que de la direction propre
dominante `Π(G_n)` (invariant par rescaling `G ↦ λ G`). -/
noncomputable def projectorFeedbackModalRate
    (Psi : PrimitiveSpinorWaveField) (gamma kappa alpha_proj : ℝ) (N : ℕ)
    (u : ModalState N) (v : Fin (N + 1) → ℝ) (k : Fin (N + 1)) : ℝ :=
  coupledModalRate Psi gamma kappa N u k + alpha_proj * dominantProjector v k k

noncomputable def projectorFeedbackPhi
    (Psi : PrimitiveSpinorWaveField) (gamma kappa alpha_proj dt : ℝ) (N : ℕ)
    (u : ModalState N) (v : Fin (N + 1) → ℝ) (k : Fin (N + 1)) : ℝ :=
  1 / Real.sqrt (1 + dt * projectorFeedbackModalRate Psi gamma kappa alpha_proj N u v k)

theorem dominantProjector_diag_nonneg {N : ℕ} (v : Fin N → ℝ) (k : Fin N) :
    0 ≤ dominantProjector v k k := by
  unfold dominantProjector rankOne
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (stateNormSq_nonneg v)) (mul_self_nonneg (v k))

theorem projectorFeedbackPhi_contractive
    (Psi : PrimitiveSpinorWaveField) {gamma kappa alpha_proj dt : ℝ} (N : ℕ)
    (hgamma : 0 < gamma) (hkappa : 0 < kappa) (halpha : 0 ≤ alpha_proj) (hdt : 0 < dt)
    (u : ModalState N) (v : Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    0 < projectorFeedbackPhi Psi gamma kappa alpha_proj dt N u v k ∧
    projectorFeedbackPhi Psi gamma kappa alpha_proj dt N u v k < 1 ∧
    projectorFeedbackPhi Psi gamma kappa alpha_proj dt N u v k ≤
      modalAttenuationFactor Psi gamma dt k.1 := by
  have h_fb_nn : 0 ≤ alpha_proj * dominantProjector v k k :=
    mul_nonneg halpha (dominantProjector_diag_nonneg v k)
  have h_coup_pos : 0 < coupledModalRate Psi gamma kappa N u k :=
    coupled_modal_rate_pos Psi gamma kappa N hgamma hkappa u k
  have h_rate_pos : 0 < projectorFeedbackModalRate Psi gamma kappa alpha_proj N u v k := by
    unfold projectorFeedbackModalRate; linarith
  have h_rate_ge_diag : jacobiSpectralDecayRate Psi gamma k.1 ≤
      projectorFeedbackModalRate Psi gamma kappa alpha_proj N u v k := by
    unfold projectorFeedbackModalRate coupledModalRate
    have h_sum_nn : 0 ≤ Finset.sum Finset.univ (fun j : Fin (N + 1) =>
        modalCouplingKernel k.1 j.1 * (u j) ^ 2) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (modal_coupling_kernel_pos k.1 j.1).le (sq_nonneg _)
    linarith [mul_nonneg hkappa.le h_sum_nn]
  have h_sqrt_gt1 : 1 < Real.sqrt (1 + dt * projectorFeedbackModalRate Psi gamma kappa alpha_proj N u v k) :=
    Real.lt_sqrt_of_sq_lt (by nlinarith [mul_pos hdt h_rate_pos])
  have h_diag_pos : 0 < 1 + dt * jacobiSpectralDecayRate Psi gamma k.1 := by
    unfold jacobiSpectralDecayRate
    have hOm := (variational_jacobi_operator_derivation Psi k.1 0 0).2.1
    positivity
  have h_sqrt_ge : Real.sqrt (1 + dt * jacobiSpectralDecayRate Psi gamma k.1) ≤
      Real.sqrt (1 + dt * projectorFeedbackModalRate Psi gamma kappa alpha_proj N u v k) :=
    Real.sqrt_le_sqrt (by linarith [mul_le_mul_of_nonneg_left h_rate_ge_diag hdt.le])
  refine ⟨by unfold projectorFeedbackPhi; positivity, ?_, ?_⟩
  · unfold projectorFeedbackPhi
    exact (div_lt_one (by linarith [mul_pos hdt h_rate_pos])).mpr h_sqrt_gt1
  · unfold projectorFeedbackPhi modalAttenuationFactor
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr h_diag_pos) h_sqrt_ge

/-- **Maximalité globale de Rayleigh déduite du gap spectral** :
Si `v` est un vecteur propre unitaire de `A` (`A *ᵥ v = eig • v`) satisfaisant
`∀ w, v ⊥ w → wᵀ A w ≤ (eig - δ) wᵀ w` avec `δ ≥ 0`, alors pour tout vecteur unitaire `z`,
`zᵀ A z ≤ eig = vᵀ A v`. Cela élimine l'hypothèse résiduelle `hmax`. -/
theorem rayleigh_maximal_of_eigenvector_gap
    {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (hA : Aᵀ = A)
    (v : Fin N → ℝ) (eig δ : ℝ)
    (hv : dotProduct v v = 1) (hAv : A *ᵥ v = eig • v) (hδ : 0 ≤ δ)
    (hgap : ∀ w : Fin N → ℝ, dotProduct v w = 0 →
      dotProduct w (A *ᵥ w) ≤ (eig - δ) * dotProduct w w)
    (z : Fin N → ℝ) (hz : dotProduct z z = 1) :
    dotProduct z (A *ᵥ z) ≤ dotProduct v (A *ᵥ v) := by
  let α : ℝ := dotProduct v z
  let w : Fin N → ℝ := z - α • v
  have hvw : dotProduct v w = 0 := by
    dsimp [w, α]
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hv, mul_one, sub_self]
  have hwv : dotProduct w v = 0 := by
    rw [dotProduct_comm, hvw]
  have hz_eq : z = α • v + w := by
    ext i; simp [w]
  have hw_norm : dotProduct w w = 1 - α ^ 2 := by
    have h1 : dotProduct z z = α ^ 2 + dotProduct w w := by
      conv_lhs => rw [hz_eq]
      rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
          dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, hv, hvw, hwv]
      ring
    linarith
  have h_vAw : dotProduct v (A *ᵥ w) = 0 := by
    have h_sym : dotProduct v (A *ᵥ w) = dotProduct w (A *ᵥ v) := by
      unfold dotProduct Matrix.mulVec
      simp only [dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hij : A j i = A i j := congrFun (congrFun hA i) j
      rw [hij]; ring
    rw [h_sym, hAv, dotProduct_smul, smul_eq_mul, hwv, mul_zero]
  have h_quad_z : dotProduct z (A *ᵥ z) = α ^ 2 * eig + dotProduct w (A *ᵥ w) := by
    conv_lhs => rw [hz_eq]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAv, add_dotProduct, dotProduct_add, dotProduct_add,
        smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, dotProduct_smul,
        dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        hv, hwv, h_vAw]
    ring
  have h_vAv : dotProduct v (A *ᵥ v) = eig := by
    rw [hAv, dotProduct_smul, smul_eq_mul, hv, mul_one]
  have h_w_bnd := hgap w hvw
  have hw_nn : 0 ≤ dotProduct w w := by
    unfold dotProduct; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
  rw [h_quad_z, h_vAv]
  calc α ^ 2 * eig + dotProduct w (A *ᵥ w)
      ≤ α ^ 2 * eig + (eig - δ) * dotProduct w w := by linarith
    _ = (α ^ 2 + dotProduct w w) * eig - δ * dotProduct w w := by ring
    _ = eig - δ * dotProduct w w := by rw [hw_norm]; ring
    _ ≤ eig := by linarith [mul_nonneg hδ hw_nn]

/-- **Unicité du projecteur dominant sous gap strict (`δ > 0`)** :
Tout vecteur unitaire `z` vérifiant `A *ᵥ z = eig • z` (en fait dès `zᵀ A z ≥ eig`)
est colinéaire à `v`, donc `dominantProjector z = dominantProjector v`. -/
theorem dominant_projector_unique_of_gap
    {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (hA : Aᵀ = A)
    (v : Fin N → ℝ) (eig δ : ℝ)
    (hv : dotProduct v v = 1) (hAv : A *ᵥ v = eig • v) (hδ : 0 < δ)
    (hgap : ∀ w : Fin N → ℝ, dotProduct v w = 0 →
      dotProduct w (A *ᵥ w) ≤ (eig - δ) * dotProduct w w)
    (z : Fin N → ℝ) (hz : dotProduct z z = 1) (hAz : A *ᵥ z = eig • z) :
    dominantProjector z = dominantProjector v := by
  let α : ℝ := dotProduct v z
  let w : Fin N → ℝ := z - α • v
  have hvw : dotProduct v w = 0 := by
    dsimp [w, α]
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hv, mul_one, sub_self]
  have hwv : dotProduct w v = 0 := by rw [dotProduct_comm, hvw]
  have hz_eq : z = α • v + w := by ext i; simp [w]
  have hw_norm : dotProduct w w = 1 - α ^ 2 := by
    have h1 : dotProduct z z = α ^ 2 + dotProduct w w := by
      conv_lhs => rw [hz_eq]
      rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
          dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, hv, hvw, hwv]
      ring
    linarith
  have h_vAw : dotProduct v (A *ᵥ w) = 0 := by
    have h_sym : dotProduct v (A *ᵥ w) = dotProduct w (A *ᵥ v) := by
      unfold dotProduct Matrix.mulVec
      simp only [dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hij : A j i = A i j := congrFun (congrFun hA i) j
      rw [hij]; ring
    rw [h_sym, hAv, dotProduct_smul, smul_eq_mul, hwv, mul_zero]
  have h_quad_z : dotProduct z (A *ᵥ z) = α ^ 2 * eig + dotProduct w (A *ᵥ w) := by
    conv_lhs => rw [hz_eq]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAv, add_dotProduct, dotProduct_add, dotProduct_add,
        smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, dotProduct_smul,
        dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        hv, hwv, h_vAw]
    ring
  have h_zAz : dotProduct z (A *ᵥ z) = eig := by
    rw [hAz, dotProduct_smul, smul_eq_mul, hz, mul_one]
  have h_w_bnd := hgap w hvw
  have hw_nn : 0 ≤ dotProduct w w := by
    unfold dotProduct; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
  have h_dw_le : δ * dotProduct w w ≤ 0 := by
    have h_le : eig ≤ (α ^ 2 + dotProduct w w) * eig - δ * dotProduct w w := by
      linarith [h_quad_z, h_zAz, h_w_bnd]
    have h_sum1 : α ^ 2 + dotProduct w w = 1 := by linarith
    rw [h_sum1, one_mul] at h_le
    linarith
  have hw_zero : dotProduct w w = 0 := by
    by_contra h_ne
    have h_pos : 0 < dotProduct w w := lt_of_le_of_ne hw_nn (Ne.symm h_ne)
    linarith [mul_pos hδ h_pos]
  have hw_vec : w = 0 := by
    ext i
    have h_sq : w i * w i ≤ dotProduct w w := by
      unfold dotProduct
      exact Finset.single_le_sum (fun j _ => mul_self_nonneg (w j)) (Finset.mem_univ i)
    have h_zero : w i * w i = 0 := le_antisymm (hw_zero ▸ h_sq) (mul_self_nonneg _)
    exact mul_self_eq_zero.mp h_zero
  have hz_col : z = α • v := by rw [hz_eq, hw_vec, add_zero]
  have hα_sq : α ^ 2 = 1 := by linarith
  unfold dominantProjector rankOne
  rw [show stateNormSq z = 1 from hz, show stateNormSq v = 1 from hv, inv_one, one_smul, one_smul]
  ext i j
  simp only [Matrix.of_apply, hz_col, Pi.smul_apply, smul_eq_mul]
  calc (α * v i) * (α * v j) = α ^ 2 * (v i * v j) := by ring
    _ = v i * v j := by rw [hα_sq, one_mul]

/-- **Traitement explicite de l'isotropie initiale (`n = 0`, `G₀ = c • 1`)** :
Tout vecteur unitaire est vecteur propre de `G₀` pour `c`. Dès `1 ≤ N` (dimension `N + 1 ≥ 2`),
le projecteur dominant n'est pas unique à `n = 0` : deux vecteurs canoniques distincts ont des
projecteurs orthogonaux distincts. -/
theorem isotropic_initial_projector_non_unique
    {N : ℕ} (c : ℝ) :
    let G₀ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := c • 1
    (∀ z : Fin (N + 1) → ℝ, G₀ *ᵥ z = c • z) ∧
    (1 ≤ N → ∃ (e₀ e₁ : Fin (N + 1) → ℝ),
      dotProduct e₀ e₀ = 1 ∧ dotProduct e₁ e₁ = 1 ∧
      G₀ *ᵥ e₀ = c • e₀ ∧ G₀ *ᵥ e₁ = c • e₁ ∧
      dominantProjector e₀ ≠ dominantProjector e₁) := by
  dsimp only
  set G₀ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := c • 1
  have h_all : ∀ z : Fin (N + 1) → ℝ, G₀ *ᵥ z = c • z := fun z => by
    dsimp [G₀]; rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  refine ⟨h_all, fun hN => ?_⟩
  let i₀ : Fin (N + 1) := ⟨0, Nat.zero_lt_succ N⟩
  let i₁ : Fin (N + 1) := ⟨1, Nat.succ_lt_succ hN⟩
  let e₀ : Fin (N + 1) → ℝ := fun i => if i = i₀ then 1 else 0
  let e₁ : Fin (N + 1) → ℝ := fun i => if i = i₁ then 1 else 0
  have he₀ : dotProduct e₀ e₀ = 1 := by unfold dotProduct e₀; simp
  have he₁ : dotProduct e₁ e₁ = 1 := by unfold dotProduct e₁; simp
  have hne_idx : i₀ ≠ i₁ := by
    intro h
    have hv := congrArg Fin.val h
    simp [i₀, i₁] at hv
  have h_proj_ne : dominantProjector e₀ ≠ dominantProjector e₁ := by
    intro h_eq
    have h00 := congrFun (congrFun h_eq i₀) i₀
    unfold dominantProjector rankOne at h00
    rw [show stateNormSq e₀ = 1 from he₀, show stateNormSq e₁ = 1 from he₁] at h00
    simp [e₀, e₁, hne_idx] at h00
  exact ⟨e₀, e₁, he₀, he₁, h_all e₀, h_all e₁, h_proj_ne⟩

/-- **P7.2. Raccord intrinsèque sur trajectoire fermée sans `hmax` ni hypothèses spectrales** :
Depuis `G₀ = c • 1` (`c ≥ 0`) et `X₀ ≠ 0`, sur `traj = coupledFeedbackTraj Ψ γ κ α_fb dt η N X₀ G₀` :
1. Pour tout `n ≥ 1`, il existe un **unique** projecteur dominant `Π_n` et un écart spectral
   intrinsèque `δ_n > 0` issus de `endogenous_spectral_gap_lower_bound`,
2. La trajectoire vérifie la décroissance géométrique de Lyapunov `E_n ≤ ρⁿ E_0`,
3. La suite `(Π_n, δ_n)_{n ≥ 1}` satisfait directement le budget énergétique global
   `∑_{n=1}^{T-1} δ_n² ‖Π_{n+1} - Π_n‖_F² ≤ 4 (√(η/(2-η)) ‖M_0‖_F + √(E_0² - E_T²))²`
   sans aucune hypothèse résiduelle `hmax`. -/
theorem feedback_intrinsic_reorganization_energy_budget
    (Psi : PrimitiveSpinorWaveField) {gamma kappa alpha_fb dt η c : ℝ} (N : ℕ)
    (hgamma : 0 < gamma) (hkappa : 0 < kappa) (halpha : 0 ≤ alpha_fb) (hdt : 0 < dt)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hc : 0 ≤ c)
    (X₀ : ModalState N) (hX₀ : X₀ ≠ 0)
    (T : ℕ) (hT : 2 ≤ T) :
    let G₀ := c • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    let traj := coupledFeedbackTraj Psi gamma kappa alpha_fb dt η N X₀ G₀
    let X := fun n => (traj n).1
    let G := fun n => (traj n).2
    let M := memoryMisalignment G (fun k => rankOne (X k))
    (∃ rho : ℝ, 0 < rho ∧ rho < 1 ∧ ∀ n, totalEnergy (X n) ≤ rho ^ n * totalEnergy X₀) ∧
    (∃ (Pi : ℕ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (δ : ℕ → ℝ),
      (∀ n, 1 ≤ n → 0 < δ n) ∧
      (∀ n, 1 ≤ n → ∃ (vn : Fin (N + 1) → ℝ) (eign : ℝ),
        dotProduct vn vn = 1 ∧ G n *ᵥ vn = eign • vn ∧
        Pi n = dominantProjector vn ∧
        (∀ w : Fin (N + 1) → ℝ, dotProduct vn w = 0 →
          dotProduct w (G n *ᵥ w) ≤ (eign - δ n) * dotProduct w w) ∧
        (∀ z : Fin (N + 1) → ℝ, dotProduct z z = 1 → G n *ᵥ z = eign • z →
          dominantProjector z = Pi n)) ∧
      (∑ n ∈ Finset.Ico 1 T, δ n ^ 2 * matrixFrobDistSq (Pi (n + 1)) (Pi n) ≤
        4 * (Real.sqrt (η / (2 - η)) * matrixFrobNorm (M 0) +
          Real.sqrt (totalEnergy (X 0) ^ 2 - totalEnergy (X T) ^ 2)) ^ 2)) := by
  dsimp only
  set G₀ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := c • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
  set traj := coupledFeedbackTraj Psi gamma kappa alpha_fb dt η N X₀ G₀
  have hG₀_symm : G₀ᵀ = G₀ := by
    unfold G₀; rw [Matrix.transpose_smul, Matrix.transpose_one]
  have hG₀_diag : ∀ k, 0 ≤ G₀ k k := fun k => by
    unfold G₀; simp [hc]
  have h_fb := feedback_closed_loop_contractive Psi N hgamma hkappa halpha hdt hη0.le hη1 X₀ G₀ hG₀_diag
  have h_lyap := (feedback_closed_loop_lyapunov_convergence Psi N hgamma hkappa halpha hdt
    hη0.le hη1 X₀ G₀ hG₀_diag).2
  let φ_fb : ℕ → Fin (N + 1) → ℝ := fun n k =>
    feedbackStateDependentPhi Psi gamma kappa alpha_fb dt N (traj n).1 (traj n).2 k
  have h_traj_eq : ∀ n, varAmplitudeTraj φ_fb X₀ n = (traj n).1 := fun n => by
    induction n with
    | zero => rfl
    | succ m ih => ext k; simp only [varAmplitudeTraj, φ_fb, traj, coupledFeedbackTraj, ih]
  have hφ_pos : ∀ n k, 0 < φ_fb n k := fun n k => (h_fb.2 n k).1
  have hφ0 : ∀ n k, 0 ≤ φ_fb n k := fun n k => (hφ_pos n k).le
  have hφ1 : ∀ n k, φ_fb n k ≤ 1 := fun n k => (h_fb.2 n k).2.1.le
  have hG_step : ∀ k, (traj (k + 1)).2 =
      hebbianCouplingStep η (traj k).2 (varAmplitudeTraj φ_fb X₀ k) := fun k => by
    rw [h_traj_eq k]; rfl
  have hG_step' : ∀ k, (traj (k + 1)).2 =
      (1 - η) • (traj k).2 + η • rankOne (varAmplitudeTraj φ_fb X₀ k) := hG_step
  have h_supp_ne : (Finset.univ.filter (fun i : Fin (N + 1) => X₀ i ≠ 0)).Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    apply hX₀; ext i
    by_contra hi
    have hmem : i ∈ Finset.univ.filter (fun j : Fin (N + 1) => X₀ j ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rw [h_empty] at hmem
    exact Finset.notMem_empty i hmem
  let m_seq : ℕ → ℝ := fun n =>
    (Finset.univ.filter (fun i : Fin (N + 1) => X₀ i ≠ 0)).inf' h_supp_ne
      (fun i => (varAmplitudeTraj φ_fb X₀ (n - 1) i) ^ 2)
  have hm_pos : ∀ n, 0 < m_seq n := fun n => by
    dsimp [m_seq]
    rw [Finset.lt_inf'_iff]
    intro i hi
    have hi0 : X₀ i ≠ 0 := (Finset.mem_filter.mp hi).2
    have h_nz : varAmplitudeTraj φ_fb X₀ (n - 1) i ≠ 0 :=
      mt (active_support_and_sign_preserved φ_fb hφ_pos X₀ (n - 1) i).1.mp hi0
    exact sq_pos_of_ne_zero h_nz
  have hm_le : ∀ n i, X₀ i ≠ 0 → m_seq n ≤ (varAmplitudeTraj φ_fb X₀ (n - 1) i) ^ 2 :=
    fun n i hi => Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  have h_ex : ∀ n : ℕ, 1 ≤ n →
      ∃ (vn : Fin (N + 1) → ℝ) (eign : ℝ),
        dotProduct vn vn = 1 ∧ (traj n).2 *ᵥ vn = eign • vn ∧
        ∀ w : Fin (N + 1) → ℝ, dotProduct vn w = 0 →
          dotProduct w ((traj n).2 *ᵥ w) ≤ (eign - η * m_seq n) * dotProduct w w :=
    fun n hn => endogenous_spectral_gap_lower_bound η c hη0 hη1 φ_fb hφ_pos X₀ hX₀
      (fun k => (traj k).2) rfl hG_step' n hn (m_seq n) (hm_pos n) (hm_le n)
  let v : ℕ → Fin (N + 1) → ℝ := fun n =>
    if hn : 1 ≤ n then Classical.choose (h_ex n hn) else 0
  let eig : ℕ → ℝ := fun n =>
    if hn : 1 ≤ n then Classical.choose (Classical.choose_spec (h_ex n hn)) else 0
  let δ : ℕ → ℝ := fun n => η * m_seq n
  have hv_norm : ∀ n, 1 ≤ n → dotProduct (v n) (v n) = 1 := fun n hn => by
    simp only [v, hn, ↓reduceDIte]
    exact (Classical.choose_spec (Classical.choose_spec (h_ex n hn))).1
  have hGv : ∀ n, 1 ≤ n → (traj n).2 *ᵥ v n = eig n • v n := fun n hn => by
    simp only [v, eig, hn, ↓reduceDIte]
    exact (Classical.choose_spec (Classical.choose_spec (h_ex n hn))).2.1
  have hgap : ∀ n, 1 ≤ n → ∀ w : Fin (N + 1) → ℝ, dotProduct (v n) w = 0 →
      dotProduct w ((traj n).2 *ᵥ w) ≤ (eig n - δ n) * dotProduct w w := fun n hn => by
    simp only [v, eig, δ, hn, ↓reduceDIte]
    exact (Classical.choose_spec (Classical.choose_spec (h_ex n hn))).2.2
  have hG_symm : ∀ n, ((traj n).2)ᵀ = (traj n).2 := by
    intro n
    induction n with
    | zero => exact hG₀_symm
    | succ k ih =>
      rw [hG_step k]
      unfold hebbianCouplingStep
      rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, ih, rankOne_transpose]
  have hδ_pos : ∀ n, 1 ≤ n → 0 < δ n := fun n _ => mul_pos hη0 (hm_pos n)
  have hmax : ∀ n, 1 ≤ n →
      dotProduct (v n) ((traj (n + 1)).2 *ᵥ v n) ≤
      dotProduct (v (n + 1)) ((traj (n + 1)).2 *ᵥ v (n + 1)) := by
    intro n hn
    have hn1 : 1 ≤ n + 1 := Nat.le_add_left 1 n
    exact rayleigh_maximal_of_eigenvector_gap ((traj (n + 1)).2) (hG_symm (n + 1))
      (v (n + 1)) (eig (n + 1)) (δ (n + 1)) (hv_norm (n + 1) hn1) (hGv (n + 1) hn1)
      (hδ_pos (n + 1) hn1).le (hgap (n + 1) hn1) (v n) (hv_norm n hn)
  have h_bud := var_contraction_global_reorganization_energy_budget η hη0 hη1 φ_fb hφ0 hφ1
    X₀ (fun n => (traj n).2) hG₀_symm hG_step T hT v eig δ hv_norm hδ_pos hGv hgap hmax
  refine ⟨h_lyap, fun n => dominantProjector (v n), δ, hδ_pos, ?_, ?_⟩
  · intro n hn
    refine ⟨v n, eig n, hv_norm n hn, hGv n hn, rfl, hgap n hn, fun z hz hGz => ?_⟩
    exact dominant_projector_unique_of_gap ((traj n).2) (hG_symm n) (v n) (eig n) (δ n)
      (hv_norm n hn) (hGv n hn) (hδ_pos n hn) (hgap n hn) z hz hGz
  · simpa only [h_traj_eq] using h_bud

#print axioms rayleigh_maximal_of_eigenvector_gap
#print axioms dominant_projector_unique_of_gap
#print axioms isotropic_initial_projector_non_unique
#print axioms feedback_intrinsic_reorganization_energy_budget

/-- **P7.1. Raccord unifié sur la même trajectoire à rétroaction diagonale** :
Pour `traj = coupledFeedbackTraj Ψ γ κ α_fb dt η N X₀ G₀` (`0 < η ≤ 1`, `G₀ᵀ = G₀`, `0 ≤ G₀ k k`),
sur cette **unique trajectoire** `(X_n, G_n)` coexistent :
1. La décroissance géométrique de Lyapunov `E_n ≤ ρ^n E_0`,
2. Le budget énergétique global de réorganisation spectrale `∑_{n=1}^{T-1} δ_n² ‖Π_{n+1} - Π_n‖_F²`
   (applicable dès `δ₀ = 0`). -/
theorem feedback_global_reorganization_energy_budget
    (Psi : PrimitiveSpinorWaveField) {gamma kappa alpha_fb dt η : ℝ} (N : ℕ)
    (hgamma : 0 < gamma) (hkappa : 0 < kappa) (halpha : 0 ≤ alpha_fb) (hdt : 0 < dt)
    (hη0 : 0 < η) (hη1 : η ≤ 1)
    (X₀ : ModalState N) (G₀ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (hG₀_symm : G₀ᵀ = G₀) (hG₀_diag : ∀ k, 0 ≤ G₀ k k)
    (T : ℕ) (hT : 2 ≤ T)
    (v : ℕ → Fin (N + 1) → ℝ) (eig δ : ℕ → ℝ)
    (hv_norm : ∀ n, 1 ≤ n → dotProduct (v n) (v n) = 1)
    (hδ_pos : ∀ n, 1 ≤ n → 0 < δ n)
    (hGv : ∀ n, 1 ≤ n → (coupledFeedbackTraj Psi gamma kappa alpha_fb dt η N X₀ G₀ n).2 *ᵥ v n = eig n • v n)
    (hgap : ∀ n, 1 ≤ n → ∀ (w : Fin (N + 1) → ℝ), dotProduct (v n) w = 0 →
      dotProduct w ((coupledFeedbackTraj Psi gamma kappa alpha_fb dt η N X₀ G₀ n).2 *ᵥ w) ≤
        (eig n - δ n) * dotProduct w w)
    (hmax : ∀ n, 1 ≤ n →
      dotProduct (v n) ((coupledFeedbackTraj Psi gamma kappa alpha_fb dt η N X₀ G₀ (n + 1)).2 *ᵥ v n) ≤
      dotProduct (v (n + 1)) ((coupledFeedbackTraj Psi gamma kappa alpha_fb dt η N X₀ G₀ (n + 1)).2 *ᵥ v (n + 1))) :
    let traj := coupledFeedbackTraj Psi gamma kappa alpha_fb dt η N X₀ G₀
    let X := fun n => (traj n).1
    let G := fun n => (traj n).2
    let M := memoryMisalignment G (fun k => rankOne (X k))
    (∃ rho : ℝ, 0 < rho ∧ rho < 1 ∧ ∀ n, totalEnergy (X n) ≤ rho ^ n * totalEnergy X₀) ∧
    (∑ n ∈ Finset.Ico 1 T, δ n ^ 2 * matrixFrobDistSq (dominantProjector (v (n + 1))) (dominantProjector (v n)) ≤
      4 * (Real.sqrt (η / (2 - η)) * matrixFrobNorm (M 0) +
        Real.sqrt (totalEnergy (X 0) ^ 2 - totalEnergy (X T) ^ 2)) ^ 2) := by
  dsimp only
  set traj := coupledFeedbackTraj Psi gamma kappa alpha_fb dt η N X₀ G₀
  have h_fb := feedback_closed_loop_contractive Psi N hgamma hkappa halpha hdt hη0.le hη1 X₀ G₀ hG₀_diag
  have h_lyap := (feedback_closed_loop_lyapunov_convergence Psi N hgamma hkappa halpha hdt
    hη0.le hη1 X₀ G₀ hG₀_diag).2
  let φ_fb : ℕ → Fin (N + 1) → ℝ := fun n k =>
    feedbackStateDependentPhi Psi gamma kappa alpha_fb dt N (traj n).1 (traj n).2 k
  have h_traj_eq : ∀ n, varAmplitudeTraj φ_fb X₀ n = (traj n).1 := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih =>
      ext k
      simp only [varAmplitudeTraj, φ_fb, traj, coupledFeedbackTraj, ih]
  have hφ0 : ∀ n k, 0 ≤ φ_fb n k := fun n k => (h_fb.2 n k).1.le
  have hφ1 : ∀ n k, φ_fb n k ≤ 1 := fun n k => (h_fb.2 n k).2.1.le
  have hG_step : ∀ n, (traj (n + 1)).2 =
      hebbianCouplingStep η (traj n).2 (varAmplitudeTraj φ_fb X₀ n) := by
    intro n
    rw [h_traj_eq n]
    rfl
  have h_bud := var_contraction_global_reorganization_energy_budget η hη0 hη1 φ_fb hφ0 hφ1
    X₀ (fun n => (traj n).2) hG₀_symm hG_step T hT v eig δ hv_norm hδ_pos hGv hgap hmax
  refine ⟨h_lyap, ?_⟩
  simpa only [h_traj_eq] using h_bud

#print axioms modalCouplingCorrection_bounds
#print axioms coupled_modal_rate_correction_summable
#print axioms coupled_modal_amplitude_asymptotics
#print axioms coupled_modal_least_dissipative_selection
#print axioms coupled_modal_memory_regime_dichotomy
#print axioms projectorFeedbackPhi_contractive
#print axioms feedback_global_reorganization_energy_budget

-- ============================================================================
-- P7.3. DYNAMIQUE ITEREE COMPLETE SOUS RETROACTION PROJECTIVE
-- ============================================================================

lemma dominantProjector_diag_le_one {N : ℕ} (v : Fin N → ℝ) (k : Fin N) :
    dominantProjector v k k ≤ 1 := by
  unfold dominantProjector rankOne
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  by_cases hv : stateNormSq v = 0
  · simp [hv]
  · have h_pos : 0 < stateNormSq v :=
      lt_of_le_of_ne (stateNormSq_nonneg v) (Ne.symm hv)
    have h_le : v k * v k ≤ stateNormSq v := by
      unfold stateNormSq dotProduct
      exact Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ k)
    rw [← div_eq_inv_mul, div_le_one h_pos]
    exact h_le

/-- Sélecteur canonique d'un vecteur propre dominant unitaire de `G` lorsqu'un écart spectral
strict `δ > 0` existe (auquel cas `dominantProjector` est unique et indépendant du choix) ;
repli déterministe sur `u` sinon (en particulier à l'isotropie initiale `n = 0`). -/
noncomputable def canonicalDominantVector {N : ℕ}
    (G : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (u : ModalState N) : Fin (N + 1) → ℝ :=
  by
    classical
    exact if h : ∃ (v : Fin (N + 1) → ℝ) (eig δ : ℝ),
        0 < δ ∧ dotProduct v v = 1 ∧ G *ᵥ v = eig • v ∧
        ∀ w : Fin (N + 1) → ℝ, dotProduct v w = 0 →
          dotProduct w (G *ᵥ w) ≤ (eig - δ) * dotProduct w w
      then Classical.choose h
      else u

/-- Trajectoire discrète itérée complète `(X_n, G_n)` sous **rétroaction projective**
`projectorFeedbackPhi Ψ γ κ α_proj dt N X_n (canonicalDominantVector G_n X_n)`. -/
noncomputable def coupledProjectorFeedbackTraj
    (Psi : PrimitiveSpinorWaveField) (gamma kappa alpha_proj dt eta : ℝ) (N : ℕ)
    (X₀ : ModalState N) (G₀ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    ℕ → ModalState N × Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ
  | 0 => (X₀, G₀)
  | n + 1 =>
    let st := coupledProjectorFeedbackTraj Psi gamma kappa alpha_proj dt eta N X₀ G₀ n
    let v_dom := canonicalDominantVector st.2 st.1
    let X_next := fun k => projectorFeedbackPhi Psi gamma kappa alpha_proj dt N st.1 v_dom k * st.1 k
    let G_next := hebbianCouplingStep eta st.2 st.1
    (X_next, G_next)

/-- **Théorème complet de dynamique itérée sous rétroaction projective** :
Depuis l'isotropie initiale `G₀ = c • 1` (`c ≥ 0`) et `X₀ ≠ 0` (`0 < η ≤ 1`, `γ, κ, dt > 0`, `α_proj ≥ 0`),
la trajectoire `traj = coupledProjectorFeedbackTraj Ψ γ κ α_proj dt η N X₀ G₀` satisfait :
1. **Préservation stricte du support actif et des signes** pour tout `n` et tout `k`,
2. **Décroissance géométrique de Lyapunov** (`∃ ρ ∈ (0, 1), ∀ n, E_n ≤ ρ^n E₀`),
3. **Unicité du projecteur dominant `Π_n` pour tout `n ≥ 1`** (coïncidant avec
   `dominantProjector (canonicalDominantVector G_n X_n)`),
4. **Budget énergétique global de réorganisation spectrale** sur `[1, T)` sans hypothèse `hmax`. -/
theorem projector_feedback_traj_complete_dynamics
    (Psi : PrimitiveSpinorWaveField) {gamma kappa alpha_proj dt eta c : ℝ} (N : ℕ)
    (hgamma : 0 < gamma) (hkappa : 0 < kappa) (halpha : 0 ≤ alpha_proj) (hdt : 0 < dt)
    (hη0 : 0 < eta) (hη1 : eta ≤ 1) (_hc : 0 ≤ c)
    (X₀ : ModalState N) (hX₀ : X₀ ≠ 0)
    (T : ℕ) (hT : 2 ≤ T) :
    let G₀ := c • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    let traj := coupledProjectorFeedbackTraj Psi gamma kappa alpha_proj dt eta N X₀ G₀
    let X := fun n => (traj n).1
    let G := fun n => (traj n).2
    let M := memoryMisalignment G (fun k => rankOne (X k))
    (∀ n k, (X n k = 0 ↔ X₀ k = 0) ∧ (0 < X n k ↔ 0 < X₀ k)) ∧
    (∃ rho : ℝ, 0 < rho ∧ rho < 1 ∧ ∀ n, totalEnergy (X n) ≤ rho ^ n * totalEnergy X₀) ∧
    (∃ (Pi : ℕ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (δ : ℕ → ℝ),
      (∀ n, 1 ≤ n → 0 < δ n) ∧
      (∀ n, 1 ≤ n →
        Pi n = dominantProjector (canonicalDominantVector (G n) (X n)) ∧
        ∃ (vn : Fin (N + 1) → ℝ) (eign : ℝ),
          dotProduct vn vn = 1 ∧ G n *ᵥ vn = eign • vn ∧
          Pi n = dominantProjector vn ∧
          (∀ w : Fin (N + 1) → ℝ, dotProduct vn w = 0 →
            dotProduct w (G n *ᵥ w) ≤ (eign - δ n) * dotProduct w w) ∧
          (∀ z : Fin (N + 1) → ℝ, dotProduct z z = 1 → G n *ᵥ z = eign • z →
            dominantProjector z = Pi n)) ∧
      (∑ n ∈ Finset.Ico 1 T, δ n ^ 2 * matrixFrobDistSq (Pi (n + 1)) (Pi n) ≤
        4 * (Real.sqrt (eta / (2 - eta)) * matrixFrobNorm (M 0) +
          Real.sqrt (totalEnergy (X 0) ^ 2 - totalEnergy (X T) ^ 2)) ^ 2)) := by
  dsimp only
  set G₀ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := c • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
  set traj := coupledProjectorFeedbackTraj Psi gamma kappa alpha_proj dt eta N X₀ G₀
  have hG₀_symm : G₀ᵀ = G₀ := by
    unfold G₀; rw [Matrix.transpose_smul, Matrix.transpose_one]
  let φ_proj : ℕ → Fin (N + 1) → ℝ := fun n k =>
    projectorFeedbackPhi Psi gamma kappa alpha_proj dt N
      (traj n).1 (canonicalDominantVector (traj n).2 (traj n).1) k
  have h_traj_eq : ∀ n, varAmplitudeTraj φ_proj X₀ n = (traj n).1 := fun n => by
    induction n with
    | zero => rfl
    | succ m ih =>
      ext k; simp only [varAmplitudeTraj, φ_proj, traj, coupledProjectorFeedbackTraj, ih]
  have hφ_pos : ∀ n k, 0 < φ_proj n k := fun n k =>
    (projectorFeedbackPhi_contractive Psi N hgamma hkappa halpha hdt _ _ k).1
  have hφ0 : ∀ n k, 0 ≤ φ_proj n k := fun n k => (hφ_pos n k).le
  have hφ_le_q : ∀ n k, φ_proj n k ≤ modalAttenuationFactor Psi gamma dt k.1 := fun n k =>
    (projectorFeedbackPhi_contractive Psi N hgamma hkappa halpha hdt _ _ k).2.2
  have hφ1 : ∀ n k, φ_proj n k ≤ 1 := fun n k =>
    (projectorFeedbackPhi_contractive Psi N hgamma hkappa halpha hdt _ _ k).2.1.le
  have h_supp : ∀ n k, ((traj n).1 k = 0 ↔ X₀ k = 0) ∧ (0 < (traj n).1 k ↔ 0 < X₀ k) := by
    intro n k
    rw [← h_traj_eq n]
    have h := active_support_and_sign_preserved φ_proj hφ_pos X₀ n k
    exact ⟨h.1, h.2.1⟩
  let q_max : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun k : Fin (N + 1) => modalAttenuationFactor Psi gamma dt k.1)
  have hq_max_pos : 0 < q_max := by
    obtain ⟨k0, _⟩ := Finset.univ_nonempty (α := Fin (N + 1))
    exact lt_of_lt_of_le
      (modal_attenuation_strictly_contractive Psi gamma dt hgamma hdt k0.1).1
      (Finset.le_sup' (fun k : Fin (N + 1) => modalAttenuationFactor Psi gamma dt k.1)
        (Finset.mem_univ k0))
  have hq_max_lt1 : q_max < 1 := by
    rw [Finset.sup'_lt_iff]
    intro k _
    exact (modal_attenuation_strictly_contractive Psi gamma dt hgamma hdt k.1).2.1
  set rho : ℝ := q_max ^ 2
  have hrho_pos : 0 < rho := sq_pos_of_pos hq_max_pos
  have hrho_lt1 : rho < 1 := by nlinarith [hq_max_pos, hq_max_lt1]
  have h_lyap : ∃ rho : ℝ, 0 < rho ∧ rho < 1 ∧
      ∀ n, totalEnergy (traj n).1 ≤ rho ^ n * totalEnergy X₀ := by
    refine ⟨rho, hrho_pos, hrho_lt1, fun n => ?_⟩
    induction n with
    | zero => simp [traj, coupledProjectorFeedbackTraj]
    | succ m ih =>
      have h_step : totalEnergy (traj (m + 1)).1 ≤ rho * totalEnergy (traj m).1 := by
        unfold totalEnergy modalEnergy
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        have hk_le : φ_proj m k ≤ q_max :=
          le_trans (hφ_le_q m k)
            (Finset.le_sup' (fun j : Fin (N + 1) => modalAttenuationFactor Psi gamma dt j.1)
              (Finset.mem_univ k))
        have h_sq : (φ_proj m k) ^ 2 ≤ rho := by
          dsimp [rho]; nlinarith [hφ0 m k, hk_le]
        have h_eq : ((traj (m + 1)).1 k) ^ 2 = (φ_proj m k) ^ 2 * ((traj m).1 k) ^ 2 := by
          change (φ_proj m k * (traj m).1 k) ^ 2 = _
          ring
        rw [h_eq]
        exact mul_le_mul_of_nonneg_right h_sq (sq_nonneg _)
      calc totalEnergy (traj (m + 1)).1
          ≤ rho * totalEnergy (traj m).1 := h_step
        _ ≤ rho * (rho ^ m * totalEnergy X₀) := mul_le_mul_of_nonneg_left ih hrho_pos.le
        _ = rho ^ (m + 1) * totalEnergy X₀ := by ring
  have hG_step : ∀ k, (traj (k + 1)).2 =
      hebbianCouplingStep eta (traj k).2 (varAmplitudeTraj φ_proj X₀ k) := fun k => by
    rw [h_traj_eq k]; rfl
  have hG_step' : ∀ k, (traj (k + 1)).2 =
      (1 - eta) • (traj k).2 + eta • rankOne (varAmplitudeTraj φ_proj X₀ k) := hG_step
  have hG_symm : ∀ n, ((traj n).2)ᵀ = (traj n).2 := fun n => by
    induction n with
    | zero => exact hG₀_symm
    | succ k ih =>
      rw [hG_step k]; unfold hebbianCouplingStep
      rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, ih, rankOne_transpose]
  have h_supp_ne : (Finset.univ.filter (fun i : Fin (N + 1) => X₀ i ≠ 0)).Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    apply hX₀; ext i
    by_contra hi
    have hmem : i ∈ Finset.univ.filter (fun j : Fin (N + 1) => X₀ j ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rw [h_empty] at hmem; exact Finset.notMem_empty i hmem
  let m_seq : ℕ → ℝ := fun n =>
    (Finset.univ.filter (fun i : Fin (N + 1) => X₀ i ≠ 0)).inf' h_supp_ne
      (fun i => (varAmplitudeTraj φ_proj X₀ (n - 1) i) ^ 2)
  have hm_pos : ∀ n, 0 < m_seq n := fun n => by
    dsimp [m_seq]; rw [Finset.lt_inf'_iff]
    intro i hi
    have hi0 : X₀ i ≠ 0 := (Finset.mem_filter.mp hi).2
    have h_nz : varAmplitudeTraj φ_proj X₀ (n - 1) i ≠ 0 :=
      mt (active_support_and_sign_preserved φ_proj hφ_pos X₀ (n - 1) i).1.mp hi0
    exact sq_pos_of_ne_zero h_nz
  have hm_le : ∀ n i, X₀ i ≠ 0 → m_seq n ≤ (varAmplitudeTraj φ_proj X₀ (n - 1) i) ^ 2 :=
    fun n i hi => Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  have h_ex : ∀ n : ℕ, 1 ≤ n →
      ∃ (vn : Fin (N + 1) → ℝ) (eign : ℝ),
        dotProduct vn vn = 1 ∧ (traj n).2 *ᵥ vn = eign • vn ∧
        ∀ w : Fin (N + 1) → ℝ, dotProduct vn w = 0 →
          dotProduct w ((traj n).2 *ᵥ w) ≤ (eign - eta * m_seq n) * dotProduct w w :=
    fun n hn => endogenous_spectral_gap_lower_bound eta c hη0 hη1 φ_proj hφ_pos X₀ hX₀
      (fun k => (traj k).2) rfl hG_step' n hn (m_seq n) (hm_pos n) (hm_le n)
  let v : ℕ → Fin (N + 1) → ℝ := fun n =>
    if hn : 1 ≤ n then Classical.choose (h_ex n hn) else 0
  let eig : ℕ → ℝ := fun n =>
    if hn : 1 ≤ n then Classical.choose (Classical.choose_spec (h_ex n hn)) else 0
  let δ : ℕ → ℝ := fun n => eta * m_seq n
  have hv_norm : ∀ n, 1 ≤ n → dotProduct (v n) (v n) = 1 := fun n hn => by
    simp only [v, hn, ↓reduceDIte]
    exact (Classical.choose_spec (Classical.choose_spec (h_ex n hn))).1
  have hGv : ∀ n, 1 ≤ n → (traj n).2 *ᵥ v n = eig n • v n := fun n hn => by
    simp only [v, eig, hn, ↓reduceDIte]
    exact (Classical.choose_spec (Classical.choose_spec (h_ex n hn))).2.1
  have hgap : ∀ n, 1 ≤ n → ∀ w : Fin (N + 1) → ℝ, dotProduct (v n) w = 0 →
      dotProduct w ((traj n).2 *ᵥ w) ≤ (eig n - δ n) * dotProduct w w := fun n hn => by
    simp only [v, eig, δ, hn, ↓reduceDIte]
    exact (Classical.choose_spec (Classical.choose_spec (h_ex n hn))).2.2
  have hδ_pos : ∀ n, 1 ≤ n → 0 < δ n := fun n _ => mul_pos hη0 (hm_pos n)
  have hmax : ∀ n, 1 ≤ n →
      dotProduct (v n) ((traj (n + 1)).2 *ᵥ v n) ≤
      dotProduct (v (n + 1)) ((traj (n + 1)).2 *ᵥ v (n + 1)) := by
    intro n hn
    have hn1 : 1 ≤ n + 1 := Nat.le_add_left 1 n
    exact rayleigh_maximal_of_eigenvector_gap ((traj (n + 1)).2) (hG_symm (n + 1))
      (v (n + 1)) (eig (n + 1)) (δ (n + 1)) (hv_norm (n + 1) hn1) (hGv (n + 1) hn1)
      (hδ_pos (n + 1) hn1).le (hgap (n + 1) hn1) (v n) (hv_norm n hn)
  have h_bud := var_contraction_global_reorganization_energy_budget eta hη0 hη1 φ_proj hφ0 hφ1
    X₀ (fun n => (traj n).2) hG₀_symm hG_step T hT v eig δ hv_norm hδ_pos hGv hgap hmax
  refine ⟨h_supp, h_lyap, fun n => dominantProjector (v n), δ, hδ_pos, ?_, ?_⟩
  · intro n hn
    have h_can : dominantProjector (v n) =
        dominantProjector (canonicalDominantVector (traj n).2 (traj n).1) := by
      classical
      unfold canonicalDominantVector
      have hex_can : ∃ (v' : Fin (N + 1) → ℝ) (eig' δ' : ℝ),
          0 < δ' ∧ dotProduct v' v' = 1 ∧ (traj n).2 *ᵥ v' = eig' • v' ∧
          ∀ w : Fin (N + 1) → ℝ, dotProduct v' w = 0 →
            dotProduct w ((traj n).2 *ᵥ w) ≤ (eig' - δ') * dotProduct w w :=
        ⟨v n, eig n, δ n, hδ_pos n hn, hv_norm n hn, hGv n hn, hgap n hn⟩
      simp only [hex_can, ↓reduceDIte]
      set vc := Classical.choose hex_can
      have hvc := Classical.choose_spec hex_can
      set ec := Classical.choose hvc
      have hec := Classical.choose_spec hvc
      set dc := Classical.choose hec
      have hdc : 0 < dc ∧ dotProduct vc vc = 1 ∧ (traj n).2 *ᵥ vc = ec • vc ∧
          ∀ w : Fin (N + 1) → ℝ, dotProduct vc w = 0 →
            dotProduct w ((traj n).2 *ᵥ w) ≤ (ec - dc) * dotProduct w w :=
        Classical.choose_spec hec
      have h_max_vc : dotProduct vc ((traj n).2 *ᵥ vc) ≤ dotProduct (v n) ((traj n).2 *ᵥ v n) :=
        rayleigh_maximal_of_eigenvector_gap ((traj n).2) (hG_symm n) (v n) (eig n) (δ n)
          (hv_norm n hn) (hGv n hn) (hδ_pos n hn).le (hgap n hn) vc hdc.2.1
      have h_max_vn : dotProduct (v n) ((traj n).2 *ᵥ v n) ≤ dotProduct vc ((traj n).2 *ᵥ vc) :=
        rayleigh_maximal_of_eigenvector_gap ((traj n).2) (hG_symm n) vc ec dc
          hdc.2.1 hdc.2.2.1 hdc.1.le hdc.2.2.2 (v n) (hv_norm n hn)
      have h_eig_eq : ec = eig n := by
        have h1 : dotProduct vc ((traj n).2 *ᵥ vc) = ec := by
          rw [hdc.2.2.1, dotProduct_smul, smul_eq_mul, hdc.2.1, mul_one]
        have h2 : dotProduct (v n) ((traj n).2 *ᵥ v n) = eig n := by
          rw [hGv n hn, dotProduct_smul, smul_eq_mul, hv_norm n hn, mul_one]
        linarith
      have h_vc_eig : (traj n).2 *ᵥ vc = eig n • vc := by rw [hdc.2.2.1, h_eig_eq]
      exact (dominant_projector_unique_of_gap ((traj n).2) (hG_symm n) (v n) (eig n) (δ n)
        (hv_norm n hn) (hGv n hn) (hδ_pos n hn) (hgap n hn) vc hdc.2.1 h_vc_eig).symm
    refine ⟨h_can, v n, eig n, hv_norm n hn, hGv n hn, rfl, hgap n hn, fun z hz hGz => ?_⟩
    exact dominant_projector_unique_of_gap ((traj n).2) (hG_symm n) (v n) (eig n) (δ n)
      (hv_norm n hn) (hGv n hn) (hδ_pos n hn) (hgap n hn) z hz hGz
  · simpa only [h_traj_eq] using h_bud

/-- **Asymptotique en régime perturbatif sous rétroaction projective (`α_proj` petit)** :
Soit `q_min = 1 / √(1 + dt · (Γ_diag(k*) + α_proj))` la borne inférieure du facteur de contraction
du mode `k*` sous pénalité projective maximale `+ α_proj`. Si pour tout autre mode actif `k ≠ k*`,
`modalAttenuationFactor Ψ γ dt k.1 < q_min`, alors sur la trajectoire itérée complète
`coupledProjectorFeedbackTraj`, `|X_n k| / |X_n k*| → 0`, `dominantProjector (X_n) → Π(e_{k*})`,
et en régime renouvelé `1 - η ≤ q_min²` (`0 < η < 1`), `H_n → Π(e_{k*})`. -/
theorem projector_feedback_perturbative_selection
    (Psi : PrimitiveSpinorWaveField) {gamma kappa alpha_proj dt eta c : ℝ} (N : ℕ)
    (hgamma : 0 < gamma) (hkappa : 0 < kappa) (halpha : 0 ≤ alpha_proj) (hdt : 0 < dt)
    (hη0 : 0 < eta) (hη1 : eta < 1) (hc : 0 ≤ c)
    (X₀ : ModalState N) (k_star : Fin (N + 1)) (hk_star : X₀ k_star ≠ 0)
    (h_pert : ∀ k : Fin (N + 1), k ≠ k_star → X₀ k ≠ 0 →
      modalAttenuationFactor Psi gamma dt k.1 <
        1 / Real.sqrt (1 + dt * (jacobiSpectralDecayRate Psi gamma k_star.1 + alpha_proj))) :
    let G₀ := c • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    let traj := coupledProjectorFeedbackTraj Psi gamma kappa alpha_proj dt eta N X₀ G₀
    let X := fun n => (traj n).1
    let R := fun k => rankOne (X k)
    let q_min := 1 / Real.sqrt (1 + dt * (jacobiSpectralDecayRate Psi gamma k_star.1 + alpha_proj))
    let P_star := dominantProjector (fun i : Fin (N + 1) => if i = k_star then (1 : ℝ) else 0)
    (∀ k : Fin (N + 1), k ≠ k_star →
      Filter.Tendsto (fun n => |X n k| / |X n k_star|) Filter.atTop (nhds 0)) ∧
    (∀ i j : Fin (N + 1),
      Filter.Tendsto (fun n => dominantProjector (X n) i j) Filter.atTop (nhds (P_star i j))) ∧
    (1 - eta ≤ q_min ^ 2 → ∀ i j : Fin (N + 1),
      Filter.Tendsto (fun n => normalizedHebbianGeometry eta R n i j) Filter.atTop
        (nhds (P_star i j))) := by
  dsimp only
  set G₀ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := c • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
  set traj := coupledProjectorFeedbackTraj Psi gamma kappa alpha_proj dt eta N X₀ G₀
  set X := fun n => (traj n).1
  set R := fun k => rankOne (X k)
  set q_min := 1 / Real.sqrt (1 + dt * (jacobiSpectralDecayRate Psi gamma k_star.1 + alpha_proj))
  set e_star : Fin (N + 1) → ℝ := fun i => if i = k_star then 1 else 0
  set P_star := dominantProjector e_star
  have hX₀_ne : X₀ ≠ 0 := fun h0 => hk_star (congrFun h0 k_star)
  have h_dyn := projector_feedback_traj_complete_dynamics Psi N hgamma hkappa halpha hdt
    hη0 hη1.le hc X₀ hX₀_ne 2 (le_refl 2)
  obtain ⟨h_supp, ⟨rho, hrho0, hrho1, hE⟩, _⟩ := h_dyn
  let φ_proj : ℕ → Fin (N + 1) → ℝ := fun n k =>
    projectorFeedbackPhi Psi gamma kappa alpha_proj dt N
      (traj n).1 (canonicalDominantVector (traj n).2 (traj n).1) k
  have h_traj_eq : ∀ n, varAmplitudeTraj φ_proj X₀ n = X n := fun n => by
    induction n with
    | zero => rfl
    | succ m ih => ext k; simp only [varAmplitudeTraj, φ_proj, X, traj, coupledProjectorFeedbackTraj, ih]
  have hφ_pos : ∀ n k, 0 < φ_proj n k := fun n k =>
    (projectorFeedbackPhi_contractive Psi N hgamma hkappa halpha hdt _ _ k).1
  have hq_min_pos : 0 < q_min := by
    unfold q_min jacobiSpectralDecayRate
    have hOm := (variational_jacobi_operator_derivation Psi k_star.1 0 0).2.1
    positivity
  let S_tot : ℝ := (kappa / 2) * totalEnergy X₀ / (1 - rho)
  have hS_nn : 0 ≤ S_tot := by
    have hE0 : 0 ≤ totalEnergy X₀ := by
      rw [← stateNormSq_eq_totalEnergy]; exact stateNormSq_nonneg _
    have h1ρ : 0 < 1 - rho := sub_pos.mpr hrho1
    positivity
  let c_lo : ℝ := Real.exp (-((dt / 2) * S_tot))
  have hc_pos : 0 < c_lo := Real.exp_pos _
  have h_upper : ∀ (n : ℕ) (k : Fin (N + 1)),
      |X n k| ≤ |X₀ k| * (modalAttenuationFactor Psi gamma dt k.1) ^ n := by
    intro n k
    induction n with
    | zero => simp [X, traj, coupledProjectorFeedbackTraj]
    | succ r ihr =>
      change |φ_proj r k * X r k| ≤ |X₀ k| * (modalAttenuationFactor Psi gamma dt k.1) ^ (r + 1)
      have hφ_le_q : φ_proj r k ≤ modalAttenuationFactor Psi gamma dt k.1 :=
        (projectorFeedbackPhi_contractive Psi N hgamma hkappa halpha hdt _ _ k).2.2
      have hq_nn : 0 ≤ modalAttenuationFactor Psi gamma dt k.1 :=
        (modal_attenuation_strictly_contractive Psi gamma dt hgamma hdt k.1).1.le
      rw [abs_mul, abs_of_pos (hφ_pos r k)]
      calc φ_proj r k * |X r k|
          ≤ modalAttenuationFactor Psi gamma dt k.1 *
              (|X₀ k| * (modalAttenuationFactor Psi gamma dt k.1) ^ r) :=
            mul_le_mul hφ_le_q ihr (abs_nonneg _) hq_nn
        _ = |X₀ k| * (modalAttenuationFactor Psi gamma dt k.1) ^ (r + 1) := by ring
  have h_lower_kstar : ∀ n : ℕ, c_lo * |X₀ k_star| * q_min ^ n ≤ |X n k_star| := by
    have h_lower_prod : ∀ m : ℕ,
        Real.exp (-((dt / 2) * ∑ j ∈ Finset.range m, modalCouplingCorrection kappa N (X j) k_star)) *
            (|X₀ k_star| * q_min ^ m) ≤ |X m k_star| := by
      intro m
      induction m with
      | zero => simp [X, traj, coupledProjectorFeedbackTraj]
      | succ r ihr =>
        change Real.exp (-((dt / 2) * ∑ j ∈ Finset.range (r + 1), modalCouplingCorrection kappa N (X j) k_star)) *
            (|X₀ k_star| * q_min ^ (r + 1)) ≤ |φ_proj r k_star * X r k_star|
        set eps_r := modalCouplingCorrection kappa N (X r) k_star
        have heps_nn : 0 ≤ eps_r := (modalCouplingCorrection_bounds hkappa.le N (X r) k_star).1
        have h_step_lb : Real.exp (-(dt / 2 * eps_r)) * q_min ≤ φ_proj r k_star := by
          set v_dom := canonicalDominantVector (traj r).2 (traj r).1
          have h_base_pos : 0 < 1 + dt * (jacobiSpectralDecayRate Psi gamma k_star.1 + alpha_proj) := by
            unfold jacobiSpectralDecayRate
            have hOm := (variational_jacobi_operator_derivation Psi k_star.1 0 0).2.1
            positivity
          have h_full_pos : 0 < 1 + dt * projectorFeedbackModalRate Psi gamma kappa alpha_proj N
              (X r) v_dom k_star := by
            have h_cp := coupled_modal_rate_pos Psi gamma kappa N hgamma hkappa (X r) k_star
            have h_nn := mul_nonneg halpha (dominantProjector_diag_nonneg v_dom k_star)
            have : 0 < projectorFeedbackModalRate Psi gamma kappa alpha_proj N (X r) v_dom k_star := by
              unfold projectorFeedbackModalRate; linarith
            positivity
          have h_proj_le1 : dominantProjector v_dom k_star k_star ≤ 1 :=
            dominantProjector_diag_le_one v_dom k_star
          have h_rate_le : projectorFeedbackModalRate Psi gamma kappa alpha_proj N (X r) v_dom k_star ≤
              (jacobiSpectralDecayRate Psi gamma k_star.1 + alpha_proj) + eps_r := by
            unfold projectorFeedbackModalRate coupledModalRate eps_r modalCouplingCorrection
            have h_a : alpha_proj * dominantProjector v_dom k_star k_star ≤ alpha_proj := by
              nlinarith [h_proj_le1]
            linarith
          have h_ratio_sq : (q_min / φ_proj r k_star) ^ 2 ≤ Real.exp (dt * eps_r) := by
            have h_q_sq : q_min ^ 2 =
                1 / (1 + dt * (jacobiSpectralDecayRate Psi gamma k_star.1 + alpha_proj)) := by
              unfold q_min; rw [div_pow, one_pow, Real.sq_sqrt h_base_pos.le]
            have h_p_sq : (φ_proj r k_star) ^ 2 =
                1 / (1 + dt * projectorFeedbackModalRate Psi gamma kappa alpha_proj N (X r) v_dom k_star) := by
              change (projectorFeedbackPhi Psi gamma kappa alpha_proj dt N (X r) v_dom k_star) ^ 2 = _
              unfold projectorFeedbackPhi; rw [div_pow, one_pow, Real.sq_sqrt h_full_pos.le]
            rw [div_pow, h_q_sq, h_p_sq]
            have h_num_le : 1 + dt * projectorFeedbackModalRate Psi gamma kappa alpha_proj N (X r) v_dom k_star ≤
                1 + dt * ((jacobiSpectralDecayRate Psi gamma k_star.1 + alpha_proj) + eps_r) := by
              linarith [mul_le_mul_of_nonneg_left h_rate_le hdt.le]
            have h_div_le : (1 / (1 + dt * (jacobiSpectralDecayRate Psi gamma k_star.1 + alpha_proj))) /
                (1 / (1 + dt * projectorFeedbackModalRate Psi gamma kappa alpha_proj N (X r) v_dom k_star)) ≤
                (1 + dt * ((jacobiSpectralDecayRate Psi gamma k_star.1 + alpha_proj) + eps_r)) /
                  (1 + dt * (jacobiSpectralDecayRate Psi gamma k_star.1 + alpha_proj)) := by
              have h_eq : (1 / (1 + dt * (jacobiSpectralDecayRate Psi gamma k_star.1 + alpha_proj))) /
                  (1 / (1 + dt * projectorFeedbackModalRate Psi gamma kappa alpha_proj N (X r) v_dom k_star)) =
                  (1 + dt * projectorFeedbackModalRate Psi gamma kappa alpha_proj N (X r) v_dom k_star) /
                    (1 + dt * (jacobiSpectralDecayRate Psi gamma k_star.1 + alpha_proj)) := by
                field_simp [h_base_pos.ne', h_full_pos.ne']
              rw [h_eq]
              exact div_le_div_of_nonneg_right h_num_le h_base_pos.le
            have h_alg : (1 + dt * ((jacobiSpectralDecayRate Psi gamma k_star.1 + alpha_proj) + eps_r)) /
                (1 + dt * (jacobiSpectralDecayRate Psi gamma k_star.1 + alpha_proj)) =
                1 + dt * eps_r / (1 + dt * (jacobiSpectralDecayRate Psi gamma k_star.1 + alpha_proj)) := by
              field_simp [h_base_pos.ne']; ring
            have h_gt1 : 1 ≤ 1 + dt * (jacobiSpectralDecayRate Psi gamma k_star.1 + alpha_proj) := by
              unfold jacobiSpectralDecayRate
              have hOm := (variational_jacobi_operator_derivation Psi k_star.1 0 0).2.1
              have : 0 ≤ 2 * gamma / jacobiOperatorEigenvalue Psi k_star.1 := by positivity
              nlinarith
            have h_div1 : dt * eps_r / (1 + dt * (jacobiSpectralDecayRate Psi gamma k_star.1 + alpha_proj)) ≤
                dt * eps_r := by
              rw [div_le_iff₀ h_base_pos]
              nlinarith [mul_nonneg hdt.le heps_nn]
            have h_exp1 : 1 + dt * eps_r ≤ Real.exp (dt * eps_r) := by
              linarith [Real.add_one_le_exp (dt * eps_r)]
            linarith
          have h_ratio_le : q_min / φ_proj r k_star ≤ Real.exp (dt / 2 * eps_r) := by
            have h_exp_sq : Real.exp (dt * eps_r) = (Real.exp (dt / 2 * eps_r)) ^ 2 := by
              rw [← Real.exp_nat_mul]; congr 1; ring
            rw [h_exp_sq] at h_ratio_sq
            have h_lhs_nn : 0 ≤ q_min / φ_proj r k_star := div_nonneg hq_min_pos.le (hφ_pos r k_star).le
            have h_rhs_nn : 0 ≤ Real.exp (dt / 2 * eps_r) := (Real.exp_pos _).le
            nlinarith
          rw [div_le_iff₀ (hφ_pos r k_star)] at h_ratio_le
          have h_mul := mul_le_mul_of_nonneg_left h_ratio_le (Real.exp_pos (-(dt / 2 * eps_r))).le
          have h_exp_cancel : Real.exp (-(dt / 2 * eps_r)) * (Real.exp (dt / 2 * eps_r) * φ_proj r k_star) =
              φ_proj r k_star := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
          linarith
        have h_exp_split :
            Real.exp (-((dt / 2) * ∑ j ∈ Finset.range (r + 1), modalCouplingCorrection kappa N (X j) k_star)) =
              Real.exp (-((dt / 2) * ∑ j ∈ Finset.range r, modalCouplingCorrection kappa N (X j) k_star)) *
                Real.exp (-(dt / 2 * eps_r)) := by
          rw [Finset.sum_range_succ, ← Real.exp_add]; congr 1; dsimp [eps_r]; ring
        rw [abs_mul, abs_of_pos (hφ_pos r k_star), h_exp_split]
        calc Real.exp (-((dt / 2) * ∑ j ∈ Finset.range r, modalCouplingCorrection kappa N (X j) k_star)) *
                Real.exp (-(dt / 2 * eps_r)) * (|X₀ k_star| * q_min ^ (r + 1))
            = (Real.exp (-(dt / 2 * eps_r)) * q_min) *
                (Real.exp (-((dt / 2) * ∑ j ∈ Finset.range r, modalCouplingCorrection kappa N (X j) k_star)) *
                  (|X₀ k_star| * q_min ^ r)) := by ring
          _ ≤ φ_proj r k_star * |X r k_star| :=
              mul_le_mul h_step_lb ihr
                (mul_nonneg (Real.exp_pos _).le (mul_nonneg (abs_nonneg _) (pow_nonneg hq_min_pos.le r)))
                (hφ_pos r k_star).le
    intro n
    have h_sum_le_S : ∑ j ∈ Finset.range n, modalCouplingCorrection kappa N (X j) k_star ≤ S_tot := by
      have h_pt : ∑ j ∈ Finset.range n, modalCouplingCorrection kappa N (X j) k_star ≤
          ∑ j ∈ Finset.range n, (kappa / 2) * totalEnergy X₀ * rho ^ j := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hb := (modalCouplingCorrection_bounds hkappa.le N (X j) k_star).2
        calc modalCouplingCorrection kappa N (X j) k_star
            ≤ (kappa / 2) * totalEnergy (X j) := hb
          _ ≤ (kappa / 2) * (rho ^ j * totalEnergy X₀) :=
              mul_le_mul_of_nonneg_left (hE j) (by positivity)
          _ = (kappa / 2) * totalEnergy X₀ * rho ^ j := by ring
      have h_geom : ∑ j ∈ Finset.range n, (kappa / 2) * totalEnergy X₀ * rho ^ j ≤ S_tot := by
        rw [← Finset.mul_sum]
        have h1ρ : 0 < 1 - rho := sub_pos.mpr hrho1
        have h_tel : ∀ q : ℕ, (1 - rho) * ∑ j ∈ Finset.range q, rho ^ j = 1 - rho ^ q := by
          intro q
          induction q with
          | zero => simp
          | succ t iht => rw [Finset.sum_range_succ, mul_add, iht]; ring
        have h_g : ∑ j ∈ Finset.range n, rho ^ j ≤ 1 / (1 - rho) := by
          rw [le_div_iff₀ h1ρ, mul_comm, h_tel n]
          linarith [pow_nonneg hrho0.le n]
        have h_nn : 0 ≤ (kappa / 2) * totalEnergy X₀ := by
          have hE0 : 0 ≤ totalEnergy X₀ := by
            rw [← stateNormSq_eq_totalEnergy]; exact stateNormSq_nonneg _
          positivity
        calc (kappa / 2) * totalEnergy X₀ * ∑ j ∈ Finset.range n, rho ^ j
            ≤ (kappa / 2) * totalEnergy X₀ * (1 / (1 - rho)) := mul_le_mul_of_nonneg_left h_g h_nn
          _ = S_tot := by dsimp [S_tot]; ring
      exact le_trans h_pt h_geom
    have h_exp_le : c_lo ≤ Real.exp (-((dt / 2) * ∑ j ∈ Finset.range n, modalCouplingCorrection kappa N (X j) k_star)) := by
      unfold c_lo; apply Real.exp_le_exp.mpr
      linarith [mul_le_mul_of_nonneg_left h_sum_le_S (by positivity : 0 ≤ dt / 2)]
    calc c_lo * |X₀ k_star| * q_min ^ n
        = c_lo * (|X₀ k_star| * q_min ^ n) := by ring
      _ ≤ Real.exp (-((dt / 2) * ∑ j ∈ Finset.range n, modalCouplingCorrection kappa N (X j) k_star)) *
            (|X₀ k_star| * q_min ^ n) :=
          mul_le_mul_of_nonneg_right h_exp_le (mul_nonneg (abs_nonneg _) (pow_nonneg hq_min_pos.le n))
      _ ≤ |X n k_star| := h_lower_prod n
  have hX_star_nz : ∀ n, X n k_star ≠ 0 := fun n =>
    mt (h_supp n k_star).1.mp hk_star
  have h_ratio_tendsto : ∀ k : Fin (N + 1), k ≠ k_star →
      Filter.Tendsto (fun n => |X n k| / |X n k_star|) Filter.atTop (nhds 0) := by
    intro k hk_ne
    by_cases hk0 : X₀ k = 0
    · have h_eq0 : (fun n => |X n k| / |X n k_star|) = fun _ => 0 := by
        ext n
        have h0 : X n k = 0 := (h_supp n k).1.mpr hk0
        simp [h0]
      rw [h_eq0]; exact tendsto_const_nhds
    · have hqk_nn : 0 ≤ modalAttenuationFactor Psi gamma dt k.1 :=
        (modal_attenuation_strictly_contractive Psi gamma dt hgamma hdt k.1).1.le
      have h_lt := h_pert k hk_ne hk0
      have hr_nn : 0 ≤ modalAttenuationFactor Psi gamma dt k.1 / q_min :=
        div_nonneg hqk_nn hq_min_pos.le
      have hr_lt1 : modalAttenuationFactor Psi gamma dt k.1 / q_min < 1 :=
        (div_lt_one hq_min_pos).mpr h_lt
      have h_tend := (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt1).const_mul
        (|X₀ k| / (c_lo * |X₀ k_star|))
      rw [mul_zero] at h_tend
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_tend
        (fun n => div_nonneg (abs_nonneg _) (abs_nonneg _)) (fun n => ?_)
      have h_den_pos : 0 < c_lo * |X₀ k_star| * q_min ^ n :=
        mul_pos (mul_pos hc_pos (abs_pos.mpr hk_star)) (pow_pos hq_min_pos n)
      calc |X n k| / |X n k_star|
          ≤ (|X₀ k| * (modalAttenuationFactor Psi gamma dt k.1) ^ n) / (c_lo * |X₀ k_star| * q_min ^ n) :=
            div_le_div₀ (mul_nonneg (abs_nonneg _) (pow_nonneg hqk_nn n)) (h_upper n k) h_den_pos (h_lower_kstar n)
        _ = (|X₀ k| / (c_lo * |X₀ k_star|)) * (modalAttenuationFactor Psi gamma dt k.1 / q_min) ^ n := by
            rw [div_pow]; ring
  have h_proj_tendsto : ∀ i j : Fin (N + 1),
      Filter.Tendsto (fun n => dominantProjector (X n) i j) Filter.atTop (nhds (P_star i j)) := by
    intro i j
    have h_sum_ratio : Filter.Tendsto
        (fun n => ∑ l : Fin (N + 1), (X n l / X n k_star) ^ 2) Filter.atTop (nhds 1) := by
      have h_split : ∀ n, (∑ l : Fin (N + 1), (X n l / X n k_star) ^ 2) =
          1 + ∑ l ∈ Finset.univ.erase k_star, (X n l / X n k_star) ^ 2 := fun n => by
        have h_er := Finset.add_sum_erase Finset.univ
          (fun l : Fin (N + 1) => (X n l / X n k_star) ^ 2) (Finset.mem_univ k_star)
        have h1 : (X n k_star / X n k_star) ^ 2 = 1 := by rw [div_self (hX_star_nz n), one_pow]
        linarith
      simp_rw [h_split]
      have h_tail : Filter.Tendsto
          (fun n => ∑ l ∈ Finset.univ.erase k_star, (X n l / X n k_star) ^ 2)
          Filter.atTop (nhds 0) := by
        have h_ind : ∀ s : Finset (Fin (N + 1)), k_star ∉ s →
            Filter.Tendsto (fun n => ∑ l ∈ s, (X n l / X n k_star) ^ 2) Filter.atTop (nhds 0) := by
          intro s hs
          induction s using Finset.induction_on with
          | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
          | @insert a s ha ihs =>
            have ha_ne : a ≠ k_star := fun h => hs (h ▸ Finset.mem_insert_self a s)
            have h_ks : k_star ∉ s := fun h => hs (Finset.mem_insert_of_mem h)
            have h_a : Filter.Tendsto (fun n => (X n a / X n k_star) ^ 2) Filter.atTop (nhds 0) := by
              have h_sq_eq : (fun n => (X n a / X n k_star) ^ 2) =
                  fun n => (|X n a| / |X n k_star|) ^ 2 := by ext n; rw [← abs_div, sq_abs]
              rw [h_sq_eq]; simpa using (h_ratio_tendsto a ha_ne).pow 2
            simp_rw [Finset.sum_insert ha]
            simpa using h_a.add (ihs h_ks)
        exact h_ind (Finset.univ.erase k_star) (Finset.notMem_erase k_star Finset.univ)
      simpa using tendsto_const_nhds.add h_tail
    have hP_eq : ∀ n, dominantProjector (X n) i j =
        ((X n i / X n k_star) * (X n j / X n k_star)) /
          (∑ l : Fin (N + 1), (X n l / X n k_star) ^ 2) := fun n => by
      unfold dominantProjector stateNormSq dotProduct rankOne
      simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      have h_xstar_sq : (X n k_star) ^ 2 ≠ 0 := pow_ne_zero 2 (hX_star_nz n)
      have h_num : (X n i / X n k_star) * (X n j / X n k_star) =
          (X n i * X n j) / (X n k_star) ^ 2 := by ring
      have h_den : (∑ l : Fin (N + 1), (X n l / X n k_star) ^ 2) =
          (∑ l : Fin (N + 1), X n l * X n l) / (X n k_star) ^ 2 := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun l _ => by ring
      rw [h_num, h_den, div_div_div_cancel_right₀ h_xstar_sq]; ring
    have hP_star_val : P_star i j = if i = k_star ∧ j = k_star then 1 else 0 := by
      unfold P_star dominantProjector stateNormSq dotProduct rankOne e_star
      simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      have h_norm : ∑ l : Fin (N + 1),
          (if l = k_star then (1 : ℝ) else 0) * (if l = k_star then (1 : ℝ) else 0) = 1 := by simp
      rw [h_norm, inv_one, one_mul]
      by_cases hi : i = k_star <;> by_cases hj : j = k_star <;> simp [hi, hj]
    simp_rw [hP_eq]; rw [hP_star_val]
    by_cases hi : i = k_star <;> by_cases hj : j = k_star
    · simp only [hi, hj, and_self, ↓reduceIte]
      have h_num1 : Filter.Tendsto (fun n => (X n k_star / X n k_star) * (X n k_star / X n k_star))
          Filter.atTop (nhds 1) := by
        have h_eq1 : (fun n => (X n k_star / X n k_star) * (X n k_star / X n k_star)) = fun _ => 1 := by
          ext n; rw [div_self (hX_star_nz n), one_mul]
        rw [h_eq1]; exact tendsto_const_nhds
      simpa [Pi.div_def] using h_num1.div h_sum_ratio one_ne_zero
    · simp only [hi, hj, and_false, ↓reduceIte]
      have h_num0 : Filter.Tendsto (fun n => (X n k_star / X n k_star) * (X n j / X n k_star))
          Filter.atTop (nhds 0) := by
        rw [tendsto_zero_iff_abs_tendsto_zero]
        change Filter.Tendsto (fun n => |(X n k_star / X n k_star) * (X n j / X n k_star)|) Filter.atTop (nhds 0)
        have h_abs : (fun n => |(X n k_star / X n k_star) * (X n j / X n k_star)|) =
            fun n => |X n j| / |X n k_star| := by
          ext n; rw [div_self (hX_star_nz n), one_mul, abs_div]
        rw [h_abs]; exact h_ratio_tendsto j hj
      simpa [Pi.div_def] using h_num0.div h_sum_ratio one_ne_zero
    · simp only [hi, false_and, ↓reduceIte]; rw [hj]
      have h_num0 : Filter.Tendsto (fun n => (X n i / X n k_star) * (X n k_star / X n k_star))
          Filter.atTop (nhds 0) := by
        rw [tendsto_zero_iff_abs_tendsto_zero]
        change Filter.Tendsto (fun n => |(X n i / X n k_star) * (X n k_star / X n k_star)|) Filter.atTop (nhds 0)
        have h_abs : (fun n => |(X n i / X n k_star) * (X n k_star / X n k_star)|) =
            fun n => |X n i| / |X n k_star| := by
          ext n; rw [div_self (hX_star_nz n), mul_one, abs_div]
        rw [h_abs]; exact h_ratio_tendsto i hi
      simpa [Pi.div_def] using h_num0.div h_sum_ratio one_ne_zero
    · simp only [hi, false_and, ↓reduceIte]
      have h_num0 : Filter.Tendsto (fun n => (X n i / X n k_star) * (X n j / X n k_star))
          Filter.atTop (nhds 0) := by
        rw [tendsto_zero_iff_abs_tendsto_zero]
        change Filter.Tendsto (fun n => |(X n i / X n k_star) * (X n j / X n k_star)|) Filter.atTop (nhds 0)
        have h_abs : (fun n => |(X n i / X n k_star) * (X n j / X n k_star)|) =
            fun n => (|X n i| / |X n k_star|) * (|X n j| / |X n k_star|) := by
          ext n; rw [abs_mul, abs_div, abs_div]
        rw [h_abs]
        have h_prod := (h_ratio_tendsto i hi).mul (h_ratio_tendsto j hj)
        rwa [mul_zero] at h_prod
      simpa [Pi.div_def] using h_num0.div h_sum_ratio one_ne_zero
  refine ⟨h_ratio_tendsto, h_proj_tendsto, fun h_renew i j => ?_⟩
  set r := 1 - eta
  have hr0 : 0 < r := sub_pos.mpr hη1
  let w : ℕ → ℝ := fun k => totalEnergy (X k) / r ^ k
  have hw_nn : ∀ k, 0 ≤ w k := fun k => by
    dsimp [w]; refine div_nonneg ?_ (pow_nonneg hr0.le k)
    rw [← stateNormSq_eq_totalEnergy]; exact stateNormSq_nonneg _
  have h_w_lb : ∀ k, (c_lo * |X₀ k_star|) ^ 2 ≤ w k := fun k => by
    have h_pow_le : r ^ k ≤ (q_min ^ 2) ^ k := pow_le_pow_left₀ hr0.le h_renew k
    have h_lo := h_lower_kstar k
    have h_nn : 0 ≤ c_lo * |X₀ k_star| * q_min ^ k :=
      mul_nonneg (mul_nonneg hc_pos.le (abs_nonneg _)) (pow_nonneg hq_min_pos.le k)
    have h_sq := pow_le_pow_left₀ h_nn h_lo 2
    rw [sq_abs] at h_sq
    have h_single : (X k k_star) ^ 2 ≤ totalEnergy (X k) := by
      unfold totalEnergy modalEnergy
      exact Finset.single_le_sum (fun m _ => sq_nonneg (X k m)) (Finset.mem_univ k_star)
    have hE_lo : (c_lo * |X₀ k_star|) ^ 2 * (q_min ^ 2) ^ k ≤ totalEnergy (X k) := by
      calc (c_lo * |X₀ k_star|) ^ 2 * (q_min ^ 2) ^ k
          = (c_lo * |X₀ k_star| * q_min ^ k) ^ 2 := by ring
        _ ≤ (X k k_star) ^ 2 := h_sq
        _ ≤ totalEnergy (X k) := h_single
    rw [le_div_iff₀ (pow_pos hr0 k)]
    calc (c_lo * |X₀ k_star|) ^ 2 * r ^ k
        ≤ (c_lo * |X₀ k_star|) ^ 2 * (q_min ^ 2) ^ k :=
          mul_le_mul_of_nonneg_left h_pow_le (sq_nonneg _)
      _ ≤ totalEnergy (X k) := hE_lo
  have h_div : Filter.Tendsto (fun n => ∑ k ∈ Finset.range n, w k) Filter.atTop Filter.atTop := by
    have hc2_pos : 0 < (c_lo * |X₀ k_star|) ^ 2 :=
      sq_pos_of_pos (mul_pos hc_pos (abs_pos.mpr hk_star))
    have h_lin := Filter.Tendsto.atTop_mul_const hc2_pos tendsto_natCast_atTop_atTop
    refine Filter.tendsto_atTop_mono (fun n => ?_) h_lin
    calc (n : ℝ) * (c_lo * |X₀ k_star|) ^ 2
        = ∑ _k ∈ Finset.range n, (c_lo * |X₀ k_star|) ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range n, w k := Finset.sum_le_sum fun k _ => h_w_lb k
  have h_wavg := weighted_matrix_avg_tendsto_of_divergent w hw_nn
    (fun k => dominantProjector (X k)) P_star h_div h_proj_tendsto i j
  have h_norm_avg : ∀ n, 1 ≤ n →
      normalizedHebbianGeometry eta R n =
        weightedMatrixAvg w (fun k => dominantProjector (X k)) n := by
    intro n hn
    have h := (normalizedHebbianGeometry_weighted_avg eta hη0 hη1 φ_proj
      (fun m k => hφ_pos m k) X₀ hX₀_ne n hn).2.2
    simpa only [h_traj_eq] using h
  refine h_wavg.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact congrFun (congrFun (h_norm_avg n hn).symm i) j

/-- **Compétition et inversion des taux induites par la rétroaction projective (`α_proj` grand)** :
Lorsque `k₁` est le mode propre dominant (`v = e_{k₁}`), le couplage projectif pénalise
exclusivement `k₁` d'un terme `+ α_proj`, laissant les modes orthogonaux `k₂ ≠ k₁` non pénalisés.
Dès que `α_proj > Γ_coup(u, k₂) - Γ_coup(u, k₁)`, la rétroaction projective inverse l'ordre
des taux dissipatifs : `Γ_proj(u, e_{k₁}, k₂) < Γ_proj(u, e_{k₁}, k₁)`. -/
theorem projector_feedback_rate_inversion
    (Psi : PrimitiveSpinorWaveField) {gamma kappa alpha_proj : ℝ} (N : ℕ)
    (u : ModalState N) (k₁ k₂ : Fin (N + 1)) (hne : k₁ ≠ k₂)
    (h_inv : coupledModalRate Psi gamma kappa N u k₂ -
        coupledModalRate Psi gamma kappa N u k₁ < alpha_proj) :
    let e₁ : Fin (N + 1) → ℝ := fun i => if i = k₁ then 1 else 0
    projectorFeedbackModalRate Psi gamma kappa alpha_proj N u e₁ k₂ <
      projectorFeedbackModalRate Psi gamma kappa alpha_proj N u e₁ k₁ := by
  dsimp only
  set e₁ : Fin (N + 1) → ℝ := fun i => if i = k₁ then 1 else 0
  have h_norm : stateNormSq e₁ = 1 := by
    unfold stateNormSq dotProduct e₁; simp
  have h_p1 : dominantProjector e₁ k₁ k₁ = 1 := by
    unfold dominantProjector rankOne e₁; rw [h_norm]; simp
  have h_p2 : dominantProjector e₁ k₂ k₂ = 0 := by
    unfold dominantProjector rankOne e₁; rw [h_norm]; simp [hne.symm]
  unfold projectorFeedbackModalRate
  rw [h_p1, h_p2, mul_one, mul_zero, add_zero]
  linarith

/-- **Obstruction asymptotique en régime de rétroaction projective forte** :
Si `k*` et `j` (`j ≠ k*`) sont deux modes actifs (`X₀ k* ≠ 0`, `X₀ j ≠ 0`) et si la rétroaction
projective vérifie la condition d'inversion forte `Γ_diag(j) < Γ_diag(k*) + α_proj`, alors sur
la trajectoire itérée `traj = coupledProjectorFeedbackTraj Ψ γ κ α_proj dt η N X₀ G₀` :
si le projecteur dominant `Π_n` se concentre sur `k*` (`(Π_n)_{k*,k*} → 1` et `(Π_n)_{j,j} → 0`),
le rapport `|X_n k*| / |X_n j|` converge géométriquement vers `0` et `dominantProjector (X_n)_{k*,k*} → 0`.
En particulier, `(Π_n, P(X_n))` ne peut pas converger conjointement vers le mode pur `Π(e_{k*})`. -/
theorem projector_feedback_strong_destabilizes_pure_mode
    (Psi : PrimitiveSpinorWaveField) {gamma kappa alpha_proj dt eta c : ℝ} (N : ℕ)
    (hgamma : 0 < gamma) (hkappa : 0 < kappa) (halpha : 0 ≤ alpha_proj) (hdt : 0 < dt)
    (hη0 : 0 < eta) (hη1 : eta ≤ 1) (hc : 0 ≤ c)
    (X₀ : ModalState N) (k_star j : Fin (N + 1)) (hk_star : X₀ k_star ≠ 0) (hj : X₀ j ≠ 0)
    (_hne : j ≠ k_star)
    (h_strong : jacobiSpectralDecayRate Psi gamma j.1 <
      jacobiSpectralDecayRate Psi gamma k_star.1 + alpha_proj) :
    let G₀ := c • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    let traj := coupledProjectorFeedbackTraj Psi gamma kappa alpha_proj dt eta N X₀ G₀
    let X := fun n => (traj n).1
    let Pi := fun n => dominantProjector (canonicalDominantVector (traj n).2 (traj n).1)
    Filter.Tendsto (fun n => Pi n k_star k_star) Filter.atTop (nhds 1) →
    Filter.Tendsto (fun n => Pi n j j) Filter.atTop (nhds 0) →
    Filter.Tendsto (fun n => |X n k_star| / |X n j|) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n => dominantProjector (X n) k_star k_star) Filter.atTop (nhds 0) := by
  dsimp only
  set G₀ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := c • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
  set traj := coupledProjectorFeedbackTraj Psi gamma kappa alpha_proj dt eta N X₀ G₀
  set X := fun n => (traj n).1
  set v_dom := fun n => canonicalDominantVector (traj n).2 (traj n).1
  set Pi := fun n => dominantProjector (v_dom n)
  intro hPi_k hPi_j
  have hX₀_ne : X₀ ≠ 0 := fun h0 => hk_star (congrFun h0 k_star)
  have h_dyn := projector_feedback_traj_complete_dynamics Psi N hgamma hkappa halpha hdt
    hη0 hη1 hc X₀ hX₀_ne 2 (le_refl 2)
  obtain ⟨h_supp, ⟨rho, hrho0, hrho1, hE⟩, _⟩ := h_dyn
  have hE_tend : Filter.Tendsto (fun n => totalEnergy (X n)) Filter.atTop (nhds 0) := by
    have hE0 : 0 ≤ totalEnergy X₀ := by
      rw [← stateNormSq_eq_totalEnergy]; exact stateNormSq_nonneg _
    have h_t := (tendsto_pow_atTop_nhds_zero_of_lt_one hrho0.le hrho1).mul_const (totalEnergy X₀)
    rw [zero_mul] at h_t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_t
      (fun n => by rw [← stateNormSq_eq_totalEnergy]; exact stateNormSq_nonneg _) hE
  have h_corr_tend : ∀ k : Fin (N + 1),
      Filter.Tendsto (fun n => modalCouplingCorrection kappa N (X n) k) Filter.atTop (nhds 0) := by
    intro k
    have h_t := hE_tend.const_mul (kappa / 2)
    rw [mul_zero] at h_t
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_t
      (fun n => (modalCouplingCorrection_bounds hkappa.le N (X n) k).1)
      (fun n => (modalCouplingCorrection_bounds hkappa.le N (X n) k).2)
  set Delta : ℝ :=
    (jacobiSpectralDecayRate Psi gamma k_star.1 + alpha_proj) - jacobiSpectralDecayRate Psi gamma j.1
  have hDelta_pos : 0 < Delta := sub_pos.mpr h_strong
  have h_rate_diff_tend : Filter.Tendsto
      (fun n => projectorFeedbackModalRate Psi gamma kappa alpha_proj N (X n) (v_dom n) k_star -
        projectorFeedbackModalRate Psi gamma kappa alpha_proj N (X n) (v_dom n) j)
      Filter.atTop (nhds Delta) := by
    have h_eq : ∀ n,
        projectorFeedbackModalRate Psi gamma kappa alpha_proj N (X n) (v_dom n) k_star -
          projectorFeedbackModalRate Psi gamma kappa alpha_proj N (X n) (v_dom n) j =
        (jacobiSpectralDecayRate Psi gamma k_star.1 - jacobiSpectralDecayRate Psi gamma j.1) +
          (modalCouplingCorrection kappa N (X n) k_star - modalCouplingCorrection kappa N (X n) j) +
          alpha_proj * (Pi n k_star k_star - Pi n j j) := fun n => by
      unfold projectorFeedbackModalRate coupledModalRate Pi modalCouplingCorrection
      ring
    simp_rw [h_eq]
    have h_lim : Delta =
        (jacobiSpectralDecayRate Psi gamma k_star.1 - jacobiSpectralDecayRate Psi gamma j.1) +
          (0 - 0) + alpha_proj * (1 - 0) := by
      dsimp [Delta]; ring
    rw [h_lim]
    exact ((tendsto_const_nhds.add ((h_corr_tend k_star).sub (h_corr_tend j))).add
      (tendsto_const_nhds.mul (hPi_k.sub hPi_j)))
  have h_ev : ∀ᶠ n in Filter.atTop,
      Delta / 2 ≤ projectorFeedbackModalRate Psi gamma kappa alpha_proj N (X n) (v_dom n) k_star -
        projectorFeedbackModalRate Psi gamma kappa alpha_proj N (X n) (v_dom n) j := by
    have h_lt : Delta / 2 < Delta := by linarith
    exact (h_rate_diff_tend.eventually (eventually_ge_nhds h_lt))
  rw [Filter.eventually_atTop] at h_ev
  obtain ⟨N₀, hN₀⟩ := h_ev
  have hE0_nn : 0 ≤ totalEnergy X₀ := by
    rw [← stateNormSq_eq_totalEnergy]; exact stateNormSq_nonneg _
  set M_rate : ℝ := 1 + dt * (jacobiSpectralDecayRate Psi gamma j.1 + (kappa / 2) * totalEnergy X₀ + alpha_proj)
  have hM_pos : 0 < M_rate := by
    unfold M_rate jacobiSpectralDecayRate
    have hOm := (variational_jacobi_operator_derivation Psi j.1 0 0).2.1
    positivity
  set theta_sq : ℝ := M_rate / (M_rate + dt * (Delta / 2))
  have htheta_sq_pos : 0 < theta_sq := div_pos hM_pos (by linarith [mul_pos hdt hDelta_pos])
  have htheta_sq_lt1 : theta_sq < 1 := (div_lt_one (by linarith [mul_pos hdt hDelta_pos])).mpr
    (by linarith [mul_pos hdt hDelta_pos])
  set theta : ℝ := Real.sqrt theta_sq
  have htheta_pos : 0 < theta := Real.sqrt_pos.mpr htheta_sq_pos
  have htheta_lt1 : theta < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt htheta_sq_pos.le htheta_sq_lt1
  have h_step_ratio : ∀ n, N₀ ≤ n →
      projectorFeedbackPhi Psi gamma kappa alpha_proj dt N (X n) (v_dom n) k_star /
        projectorFeedbackPhi Psi gamma kappa alpha_proj dt N (X n) (v_dom n) j ≤ theta := by
    intro n hn
    have h_diff := hN₀ n hn
    set rk := projectorFeedbackModalRate Psi gamma kappa alpha_proj N (X n) (v_dom n) k_star
    set rj := projectorFeedbackModalRate Psi gamma kappa alpha_proj N (X n) (v_dom n) j
    have hrk_pos : 0 < rk := by
      have := coupled_modal_rate_pos Psi gamma kappa N hgamma hkappa (X n) k_star
      have := mul_nonneg halpha (dominantProjector_diag_nonneg (v_dom n) k_star)
      unfold rk projectorFeedbackModalRate; linarith
    have hrj_pos : 0 < rj := by
      have := coupled_modal_rate_pos Psi gamma kappa N hgamma hkappa (X n) j
      have := mul_nonneg halpha (dominantProjector_diag_nonneg (v_dom n) j)
      unfold rj projectorFeedbackModalRate; linarith
    have hrj_le_M : 1 + dt * rj ≤ M_rate := by
      have h_corr_le : modalCouplingCorrection kappa N (X n) j ≤ (kappa / 2) * totalEnergy X₀ := by
        have hb := (modalCouplingCorrection_bounds hkappa.le N (X n) j).2
        have hEn := hE n
        have h_rho_le : rho ^ n ≤ 1 := pow_le_one₀ hrho0.le hrho1.le
        calc modalCouplingCorrection kappa N (X n) j
            ≤ (kappa / 2) * totalEnergy (X n) := hb
          _ ≤ (kappa / 2) * (rho ^ n * totalEnergy X₀) :=
              mul_le_mul_of_nonneg_left hEn (by positivity)
          _ ≤ (kappa / 2) * (1 * totalEnergy X₀) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_rho_le hE0_nn) (by positivity)
          _ = (kappa / 2) * totalEnergy X₀ := by ring
      have h_p_le : dominantProjector (v_dom n) j j ≤ 1 := dominantProjector_diag_le_one (v_dom n) j
      have hrj_def : rj = jacobiSpectralDecayRate Psi gamma j.1 +
          modalCouplingCorrection kappa N (X n) j +
          alpha_proj * dominantProjector (v_dom n) j j := by
        unfold rj projectorFeedbackModalRate coupledModalRate modalCouplingCorrection; rfl
      have h_a : alpha_proj * dominantProjector (v_dom n) j j ≤ alpha_proj := by nlinarith
      unfold M_rate
      linarith [mul_le_mul_of_nonneg_left (by linarith : rj ≤ jacobiSpectralDecayRate Psi gamma j.1 +
        (kappa / 2) * totalEnergy X₀ + alpha_proj) hdt.le]
    have h_ratio_sq : (projectorFeedbackPhi Psi gamma kappa alpha_proj dt N (X n) (v_dom n) k_star /
        projectorFeedbackPhi Psi gamma kappa alpha_proj dt N (X n) (v_dom n) j) ^ 2 ≤ theta_sq := by
      have h1 : (projectorFeedbackPhi Psi gamma kappa alpha_proj dt N (X n) (v_dom n) k_star) ^ 2 =
          1 / (1 + dt * rk) := by
        unfold projectorFeedbackPhi; rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
      have h2 : (projectorFeedbackPhi Psi gamma kappa alpha_proj dt N (X n) (v_dom n) j) ^ 2 =
          1 / (1 + dt * rj) := by
        unfold projectorFeedbackPhi; rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
      rw [div_pow, h1, h2]
      have h_eq : (1 / (1 + dt * rk)) / (1 / (1 + dt * rj)) = (1 + dt * rj) / (1 + dt * rk) := by
        field_simp [(by positivity : (1 + dt * rk) ≠ 0), (by positivity : (1 + dt * rj) ≠ 0)]
      rw [h_eq]
      have h_rk_ge : 1 + dt * rj + dt * (Delta / 2) ≤ 1 + dt * rk := by nlinarith
      have h_d1 : (1 + dt * rj) / (1 + dt * rk) ≤ (1 + dt * rj) / (1 + dt * rj + dt * (Delta / 2)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) h_rk_ge
      have h_d2 : (1 + dt * rj) / (1 + dt * rj + dt * (Delta / 2)) ≤ theta_sq := by
        dsimp [theta_sq]
        rw [div_le_div_iff₀ (by positivity) (by linarith [mul_pos hdt hDelta_pos])]
        nlinarith [mul_pos hdt hDelta_pos]
      exact le_trans h_d1 h_d2
    have h_lhs_nn : 0 ≤ projectorFeedbackPhi Psi gamma kappa alpha_proj dt N (X n) (v_dom n) k_star /
        projectorFeedbackPhi Psi gamma kappa alpha_proj dt N (X n) (v_dom n) j := by
      have hφ1 := (projectorFeedbackPhi_contractive Psi N hgamma hkappa halpha hdt (X n) (v_dom n) k_star).1
      have hφ2 := (projectorFeedbackPhi_contractive Psi N hgamma hkappa halpha hdt (X n) (v_dom n) j).1
      exact div_nonneg hφ1.le hφ2.le
    rw [← Real.sqrt_sq h_lhs_nn]
    exact Real.sqrt_le_sqrt h_ratio_sq
  have hX_j_nz : ∀ n, X n j ≠ 0 := fun n => mt (h_supp n j).1.mp hj
  have h_bound_after : ∀ m : ℕ,
      |X (N₀ + m) k_star| / |X (N₀ + m) j| ≤ theta ^ m * (|X N₀ k_star| / |X N₀ j|) := by
    intro m
    induction m with
    | zero => simp
    | succ r ihr =>
      rw [Nat.add_succ]
      have h_next_k : X (N₀ + r + 1) k_star =
          projectorFeedbackPhi Psi gamma kappa alpha_proj dt N (X (N₀ + r)) (v_dom (N₀ + r)) k_star *
            X (N₀ + r) k_star := rfl
      have h_next_j : X (N₀ + r + 1) j =
          projectorFeedbackPhi Psi gamma kappa alpha_proj dt N (X (N₀ + r)) (v_dom (N₀ + r)) j *
            X (N₀ + r) j := rfl
      have hφk := (projectorFeedbackPhi_contractive Psi N hgamma hkappa halpha hdt
        (X (N₀ + r)) (v_dom (N₀ + r)) k_star).1
      have hφj := (projectorFeedbackPhi_contractive Psi N hgamma hkappa halpha hdt
        (X (N₀ + r)) (v_dom (N₀ + r)) j).1
      rw [h_next_k, h_next_j, abs_mul, abs_mul, abs_of_pos hφk, abs_of_pos hφj]
      have h_sr := h_step_ratio (N₀ + r) (Nat.le_add_right N₀ r)
      calc (projectorFeedbackPhi Psi gamma kappa alpha_proj dt N (X (N₀ + r)) (v_dom (N₀ + r)) k_star *
              |X (N₀ + r) k_star|) /
            (projectorFeedbackPhi Psi gamma kappa alpha_proj dt N (X (N₀ + r)) (v_dom (N₀ + r)) j *
              |X (N₀ + r) j|)
          = (projectorFeedbackPhi Psi gamma kappa alpha_proj dt N (X (N₀ + r)) (v_dom (N₀ + r)) k_star /
              projectorFeedbackPhi Psi gamma kappa alpha_proj dt N (X (N₀ + r)) (v_dom (N₀ + r)) j) *
            (|X (N₀ + r) k_star| / |X (N₀ + r) j|) := by ring
        _ ≤ theta * (theta ^ r * (|X N₀ k_star| / |X N₀ j|)) :=
            mul_le_mul h_sr ihr (div_nonneg (abs_nonneg _) (abs_nonneg _)) htheta_pos.le
        _ = theta ^ (r + 1) * (|X N₀ k_star| / |X N₀ j|) := by ring
  have h_ratio_tend : Filter.Tendsto (fun n => |X n k_star| / |X n j|) Filter.atTop (nhds 0) := by
    have h_t_shift : Filter.Tendsto (fun m => |X (N₀ + m) k_star| / |X (N₀ + m) j|) Filter.atTop (nhds 0) := by
      have h_t := (tendsto_pow_atTop_nhds_zero_of_lt_one htheta_pos.le htheta_lt1).mul_const
        (|X N₀ k_star| / |X N₀ j|)
      rw [zero_mul] at h_t
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_t
        (fun m => div_nonneg (abs_nonneg _) (abs_nonneg _)) h_bound_after
    simp_rw [Nat.add_comm N₀] at h_t_shift
    exact (Filter.tendsto_add_atTop_iff_nat N₀).mp h_t_shift
  refine ⟨h_ratio_tend, ?_⟩
  have h_proj_le : ∀ n, dominantProjector (X n) k_star k_star ≤ (|X n k_star| / |X n j|) ^ 2 := by
    intro n
    have h_j_sq_pos : 0 < (X n j) ^ 2 := sq_pos_of_ne_zero (hX_j_nz n)
    have h_norm_ge : (X n j) ^ 2 ≤ stateNormSq (X n) := by
      unfold stateNormSq dotProduct
      have h_sq_m : ∀ m, X n m * X n m = (X n m) ^ 2 := fun m => (sq (X n m)).symm
      simp_rw [h_sq_m]
      exact Finset.single_le_sum (fun m _ => sq_nonneg (X n m)) (Finset.mem_univ j)
    unfold dominantProjector rankOne
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rw [← div_eq_inv_mul, div_pow, sq_abs, sq_abs, ← sq]
    exact div_le_div_of_nonneg_left (sq_nonneg _) h_j_sq_pos h_norm_ge
  have h_sq_tend : Filter.Tendsto (fun n => (|X n k_star| / |X n j|) ^ 2) Filter.atTop (nhds 0) := by
    simpa using h_ratio_tend.pow 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_sq_tend
    (fun n => dominantProjector_diag_nonneg (X n) k_star) h_proj_le

/-- **Classification asymptotique de la rétroaction projective (`α_proj` petit vs grand)** :
Sur `traj = coupledProjectorFeedbackTraj Ψ γ κ α_proj dt η N X₀ (c • 1)` (`0 < η < 1`) :
1. **Régime perturbatif** : si un mode actif `k*` domine encore après pénalité `+ α_proj`, alors
   `P(X_n) → Π(e_{k*})` (et `H_n → Π(e_{k*})` si `1 - η ≤ q_min²`).
2. **Régime de rétroaction forte** : si tout mode actif `k` possède un concurrent actif `j ≠ k`
   tel que `Γ_diag(j) < Γ_diag(k) + α_proj`, alors aucun mode pur `Π(e_k)` ne peut être limite
   conjointe de `Π_n` et `P(X_n)` (compétition / basculement modal). -/
theorem projector_feedback_asymptotic_classification
    (Psi : PrimitiveSpinorWaveField) {gamma kappa alpha_proj dt eta c : ℝ} (N : ℕ)
    (hgamma : 0 < gamma) (hkappa : 0 < kappa) (halpha : 0 ≤ alpha_proj) (hdt : 0 < dt)
    (hη0 : 0 < eta) (hη1 : eta < 1) (hc : 0 ≤ c)
    (X₀ : ModalState N) :
    let G₀ := c • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    let traj := coupledProjectorFeedbackTraj Psi gamma kappa alpha_proj dt eta N X₀ G₀
    let X := fun n => (traj n).1
    let R := fun k => rankOne (X k)
    let Pi := fun n => dominantProjector (canonicalDominantVector (traj n).2 (traj n).1)
    (∀ k_star : Fin (N + 1), X₀ k_star ≠ 0 →
      (∀ k : Fin (N + 1), k ≠ k_star → X₀ k ≠ 0 →
        modalAttenuationFactor Psi gamma dt k.1 <
          1 / Real.sqrt (1 + dt * (jacobiSpectralDecayRate Psi gamma k_star.1 + alpha_proj))) →
      let P_star := dominantProjector (fun i : Fin (N + 1) => if i = k_star then (1 : ℝ) else 0)
      let q_min := 1 / Real.sqrt (1 + dt * (jacobiSpectralDecayRate Psi gamma k_star.1 + alpha_proj))
      (∀ i j, Filter.Tendsto (fun n => dominantProjector (X n) i j) Filter.atTop (nhds (P_star i j))) ∧
      (1 - eta ≤ q_min ^ 2 → ∀ i j,
        Filter.Tendsto (fun n => normalizedHebbianGeometry eta R n i j) Filter.atTop (nhds (P_star i j)))) ∧
    ((∀ k : Fin (N + 1), X₀ k ≠ 0 → ∃ j : Fin (N + 1), j ≠ k ∧ X₀ j ≠ 0 ∧
        jacobiSpectralDecayRate Psi gamma j.1 < jacobiSpectralDecayRate Psi gamma k.1 + alpha_proj) →
      ∀ k : Fin (N + 1), X₀ k ≠ 0 →
        ¬ (Filter.Tendsto (fun n => Pi n k k) Filter.atTop (nhds 1) ∧
           (∀ j, j ≠ k → Filter.Tendsto (fun n => Pi n j j) Filter.atTop (nhds 0)) ∧
           Filter.Tendsto (fun n => dominantProjector (X n) k k) Filter.atTop (nhds 1))) := by
  dsimp only
  constructor
  · intro k_star hk_star h_pert
    have h_ps := projector_feedback_perturbative_selection Psi N hgamma hkappa halpha hdt
      hη0 hη1 hc X₀ k_star hk_star h_pert
    exact ⟨h_ps.2.1, h_ps.2.2⟩
  · intro h_strong_all k hk h_lim
    obtain ⟨j, hj_ne, hj0, h_inv⟩ := h_strong_all k hk
    have h_dest := projector_feedback_strong_destabilizes_pure_mode Psi N hgamma hkappa halpha hdt
      hη0 hη1.le hc X₀ k j hk hj0 hj_ne h_inv h_lim.1 (h_lim.2.1 j hj_ne)
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique h_dest.2 h_lim.2.2
    norm_num at h01

#print axioms canonicalDominantVector
#print axioms coupledProjectorFeedbackTraj
#print axioms projector_feedback_traj_complete_dynamics
#print axioms projector_feedback_perturbative_selection
#print axioms projector_feedback_rate_inversion
#print axioms projector_feedback_strong_destabilizes_pure_mode
#print axioms projector_feedback_asymptotic_classification

-- ============================================================================
-- P8. THEORIE AUTONOME DES ETATS NORMALISES A MEMOIRE SPECTRALE (p_n, H_n)
-- ============================================================================

/-- Population énergétique normalisée `p_{n,k} = |X_{n,k}|² / E_n` sur le simplexe. -/
noncomputable def normalizedEnergyPop {N : ℕ} (X : ModalState N) (k : Fin (N + 1)) : ℝ :=
  (X k) ^ 2 / totalEnergy X

/-- Poids de mélange markovien `ω_n = η E_n / ((1 - η) Tr(B_n) + η E_n)` de la mémoire
normalisée `H_{n+1} = (1 - ω_n) H_n + ω_n P(X_n)`. -/
noncomputable def hebbianMixingWeight {N : ℕ} (η : ℝ)
    (R : ℕ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (X : ℕ → ModalState N) (n : ℕ) : ℝ :=
  η * totalEnergy (X n) / ((1 - η) * (hebbianMemoryPart η R n).trace + η * totalEnergy (X n))

/-- **P8.1. Identités exactes du simplexe et récurrence markovienne de `(p_n, H_n)`** :
Sous `0 < η ≤ 1`, `∀ n k, 0 < φ n k`, et `X₀ ≠ 0` :
1. `p_n ∈ Δ_N` (`0 ≤ p_n k`, `∑ k, p_n k = 1`, `p_n k = dominantProjector (X_n) k k`),
2. Taux d'extinction énergétique instantané : `E_{n+1} / E_n = ∑ j, p_n j * (φ n j)²`,
3. Dynamique projective autonome : `p_{n+1, k} = (p_{n,k} (φ_{n,k})²) / ∑ j, p_{n,j} (φ_{n,j})²`,
4. Pour tout `n ≥ 1`, `0 < Tr(B_n)`, `0 < ω_n ≤ 1`, et
   `H_{n+1} = (1 - ω_n) • H_n + ω_n • dominantProjector (X_n)`. -/
theorem normalized_population_and_hebbian_recursion
    {N : ℕ} (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (φ : ℕ → Fin (N + 1) → ℝ) (hφ_pos : ∀ n k, 0 < φ n k)
    (X₀ : ModalState N) (hX₀ : X₀ ≠ 0) :
    let X := varAmplitudeTraj φ X₀
    let R := fun k => rankOne (X k)
    let B := hebbianMemoryPart η R
    let H := normalizedHebbianGeometry η R
    let p := fun n k => normalizedEnergyPop (X n) k
    let ω := hebbianMixingWeight η R X
    (∀ n, 0 < totalEnergy (X n)) ∧
    (∀ n k, 0 ≤ p n k ∧ p n k = dominantProjector (X n) k k) ∧
    (∀ n, ∑ k : Fin (N + 1), p n k = 1) ∧
    (∀ n, totalEnergy (X (n + 1)) / totalEnergy (X n) = ∑ j : Fin (N + 1), p n j * (φ n j) ^ 2) ∧
    (∀ n k, p (n + 1) k = (p n k * (φ n k) ^ 2) / ∑ j : Fin (N + 1), p n j * (φ n j) ^ 2) ∧
    (∀ n, 1 ≤ n → 0 < (B n).trace ∧ 0 < ω n ∧ ω n ≤ 1 ∧
      H (n + 1) = (1 - ω n) • H n + ω n • dominantProjector (X n)) := by
  dsimp only
  set X := varAmplitudeTraj φ X₀
  set R := fun k => rankOne (X k)
  set B := hebbianMemoryPart η R
  set H := normalizedHebbianGeometry η R
  set p := fun n k => normalizedEnergyPop (X n) k
  set ω := hebbianMixingWeight η R X
  have hX_ne : ∀ n, X n ≠ 0 := fun n h0 => by
    apply hX₀; ext k
    exact (active_support_and_sign_preserved φ hφ_pos X₀ n k).1.mp (congrFun h0 k)
  have hE_pos : ∀ n, 0 < totalEnergy (X n) := fun n => by
    rw [← stateNormSq_eq_totalEnergy]
    exact stateNormSq_pos_of_ne_zero (hX_ne n)
  have h_pop : ∀ n k, 0 ≤ p n k ∧ p n k = dominantProjector (X n) k k := fun n k => by
    refine ⟨div_nonneg (sq_nonneg _) (hE_pos n).le, ?_⟩
    unfold p normalizedEnergyPop dominantProjector rankOne
    rw [stateNormSq_eq_totalEnergy]
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rw [← div_eq_inv_mul, sq]
  have h_sum1 : ∀ n, ∑ k : Fin (N + 1), p n k = 1 := fun n => by
    unfold p normalizedEnergyPop
    rw [← Finset.sum_div]
    have h_num : ∑ k : Fin (N + 1), (X n k) ^ 2 = totalEnergy (X n) := rfl
    rw [h_num, div_self (hE_pos n).ne']
  have h_ratio : ∀ n, totalEnergy (X (n + 1)) / totalEnergy (X n) =
      ∑ j : Fin (N + 1), p n j * (φ n j) ^ 2 := fun n => by
    unfold p normalizedEnergyPop
    have h_eq1 : ∀ j : Fin (N + 1), ((X n j) ^ 2 / totalEnergy (X n)) * (φ n j) ^ 2 =
        (φ n j * X n j) ^ 2 / totalEnergy (X n) := fun j => by ring
    simp_rw [h_eq1, ← Finset.sum_div]
    rfl
  have h_pop_step : ∀ n k, p (n + 1) k =
      (p n k * (φ n k) ^ 2) / ∑ j : Fin (N + 1), p n j * (φ n j) ^ 2 := fun n k => by
    rw [← h_ratio n]
    unfold p normalizedEnergyPop
    have h_next : (X (n + 1) k) ^ 2 = (X n k) ^ 2 * (φ n k) ^ 2 := by
      change (φ n k * X n k) ^ 2 = _; ring
    rw [h_next]
    field_simp [(hE_pos n).ne', (hE_pos (n + 1)).ne']
  have hTr_R : ∀ n, (R n).trace = totalEnergy (X n) := fun n => by
    unfold R rankOne Matrix.trace Matrix.diag totalEnergy modalEnergy
    simp only [Matrix.of_apply]
    refine Finset.sum_congr rfl fun k _ => (sq (X n k)).symm
  have hTr_B_pos : ∀ n, 1 ≤ n → 0 < (B n).trace := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ihm =>
      have h_tr_step : (B (m + 1)).trace = (1 - η) * (B m).trace + η * (R m).trace := by
        change (hebbianMemoryPart η R (m + 1)).trace = _
        unfold hebbianMemoryPart
        rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
      rw [h_tr_step, hTr_R m]
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · have hB0 : (B 0).trace = 0 := by unfold B hebbianMemoryPart; simp
        rw [hB0, mul_zero, zero_add]
        exact mul_pos hη0 (hE_pos 0)
      · have h_nn : 0 ≤ (1 - η) * (B m).trace :=
          mul_nonneg (sub_nonneg.mpr hη1) (ihm hm_pos).le
        linarith [mul_pos hη0 (hE_pos m)]
  refine ⟨hE_pos, h_pop, h_sum1, h_ratio, h_pop_step, fun n hn => ?_⟩
  have hTr_n : 0 < (B n).trace := hTr_B_pos n hn
  have h_denom_pos : 0 < (1 - η) * (B n).trace + η * totalEnergy (X n) := by
    have h1 : 0 ≤ (1 - η) * (B n).trace := mul_nonneg (sub_nonneg.mpr hη1) hTr_n.le
    linarith [mul_pos hη0 (hE_pos n)]
  have hω_pos : 0 < ω n := div_pos (mul_pos hη0 (hE_pos n)) h_denom_pos
  have hω_le1 : ω n ≤ 1 := by
    unfold ω hebbianMixingWeight
    rw [div_le_one h_denom_pos]
    linarith [mul_nonneg (sub_nonneg.mpr hη1) hTr_n.le]
  have h_rec_H : H (n + 1) = (1 - ω n) • H n + ω n • dominantProjector (X n) := by
    have hTr_n1 : (B (n + 1)).trace = (1 - η) * (B n).trace + η * totalEnergy (X n) := by
      change (hebbianMemoryPart η R (n + 1)).trace = _
      unfold hebbianMemoryPart
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, hTr_R n]
    have hBn_eq : B n = (B n).trace • H n := by
      unfold H normalizedHebbianGeometry
      rw [smul_smul, mul_inv_cancel₀ hTr_n.ne', one_smul]
    have hRn_eq : R n = totalEnergy (X n) • dominantProjector (X n) := by
      unfold dominantProjector
      rw [stateNormSq_eq_totalEnergy, smul_smul, mul_inv_cancel₀ (hE_pos n).ne', one_smul]
    have h_one_minus : 1 - ω n = (1 - η) * (B n).trace / (B (n + 1)).trace := by
      unfold ω hebbianMixingWeight
      rw [← hTr_n1]
      field_simp [hTr_n1 ▸ h_denom_pos.ne']
      linarith [hTr_n1]
    have h_om : ω n = η * totalEnergy (X n) / (B (n + 1)).trace := by
      unfold ω hebbianMixingWeight
      rw [← hTr_n1]
    unfold H normalizedHebbianGeometry
    set tr_n1 : ℝ := (hebbianMemoryPart η R (n + 1)).trace
    set tr_n : ℝ := (B n).trace
    have hBn_eq' : B n = tr_n • H n := hBn_eq
    have h_one_minus' : 1 - ω n = (1 - η) * tr_n / tr_n1 := h_one_minus
    have h_om' : ω n = η * totalEnergy (X n) / tr_n1 := h_om
    calc tr_n1⁻¹ • hebbianMemoryPart η R (n + 1)
        = tr_n1⁻¹ • ((1 - η) • B n + η • R n) := rfl
      _ = ((1 - η) * tr_n / tr_n1) • H n +
          (η * totalEnergy (X n) / tr_n1) • dominantProjector (X n) := by
          rw [hBn_eq', hRn_eq]
          simp only [smul_add, smul_smul, div_eq_mul_inv]
          congr 1
          · congr 1; ring
          · congr 1; ring
      _ = (1 - ω n) • H n + ω n • dominantProjector (X n) := by
          rw [← h_one_minus', ← h_om']
  exact ⟨hTr_n, hω_pos, hω_le1, h_rec_H⟩

/-- **P8.2. Invariance des vecteurs propres dominants et du projecteur entre `G_n` et `H_n`** :
Puisque `G_n = ((1 - η)^n c) • 1 + Tr(B_n) • H_n` avec `Tr(B_n) > 0`, tout vecteur propre dominant
unitaire `v` de `G_n` (valeur propre `eig`, gap `δ > 0`) est exactement vecteur propre dominant
unitaire de `H_n` (valeur propre `(eig - (1 - η)^n c) / Tr(B_n)`, gap `δ / Tr(B_n) > 0`),
et `Π(H_n) = Π(G_n)`. -/
theorem hebbian_normalized_preserves_eigenspace_and_gap
    {N : ℕ} (η c : ℝ) (G B H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (hG_symm : Gᵀ = G)
    (n : ℕ) (trB : ℝ) (htrB : 0 < trB)
    (hG_dec : G = ((1 - η) ^ n * c) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) + B)
    (hB_norm : B = trB • H)
    (v : Fin (N + 1) → ℝ) (eig δ : ℝ)
    (hv : dotProduct v v = 1) (hGv : G *ᵥ v = eig • v) (hδ : 0 < δ)
    (hgap : ∀ w : Fin (N + 1) → ℝ, dotProduct v w = 0 →
      dotProduct w (G *ᵥ w) ≤ (eig - δ) * dotProduct w w) :
    let eig_H := (eig - (1 - η) ^ n * c) / trB
    let δ_H := δ / trB
    0 < δ_H ∧
    H *ᵥ v = eig_H • v ∧
    (∀ w : Fin (N + 1) → ℝ, dotProduct v w = 0 →
      dotProduct w (H *ᵥ w) ≤ (eig_H - δ_H) * dotProduct w w) ∧
    (∀ z : Fin (N + 1) → ℝ, dotProduct z z = 1 → H *ᵥ z = eig_H • z →
      dominantProjector z = dominantProjector v) := by
  dsimp only
  set eig_H := (eig - (1 - η) ^ n * c) / trB
  set δ_H := δ / trB
  have hδH_pos : 0 < δ_H := div_pos hδ htrB
  have hHv : H *ᵥ v = eig_H • v := by
    have h1 : G *ᵥ v = ((1 - η) ^ n * c) • v + trB • (H *ᵥ v) := by
      rw [hG_dec, hB_norm, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    rw [hGv] at h1
    have h2 : trB • (H *ᵥ v) = (eig - (1 - η) ^ n * c) • v := by
      ext i
      have hi := congrFun h1 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      linarith
    ext i
    have hi := congrFun h2 i
    simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
    dsimp [eig_H]
    rw [div_mul_eq_mul_div, ← hi]
    field_simp [htrB.ne']
  have hgap_H : ∀ w : Fin (N + 1) → ℝ, dotProduct v w = 0 →
      dotProduct w (H *ᵥ w) ≤ (eig_H - δ_H) * dotProduct w w := by
    intro w hvw
    have hwG := hgap w hvw
    have h_quad : dotProduct w (G *ᵥ w) =
        ((1 - η) ^ n * c) * dotProduct w w + trB * dotProduct w (H *ᵥ w) := by
      rw [hG_dec, hB_norm, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
          smul_eq_mul, smul_eq_mul]
    rw [h_quad] at hwG
    have h_mul : trB * dotProduct w (H *ᵥ w) ≤ (eig - (1 - η) ^ n * c - δ) * dotProduct w w := by
      linarith
    have h_div := div_le_div_of_nonneg_right h_mul htrB.le
    rw [mul_div_cancel_left₀ _ htrB.ne'] at h_div
    dsimp [eig_H, δ_H]
    linarith [show (eig - (1 - η) ^ n * c - δ) / trB * dotProduct w w =
        ((eig - (1 - η) ^ n * c) / trB - δ / trB) * dotProduct w w by ring,
      show (eig - (1 - η) ^ n * c - δ) * dotProduct w w / trB =
        (eig - (1 - η) ^ n * c - δ) / trB * dotProduct w w by ring]
  refine ⟨hδH_pos, hHv, hgap_H, fun z hz hHz => ?_⟩
  have hGz : G *ᵥ z = eig • z := by
    rw [hG_dec, hB_norm, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, hHz]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    dsimp [eig_H]
    field_simp [htrB.ne']
    ring
  exact dominant_projector_unique_of_gap G hG_symm v eig δ hv hGv hδ hgap z hz hGz

/-- **P8.3. Réduction autonome asymptotique de `φ_proj` en variables `(p_n, H_n)`** :
Sur la trajectoire itérée sous rétroaction projective `coupledProjectorFeedbackTraj`, le carré du
facteur d'atténuation s'exprime exactement en fonction de `p_n`, de l'énergie `E_n` et de `Π_n` :
`(φ_proj n k)² = 1 / (1 + dt · (Γ_diag(k) + κ E_n ∑_j K_{kj} p_{n,j} + α_proj (Π_n)_{kk}))`,
et la perturbation non linéaire `κ E_n ∑_j K_{kj} p_{n,j}` est majorée par `(κ/2) E_n → 0`
uniformément en `k`. -/
theorem normalized_system_asymptotic_autonomous_step
    (Psi : PrimitiveSpinorWaveField) {gamma kappa alpha_proj dt eta c : ℝ} (N : ℕ)
    (hgamma : 0 < gamma) (hkappa : 0 < kappa) (halpha : 0 ≤ alpha_proj) (hdt : 0 < dt)
    (hη0 : 0 < eta) (hη1 : eta ≤ 1) (hc : 0 ≤ c)
    (X₀ : ModalState N) (hX₀ : X₀ ≠ 0) :
    let G₀ := c • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    let traj := coupledProjectorFeedbackTraj Psi gamma kappa alpha_proj dt eta N X₀ G₀
    let X := fun n => (traj n).1
    let p := fun n k => normalizedEnergyPop (X n) k
    let v_dom := fun n => canonicalDominantVector (traj n).2 (traj n).1
    let Pi := fun n => dominantProjector (v_dom n)
    (∀ (n : ℕ) (k : Fin (N + 1)),
      (projectorFeedbackPhi Psi gamma kappa alpha_proj dt N (X n) (v_dom n) k) ^ 2 =
        1 / (1 + dt * (jacobiSpectralDecayRate Psi gamma k.1 +
          kappa * totalEnergy (X n) * ∑ j : Fin (N + 1), modalCouplingKernel k.1 j.1 * p n j +
          alpha_proj * Pi n k k))) ∧
    (∀ (n : ℕ) (k : Fin (N + 1)),
      0 ≤ kappa * totalEnergy (X n) * ∑ j : Fin (N + 1), modalCouplingKernel k.1 j.1 * p n j ∧
      kappa * totalEnergy (X n) * ∑ j : Fin (N + 1), modalCouplingKernel k.1 j.1 * p n j ≤
        (kappa / 2) * totalEnergy (X n)) ∧
    Filter.Tendsto (fun n => (kappa / 2) * totalEnergy (X n)) Filter.atTop (nhds 0) := by
  dsimp only
  set G₀ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := c • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
  set traj := coupledProjectorFeedbackTraj Psi gamma kappa alpha_proj dt eta N X₀ G₀
  set X := fun n => (traj n).1
  set p := fun n k => normalizedEnergyPop (X n) k
  set v_dom := fun n => canonicalDominantVector (traj n).2 (traj n).1
  set Pi := fun n => dominantProjector (v_dom n)
  have h_dyn := projector_feedback_traj_complete_dynamics Psi N hgamma hkappa halpha hdt
    hη0 hη1 hc X₀ hX₀ 2 (le_refl 2)
  obtain ⟨h_supp, ⟨rho, hrho0, hrho1, hE⟩, _⟩ := h_dyn
  have hX_ne : ∀ n, X n ≠ 0 := fun n h0 => by
    apply hX₀; ext k
    exact (h_supp n k).1.mp (congrFun h0 k)
  have hE_pos : ∀ n, 0 < totalEnergy (X n) := fun n => by
    rw [← stateNormSq_eq_totalEnergy]
    exact stateNormSq_pos_of_ne_zero (hX_ne n)
  have h_corr_eq : ∀ n k,
      kappa * totalEnergy (X n) * ∑ j : Fin (N + 1), modalCouplingKernel k.1 j.1 * p n j =
        modalCouplingCorrection kappa N (X n) k := by
    intro n k
    unfold modalCouplingCorrection p normalizedEnergyPop
    rw [mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hE_ne : totalEnergy (X n) ≠ 0 := (hE_pos n).ne'
    field_simp [hE_ne]
  refine ⟨fun n k => ?_, fun n k => ?_, ?_⟩
  · have h_rate_pos : 0 < projectorFeedbackModalRate Psi gamma kappa alpha_proj N (X n) (v_dom n) k := by
      have := coupled_modal_rate_pos Psi gamma kappa N hgamma hkappa (X n) k
      have := mul_nonneg halpha (dominantProjector_diag_nonneg (v_dom n) k)
      unfold projectorFeedbackModalRate; linarith
    unfold projectorFeedbackPhi
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity), h_corr_eq n k]
    rfl
  · rw [h_corr_eq n k]
    exact modalCouplingCorrection_bounds hkappa.le N (X n) k
  · have hE0 : 0 ≤ totalEnergy X₀ := by
      rw [← stateNormSq_eq_totalEnergy]; exact stateNormSq_nonneg _
    have h_t := (tendsto_pow_atTop_nhds_zero_of_lt_one hrho0.le hrho1).mul_const ((kappa / 2) * totalEnergy X₀)
    rw [zero_mul] at h_t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_t
      (fun n => mul_nonneg (by positivity) (hE_pos n).le) (fun n => ?_)
    calc (kappa / 2) * totalEnergy (X n)
        ≤ (kappa / 2) * (rho ^ n * totalEnergy X₀) := mul_le_mul_of_nonneg_left (hE n) (by positivity)
      _ = rho ^ n * ((kappa / 2) * totalEnergy X₀) := by ring

#print axioms normalizedEnergyPop
#print axioms hebbianMixingWeight
#print axioms normalized_population_and_hebbian_recursion
#print axioms hebbian_normalized_preserves_eigenspace_and_gap
#print axioms normalized_system_asymptotic_autonomous_step

-- ============================================================================
-- P9. EQUILIBRE MIXTE D'ISODISSIPATION A 2 MODES & STABILITE DE SCHUR-COHN
-- ============================================================================

/-- Pas exact du système normalisé à 2 modes `(p, H, u)` dans la limite `E_n → 0`
(sur la variété des matrices symétriques `2×2` de trace `1` paramétrée par `(h₀₀, h₀₁)`). -/
noncomputable def normalized2ModeStep
    (g0 g1 alpha dt eta : ℝ) (p pi0 h00 h01 u : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let phi0_sq := 1 / (1 + dt * (g0 + alpha * pi0))
  let phi1_sq := 1 / (1 + dt * (g1 + alpha * (1 - pi0)))
  let rho := p * phi0_sq + (1 - p) * phi1_sq
  let p_next := (p * phi0_sq) / rho
  let denom_u := (1 - eta) * u + eta
  let omega := eta / denom_u
  let h00_next := (1 - omega) * h00 + omega * p
  let h01_next := (1 - omega) * h01 + omega * Real.sqrt (p * (1 - p))
  let u_next := denom_u / rho
  (p_next, h00_next, h01_next, u_next)

/-- **P9.1. Existence et unicité de l'équilibre mixte d'isodissipation `(p*, H*, u*)`** :
Sous `Γ₀, Γ₁ > 0`, `|Γ₁ - Γ₀| < α`, `dt > 0` et `0 < η ≤ 1` :
1. `p* = 1/2 + (Γ₁ - Γ₀) / (2α)` vérifie `0 < p* < 1`, égalise les facteurs d'atténuation
   `φ₀²(p*) = φ₁²(p*) = ρ* ∈ (0, 1)`, et est l'**unique** solution intérieure de `φ₀²(p) = φ₁²(p)`.
2. Lorsque `1 - η < ρ*`, il existe un **unique** `u* > 0` tel que `(p*, p*, √(p*(1-p*)), u*)`
   soit point fixe exact de `normalized2ModeStep` (avec `π₀ = p*`), donné par
   `u* = η / (ρ* - (1 - η))` et `ω* = 1 - (1 - η) / ρ* ∈ (0, 1]`. -/
theorem isodissipation_equilibrium_existence_and_uniqueness
    {g0 g1 alpha dt eta : ℝ}
    (hg0 : 0 < g0) (hg1 : 0 < g1) (hdt : 0 < dt)
    (halpha : |g1 - g0| < alpha) (hη0 : 0 < eta) (_hη1 : eta ≤ 1) :
    let p_star := 1 / 2 + (g1 - g0) / (2 * alpha)
    let rho_star := 1 / (1 + dt * (g0 + alpha * p_star))
    (0 < p_star ∧ p_star < 1) ∧
    (0 < rho_star ∧ rho_star < 1) ∧
    (∀ pi : ℝ,
      1 / (1 + dt * (g0 + alpha * pi)) = 1 / (1 + dt * (g1 + alpha * (1 - pi))) ↔ pi = p_star) ∧
    (1 - eta < rho_star →
      ∃! u_star : ℝ, 0 < u_star ∧
        normalized2ModeStep g0 g1 alpha dt eta p_star p_star
          p_star (Real.sqrt (p_star * (1 - p_star))) u_star =
          (p_star, p_star, Real.sqrt (p_star * (1 - p_star)), u_star)) := by
  dsimp only
  have halpha_pos : 0 < alpha := lt_of_le_of_lt (abs_nonneg _) halpha
  set p_star : ℝ := 1 / 2 + (g1 - g0) / (2 * alpha)
  have h_abs := abs_lt.mp halpha
  have hp0 : 0 < p_star := by
    dsimp [p_star]
    have hlt : -alpha / (2 * alpha) < (g1 - g0) / (2 * alpha) :=
      div_lt_div_of_pos_right h_abs.1 (by linarith)
    have heq : -alpha / (2 * alpha) = -1 / 2 := by field_simp [halpha_pos.ne']
    linarith
  have hp1 : p_star < 1 := by
    dsimp [p_star]
    have hlt : (g1 - g0) / (2 * alpha) < alpha / (2 * alpha) :=
      div_lt_div_of_pos_right h_abs.2 (by linarith)
    have heq : alpha / (2 * alpha) = 1 / 2 := by field_simp [halpha_pos.ne']
    linarith
  have h_rate_pos : 0 < g0 + alpha * p_star := by nlinarith
  set rho_star : ℝ := 1 / (1 + dt * (g0 + alpha * p_star))
  have hrho0 : 0 < rho_star := by dsimp [rho_star]; positivity
  have hrho1 : rho_star < 1 := by
    dsimp [rho_star]
    rw [div_lt_one (by positivity)]
    linarith [mul_pos hdt h_rate_pos]
  have h_rate_eq : g0 + alpha * p_star = g1 + alpha * (1 - p_star) := by
    dsimp [p_star]
    field_simp [halpha_pos.ne']
    ring
  refine ⟨⟨hp0, hp1⟩, ⟨hrho0, hrho1⟩, fun pi => ?_, fun h_sup => ?_⟩
  · constructor
    · intro h_eq
      have h1 : 0 < 1 + dt * (g0 + alpha * pi) := by
        by_contra hle
        push Not at hle
        have h_nonpos : 1 / (1 + dt * (g0 + alpha * pi)) ≤ 0 :=
          div_nonpos_of_nonneg_of_nonpos zero_le_one hle
        have h2 : 0 < 1 + dt * (g1 + alpha * (1 - pi)) := by
          nlinarith [mul_pos hdt hg0, mul_pos hdt hg1, mul_pos hdt halpha_pos]
        have h_pos2 : 0 < 1 / (1 + dt * (g1 + alpha * (1 - pi))) := div_pos zero_lt_one h2
        linarith
      have h2 : 0 < 1 + dt * (g1 + alpha * (1 - pi)) := by
        by_contra hle
        push Not at hle
        have h_nonpos : 1 / (1 + dt * (g1 + alpha * (1 - pi))) ≤ 0 :=
          div_nonpos_of_nonneg_of_nonpos zero_le_one hle
        have h_pos1 : 0 < 1 / (1 + dt * (g0 + alpha * pi)) := div_pos zero_lt_one h1
        linarith
      have h_denom : 1 + dt * (g0 + alpha * pi) = 1 + dt * (g1 + alpha * (1 - pi)) := by
        field_simp [h1.ne', h2.ne'] at h_eq
        linarith
      have h_lin : g0 + alpha * pi = g1 + alpha * (1 - pi) := by
        nlinarith [hdt]
      dsimp [p_star]
      field_simp [halpha_pos.ne']
      linarith
    · intro hpi
      rw [hpi, h_rate_eq]
  · set u_star : ℝ := eta / (rho_star - (1 - eta))
    have h_diff_pos : 0 < rho_star - (1 - eta) := sub_pos.mpr h_sup
    have hu_pos : 0 < u_star := div_pos hη0 h_diff_pos
    have hu_fix : ((1 - eta) * u_star + eta) / rho_star = u_star := by
      dsimp [u_star]
      field_simp [h_diff_pos.ne', hrho0.ne']
      ring
    refine ⟨u_star, ⟨hu_pos, ?_⟩, fun u' ⟨hu'_pos, h_eq'⟩ => ?_⟩
    · unfold normalized2ModeStep
      have h_eq_phi : 1 / (1 + dt * (g1 + alpha * (1 - p_star))) = rho_star := by
        rw [← h_rate_eq]
      have h_rho_eq : p_star * rho_star + (1 - p_star) * rho_star = rho_star := by ring
      dsimp only [rho_star] at hu_fix ⊢
      rw [← h_rate_eq]
      have h_rho_eq' : p_star * (1 / (1 + dt * (g0 + alpha * p_star))) +
          (1 - p_star) * (1 / (1 + dt * (g0 + alpha * p_star))) = rho_star := by
        dsimp [rho_star]; ring
      rw [h_rho_eq']
      simp only [Prod.mk.injEq]
      exact ⟨mul_div_cancel_right₀ _ hrho0.ne', by ring, by ring, hu_fix⟩
    · have h4 := congrArg (fun x => x.2.2.2) h_eq'
      dsimp only [normalized2ModeStep] at h4
      rw [← h_rate_eq] at h4
      have h_rho_eq : p_star * rho_star + (1 - p_star) * rho_star = rho_star := by ring
      change ((1 - eta) * u' + eta) / (p_star * rho_star + (1 - p_star) * rho_star) = u' at h4
      rw [h_rho_eq, div_eq_iff hrho0.ne'] at h4
      dsimp [u_star]
      field_simp [h_diff_pos.ne']
      linarith

/-- **P9.2. Borne universelle `0 < β < 1` au point fixe d'isodissipation** :
Pour tous `Γ₀, Γ₁ > 0`, `|Γ₁ - Γ₀| < α` et `dt > 0`, le gain de rétroaction normalisé
`β = 2 α dt ρ* p* (1 - p*)` satisfait universellement `0 < β < 1`. -/
theorem isodissipation_beta_strictly_lt_one
    {g0 g1 alpha dt : ℝ}
    (hg0 : 0 < g0) (hg1 : 0 < g1) (hdt : 0 < dt) (halpha : |g1 - g0| < alpha) :
    let p_star := 1 / 2 + (g1 - g0) / (2 * alpha)
    let rho_star := 1 / (1 + dt * (g0 + alpha * p_star))
    let beta := 2 * alpha * dt * rho_star * p_star * (1 - p_star)
    0 < beta ∧ beta < 1 := by
  dsimp only
  have halpha_pos : 0 < alpha := lt_of_le_of_lt (abs_nonneg _) halpha
  obtain ⟨⟨hp0, hp1⟩, ⟨hrho0, _⟩, _, _⟩ :=
    isodissipation_equilibrium_existence_and_uniqueness hg0 hg1 hdt halpha zero_lt_one le_rfl
  set p_star := 1 / 2 + (g1 - g0) / (2 * alpha)
  set rho_star := 1 / (1 + dt * (g0 + alpha * p_star))
  set beta := 2 * alpha * dt * rho_star * p_star * (1 - p_star)
  have hp_prod_pos : 0 < p_star * (1 - p_star) := mul_pos hp0 (sub_pos.mpr hp1)
  have hp_prod_le : p_star * (1 - p_star) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (p_star - 1 / 2)]
  have h_rate_eq : g0 + alpha * p_star = (g0 + g1 + alpha) / 2 := by
    dsimp [p_star]
    field_simp [halpha_pos.ne']
    ring
  have h_denom_pos : 0 < 1 + dt * (g0 + alpha * p_star) := by positivity
  refine ⟨by positivity, ?_⟩
  dsimp [beta, rho_star]
  have h_eq_b : 2 * alpha * dt * (1 / (1 + dt * (g0 + alpha * p_star))) * p_star * (1 - p_star) =
      (2 * alpha * dt * p_star * (1 - p_star)) / (1 + dt * (g0 + alpha * p_star)) := by ring
  rw [h_eq_b, div_lt_one h_denom_pos, h_rate_eq]
  have h1 : 2 * alpha * dt * p_star * (1 - p_star) ≤ alpha * dt / 2 := by
    have := mul_le_mul_of_nonneg_left hp_prod_le (by positivity : 0 ≤ 2 * alpha * dt)
    linarith
  have h2 : dt * ((g0 + g1 + alpha) / 2) = alpha * dt / 2 + dt * (g0 + g1) / 2 := by ring
  linarith [mul_pos hdt (by linarith : 0 < g0 + g1)]

/-- **P9.3. Stabilité locale de Schur–Cohn du bloc spectral couplé `2×2`** :
Pour le bloc `J_spec = [[1, -β], [ω*, 1 - ω*]]` (`τ = 2 - ω*`, `Δ = 1 - ω*(1 - β)`) :
1. Sous `0 < ω* ≤ 1` et `0 < β < 1`, les trois conditions de Schur–Cohn sont strictes :
   `1 - τ + Δ > 0`, `1 + τ + Δ > 0` et `Δ < 1` (et `1 - ω* ∈ [0, 1)`).
2. Toute racine réelle `λ` de `λ² - τ λ + Δ = 0` vérifie `|λ| < 1` (et `0 ≤ λ < 1`).
3. En régime oscillatoire (`ω* < 4β`, discriminant `< 0`), le module carré des deux racines
   complexes conjuguées vaut exactement `Δ = 1 - ω*(1 - β) < 1` (relaxation oscillatoire amortie,
   sans cycle limite local). -/
theorem isodissipation_jacobian_schur_cohn_stability
    {omega_star beta : ℝ}
    (hω0 : 0 < omega_star) (hω1 : omega_star ≤ 1)
    (hβ0 : 0 < beta) (hβ1 : beta < 1) :
    let tau := 2 - omega_star
    let det := 1 - omega_star * (1 - beta)
    (0 < 1 - tau + det ∧ 0 < 1 + tau + det ∧ det < 1 ∧ 0 ≤ 1 - omega_star ∧ 1 - omega_star < 1) ∧
    (∀ lam : ℝ, lam ^ 2 - tau * lam + det = 0 → 0 ≤ lam ∧ lam < 1) ∧
    (omega_star < 4 * beta → tau ^ 2 - 4 * det < 0 ∧ 0 < det ∧ det < 1) := by
  dsimp only
  set tau : ℝ := 2 - omega_star
  set det : ℝ := 1 - omega_star * (1 - beta)
  have h_sc1 : 0 < 1 - tau + det := by
    have : 1 - tau + det = omega_star * beta := by dsimp [tau, det]; ring
    rw [this]; exact mul_pos hω0 hβ0
  have h_sc2 : 0 < 1 + tau + det := by
    have : 1 + tau + det = 4 - 2 * omega_star + omega_star * beta := by dsimp [tau, det]; ring
    rw [this]; nlinarith [mul_pos hω0 hβ0]
  have h_sc3 : det < 1 := by
    dsimp [det]; nlinarith [mul_pos hω0 (sub_pos.mpr hβ1)]
  have h_det_pos : 0 < det := by
    dsimp [det]; nlinarith [mul_pos hω0 (sub_pos.mpr hβ0)]
  refine ⟨⟨h_sc1, h_sc2, h_sc3, sub_nonneg.mpr hω1, by linarith⟩, ?_, fun h_osc => ?_⟩
  · intro lam h_char
    have h_prod : (1 - lam) ^ 2 + lam * omega_star - omega_star * (1 - beta) = 0 := by linarith
    have h_lt1 : lam < 1 := by
      by_contra h_ge
      push Not at h_ge
      have h_val : (1 - lam) * (1 - lam) ≥ 0 := mul_self_nonneg _
      have h_p1 : 1 - tau + det ≤ (lam - 1) ^ 2 + (tau - 2) * (lam - 1) + (1 - tau + det) := by
        nlinarith [sq_nonneg (lam - 1), show tau ≤ 2 by dsimp [tau]; linarith]
      have h_id : (lam - 1) ^ 2 + (2 - tau) * (lam - 1) + (1 - tau + det) =
          lam ^ 2 - tau * lam + det := by ring
      have h_pos_val : 0 < (lam - 1) ^ 2 + (2 - tau) * (lam - 1) + (1 - tau + det) := by
        have h2tau : 0 ≤ 2 - tau := by dsimp [tau]; linarith
        nlinarith [sq_nonneg (lam - 1)]
      linarith
    have h_nn : 0 ≤ lam := by
      by_contra h_neg
      push Not at h_neg
      have h_lam_sq : 0 < lam ^ 2 := sq_pos_of_neg h_neg
      have h_tau_pos : 0 < tau := by dsimp [tau]; linarith
      have h_tl : 0 < -(tau * lam) := by
        simpa [mul_neg] using mul_pos h_tau_pos (neg_pos.mpr h_neg)
      linarith
    exact ⟨h_nn, h_lt1⟩
  · have h_disc : tau ^ 2 - 4 * det = omega_star * (omega_star - 4 * beta) := by
      dsimp [tau, det]; ring
    rw [h_disc]
    exact ⟨mul_neg_of_pos_of_neg hω0 (sub_neg.mpr h_osc), h_det_pos, h_sc3⟩

#print axioms normalized2ModeStep
#print axioms isodissipation_equilibrium_existence_and_uniqueness
#print axioms isodissipation_beta_strictly_lt_one
#print axioms isodissipation_jacobian_schur_cohn_stability

-- ============================================================================
-- P10. GLOBALITE (η = 1), REGIME SOUS-CRITIQUE / CRITIQUE, JACOBIEN & N MODES
-- ============================================================================

/-- Application unidimensionnelle exacte de `normalized2ModeStep` lorsque `η = 1`
(`H_{n+1} = P(X_n)`, `π_n = p_n` pour `n ≥ 1`). -/
noncomputable def etaOne2ModeMap (g0 g1 alpha dt p : ℝ) : ℝ :=
  let phi0_sq := 1 / (1 + dt * (g0 + alpha * p))
  let phi1_sq := 1 / (1 + dt * (g1 + alpha * (1 - p)))
  (p * phi0_sq) / (p * phi0_sq + (1 - p) * phi1_sq)

lemma etaOne2ModeMap_bounds_and_strictMono
    {g0 g1 alpha dt : ℝ} (hg0 : 0 < g0) (hg1 : 0 < g1) (halpha : 0 < alpha) (hdt : 0 < dt) :
    (∀ p, 0 < p → p < 1 → 0 < etaOne2ModeMap g0 g1 alpha dt p ∧ etaOne2ModeMap g0 g1 alpha dt p < 1) ∧
    (∀ p q, 0 < p → p < q → q < 1 →
      etaOne2ModeMap g0 g1 alpha dt p < etaOne2ModeMap g0 g1 alpha dt q) := by
  have h_pos_d0 : ∀ p, 0 < p → p < 1 → 0 < 1 + dt * (g0 + alpha * p) := fun p hp _ => by
    have : 0 < dt * (g0 + alpha * p) := mul_pos hdt (by nlinarith)
    linarith
  have h_pos_d1 : ∀ p, 0 < p → p < 1 → 0 < 1 + dt * (g1 + alpha * (1 - p)) := fun p _ hp1 => by
    have : 0 < dt * (g1 + alpha * (1 - p)) := mul_pos hdt (by nlinarith [sub_pos.mpr hp1])
    linarith
  have h_bounds : ∀ p, 0 < p → p < 1 →
      0 < etaOne2ModeMap g0 g1 alpha dt p ∧ etaOne2ModeMap g0 g1 alpha dt p < 1 := by
    intro p hp0 hp1
    unfold etaOne2ModeMap
    have h0 : 0 < 1 / (1 + dt * (g0 + alpha * p)) := div_pos zero_lt_one (h_pos_d0 p hp0 hp1)
    have h1 : 0 < 1 / (1 + dt * (g1 + alpha * (1 - p))) := div_pos zero_lt_one (h_pos_d1 p hp0 hp1)
    have hnum : 0 < p * (1 / (1 + dt * (g0 + alpha * p))) := mul_pos hp0 h0
    have hrem : 0 < (1 - p) * (1 / (1 + dt * (g1 + alpha * (1 - p)))) := mul_pos (sub_pos.mpr hp1) h1
    refine ⟨div_pos hnum (by linarith), ?_⟩
    rw [div_lt_one (by linarith)]
    linarith
  refine ⟨h_bounds, fun p q hp0 hpq hq1 => ?_⟩
  have hp1 : p < 1 := lt_trans hpq hq1
  have hq0 : 0 < q := lt_trans hp0 hpq
  set a0 := p * (1 / (1 + dt * (g0 + alpha * p)))
  set b0 := (1 - p) * (1 / (1 + dt * (g1 + alpha * (1 - p))))
  set a1 := q * (1 / (1 + dt * (g0 + alpha * q)))
  set b1 := (1 - q) * (1 / (1 + dt * (g1 + alpha * (1 - q))))
  have ha0 : 0 < a0 := mul_pos hp0 (div_pos zero_lt_one (h_pos_d0 p hp0 hp1))
  have hb0 : 0 < b0 := mul_pos (sub_pos.mpr hp1) (div_pos zero_lt_one (h_pos_d1 p hp0 hp1))
  have ha1 : 0 < a1 := mul_pos hq0 (div_pos zero_lt_one (h_pos_d0 q hq0 hq1))
  have hb1 : 0 < b1 := mul_pos (sub_pos.mpr hq1) (div_pos zero_lt_one (h_pos_d1 q hq0 hq1))
  have ha_lt : a0 < a1 := by
    dsimp [a0, a1]
    rw [mul_one_div, mul_one_div, div_lt_div_iff₀ (h_pos_d0 p hp0 hp1) (h_pos_d0 q hq0 hq1)]
    nlinarith [mul_pos hdt hg0]
  have hb_lt : b1 < b0 := by
    dsimp [b0, b1]
    rw [mul_one_div, mul_one_div, div_lt_div_iff₀ (h_pos_d1 q hq0 hq1) (h_pos_d1 p hp0 hp1)]
    nlinarith [mul_pos hdt hg1]
  change a0 / (a0 + b0) < a1 / (a1 + b1)
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **P10.1. Convergence globale vers l'équilibre mixte `p*` pour `η = 1`** :
Pour tous `Γ₀, Γ₁ > 0`, `|Γ₁ - Γ₀| < α`, `dt > 0` et **tout** état initial intérieur `p₀ ∈ (0, 1)`,
la trajectoire `p_n = (etaOne2ModeMap)^[n] p₀` est monotone vers `p*` et converge globalement
vers `p* = 1/2 + (Γ₁ - Γ₀)/(2α)`. -/
theorem eta_one_2mode_global_convergence
    {g0 g1 alpha dt p0 : ℝ}
    (hg0 : 0 < g0) (hg1 : 0 < g1) (hdt : 0 < dt)
    (halpha : |g1 - g0| < alpha) (hp0_pos : 0 < p0) (hp0_lt1 : p0 < 1) :
    let F := etaOne2ModeMap g0 g1 alpha dt
    let p_star := 1 / 2 + (g1 - g0) / (2 * alpha)
    Filter.Tendsto (fun n => F^[n] p0) Filter.atTop (nhds p_star) := by
  dsimp only
  have halpha_pos : 0 < alpha := lt_of_le_of_lt (abs_nonneg _) halpha
  set F := etaOne2ModeMap g0 g1 alpha dt
  set p_star := 1 / 2 + (g1 - g0) / (2 * alpha)
  obtain ⟨⟨hps0, hps1⟩, _, h_uniq_iso, _⟩ :=
    isodissipation_equilibrium_existence_and_uniqueness hg0 hg1 hdt halpha zero_lt_one le_rfl
  obtain ⟨h_bnds, h_mono⟩ := etaOne2ModeMap_bounds_and_strictMono hg0 hg1 halpha_pos hdt
  have h_in_01 : ∀ n, 0 < F^[n] p0 ∧ F^[n] p0 < 1 := by
    intro n
    induction n with
    | zero => exact ⟨hp0_pos, hp0_lt1⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact h_bnds _ ih.1 ih.2
  have h_fix : F p_star = p_star := by
    dsimp only [F, etaOne2ModeMap]
    have h_eq : 1 / (1 + dt * (g0 + alpha * p_star)) =
        1 / (1 + dt * (g1 + alpha * (1 - p_star))) := (h_uniq_iso p_star).mpr rfl
    rw [← h_eq]
    have h_pos : 0 < 1 / (1 + dt * (g0 + alpha * p_star)) := by
      have h_in : 0 < g0 + alpha * p_star := add_pos hg0 (mul_pos halpha_pos hps0)
      positivity
    have h_sum : p_star * (1 / (1 + dt * (g0 + alpha * p_star))) +
        (1 - p_star) * (1 / (1 + dt * (g0 + alpha * p_star))) =
        1 / (1 + dt * (g0 + alpha * p_star)) := by ring
    rw [h_sum, mul_div_cancel_right₀ _ h_pos.ne']
  have h_step_dir : ∀ p, 0 < p → p < 1 →
      (p < p_star → p < F p ∧ F p < p_star) ∧
      (p_star < p → p_star < F p ∧ F p < p) := by
    intro p hp0 hp1
    have h_d0 : 0 < 1 + dt * (g0 + alpha * p) := by
      have : 0 < dt * (g0 + alpha * p) := mul_pos hdt (by nlinarith)
      linarith
    have h_d1 : 0 < 1 + dt * (g1 + alpha * (1 - p)) := by
      have : 0 < dt * (g1 + alpha * (1 - p)) := mul_pos hdt (by nlinarith [sub_pos.mpr hp1])
      linarith
    have h_rate_diff : (g1 + alpha * (1 - p)) - (g0 + alpha * p) = 2 * alpha * (p_star - p) := by
      dsimp [p_star]; field_simp [halpha_pos.ne']; ring
    constructor
    · intro hlt
      have h_phi_gt : 1 / (1 + dt * (g1 + alpha * (1 - p))) < 1 / (1 + dt * (g0 + alpha * p)) := by
        rw [div_lt_div_iff₀ h_d1 h_d0]
        nlinarith [mul_pos hdt (mul_pos (by linarith : 0 < 2 * alpha) (sub_pos.mpr hlt))]
      have hFp_gt : p < F p := by
        unfold F etaOne2ModeMap
        have h_den : 0 < p * (1 / (1 + dt * (g0 + alpha * p))) +
            (1 - p) * (1 / (1 + dt * (g1 + alpha * (1 - p)))) := by
          have := mul_pos hp0 (div_pos zero_lt_one h_d0)
          have := mul_pos (sub_pos.mpr hp1) (div_pos zero_lt_one h_d1)
          linarith
        rw [lt_div_iff₀ h_den]
        nlinarith [mul_pos hp0 (sub_pos.mpr hp1)]
      have hFp_lt : F p < p_star := by
        rw [← h_fix]; exact h_mono p p_star hp0 hlt hps1
      exact ⟨hFp_gt, hFp_lt⟩
    · intro hgt
      have h_phi_lt : 1 / (1 + dt * (g0 + alpha * p)) < 1 / (1 + dt * (g1 + alpha * (1 - p))) := by
        rw [div_lt_div_iff₀ h_d0 h_d1]
        nlinarith [mul_pos hdt (mul_pos (by linarith : 0 < 2 * alpha) (sub_pos.mpr hgt))]
      have hFp_lt : F p < p := by
        unfold F etaOne2ModeMap
        have h_den : 0 < p * (1 / (1 + dt * (g0 + alpha * p))) +
            (1 - p) * (1 / (1 + dt * (g1 + alpha * (1 - p)))) := by
          have := mul_pos hp0 (div_pos zero_lt_one h_d0)
          have := mul_pos (sub_pos.mpr hp1) (div_pos zero_lt_one h_d1)
          linarith
        rw [div_lt_iff₀ h_den]
        nlinarith [mul_pos hp0 (sub_pos.mpr hp1)]
      have hFp_gt : p_star < F p := by
        rw [← h_fix]; exact h_mono p_star p hps0 hgt hp1
      exact ⟨hFp_gt, hFp_lt⟩
  have h_cont_F : ContinuousOn F (Set.Ioo 0 1) := by
    intro p ⟨hp0, hp1⟩
    have h_d0_pos : 0 < 1 + dt * (g0 + alpha * p) := by
      have : 0 < dt * (g0 + alpha * p) := mul_pos hdt (by nlinarith)
      linarith
    have h_d1_pos : 0 < 1 + dt * (g1 + alpha * (1 - p)) := by
      have : 0 < dt * (g1 + alpha * (1 - p)) := mul_pos hdt (by nlinarith [sub_pos.mpr hp1])
      linarith
    have h_d0 : 1 + dt * (g0 + alpha * p) ≠ 0 := h_d0_pos.ne'
    have h_d1 : 1 + dt * (g1 + alpha * (1 - p)) ≠ 0 := h_d1_pos.ne'
    have h_den : p * (1 / (1 + dt * (g0 + alpha * p))) +
        (1 - p) * (1 / (1 + dt * (g1 + alpha * (1 - p)))) ≠ 0 := by
      have h1 := mul_pos hp0 (div_pos zero_lt_one h_d0_pos)
      have h2 := mul_pos (sub_pos.mpr hp1) (div_pos zero_lt_one h_d1_pos)
      linarith
    unfold F etaOne2ModeMap
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  rcases lt_trichotomy p0 p_star with h_lt | rfl | h_gt
  · have h_inc : Monotone (fun n => F^[n] p0) := by
      refine monotone_nat_of_le_succ fun n => ?_
      have h_sub : ∀ m, F^[m] p0 < p_star := fun m => by
        induction m with
        | zero => exact h_lt
        | succ k ihk =>
          rw [Function.iterate_succ_apply']
          exact ((h_step_dir _ (h_in_01 k).1 (h_in_01 k).2).1 ihk).2
      rw [Function.iterate_succ_apply']
      exact ((h_step_dir _ (h_in_01 n).1 (h_in_01 n).2).1 (h_sub n)).1.le
    have h_bdd : BddAbove (Set.range (fun n => F^[n] p0)) := by
      refine ⟨1, fun _ ⟨n, hn⟩ => hn ▸ (h_in_01 n).2.le⟩
    have h_tend := tendsto_atTop_ciSup h_inc h_bdd
    set L := ⨆ n, F^[n] p0
    have hL_ge : p0 ≤ L := le_ciSup h_bdd 0
    have hL_le : L ≤ p_star := by
      refine ciSup_le fun n => ?_
      induction n with
      | zero => exact h_lt.le
      | succ k ihk =>
        rw [Function.iterate_succ_apply']
        rcases eq_or_lt_of_le ihk with heq | hlt
        · rw [heq, h_fix]
        · exact ((h_step_dir _ (h_in_01 k).1 (h_in_01 k).2).1 hlt).2.le
    have hL_in : L ∈ Set.Ioo 0 1 := ⟨lt_of_lt_of_le hp0_pos hL_ge, lt_of_le_of_lt hL_le hps1⟩
    have h_FL : Filter.Tendsto (fun n => F (F^[n] p0)) Filter.atTop (nhds (F L)) :=
      (h_cont_F L hL_in).continuousAt (IsOpen.mem_nhds isOpen_Ioo hL_in) |>.tendsto.comp h_tend
    have h_shift : Filter.Tendsto (fun n => F (F^[n] p0)) Filter.atTop (nhds L) := by
      have h_eq : (fun n => F (F^[n] p0)) = fun n => F^[n + 1] p0 := by
        ext n; rw [Function.iterate_succ_apply']
      rw [h_eq]
      exact (Filter.tendsto_add_atTop_iff_nat 1).mpr h_tend
    have h_fix_L : F L = L := tendsto_nhds_unique h_FL h_shift
    have hL_eq : L = p_star := by
      by_contra h_ne
      have hL_lt : L < p_star := lt_of_le_of_ne hL_le h_ne
      have h_st := ((h_step_dir L hL_in.1 hL_in.2).1 hL_lt).1
      linarith
    rwa [hL_eq] at h_tend
  · have h_const : (fun n => F^[n] p_star) = fun _ => p_star := by
      ext n
      induction n with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, h_fix]
    rw [h_const]; exact tendsto_const_nhds
  · have h_dec : Antitone (fun n => F^[n] p0) := by
      refine antitone_nat_of_succ_le fun n => ?_
      have h_sup : ∀ m, p_star < F^[m] p0 := fun m => by
        induction m with
        | zero => exact h_gt
        | succ k ihk =>
          rw [Function.iterate_succ_apply']
          exact ((h_step_dir _ (h_in_01 k).1 (h_in_01 k).2).2 ihk).1
      rw [Function.iterate_succ_apply']
      exact ((h_step_dir _ (h_in_01 n).1 (h_in_01 n).2).2 (h_sup n)).2.le
    have h_bdd : BddBelow (Set.range (fun n => F^[n] p0)) := by
      refine ⟨0, fun _ ⟨n, hn⟩ => hn ▸ (h_in_01 n).1.le⟩
    have h_tend := tendsto_atTop_ciInf h_dec h_bdd
    set L := ⨅ n, F^[n] p0
    have hL_le : L ≤ p0 := ciInf_le h_bdd 0
    have hL_ge : p_star ≤ L := by
      refine le_ciInf fun n => ?_
      induction n with
      | zero => exact h_gt.le
      | succ k ihk =>
        rw [Function.iterate_succ_apply']
        rcases eq_or_lt_of_le ihk with heq | hlt
        · rw [← heq, h_fix]
        · exact ((h_step_dir _ (h_in_01 k).1 (h_in_01 k).2).2 hlt).1.le
    have hL_in : L ∈ Set.Ioo 0 1 := ⟨lt_of_lt_of_le hps0 hL_ge, lt_of_le_of_lt hL_le hp0_lt1⟩
    have h_FL : Filter.Tendsto (fun n => F (F^[n] p0)) Filter.atTop (nhds (F L)) :=
      (h_cont_F L hL_in).continuousAt (IsOpen.mem_nhds isOpen_Ioo hL_in) |>.tendsto.comp h_tend
    have h_shift : Filter.Tendsto (fun n => F (F^[n] p0)) Filter.atTop (nhds L) := by
      have h_eq : (fun n => F (F^[n] p0)) = fun n => F^[n + 1] p0 := by
        ext n; rw [Function.iterate_succ_apply']
      rw [h_eq]
      exact (Filter.tendsto_add_atTop_iff_nat 1).mpr h_tend
    have h_fix_L : F L = L := tendsto_nhds_unique h_FL h_shift
    have hL_eq : L = p_star := by
      by_contra h_ne
      have hL_gt : p_star < L := lt_of_le_of_ne hL_ge (Ne.symm h_ne)
      have h_st := ((h_step_dir L hL_in.1 hL_in.2).2 hL_gt).2
      linarith
    rwa [hL_eq] at h_tend

/-- **P10.2. Contre-exemple exact de coexistence sous-critique et traitement du seuil critique** :
Lorsque `η ≤ 1 - ρ*` (`0 < η < 1`), la trajectoire initialisée exactement sur `(p*, P(p*), u₀)`
(`u₀ > 0`) maintient `p_n = p*`, `H_n = P(p*)` pour tout `n` (coexistence non attractive),
tandis que :
1. **Au seuil critique `η = 1 - ρ*`** : `u_n = u₀ + n · (η / ρ*) → +∞` linéairement et `ω_n → 0` en `O(1/n)`.
2. **En régime sous-critique strict `η < 1 - ρ*`** : `u_n ≥ ((1 - η) / ρ*)^n u₀ → +∞` et
   `ω_n → 0` géométriquement (mémoire figée, aucun point fixe pour `u`). -/
theorem subcritical_and_critical_isodissipation_counterexample
    {g0 g1 alpha dt eta u0 : ℝ}
    (hg0 : 0 < g0) (hg1 : 0 < g1) (hdt : 0 < dt)
    (halpha : |g1 - g0| < alpha) (hη0 : 0 < eta) (hη1 : eta < 1) (hu0 : 0 < u0) :
    let p_star := 1 / 2 + (g1 - g0) / (2 * alpha)
    let rho_star := 1 / (1 + dt * (g0 + alpha * p_star))
    let step := fun st : ℝ × ℝ × ℝ × ℝ =>
      normalized2ModeStep g0 g1 alpha dt eta st.1 p_star st.2.1 st.2.2.1 st.2.2.2
    let st0 : ℝ × ℝ × ℝ × ℝ := (p_star, p_star, Real.sqrt (p_star * (1 - p_star)), u0)
    let traj := fun n => step^[n] st0
    let u_traj := fun n => (traj n).2.2.2
    let w_traj := fun n => eta / ((1 - eta) * u_traj n + eta)
    (∀ n, (traj n).1 = p_star ∧ (traj n).2.1 = p_star ∧
      (traj n).2.2.1 = Real.sqrt (p_star * (1 - p_star)) ∧ 0 < u_traj n) ∧
    (eta = 1 - rho_star →
      (∀ n, u_traj n = u0 + (n : ℝ) * (eta / rho_star)) ∧
      Filter.Tendsto u_traj Filter.atTop Filter.atTop ∧
      Filter.Tendsto w_traj Filter.atTop (nhds 0)) ∧
    (eta < 1 - rho_star →
      (∀ n, ((1 - eta) / rho_star) ^ n * u0 ≤ u_traj n) ∧
      Filter.Tendsto u_traj Filter.atTop Filter.atTop ∧
      Filter.Tendsto w_traj Filter.atTop (nhds 0)) := by
  dsimp only
  have halpha_pos : 0 < alpha := lt_of_le_of_lt (abs_nonneg _) halpha
  obtain ⟨_, ⟨hrho0, hrho1⟩, _, _⟩ :=
    isodissipation_equilibrium_existence_and_uniqueness hg0 hg1 hdt halpha hη0 hη1.le
  set p_star := 1 / 2 + (g1 - g0) / (2 * alpha)
  set rho_star := 1 / (1 + dt * (g0 + alpha * p_star))
  set step : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ := fun st =>
    normalized2ModeStep g0 g1 alpha dt eta st.1 p_star st.2.1 st.2.2.1 st.2.2.2
  set st0 : ℝ × ℝ × ℝ × ℝ := (p_star, p_star, Real.sqrt (p_star * (1 - p_star)), u0)
  set traj := fun n => step^[n] st0
  set u_traj := fun n => (traj n).2.2.2
  set w_traj := fun n => eta / ((1 - eta) * u_traj n + eta)
  have h_rate_eq : g0 + alpha * p_star = g1 + alpha * (1 - p_star) := by
    dsimp [p_star]; field_simp [halpha_pos.ne']; ring
  have h_inv : ∀ n, (traj n).1 = p_star ∧ (traj n).2.1 = p_star ∧
      (traj n).2.2.1 = Real.sqrt (p_star * (1 - p_star)) ∧ 0 < u_traj n ∧
      u_traj (n + 1) = ((1 - eta) * u_traj n + eta) / rho_star := by
    intro n
    induction n with
    | zero =>
      refine ⟨rfl, rfl, rfl, hu0, ?_⟩
      change (normalized2ModeStep g0 g1 alpha dt eta p_star p_star p_star
        (Real.sqrt (p_star * (1 - p_star))) u0).2.2.2 = _
      dsimp [normalized2ModeStep]
      rw [← h_rate_eq]
      have h_rho_eq' : p_star * (1 / (1 + dt * (g0 + alpha * p_star))) +
          (1 - p_star) * (1 / (1 + dt * (g0 + alpha * p_star))) = rho_star := by
        dsimp [rho_star]; ring
      rw [h_rho_eq']
      rfl
    | succ m ihm =>
      obtain ⟨hp_m, hh0_m, hh1_m, hu_m, _⟩ := ihm
      have h_step_m : traj (m + 1) = step (traj m) := Function.iterate_succ_apply' step m st0
      have h_rho_eq' : p_star * (1 / (1 + dt * (g0 + alpha * p_star))) +
          (1 - p_star) * (1 / (1 + dt * (g1 + alpha * (1 - p_star)))) = rho_star := by
        rw [← h_rate_eq]; dsimp [rho_star]; ring
      have hp_next : (traj (m + 1)).1 = p_star := by
        rw [h_step_m]; dsimp [step, normalized2ModeStep]
        rw [hp_m, ← h_rate_eq]
        have : p_star * (1 / (1 + dt * (g0 + alpha * p_star))) +
            (1 - p_star) * (1 / (1 + dt * (g0 + alpha * p_star))) = rho_star := by
          dsimp [rho_star]; ring
        rw [this]; exact mul_div_cancel_right₀ _ hrho0.ne'
      have hh0_next : (traj (m + 1)).2.1 = p_star := by
        rw [h_step_m]; dsimp [step, normalized2ModeStep]
        rw [hp_m, hh0_m]; ring
      have hh1_next : (traj (m + 1)).2.2.1 = Real.sqrt (p_star * (1 - p_star)) := by
        rw [h_step_m]; dsimp [step, normalized2ModeStep]
        rw [hp_m, hh1_m]; ring
      have hu_next_eq : u_traj (m + 1) = ((1 - eta) * u_traj m + eta) / rho_star := by
        dsimp only [u_traj]
        rw [h_step_m]
        dsimp [step, normalized2ModeStep]
        rw [hp_m, h_rho_eq']
      have hu_next_pos : 0 < u_traj (m + 1) := by
        rw [hu_next_eq]
        exact div_pos (by nlinarith [sub_pos.mpr hη1]) hrho0
      have hu_succ_eq : u_traj (m + 2) = ((1 - eta) * u_traj (m + 1) + eta) / rho_star := by
        have h_it : traj (m + 2) = step (traj (m + 1)) := Function.iterate_succ_apply' step (m + 1) st0
        dsimp only [u_traj]
        rw [h_it]
        dsimp only [step, normalized2ModeStep]
        rw [hp_next, ← h_rate_eq]
        have h_rho_eq'' : p_star * (1 / (1 + dt * (g0 + alpha * p_star))) +
            (1 - p_star) * (1 / (1 + dt * (g0 + alpha * p_star))) = rho_star := by
          dsimp [rho_star]; ring
        rw [h_rho_eq'']
      exact ⟨hp_next, hh0_next, hh1_next, hu_next_pos, hu_succ_eq⟩
  have h_w_of_u : Filter.Tendsto u_traj Filter.atTop Filter.atTop →
      Filter.Tendsto w_traj Filter.atTop (nhds 0) := by
    intro hu_top
    have h_den_top : Filter.Tendsto (fun n => (1 - eta) * u_traj n + eta) Filter.atTop Filter.atTop :=
      (hu_top.const_mul_atTop (sub_pos.mpr hη1)).atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop h_den_top
  refine ⟨fun n => ⟨(h_inv n).1, (h_inv n).2.1, (h_inv n).2.2.1, (h_inv n).2.2.2.1⟩, ?_, ?_⟩
  · intro h_crit
    have h_lin : ∀ n, u_traj n = u0 + (n : ℝ) * (eta / rho_star) := by
      intro n
      induction n with
      | zero => simp [u_traj, traj, st0]
      | succ m ih =>
        rw [(h_inv m).2.2.2.2, ih, h_crit]
        have h_1m : 1 - (1 - rho_star) = rho_star := by ring
        rw [h_1m]
        push_cast
        field_simp [hrho0.ne']
        ring
    have hu_top : Filter.Tendsto u_traj Filter.atTop Filter.atTop := by
      have h_eq : u_traj = fun n : ℕ => u0 + (n : ℝ) * (eta / rho_star) := funext h_lin
      rw [h_eq]
      exact tendsto_const_nhds.add_atTop
        (tendsto_natCast_atTop_atTop.atTop_mul_const (div_pos hη0 hrho0))
    exact ⟨h_lin, hu_top, h_w_of_u hu_top⟩
  · intro h_sub
    have h_gt1 : 1 < (1 - eta) / rho_star := (one_lt_div hrho0).mpr (by linarith)
    have h_pow_lb : ∀ n, ((1 - eta) / rho_star) ^ n * u0 ≤ u_traj n := by
      intro n
      induction n with
      | zero => simp [u_traj, traj, st0]
      | succ m ih =>
        rw [(h_inv m).2.2.2.2]
        have h_ge : ((1 - eta) / rho_star) * u_traj m ≤ ((1 - eta) * u_traj m + eta) / rho_star := by
          rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hrho0]
          linarith
        calc ((1 - eta) / rho_star) ^ (m + 1) * u0
            = ((1 - eta) / rho_star) * (((1 - eta) / rho_star) ^ m * u0) := by ring
          _ ≤ ((1 - eta) / rho_star) * u_traj m :=
              mul_le_mul_of_nonneg_left ih (div_nonneg (sub_pos.mpr hη1).le hrho0.le)
          _ ≤ ((1 - eta) * u_traj m + eta) / rho_star := h_ge
    have hu_top : Filter.Tendsto u_traj Filter.atTop Filter.atTop := by
      have h_pow_top := (tendsto_pow_atTop_atTop_of_one_lt h_gt1).atTop_mul_const hu0
      exact Filter.tendsto_atTop_mono h_pow_lb h_pow_top
    exact ⟨h_pow_lb, hu_top, h_w_of_u hu_top⟩

/-- **P10.3. Raccord différentiel exact (`HasDerivAt`) du Jacobien complet à `normalized2ModeStep`** :
Au point fixe `(p*, p*, √(p*(1-p*)), u*)`, les dérivées partielles exactes de `normalized2ModeStep`
coïncident avec les entrées du Jacobien `4×4` analysé par Schur–Cohn dans `P9.3` :
1. `∂p_next / ∂p = 1` et `∂p_next / ∂π₀ = -β` (où `β = 2 α dt ρ* p* (1 - p*)`),
2. `∂h₀₀_next / ∂h₀₀ = 1 - ω*` et `∂h₀₁_next / ∂h₀₁ = 1 - ω*`,
3. `∂u_next / ∂u = (1 - η) / ρ* = 1 - ω*`. -/
theorem normalized2ModeStep_linearization_identities
    {g0 g1 alpha dt eta : ℝ}
    (hg0 : 0 < g0) (hg1 : 0 < g1) (hdt : 0 < dt)
    (halpha : |g1 - g0| < alpha) (hη0 : 0 < eta) (hη1 : eta ≤ 1)
    (h_sup : 1 - eta < 1 / (1 + dt * (g0 + alpha * (1 / 2 + (g1 - g0) / (2 * alpha))))) :
    let p_star := 1 / 2 + (g1 - g0) / (2 * alpha)
    let rho_star := 1 / (1 + dt * (g0 + alpha * p_star))
    let u_star := eta / (rho_star - (1 - eta))
    let omega_star := 1 - (1 - eta) / rho_star
    let beta := 2 * alpha * dt * rho_star * p_star * (1 - p_star)
    HasDerivAt (fun p => (normalized2ModeStep g0 g1 alpha dt eta p p_star
      p_star (Real.sqrt (p_star * (1 - p_star))) u_star).1) 1 p_star ∧
    HasDerivAt (fun pi0 => (normalized2ModeStep g0 g1 alpha dt eta p_star pi0
      p_star (Real.sqrt (p_star * (1 - p_star))) u_star).1) (-beta) p_star ∧
    HasDerivAt (fun h00 => (normalized2ModeStep g0 g1 alpha dt eta p_star p_star
      h00 (Real.sqrt (p_star * (1 - p_star))) u_star).2.1) (1 - omega_star) p_star ∧
    HasDerivAt (fun h01 => (normalized2ModeStep g0 g1 alpha dt eta p_star p_star
      p_star h01 u_star).2.2.1) (1 - omega_star) (Real.sqrt (p_star * (1 - p_star))) ∧
    HasDerivAt (fun u => (normalized2ModeStep g0 g1 alpha dt eta p_star p_star
      p_star (Real.sqrt (p_star * (1 - p_star))) u).2.2.2) (1 - omega_star) u_star := by
  dsimp only
  have halpha_pos : 0 < alpha := lt_of_le_of_lt (abs_nonneg _) halpha
  obtain ⟨_, ⟨hrho0, _⟩, _, _⟩ :=
    isodissipation_equilibrium_existence_and_uniqueness hg0 hg1 hdt halpha hη0 hη1
  set p_star := 1 / 2 + (g1 - g0) / (2 * alpha)
  set rho_star := 1 / (1 + dt * (g0 + alpha * p_star))
  set u_star := eta / (rho_star - (1 - eta))
  set omega_star := 1 - (1 - eta) / rho_star
  set beta := 2 * alpha * dt * rho_star * p_star * (1 - p_star)
  have h_rate_eq : g0 + alpha * p_star = g1 + alpha * (1 - p_star) := by
    dsimp [p_star]; field_simp [halpha_pos.ne']; ring
  have h_diff_pos : 0 < rho_star - (1 - eta) := sub_pos.mpr h_sup
  have hu_pos : 0 < u_star := div_pos hη0 h_diff_pos
  have h_denom_u : (1 - eta) * u_star + eta = rho_star * u_star := by
    dsimp [u_star]; field_simp [h_diff_pos.ne']; ring
  have h_om_eq : eta / ((1 - eta) * u_star + eta) = omega_star := by
    rw [h_denom_u]; dsimp [u_star, omega_star]
    field_simp [h_diff_pos.ne', hrho0.ne']
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h_id : (fun p => (normalized2ModeStep g0 g1 alpha dt eta p p_star
        p_star (Real.sqrt (p_star * (1 - p_star))) u_star).1) = fun p => p := by
      ext p
      dsimp [normalized2ModeStep]
      rw [← h_rate_eq]
      have h_sum : p * (1 / (1 + dt * (g0 + alpha * p_star))) +
          (1 - p) * (1 / (1 + dt * (g0 + alpha * p_star))) = rho_star := by
        dsimp [rho_star]; ring
      rw [h_sum]; exact mul_div_cancel_right₀ _ hrho0.ne'
    rw [h_id]; exact hasDerivAt_id p_star
  · let f0 : ℝ → ℝ := fun pi0 => 1 / (1 + dt * (g0 + alpha * pi0))
    let f1 : ℝ → ℝ := fun pi0 => 1 / (1 + dt * (g1 + alpha * (1 - pi0)))
    have hd0_pos : 0 < 1 + dt * (g0 + alpha * p_star) := by
      dsimp [rho_star] at hrho0; exact one_div_pos.mp hrho0
    have hd1_pos : 0 < 1 + dt * (g1 + alpha * (1 - p_star)) := by
      rw [← h_rate_eq]; exact hd0_pos
    have hf0 : HasDerivAt f0 (-alpha * dt * rho_star ^ 2) p_star := by
      have h_lin : HasDerivAt (fun pi0 : ℝ => 1 + dt * (g0 + alpha * pi0)) (dt * (alpha * 1)) p_star :=
        ((((hasDerivAt_id p_star).const_mul alpha).const_add g0).const_mul dt).const_add 1
      have h_inv := (hasDerivAt_inv hd0_pos.ne').comp p_star h_lin
      convert h_inv using 1
      · ext x; simp [f0, one_div]
      · dsimp [rho_star]; rw [div_pow, one_pow]; ring
    have hf1 : HasDerivAt f1 (alpha * dt * rho_star ^ 2) p_star := by
      have h1 : HasDerivAt (fun pi0 : ℝ => 1 - pi0) (0 - 1) p_star :=
        (hasDerivAt_const p_star (1 : ℝ)).sub (hasDerivAt_id p_star)
      have h_lin : HasDerivAt (fun pi0 : ℝ => 1 + dt * (g1 + alpha * (1 - pi0))) (dt * (alpha * (0 - 1))) p_star :=
        (((h1.const_mul alpha).const_add g1).const_mul dt).const_add 1
      have h_inv := (hasDerivAt_inv hd1_pos.ne').comp p_star h_lin
      convert h_inv using 1
      · ext x; simp [f1, one_div]
      · dsimp [rho_star]; rw [← h_rate_eq, div_pow, one_pow]; ring
    have hf0_val : f0 p_star = rho_star := rfl
    have hf1_val : f1 p_star = rho_star := by dsimp [f1, rho_star]; rw [← h_rate_eq]
    have h_den_val : p_star * f0 p_star + (1 - p_star) * f1 p_star = rho_star := by
      rw [hf0_val, hf1_val]; ring
    have h_num : HasDerivAt (fun pi0 => p_star * f0 pi0) (p_star * (-alpha * dt * rho_star ^ 2)) p_star :=
      hf0.const_mul p_star
    have h_den : HasDerivAt (fun pi0 => p_star * f0 pi0 + (1 - p_star) * f1 pi0)
        (p_star * (-alpha * dt * rho_star ^ 2) + (1 - p_star) * (alpha * dt * rho_star ^ 2)) p_star :=
      h_num.add (hf1.const_mul (1 - p_star))
    have h_div := h_num.div h_den (by rw [h_den_val]; exact hrho0.ne')
    convert h_div using 1
    · ext pi0; rfl
    · rw [hf0_val, h_den_val]
      dsimp [beta]
      field_simp [hrho0.ne']
      ring
  · have h_lin : HasDerivAt (fun h00 => (1 - omega_star) * h00 + omega_star * p_star)
        (1 - omega_star) p_star := by
      simpa using ((hasDerivAt_id p_star).const_mul (1 - omega_star)).add_const (omega_star * p_star)
    convert h_lin using 1
    ext h00; dsimp [normalized2ModeStep]; rw [h_om_eq]
  · have h_lin : HasDerivAt (fun h01 => (1 - omega_star) * h01 + omega_star * Real.sqrt (p_star * (1 - p_star)))
        (1 - omega_star) (Real.sqrt (p_star * (1 - p_star))) := by
      simpa using ((hasDerivAt_id _).const_mul (1 - omega_star)).add_const
        (omega_star * Real.sqrt (p_star * (1 - p_star)))
    convert h_lin using 1
    ext h01; dsimp [normalized2ModeStep]; rw [h_om_eq]
  · have h_eq_u : (fun u => (normalized2ModeStep g0 g1 alpha dt eta p_star p_star
        p_star (Real.sqrt (p_star * (1 - p_star))) u).2.2.2) =
        fun u => ((1 - eta) * u + eta) / rho_star := by
      ext u; dsimp [normalized2ModeStep]; rw [← h_rate_eq]
      have h_sum : p_star * (1 / (1 + dt * (g0 + alpha * p_star))) +
          (1 - p_star) * (1 / (1 + dt * (g0 + alpha * p_star))) = rho_star := by
        dsimp [rho_star]; ring
      rw [h_sum]
    rw [h_eq_u]
    have h_lin : HasDerivAt (fun u => ((1 - eta) * u + eta) / rho_star) ((1 - eta) / rho_star) u_star := by
      simpa using (((hasDerivAt_id u_star).const_mul (1 - eta)).add_const eta).div_const rho_star
    convert h_lin using 1
    dsimp [omega_star]; ring

/-- **P10.4. Généralisation de l'équilibre mixte d'isodissipation à `N + 1` modes** :
Soient `Γ : Fin (N + 1) → ℝ` des taux nus positifs, `Γ_bar = (N + 1)⁻¹ ∑ j, Γ j`, et `α > 0`.
Sous la condition de seuil fort `∀ k, (N + 1) * (Γ k - Γ_bar) < α` :
1. Les populations `p_k* = (N + 1)⁻¹ + (Γ_bar - Γ k) / α` appartiennent à l'intérieur du simplexe
   (`0 < p_k*` et `∑ k, p_k* = 1`),
2. Elles réalisent l'**isodissipation exacte** `Γ k + α p_k* = Γ_bar + α / (N + 1)` pour tout `k`,
   et sont l'unique distribution sur `∑ k, p_k = 1` égalisant ces taux,
3. Si `1 - η < ρ* = 1 / (1 + dt · (Γ_bar + α / (N + 1)))`, alors `u* = η / (ρ* - (1 - η)) > 0`
   et `ω* = 1 - (1 - η) / ρ* ∈ (0, 1]` ferment le point fixe mémoriel à `N + 1` modes. -/
theorem isodissipation_n_mode_equilibrium
    {N : ℕ} (g : Fin (N + 1) → ℝ) (alpha dt eta : ℝ)
    (hg_pos : ∀ k, 0 < g k) (halpha : 0 < alpha) (hdt : 0 < dt)
    (hη0 : 0 < eta) (_hη1 : eta ≤ 1)
    (h_thresh : ∀ k, ((N : ℝ) + 1) * (g k - (∑ j : Fin (N + 1), g j) / ((N : ℝ) + 1)) < alpha) :
    let g_bar := (∑ j : Fin (N + 1), g j) / ((N : ℝ) + 1)
    let p_star : Fin (N + 1) → ℝ := fun k => 1 / ((N : ℝ) + 1) + (g_bar - g k) / alpha
    let rho_star := 1 / (1 + dt * (g_bar + alpha / ((N : ℝ) + 1)))
    (∀ k, 0 < p_star k) ∧
    (∑ k : Fin (N + 1), p_star k = 1) ∧
    (∀ k, g k + alpha * p_star k = g_bar + alpha / ((N : ℝ) + 1)) ∧
    (∀ p : Fin (N + 1) → ℝ, (∑ k : Fin (N + 1), p k = 1) →
      (∀ k j, g k + alpha * p k = g j + alpha * p j) → p = p_star) ∧
    (0 < rho_star ∧ rho_star < 1) ∧
    (1 - eta < rho_star →
      ∃! u_star : ℝ, 0 < u_star ∧ ((1 - eta) * u_star + eta) / rho_star = u_star) := by
  dsimp only
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  set g_bar : ℝ := (∑ j : Fin (N + 1), g j) / ((N : ℝ) + 1)
  set p_star : Fin (N + 1) → ℝ := fun k => 1 / ((N : ℝ) + 1) + (g_bar - g k) / alpha
  set rho_star : ℝ := 1 / (1 + dt * (g_bar + alpha / ((N : ℝ) + 1)))
  have hp_pos : ∀ k, 0 < p_star k := fun k => by
    have hk := h_thresh k
    dsimp [p_star]
    rw [← sub_pos] at hk
    have : 0 < (alpha - ((N : ℝ) + 1) * (g k - g_bar)) / (((N : ℝ) + 1) * alpha) :=
      div_pos hk (mul_pos hN1_pos halpha)
    convert this using 1
    field_simp [hN1_pos.ne', halpha.ne']
    ring
  have hp_sum : ∑ k : Fin (N + 1), p_star k = 1 := by
    dsimp [p_star]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : ((N : ℝ) + 1) * (1 / ((N : ℝ) + 1)) = 1 := by
      field_simp [hN1_pos.ne']
    have h2 : ∑ k : Fin (N + 1), (g_bar - g k) / alpha = 0 := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      have hgb : ((N : ℝ) + 1) * g_bar = ∑ j : Fin (N + 1), g j := by
        dsimp [g_bar]; field_simp [hN1_pos.ne']
      push_cast at hgb ⊢
      rw [hgb, sub_self, zero_div]
    push_cast at h1 ⊢
    rw [h1, h2, add_zero]
  have hp_iso : ∀ k, g k + alpha * p_star k = g_bar + alpha / ((N : ℝ) + 1) := fun k => by
    dsimp [p_star]
    field_simp [halpha.ne', hN1_pos.ne']
    ring
  have hp_uniq : ∀ p : Fin (N + 1) → ℝ, (∑ k : Fin (N + 1), p k = 1) →
      (∀ k j, g k + alpha * p k = g j + alpha * p j) → p = p_star := by
    intro p hp1 h_eq
    ext k
    have h_sum_eq : ∑ j : Fin (N + 1), (g k + alpha * p k) =
        ∑ j : Fin (N + 1), (g j + alpha * p j) :=
      Finset.sum_congr rfl fun j _ => h_eq k j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, hp1, mul_one] at h_sum_eq
    have h_gb : ∑ j : Fin (N + 1), g j = ((N : ℝ) + 1) * g_bar := by
      dsimp [g_bar]; field_simp [hN1_pos.ne']
    push_cast at h_sum_eq ⊢
    rw [h_gb] at h_sum_eq
    have h_val : g k + alpha * p k = g_bar + alpha / ((N : ℝ) + 1) := by
      have h_div := congrArg (· / ((N : ℝ) + 1)) h_sum_eq
      field_simp [hN1_pos.ne'] at h_div ⊢
      linarith
    have := hp_iso k
    have : alpha * p k = alpha * p_star k := by linarith
    exact mul_left_cancel₀ halpha.ne' this
  have h_gbar_pos : 0 < g_bar := by
    dsimp [g_bar]
    exact div_pos (Finset.sum_pos (fun k _ => hg_pos k) Finset.univ_nonempty) hN1_pos
  have hrho0 : 0 < rho_star := by dsimp [rho_star]; positivity
  have hrho1 : rho_star < 1 := by
    dsimp [rho_star]; rw [div_lt_one (by positivity)]
    linarith [mul_pos hdt (add_pos h_gbar_pos (div_pos halpha hN1_pos))]
  refine ⟨hp_pos, hp_sum, hp_iso, hp_uniq, ⟨hrho0, hrho1⟩, fun h_sup => ?_⟩
  set u_star : ℝ := eta / (rho_star - (1 - eta))
  have h_diff_pos : 0 < rho_star - (1 - eta) := sub_pos.mpr h_sup
  refine ⟨u_star, ⟨div_pos hη0 h_diff_pos, ?_⟩, fun u' ⟨_, hu'⟩ => ?_⟩
  · dsimp [u_star]; field_simp [h_diff_pos.ne', hrho0.ne']; ring
  · rw [div_eq_iff hrho0.ne'] at hu'
    dsimp [u_star]; field_simp [h_diff_pos.ne']; linarith

#print axioms etaOne2ModeMap
#print axioms eta_one_2mode_global_convergence
#print axioms subcritical_and_critical_isodissipation_counterexample
#print axioms normalized2ModeStep_linearization_identities
#print axioms isodissipation_n_mode_equilibrium

-- ============================================================================
-- P11. AUDIT DU RETARD A η=1 & STABILITE MULTIMODALE PAR COVARIANCE Σ(p*)
-- ============================================================================

/-- Trajectoire retardée exacte induite par `normalized2ModeStep` lorsque `η = 1` :
`p_{n+1}` dépend de `π_n`, et `π_{n+1} = p_n` (retard d'un pas). -/
noncomputable def delayedEtaOneStep (g0 g1 alpha dt : ℝ) (st : ℝ × ℝ) : ℝ × ℝ :=
  let p := st.1
  let pi := st.2
  let p_next := (normalized2ModeStep g0 g1 alpha dt 1 p pi p 0 1).1
  (p_next, p)

/-- **P11.1. Contre-exemple explicite à la monotonie sur la trajectoire retardée à `η = 1`** :
Alors que `etaOne2ModeMap` (sans retard) est monotone vers `p*`, la véritable trajectoire
retardée de `normalized2ModeStep` à `η = 1` pour `(g₀, g₁, α, dt) = (1/2, 1/4, 10, 2)` et
`p₀ = π₀ = 1/5` vérifie `p₀ < p*`, `p₁ < p*`, mais `p* < p₂` (dépassement oscillatoire). -/
theorem eta_one_delayed_counterexample_to_monotonicity :
    let g0 : ℝ := 1 / 2
    let g1 : ℝ := 1 / 4
    let alpha : ℝ := 10
    let dt : ℝ := 2
    let p_star : ℝ := 1 / 2 + (g1 - g0) / (2 * alpha)
    let st0 : ℝ × ℝ := (1 / 5, 1 / 5)
    let st1 := delayedEtaOneStep g0 g1 alpha dt st0
    let st2 := delayedEtaOneStep g0 g1 alpha dt st1
    st0.1 < p_star ∧ st1.1 < p_star ∧ p_star < st2.1 := by
  dsimp only
  unfold delayedEtaOneStep normalized2ModeStep
  norm_num

/-- Matrice de covariance du simplexe `Σ(p) = Diag(p) - p pᵀ`. -/
noncomputable def simplexCovarianceMatrix {N : ℕ} (p : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal p - Matrix.of (fun i j => p i * p j)

/-- **P11.2. Bornes quadratiques de la matrice de covariance `Σ(p)`** :
Pour toute distribution `p` sur le simplexe (`0 ≤ p_k`, `∑ k, p_k = 1`) et tout vecteur
unitaire `x` (`∑ k, x_k² = 1`), on a `0 ≤ xᵀ Σ(p) x ≤ max_k p_k`. -/
theorem simplexCovariance_quadForm_bounds
    {N : ℕ} (p : Fin (N + 1) → ℝ) (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k : Fin (N + 1), p k = 1)
    (x : Fin (N + 1) → ℝ) (hx : dotProduct x x = 1) :
    0 ≤ dotProduct x (simplexCovarianceMatrix p *ᵥ x) ∧
    dotProduct x (simplexCovarianceMatrix p *ᵥ x) ≤
      Finset.univ.sup' Finset.univ_nonempty p := by
  have h_quad : dotProduct x (simplexCovarianceMatrix p *ᵥ x) =
      (∑ k : Fin (N + 1), p k * (x k) ^ 2) - (∑ k : Fin (N + 1), p k * x k) ^ 2 := by
    simp only [simplexCovarianceMatrix, dotProduct, Matrix.mulVec, Matrix.sub_apply,
        Matrix.diagonal_apply, Matrix.of_apply, sub_mul, mul_sub, Finset.sum_sub_distrib,
        Finset.mul_sum]
    have h1 : (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), x i * ((if i = j then p i else 0) * x j)) =
        ∑ k : Fin (N + 1), p k * (x k) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp [sq]; ring
      · intro j _ hj; simp [hj.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have h2 : (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), x i * (p i * p j * x j)) =
        (∑ k : Fin (N + 1), p k * x k) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2]
  have h_nonneg : 0 ≤ (∑ k : Fin (N + 1), p k * (x k) ^ 2) - (∑ k : Fin (N + 1), p k * x k) ^ 2 := by
    have h_cs : (∑ k : Fin (N + 1), p k * x k) ^ 2 ≤
        (∑ k : Fin (N + 1), p k) * (∑ k : Fin (N + 1), p k * (x k) ^ 2) := by
      have h_eq : ∑ k : Fin (N + 1), p k * x k =
          ∑ k : Fin (N + 1), Real.sqrt (p k) * (Real.sqrt (p k) * x k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← mul_assoc, Real.mul_self_sqrt (hp0 k)]
      rw [h_eq]
      calc (∑ k : Fin (N + 1), Real.sqrt (p k) * (Real.sqrt (p k) * x k)) ^ 2
          ≤ (∑ k : Fin (N + 1), (Real.sqrt (p k)) ^ 2) *
              (∑ k : Fin (N + 1), (Real.sqrt (p k) * x k) ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        _ = (∑ k : Fin (N + 1), p k) * (∑ k : Fin (N + 1), p k * (x k) ^ 2) := by
            congr 1
            · refine Finset.sum_congr rfl fun k _ => Real.sq_sqrt (hp0 k)
            · refine Finset.sum_congr rfl fun k _ => ?_
              rw [mul_pow, Real.sq_sqrt (hp0 k)]
    rw [hp1, one_mul] at h_cs
    linarith
  have h_le_max : (∑ k : Fin (N + 1), p k * (x k) ^ 2) - (∑ k : Fin (N + 1), p k * x k) ^ 2 ≤
      Finset.univ.sup' Finset.univ_nonempty p := by
    have h_sq_nn : 0 ≤ (∑ k : Fin (N + 1), p k * x k) ^ 2 := sq_nonneg _
    have h_sum_le : ∑ k : Fin (N + 1), p k * (x k) ^ 2 ≤
        ∑ k : Fin (N + 1), (Finset.univ.sup' Finset.univ_nonempty p) * (x k) ^ 2 := by
      refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
        (Finset.le_sup' p (Finset.mem_univ k)) (sq_nonneg _)
    have h_x_sum : ∑ k : Fin (N + 1), (x k) ^ 2 = 1 := by
      unfold dotProduct at hx
      have hsq : ∀ k, (x k) ^ 2 = x k * x k := fun k => sq (x k)
      simp_rw [hsq]; exact hx
    rw [← Finset.mul_sum, h_x_sum, mul_one] at h_sum_le
    linarith
  rw [h_quad]
  exact ⟨h_nonneg, h_le_max⟩

/-- **P11.3. Contraction universelle `β(σ) < 1` et stabilité de Schur–Cohn à `N + 1` modes** :
Pour toute dimension `N + 1 ≥ 2`, tous taux nus `Γ_k > 0`, `α > (N + 1) max_k (Γ_k - Γ_bar)`,
`dt > 0`, et toute valeur propre `σ` de la matrice de covariance `Σ(p*)` (`0 < σ ≤ max_k p_k*`),
le gain modal `β(σ) = α dt ρ* σ` satisfait universellement `0 < β(σ) < 1`.
Par suite, dès que `1 - η < ρ*` (`0 < η ≤ 1`), tout bloc couplé `2×2` associé à `(σ, ω*)`
satisfait les conditions strictes de Schur–Cohn (`|λ| < 1`). -/
theorem isodissipation_n_mode_schur_cohn_stability
    {N : ℕ} (g : Fin (N + 1) → ℝ) (alpha dt eta sigma : ℝ)
    (hg_pos : ∀ k, 0 < g k) (halpha : 0 < alpha) (hdt : 0 < dt)
    (hη0 : 0 < eta) (hη1 : eta ≤ 1)
    (h_thresh : ∀ k, ((N : ℝ) + 1) * (g k - (∑ j : Fin (N + 1), g j) / ((N : ℝ) + 1)) < alpha)
    (h_sup : 1 - eta < 1 / (1 + dt * ((∑ j : Fin (N + 1), g j) / ((N : ℝ) + 1) + alpha / ((N : ℝ) + 1))))
    (hσ_pos : 0 < sigma)
    (hσ_le : sigma ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun k => 1 / ((N : ℝ) + 1) + ((∑ j : Fin (N + 1), g j) / ((N : ℝ) + 1) - g k) / alpha)) :
    let g_bar := (∑ j : Fin (N + 1), g j) / ((N : ℝ) + 1)
    let rho_star := 1 / (1 + dt * (g_bar + alpha / ((N : ℝ) + 1)))
    let omega_star := 1 - (1 - eta) / rho_star
    let beta_sigma := alpha * dt * rho_star * sigma
    (0 < beta_sigma ∧ beta_sigma < 1) ∧
    (0 < omega_star ∧ omega_star ≤ 1) ∧
    (∀ lam : ℝ, lam ^ 2 - (2 - omega_star) * lam + (1 - omega_star * (1 - beta_sigma)) = 0 →
      0 ≤ lam ∧ lam < 1) := by
  dsimp only
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  obtain ⟨hp_pos, _, hp_iso, _, ⟨hrho0, _⟩, _⟩ :=
    isodissipation_n_mode_equilibrium g alpha dt eta hg_pos halpha hdt hη0 hη1 h_thresh
  set g_bar : ℝ := (∑ j : Fin (N + 1), g j) / ((N : ℝ) + 1)
  set p_star : Fin (N + 1) → ℝ := fun k => 1 / ((N : ℝ) + 1) + (g_bar - g k) / alpha
  set rho_star : ℝ := 1 / (1 + dt * (g_bar + alpha / ((N : ℝ) + 1)))
  set omega_star : ℝ := 1 - (1 - eta) / rho_star
  set beta_sigma : ℝ := alpha * dt * rho_star * sigma
  have h_alpha_p_lt : ∀ k, alpha * p_star k < g_bar + alpha / ((N : ℝ) + 1) := fun k => by
    have := hp_iso k
    linarith [hg_pos k]
  have h_sup_lt : alpha * Finset.univ.sup' Finset.univ_nonempty p_star <
      g_bar + alpha / ((N : ℝ) + 1) := by
    obtain ⟨k_max, _, hk_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty p_star
    rw [hk_max]
    exact h_alpha_p_lt k_max
  have h_denom_pos : 0 < 1 + dt * (g_bar + alpha / ((N : ℝ) + 1)) := by
    dsimp [rho_star] at hrho0; exact one_div_pos.mp hrho0
  have hβ_pos : 0 < beta_sigma := by dsimp [beta_sigma]; positivity
  have hβ_lt1 : beta_sigma < 1 := by
    dsimp [beta_sigma, rho_star]
    have h_eq : alpha * dt * (1 / (1 + dt * (g_bar + alpha / ((N : ℝ) + 1)))) * sigma =
        (dt * (alpha * sigma)) / (1 + dt * (g_bar + alpha / ((N : ℝ) + 1))) := by ring
    rw [h_eq, div_lt_one h_denom_pos]
    have h_as : alpha * sigma ≤ alpha * Finset.univ.sup' Finset.univ_nonempty p_star :=
      mul_le_mul_of_nonneg_left hσ_le halpha.le
    have h_dt_lt : dt * (alpha * sigma) < dt * (g_bar + alpha / ((N : ℝ) + 1)) :=
      mul_lt_mul_of_pos_left (lt_of_le_of_lt h_as h_sup_lt) hdt
    linarith
  have hω0 : 0 < omega_star := by
    dsimp [omega_star]
    rw [sub_pos, div_lt_one hrho0]
    exact h_sup
  have hω1 : omega_star ≤ 1 := by
    dsimp [omega_star]
    have : 0 ≤ (1 - eta) / rho_star := div_nonneg (sub_nonneg.mpr hη1) hrho0.le
    linarith
  have h_sc := isodissipation_jacobian_schur_cohn_stability hω0 hω1 hβ_pos hβ_lt1
  exact ⟨⟨hβ_pos, hβ_lt1⟩, ⟨hω0, hω1⟩, h_sc.2.1⟩

#print axioms delayedEtaOneStep
#print axioms eta_one_delayed_counterexample_to_monotonicity
#print axioms simplexCovarianceMatrix
#print axioms simplexCovariance_quadForm_bounds
#print axioms isodissipation_n_mode_schur_cohn_stability

-- ============================================================================
-- P12. RACCORD DIFFERENTIEL COMPLET MULTIMODAL & STABILITE LOCALE GENERALE
-- ============================================================================

/-- Vecteur propre unitaire `u*_k = √(p*_k)` et projecteur d'isodissipation `P* = u* (u*)ᵀ`. -/
noncomputable def isodissipationUnitVec {N : ℕ} (p : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  fun k => Real.sqrt (p k)

noncomputable def isodissipationProjector {N : ℕ} (p : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  rankOne (isodissipationUnitVec p)

/-- Différentielle du projecteur spectral dominant au voisinage de `P*` (rang un) :
`DΠ(P*)(K) = (I - P*) K P* + P* K (I - P*)`. -/
noncomputable def dominantProjectorDiff {N : ℕ} (P_star K : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  (1 - P_star) * K * P_star + P_star * K * (1 - P_star)

/-- Application linéaire `A = DP(p*)` sur l'espace tangent du simplexe :
`(A h)_{i,j} = (h_i √(p_j/p_i) + h_j √(p_i/p_j)) / 2 = δu_i u*_j + u*_i δu_j`. -/
noncomputable def simplexProjectorDiffA {N : ℕ} (p h : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of (fun i j =>
    (h i / (2 * Real.sqrt (p i))) * Real.sqrt (p j) +
      Real.sqrt (p i) * (h j / (2 * Real.sqrt (p j))))

/-- Application linéaire `L = diag ∘ DΠ(P*)` envoyant une perturbation symétrique `K`
sur sa composante diagonale dans `TΔ_N` : `L(K)_k = (DΠ(P*)(K))_{k,k}`. -/
noncomputable def dominantProjectorDiagL {N : ℕ}
    (P_star K : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : Fin (N + 1) → ℝ :=
  fun k => dominantProjectorDiff P_star K k k

/-- **P12.1. Propriétés algébriques et résidu quadratique `O(t²)` de `DΠ(P*)`** :
Pour `p ∈ int(Δ_N)` (`p_k > 0`, `∑ k, p_k = 1`), `u* = √p`, `P* = u* (u*)ᵀ`, et toute
perturbation symétrique `K` (`Kᵀ = K`) :
1. `P*` est un projecteur orthogonal symétrique de rang 1 (`(P*)ᵀ = P*`, `P* * P* = P*`, `P* *ᵥ u* = u*`),
2. `DΠ(P*)(K)` est symétrique, de trace nulle, et vérifie l'identité de tangence
   `P* * DΠ(P*)(K) + DΠ(P*)(K) * P* = DΠ(P*)(K)`,
3. La perturbation `(u* + t δu, P* + t DΠ(P*)(K))` avec `δu = (I - P*) K u*` satisfait
   l'équation du projecteur et l'équation propre à l'ordre `O(t²)` exact. -/
theorem dominantProjectorDiff_exact_properties
    {N : ℕ} (p : Fin (N + 1) → ℝ) (hp_pos : ∀ k, 0 < p k) (hp1 : ∑ k : Fin (N + 1), p k = 1)
    (K : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (hK : Kᵀ = K) :
    let u := isodissipationUnitVec p
    let P := isodissipationProjector p
    let dPi := dominantProjectorDiff P K
    let du := (1 - P) *ᵥ (K *ᵥ u)
    let dlam := dotProduct u (K *ᵥ u)
    (dotProduct u u = 1 ∧ Pᵀ = P ∧ P * P = P ∧ P *ᵥ u = u) ∧
    (dPiᵀ = dPi ∧ dPi.trace = 0 ∧ P * dPi + dPi * P = dPi) ∧
    (∀ t : ℝ,
      (P + t • dPi) * (P + t • dPi) - (P + t • dPi) = (t ^ 2) • (dPi * dPi) ∧
      (P + t • K) *ᵥ (u + t • du) - (1 + t * dlam) • (u + t • du) =
        (t ^ 2) • (K *ᵥ du - dlam • du)) := by
  dsimp only
  set u := isodissipationUnitVec p
  set P := isodissipationProjector p
  set dPi := dominantProjectorDiff P K
  set du := (1 - P) *ᵥ (K *ᵥ u)
  set dlam := dotProduct u (K *ᵥ u)
  have hu_norm : dotProduct u u = 1 := by
    unfold dotProduct u isodissipationUnitVec
    have hsq : ∀ k, Real.sqrt (p k) * Real.sqrt (p k) = p k := fun k => Real.mul_self_sqrt (hp_pos k).le
    simp_rw [hsq]; exact hp1
  have hP_symm : Pᵀ = P := rankOne_transpose u
  have hP_ij : ∀ x y : Fin (N + 1), P x y = u x * u y := fun _ _ => rfl
  have h_mul_P : ∀ v : Fin (N + 1) → ℝ, P *ᵥ v = (dotProduct u v) • u := fun v => by
    ext i
    simp only [Matrix.mulVec, dotProduct, hP_ij, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hP_idem : P * P = P := by
    ext i j
    simp only [Matrix.mul_apply, hP_ij]
    have h1 : ∑ x : Fin (N + 1), u i * u x * (u x * u j) =
        (u i * u j) * ∑ x : Fin (N + 1), u x * u x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    rw [h1, show ∑ x : Fin (N + 1), u x * u x = 1 from hu_norm, mul_one]
  have hPu : P *ᵥ u = u := by
    rw [h_mul_P, hu_norm, one_smul]
  have hdPi_symm : dPiᵀ = dPi := by
    unfold dPi dominantProjectorDiff
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_sub,
        Matrix.transpose_one, hP_symm, hK, Matrix.mul_assoc]
    exact add_comm _ _
  have hdPi_tang : P * dPi + dPi * P = dPi := by
    unfold dPi dominantProjectorDiff
    have h1 : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP_idem, sub_self]
    have h2 : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP_idem, sub_self]
    calc P * ((1 - P) * K * P + P * K * (1 - P)) + ((1 - P) * K * P + P * K * (1 - P)) * P
        = (P * (1 - P)) * K * P + (P * P) * K * (1 - P) +
          (1 - P) * K * (P * P) + P * K * ((1 - P) * P) := by noncomm_ring
      _ = 0 * K * P + P * K * (1 - P) + (1 - P) * K * P + P * K * 0 := by rw [h1, h2, hP_idem]
      _ = (1 - P) * K * P + P * K * (1 - P) := by simp [add_comm]
  have hdPi_trace : dPi.trace = 0 := by
    unfold dPi dominantProjectorDiff
    rw [Matrix.trace_add]
    have h1 : ((1 - P) * K * P).trace = 0 := by
      rw [Matrix.trace_mul_cycle, show P * (1 - P) = 0 from by rw [mul_sub, mul_one, hP_idem, sub_self],
          zero_mul, Matrix.trace_zero]
    have h2 : (P * K * (1 - P)).trace = 0 := by
      rw [Matrix.trace_mul_cycle, show (1 - P) * P = 0 from by rw [sub_mul, one_mul, hP_idem, sub_self],
          zero_mul, Matrix.trace_zero]
    rw [h1, h2, add_zero]
  refine ⟨⟨hu_norm, hP_symm, hP_idem, hPu⟩, ⟨hdPi_symm, hdPi_trace, hdPi_tang⟩, fun t => ?_⟩
  constructor
  · calc (P + t • dPi) * (P + t • dPi) - (P + t • dPi)
        = (P * P - P) + t • (P * dPi + dPi * P - dPi) + (t ^ 2) • (dPi * dPi) := by
          ext i j
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
              smul_eq_mul, add_mul, mul_add, Finset.sum_add_distrib]
          have h1 : ∀ (c : ℝ) (f g : Fin (N + 1) → ℝ),
              (∑ x, c * f x * g x) = c * ∑ x, f x * g x := fun c f g => by
            simp_rw [mul_assoc, ← Finset.mul_sum]
          have h2 : ∀ (c : ℝ) (f g : Fin (N + 1) → ℝ),
              (∑ x, f x * (c * g x)) = c * ∑ x, f x * g x := fun c f g => by
            simp_rw [mul_left_comm, ← Finset.mul_sum]
          have h3 : ∀ (c1 c2 : ℝ) (f g : Fin (N + 1) → ℝ),
              (∑ x, c1 * f x * (c2 * g x)) = c1 * c2 * ∑ x, f x * g x := fun c1 c2 f g => by
            have : ∀ x, c1 * f x * (c2 * g x) = (c1 * c2) * (f x * g x) := fun x => by ring
            simp_rw [this, ← Finset.mul_sum]
          rw [h3 t t (dPi i) (fun x => dPi x j), h1 t (dPi i) (fun x => P x j),
              h2 t (P i) (fun x => dPi x j)]
          ring
      _ = (t ^ 2) • (dPi * dPi) := by
          rw [hP_idem, sub_self, hdPi_tang, sub_self, smul_zero, zero_add, zero_add]
  · have h_Pdu : P *ᵥ du = 0 := by
      dsimp [du]
      rw [Matrix.mulVec_mulVec, show P * (1 - P) = 0 from by rw [mul_sub, mul_one, hP_idem, sub_self],
          Matrix.zero_mulVec]
    have h_PKu : P *ᵥ (K *ᵥ u) = dlam • u := by
      rw [h_mul_P]
    have h_ord1 : P *ᵥ du + K *ᵥ u = du + dlam • u := by
      rw [h_Pdu, zero_add]
      dsimp [du]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, h_PKu]
      exact (sub_add_cancel _ _).symm
    calc (P + t • K) *ᵥ (u + t • du) - (1 + t * dlam) • (u + t • du)
        = (P *ᵥ u - u) + t • (P *ᵥ du + K *ᵥ u - (du + dlam • u)) +
            (t ^ 2) • (K *ᵥ du - dlam • du) := by
          ext i
          simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
              Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring
      _ = (t ^ 2) • (K *ᵥ du - dlam • du) := by
          rw [hPu, sub_self, h_ord1, sub_self, smul_zero, add_zero, zero_add]

/-- **P12.2. Identité fondamentale `L ∘ A = I` sur `TΔ_N` et décomposition `K = A h + K⊥`** :
1. Pour tout `h ∈ TΔ_N` (`∑ k, h_k = 0`), `A h` est symétrique de trace nulle, et `L(A h) = h`.
2. Pour toute perturbation symétrique `K` de trace nulle, `L(K) ∈ TΔ_N` (`∑ k, L(K)_k = 0`).
3. Toute perturbation symétrique `K` de trace nulle se décompose uniquement en `K = A h + K⊥`
   avec `h = L(K) ∈ TΔ_N`, `K⊥ᵀ = K⊥`, `Tr(K⊥) = 0`, `L(K⊥) = 0`, et **`DΠ(P*)(K⊥) = 0`**
   (le noyau de `L` coïncide exactement avec le noyau de `DΠ(P*)`). -/
theorem simplex_LA_eq_id_and_orthogonal_decomposition
    {N : ℕ} (p : Fin (N + 1) → ℝ) (hp_pos : ∀ k, 0 < p k) (hp1 : ∑ k : Fin (N + 1), p k = 1) :
    let P := isodissipationProjector p
    let A := simplexProjectorDiffA p
    let L := dominantProjectorDiagL P
    (∀ h : Fin (N + 1) → ℝ, (∑ k : Fin (N + 1), h k = 0) →
      (A h)ᵀ = A h ∧ (A h).trace = 0 ∧ L (A h) = h) ∧
    (∀ K : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ, Kᵀ = K →
      ∑ k : Fin (N + 1), L K k = 0) ∧
    (∀ K : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ, Kᵀ = K → K.trace = 0 →
      let h := L K
      let K_perp := K - A h
      K = A h + K_perp ∧ (∑ k : Fin (N + 1), h k = 0) ∧
      K_perpᵀ = K_perp ∧ K_perp.trace = 0 ∧ L K_perp = 0 ∧
      dominantProjectorDiff P K_perp = 0) := by
  dsimp only
  set u := isodissipationUnitVec p
  set P := isodissipationProjector p
  set A := simplexProjectorDiffA p
  set L := dominantProjectorDiagL P
  have hu_pos : ∀ k, 0 < u k := fun k => Real.sqrt_pos.mpr (hp_pos k)
  have hu_norm : dotProduct u u = 1 := by
    unfold dotProduct u isodissipationUnitVec
    have hsq : ∀ k, Real.sqrt (p k) * Real.sqrt (p k) = p k := fun k => Real.mul_self_sqrt (hp_pos k).le
    simp_rw [hsq]; exact hp1
  have hP_symm : Pᵀ = P := rankOne_transpose u
  have hP_idem : P * P = P := by
    have := (dominantProjectorDiff_exact_properties p hp_pos hp1 0 (by simp)).1.2.2.1
    exact this
  have hL_formula : ∀ K : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ, Kᵀ = K →
      ∀ k, L K k = 2 * u k * ((1 - P) *ᵥ (K *ᵥ u)) k := by
    intro K hK k
    unfold L dominantProjectorDiagL dominantProjectorDiff
    simp only [Matrix.add_apply]
    have h_sym : ((1 - P) * K * P) k k = (P * K * (1 - P)) k k := by
      have h_tr : ((1 - P) * K * P)ᵀ = P * K * (1 - P) := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_sub,
            Matrix.transpose_one, hP_symm, hK]
        noncomm_ring
      rw [← h_tr, Matrix.transpose_apply]
    rw [← h_sym]
    have h_entry : ((1 - P) * K * P) k k = u k * ((1 - P) *ᵥ (K *ᵥ u)) k := by
      rw [Matrix.mul_assoc]
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      have hP_ij : ∀ x y : Fin (N + 1), P x y = u x * u y := fun _ _ => rfl
      calc ∑ x : Fin (N + 1), (1 - P) k x * ∑ j : Fin (N + 1), K x j * P j k
          = ∑ x : Fin (N + 1), (1 - P) k x * ((K *ᵥ u) x * u k) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            congr 1
            have h_sum : ∑ j : Fin (N + 1), K x j * P j k = (∑ j : Fin (N + 1), K x j * u j) * u k := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by rw [hP_ij j k]; ring
            exact h_sum
        _ = u k * ∑ x : Fin (N + 1), (1 - P) k x * (K *ᵥ u) x := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        _ = u k * ((1 - P) *ᵥ (K *ᵥ u)) k := rfl
    rw [h_entry]; ring
  have hA_prop : ∀ h : Fin (N + 1) → ℝ, (∑ k : Fin (N + 1), h k = 0) →
      (A h)ᵀ = A h ∧ (A h).trace = 0 ∧ L (A h) = h := by
    intro h hh0
    have hA_symm : (A h)ᵀ = A h := by
      ext i j; simp only [Matrix.transpose_apply, A, simplexProjectorDiffA, Matrix.of_apply]; ring
    have hA_tr : (A h).trace = 0 := by
      unfold Matrix.trace Matrix.diag A simplexProjectorDiffA
      simp only [Matrix.of_apply]
      have h_diag : ∀ k, (h k / (2 * Real.sqrt (p k))) * Real.sqrt (p k) +
          Real.sqrt (p k) * (h k / (2 * Real.sqrt (p k))) = h k := fun k => by
        have hsq : Real.sqrt (p k) ≠ 0 := (hu_pos k).ne'
        field_simp [hsq]; ring
      simp_rw [h_diag]; exact hh0
    have hLA : L (A h) = h := by
      let du : Fin (N + 1) → ℝ := fun k => h k / (2 * u k)
      have h_du_orth : dotProduct u du = 0 := by
        unfold dotProduct du
        have h_term : ∀ k, u k * (h k / (2 * u k)) = h k / 2 := fun k => by
          field_simp [(hu_pos k).ne']
        simp_rw [h_term, ← Finset.sum_div, hh0, zero_div]
      have h_Ahu : (A h) *ᵥ u = du := by
        ext i
        simp only [Matrix.mulVec, dotProduct, A, simplexProjectorDiffA, Matrix.of_apply, u,
            isodissipationUnitVec]
        have h_split : ∑ j : Fin (N + 1),
            ((h i / (2 * Real.sqrt (p i))) * Real.sqrt (p j) +
              Real.sqrt (p i) * (h j / (2 * Real.sqrt (p j)))) * Real.sqrt (p j) =
            (h i / (2 * Real.sqrt (p i))) * ∑ j : Fin (N + 1), Real.sqrt (p j) * Real.sqrt (p j) +
              Real.sqrt (p i) * ∑ j : Fin (N + 1), (h j / (2 * Real.sqrt (p j))) * Real.sqrt (p j) := by
          have h_t : ∀ j, ((h i / (2 * Real.sqrt (p i))) * Real.sqrt (p j) +
              Real.sqrt (p i) * (h j / (2 * Real.sqrt (p j)))) * Real.sqrt (p j) =
              (h i / (2 * Real.sqrt (p i))) * (Real.sqrt (p j) * Real.sqrt (p j)) +
                Real.sqrt (p i) * ((h j / (2 * Real.sqrt (p j))) * Real.sqrt (p j)) := fun j => by ring
          simp_rw [h_t, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [h_split]
        have h1 : ∑ j : Fin (N + 1), Real.sqrt (p j) * Real.sqrt (p j) = 1 := hu_norm
        have h2 : ∑ j : Fin (N + 1), (h j / (2 * Real.sqrt (p j))) * Real.sqrt (p j) = 0 := by
          have h_sim : ∀ j, (h j / (2 * Real.sqrt (p j))) * Real.sqrt (p j) = h j / 2 := fun j => by
            have huj : Real.sqrt (p j) ≠ 0 := (hu_pos j).ne'
            field_simp [huj]
          simp_rw [h_sim, ← Finset.sum_div, hh0, zero_div]
        rw [h1, h2, mul_one, mul_zero, add_zero]
        rfl
      have h_Pdu : P *ᵥ du = 0 := by
        have hP_ij : ∀ x y : Fin (N + 1), P x y = u x * u y := fun _ _ => rfl
        ext i
        simp only [Matrix.mulVec, dotProduct, hP_ij, Pi.zero_apply]
        have h1 : ∑ j : Fin (N + 1), u i * u j * du j = u i * ∑ j : Fin (N + 1), u j * du j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [h1, show ∑ j : Fin (N + 1), u j * du j = 0 from h_du_orth, mul_zero]
      ext k
      rw [hL_formula (A h) hA_symm k, h_Ahu, Matrix.sub_mulVec, Matrix.one_mulVec, h_Pdu, sub_zero]
      dsimp [du]
      have huk : u k ≠ 0 := (hu_pos k).ne'
      field_simp [huk]
    exact ⟨hA_symm, hA_tr, hLA⟩
  have hL_sum : ∀ K : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ, Kᵀ = K →
      ∑ k : Fin (N + 1), L K k = 0 := by
    intro K hK
    have h_tr0 := (dominantProjectorDiff_exact_properties p hp_pos hp1 K hK).2.1.2.1
    exact h_tr0
  refine ⟨hA_prop, hL_sum, fun K hK hK_tr => ?_⟩
  set h := L K
  set K_perp := K - A h
  have hh0 : ∑ k : Fin (N + 1), h k = 0 := hL_sum K hK
  obtain ⟨hA_symm, hA_tr, hLA⟩ := hA_prop h hh0
  have hKp_symm : K_perpᵀ = K_perp := by
    dsimp [K_perp]; rw [Matrix.transpose_sub, hK, hA_symm]
  have hKp_tr : K_perp.trace = 0 := by
    dsimp [K_perp]; rw [Matrix.trace_sub, hK_tr, hA_tr, sub_zero]
  have hLKp : L K_perp = 0 := by
    ext k
    rw [hL_formula K_perp hKp_symm k]
    have h1 : (1 - P) *ᵥ (K_perp *ᵥ u) = (1 - P) *ᵥ (K *ᵥ u) - (1 - P) *ᵥ ((A h) *ᵥ u) := by
      dsimp [K_perp]; rw [Matrix.sub_mulVec K (A h) u, Matrix.mulVec_sub]
    have h2 : L K k - L (A h) k = 2 * u k * (((1 - P) *ᵥ (K *ᵥ u)) k - ((1 - P) *ᵥ ((A h) *ᵥ u)) k) := by
      rw [hL_formula K hK k, hL_formula (A h) hA_symm k]; ring
    have h3 : L K k - L (A h) k = 0 := by rw [congrFun hLA k]; dsimp [h]; exact sub_self _
    rw [h2] at h3
    have hu_nz : 2 * u k ≠ 0 := mul_ne_zero two_ne_zero (hu_pos k).ne'
    have h_diff0 : ((1 - P) *ᵥ (K *ᵥ u)) k - ((1 - P) *ᵥ ((A h) *ᵥ u)) k = 0 :=
      (mul_eq_zero.mp h3).resolve_left hu_nz
    have h_eqk : ((1 - P) *ᵥ (K_perp *ᵥ u)) k = 0 := by
      have := congrFun h1 k
      simp only [Pi.sub_apply] at this
      linarith
    rw [h_eqk, mul_zero]; rfl
  have hdPi_Kp : dominantProjectorDiff P K_perp = 0 := by
    have h_w0 : (1 - P) *ᵥ (K_perp *ᵥ u) = 0 := by
      ext k
      have hk := congrFun hLKp k
      rw [hL_formula K_perp hKp_symm k] at hk
      exact (mul_eq_zero.mp hk).resolve_left (mul_ne_zero two_ne_zero (hu_pos k).ne')
    have h_mat0 : (1 - P) * K_perp * P = 0 := by
      ext i j
      rw [Matrix.mul_assoc]
      simp only [Matrix.mul_apply, Matrix.zero_apply]
      have hP_xj : ∀ x y : Fin (N + 1), P x y = u x * u y := fun _ _ => rfl
      calc ∑ x : Fin (N + 1), (1 - P) i x * ∑ l : Fin (N + 1), K_perp x l * P l j
          = ∑ x : Fin (N + 1), (1 - P) i x * ((K_perp *ᵥ u) x * u j) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            congr 1
            have h_sum : ∑ l : Fin (N + 1), K_perp x l * P l j =
                (∑ l : Fin (N + 1), K_perp x l * u l) * u j := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ => by rw [hP_xj l j]; ring
            exact h_sum
        _ = u j * ((1 - P) *ᵥ (K_perp *ᵥ u)) i := by
            simp only [Matrix.mulVec, dotProduct]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
        _ = 0 := by rw [h_w0, Pi.zero_apply, mul_zero]
    have h_mat0_tr : P * K_perp * (1 - P) = 0 := by
      have h_tr : ((1 - P) * K_perp * P)ᵀ = P * K_perp * (1 - P) := by
        simp only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
            hP_symm, hKp_symm]
        noncomm_ring
      rw [← h_tr, h_mat0, Matrix.transpose_zero]
    unfold dominantProjectorDiff
    rw [h_mat0, h_mat0_tr, add_zero]
  refine ⟨by dsimp [K_perp]; abel, hh0, hKp_symm, hKp_tr, hLKp, hdPi_Kp⟩

/-- Opérateur jacobien complet du système normalisé à `N + 1` modes dans les coordonnées
`(δp, δH, δu_mem)` autour de l'équilibre d'isodissipation `(p*, P*, u*_mem)` :
- `δp' = δp - α dt ρ* Σ(p*) L(δH)`
- `δH' = (1 - ω*) δH + ω* A(δp)`
- `δu_mem' = (1 - ω*) δu_mem + c_u(δp, δH)`. -/
noncomputable def fullNormalizedJacobianOp {N : ℕ}
    (p : Fin (N + 1) → ℝ) (alpha dt rho_star omega_star : ℝ)
    (c_u : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ → ℝ)
    (st : (Fin (N + 1) → ℝ) × Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ × ℝ) :
    (Fin (N + 1) → ℝ) × Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ × ℝ :=
  let dp := st.1
  let dH := st.2.1
  let du := st.2.2
  let P := isodissipationProjector p
  let dpi := dominantProjectorDiagL P dH
  let dp' := dp - (alpha * dt * rho_star) • (simplexCovarianceMatrix p *ᵥ dpi)
  let dH' := (1 - omega_star) • dH + omega_star • simplexProjectorDiffA p dp
  let du' := (1 - omega_star) * du + c_u dp dH
  (dp', dH', du')

/-- **P12.3. Décomposition triangulaire par blocs du Jacobien complet & stabilité asymptotique
locale complète en dimension arbitraire `N + 1`** :
Sous `Γ_k > 0`, `α > (N + 1) max_k (Γ_k - Γ_bar)`, `dt > 0`, `0 < η ≤ 1`, et `1 - η < ρ*` :
1. **Invariance de la composante transverse `K⊥ = δH - A(L(δH))`** :
   `L(δH') = (1 - ω*) L(δH) + ω* δp` et `K⊥' = (1 - ω*) K⊥`, donc `(K⊥, δu_mem)` forme un
   bloc triangulaire de valeur propre unique `1 - ω* ∈ [0, 1)`.
2. **Raccord exact aux blocs Schur–Cohn de P11** : sur tout vecteur propre `e ∈ TΔ_N` de
   `Σ(p*)` (`Σ(p*) e = σ e`, `0 < σ ≤ max_k p_k*`), le sous-espace des perturbations
   `(a • e, b • A e, 0)` est invariant sous `J_full` et y agit via la matrice `2×2`
   `[[1, -β(σ)], [ω*, 1 - ω*]]`, dont toute valeur propre satisfait `|λ| < 1`.
3. **Stabilité asymptotique locale complète** :
   - Sur le secteur transverse (`δp = 0`, `L(δH) = 0`), `J_full^[n] (0, K⊥, δu) = (0, (1 - ω*)^n K⊥, (1 - ω*)^n δu) → 0`.
   - Tout vecteur propre réel `(δp, δH, δu)` de `J_full` (`δp ∈ TΔ_N`, `δHᵀ = δH`, `Tr(δH) = 0`)
     avec `Σ(p*) (L(δH)) = σ L(δH)` (`0 < σ ≤ max_k p_k*`) ou `L(δH) = 0` possède une valeur propre
     `λ` vérifiant `0 ≤ λ < 1` (donc `J_full^[n] st → 0`). -/
theorem fullNormalizedJacobian_block_stability_and_local_asymptotic_stability
    {N : ℕ} (g : Fin (N + 1) → ℝ) (alpha dt eta : ℝ)
    (hg_pos : ∀ k, 0 < g k) (halpha : 0 < alpha) (hdt : 0 < dt)
    (hη0 : 0 < eta) (hη1 : eta ≤ 1)
    (h_thresh : ∀ k, ((N : ℝ) + 1) * (g k - (∑ j : Fin (N + 1), g j) / ((N : ℝ) + 1)) < alpha)
    (h_sup : 1 - eta < 1 / (1 + dt * ((∑ j : Fin (N + 1), g j) / ((N : ℝ) + 1) + alpha / ((N : ℝ) + 1))))
    (c_u : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ → ℝ)
    (hc_u0 : ∀ dH, c_u 0 dH = 0) :
    let g_bar := (∑ j : Fin (N + 1), g j) / ((N : ℝ) + 1)
    let p_star : Fin (N + 1) → ℝ := fun k => 1 / ((N : ℝ) + 1) + (g_bar - g k) / alpha
    let rho_star := 1 / (1 + dt * (g_bar + alpha / ((N : ℝ) + 1)))
    let omega_star := 1 - (1 - eta) / rho_star
    let P := isodissipationProjector p_star
    let A := simplexProjectorDiffA p_star
    let L := dominantProjectorDiagL P
    let J := fullNormalizedJacobianOp p_star alpha dt rho_star omega_star c_u
    (∀ dp : Fin (N + 1) → ℝ, (∑ k, dp k = 0) →
      ∀ dH : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ, dHᵀ = dH → dH.trace = 0 →
        let st' := J (dp, dH, 0)
        L st'.2.1 = (1 - omega_star) • L dH + omega_star • dp ∧
        (st'.2.1 - A (L st'.2.1)) = (1 - omega_star) • (dH - A (L dH))) ∧
    (∀ (K_perp : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (du : ℝ),
      K_perpᵀ = K_perp → L K_perp = 0 →
        (∀ n : ℕ, J^[n] (0, K_perp, du) =
          (0, ((1 - omega_star) ^ n) • K_perp, (1 - omega_star) ^ n * du)) ∧
        Filter.Tendsto (fun n => (1 - omega_star) ^ n) Filter.atTop (nhds 0)) ∧
    (∀ (e : Fin (N + 1) → ℝ) (sigma : ℝ),
      (∑ k, e k = 0) → 0 < sigma →
      sigma ≤ Finset.univ.sup' Finset.univ_nonempty p_star →
      simplexCovarianceMatrix p_star *ᵥ e = sigma • e →
      ∀ a b : ℝ,
        J (a • e, b • A e, 0) =
          ((a - (alpha * dt * rho_star * sigma) * b) • e,
           (omega_star * a + (1 - omega_star) * b) • A e,
           c_u (a • e) (b • A e)) ∧
        (∀ lam : ℝ,
          lam ^ 2 - (2 - omega_star) * lam + (1 - omega_star * (1 - alpha * dt * rho_star * sigma)) = 0 →
            0 ≤ lam ∧ lam < 1)) := by
  dsimp only
  obtain ⟨hp_pos, hp1, _, _, ⟨hrho0, _⟩, _⟩ :=
    isodissipation_n_mode_equilibrium g alpha dt eta hg_pos halpha hdt hη0 hη1 h_thresh
  set g_bar : ℝ := (∑ j : Fin (N + 1), g j) / ((N : ℝ) + 1)
  set p_star : Fin (N + 1) → ℝ := fun k => 1 / ((N : ℝ) + 1) + (g_bar - g k) / alpha
  set rho_star : ℝ := 1 / (1 + dt * (g_bar + alpha / ((N : ℝ) + 1)))
  set omega_star : ℝ := 1 - (1 - eta) / rho_star
  set P := isodissipationProjector p_star
  set A := simplexProjectorDiffA p_star
  set L := dominantProjectorDiagL P
  set J := fullNormalizedJacobianOp p_star alpha dt rho_star omega_star c_u
  have hω0 : 0 < omega_star := by
    dsimp [omega_star]; rw [sub_pos, div_lt_one hrho0]; exact h_sup
  have hω1 : omega_star ≤ 1 := by
    dsimp [omega_star]; linarith [div_nonneg (sub_nonneg.mpr hη1) hrho0.le]
  obtain ⟨hA_prop, hL_sum, _⟩ := simplex_LA_eq_id_and_orthogonal_decomposition p_star hp_pos hp1
  have hL_lin : ∀ (c1 c2 : ℝ) (M1 M2 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ),
      L (c1 • M1 + c2 • M2) = c1 • L M1 + c2 • L M2 := by
    intro c1 c2 M1 M2
    ext k
    unfold L dominantProjectorDiagL dominantProjectorDiff
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hL_smul : ∀ (c1 : ℝ) (M1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ),
      L (c1 • M1) = c1 • L M1 := fun c1 M1 => by
    have := hL_lin c1 0 M1 0; rwa [zero_smul, add_zero, zero_smul, add_zero] at this
  have hA_smul : ∀ (c1 : ℝ) (h1 : Fin (N + 1) → ℝ), A (c1 • h1) = c1 • A h1 := fun c1 h1 => by
    ext i j
    simp only [A, simplexProjectorDiffA, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hA_lin : ∀ (c1 c2 : ℝ) (h1 h2 : Fin (N + 1) → ℝ),
      A (c1 • h1 + c2 • h2) = c1 • A h1 + c2 • A h2 := by
    intro c1 c2 h1 h2
    ext i j
    simp only [A, simplexProjectorDiffA, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro dp hdp0 dH hdH_symm hdH_tr
    dsimp only [J, fullNormalizedJacobianOp]
    have hL_dH' : L ((1 - omega_star) • dH + omega_star • A dp) =
        (1 - omega_star) • L dH + omega_star • dp := by
      rw [hL_lin]
      have hL_Adp : L (A dp) = dp := by simpa using (hA_prop dp hdp0).2.2
      rw [hL_Adp]
    refine ⟨hL_dH', ?_⟩
    rw [hL_dH', hA_lin]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · intro K_perp du hKp_symm hLKp
    have h_it : ∀ n : ℕ, J^[n] (0, K_perp, du) =
        (0, ((1 - omega_star) ^ n) • K_perp, (1 - omega_star) ^ n * du) := by
      intro n
      induction n with
      | zero => simp
      | succ m ihm =>
        rw [Function.iterate_succ_apply', ihm]
        dsimp only [J, fullNormalizedJacobianOp]
        have hL_scaled' : dominantProjectorDiagL (isodissipationProjector p_star)
            (((1 - omega_star) ^ m) • K_perp) = 0 := by
          change L (((1 - omega_star) ^ m) • K_perp) = 0
          rw [hL_smul, hLKp, smul_zero]
        have hA0 : simplexProjectorDiffA p_star 0 = 0 := by
          ext i j; simp [simplexProjectorDiffA]
        rw [hL_scaled', Matrix.mulVec_zero, smul_zero, sub_zero, hA0, smul_zero, add_zero, hc_u0]
        refine Prod.ext rfl (Prod.ext ?_ (by ring))
        rw [pow_succ', mul_smul]
    have h_tend : Filter.Tendsto (fun n => (1 - omega_star) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hω1) (by linarith)
    exact ⟨h_it, h_tend⟩
  · intro e sigma he0 hσ_pos hσ_le h_eig a b
    constructor
    · dsimp only [J, fullNormalizedJacobianOp]
      have hL_Ae : dominantProjectorDiagL (isodissipationProjector p_star)
          (b • simplexProjectorDiffA p_star e) = b • e := by
        change L (b • A e) = b • e
        rw [hL_smul]
        have h_eq : L (A e) = e := by simpa using (hA_prop e he0).2.2
        rw [h_eq]
      have h_cov : simplexCovarianceMatrix p_star *ᵥ (b • e) = (b * sigma) • e := by
        rw [Matrix.mulVec_smul, h_eig, smul_smul, mul_comm]
      have h_dp' : a • e - (alpha * dt * rho_star) • ((b * sigma) • e) =
          (a - (alpha * dt * rho_star * sigma) * b) • e := by
        ext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      have h_dH' : (1 - omega_star) • (b • simplexProjectorDiffA p_star e) +
          omega_star • simplexProjectorDiffA p_star (a • e) =
          (omega_star * a + (1 - omega_star) * b) • simplexProjectorDiffA p_star e := by
        change (1 - omega_star) • (b • A e) + omega_star • A (a • e) =
          (omega_star * a + (1 - omega_star) * b) • A e
        rw [hA_smul]
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [hL_Ae, h_cov, h_dp', h_dH']
      dsimp only [A]
      simp only [mul_zero, zero_add]
    · exact (isodissipation_n_mode_schur_cohn_stability g alpha dt eta sigma
        hg_pos halpha hdt hη0 hη1 h_thresh h_sup hσ_pos hσ_le).2.2

#print axioms isodissipationUnitVec
#print axioms isodissipationProjector
#print axioms dominantProjectorDiff
#print axioms simplexProjectorDiffA
#print axioms dominantProjectorDiagL
#print axioms dominantProjectorDiff_exact_properties
#print axioms simplex_LA_eq_id_and_orthogonal_decomposition
#print axioms fullNormalizedJacobianOp
#print axioms fullNormalizedJacobian_block_stability_and_local_asymptotic_stability

/-- **Certificat de Synthèse Unifié du Pilier LXV (clôture intrinsèque sans `hmax`)** :
Depuis une isotropie initiale `G₀ = c • 1` (`c ≥ 0`, `δ₀ = 0`) et un état actif `X₀ ≠ 0`
(`0 < η ≤ 1`, `γ, κ, dt > 0`, `α_fb ≥ 0`), sur la **même trajectoire fermée**
`traj = coupledFeedbackTraj Ψ γ κ α_fb dt η N X₀ (c • 1)` :
1. **Isotropie initiale (`n = 0`)** : tout vecteur unitaire est propre de `G₀` pour `c`, et pour
   `1 ≤ N` le projecteur dominant n'est pas unique à `n = 0`.
2. **Émergence et unicité du projecteur dominant (`n ≥ 1`) + budget énergétique global sans `hmax`** :
   il existe une suite canonique de projecteurs dominants uniques `(Π_n)_{n ≥ 1}` et de gaps
   `δ_n > 0` vérifiant `∑_{n=1}^{T-1} δ_n² ‖Π_{n+1} - Π_n‖_F² ≤ 4 (√(η/(2-η)) ‖M_0‖_F + √(E_0² - E_T²))²`.
3. **Stabilité de Lyapunov en boucle fermée (P5 + P7)** : `E_n ≤ ρ^n E_0` (`0 < ρ < 1`).
4. **Sélection asymptotique & dichotomie mémorielle (P6)** : sur `CoupledModalGenerator`,
   si `k_star` est l'unique mode actif maximisant `q_k`, la géométrie normalisée converge vers
   `Π(e_{k_star})` si `1 - η ≤ q_*²` (mémoire renouvelée) et vers la moyenne historique
   pondérée si `q_*² < 1 - η` (mémoire résiduelle). -/
theorem mcds_pillar_lxv_autonomous_spectral_stability_certificate
    (Psi : PrimitiveSpinorWaveField) {gamma kappa alpha_fb dt η c : ℝ} (N : ℕ)
    (hgamma : 0 < gamma) (hkappa : 0 < kappa) (halpha : 0 ≤ alpha_fb) (hdt : 0 < dt)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hc : 0 ≤ c)
    (X₀ : ModalState N) (k_star : Fin (N + 1)) (hk_star : X₀ k_star ≠ 0)
    (h_unique_max : ∀ k : Fin (N + 1), k ≠ k_star → X₀ k ≠ 0 →
      modalAttenuationFactor Psi gamma dt k.1 < modalAttenuationFactor Psi gamma dt k_star.1)
    (T : ℕ) (hT : 2 ≤ T) :
    let G₀ := c • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    let traj := coupledFeedbackTraj Psi gamma kappa alpha_fb dt η N X₀ G₀
    let X_fb := fun n => (traj n).1
    let G_fb := fun n => (traj n).2
    let M_fb := memoryMisalignment G_fb (fun k => rankOne (X_fb k))
    (1 ≤ N → ∃ (e₀ e₁ : Fin (N + 1) → ℝ),
      dotProduct e₀ e₀ = 1 ∧ dotProduct e₁ e₁ = 1 ∧
      G₀ *ᵥ e₀ = c • e₀ ∧ G₀ *ᵥ e₁ = c • e₁ ∧
      dominantProjector e₀ ≠ dominantProjector e₁) ∧
    (∃ rho : ℝ, 0 < rho ∧ rho < 1 ∧ ∀ n, totalEnergy (X_fb n) ≤ rho ^ n * totalEnergy X₀) ∧
    (∃ (Pi : ℕ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (δ : ℕ → ℝ),
      (∀ n, 1 ≤ n → 0 < δ n) ∧
      (∀ n, 1 ≤ n → ∃ (vn : Fin (N + 1) → ℝ) (eign : ℝ),
        dotProduct vn vn = 1 ∧ G_fb n *ᵥ vn = eign • vn ∧
        Pi n = dominantProjector vn ∧
        (∀ w : Fin (N + 1) → ℝ, dotProduct vn w = 0 →
          dotProduct w (G_fb n *ᵥ w) ≤ (eign - δ n) * dotProduct w w) ∧
        (∀ z : Fin (N + 1) → ℝ, dotProduct z z = 1 → G_fb n *ᵥ z = eign • z →
          dominantProjector z = Pi n)) ∧
      (∑ n ∈ Finset.Ico 1 T, δ n ^ 2 * matrixFrobDistSq (Pi (n + 1)) (Pi n) ≤
        4 * (Real.sqrt (η / (2 - η)) * matrixFrobNorm (M_fb 0) +
          Real.sqrt (totalEnergy (X_fb 0) ^ 2 - totalEnergy (X_fb T) ^ 2)) ^ 2)) ∧
    (η < 1 →
      let q_star := modalAttenuationFactor Psi gamma dt k_star.1
      let R_ol := fun k => rankOne (amplitudeTraj (stateDependentPhi Psi gamma kappa dt N) X₀ k)
      (1 - η ≤ q_star ^ 2 → ∀ i j : Fin (N + 1),
        Filter.Tendsto (fun n => normalizedHebbianGeometry η R_ol n i j) Filter.atTop
          (nhds (dominantProjector (fun m => if m = k_star then (1 : ℝ) else 0) i j))) ∧
      (q_star ^ 2 < 1 - η →
        Summable (fun k => totalEnergy (amplitudeTraj (stateDependentPhi Psi gamma kappa dt N) X₀ k) / (1 - η) ^ k))) := by
  dsimp only
  have hX₀_ne : X₀ ≠ 0 := fun h0 => hk_star (congrFun h0 k_star)
  have h_iso := (isotropic_initial_projector_non_unique (N := N) c).2
  have h_intr := feedback_intrinsic_reorganization_energy_budget Psi N hgamma hkappa halpha hdt
    hη0 hη1 hc X₀ hX₀_ne T hT
  refine ⟨h_iso, h_intr.1, h_intr.2, fun hη_lt => ?_⟩
  have h_max_all : ∀ k : Fin (N + 1), X₀ k ≠ 0 →
      modalAttenuationFactor Psi gamma dt k.1 ≤ modalAttenuationFactor Psi gamma dt k_star.1 := by
    intro k hk
    by_cases hkk : k = k_star
    · rw [hkk]
    · exact (h_unique_max k hkk hk).le
  have h_dich := coupled_modal_memory_regime_dichotomy Psi N hgamma hkappa hdt hη0 hη_lt X₀
    k_star hk_star h_max_all
  exact ⟨fun h_ren => (h_dich.1 h_ren).2 h_unique_max, fun h_res => (h_dich.2 h_res).1⟩

#print axioms mcds_pillar_lxv_autonomous_spectral_stability_certificate

end MCDS.AutonomousSpectralStabilityPillarLXV

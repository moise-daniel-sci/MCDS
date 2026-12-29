import MCDS.CoupledModalGenerator
import MCDS.AntisymmetricModalCascade
import MCDS.HiddenModeEntropyBounce
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

noncomputable section

namespace MCDS.SpectralInformationReflexivity

open MCDS.CoupledModalGenerator
open MCDS.AntisymmetricModalCascade
open MCDS.HiddenModeEntropyBounce
open SpectralEvolutionSystem

-- ============================================================================
-- 1. PARTITION OBSERVABLE / CACHÉE & FLUX INFORMATIONNEL TRANS-MODAL
-- ============================================================================

/-- Partition de l'énergie modale dans la fenêtre observable (`k ≤ N_obs`). -/
def observableWindowEnergy (N N_obs : ℕ) (_h_sub : N_obs < N) (u : ModalState N) : ℝ :=
  ∑ k : Fin (N + 1), if k.val ≤ N_obs then (u k) ^ 2 else 0

/-- Partition de l'énergie modale dans le secteur caché (`N_obs < k ≤ N`). -/
def hiddenWindowEnergy (N N_obs : ℕ) (_h_sub : N_obs < N) (u : ModalState N) : ℝ :=
  ∑ k : Fin (N + 1), if N_obs < k.val then (u k) ^ 2 else 0

/-- Flux informationnel trans-modal (taux de couplage réflexif) induit par
    l'étape conservative de Givens à travers la frontière `N_obs`. -/
def transModalInformationFlux (theta : ℝ) (N N_obs : ℕ) (h_sub : N_obs < N)
    (u : ModalState N) : ℝ :=
  |observableWindowEnergy N N_obs h_sub (givensCascadeStep theta N u) -
   observableWindowEnergy N N_obs h_sub u|

-- ============================================================================
-- 2. LEMMES DE CONSERVATION ET DE NON-ISOLEMENT INFORMATIONNEL
-- ============================================================================

/-- **Lemme 1a** : Partition exacte de l'énergie modale totale entre la fenêtre
    observable et le secteur caché : `E_obs(u) + E_hidden(u) = totalEnergy(u)`. -/
lemma window_energy_partition_eq_totalEnergy
    (N N_obs : ℕ) (h_sub : N_obs < N) (u : ModalState N) :
    observableWindowEnergy N N_obs h_sub u +
    hiddenWindowEnergy N N_obs h_sub u =
    totalEnergy u := by
  unfold observableWindowEnergy hiddenWindowEnergy totalEnergy CoupledModalGenerator.modalEnergy
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k.val ≤ N_obs
  · have h_not_lt : ¬ (N_obs < k.val) := Nat.not_lt.mpr hk
    simp [hk, h_not_lt]
  · have h_lt : N_obs < k.val := Nat.lt_of_not_ge hk
    simp [hk, h_lt]

/-- **Lemme 1b** : Le pas de cascade conservative préserve la somme des énergies
    observable et cachée (`E_obs(u_next) + E_hidden(u_next) = totalEnergy u`). -/
lemma givens_preserves_window_energy_sum
    (theta : ℝ) (N N_obs : ℕ) (h_sub : N_obs < N) (u : ModalState N) :
    observableWindowEnergy N N_obs h_sub (givensCascadeStep theta N u) +
    hiddenWindowEnergy N N_obs h_sub (givensCascadeStep theta N u) =
    totalEnergy u := by
  rw [window_energy_partition_eq_totalEnergy]
  exact givensCascadeStep_preserves_energy theta N u

/-- **Lemme 2a** : À la frontière fondamentale `N_obs = 0`, l'énergie observable
    se réduit exactement au mode fondamental `(u 0)^2`. -/
lemma observableWindowEnergy_zero_eq
    (N : ℕ) (h_sub : 0 < N) (u : ModalState N) :
    observableWindowEnergy N 0 h_sub u = (u ⟨0, Nat.zero_lt_succ N⟩) ^ 2 := by
  unfold observableWindowEnergy
  let i0 : Fin (N + 1) := ⟨0, Nat.zero_lt_succ N⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
  have hi0 : i0.val ≤ 0 := le_rfl
  simp only [hi0, ↓reduceIte]
  have h_rest :
      ∑ k ∈ Finset.univ.erase i0, (if k.val ≤ 0 then (u k) ^ 2 else 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_ne : k ≠ i0 := (Finset.mem_erase.mp hk).1
    have hk_pos : 0 < k.val := Nat.pos_of_ne_zero (fun h => hk_ne (Fin.ext h))
    have hk_not_le : ¬ (k.val ≤ 0) := Nat.not_le.mpr hk_pos
    simp [hk_not_le]
  rw [h_rest, add_zero]

/-- **Lemme 2b (Non-isolement informationnel sous couplage actif)** :
    Lorsque le couplage antisymétrique est actif (`sin theta ≠ 0`), que le mode
    frontière `0` est excité (`u 0 ≠ 0`) et que le premier mode caché `1` est
    initialement vide (`u 1 = 0`), le flux informationnel trans-modal est
    strictement positif : `0 < transModalInformationFlux`. -/
lemma non_zero_transmodal_flux_of_active_coupling
    (theta : ℝ) (N : ℕ) (h_sub : 0 < N)
    (htheta : Real.sin theta ≠ 0) (u : ModalState N)
    (h_boundary : u ⟨0, Nat.zero_lt_succ N⟩ ≠ 0)
    (h_hidden_empty : u ⟨1, Nat.lt_succ_of_le h_sub⟩ = 0) :
    0 < transModalInformationFlux theta N 0 h_sub u := by
  unfold transModalInformationFlux
  rw [observableWindowEnergy_zero_eq, observableWindowEnergy_zero_eq]
  let i0 : Fin (N + 1) := ⟨0, Nat.zero_lt_succ N⟩
  let i1 : Fin (N + 1) := ⟨1, Nat.lt_succ_of_le h_sub⟩
  have hN1 : 1 ≤ N := h_sub
  have hi0 : i0.val = 0 := rfl
  have h_val0 : givensCascadeStep theta N u i0 = Real.cos theta * u i0 := by
    unfold givensCascadeStep
    simp only [dite_eq_left hN1, hi0, ↓reduceIte, h_hidden_empty, mul_zero, sub_zero]
    rfl
  rw [h_val0]
  have h_diff :
      (Real.cos theta * u i0) ^ 2 - (u i0) ^ 2 =
      - ((Real.sin theta * u i0) ^ 2) := by
    have hsc : Real.sin theta ^ 2 + Real.cos theta ^ 2 = 1 := Real.sin_sq_add_cos_sq theta
    calc
      (Real.cos theta * u i0) ^ 2 - (u i0) ^ 2
        = (Real.cos theta ^ 2 - 1) * (u i0) ^ 2 := by ring
      _ = (- Real.sin theta ^ 2) * (u i0) ^ 2 := by
          have h_cos : Real.cos theta ^ 2 - 1 = - Real.sin theta ^ 2 := by linarith
          rw [h_cos]
      _ = - ((Real.sin theta * u i0) ^ 2) := by ring
  rw [h_diff, abs_neg, abs_of_nonneg (sq_nonneg _)]
  exact sq_pos_of_ne_zero (mul_ne_zero htheta h_boundary)

/-- **Lemme 3 (Borne énergétique et domination cohomologique `H_{C¹}(G)`)** :
    Pour tout état `u`, le flux trans-modal est borné par `totalEnergy u`, et dès
    que `totalEnergy u ≤ hiddenModeEntropy R.d_hidden κ_mode`, la capacité de
    couplage réflexif est dominée par le plafond cohomologique `H_{C¹}(G) · κ_mode`. -/
lemma observableWindowEnergy_le_totalEnergy
    (N N_obs : ℕ) (h_sub : N_obs < N) (u : ModalState N) :
    0 ≤ observableWindowEnergy N N_obs h_sub u ∧
    observableWindowEnergy N N_obs h_sub u ≤ totalEnergy u := by
  have h_part := window_energy_partition_eq_totalEnergy N N_obs h_sub u
  have h_obs_nonneg : 0 ≤ observableWindowEnergy N N_obs h_sub u := by
    unfold observableWindowEnergy
    refine Finset.sum_nonneg fun k _ => ?_
    split_ifs <;> positivity
  have h_hid_nonneg : 0 ≤ hiddenWindowEnergy N N_obs h_sub u := by
    unfold hiddenWindowEnergy
    refine Finset.sum_nonneg fun k _ => ?_
    split_ifs <;> positivity
  exact ⟨h_obs_nonneg, by linarith⟩

lemma transmodal_flux_bounded_by_phase_obstruction
    {S : SpectralEvolutionSystem}
    [NormedAddCommGroup S.State] [NormedSpace ℝ S.State] [Fintype S.Mode]
    {G : AbstractSpectralGenerator S} {sig : AdmissibleDissipativeSignature}
    (R : FiniteHiddenEntropyRegister G sig)
    (theta κ_mode : ℝ) (N N_obs : ℕ) (h_sub : N_obs < N) (u : ModalState N)
    (hκ_mode : 0 < κ_mode)
    (h_norm : totalEnergy u ≤ hiddenModeEntropy R.d_hidden κ_mode) :
    transModalInformationFlux theta N N_obs h_sub u ≤
      phaseObstructionEntropyCeiling R.d_phase κ_mode := by
  have h1 := observableWindowEnergy_le_totalEnergy N N_obs h_sub u
  have h2 := observableWindowEnergy_le_totalEnergy N N_obs h_sub (givensCascadeStep theta N u)
  rw [givensCascadeStep_preserves_energy] at h2
  have h_flux_le_E : transModalInformationFlux theta N N_obs h_sub u ≤ totalEnergy u := by
    unfold transModalInformationFlux
    rw [abs_le]
    constructor <;> linarith
  have h_ent := (hidden_entropy_bounded_by_phase_obstruction R hκ_mode).2.1
  linarith

-- ============================================================================
-- 3. CERTIFICAT DU PILIER XXXIV : RÉFLEXIVITÉ INFORMATIONNELLE TRANS-MODALE
-- ============================================================================

/-- **Certificat d'Extension (Pilier XXXIV — Réflexivité Spectrale & Information Cachée)** :
    Relie formellement le registre d'entropie cachée `FiniteHiddenEntropyRegister`
    (Pilier XXI) et la cascade conservative `AntisymmetricModalCascade` (Pilier XXXII) :
      1. **Conservation unitaire observable/cachée :** `E_obs(u_casc) + E_hidden(u_casc) = totalEnergy u0`,
      2. **Non-isolement du résonateur local :** sous couplage actif (`sin theta ≠ 0`), le flux
         trans-modal entre le mode observable `0` et les modes cachés `≥ 1` est strictement positif,
      3. **Domination cohomologique `H_{C¹}(G)` :** le flux réflexif local est borné par
         l'invariant d'obstruction de phase différentiable `phaseObstructionEntropyCeiling R.d_phase κ_mode`,
      4. **Stabilité globale sous couplage réflexif :** décroissance géométrique uniforme
         `totalEnergy (cascadeTraj ... n) ≤ rho ^ n * totalEnergy u0` (`0 < rho < 1`). -/
theorem mcds_extension_pillar_xxxiv_certificate
    (Psi : MCDS.GenerativeReduction.PrimitiveSpinorWaveField)
    (gamma kappa dt theta κ_mode : ℝ) (N : ℕ) (h_sub : 0 < N)
    (hgamma : 0 < gamma) (hkappa : 0 < kappa) (hdt : 0 < dt)
    (htheta : Real.sin theta ≠ 0) (hκ_mode : 0 < κ_mode)
    {S : SpectralEvolutionSystem}
    [NormedAddCommGroup S.State] [NormedSpace ℝ S.State] [Fintype S.Mode]
    {G : AbstractSpectralGenerator S} {sig : AdmissibleDissipativeSignature}
    (R : FiniteHiddenEntropyRegister G sig)
    (u0 : ModalState N)
    (h_norm : totalEnergy u0 ≤ hiddenModeEntropy R.d_hidden κ_mode)
    (h_boundary : u0 ⟨0, Nat.zero_lt_succ N⟩ ≠ 0)
    (h_hidden_empty : u0 ⟨1, Nat.lt_succ_of_le h_sub⟩ = 0) :
    (observableWindowEnergy N 0 h_sub (givensCascadeStep theta N u0) +
     hiddenWindowEnergy N 0 h_sub (givensCascadeStep theta N u0) =
     totalEnergy u0) ∧
    (0 < transModalInformationFlux theta N 0 h_sub u0) ∧
    (transModalInformationFlux theta N 0 h_sub u0 ≤
     phaseObstructionEntropyCeiling R.d_phase κ_mode) ∧
    (∃ rho : ℝ, 0 < rho ∧ rho < 1 ∧
      ∀ n : ℕ,
        totalEnergy (cascadeTraj Psi gamma kappa dt theta N u0 n) ≤
        rho ^ n * totalEnergy u0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact givens_preserves_window_energy_sum theta N 0 h_sub u0
  · exact non_zero_transmodal_flux_of_active_coupling theta N h_sub htheta u0 h_boundary h_hidden_empty
  · exact transmodal_flux_bounded_by_phase_obstruction R theta κ_mode N 0 h_sub u0 hκ_mode h_norm
  · exact (cascade_dissipative_balance_and_geometric_rate Psi gamma kappa dt theta N hgamma hkappa hdt u0).2

#print axioms mcds_extension_pillar_xxxiv_certificate

-- ============================================================================
-- 4. GÉNÉRALISATION À UN SOUS-ESPACE OBSERVABLE DE RANG QUELCONQUE N_obs < N
-- ============================================================================

/-- Opérateur de couplage frontière (rotation de Givens d'angle `theta`) agissant
    sur la paire adjacente `(N_obs, N_obs + 1)` qui sépare la fenêtre observable
    (`0 .. N_obs`) du secteur caché (`N_obs + 1 .. N`). -/
def boundaryGivensStep (theta : ℝ) (N N_obs : ℕ) (h_sub : N_obs < N)
    (u : ModalState N) : ModalState N :=
  fun k =>
    if k.val = N_obs then
      Real.cos theta * u ⟨N_obs, Nat.lt_succ_of_lt h_sub⟩ -
      Real.sin theta * u ⟨N_obs + 1, Nat.succ_lt_succ h_sub⟩
    else if k.val = N_obs + 1 then
      Real.sin theta * u ⟨N_obs, Nat.lt_succ_of_lt h_sub⟩ +
      Real.cos theta * u ⟨N_obs + 1, Nat.succ_lt_succ h_sub⟩
    else
      u k

/-- Flux informationnel trans-modal généralisé à travers la frontière `N_obs`. -/
def generalTransModalFlux (theta : ℝ) (N N_obs : ℕ) (h_sub : N_obs < N)
    (u : ModalState N) : ℝ :=
  |observableWindowEnergy N N_obs h_sub (boundaryGivensStep theta N N_obs h_sub u) -
   observableWindowEnergy N N_obs h_sub u|

/-- **Lemme G1 (Conservation unitaire de l'énergie totale sous couplage frontière)** :
    Pour tout rang observable `N_obs < N`, `boundaryGivensStep` préserve exactement
    `totalEnergy u`. -/
lemma boundaryGivensStep_preserves_energy
    (theta : ℝ) (N N_obs : ℕ) (h_sub : N_obs < N) (u : ModalState N) :
    totalEnergy (boundaryGivensStep theta N N_obs h_sub u) = totalEnergy u := by
  unfold totalEnergy CoupledModalGenerator.modalEnergy
  let i0 : Fin (N + 1) := ⟨N_obs, Nat.lt_succ_of_lt h_sub⟩
  let i1 : Fin (N + 1) := ⟨N_obs + 1, Nat.succ_lt_succ h_sub⟩
  have h_ne : i0 ≠ i1 := fun h => Nat.ne_of_lt (Nat.lt_succ_self N_obs) (congrArg Fin.val h)
  let S_rest := (Finset.univ.erase i0).erase i1
  have hi1_mem : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨h_ne.symm, Finset.mem_univ i1⟩
  have h_decomp (v : ModalState N) :
      ∑ k : Fin (N + 1), (v k) ^ 2 = (v i0) ^ 2 + (v i1) ^ 2 + ∑ k ∈ S_rest, (v k) ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
    rw [← Finset.add_sum_erase (Finset.univ.erase i0) _ hi1_mem]
    ring
  rw [h_decomp (boundaryGivensStep theta N N_obs h_sub u), h_decomp u]
  have h_rest_eq :
      ∑ k ∈ S_rest, (boundaryGivensStep theta N N_obs h_sub u k) ^ 2 =
      ∑ k ∈ S_rest, (u k) ^ 2 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : k ≠ i1 := (Finset.mem_erase.mp hk).1
    have hk0 : k ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hkv0 : k.val ≠ N_obs := fun h => hk0 (Fin.ext h)
    have hkv1 : k.val ≠ N_obs + 1 := fun h => hk1 (Fin.ext h)
    unfold boundaryGivensStep
    simp [hkv0, hkv1]
  have hi0 : i0.val = N_obs := rfl
  have hi1 : i1.val = N_obs + 1 := rfl
  have h_v0 : boundaryGivensStep theta N N_obs h_sub u i0 =
      Real.cos theta * u i0 - Real.sin theta * u i1 := by
    unfold boundaryGivensStep
    simp only [hi0, ↓reduceIte]
    rfl
  have h_v1 : boundaryGivensStep theta N N_obs h_sub u i1 =
      Real.sin theta * u i0 + Real.cos theta * u i1 := by
    unfold boundaryGivensStep
    have h_ne_val : ¬ (N_obs + 1 = N_obs) := Nat.ne_of_gt (Nat.lt_succ_self N_obs)
    simp only [hi1, h_ne_val, ↓reduceIte]
    rfl
  rw [h_rest_eq, h_v0, h_v1]
  have hsc : Real.sin theta ^ 2 + Real.cos theta ^ 2 = 1 := Real.sin_sq_add_cos_sq theta
  calc
    (Real.cos theta * u i0 - Real.sin theta * u i1) ^ 2 +
    (Real.sin theta * u i0 + Real.cos theta * u i1) ^ 2 +
    ∑ k ∈ S_rest, (u k) ^ 2
      = (Real.sin theta ^ 2 + Real.cos theta ^ 2) * ((u i0) ^ 2 + (u i1) ^ 2) +
        ∑ k ∈ S_rest, (u k) ^ 2 := by ring
    _ = 1 * ((u i0) ^ 2 + (u i1) ^ 2) + ∑ k ∈ S_rest, (u k) ^ 2 := by rw [hsc]
    _ = (u i0) ^ 2 + (u i1) ^ 2 + ∑ k ∈ S_rest, (u k) ^ 2 := by ring

/-- **Lemme G2 (Variation exacte de l'énergie observable sur la fenêtre `0 .. N_obs`)** :
    Seul le mode frontière `N_obs` varie dans la fenêtre observable `k ≤ N_obs`. -/
lemma observableWindowEnergy_boundary_diff
    (theta : ℝ) (N N_obs : ℕ) (h_sub : N_obs < N) (u : ModalState N) :
    observableWindowEnergy N N_obs h_sub (boundaryGivensStep theta N N_obs h_sub u) -
    observableWindowEnergy N N_obs h_sub u =
    (boundaryGivensStep theta N N_obs h_sub u ⟨N_obs, Nat.lt_succ_of_lt h_sub⟩) ^ 2 -
    (u ⟨N_obs, Nat.lt_succ_of_lt h_sub⟩) ^ 2 := by
  unfold observableWindowEnergy
  let i0 : Fin (N + 1) := ⟨N_obs, Nat.lt_succ_of_lt h_sub⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
  conv_lhs =>
    arg 2
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
  have hi0 : i0.val ≤ N_obs := le_rfl
  simp only [hi0, ↓reduceIte]
  have h_other :
      ∑ k ∈ Finset.univ.erase i0,
        (if k.val ≤ N_obs then (boundaryGivensStep theta N N_obs h_sub u k) ^ 2 else 0) =
      ∑ k ∈ Finset.univ.erase i0,
        (if k.val ≤ N_obs then (u k) ^ 2 else 0) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    by_cases hle : k.val ≤ N_obs
    · have hk_ne : k ≠ i0 := (Finset.mem_erase.mp hk).1
      have hkv0 : k.val ≠ N_obs := fun h => hk_ne (Fin.ext h)
      have hkv1 : k.val ≠ N_obs + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le hle)
      unfold boundaryGivensStep
      simp [hle, hkv0, hkv1]
    · simp [hle]
  rw [h_other]
  ring

/-- **Lemme G3 (Non-isolement informationnel généralisé à tout rang `N_obs < N`)** :
    Dès que le couplage frontière est actif (`sin theta ≠ 0`), que le mode
    frontière observable `N_obs` est excité (`u N_obs ≠ 0`) et que le premier
    mode caché `N_obs + 1` est vide (`u (N_obs + 1) = 0`), le flux trans-modal
    est strictement positif : `0 < generalTransModalFlux`. -/
lemma general_non_zero_transmodal_flux
    (theta : ℝ) (N N_obs : ℕ) (h_sub : N_obs < N)
    (htheta : Real.sin theta ≠ 0) (u : ModalState N)
    (h_boundary : u ⟨N_obs, Nat.lt_succ_of_lt h_sub⟩ ≠ 0)
    (h_hidden_empty : u ⟨N_obs + 1, Nat.succ_lt_succ h_sub⟩ = 0) :
    0 < generalTransModalFlux theta N N_obs h_sub u := by
  unfold generalTransModalFlux
  rw [observableWindowEnergy_boundary_diff]
  let i0 : Fin (N + 1) := ⟨N_obs, Nat.lt_succ_of_lt h_sub⟩
  have hi0 : i0.val = N_obs := rfl
  have h_val0 : boundaryGivensStep theta N N_obs h_sub u i0 = Real.cos theta * u i0 := by
    unfold boundaryGivensStep
    simp only [hi0, ↓reduceIte, h_hidden_empty, mul_zero, sub_zero]
    rfl
  rw [h_val0]
  have h_diff :
      (Real.cos theta * u i0) ^ 2 - (u i0) ^ 2 =
      - ((Real.sin theta * u i0) ^ 2) := by
    have hsc : Real.sin theta ^ 2 + Real.cos theta ^ 2 = 1 := Real.sin_sq_add_cos_sq theta
    calc
      (Real.cos theta * u i0) ^ 2 - (u i0) ^ 2
        = (Real.cos theta ^ 2 - 1) * (u i0) ^ 2 := by ring
      _ = (- Real.sin theta ^ 2) * (u i0) ^ 2 := by
          have h_cos : Real.cos theta ^ 2 - 1 = - Real.sin theta ^ 2 := by linarith
          rw [h_cos]
      _ = - ((Real.sin theta * u i0) ^ 2) := by ring
  rw [h_diff, abs_neg, abs_of_nonneg (sq_nonneg _)]
  exact sq_pos_of_ne_zero (mul_ne_zero htheta h_boundary)

/-- **Certificat Généralisé du Pilier XXXIV (Sous-espace observable de rang quelconque `N_obs < N`)** :
    Généralise la réflexivité informationnelle trans-modale à tout résonateur fini
    de dimension `N_obs + 1` couplé à un spectre de dimension `N + 1` :
      1. Conservation unitaire de la partition observable/cachée (`E_obs + E_hidden = totalEnergy`),
      2. Stricte positivité du flux trans-modal à la frontière `N_obs` (`0 < generalTransModalFlux`),
      3. Domination cohomologique de la capacité réflexive par `H_{C¹}(G)` (`phaseObstructionEntropyCeiling`). -/
theorem mcds_generalized_pillar_xxxiv_certificate
    (theta κ_mode : ℝ) (N N_obs : ℕ) (h_sub : N_obs < N)
    (htheta : Real.sin theta ≠ 0) (hκ_mode : 0 < κ_mode)
    {S : SpectralEvolutionSystem}
    [NormedAddCommGroup S.State] [NormedSpace ℝ S.State] [Fintype S.Mode]
    {G : AbstractSpectralGenerator S} {sig : AdmissibleDissipativeSignature}
    (R : FiniteHiddenEntropyRegister G sig)
    (u0 : ModalState N)
    (h_norm : totalEnergy u0 ≤ hiddenModeEntropy R.d_hidden κ_mode)
    (h_boundary : u0 ⟨N_obs, Nat.lt_succ_of_lt h_sub⟩ ≠ 0)
    (h_hidden_empty : u0 ⟨N_obs + 1, Nat.succ_lt_succ h_sub⟩ = 0) :
    (observableWindowEnergy N N_obs h_sub (boundaryGivensStep theta N N_obs h_sub u0) +
     hiddenWindowEnergy N N_obs h_sub (boundaryGivensStep theta N N_obs h_sub u0) =
     totalEnergy u0) ∧
    (0 < generalTransModalFlux theta N N_obs h_sub u0) ∧
    (generalTransModalFlux theta N N_obs h_sub u0 ≤
     phaseObstructionEntropyCeiling R.d_phase κ_mode) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [window_energy_partition_eq_totalEnergy]
    exact boundaryGivensStep_preserves_energy theta N N_obs h_sub u0
  · exact general_non_zero_transmodal_flux theta N N_obs h_sub htheta u0 h_boundary h_hidden_empty
  · have h1 := observableWindowEnergy_le_totalEnergy N N_obs h_sub u0
    have h2 := observableWindowEnergy_le_totalEnergy N N_obs h_sub (boundaryGivensStep theta N N_obs h_sub u0)
    rw [boundaryGivensStep_preserves_energy] at h2
    have h_flux_le_E : generalTransModalFlux theta N N_obs h_sub u0 ≤ totalEnergy u0 := by
      unfold generalTransModalFlux
      rw [abs_le]
      constructor <;> linarith
    have h_ent := (hidden_entropy_bounded_by_phase_obstruction R hκ_mode).2.1
    linarith

#print axioms mcds_generalized_pillar_xxxiv_certificate


end MCDS.SpectralInformationReflexivity

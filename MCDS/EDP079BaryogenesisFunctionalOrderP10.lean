import MCDS.EDP079TopologicalSolitonsAndEtaBP10
import MCDS.EDP079BaryogenesisBridgeP10

/-! # Ordre fonctionnel strict non commutatif de la baryogénèse (EDP 079)

Ce module formalise la machine à états causale en 4 étapes `CosmicBaryoState` :
1. `step1_openWindow` : ouverture hors équilibre (`isOpen := true`) ;
2. `step2_convectiveBias eps` : activation du biais convectif uniquement si `isOpen` ;
3. `step3_asymmetricCompression` : extinction de la branche conjuguée uniquement si `hasConvectiveBias` ;
4. `step4_topologicalFreeze Q f_freeze g_star` : verrouillage topologique et calcul de
   `finalEtaB` uniquement si `antiExtinct`.

Il certifie :
- `canonical_functional_order_produces_baryogenesis` : la chaîne `1 → 2 → 3 → 4` donne `finalEtaB > 0` ;
- `order_inversion_annihilates_baryogenesis` : toute inversion causale annule `finalEtaB` ;
- `bogomolny_lock_after_step4` : après `1 → 2 → 3 → 4`, le soliton `Q ≠ 0` est protégé par Bogomolny.
-/

namespace EDP079

/-- État causal en 4 étapes de la baryogénèse MCDS. -/
structure CosmicBaryoState where
  isOpen : Bool := false
  hasConvectiveBias : Bool := false
  antiExtinct : Bool := false
  isFrozen : Bool := false
  eps_conv : ℝ := 0
  Q_top : ℤ := 0
  finalEtaB : ℝ := 0

def initialCosmicBaryoState : CosmicBaryoState := {}

def step1_openWindow (s : CosmicBaryoState) : CosmicBaryoState :=
  { s with isOpen := true }

def step2_convectiveBias (eps : ℝ) (s : CosmicBaryoState) : CosmicBaryoState :=
  if s.isOpen then { s with hasConvectiveBias := true, eps_conv := eps } else s

def step3_asymmetricCompression (s : CosmicBaryoState) : CosmicBaryoState :=
  if s.hasConvectiveBias then { s with antiExtinct := true } else s

noncomputable def step4_topologicalFreeze
    (Q : ℤ) (f_freeze g_star : ℝ) (s : CosmicBaryoState) : CosmicBaryoState :=
  if s.antiExtinct then
    { s with
      isFrozen := true
      Q_top := Q
      finalEtaB := abInitioEtaB s.eps_conv f_freeze g_star }
  else s

noncomputable def runCanonicalBaryoChain
    (eps : ℝ) (Q : ℤ) (f_freeze g_star : ℝ) : CosmicBaryoState :=
  step4_topologicalFreeze Q f_freeze g_star
    (step3_asymmetricCompression
      (step2_convectiveBias eps
        (step1_openWindow initialCosmicBaryoState)))

theorem canonical_functional_order_produces_baryogenesis
    {eps f_freeze g_star : ℝ} (Q : ℤ)
    (heps : 0 < eps) (hf : 0 < f_freeze) (hg : 0 < g_star) :
    let s_final := runCanonicalBaryoChain eps Q f_freeze g_star
    0 < s_final.finalEtaB ∧ s_final.antiExtinct = true ∧ s_final.isFrozen = true := by
  dsimp [runCanonicalBaryoChain, step1_openWindow, step2_convectiveBias,
    step3_asymmetricCompression, step4_topologicalFreeze, initialCosmicBaryoState]
  refine ⟨abInitioEtaB_pos heps hf hg, rfl, rfl⟩

/-- Toute inversion causale (`step2` avant `step1`, `step3` avant `step2`, ou `step4`
avant `step2` ou `step3`) produit rigoureusement `finalEtaB = 0`. -/
theorem order_inversion_annihilates_baryogenesis
    (eps f_freeze g_star : ℝ) (Q : ℤ) :
    -- (a) step2 avant step1
    (step4_topologicalFreeze Q f_freeze g_star
      (step3_asymmetricCompression
        (step1_openWindow
          (step2_convectiveBias eps initialCosmicBaryoState)))).finalEtaB = 0 ∧
    -- (b) step3 avant step2
    (step4_topologicalFreeze Q f_freeze g_star
      (step2_convectiveBias eps
        (step3_asymmetricCompression
          (step1_openWindow initialCosmicBaryoState)))).finalEtaB = 0 ∧
    -- (c) step4 avant step3
    (step3_asymmetricCompression
      (step4_topologicalFreeze Q f_freeze g_star
        (step2_convectiveBias eps
          (step1_openWindow initialCosmicBaryoState)))).finalEtaB = 0 ∧
    -- (d) step4 avant step2
    (step2_convectiveBias eps
      (step3_asymmetricCompression
        (step4_topologicalFreeze Q f_freeze g_star
          (step1_openWindow initialCosmicBaryoState)))).finalEtaB = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · dsimp [step1_openWindow, step2_convectiveBias, step3_asymmetricCompression,
      step4_topologicalFreeze, initialCosmicBaryoState]

theorem bogomolny_lock_after_step4
    {eps f_freeze g_star E_soliton c_top ell_UV : ℝ} {Q : ℤ}
    (hQ : Q ≠ 0) (hc : 0 < c_top) (hell : 0 < ell_UV)
    (h_bog :
      c_top * |((runCanonicalBaryoChain eps Q f_freeze g_star).Q_top : ℝ)| / ell_UV ≤
        E_soliton) :
    0 < c_top * |((runCanonicalBaryoChain eps Q f_freeze g_star).Q_top : ℝ)| / ell_UV ∧
      0 < E_soliton := by
  exact topological_energy_bogomolny_bound hc hell hQ h_bog

#print axioms canonical_functional_order_produces_baryogenesis
#print axioms order_inversion_annihilates_baryogenesis
#print axioms bogomolny_lock_after_step4

end EDP079

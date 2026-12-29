module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.WeakDual

@[expose] public section

open Filter Topology TopologicalSpace
open scoped InnerProductSpace

namespace EDP079

/-- Every bounded sequence in a separable real Hilbert space has a weakly
convergent subsequence, by sequential Banach–Alaoglu and Riesz representation. -/
theorem edp079P4_weak_subsequence {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    (f : ℕ → H) {R : ℝ} (hb : ∀ n, ‖f n‖ ≤ R) :
    ∃ (s : ℕ → ℕ) (v : H), StrictMono s ∧
      ∀ g : H, Tendsto (fun n => ⟪f (s n), g⟫_ℝ) atTop (𝓝 ⟪v, g⟫_ℝ) := by
  let F (n : ℕ) : WeakDual ℝ H := ((InnerProductSpace.toDual ℝ H) (f n)).toWeakDual
  have hF (n : ℕ) : F n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 R := by
    change dist ((InnerProductSpace.toDual ℝ H) (f n)) 0 ≤ R
    simpa only [dist_zero_right, LinearIsometryEquiv.norm_map] using hb n
  obtain ⟨ℓ, _, s, hs, hlim⟩ := WeakDual.isSeqCompact_closedBall ℝ H 0 R hF
  refine ⟨s, (InnerProductSpace.toDual ℝ H).symm ℓ.toStrongDual, hs, fun g => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact ((WeakDual.eval_continuous g).tendsto ℓ).comp hlim

end EDP079

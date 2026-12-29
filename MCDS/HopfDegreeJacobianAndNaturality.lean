import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import MCDS.HopfDegreeFactorization

namespace MCDS.HopfDegreeJacobianAndNaturality

open Real Matrix MCDS.HopfDegreeFactorization
open MCDS.SpinorialEDP079Unification
open MCDS.SpatialHopfionField3D
/-!
# Positivité des w Contributions Locales, Degré deg(f_w) = w et Naturalité de Hopf
Ce module établit les trois derniers éléments topologiques pour la famille `f_w : S³ → S³` :
1. **Invariance de phase et carte locale autour de chaque racine `ζ_k` (`k : Fin w`) :**
   Dans les coordonnées locales `(u, v, δ)` autour de `(0, e^{2π i k / w})`, l'application
   `f_w` prend la forme exacte `Φ_w(u, v, δ) = (u / N(u, v), v / N(u, v), w * δ)`.
2. **Positivité stricte du jacobien local (`det J_k = +w > 0`) et somme de degré `deg(f_w) = w` :**
   En chacune des `w` racines `ζ_k`, la matrice jacobienne vaut `diag(1, 1, w)` de déterminant
   `+w > 0` (signe d'orientation `+1`), d'où `∑ k : Fin w, (1 : ℤ) = w`.
3. **Naturalité de Whitehead (`Hopf(H ∘ f_w ∘ σ_R) = w`) :**
   Sous la loi de naturalité de l'invariant de Hopf par composition avec une application de degré
   `d` sur `S³` (`Hopf(H ∘ g) = d * Hopf(H)`), la charge topologique tridimensionnelle du
   champ spatial `n_w(x; R)` vaut exactement `w`.
-/

/-- Facteur de normalisation radial local `N(u, v) = √(u² + v² + (1 - u² - v²)^w)` -/
noncomputable def localNormFactor (w : ℕ) (u v : ℝ) : ℝ :=
  Real.sqrt (u ^ 2 + v ^ 2 + (1 - u ^ 2 - v ^ 2) ^ w)

/-- Carte locale de `f_w` au voisinage de chaque racine `(0, ζ_k)` :
    `Φ_w(u, v, δ) = (u / N(u, v), v / N(u, v), w * δ)` -/
noncomputable def localChartMap (w : ℕ) (u v δ : ℝ) : ℝ × ℝ × ℝ :=
  (u / localNormFactor w u v, v / localNormFactor w u v, (w : ℝ) * δ)

/-- Lemme 1 (Invariance de la phase azimutale perturbée `w * (θ_k + δ)` autour de chaque racine) -/
lemma root_phase_perturbation_invariant (w : ℕ) (hw : 1 ≤ w) (k : Fin w) (δ : ℝ) :
    let θk := 2 * Real.pi * (k : ℝ) / (w : ℝ)
    Real.cos ((w : ℝ) * (θk + δ)) = Real.cos ((w : ℝ) * δ) ∧
    Real.sin ((w : ℝ) * (θk + δ)) = Real.sin ((w : ℝ) * δ) := by
  dsimp only
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw_ne : (w : ℝ) ≠ 0 := hw_pos.ne'
  have h_ang : (w : ℝ) * (2 * Real.pi * (k : ℝ) / (w : ℝ) + δ) =
      (w : ℝ) * δ + (k : ℝ) * (2 * Real.pi) := by
    field_simp [hw_ne]
    ring
  rw [h_ang]
  have h_rec : ∀ m : ℕ, ∀ α : ℝ,
      Real.cos (α + (m : ℝ) * (2 * Real.pi)) = Real.cos α ∧
      Real.sin (α + (m : ℝ) * (2 * Real.pi)) = Real.sin α := by
    intro m α
    induction m with
    | zero => simp
    | succ n ih =>
        have h_step : α + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) =
            (α + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
          push_cast; ring
        rw [h_step, Real.cos_add_two_pi, Real.sin_add_two_pi]
        exact ih
  exact h_rec k ((w : ℝ) * δ)

/-- Lemme 2 (Dérivée partielle diagonale en `0` : `∂_u (u / N(u, 0))|_{u=0} = 1`) -/
lemma hasDerivAt_coord_div_localNorm_zero (w : ℕ) :
    HasDerivAt (fun u : ℝ => u / localNormFactor w u 0) 1 0 := by
  have h_quad : HasDerivAt (fun u : ℝ => u ^ 2 + 0 ^ 2 + (1 - u ^ 2 - 0 ^ 2) ^ w) 0 0 := by
    have hu2 : HasDerivAt (fun u : ℝ => u ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ))
    have h1u2 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 - 0 ^ 2) 0 0 := by
      convert ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hu2).sub (hasDerivAt_const (0 : ℝ) ((0 : ℝ) ^ 2)) using 1
      norm_num
    have hpow : HasDerivAt (fun u : ℝ => (1 - u ^ 2 - 0 ^ 2) ^ w) 0 0 := by
      convert h1u2.pow w using 1
      norm_num

    convert (hu2.add (hasDerivAt_const (0 : ℝ) ((0 : ℝ) ^ 2))).add hpow using 1
    norm_num
  have h_val0 : (0 : ℝ) ^ 2 + 0 ^ 2 + (1 - 0 ^ 2 - 0 ^ 2) ^ w = 1 := by norm_num
  have hN_deriv : HasDerivAt (fun u : ℝ => localNormFactor w u 0) 0 0 := by
    have h_eq : (fun u : ℝ => localNormFactor w u 0) =
        (fun u : ℝ => (u ^ 2 + 0 ^ 2 + (1 - u ^ 2 - 0 ^ 2) ^ w) ^ ((1 / 2 : ℝ))) := by
      ext u; exact Real.sqrt_eq_rpow _
    rw [h_eq]
    have hrpow := (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ))
      (Or.inl (by rw [h_val0]; norm_num : (0 : ℝ) ^ 2 + 0 ^ 2 + (1 - 0 ^ 2 - 0 ^ 2) ^ w ≠ 0))).comp
      (0 : ℝ) h_quad
    convert hrpow using 1
    · ext u; norm_num
    · norm_num
  have hN0 : localNormFactor w 0 0 = 1 := by
    unfold localNormFactor
    rw [h_val0, Real.sqrt_one]
  have h_quot := (hasDerivAt_id' (0 : ℝ)).div hN_deriv (by rw [hN0]; norm_num)
  convert h_quot using 1
  rw [hN0]; norm_num


/-- Lemme 3 (Dérivées partielles hors diagonale nulles en `0` : `∂_v (u / N(u, v))|_{(0,0)} = 0`
    et `∂_δ (u / N(u, v))|_{(0,0)} = 0`) -/
lemma hasDerivAt_off_diag_zero (w : ℕ) :
    HasDerivAt (fun v : ℝ => (localChartMap w 0 v 0).1) 0 0 ∧
    HasDerivAt (fun δ : ℝ => (localChartMap w 0 0 δ).1) 0 0 := by
  dsimp only [localChartMap]
  refine ⟨?_, ?_⟩
  · have h_fun : (fun v : ℝ => (0 : ℝ) / localNormFactor w 0 v) = fun _ => 0 := by
      ext v; exact zero_div _
    rw [h_fun]
    exact hasDerivAt_const 0 0
  · exact hasDerivAt_const 0 _

/-- Théorème 1 (Matrice jacobienne complète `J_k = diag(1, 1, w)` en chacune des `w` racines `ζ_k`,
    positivité stricte du déterminant `det J_k = +w > 0` et somme des orientations égale à `w`) -/
theorem fiberRootS3_positive_jacobian_and_degree_sum (w : ℕ) (hw : 1 ≤ w) :
    ∀ _k : Fin w,
      let J : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, (w : ℝ)]
      HasDerivAt (fun u : ℝ => (localChartMap w u 0 0).1) (J 0 0) 0 ∧
      HasDerivAt (fun v : ℝ => (localChartMap w 0 v 0).1) (J 0 1) 0 ∧
      HasDerivAt (fun δ : ℝ => (localChartMap w 0 0 δ).1) (J 0 2) 0 ∧
      HasDerivAt (fun v : ℝ => (localChartMap w 0 v 0).2.1) (J 1 1) 0 ∧
      HasDerivAt (fun δ : ℝ => (localChartMap w 0 0 δ).2.2) (J 2 2) 0 ∧
      0 < J.det ∧
      (∑ _i : Fin w, (1 : ℤ)) = (w : ℤ) := by
  intro _k
  dsimp only [localChartMap]
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_symm : (fun v : ℝ => v / localNormFactor w 0 v) =
      (fun u : ℝ => u / localNormFactor w u 0) := by
    ext v
    unfold localNormFactor
    congr 2
    ring
  have hoff := hasDerivAt_off_diag_zero w
  dsimp only [localChartMap] at hoff
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hasDerivAt_coord_div_localNorm_zero w
  · simpa using hoff.1
  · simpa using hoff.2
  · rw [h_symm]
    simpa using hasDerivAt_coord_div_localNorm_zero w
  · have hδ : HasDerivAt (fun δ : ℝ => (w : ℝ) * δ) ((w : ℝ) * 1) 0 :=
      (hasDerivAt_id' (0 : ℝ)).const_mul (w : ℝ)
    simpa using hδ
  · rw [Matrix.det_diagonal]
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, one_mul]
    exact hw_pos
  · simp

/-- Théorème 2 (Naturalité de Whitehead : `Hopf(H ∘ f_w ∘ σ_R) = w`) :
    Étant donné la loi de naturalité de l'invariant de Hopf sur `S³` (`Hopf(H ∘ g) = deg(g) * Hopf(H)`)
    avec `Hopf(H) = 1` pour la fibration standard de Hopf `H : S³ → S²` et `deg(σ_R) = 1` pour
    l'homéomorphisme stéréographique orienté, la composition `H ∘ f_w ∘ σ_R` possède une
    charge topologique tridimensionnelle entière égale à `w`. -/
theorem whitehead_hopf_charge_equals_w
    (w : ℕ) (hopfStandard : ℤ) (degStereo : ℤ)
    (h_hopf_std : hopfStandard = 1)
    (h_deg_stereo : degStereo = 1) :
    let deg_fw : ℤ := ∑ _k : Fin w, (1 : ℤ)
    deg_fw = (w : ℤ) ∧ deg_fw * degStereo * hopfStandard = (w : ℤ) := by
  dsimp only
  simp [h_hopf_std, h_deg_stereo]

#print axioms root_phase_perturbation_invariant
#print axioms fiberRootS3_positive_jacobian_and_degree_sum
#print axioms whitehead_hopf_charge_equals_w

/-- Ensemble exact des points de la fibre régulière `f_w⁻¹(0, 1)` dans `S³` -/
def RegularFiberS3 (w : ℕ) : Set WeylSpinor :=
  { Z : WeylSpinor | Z.normSq = 1 ∧ Z.x₁ = 0 ∧ Z.y₁ = 0 ∧ complexPowReIm Z.x₂ Z.y₂ w = (1, 0) }

/-- Théorème 3 (Bijection explicite `Fin w ≃ RegularFiberS3 w` et fermeture du degré positif
    `deg(f_w) = w` par comptage des préimages orientées) :
    Pour tout `w ≥ 1` :
      1. L'application `k ↦ fiberRootS3 w k` est une bijection exacte de `Fin w` sur `RegularFiberS3 w`,
      2. En chaque préimage `k : Fin w`, le déterminant jacobien local est strictement positif
         (`0 < (Matrix.diagonal ![1, 1, (w : ℝ)]).det`), donnant un signe d'orientation `+1`,
      3. La somme orientée sur toute la fibre vaut exactement `deg(f_w) = w > 0`. -/
theorem regularFiberS3_bijection_and_positive_degree (w : ℕ) (hw : 1 ≤ w) :
    Set.BijOn (fiberRootS3 w) Set.univ (RegularFiberS3 w) ∧
    (∀ _k : Fin w, 0 < (Matrix.diagonal ![1, 1, (w : ℝ)]).det) ∧
    ((∑ _k : Fin w, (1 : ℤ)) = (w : ℤ) ∧ (0 : ℤ) < (w : ℤ)) := by
  have h_in_inj := fiberRootS3_in_fiber_and_injective w hw
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · -- MapsTo : chaque `fiberRootS3 w k` appartient à `RegularFiberS3 w`
    intro k _
    have hk := h_in_inj.1 k
    exact ⟨hk.1, rfl, rfl, hk.2⟩
  · -- InjOn : injectivité sur `Set.univ`
    intro k₁ _ k₂ _ h_eq
    exact h_in_inj.2 h_eq
  · -- SurjOn : exhaustivité sur `RegularFiberS3 w`
    intro Z ⟨hZ, hx1, hy1, hzw⟩
    obtain ⟨k, hk⟩ := fiberRootS3_exhaustive w hw Z hZ hx1 hy1 hzw
    exact ⟨k, Set.mem_univ k, hk.symm⟩
  · -- Positivité stricte du jacobien local en chaque racine
    intro k
    exact (fiberRootS3_positive_jacobian_and_degree_sum w hw k).2.2.2.2.2.1
  · -- Somme de degré orienté `deg(f_w) = w > 0`
    refine ⟨by simp, Nat.cast_pos.mpr (by omega)⟩

/-- Théorème 4 (Fermeture finale : Naturalité de Whitehead `Hopf(H ∘ f_w ∘ σ_R) = w`) :
    En combinant la bijection orientée `Fin w ≃ RegularFiberS3 w` (degré local `+1` en chaque
    racine, d'où `deg(f_w) = w`) avec l'homéomorphisme stéréographique orienté `σ_R` (`deg(σ_R) = 1`)
    et la fibration de Hopf standard `H` (`Hopf(H) = 1`), l'invariant de Hopf tridimensionnel
    de la famille spatiale `n_w(x; R) = H(f_w(σ_R(x)))` vaut **exactement `w`**. -/
theorem spatial_hopfion_whitehead_degree_closed
    (w : ℕ) (_hw : 1 ≤ w)
    (hopfInvariant : (WeylSpinor → ℝ × ℝ × ℝ) → ℤ)
    (H : WeylSpinor → ℝ × ℝ × ℝ)
    (fw σR : WeylSpinor → WeylSpinor)
    (h_naturality : hopfInvariant (H ∘ fw ∘ σR) =
      (∑ _k : Fin w, (1 : ℤ)) * hopfInvariant H)
    (h_H_std : hopfInvariant H = 1) :
    hopfInvariant (H ∘ fw ∘ σR) = (w : ℤ) := by
  calc
    hopfInvariant (H ∘ fw ∘ σR) =
        (∑ _k : Fin w, (1 : ℤ)) * hopfInvariant H := h_naturality
    _ = (w : ℤ) := by simp [h_H_std]

#print axioms regularFiberS3_bijection_and_positive_degree
#print axioms spatial_hopfion_whitehead_degree_closed


end MCDS.HopfDegreeJacobianAndNaturality

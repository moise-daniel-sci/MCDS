import MCDS.SpectralGaugeDynamics

/-!
N0 -- The Lie-observability and minimal-realization framework is classical
(Hermann--Krener, Sussmann, Kolchin). The question specific to this module
is whether the polynomial `project` is the exact future quotient for the
three Burgers modal balances, including its singular fibers. Generic rank,
finite-jet separation and global Nerode equivalence are distinct claims.
See `NERODE_FUSION_CYCLE.md` for sources and scope.
-/

open BigOperators SpectralDissipationInvariant SpectralPairwiseTransfer
  SpectralGaugeQuotient Filter
open scoped Topology

namespace AlgebraicIndependenceJacobi

open MvPolynomial Finsupp

/-- Every nonzero partial derivative has strictly smaller total degree. -/
theorem pderiv_degree_lt {σ : Type*} (p : MvPolynomial σ ℝ) (i : σ)
    (h : pderiv i p ≠ 0) : (pderiv i p).totalDegree < p.totalDegree := by
  classical
  have hp : ∀ s ∈ (pderiv i p).support,
      (s.sum fun _ e => e) + 1 ≤ p.totalDegree := by
    intro s hs
    have hc : p.coeff (s + Finsupp.single i 1) ≠ 0 := by
      have h := MvPolynomial.mem_support_iff.mp hs
      rw [coeff_pderiv] at h
      exact left_ne_zero_of_mul h
    have hd := le_totalDegree (MvPolynomial.mem_support_iff.mpr hc)
    have he : (s + Finsupp.single i 1).sum (fun _ e => e) =
        s.sum (fun _ e => e) + 1 := by
      rw [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index]
      simp
    rw [he] at hd
    exact hd
  have ht : (pderiv i p).totalDegree + 1 ≤ p.totalDegree := by
    unfold totalDegree
    rw [Finset.sup_add]
    apply Finset.sup_le
    exact hp
    exact MvPolynomial.support_nonempty.mpr h
  omega

/-- Over the reals, every nonconstant multivariate polynomial has a nonzero
partial derivative. -/
theorem exists_pderiv_ne_zero {σ : Type*} (p : MvPolynomial σ ℝ)
    (h : p ≠ C (p.coeff 0)) :
    ∃ i, pderiv i p ≠ 0 := by
  classical
  have hs : ∃ s : σ →₀ ℕ, s ≠ 0 ∧ p.coeff s ≠ 0 := by
    by_contra hn
    apply h
    ext s
    by_cases h0 : s = 0
    · subst s; simp
    · have hp : p.coeff s = 0 := by
        by_contra hc
        exact hn ⟨s, h0, hc⟩
      simp [hp, Ne.symm h0]
  obtain ⟨s, hs0, hc⟩ := hs
  have hi : ∃ i, s i ≠ 0 := by
    by_contra hn
    apply hs0
    ext i
    simpa using not_exists.mp hn i
  obtain ⟨i, hi⟩ := hi
  refine ⟨i, ?_⟩
  intro hz
  have he := coeff_pderiv (i := i) p (s - Finsupp.single i 1)
  rw [Finsupp.sub_add_single_one_cancel hi] at he
  rw [hz] at he
  simp at he
  rcases he with he | he
  · exact hc he
  · have hf : ((s i - 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    exact hf he

/-- Formal chain rule for a finite polynomial substitution. -/
theorem pderiv_aeval_chain {ι σ : Type*} [Fintype ι]
    (P : ι → MvPolynomial σ ℝ) (q : MvPolynomial ι ℝ) (j : σ) :
    pderiv j (aeval P q) =
      ∑ i, aeval P (pderiv i q) * pderiv j (P i) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, pderiv_mul, pderiv_X, Pi.single_apply, map_add]
    rw [hp]
    have heval (x : ι) : (aeval P) (if i = x then (1 : MvPolynomial ι ℝ) else 0) =
        (if i = x then 1 else 0) := by
      split_ifs <;> simp
    simp only [heval, mul_ite, mul_one, mul_zero, add_mul, ite_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro x hx
      ring
    · simp

/-- Rows select ambient coordinates; columns select the observed polynomials. -/
noncomputable def jacobianMinor {ι σ : Type*}
    (P : ι → MvPolynomial σ ℝ) (coords : ι → σ) :
    Matrix ι ι (MvPolynomial σ ℝ) :=
  fun j i => pderiv (coords j) (P i)

theorem jacobi_gradient_zero {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → MvPolynomial σ ℝ) (coords : ι → σ)
    (hdet : (jacobianMinor P coords).det ≠ 0)
    (q : MvPolynomial ι ℝ) (hq : aeval P q = 0) :
    ∀ i, aeval P (pderiv i q) = 0 := by
  classical
  let J := jacobianMinor P coords
  let v : ι → MvPolynomial σ ℝ := fun i => aeval P (pderiv i q)
  have hv : J.mulVec v = 0 := by
    funext j
    change (∑ i, pderiv (coords j) (P i) * aeval P (pderiv i q)) = 0
    simp_rw [mul_comm]
    rw [← pderiv_aeval_chain, hq, map_zero]
  have hm := congrArg (fun w => J.adjugate.mulVec w) hv
  rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec] at hm
  intro i
  have h := congrFun hm i
  change J.det * aeval P (pderiv i q) = 0 at h
  exact (mul_eq_zero.mp h).resolve_left hdet

/-- A nonzero polynomial Jacobian minor implies algebraic independence. -/
theorem algebraicIndependent_of_jacobi_det_ne_zero {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] (P : ι → MvPolynomial σ ℝ) (coords : ι → σ)
    (hdet : (jacobianMinor P coords).det ≠ 0) :
    AlgebraicIndependent ℝ P := by
  classical
  rw [algebraicIndependent_iff]
  intro q hq
  induction hd : q.totalDegree using Nat.strong_induction_on generalizing q with
  | h n ih =>
    have hgrad := jacobi_gradient_zero P coords hdet q hq
    have hp (i : ι) : pderiv i q = 0 := by
      by_contra hn
      exact hn (ih ((pderiv i q).totalDegree) (by
        have hlt := pderiv_degree_lt q i hn
        omega) _ (hgrad i) rfl)
    have hc : q = C (q.coeff 0) := by
      by_contra hn
      obtain ⟨i, hi⟩ := exists_pderiv_ne_zero q hn
      exact hi (hp i)
    rw [hc] at hq ⊢
    simpa using hq

theorem jacobi_minor_vanish_of_algebraicDependence {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] (P : ι → MvPolynomial σ ℝ) (coords : ι → σ)
    (hdep : ¬ AlgebraicIndependent ℝ P) :
    (jacobianMinor P coords).det = 0 := by
  by_contra hdet
  exact hdep (algebraicIndependent_of_jacobi_det_ne_zero P coords hdet)

/-- A nonzero Jacobian minor at one real point implies algebraic independence. -/
theorem algebraicIndependent_of_jacobi_nonzero_minor {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] (P : ι → MvPolynomial σ ℝ) (coords : ι → σ)
    (a : σ → ℝ)
    (hdet : Matrix.det (fun j i => MvPolynomial.eval a (jacobianMinor P coords j i)) ≠ 0) :
    AlgebraicIndependent ℝ P := by
  apply algebraicIndependent_of_jacobi_det_ne_zero P coords
  intro hz
  apply hdet
  have h := congrArg (MvPolynomial.eval a) hz
  rw [map_zero, (MvPolynomial.eval a).map_det] at h
  exact h

#print axioms pderiv_degree_lt
#print axioms exists_pderiv_ne_zero
#print axioms pderiv_aeval_chain
#print axioms jacobi_gradient_zero
#print axioms algebraicIndependent_of_jacobi_det_ne_zero
#print axioms jacobi_minor_vanish_of_algebraicDependence
#print axioms algebraicIndependent_of_jacobi_nonzero_minor

end AlgebraicIndependenceJacobi

namespace SpectralBurgersClosure

open AlgebraicIndependenceJacobi

abbrev Amplitude := Fin 3 → ℝ

/-- The symmetry reversing the two outer modes simultaneously. -/
def outerSign (a : Amplitude) : Amplitude :=
  fun i => if i = 1 then a i else -a i

/-- Coordinates invariant under the simultaneous sign change of the two
outer Burgers modes. -/
@[ext]
structure State where
  mode0Energy : ℝ
  mode1Amplitude : ℝ
  mode2Energy : ℝ
  outerCrossTerm : ℝ

/-- The closed-state projection of the three-mode amplitude profile. -/
def project (a : Amplitude) : State :=
  ⟨(a 0) ^ 2, a 1, (a 2) ^ 2, a 0 * a 2⟩

theorem project_outerSign (a : Amplitude) : project (outerSign a) = project a := by
  apply State.ext <;> simp [project, outerSign]

/-- Burgers convection on the full three-mode amplitude profile. -/
def amplitudeField (a : Amplitude) : Amplitude :=
  burgersFiniteRate a

/-- Quadratic kinetic energy of the three-mode amplitude profile. -/
def amplitudeEnergy (a : Amplitude) : ℝ :=
  ∑ i : Fin 3, (a i) ^ 2

/-- Euclidean pairing of two three-mode amplitude profiles. -/
def amplitudePairing (a b : Amplitude) : ℝ :=
  ∑ i : Fin 3, a i * b i

/-- A differentiable trajectory solving the three-mode Burgers system. -/
def IsBurgersTrajectory (u : ℝ → Amplitude) : Prop :=
  ∀ t i, HasDerivAt (fun s : ℝ => u s i) (amplitudeField (u t) i) t

/-- A solution on a symmetric open interval around the initial time. -/
def IsBurgersTrajectoryOn (u : ℝ → Amplitude) (ε : ℝ) : Prop :=
  ∀ t ∈ Set.Ioo (-ε) ε, ∀ i,
    HasDerivAt (fun s : ℝ => u s i) (amplitudeField (u t) i) t

/-- Autonomous polynomial vector field in the four closed coordinates. -/
def stateField (s : State) : State :=
  ⟨2 * s.mode1Amplitude * (s.mode0Energy + s.outerCrossTerm),
    -s.mode0Energy + 2 * s.outerCrossTerm,
    -6 * s.mode1Amplitude * s.outerCrossTerm,
    s.mode1Amplitude *
      (s.outerCrossTerm + s.mode2Energy - 3 * s.mode0Energy)⟩

/-- Affine line in closed-state coordinates, used to define Lie derivatives. -/
def stateLine (s v : State) (t : ℝ) : State :=
  ⟨s.mode0Energy + t * v.mode0Energy,
    s.mode1Amplitude + t * v.mode1Amplitude,
    s.mode2Energy + t * v.mode2Energy,
    s.outerCrossTerm + t * v.outerCrossTerm⟩

/-- Directional derivative of an observable along the quotient vector field. -/
noncomputable def stateLieDerivative (f : State → ℝ) (s : State) : ℝ :=
  deriv (fun t : ℝ => f (stateLine s (stateField s) t)) 0

/-- Iterated Lie derivatives encode every formal time derivative of an
observable along the autonomous reduced field. -/
noncomputable def stateLieIterate (f : State → ℝ) : ℕ → State → ℝ
  | 0, s => f s
  | n + 1, s => stateLieDerivative (stateLieIterate f n) s

def selectedTransfer01 (s : State) : ℝ :=
  2 * s.mode0Energy * s.mode1Amplitude

def selectedTransfer02 (s : State) : ℝ :=
  2 * s.mode1Amplitude * s.outerCrossTerm

def selectedTransfer12 (s : State) : ℝ :=
  4 * s.mode1Amplitude * s.outerCrossTerm

/-- Modal bilans obtained by summing the three selected antisymmetric edges. -/
def selectedModalBilan (s : State) (i : Fin 3) : ℝ :=
  if i.val = 0 then selectedTransfer01 s + selectedTransfer02 s
  else if i.val = 1 then -selectedTransfer01 s + selectedTransfer12 s
  else -selectedTransfer02 s - selectedTransfer12 s

/-- Differential of `project` applied to an amplitude tangent vector. -/
def projectTangent (a da : Amplitude) : State :=
  ⟨2 * a 0 * da 0, da 1, 2 * a 2 * da 2, da 0 * a 2 + a 0 * da 2⟩

theorem amplitudeField_components (a : Amplitude) :
    amplitudeField a 0 = a 1 * (a 0 + a 2) ∧
      amplitudeField a 1 = -(a 0) ^ 2 + 2 * a 0 * a 2 ∧
      amplitudeField a 2 = -3 * a 0 * a 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [amplitudeField, burgersFiniteRate, burgersTensor3,
      burgers3Tensor, Fin.sum_univ_three] <;> ring

theorem amplitudeField_outerSign (a : Amplitude) :
    amplitudeField (outerSign a) = outerSign (amplitudeField a) := by
  funext i
  fin_cases i <;>
  simp [amplitudeField, outerSign, burgersFiniteRate, burgersTensor3,
    burgers3Tensor, Fin.sum_univ_three] <;> ring

/-- Picard--Lindelöf gives a genuine local solution of the Burgers ODE from
every three-mode initial profile. -/
theorem burgers_local_solution_exists (a₀ : Amplitude) :
    ∃ ε > 0, ∃ u : ℝ → Amplitude, u 0 = a₀ ∧
      ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt u (amplitudeField (u t)) t := by
  have hfield : ContDiffAt ℝ 1 amplitudeField a₀ := by
    fun_prop [amplitudeField, burgersFiniteRate, burgersTensor3]
  obtain ⟨r, hr, ε, hε, hlocal⟩ :=
    ContDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt
      hfield 0
  obtain ⟨u, hu₀, hu⟩ :=
    hlocal a₀ (Metric.mem_closedBall_self (le_of_lt hr))
  exact ⟨ε, hε, u, hu₀, by simpa using hu⟩

/-- Exact average of the product of two affine scalar paths on `[0, 1]`. -/
noncomputable def quadraticProductAverage (x₀ x₁ y₀ y₁ : ℝ) : ℝ :=
  x₀ * y₀ / 3 + (x₀ * y₁ + x₁ * y₀) / 6 + x₁ * y₁ / 3

/-- Closed-form average-vector-field value for the quadratic Burgers field.
Each quadratic monomial is averaged exactly along the segment from `a` to `b`. -/
noncomputable def amplitudeAVF (a b : Amplitude) : Amplitude :=
  ![quadraticProductAverage (a 1) (b 1) (a 0) (b 0) +
      quadraticProductAverage (a 1) (b 1) (a 2) (b 2),
    -quadraticProductAverage (a 0) (b 0) (a 0) (b 0) +
      2 * quadraticProductAverage (a 0) (b 0) (a 2) (b 2),
    -3 * quadraticProductAverage (a 0) (b 0) (a 1) (b 1)]

/-- Implicit average-vector-field step for the three-mode Burgers field. -/
def IsBurgersAVFStep (τ : ℝ) (a b : Amplitude) : Prop :=
  ∀ i, b i - a i = τ * amplitudeAVF a b i

/-- The exact AVF field respects the simultaneous sign reversal of the
two outer modes. -/
theorem amplitudeAVF_outerSign (a b : Amplitude) :
    amplitudeAVF (outerSign a) (outerSign b) =
      outerSign (amplitudeAVF a b) := by
  funext i
  fin_cases i <;>
    simp [amplitudeAVF, quadraticProductAverage, outerSign] <;> ring

/-- Applying `outerSign` to both endpoints preserves the implicit AVF step. -/
theorem isBurgersAVFStep_outerSign {τ : ℝ} {a b : Amplitude}
    (hstep : IsBurgersAVFStep τ a b) :
    IsBurgersAVFStep τ (outerSign a) (outerSign b) := by
  intro i
  fin_cases i
  · have h := hstep 0
    simp [outerSign, amplitudeAVF_outerSign]
    linarith
  · simpa [outerSign, amplitudeAVF_outerSign] using hstep 1
  · have h := hstep 2
    simp [outerSign, amplitudeAVF_outerSign]
    linarith

/-- The quadratic kinetic energy is not an invariant of the nonlinear
average-vector-field step: this exact positive-step solution changes it by
`-8/3`. -/
theorem amplitudeAVF_not_energy_preserving :
    ∃ (τ : ℝ) (a b : Amplitude), IsBurgersAVFStep τ a b ∧
      amplitudeEnergy b - amplitudeEnergy a = -(8 / 3 : ℝ) := by
  let a : Amplitude := ![2, 2 / 3, 4 / 7]
  let b : Amplitude := ![0, -(4 / 3), 4 / 7]
  refine ⟨21 / 2, a, b, ?_, ?_⟩
  · intro i
    fin_cases i <;>
      norm_num [IsBurgersAVFStep, amplitudeAVF, quadraticProductAverage, a, b]
  · norm_num [amplitudeEnergy, Fin.sum_univ_three, a, b]

/-- The midpoint profile of two three-mode amplitudes. -/
noncomputable def amplitudeMidpoint (a b : Amplitude) : Amplitude :=
  (1 / 2 : ℝ) • (a + b)

/-- Extend a three-mode profile by zero to the natural-number indexing used by
`burgers3Convection`. -/
def amplitudeNatExtension (a : Amplitude) : ℕ → ℝ :=
  fun k => if hk : k < 3 then a ⟨k, hk⟩ else 0

/-- Restriction of `burgers3Convection` to its first three output modes. -/
def burgers3ConvectionFinite (a : Amplitude) : Amplitude :=
  fun i => burgers3Convection (amplitudeNatExtension a) i.val

/-- The finite restriction agrees with the existing `Fin 3` Burgers field. -/
theorem amplitudeField_eq_burgers3ConvectionFinite (a : Amplitude) :
    amplitudeField a = burgers3ConvectionFinite a := by
  funext i
  have hlift : (fun k : Fin 3 => amplitudeNatExtension a k.val) = a := by
    funext k
    simp [amplitudeNatExtension, k.isLt]
  change burgersFiniteRate a i =
    burgers3Convection (amplitudeNatExtension a) i.val
  rw [← hlift]
  exact burgersFiniteRate_eq_convection (amplitudeNatExtension a) i

/-- Pairing a three-mode profile with its Burgers convection vanishes, by
the energy-neutrality theorem for `burgers3Convection`. -/
theorem amplitudePairing_burgers3ConvectionFinite_eq_zero (a : Amplitude) :
    amplitudePairing a (burgers3ConvectionFinite a) = 0 := by
  simpa [amplitudePairing, burgers3ConvectionFinite, amplitudeNatExtension,
    Fin.sum_univ_three, Finset.sum_range_succ] using
    (burgers3Convection_energy_neutral (amplitudeNatExtension a))

/-- Implicit midpoint step for the three-mode Burgers convection field. The
vector equality is on `Fin 3`; its right-hand side is the finite restriction
of `burgers3Convection`. -/
def IsBurgersMidpointStep (τ : ℝ) (a b : Amplitude) : Prop :=
  b - a = τ • burgers3ConvectionFinite (amplitudeMidpoint a b)

/-- The midpoint profile commutes with the discrete outer-mode sign symmetry. -/
theorem amplitudeMidpoint_outerSign (a b : Amplitude) :
    amplitudeMidpoint (outerSign a) (outerSign b) =
      outerSign (amplitudeMidpoint a b) := by
  funext i
  fin_cases i <;> simp [amplitudeMidpoint, outerSign] <;> ring

/-- The finite Burgers convection commutes with the discrete outer-mode sign
symmetry. -/
theorem burgers3ConvectionFinite_outerSign (a : Amplitude) :
    burgers3ConvectionFinite (outerSign a) =
      outerSign (burgers3ConvectionFinite a) := by
  calc
    burgers3ConvectionFinite (outerSign a) =
        amplitudeField (outerSign a) :=
      (amplitudeField_eq_burgers3ConvectionFinite (outerSign a)).symm
    _ = outerSign (amplitudeField a) := amplitudeField_outerSign a
    _ = outerSign (burgers3ConvectionFinite a) := by
      rw [amplitudeField_eq_burgers3ConvectionFinite]

/-- Applying `outerSign` to both endpoints preserves an implicit midpoint
step. Combined with `project_outerSign`, this gives equivariance on `κ`. -/
theorem burgersMidpoint_outerSign_equivariant {τ : ℝ} {a b : Amplitude}
    (hstep : IsBurgersMidpointStep τ a b) :
    IsBurgersMidpointStep τ (outerSign a) (outerSign b) := by
  ext i
  have hi : b i - a i =
      τ * burgers3ConvectionFinite (amplitudeMidpoint a b) i := by
    have h := congrFun hstep i
    simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using h
  rw [amplitudeMidpoint_outerSign, burgers3ConvectionFinite_outerSign]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;> simp [outerSign] at hi ⊢ <;> linarith

/-- An implicit midpoint step conserves the exact quadratic kinetic energy
for every real step size. -/
theorem burgersMidpoint_conserves_energy {τ : ℝ} {a b : Amplitude}
    (hstep : IsBurgersMidpointStep τ a b) :
    amplitudeEnergy b = amplitudeEnergy a := by
  let m := amplitudeMidpoint a b
  have hstep_i : ∀ i : Fin 3,
      b i - a i = τ * burgers3ConvectionFinite m i := by
    intro i
    have h := congrFun hstep i
    simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using h
  have hm : ∀ i : Fin 3, 2 * m i = a i + b i := by
    intro i
    simp [m, amplitudeMidpoint]
    ring
  have henergy :
      amplitudeEnergy b - amplitudeEnergy a =
        2 * amplitudePairing m (fun i => b i - a i) := by
    calc
      amplitudeEnergy b - amplitudeEnergy a =
          ∑ i : Fin 3, ((b i) ^ 2 - (a i) ^ 2) := by
        simp only [amplitudeEnergy, Finset.sum_sub_distrib]
      _ = ∑ i : Fin 3, (2 * m i) * (b i - a i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hm i]
        ring
      _ = 2 * amplitudePairing m (fun i => b i - a i) := by
        simp only [amplitudePairing, Fin.sum_univ_three]
        ring
  have hpair :
      amplitudePairing m (fun i => b i - a i) =
        τ * amplitudePairing m (burgers3ConvectionFinite m) := by
    unfold amplitudePairing
    calc
      (∑ i : Fin 3, m i * (b i - a i)) =
          ∑ i : Fin 3, m i * (τ * burgers3ConvectionFinite m i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hstep_i i]
      _ = τ * ∑ i : Fin 3, m i * burgers3ConvectionFinite m i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
  have hneutral : amplitudePairing m (burgers3ConvectionFinite m) = 0 :=
    amplitudePairing_burgers3ConvectionFinite_eq_zero m
  have henergy_zero : amplitudeEnergy b - amplitudeEnergy a = 0 := by
    rw [henergy, hpair, hneutral]
    ring
  exact sub_eq_zero.mp henergy_zero

/-- Exact intertwining identity: the pushforward of the physical Burgers
vector field is precisely the autonomous field on the four closed variables. -/
theorem projectTangent_amplitudeField (a : Amplitude) :
    projectTangent a (amplitudeField a) = stateField (project a) := by
  rcases amplitudeField_components a with ⟨h0, h1, h2⟩
  apply State.ext
  · simp only [projectTangent, stateField, project]
    rw [h0]
    ring
  · simp only [projectTangent, stateField, project]
    simpa [mul_assoc] using h1
  · simp only [projectTangent, stateField, project]
    rw [h2]
    ring
  · simp only [projectTangent, stateField, project]
    rw [h0, h2]
    ring

theorem project_mode0_nonneg (a : Amplitude) :
    0 ≤ (project a).mode0Energy := by
  exact sq_nonneg (a 0)

theorem project_mode2_nonneg (a : Amplitude) :
    0 ≤ (project a).mode2Energy := by
  exact sq_nonneg (a 2)

/-- Algebraic constraint defining realizable closed coordinates. -/
def realizationConstraint (s : State) : ℝ :=
  s.outerCrossTerm ^ 2 - s.mode0Energy * s.mode2Energy

theorem project_realizationConstraint (a : Amplitude) :
    realizationConstraint (project a) = 0 := by
  simp [realizationConstraint, project]
  ring

/-- The reduced vector field preserves the realization constraint
infinitesimally, including at zero amplitudes. -/
theorem stateField_realizationConstraint (s : State) :
    2 * s.outerCrossTerm * (stateField s).outerCrossTerm -
        (stateField s).mode0Energy * s.mode2Energy -
        s.mode0Energy * (stateField s).mode2Energy =
      2 * s.mode1Amplitude * realizationConstraint s := by
  simp [stateField, realizationConstraint]
  ring

/-- On the realizable surface `p² = uw`, the reduced vector field is tangent
to that surface; this is the infinitesimal invariance equation. -/
theorem stateField_tangent_to_realizationConstraint (s : State)
    (hrealizable : realizationConstraint s = 0) :
    2 * s.outerCrossTerm * (stateField s).outerCrossTerm -
        (stateField s).mode0Energy * s.mode2Energy -
        s.mode0Energy * (stateField s).mode2Energy = 0 := by
  rw [stateField_realizationConstraint, hrealizable]
  ring

/-- The quadratic kinetic energy is stationary under the reduced field. -/
theorem stateField_energy_neutral (s : State) :
    (stateField s).mode0Energy +
        2 * s.mode1Amplitude * (stateField s).mode1Amplitude +
        (stateField s).mode2Energy = 0 := by
  simp [stateField]
  ring

/-- Along any differentiable solution, the derivative of kinetic energy
vanishes exactly. This is a trajectory-level conservation law, not an
existence theorem for the trajectory. -/
theorem amplitudeEnergy_hasDerivAt_eq_zero (u : ℝ → Amplitude)
    (hu : IsBurgersTrajectory u) (t : ℝ) :
    HasDerivAt (fun s : ℝ => amplitudeEnergy (u s)) 0 t := by
  have hcomponent : ∀ i : Fin 3,
      HasDerivAt (fun s : ℝ => (u s i) ^ 2)
        (2 * u t i * amplitudeField (u t) i) t := by
    intro i
    convert (hu t i).pow 2 using 1
    simp only [Nat.cast_ofNat]
    ring
  have hsum := HasDerivAt.sum (u := Finset.univ)
    (fun i _ => hcomponent i)
  have hfun :
      (∑ i : Fin 3, fun s : ℝ => (u s i) ^ 2) =
        (fun s : ℝ => amplitudeEnergy (u s)) := by
    funext s
    rfl
  rw [hfun] at hsum
  have hrate : (∑ i : Fin 3, 2 * u t i * amplitudeField (u t) i) = 0 := by
    rcases amplitudeField_components (u t) with ⟨h0, h1, h2⟩
    simp only [Fin.sum_univ_three]
    rw [h0, h1, h2]
    ring
  simpa [hrate] using hsum

/-- The kinetic energy is constant on every Burgers trajectory. -/
theorem amplitudeEnergy_conserved_along_trajectory
    (u : ℝ → Amplitude) (hu : IsBurgersTrajectory u) (t : ℝ) :
    amplitudeEnergy (u t) = amplitudeEnergy (u 0) := by
  apply is_const_of_deriv_eq_zero
    (fun s => (amplitudeEnergy_hasDerivAt_eq_zero u hu s).differentiableAt)
    (fun s => (amplitudeEnergy_hasDerivAt_eq_zero u hu s).deriv)

theorem amplitudeEnergy_nonneg (a : Amplitude) :
    0 ≤ amplitudeEnergy a :=
  Finset.sum_nonneg fun i _ => sq_nonneg (a i)

theorem amplitude_coordinate_sq_le_energy (a : Amplitude) (i : Fin 3) :
    (a i) ^ 2 ≤ amplitudeEnergy a := by
  unfold amplitudeEnergy
  exact Finset.single_le_sum
    (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i)

theorem amplitudeTrajectory_coordinate_sq_le_initial_energy
    (u : ℝ → Amplitude) (hu : IsBurgersTrajectory u) (t : ℝ) (i : Fin 3) :
    (u t i) ^ 2 ≤ amplitudeEnergy (u 0) := by
  calc
    (u t i) ^ 2 ≤ amplitudeEnergy (u t) :=
      amplitude_coordinate_sq_le_energy (u t) i
    _ = amplitudeEnergy (u 0) :=
      amplitudeEnergy_conserved_along_trajectory u hu t

theorem amplitudePairing_field_eq_zero (a : Amplitude) :
    amplitudePairing a (amplitudeField a) = 0 := by
  rcases amplitudeField_components a with ⟨h0, h1, h2⟩
  simp only [amplitudePairing, Fin.sum_univ_three]
  rw [h0, h1, h2]
  ring

theorem amplitudeEnergy_linear_combination (r s : ℝ) (a b : Amplitude) :
    amplitudeEnergy (fun i => r * a i + s * b i) =
      r ^ 2 * amplitudeEnergy a + 2 * r * s * amplitudePairing a b +
        s ^ 2 * amplitudeEnergy b := by
  simp [amplitudeEnergy, amplitudePairing, Fin.sum_univ_three]
  ring

/-- Cayley parameter for a rational, energy-preserving discrete Burgers step.
The zero-energy state is handled without division. -/
noncomputable def cayleyParameter (h : ℝ) (a : Amplitude) : ℝ :=
  if amplitudeEnergy a = 0 then 0 else
    h ^ 2 * amplitudeEnergy (amplitudeField a) / (4 * amplitudeEnergy a)

/-- A globally defined rational step tangent to the energy sphere that
exactly preserves kinetic energy for every real step size. This is an
explicit conservative scheme, not the implicit AVF method. -/
noncomputable def amplitudeCayleyStep (h : ℝ) (a : Amplitude) : Amplitude :=
  let c := cayleyParameter h a
  fun i =>
    ((1 - c) / (1 + c)) * a i +
      (h / (1 + c)) * amplitudeField a i

theorem amplitudeEnergy_outerSign (a : Amplitude) :
    amplitudeEnergy (outerSign a) = amplitudeEnergy a := by
  simp [amplitudeEnergy, outerSign, Fin.sum_univ_three]

theorem cayleyParameter_outerSign (h : ℝ) (a : Amplitude) :
    cayleyParameter h (outerSign a) = cayleyParameter h a := by
  classical
  unfold cayleyParameter
  rw [amplitudeEnergy_outerSign, amplitudeField_outerSign,
    amplitudeEnergy_outerSign]

theorem amplitudeCayleyStep_outerSign (h : ℝ) (a : Amplitude) :
    amplitudeCayleyStep h (outerSign a) = outerSign (amplitudeCayleyStep h a) := by
  classical
  funext i
  fin_cases i <;>
    simp [amplitudeCayleyStep, outerSign, amplitudeField_outerSign,
      cayleyParameter_outerSign] <;> ring

theorem project_eq_iff_outerSign {a b : Amplitude} :
    project a = project b ↔ b = a ∨ b = outerSign a := by
  constructor
  · intro h
    have h0 : (a 0) ^ 2 = (b 0) ^ 2 := by
      simpa [project] using congrArg (fun s : State => s.mode0Energy) h
    have h1 : b 1 = a 1 := by
      simpa [project] using
        (congrArg (fun s : State => s.mode1Amplitude) h).symm
    have h2 : (a 2) ^ 2 = (b 2) ^ 2 := by
      simpa [project] using congrArg (fun s : State => s.mode2Energy) h
    have hp : a 0 * a 2 = b 0 * b 2 := by
      simpa [project] using congrArg (fun s : State => s.outerCrossTerm) h
    rcases (sq_eq_sq_iff_eq_or_eq_neg).1 h0.symm with hb0 | hb0
    · rcases (sq_eq_sq_iff_eq_or_eq_neg).1 h2.symm with hb2 | hb2
      · left
        funext i
        fin_cases i <;> simp_all
      · have hz : a 0 * a 2 = 0 := by rw [hb0, hb2] at hp; nlinarith
        rcases mul_eq_zero.mp hz with hx | hz
        · right
          funext i
          fin_cases i <;> simp_all [outerSign]
        · left
          funext i
          fin_cases i <;> simp_all
    · rcases (sq_eq_sq_iff_eq_or_eq_neg).1 h2.symm with hb2 | hb2
      · have hz : a 0 * a 2 = 0 := by rw [hb0, hb2] at hp; nlinarith
        rcases mul_eq_zero.mp hz with hx | hz
        · left
          funext i
          fin_cases i <;> simp_all
        · right
          funext i
          fin_cases i <;> simp_all [outerSign]
      · right
        funext i
        fin_cases i <;> simp_all [outerSign]
  · rintro (rfl | rfl)
    · rfl
    · exact (project_outerSign a).symm

/-- The rational step respects the fibers of the closed-state projection. -/
theorem project_cayleyStep_congruent (h : ℝ) {a b : Amplitude}
    (hab : project a = project b) :
    project (amplitudeCayleyStep h a) =
      project (amplitudeCayleyStep h b) := by
  rcases project_eq_iff_outerSign.mp hab with hba | hba
  · rw [hba]
  · rw [hba, amplitudeCayleyStep_outerSign, project_outerSign]

theorem cayleyParameter_nonneg (h : ℝ) (a : Amplitude) :
    0 ≤ cayleyParameter h a := by
  classical
  unfold cayleyParameter
  split
  · exact le_rfl
  · rename_i hE
    have hEpos : 0 < amplitudeEnergy a :=
      lt_of_le_of_ne (amplitudeEnergy_nonneg a) (Ne.symm hE)
    apply div_nonneg
    · exact mul_nonneg (sq_nonneg h) (amplitudeEnergy_nonneg (amplitudeField a))
    · positivity

theorem amplitudeCayleyStep_energy (h : ℝ) (a : Amplitude) :
    amplitudeEnergy (amplitudeCayleyStep h a) = amplitudeEnergy a := by
  classical
  let c := cayleyParameter h a
  let e := amplitudeEnergy a
  let f := amplitudeEnergy (amplitudeField a)
  have hc : 0 ≤ c := cayleyParameter_nonneg h a
  have hd : 1 + c ≠ 0 := ne_of_gt (by linarith)
  rw [amplitudeCayleyStep, amplitudeEnergy_linear_combination]
  change ((1 - c) / (1 + c)) ^ 2 * e +
      2 * ((1 - c) / (1 + c)) * (h / (1 + c)) *
        amplitudePairing a (amplitudeField a) +
      (h / (1 + c)) ^ 2 * f = e
  rw [amplitudePairing_field_eq_zero]
  by_cases he : e = 0
  · have hzero : a = 0 := by
      have hsum : (a 0) ^ 2 + (a 1) ^ 2 + (a 2) ^ 2 = 0 := by
        simpa [e, amplitudeEnergy, Fin.sum_univ_three] using he
      have h0 : (a 0) ^ 2 = 0 := by
        nlinarith [sq_nonneg (a 1), sq_nonneg (a 2)]
      have h1 : (a 1) ^ 2 = 0 := by
        nlinarith [sq_nonneg (a 0), sq_nonneg (a 2)]
      have h2 : (a 2) ^ 2 = 0 := by
        nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
      have ha0 : a 0 = 0 := by nlinarith
      have ha1 : a 1 = 0 := by nlinarith
      have ha2 : a 2 = 0 := by nlinarith
      funext i
      fin_cases i
      · exact ha0
      · exact ha1
      · exact ha2
    have hfieldzero : amplitudeField (0 : Amplitude) = 0 := by
      funext i
      fin_cases i <;> simp [amplitudeField, burgersFiniteRate, burgersTensor3,
        burgers3Tensor]
    have hfzero : f = 0 := by
      simp [f, hzero, hfieldzero, amplitudeEnergy]
    have hczero : c = 0 := by simp [c, cayleyParameter, e, he]
    simp [hczero, he, hfzero]
  · have hcformula : c = h ^ 2 * f / (4 * e) := by
      simp [c, cayleyParameter, e, f, he]
    have hepos : 0 < e := lt_of_le_of_ne (amplitudeEnergy_nonneg a) (Ne.symm he)
    have hrelation : h ^ 2 * f = 4 * e * c := by
      rw [hcformula]
      field_simp [ne_of_gt hepos]
    field_simp [hd]
    rw [hrelation]
    ring

/-- Repeated conservative steps are defined for every natural time index. -/
noncomputable def amplitudeCayleyIterate (h : ℝ) : ℕ → Amplitude → Amplitude
  | 0 => id
  | n + 1 => fun a => amplitudeCayleyStep h (amplitudeCayleyIterate h n a)

theorem amplitudeCayleyIterate_energy (h : ℝ) (n : ℕ) (a : Amplitude) :
    amplitudeEnergy (amplitudeCayleyIterate h n a) = amplitudeEnergy a := by
  classical
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
      simp only [amplitudeCayleyIterate]
      rw [amplitudeCayleyStep_energy, ih]

/-- Iterating the rational scheme preserves every fiber of `κ`. -/
theorem amplitudeCayleyIterate_project_congruent (h : ℝ) (n : ℕ)
    {a b : Amplitude} (hab : project a = project b) :
    project (amplitudeCayleyIterate h n a) =
      project (amplitudeCayleyIterate h n b) := by
  induction n generalizing a b with
  | zero => exact hab
  | succ n ih =>
      simpa [amplitudeCayleyIterate] using
        project_cayleyStep_congruent h (ih hab)

/-- The selected Burgers edge transfers can be reconstructed from the closed
state; therefore adding the transfer class to this state carries no further
information for this representative. -/
theorem transfer_edges_from_project (a : Amplitude) :
    burgersTransfer a 0 1 =
        2 * (project a).mode0Energy * (project a).mode1Amplitude ∧
      burgersTransfer a 0 2 =
        2 * (project a).mode1Amplitude * (project a).outerCrossTerm ∧
      burgersTransfer a 1 2 =
        4 * (project a).mode1Amplitude * (project a).outerCrossTerm := by
  rcases burgersTensor3_transfer_edges a with ⟨h01, h02, h12⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa [burgersTransfer, project] using h01
  · calc
      burgersTransfer a 0 2 = 2 * a 0 * a 1 * a 2 := h02
      _ = 2 * (project a).mode1Amplitude * (project a).outerCrossTerm := by
        simp [project]
        ring
  · calc
      burgersTransfer a 1 2 = 4 * a 0 * a 1 * a 2 := h12
      _ = 4 * (project a).mode1Amplitude * (project a).outerCrossTerm := by
        simp [project]
        ring

/-- Equality of closed coordinates preserves the selected physical edges. -/
theorem selected_transfers_congruent {a b : Amplitude}
    (hκ : project a = project b) :
    burgersTransfer a 0 1 = burgersTransfer b 0 1 ∧
      burgersTransfer a 0 2 = burgersTransfer b 0 2 ∧
      burgersTransfer a 1 2 = burgersTransfer b 1 2 := by
  rcases transfer_edges_from_project a with ⟨ha01, ha02, ha12⟩
  rcases transfer_edges_from_project b with ⟨hb01, hb02, hb12⟩
  refine ⟨?_, ?_, ?_⟩
  · calc
      burgersTransfer a 0 1 =
          2 * (project a).mode0Energy * (project a).mode1Amplitude := ha01
      _ = 2 * (project b).mode0Energy * (project b).mode1Amplitude := by rw [hκ]
      _ = burgersTransfer b 0 1 := hb01.symm
  · calc
      burgersTransfer a 0 2 =
          2 * (project a).mode1Amplitude * (project a).outerCrossTerm := ha02
      _ = 2 * (project b).mode1Amplitude * (project b).outerCrossTerm := by rw [hκ]
      _ = burgersTransfer b 0 2 := hb02.symm
  · calc
      burgersTransfer a 1 2 =
          4 * (project a).mode1Amplitude * (project a).outerCrossTerm := ha12
      _ = 4 * (project b).mode1Amplitude * (project b).outerCrossTerm := by rw [hκ]
      _ = burgersTransfer b 1 2 := hb12.symm

/-- Every pair of initial profiles in the same `κ`-fiber has identical
selected transfers after any number of rational conservative steps. -/
theorem cayleyIterate_selected_transfers_congruent (h : ℝ) (n : ℕ)
    {a b : Amplitude} (hκ : project a = project b) :
    burgersTransfer (amplitudeCayleyIterate h n a) 0 1 =
        burgersTransfer (amplitudeCayleyIterate h n b) 0 1 ∧
      burgersTransfer (amplitudeCayleyIterate h n a) 0 2 =
        burgersTransfer (amplitudeCayleyIterate h n b) 0 2 ∧
      burgersTransfer (amplitudeCayleyIterate h n a) 1 2 =
        burgersTransfer (amplitudeCayleyIterate h n b) 1 2 :=
  selected_transfers_congruent
    (amplitudeCayleyIterate_project_congruent h n hκ)

/-- Any global amplitude flow that intertwines with the closed Burgers field
preserves equality of all three selected transfers at every time. The theorem
is conditional on a flow and its intertwining law; it does not assert global
ODE existence. -/
theorem continuousClosure_implies_transfer_congruence
    (flow : ℝ → Amplitude → Amplitude)
    (reducedFlow : ℝ → State → State)
    (hclosed : ∀ t a, project (flow t a) = reducedFlow t (project a))
    {a b : Amplitude} (hκ : project a = project b) (t : ℝ) :
    burgersTransfer (flow t a) 0 1 = burgersTransfer (flow t b) 0 1 ∧
      burgersTransfer (flow t a) 0 2 = burgersTransfer (flow t b) 0 2 ∧
      burgersTransfer (flow t a) 1 2 = burgersTransfer (flow t b) 1 2 := by
  apply selected_transfers_congruent
  calc
    project (flow t a) = reducedFlow t (project a) := hclosed t a
    _ = reducedFlow t (project b) := congrArg (reducedFlow t) hκ
    _ = project (flow t b) := (hclosed t b).symm

/-- The physical first modal bilan is the observable induced by the
selected-edge formula on the closed state. -/
theorem burgersModalProfile_zero_factors (a : Amplitude) :
    burgersModalProfile a 0 = selectedModalBilan (project a) 0 := by
  rw [burgersModalProfile_zero_formula]
  simp [selectedModalBilan, selectedTransfer01, selectedTransfer02, project]
  ring

theorem burgersModalProfile_factors (a : Amplitude) (i : Fin 3) :
    burgersModalProfile a i = selectedModalBilan (project a) i := by
  fin_cases i
  · exact burgersModalProfile_zero_factors a
  all_goals
    simp [burgersModalProfile, burgersTransfer, quadraticTransfer,
      burgersTensor3, burgers3Tensor, selectedModalBilan,
      selectedTransfer01, selectedTransfer02, selectedTransfer12,
      project, Fin.sum_univ_three]
    ring

/-- Every modal bilan agrees after all iterations of the rational conservative
scheme on two initially `κ`-equivalent profiles. -/
theorem cayleyIterate_bilan_congruent (h : ℝ) (n : ℕ)
    {a b : Amplitude} (hκ : project a = project b) (i : Fin 3) :
    burgersModalProfile (amplitudeCayleyIterate h n a) i =
      burgersModalProfile (amplitudeCayleyIterate h n b) i := by
  rw [burgersModalProfile_factors, burgersModalProfile_factors]
  congr 1
  exact amplitudeCayleyIterate_project_congruent h n hκ

/-- The modal bilan is likewise equal at every time for any intertwining
global flow, since it factors through the closed state. -/
theorem continuousClosure_implies_bilan_congruence
    (flow : ℝ → Amplitude → Amplitude)
    (reducedFlow : ℝ → State → State)
    (hclosed : ∀ t a, project (flow t a) = reducedFlow t (project a))
    {a b : Amplitude} (hκ : project a = project b) (t : ℝ)
    (i : Fin 3) :
    burgersModalProfile (flow t a) i =
      burgersModalProfile (flow t b) i := by
  rw [burgersModalProfile_factors, burgersModalProfile_factors]
  congr 1
  calc
    project (flow t a) = reducedFlow t (project a) := hclosed t a
    _ = reducedFlow t (project b) := congrArg (reducedFlow t) hκ
    _ = project (flow t b) := (hclosed t b).symm

/-- All iterated Lie derivatives of an observable depend only on the closed
state. Thus equality of `κ` identifies every quotient-field bilan jet. -/
theorem stateLieIterate_congruent {a b : Amplitude}
    (hκ : project a = project b) (f : State → ℝ) (n : ℕ) :
    stateLieIterate f n (project a) = stateLieIterate f n (project b) := by
  rw [hκ]

theorem selected_transfer_jets_congruent {a b : Amplitude}
    (hκ : project a = project b) (n : ℕ) :
    stateLieIterate selectedTransfer01 n (project a) =
        stateLieIterate selectedTransfer01 n (project b) ∧
      stateLieIterate selectedTransfer02 n (project a) =
        stateLieIterate selectedTransfer02 n (project b) ∧
      stateLieIterate selectedTransfer12 n (project a) =
        stateLieIterate selectedTransfer12 n (project b) := by
  exact ⟨stateLieIterate_congruent hκ _ n,
    stateLieIterate_congruent hκ _ n,
    stateLieIterate_congruent hκ _ n⟩

theorem selected_bilan_jets_congruent {a b : Amplitude}
    (hκ : project a = project b) (i : Fin 3) (n : ℕ) :
    stateLieIterate (fun s => selectedModalBilan s i) n (project a) =
      stateLieIterate (fun s => selectedModalBilan s i) n (project b) :=
  stateLieIterate_congruent hκ _ n

/-- Every closed discrete-time realization of `κ` has future-equivalent
bilans on any two amplitudes in the same `κ`-fiber. -/
theorem project_closure_implies_futureObsEquiv
    {O : Type*} (step : Amplitude → Amplitude) (reducedStep : State → State)
    (bilan : Amplitude → O) (observe : State → O)
    (hclosed : ∀ a, project (step a) = reducedStep (project a))
    (hfactor : ∀ a, bilan a = observe (project a))
    {a b : Amplitude} (hκ : project a = project b) :
    FutureObsEquiv step bilan a b :=
  autonomousClosure_implies_futureObsEquiv step reducedStep project bilan
    observe hclosed hfactor hκ

/-- Sampling a global continuous closure flow at integer times induces the
Nerode future equivalence for all three modal bilans. The result is conditional
on the flow and its intertwining with a reduced flow. -/
theorem continuousFlow_closure_implies_futureObsEquiv
    (flow : ℝ → Amplitude → Amplitude)
    (reducedFlow : ℝ → State → State)
    (hclosed : ∀ t a, project (flow t a) = reducedFlow t (project a))
    {a b : Amplitude} (hκ : project a = project b) :
    FutureObsEquiv (fun x => flow 1 x) burgersModalProfile a b := by
  apply project_closure_implies_futureObsEquiv
    (step := fun x => flow 1 x)
    (reducedStep := fun s => reducedFlow 1 s)
    (bilan := burgersModalProfile)
    (observe := fun s i => selectedModalBilan s i)
  · exact fun x => hclosed 1 x
  · intro x
    funext i
    exact burgersModalProfile_factors x i
  · exact hκ

/-- Quotient amplitudes by equality of the four closed coordinates. -/
def closureSetoid : Setoid Amplitude where
  r a b := project a = project b
  iseqv :=
    ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

theorem closureQuotient_eq_iff (a b : Amplitude) :
    (Quotient.mk (closureSetoid) a = Quotient.mk (closureSetoid) b) ↔
      project a = project b :=
  Quotient.eq

/-- The reduced vector field is well-defined on the quotient of amplitudes
by the closed-state projection. -/
def quotientField (q : Quotient closureSetoid) : State :=
  Quotient.lift (fun a => stateField (project a))
    (by
      intro a b hab
      rw [hab]) q

theorem quotientField_mk (a : Amplitude) :
    quotientField (Quotient.mk closureSetoid a) = stateField (project a) :=
  rfl

/-- The quotient vector field is the unique map whose values on representatives
are the projected Burgers field. -/
theorem quotientField_unique (F : Quotient closureSetoid → State)
    (hF : ∀ a, F (Quotient.mk closureSetoid a) = stateField (project a)) :
    F = quotientField := by
  funext q
  induction q using Quotient.inductionOn with
  | h a => rw [hF a, quotientField_mk]

theorem quotientField_exists_unique :
    ∃! F : Quotient closureSetoid → State,
      ∀ a, F (Quotient.mk closureSetoid a) = stateField (project a) := by
  refine ⟨quotientField, quotientField_mk, ?_⟩
  intro F hF
  exact quotientField_unique F hF

/-- Equality of `κ` is preserved by the quotient vector field. -/
theorem closure_equiv_preserved_by_field {a b : Amplitude}
    (hκ : project a = project b) :
    stateField (project a) = stateField (project b) :=
  congrArg stateField hκ

/-- The quotient is the coarsest state encoding that retains all four
coordinates: any such encoding must separate distinct quotient classes. -/
def EncodesClosureState {X : Type*} (ρ : Amplitude → X) : Prop :=
  ∃ decode : X → State, ∀ a, decode (ρ a) = project a

theorem every_closure_encoding_respects_quotient
    {X : Type*} (ρ : Amplitude → X) (hρ : EncodesClosureState ρ)
    {a b : Amplitude} (hab : ρ a = ρ b) :
    Quotient.mk closureSetoid a = Quotient.mk closureSetoid b := by
  apply (closureQuotient_eq_iff a b).2
  obtain ⟨decode, hdecode⟩ := hρ
  rw [← hdecode a, ← hdecode b, hab]

/-- The selected transfer alone is not a closed state for Burgers convection. -/
theorem transfer_is_not_a_closed_state :
    ¬ ∃ F : (Fin 3 → Fin 3 → ℝ) → Amplitude,
      ∀ a, F (burgersTransfer a) = amplitudeField a := by
  rintro ⟨F, hF⟩
  have hsame := burgers_same_transfer_different_dynamics.1
  have hfield :
      amplitudeField burgersInitialA = amplitudeField burgersInitialB := by
    calc
      amplitudeField burgersInitialA = F (burgersTransfer burgersInitialA) :=
        (hF burgersInitialA).symm
      _ = F (burgersTransfer burgersInitialB) := congrArg F hsame
      _ = amplitudeField burgersInitialB := hF burgersInitialB
  have hmode := congrFun hfield 1
  norm_num [amplitudeField, burgersFiniteRate, burgersTensor3, burgers3Tensor,
    burgersInitialA, burgersInitialB, Fin.sum_univ_three] at hmode

/-- Polynomial algebra and Lie derivation for the three amplitude variables. -/
abbrev BurgersPolynomial := MvPolynomial (Fin 3) ℝ

noncomputable def burgersPolynomialDerivation : Derivation ℝ BurgersPolynomial BurgersPolynomial :=
  let x : BurgersPolynomial := MvPolynomial.X 0
  let y : BurgersPolynomial := MvPolynomial.X 1
  let z : BurgersPolynomial := MvPolynomial.X 2
  (y * (x + z)) • MvPolynomial.pderiv 0 +
    (-x ^ 2 + 2 * x * z) • MvPolynomial.pderiv 1 +
    (-3 * x * y) • MvPolynomial.pderiv 2

noncomputable def burgersBalancePolynomial (i : Fin 3) : BurgersPolynomial :=
  let x : BurgersPolynomial := MvPolynomial.X 0
  let y : BurgersPolynomial := MvPolynomial.X 1
  let z : BurgersPolynomial := MvPolynomial.X 2
  if i = 0 then 2 * y * x * (x + z)
  else if i = 1 then 2 * y * (-x ^ 2 + 2 * x * z)
  else -6 * x * y * z

noncomputable def burgersJetAlgebra (r : ℕ) : Subalgebra ℝ BurgersPolynomial :=
  jetAlgebra burgersPolynomialDerivation burgersBalancePolynomial r

theorem burgers_balance_polynomial_eval (a : Amplitude) (i : Fin 3) :
    MvPolynomial.eval a (burgersBalancePolynomial i) = burgersModalProfile a i := by
  fin_cases i <;>
    simp [burgersBalancePolynomial, burgersModalProfile, burgersTransfer, quadraticTransfer,
      burgersTensor3, burgers3Tensor, Fin.sum_univ_three, MvPolynomial.eval_add,
      MvPolynomial.eval_mul, MvPolynomial.eval_pow, MvPolynomial.eval_neg] <;> ring

theorem burgers_derivation_coordinates (a : Amplitude) (i : Fin 3) :
    MvPolynomial.eval a (burgersPolynomialDerivation (MvPolynomial.X i)) =
      amplitudeField a i := by
  fin_cases i <;>
    simp [burgersPolynomialDerivation, amplitudeField, burgersFiniteRate, burgersTensor3,
      burgers3Tensor, Fin.sum_univ_three, MvPolynomial.pderiv_X, smul_eq_mul] <;> ring

/-- Complete algebraic classification of the three-mode equilibria. -/
theorem equilibrium_iff (a : Amplitude) :
    amplitudeField a = 0 ↔
      (a 0 = 0 ∧ a 2 = 0) ∨ (a 1 = 0 ∧ (a 0 = 0 ∨ a 0 = 2 * a 2)) := by
  constructor
  · intro h
    have h0 := amplitudeField_components a |>.1
    have h1 := amplitudeField_components a |>.2.1
    have h2 := amplitudeField_components a |>.2.2
    rw [h] at h0 h1 h2
    simp only [Pi.zero_apply] at h0 h1 h2
    have hx : a 0 = 0 ∨ a 1 = 0 := by
      have hh : a 0 * a 1 = 0 := by nlinarith
      exact mul_eq_zero.mp hh
    rcases hx with hx | hy
    · by_cases hy : a 1 = 0
      · exact Or.inr ⟨hy, Or.inl hx⟩
      · left
        constructor
        · exact hx
        · have hz : a 1 * a 2 = 0 := by nlinarith
          exact (mul_eq_zero.mp hz).resolve_left hy
    · right
      refine ⟨hy, ?_⟩
      have hh : a 0 * (-a 0 + 2 * a 2) = 0 := by nlinarith
      rcases mul_eq_zero.mp hh with hx | hx
      · exact Or.inl hx
      · right
        linarith
  · intro h
    funext i
    rcases amplitudeField_components a with ⟨h0, h1, h2⟩
    fin_cases i
    · change amplitudeField a 0 = 0
      rw [h0]
      rcases h with ⟨hx, hz⟩ | ⟨hy, hx | hx⟩ <;> simp_all
    · change amplitudeField a 1 = 0
      rw [h1]
      rcases h with ⟨hx, hz⟩ | ⟨hy, hx | hx⟩
      · simp [hx]
      · simp [hx]
      · rw [hx]
        ring
    · change amplitudeField a 2 = 0
      rw [h2]
      rcases h with ⟨hx, hz⟩ | ⟨hy, hx | hx⟩ <;> simp_all

/-- Every polynomial Lie derivative vanishes at an equilibrium. -/
theorem polynomial_derivation_at_equilibrium (a : Amplitude)
    (ha : amplitudeField a = 0) (p : BurgersPolynomial) :
    MvPolynomial.eval a (burgersPolynomialDerivation p) = 0 := by
  rcases amplitudeField_components a with ⟨h0, h1, h2⟩
  rw [ha] at h0 h1 h2
  simp only [Pi.zero_apply] at h0 h1 h2
  simp only [burgersPolynomialDerivation, add_apply, smul_apply,
    smul_eq_mul, MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_neg,
    MvPolynomial.eval_pow, MvPolynomial.eval_X, map_ofNat]
  rw [← h0, ← h1, ← h2]
  ring

theorem equilibrium_all_positive_jets (a : Amplitude)
    (ha : amplitudeField a = 0) (i : Fin 3) (n : ℕ) :
    MvPolynomial.eval a
      (lieJet burgersPolynomialDerivation burgersBalancePolynomial i (n + 1)) = 0 :=
  polynomial_derivation_at_equilibrium a ha _

theorem equilibrium_initial_balance_zero (a : Amplitude)
    (ha : amplitudeField a = 0) (i : Fin 3) :
    MvPolynomial.eval a (burgersBalancePolynomial i) = 0 := by
  have h := (equilibrium_iff a).mp ha
  fin_cases i <;>
    rcases h with ⟨hx, hz⟩ | ⟨hy, hx | hx⟩ <;>
    simp_all [burgersBalancePolynomial]

theorem equilibrium_all_jets (a : Amplitude)
    (ha : amplitudeField a = 0) (i : Fin 3) (n : ℕ) :
    MvPolynomial.eval a
      (lieJet burgersPolynomialDerivation burgersBalancePolynomial i n) = 0 := by
  cases n with
  | zero => exact equilibrium_initial_balance_zero a ha i
  | succ n => exact equilibrium_all_positive_jets a ha i n

/-- All equilibria have the same discrete observation future whenever the
chosen step fixes equilibria; no sampling assertion is needed. -/
theorem equilibria_same_future
    (step : Amplitude → Amplitude)
    (hfix : ∀ a, amplitudeField a = 0 → step a = a)
    (a b : Amplitude) (ha : amplitudeField a = 0) (hb : amplitudeField b = 0) :
    FutureObsEquiv step burgersModalProfile a b := by
  have fixed (v : Amplitude) (hv : amplitudeField v = 0) :
      ∀ n, autonomousIterate step n v = v := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change step (autonomousIterate step n v) = v
      rw [ih, hfix v hv]
  intro n
  rw [fixed a ha n, fixed b hb n]
  funext i
  rw [← burgers_balance_polynomial_eval, ← burgers_balance_polynomial_eval]
  rw [equilibrium_initial_balance_zero a ha i, equilibrium_initial_balance_zero b hb i]

/-- Equal initial balances need not determine even the first Lie derivative. -/
theorem burgers_first_jet_not_in_initial_algebra :
    lieJet burgersPolynomialDerivation burgersBalancePolynomial 0 1 ∉
      burgersJetAlgebra 0 := by
  let a : Amplitude := ![1, 1, 1]
  let b : Amplitude := ![2, 1 / 4, 2]
  let φ : BurgersPolynomial →ₐ[ℝ] ℝ := MvPolynomial.aeval a
  let ψ : BurgersPolynomial →ₐ[ℝ] ℝ := MvPolynomial.aeval b
  have hbalance (i : Fin 3) : φ (burgersBalancePolynomial i) =
      ψ (burgersBalancePolynomial i) := by
    fin_cases i <;>
      norm_num [φ, ψ, a, b, burgersBalancePolynomial]
  have hneq :
      φ (lieJet burgersPolynomialDerivation burgersBalancePolynomial 0 1) ≠
        ψ (lieJet burgersPolynomialDerivation burgersBalancePolynomial 0 1) := by
    have htwo (i : Fin 3) : MvPolynomial.pderiv i (2 : BurgersPolynomial) = 0 := by
      change MvPolynomial.pderiv i ((2 : ℕ) : BurgersPolynomial) = 0
      exact (MvPolynomial.pderiv i).map_natCast 2
    norm_num [φ, ψ, a, b, lieJet, burgersPolynomialDerivation,
      burgersBalancePolynomial, MvPolynomial.pderiv_X, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_pow, htwo, smul_eq_mul]
  intro hm
  apply hneq
  change lieJet burgersPolynomialDerivation burgersBalancePolynomial 0 1 ∈
    Algebra.adjoin ℝ (Set.range (jetGenerator burgersPolynomialDerivation
      burgersBalancePolynomial 0)) at hm
  refine Algebra.adjoin_induction (p := fun p _ => φ p = ψ p) ?_ ?_ ?_ ?_ hm
  · rintro p ⟨⟨i, n⟩, rfl⟩
    have hn : n.val = 0 := by omega
    simpa [jetGenerator, hn, lieJet] using hbalance i
  · intro c
    simp
  · intro x y hx hy he hf
    simp [he, hf]
  · intro x y hx hy he hf
    simp [he, hf]

theorem burgers_zero_algebra_strict :
    burgersJetAlgebra 0 ≠ burgersJetAlgebra 1 := by
  intro h
  apply burgers_first_jet_not_in_initial_algebra
  rw [h]
  exact jetAlgebra_generator burgersPolynomialDerivation burgersBalancePolynomial 1 1
    (by omega) 0

/-- Action on the quadratic transverse terms at the equilibrium line
`x = z = 0`, with the common factor `y` removed. -/
def transverseQuadraticStep (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![2 * v 0 - 3 * v 1, 2 * v 0 + v 1 - 6 * v 2, v 1]

theorem transverseQuadraticStep_injective :
    Function.Injective transverseQuadraticStep := by
  intro v w h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [transverseQuadraticStep] at h0 h1 h2
  funext i
  fin_cases i
  · change v 0 = w 0
    linarith
  · change v 1 = w 1
    exact h2
  · change v 2 = w 2
    linarith

theorem transverseQuadraticStep_iterate_nonzero (n : ℕ) :
    (transverseQuadraticStep^[n]) (![1, 1, 0] : Fin 3 → ℝ) ≠ 0 := by
  have hzero : transverseQuadraticStep 0 = 0 := by
    funext i
    fin_cases i <;> norm_num [transverseQuadraticStep]
  induction n with
  | zero =>
      intro h
      have h := congrFun h 0
      norm_num at h
  | succ n ih =>
      intro h
      apply ih
      apply transverseQuadraticStep_injective
      simpa only [Function.iterate_succ_apply', hzero] using h

theorem transverseQuadraticStep_formula (v : Fin 3 → ℝ) (x z : ℝ) :
    (x + z) * (2 * v 0 * x + v 1 * z) -
        3 * x * (v 1 * x + 2 * v 2 * z) =
      transverseQuadraticStep v 0 * x ^ 2 +
        transverseQuadraticStep v 1 * x * z +
        transverseQuadraticStep v 2 * z ^ 2 := by
  simp [transverseQuadraticStep]
  ring

/-- Restriction to the equilibrium axis, retaining its coordinate as a polynomial. -/
noncomputable def axisEval : BurgersPolynomial →ₐ[ℝ] Polynomial ℝ :=
  MvPolynomial.aeval ![0, Polynomial.X, 0]

noncomputable def axisD (i : Fin 3) (p : BurgersPolynomial) : Polynomial ℝ :=
  axisEval (MvPolynomial.pderiv i p)

/-- A transverse second-jet functional; it extracts the combination
`-2 [x²] + [xz] - 6 [z²]`, with coefficients polynomial in `y`. -/
noncomputable def axisQ (p : BurgersPolynomial) : Polynomial ℝ :=
  -axisD 0 (MvPolynomial.pderiv 0 p) +
    axisD 0 (MvPolynomial.pderiv 2 p) -
      3 * axisD 2 (MvPolynomial.pderiv 2 p)

theorem axis_eval_derivation (p : BurgersPolynomial) :
    axisEval (burgersPolynomialDerivation p) = 0 := by
  simp [axisEval, burgersPolynomialDerivation, smul_eq_mul]

theorem axis_dy_derivation (p : BurgersPolynomial) :
    axisD 1 (burgersPolynomialDerivation p) = 0 := by
  simp [axisD, axisEval, burgersPolynomialDerivation, smul_eq_mul]

theorem axis_dx_derivation (p : BurgersPolynomial) :
    axisD 0 (burgersPolynomialDerivation p) =
      Polynomial.X * (axisD 0 p - 3 * axisD 2 p) := by
  simp [axisD, axisEval, burgersPolynomialDerivation, smul_eq_mul]
  ring

theorem axis_dz_derivation (p : BurgersPolynomial) :
    axisD 2 (burgersPolynomialDerivation p) =
      Polynomial.X * axisD 0 p := by
  simp [axisD, axisEval, burgersPolynomialDerivation, smul_eq_mul, mul_comm]

theorem axis_q_derivation (p : BurgersPolynomial) :
    axisQ (burgersPolynomialDerivation p) =
      Polynomial.X * axisQ p + 4 * axisD 1 p := by
  have hthree (i : Fin 3) : MvPolynomial.pderiv i (3 : BurgersPolynomial) = 0 := by
    change MvPolynomial.pderiv i ((3 : ℕ) : BurgersPolynomial) = 0
    exact (MvPolynomial.pderiv i).map_natCast 3
  simp [axisQ, axisD, axisEval, burgersPolynomialDerivation, smul_eq_mul, hthree,
    MvPolynomial.pderiv_comm (2 : Fin 3) 0,
    MvPolynomial.pderiv_comm (2 : Fin 3) 1]
  ring

def axisBalanceCoefficient (i : Fin 3) : ℝ := ![-2, 8, -6] i

theorem axis_initial_jet (i : Fin 3) :
    axisEval (burgersBalancePolynomial i) = 0 ∧
    axisD 0 (burgersBalancePolynomial i) = 0 ∧
    axisD 1 (burgersBalancePolynomial i) = 0 ∧
    axisD 2 (burgersBalancePolynomial i) = 0 ∧
    axisQ (burgersBalancePolynomial i) =
      Polynomial.C (axisBalanceCoefficient i) * Polynomial.X := by
  have hn (i : Fin 3) (n : ℕ) :
      MvPolynomial.pderiv i (n : BurgersPolynomial) = 0 :=
    (MvPolynomial.pderiv i).map_natCast n
  fin_cases i <;>
    norm_num [axisEval, axisD, axisQ, axisBalanceCoefficient, burgersBalancePolynomial,
      hn, smul_eq_mul, map_ofNat] <;> ring

/-- Exact transverse invariant of every modal balance jet. -/
theorem axis_jet (i : Fin 3) (n : ℕ) :
    axisEval (lieJet burgersPolynomialDerivation burgersBalancePolynomial i n) = 0 ∧
    axisD 0 (lieJet burgersPolynomialDerivation burgersBalancePolynomial i n) = 0 ∧
    axisD 1 (lieJet burgersPolynomialDerivation burgersBalancePolynomial i n) = 0 ∧
    axisD 2 (lieJet burgersPolynomialDerivation burgersBalancePolynomial i n) = 0 ∧
    axisQ (lieJet burgersPolynomialDerivation burgersBalancePolynomial i n) =
      Polynomial.C (axisBalanceCoefficient i) * Polynomial.X ^ (n + 1) := by
  induction n with
  | zero => simpa [lieJet] using axis_initial_jet i
  | succ n ih =>
    change axisEval (burgersPolynomialDerivation _) = 0 ∧
      axisD 0 (burgersPolynomialDerivation _) = 0 ∧
      axisD 1 (burgersPolynomialDerivation _) = 0 ∧
      axisD 2 (burgersPolynomialDerivation _) = 0 ∧
      axisQ (burgersPolynomialDerivation _) =
        Polynomial.C (axisBalanceCoefficient i) * Polynomial.X ^ (n + 1 + 1)
    rw [axis_eval_derivation, axis_dx_derivation, axis_dy_derivation,
      axis_dz_derivation, axis_q_derivation]
    rcases ih with ⟨_, hx, hy, hz, hq⟩
    rw [hx, hy, hz, hq]
    simp only [mul_zero, sub_zero, add_zero, true_and, pow_succ]
    ring

theorem axisQ_first_three :
    axisQ (lieJet burgersPolynomialDerivation burgersBalancePolynomial 0 0) =
        -2 * Polynomial.X ∧
      axisQ (lieJet burgersPolynomialDerivation burgersBalancePolynomial 0 1) =
        -2 * Polynomial.X ^ 2 ∧
      axisQ (lieJet burgersPolynomialDerivation burgersBalancePolynomial 0 2) =
        -2 * Polynomial.X ^ 3 := by
  have h0 := (axis_jet 0 0).2.2.2.2
  have h1 := (axis_jet 0 1).2.2.2.2
  have h2 := (axis_jet 0 2).2.2.2.2
  norm_num [axisBalanceCoefficient, map_ofNat] at h0 h1 h2
  exact ⟨by simpa only [neg_mul] using h0,
    by simpa only [neg_mul] using h1, by simpa only [neg_mul] using h2⟩

theorem axisD_mul (i : Fin 3) (p q : BurgersPolynomial) :
    axisD i (p * q) = axisD i p * axisEval q + axisEval p * axisD i q := by
  simp [axisD]
  ring

theorem axisD_add (i : Fin 3) (p q : BurgersPolynomial) :
    axisD i (p + q) = axisD i p + axisD i q := by
  simp [axisD]

/-- The first transverse jets vanish, so no quadratic term is created by
multiplying two nonconstant generators. -/
theorem axisQ_mul (p q : BurgersPolynomial)
    (hp0 : axisD 0 p = 0) (hp2 : axisD 2 p = 0)
    (hq0 : axisD 0 q = 0) (hq2 : axisD 2 q = 0) :
    axisQ (p * q) = axisEval p * axisQ q + axisEval q * axisQ p := by
  simp [axisQ, axisD, axisEval] at *
  rw [hp0, hp2, hq0, hq2]
  ring

theorem axisQ_add (p q : BurgersPolynomial) :
    axisQ (p + q) = axisQ p + axisQ q := by
  simp [axisQ, axisD, map_add]
  ring

theorem axisQ_constant (c : ℝ) :
    axisQ (MvPolynomial.C c) = 0 := by
  simp [axisQ, axisD]

def axisBound (k : ℕ) (p : BurgersPolynomial) : Prop :=
  (∃ c : ℝ, axisEval p = Polynomial.C c) ∧
  axisD 0 p = 0 ∧ axisD 2 p = 0 ∧
  ∀ n, k + 1 < n → (axisQ p).coeff n = 0

theorem axisBound_jet (k n : ℕ) (hn : n ≤ k) (i : Fin 3) :
    axisBound k (lieJet burgersPolynomialDerivation burgersBalancePolynomial i n) := by
  have h := axis_jet i n
  refine ⟨⟨0, by simpa using h.1⟩, h.2.1, h.2.2.2.1, ?_⟩
  intro m hm
  rw [h.2.2.2.2, Polynomial.coeff_C_mul_X_pow]
  have : m ≠ n + 1 := by omega
  simp [this]

theorem axisBound_constant (k : ℕ) (c : ℝ) :
    axisBound k (MvPolynomial.C c) := by
  refine ⟨⟨c, by simp [axisEval]⟩, ?_, ?_, ?_⟩
  · simp [axisD]
  · simp [axisD]
  · intro n hn
    rw [axisQ_constant]
    simp

theorem axisBound_add (k : ℕ) (p q : BurgersPolynomial)
    (hp : axisBound k p) (hq : axisBound k q) : axisBound k (p + q) := by
  rcases hp with ⟨⟨a, ha⟩, hp0, hp2, hp⟩
  rcases hq with ⟨⟨b, hb⟩, hq0, hq2, hq⟩
  refine ⟨⟨a + b, by simp [ha, hb]⟩, ?_, ?_, ?_⟩
  · simp [axisD_add, hp0, hq0]
  · simp [axisD_add, hp2, hq2]
  · intro n hn
    rw [axisQ_add]
    simp [hp n hn, hq n hn]

theorem axisBound_mul (k : ℕ) (p q : BurgersPolynomial)
    (hp : axisBound k p) (hq : axisBound k q) : axisBound k (p * q) := by
  rcases hp with ⟨⟨a, ha⟩, hp0, hp2, hp⟩
  rcases hq with ⟨⟨b, hb⟩, hq0, hq2, hq⟩
  refine ⟨⟨a * b, by simp [ha, hb]⟩, ?_, ?_, ?_⟩
  · simp [axisD_mul, hp0, hq0]
  · simp [axisD_mul, hp2, hq2]
  · intro n hn
    rw [axisQ_mul p q hp0 hp2 hq0 hq2, ha, hb]
    simp [Polynomial.coeff_C_mul, hp n hn, hq n hn]

/-- Every polynomial expression in jets through order `k` has invariant
degree at most `k + 1`, including arbitrary products of generators. -/
theorem axisBound_of_mem (k : ℕ) (p : BurgersPolynomial)
    (hp : p ∈ burgersJetAlgebra k) : axisBound k p := by
  change p ∈ Algebra.adjoin ℝ
    (Set.range (jetGenerator burgersPolynomialDerivation burgersBalancePolynomial k)) at hp
  refine Algebra.adjoin_induction (p := fun p _ => axisBound k p) ?_ ?_ ?_ ?_ hp
  · rintro p ⟨⟨i, n⟩, rfl⟩
    exact axisBound_jet k n.val (by omega) i
  · intro c
    exact axisBound_constant k c
  · intro a b ha hb hpa hpb
    exact axisBound_add k a b hpa hpb
  · intro a b ha hb hpa hpb
    exact axisBound_mul k a b hpa hpb

theorem burgers_next_jet_not_mem (k : ℕ) :
    lieJet burgersPolynomialDerivation burgersBalancePolynomial 0 (k + 1) ∉
      burgersJetAlgebra k := by
  intro hm
  have hb := (axisBound_of_mem k _ hm).2.2.2 (k + 2) (by omega)
  have hj := (axis_jet 0 (k + 1)).2.2.2.2
  rw [hj, Polynomial.coeff_C_mul_X_pow] at hb
  norm_num [axisBalanceCoefficient] at hb

theorem burgersJetAlgebra_mono_succ (k : ℕ) :
    burgersJetAlgebra k ≤ burgersJetAlgebra (k + 1) := by
  apply Algebra.adjoin_mono
  rintro p ⟨⟨i, n⟩, rfl⟩
  exact ⟨⟨i, ⟨n.val, by omega⟩⟩, rfl⟩

/-- The Burgers axis and its quadratic transverse extractor instantiate the
abstract criterion, including the equilibrium and product hypotheses. -/
noncomputable def burgersTransverseCriterion :
    TransverseJetCriterion burgersPolynomialDerivation burgersBalancePolynomial where
  restriction := axisEval
  equilibrium := axis_eval_derivation
  extract := axisQ
  admissible := axisBound
  constants := axisBound_constant
  add := axisBound_add
  mul := axisBound_mul
  generators := fun k n i hn => axisBound_jet k n hn i
  degree_bound := fun _ _ hp => hp.2.2.2
  direction := 0
  coefficient := -2
  coefficient_ne_zero := by norm_num
  initial := by
    simpa [axisBalanceCoefficient] using (axis_initial_jet 0).2.2.2.2
  recurrence := by
    intro n
    rw [axis_q_derivation, (axis_jet 0 n).2.2.1]
    simp

theorem burgers_jet_algebra_strict (k : ℕ) :
    burgersJetAlgebra k < burgersJetAlgebra (k + 1) :=
  transverse_invariant_jetAlgebra_strict burgersTransverseCriterion k

private noncomputable def initialTwoBalances (i : Fin 2) : BurgersPolynomial :=
  burgersBalancePolynomial ⟨i.val, by omega⟩

private theorem initialTwoBalances_adjoin :
    burgersJetAlgebra 0 = Algebra.adjoin ℝ (Set.range initialTwoBalances) := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro p ⟨⟨i, n⟩, rfl⟩
    have hn : n.val = 0 := by omega
    simp only [jetGenerator, hn, lieJet]
    fin_cases i
    · exact Algebra.subset_adjoin ⟨0, rfl⟩
    · exact Algebra.subset_adjoin ⟨1, rfl⟩
    · have h0 : burgersBalancePolynomial 0 ∈ Algebra.adjoin ℝ (Set.range initialTwoBalances) :=
        Algebra.subset_adjoin ⟨0, rfl⟩
      have h1 : burgersBalancePolynomial 1 ∈ Algebra.adjoin ℝ (Set.range initialTwoBalances) :=
        Algebra.subset_adjoin ⟨1, rfl⟩
      have heq : burgersBalancePolynomial 2 =
          -burgersBalancePolynomial 0 - burgersBalancePolynomial 1 := by
        simp [burgersBalancePolynomial]
        ring
      change burgersBalancePolynomial 2 ∈ Algebra.adjoin ℝ (Set.range initialTwoBalances)
      rw [heq]
      exact (Algebra.adjoin ℝ (Set.range initialTwoBalances)).sub_mem
        ((Algebra.adjoin ℝ (Set.range initialTwoBalances)).neg_mem h0) h1
  · apply Algebra.adjoin_le
    rintro p ⟨i, rfl⟩
    fin_cases i
    · exact jetAlgebra_generator _ _ 0 0 le_rfl 0
    · exact jetAlgebra_generator _ _ 0 0 le_rfl 1

private noncomputable def initialTwoBalancesInAlgebra (i : Fin 2) : burgersJetAlgebra 0 :=
  ⟨initialTwoBalances i, by
    rw [initialTwoBalances_adjoin]
    exact Algebra.subset_adjoin ⟨i, rfl⟩⟩

private theorem initialTwoBalances_aeval_surjective :
    Function.Surjective (MvPolynomial.aeval (R := ℝ) initialTwoBalancesInAlgebra) := by
  intro p
  have hp : (p : BurgersPolynomial) ∈ Algebra.adjoin ℝ (Set.range initialTwoBalances) := by
    rw [← initialTwoBalances_adjoin]
    exact p.property
  rw [Algebra.adjoin_range_eq_range_aeval] at hp
  rcases hp with ⟨q, hq⟩
  refine ⟨q, Subtype.ext ?_⟩
  have heq : ((burgersJetAlgebra 0).val.comp
      (MvPolynomial.aeval initialTwoBalancesInAlgebra)) =
      MvPolynomial.aeval initialTwoBalances := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [initialTwoBalancesInAlgebra]
  have h := AlgHom.congr_fun heq q
  exact h.trans hq

/-- Every jet algebra embeds into the polynomial algebra in the three amplitudes. -/
theorem burgers_jet_trdeg_upper (k : ℕ) :
    Algebra.trdeg ℝ (burgersJetAlgebra k) ≤ 3 := by
  have h := trdeg_le_of_injective (burgersJetAlgebra k).val Subtype.val_injective
  simpa [BurgersPolynomial] using h

/-- The zeroth jet algebra is generated by the first two balances. -/
theorem burgers_jet_zero_trdeg_upper :
    Algebra.trdeg ℝ (burgersJetAlgebra 0) ≤ 2 := by
  have h := trdeg_le_of_surjective (MvPolynomial.aeval initialTwoBalancesInAlgebra)
    initialTwoBalances_aeval_surjective
  simpa using h

/-- Polynomial representatives of two independent balance combinations. -/
noncomputable def observableA : BurgersPolynomial :=
  MvPolynomial.X 1 * MvPolynomial.X 0 ^ 2

noncomputable def observableB : BurgersPolynomial :=
  MvPolynomial.X 1 * MvPolynomial.X 0 * MvPolynomial.X 2

noncomputable def observableA1 : BurgersPolynomial :=
  burgersPolynomialDerivation observableA

private theorem inverse_six_polynomial :
    MvPolynomial.C (1 / 6 : ℝ) * (6 : BurgersPolynomial) = 1 := by
  change MvPolynomial.C (1 / 6 : ℝ) * MvPolynomial.C (6 : ℝ) = 1
  rw [← map_mul]
  norm_num

theorem observableA_in_zero : observableA ∈ burgersJetAlgebra 0 := by
  have h0 := jetAlgebra_generator burgersPolynomialDerivation burgersBalancePolynomial
    0 0 le_rfl 0
  have h1 := jetAlgebra_generator burgersPolynomialDerivation burgersBalancePolynomial
    0 0 le_rfl 1
  change burgersBalancePolynomial 0 ∈ burgersJetAlgebra 0 at h0
  change burgersBalancePolynomial 1 ∈ burgersJetAlgebra 0 at h1
  have h : observableA = MvPolynomial.C (1 / 6 : ℝ) *
      (2 * burgersBalancePolynomial 0 - burgersBalancePolynomial 1) := by
    calc
      observableA = (MvPolynomial.C (1 / 6 : ℝ) * 6) * observableA := by
        rw [inverse_six_polynomial, one_mul]
      _ = _ := by simp [observableA, burgersBalancePolynomial]; ring
  rw [h]
  exact (burgersJetAlgebra 0).mul_mem
    (Subalgebra.algebraMap_mem _ _) ((burgersJetAlgebra 0).sub_mem
      ((burgersJetAlgebra 0).mul_mem (Subalgebra.natCast_mem _ _) h0) h1)

theorem observableB_in_zero : observableB ∈ burgersJetAlgebra 0 := by
  have h0 := jetAlgebra_generator burgersPolynomialDerivation burgersBalancePolynomial
    0 0 le_rfl 0
  have h1 := jetAlgebra_generator burgersPolynomialDerivation burgersBalancePolynomial
    0 0 le_rfl 1
  change burgersBalancePolynomial 0 ∈ burgersJetAlgebra 0 at h0
  change burgersBalancePolynomial 1 ∈ burgersJetAlgebra 0 at h1
  have h : observableB = MvPolynomial.C (1 / 6 : ℝ) *
      (burgersBalancePolynomial 0 + burgersBalancePolynomial 1) := by
    calc
      observableB = (MvPolynomial.C (1 / 6 : ℝ) * 6) * observableB := by
        rw [inverse_six_polynomial, one_mul]
      _ = _ := by simp [observableB, burgersBalancePolynomial]; ring
  rw [h]
  exact (burgersJetAlgebra 0).mul_mem
    (Subalgebra.algebraMap_mem _ _) ((burgersJetAlgebra 0).add_mem h0 h1)

theorem observableA1_in_one : observableA1 ∈ burgersJetAlgebra 1 := by
  have h0 := jetAlgebra_generator burgersPolynomialDerivation burgersBalancePolynomial
    1 1 le_rfl 0
  have h1 := jetAlgebra_generator burgersPolynomialDerivation burgersBalancePolynomial
    1 1 le_rfl 1
  change burgersPolynomialDerivation (burgersBalancePolynomial 0) ∈ burgersJetAlgebra 1 at h0
  change burgersPolynomialDerivation (burgersBalancePolynomial 1) ∈ burgersJetAlgebra 1 at h1
  have h : observableA1 = MvPolynomial.C (1 / 6 : ℝ) *
      (2 * burgersPolynomialDerivation (burgersBalancePolynomial 0) -
        burgersPolynomialDerivation (burgersBalancePolynomial 1)) := by
    calc
      observableA1 = (MvPolynomial.C (1 / 6 : ℝ) * 6) * observableA1 := by
        rw [inverse_six_polynomial, one_mul]
      _ = _ := by
        have htwo (i : Fin 3) : MvPolynomial.pderiv i (2 : BurgersPolynomial) = 0 := by
          change MvPolynomial.pderiv i (MvPolynomial.C (2 : ℝ)) = 0
          exact MvPolynomial.pderiv_C
        simp [observableA1, observableA, burgersPolynomialDerivation,
          burgersBalancePolynomial, MvPolynomial.pderiv_X, smul_eq_mul, htwo]
        ring
  rw [h]
  exact (burgersJetAlgebra 1).mul_mem
    (Subalgebra.algebraMap_mem _ _) ((burgersJetAlgebra 1).sub_mem
      ((burgersJetAlgebra 1).mul_mem (Subalgebra.natCast_mem _ _) h0) h1)

/-- The rows are the derivatives of `A`, `B`, and `δA` at `(1,1,0)`;
their determinant is `-8`. -/
theorem observable_jacobian_values :
    (MvPolynomial.eval ![1, 1, 0] ((MvPolynomial.pderiv 0) observableA),
     MvPolynomial.eval ![1, 1, 0] ((MvPolynomial.pderiv 1) observableA),
     MvPolynomial.eval ![1, 1, 0] ((MvPolynomial.pderiv 2) observableA),
     MvPolynomial.eval ![1, 1, 0] ((MvPolynomial.pderiv 0) observableB),
     MvPolynomial.eval ![1, 1, 0] ((MvPolynomial.pderiv 1) observableB),
     MvPolynomial.eval ![1, 1, 0] ((MvPolynomial.pderiv 2) observableB),
     MvPolynomial.eval ![1, 1, 0] ((MvPolynomial.pderiv 0) observableA1),
     MvPolynomial.eval ![1, 1, 0] ((MvPolynomial.pderiv 1) observableA1),
     MvPolynomial.eval ![1, 1, 0] ((MvPolynomial.pderiv 2) observableA1)) =
    (2, 1, 0, 0, 0, 1, 0, 4, 4) := by
  have htwo (i : Fin 3) : MvPolynomial.pderiv i (2 : BurgersPolynomial) = 0 := by
    change MvPolynomial.pderiv i (MvPolynomial.C (2 : ℝ)) = 0
    exact MvPolynomial.pderiv_C
  norm_num [observableA, observableB, observableA1, burgersPolynomialDerivation,
    MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X,
    htwo, smul_eq_mul]

noncomputable def probesZero : Fin 2 → BurgersPolynomial :=
  ![burgersBalancePolynomial 0, burgersBalancePolynomial 1]
noncomputable def probesOne : Fin 3 → BurgersPolynomial := ![observableA, observableB, observableA1]

/-- The minor for the first two balances using `y,z` at `(1,1,0)`. -/
theorem jacobiZero_det :
    Matrix.det (fun j i => MvPolynomial.eval ![1, 1, 0]
      (jacobianMinor probesZero ![1, 2] j i)) = (12 : ℝ) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := fun j i =>
    MvPolynomial.eval ![1, 1, 0] (jacobianMinor probesZero ![1, 2] j i)
  change M.det = 12
  rw [Matrix.det_fin_two M]
  have htwo (i : Fin 3) : MvPolynomial.pderiv i (2 : BurgersPolynomial) = 0 := by
    change MvPolynomial.pderiv i (MvPolynomial.C (2 : ℝ)) = 0
    exact MvPolynomial.pderiv_C
  norm_num [M, jacobianMinor, probesZero, burgersBalancePolynomial,
    MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, htwo]

theorem jacobiOne_det :
    Matrix.det (fun j i => MvPolynomial.eval ![1, 1, 0]
      (jacobianMinor probesOne id j i)) = (-8 : ℝ) := by
  have h := observable_jacobian_values
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
  let M : Matrix (Fin 3) (Fin 3) ℝ := fun j i =>
    MvPolynomial.eval ![1, 1, 0] (jacobianMinor probesOne id j i)
  change M.det = -8
  rw [Matrix.det_fin_three M]
  norm_num [M, jacobianMinor, probesOne, h00, h01, h02, h10, h11, h12,
    h20, h21, h22]

theorem probesZero_independent : AlgebraicIndependent ℝ probesZero := by
  apply algebraicIndependent_of_jacobi_nonzero_minor probesZero ![1, 2] ![1, 1, 0]
  rw [jacobiZero_det]
  norm_num

theorem probesOne_independent : AlgebraicIndependent ℝ probesOne := by
  apply algebraicIndependent_of_jacobi_nonzero_minor probesOne id ![1, 1, 0]
  rw [jacobiOne_det]
  norm_num

noncomputable def probesZeroInAlgebra (i : Fin 2) : burgersJetAlgebra 0 :=
  ⟨probesZero i, by
    fin_cases i
    · exact jetAlgebra_generator _ _ 0 0 le_rfl 0
    · exact jetAlgebra_generator _ _ 0 0 le_rfl 1⟩

noncomputable def probesOneInAlgebra (i : Fin 3) : burgersJetAlgebra 1 :=
  ⟨probesOne i, by
    fin_cases i
    · exact burgersJetAlgebra_mono_succ 0 observableA_in_zero
    · exact burgersJetAlgebra_mono_succ 0 observableB_in_zero
    · exact observableA1_in_one⟩

theorem trdeg_A0_eq_two : Algebra.trdeg ℝ (burgersJetAlgebra 0) = 2 := by
  apply le_antisymm burgers_jet_zero_trdeg_upper
  have hind : AlgebraicIndependent ℝ probesZeroInAlgebra := by
    apply AlgebraicIndependent.of_comp (burgersJetAlgebra 0).val
    simpa [Function.comp_def, probesZeroInAlgebra] using probesZero_independent
  have hl := hind.cardinalMk_le_trdeg
  simpa using hl

theorem trdeg_A1_eq_three : Algebra.trdeg ℝ (burgersJetAlgebra 1) = 3 := by
  apply le_antisymm (burgers_jet_trdeg_upper 1)
  have hind : AlgebraicIndependent ℝ probesOneInAlgebra := by
    apply AlgebraicIndependent.of_comp (burgersJetAlgebra 1).val
    simpa [Function.comp_def, probesOneInAlgebra] using probesOne_independent
  have hl := hind.cardinalMk_le_trdeg
  simpa using hl

/-- Two independent linear combinations of the three modal balances. -/
def balanceA (s : State) : ℝ := s.mode1Amplitude * s.mode0Energy
def balanceB (s : State) : ℝ := s.mode1Amplitude * s.outerCrossTerm

def balanceA1 (s : State) : ℝ :=
  (-s.mode0Energy + 2 * s.outerCrossTerm) * s.mode0Energy +
    2 * s.mode1Amplitude ^ 2 * (s.mode0Energy + s.outerCrossTerm)

def balanceB1 (s : State) : ℝ :=
  (-s.mode0Energy + 2 * s.outerCrossTerm) * s.outerCrossTerm +
    s.mode1Amplitude ^ 2 *
      (s.outerCrossTerm + s.mode2Energy - 3 * s.mode0Energy)

/-- The zero observation jet through order one detects all equilibria:
there are no nonstationary states with the equilibrium fingerprint. -/
theorem first_jet_zero_implies_equilibrium (a : Amplitude)
    (hA : balanceA (project a) = 0)
    (hA1 : balanceA1 (project a) = 0)
    (hB1 : balanceB1 (project a) = 0) :
    amplitudeField a = 0 := by
  have hxy : a 0 = 0 ∨ a 1 = 0 := by
    change a 1 * a 0 ^ 2 = 0 at hA
    rcases mul_eq_zero.mp hA with hy | hx
    · exact Or.inr hy
    · exact Or.inl (eq_zero_of_pow_eq_zero hx)
  rcases hxy with hx | hy
  · have hyz : a 1 = 0 ∨ a 2 = 0 := by
      simpa [balanceB1, project, hx] using hB1
    rcases hyz with hy | hz
    · exact (equilibrium_iff a).mpr (Or.inr ⟨hy, Or.inl hx⟩)
    · exact (equilibrium_iff a).mpr (Or.inl ⟨hx, hz⟩)
  · have hxx : a 0 = 0 ∨ a 0 = 2 * a 2 := by
      simp [balanceA1, project, hy] at hA1
      rcases hA1 with h | h
      · have hh : a 0 * (-a 0 + 2 * a 2) = 0 := by nlinarith
        rcases mul_eq_zero.mp hh with hx | hx
        · exact Or.inl hx
        · right
          linarith
      · exact Or.inl h
    exact (equilibrium_iff a).mpr (Or.inr ⟨hy, hxx⟩)

theorem balanceA1_is_lie (s : State) :
    stateLieDerivative balanceA s = balanceA1 s := by
  have hv := (hasDerivAt_const 0 s.mode1Amplitude).add
    ((hasDerivAt_id (0 : ℝ)).mul_const (stateField s).mode1Amplitude)
  have hu := (hasDerivAt_const 0 s.mode0Energy).add
    ((hasDerivAt_id (0 : ℝ)).mul_const (stateField s).mode0Energy)
  have h := hv.mul hu
  have heq : HasDerivAt (fun t => balanceA (stateLine s (stateField s) t))
      (balanceA1 s) 0 := by
    convert h using 1
    · funext t
      rfl
    · simp [balanceA1, stateField]
      ring
  exact heq.deriv

theorem balanceB1_is_lie (s : State) :
    stateLieDerivative balanceB s = balanceB1 s := by
  have hv := (hasDerivAt_const 0 s.mode1Amplitude).add
    ((hasDerivAt_id (0 : ℝ)).mul_const (stateField s).mode1Amplitude)
  have hp := (hasDerivAt_const 0 s.outerCrossTerm).add
    ((hasDerivAt_id (0 : ℝ)).mul_const (stateField s).outerCrossTerm)
  have h := hv.mul hp
  have heq : HasDerivAt (fun t => balanceB (stateLine s (stateField s) t))
      (balanceB1 s) 0 := by
    convert h using 1
    · funext t
      rfl
    · simp [balanceB1, stateField]
      ring
  exact heq.deriv

theorem balance_reconstruction_identity (s : State) (hs : realizationConstraint s = 0) :
    balanceB s * balanceA1 s - balanceA s * balanceB1 s =
      s.mode1Amplitude * (3 * balanceA s ^ 2 + balanceA s * balanceB s + balanceB s ^ 2) := by
  simp only [realizationConstraint] at hs
  simp only [balanceA, balanceB, balanceA1, balanceB1]
  linear_combination s.mode1Amplitude ^ 3 * hs

theorem balance_discriminant_project (a : Amplitude) :
    3 * balanceA (project a) ^ 2 +
      balanceA (project a) * balanceB (project a) + balanceB (project a) ^ 2 =
    (a 0 * a 1) ^ 2 * (3 * (a 0) ^ 2 + a 0 * a 2 + (a 2) ^ 2) := by
  simp [balanceA, balanceB, project]
  ring

/-- This is the exact singular locus of the displayed rational inverse. -/
theorem balance_discriminant_nonzero_iff (a : Amplitude) :
    (3 * balanceA (project a) ^ 2 +
      balanceA (project a) * balanceB (project a) + balanceB (project a) ^ 2 ≠ 0) ↔
      a 0 * a 1 ≠ 0 := by
  rw [balance_discriminant_project]
  constructor
  · intro h hzero
    rw [hzero] at h
    norm_num at h
  · intro h
    have hx : a 0 ≠ 0 := (mul_ne_zero_iff.mp h).1
    have hpos : 0 < 3 * (a 0) ^ 2 + a 0 * a 2 + (a 2) ^ 2 := by
      have hx2 := sq_pos_of_ne_zero hx
      nlinarith [sq_nonneg (a 0 + 2 * a 2)]
    exact mul_ne_zero (pow_ne_zero _ h) (ne_of_gt hpos)

/-- Explicit rational inverse on the regular part of the realizable cone. -/
theorem balance_rational_reconstruction (s : State)
    (hs : realizationConstraint s = 0)
    (hu : s.mode0Energy ≠ 0) (hv : s.mode1Amplitude ≠ 0) :
    let A := balanceA s
    let B := balanceB s
    let Δ := 3 * A ^ 2 + A * B + B ^ 2
    Δ ≠ 0 ∧
      s.mode1Amplitude = (B * balanceA1 s - A * balanceB1 s) / Δ ∧
      s.mode0Energy = A / s.mode1Amplitude ∧
      s.outerCrossTerm = B / s.mode1Amplitude ∧
      s.mode2Energy = s.outerCrossTerm ^ 2 / s.mode0Energy := by
  have ha : balanceA s ≠ 0 := mul_ne_zero hv hu
  have hc : 0 < 3 * balanceA s ^ 2 + balanceA s * balanceB s + balanceB s ^ 2 := by
    have hh : 0 < balanceA s ^ 2 := sq_pos_of_ne_zero ha
    nlinarith [sq_nonneg (balanceA s + 2 * balanceB s)]
  refine ⟨ne_of_gt hc, ?_, ?_, ?_, ?_⟩
  · apply (eq_div_iff (ne_of_gt hc)).2
    exact (balance_reconstruction_identity s hs).symm
  · simp [balanceA, hv]
  · simp [balanceB, hv]
  · apply (eq_div_iff hu).2
    dsimp [realizationConstraint] at hs
    nlinarith

theorem balance_reconstruction (s t : State)
    (hs : realizationConstraint s = 0) (ht : realizationConstraint t = 0)
    (hu : s.mode0Energy ≠ 0) (hv : s.mode1Amplitude ≠ 0)
    (hA : balanceA s = balanceA t) (hB : balanceB s = balanceB t)
    (hA1 : balanceA1 s = balanceA1 t) (hB1 : balanceB1 s = balanceB1 t) :
    s = t := by
  have ha : balanceA s ≠ 0 := mul_ne_zero hv hu
  have hc : 0 < 3 * balanceA s ^ 2 + balanceA s * balanceB s + balanceB s ^ 2 := by
    have hh : 0 < balanceA s ^ 2 := sq_pos_of_ne_zero ha
    nlinarith [sq_nonneg (balanceA s + 2 * balanceB s)]
  have hi := balance_reconstruction_identity s hs
  have hj := balance_reconstruction_identity t ht
  rw [← hA, ← hB, ← hA1, ← hB1] at hj
  have heqv : s.mode1Amplitude = t.mode1Amplitude := by nlinarith
  have hequ : s.mode0Energy = t.mode0Energy := by
    dsimp [balanceA] at hA
    rw [← heqv] at hA
    exact mul_left_cancel₀ hv hA
  have heqp : s.outerCrossTerm = t.outerCrossTerm := by
    dsimp [balanceB] at hB
    rw [← heqv] at hB
    exact mul_left_cancel₀ hv hB
  have heqw : s.mode2Energy = t.mode2Energy := by
    dsimp [realizationConstraint] at hs ht
    rw [← hequ, ← heqp] at ht
    have hh : s.mode0Energy * s.mode2Energy =
        s.mode0Energy * t.mode2Energy := by linarith
    exact mul_left_cancel₀ hu hh
  exact State.ext hequ heqv heqw heqp

theorem bilan_lie_zero (s : State) :
    stateLieDerivative (fun s => selectedModalBilan s 0) s =
      2 * (balanceA1 s + balanceB1 s) := by
  have hv := (hasDerivAt_const 0 s.mode1Amplitude).add
    ((hasDerivAt_id (0 : ℝ)).mul_const (stateField s).mode1Amplitude)
  have hu := (hasDerivAt_const 0 s.mode0Energy).add
    ((hasDerivAt_id (0 : ℝ)).mul_const (stateField s).mode0Energy)
  have hp := (hasDerivAt_const 0 s.outerCrossTerm).add
    ((hasDerivAt_id (0 : ℝ)).mul_const (stateField s).outerCrossTerm)
  have h := ((hv.mul hu).add (hv.mul hp)).const_mul 2
  have heq : HasDerivAt
      (fun t => selectedModalBilan (stateLine s (stateField s) t) 0)
      (2 * (balanceA1 s + balanceB1 s)) 0 := by
    convert h using 1
    · funext t
      simp [selectedModalBilan, selectedTransfer01, selectedTransfer02, stateLine]
      ring
    · simp [balanceA1, balanceB1, stateField]
      ring
  exact heq.deriv

theorem bilan_lie_one (s : State) :
    stateLieDerivative (fun s => selectedModalBilan s 1) s =
      -2 * balanceA1 s + 4 * balanceB1 s := by
  have hv := (hasDerivAt_const 0 s.mode1Amplitude).add
    ((hasDerivAt_id (0 : ℝ)).mul_const (stateField s).mode1Amplitude)
  have hu := (hasDerivAt_const 0 s.mode0Energy).add
    ((hasDerivAt_id (0 : ℝ)).mul_const (stateField s).mode0Energy)
  have hp := (hasDerivAt_const 0 s.outerCrossTerm).add
    ((hasDerivAt_id (0 : ℝ)).mul_const (stateField s).outerCrossTerm)
  have h := ((hv.mul hu).const_mul (-2)).add ((hv.mul hp).const_mul 4)
  have heq : HasDerivAt
      (fun t => selectedModalBilan (stateLine s (stateField s) t) 1)
      (-2 * balanceA1 s + 4 * balanceB1 s) 0 := by
    convert h using 1
    · funext t
      simp [selectedModalBilan, selectedTransfer01, selectedTransfer12, stateLine]
      ring
    · simp [balanceA1, balanceB1, stateField]
      ring
  exact heq.deriv

/-- Outside `a 0 * a 1 = 0`, two balances and their first Lie derivatives
already reconstruct the four closed coordinates. -/
theorem generic_bilan_jet_reconstruction (a b : Amplitude)
    (ha0 : a 0 ≠ 0) (ha1 : a 1 ≠ 0)
    (hb0 : selectedModalBilan (project a) 0 = selectedModalBilan (project b) 0)
    (hb1 : selectedModalBilan (project a) 1 = selectedModalBilan (project b) 1)
    (hj0 : stateLieDerivative (fun s => selectedModalBilan s 0) (project a) =
      stateLieDerivative (fun s => selectedModalBilan s 0) (project b))
    (hj1 : stateLieDerivative (fun s => selectedModalBilan s 1) (project a) =
      stateLieDerivative (fun s => selectedModalBilan s 1) (project b)) :
    project a = project b := by
  apply balance_reconstruction (project a) (project b)
    (project_realizationConstraint a) (project_realizationConstraint b)
    (pow_ne_zero _ ha0) ha1
  · simp [selectedModalBilan, selectedTransfer01, selectedTransfer02,
      selectedTransfer12, balanceA] at hb0 hb1 ⊢
    nlinarith
  · simp [selectedModalBilan, selectedTransfer01, selectedTransfer02,
      selectedTransfer12, balanceB] at hb0 hb1 ⊢
    nlinarith
  · rw [bilan_lie_zero, bilan_lie_zero] at hj0
    rw [bilan_lie_one, bilan_lie_one] at hj1
    linarith
  · rw [bilan_lie_zero, bilan_lie_zero] at hj0
    rw [bilan_lie_one, bilan_lie_one] at hj1
    linarith

/-- These two identities are instantaneous; neither singular hypersurface is
assumed invariant under the Burgers dynamics. -/
theorem singular_x_field_at_initial (a : Amplitude) (hx : a 0 = 0) :
    amplitudeField a = ![a 1 * a 2, 0, 0] := by
  funext i
  rcases amplitudeField_components a with ⟨h0, h1, h2⟩
  fin_cases i
  · simpa [hx] using h0
  · simpa [hx] using h1
  · simpa [hx] using h2

theorem singular_y_field_at_initial (a : Amplitude) (hy : a 1 = 0) :
    amplitudeField a = ![0, -(a 0) ^ 2 + 2 * a 0 * a 2, 0] := by
  funext i
  rcases amplitudeField_components a with ⟨h0, h1, h2⟩
  fin_cases i
  · simpa [hy] using h0
  · simpa using h1
  · simpa [hy] using h2

theorem balanceA_trajectory_derivative (u : ℝ → Amplitude) (ε : ℝ)
    (hu : IsBurgersTrajectoryOn u ε) (t : ℝ) (ht : t ∈ Set.Ioo (-ε) ε) :
    HasDerivAt (fun s => balanceA (project (u s))) (balanceA1 (project (u t))) t := by
  have h := (hu t ht 1).mul ((hu t ht 0).pow 2)
  convert h using 1
  · funext s
    rfl
  · rcases amplitudeField_components (u t) with ⟨h0, h1, h2⟩
    simp [balanceA1, project, h0, h1]
    ring

theorem balanceB_trajectory_derivative (u : ℝ → Amplitude) (ε : ℝ)
    (hu : IsBurgersTrajectoryOn u ε) (t : ℝ) (ht : t ∈ Set.Ioo (-ε) ε) :
    HasDerivAt (fun s => balanceB (project (u s))) (balanceB1 (project (u t))) t := by
  have h := (hu t ht 1).mul ((hu t ht 0).mul (hu t ht 2))
  convert h using 1
  · funext s
    rfl
  · rcases amplitudeField_components (u t) with ⟨h0, h1, h2⟩
    simp [balanceB1, project, h0, h1, h2]
    ring

theorem trajectory_balances_to_AB (u v : ℝ → Amplitude) (ε : ℝ)
    (h : ∀ t ∈ Set.Ioo 0 ε, burgersModalProfile (u t) = burgersModalProfile (v t)) :
    ∀ t ∈ Set.Ioo 0 ε, balanceA (project (u t)) = balanceA (project (v t)) ∧
      balanceB (project (u t)) = balanceB (project (v t)) := by
  intro t ht
  constructor
  all_goals
    have h0 := congrFun (h t ht) 0
    have h1 := congrFun (h t ht) 1
    rw [burgersModalProfile_factors, burgersModalProfile_factors] at h0 h1
    simp [selectedModalBilan, selectedTransfer01, selectedTransfer02,
      selectedTransfer12, balanceA, balanceB] at h0 h1 ⊢
    nlinarith

theorem trajectory_generic_project_eq (u v : ℝ → Amplitude) (ε : ℝ) (hε : 0 < ε)
    (hu : IsBurgersTrajectoryOn u ε) (hv : IsBurgersTrajectoryOn v ε)
    (h : ∀ t ∈ Set.Ioo 0 ε, burgersModalProfile (u t) = burgersModalProfile (v t))
    (t : ℝ) (ht : t ∈ Set.Ioo 0 ε) (hx : u t 0 ≠ 0) (hy : u t 1 ≠ 0) :
    project (u t) = project (v t) := by
  have hAB := trajectory_balances_to_AB u v ε h
  have ht' : t ∈ Set.Ioo (-ε) ε := ⟨by linarith [ht.1], ht.2⟩
  have hA : (fun s => balanceA (project (u s))) =ᶠ[𝓝 t]
      (fun s => balanceA (project (v s))) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact (hAB s hs).1
  have hB : (fun s => balanceB (project (u s))) =ᶠ[𝓝 t]
      (fun s => balanceB (project (v s))) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact (hAB s hs).2
  apply balance_reconstruction (project (u t)) (project (v t))
    (project_realizationConstraint _) (project_realizationConstraint _)
    (pow_ne_zero _ hx) hy
  · exact (hAB t ht).1
  · exact (hAB t ht).2
  · rw [← (balanceA_trajectory_derivative u ε hu t ht').deriv,
        ← (balanceA_trajectory_derivative v ε hv t ht').deriv, hA.deriv_eq]
  · rw [← (balanceB_trajectory_derivative u ε hu t ht').deriv,
        ← (balanceB_trajectory_derivative v ε hv t ht').deriv, hB.deriv_eq]

theorem project_eq_of_nearby (u v : ℝ → Amplitude) (ε : ℝ) (hε : 0 < ε)
    (hu : IsBurgersTrajectoryOn u ε) (hv : IsBurgersTrajectoryOn v ε)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), project (u t) = project (v t)) :
    project (u 0) = project (v 0) := by
  have hpoint (f g : ℝ → ℝ) (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
      (he : f =ᶠ[𝓝[>] (0 : ℝ)] g) : f 0 = g 0 :=
    tendsto_nhds_unique_of_eventuallyEq (hf.mono_left nhdsWithin_le_nhds)
      (hg.mono_left nhdsWithin_le_nhds) he
  have huc (i : Fin 3) : ContinuousAt (fun t => u t i) 0 :=
    (hu 0 ⟨by linarith, hε⟩ i).continuousAt
  have hvc (i : Fin 3) : ContinuousAt (fun t => v t i) 0 :=
    (hv 0 ⟨by linarith, hε⟩ i).continuousAt
  apply State.ext
  · apply hpoint (fun t => (u t 0) ^ 2) (fun t => (v t 0) ^ 2)
      ((huc 0).pow 2) ((hvc 0).pow 2)
    filter_upwards [h] with t ht
    exact congrArg State.mode0Energy ht
  · apply hpoint (fun t => u t 1) (fun t => v t 1) (huc 1) (hvc 1)
    filter_upwards [h] with t ht
    exact congrArg State.mode1Amplitude ht
  · apply hpoint (fun t => (u t 2) ^ 2) (fun t => (v t 2) ^ 2)
      ((huc 2).pow 2) ((hvc 2).pow 2)
    filter_upwards [h] with t ht
    exact congrArg State.mode2Energy ht
  · apply hpoint (fun t => u t 0 * u t 2) (fun t => v t 0 * v t 2)
      ((huc 0).mul (huc 2)) ((hvc 0).mul (hvc 2))
    filter_upwards [h] with t ht
    exact congrArg State.outerCrossTerm ht

/-- Local positive-time balance histories separate the closed states at all
nonstationary initial points on `x = 0`. -/
theorem singular_x_future_separates (u v : ℝ → Amplitude) (ε : ℝ) (hε : 0 < ε)
    (hu : IsBurgersTrajectoryOn u ε) (hv : IsBurgersTrajectoryOn v ε)
    (h : ∀ t ∈ Set.Ioo 0 ε, burgersModalProfile (u t) = burgersModalProfile (v t))
    (hx : u 0 0 = 0) (hy : u 0 1 ≠ 0) (hz : u 0 2 ≠ 0) :
    project (u 0) = project (v 0) := by
  have hf : amplitudeField (u 0) 0 ≠ 0 := by
    rw [(amplitudeField_components (u 0)).1, hx, zero_add]
    exact mul_ne_zero hy hz
  have hnearx : ∀ᶠ t in 𝓝[≠] (0 : ℝ), u t 0 ≠ 0 :=
    (hu 0 ⟨by linarith, hε⟩ 0).eventually_ne hf
  have hneary : ∀ᶠ t in 𝓝[≠] (0 : ℝ), u t 1 ≠ 0 :=
    ((hu 0 ⟨by linarith, hε⟩ 1).continuousAt.eventually_ne hy).filter_mono nhdsWithin_le_nhds
  have hsub : Set.Ioi (0 : ℝ) ⊆ {0}ᶜ := by
    intro t ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ne_of_gt ht
  have hupper : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < ε :=
    (eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds
  apply project_eq_of_nearby u v ε hε hu hv
  filter_upwards [hnearx.filter_mono (nhdsWithin_mono _ hsub),
    hneary.filter_mono (nhdsWithin_mono _ hsub), self_mem_nhdsWithin,
    hupper] with t htx hty ht htε
  exact trajectory_generic_project_eq u v ε hε hu hv h t ⟨ht, htε⟩ htx hty

/-- The same separation holds on `y = 0` away from its stationary locus. -/
theorem singular_y_future_separates (u v : ℝ → Amplitude) (ε : ℝ) (hε : 0 < ε)
    (hu : IsBurgersTrajectoryOn u ε) (hv : IsBurgersTrajectoryOn v ε)
    (h : ∀ t ∈ Set.Ioo 0 ε, burgersModalProfile (u t) = burgersModalProfile (v t))
    (hx : u 0 0 ≠ 0) (hy : u 0 1 = 0)
    (hforce : -(u 0 0) ^ 2 + 2 * u 0 0 * u 0 2 ≠ 0) :
    project (u 0) = project (v 0) := by
  have hf : amplitudeField (u 0) 1 ≠ 0 := by
    rw [(amplitudeField_components (u 0)).2.1]
    exact hforce
  have hneary : ∀ᶠ t in 𝓝[≠] (0 : ℝ), u t 1 ≠ 0 := by
    have hraw : ∀ᶠ t in 𝓝[≠] (0 : ℝ), u t 1 ≠ u 0 1 :=
      (hu 0 ⟨by linarith, hε⟩ 1).eventually_ne hf
    simpa [hy] using hraw
  have hnearx : ∀ᶠ t in 𝓝[≠] (0 : ℝ), u t 0 ≠ 0 :=
    ((hu 0 ⟨by linarith, hε⟩ 0).continuousAt.eventually_ne hx).filter_mono nhdsWithin_le_nhds
  have hsub : Set.Ioi (0 : ℝ) ⊆ {0}ᶜ := by
    intro t ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ne_of_gt ht
  have hupper : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < ε :=
    (eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds
  apply project_eq_of_nearby u v ε hε hu hv
  filter_upwards [hnearx.filter_mono (nhdsWithin_mono _ hsub),
    hneary.filter_mono (nhdsWithin_mono _ hsub), self_mem_nhdsWithin,
    hupper] with t htx hty ht htε
  exact trajectory_generic_project_eq u v ε hε hu hv h t ⟨ht, htε⟩ htx hty

/-- Different stationary closed states can have the same complete future
balance history, so `project` is not the global exact Nerode quotient. -/
theorem stationary_future_counterexample
    (step : Amplitude → Amplitude)
    (hfix : ∀ a, amplitudeField a = 0 → step a = a) :
    ∃ a b : Amplitude, project a ≠ project b ∧
      FutureObsEquiv step burgersModalProfile a b ∧
      IsBurgersTrajectory (fun _ => a) ∧ IsBurgersTrajectory (fun _ => b) := by
  let a : Amplitude := ![0, 0, 0]
  let b : Amplitude := ![0, 1, 0]
  have ha : amplitudeField a = 0 := by
    funext i
    fin_cases i <;> norm_num [amplitudeField, burgersFiniteRate, burgersTensor3,
      burgers3Tensor, Fin.sum_univ_three, a]
  have hb : amplitudeField b = 0 := by
    funext i
    fin_cases i <;> norm_num [amplitudeField, burgersFiniteRate, burgersTensor3,
      burgers3Tensor, Fin.sum_univ_three, b]
  have ha' := hfix a ha
  have hb' := hfix b hb
  have hia : ∀ n, autonomousIterate step n a = a := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change step (autonomousIterate step n a) = a
      rw [ih, ha']
  have hib : ∀ n, autonomousIterate step n b = b := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change step (autonomousIterate step n b) = b
      rw [ih, hb']
  refine ⟨a, b, ?_, ?_, ?_, ?_⟩
  · intro h
    have h := congrArg State.mode1Amplitude h
    norm_num [project, a, b] at h
  · intro n
    rw [hia n, hib n]
    funext i
    fin_cases i <;>
      norm_num [burgersModalProfile, burgersTransfer, quadraticTransfer,
        burgersTensor3, burgers3Tensor, Fin.sum_univ_three, a, b]
  · intro t i
    simpa [ha] using (hasDerivAt_const t (a i))
  · intro t i
    simpa [hb] using (hasDerivAt_const t (b i))

theorem cayley_fixes_equilibrium (h : ℝ) (a : Amplitude)
    (ha : amplitudeField a = 0) : amplitudeCayleyStep h a = a := by
  have hc : cayleyParameter h a = 0 := by
    unfold cayleyParameter
    rw [ha]
    simp [amplitudeEnergy]
  funext i
  simp [amplitudeCayleyStep, hc, ha]

/-- The existing conservative Cayley step has strictly coarser Nerode fibers. -/
theorem cayley_nerode_strictly_coarser (h : ℝ) :
    ∃ a b : Amplitude, project a ≠ project b ∧
      FutureObsEquiv (amplitudeCayleyStep h) burgersModalProfile a b :=
  let ⟨a, b, hab, heq, _, _⟩ :=
    stationary_future_counterexample (amplitudeCayleyStep h) (cayley_fixes_equilibrium h)
  ⟨a, b, hab, heq⟩

#print axioms burgers_balance_polynomial_eval
#print axioms burgers_derivation_coordinates
#print axioms equilibrium_iff
#print axioms polynomial_derivation_at_equilibrium
#print axioms equilibrium_all_positive_jets
#print axioms equilibrium_initial_balance_zero
#print axioms equilibrium_all_jets
#print axioms equilibria_same_future
#print axioms burgers_first_jet_not_in_initial_algebra
#print axioms burgers_zero_algebra_strict
#print axioms transverseQuadraticStep_injective
#print axioms transverseQuadraticStep_iterate_nonzero
#print axioms transverseQuadraticStep_formula
#print axioms axis_q_derivation
#print axioms axis_jet
#print axioms axisQ_first_three
#print axioms axisBound_of_mem
#print axioms burgers_next_jet_not_mem
#print axioms burgersJetAlgebra_mono_succ
#print axioms burgers_jet_algebra_strict
#print axioms initialTwoBalances_adjoin
#print axioms initialTwoBalances_aeval_surjective
#print axioms burgers_jet_trdeg_upper
#print axioms burgers_jet_zero_trdeg_upper
#print axioms inverse_six_polynomial
#print axioms observableA_in_zero
#print axioms observableB_in_zero
#print axioms observableA1_in_one
#print axioms observable_jacobian_values
#print axioms jacobiZero_det
#print axioms jacobiOne_det
#print axioms probesZero_independent
#print axioms probesOne_independent
#print axioms trdeg_A0_eq_two
#print axioms trdeg_A1_eq_three
#print axioms first_jet_zero_implies_equilibrium
#print axioms balanceA1_is_lie
#print axioms balanceB1_is_lie
#print axioms balance_reconstruction_identity
#print axioms balance_discriminant_project
#print axioms balance_discriminant_nonzero_iff
#print axioms balance_rational_reconstruction
#print axioms balance_reconstruction
#print axioms bilan_lie_zero
#print axioms bilan_lie_one
#print axioms generic_bilan_jet_reconstruction
#print axioms singular_x_field_at_initial
#print axioms singular_y_field_at_initial
#print axioms balanceA_trajectory_derivative
#print axioms balanceB_trajectory_derivative
#print axioms trajectory_balances_to_AB
#print axioms trajectory_generic_project_eq
#print axioms project_eq_of_nearby
#print axioms singular_x_future_separates
#print axioms singular_y_future_separates
#print axioms stationary_future_counterexample
#print axioms cayley_fixes_equilibrium
#print axioms cayley_nerode_strictly_coarser

end SpectralBurgersClosure

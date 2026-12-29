import MCDS.SpectralGaugeQuotient
import MCDS.SpectralBurgersTransfer
import MCDS.NerodeAnalytic

/-!
N0 -- Positioning. Future indistinguishability, nonlinear observability
and minimal analytic realization are classical (Hermann--Krener 1977;
Sussmann 1976); differential ideals and differential transcendence are
classical as well (Kolchin 1973). This module does not claim their novelty.
The specific target is a constructive global algebraic closure for modal
balances and its comparison with the exact future-observation quotient.
Finite generation, observability and the existence of a smooth quotient are
separate hypotheses, not consequences of local rank alone.
See `NERODE_FUSION_CYCLE.md` for sources and precise limitations.
-/

open BigOperators SpectralDissipationInvariant SpectralPairwiseTransfer

namespace SpectralGaugeQuotient

/-- Iteration convention for a deterministic discrete-time dynamics. -/
def autonomousIterate {X : Type*} (step : X → X) : ℕ → X → X
  | 0 => id
  | n + 1 => fun x => step (autonomousIterate step n x)

/-- Two states are future-observation equivalent when every iterate has the
same value of the chosen bilan observable. -/
def FutureObsEquiv {X O : Type*} (step : X → X) (bilan : X → O)
    (x y : X) : Prop :=
  ∀ n, bilan (autonomousIterate step n x) =
    bilan (autonomousIterate step n y)

/-- Infinite jets determine sampled future observations provided the stated
analyticity, jet-to-time-derivative and exact sampling conditions hold.
These conditions are not asserted for an arbitrary discrete step. -/
theorem analytic_jets_imply_sampled_future
    {X ι : Type*} (step : X → X) (observe : X → ι → ℝ)
    (trajectory : X → ℝ → X) (jet : X → ι → ℕ → ℝ)
    (times : ℕ → ℝ) (U : Set ℝ)
    (hU : IsPreconnected U) (h0 : 0 ∈ U) (htimes : ∀ n, times n ∈ U)
    (hsample : ∀ n z, trajectory z (times n) = autonomousIterate step n z)
    (hanalytic : ∀ z i, AnalyticOnNhd ℝ (fun t => observe (trajectory z t) i) U)
    (hlink : ∀ z i n, iteratedDeriv n (fun t => observe (trajectory z t) i) 0 = jet z i n)
    {x y : X} (hjets : ∀ i n, jet x i n = jet y i n) :
    FutureObsEquiv step observe x y := by
  intro n
  funext i
  have h := analytic_equal_of_all_derivatives
    (fun t => observe (trajectory x t) i) (fun t => observe (trajectory y t) i)
    U hU h0 (hanalytic x i) (hanalytic y i) (by
      intro k
      rw [hlink, hlink, hjets i k])
  have hn := h (htimes n)
  simpa only [hsample] using hn

#print axioms analytic_jets_imply_sampled_future

/-- A closure map semiconjugates source and reduced dynamics at every iterate. -/
theorem autonomousClosure_iterate {X Q : Type*}
    (step : X → X) (reducedStep : Q → Q) (κ : X → Q)
    (hclosed : ∀ x, κ (step x) = reducedStep (κ x)) :
    ∀ n x, κ (autonomousIterate step n x) =
      autonomousIterate reducedStep n (κ x) := by
  intro n
  induction n with
  | zero =>
      intro x
      rfl
  | succ n ih =>
      intro x
      change κ (step (autonomousIterate step n x)) =
        reducedStep (autonomousIterate reducedStep n (κ x))
      rw [hclosed, ih]

/-- If the bilan factors through an autonomous closure, equality of closure
states implies equality of every future observation. This is the general
Nerode-congruence implication. -/
theorem autonomousClosure_implies_futureObsEquiv
    {X Q O : Type*} (step : X → X) (reducedStep : Q → Q)
    (κ : X → Q) (bilan : X → O) (observe : Q → O)
    (hclosed : ∀ x, κ (step x) = reducedStep (κ x))
    (hfactor : ∀ x, bilan x = observe (κ x))
    {x y : X} (hxy : κ x = κ y) :
    FutureObsEquiv step bilan x y := by
  intro n
  calc
    bilan (autonomousIterate step n x) =
        observe (κ (autonomousIterate step n x)) := hfactor _
    _ = observe (autonomousIterate reducedStep n (κ x)) :=
      congrArg observe (autonomousClosure_iterate step reducedStep κ hclosed n x)
    _ = observe (autonomousIterate reducedStep n (κ y)) := by rw [hxy]
    _ = observe (κ (autonomousIterate step n y)) :=
      congrArg observe (autonomousClosure_iterate step reducedStep κ hclosed n y).symm
    _ = bilan (autonomousIterate step n y) := (hfactor _).symm

/-- Setoid of states with identical observations along their whole future. -/
def futureObsSetoid {X O : Type*} (step : X → X) (bilan : X → O) :
    Setoid X where
  r := FutureObsEquiv step bilan
  iseqv :=
    ⟨by intro x n; rfl,
      by intro x y h n; exact (h n).symm,
      by intro x y z hxy hyz n; exact (hxy n).trans (hyz n)⟩

/-- Kernel equivalence induced by an arbitrary closure map. -/
def closureKernelSetoid {X Q : Type*} (κ : X → Q) : Setoid X where
  r x y := κ x = κ y
  iseqv := ⟨by intro x; rfl, by intro x y h; exact h.symm,
    by intro x y z hxy hyz; exact hxy.trans hyz⟩

/-- The closure quotient maps canonically onto the Nerode quotient whenever
the closure is autonomous and carries the chosen bilan. -/
def closureQuotientToFuture
    {X Q O : Type*} (step : X → X) (reducedStep : Q → Q)
    (κ : X → Q) (bilan : X → O) (observe : Q → O)
    (hclosed : ∀ x, κ (step x) = reducedStep (κ x))
    (hfactor : ∀ x, bilan x = observe (κ x)) :
    Quotient (closureKernelSetoid κ) → Quotient (futureObsSetoid step bilan) :=
  Quotient.map id (by
    intro x y hxy
    exact autonomousClosure_implies_futureObsEquiv step reducedStep κ
      bilan observe hclosed hfactor hxy)

theorem closureQuotientToFuture_mk
    {X Q O : Type*} (step : X → X) (reducedStep : Q → Q)
    (κ : X → Q) (bilan : X → O) (observe : Q → O)
    (hclosed : ∀ x, κ (step x) = reducedStep (κ x))
    (hfactor : ∀ x, bilan x = observe (κ x)) (x : X) :
    closureQuotientToFuture step reducedStep κ bilan observe hclosed hfactor
      (Quotient.mk (closureKernelSetoid κ) x) =
        Quotient.mk (futureObsSetoid step bilan) x :=
  rfl

theorem closureQuotientToFuture_surjective
    {X Q O : Type*} (step : X → X) (reducedStep : Q → Q)
    (κ : X → Q) (bilan : X → O) (observe : Q → O)
    (hclosed : ∀ x, κ (step x) = reducedStep (κ x))
    (hfactor : ∀ x, bilan x = observe (κ x)) :
    Function.Surjective
      (closureQuotientToFuture step reducedStep κ bilan observe hclosed hfactor) := by
  intro q
  induction q using Quotient.inductionOn with
  | h x =>
      exact ⟨Quotient.mk (closureKernelSetoid κ) x,
        closureQuotientToFuture_mk step reducedStep κ bilan observe hclosed hfactor x⟩

section PolynomialJets

variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Iterated formal Lie derivatives in a commutative observable algebra. -/
def lieJet (D : Derivation R A A) (h : ι → A) (i : ι) : ℕ → A
  | 0 => h i
  | n + 1 => D (lieJet D h i n)

def jetGenerator (D : Derivation R A A) (h : ι → A) (r : ℕ)
    (p : ι × Fin (r + 1)) : A := lieJet D h p.1 p.2

/-- The algebra generated by all observable jets through order `r`. -/
def jetAlgebra (D : Derivation R A A) (h : ι → A) (r : ℕ) : Subalgebra R A :=
  Algebra.adjoin R (Set.range (jetGenerator D h r))

theorem jetAlgebra_generator (D : Derivation R A A) (h : ι → A)
    (r n : ℕ) (hn : n ≤ r) (i : ι) : lieJet D h i n ∈ jetAlgebra D h r :=
  Algebra.subset_adjoin ⟨⟨i, ⟨n, by omega⟩⟩, rfl⟩

/-- Sufficient data for a transverse degree obstruction. `restriction`
describes an equilibrium family; `admissible` packages the conditions that
make the coefficient bound stable under sums and products. The final two
fields describe strict degree growth along one sequence of Lie jets. -/
structure TransverseJetCriterion {B J : Type*} [CommRing B] [Algebra ℝ B]
    (D : Derivation ℝ B B) (h : J → B) where
  restriction : B →ₐ[ℝ] Polynomial ℝ
  equilibrium : ∀ p, restriction (D p) = 0
  extract : B → Polynomial ℝ
  admissible : ℕ → B → Prop
  constants : ∀ k c, admissible k (algebraMap ℝ B c)
  add : ∀ k p q, admissible k p → admissible k q → admissible k (p + q)
  mul : ∀ k p q, admissible k p → admissible k q → admissible k (p * q)
  generators : ∀ k n i, n ≤ k → admissible k (lieJet D h i n)
  degree_bound : ∀ k p, admissible k p → ∀ n, k + 1 < n → (extract p).coeff n = 0
  direction : J
  coefficient : ℝ
  coefficient_ne_zero : coefficient ≠ 0
  initial : extract (h direction) = Polynomial.C coefficient * Polynomial.X
  recurrence : ∀ n, extract (D (lieJet D h direction n)) =
    Polynomial.X * extract (lieJet D h direction n)

/-- The transverse obstruction excludes every finite stabilization of the
natural jet filtration. Its equilibrium hypothesis gives the intended
geometric setting, but the algebraic conclusion only uses the degree data. -/
theorem transverse_invariant_jetAlgebra_strict
    {B J : Type*} [CommRing B] [Algebra ℝ B]
    {D : Derivation ℝ B B} {h : J → B}
    (T : TransverseJetCriterion D h) (k : ℕ) :
    jetAlgebra D h k < jetAlgebra D h (k + 1) := by
  have hbound (p : B) (hp : p ∈ jetAlgebra D h k) : T.admissible k p := by
    change p ∈ Algebra.adjoin ℝ (Set.range (jetGenerator D h k)) at hp
    refine Algebra.adjoin_induction (p := fun p _ => T.admissible k p) ?_ ?_ ?_ ?_ hp
    · rintro p ⟨⟨i, n⟩, rfl⟩
      exact T.generators k n.val i (by omega)
    · intro c
      exact T.constants k c
    · intro p q hp hq hpa hqa
      exact T.add k p q hpa hqa
    · intro p q hp hq hpa hqa
      exact T.mul k p q hpa hqa
  have hnot : lieJet D h T.direction (k + 1) ∉ jetAlgebra D h k := by
    intro hp
    have hc := T.degree_bound k _ (hbound _ hp) (k + 2) (by omega)
    have hgrowth (n : ℕ) :
        T.extract (lieJet D h T.direction n) =
          Polynomial.C T.coefficient * Polynomial.X ^ (n + 1) := by
      induction n with
      | zero => simpa [lieJet] using T.initial
      | succ n ih =>
        change T.extract (D (lieJet D h T.direction n)) = _
        rw [T.recurrence, ih, pow_succ]
        ring
    rw [hgrowth, Polynomial.coeff_C_mul_X_pow] at hc
    simp only [add_assoc, ite_true] at hc
    exact T.coefficient_ne_zero hc
  have hle : jetAlgebra D h k ≤ jetAlgebra D h (k + 1) := by
    apply Algebra.adjoin_mono
    rintro p ⟨⟨i, n⟩, rfl⟩
    exact ⟨⟨i, ⟨n.val, by omega⟩⟩, rfl⟩
  apply lt_of_le_of_ne hle
  intro heq
  apply hnot
  rw [heq]
  exact jetAlgebra_generator D h (k + 1) (k + 1) le_rfl T.direction

#print axioms transverse_invariant_jetAlgebra_strict

/-- Stationarity at one step makes the algebra invariant under the derivation. -/
theorem jetAlgebra_derivation_stable (D : Derivation R A A) (h : ι → A)
    (r : ℕ) (hstop : jetAlgebra D h (r + 1) = jetAlgebra D h r)
    {a : A} (ha : a ∈ jetAlgebra D h r) : D a ∈ jetAlgebra D h r := by
  change a ∈ Algebra.adjoin R (Set.range (jetGenerator D h r)) at ha
  refine Algebra.adjoin_induction
    (p := fun x _ => D x ∈ jetAlgebra D h r) ?_ ?_ ?_ ?_ ha
  · rintro a ⟨⟨i, n⟩, rfl⟩
    change lieJet D h i (n.val + 1) ∈ jetAlgebra D h r
    rw [← hstop]
    exact jetAlgebra_generator D h (r + 1) (n.val + 1) (by omega) i
  · intro c
    simp
  · intro a b ha hb hda hdb
    simpa using (jetAlgebra D h r).add_mem hda hdb
  · intro a b ha hb hda hdb
    simpa [Derivation.leibniz, smul_eq_mul] using
      (jetAlgebra D h r).add_mem
        ((jetAlgebra D h r).mul_mem ha hdb)
        ((jetAlgebra D h r).mul_mem hb hda)

theorem jetAlgebra_all_jets (D : Derivation R A A) (h : ι → A)
    (r : ℕ) (hstop : jetAlgebra D h (r + 1) = jetAlgebra D h r)
    (i : ι) (n : ℕ) : lieJet D h i n ∈ jetAlgebra D h r := by
  induction n with
  | zero => exact jetAlgebra_generator D h r 0 (Nat.zero_le _) i
  | succ n ih =>
      exact jetAlgebra_derivation_stable D h r hstop ih

/-- Each coordinate of the reduced field is a polynomial in the finite jet
coordinates when the observation index type is finite. -/
theorem jetAlgebra_polynomial_field (D : Derivation R A A) (h : ι → A)
    (r : ℕ) (hstop : jetAlgebra D h (r + 1) = jetAlgebra D h r) :
    ∀ p : ι × Fin (r + 1), ∃ P : MvPolynomial (ι × Fin (r + 1)) R,
      MvPolynomial.aeval (jetGenerator D h r) P = D (jetGenerator D h r p) := by
  intro p
  have hm := jetAlgebra_derivation_stable D h r hstop
    (Algebra.subset_adjoin
      (show jetGenerator D h r p ∈ Set.range (jetGenerator D h r) from ⟨p, rfl⟩))
  change D (jetGenerator D h r p) ∈ Algebra.adjoin R (Set.range (jetGenerator D h r)) at hm
  rw [Algebra.adjoin_range_eq_range_aeval] at hm
  exact hm

theorem finite_jet_equiv_of_stabilization {B : Type*} [CommRing B] [Algebra R B]
    (D : Derivation R A A) (h : ι → A) (r : ℕ)
    (hstop : jetAlgebra D h (r + 1) = jetAlgebra D h r)
    (φ ψ : A →ₐ[R] B) :
    (∀ i n, φ (lieJet D h i n) = ψ (lieJet D h i n)) ↔
      ∀ i n, n ≤ r → φ (lieJet D h i n) = ψ (lieJet D h i n) := by
  constructor
  · intro h i n _
    exact h i n
  · intro hk i n
    have heq : ∀ a ∈ jetAlgebra D h r, φ a = ψ a := by
      intro a ha
      change a ∈ Algebra.adjoin R (Set.range (jetGenerator D h r)) at ha
      refine Algebra.adjoin_induction (p := fun x _ => φ x = ψ x) ?_ ?_ ?_ ?_ ha
      · rintro a ⟨⟨j, k⟩, rfl⟩
        exact hk j k.val (by omega)
      · intro c
        simp
      · intro a b ha hb h₁ h₂
        simp [h₁, h₂]
      · intro a b ha hb h₁ h₂
        simp [h₁, h₂]
    exact heq _ (jetAlgebra_all_jets D h r hstop i n)

theorem finite_polynomial_field_of_stabilization
    (D : Derivation R A A) (h : ι → A) (r : ℕ)
    (hstop : jetAlgebra D h (r + 1) = jetAlgebra D h r) :
    ∃ P : (ι × Fin (r + 1)) → MvPolynomial (ι × Fin (r + 1)) R,
      ∀ p, MvPolynomial.aeval (jetGenerator D h r) (P p) =
        D (jetGenerator D h r p) := by
  classical
  choose P hP using jetAlgebra_polynomial_field D h r hstop
  exact ⟨P, hP⟩

/-- The bridge to discrete future observations is explicit: it is not
automatic for a sampled continuous flow. -/
theorem future_equiv_of_finite_jets {X O : Type*} {B : Type*}
    [CommRing B] [Algebra R B]
    (step : X → X) (observe : X → O) (eval : X → (A →ₐ[R] B))
    (D : Derivation R A A) (h : ι → A) (r : ℕ)
    (hstop : jetAlgebra D h (r + 1) = jetAlgebra D h r)
    (hbridge : ∀ x y, FutureObsEquiv step observe x y ↔
      ∀ i n, eval x (lieJet D h i n) = eval y (lieJet D h i n))
    (x y : X) :
    FutureObsEquiv step observe x y ↔
      ∀ i n, n ≤ r → eval x (lieJet D h i n) = eval y (lieJet D h i n) := by
  rw [hbridge]
  exact finite_jet_equiv_of_stabilization D h r hstop (eval x) (eval y)

def finiteJetFingerprint {X B : Type*} [CommRing B] [Algebra R B]
    (eval : X → (A →ₐ[R] B)) (D : Derivation R A A) (h : ι → A) (r : ℕ)
    (x : X) (p : ι × Fin (r + 1)) : B :=
  eval x (jetGenerator D h r p)

theorem future_equiv_iff_fingerprint {X O : Type*} {B : Type*}
    [CommRing B] [Algebra R B]
    (step : X → X) (observe : X → O) (eval : X → (A →ₐ[R] B))
    (D : Derivation R A A) (h : ι → A) (r : ℕ)
    (hstop : jetAlgebra D h (r + 1) = jetAlgebra D h r)
    (hbridge : ∀ x y, FutureObsEquiv step observe x y ↔
      ∀ i n, eval x (lieJet D h i n) = eval y (lieJet D h i n))
    (x y : X) :
    FutureObsEquiv step observe x y ↔
      finiteJetFingerprint eval D h r x = finiteJetFingerprint eval D h r y := by
  rw [future_equiv_of_finite_jets step observe eval D h r hstop hbridge]
  constructor
  · intro h
    funext p
    exact h p.1 p.2.val (by omega)
  · intro h i n hn
    exact congrFun h ⟨i, ⟨n, by omega⟩⟩

/-- Under the explicit jet/future bridge, the finite-jet kernel is exactly
the future Nerode relation, not merely a sufficient condition for it. -/
def finiteJetQuotientEquiv {X O : Type*} {B : Type*}
    [CommRing B] [Algebra R B]
    (step : X → X) (observe : X → O) (eval : X → (A →ₐ[R] B))
    (D : Derivation R A A) (h : ι → A) (r : ℕ)
    (hstop : jetAlgebra D h (r + 1) = jetAlgebra D h r)
    (hbridge : ∀ x y, FutureObsEquiv step observe x y ↔
      ∀ i n, eval x (lieJet D h i n) = eval y (lieJet D h i n)) :
    Quotient (futureObsSetoid step observe) ≃
      Quotient (closureKernelSetoid (finiteJetFingerprint eval D h r)) :=
  Quotient.congr (Equiv.refl X)
    (fun x y => future_equiv_iff_fingerprint step observe eval D h r hstop hbridge x y)

#print axioms jetAlgebra_generator
#print axioms jetAlgebra_derivation_stable
#print axioms jetAlgebra_all_jets
#print axioms jetAlgebra_polynomial_field
#print axioms finite_jet_equiv_of_stabilization
#print axioms finite_polynomial_field_of_stabilization
#print axioms future_equiv_of_finite_jets
#print axioms future_equiv_iff_fingerprint
#print axioms finiteJetQuotientEquiv

end PolynomialJets

section Nonlinear

variable {R C₀ C₁ C₂ : Type*}
variable [CommRing R] [AddCommGroup C₀] [AddCommGroup C₁] [AddCommGroup C₂]
variable [Module R C₀] [Module R C₁] [Module R C₂]
variable (C : TransferComplex R C₀ C₁ C₂)

/-- Nonlinear quotient closure requires preservation of every gauge class,
not merely preservation of the zero class. -/
def PreservesGauge (Φ : C₁ → C₁) : Prop :=
  ∀ T U, GaugeEquiv C T U → GaugeEquiv C (Φ T) (Φ U)

/-- Transfers are future-indistinguishable when every iterate has the same
observable boundary. -/
def FutureGaugeEquiv (Φ : C₁ → C₁) (T U : C₁) : Prop :=
  ∀ n : ℕ, C.boundary₁ ((Φ ^[n]) T) = C.boundary₁ ((Φ ^[n]) U)

/-- Future indistinguishability is preserved by one step of the dynamics,
without requiring the dynamics to preserve the original gauge relation. -/
theorem futureGaugeEquiv_preserved (Φ : C₁ → C₁) {T U : C₁}
    (h : FutureGaugeEquiv C Φ T U) :
    FutureGaugeEquiv C Φ (Φ T) (Φ U) := by
  intro n
  simpa only [Function.iterate_succ_apply] using h n.succ

/-- Future indistinguishability agrees with gauge equivalence exactly when
the dynamics preserves gauge equivalence. -/
theorem futureGaugeEquiv_eq_gaugeEquiv_iff (Φ : C₁ → C₁) :
    FutureGaugeEquiv C Φ = GaugeEquiv C ↔ PreservesGauge C Φ := by
  constructor
  · intro h T U hTU
    have hfuture : FutureGaugeEquiv C Φ T U := by
      rw [h]
      exact hTU
    have hnext := futureGaugeEquiv_preserved C Φ hfuture
    apply (gaugeEquiv_iff_boundary_eq C (Φ T) (Φ U)).2
    exact hnext 0
  · intro h
    funext T U
    apply propext
    constructor
    · intro hfuture
      exact (gaugeEquiv_iff_boundary_eq C T U).2 (hfuture 0)
    · intro hTU
      have hiter : ∀ n : ℕ, GaugeEquiv C ((Φ ^[n]) T) ((Φ ^[n]) U) := by
        intro n
        induction n with
        | zero =>
            simpa only [Function.iterate_zero, id_eq] using hTU
        | succ n ih =>
            simpa only [Function.iterate_succ_apply'] using h _ _ ih
      intro n
      exact (gaugeEquiv_iff_boundary_eq C _ _).1 (hiter n)

def inducedGaugeFunction (Φ : C₁ → C₁) (h : PreservesGauge C Φ) :
    ObsSpace C → ObsSpace C :=
  Quotient.lift (fun T => (GaugeSpace C).mkQ (Φ T)) (by
    intro T U hTU
    apply (gaugeEquiv_iff_projection_eq C (Φ T) (Φ U)).1
    apply h T U
    exact ((GaugeSpace C).quotientRel_def).1 hTU)

theorem inducedGaugeFunction_apply (Φ : C₁ → C₁) (h : PreservesGauge C Φ)
    (T : C₁) :
    inducedGaugeFunction C Φ h ((GaugeSpace C).mkQ T) = (GaugeSpace C).mkQ (Φ T) :=
  rfl

theorem nonlinear_quotient_unique (Φ : C₁ → C₁) (F G : ObsSpace C → ObsSpace C)
    (hF : ∀ T, F ((GaugeSpace C).mkQ T) = (GaugeSpace C).mkQ (Φ T))
    (hG : ∀ T, G ((GaugeSpace C).mkQ T) = (GaugeSpace C).mkQ (Φ T)) :
    F = G := by
  funext q
  obtain ⟨T, rfl⟩ := (GaugeSpace C).mkQ_surjective q
  exact (hF T).trans (hG T).symm

theorem nonlinear_quotient_exists_unique_iff (Φ : C₁ → C₁) :
    (∃! F : ObsSpace C → ObsSpace C,
      ∀ T, F ((GaugeSpace C).mkQ T) = (GaugeSpace C).mkQ (Φ T)) ↔
      PreservesGauge C Φ := by
  constructor
  · rintro ⟨F, hF, _⟩
    intro T U hTU
    apply (gaugeEquiv_iff_projection_eq C (Φ T) (Φ U)).2
    rw [← hF T, ← hF U, (gaugeEquiv_iff_projection_eq C T U).1 hTU]
  · intro h
    refine ⟨inducedGaugeFunction C Φ h, inducedGaugeFunction_apply C Φ h, ?_⟩
    intro F hF
    exact nonlinear_quotient_unique C Φ F (inducedGaugeFunction C Φ h) hF
      (inducedGaugeFunction_apply C Φ h)

theorem preservesGauge_maps_kernel (Φ : C₁ → C₁) (h : PreservesGauge C Φ)
    (hzero : Φ 0 ∈ GaugeSpace C) :
    ∀ z ∈ GaugeSpace C, Φ z ∈ GaugeSpace C := by
  intro z hz
  have heq : GaugeEquiv C z 0 := by simpa [GaugeEquiv] using hz
  have hdiff := h z 0 heq
  have hadd := (GaugeSpace C).add_mem hdiff hzero
  simpa [GaugeEquiv] using hadd

end Nonlinear

section NonlinearCounterexample

/-- Projection onto the first coordinate, with no nonzero face boundaries. -/
def coordinateComplex : TransferComplex ℝ ℝ (ℝ × ℝ) ℝ where
  boundary₁ := LinearMap.fst ℝ ℝ ℝ
  boundary₂ := 0
  boundary_comp := by simp

def nonlinearKernelMap (x : ℝ × ℝ) : ℝ × ℝ := (x.1 * x.2, 0)

theorem nonlinearKernelMap_maps_kernel :
    ∀ x ∈ GaugeSpace coordinateComplex, nonlinearKernelMap x ∈ GaugeSpace coordinateComplex := by
  intro x hx
  change x.1 = 0 at hx
  change x.1 * x.2 = 0
  rw [hx, zero_mul]

theorem nonlinearKernelMap_not_preservesGauge :
    ¬ PreservesGauge coordinateComplex nonlinearKernelMap := by
  intro h
  have hab : GaugeEquiv coordinateComplex (1, 0) (1, 1) := by
    simp [GaugeEquiv, coordinateComplex]
  have hbad := h (1, 0) (1, 1) hab
  norm_num [GaugeEquiv, coordinateComplex, nonlinearKernelMap] at hbad

theorem nonlinearKernelMap_strict_future_refinement :
    GaugeEquiv coordinateComplex (1, 0) (1, 1) ∧
      ¬ FutureGaugeEquiv coordinateComplex nonlinearKernelMap (1, 0) (1, 1) := by
  constructor
  · simp [GaugeEquiv, coordinateComplex]
  · intro h
    have hbad := h 1
    norm_num [FutureGaugeEquiv, coordinateComplex, nonlinearKernelMap] at hbad

end NonlinearCounterexample

section Burgers

/-- The quadratic vector field is the existing Burgers tensor on `Fin 3`. -/
def burgersFiniteRate (a : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  ∑ j, ∑ q, burgersTensor3 i j q * a j * a q

theorem burgersFiniteRate_eq_convection (u : ℕ → ℝ) (i : Fin 3) :
    burgersFiniteRate (fun k => u k.val) i = burgers3Convection u i.val := by
  fin_cases i <;>
    simp [burgersFiniteRate, burgersTensor3, burgers3Tensor,
      burgers3Convection, Fin.sum_univ_three, Finset.sum_range_succ]

def burgersTransfer (a : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  quadraticTransfer (fun _ => 1) burgersTensor3 a

def burgersModalProfile (a : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  ∑ j, burgersTransfer a i j

theorem burgersModalProfile_zero_formula (a : Fin 3 → ℝ) :
    burgersModalProfile a 0 =
      2 * (a 0) ^ 2 * a 1 + 2 * a 0 * a 1 * a 2 := by
  simp [burgersModalProfile, burgersTransfer, quadraticTransfer,
    burgersTensor3, burgers3Tensor, Fin.sum_univ_three]
  ring

/-- Physical directional derivative of the first modal transfer balance. -/
def burgersModalProfileZeroRate (a : Fin 3 → ℝ) : ℝ :=
  4 * a 0 * burgersFiniteRate a 0 * a 1 +
    2 * (a 0) ^ 2 * burgersFiniteRate a 1 +
    2 * (burgersFiniteRate a 0 * a 1 * a 2 +
      a 0 * burgersFiniteRate a 1 * a 2 +
      a 0 * a 1 * burgersFiniteRate a 2)

/-- Any curve tangent to the Burgers field has this exact transfer-balance
derivative; no existence of a global solution is assumed. -/
theorem burgersModalProfileZero_hasDerivAt
    (a : ℝ → Fin 3 → ℝ) (t : ℝ)
    (h0 : HasDerivAt (fun s => a s 0) (burgersFiniteRate (a t) 0) t)
    (h1 : HasDerivAt (fun s => a s 1) (burgersFiniteRate (a t) 1) t)
    (h2 : HasDerivAt (fun s => a s 2) (burgersFiniteRate (a t) 2) t) :
    HasDerivAt (fun s => burgersModalProfile (a s) 0)
      (burgersModalProfileZeroRate (a t)) t := by
  have hf : (fun s => burgersModalProfile (a s) 0) =
      fun s => 2 * (a s 0) ^ 2 * a s 1 + 2 * a s 0 * a s 1 * a s 2 := by
    funext s
    exact burgersModalProfile_zero_formula (a s)
  rw [hf]
  have h := (((h0.pow 2).mul h1).const_mul (2 : ℝ)).add
    (((h0.mul h1).mul h2).const_mul (2 : ℝ))
  convert h using 1
  · ext s
    dsimp
    ring
  · simp [burgersModalProfileZeroRate, burgersFiniteRate, burgersTensor3,
      burgers3Tensor, Fin.sum_univ_three]
    ring

def burgersInitialA : Fin 3 → ℝ := ![1, 0, 0]
def burgersInitialB : Fin 3 → ℝ := ![0, 0, 1]

/-- The two states even have identical transfers and identical total
quadratic energy, but different physical derivatives of the modal balance. -/
theorem burgers_same_transfer_different_dynamics :
    burgersTransfer burgersInitialA = burgersTransfer burgersInitialB ∧
    (∑ i, burgersInitialA i ^ 2) = ∑ i, burgersInitialB i ^ 2 ∧
    burgersModalProfileZeroRate burgersInitialA = -2 ∧
    burgersModalProfileZeroRate burgersInitialB = 0 := by
  constructor
  · funext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [burgersTransfer, burgersInitialA, burgersInitialB,
        quadraticTransfer, burgersTensor3, burgers3Tensor, Fin.sum_univ_three]
  · norm_num [burgersInitialA, burgersInitialB, burgersModalProfileZeroRate,
      burgersFiniteRate, burgersTensor3, burgers3Tensor, Fin.sum_univ_three]

/-- Neither the transfer itself nor its modal divergence determines the
physical derivative of the first modal divergence. -/
theorem burgers_no_closed_modal_dynamics :
    ¬ ∃ F : (Fin 3 → ℝ) → ℝ,
      ∀ a, F (burgersModalProfile a) = burgersModalProfileZeroRate a := by
  rintro ⟨F, hF⟩
  have h := burgers_same_transfer_different_dynamics
  have hprofile : burgersModalProfile burgersInitialA = burgersModalProfile burgersInitialB := by
    funext i
    simp [burgersModalProfile]
    rw [h.1]
  have hA := hF burgersInitialA
  have hB := hF burgersInitialB
  rw [hprofile, h.2.2.1] at hA
  rw [h.2.2.2] at hB
  linarith

theorem burgers_no_transfer_dynamics :
    ¬ ∃ F : (Fin 3 → Fin 3 → ℝ) → ℝ,
      ∀ a, F (burgersTransfer a) = burgersModalProfileZeroRate a := by
  rintro ⟨F, hF⟩
  have h := burgers_same_transfer_different_dynamics
  have hA := hF burgersInitialA
  have hB := hF burgersInitialB
  rw [h.1, h.2.2.1] at hA
  rw [h.2.2.2] at hB
  linarith

end Burgers

end SpectralGaugeQuotient

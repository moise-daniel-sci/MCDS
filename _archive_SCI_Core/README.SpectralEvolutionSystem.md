#  `MCDS_Lean` — Universal Spectral Evolution, Structure ↔ Invariant Duality, and Minimal Realizing Machines for Dissipative PDEs in Lean 4

[![Lean 4](https://shields.io)](https://github.io)
[![Mathlib](https://shields.io)](https://github.com)
[![Sorry Count](https://shields.io)](#verification--axiom-audit)
[![Axioms](https://shields.io)](#verification--axiom-audit)

**`MCDS_Lean`** is a machine-checked formal verification corpus in **Lean 4** comprising **over 12,060 lines of verified code** (`0 sorry`, strictly built on standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`).

Rather than studying evolutionary partial differential equations (PDEs) purely through analytic regularity or individual equations, this library develops a **categorical, spectral, and architectural theory of dynamical systems**: it strips away specific differential operators to uncover the **canonical minimal realizing machine** capable of generating the observed dissipative dynamics.

---

## 1. Repository Architecture

The corpus is organized into two main files:

1. **`PhysiqueTransmediane.lean`** (~4,720 lines, 120 theorems)  
   * Establishes the **strict non-redundancy** of the dissipative-spectral quadruplet $(E, \mathcal{D}, \mathcal{S}, \mathrm{Eq})$ via explicit forgetful counterexamples (`quadruplet_is_strictly_minimal`).
   * Eliminates the ambient state space $X$ in favor of an autonomous, support-free category of pure dissipative-spectral signatures possessing a universal terminal attractor $\Sigma_{\mathbf{0}}$.
   * Models active and transmedian interfaces with impedance jumps.

2. **`SpectralEvolutionSystem.lean`** (~7,347 lines, **70 structured sections**, **50 formal milestones**)  
   * Formalizes the bidirectional architecture linking PDE structures, orbital quotients, hidden spectral memory, discrete dissipative action, and canonical **Nerode–Kalman minimal realizing machines**.

---

## 2. Six-Layer Mathematical Architecture (`SpectralEvolutionSystem.lean`)

### Layer I — Unified Spectral Evolution & Canonical PDE Instantiations (Sections 1–46)
* **Abstract Spectral Flows (`SpectralEvolutionSystem`, `SpectralFlow`)**: Axiomatizes state spaces, modal decompositions, modal energies $E_k(u) = |a_k(u)|^2$, and energy-dissipation balance laws.
* **Concrete PDE Realizations**:
  * **1D & Multi-D Heat / Diffusion Equations** ($\gamma = 1$, exponential spectral decay).
  * **1D Conservative Wave Equations** (modal energy sphere conservation).
  * **Stokes & Navier–Stokes Dissipative Enstrophy Regimes**.
  * **Integrable Lax Pairs, Manley–Rowe Triads & Nekhoroshev Stability**.
  * **Nonlinear PDE 079 & Transmedian Active Media** ($\gamma = 1$ under interface impedance jumps).
  * **Vibrating String with Dry Coulomb Friction** (sublinear critical exponent $\gamma = 2/3$, finite-time extinction, and non-trivial sticking equilibrium set $\mathrm{Eq} \subsetneq \{\mathcal{D} = 0\}$).

---

### Layer II — Bidirectional `Structure ↔ Invariant` Duality (Sections 47–52, Milestones 27–32)
Inverts the classical directional perspective (`Structure → Invariant`) to establish its topological and categorical converse (`Invariant → Structure`):

| Section | Milestone | Core Formal Result | Main Theorem Identifier |
| :--- | :--- | :--- | :--- |
| **47** | **27** | Every scalar invariant factors uniquely through the orbital quotient $\Phi : S.\mathrm{State} \to \mathrm{Quotient}(\mathrm{orbitSetoid}\ F)$; modal factorization characterizes `ConservativeSpectralFlow`. | `universal_invariant_orbit_factorization`<br>`structure_iff_modal_orbit_factorization` |
| **48** | **28** | A global point attractor forces every continuous invariant to be constant; any non-constant continuous invariant topologically obstructs global attraction. | `global_point_attractor_forces_trivial_continuous_invariants` |
| **49** | **29** | Level sets $Q^{-1}(\{c\})$ of continuous invariants are closed and flow-invariant, trapping $\omega$-limit sets and isolating local basins. | `invariantLevelSet_isClosed_and_flowInvariant`<br>`distinct_invariant_levels_isolate_basins` |
| **50** | **30** | Families of continuous invariants $\{Q_i\}$ foliate phase space into disjoint closed invariant strata $M_c = \bigcap_i Q_i^{-1}(\{c_i\})$. | `distinct_invariantStrata_isolate_tori` |
| **51** | **31** | **Birkhoff–Kronecker Completeness**: On any topologically minimal stratum $M_c$, every orbit is dense and no independent continuous invariant can survive. | `minimal_stratum_every_orbit_is_dense`<br>`minimal_stratum_forces_constant_continuous_invariants` |
| **52** | **32** | Global synthesis unifying all five reciprocal laws with explicit axiom audit. | `universal_structure_invariant_duality_synthesis` |

---

### Layer III — Geometry of $\mathrm{Im}(\Phi)$: The "Dissipative Hilbert V" Program (Sections 53–58, Milestones 33–38)
Characterizes the exact image of the extraction functor $\Phi$ inside the space of abstract support-free trajectories (`AdmissibleDissipativeSignature`):

* **Universal Realizability Completeness (Section 53)**: Every signature satisfying internal positivity, spectral summability $E_n = \sum_k S_{n,k}$, and energy balance $E_{n+1} + D_n \le E_n$ is dynamically realizable (`admissible_signature_is_realizable`).
* **Thermodynamic Obstructions & Absorbance (Section 53)**: Cumulative dissipation is bounded by initial energy ($\sum_{n=0}^\infty D_n \le E_0$, $D_n \to 0$), and $E_{n_0} = 0$ forces permanent future extinction ($E_m = 0, S_{m,k} = 0$ for all $m \ge n_0$).
* **Strict Complexity Stratification (Sections 54–57)**: Establishes strict inclusions
  $$\mathrm{Class}_1 \subsetneq \mathrm{Class}_2 \subsetneq \mathrm{Class}_0$$
  separating autonomous linear contraction semigroups on $\ell^2(\mathbb{N})$ (`Class1`, $\gamma = 1$), energy-Markovian nonlinear flows (`Class2`, finite-time extinction), and forced non-autonomous trajectories (`Class0`), indexed by `realizationRank`.
* **Functoriality & Hidden-Mode Rank Jump (Section 58)**: Proves monotonicity of `realizationRank` under modal factor morphisms on `Class1`, sub-max behavior under orthogonal direct sums $\Sigma_1 \oplus \Sigma_2$, and demonstrates that **masking an active mode of a `Class2` system causes the apparent rank to jump from $2$ to $\top$** (`hidden_mode_memory_explains_rank_jump`).

---

### Layer IV — Hidden Spectral Memory & Internal Clock Complexity (Sections 59–62, Milestones 39–42)
* **Hidden Spectral Dimension (`hiddenModeDimension`, Sections 59–60)**: Defines the minimal number $d \in \mathbb{N}$ of invisible modes needed to restore autonomous Markovian closure (`HasHiddenModeAutonomousCompletion`), proving:
  1. **Intrinsic Zero-Cost Characterization**: $\mathrm{hiddenModeDimension}(\Sigma) = 0 \iff \Sigma \in \mathrm{Class}_2$ (`hiddenModeDimension_eq_zero_iff`).
  2. **Observability Loss Bound**: Masking $m$ active modes increases hidden dimension by at most $m$:
     $$\mathrm{hiddenModeDimension}(\Sigma_{\mathrm{obs}}) \le \mathrm{hiddenModeDimension}(\Sigma_{\mathrm{full}}) + m$$
     (`hiddenModeDimension_le_of_masked_modes`).
  3. **Resolution of the Rank-$\top$ Paradox**: Exhibits an explicit signature with naive `realizationRank = ⊤` whose exact hidden mode dimension is $1$ (`hiddenModeDimension_exact_one_witness`).
* **Plateau Rigidity & Hidden Clock Complexity (`hiddenClockComplexity`, Sections 61–62)**: Proves that an observable energy/modal plateau of length $L + 1$ followed by a strict drop forces the extension energy $E_{\mathrm{ext}}$ to strictly decrease at every step of the plateau (`plateau_forces_strictly_decreasing_extension_energy`): **hidden energy acts as a forced internal clock**, requiring at least $L + 1$ distinct internal hidden-clock states and diverging beyond any finite bound (`unbounded_hiddenClockComplexity_theorem`).

---

### Layer V — Discrete Dissipative Action & Architectural Elegance (Sections 63–66, Milestones 43–46)
* **Discrete Dissipative Action & Auditability (Section 63)**: Defines $\mathcal{A}_{\mathrm{diss}}(\Sigma, N) = \sum_{n < N} D_n$, proving the universal thermodynamic budget bound $\mathcal{A}_{\mathrm{diss}}(\Sigma, N) \le E_0 - E_N$ (`discrete_dissipative_action_upper_bound`) and characterizing exact saturation ($\mathcal{A}_{\mathrm{diss}} = E_0 - E_N \iff \forall n < N,\ E_{n+1} + D_n = E_n$, zero unmodeled energy leakage).
* **Total Architectural Action (Section 64)**: Combines operational thermodynamic cost and structural design cost (`totalArchitecturalAction`), formalizing the **Optimal Control Architecture Elegance Principle** (`optimal_control_architecture_elegance_theorem`).
* **Dynamic Information Dimension & Architectural Depth (Sections 65–66)**: Introduces `dynamicInformationDimension` (minimal state-information register size needed to predict step $n+1$), proves `dynamicInformationDimension Sig ≤ hiddenModeDimension Sig`, defines `ArchitecturallyEquivalent`, and proves invariance of `architecturalDepth` across minimal machine realizations (`architecturallyEquivalent_preserves_architecturalDepth`).

---

### Layer VI — Canonical Nerode–Kalman Minimal Realizing Machines (Sections 67–70, Milestones 47–50)
Replaces differential equations by the **smallest abstract state machine** capable of generating the observable trajectory:

* **Nerode–Kalman Future Indiscernibility & Quotient Machine (Section 67)**: Defines the equivalence relation $n \sim_{\mathrm{NK}} m$ of identical future trajectories $(E_{n+t}, D_{n+t}, S_{n+t, \cdot})_{t \ge 0}$ and constructs the canonical state space `MinimalMachineState Sig := Quotient (nerodeSetoid Sig)` with shift transition `minimalStep Sig` (`canonical_minimal_machine_reproduces_signature`).
• Kalman Universal Reduction Theorem (Section 68): Proves that every autonomous realizing machine $(X, \mathrm{step}, x_0)$ projects canonically, surjectively, and uniquely onto (MinimalMachineState Sig, minimalStep Sig) (kalman_minimal_machine_surjective_projection, kalman_minimal_projection_unique).
• Finite Automaton vs. Infinite Machine Dichotomy (Section 69):
	• Finite-Time Extinction $\implies$ Finite Automaton: Any signature reaching $E_{n_0} = 0$ (such as the vibrating string with dry Coulomb friction, $\gamma = 2/3$) collapses onto an absorbing equilibrium state and is realized by a finite-state automaton (finite_time_extinction_implies_finite_minimal_machine).
	• Strict Energy Decay $\implies$ Infinite Machine: Any strictly dissipative flow ($E_{n+1} < E_n$ for all $n$, such as linear heat diffusion, $\gamma = 1$) requires an infinite-state minimal machine (strictly_decreasing_energy_implies_infinite_minimal_machine).
• 50th Milestone Grand Synthesis (Section 70): Certifies all five architectural pillars in a single unified theorem: minimal_realizing_machine_grand_synthesis.

## 3. Verification & Axiom Audit

Every theorem across all **70 sections (50 milestones)** is verified by Lean 4 with **zero `sorry`** and audited via `#print axioms`. All synthesis theorems depend **exclusively on the three standard axioms of Lean 4**:

```lean
propext
Classical.choice
Quot.sound
```

### Building the Project

1. Install Lean 4 (matching `lean-toolchain`) and `lake`.
2. Build the entire repository:
   ```bash
   lake build
   ```
3. Confirm zero `sorry` occurrences across all source files:
   ```bash
   grep -rn "sorry" .
   ```

---

## 4. Citation

If you use or build upon this formalization in your research, please cite the repository / Zenodo archive:

```bibtex
@misc{daniel_mcds_lean_2026,
  author       = {Daniel, Moïse},
  title        = {MCDS\_Lean: Universal Structure-Invariant Duality, Hidden Spectral Memory, and Minimal Nerode-Kalman Realizing Machines for Dissipative PDEs in Lean 4},
  year         = {2026},
  howpublished = {Lean 4 Formal Verification Corpus (PhysiqueTransmediane.lean & SpectralEvolutionSystem.lean)},
  note         = {70 sections, 50 milestones, >12,060 lines, 0 sorry}
}
```

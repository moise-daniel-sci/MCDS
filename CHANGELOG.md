# Changelog — MCDS_Lean

## [v4.0-zenodo-v2] — 2026-12-29

- Consolidated archive through the milestone designated Pillar LXV; previous deposit: 10.5281/zenodo.25700775.
- Includes P1–P12 in `AutonomousSpectralStabilityPillarLXV.lean`; no new proof development.
- Corrected two malformed imports and three empty import lines in the convenience root `MCDS.lean`.
- Removed the obsolete `vendor/leancert` entry and aligned the package name in the manifest with the current `lakefile.lean`; retained all Git dependency revisions.
- Updated citation, README, metadata and reproducibility instructions; added the existing-license notice and numerical validation report.
- The current milestone numbering was retained; a distinct Pillar LIV was not identified in the archive. This is a packaging audit, not a new Lean build or certification.

## Historical repository releases (separate versioning scheme)

All notable changes to this repository are documented in this file.

## [v5.0.0] — 2026-12-14

### Added
- **`MCDS/RelationalDifferentialCoupling.lean` (Fourth Structural Law):**
  Formalizes finite antisymmetric relational exchange on `ZMod N`, exact conservation of the structural invariant `K = I + (rho / gamma) * M` under zero-mean forcing (`structuralInvariantK_conserved`), vanishing relational drag on uniform translations (`uniform_state_zero_relational_drag`), selective shear dissipation (`ringLaplacian_damping_work_nonpos`), and the explicit counterexample showing antisymmetry alone does not imply dissipation (`antisymmetry_does_not_imply_dissipation`).
- **`MCDS/LUSE.lean` (Universal Law of Spectral Evolution Systems — LUSE):**
  Unifies all four certified LUSE pillars with the Fourth Structural Law into `LUSE.luse_master_unification_theorem`:
  - **(a)** Homological phase obstruction (`TriadHomology`, `finrank = 3`) and finite global spectral closure (`HasFiniteGlobalSpectralSupport`).
  - **(b)** Canonical strong representation on minimal realizing machines (`minimal_machine_intrinsic_energy_balance`) with zero global injection cost under antisymmetric relational flux.
  - **(c)** Categorical tier rigidity (`machineHom_unique`), complexity-profile isomorphism invariance, and `RealizabilityClass2` minimality (`depth = 0`).
  - **(d)** Analytical absorbing-ball confinement (`luse_absorbing_ball_confinement`: `E(t) <= R^2` for `R^2 >= F / lam` under `E'(t) <= -lam * E(t) + F`).
- Root imports updated in `MCDS.lean` and `PublicationAudit.lean`.

### Verified
- `lake -f lakefile.lean --wfail build` passes with zero errors, zero warnings, and zero `sorry`.
- `#print axioms LUSE.luse_master_unification_theorem` and `PublicationAudit` depend strictly on `[propext, Classical.choice, Quot.sound]`.

## [v2.2-zenodo-25150208] — 2026-12-13
- Published software record on Zenodo ([DOI 10.5281/zenodo.25150208](https://doi.org/10.5281/zenodo.25150208)).
- Certified EDP 079 conditional dissipative closure (`EDP079.edp079Galerkin_energy_datum_spectral_H2_H3`) and 16,323 audited declarations.

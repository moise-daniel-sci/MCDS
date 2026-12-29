import _archive_SCI_Core.loi_079
import Lean
import LeanCertSmoke
import MCDS.AdSCFT.AdSCFT_ScalarDictionary
import MCDS.AspectThreeFrontiers
import MCDS.CasimirRegularizationP10
import MCDS.CosmologicalRedshiftRGLP10
import MCDS.CovariantGeneratorAction
import MCDS.CycleICoherenceDynamicsP10
import MCDS.CycleIIIMetaCoherenceP10
import MCDS.CycleIIQuadritStructureP10
import MCDS.CycleIVTransFoundationP10
import MCDS.DanielEquationAndRGLP10
import MCDS.DeBroglieDispersionClosure
import MCDS.DiracHopfChargeQuantization
import MCDS.DynamicClosuresP12
import MCDS.EDP079AnalyticalA0AndCoupledSpectrumP10
import MCDS.EDP079BaryogenesisBridgeP10
import MCDS.EDP079BaryogenesisFunctionalOrderP10
import MCDS.EDP079BiharmonicModesP9
import MCDS.EDP079BiharmonicODEP9
import MCDS.EDP079BoltzmannFreezeAndLISAP10
import MCDS.EDP079ChiralAnomalyKappaP10
import MCDS.EDP079CoerciveResolventP10
import MCDS.EDP079ComplexPhaseP10
import MCDS.EDP079Covariant3D1P10
import MCDS.EDP079CubicBeamFamilyBP10
import MCDS.EDP079CurvatureDualP10
import MCDS.EDP079DistributionalPrimitiveP9
import MCDS.EDP079DynamicalBaryoDerivationP10
import MCDS.EDP079GalacticScalingP10
import MCDS.EDP079GalerkinAccelerationTimeP10
import MCDS.EDP079GalerkinCompactness
import MCDS.EDP079GalerkinCounterexample
import MCDS.EDP079GalerkinForceDualP10
import MCDS.EDP079GalerkinH02AdjointP10
import MCDS.EDP079GalerkinH02ProjectionP10
import MCDS.EDP079GalerkinLimit
import MCDS.EDP079GalerkinLyapunov
import MCDS.EDP079GalerkinModalBridgeP10
import MCDS.EDP079GalerkinP3Assembly
import MCDS.EDP079GalerkinP3Identification
import MCDS.EDP079GalerkinP3Physical
import MCDS.EDP079GalerkinP4ModalBalance
import MCDS.EDP079GalerkinP4WeakCompactness
import MCDS.EDP079GalerkinPotentialUniformP10
import MCDS.EDP079GalerkinUniformity
import MCDS.EDP079GalerkinVirialA2
import MCDS.EDP079GalerkinVirialFlux
import MCDS.EDP079GramAmbiguityP10
import MCDS.EDP079GronwallChain
import MCDS.EDP079GWAnisotropicStressP10
import MCDS.EDP079HighRedshiftJWSTPredictionP10
import MCDS.EDP079IndurationScreeningP10
import MCDS.EDP079IntrinsicCoercivityP14
import MCDS.EDP079KerrStrongFieldBridgeP10
import MCDS.EDP079MatterAssemblyAndHomochiralityP10
import MCDS.EDP079ShiftedDissipativityP10
import MCDS.EDP079Spatial3DDerivationsP17
import MCDS.EDP079SpectralBridge
import MCDS.EDP079SpectralDimensionP10
import MCDS.EDP079SpectralEigenGalerkin
import MCDS.EDP079SpectralFractionH1
import MCDS.EDP079TangentResolventP10
import MCDS.EDP079TopologicalSolitonsAndEtaBP10
import MCDS.EDP079TransportResolventP10
import MCDS.EDP079UniversalBrickAlgebraP10
import MCDS.EDP079WeakDualEstimateP10
import MCDS.EntanglementAreaEmergence
import MCDS.EntanglementSpacetimeEmergence
import MCDS.GaussianSolitonExactP13
import MCDS.GeometrieEffectiveSystemesDissipatifs
import MCDS.HopfWeylExactLimitP15
import MCDS.HorizonAdvenanceAcousticBridgeP10
import MCDS.InterRegimeClosureLawP10
import MCDS.KagomeFractionalPlateaus
import MCDS.LivingOperatorPhiP10
import MCDS.Loi19AdvenanceP10
import MCDS.Loi20SaturationP10
import MCDS.LUSE
import MCDS.MCDSGrandUnification
import MCDS.MeissnerSwihartBridge
import MCDS.NerodeAnalytic
import MCDS.NonLocalCoherenceProjection
import MCDS.NumericsAndConformal
import MCDS.PopescuRohrlichNoSignaling
import MCDS.RegularBlackHoleDeSitterP10
import MCDS.RegularHorizonThermodynamics
import MCDS.RelationalDifferentialCoupling
import MCDS.RiemannSpectralClosure
import MCDS.SpectralBurgersClosure
import MCDS.SpectralBurgersTransfer
import MCDS.SpectralDissipationInvariant
import MCDS.SpectralGaugeDimension
import MCDS.SpectralGaugeDynamics
import MCDS.SpectralGaugeQuotient
import MCDS.SpectralMassFixedPoint
import MCDS.SpectralPairwiseTransfer
import MCDS.SpectralTriadHomology
import MCDS.TimeFirstAdvenanceAudit
import MCDS.UnifiedClosureDuality
import MCDS.VacuumCatastropheResolutionP10
import MCDS_Complet
import MCDSLean
import MCDSLean.Basic
import src.Loi079

/-! Audit des dépendances axiomatiques de toutes les déclarations du corpus,
y compris les déclarations privées et générées, et non seulement ses synthèses. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let roots := #[`MCDS, `MCDS_Complet, `LeanCertSmoke, `MCDSLean, `src,
    `_archive_SCI_Core]
  let mut checked : Nat := 0
  let mut used : Array Name := #[]
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let moduleName := env.header.moduleNames[idx.toNat]!
      if roots.any (·.isPrefixOf moduleName) then
        checked := checked + 1
        let axioms ← liftCoreM (collectAxioms name)
        for dependency in axioms do
          unless allowed.contains dependency do
            throwError "{name} depends on a nonstandard dependency: {dependency}"
          unless used.contains dependency do
            used := used.push dependency
  unless checked > 0 do
    throwError "Publication dependency audit checked no declarations"
  unless allowed.all used.contains do
    throwError "Publication dependency audit did not recover the expected standard set"
  logInfo m!"Publication dependency audit: {checked} declarations; only {allowed}"

#print axioms MCDS.EDP079Unifie.ultimate_active_vacuum_spectral_unification
#print axioms MCDS.EDP079Unifie.edp079_unifie_familyA_acceleration_uniform_L2
#print axioms MCDS.EDP079Unifie.edp079_unifie_familyB_acceleration_uniform_L2
#print axioms EDP079.edp079_galactic_mass_nu_lt_iff
#print axioms EDP079.edp079_planar_spectral_dimension_high_fraction
#print axioms EDP079.edp079_rar_asymptotic_error_bounds
#print axioms EDP079.edp079_faster_exponential_amplification
#print axioms EDP079.edp079_hubble_shift_tendsto_zero
#print axioms EDP079.covariantPrincipalSymbol_lorentz_invariant
#print axioms EDP079.active_vacuum_radiative_transparency
#print axioms EDP079.infrared_newtonian_crossover_iff
#print axioms EDP079.coupled_freq_ratio_strict_lt_free_law
#print axioms EDP079.high_redshift_a0_enhancement
#print axioms EDP079.btfr_velocity_fourth_power_shift
#print axioms EDP079.edp079_convective_baryogenesis_triggers_barm
#print axioms EDP079.topological_energy_bogomolny_bound
#print axioms EDP079.abInitioEtaB_pos
#print axioms EDP079.canonical_functional_order_produces_baryogenesis
#print axioms EDP079.order_inversion_annihilates_baryogenesis
#print axioms EDP079.high_density_newtonian_recovery
#print axioms EDP079.matter_assembly_cascade_certified
#print axioms EDP079.convective_window_selects_matter_and_kills_antimatter
#print axioms EDP079.dynamical_extinction_envelope_bound
#print axioms EDP079.dynamical_selection_feeds_matter_cascade
#print axioms EDP079.inter_regime_transition_preserves_chain
#print axioms EDP079.nuclear_magic_numbers_from_shell_closures
#print axioms EDP079.minimal_neutral_cluster_card
#print axioms EDP079.dimensionlessMassRatio_strictMono
#print axioms EDP079.boltzmannFreezeFactor_strictAnti
#print axioms EDP079.gwSpectralEnvelope_causal_ir_bound
#print axioms EDP079.gwPeakAmplitudeH2_pos
#print axioms EDP079.gwPeakAmplitudeH2_le_bbn_cap
#print axioms EDP079.derivedKappa_pos_of_jarlskog_phase
#print axioms EDP079.chiral_anomaly_selects_matter_branch
#print axioms EDP079.kerrRegularizedMass_bounds
#print axioms EDP079.kerr_to_galactic_three_regime_hierarchy

-- Piliers XII à XV : Fermetures dynamiques, constantes gaussiennes exactes, coercivité H² intrinsèque et limite de Weyl sur S²
#print axioms MCDS.DynamicClosuresP12.lyapunov_exponential_convergence_to_Rs
#print axioms MCDS.DynamicClosuresP12.hopf_infinite_heat_trace_uv_bounds
#print axioms MCDS.DynamicClosuresP12.rescaled_modal_second_deriv_lebesgue_l2_scaling
#print axioms MCDS.DynamicClosuresP12.lebesgue_biharmonic_integral_prevents_collapse
#print axioms MCDS.GaussianSolitonExactP13.gaussian_second_moment
#print axioms MCDS.GaussianSolitonExactP13.gaussian_fourth_moment
#print axioms MCDS.GaussianSolitonExactP13.gaussian_biharmonic_constant_exact
#print axioms MCDS.GaussianSolitonExactP13.gaussian_soliton_explicit_non_collapse
#print axioms MCDS.EDP079IntrinsicCoercivityP14.heisenberg_uncertainty_1d_from_ibp
#print axioms MCDS.EDP079IntrinsicCoercivityP14.gagliardo_nirenberg_h1_h2_interpolation
#print axioms MCDS.EDP079IntrinsicCoercivityP14.universal_h2_curvature_lower_bound
#print axioms MCDS.EDP079IntrinsicCoercivityP14.smooth_decaying_edp079_solution_prevents_collapse
#print axioms MCDS.HopfWeylExactLimitP15.hopf_heat_trace_sharp_lower_bound
#print axioms MCDS.HopfWeylExactLimitP15.hopf_heat_trace_sharp_upper_bound
#print axioms MCDS.HopfWeylExactLimitP15.hopf_weyl_exact_uv_limit_one

-- Pilier XVII : Dérivation par Fubini des identités de divergence et de Green sur ℝ³
#print axioms MCDS.EDP079Spatial3DDerivationsP17.derive_3d_coord_heisenberg_ibp
#print axioms MCDS.EDP079Spatial3DDerivationsP17.derive_3d_divergence_ibp
#print axioms MCDS.EDP079Spatial3DDerivationsP17.derive_3d_coord_green_ibp
#print axioms MCDS.EDP079Spatial3DDerivationsP17.derive_3d_green_ibp
#print axioms MCDS.EDP079Spatial3DDerivationsP17.smooth_decaying_3d_dissipative_field_prevents_collapse

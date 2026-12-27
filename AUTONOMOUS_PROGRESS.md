# Suivi autonome EDP 079 — Fusion

## Clôture conditionnelle H1–H4

`edp079Galerkin_energy_datum_spectral_H2_H3` construit les trajectoires,
une extraction commune et une solution faible avec réalisation spectrale.
Sous les signes, la régularité des données et la petitesse virielle
explicités dans [le manuscrit](MCDS/EDP079FermetureSpectrale.md), H1–H4
sont démontrées : équations finies, récupération forte des deux champs
de vitesse, absence de concentration de dissipation visqueuse terminale,
et compacité avec identités spectrales. Le bilan faible exact comprend le
potentiel et le transport signé ; l'énergie de Galerkin à `T` converge vers
l'énergie de bilan.

`edp079P7_spectral_energy_equality_of_physical_balance` traduit en séries
modales cette égalité. Les hypothèses ne couvrent pas les données générales
hors du régime de petitesse, ni une convergence forte de chaque trace
terminale. Les paragraphes suivants sont un historique des étapes et leurs
mentions de verrous ouverts ne décrivent pas cet état final conditionnel.

Validation : `lake -f lakefile.lean --wfail build` a réussi. Le théorème
H1–H4 et l'égalité spectrale ont été vérifiés avec `#print axioms` depuis
`MCDS`, `MCDS.EDP079Unifie` et `MCDS.MCDSGrandUnification` ; seuls
`propext`, `Classical.choice` et `Quot.sound` apparaissent. Le certificat
maître a été audité séparément : il n'énonce pas lui-même H1–H4.

## Reprise du 6 décembre 2026

- Référence Git : `a1ab5d5` ; arbre de travail déjà fortement modifié et
  comportant de nombreux fichiers non suivis. Ne pas réinitialiser ni
  remplacer ces travaux.
- Environnement : Lean `4.36.0-rc2`, Lake `5.0.0-src+b35cb10`, Windows.
- Références lues : `MCDS/CLAUDE.md`, les deux feuilles de route transmises,
  `MCDS/MCDSGrandUnification.lean`, le registre du dépôt et les modules P7/P10.
- La numérotation R0–R6 de l'addendum Fusion est retenue : elle diffère de
  celle de `EDP079SpectralBridge_roadmap_updated.md`.

## État de validation

- **Représentants conjoints et convergence quartique intrinsèque.**
  `edp079P4_joint_weak_spatial_representative` construit un représentant
  espace-temps conjointement mesurable, absolument continu en espace
  sur presque toute tranche, dont la dérivée représente la dérivée
  distributionnelle donnée. La construction s'applique au pivot
  Kelvin–Voigt avec le signe `K = -k`. La dérivée du représentant est
  elle-même conjointement mesurable et sa norme `L²` espace-temps est
  égale à la norme Bochner du gradient.
  `edp079P4_clamped_curvature_joint_memLp_four` en déduit `w ∈ L⁴`
  pour une trace de courbure encastrée continue avec gradient Bochner
  `L²`, sans supposer séparément de borne de pente ni d'intégrabilité
  quartique. `edp079P4_clamped_curvature_joint_strong_L4_of_uniform`
  démontre la convergence forte `L⁴` des représentants canoniques sous
  convergence uniforme des courbures dans l'espace encastré, convergence
  forte Bochner `L²` des gradients et relations de dérivée faible
  valables presque partout pour chaque approximant.
  `edp079P4_clamped_trace_mollified_joint_strong_L4_interior` applique
  ce résultat aux mollifications concrètes sur toute fenêtre fermée
  strictement intérieure, après translation du temps et suppression
  d'un nombre fini d'indices ; il fournit aussi la convergence forte
  `L²` des gradients de courbure. Le prolongement continu, la convergence
  uniforme et la convergence Bochner des gradients sont construits ou
  raccordés par les résultats précédents.
  `edp079P4_mollified_cubic_work_tendsto_interior` construit les
  représentants du gradient de vitesse et démontre l'intégrabilité
  et la convergence du travail cubique sur ces fenêtres.
  `edp079P4_weak_induration_balance_interior` raccorde ce passage à
  la limite au bilan mollifié et prouve la règle de chaîne de
  l'induration en temps strictement intérieur, sous les hypothèses de
  trace, dérivée temporelle et pivot affichées par son énoncé.
  `edp079P4_global_cubic_work_integrable` construit un représentant
  commun de la vitesse et un travail cubique intégrable sur tout le
  domaine. `edp079P4_extend_interior_balance_to_endpoints` prolonge
  un bilan intérieur à partir de la continuité de l'énergie et de
  l'intégrabilité du taux. `edp079P4_weak_induration_balance_global`
  identifie les représentants par tranches et obtient ainsi la règle de
  chaîne de l'induration jusqu'aux deux extrémités, sous les hypothèses
  explicites de trace et de pivot de son énoncé.
  `edp079P4_weak_induration_balance_global_of_trace` construit lui-même
  le prolongement et la convergence des mollifications à partir de la
  seule continuité de la trace de courbure sur l'intervalle.
  `edp079P4_canonical_induration_fields_eq_physical` identifie les quatre
  champs par leurs tranches et `edp079P4_weak_induration_balance_physical`
  donne le bilan avec le travail des champs physiques.
  `edp079P4_split_dual_velocity_work_ae` décompose le travail dual et
  `edp079P4_residual_velocity_work_integrable` démontre l'intégrabilité
  du résidu visqueux, de traînée, de transport et de potentiel.
  `edp079P4_kinetic_bending_induration_balance_of_physical_trace` assemble
  les trois énergies sans supposer séparément la chaîne d'induration ;
  son hypothèse de travail dual est celle fournie par
  `edp079P4_dual_force_velocity_work_ae` lorsque les hypothèses de ce
  dernier sont satisfaites. Ces théorèmes compilent sans axiome
  personnalisé. Le raccord de toutes ces hypothèses à une même solution
  de Galerkin, la chaîne du potentiel à chaque temps, l'égalité
  énergétique faible complète et l'absence de concentration terminale
  des approximations ne sont pas encore prouvés.
- **Bilan mollifié et raccord des normes.**
  La dérivée temporelle de la trace mollifiée est identifiée au
  relèvement mollifié de la vitesse sur les fenêtres intérieures.
  Les représentants spatiaux absolument continus sont construits avec
  le signe `K = -k`. Le théorème
  `edp079P4_mollified_induration_balance_with_spatial_work` établit le
  bilan régularisé à taux continu et identifie ce taux au travail cubique
  spatial pour chaque temps intérieur.
  `edp079P4_spacetime_memLp_of_bochnerslices` et
  `edp079P4_spacetime_bochnerslice_norm_sq` relient intégrabilité et
  normes des représentants espace-temps à leurs tranches Bochner.
  `edp079P4_mollified_bochnerslices_spacetime_strong` transfère alors
  la convergence forte `L²` des relèvements mollifiés aux champs
  espace-temps, sous les hypothèses explicites de mesurabilité conjointe
  et d'identification des tranches. La convergence quartique de la
  mollification concrète est maintenant établie sur les fenêtres
  strictement intérieures, comme indiqué ci-dessus.
- **Trace continue de l'énergie d'induration.** La relation spatiale
  faible entre déplacement et pente et la continuité de la pente
  assurent que celle-ci a moyenne nulle à chaque instant.
  `edp079P4_curvature_trace_mem_clamped_completion` en déduit que la
  courbure limite satisfait les deux contraintes de moments de l'espace
  encastré, y compris aux extrémités. Sa continuité forte se relève dans
  cet espace ; les reconstructions de la pente depuis la courbure et
  depuis le gradient coïncident. Par continuité de l'énergie spectrale,
  `edp079P4_weak_solution_induration_energy_trace` construit ainsi une
  trace continue de `c/2 ∫ p²w²`, identifiée presque partout à l'énergie
  physique, sous les hypothèses explicites du théorème. Les traces
  fortes de pente et de courbure requises sont fournies par les résultats
  viriels décrits ci-dessous. Compilation stricte du module et audits :
  seuls `propext`, `Classical.choice` et `Quot.sound` sont utilisés.
  La continuité ne fournit pas la règle de chaîne temporelle, ni la
  convergence des énergies des approximations aux extrémités. Pour la
  prochaine étape, régulariser en temps sur des sous-intervalles
  strictement intérieurs : il faudra justifier la convergence de
  `wδ` dans `L⁴`, de `kδ` et `qδ` dans `L²`, ainsi que la convergence
  uniforme de la pente reconstruite ; ces convergences serviraient à
  passer à la limite dans `qδ(pδ wδ² + pδ² kδ)`.
  `edp079P4_cubic_velocity_work_tendsto` formalise maintenant ce passage
  intégral sous des hypothèses explicites de convergence forte `L²`
  de `wδ²`, `kδ`, `qδ`, et de convergence en mesure avec borne uniforme
  des pentes. `edp079P4_square_strong_limit_of_L4` démontre que la
  convergence forte `L⁴` de `wδ` suffit pour celle de ses carrés dans
  `L²` ; `edp079P4_cubic_velocity_work_tendsto_of_L4` assemble ces
  résultats. Une mollification temporelle explicite de la trace de
  courbure encastrée est maintenant construite : elle est lisse et
  converge uniformément en temps, y compris aux extrémités.
  `edp079P4_uniform_curvature_implies_uniform_slope` entraîne alors la
  convergence uniforme des pentes reconstruites.
  `edp079P4_cubic_work_spatial_integration_by_parts` et
  `edp079P4_regularized_induration_energy_hasDerivAt` donnent l'identité
  spatiale et la dérivée de l'énergie pour des représentants vérifiant
  les hypothèses explicites ; le théorème
  `edp079P4_regularized_induration_energy_balance` les intègre lorsque
  le travail est intégrable. Enfin,
  `edp079P4_induration_balance_of_L4_regularization` passe à la limite
  sous les convergences affichées et les bilans approximants.
  Les constructions et convergences ont depuis été raccordées sur les
  fenêtres intérieures, où la règle de chaîne faible est prouvée comme
  indiqué ci-dessus. Le passage aux extrémités reste à établir.
- **Interpolation quartique et dérivée spatiale mollifiée.**
  `edp079P4_curvature_fourth_power_bound_ac` étend l'estimation virielle
  aux représentants absolument continus : si `a(0)=a(L)=0`,
  `a'=b`, `‖a‖∞ ≤ A` et `b' ∈ L²`, alors
  `∫ b⁴ ≤ 9 A² ∫ (b')²`. Son intégration en temps donne
  `edp079P4_strong_L4_of_uniform_slope_and_gradient_bound` : sous les
  hypothèses explicites de représentativité et d'intégrabilité, une
  différence de pente uniforme tendant vers zéro et une borne uniforme
  du gradient de courbure entraînent la convergence forte `L⁴` des
  courbures. Le théorème suppose encore l'appartenance `L⁴` des champs.
  `edp079P4_mollified_curvature_gradient_pivot_lift` raccorde le gradient
  spatial faible à la mollification à tout temps dont le voisinage par le
  noyau reste dans `[0,T]` : le relèvement `L²` est prolongé par zéro,
  sans exiger ce prolongement pour la trace de courbure.
  `edp079P4_L2_lift_temporal_mollification_ae` établit la convergence
  presque partout de ce relèvement mollifié vers le relèvement initial.
  Les translations sont continues dans `L²` temporel. Un échange de
  Fubini et l'intégration continue des classes `L²` sur les ensembles
  de mesure finie identifient la moyenne des translations avec la
  convolution ponctuelle :
  `edp079P4_L2_lift_mollification_eq_translation_average`.
  Le théorème `edp079P4_L2_lift_temporal_mollification_strong_on_interval`
  donne alors la convergence forte `L²(0,T;E)` pour tout relèvement
  banachique complet `E` satisfaisant l'hypothèse `L²`, en particulier
  les relèvements temporels du gradient de courbure et de vitesse.
  Cette convergence est incluse dans le résultat sur le relèvement du
  gradient de courbure, pour le même `K` que la commutation intérieure.
  Le raccord aux représentants espace-temps et au travail cubique est
  maintenant établi sur les fenêtres intérieures. Compilation stricte du module, builds
  racine et unifié, et audits : seulement `propext`, `Classical.choice`,
  `Quot.sound` pour ces théorèmes.
- **Traces temporelles de la pente et de la courbure.** À partir de la
  dérivée temporelle faible `pₜ=q`, chaque moment spatial `L²` de la
  pente possède une trace scalaire absolument continue et un bilan
  entre tous les temps. Le relèvement cinétique mesurable fournit un
  relèvement `Q ∈ L²(0,T;L²_x)` de `q` lorsque `ρ ≠ 0`. Ainsi
  `edp079P4_weak_solution_slope_time_trace` construit une trace
  `P ∈ AC([0,T];L²_x)` telle que `P=p` presque partout et `Pₜ=Q`.
  Sous la borne uniforme de courbure de Galerkin et la convergence
  forte de courbure sur la sous-suite considérée,
  `edp079Galerkin_slope_curvature_weak_trace` donne une trace
  `W(t) ∈ L²_x` faiblement continue, bornée par `√B` à tout temps,
  qui représente `pₓ` et coïncide presque partout avec `w`. Elle
  inclut les deux extrémités. Le module
  `MCDS/EDP079GalerkinBendingChainP9.lean` établit ensuite la règle de
  chaîne faible `‖W(t)‖² - ‖W(s)‖² = -2∫ₛᵗ∫qk` à partir de la
  résolvante et de la dérivée spatiale faible de `w`. Cette identité
  implique la continuité forte de `W` jusqu'aux deux extrémités.
  `edp079Galerkin_virial_weak_bending_balance` réunit ce bilan et cette
  continuité sous les hypothèses de solution faible, de Galerkin et de
  petitesse virielle affichées. Avec une décomposition explicite du
  travail cinétique et un travail résiduel intégrable,
  `edp079P4_kinetic_bending_balance` annule le travail de flexion et
  donne le bilan cinétique–flexion à tout temps. Le travail résiduel,
  qui comprend notamment l'induration, n'est pas supposé dériver d'une
  énergie et doit encore être identifié. Sous une décomposition
  explicite de ce travail et la règle de chaîne d'induration prise en
  hypothèse, `edp079P4_kinetic_bending_induration_balance` assemble les
  trois énergies et élimine aussi le travail cubique. Il ne démontre
  pas lui-même la règle de chaîne faible. Compilation stricte et audit :
  seuls `propext`, `Classical.choice` et `Quot.sound` sont utilisés.
  La règle de chaîne d'induration aux extrémités est désormais établie
  par `edp079P4_weak_induration_balance_global`, mais son raccord à cet
  assemblage, la convergence forte des traces de Galerkin et la
  récupération de la dissipation restent ouverts.
- **Régularité virielle des flux cubiques.** Sous les équations de
  Galerkin, les bornes uniformes annoncées et la petitesse virielle,
  la courbure limite `w` possède, sur une sous-suite supplémentaire,
  une dérivée spatiale faible `k ∈ L²`, sans condition de trace imposée
  à `w`. La borne `∫|uₙ,xx|⁴ ≤ 9 L U ∫|uₙ,xxx|²` donne `w² ∈ L²` ;
  la pente limite `p` est dans `L∞`, et le premier flux `p w²` dans `L²`.
  `edp079Galerkin_curvature_and_cubic_flux_gradients_of_virial`
  assemble sur les mêmes indices l'identification de `k`, la régularité
  `p²w ∈ L²` et `2pw² + p²k ∈ L²`, et l'identité distributionnelle
  `∂ₓ(p²w) = 2pw² + p²k`. Les tests spatiaux s'annulent aux deux
  bords ; leur bornitude dans l'espace-temps n'est plus requise. La
  preuve extrait d'abord une sous-suite pour laquelle les carrés des
  courbures convergent faiblement en `L²` vers `w²`, identifié grâce
  à leur convergence forte en `L¹`. L'identité passe aux tranches
  temporelles et la force modale se réécrit en couplages avec la valeur
  et le gradient du test.
  `edp079Galerkin_virial_dual_force_variable_test` raccorde ensuite la
  force duale au test variable sur une sous-suite commune : sur un même
  ensemble de temps de pleine mesure, le couplage vaut
  `⟨F,g⟩ = ⟨A,g⟩ + ⟨B,Jg⟩` pour tout gradient complété `g`, notamment le
  relèvement de la vitesse, avec
  `A = -νq + εk + c(pw²+p²k)` et `B = -γv - κp + Vprime(u)`.
  `edp079P4_velocity_lift_gradient_ae` identifie aussi le gradient du
  relèvement effectivement utilisé dans la règle cinétique : si sa
  valeur est `ρv`, son gradient est `ρq`, par injectivité de la
  reconstruction et la dérivée spatiale faible de `v`. Le théorème
  `edp079P4_dual_force_velocity_work_ae` explicite alors ce travail
  comme `ρ(∫Aq + ∫Bv)` presque partout, et
  `edp079P4_kinetic_balance_of_velocity_work` permet de l'insérer dans
  le bilan cinétique à chaque temps, y compris les extrémités.
  Les hypothèses de solution faible, d'identification modale et les
  bornes virielle et de Galerkin restent explicites. La règle de chaîne
  d'induration et l'absence de concentration terminale ne sont
  pas encore démontrées.
  Validation : compilation stricte du module et audits des nouveaux
  théorèmes, qui n'utilisent que `propext`, `Classical.choice` et
  `Quot.sound`. Le build intégré et les compilations strictes du module
  unifié et de la racine ont réussi après ces ajouts ; la racine importe
  désormais directement le module de projection duale.
- **Raccord avec le potentiel et limite terminale.** Le théorème
  `edp079P4_full_weak_energy_equality_same_subsequence` dans
  `MCDS/EDP079GalerkinBendingChainP9.lean` ajoute la règle de chaîne P6 au
  bilan mécanique testé et donne l'égalité pondérée complète, potentiel
  `P(u)` inclus. Le modal-limit `M` et les données préparées `I` sont
  partagés dans l'énoncé, donc cette composition ne réextrait ni ne
  reparamètre les indices. Elle reste conditionnelle au bilan mécanique
  testé `hmechanical` ; sa dérivation depuis la même extraction de
  Galerkin n'est pas établie ici. Le théorème compile sans axiome
  personnalisé. En revanche, la concentration terminale n'est pas
  exclue : `edp079Virial_terminal_dissipation_iff_energy_drop` donne
  toujours une équivalence, pas la petitesse uniforme du saut d'énergie,
  et l'exemple scalaire de concentration montre que la continuité seule
  ne suffit pas. La récupération de dissipation et la semi-continuité
  terminale nécessaires pour conclure restent à prouver.
- **Conversion d'un bilan de traces en bilan testé.** Le même module
  contient maintenant `edp079P4_ac_energy_trace_test_balance`,
  `edp079P4_time_test_absolutelyContinuous` et
  `edp079P4_integrated_energy_trace_test_balance`. Ensemble, ils montrent
  qu'un bilan scalaire sur tout `[0,T]`, avec résidu intégrable, donne
  l'identité pondérée par les tests P5; les dérivées des tests prescrites
  seulement à l'intérieur sont traitées par continuité absolue et
  intégration par parties. `edp079P4_physical_trace_test_balance` applique
  ce résultat à l'énergie et au résidu mécaniques physiques, sous l'hypothèse
  explicite de leur bilan point par point `htrace`; le build strict ciblé
  réussit et son audit ne rapporte que `propext`, `Classical.choice` et
  `Quot.sound`. `edp079P4_trace_test_balance_to_spacetime` étend maintenant
  le pont par Fubini, sous les identifications de tranches et les
  intégrabilités pondérées explicites; son build strict réussit. La
  construction de ces identifications physiques pour la limite Galerkin,
  sur la même extraction, reste ouverte : `hmechanical` n'est donc pas
  encore dérivé. La récupération dissipative et l'absence de concentration
  terminale restent également à établir.
- **Représentant dual canonique et dérivée temporelle faible.**
  `EDP079GalerkinDualProjectionP9.lean` étend la stabilité des projections
  aux tests réguliers à valeurs nulles aux extrémités. Il construit la
  complétion des gradients des tests encastrés, une reconstruction
  continue de valeur d'image dense dans `L²`, et son adjoint injectif comme
  représentant dual canonique. Les accélérations et vitesses ainsi
  représentées sont continues et uniformément bornées en `L²` temporel,
  respectivement sous les hypothèses virielle et cinétique indiquées.
  `edp079Galerkin_gradientForce_virial_weak_limit` extrait une sous-suite
  commune et établit sa dérivée temporelle distributionnelle dans cet
  espace dual ; l'identité conserve les tests temporels nuls aux deux
  extrémités. `edp079Galerkin_acceleration_limit_physical_time_derivative`
  raccorde cette dérivée à toute limite faible physique de vitesse sur la
  même sous-suite, pour les tests spatiaux réguliers séparés.
  Ces résultats évitent une sélection mesurable de prolongements de
  Hahn–Banach. Pour `L>0`, la complétion des gradients est exactement
  le sous-espace de `L²` de moyenne nulle. La reconstruction est injective
  et son image consiste exactement en les champs `L²` possédant une
  dérivée distributionnelle `L²` et un représentant absolument continu
  à traces spatiales nulles : c'est la caractérisation unidimensionnelle
  de `H¹₀`. L'injection du pivot dans le représentant hilbertien du dual
  est elle aussi injective et d'image dense, avec le couplage attendu pour
  tous les gradients complétés. La preuve utilise une identité de premier moment et n'ajoute
  aucune hypothèse de régularité forte. Pour `T>0`,
  `edp079_gradientForce_continuous_dual_trace` construit un représentant
  vectoriel continu de la vitesse duale limite, primitive de Bochner de
  l'accélération. La stabilité faible des contraintes convexes fermées
  et la borne cinétique de Galerkin donnent, sur la même sous-suite,
  une trace dans le pivot à tout temps, bornée par `|ρ|√V` et faiblement
  continue, y compris aux extrémités :
  `edp079Galerkin_gradientForce_kinetic_pivot_trace`. La trace représente
  la vitesse multipliée par `ρ` ; ce résultat intermédiaire ne donne que
  la continuité faible, renforcée plus loin en continuité forte.
  Pour chaque test spatial régulier fixé, le nouveau raccord
  `edp079Galerkin_velocityGradientForce_physical_slice_ae` identifie aussi
  presque partout son moment à celui de la limite physique, à condition
  que les deux convergences faibles suivent les mêmes indices.
  `edp079Galerkin_pivot_trace_physical_moments_ae` fournit un ensemble
  commun pour toute famille dénombrable de tests réguliers. La densité
  des valeurs des tests encastrés est maintenant démontrée par les
  approximations à coupure existantes ; une famille dénombrable dense
  en est extraite. Ainsi,
  `edp079Galerkin_pivot_trace_eq_physical_slice_ae` identifie presque
  partout la trace à la tranche physique multipliée par `ρ`, sans
  hypothèse supplémentaire de densité.
  La dérivée spatiale faible P3 fournit, sur un ensemble commun de temps,
  des tranches dans `H¹₀` avec le gradient physique attendu ; leur carré
  de norme est intégrable. En combinant ces tranches à la trace duale
  continue, `edp079Galerkin_pivot_trace_gradient_memLp` construit un
  relèvement mesurable dans `L²(0,T;H¹₀)` de la trace pondérée par `ρ`,
  sans supposer la mesurabilité d'un choix ponctuel. La preuve utilise
  l'injection mesurable associée à la composition injective
  `H¹₀ → L² → H⁻¹`.
  Pour préparer la règle de chaîne, l'opérateur de Gram `K = J*J` est
  positif, auto-adjoint, injectif et d'image dense. Sa résolvante
  `Rε = (εI + K)⁻¹` est construite par Lax–Milgram pour `ε > 0`.
  Les opérateurs `RεK` sur l'espace des gradients et `JRεJ*` sur le
  pivot sont des contractions convergeant fortement vers l'identité
  lorsque `ε → 0+`. Sur l'image de `K`, l'erreur de `RεK` est
  majorée par `ε‖x‖`. Cette convergence concerne les opérateurs
  régularisants, pas encore les traces temporelles de la solution.
  La résolvante est également symétrique et la dérivée ponctuelle de
  `⟨V,RεV⟩` est formalisée lorsque la trajectoire duale est dérivable.
  La primitive vectorielle d'une accélération intégrable est absolument
  continue ; ceci fournit un bilan énergétique régularisé intégré, sans
  demander de dérivabilité en tout temps. La convergence des termes aux
  traces fixes et du couplage dual intégré est également établie.
  `edp079H1_pivot_chain_rule` assemble ces étapes en une règle de chaîne
  Lions–Magenes. `edp079Galerkin_strong_pivot_trace_and_chain` la raccorde
  à la même sous-suite et au relèvement de Galerkin, et démontre la
  continuité forte de la trace du pivot, aux deux extrémités comprises.
  Si la limite physique satisfait aussi `EDP079P4WeakSolution` et `ρ > 0`,
  `edp079Galerkin_strong_pivot_trace_initial` identifie `U 0 = ρ • u₁`.
  Le bilan modal de `U` vaut à tout temps, y compris à `T` ; l'accélération
  duale est l'opposé de la force modale presque partout pour chaque test
  spatial régulier fixé. L'ensemble exceptionnel peut dépendre du test.
  `edp079Galerkin_weak_solution_kinetic_chain_and_force` réunit sur la
  même sous-suite la trace initiale, cette identification et la règle
  cinétique `‖U t‖² - ρ²‖u₁‖² = 2∫₀ᵗ ⟨f,g⟩`.
  Le passage de la force modale au test variable est désormais établi
  sous les hypothèses virielle et de convergence ci-dessus ; la règle
  de chaîne de l'énergie d'induration reste à démontrer. L'égalité énergétique
  non linéaire complète et l'absence de concentration finale restent
  ouvertes : la continuité forte de la limite ne prouve pas à elle seule
  la convergence forte des traces des approximations.
  Validation : compilation stricte du module, build `--wfail` de
  `MCDS.EDP079Unifie` et import racine `lean -E warning`. Les audits
  `#print axioms` n'affichent que `propext`, `Classical.choice` et
  `Quot.sound` ; aucun `sorryAx` n'a été détecté dans le build.
- **Accélération projetée : contrôle dual complet.**
  `edp079Virial_acceleration_test_identity` conserve dans l'équation testée
  viscosité, traînée, flexion, transport, potentiel et les deux flux cubiques.
  La flexion et l'induration sont contrôlées ensemble par
  `(|ε| + 4|c|LU) ‖uₙ,xxx‖₂ ‖φₓ‖₂`. Sous les équations projetées, les
  bornes P2 et la petitesse virielle, le théorème
  `edp079Virial_acceleration_dual_L2_majorant` construit un majorant `Mₙ`
  tel que `|ρ∫uₙ,tt φ| ≤ Mₙ‖φₓ‖₂` pour tout test Galerkin et
  `∫₀ᵀ Mₙ² ≤ B`, uniformément en `n`. Il retient explicitement le travail
  de transport et la force du potentiel. La borne vaut sur les espaces
  finis ; le représentant canonique dans le dual de `H¹₀` et la règle de
  chaîne cinétique de Lions–Magenes sont précisés dans l'entrée ci-dessus.
  Le raccord de la force modale au test variable est établi sous les
  hypothèses ci-dessus ; le bilan mécanique complet reste ouvert.
  Validation : `lake build --wfail` des deux modules Galerkin et de
  `MCDS.EDP079Unifie`, puis import racine `lean -E warning` réussis.
  Les cinq nouveaux résultats audités n'utilisent que `propext`,
  `Classical.choice` et `Quot.sound` ; aucun `sorry`, `admit` ou `axiom`
  n'apparaît dans les deux fichiers Lean modifiés.
- **Traces temporelles et règle de chaîne, portée précise.**
  `EDP079P4WeakSolution.velocityTrace_balance` donne, pour chaque test
  spatial régulier encastré, un représentant absolument continu du moment
  de vitesse. Son expression à tout `t∈[0,T]` est le moment initial moins
  `ρ⁻¹` fois la primitive de la force modale intégrable. Ceci donne en
  particulier sa valeur au temps final, mais pas une trace forte de phase.
  Dans `EDP079IntrinsicIndurationRegularityP9.lean`, l'énergie mécanique
  quadratique plus quartique est `C¹` ; sa règle de chaîne intégrée est
  prouvée pour toute phase absolument continue à dérivée presque partout.
  Une phase donnée par une primitive de Bochner de taux intégrable possède
  les traces continues et vérifie cette règle. L'énergie de potentiel et
  les travaux ne sont pas inclus dans cet énoncé. La régularité de phase
  requise et la représentation comme primitive ne sont pas déduites de
  la solution faible Galerkin : les bornes précédentes ne suffisent pas
  à identifier une dérivée forte de la phase. La règle de chaîne dans le
  triplet faible adapté, le bilan complet et l'absence de concentration
  finale restent donc ouverts.
  Validation : builds ciblés et de `MCDS.EDP079Unifie` en `--wfail`,
  import racine `lean -E warning`, et audits d'axiomes réussis ; seuls
  `propext`, `Classical.choice` et `Quot.sound` apparaissent.
- **Équations projetées et queue terminale.** Sous les bornes P2 et la
  petitesse virielle explicite, `edp079Virial_exists_third_derivative_bound_on_interval`
  contrôle uniformément `∫∫|uₙ,xxx|²`. Le flux cubique est borné dans le
  dual de la norme du gradient pour tout test Galerkin ; son majorant
  temporel est uniformément dans `L²`. Les troncatures de préfixes modaux
  sont uniformément bornées en semi-norme `H¹`, pour toutes dimensions
  finies. L'extension de ces projections à tout `H¹₀` n'est pas établie.
  Les deux bilans terminaux conservent le travail de transport. Pour
  `0≤s≤T`, `Dₙ(s)=∫ₛᵀ∫₀ᴸ|uₙ,tx|²` et `Eₙ` l'énergie finie, ils donnent
  `νDₙ(s)≤Eₙ(s)-Eₙ(T)+(T-s)A` et
  `Eₙ(s)-Eₙ(T)≤νDₙ(s)+(T-s)B`, avec
  `A=|κ|√(L²U)√V` et `B=γV+A`.
  `edp079Virial_terminal_dissipation_iff_energy_drop` en déduit
  l'équivalence entre la disparition uniforme de `Dₙ(s)` et celle de la
  chute d'énergie quand `s→T⁻`. Cette équivalence ne prouve aucune des
  deux propriétés. La fermeture nécessite encore le passage aux tests
  `H¹₀`, les traces temporelles et une règle de chaîne justifiée pour
  la limite ; l'égalité énergétique et l'absence de concentration finale
  restent ouvertes.
  Validation : build ciblé `--wfail` et import racine `lean -E warning`
  réussis ; les nouveaux théorèmes audités utilisent uniquement
  `propext`, `Classical.choice` et `Quot.sound`. Les trois modules modifiés
  ne contiennent ni `sorry`, ni `admit`, ni `axiom` personnalisé.
- **Raccord faible, énergie et force sur une même sous-suite.**
  `MCDS/EDP079GalerkinWeakForceBridgeP9.lean` assemble la solution faible
  physique P4, l'inégalité énergétique pondérée P5 et la convergence
  intégrée en norme de la force cubique spectrale. Toutes concernent la
  même sous-suite Galerkin et la même courbure limite ; la densité spatiale
  est déchargée pour la base biharmonique encastrée concrète. Les données
  initiales préparées, les bornes P2, le système Galerkin, `ν>0`, `ε>0`, la
  continuité du potentiel et la condition de petitesse virielle restent
  explicites. Le résultat ne suppose pas de limite forte du taux de phase
  ni de borne de `uₙ,txx`. La pente reconstruite depuis la courbure
  normalisée est identifiée à `sqrt ε p` presque partout. Pour chaque test
  encastré régulier `φ`, la force duale limite évaluée sur son état spectral
  est, presque partout en temps, égale à
  `c ∫ (p φₓ w² + p² w φₓₓ) dx`, c'est-à-dire aux deux flux cubiques
  physiques de la solution faible. L'ensemble exceptionnel peut dépendre
  du test. Le résultat ne prouve ni égalité énergétique infinie ni
  appartenance ponctuelle au graphe fort.
  Build ciblé `--wfail` et import racine `lean -E warning` réussis ;
  les axiomes sont `propext`, `Classical.choice` et `Quot.sound`, sans
  preuve admise ni BOM.
- **Égalité énergétique conditionnelle.** Dans
  `MCDS/EDP079GalerkinP5Energy.lean`,
  `edp079_limit_energy_equality_on_interval` passe à la limite le bilan
  fini exact pour chaque test énergétique pondéré. Outre les hypothèses
  P4/P5 et la convergence de l'énergie initiale, il suppose explicitement
  la convergence forte espace-temps de `uₙ,t` et de `uₙ,tx` vers leurs
  limites. Ces deux convergences ne sont pas déduites des bornes faibles :
  l'égalité énergétique générale, l'absence de défaut de dissipation et
  une égalité ponctuelle en temps restent ouvertes.
- **Critère du défaut énergétique.**
  `MCDS/EDP079GalerkinEnergyDefectP9.lean` démontre que, sous convergence
  faible et pour un poids mesurable essentiellement borné, la convergence
  du carré pondéré équivaut à l'annulation du carré de l'erreur pondérée.
  Pour le poids un, la récupération du carré implique la convergence forte
  dans `L²`. La récupération des carrés de vitesse et de gradient, jointe
  aux autres hypothèses P5, fournit donc l'égalité énergétique pondérée.
  Ce critère identifie les défauts à éliminer sans démontrer leur annulation.
  Le lemme de Poincaré sur les différences spatio-temporelles est désormais
  réutilisable : sur les mêmes indices Galerkin, la convergence forte du
  gradient visqueux entraîne celle de la vitesse, identifiée à sa limite
  faible. Ainsi, avec les autres hypothèses P5 et la convergence de
  l'énergie initiale, la seule récupération du carré de `uₙ,tx` suffit à
  obtenir l'égalité énergétique pondérée. Cette récupération reste ouverte.
  `edp079P5_viscous_square_of_combined_recovery` montre que, pour `ν>0`
  et `γ≥0`, la récupération de la dissipation totale
  `ν∫∫|uₙ,tx|² + γ∫∫|uₙ,t|²` entraîne celle du carré visqueux,
  par convergence faible et semi-continuité inférieure des deux carrés.
  Avec les conditions encastrées, ces deux récupérations sont équivalentes
  (`edp079P5_combined_dissipation_recovery_iff`), et
  `edp079_limit_energy_equality_of_combined_dissipation_recovery` raccorde
  ce critère au bilan pondéré. La convergence de la dissipation totale
  demeure une hypothèse : ni son absence de défaut ni le bilan exact général
  ne sont établis par cette équivalence.
  Build ciblé `--wfail` et compilation directe `lean -E warning` réussis
  pour ces ajouts ; leurs axiomes sont `propext`, `Classical.choice` et
  `Quot.sound`, sans preuve admise ni BOM. L'import racine `lean -E warning`
  a également été revalidé après reconstruction des dépendances ; le cas
  limite `γ=0` a été vérifié séparément.
- **Bilan exact et défaut local.** Sous les hypothèses P4/P5, `ν>0`,
  `γ≥0` et convergence de l'énergie initiale,
  `edp079P5_weighted_viscous_recovery_of_energy_equality` démontre que
  l'égalité énergétique pour un test donné implique la récupération du
  carré visqueux avec le poids de ce test. Pour le poids `T-t`, le théorème
  `edp079P5_local_viscous_error_of_energy_equality` en déduit
  `∫₀ᵀ′∫₀ᴸ |uₙ,tx-q|² → 0` pour tout `0≤T′<T`, sur la même sous-suite.
  **L'égalité énergétique exacte est ici une hypothèse**, et non un nouveau
  résultat général. Une concentration scalaire de masse `1` sur
  `[1-1/k,1]`, de densité `k`, a une masse pondérée par `1-t` égale à
  `1/(2k) → 0` ; elle montre pourquoi le poids ne contrôle pas à lui seul
  l'extrémité finale. Ce profil n'est pas affirmé solution de Galerkin.
  Reste à démontrer l'égalité limite ou un contrôle uniforme de la queue
  temporelle en exploitant les équations, sans supposer la conclusion.
  Build ciblé `--wfail` et import racine `lean -E warning` réussis ; les
  nouveaux théorèmes n'utilisent que les trois axiomes standards.
- **Obstruction cinématique à la fermeture du graphe fort.**
  `MCDS/EDP079VelocityRegularityObstructionP9.lean` construit des profils
  encastrés `vₙ=(n+1)φₙ` sur `[0,2π]`. Leur énergie cinétique est
  uniformément bornée, `∫|vₙ,x|²=π`, tandis que
  `∫|vₙ,xx|²=(n+1)²π` est non bornée.
  Pour `k=n+1`, la famille cinématique
  `uₙ(t,x)=sin(k²t)vₙ(x)/k²` satisfait `∂ₜuₙ=cos(k²t)vₙ`.
  Sur `[0,2π]²`, les intégrales des carrés de `uₙ,xx`, `uₙ,tx` et
  `uₙ,txx` valent respectivement `π²/k²`, `π²` et `k²π²`.
  Les énergies spatiales de `uₙ,t` et `uₙ,xx` sont uniformément bornées
  pour tout temps, et l'énergie espace-temps de `uₙ,xx` tend vers zéro.
  Les dérivées et les conditions encastrées sont certifiées.
  Cela exclut une déduction de la borne de `uₙ,txx` à partir de ces
  seules bornes et de la convergence forte de courbure. Ces profils ne
  sont pas présentés comme solutions Galerkin ; l'EDP pourrait fournir
  des estimations supplémentaires, qui restent à démontrer. La fermeture
  du graphe fort et le bilan infini ne sont pas établis par cette obstruction.
  Validation : build ciblé `--wfail` et import racine `lean -E warning`
  réussis ; `#print axioms` ne rapporte que `propext`, `Classical.choice`
  et `Quot.sound`. Le module ne contient ni preuve admise ni BOM.
- **Cycle P3–graphe presque partout.** La convergence forte P3 de la
  courbure physique dans `L²([0,T]×[0,L])` construit une classe de
  courbure de phase dans `L²([0,T]; H²₀ de courbure)`, sans supposer de
  phase limite continue ni de borne P2 supplémentaire. Une sous-suite
  strictement croissante converge fortement vers cette classe pour presque
  tout temps ; sa projection spatiale vaut `sqrt ε w` presque partout.
  La preuve établit d'abord l'identité des distances temporelles
  `‖Pₙ-Pₘ‖ = sqrt ε ‖Wₙ-Wₘ‖`, puis utilise la complétude, une extraction
  presque partout et Fubini. La convergence de la courbure de phase est
  aussi forte en `L²` temporel sur toute la suite initiale P3.
- Sur cette sous-suite, la force cubique intrinsèque converge presque
  partout en temps dans le dual. Avec une borne P2 uniforme de courbure,
  elle converge également en norme duale intégrée en temps sur toute la
  suite P3, sans hypothèse de continuité temporelle de la limite.
  Les bornes P2 de courbure et de vitesse, complétées par l'estimation
  spectrale intégrée, produisent la sous-suite P3 nécessaire.
  Pour la famille encastrée concrète,
  le graphe Kelvin–Voigt est satisfait presque partout lorsque les
  convergences faibles de la vitesse, des deux composantes de la dérivée
  de phase et de la source sont également vérifiées. Celles-ci restent
  des hypothèses : P3 ne les fournit pas à lui seul. La construction ne
  certifie ni continuité temporelle de la limite ni bilan d'énergie infini.
- **Cycle phases Galerkin normalisées.** Le nouveau module
  `MCDS/EDP079GalerkinPhaseBridgeP9.lean` construit la courbure finie
  dans la complétion, puis une phase dont les composantes représentent
  exactement `sqrt ε uₙ,xx` et `sqrt ρ uₙ,t` presque partout. Sa dérivée
  est construite explicitement, avec seconde composante
  `sqrt ρ uₙ,tt`. Pour `ρ > 0`, la cinématique est satisfaite avec
  `k = sqrt ε / sqrt ρ` ; la forme utilisant `k⁻¹` exige aussi `ε > 0`.
- La pente reconstruite est celle du champ fini, et la force intrinsèque
  appliquée à un test régulier coïncide exactement avec la variation
  cubique Galerkin. Pour le test Kelvin–Voigt, cette variation porte le
  facteur `(sqrt ρ)⁻¹` attendu.
- Lorsque `Vprime` est continue, la contribution finie
  `(Vprime(uₙ)-κ uₙ,x)/sqrt ρ` possède à chaque instant un représentant
  `L²` admissible, choisi de manière continue en temps dans `L²`.
  La régularité temporelle de la source limite reste à établir.
- **Raccord modal complet.** Tous les appariements inertiel, de flexion,
  visqueux, de traînée, de source et d'induration sont identifiés. Sous
  `L, ε, ρ > 0` et `Continuous Vprime`, leur somme est égale au résidu
  faible physique intégré, et le résidu Kelvin–Voigt vaut exactement
  `(sqrt ρ)⁻¹` fois le résidu Galerkin sur chaque mode. Le système projeté
  annule donc le résidu sur la base de courbure normalisée concrète.
  Une limite à temps fixé d'une sous-suite strictement croissante appartient
  au graphe faible si sa courbure converge fortement et si la vitesse,
  les deux composantes de la dérivée de phase et la source convergent
  faiblement. La nouvelle extraction P3 ci-dessus fournit la convergence
  forte de courbure presque partout ; les convergences faibles restent des
  hypothèses. La force cubique reste traitée dans le dual.
- Validation du raccord : `lake -f lakefile.lean --wfail build
  MCDS.EDP079GalerkinPhaseBridgeP9` et l'import racine
  `lake -f lakefile.lean env lean -E warning MCDS.lean` réussissent sans
  avertissement. Les nouveaux `#print axioms` ne rapportent que
  `propext`, `Classical.choice`, `Quot.sound` ; aucun `sorry`, `admit`,
  axiome personnalisé ni BOM dans les deux modules du raccord.
- Les bornes P2 de courbure fournissent automatiquement la borne et la
  projection des phases finies nécessaires au raccord P3. Le résultat
  intégré initial supposait une phase limite continue et bornée ; le
  nouveau théorème ci-dessus construit la limite de courbure et supprime
  cette hypothèse, sans construire une phase limite continue complète.
- **Cycle fermeture du graphe non linéaire.** Résultat visé : passer à la
  limite dans le graphe faible sans exiger que la force cubique possède un
  représentant spatial `L²`. Antérieurement, sa fermeture n'était certifiée
  ici que pour le graphe linéaire.
- Dans `MCDS/EDP079KelvinVoigtIndurationClosedP9.lean`, le graphe est
  fermé conjointement en état, vitesse de phase et source pour la topologie
  forte, sous `L > 0` et `k ≠ 0`. Plus précisément, si les éléments
  approchants appartiennent au graphe exact, que leurs états convergent
  fortement, et que leurs dérivées de phase et leurs sources convergent
  faiblement dans leurs espaces de Hilbert, la limite appartient encore
  au graphe. Les paramètres `d`, `e` et `c` sont arbitraires dans ce
  résultat ; aucun signe ni représentant `L²` de la force cubique n'est
  supposé. La preuve utilise la continuité de la force duale et les adjoints
  des applications de pente et de valeur.
- Le passage est étendu aux **équations projetées** : le résidu faible est
  construit comme fonctionnelle linéaire continue sur la complétion de
  courbure. S'il s'annule sur les `n` premiers modes de la base certifiée,
  la limite satisfait le graphe complet dès lors que la courbure de phase
  converge fortement, tandis que la vitesse, les deux composantes de la
  dérivée de phase et la source convergent faiblement, et que la
  cinématique est satisfaite par chaque approximant. La force cubique
  ne dépend pas de la coordonnée de vitesse. La densité modale fournit les
  tests approchés et Banach–Steinhaus fournit la borne uniforme des résidus
  à partir des convergences ; elle n'est pas ajoutée comme hypothèse.
- Le graphe équivaut exactement à la cinématique et à l'annulation de sa
  fonctionnelle de résidu, pour `k ≠ 0`. Sur une boule de courbure de rayon
  `R`, la force duale vérifie la borne Lipschitz explicite
  `6 |c| L (sqrt ε)⁻⁴ R² ‖p.fst-q.fst‖`. Son intégrale temporelle tend vers
  zéro lorsque l'erreur de courbure tend vers zéro en `L¹` ou, sur un
  intervalle fini, en `L²` temporel. Les trajectoires considérées sont
  continues et partagent une borne de courbure.
- Raccord conditionnel aux champs P3 : la convergence forte de la courbure
  Galerkin dans `L²([0,T]×[0,L])` entraîne cette convergence intégrée de
  force si des représentants de phase continus, uniformément bornés,
  ont pour courbures `sqrt ε wₙ` et `sqrt ε w` presque partout sur
  les tranches, avec `ε ≥ 0`. Lean déduit l'identité de normes
  `‖pₙ.fst-q.fst‖² = ε ∫₀ᴸ |wₙ-w|²`, puis Fubini et Cauchy–Schwarz
  fournissent le passage ; la continuité de la phase limite reste une
  hypothèse de cet énoncé intégré. Le résultat presque partout plus récent
  ci-dessus construit et identifie sa coordonnée de courbure sans elle.
- Normalisation : le graphe utilise `k = sqrt ε / sqrt ρ`,
  `d = ν / ρ`, `e = γ / ρ`. Le bilan faible P4 comprend aussi le transport
  `κ u_x` et le potentiel `-Vprime(u)` ; leur contribution à la source
  de phase normalisée est `(Vprime(u)-κ u_x)/sqrt ρ`, sous `ρ > 0`.
  Le raccord modal ponctuel est démontré ci-dessus ; celui des
  trajectoires limites et de leurs dérivées reste à établir.
- Validation : `lake -f lakefile.lean --wfail build
  MCDS.EDP079KelvinVoigtIndurationClosedP9` et l'import racine
  `lake -f lakefile.lean env lean -E warning MCDS.lean` réussissent. Les
  `#print axioms` donnent exclusivement `propext`,
  `Classical.choice`, `Quot.sound` ; aucun `sorry`, `admit`, axiome
  personnalisé ni BOM dans le nouveau module.
- Limites : ces énoncés sont à état et dérivée de phase fixés, pas encore
  un passage espace-temps. La convergence forte de la courbure, les
  convergences faibles et la cinématique restent des hypothèses ; les
  équations Galerkin existantes doivent encore être raccordées aux résidus
  de ce modèle Kelvin–Voigt, avec leurs autres termes et leur normalisation.
  Ce résultat ne fournit ni les estimations de compacité, ni l'existence
  d'une trajectoire non compensée, ni l'égalité d'énergie. Prochaine tâche :
  justifier les représentants de phase et leurs projections, raccorder
  les autres termes et les équations projetées, puis obtenir les
  convergences des dérivées à partir des bornes réellement disponibles.
- **Cycle local Kelvin–Voigt.** Résultat visé : passer du cadre
  globalement lipschitzien à une perturbation lipschitzienne seulement
  sur une boule de phase. Antérieurement, le point fixe disponible
  exigeait une constante Lipschitz globale, incompatible avec l'obstruction
  cubique ci-dessous.
- Démonstration : dans `MCDS/EDP079KelvinVoigtLocalLipschitzP9.lean`,
  le point fixe de Duhamel existe et est unique parmi les trajectoires
  qui restent dans la boule fermée `B(p,R)` lorsque `K T < 1` et
  `‖T(t)p-p‖ + T(M+KR) ≤ R` sur `[0,T]`, avec
  `‖f(t)+N(p)‖ ≤ M`. Par continuité du semi-groupe et de la source, ces
  conditions sont satisfaites pour un temps strictement positif dès que
  `R > 0`. Le temps dépend du contrôle local de ces continuités. Un
  corollaire choisit également la boule à partir de `LocallyLipschitz N`.
- Hypothèses : `L > 0`, `k > 0`, `d,e ≥ 0`, source continue,
  perturbation `N` continue à valeurs dans la phase et `K`-lipschitzienne
  sur la boule. L'unicité annoncée est limitée aux trajectoires de cette
  boule. Le prolongement temporel par clamp est technique.
- Validation : build ciblé `lake -f lakefile.lean --wfail build
  MCDS.EDP079KelvinVoigtLocalLipschitzP9` et builds stricts des modules
  témoin et Duhamel réussis ; `lake -f lakefile.lean env lean -E warning
  MCDS.lean` réussit avec le nouveau module importé. Les trois nouveaux `#print axioms` n'utilisent
  que `propext`, `Classical.choice` et `Quot.sound` ; aucun `sorry`,
  `admit` de preuve, axiome personnalisé ni BOM dans les modules concernés.
- Limite et prochaine tâche : la force cubique intrinsèque est localement
  lipschitzienne dans le **dual**, ce qui ne fournit pas sa représentation
  `L²` ni la perturbation de phase requise ici. Construire un cadre qui
  respecte le graphe faible sans supposer cette représentation, puis
  établir l'existence physique et le bilan énergétique correspondant.
  Les jalons R1–R5 ne sont pas fermés par ce résultat conditionnel.
- Continuation douce et obstruction cubique : la causalité de Duhamel et le
  recollement de deux trajectoires sont démontrés. En itérant le point fixe
  sur des intervalles de longueur `1/(K+1)` puis en identifiant les solutions
  sur les recouvrements, on obtient une trajectoire douce continue unique
  sur tous les temps `t ≥ 0`, pour toute perturbation de phase globalement
  `K`-lipschitzienne et toute source de phase continue. Les valeurs aux temps
  négatifs sont un prolongement technique, sans dynamique physique affirmée.
- La force intrinsèque d'induration, à valeurs dans le dual, est maintenant
  certifiée homogène de degré trois : `F(aX) = a³ F(X)`. Si un état `X`
  possède une énergie quartique non nulle, cette force ne peut être
  globalement lipschitzienne. Sous la même hypothèse, aucun représentant
  relié à cette force par une application linéaire continue ne peut être
  globalement lipschitzien non plus. Un témoin explicite existe pour
  `L = 2π`, `ε = 1`, avec le profil encastré `1 - cos x` : l'énergie
  quartique vaut exactement `cπ/8`. Pour `c ≠ 0`, l'obstruction est donc
  effective dans cet exemple. Le profil polynomial stationnaire encastré
  `x²(L-x)²` fournit également un témoin pour tous `L > 0`, `ε > 0` et
  `c ≠ 0` : dans ce régime, la force intrinsèque n'est jamais globalement
  lipschitzienne. Elle ne construit ni représentant `L²` ni trajectoire
  de l'équation cubique.
- Cycle Duhamel Kelvin–Voigt : pour une donnée de phase d'énergie finie et
  une source de phase continue, la formule de variation des constantes
  définit une trajectoire continue, vérifie la donnée initiale et une borne
  par la norme de la donnée plus l'intégrale de la norme de la source.
  La continuité jointe du semi-groupe et une estimation de différence
  donnent, sous une borne Lipschitz explicite `K` le long des trajectoires,
  `‖X(t)-Y(t)‖ ≤ ‖p-q‖ exp(Kt)` et donc l'unicité à donnée initiale fixée.
  L'identité de redémarrage est démontrée pour `t,u ≥ 0` :
  la solution à `t+u` est la solution issue de son état à `t`, avec la source
  translatée `s ↦ F(t+s)`. Le raccordement fournit désormais la continuation
  globale dans le seul cadre globalement lipschitzien décrit ci-dessus.
- Une existence et unicité douces sont maintenant certifiées par contraction
  pour une perturbation `N` globalement `K`-lipschitzienne à valeurs dans
  la phase et une source continue : sur `[0,T]`, il suffit que `K T < 1`.
  Le temps `T = 1/(K+1)` fournit un intervalle strictement positif. Le
  prolongement par projection sur `[0,T]` sert uniquement à évaluer la
  source hors de l'intervalle ; il est égal à l'identité à l'intérieur.
  Ni la représentation `L²` ni la propriété globalement lipschitzienne de
  l'induration cubique réelle ne sont établies : ce théorème ne construit
  donc pas encore ses trajectoires, ni leur bilan énergétique général.
- Validation du cycle : `lake -f lakefile.lean --wfail build
  MCDS.EDP079KelvinVoigtDuhamelP9` et `lake -f lakefile.lean env lean -E
  warning MCDS.lean` réussissent. Les `#print axioms` du module donnent
  uniquement `propext`, `Classical.choice`, `Quot.sound` ; aucun `sorry`,
  `admit`, `axiom` personnalisé ni BOM dans les modules Duhamel et Euler.
  Prochaine tâche : obtenir un cadre local pour la force cubique dans son espace naturel et
  raccorder les solutions au graphe faible et au bilan, sans supposer
  silencieusement une régularité `L²`.
- Raccord Euler–énergie : pour toute donnée `p ∈ D(A)`, la trajectoire
  vérifie `T(b)p - T(a)p = ∫ₐᵇ T(s)Ap ds` pour `a,b ≥ 0` et possède
  une dérivée forte bilatérale `T(t)Ap` pour `t > 0`. En zéro, seule la
  dérivée à droite est garantie pour l'extension identité choisie. Sur
  tout intervalle à extrémités non négatives, y compris au temps initial,
  le bilan mécanique
  intégré est maintenant raccordé à cette trajectoire sans hypothèse
  supplémentaire de différentiabilité, mais toujours sous compensation
  exacte, représentation spatiale `L²`, existence de la vitesse de test
  `Z` et   intégrabilité explicite de la puissance. Le représentant `Z` est ensuite
  construit canoniquement et montré continu ; si la source compensatrice
  `g` est continue en temps, l'intégrabilité de la puissance s'ensuit.
  L'existence d'un tel `g` reste hypothétique : cela ne construit pas la
  dynamique non linéaire non compensée.
- Pour la dynamique linéaire non forcée (`c = 0`), le bilan devient
  inconditionnel sur `D(A)` : la variation de `‖T(t)p‖²/2` est exactement
  l'opposé de l'intégrale des dissipations Kelvin–Voigt et de traînée, y
  compris depuis `t = 0`. Cette égalité n'est pas encore étendue à toutes
  les données de phase ni aux trajectoires non linéaires générales.
- Un raccord réciproque transforme tout élément du graphe non linéaire
  forcé en élément du graphe linéaire lorsqu'un représentant spatial `L²`
  de la force cubique est donné, sans exiger la compensation exacte.
  Deux trajectoires continues, dérivables à droite et soumises à une même
  source vérifient alors
  `‖P(t)-Q(t)‖² ≤ ‖P(a)-Q(a)‖² exp(2K(t-a))` si leurs représentants
  satisfont `‖G-H‖ ≤ K‖P-Q‖` le long des trajectoires. Même donnée initiale
  implique unicité dans cette classe conditionnelle. Cette hypothèse `L²`
  n'est pas déduite de la régularité connue dans le dual et aucune existence
  non linéaire générale n'est ainsi établie.
- Cycle Euler Kelvin–Voigt : pour `L > 0`, `k > 0`, `d,e ≥ 0`, les
  approximants implicites à temps fixé convergent fortement pour toute donnée
  de phase. La limite est linéaire, contractante et fortement continue ;
  sur `D(A)`, elle est lipschitzienne en temps de constante `‖Ap‖`. Pour
  `t > 0`, l'erreur de `n+1` pas est au plus
  `t ‖Ap‖ / √(n+1)` ; les carrés sont certifiés directement. La loi de
  semi-groupe `T(t+u)=T(t)T(u)` est démontrée pour tous `t,u ≥ 0`, d'abord
  sur des grilles communes puis par densité des rationnels. Chaque `T(t)`
  est construit comme opérateur linéaire continu de norme au plus un. Le
  graphe de `A` est invariant : `(p,Ap)` implique `(T(t)p,T(t)Ap)` dans le
  même graphe. Pour tout `p ∈ D(A)`, le quotient à droite
  `(T(t)p-p)/t` tend fortement vers `Ap` lorsque `t ↓ 0`. Réciproquement,
  toute limite forte de ce quotient appartient au graphe : le générateur
  infinitésimal et son domaine sont donc exactement ceux de `A`. À tout temps
  positif ou nul, la dérivée à droite de `T(t)p` est `T(t)Ap`.
- Raccord non linéaire compensé : si, à chaque temps, la force cubique
  admet un représentant spatial `L²` `g(t)` et si la source est précisément
  `g(t)`, la trajectoire linéaire appartient au graphe faible forcé avec
  induration, avec la dérivée à droite certifiée ci-dessus. Il s'agit d'une
  compensation exacte sous hypothèse, non d'une preuve d'existence de ce
  représentant ni de trajectoires non linéaires générales. Aucune
  intégrabilité temporelle de `g` n'est affirmée.
- Validation : les modules Euler et raccord compilent avec `--wfail` ;
  les théorèmes audités
  dépendent seulement de `propext`, `Classical.choice` et
  `Quot.sound`. Le raccord dynamique non linéaire reste à établir. La
  limite est prolongée par l'identité aux temps
  non positifs, uniquement pour formuler sa continuité.
- Cycle induration–Kelvin–Voigt : `lake -f lakefile.lean --wfail build
  MCDS.EDP079KelvinVoigtIndurationP9` et l'import racine
  `lake -f lakefile.lean env lean -E warning MCDS.lean` réussissent. Les
  nouveaux théorèmes audités utilisent uniquement `propext`,
  `Classical.choice`, `Quot.sound` ; aucun `sorry`, `admit` ou `axiom`
  n'apparaît dans le nouveau module.
- Le graphe faible forcé associe la flexion, Kelvin–Voigt, la traînée et
  la variation de l'énergie quartique, sans supposer séparément que la force
  cubique est `L²`. Il est univoque pour un état et une source fixés et
  redonne exactement le graphe linéaire si `c = 0` et la source est nulle.
  L'équilibre nul et l'accélération initiale due à une source arbitraire
  sont des témoins, sans prétendre qu'ils constituent des solutions
  non linéaires non triviales. Un théorème précise aussi le raccord lorsque
  la force non linéaire possède un représentant `L²`.
- Pour toute trajectoire spectrale **fortement différentiable** satisfaisant
  ce graphe, la dérivée de l'énergie mécanique est la puissance injectée
  moins les deux dissipations. Un bilan intégré est démontré sous
  intégrabilité explicite. Sans source, l'énergie décroît ; si `c ≥ 0`, elle
  contrôle la norme de phase. Ces estimations ne démontrent ni existence de
  trajectoires générales, ni correspondance complète avec l'EDP.
- Cycle Kelvin–Voigt : `lake -f lakefile.lean --wfail build
  MCDS.EDP079KelvinVoigtP9` et `lake -f lakefile.lean env lean -E warning
  MCDS.lean` réussissent. Les nouveaux résultats et l'opérateur utilisent
  uniquement `propext`, `Classical.choice`, `Quot.sound` ; aucun `sorry`,
  `admit` ou `axiom` n'apparaît dans les trois modules visqueux concernés.
- Le graphe faible flexion–Kelvin–Voigt–traînée est linéaire et univoque ;
  son opérateur est défini sur un domaine dense dans l'espace d'énergie.
  Pour `k > 0`, `d,e ≥ 0`, son graphe est fermé et maximal dissipatif ;
  pour tout `s > 0`, sa résolvante est surjective et injective. La forme
  faible commune permet des compensations entre termes non bornés. L'identité
  de puissance vaut `⟪p,Ap⟫ = -d‖Sz‖²-e‖Jz‖²` lorsque `p₂=Jz`.
- La résolvante positive est construite comme application sur toute la
  phase et vérifie `s‖Rₛ f - Rₛ g‖ ≤ ‖f-g‖`. Les itérations du pas
  implicite `Jₛ = sRₛ` sont contractantes et, pour `p ∈ D(A)`,
  `s‖Jₛ p - p‖ ≤ ‖Ap‖`. La convergence forte à temps fixé est démontrée
  dans le cycle Euler ci-dessus, avec sa loi de semi-groupe.
- Le semi-groupe `C₀` contractant est construit directement par Euler et son
  générateur infinitésimal est exactement `A`. Le terme de transport
  `κ u_x`, le potentiel, le forçage et l'induration ne sont pas inclus dans
  cet opérateur linéaire. La force d'induration déjà construite agit dans le
  dual de la phase de courbure : sa régularité locale lipschitzienne ne prouve
  pas à elle seule une accélération `L²` ni son couplage à ce semi-groupe.

- Cycle viscosité : `lake -f lakefile.lean --wfail build
  MCDS.EDP079ViscousGraphP9` réussit. La linéarité de la dérivée modale,
  l'identité quadratique de l'énergie et les nouveaux exemples utilisent
  uniquement `propext`, `Classical.choice` et `Quot.sound` selon
  `#print axioms`. L'import racine est vérifié séparément.
- Raccord distributionnel : `lake -f lakefile.lean --wfail build
  MCDS.EDP079DistributionalSobolevP9`, puis
  `MCDS.EDP079ViscousGraphP9`, réussissent ; les nouveaux résultats audités
  utilisent les trois axiomes standards, sans preuve admise.
- Cycle transport autonome : `lake -f lakefile.lean --wfail build
  MCDS.EDP079IntrinsicTransportP9` et l'import racine
  `lake -f lakefile.lean env lean -E warning MCDS.lean` réussissent. Les
  nouveaux théorèmes audités n'utilisent que `propext`,
  `Classical.choice`, `Quot.sound` ; aucun `sorry`, `admit` ou `axiom`
  n'apparaît dans ce module. Le certificat maître n'importe pas
  nécessairement ce module.
- Cycle énergie régulière : `lake -f lakefile.lean --wfail build
  MCDS.EDP079IntrinsicIndurationRegularityP9` et l'import racine
  `lake -f lakefile.lean env lean -E warning MCDS.lean` réussissent. Les
  sept nouveaux théorèmes audités utilisent seulement `propext`,
  `Classical.choice`, `Quot.sound` ; aucun `sorry`, `admit` ou `axiom`
  n'apparaît dans ce module.
- Cycle transport : `lake -f lakefile.lean --wfail build
  MCDS.EDP079LinearSpectrumP10 MCDS.MCDSGrandUnification
  MCDS.EDP079THzObservablesP10` réussit ; les trois nouveaux théorèmes et
  le certificat maître n'utilisent que `propext`, `Classical.choice`,
  `Quot.sound`. Le contrôle séparé `lake -f lakefile.lean env lean -E
  warning MCDS.lean` réussit aussi. Aucun `sorry`, `admit` ou `axiom`
  n'apparaît dans le module de spectre modifié. Le certificat maître et
  la racine n'ont pas nécessairement les mêmes dépendances.
- Après migration des imports, `lake -f lakefile.lean --wfail build
  MCDS.MCDSGrandUnification` a réussi : le certificat maître n'utilise que
  `propext`, `Classical.choice`, `Quot.sound`. Cela ne ferme pas ses
  hypothèses mathématiques ou physiques.
- Le build maître final a été rejoué avec `--wfail` après ajout de la
  dualité primaire et du spectre linéaire partiel : succès, sans `sorryAx`,
  avec les mêmes trois axiomes standards au certificat.
- Le cycle R4 Lyapunov-spectre a été construit strictement :
  `EDP079GronwallChain.lean` et `EDP079GalerkinLyapunov.lean` compilent
  avec `--wfail`. Le taux Lyapunov est relié au taux modal réduit et au
  seuil de transport ; aucune conclusion spectrale globale sur le système
  variable non linéaire n'est déduite.
- Le domaine biharmonique faible P9 a été ajouté à la racine : opérateur
  de Green, densité, symétrie, graphe fermé, chaîne classique faible jusqu'à
  `H⁴∩H₀²` et identification distributionnelle. Le build strict P9/P10
  réussit, puis le certificat maître complet a été rejoué avec succès.
- `MCDS.EDP079IntrinsicDualityP9` et
  `MCDS.EDP079LinearSpectrumP10` compilent strictement. Leurs théorèmes
  n'introduisent que `propext`, `Classical.choice`, `Quot.sound`.
- `lake -f lakefile.lean --wfail build MCDS.EDP079THzObservablesP10
  MCDS.EDP079IntrinsicIndurationRegularityP9` a réussi. Leurs théorèmes
  audités n'utilisent que les trois axiomes standards ; aucun `sorry` n'y
  est introduit. L'import racine a été contrôlé en mode `-E warning`.
- Build maître `lake -f lakefile.lean --wfail build MCDS.MCDSGrandUnification` :
  **premier essai en échec, corrigé ci-dessus**. La cible maître elle-même a été compilée et
  `mcds_grand_unified_certificate` dépend de `propext`, `Classical.choice`,
  `Quot.sound`, mais Lake signale des avertissements d'import du système
  de modules dans `GeometrieEffectiveSystemesDissipatifs.lean` et
  `EDP079Unifie.lean` ; `--wfail` rend l'ensemble non validé.
- Au cycle précédent, le module `MCDS.EDP079IntrinsicEnergyBalanceP9` a compilé
  avec `--wfail` ; les imports racine et unifié ont été vérifiés avec
  `lake -f lakefile.lean env lean -E warning`.
- Les nouveaux théorèmes du cycle précédent n'utilisaient que `propext`,
  `Classical.choice` et `Quot.sound` ; aucun `sorry`, `admit` ou `axiom`
  déclaré n'a été trouvé dans les deux modules intrinsèques actifs.
- Le certificat maître importe le module unifié, mais la racine `MCDS.lean`
  importe aussi directement le module d'énergie intrinsèque. Vérifier les
  deux périmètres et ne pas assimiler le certificat conditionnel à la
  fermeture des verrous non linéaires.
- La sortie du build maître ne contient pas `sorryAx`. Les dépendances du
  module unifié autres que le module de géométrie commencent déjà par
  `module`. Une copie du module de géométrie avec imports publics et
  section publique a compilé avec `lean -E warning` (code 0), sans
  diagnostic d'erreur ni d'avertissement. Les en-têtes du module de
  géométrie et du module unifié ont ensuite été migrés et le build maître
  post-migration a réussi.
- `lake -f lakefile.lean --wfail build MCDS.EDP079IntrinsicIndurationP9`
  a réussi après correction d'un but intermédiaire. Les nouveaux résultats
  `edp079_spectral_slope_eval_inner`,
  `edp079_spectral_slope_on_interval_add`,
  `edp079_spectral_slope_on_interval_smul` et
  `edp079_spectral_slope_bounded_difference_le` utilisent uniquement
  `propext`, `Classical.choice`, `Quot.sound`.

## Résultats et verrous localisés

- R2/R3, viscosité : les coefficients de dérivée modale sont des
  fonctionnelles linéaires continues individuelles. Leur domaine de
  sommabilité est un sous-espace linéaire et le graphe de la dérivée
  modale reconstruite est fermé dans phase × `L²`. Ce graphe ne spécifie
  pas les traces et n'est pas le générateur Kelvin–Voigt. En particulier,
  `edp079SpectralModalVelocityDerivativeLinear` est linéaire et
  `edp079_spectral_viscous_energy_add` identifie le terme croisé de
  l'énergie à deux fois le produit scalaire des dérivées reconstruites.
  `edp079_spectral_zero_velocity_viscous_energy` montre que toute phase
  à vitesse nulle est dans le domaine modal et a une dissipation nulle.
  `edp079_spectral_nonzero_displacement_zero_viscous_energy` construit
  une telle phase non nulle à partir d'un mode de courbure encastré :
  les traces nulles de vitesse ne suffisent donc pas à rendre la
  dissipation instantanée coercive sur la phase entière. Cela ne réfute
  pas une inégalité sur la vitesse seule, ni une décroissance temporelle
  démontrée par un fonctionnel couplé.
  La vitesse constante fournit aussi une phase non nulle d'énergie visqueuse
  modale nulle : aucune borne coercive positive de cette énergie par la
  norme de phase ne vaut sur ce domaine modal seul. Cet exemple ne
  satisfait pas la condition de vitesse homogène aux bords ; il ne permet
  donc pas à lui seul de conclure sur le domaine physique avec traces.
- Le domaine `edp079SpectralPhysicalViscousDomain` exige explicitement
  une dérivée distributionnelle spatiale dans `L²` et des traces de vitesse
  nulles aux deux extrémités. Toute telle dérivée est égale à la dérivée
  modale reconstruite : l'inclusion dans le domaine modal est démontrée.
  Elle est stricte, la vitesse constante appartenant au seul domaine modal.
  La vitesse nulle appartient au domaine physique ; combinée à un
  déplacement encastré non nul, elle démontre formellement que la
  dissipation instantanée ne contrôle pas la norme de phase entière,
  même avec ces traces. Cette conclusion ne concerne ni la coercivité
  sur la vitesse seule ni la stabilité temporelle d'une énergie couplée.
  Au contraire, `edp079_spectral_physical_velocity_poincare` démontre,
  pour `L > 0`, `‖v‖² ≤ L² E_visc` sur le domaine physique. La constante
  est une borne valable, sans affirmation d'optimalité.
  `edp079_spectral_physical_viscous_domain_dense` démontre que ce domaine
  est dense dans la norme de phase, à partir de la densité des vitesses
  encastrées `H²`. Le domaine de l'opérateur modal fermé est donc lui
  aussi dense. Il ne s'agit pas d'une densité en norme de graphe.
  Le domaine du générateur complet, sa maximalité et l'existence de son
  flot restent à démontrer.
- R2/R4, perturbation bornée : le groupe libre agit par isométries
  linéaires et est conjointement continu en temps et état. Pour tout
  opérateur borné `B`, le champ conjugué `U(-t) B U(t)` est conjointement
  continu et uniformément lipschitzien en l'état. Picard–Lindelöf fournit
  une solution locale unique en coordonnées d'interaction ; sa transformation
  satisfait l'équation intégrale douce
  `X(t)=U(t)X₀+∫₀ᵗ U(t-s) B X(s) ds` pour toute donnée de phase
  d'énergie finie. La réciproque de la transformation montre que toute
  solution douce continue résout l'EDO d'interaction et est donc unique
  sur son intervalle. La spécialisation aux fréquences biharmoniques et
  au transport est certifiée. La durée locale peut être choisie
  indépendamment du temps et de la phase initiale :
  `d = (2‖B‖ + 1)⁻¹`. Le raccordement par unicité sur les
  recouvrements permet d'étendre les trajectoires d'interaction à tout
  intervalle fini, puis à tout `ℝ`. On obtient ainsi une unique solution
  douce continue globale, pour toute donnée de phase d'énergie finie et
  toute suite réelle de fréquences, et notamment pour le transport
  biharmonique borné. Pour tout `t ≥ 0`, elle vérifie
  `‖X(t)‖ ≤ ‖X₀‖ exp(‖B‖t)` et, pour le transport,
  `‖B‖ ≤ |κ| (sqrt ρ)⁻¹ L (sqrt ε)⁻¹`. Ces résultats utilisent uniquement les
  axiomes standards et ont été compilés sans avertissement. La
  dérivabilité forte de `X`, le bilan avec les autres puissances et
  l'équation complète avec viscosité, potentiel, induration et source
  restent ouverts.
- R2/R4, frottement borné : le nouvel opérateur spectral de traînée
  linéaire agit sur la vitesse normalisée par `-(γ/ρ)` et sa puissance est
  `-(γ/ρ)‖X.snd‖²`, donc non positive si `ρ > 0` et `γ ≥ 0`. Ajouté au
  transport, il admet encore une unique solution douce globale.
  La viscosité Kelvin–Voigt, distincte de cette traînée, n'est pas incluse.
- R3/R4, bilan infini pour ce sous-modèle : sans supposer la dérivabilité
  forte de la phase, `‖X(t)‖²` est dérivable et
  `d‖X‖²/dt = 2⟪X,BX⟫`. Pour le transport et la traînée, le bilan
  intégré contient exactement le travail `-κ ∫ u_x u_t` et la puissance
  `-(γ/ρ)‖X.snd‖²`. La traînée seule rend l'énergie quadratique
  décroissante si `ρ > 0` et `γ ≥ 0` ; aucun signe n'est attribué au
  travail de transport. Ce résultat ne ferme pas le bilan de l'EDP
  complète et n'identifie pas la traînée à la viscosité Kelvin–Voigt.
- R1/R4, dynamique modale : toute solution douce globale avec perturbation
  bornée satisfait, pour chaque mode, les équations classiques
  `qₖ' = ωₖ pₖ + (BX).fstₖ` et `pₖ' = -ωₖ qₖ + (BX).sndₖ`.
  La spécialisation explicite identifie le transport projeté et la
  traînée `-(γ/ρ)pₖ`. Cette dérivabilité coordonnée ne présume pas la
  dérivabilité forte dans l'espace de phase, ni la réciproque EDP–SES
  pour les termes non bornés.
- R1/R4, raccord SES non vacant : les coordonnées modales sont `C¹` ;
  pour `L > 0`, `ε > 0` et `ρ > 0`, la solution douce globale avec
  transport et traînée satisfait l'interface cinématique SES existante
  sur tout intervalle fini. L'existence et l'unicité de cette réalisation
  sont certifiées pour toute phase initiale d'énergie finie. Le transport
  cylindrique conditionnel déjà établi s'y applique ; cela ne démontre
  pas la correspondance réciproque avec l'EDP complète.
- R2/R4, générateur libre : pour toute suite réelle `ω`, le domaine
  `D(A) = {X : (ωₖ Xₖ.fst)ₖ ∈ ℓ² et (ωₖ Xₖ.snd)ₖ ∈ ℓ²}` est un
  sous-espace dense, invariant par le groupe modal libre. Sur ce domaine
  `A(X)ₖ = (ωₖ Xₖ.snd, -ωₖ Xₖ.fst)` et `⟪X,AX⟫=0`.
  L'identité intégrale en phase fournit la dérivée forte du groupe ;
  réciproquement, l'existence de cette dérivée à zéro impose exactement
  ces deux conditions de sommabilité. Le générateur commute avec le
  groupe. Ces résultats valent notamment pour la fréquence biharmonique
  libre. Pour deux trajectoires fortes déjà existantes de `X'=AX+BX+F`
  avec une même force `F`, la dépendance continue et l'unicité sont
  certifiées : le travail du générateur libre sur la différence est nul.
  Cela ne construit pas le flot avec transport ni celui de l'EDP complète.
- R2/R4, stabilité conditionnelle : pour `K = |κ| (sqrt ρ)⁻¹ L
  (sqrt ε)⁻¹`, la puissance du transport vérifie
  `|⟪X,BX⟫| ≤ K‖X‖²`, sans troncature ni hypothèse de signe. Pour des
  trajectoires fortement différentiables `X'=BX+R` et `Y'=BY+S`, si
  `⟪X-Y,R-S⟫ ≤ 0` sur l'intervalle, leur distance au carré est majorée
  par sa valeur initiale multipliée par `exp(2K(t-a))` ; l'unicité en
  découle pour des données initiales égales. Cette dissipation du résidu
  est une hypothèse, non une propriété démontrée de l'EDP complète ; ces
  résultats ne prouvent ni existence ni stabilité des solutions faibles.
  La borne ne prétend pas être optimale.
- R2 transport autonome : `EDP079IntrinsicTransportP9.lean` construit la
  contribution `B` comme opérateur borné sur toute la phase, identifie
  ses coordonnées à la loi de transport P7, et prouve leur sommabilité
  quadratique. Sa puissance est exactement `-κ ∫ u_x u_t`. Le flot
  isolé unique est `X₀+t BX₀` car `B²=0`, et son énergie mécanique
  est un polynôme quadratique explicite. Pour `X'=BX+R` et `R`
  continue, le bilan intégré conserve ce travail et la contribution de `R`.
  Le système isolé n'est pas l'EDP complète et la régularité forte de
  ses solutions faibles n'est pas établie.
- R2 énergie régulière : la borne quadratique du reste de l'énergie
  d'induration démontre sa dérivabilité de Fréchet sur toute la phase.
  Pour une trajectoire différentiable en norme et une puissance
  intégrable, `edp079_spectral_mechanical_energy_integrated` fournit
  l'égalité exacte pour énergie quadratique plus induration. La
  sommabilité du produit des coordonnées est certifiée ; le cas C¹
  déduit l'intégrabilité et les chemins affines réalisent les hypothèses.
  Ni l'énergie de potentiel, ni le bilan EDP complet, ni la régularité
  forte d'une solution faible P7 ne sont ainsi établis.
- Audit transport R4 : la référence hybride
  `edp079LinearModalAngularFrequency` et l'EDO de
  `SatisfiesEDP079ModalODE` décrivent une réduction tension–flexion
  supposée, non le terme `κ u_x` de l'EDP 079. Les noms historiques sont
  conservés pour ne pas casser les dépendances.
- Pour `L > 0`, `edp079_clamped_transport_skew` et
  `edp079_clamped_transport_diagonal_zero` certifient l'antisymétrie et
  la diagonale nulle de la vraie matrice de transport. Les couplages hors
  diagonale ne sont pas prouvés nuls et ne peuvent pas être omis. En outre,
  `edp079_clamped_transport_work_nonzero` donne deux champs encastrés
  explicites pour lesquels le travail vaut `-1/1260` : l'annulation
  lorsque le déplacement est lui-même le test ne vaut pas pour une vitesse
  arbitraire. Ce résultat ne prouve aucune instabilité dynamique.
- Prochaine étape R2/R4 : établir un opérateur linéarisé couplé et son
  domaine avec transport, puis justifier les passages à la limite du
  travail dans le bilan énergétique infini ; l'égalité générale et la
  correspondance réciproque restent ouvertes.
- R1 : limite et inégalité P4/P5 sous les hypothèses indiquées dans le
  registre ; ne pas confondre hypothèses de bornes et bornes déduites.
- R1/R2 sous P2–P7 : `edp079P7_intrinsic_modal_rate_closed_on_phase_of_P2`
  et `edp079P7_intrinsic_evolution_phase_energy_of_P2` expriment la loi
  modale complète et l'inégalité énergétique entièrement dans la phase
  primaire. Cette fermeture reste conditionnée aux bornes P2, aux hypothèses
  P4/P7 et aux termes spatiaux explicitement identifiés ; elle ne prouve pas
  les bornes uniformes elles-mêmes.
- R2 : `edp079P7_intrinsic_evolution_phase_energy_of_P2` fournit
  l'évolution coordonnée et une inégalité intégrée sur la même phase sous
  P2/P4/P7. Le générateur général en phase et l'égalité d'énergie restent
  ouverts. `edp079_spectral_constant_velocity_no_full_weak_derivative`
  réfute la réciproque du domaine visqueux modal sans condition de traces.
  La force d'induration et son représentant de Riesz ont désormais une
  dérivée de Fréchet nulle à l'état zéro. Un second argument démontre leur
  propriété `LocallyLipschitz` sur toute la phase : sur la boule de rayon
  `R`, la constante explicite est
  `6 |c| L (sqrt ε)⁻⁴ R²`. Cela ne construit pas le générateur complet.
- R3/R4 : `edp079_stationary_full_spatial_tangent_coercive` est une
  coercivité spatiale conditionnelle sur l'intervalle unité ; elle ne prouve
  ni génération, ni stabilité dynamique, ni spectre de l'opérateur complet.
- L'opérateur biharmonique abstrait est cependant déjà fermé sur son
  domaine : `EDP079WeakSobolevP9.lean` définit
  `EDP079BiharmonicDomain`, l'opérateur inverse de Green, sa densité, sa
  régularité faible, sa symétrie, son graphe fermé et son identification
  avec les chaînes faibles jusqu'à `H⁴∩H₀²`. Les réels clamped eigenvalues
  servent de base spectrale complétée dans P9.
- R4 modal : `EDP079LinearSpectrumP10.lean` certifie la positivité des
  fréquences diagonales tension–flexion, leur monotonie sous monotonie explicite
  de `G_k`, la positivité du taux de dissipation isolé et sa borne par
  `Gmax`. C'est une référence hypothétique non couplée, pas une réduction
  démontrée du transport `κ u_x` ni le spectre du système complet variable.
- `EDP079GronwallChain.lean` relie explicitement le taux Lyapunov fermé
  au taux spectral modal dans les régimes sous-critiques, y compris le
  seuil transport-spectral et l'identité de mode complexe
  avec `κ ≠ 0`. Ces théorèmes sont des estimées sur un modèle linéaire
  réduit ; ils ne constituent pas une preuve spectrale du système variable
  non linéaire complet.
- R5 : la correspondance dynamique SES–EDP dans les deux sens et les
  observables/jauges infinies ne sont pas établies.
- R5 direction faible→primaire : `edp079P7_primary_projection_of_P2`
  dans `EDP079IntrinsicDualityP9.lean` assemble une trajectoire
  finie-énergie depuis une réalisation P7 sous bornes P2, avec identités
  presque partout des coefficients. Cette projection ne suppose aucune
  dérivée spatiale ponctuelle H4.
- `EDP079IntrinsicDualityP9.lean` contient maintenant aussi
  `edp079P7_primary_evolution_of_P2` et
  `edp079P7_primary_phase_energy_of_P2` : sous P2/P4/P7, ils reconstruisent
  l'évolution primaire complète et la borne faible exprimée entièrement
  dans la phase. Cela reste une implication P7→primaire conditionnelle,
  pas une réciproque primaire→P7 générale.
- R5 unicité réciproque locale : `edp079_primary_spatial_reconstruction_unique`
  et `edp079_primary_velocity_reconstruction_unique` montrent qu'à états
  primaire fixé, les coefficients modaux imposent uniquement les champs
  spatial, pente, courbure et vitesse reconstruits. Ceci ne construit pas
  le champ d'accélération faible ni une réalisation P7 depuis une trajectoire
  primaire arbitraire.
- `edp079_primary_canonical_weak_slice` étend cette reconstruction à une
  tranche faiblement visqueuse : déplacement, vitesse et dérivée modale
  ont leurs coefficients exacts dans la base spectrale. La synthèse reste
  limitée aux domaines où la vitesse satisfait le critère viscous.
- Du côté linéaire libre, `EDP079IntrinsicDualityP9.lean` certifie la
  conservation de norme de la trajectoire primaire, les dérivées modales
  exactes sur toute fenêtre finie, le transport différentiable des
  observables cylindriques et l'isométrie physique de reconstruction.
  Cela ne démontre pas la correspondance bidirectionnelle non linéaire
  ni une solution forte ponctuelle hors du domaine biharmonique.
- R6 : `edp079_stationary_nontrivial`,
  `edp079_stationary_source_square_integrable` et
  `edp079_stationary_forced_weak_equation` donnent un fond encastré avec
  source explicite sous les hypothèses affichées ; stabilité et validation
  physique restent distinctes.
- `edp079_stationary_forced_coercive_example` établit simultanément un
  fond non trivial, une source explicite et une tangente ponctuelle
  coercive pour des paramètres vérifiables. Cette construction locale ne
  démontre ni existence globale ni stabilité dynamique du fond complet.
- Priorité expérimentale E4/E5/E7 : le nouveau module définit la
  calibration positive et les fréquences du **modèle libre** croissantes,
  un `Q` de réduction diagonale, le bilan fini forcé avec matrice visqueuse
  et résidu explicite, ainsi que l'intervalle de temps de vol et un critère
  conditionnel de rejet sur une zone acoustique positive. Les zéros de `C`
  sont des dégénérescences acoustiques, pas des horizons physiques prouvés.
  Le passage à la limite du bilan forcé, la justification des hypothèses
  de sonde et les incertitudes physiques restent ouverts.
- Convention SI : avec `u` en mètres et `κ u_x`, `ε/κ` a la dimension
  m³ ; l'échelle compatible est `(ε/κ)^(1/3)`, et non `sqrt(ε/κ)`.
  Cette correction ne s'applique pas automatiquement à d'autres modèles
  où `κ` désigne une tension.
- `MCDS/edp079_thz_observables.py` réutilise le solveur modal existant.
  Son exemple **hypothétique**, non calibré sur un dispositif, donne
  `f₀ ≈ 2,13649×10¹¹ Hz`, `Δτ ≈ -46,5374 fs` et un seuil conditionnel
  `3σ ≈ 21,2132 fs` pour deux erreurs indépendantes de `5 fs`, sans
  incertitude de modèle. Syntaxe Pylance et exécution vérifiées ; les
  quatre zéros du profil polynomial ont un résidu numérique < `10⁻¹²`.
  Trois tests `unittest` couvrent ces zéros, le transit, les paramètres
  invalides et le critère de comparaison conditionnel.

## Fichiers modifiés durant cette reprise

- `MCDS/EDP079SpectralBridge.md` : ordre Fusion R0–R6 et références exactes,
  sans remplacer les résultats récents déjà enregistrés.
- `AUTONOMOUS_PROGRESS.md` : présent journal demandé par l'addendum.
- `MCDS/GeometrieEffectiveSystemesDissipatifs.lean` et
  `MCDS/EDP079Unifie.lean` : migration des en-têtes vers `module`,
  imports publics et section publique, en cours de validation globale.
- `MCDS/EDP079H02CurvatureP9.lean` et
  `MCDS/EDP079IntrinsicIndurationP9.lean` : linéarité de la pente
  reconstruite et borne Lipschitz globale de la pente, validées par le
  build ciblé ; la régularité de la force est établie séparément dans le
  nouveau module de régularité.
- `MCDS/EDP079THzObservablesP10.lean`,
  `MCDS/edp079_thz_observables.py` et
  `MCDS/EDP079IntrinsicIndurationRegularityP9.lean` : résultats et
  limites détaillés ci-dessus ; les deux modules sont importés par la
  racine `MCDS.lean`.
- Audit exact des modules `EDP079*.lean` : aucun `sorry`, `admit` ou
  déclaration `axiom` détecté ; les seules dépendances affichées par
  `#print axioms` restent les axiomes standards du noyau classique.

## Prochaine action exécutable

Établir l'existence de trajectoires du graphe non linéaire faible, leur
raccord au semi-groupe lorsque les hypothèses analytiques nécessaires sont
satisfaites, leur identification à l'EDP et l'ajout des termes manquants.
Le bilan forcé construit est conditionnel à la régularité des trajectoires ;
il ne ferme pas R2.

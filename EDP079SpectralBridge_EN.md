# Programme spectral et correspondance de l'EDP 079

Cette table accompagne [EDP079SpectralBridge.lean](EDP079SpectralBridge.lean).
L'EDP 079 est ici un cas d'étude et une réalisation candidate, pas la
définition du programme spectral tout entier.

## Objet central du programme

La question directrice est mathématique : existe-t-il une loi générale
d'évolution des systèmes spectraux, et sous quelles hypothèses diverses EDP
peuvent-elles en être des réalisations ? Un socle abstrait est déjà formalisé
dans [SpectralEvolutionSystem.lean](SpectralEvolutionSystem.lean) :
`SpectralEvolutionSystem` porte les états, modes, amplitudes et valeurs
propres; `AbstractSpectralGenerator` spécifie les taux modaux;
`IsSpectralTrajectory` exprime leur compatibilité différentielle. Les
théorèmes de transport des observables et les certificats
conservatif-dissipatifs en tirent des bilans conditionnels. Ce socle ne
construit toutefois ni trajectoires, ni spectre complet, ni réalisation d'une
EDP donnée. L'EDP 079, Navier–Stokes 2D et d'autres modèles sont des cas à
raccorder et à tester ; aucun cas particulier ne définit à lui seul la loi
universelle.

L'hypothèse du « vide actif » n'est qu'une application possible parmi
d'autres, distincte du programme spectral général. Sa validation ou son
abandon ne tranche pas, à elle seule, l'existence mathématique d'une loi
spectrale générale. De même, établir cette loi ne suffirait pas à montrer
qu'elle décrit le vide physique. Ces niveaux doivent rester explicitement
séparés dans la feuille de route.

La table ci-dessous distingue les identités démontrées dans le modèle discret
des questions encore ouvertes pour l'EDP continue.

## Feuille de route priorisée pour la fermeture

L'objectif est une loi démontrée pour une classe de systèmes explicitement
définie, et des réalisations EDP vérifiées dans cette classe. La généralité
ne peut être décrétée : les hypothèses, les limites de validité et les
contre-exemples éventuels font partie du résultat.

### Tableau des priorités et dépendances

La numérotation ci-dessous remplace l'ancienne liste P0–P6 : l'ancien P3 est
notamment scindé en P3–P5. Une dépendance indique un préalable à la fermeture
du jalon, et non une interdiction de commencer les travaux en parallèle.

| Priorité | Jalon | Dépendances | Critère de validation |
|---|---|---|---|
| **P0** | Raccorder le bloc B et le test déplacement au système de Galerkin. | Galerkin fini et formulation faible existants. | Annulation du résidu testé par le déplacement et bilan de viriel démontrés sous les hypothèses indiquées en P1. |
| **P1** | Fermer le bilan de viriel et de Lyapunov corrigé à dimension fixée. | P0 et bilan énergétique existant. | **Démontré sous les hypothèses ci-dessous** : transport nul, coercivité, dissipation stricte et décroissance exponentielle pour une même solution et un même `α`. |
| **P2** | Établir les estimations uniformes en nombre de modes. | Galerkin fini, données initiales et hypothèses uniformes ; P1 seulement si la méthode retenue en a besoin. | Borne exponentielle commune et contrôles `L²` de la vitesse et de la courbure démontrés sous les hypothèses de P1. |
| **P3** | Extraire et identifier la limite espace-temps. | Système spectral encastré, bornes P2, viscosité positive et petitesse explicite. | [Démontré dans ce régime](./EDP079GalerkinVirial.lean#L488) : la borne demi-spectrale est une conclusion ; déplacement, pente et courbure convergent fortement sur une même sous-suite, avec `w = ∂ₓₓu`. Voir la [carte P3](#carte-p3). |
| **P4** | Identifier les flux et passer à l'équation faible espace-temps. | P2, P3, convergence des données initiales ; densité spatiale de la famille pour dépasser ses modes. | [Résidu nul](./EDP079GalerkinP4WeakSolution.lean#L270) pour tout `η(t)φ(x)` avec `φ` régulière encastrée, sur la même sous-suite. Sans densité, seul le bilan modal et ses combinaisons finies sont garantis. Voir la [carte P4](#carte-p4). |
| **P5** | Établir l'inégalité d'énergie de la solution faible. | P4 sous petitesse virielle et densité ; données initiales préparées en norme d'énergie. | [Solution faible avec inégalité pondérée](./EDP079GalerkinP5Energy.lean#L418), conditions initiales et encastrement au sens faible, sur la même sous-suite. Voir la [carte P5](#carte-p5). |
| **P6 — faible–fort démontré** | Comparer la limite de Galerkin à une référence forte. | P5, même boule de courbure sous petitesse, force localement lipschitzienne et référence encastrée sur `[0,T]`. | [Bilan relatif avec dissipation, stabilité et unicité p.p. des cinq champs](#carte-p6). L'existence d'une référence pour chaque donnée et l'unicité faible–faible générale restent ouvertes. |
| **P7** | Raccorder la limite 079 au cadre SES. | P5 et cadre SES existant. | [Coordonnées, convergence et Parseval démontrés](#carte-p7). Restent le générateur, la loi de transport des observables et la descente sur la jauge. |
| **P8** | Délimiter et éprouver la portée de SES. | P7 et réalisations supplémentaires. | Énoncer une classe générale avec hypothèses et exclusions explicites ; vérifier des réalisations non réduites et documenter les contre-exemples de fermeture. |
| **P9** | Certifier et publier le bilan exact. | P0–P8 pour une clôture intégrale. | Compiler les modules concernés et leurs dépendances, contrôler `sorry` et axiomes, fournir commandes reproductibles, exemples non vacants et tableau des hypothèses et conclusions. Voir la [carte des conclusions](#conclusion-079). |

### Graphe des dépendances

```text
Galerkin fini ──→ P0 ──→ P1
       │                   └ ─ ─→ P2  (seulement si utilisé)
       └────────────────────────→ P2 ──→ P3 ──→ P4 ──→ P5 ──→ P6
                                                           └──→ P7 ──→ P8
P0, P1, P2, P3, P4, P5, P6, P7, P8 ───────────────────────────────→ P9
```

Le Grönwall énergétique déjà obtenu est indépendant du bloc B et ne requiert
pas P1. Une décroissance de l'énergie corrigée exige en revanche de vérifier
la compatibilité effective des paramètres ; le seuil sur `κ` seul ne suffit
pas. Une borne de type `H³` est une voie possible pour P2, non une
conséquence déjà démontrée ni une obligation pour toute méthode.

### P0 : lemme précis et raccord restant

La réduction algébrique `edp079_blockB_nonlin_pairing` ne déduit pas son
hypothèse `hweak` du système ; le résultat
`edp079ContinuousIndurationFirstVariation_self_test` démontre déjà que la
première variation d'induration testée par le déplacement vaut
`2c ∫ u_x² u_xx²`.

Le lemme
`edp079GalerkinTrajectorySystem_continuous_displacement_test_at` établit
maintenant, pour toute dimension finie et tout temps `t`,
`R(uₙ, uₙ,t, uₙ,tt, uₙ,x, uₙ,xx, uₙ,xt ; uₙ, uₙ,x, uₙ,xx) = 0`.
Ses seules hypothèses de raccord sont le système modal et l'intégrabilité
sur `[0,L]` de chaque densité de résidu modal au temps considéré ; il ne
suppose ni l'annulation du résidu global ni le bilan de viriel. Le lemme
général `edp079GalerkinTrajectory_weighted_residual_eq_at` établit d'abord
`R(Σ dₖ φₖ, Σ dₖ φₖ,x, Σ dₖ φₖ,xx) = Σ dₖ Rₖ`. L'intégrabilité modale est
notamment obtenue par `edp079GalerkinModeResidual_intervalIntegrable_of_fields`
sous les hypothèses de continuité qu'il énonce.
Validation : `lake env lean -DwarningAsError=true MCDS\EDP079GalerkinLimit.lean`
et la cible Lake correspondante réussissent sans avertissement ;
`#print axioms` pour les deux nouveaux lemmes ne signale que `propext`,
`Classical.choice` et `Quot.sound`.

La seule annulation du résidu ne prouve pas le bilan de viriel ; celui-ci est
maintenant établi séparément au jalon P1 ci-dessous.

### P1 : viriel et choix compatible de `α`

Le théorème `edp079GalerkinVirial_hasDerivAt_of_trajectorySystem` démontre,
pour la trajectoire de Galerkin et
`Φ = ∫ (ρ₀ u uₜ + γ u² / 2 + ν uₓ² / 2)`, la formule

```text
Φ' = ∫ [ρ₀ uₜ² - ε uₓₓ² - 2c uₓ² uₓₓ²
        + Vprime(u) u - κ uₓ u].
```

Le résultat utilise le système modal, `0 ≤ L`, la continuité de `Vprime`
et la continuité locale des accélérations modales. Il déduit l'intégrabilité
modale des champs et ne suppose pas le bilan. Avec la convention du bilan
énergétique `P' = -Vprime`, le terme potentiel est `-P'(u)u`.
Le terme de transport est conservé dans cet énoncé intermédiaire. Les
théorèmes `edp079Galerkin_transport_self_eq_zero` et
`edp079GalerkinVirial_hasDerivAt_clamped` l'éliminent ensuite à partir des
traces homogènes et donnent la formule sans transport.

Pour la compatibilité des deux estimations existantes, définir
`M = max 1 (((ρ₀ + γ)L⁴ + νL²)/ε)` et
`a = min (γ/(2ρ₀)) (1/(2M))`. Sous `ρ₀, ε, γ > 0`, le théorème
`edp079_lyapunov_compatible_alpha` prouve qu'il existe un même `α > 0`
avec `αM < 1` et `αρ₀ + κ²L²/(2αε) < γ`, dès que
`κ²L² < aεγ`. Cette condition est **suffisante**, non annoncée comme
nécessaire. Elle est non vide, notamment pour `κ = 0`.

Le théorème `edp079_lyapunov_subcritical_not_sufficient` donne le
contre-exemple formel `L = ρ₀ = ε = γ = 1`, `ν = 10`, `κ = 2/5` :
un paramètre satisfait la condition stricte de dissipation, mais aucun ne
satisfait simultanément celle-ci et la borne de coercivité existante.
Il n'en résulte pas une impossibilité de décroissance par une autre méthode.
Validation : les cibles `MCDS.EDP079GalerkinLimit` et
`MCDS.EDP079GronwallChain` réussissent sans avertissement. Les trois théorèmes
P1 ci-dessus ne dépendent, selon `#print axioms`, que de `propext`, `Classical.choice` et
`Quot.sound` ; une instance avec `κ = 1/10` a également été vérifiée.

#### Deux théorèmes de Lyapunov assemblés

Dans [EDP079GalerkinLyapunov.lean](EDP079GalerkinLyapunov.lean), on pose
`Eα = E + αΦ`, `c₁ = 1 - αM`, `c₂ = 1 + αM` et

```text
d = min ((2/ρ₀)(γ - αρ₀ - κ²L²/(2αε))) (min α (αμP)).
```

Les hypothèses comprennent `L ≥ 0`, `ρ₀, ε, α, μP > 0`, `γ, ν, c ≥ 0`,
`αM < 1` et `αρ₀ + κ²L²/(2αε) < γ`, ainsi que, pour tout réel `y`,
`P(y) ≥ 0`, `P'(y) = -Vprime(y)` et
`μP P(y) ≤ P'(y)y`. Il faut aussi `Vprime` continu, les équations modales
de la même trajectoire et la continuité locale de ses accélérations
modales aux temps considérés. Les hypothèses sur `α` peuvent être satisfaites
par le choix conditionnel décrit ci-dessus.

1. **Coercivité et dissipation** :
   `edp079GalerkinLyapunov_coercive_and_dissipative_at` démontre
   `c₁E(t) ≤ Eα(t) ≤ c₂E(t)` et `Eα'(t) ≤ -dE(t)`,
   avec `c₁ > 0` et `d > 0`.
2. **Décroissance exponentielle** :
   `edp079GalerkinLyapunov_exponential_decay` démontre, sur tout `[0,T]`
   où les hypothèses sont satisfaites et avec `c₂ > 0`,
   `Eα(t) ≤ Eα(0) exp(-dt/c₂)` et
   `E(t) ≤ (c₂/c₁) E(0) exp(-dt/c₂)`.

La preuve applique les estimations existantes après avoir dérivé les bilans
de `E` et `Φ` pour cette trajectoire ; elle ne suppose ni la dissipation ni
la décroissance à démontrer. Ces conclusions sont conditionnelles aux
hypothèses ci-dessus, pas une décroissance inconditionnelle pour toute EDP.
Un exemple compilé prend `P(y) = y²/2`, `Vprime(y) = -y`, `κ = α = 1/10`,
`L = ρ₀ = γ = ε = c = μP = 1`, `ν = 0` : pour toute trajectoire
satisfaisant le système et la régularité requis, il obtient le taux `1/12`.
Cet exemple vérifie les paramètres et le potentiel ; il ne construit pas à
lui seul une trajectoire non nulle.

#### Première conséquence uniforme P2

`edp079GalerkinLyapunov_uniform_energy_decay` applique le même `α` et les
mêmes constantes à chaque dimension si les paramètres et le potentiel sont
communs, les systèmes et régularités requis sont satisfaits pour chaque
trajectoire, et `Eₙ(0) ≤ E₀` uniformément. Il fournit
`Eₙ(t) ≤ (c₂/c₁) E₀ exp(-dt/c₂)`.
`edp079GalerkinEnergy_uniform_coercive_fields` convertit ensuite toute borne
commune `Eₙ(t) ≤ B(t)` en `∫uₙ,t² ≤ 2B(t)/ρ₀` et
`∫uₙ,xx² ≤ 2B(t)/ε`, pour les familles de modes indépendantes requises par
son énoncé. Ces contrôles ne prouvent pas de borne `H³` ni la convergence
forte de `uₙ,xx`.

Validation : `lake env lean MCDS\EDP079GalerkinLyapunov.lean` et
`lake build MCDS.EDP079GalerkinLyapunov` réussissent. L'audit des axiomes
des théorèmes de transport, Lyapunov et estimations uniformes ne relève que
`propext`, `Classical.choice` et `Quot.sound` ; aucun `sorry` n'est présent
dans ce module. La cible et ses dépendances compilent sans avertissement.

### Dépendances formelles du verrou et du passage à la limite

| Résultat cible | Préalables Lean ou analytiques | État |
|---|---|---|
| Résidu d'un test modal pondéré | Linéarité `edp079ContinuousWeakResidualDensity_finset_sum_test`, intégrabilité modale et linéarité de l'intégrale. | `edp079GalerkinTrajectory_weighted_residual_eq_at` démontré. |
| Résidu testé par `uₙ` nul | Identité pondérée avec coefficients `dₖ(t)`, puis `edp079GalerkinTrajectorySystem_mode`. | `edp079GalerkinTrajectorySystem_continuous_displacement_test_at` démontré sous intégrabilité modale. |
| Contribution d'induration et viriel | Test déplacement nul, première variation d'induration, dérivées temporelles et intégrabilité. | Viriel et annulation du transport démontrés sur la trajectoire. |
| Paramètre `α` commun et Lyapunov | Positivité et condition compatible sur `α`, hypothèses sur le potentiel, système et régularité. | Coercivité, dissipation et décroissance exponentielle assemblées sous hypothèses explicites. |
| Bornes P2 | Bilan Lyapunov, paramètres et données initiales uniformes. | Énergie, vitesse et courbure uniformément contrôlées sous ces hypothèses. La petitesse requise pour le viriel n'en découle pas automatiquement. |
| Compacité P3 | P2 sur `[0,T]` donne `hlow` ; `supₙ ∫Xₙ² ≤ B_T` donne les petites queues. | L'extraction et l'identification des deux dérivées faibles sur la même sous-suite sont [démontrées ensemble](./EDP079GalerkinP3Identification.lean#L317). |
| Flux P4 | P3 sous petitesse, borne ponctuelle des pentes par P2, continuité de `Vprime` sur l'intervalle atteint. | Le [raccord sur les indices de P3](./EDP079GalerkinP4Nonlinear.lean#L230) donne les deux flux et le potentiel dans `L¹, L², L²`, sans convergence forte `L∞` des pentes. |
| Équation modale P4 | Régime physique de P3 et données initiales convergeant au moins faiblement dans `L²ₓ`. | L'[IPP de l'inertie](./EDP079GalerkinP4ModalBalance.lean#L159) conserve la vitesse initiale ; la [formulation modale](./EDP079GalerkinP4ModalWeak.lean) identifie les deux dérivées temporelles et la dérivée spatiale de la vitesse. |
| Solution faible P4, raccord P5 | Étape modale et [densité en norme de courbure](./EDP079GalerkinP4WeakSolution.lean#L47). | [Solution faible pour tous les produits de tests](./EDP079GalerkinP4WeakSolution.lean#L257) et deux traces initiales testées. La [préparation forte des données](./EDP079GalerkinP5Energy.lean#L373) identifie en plus le membre de droite de l'inégalité d'énergie P5. |

### Analyse des estimations uniformes P2–P4

<a id="carte-p3"></a>
#### Carte P3 : de la borne d'énergie à la courbure identifiée

**Théorème physique.** Soient `L > 0`, `T ≥ 0`, une famille spectrale encastrée cohérente
donnée et des trajectoires satisfaisant ses équations de Galerkin, avec `ρ > 0`, `ν > 0`,
`γ ≥ 0`, `Vprime` continu et `P' = −Vprime`. Soient `U,V` des majorants indépendants de `n`
de `‖uₙ,xx(t)‖₂²` et `‖uₙ,t(t)‖₂²` sur `[0,T]`. Si `4 |c| L U C₃ < ε`,
le [lemme conjoint](./EDP079GalerkinVirial.lean#L446) donne `∃ B_T > 0, ∀ n, ∫₀ᵀ Xₙ² ≤ B_T`
et une majoration uniforme de `∫∫ |uₙ,xt|²`. Le [corollaire P3](./EDP079GalerkinVirial.lean#L488) applique la
[compacité avec identification](./EDP079GalerkinP3Identification.lean#L317) : une même sous-suite
converge fortement pour les trois champs vers `u, ∂ₓu, ∂ₓₓu` dans le
[`L²(Q_T)` physique](./EDP079GalerkinP3Assembly.lean#L421). Ni la borne intégrée ni
la dissipation cumulée ne sont des prémisses. Il n'y a pas de condition de signe sur `c`, `κ`
ou `P`. Pour `T = 0` la mesure est nulle. L'existence ou la complétude d'une famille propre ne sont pas affirmées.

```text
A1 sur les moments des tests → dualité de la résolvante encastrée → A2 spatiale [Lean]
P2 + A2 → deux flux bornés ; bilan d'énergie → dissipation de u_xt [Lean]
Viriel physique + Young + petitesse → B_T positif et uniforme → petites queues [Lean]
P2 sur [0,T] : vitesse et courbure bornées → blocs modaux précompacts → hlow [Lean]
Petites queues + hlow → une sous-suite de courbure convergeant vers w [Lean]
Même sous-suite + double Poincaré + tests → p = ∂ₓu et w = ∂ₓₓu [Lean]
P2 + dissipation → sous-sous-suite commune de vₙ, qₙ faiblement convergente [Lean]
IPP + données initiales + flux identifiés → identité à huit termes sur chaque η(t)φₖ(x) [Lean]
Sommes de modes + densité spatiale en courbure → résidu nul sur tout η(t)φ(x) encastré régulier [Lean]
```

**Audit des prémisses.** Le [critère dyadique antérieur](./EDP079GalerkinP3Physical.lean#L250)
accepte un bilan et des majorants abstraits. Le théorème physique ci-dessus démontre les
estimations pour le vrai multiplicateur, sans exiger les intégrabilités de chaque reste en temps.

| Prémisses du théorème dyadique | Ce qui est démontré ; ce qui reste à fournir |
|---|---|
| Cadre, `hL`, `hT`, `hC`, `hη`, `hρ` | `L > 0`, `T ≥ 0`, `C ≥ 0`, `η > 0`, `ρ ≥ 0`. La [famille](./EDP079SpectralEigenGalerkin.lean#L78) fournit compatibilité des modes, masse orthonormale, rigidité diagonale, `λᵢ > 0`, croissance stricte et divergence. Elle est une donnée, pas un théorème d'existence de base complète. Une [trajectoire](./loi_079.lean#L33032) porte les dérivées des coefficients, pas les équations modales. |
| A1 ; `hX`, `hweight`, `hXint` | **Déchargées pour le choix physique.** [A1 finie](./EDP079GalerkinP3Assembly.lean#L58) donne `Cvel = 1/c₁` ; `Cψ = 1` est [prouvé](./EDP079SpectralEigenGalerkin.lean#L1881). Choisir [le `Xₙ` spectral](./EDP079GalerkinP3Physical.lean#L109) donne `Xₙ ≥ 0`, `Xₙ² = Σ λᵢ√λᵢ aₙ,ᵢ²` et l'intégrabilité de ce carré. Il n'y a pas d'hypothèse A2 ici. |
| `hJcont`, `hJderiv`, `hbalance` | Le [produit physique](./EDP079GalerkinVirial.lean#L405) est `J = ρ⟨uₙ,t,ψₙ⟩ = ρ Σ √λᵢ a'ᵢ aᵢ`. Sa [dérivée exacte](./EDP079GalerkinVirial.lean#L55) isole la flexion `−εX²`, les deux flux et chacun des quatre autres termes ; les intégrabilités spatiales y sont prouvées. |
| Intégrabilité temporelle | L'[intégration de l'inégalité différentielle](./EDP079GalerkinVirial.lean#L302) demande uniquement l'intégrabilité de `X²` et de `Q = ‖uₙ,xt‖₂²`, acquise pour les trajectoires finies. Il n'y a pas d'hypothèse indépendante sur `∫J'` ou `∫G`. |
| `hM`, `hflux`, `hsmall` | Les [bornes coercives P2](./EDP079GalerkinLyapunov.lean#L425) fournissent les contrôles de vitesse et de courbure dans leur régime. Le [lemme de flux signé](./EDP079GalerkinVirialFlux.lean#L79) et [A2](./EDP079GalerkinVirialA2.lean#L126) donnent `−(I₁+I₂) ≤ H X²`, `H = 4 abs(c) L U C₃`. Seule la marge `H < ε` reste une hypothèse. |
| `hdiss`, `hremaining` | La [borne de dissipation](./EDP079GalerkinVirial.lean#L145) intègre le [bilan d'énergie](./EDP079GalerkinLimit.lean#L4151) sans annuler le transport. Le [lemme intégré](./EDP079GalerkinVirial.lean#L332) contrôle les extrémités et les restes, en absorbant le terme visqueux avant de majorer `∫X²`. |
| `hlow` | **Déchargée par P2** : les [bornes physiques sur le segment](./EDP079GalerkinP3Physical.lean#L489) entraînent `TotallyBounded` pour toute la famille des courbures basses à chaque coupure `K`, indépendamment du viriel et de A2. La dimension spatiale finie seule ne suffirait pas. |

Sous ces prémisses, la [borne intégrée](./EDP079GalerkinP3Assembly.lean#L134) est
`B_T = (ρ D/c₁ + R + T A⁴/(8η³)) / (ε − abs(c) C E − η)`. Si une autre méthode
donne `B_T`, le [critère physique](./EDP079GalerkinP3Physical.lean#L163) accepte
directement cette borne et `hlow` : inutile alors de vérifier le viriel ou la petitesse
pour l'extraction elle-même.

**Preuve de compacité et raccord à l'identification.**

1. **De P2 à `hlow`, pour `K` fixé — démontré.** Les
   [coefficients prolongés par zéro](./EDP079GalerkinUniformity.lean#L370)
   valent `bₙ,ᵢ(t) = aₙ,ᵢ(t)` si `i < n`, `0` sinon. Si `‖uₙ,xx‖₂² ≤ U` et `‖uₙ,t‖₂² ≤ V`
   sur `[0,T]`, [l'énergie de courbure](./EDP079SpectralEigenGalerkin.lean#L266)
   et l'orthonormalité de masse donnent `√λᵢ abs(bₙ,ᵢ) ≤ √U` et `abs(b'ₙ,ᵢ) ≤ √V`.
   Ainsi les valeurs sont bornées et les traces sont `√V`-lipschitziennes en temps.
   Contrairement au [lemme sur toute la droite](./EDP079GalerkinUniformity.lean#L381),
   les accroissements finis sont ici appliqués sur `[0,T]` seulement.
   [Arzelà–Ascoli sur le bloc](./EDP079GalerkinP3Physical.lean#L323) donne la compacité
   de l'adhérence dans le produit fini des `C([0,T])` munis de la norme uniforme.
   Par `mode_compatible`, la synthèse `F_K(b) = Σ_{i<K} bᵢ(t) φᵢ''(x)` est la
   même pour tout `n` ; son image est exactement **courbure moins queue**, y compris si `n < K`.
   Par rigidité et Fubini, `‖F_K(b)−F_K(d)‖² = ∫₀ᵀ Σ_{i<K} λᵢ (bᵢ−dᵢ)²`.
   L'image de l'adhérence compacte est donc compacte. Le
   [théorème de totale bornitude](./EDP079GalerkinP3Physical.lean#L474) ne demande ni limite candidate
   ni `K > 0`. Il fournit exactement la prémisse `hlow`, pour la famille entière.
2. **Extraire une seule fois — démontré.** La [norme exacte de la queue](./EDP079GalerkinP3Physical.lean#L68)
   et la [borne modale intégrée](./EDP079GalerkinP3Assembly.lean#L266) donnent
   `supₙ ‖uₙ,xx − F_K(bₙ)‖² ≤ B_T/√λ_K → 0` (indices Lean : queue `i ≥ K`).
   Le [corollaire P2 + borne demi-spectrale](./EDP079GalerkinP3Physical.lean#L549)
   fournit `s` et `w` sans présupposer `hlow`. Aucune équivalence de domaines Sobolev continus n'intervient.
3. **Construire le déplacement sur ce même `s` — démontré.** Pour `v = u_{s(i)} − u_{s(j)}`,
   les traces `v(t,0) = vₓ(t,0) = 0` permettent deux applications de Poincaré :
   [pente](./EDP079GalerkinP3Identification.lean#L149) `‖vₓ‖₂ ≤ L‖vₓₓ‖₂` puis
   [déplacement](./EDP079GalerkinP3Identification.lean#L138) `‖v‖₂ ≤ L‖vₓ‖₂`, dans le même
   `L²(Q_T)`. Par complétude, les pentes et les déplacements ont des limites fortes `p` et `u`
   sur la [suite d'indices donnée](./EDP079GalerkinP3Identification.lean#L287).
   Sans les traces fixées, la dérivée seconde ne verrait pas les fonctions affines en `x`.
4. **Identifier les dérivées — démontré.** Les [paires de tests](./EDP079GalerkinP3Identification.lean#L163)
   admettent une dépendance en temps ; la fonction et sa dérivée spatiale sont dans `L²(Q_T)`
   et continues en espace jusqu'aux bords, avec la relation de dérivation à l'intérieur.
   Fubini, l'intégration par parties en espace et le passage à la limite dans le produit scalaire
   donnent `∫p φ = −∫u ∂ₓφ` et `∫w φ = −∫p ∂ₓφ`. Ainsi
   [∫w φ = ∫u ∂ₓₓφ](./EDP079GalerkinP3Identification.lean#L187), notamment pour les
   [tests encastrés](./EDP079GalerkinP3Identification.lean#L198) dont les trois fonctions
   `φ, ∂ₓφ, ∂ₓₓφ` sont dans `L²`. La continuité jointe sur le rectangle
   [suffit pour cette intégrabilité](./EDP079GalerkinP3Identification.lean#L35).
   L'identification de la vitesse par des tests en **temps** et les traces initiales ne font
   pas partie de cette conclusion spatiale.

**Raccord avec P4.** Les carrés de courbure convergent dans `L¹`. La borne ponctuelle des pentes
et celle du déplacement déduites de P2 suffisent alors pour passer [les trois termes non linéaires
contre un test fixe](./EDP079GalerkinP4Nonlinear.lean#L219), sans renforcer la topologie de P3.
Sur une sous-sous-suite, P2 et la dissipation donnent de plus `v = ∂ₜu`, `q = ∂ₜp = ∂ₓv`.
Avec les données initiales convergentes et la densité spatiale explicite, le
[corollaire physique](./EDP079GalerkinP4WeakSolution.lean#L294) donne le bilan pour tout test spatial régulier encastré.

**Constantes de la preuve virielle compilée.** Ici `U,V` bornent les **carrés** des normes.

1. **A2 spatiale.** La [comparaison dyadique pour les moments d'un test](./EDP079GalerkinVirialA2.lean#L23)
   s'applique à tout test régulier à valeurs nulles aux bords, pas seulement aux vecteurs de Galerkin.
   La dualité de la résolvante encastrée donne [‖uₙ,xxx‖₂ ≤ C₃ Xₙ](./EDP079GalerkinVirialA2.lean#L82),
   avec `C₃ = √(6/5) √Ctest` universelle. Aucune stabilité `H¹` du projecteur n'est supposée.
2. **Flux.** Avec `a = uₙ,x`, `b = uₙ,xx`, `q = uₙ,xxx`, l'encastrement annule
   `[a b³]₀ᴸ` : `∫b⁴ = −3∫a b² q`, donc `‖b²‖₂ ≤ 3‖a‖∞‖q‖₂`.
   Après l'intégration par parties du second flux, les deux contributions coûtent au plus
   `4 |c| ‖a‖∞² ‖q‖₂ ‖ψₓ‖₂`. Comme `‖a‖∞² ≤ L U` et `‖ψₓ‖₂ ≤ Xₙ`, on obtient
   `−(I₁+I₂) ≤ H Xₙ²`. **Aucun signe favorable du second flux ni terme `X^(3/2)` n'est requis.**
3. **Viscosité et transport.** C'est `Qₙ = ‖uₙ,xt‖₂²`, **pas** `‖uₙ,xxt‖₂²`, qui figure
   dans `𝓔ₙ' = −νQₙ − γ‖uₙ,t‖₂² − κ⟨uₙ,x,uₙ,t⟩`. Posons `S = √(L² U)`.
   La [preuve d'énergie](./EDP079GalerkinVirial.lean#L248) donne `|𝓔ₙ(t)| ≤ E_*` à partir de
   P2 et de la borne de `|P|` sur `|y| ≤ √(L³U)`. Ainsi `∫Qₙ ≤ D = (2E_* + T |κ| S √V)/ν`.
   Sur le même intervalle compact de déplacements, la continuité de `Vprime` donne un
   [majorant commun](./EDP079GalerkinVirial.lean#L226) `F ≥ ‖Vprime(uₙ(t))‖₂`.
4. **Petitesse et borne finale.** Écrire `δ = (ε−H)/2 > 0`. Young coûte
   `δXₙ² + ν²Qₙ/(4δ)` ; A1 majore l'inertie par `ρ Cvel Qₙ`. Le reste non visqueux
   est au plus `R = (γ√V + |κ|S + F)√U`, et `|Jₙ(0)|+|Jₙ(T)| ≤ ρ(V+U)`.
   Le [lemme intégré](./EDP079GalerkinVirial.lean#L332) et sa
   [spécialisation uniforme](./EDP079GalerkinVirial.lean#L446) donnent, même si `T=0` :

   ```text
   B_T = max(1, ((ρ Cvel + ν²/(4δ)) D + T R + ρ(V+U)) / (ε − H − δ)).
   ```

   Rien dans ce membre droit ne dépend de `n` ni de l'intégrale recherchée.

**Validation après identification et viriel.** `lake -f lakefile.lean --wfail build`
a réussi (18 254 tâches, zéro avertissement). Les audits `#print axioms` de la chaîne
dyadique, de A2, des flux, du viriel et du résultat identifié ne relèvent que `propext`,
`Classical.choice` et `Quot.sound`, sans preuve admise.

#### Hypothèses suffisantes de compacité P3

Sur un intervalle borné `0 < L < ∞` et `0 < T < ∞`, il suffit par exemple
de trouver `s > 0`, `r ≥ 0` et des bornes indépendantes de `n` :

```text
uₙ borné dans L²(0,T; H^(2+s)(0,L)),
∂ₜuₙ borné dans L¹(0,T; H^(-r)(0,L)).
```

Les inclusions `H^(2+s) ↪↪ H² ↪ H^(-r)` et une version adéquate
d'Aubin–Lions donnent alors, après extraction, `uₙ → u` fortement dans
`L²(0,T; H²)`, donc `uₙ,xx → uₓₓ` dans `L²(Q_T)`. La dérivée temporelle
est entendue au sens des distributions et doit être identifiée avec celle
de la trajectoire. Les espaces, inclusions et ce théorème de compacité restent
à construire ou raccorder dans Lean. Ces hypothèses sont suffisantes pour
cette voie, pas des conditions nécessaires universelles ; une compacité
directe des courbures ou une identification des flux par un autre mécanisme
peut suffire. Le cas `s = 1` correspond à la voie `H³` ; la [preuve spectrale](#carte-p3) n'utilise pas Aubin–Lions.

Plus directement, il suffit pour la courbure `wₙ = uₙ,xx` de bornes dans
`L²(0,T; H^s)` et de `∂ₜwₙ` dans `L¹(0,T; H^(-r))`, avec `s > 0`,
`r ≥ 0`, puis de vérifier que sa limite est bien `uₓₓ`. Cette formulation
évite d'exiger une borne `H³` sur `uₙ` tout entier. À l'inverse, si une
autre méthode fournit directement une sous-suite fortement convergente de
`wₙ` dans `L²(Q_T)`, aucune de ces deux paires de bornes n'est indispensable.
Dans tous les cas, la compacité de la courbure seule ne dispense pas de
contrôler les pentes et les autres termes pour P4–P5.

#### Voie spectrale précise pour la convergence forte

Une alternative à Aubin–Lions est de choisir une base orthonormée spatiale
`(eₖ)` de `L²(0,L)`, avec projecteurs `P_K`, et de travailler avec
`wₙ = uₙ,xx` dans `H = L²(Q_T)`. Sur une même sous-suite et pour une
limite identifiée `w`, il suffit de prouver :

```text
pour chaque K : P_K wₙ → P_K w fortement dans L²(Q_T) ;
lim_{K→∞} supₙ ‖(I-P_K)wₙ‖_{L²(Q_T)} = 0 ;
‖(I-P_K)w‖_{L²(Q_T)} → 0.
```

Les lemmes `edp079_strong_of_low_modes_and_uniform_tail` et
`edp079_strong_of_projected_difference_and_uniform_tail` dans
`EDP079GalerkinCompactness.lean` formalisent cette implication, notamment
pour des applications linéaires continues `P_K` et la convergence
`P_K(wₙ - w) → 0`. Ils supposent la limite, la convergence des basses
fréquences et les queues uniformes, sans les déduire du système. La queue
de `w` doit également tendre vers zéro ; une queue uniforme de `wₙ` seule
ne suffit pas sans hypothèse supplémentaire sur `w` et les projections.

Une hypothèse d'ordre supérieur suffisante pour les queues est, par exemple,
une borne indépendante de `n` :

```text
∫₀ᵀ ∑ₖ λₖ^s |⟨wₙ(t),eₖ⟩|² dt ≤ C_T,
λₖ → ∞,  s > 0.
```

Pour des poids `λₖ` croissants et strictement positifs, elle donne
`supₙ ‖(I-P_K)wₙ‖² ≤ C_T λ_{K+1}^{-s}`. Il faut relier cette norme
spectrale aux espaces et conditions au bord effectivement choisis ; cette
équivalence n'est pas supposée automatiquement. Le lemme
`edp079_uniform_weighted_tail_of_total_bound` formalise pour les sommes
finies la borne `‖(I-P_K)wₙ‖² ≤ C/(K+1)²`, sous une borne uniforme de la
somme pondérée, une minoration des poids et une représentation de la
norme de la queue par les coefficients. Le lemme
`edp079_spectral_tail_bound_implies_uniform_tail` en déduit la petitesse
uniforme de ces queues. Pour une base d'observation arbitraire, la représentation
de la queue reste à justifier. Pour les modes de flexion de la famille cohérente,
la norme de la queue physique est au contraire déjà identifiée (voir la [carte P3](#carte-p3)).
Avec des `eₖ` encastrées
et suffisamment régulières, le contrôle énergétique de `uₙ,t` donne
formellement `|d⟨wₙ,eₖ⟩/dt| ≤ ‖uₙ,t‖₂ ‖eₖ''‖₂` ; sa justification
distributionnelle et l'extraction diagonale sont encore à formaliser.

| Priorité | Verrou | Critère de réussite |
|---|---|---|
| 1 | Choix des données et espaces | Traces, projections, existence sur `[0,T]` et convergence énergétique initiale précisées ; aucun gain de régularité supposé. |
| 2 | Estimation supplémentaire | En voie demi-spectrale, la borne pondérée est démontrée sous P2 et petitesse. Hors de ce régime, elle doit être prouvée séparément, de même que toute variante `L² H^(2+s)`. |
| 3 | Contrôle temporel des modes | Démontré pour la famille spectrale : les bornes P2 sur `[0,T]` donnent `hlow` dans `L²(Q_T)` pour chaque `K`. |
| 4 | Queue, extraction et identification | Démontrées pour la famille spectrale sous P2 et la borne demi-spectrale intégrée ; `w = ∂ₓₓu` sur la sous-suite extraite. |
| 5 | Flux et solution limite | Les huit termes passent à la limite sur tous les produits `η(t)φ(x)` sous densité spatiale ; l'énergie de la limite ne fait pas partie de cette conclusion. |

#### Statut des flux

| Énoncé | Statut |
|---|---|
| Première variation d'induration pour le test déplacement à dimension finie. | Démontrée ; utilisée dans le calcul du viriel via la densité faible. |
| Flux `a b²` et `a² b` dans `L¹` pour une mesure sur `ℝ`. | Démontrés par les lemmes `edp079LpCubicFluxFirst_tendsto` et `edp079LpCubicFluxSecond_tendsto` **si** les deux facteurs convergent fortement dans `L³`. |
| Carré d'une courbure sous convergence forte `L²`. | `edp079LpSquareL2_tendsto` donne la convergence forte `L¹` sur tout espace mesuré, donc aussi sur `Q_T`. |
| Flux sur `Q_T` sous convergence forte `L∞` des pentes et forte `L²` des courbures. | `edp079LpCubicFluxFirstInfTwo_tendsto` donne le premier flux dans `L¹` ; `edp079LpCubicFluxSecondInfTwo_tendsto` donne le second dans `L²`. Les égalités presque partout avec les produits ponctuels sont démontrées. |
| Pentes et courbures des trajectoires spectrales. | Leur convergence forte **commune dans `L²(Q_T)`** est démontrée sous P2 et petitesse virielle. La borne `L∞` des pentes ne dit pas qu'elles convergent dans cette norme. |
| Pentes uniformément bornées dans `L∞` et convergentes en mesure. | Les [deux flux](./EDP079GalerkinP4Nonlinear.lean#L137) convergent fortement, le premier dans `L¹` et le second dans `L²`. Le [potentiel](./EDP079GalerkinP4Nonlinear.lean#L154) converge dans `L²` sur une mesure finie sous continuité sur l'intervalle atteint. |

La convergence faible de la courbure, à la différence de la conclusion de P3, ne suffit pas :
sur `(0,2π)`, les fonctions clamped `uₙ(x) = (1 - cos(nx))/n²` vérifient
`uₙ,xx = cos(nx) ⇀ 0` dans `L²`, mais `(uₙ,xx)² ⇀ 1/2` ; les carrés ne
convergent donc pas vers le carré de la limite. Leurs normes `H²` sont
uniformément bornées tandis que les dérivées d'ordre trois ne le sont pas.
Ce contre-exemple spatial seul ne prétend pas constituer une suite de
solutions Galerkin de l'EDP 079.

<a id="audit-p3-p4"></a>
<a id="carte-p4"></a>
#### Carte P4 : de la limite P3 au résidu faible global

**Verdict : oui sur tout produit `η(t)φ(x)`, pour `φ` régulière encastrée, si la famille spectrale est dense en norme de courbure.**
Sans cette hypothèse, le [théorème modal](./EDP079GalerkinP4ModalWeak.lean#L520) passe déjà les huit termes à la limite.
Il fournit [ensemble](./EDP079GalerkinP4ModalWeak.lean#L492) les indices, les cinq champs, leurs
dérivées faibles, les deux traces modales et l'équation. Ni la dissipation ni la convergence du
résidu ne sont supposées.
Le [résidu existant](./loi_079.lean#L32419) intègre **en espace seulement**. La
[première formulation](./loi_079.lean#L32434) quantifie sur trois fonctions indépendantes ;
la [formulation encastrée](./loi_079.lean#L32626) utilise un [test muni de ses vraies dérivées](./loi_079.lean#L32517).
Les [deux](./EDP079GalerkinLimit.lean#L7596) [théorèmes de limite](./EDP079GalerkinLimit.lean#L7632)
supposent, pour chaque test, que le même résidu tend vers zéro **et** vers le résidu des six champs
limites fournis, accélération comprise. Ils concluent par unicité de la limite réelle. Le
[raccord au système projeté](./loi_079.lean#L33004) va de l'équation continue vers Galerkin, pas l'inverse.
L'[identification P3](./EDP079GalerkinP3Identification.lean#L180) donne deux dérivées **spatiales** ;
elle ne donne pas une équation à tout temps fixé, ni une trace en `t = 0` d'un représentant `Lp`.

**Identité démontrée sur les tests séparés.** Pour `T > 0`, sur la [mesure du rectangle](./EDP079GalerkinP3Assembly.lean#L421),
noter `p = ∂ₓu`, `w = ∂ₓp`, `v = ∂ₜu`, `q = ∂ₓv`. Tester avec `φ(t,·)` encastrée,
régulière en temps et `φ(T,·) = 0`. Avec les signes de [l'intégrande Lean](./loi_079.lean#L32687),
l'identité dynamique ci-dessous est établie pour `φ(t,x) = η(t)ψ(x)`, `η ∈ C¹([0,T])`, `η(T)=0`,
et toute [fonction spatiale régulière encastrée](./loi_079.lean#L32517). La cinématique vaut pour
la classe plus large des tests d'IPP temporelle (`u₀,u₁` désignent les **données** initiales) :

```text
∫_{Q_T} [−ρ v φ_t + ν q φ_x + γ v φ + ε w φ_xx + κ p φ − Vprime(u) φ
          + c p w² φ_x + c p² w φ_xx] = ρ ∫₀ᴸ u₁ φ(0,·).
∫_{Q_T} [v ζ + u ζ_t] = −∫₀ᴸ u₀ ζ(0,·)                     (ζ(T,·) = 0).
```

| Terme ou trace | Ce que fournissent P2, P3 et la dissipation | Passage à la limite, pour un test fixé |
|---|---|---|
| Inertie `ρ uₙ,tt φ` | `vₙ = uₙ,t` bornée dans `L∞ₜ L²ₓ`. | [IPP avant la limite](./EDP079GalerkinP4ModalBalance.lean#L72), puis `vₙ ⇀ v` contre `φ_t`. Aucune extraction d'accélération. |
| Viscosité `+ν uₙ,xt φ_x` | La [dissipation](./EDP079GalerkinVirial.lean#L446) borne `qₙ = ∂ₓvₙ` dans `L²(Q_T)`, **pas** `uₙ,xxt`. | Extraction commune avec `vₙ` ; deux IPP identifient `q = ∂ₜp = ∂ₓv`. |
| Amortissement `+γ vₙ φ` | Même contrôle de vitesse. | Même limite faible contre `φ ∈ L²`. |
| Flexion `+ε wₙ φ_xx` | `wₙ → w = ∂ₓₓu` fortement dans `L²`. | Produit scalaire contre `φ_xx ∈ L²` : aucune hypothèse de compacité supplémentaire. |
| Transport `+κ pₙ φ` | `pₙ → p = ∂ₓu` fortement dans `L²`. | Produit scalaire contre `φ ∈ L²` ; le terme ne s'annule pas pour un test arbitraire. |
| Potentiel `−Vprime(uₙ) φ` | `uₙ → u` dans `L²` ; [borne ponctuelle](./EDP079GalerkinVirial.lean#L217) `abs(uₙ) ≤ √(L³U)`. | **Démontré** dans `L²` et contre `φ ∈ L²` ; aucune hypothèse de croissance ni de Lipschitz globale. |
| Premier flux `+c pₙ wₙ² φ_x` | [Carrés](./EDP079GalerkinLimit.lean#L429) : `wₙ² → w²` dans `L¹` ; [Poincaré](./EDP079GalerkinLimit.lean#L1281) : `abs(pₙ) ≤ √(LU)`. | **Démontré** : `pₙwₙ² → pw²` dans `L¹` et contre `φ_x ∈ L∞`. |
| Second flux `+c pₙ² wₙ φ_xx` | Même borne, `pₙ → p` en mesure, `wₙ → w` dans `L²`. | **Démontré** : `pₙ²wₙ → p²w` dans `L²` et contre `φ_xx ∈ L²`. |
| Déplacement initial `u(0) = u₀` | La convergence espace-temps ne fixe aucune valeur au temps zéro. | Sous `uₙ(0) ⇀ u₀`, l'[IPP avec trace](./EDP079GalerkinP4ModalWeak.lean#L221) détermine la trace distributionnelle. Chaque moment de `u` a pour représentant continu `⟨u₀,φₖ⟩ + ∫₀ᵗ ⟨v,φₖ⟩` ; les [moments finis](./EDP079GalerkinP4ModalWeak.lean#L277) y convergent à **tout** `t`. |
| Vitesse initiale | P2 borne `vₙ(0)` mais ne fixe pas `u₁`. | Sous `vₙ(0) ⇀ u₁`, le terme initial modal vaut `ρ ⟨u₁,φₖ⟩ η(0)`. Chaque [moment de la vitesse](./EDP079GalerkinP4ModalWeak.lean#L446) a un représentant **absolument continu** de valeur `⟨u₁,φₖ⟩` en zéro. Ce n'est pas une convergence forte en norme `L²ₓ` des vitesses à l'origine. |

**Les trois étapes sont démontrées ; l'étape 3 est conditionnelle à la densité physique.**

1. **Partie non linéaire — démontrée.** Le [lemme du multiplicateur](./EDP079GalerkinP4Nonlinear.lean#L65)
   vaut pour toute mesure et `1 ≤ r < ∞`. Il déduit `abs(a) ≤ M` p.p. de la borne sur `aₙ` et de la
   convergence en mesure. Sur une sous-suite convergeant p.p., `‖2M g‖ʳ` domine l'erreur ; le
   [lemme intégral](./EDP079GalerkinP4Nonlinear.lean#L31) conclut sur les **indices initiaux**.
   Pour un facteur variable `gₙ → g` dans `Lʳ`, séparer `aₙ(gₙ−g)` et `(aₙ−a)g`. Prendre `gₙ = wₙ²`
   donne le premier flux ; multiplier deux fois `wₙ` par `pₙ` donne le second. Pour `Vprime`, prolonger
   sa restriction à `[-R,R]` par les valeurs aux extrémités, puis appliquer le multiplicateur à `g = 1`
   sur la mesure finie du rectangle. La [forme intégrale de l'erreur](./EDP079GalerkinP4Nonlinear.lean#L185)
   donne notamment `∫ |Vprime(uₙ)−Vprime(u)|² → 0`.
   Le [corollaire viriel](./EDP079GalerkinP4Nonlinear.lean#L271) conserve les trois convergences de P3
   et les deux identifications spatiales. Le [résidu non linéaire testé](./EDP079GalerkinP4Nonlinear.lean#L219)
   **converge** ; il n'est pas affirmé que ce résidu partiel soit nul.
2. **Identité sur chaque test modal — démontrée.** Deux applications de la
   [compacité faible hilbertienne](./EDP079GalerkinP4WeakCompactness.lean#L15) et la composition des indices
   donnent des limites communes pour la vitesse et son gradient, en préservant les trois limites fortes.
   L'[IPP finie](./EDP079GalerkinP4ModalBalance.lean#L159) précède le passage à la limite : pour `n > k`,
   la compatibilité identifie le mode du [système fini](./EDP079GalerkinP4ModalBalance.lean#L283) au mode
   physique fixé. L'unicité de la limite réelle donne le bilan pour tout `k` et tout `η ∈ C¹([0,T])`
   tel que `η(T)=0`. Aucune hypothèse de convergence du résidu, de limite d'accélération ou de complétude.
   Pour la vitesse, les sept termes autres que l'inertie, intégrés en espace contre un mode fixe,
   forment une force intégrable en temps. Le [lemme de trace scalaire](./EDP079GalerkinP4ModalWeak.lean#L391)
   identifie le moment p.p. à sa primitive absolument continue, constante initiale comprise.
3. **Extension par densité spatiale — démontrée.** L'[hypothèse sur la base](./EDP079GalerkinP4WeakSolution.lean#L47)
   demande seulement que pour chaque `φ` il existe des sommes physiques `ψ_K = Σ_{k<K} d_{K,k} φₖ`
   telles que `∫₀ᴸ |ψ_K,xx−φ_xx|² → 0`. Les quatre traces encastrées sont conservées exactement.
   Deux applications de [Poincaré en dimension un](./EDP079GalerkinP4WeakSolution.lean#L73) donnent
   la convergence `L²` **et uniforme** de `ψ_K` et `ψ_K,x`. Il s'agit donc de la topologie `H²`
   sur ces tests, pas d'une hypothèse de convergence des résidus.
   - La [linéarité des appariements](./EDP079GalerkinP4WeakSolution.lean#L199) annule le résidu pour chaque somme finie.
     Le [résidu global](./EDP079GalerkinP4WeakSolution.lean#L150) est l'intégrale des huit termes **moins**
     `ρ η(0) ⟨u₁,φ⟩`. Omettre ce terme donnerait une équation fausse pour `η(0) ≠ 0`.
   - Dans la [preuve de continuité](./EDP079GalerkinP4WeakSolution.lean#L232), `η ψ_K,x → η φ_x` dans
     `L∞(Q_T)` teste le flux `p w² ∈ L¹`. Pour la flexion et `p² w`, `η ψ_K,xx → η φ_xx` dans `L²(Q_T)`
     suffit. L'inertie utilise `η′ ψ_K → η′ φ` dans `L²(Q_T)` ; viscosité, amortissement, transport et potentiel
     passent aussi par dualité `L²`. Aucun contrôle uniforme de `ψ_K,xx` n'est exigé.
   - Les [deux appariements initiaux](./EDP079GalerkinP4WeakSolution.lean#L179) passent à la limite dans `L²ₓ`.
     `u₀` figure dans la [cinématique](./EDP079GalerkinP4WeakSolution.lean#L316), `u₁` dans la dynamique.
     Le [moment de la vitesse](./EDP079GalerkinP4WeakSolution.lean#L283) admet un représentant absolument
     continu de valeur initiale `⟨u₁,φ⟩` pour **tout** test spatial de cette classe.
   - Le [théorème final](./EDP079GalerkinP4WeakSolution.lean#L270) conclut à résidu nul.
     Son [corollaire physique](./EDP079GalerkinP4WeakSolution.lean#L294) conserve les mêmes indices et les
     cinq champs sous les hypothèses virielle et initiales de l'étape 2, plus la seule hypothèse de densité.

**Pourquoi la densité compte.** Sur `T = L = 1`, si l'on ne retient que des modes
antisymétriques autour de `x = 1/2`, chaque mode a une intégrale nulle. Avec `Vprime = 1`,
`P(y) = −y`, `ρ = ν = ε = 1` et `γ = κ = c = 0`, la trajectoire nulle annule donc chaque
résidu modal, avec données et bornes P2 nulles. Pourtant le test encastré
`φ(t,x) = (1−t)x²(1−x)²` donne un résidu espace-temps `−(1/2)(1/30) = −1/60`.
C'est une illustration analytique du mode de défaillance, pas un contre-exemple formalisé en Lean.

Validation de l'étape 1 : `lake -f lakefile.lean --wfail build` réussi (18 256 tâches, zéro avertissement).
L'audit `#print axioms` des 13 théorèmes du module, auxiliaires privés inclus, et de la borne ponctuelle
de déplacement n'utilise que `propext`, `Classical.choice` et `Quot.sound`. Aucune preuve admise.

**Validation de l'étape 2.** Même commande sur le projet entier : **18 262 tâches**, zéro
avertissement. L'audit `#print axioms` couvre les 46 théorèmes des trois modules de l'étape 2
(1 de compacité, 19 du bilan fini, 26 de limite et traces), les 13 de l'étape 1 et 5 raccords
spatiaux/viriels : **64 déclarations**, uniquement `propext`, `Classical.choice`, `Quot.sound`.
Les auxiliaires privés sont inclus ; aucun `sorry` ni `admit` dans ces modules.

**Validation de l'étape 3.** `lake -f lakefile.lean --wfail build` : **18 264 tâches**, zéro
avertissement. L'audit `#print axioms` des **16 théorèmes** du nouveau module (auxiliaires privés
inclus) et des **5 raccords** à l'étape modale n'utilise que `propext`, `Classical.choice` et
`Quot.sound` ; aucun `sorry` ni `admit`.

**Portée.** La [famille spectrale](./EDP079SpectralEigenGalerkin.lean#L78) donnée par P3 n'est pas
automatiquement dense ; la [densité des coordonnées dans `ℓ²`](./EDP079GalerkinLimit.lean#L209) ne suffit pas.
La formulation choisie porte sur les tests spatiaux réguliers encastrés (option `C²`) et les profils
temporels `C¹` séparés. Elle n'affirme pas une identité pour une classe arbitraire de tests non séparés,
ni une trace forte de la vitesse en norme `L²ₓ`. L'inégalité d'énergie de P5 ne donne pas l'unicité (P6).

<a id="carte-p5"></a>
#### Carte P5 : de l'égalité de Galerkin à l'inégalité d'énergie de la limite

**Résultat.** Le [théorème physique P5](./EDP079GalerkinP5Energy.lean#L418) fournit sur les mêmes
indices les cinq champs de P4, leurs traces faibles, le résidu nul sur les tests de P4 et l'inégalité
ci-dessous. Avec `p = ∂ₓu`, `w = ∂ₓₓu`, `v = ∂ₜu`, `q = ∂ₓv`, poser

```text
E(t) = ∫₀ᴸ [ρ v²/2 + ε w²/2 + (c/2) p²w² + P(u)] dx,       P′ = −Vprime,
D(t) = ν ‖q(t)‖²₂ + γ ‖v(t)‖²₂,                            W(t) = κ ⟨p(t),v(t)⟩.
```

Pour tout poids continu `ψ : ℝ → ℝ`, non négatif sur `[0,T]`, le
[test](./EDP079GalerkinP5Energy.lean#L137) `η(s) = ∫ₛᵀ ψ(t) dt` satisfait `η(T) = 0`, `η ≥ 0` et `−η′ = ψ`.
L'[inégalité formalisée](./EDP079GalerkinP5Energy.lean#L321), écrite en intégrales sur le rectangle, est

```text
∫₀ᵀ ψ(t) E(t) dt + ∫₀ᵀ η(t) [D(t) + W(t)] dt ≤ η(0) E_initial.
```

Par exemple, `ψ = 1` donne `∫₀ᵀ E + ∫₀ᵀ (T−t)(D+W) ≤ T E_initial`.
Le [bilan fini](./EDP079GalerkinP5Energy.lean#L219) est une **égalité** : intégrer `Eₙ′ = −(Dₙ + Wₙ)`
contre `η` donne le terme `+η(0) Eₙ(0)` à droite. Le travail de transport n'a pas de signe ;
on ne peut ni le supprimer ni le compter parmi les dissipations positives.

| Terme | Passage à la limite sur les indices de P4 |
|---|---|
| Cinétique `ρ vₙ²/2` ; dissipation `ν qₙ² + γ vₙ²` | `vₙ ⇀ v`, `qₙ ⇀ q` dans `L²`. Pour `b ≥ 0` dans `L∞`, `2∫ fₙ b f − ∫ b f² ≤ ∫ b fₙ²` et le membre de gauche tend vers `∫ b f²`, car `bf ∈ L²`. Appliquer ce [minorant](./EDP079GalerkinP5Energy.lean#L60) avec `b = ψ, η, η` ; les coefficients `ρ/2, ν, γ` sont non négatifs. La [semi-continuité](./EDP079GalerkinP5Energy.lean#L86) vaut aussi sur [chaque fenêtre `[0,t]`](./EDP079GalerkinP5Energy.lean#L292) par indicatrice. |
| Flexion `ε wₙ²/2` | `wₙ → w` fortement dans `L²`, donc `wₙ² → w²` dans `L¹`. |
| Induration `(c/2)pₙ²wₙ²` | Le flux `pₙ²wₙ → p²w` et `wₙ → w` convergent fortement dans `L²`. Leur produit converge dans `L¹`, sans hypothèse `c ≥ 0`. |
| Potentiel `P(uₙ)` | Poincaré borne `uₙ` sur un intervalle compact ; la continuité de la **primitive énergétique** `P` donne `P(uₙ) → P(u)` dans `L²` sur le rectangle fini. Ces [trois convergences spatiales](./EDP079GalerkinP5Energy.lean#L47) sont fortes. |
| Travail `κ pₙ vₙ` | `η pₙ → η p` fortement dans `L²` ; `vₙ` est bornée et converge faiblement dans `L²`. L'[appariement faible–fort](./EDP079GalerkinP5Energy.lean#L94) conserve le signe du travail. |
| Énergie initiale | La [préparation](./EDP079GalerkinP5Energy.lean#L373) impose la convergence forte dans `L²ₓ` du déplacement, de ses deux dérivées et de la vitesse à `t = 0`. La [convergence de `Eₙ(0)`](./EDP079GalerkinP5Energy.lean#L391) vers l'énergie exacte des données est **prouvée sur la suite entière**, puis restreinte aux indices de P4. Les seules traces faibles de P4 ne donnent pas cette borne supérieure. |

**Hypothèses et portée.** Le corollaire physique reprend `0 < L`, `0 ≤ T`, `ρ,ν > 0`, `γ ≥ 0`,
le système de Galerkin, `P′ = −Vprime` avec `Vprime` continue, les bornes P2 de courbure et de vitesse,
la petitesse `4 |c| L B C₃ < ε` et la densité spatiale de P4. La préparation initiale remplace
les deux hypothèses plus faibles de P4. L'encastrement s'exprime par les deux IPP spatiales sans terme
de bord même pour des tests non nuls aux extrémités ; les conditions initiales sont celles de P4,
pas des évaluations ponctuelles de classes `Lp`. Il s'agit d'une inégalité **pondérée**, non d'une
égalité d'énergie ni d'une assertion à tout instant pour un représentant choisi.

**Validation P5.** `lake -f lakefile.lean --wfail build` : **18 266 tâches**, zéro avertissement.
L'audit `#print axioms` des **26 déclarations P5** (dont les 20 théorèmes, auxiliaires privés inclus)
et des **5 raccords P4** ne trouve que `propext`, `Classical.choice` et `Quot.sound` ; aucune preuve admise.

#### Obstruction dynamique aux bornes P2 seules

Même pour des solutions de Galerkin, une borne d'énergie initiale commune ne
suffit pas en général. Voici un contre-exemple analytique pour `L = 2π`,
`ρ₀ = γ = ε = 1`,
`ν = κ = c = 0` et `P = Vprime = 0`. Pour `N ≥ 1`, poser

```text
φ_N(x) = (1 - cos(Nx))/N²,
ω_N = √(N⁴/3 - 1/4),
d_N(t) = e^(-t/2) [cos(ω_N t) + sin(ω_N t)/(2ω_N)],
u_N(t,x) = d_N(t) φ_N(x).
```

Le mode `φ_N` est clamped, et
`∫φ_N² = 3π/N⁴`, `∫(φ_N'')² = π`. Ainsi `d_N` résout
`d_N'' + d_N' + (N⁴/3)d_N = 0`, l'équation de Galerkin sur ce mode,
avec `d_N(0) = 1`, `d_N'(0) = 0` et `E_N(0) = π/2`.
On peut porter la dimension à `N` en ajoutant les modes clamped
`sin(mx) - m sin(x)`, `2 ≤ m ≤ N` : ils sont orthogonaux à `φ_N` pour
les formes de masse et de flexion, donc leurs équations sont satisfaites
avec coefficients nuls. Ils sont analytiquement indépendants : en testant
une combinaison linéaire contre `sin(kx)`, `2 ≤ k ≤ N`, l'orthogonalité
des sinus annule chaque coefficient ajouté ; la masse strictement positive
de `φ_N` annule ensuite son coefficient. Ces espaces dépendent de `N` et
ne sont pas nécessairement emboîtés.

Sur tout `Q_T = (0,T) × (0,2π)` avec `T > 0`,
`u_N,xx = d_N(t) cos(Nx)` converge faiblement vers zéro, tandis que

```text
∫∫ |u_N,xx|² → (π/2) ∫₀ᵀ e^(-t) dt > 0.
```

L'orthogonalité spatiale prouve la convergence faible ; la limite des
normes suit de `ω_N → ∞` et du lemme de Riemann–Lebesgue. Aucune
sous-suite ne converge donc fortement dans `L²(Q_T)`. Les données initiales
ne convergent pas fortement dans l'espace d'énergie : cet exemple ne
tranche pas le cas de données bien préparées et d'espaces emboîtés. Il
montre néanmoins qu'une hypothèse supplémentaire, ou une exploitation
plus précise des données et équations, est indispensable pour P3.

**État de la formalisation.** Dans `EDP079GalerkinCompactness.lean`, le
mode encastré, l'oscillateur, les intégrales de masse et de courbure, le
système de Galerkin à un mode et l'énergie initiale `π/2` sont prouvés.
La dérivée spatiale troisième initiale a une intégrale du carré égale à
`πN²`, non uniformément bornée ; cela ne suffit pas à lui seul à exclure
une borne `L²(0,T;H³)`.

Le théorème `edp079HighFrequencyModeLp_orthogonal` exprime l'orthogonalité
des modes cosinus dans le vrai espace `L²(0,2π)`.
`edp079HighFrequencySpacetimeLp_norm_sub_sq` identifie le carré de la
norme `L²` espace-temps à l'intégrale itérée du carré, et
`edp079HighFrequencySpacetimeLp_no_cauchy_subsequence` prouve directement
l'absence de sous-suite de Cauchy dans cet espace. La preuve utilise une
minoration strictement positive des distances sur `(0,1) × (0,2π)`, sans
faire appel au lemme de Riemann–Lebesgue. Les mesures sur les intervalles
fermés et ouverts coïncident ici aux extrémités près, de mesure nulle.

De plus, `edp079HighFrequency_fieldXX_hasDerivAt` identifie la dérivée
spatiale de la courbure et
`edp079HighFrequency_third_derivative_spacetime_unbounded` prouve que
l'intégrale espace-temps de son carré n'est pas uniformément bornée pour
cette famille. L'obstruction dépasse donc la seule observation à `t = 0`.
Elle concerne le cas `ν = 0` : elle ne tranche pas séparément un régime où
`ν > 0`. Dans le bilan actuellement formalisé, le terme dissipatif
visco-élastique contrôle `uₓₜ`, pas directement `uₓₓₓ` ; une estimation
supplémentaire est nécessaire pour obtenir `L²_t H³_x`.

Dans `EDP079GalerkinCounterexample.lean`, `extended_system` étend les
trajectoires aux familles de `N` modes et vérifie toutes leurs équations
projetées ; `extended_initial_energy` et
`extended_no_spacetime_cauchy_subsequence` conservent l'énergie initiale
commune et la non-compacité pour le critère intégral ;
`growing_galerkin_Lp_counterexample` raccorde ces trajectoires au résultat
de non-Cauchy dans `L²` par égalité presque partout. Le théorème
`extended_uniform_decay` raccorde
ces trajectoires à la décroissance énergétique uniforme P2 avec un même
paramètre `α`. Les modes ajoutés sont ceux décrits ci-dessus.
Lean vérifie leur nombre et le système projeté ; leur indépendance sur
l'intervalle reste à établir. La convergence faible et la limite exacte
des normes sur tout `[0,T]` restent les arguments analytiques indiqués plus
haut. P3 n'est pas fermé pour une classe générale de trajectoires. Pour la famille
spectrale cohérente et `ν > 0`, la [carte P3](#carte-p3) donne au contraire l'estimation
pondérée, la compacité et l'identification dès que P2 et la petitesse indiquée sont vérifiées.

**Validation Lean.** Les cinq modules EDP 079 concernés compilent en mode
`lake env lean -DwarningAsError=true` sans diagnostic. Leurs cibles Lake
compilent sans avertissement avec :

```text
lake -f lakefile.lean --quiet --wfail build MCDS.EDP079GronwallChain MCDS.EDP079GalerkinLyapunov MCDS.EDP079GalerkinCompactness MCDS.EDP079GalerkinCounterexample MCDS.EDP079GalerkinLimit
```

`--quiet` masque uniquement les informations de progression, tandis que
`--wfail` fait échouer la construction en cas d'avertissement. L'audit
lexical des fichiers Lean de `MCDS/` n'a relevé aucune preuve admise ni
déclaration d'axiome hors commentaires et chaînes. `#print axioms` sur les
principaux résultats de Lyapunov, compacité, flux et potentiel ne relève
que `propext`, `Classical.choice` et `Quot.sound`.

Le BOM initial de `MCDS.lean` a été supprimé. Les deux déclarations dupliquées
de `NumericsAndConformal.lean` sont fournies par son import public de
`PhysiqueTransmediane.lean`, sans changement de leur énoncé. La bibliothèque
par défaut `MCDS` couvre le module racine et les 30 modules sous `MCDS/` ;
`warningAsError` est activé dans sa configuration. Le build
`lake -f lakefile.lean --wfail build` réussit sans erreur ni avertissement.
Les fichiers Lean isolés hors de cette bibliothèque et les dépendances
externes ne sont pas inclus dans cette certification. En particulier,
`vendor/leancert/LeanCert/CertifiedBounds/Li2.lean` contient deux preuves
admises ; les quinze théorèmes de la voie B audités ci-dessous n'en dépendent
pas selon `#print axioms`.

### Plan de correction P3–P4, régime `ν > 0`

Le test demandé ne peut pas être appliqué tel quel aux familles actuellement
encastrées : `edp079HighFrequency_neg_curvature_not_galerkin_test` prouve
que la courbure négative du mode encastré `(1-cos((n+1)x))/(n+1)²` ne peut
être une combinaison de *quelque* famille encastrée que ce soit, puisqu'elle
vaut `-1` en `0`. Une base propre du Laplacien de Dirichlet usuelle ne
satisfait pas, en général, la condition encastrée supplémentaire `uₓ = 0`.
Il ne suffit donc pas d'annoncer une « base propre Dirichlet/encastrement ».

Les nouveaux résultats Lean sont exactement les suivants :

- `edp079GalerkinTrajectorySystem_neg_curvature_test_at` déduit le résidu
  nul des équations modales **si** le test `-uₙ,xx` et ses deux dérivées
  représentées appartiennent à l'espace de Galerkin avec les mêmes
  coefficients. Ce n'est pas une preuve que cette condition est satisfaite.
- `edp079_bending_neg_curvature_test` établit par intégration par parties
  la contribution `ε ∫uₙ,xxx² - ε[uₙ,xx uₙ,xxx]₀ᴸ`, avec régularité et
  intégrabilité explicites ; le terme de bord n'est pas omis.
- `edp079GalerkinL2Projection` construit la projection spatiale à partir
  de la matrice de masse d'une famille indépendante sur `[0,L]`. Son
  erreur est orthogonale à toute combinaison modale ; l'identité de
  Pythagore et la contraction `‖Pₙf‖₂ ≤ ‖f‖₂` sont démontrées pour les
  fonctions continues. La constante de contraction vaut `1`, sans
  dépendance en `n` ; cela ne démontre pas une stabilité en `H²`.
- `edp079GalerkinTrajectorySystem_projected_neg_curvature_test_at` teste
  effectivement le système avec `Pₙ(-uₙ,xx)`. Sous les hypothèses explicites
  de régularité, `edp079Galerkin_projected_neg_curvature_bending_at` donne
  exactement le terme de bord et le défaut
  `ε ∫uₙ,xx ((Pₙ(-uₙ,xx))ₓₓ + uₙ,xxxx)`.
- Pour le mode encastré `φₙ = (1-cos((n+1)x))/(n+1)²`,
  `edp079HighFrequency_projected_curvature_orthogonal` vérifie que le test
  orthogonal à une dimension est `((n+1)²/3)φₙ`, et
  `edp079HighFrequency_explicit_projected_bending_fraction` montre que sa
  contribution de flexion vaut exactement **un tiers** de `∫(φₙ,xxx)²`.
  L'écart au test idéal est donc d'ordre principal, pas identiquement nul.
  Cet exemple ne réfute pas, à lui seul, une borne coercive uniforme avec
  une constante plus petite.

  #### Voie B : test spectral biharmonique et limite de l'absorption

  Le module [EDP079SpectralEigenGalerkin.lean](EDP079SpectralEigenGalerkin.lean)
  formalise une famille **supposée** cohérente de modes biharmoniques encastrés,
  orthonormés en masse et orthogonaux pour la flexion, avec valeurs propres
  positives, strictement croissantes et tendant vers l'infini. La construction
  et la complétude d'une telle famille ne sont pas démontrées.

  Pour `ψₙ = A uₙ = Σ λₖ aₙ,ₖ φₖ`, les théorèmes de ce module établissent :

  - la commutation de la troncature et de l'opérateur diagonal sur les
    coefficients, et l'identité entre `ψₙ` et la dérivée quatrième représentée ;
  - l'admissibilité de `ψₙ` et l'annulation du résidu modal, ainsi que celle
    du résidu faible sous les hypothèses d'intégrabilité explicites ;
  - l'identité exacte de flexion
    `ε ∫uₙ,xx ψₙ,xx = ε Σ λₖ² aₙ,ₖ²`, sans facteur de perte ;
  - pour toute queue finie `k ≥ K`, la borne
    `Σ λₖ aₖ² ≤ (Σ λₖ² aₖ²) / λ_K`, dès lors que la somme de droite est
    bornée. Cette majoration algébrique seule n'est pas une borne intégrée.
    Pour la voie demi-spectrale, le [raccord au `L²(Q_T)`](#carte-p3) ne demande
    pas la complétude d'une base infinie.

La compilation stricte du module et le build global `--wfail` réussissent sans
erreur ni avertissement. L'audit `#print axioms` des quinze théorèmes du
module ne relève que `propext`, `Classical.choice` et `Quot.sound`.

  **L'absorption ne découle pas de P2.** Le module prouve, pour tout `r ≠ 0`,
  que `aᵣ(t) = exp(-r²t)/r²` résout
  `aᵣ'' + 2r²aᵣ' + r⁴aᵣ = 0`. Avec `λ = r⁴`, son énergie
  `|aᵣ'|² + λ|aᵣ|²` est uniformément bornée par `2` pour `t ≥ 0`, et
  `∫₀¹ 2r²|aᵣ'|² = 1 - exp(-2r²) ≤ 1`. Pourtant
  `∫₀¹ λ²|aᵣ|² = (r²/2)(1 - exp(-2r²))` est non bornée lorsque `r` croît.
  C'est un contre-exemple pour un **modèle diagonal amorti** à coefficient
  strictement positif `ν = 2`, pas une réalisation démontrée du système
  encastré avec son amortissement Kelvin–Voigt. En particulier, il interdit de
  traiter cette estimation d'ordre `A` comme une conséquence algébrique
  automatique de l'énergie et de la dissipation ; il ne réfute pas par lui
  seul toutes les estimations d'ordre `H³` de l'EDP.

  Pour préciser les obligations d'absorption, posons formellement
  `ψ = Au`, `f = γuₜ + κuₓ - Vprime(u)` et
  `Iind = c ∫(uₓ uₓₓ² ψₓ + uₓ² uₓₓ ψₓₓ)`. Si les intégrales sont définies,
  Young donne, pour `ε > 0`,
  `|∫ f ψ| ≤ (ε/4)‖ψ‖₂² + ‖f‖₂²/ε`.
  Une borne uniforme de `‖f‖²` intégrée en temps exige notamment une borne de
  `Vprime` sur l'image de `u`, en plus des contrôles P2. En revanche P2 ne
  contrôle pas directement les dérivées `ψₓ`, `ψₓₓ` dans `Iind`. Intégrer par
  parties déplacerait ces dérivées sur les flux et nécessiterait de nouvelles
  bornes de régularité, tous les termes de bord devant être justifiés.

  Un critère **suffisant mais non démontré** serait, uniformément en `n`,
  `∫|Iind| ≤ η ∫‖ψ‖₂² + Cind` et
  `|∫(ρ₀⟨uₜₜ,ψ⟩ + ν⟨uₓₜ,ψₓ⟩)| ≤ η' ∫‖ψ‖₂² + Clin`,
  avec `η + η' < 3ε/4` et des constantes indépendantes de `n` ; les bornes
  sur `f` et l'identité résiduelle fourniraient alors la borne souhaitée.
  Ce critère n'est pas présenté comme acquis. En particulier, une intégration
  par parties temporelle de l'inertie fait apparaître `‖uₜ,xx‖₂²`, non contrôlé
  par la dissipation P2 de `uₓₜ`. Le terme visqueux avec le test spectral
  requiert également une analyse propre : l'opérateur de flexion encastré et
  le Laplacien ne sont pas automatiquement simultanément diagonaux. Des
  conditions initiales plus régulières, des estimations supplémentaires ou
  une autre méthode doivent être établies avant de revendiquer P3 ou P4.

  #### Multiplicateur spectral `A^(1/2)uₙ` : bilan et absorption

  Avec la normalisation `∫φᵢφⱼ = δᵢⱼ` et
  `∫φᵢ,xx φⱼ,xx = λᵢδᵢⱼ`, poser
  `ψ = Σ sqrt(λᵢ) aᵢ φᵢ` et
  `X² = Σ λᵢ sqrt(λᵢ) aᵢ² = Σ λᵢ^(3/2) aᵢ²`.
  Les nouveaux lemmes de `EDP079SpectralEigenGalerkin.lean` établissent :

  - l'admissibilité de `ψ`, l'annulation du résidu modal pondéré, et
    `ε ∫uₓₓ ψₓₓ = ε X²` ; l'égalité de la puissance réelle `3/2` est
    elle-même vérifiée dans Lean ;
  - `∫ψ² = Σ λᵢ aᵢ² = ∫uₓₓ²` par orthonormalité de masse et de flexion ;
  - pour `J = ρ₀ Σ sqrt(λᵢ) aᵢ' aᵢ`, l'identité
    `J' = ρ₀ Σ sqrt(λᵢ)(aᵢ')² - εX² - R`, où `R` est exactement le
    résidu faible testé par `ψ` après suppression de l'inertie et de la
    flexion. Il contient donc la viscosité, l'amortissement, le transport,
    le potentiel et les deux flux d'induration, sans hypothèse de signe.
    Le raccord exige l'intégrabilité explicite des densités modales restantes ;
  - la queue finie `Σ_{i≥K} λᵢ aᵢ² ≤ B/sqrt(λ_K)` si la somme
    `Σ_{i≥K} λᵢ^(3/2) aᵢ²` est majorée par `B`.

  Le module et le build global `lake -f lakefile.lean --wfail build`
  compilent sans erreur ni avertissement. L'audit `#print axioms` des douze
  nouveaux résultats ne relève que `propext`, `Classical.choice` et
  `Quot.sound` ; le module ne contient aucune preuve admise.

  Le contrôle de `Σ sqrt(λᵢ)(aᵢ')²` par `∫uₓₜ²` est fourni **sous**
  `EDP079SpectralHalfH1Coupling`, qui demande une constante `Cvel` indépendante
  de `n` telle que
  `Σ sqrt(λᵢ)vᵢ² ≤ Cvel ∫|(Σvᵢφᵢ)ₓ|²` pour tous les coefficients.
  Cette comparaison n'est pas une conséquence immédiate de l'orthogonalité de
  flexion. A1 dyadique fournit désormais `Cvel = 1/c₁` pour la famille donnée et
  `L > 0`, sans supposer que l'amortissement soit diagonal.

  **Calcul conditionnel des exposants des flux.** Ce calcul analytique n'est
  pas à lui seul une preuve des majorations spatiales. En plus de P2, il utilise
  les deux comparaisons suivantes : la première reste ouverte, la seconde est
  démontrée avec `Cψ = 1`.

  ```text
  ‖uₓₓₓ‖₂ ≤ C3 X,
  ‖ψₓ‖₂ ≤ Cψ X.
  ```

  La deuxième est l'autre sens d'une comparaison entre la forme `H¹` et
  `Σ sqrt(λᵢ)vᵢ²`, appliquée aux coefficients de `ψ` ; elle ne découle pas de
  `EDP079SpectralHalfH1Coupling`. Posons `M = ‖uₓₓ‖₂`. Les traces encastrées
  donnent `‖uₓ‖∞ ≤ sqrt(L) M` et `∫uₓₓ = 0`. Une inégalité de
  Gagliardo–Nirenberg 1D pour `uₓₓ` donne
  `‖uₓₓ‖₄² ≤ CG M^(3/2) ‖uₓₓₓ‖₂^(1/2)`. Ainsi, pour les deux termes
  individuels de la variation, avec les constantes indépendantes de `n` :

  ```text
  I1 = c ∫ uₓ uₓₓ² ψₓ
  |I1| ≤ A X^(3/2),
  A = |c| sqrt(L) CG sqrt(C3) Cψ M^(5/2).

  I2 = c ∫ uₓ² uₓₓ ψₓₓ
     = -2 I1 - c ∫ uₓ² uₓₓₓ ψₓ,
  |I2| ≤ 2 A X^(3/2) + D X²,
  D = |c| L C3 Cψ M².
  ```

  L'intégration par parties utilise notamment les traces nulles de `uₓ` et
  `ψₓ` et la régularité des approximations finies. Ensemble, les flux
  vérifient la meilleure borne issue de cette annulation algébrique :
  `|I1 + I2| ≤ A X^(3/2) + D X²`. Pour tout `η > 0`, Young donne

  ```text
  A X^(3/2) ≤ η X² + (27/256) A⁴ / η³.
  ```

  L'exposant sous-critique est donc `3/2` en `X`, et le coût dépend de
  `M¹⁰`. Le terme `D X²` est **critique** : l'énergie P2 borne `M`, mais ne
  garantit pas `D < ε`. Il faut par exemple une hypothèse explicite de
  petitesse `|c| L C3 Cψ sup M² < ε` avec une marge pour les autres termes,
  ou une structure de signe/commutateur différente. Ces exposants sont ceux
  du calcul affiché, sans revendication d'optimalité parmi toutes les méthodes.

  Sous la comparaison supérieure de `‖ψₓ‖₂`, le terme visqueux est contrôlé
  pour tout `η > 0` par
  `ν |∫uₓₜ ψₓ| ≤ η X² + ν² Cψ² ‖uₓₜ‖₂²/(4η)` ; la dissipation P2 et `ν > 0`
  contrôlent le dernier terme en temps. Les termes `γuₜ`, `κuₓ` et
  `-Vprime(u)` se contrôlent par Cauchy–Schwarz et `‖ψ‖₂ = M`, sous les
  bornes P2 et une borne adaptée de `Vprime(u)`. Le viriel aux extrémités est
  borné par Cauchy–Schwarz et P2. Ces calculs sont une autre estimation, non celle utilisée
  dans la [preuve compilée](#carte-p3), qui établit A2 et P3 avec la petitesse `4 |c| L U C₃ < ε`.
  Le passage à la limite des flux n'est pas une conséquence de ce seul viriel.

  #### Niveau A : comparaisons spectrales et terme de bord

  Pour `N+1` modes indexés de `0` à `N`, les résultats Lean donnent, sans
  hypothèse de comparaison uniforme supplémentaire,

  ```text
  ‖ψ‖₂² = Σ λᵢ aᵢ²,
  ‖ψₓₓ‖₂² = Σ λᵢ² aᵢ²,
  ‖ψₓ‖₂² = -∫ ψ ψₓₓ ≤ ‖ψ‖₂ ‖ψₓₓ‖₂,
  ‖ψₓ‖₂ ≤ L ‖ψₓₓ‖₂,
  Σ λᵢ² aᵢ² ≤ sqrt(λ_N) Σ λᵢ^(3/2) aᵢ².
  ```

  Le facteur `sqrt(λ_N)` est atteint par le dernier mode et n'est pas
  uniformément borné : Lean prouve que les poids `λ²` ne sont pas dominés
  uniformément par les poids `λ^(3/2)`. Cela caractérise la perte de la
  méthode passant par `‖ψₓₓ‖₂` ; **cela ne prouve pas** l'impossibilité d'une
  estimation uniforme de `‖ψₓ‖₂` par `X`.

  La chaîne `‖vₓ‖² ≤ ‖v‖ ‖vₓₓ‖ ≤ Σ sqrt(λᵢ)vᵢ²` n'est pas valide :
  Cauchy–Schwarz donne le **sens opposé** pour sa seconde inégalité.
  Une autre preuve matricielle indique une borne plus forte sans borne `H⁴`
  uniforme. Pour la matrice réelle
  `Bᵢⱼ = ∫φᵢ'φⱼ'` et `Λ = diag(λᵢ)`, `B` est symétrique positive. Pour
  `w = Σvᵢφᵢ`, les traces de déplacement et Bessel donnent
  `‖Bv‖² = ‖P_N(-wₓₓ)‖₂² ≤ ‖wₓₓ‖₂² = vᵀΛv` ; ainsi `B² ≤ Λ` au sens
  des formes. La monotonie opératorielle de la racine carrée donne alors
  `B ≤ sqrt(Λ)`. Pour `dᵢ = sqrt(λᵢ)aᵢ`, il vient
  `‖ψₓ‖₂² = dᵀBd ≤ Σ sqrt(λᵢ)dᵢ² = X²`, soit **`Cψ = 1`**.
  Lean prouve Bessel (`edp079SpectralEigen_bessel`), la positivité de `B`,
  l'inégalité matricielle réelle `B² ≤ Λ`
  (`edp079SpectralGradientMatrix_sq_le_diagonal`) et la monotonie
  opératorielle transférée des matrices complexes aux matrices réelles
  (`edp079_real_positive_matrix_le_of_square_le`). Le raccord complet est
  désormais le théorème `edp079SpectralEigen_gradient_le_half_spectral`.
  Les résultats `edp079SpectralHalfH1UpperCoupling_one`,
  `edp079SpectralHalf_test_gradient_le` et
  `edp079SpectralHalf_test_gradient_norm_le` certifient **`Cψ = 1`** sous
  les hypothèses de la famille et `L > 0`, sans borne `H⁴` supplémentaire.

  Pour le sens inverse, la matrice normalisée `M_N = A_N^(-1/4) G_N
  A_N^(-1/4)` et sa forme quadratique sont définies explicitement dans Lean.
  `edp079SpectralNormalizedGradientForm_eq_matrix` relie les entrées
  `(λᵢλⱼ)^(-1/4) ∫φᵢ'φⱼ'` à l'intégrale du gradient, et
  `edp079SpectralNormalized_lower_iff` prouve l'équivalence exacte entre
  `M_N ≥ c₁ I` uniformément et `c₁ Σ sqrt(λᵢ)vᵢ² ≤ ‖vₓ‖₂²`.
  Si cette minoration et `c₁ > 0` sont données,
  `edp079SpectralHalfH1Coupling_of_normalized_lower` fournit `Cvel = 1/c₁`.
  **La minoration uniforme est démontrée par la voie dyadique**, pas par
  cette seule réduction matricielle. `edp079SpectralHalf_lower_form_finite` donne une minoration
  positive explicite à dimension fixée, avec
  `c_N = 1/(L² sqrt(λ_N))`. Le théorème
  `edp079SpectralHalf_finite_lower_constant_tendsto_zero` démontre que cette
  constante tend vers zéro : elle ne ferme pas la minoration uniforme, sans
  pour autant exclure l'existence d'une meilleure constante.

  La stabilité de `V_N` par le biharmonique est déjà démontrée par
  `edp079SpectralEigen_test_eq_fourth_derivative`. Les nouveaux lemmes
  `edp079SpectralHalfInverse_fourth_derivative` et
  `edp079SpectralHalfInverse_bending_pairing` établissent, pour
  `w = Σ vᵢ/√λᵢ φᵢ`, respectivement `w'''' = Σ√λᵢ vᵢ φᵢ` et
  `∫wₓₓvₓₓ = Σ√λᵢ vᵢ²` ; les traces encastrées sont héritées de la famille.
  `edp079SpectralHalfInverse_gradient_pairing` prouve ensuite
  `Σ√λᵢ vᵢ² = -∫wₓₓₓvₓ`. Par Cauchy–Schwarz,
  `edp079SpectralHalfH1Coupling_of_third_resolvent` en déduit le couplage
  inférieur, **sous l'hypothèse explicite** de l'estimation uniforme
  `‖wₓₓₓ‖₂ ≤ C‖vₓ‖₂`. Si `C > 0`, le théorème
  `edp079SpectralNormalized_lower_of_third_resolvent` fournit alors la
  minoration matricielle `M_N ≥ (1/C) I` pour toutes les dimensions.
  Pour un forçage de norme duale majorée par `F`, le lemme
  `edp079SpectralEigen_resolvent_Hminus1_to_H1` prouve par énergie et
  Poincaré `‖wₓ‖₂ ≤ L² F`, sous l'hypothèse explicite de la borne duale
  testée en `w`. Cette estimation seule ne contrôle pas
  `‖A^(1/2)v‖_{H⁻¹}` par `‖vₓ‖₂` et ne démontre donc pas la minoration.

  La voie par primitives donne aussi l'estimation résolvante plus précise
  `‖wₓₓₓ‖₂ ≤ sqrt(6/5) ‖wₓₓₓₓ‖_{H⁻¹}` pour `L > 0`, avec la norme duale
  associée à `‖φₓ‖₂` sur `H¹₀`. En effet, pour `g = wₓₓₓ`,
  `m = L⁻¹∫g`, `q = x(L-x)` et `p = q - L²/6`, les traces encastrées
  donnent `∫qg = 0`. Cette dernière identité est maintenant formalisée par
  `edp079SpectralEigen_third_quadratic_moment_zero`. Comme `∫p = 0` et
  `∫p² = L⁵/180`, Cauchy–Schwarz donne
  `(mL³/6)² ≤ (L⁵/180)‖g-m‖₂²`, donc
  `‖g‖₂² = ‖g-m‖₂² + Lm² ≤ (6/5)‖g-m‖₂²`.
  `edp079_centered_primitive_bound` formalise cette dernière inégalité.
  `edp079_centered_primitive_constant_sharp` montre que le facteur `6/5`
  ne peut pas être diminué pour cette estimation de moment, même sur `[0,1]`.
  Le cas d'égalité est `g(x) = 5x² - 5x + 1` ; le lemme
  `edp079_centered_primitive_sharp_clamped_witness` construit un champ
  encastré dont `g` est la dérivée troisième. Cela ne démontre pas
  l'optimalité pour une famille spectrale tronquée particulière.
  `edp079_primitive_regular_dual_exact` prouve que le plus petit majorant
  du dual sur les tests continûment dérivables à traces nulles est
  exactement `‖g-m‖₂` : la borne supérieure suit de Cauchy–Schwarz et
  le test `φ(x) = ∫₀ˣ(g-m)` réalise l'égalité. En utilisant ce résultat,
  `edp079_primitive_dual_bound` prouve la constante `sqrt(6/5)` sous une
  borne duale explicite sur ces tests.
  `edp079SpectralEigen_third_dual_bound` applique ce résultat à la famille
  encastrée, et `edp079SpectralHalfH1Coupling_of_uniform_dual_bound`
  donne le couplage inférieur si la borne duale de `A^(1/2)v` par
  `C‖vₓ‖₂` est uniforme en `N`.
  L'identification complète avec le dual de Sobolev `H¹₀` n'est pas
  formalisée. Le contrôle dual uniforme requis n'est pas démontré non plus :
  cette voie de résolvante ne ferme donc pas A1. La voie dyadique ci-dessous
  ferme néanmoins la comparaison A1 sur les espaces de Galerkin finis.

  **Attention au sens de la comparaison des résolvantes.** Pour `B` le
  Laplacien de Dirichlet, la comparaison `A⁻¹ ≤ B⁻²` donne la moitié
  supérieure déjà démontrée ; la comparaison inverse avec une constante
  uniforme est fausse en général, même en testant des données dans `H⁻¹`.
  En effet, sur `[0,L]`, soit `E = span{1,x}⊥ ⊂ L²` et choisissons des
  `hₙ ∈ C_c^∞(0,L)` convergeant vers `1` dans `L²`, puis `fₙ = -hₙ''`.
  La résolution variationnelle encastrée donne
  `⟨fₙ,A⁻¹fₙ⟩ = ‖P_E hₙ‖₂² → 0`, alors que
  `⟨fₙ,B⁻²fₙ⟩ = ‖hₙ‖₂² → L > 0`. Ainsi aucune constante finie ne peut
  inverser cette comparaison. Cet argument est analytique, non formalisé ici.
  La régularité `A⁻¹ : H⁻¹ → H³` ne suffit pas à elle seule : le contrôle
  uniforme de `A^(1/2)v` dans `H⁻¹` reste précisément à prouver.

  Une voie analytique à formaliser pour le biharmonique encastré continu est
  la représentation par formes fermées, suivie de l'interpolation complexe :
  `D(A^(1/2)) = H²₀` et
  `D(A^(1/4)) = [L²,H²₀]_(1/2) = H¹₀` avec équivalence de normes.
  La borne `‖A^(1/4)v‖₂ ≤ C(L)‖vₓ‖₂` donne alors `c₁ = C(L)^(-2)`,
  indépendamment de `N`. Ces identifications d'espaces, la réalisation
  continue de `A` et les constantes ne sont pas encore formalisées ici ;
  elles ne sont pas un résultat issu du seul lemme de résolvante ci-dessus.
  Pour le théorème spectral abstrait et l'interpolation des domaines de
  puissances, voir [Fischbacher et al., *Abstract Left-Definite Theory*](https://arxiv.org/abs/2408.01514).
  Cette référence ne constitue pas une preuve Lean de l'identification des
  traces sur l'intervalle. La version Mathlib du projet fournit notamment les
  espaces de Bessel sur l'espace entier et la monotonie opératorielle, mais
  aucune identification exploitable de `[L²,H²₀]_(1/2)` avec `H¹₀` n'a été
  trouvée. Le domaine de l'opérateur encastré continu a depuis été construit
  et identifié à `H⁴ ∩ H²₀` dans P9 ; cela ne démontre pas les identifications
  de puissances fractionnaires invoquées ici.

  Pour A2, une approche distincte est de combiner la régularité elliptique
  `D(A) ⊂ H⁴`, la description `D(A^(1/2)) = H²₀` et l'interpolation
  `[H²,H⁴]_(1/2) ⊂ H³`. Elle donnerait
  `‖uₓₓₓ‖₂ ≤ C₃‖A^(3/4)u‖₂` et donc le poids `Σλᵢ^(3/2)aᵢ²`.
  Cette identification de domaines continus n'est pas revendiquée. Pour les combinaisons
  finies, la [preuve duale de A2](./EDP079GalerkinVirialA2.lean#L82) utilise les coefficients
  de tests réguliers à traces nulles et ne nécessite pas cette interpolation.

  **Audit de la voie dyadique.** Pour `t = δ²`, le noyau pair et
  Cauchy–Schwarz donnent un facteur `1/(2δ⁴)` sur le triangle
  `0 < s ≤ δ ≤ δ₀`. Son intégration en `δ` vaut exactement
  `(s⁻³ - δ₀⁻³)/6`. Le noyau final est donc `s⁻³` avec une différence
  seconde, et non une différence première. Cette dernière ferait diverger
  la semi-norme au voisinage de zéro pour une fonction non constante.
  `edp079_fractionH1_tonelli_triangle`, dans
  `EDP079SpectralFractionH1.lean`, formalise l'échange de Tonelli pour ce
  triangle et une fonction mesurable positive arbitraire `F(s)` ; les
  intégrales sont à valeurs dans `ℝ≥0∞` et peuvent être infinies. Ce lemme
  ne formalise ni le changement de variable ni l'évaluation du noyau.

  Pour une transformée de Fourier unitaire, l'identité analytique correcte est
  `∫₀∞ s⁻³ ‖g(·+s)-2g+g(·-s)‖₂² ds = 4 log(2) ‖g'‖₂²`.
  La constante est `4 log(2)`, et non `π`. L'annulation pertinente a lieu
  dans la différence seconde ; les intégrandes étant positifs, il n'y a pas
  d'annulation entre échelles `s`. Une borne `O(s²)` seule ne permet pas de
  conclure à l'intégrabilité contre `s⁻³`.

  Pour une preuve dyadique sans transformée de Fourier sur `ℝ`, le projet
  doit encore établir les étapes suivantes :
  1. `edp079FractionH1Sine` définit les sinus normalisés et
     `edp079FractionH1_sine_orthonormal` démontre leurs produits scalaires
     sur `[0,L]`. `edp079FractionH1_sine_truncation_sq` démontre Parseval
     pour les combinaisons finies, et
     `edp079FractionH1_sine_derivative_coefficient` relie par intégration
     par parties les coefficients de `v` à ceux de `vₓ`.
     `edp079FractionH1_sine_bessel` démontre la sommabilité ℓ² et la borne
     de Bessel pour toute fonction continue sur l'intervalle.
     `edp079FractionH1_oddExtension_fourier_parseval` applique maintenant
     Parseval de Fourier complexe au prolongement impair d'une fonction
     continue sur `ℝ` nulle en zéro : la somme sur `ℤ` vaut
     `L⁻¹ ∫₀ᴸ v²`. Le lemme
     `edp079FractionH1_interval_odd_fourier_parseval` étend ce résultat aux
     fonctions continues seulement sur `[0,L]` par pincement aux bornes.
     Les intégrales du prolongement impair contre les cosinus s'annulent
     et celles contre les sinus valent deux fois l'intégrale sur `[0,L]`
     (`edp079FractionH1_oddExtension_cos_integral` et
     `edp079FractionH1_oddExtension_sin_integral`) ; le coefficient
     complexe de fréquence zéro est nul.
     `edp079FractionH1_oddExtension_fourier_coefficient` identifie exactement
     les coefficients complexes et
     `edp079FractionH1_oddExtension_fourier_sq` établit le facteur `1/(2L)`.
     Le regroupement des fréquences opposées donne
     `edp079FractionH1_sine_parseval` :
     `Σₘ bₘ² = ∫₀ᴸ v²` pour `v` continue sur `[0,L]` et `v(0)=0`.
     `edp079FractionH1_sine_truncation_residual` identifie exactement
     l'erreur `L²` à la queue de cette série, et
     `edp079FractionH1_sine_truncation_second_sq` donne l'énergie de flexion
     finie. La complétude des cosinus pertinente pour l'égalité de l'énergie
     de `vₓ` reste distincte ; la borne de Bessel déjà démontrée suffit
     cependant au contrôle supérieur des séries fréquentielles ;
  2. **Relèvements de pente localisés certifiés**, `C²` et encastrés. Un
     unique polynôme cubique par couche ne suffit pas pour être raccordé à
     zéro en classe `C²` : `χ(x) = x(1-x/δ)³` sur `[0,δ]`, prolongé par
     zéro, est un choix quartique possible ;
  3. raccorder les estimations de séries dyadiques certifiées aux erreurs
     de troncature et de flexion des sommes de sinus.
     Pour les pentes au bord, la borne de Cauchy–Schwarz sur tous les modes
     jusqu'à `M` donne seulement un coût de l'ordre de l'énergie basse
     fréquence entière, non le facteur `1/M` annoncé. La preuve Lean
     conserve les sommes signées et utilise Cauchy–Schwarz pondéré et
     Tonelli discret, avec la constante `2√2/(√2−1)` ;
  4. **Projection désormais prouvée pour les tests réguliers encastrés.**
     `edp079_fractionH1_weak_eigenmode` dérive l'équation faible de chaque
     mode de `EDP079BiharmonicEigenGalerkinFamily` par deux intégrations par
     parties, avec les quatre traces du test nulles.
     `edp079_fractionH1_projection_error_le` prouve la meilleure
     approximation `L²`, et `edp079_fractionH1_projection_bending_le`
     la contraction de la flexion par orthogonalité du résidu projeté.
     `edp079_fractionH1_projection_K_le` assemble les deux pour tout `t`.
     Les fonctions test et leurs deux dérivées représentées sont supposées
     continues sur l'intervalle, avec les dérivées effectives à l'intérieur ;
     le lemme ne prétend pas encore traiter tous les tests Sobolev ;
  5. `edp079FractionH1K_physical_identity` formalise la `K`-fonctionnelle
     finie par complétion du carré : son minimum est
     `Σᵢ (t²λᵢ/(1+t²λᵢ))aᵢ²`, atteint pour
     `zᵢ = aᵢ/(1+t²λᵢ)`. `edp079FractionH1K_clamped_test_lower` relie
     ce minimum à chaque test régulier encastré par la contraction de
     projection. `edp079FractionH1K_weighted_integral` donne exactement
     `∫₀∞ K_N(t) dt/t² = (π/2) Σᵢ√λᵢ aᵢ²`.
     `edp079P3_quarter_lower_of_integrable_K_cost` montre précisément que
     l'existence, pour chaque champ, d'un coût intégrable `g` tel que
     `K_N(t) ≤ t²g(t)` et `∫g ≤ C‖vₓ‖²`, avec `C > 0` indépendant de
     `N`, entraîne `EDP079SpectralQuarterH1LowerBound` pour
     `c₁ = π/(2C)`. La preuve dyadique intégrale ci-dessous majore directement
     l'intégrale du noyau continu `g(t) = K_N(t)/t²` pour `t > 0` ;
     aucun majorant supplémentaire n'est à construire pour A1 finie.

  Attention aux constantes du raccord proposé : pour
  `χδ(x) = x(1-x/δ)³` sur `[0,δ]`, les calculs directs donnent
  `∫χδ² = δ³/252` et `∫(χδ'')² = 24/(5δ)`, et non `36/(5δ)`.
  Les deux raccords localisés gauche et droit, leur régularité `C²`, leurs
  traces et ces deux normes sur `[0,L]` sont certifiés dans
  `EDP079SpectralFractionH1.lean`. `edp079FractionH1ClampedLift` corrige
  les deux pentes de toute fonction `C²` déjà nulle aux extrémités, et
  les quatre traces encastrées du résultat sont démontrées.
  `edp079FractionH1ClampedLift_projection_K_le` raccorde ce test à la
  contraction spectrale de la `K`-fonctionnelle, sans hypothèse de
  dimension supplémentaire.
  Les deux coûts spatiaux sont maintenant majorés par
  `edp079FractionH1ClampedLift_error_bound` et
  `edp079FractionH1ClampedLift_bending_bound`, avec les facteurs
  `δ³/84` et `72/(5δ)` devant la somme des carrés des pentes. Ces bornes
  restent valables lorsque les couches de bord se chevauchent.
  `edp079FractionH1_weighted_slope_le` prouve la borne pondérée pour toute
  troncature finie, avec `Σₘ≤M m⁻¹ᐟ² ≤ 2√M`.
  `edp079FractionH1_dyadic_slope_series` certifie la borne de Hardy infinie
  avec la constante `2√2/(√2−1)` dans `ℝ≥0∞`, sans supposer la convergence.
  `edp079FractionH1_dyadic_slope_series_real` donne la convergence et la
  même borne réelle sous l'hypothèse explicite `Σ cₘ² < ∞`.
  Les deux séries fréquentielles sont certifiées dans `ℝ≥0∞`, avec la
  constante `4/3`, par `edp079FractionH1_high_frequency_series` et
  `edp079FractionH1_low_frequency_series`. Les indices des modes sont `m+1`.
  `edp079FractionH1_sine_weighted_bessel` et
  `edp079FractionH1_sine_frequency_series` contrôlent leurs versions pour
  les coefficients sinus par l'énergie `∫₀ᴸ vₓ²`, grâce à Bessel pour les
  cosinus et à l'intégration par parties. De même,
  `edp079FractionH1_sine_boundary_slope_series` contrôle les deux séries
  de pentes des troncatures, chacune par
  `(2√2/(√2−1))(2/L) ∫₀ᴸ vₓ²` ; les signes de la pente droite sont
  conservés. `edp079FractionH1_sine_physical_series` somme les coûts
  physiques de troncature et de flexion ; `edp079FractionH1K_dyadic_sample_bound`
  et `edp079FractionH1K_dyadic_sample_series` les raccordent aux coûts
  spectraux échantillonnés. La sélection d'échelle
  `edp079FractionH1K_dyadic_scalar` et l'inégalité de Poincaré traitent
  toutes les fréquences, y compris les petites.

  **A1 finie fermée.** Pour toute famille
  `EDP079SpectralEigenGalerkinFamily L` et `L > 0`,
  `edp079FractionH1_quarter_spectral_le_gradient` démontre uniformément en
  `N` et `v` :
  `Σᵢ √λᵢ vᵢ² ≤ (1+5C) ∫₀ᴸ vₓ²`, où
  `C = 4(1+π⁴)/π² + (6053/105)·2√2/(√2−1)`.
  `edp079P3_quarter_lower_dyadic` fournit donc l'hypothèse
  `EDP079SpectralQuarterH1LowerBound` avec `c₁ = 1/(1+5C) > 0`.
  `edp079P3_half_H1_coupling_dyadic` fournit directement le couplage
  inertiel à la dissipation avec la constante `1+5C`.
  Combinée à `edp079SpectralEigen_gradient_le_half_spectral`, cette borne
  établit l'équivalence uniforme des énergies sur les espaces de Galerkin.
  Elle ne construit ni la base propre ni l'opérateur continu, et n'établit
  pas l'identification des domaines de Sobolev continus.

  **Discrétisation intégrale, Parseval et forme infimum.** La représentation
  intégrale est maintenant énoncée avec l'infimum physique sur `V_N` :
  `edp079FractionH1K_physical_iInf` prouve
  `⨅ w ∈ V_N, ‖v−w‖² + t²‖w_xx‖² = Σ t²λᵢ/(1+t²λᵢ) vᵢ²`, et
  `edp079FractionH1K_physical_iInf_integral` donne
  `∫₀^∞ t⁻² ⨅_w (…) dt = (π/2) Σ √λᵢ vᵢ²`.
  `edp079FractionH1K_kernel_dyadic_interval` borne l'intégrale du noyau sur
  `[t_{j+1}, t_j] = [(d/2)², d²]` par `3·d²λ/(1+d⁴λ)`, et
  `edp079FractionH1K_kernel_tail` borne la queue `∫_{L²}^∞` par `1/L²`.
  La récurrence `edp079FractionH1KKernel_dyadic_partial`, puis le passage à
  la limite `t_J = (L/2^J)² → 0` dans
  `edp079FractionH1K_weighted_integral_dyadic_le`, donnent
  `(π/2) Σ √λᵢ vᵢ² ≤ Σ vᵢ²/L² + 3 Σⱼ Dⱼ`, sans échange limite-intégrale.
  Avec Poincaré et les échantillons dyadiques,
  `edp079FractionH1_quarter_spectral_integral_le_gradient` démontre
  `(π/2) Σ √λᵢ vᵢ² ≤ (1+3C) ∫₀ᴸ vₓ²`. L'instance
  `edp079P3_quarter_lower_dyadic_integral` fournit donc
  `c₁ = π/(2(1+3C)) ≈ 1,207·10⁻³`, contre `1/(1+5C) ≈ 4,611·10⁻⁴` pour la
  sélection scalaire, avec `C ≈ 433,53` ; la constante est améliorée d'un
  facteur d'environ `2,62`.
  Les séries réelles `edp079FractionH1_high_frequency_series_real` et
  `edp079FractionH1_low_frequency_series_real` donnent la convergence et la
  borne `4/3` sous `Σ (m+1)² bₘ² < ∞`. Par prolongement pair et
  `hasSum_sq_fourierCoeff`, `edp079FractionH1_cosine_parseval` établit
  Parseval pour les cosinus des fonctions continues de moyenne nulle ;
  `edp079FractionH1_derivative_sine_parseval` en déduit
  `‖vₓ‖² = Σ ((m+1)π/L)² bₘ²` pour `v` de classe `C¹` nulle aux bords, et
  `edp079FractionH1_galerkin_sine_parseval` donne les deux identités de
  Parseval, pour `‖v‖²` et `‖vₓ‖²`, sur `V_N`.
  `EDP079SpectralQuarterH1LowerBound` est définie dans
  `EDP079GalerkinP3Assembly.lean`, qui importe `EDP079SpectralEigenGalerkin`
  et `EDP079SpectralFractionH1`. L'instance ne peut donc pas être placée dans
  `EDP079SpectralEigenGalerkin.lean` sans créer un cycle d'imports.
  Elle est construite dans Assembly à partir du théorème de FractionH1.
  Après intégration de cette preuve, `lake -f lakefile.lean --wfail build`
  réussit sur tout le projet sans erreur ni avertissement. L'audit
  `#print axioms` des nouveaux résultats ne révèle que `propext`,
  `Classical.choice` et `Quot.sound`.
  Le prolongement par zéro à gauche de zéro n'est pas dérivable en zéro
  puisque la dérivée à droite y vaut `1` ; la régularité visée est bien
  `C²([0,L])`, pas `C²(ℝ)` pour ce prolongement. Avec les sinus normalisés,
  si `cₘ = sqrt(2/L) (mπ/L)bₘ`, alors
  `Σ cₘ² ≤ (2/L) ‖vₓ‖²` par Bessel, et non `‖vₓ‖²`. L'égalité
  correspondante est désormais démontrée par
  `edp079FractionH1_derivative_sine_parseval`.

  Validation de cette tranche, y compris les séries dyadiques, les identités
  de la `K`-fonctionnelle et les résultats partiels sur les sinus :
  `lake -f lakefile.lean --wfail build` réussit avec zéro erreur et zéro
  avertissement. La sortie n'est pas
  silencieuse : elle contient des informations rejouées d'autres modules.
  Les résultats contrôlés par `#print axioms`, y compris les nouvelles
  identités et l'estimation de résolvante conditionnelle, ne dépendent que
  de `propext`, `Classical.choice` et `Quot.sound`. La recherche des mots
  `sorry`, `admit` et `axiom` dans les fichiers Lean de `MCDS` ne trouve
  que des occurrences dans des commentaires.

  Pour `q = uₓₓₓ`, Lean démontre exactement

  ```text
  ∫₀ᴸ q² = [uₓₓ q]₀ᴸ - ∫₀ᴸ uₓₓ uₓₓₓₓ.
  ```

  Les traces encastrées sur `u` et `uₓ` ne rendent pas automatiquement le
  terme de bord nul. Le lemme
  `edp079SpectralEigen_third_bound_of_boundary_and_bulk` fournit le contrôle
  `∫q² ≤ (Cboundary + Cbulk) X²` si les deux contributions sont
  effectivement majorées par ces constantes ; la preuve uniforme de ces deux
  majorations, ou une équivalence spectrale de domaine alternative, reste
  ouverte dans cette interface abstraite. Les modules P9 construisent depuis
  la base propre complète et identifient les domaines Sobolev correspondants,
  comme indiqué plus loin ; ils ne démontrent pas pour autant cette estimation
  de bord particulière.

  **Niveaux B et C conditionnels.** Le module
  `EDP079GalerkinP3Assembly.lean` introduit
  `EDP079SpectralQuarterH1LowerBound`, maintenant démontrée par
  `edp079P3_quarter_lower_dyadic`, et établit l'équivalence des énergies
  finies, sans affirmer l'équivalence des domaines
  continus. `edp079P3_uniform_virial_bound` intègre le bilan, utilise la
  dissipation visco-élastique pour contrôler l'inertie, et fournit une
  constante uniforme explicite pour `∫Xₙ²`. Les bornes de flux, de
  dissipation, des termes restants et des extrémités de `J` restent des
  hypothèses ; elles ne sont pas déduites automatiquement de P2. La marge de
  petitesse doit inclure toute absorption visqueuse comptabilisée dans ces
  hypothèses.

  `edp079P3_integrated_curvature_tail` relie ensuite la borne intégrée
  `Σλᵢ^(3/2)aᵢ²` aux queues de courbure, avec le facteur `1/√λₖ`.
  `edp079P3_virial_to_strong_subsequence` enchaîne les niveaux B et C et
  extrait une sous-suite fortement convergente dans un espace complet ;
  `edp079P3_curvature_L2_subsequence` instancie l'extraction pour le champ
  Galerkin `uₙ,xx` dans `L²(Q_T)`, sous hypothèse de représentation des
  queues. Cette dernière hypothèse est supprimée dans
  `EDP079GalerkinP3Physical.lean` : `edp079P3TailLp_norm_sq` prouve
  l'identité exacte entre la norme `L²(Q_T)` de la queue physique et son
  énergie modale intégrée, dont l'intégrabilité est également démontrée.
  `edp079P3SpectralX` réalise concrètement `Xₙ`, avec son identité spectrale,
  sa positivité et l'intégrabilité de son carré.
  `edp079P3_virial_to_curvature_L2_subsequence` assemble ainsi le viriel et
  l'extraction pour les courbures physiques.
  `edp079P3_virial_to_curvature_L2_subsequence_dyadic` supprime les
  prémisses `c₁` et `hquarter` lorsque `L > 0`, grâce à
  `edp079P3_quarter_lower_dyadic_integral` ; la borne obtenue contient le
  facteur `2(1+3C)/π`. Les prémisses exactes et leur raccord à P2 figurent dans
  la [carte P3](#carte-p3). A2 est démontrée et utilisée pour estimer les flux physiques ;
  elle n'est pas une condition supplémentaire de l'extraction quand la borne intégrée est donnée.

  #### Coefficients modaux et signe du second flux

  L'identité d'intégration par parties est maintenant prouvée dans Lean,
  d'abord avec le terme de bord puis pour deux combinaisons de Galerkin
  encastrées :

  ```text
  I2 = -2 I1 - c ∫ uₓ² uₓₓₓ ψₓ,
  I1 + I2 = -I1 - c ∫ uₓ² uₓₓₓ ψₓ.
  ```

  Le calcul est signé : aucune valeur absolue ne figure dans cette identité.
  Une fois le test développé, il faut **quatre indices** ; un coefficient à
  trois indices décrirait seulement le champ cubique pour un indice de test
  fixé. Les deux tenseurs formalisés sont

  ```text
  Sᵢⱼₖₗ = ∫ φᵢ' φⱼ'' φₖ'' φₗ',
  Tᵢⱼₖₗ = ∫ φᵢ' φⱼ' φₖ''' φₗ'.
  ```

  Pour `u = Σ aᵢφᵢ`, `ψ = Σ dₗφₗ`, Lean prouve l'expansion intégrée exacte
  `∫uₓ²uₓₓₓψₓ = Σₗₖⱼᵢ aᵢaⱼaₖdₗ Tᵢⱼₖₗ` ; pour le test demi-spectral,
  `dₗ = sqrt(λₗ) aₗ`. Il établit aussi les symétries de `T` entre les trois
  positions portant une dérivée première et la relation signée

  ```text
  Tᵢⱼₖₗ = -Sⱼᵢₖₗ - Sᵢⱼₖₗ - Sᵢₗₖⱼ,
  Tᵢᵢᵢᵢ = -3 Sᵢᵢᵢᵢ,   Sᵢᵢᵢᵢ ≥ 0 pour L ≥ 0.
  ```

  Ces formules calculent les coefficients **en fonction des modes supposés** ;
  la construction effective de la base propre et des valeurs exactes de ses
  intégrales n'est pas formalisée. Sur un seul mode, avec `c ≥ 0`, le second
  flux vaut `c sqrt(λᵢ) aᵢ⁴ Sᵢᵢᵢᵢ ≥ 0`, et les deux flux réunis valent deux
  fois cette quantité. Ce résultat diagonal ne démontre aucun signe pour les
  termes mixtes.

  Le build global strict réussit sans erreur ni avertissement ; l'audit
  `#print axioms` des dix-sept nouveaux résultats ne relève que `propext`,
  `Classical.choice` et `Quot.sound`.

  Un **sondage numérique non certifié**, indépendant des théorèmes Lean,
  indique même que le second flux isolé n'a vraisemblablement pas toujours un
  signe positif. Pour `L = 1`, des modes biharmoniques encastrés normalisés
  en `L²`, `c = 1`, et les coefficients `(1, 0, 0.0015, 0, 0.0193)`,
  l'intégration à 55 chiffres donne environ `I1 = 124127.06466`,
  `I2 = -49384.06034` et `I1 + I2 = 74743.00432`. Les racines utilisées de
  `cosh(β) cos(β) = 1` sont approximativement `4.73004`, `7.85320`,
  `10.99561`, `14.13717`, `17.27876`, avec `sqrt(λᵢ) = βᵢ²`.
  L'orientation des modes est fixée par
  `φᵢ(x) = Kᵢ [cosh(βᵢx) - cos(βᵢx) - σᵢ(sinh(βᵢx) - sin(βᵢx))]`,
  `σᵢ = (cosh(βᵢ) - cos(βᵢ))/(sinh(βᵢ) - sin(βᵢ))`, et `Kᵢ > 0`
  choisi pour que `∫φᵢ² = 1`.
  Ce sondage n'est ni un contre-exemple certifié dans Lean, ni une preuve de
  signe pour le flux total ; il indique seulement où chercher une certification
  ou une structure combinée.

  **Petitesse : portée exacte.** Lean démontre maintenant l'absorption
  algébrique suivante : si, pour `X ≥ 0`,
  `-I ≤ A X sqrt(X) + |c| C M² X²`, `M² ≤ E`,
  `C ≥ 0`, `η > 0` et `|c| C E + η < ε`, alors

  ```text
  0 < ε - |c| C E - η,
  (ε - |c| C E - η) X² ≤ ε X² + I + A⁴/(8η³).
  ```

  La constante `1/8` est une majoration certifiée obtenue par deux applications
  élémentaires de Young, non la constante optimisée `27/256` du calcul précédent.
  Un lemme assemble également cette absorption depuis l'identité signée et les
  deux estimations spatiales séparées sur `I1` et le terme critique `J`.
  Un second théorème intègre cette inégalité sur `[0,T]` : si les hypothèses
  spatiales sont uniformes et si le bilan restant satisfait explicitement
  `∫₀ᵀ(ε X² + I) ≤ B`, il établit

  ```text
  (ε - |c| C E - η) ∫₀ᵀ X² ≤ B + T A⁴/(8η³).
  ```

  Cette borne est indépendante de `N` seulement lorsque toutes les constantes
  et toutes les hypothèses le sont ; `E` majore `M²`, et doit donc être relié
  à la borne d'énergie initiale par les théorèmes P2.
  Cette formule décrit l'assemblage conditionnel général. Pour les trajectoires propres,
  la [preuve physique](#carte-p3) établit directement la borne de flux purement quadratique,
  la dissipation et `B_T`, puis P3 sous P2 et la petitesse affichée. Elle n'utilise
  pas la constante sous-critique `A`.

Le tableau suivant concerne le **test de courbure projeté** ; il ne rajoute
pas de conditions au critère demi-spectral de la [carte P3](#carte-p3).

| Priorité | Dépendances | Travail et critère de validation |
|---|---|---|
| 1 — choix du test | Espaces encastrés, équations modales | La construction de `Pₙ(-uₙ,xx)`, l'orthogonalité et la contraction `L²` sont prouvées. Restent les estimations de stabilité et de commutateur d'ordre supérieur uniformes en `n`, ou un autre schéma à conditions au bord explicites. |
| 2 — bilan supérieur | 1, régularité et traces | Le test projeté et la décomposition exacte de sa contribution de flexion sont prouvés. Dériver le reste du bilan sur les trajectoires, tous termes de bord et de projection inclus ; relier les dérivées représentées aux dérivées effectives. Aucun terme de bord ou d'erreur de projection ne peut être écarté sans preuve. |
| 3 — absorption `ν > 0` | 2, bilan P2, données initiales uniformes | Prouver la borne de dissipation `∫‖uₙ,xt‖²`, contrôler inertie, potentiel, transport et induration, puis établir `supₙ ∫₀ᵀ‖uₙ,xxx‖² ≤ C_T` avec constante indépendante de `n`. Le coefficient `ν` doit intervenir explicitement. |
| 4 — queue spatiale | 3, base et projections concrètes | Prouver Parseval ou une inégalité spectrale pour la courbure, puis raccorder la borne à `edp079_uniform_weighted_tail_of_total_bound` et `edp079_spectral_tail_bound_implies_uniform_tail`. Préciser l'opérateur, ses valeurs propres et ses domaines. |
| 5 — temps et extraction | 4, P2 | Contrôler les basses fréquences en temps, extraire une sous-suite commune et identifier sa limite avec `uₓₓ`. Appliquer le critère de convergence forte ; une queue spatiale seule ne suffit pas. |
| 6 — flux P4 | 5, convergence des pentes et hypothèses sur `Vprime` | Identifier les deux flux et `Vprime(uₙ)` dans les espaces requis par les tests. Utiliser les lemmes déjà formalisés seulement après avoir établi toutes leurs hypothèses sur la même sous-suite. |
| 7 — certification | 1–6 | Compilation stricte, absence de preuves admises et audit des axiomes des nouveaux résultats ; documenter les hypothèses, les constantes et les limites exactes. |

Pour guider le verrou 3, si le test non projeté est effectivement admissible
et toutes les intégrations par parties sont justifiées, poser
`a = uₓ`, `b = uₓₓ`, `q = uₓₓₓ`. Avec `a = 0` aux bords, le terme
d'induration se réécrit formellement
`c ∫ a²q² - (c/3) ∫ b⁴`, sous annulation du terme de bord correspondant.
Une inégalité unidimensionnelle de Gagliardo–Nirenberg fournit
`∫b⁴ ≤ C_L (‖b‖₂³‖q‖₂ + ‖b‖₂⁴)` ; la borne P2 de `‖b‖₂` et Young
permettraient alors d'absorber une fraction de `ε‖q‖₂²`. Le terme
inertiel fait apparaître `ρ₀‖uₓₜ‖₂²`, contrôlé en temps par la dissipation
si `ν > 0`. Le terme croisé temporel `∫uₓₜ uₓ` se réécrit
`-∫uₜ uₓₓ` grâce aux traces, et se contrôle aux extrémités par P2.
Le potentiel requiert une borne de `Vprime(uₙ)` sur l'image effectivement
contrôlée de `uₙ` ; le transport et tous les termes projetés doivent être
traités séparément. Ces calculs sont un **plan conditionnel**, pas une preuve
Lean ni une estimation uniforme pour les familles encastrées actuelles.

Enfin, la somme `∑ μₖ³ |aₙ,ₖ|²` correspond à la norme `H³` dans une
base appropriée d'un opérateur d'ordre deux avec valeurs propres `μₖ` et
relations de bord compatibles. Pour l'opérateur de flexion d'ordre quatre,
ses propres valeurs `λₖ` conduisent plutôt à une puissance de type
`λₖ^(3/2)` ; l'équivalence avec la norme `H³` et les conditions au bord
doit être démontrée, pas postulée.

### Critères de réussite du passage à la limite

Sur chaque intervalle `[0,T]`, pour une suite de solutions Galerkin de
dimension croissante et des données compatibles :

1. **Cadre et bornes.** Énoncer les hypothèses sur les coefficients, le
   potentiel, les données et le bord ; choisir les espaces de solution et de
   test. Prouver les bornes spatiales et temporelles requises, uniformes en
   dimension, ainsi que l'existence sur `[0,T]` des approximations retenues.
2. **Compacité.** Extraire une même sous-suite et préciser pour chaque champ
   les espaces et topologies de convergence. Les bornes à temps fixé ne
   suffisent pas à elles seules : justifier la compacité en temps-espace.
3. **Identification des flux.** Dans le résidu faible, traiter séparément
   `c uₙ,x (uₙ,xx)²` et `c (uₙ,x)² uₙ,xx`, ainsi que `Vprime(uₙ)`.
   Par exemple, une voie suffisante à établir est la convergence forte de
   `uₙ,xx` dans `L²((0,T) × (0,L))` et de `uₙ,x` dans `L∞` sur ce domaine,
   avec les bornes correspondantes ; une autre méthode doit identifier les
   mêmes flux dans des espaces adéquats. La seule convergence faible de
   `uₙ,xx` ne suffit pas à identifier son carré en général.
4. **Équation et traces.** Approcher tous les tests admissibles par des tests
   de Galerkin, passer à chaque terme dans la formulation intégrée en temps
   et prouver l'équation limite. Justifier les traces spatiales, les données
   initiales de déplacement et de vitesse, et les topologies dans lesquelles
   elles sont atteintes.
5. **Énergie.** Établir la convergence des énergies initiales et du terme de
   transport, ainsi que la semi-continuité inférieure des termes concernés,
   sous les hypothèses adaptées. Obtenir l'inégalité énergétique de la
   solution limite avec le bon signe ; ne revendiquer une égalité que si les
   convergences et la régularité supplémentaires la justifient. Une borne
   exponentielle avec `κ ≠ 0` n'est pas une décroissance automatique.
6. **Non-vacuité et certification.** Fournir des données satisfaisant toutes
   les hypothèses, sans supposer les convergences ou l'équation à prouver ;
   compiler les énoncés Lean et leurs dépendances, vérifier l'absence de
   `sorry` et examiner les axiomes des théorèmes centraux. La convergence
   d'une sous-suite et l'existence faible ne prouvent pas l'unicité.

## État synthétique du jalon analytique

Validation actuelle : `lake env lean MCDS\EDP079GalerkinLimit.lean` réussit.

**Résultats compilés**
- Contrôle coercif de `u_t` et `u_xx` par l'énergie, sous les hypothèses
  déclarées de positivité et de coercivité.
- Borne `L³` de `u_x` depuis le contrôle `L²` de `u_xx` et la trace clamped.
- Résultats abstraits de compacité, passage modal et convergence des flux
  cubiques sous les hypothèses explicites de convergence forte.
- Pour la voie B, A1 et A2 sont démontrées sur les espaces finis, uniformément en dimension.
  Sous P2 et petitesse, la [chaîne virielle](#carte-p3) donne `hbound` et une sous-suite
  de déplacement, pente et courbure convergeant fortement avec dérivées faibles identifiées.
- Chaîne énergie → courbure `L²` → Arzelà–Ascoli → convergence forte `L³`
  de `u_x` à temps fixé, sous une borne d'énergie commune.
- Règle de chaîne ponctuelle de la densité d'énergie et décomposition
  ponctuelle du résidu pour le test vitesse.
- Identité intégrée de la première variation d'induration pour le test
  déplacement, sans hypothèse sur la trajectoire ; son raccord au système
  Galerkin et au bilan de viriel reste à établir.
- Dérivation de l'énergie spatiale intégrée sous des hypothèses explicites de
  différentiabilité ponctuelle, mesurabilité et domination intégrable locale
  du taux par rapport à la variable spatiale.
- Sur un rectangle compact temps-espace, la continuité conjointe du taux donne
  une borne uniforme; sur `[0,L]`, le corollaire
  `edp079EnergyRatePath_dominated_of_continuousOn` convertit cette borne en
  domination intégrable presque partout, sous l'hypothèse `0 ≤ L`.
- `edp079EnergyRatePath_continuousOn_of_fields` construit cette continuité
  depuis la continuité conjointe de chacun des sept champs et la continuité de
  `Vprime`; `edp079EnergyRatePath_dominated_of_fields` fournit alors le
  dominateur intégrable constant.
- `edp079GalerkinEnergyFields_jointContinuousOn` établit la continuité conjointe
  des sept champs à partir des sommes modales finies, de la régularité `C²`
  spatiale et de la continuité locale de l'accélération modale.
  `edp079GalerkinModeSum_hasDerivAt` et ses quatre corollaires pour `u`, `u_t`,
  `u_x` et `u_xx` dérivent les champs directement depuis les identités
  `HasDerivAt` déjà portées par `EDP079GalerkinTrajectory`.
- `edp079GalerkinEnergyIntegralPath_hasDerivAt_of_regularTrajectory` déduit
  alors automatiquement intégrabilité spatiale, mesurabilité presque partout,
  domination compacte du taux et dérivabilité de l'énergie intégrée, sous
  `0 ≤ L`, `P' = -Vprime`, `Vprime` continu et accélération modale continue
  localement. Cette hypothèse reste dans l'énoncé général ; elle est dérivée
  pour les solutions locales du champ résolu, et leur bilan local est désormais
  établi comme décrit au chantier 2.
- Linéarité du résidu en son triple test et identification du test continu par
  la vitesse de Galerkin à la somme finie des résidus modaux, sous
  l'intégrabilité explicite des résidus de chaque mode. Le système projeté
  implique alors l'annulation du résidu continu testé par cette vitesse.
  `edp079GalerkinModeResidual_intervalIntegrable_of_fields` dérive maintenant
  l'intégrabilité modale de la continuité spatiale des champs et des modes,
  sans hypothèse d'intégrabilité séparée.
- Le théorème
  `edp079GalerkinEnergyIntegralPath_hasDerivAt_of_trajectorySystem` raccorde
  effectivement le système projeté à la dérivée de l'énergie totale déclarée :
  `E' = -ν∫|u_xt|² - γ∫|u_t|² - κ∫u_xu_t`. Il suppose `P' = -Vprime`,
  `Vprime` continu et la continuité locale de l'accélération modale; cette
  dernière reste explicite, mais l'identité de bilan n'est plus un simple
  raccord conditionnel à un résidu déjà annulé.
- Le théorème
  `edp079GalerkinEnergyIntegralPath_groenwall_of_trajectorySystem` prouve
  ensuite, pour `ρ₀, ε > 0`, `c ≥ 0`, `P(u) ≥ 0`, `ν, γ ≥ 0` et une accélération
  continue localement autour de chaque temps, la borne
  `E(t) ≤ E(0) exp((|κ| L / √(ρ₀ ε)) t)` sur tout intervalle fini `[0,T]`.
  L'estimation provient du contrôle clamped de `∫u_xu_t` par cette même
  énergie totale; elle conserve explicitement le terme en `κ`, ne suppose pas
  sa disparition et ne conclut pas à la monotonie lorsque `κ ≠ 0`.
  `edp079EnergyPath_groenwall_bound` demeure le lemme scalaire sous-jacent.
- `edp079GalerkinConcrete_localCauchyProblem_exists_with_continuous_acceleration`
  construit la solution locale de Picard–Lindelöf du champ résolu et prouve
  coordonnée par coordonnée que sa seconde composante — l'accélération obtenue
  après résolution du système de masse — est continue sur l'intervalle
  d'existence. Elle découle de la continuité conjointe du champ impliquée par
  les hypothèses `IsPicardLindelof` et de la continuité de la courbe. Ce
  résultat ne suppose donc pas séparément la continuité de `dAcceleration`
  pour cette solution locale.
- `galerkinFullPhaseResolvedGenerator` et
  `galerkin_projected_solution_is_full_phase_resolved_spectral_trajectory`
  identifient le système projeté complet (déplacement et vitesse) au
  générateur spectral utilisant le champ résolu par la matrice de masse;
  `galerkin_projected_resolved_full_phase_transport` applique ensuite
  explicitement le théorème universel aux observables quadratiques pondérées.
  Ce raccord ne requiert pas une matrice de masse identité, mais suppose une
  famille indépendante sur `[0,L]`, `L > 0`, `ρ₀ ≠ 0` et `Vprime` continu.
  Les valeurs propres restent des étiquettes constantes; aucune propriété de
  base propre de Fourier n'est affirmée.
- **Chantier 1 — régularité des accélérations.**
  `edp079GalerkinConcreteVectorField_continuous` établit la continuité du
  champ de phase résolu pour `L > 0`, une famille indépendante sur `[0,L]`
  et `Vprime` continu. Pour une trajectoire globale du système projeté et
  `ρ₀ ≠ 0`,
  `edp079GalerkinTrajectory_acceleration_continuous_of_system` en déduit la
  continuité des accélérations. Le théorème
  `edp079GalerkinEnergyIntegralPath_groenwall_of_independent_system` en
  déduit la borne de Grönwall ci-dessus sans hypothèse séparée de continuité
  de l'accélération. Il suppose toujours une trajectoire globale déjà donnée.
- **Chantier 2 — régularité et construction locale.**
  `edp079_contDiff_parametric_integral` démontre la régularité `C¹` d'une
  intégrale spatiale à paramètre fini-dimensionnel lorsque l'intégrande et
  sa dérivée par rapport au paramètre sont conjointement continus. La
  domination intégrable locale est déduite de la compacité; aucune dérivée
  spatiale de ces fonctions n'est exigée.
  `edp079Galerkin_potential_mode_contDiff` applique ce résultat à l'intégrale
  du terme de potentiel. `edp079GalerkinConcreteVectorField_contDiff` traite
  ensuite le résidu complet, y compris les termes cubiques d'induration, et
  montre que le champ résolu est `C¹` si `Vprime` est `C¹`, `L > 0` et la
  famille de modes est indépendante sur `[0,L]`. Ce résultat ne requiert ni
  signe des coefficients ni positivité du potentiel.
  `edp079GalerkinConcreteVectorField_lipschitzOn_closedBall` en déduit une
  constante de Lipschitz sur chaque boule fermée de l'espace de phase, à
  dimension fixée; aucune uniformité en nombre de modes n'est affirmée.
  Pour une solution sur un intervalle ouvert, le théorème
  `edp079GalerkinConcrete_bounded_trajectory_has_right_limit` montre que sa
  borne uniforme en norme implique l'existence d'une limite à l'extrémité
  droite finie; il suffit ici que `Vprime` soit continu.
  `edp079GalerkinConcrete_open_energy_groenwall` et
  `edp079GalerkinConcrete_open_phase_bound` déduisent désormais cette borne
  sur la partie future entière d'un intervalle ouvert fini, à partir de
  l'énergie et de la positivité du potentiel sur la réalisation considérée.
  `edp079GalerkinConcrete_extend_right_of_energy` combine cette borne avec
  Picard et construit effectivement une solution prolongée strictement
  après le bord; elle coïncide avec la solution initiale sur son intervalle
  et satisfait l'EDO au point de raccord.
  `edp079_ode_global_of_right_extension` recolle ensuite les solutions
  compatibles en utilisant leur unicité. Son application
  `edp079GalerkinConcrete_global_solution_of_energy` construit une solution
  pour tous les temps futurs et démontre sa borne de Grönwall, à dimension
  fixée, sous les hypothèses coercives précédentes et les hypothèses
  supplémentaires explicites `ContDiff ℝ 1 Vprime` et `∀ y, 0 ≤ P y`.
  L'existence est valable pour toute donnée initiale de phase.
  `edp079GalerkinConcrete_forward_solution_unique_within` donne l'unicité
  future parmi les solutions continues ayant les dérivées unilatérales
  appropriées, sans exiger qu'elles existent avant 0.
  Ces résultats ne démontrent ni l'existence de la limite quand le nombre
  de modes tend vers l'infini, ni l'existence globale de l'EDP.
  `edp079GalerkinConcrete_forward_spectral_and_energy_balance` raccorde
  chaque solution globale construite au transport spectral quadratique et,
  séparément, au bilan énergétique physique exact.
  La loi `universal_spectral_coordinate_transport_at` étend le transport à
  toute observable différentiable des coordonnées modales finies. Son flux
  directionnel redonne exactement le flux quadratique antérieur par
  `spectralCoordinateFlux_quadratic_eq_spectralFlux`.
  `edp079GalerkinEnergyCoordinateObservable_eq_phaseEnergy` identifie
  exactement l'observable modale générale à l'énergie physique complète, et
  `edp079GalerkinConcrete_forward_energy_coordinate_flux` identifie son flux
  au bilan physique, transport en `κ` compris. Cette extension ne prétend
  pas que l'énergie physique soit quadratique : le potentiel et l'induration
  restent inclus sans relèvement polynomial.
  `edp079GalerkinConcrete_global_spectral_energy_solution` réunit sur une
  même trajectoire construite l'existence globale future, la borne de
  Grönwall et l'identité de flux de cette énergie.
  `edp079GalerkinConcrete_picard_of_contDiffAt` fournit les paramètres de
  Picard–Lindelöf et `edp079GalerkinConcrete_local_solution_of_contDiffAt`
  construit une solution locale avec accélération continue, à partir de
  l'hypothèse explicite `ContDiffAt ℝ 1` sur le champ concret au point initial.
  Les variantes `edp079GalerkinConcrete_picard_of_contDiff_potential` et
  `edp079GalerkinConcrete_local_solution_of_contDiff_potential` éliminent
  cette hypothèse sur le champ au profit de `ContDiff ℝ 1 Vprime`.
  `edp079GalerkinConcrete_local_solution_unique_on_ball` donne l'unicité sur
  l'intervalle de Picard pour deux solutions de même donnée initiale qui
  restent dans la boule où les hypothèses de Picard sont valables; le temps
  initial doit être intérieur à cet intervalle.
  La simple continuité de `Vprime` n'implique pas en général la
  lipschitzianité locale; elle reste suffisante pour le chantier 1.
  `edp079GalerkinConcreteVectorField_mode_residual_zero` établit la réciproque
  nécessaire : le champ résolu annule les équations modales projetées.
  `edp079GalerkinConcrete_local_solution_regular_extension` construit une
  trajectoire auxiliaire régulière globale qui coïncide avec la solution
  locale à l'intérieur de son intervalle ; cette extension n'est pas supposée
  résoudre l'EDO à l'extérieur. Le théorème
  `edp079GalerkinConcrete_local_energy_balance` établit alors l'identité
  énergétique exacte à chaque temps intérieur, sans supposer de solution EDO
  globale. `edp079GalerkinConcrete_local_spectral_rate` raccorde aussi chaque
  mode de la solution locale au générateur spectral de phase résolu.
  `universal_spectral_observable_transport_at` énonce la loi de transport
  quadratique à un seul instant, et
  `edp079GalerkinConcrete_local_spectral_transport` l'applique à cette
  solution locale à chaque temps intérieur ; ce transport ne transforme pas
  l'énergie physique non quadratique en observable quadratique.
  `edp079GalerkinConcrete_local_energy_groenwall` en déduit la borne
  exponentielle sur `[0,T]` si ce segment est strictement inclus dans
  l'intervalle local, sous `ρ₀, ε > 0`, `c, ν, γ ≥ 0` et positivité du
  potentiel sur le segment espace-temps. Le taux reste
  `|κ| L / √(ρ₀ ε)` et l'énergie initiale est évaluée en `X 0`.
  `edp079GalerkinMassQuadraticForm_coercive` démontre qu'à dimension fixée
  il existe `m > 0`, dépendant de la famille, tel que
  `m ‖d‖² ≤ ∫|u_d|²`. Avec les traces clamped,
  `edp079Galerkin_energy_controls_phase_coefficients` en déduit, pour une
  énergie majorée par `E`, les deux bornes
  `m ‖v‖² ≤ 2E/ρ₀` et `m ‖d‖² ≤ L⁴(2E/ε)` ; aucune orthonormalité n'est
  requise. Les hypothèses comprennent `ρ₀, ε > 0`, `c ≥ 0`, la continuité et
  la positivité du potentiel sur la réalisation spatiale considérée dans
  `[0,L]`. Enfin, `edp079GalerkinPhase_coefficients_uniform_of_groenwall`
  combine ces estimations avec Grönwall sur `[0,T]` pour une trajectoire
  projetée globale déjà donnée ; `edp079GalerkinPhase_l2_uniform_of_groenwall`
  donne aussi les bornes correspondantes pour les sommes `ℓ²` des coefficients,
  avec un facteur explicite `n`. La constante `m` n'est pas démontrée uniforme
  en nombre de modes. Le résultat
  `edp079GalerkinConcrete_local_phase_bound` obtient également ces bornes de
  phase sur le segment fermé pour la solution locale elle-même.
- **Chantier 3 — énergie totale et générateur.**
  `edp079GalerkinPhaseEnergy` est l'énergie totale physique, évaluée sur
  l'état de phase, y compris le potentiel et l'induration non quadratiques.
  `edp079Galerkin_spectral_trajectory_and_total_energy_balance` prouve
  simultanément que la trajectoire projetée est une trajectoire du générateur
  spectral résolu et que cette observable satisfait le bilan exact avec `κ`.
  Pour `κ = 0`, `edp079GalerkinPhaseDissipationCertificate` construit un
  certificat abstrait de dissipation lorsque `ν, γ ≥ 0`, et
  `edp079GalerkinPhaseDissipationCertificate_spectral_trajectory` relie ses
  trajectoires admissibles au générateur. Les trajectoires admissibles sont
  des trajectoires projetées globales déjà existantes.
  `edp079GalerkinPhaseEnergy_antitone_of_zero_transport` en tire
  `E(t₂) ≤ E(t₁)` pour `t₁ ≤ t₂`. De plus,
  `edp079GalerkinPhaseEnergy_conserved` donne l'invariant explicite
  `E(t₂) = E(t₁)` lorsque `κ = ν = γ = 0`. Ces résultats supposent
  notamment `L > 0`, l'indépendance des modes, `ρ₀ ≠ 0`, `Vprime` continu et
  `P' = -Vprime`; ils ne demandent pas la positivité du potentiel.
  Le certificat traite l'énergie comme observable générale. Le nouveau flux
  directionnel spectral identifie cette observable au bilan physique, mais
  l'énergie n'est pas affirmée quadratique et le bilan physique n'est pas
  déduit du seul théorème de transport quadratique.

**Pistes historiques.** Lire ces pistes par régime : les [cartes P3](#carte-p3), [P4](#carte-p4)
et [P5](#carte-p5) tranchent le cas sous petitesse ; la [carte P6–P9](#conclusion-079) fait foi pour la suite.
- Le sous-verrou de régularité est levé pour les courbes locales produites
  sous les hypothèses explicites de Picard–Lindelöf : le théorème ci-dessus
  donne la continuité de l'accélération résolue sur leur intervalle.
  Ces hypothèses locales sont désormais établies si `Vprime` est `C¹`, pas
  sous sa seule continuité. Le prolongement global à dimension fixée est
  établi sous la positivité globale du potentiel, pas sous sa seule positivité
  sur une trajectoire que l'on chercherait encore à construire.
- Le terme `-κ∫u_xu_t` est maintenant contrôlé dans le régime coercif ci-dessus,
  mais cela donne une borne exponentielle, non une décroissance. Transférer
  la décroissance de l'énergie corrigée de P1 à la solution faible ou améliorer
  le taux hors du régime de P1 demande un autre argument.
- Affaiblir si possible la positivité globale de `P` utilisée pour construire
  la solution globale de Galerkin, et établir les bornes indépendantes de `n`
  nécessaires au passage à la limite. Le théorème global actuel est
  fini-dimensionnel et ne démontre pas à lui seul l'existence de l'EDP.
- Un éventuel relèvement quadratique de l'énergie complète reste ouvert.
  L'autre voie demandée, celle des observables modales différentiables
  générales, est formalisée à dimension finie et raccordée à l'énergie 079.
  Une extension de ce raccord au passage à la limite reste à établir.
- Estimation uniforme `H³` issue du système, et absorption des termes
  d'induration.
- Hors de la voie spectrale sous petitesse : convergence forte de `u_xx` ou autre
  mécanisme pour passer à la limite dans `u_x u_xx²`. Dans cette voie, P3–P4 l'établissent.
- Existence et unicité globales pour le générateur complet.

| Objet 079 | Objet spectral et résultat | Hypothèses et portée |
|---|---|---|
| Énergie cinétique Galerkin | `galerkinVelocitySystem`, `galerkin_kinetic_energy` | Famille finie de Galerkin avec matrice de masse identité. Les valeurs propres du système sont des étiquettes constantes : ce résultat ne démontre pas que la famille est une base propre de Fourier. |
| Équation Galerkin projetée | `galerkinPhaseGenerator`, `galerkin_projected_solution_is_spectral_trajectory` | Solution du système projeté, matrice de masse identité, densité non nulle et continuité de la dérivée du potentiel. L'état conserve déplacement et vitesse. |
| Phase Galerkin complète, masse générale | `galerkinFullPhaseResolvedGenerator`, `galerkin_projected_solution_is_full_phase_resolved_spectral_trajectory`, `galerkin_projected_resolved_full_phase_transport` | Famille indépendante sur `[0,L]`, `L > 0`, `ρ₀ ≠ 0`, `Vprime` continu et trajectoire globale du système projeté. Le générateur résout la matrice de masse et le transport universel s'applique aux observables quadratiques pondérées; les étiquettes spectrales ne certifient pas une base propre de Fourier et ne représentent pas l'énergie totale. |
| Énergie totale régularisée et pas AVF | `avf_total_energy_increment_eq_dissipative_flux` | Pour tout nombre fini de points, pas AVF effectif ; `h` et `ρ₀` non nuls ; linéarité et continuité des opérateurs requis, relations d'adjonction, factorisation de l'opérateur d'ordre quatre, et `V' = Vprime` continu. L'identité ne nécessite pas les signes dissipatifs. |
| Frottement et diffusion | `avf_dissipative_flux_components_nonpos`, `avf_total_energy_contraction` | Leur contribution est séparément non positive lorsque les coefficients sont non négatifs et que `D2` est dissipatif ; pour la contraction du pas, `τ`, `h`, `ρ₀` sont positifs et les hypothèses de l'identité complète s'appliquent. |
| Vitesse au milieu du pas | `avf_midpoint_observable_eq`, `avf_dissipation_controls_midpoint`, `avf_dissipative_flux_eq_zero_iff` | L'observable auxiliaire est une énergie cinétique au milieu du pas. Avec frottement strictement positif, flux nul équivaut à `vNew + vOld = 0`, pas à un équilibre. |
| Travail conservatif discret | `avfDiscreteConservativeForce`, `avf_discrete_force_work`, `avf_rotation_contraction_balance` | Le travail de la force moyenne redonne l'incrément du potentiel et de la régularisation. La rotation porte sur des paires auxiliaires déplacement–force indexées par les points, **pas** sur des modes de Fourier. |
| Modèle quadratique à deux coordonnées | `twoMode079_phaseField_agrees`, `twoMode079_energy_eq`, `twoModeRotationContractionLaw`, `twoMode079_example_is_avf` | Identification et décomposition pour le modèle concret considéré ; le pas d'exemple est un véritable pas AVF. |
| Modèle quartique à deux modes réels | `quartic_fourier_energy_is_079`, `quartic_fourier_field_is_079`, `quartic_fourier_avf_exchange_balance` | Grille à deux points, `h = 1/2`, `ρ₀ = 1`, potentiel `x⁴/4`, sans frottement, diffusion, régularisation ni dérivées spatiales ; pas AVF de durée 1. La somme des deux énergies modales est conservée pour tout pas satisfaisant cette loi. |
| Transferts entre ces deux modes | `quarticFourierTransfer`, `quartic_fourier_transfer_skew`, `quartic_fourier_avf_transfer_balance` | Matrice antisymétrique construite à partir de la force AVF moyenne et d'un partage égal de l'énergie d'interaction. Chaque incrément modal est la somme des transferts reçus. Le partage, et donc les transferts individuels, ne sont pas canoniques. |
| Structure abstraite finie | `zero_sum_iff_pairwise`, `spectralFlux_zero_iff_pairwise`, `balancedTransfer_minimizes_sq_norm`, `same_rows_iff_circulation_difference` dans [SpectralPairwiseTransfer.lean](SpectralPairwiseTransfer.lean) | Un profil modal réel admet une représentation antisymétrique par paires si et seulement si sa somme est nulle. Le représentant équilibré minimise la norme de Frobenius, et l'ambiguïté restante est une circulation à sommes de lignes nulles. La construction complète ne garantit ni localité ni interaction issue d'une EDP. |
| Rotation et degrés | `linearTransfer_*`, `quadraticTransfer_*` dans [SpectralPairwiseTransfer.lean](SpectralPairwiseTransfer.lean) | L'antisymétrie pondérée d'une interaction linéaire ou quadratique donne un transfert par paires directement, homogène respectivement de degré 2 ou 3 en les amplitudes, pour des coefficients fixés. |
| Bilan AVF complet et jauge | `avf_three_component_transfer_classification` | Pour un pas AVF et des répartitions données de l'énergie et de l'incrément dissipatif en trois composantes, tous les transferts antisymétriques du résidu sont classés par un cycle. Ces composantes ne sont pas supposées être des modes de Fourier. |

## Formule des échanges quartiques

Pour `a = (u₀ + u₁)/2`, `b = (u₀ - u₁)/2`,
`p = (v₀ + v₁)/2` et `r = (v₀ - v₁)/2`, les énergies choisies sont

```text
E₀ = p²/2 + a⁴/4 + 3a²b²/4
E₁ = r²/2 + b⁴/4 + 3a²b²/4.
```

Leur somme est exactement l'énergie physique discrète de ce modèle. En
notant `F` la force conservative AVF moyenne qui inclut le poids spatial,
et les indices `N`, `O` les extrémités du pas :

```text
Gself = (aN³ + aN² aO + aN aO² + aO³)/4
T₀₁ = -(aN - aO) (F₀ + F₁ - Gself)
       + 3 (aN² bN² - aO² bO²)/4
T₁₀ = -T₀₁,   T₀₀ = T₁₁ = 0.
```

Le premier indice désigne le mode receveur. Le bilan est
`Eᵢ(N) - Eᵢ(O) = ∑ⱼ Tᵢⱼ`. Le théorème
`quartic_fourier_example_transfer` vérifie, sur l'exemple AVF certifié,
`T₀₁ = -9/4` et `T₁₀ = 9/4`. Les amplitudes supplémentaires du
relèvement quadratique spectral sont des monômes des deux coordonnées,
et non des modes physiques supplémentaires.

## Structure minimale et jauge des échanges

Pour un ensemble fini de modes, écrivons `dᵢ` pour l'incrément conservatif
ou le taux d'énergie attribué à chaque mode. La condition nécessaire et
suffisante pour trouver `Tᵢⱼ = -Tⱼᵢ` avec `dᵢ = ∑ⱼ Tᵢⱼ` est
simplement `∑ᵢ dᵢ = 0`. Pour `N > 0`, une construction explicite est

```text
Tᵢⱼ = (dᵢ - dⱼ)/N.
```

Le cas vide est traité séparément par vacuité. Cette formule utilise
potentiellement toutes les paires : une contrainte de graphe, de triade ou
de localité réclame donc des hypothèses supplémentaires. En particulier,
une telle représentation algébrique ne démontre pas à elle seule une
interaction physique entre chaque paire de modes.

Deux représentations de même profil diffèrent par une matrice
antisymétrique de sommes de lignes nulles. Pour deux modes la représentation
est unique. Pour trois modes, tous les transferts compatibles avec un profil
neutre donné sont exactement

```text
T = Tbalanced + c C,       C = [[0, 1, -1], [-1, 0, 1], [1, -1, 0]],
```

avec un unique réel `c` pour chaque transfert (`threeMode_transfer_classification`).
La matrice `C` est un cycle de somme nulle à chaque mode. Le coefficient
`c` est une liberté de représentation des échanges, et non une circulation
physique observée par la seule connaissance du bilan modal.
Fixer la valeur d'une arête, par exemple `T₀₁`, suffit à lever cette
liberté (`threeMode_unique_of_edge`).
`quartic_fourier_transfer_eq_balanced` raccorde le cas AVF quartique à
l'unicité à deux modes, pour le partage d'énergie choisi.
Le critère général `same_rows_iff_circulation_difference` certifie que, pour
deux transferts antisymétriques, l'égalité de tous les bilans modaux équivaut
exactement au fait que leur différence soit une circulation antisymétrique
de divergence nulle.

Sous une contrainte de support, la neutralité globale ne suffit pas :
`sum_rows_eq_zero_on_no_crossing` dans
`SpectralPairwiseTransfer.lean` prouve que toute partie finie sans transfert
traversant sa frontière a un bilan total nul. Le corollaire
`component_profile_neutral_of_supported_transfer` impose donc la neutralité
de chaque composante isolée d'un profil réalisable. C'est une condition
nécessaire, pas une caractérisation suffisante pour un graphe d'interaction
arbitraire.

Pour un champ `ȧᵢ = ∑ⱼ Lᵢⱼ aⱼ` tel que
`wᵢLᵢⱼ + wⱼLⱼᵢ = 0`, le transfert physique associé à l'observable
`∑ᵢ wᵢaᵢ²` est `Tᵢⱼ = 2wᵢaᵢLᵢⱼaⱼ` : ses sommes de lignes sont les
contributions modales du champ et il est antisymétrique. Pour un taux
quadratique à coefficients `Cᵢⱼq` satisfaisant
`wᵢCᵢⱼq + wⱼCⱼᵢq = 0`, la construction analogue est cubique en
amplitude. Ces conditions sont suffisantes mais ne sont pas nécessaires :
la neutralité globale peut aussi venir d'une antisymétrie cyclique.

### Ce que sélectionne un opérateur

- Une matrice pondérée `L` antisymétrique fixe le représentant
  `linearTransfer w L a` ; le tenseur `C` pondéré antisymétrique fixe
  `quadraticTransfer w C a`. Le choix de la base modale et du poids fait
  partie des données.
- `linearTransfer_unique_of_missing_edge` et
  `quadraticTransfer_unique_of_missing_edge` formalisent un critère
  suffisant : si un couplage de l'opérateur est nul et si le transfert
  recherché respecte cette absence d'arête, son antisymétrie et ses bilans
  le rendent unique. L'absence d'arête pour les opérateurs 079 en base
  de Fourier n'est pas établie ici.
- Le champ quadratique `a ↦ ∑ⱼq Cᵢⱼq aⱼa_q` ne détermine pas toujours
  le tenseur qui le représente : les parties antisymétriques en `j, q`
  s'annulent dans ce champ. Sur trois modes,
  `alternatingThreeTensor` définit un champ nul mais son transfert par
  paires vaut `2a₀a₁a₂ C`. Ainsi, même le champ et sa neutralité ne
  suffisent pas à fixer la circulation si la représentation tensorielle
  n'est pas spécifiée. `quadratic_add_alternating_field` et
  `quadratic_add_alternating_transfer` établissent ce fait pour l'ajout
  d'un multiple arbitraire du tenseur à un opérateur quadratique donné,
  et `quadratic_add_alternating_skew` montre que l'antisymétrie initiale
  est préservée pour des poids unitaires.
- Dans le cas 079 à deux modes, la force AVF moyenne et le partage choisi
  de l'énergie d'interaction produisent `quarticFourierTransfer`. La
  généralisation des opérateurs 079 en base de Fourier et les conditions
  qui fixeraient une jauge pour trois modes ou plus restent à établir.
- Pour la loi AVF 079 complète, `avf_three_component_transfer_classification`
  conserve les opérateurs, le potentiel, les deux extrémités et le pas
  physique dans ses hypothèses. Dès que les trois composantes d'énergie
  somment à l'énergie totale et que leurs incréments dissipatifs signés
  somment au flux dissipatif exact, le résidu conservatif admet la famille
  complète `Tbalanced + c C`. Le nom Lean `loss` désigne ici un incrément
  signé : sa somme est `τ * spectralFlux`, et non son opposé positif.
  Ce théorème ne construit ni un partage Fourier ni une règle physique
  d'arêtes ; il établit que le seul bilan, même avec les opérateurs fixés,
  ne sélectionne pas `c`.
- Pour la triade à trois ondes déjà présente dans le corpus,
  `threeWaveChargeTransfer_balance` donne un transfert pour la charge
  pondérée `(1, 1, 2)`. Il choisit l'absence de transfert sur l'arête
  entre les deux modes entrants. `threeWaveChargeTransfer_unique` montre
  que ce choix et les taux de la triade déterminent alors le transfert ;
  l'absence d'arête est une hypothèse supplémentaire, pas une conséquence
  du seul bilan.

### Nombre de degrés de liberté sur le graphe complet

Dans [SpectralGaugeDimension.lean](SpectralGaugeDimension.lean),
`GaugeSpace N` est l'espace réel des matrices antisymétriques de sommes de
lignes nulles. Pour `N ≥ 1`, `gaugeCoordinates` est un isomorphisme linéaire
explicite vers les valeurs sur les arêtes entre les `N - 1` sommets autres
qu'une racine. La complétion prend, pour chaque sommet non racine, le
transfert vers la racine égal à l'opposé de sa somme de ligne intérieure ;
le bilan à la racine suit par antisymétrie.

`gaugeSpace_finrank` certifie pour tout `N`, y compris zéro, la dimension
`(N - 1)(N - 2)/2`, où les soustractions sont celles des entiers naturels.
Pour `N = 0, 1, 2, 3`, elle vaut respectivement `0, 0, 0, 1`.

### Comparaison avec les autres équations

Le tenseur `burgers3Tensor` de [SpectralDissipationInvariant.lean](SpectralDissipationInvariant.lean)
est antisymétrique entre les deux premiers indices à poids unité.
Dans [SpectralBurgersTransfer.lean](SpectralBurgersTransfer.lean),
`burgersTensor3_triad_rule` établit que chaque coefficient non nul vérifie
une relation de somme entre les nombres d'onde `1, 2, 3`, répétitions
comprises. `burgersTensor3_transfer_row` relie les sommes des transferts
aux composantes effectives de la convection de Burgers.

Les trois arêtes sont actives pour des amplitudes non nulles : les transferts
orientés `T₀₁`, `T₀₂`, `T₁₂` valent respectivement
`2a₀²a₁`, `2a₀a₁a₂`, `4a₀a₁a₂`. Ajouter au tenseur un multiple du
tenseur totalement alterné préserve à la fois le champ quadratique,
l'antisymétrie et cette règle de triade, mais modifie le transfert par
`2c a₀a₁a₂ C` (`burgersTensor3_gauge`, `burgersTensor3_gauge_skew` et
`burgersTensor3_gauge_triad_rule`). La règle de triade seule ne fixe donc
pas la jauge. La formule de projection fixe un transfert une fois le
tenseur choisi ; elle ne rend pas ce tenseur unique à partir du champ.
Aucune attribution de cette formule à une convention physique particulière
n'est établie ici.

`burgersTensor3_classification_iff` classe maintenant **tous** les tenseurs
réels à trois indices antisymétriques dans les deux premiers indices qui
engendrent le même champ quadratique que `burgersTensor3` pour tout état :
ils sont exactement `burgersTensor3 + c ε`, avec un unique `c ∈ ℝ` et
`ε` totalement alterné. La règle de triade ne réduit pas cette famille.
Le coefficient supplémentaire `C₀₁₂ = 0`, vérifié par le tenseur existant,
sélectionne ce dernier (`burgersTensor3_selected_by_coefficient`) ; c'est
une convention de représentation supplémentaire, non une conséquence du
champ ou de la règle de triade.

Pour un état fixé, tout transfert antisymétrique de même bilan diffère du
transfert initial par `d C` avec `d` arbitraire. Dans la famille tensorielle
ci-dessus, `d = 2c a₀a₁a₂` : elle réalise toutes les valeurs de `d` si
`a₀a₁a₂ ≠ 0`, mais une seule si le produit est nul. La classification des
tenseurs et celle des transferts abstraits à un état donné ne sont donc pas
interchangeables.

La tour de triades `ns2dFourierGenerator` dans
[SpectralEvolutionSystem.lean](SpectralEvolutionSystem.lean) contient des
coordonnées réelles **et imaginaires**. Dans chaque triade, les trois
coordonnées réelles `0`, `1`, `2` apparaissent deux à deux dans les termes
quadratiques du générateur : le graphe de cooccurrence ainsi défini contient
donc un triangle. La seule règle de triade, ou l'absence de certaines arêtes
ailleurs, ne suffit pas à supprimer tous les cycles. Ce graphe de cooccurrence
ne démontre pas à lui seul l'existence d'un transfert physique sur chaque
arête.

#### Complexe de cooccurrence d'une triade 2D

Dans [SpectralTriadHomology.lean](SpectralTriadHomology.lean), on numérote les
six coordonnées `(Re k, Im k, Re p, Im p, Re q, Im q)` de `0` à `5`.
`triadNonlinearRate_eq_generator` raccorde directement le champ quadratique
à celui du générateur réduit pour `ν = 0`. Les quatre supports des monômes,
considérés comme faces orientables, sont `024`, `035`, `125` et `134`.
Leur graphe d'arêtes est `K₂,₂,₂` : six sommets et douze arêtes.

Pour ce **complexe choisi**, les applications de bord donnent :

| Espace | Dimension réelle | Résultat Lean |
|---|---:|---|
| Cycles du graphe, `ker ∂₁` | 7 | `cycleSpace_finrank` |
| Bords des quatre faces, `im ∂₂` | 4 | `triangleBoundary_finrank` |
| Homologie `ker ∂₁ / im ∂₂` | 3 | `triadHomology_finrank` |

Les quatre bords sont indépendants. Par exemple, le cycle `025` du graphe
n'est pas une combinaison de ces quatre bords
(`residualCycle_not_triangleBoundary`). Le quotient signifie que deux cycles
sont identifiés lorsqu'ils diffèrent par un bord de face : cette relation
homologique est un choix mathématique, pas une preuve que les quatre
circulations seraient physiquement négligeables. De même, les trois classes
restantes ne sont pas encore des transferts physiques de Navier–Stokes.

#### Deux invariants et liberté homologique

Pour une triade du générateur réduit avec `ν = 0`, le profil modal
d'enstrophie est `dZᵢ = 2ωᵢ ω̇ᵢ` ; le profil d'énergie cinétique est
`dEᵢ = dZᵢ / |kᵢ|²`. Les deux coordonnées réelle et imaginaire de chaque
nombre d'onde ont le même poids. Ces profils sont reliés au générateur réel
par `triadEnstrophyProfile` et `triadKineticProfile`.

`exists_transfer_iff_zero_sum` montre qu'un profil admet un transfert sur
`K₂,₂,₂` si et seulement si sa somme est nulle. L'enstrophie est neutre
pour tout état. Sous l'hypothèse explicite que le profil cinétique est
également neutre, `triad_two_invariant_homology_classes` montre que **toute
paire de classes** dans `H₁ × H₁` est réalisable comme modification de
transferts respectant les deux profils, séparément. Chaque `H₁` est de
dimension 3. En particulier, la conservation simultanée ne sélectionne
aucune de ces classes. C'est vrai même si l'on ajoute le même cycle aux
deux transferts : il ne modifie aucun bilan modal, donc aucun total pondéré
(`circulation_preserves_weighted_profile`).

Ce résultat ne suppose **aucune règle physique reliant les deux transferts
arête par arête** ; une telle règle supplémentaire pourrait imposer des
contraintes. Les classes décrivent des différences de représentants modulo
les bords, et non des grandeurs physiques observées. Un état non trivial
pour lequel les deux profils sont neutres est certifié par
`simultaneous_neutral_example`.
Pour plusieurs triades, l'hypothèse ci-dessus porte sur chaque triade
séparément : la neutralité globale seule n'implique pas que chaque profil
cinétique soit neutre, ni qu'un transfert exclue les arêtes intertriades.

#### Quotient observable et dynamique de jauge

[SpectralGaugeQuotient.lean](SpectralGaugeQuotient.lean) construit ce cadre
pour un complexe linéaire `C₂ → C₁ → C₀`, sur un anneau commutatif, avec
`∂₁ ∘ ∂₂ = 0`. Deux transferts sont équivalents de jauge si leur
différence appartient à `ker ∂₁`, autrement dit s'ils ont le même profil
modal. Le premier théorème d'isomorphisme identifie canoniquement
`C₁ / ker ∂₁` à `im ∂₁`. Toute fonction du profil, linéaire ou non, est
donc invariante par cette jauge.

L'équivalence homologique sur `C₁` demande que la différence soit dans
`im ∂₂`. Elle est plus fine que l'équivalence de jauge ; l'homologie
`H₁ = ker ∂₁ / im ∂₂` classe les **cycles** modulo les bords, et non tous
les transferts modulo tous les cycles. L'instanciation sur le complexe des
triades retrouve sa dimension 3.

Pour une dynamique **linéaire** `X : C₁ → C₁`, les théorèmes
`exists_quotient_dynamics_iff` et `exists_unique_quotient_dynamics_iff`
établissent qu'une dynamique quotientée existe exactement lorsque
`X(ker ∂₁) ⊆ ker ∂₁` ; lorsqu'elle existe elle est unique. L'identité
fournit un exemple fermé et une projection sur une seule arête un exemple
non fermé. Ces deux applications sont des exemples algébriques, pas des
dynamiques démontrées du générateur physique 2D.

#### Dynamique non linéaire et fermeture physique

Pour une application non linéaire `Φ : C₁ → C₁`, la condition pertinente
est la préservation de **toutes** les classes de jauge :
`T - U ∈ ker ∂₁` implique `Φ(T) - Φ(U) ∈ ker ∂₁`. Elle est équivalente à
l'existence d'une application quotientée, nécessairement unique. La seule
invariance du noyau ne suffit pas : pour `∂₁(x,y) = x` et
`Φ(x,y) = (xy,0)`, le noyau est invariant, mais `(1,0)` et `(1,1)` ont
des images de divergences distinctes.

Le module [SpectralGaugeDynamics.lean](SpectralGaugeDynamics.lean) formalise
ce critère et un obstacle concret à la fermeture pour le tenseur de Burgers
à trois modes. Les états `(1,0,0)` et `(0,0,1)` ont le
même transfert sélectionné, nul, et la même énergie quadratique totale ;
les dérivées directionnelles de leur premier bilan modal suivant le champ
de convection valent respectivement `-2` et `0`. Ainsi, ce transfert ou
son seul profil ne détermine pas la dérivée de ce profil : des informations
sur l'état sont nécessaires. Ce contre-exemple et la formule de dérivée
directionnelle sont certifiés dans `SpectralGaugeDynamics.lean`; aucune
solution globale d'EDO n'est supposée.

La fermeture enrichie formalisée dans
[SpectralBurgersClosure.lean](SpectralBurgersClosure.lean) s'obtient sans
division, y compris aux amplitudes nulles. Pour le champ de Burgers
`(ẋ,ẏ,ż) = (y(x+z), -x²+2xz, -3xy)`, poser
`u = x²`, `v = y`, `w = z²` et `p = xz`. La règle du produit donne

```text
u̇ = 2v(u+p)        v̇ = -u+2p
ẇ = -6vp           ṗ = v(p+w-3u)
```

Le transfert choisi se reconstruit par `T₀₁ = 2uv`,
`T₀₂ = 2vp`, `T₁₂ = 4vp` et antisymétrie. L'énergie est
`u+v²+w`, et la contrainte de réalisation `p²-uw=0` vérifie
`d(p²-uw)/dt = 2v(p²-uw)`. La dérivée de l'énergie est nulle.
Ces identités, la tangence du champ à la surface `p² = uw`, l'intertwining
exact du champ et la reconstruction des transferts sont certifiés par Lean.
La fermeture est une image du champ de Burgers, pas une preuve qu'une
dynamique physiquement sélectionnée sur tous les transferts ou sur toutes
leurs classes de jauge existe.

Le verrou analytique a été avancé sans confondre conservation et existence :
`amplitudeEnergy_conserved_along_trajectory` prouve que l'énergie est
constante le long de toute trajectoire différentiable qui satisfait l'EDO.
`amplitudeTrajectory_coordinate_sq_le_initial_energy` en déduit une borne
uniforme, coordonnée par coordonnée : `(u t i)^2 ≤ amplitudeEnergy (u 0)`.
Cela confine toute trajectoire existante à une boîte bornée, mais ne construit
pas à lui seul un prolongement global.
`continuousClosure_implies_transfer_congruence` et
`continuousClosure_implies_bilan_congruence` montrent que tout flot global
semi-conjugué par `κ` conserve l'égalité des transferts sélectionnés et des
bilans à chaque instant. Ces deux résultats sont conditionnels à l'existence
et à l'entrelacement du flot ; ils ne construisent pas encore la solution
globale à partir de chaque donnée initiale. L'existence locale par
Picard–Lindelöf est certifiée par `burgers_local_solution_exists`; le chaînon
de continuation uniforme et le collage des solutions locales restent ouverts.

Le module formalise également `amplitudeCayleyStep`, un pas rationnel
explicite, défini pour tout pas réel, dont l'énergie est exactement conservée.
Ses itérations sont définies pour tout nombre fini de pas; les fibres de `κ`,
les transferts sélectionnés et les bilans restent identiques entre deux états
initialement équivalents. Ce pas est une alternative conservative construite
ici, **pas** le schéma AVF implicite et pas le flot continu exact.

La moyenne AVF du champ quadratique est maintenant donnée en forme close par
`quadraticProductAverage` et `amplitudeAVF`; elle commute avec `outerSign`, et
la relation implicite `IsBurgersAVFStep` est préservée par cette symétrie.
Cependant, l'AVF **ne conserve pas** ici l'énergie quadratique. Le théorème
`amplitudeAVF_not_energy_preserving` certifie le contre-exemple exact
`τ = 21/2`, `a = (2, 2/3, 4/7)`, `b = (0, -4/3, 4/7)` : ces états satisfont
la relation AVF mais `E(b) - E(a) = -8/3`. En général, l'orthogonalité
`a · F(a) = 0` ne passe pas à l'AVF non linéaire par simple intégration,
car l'incrément énergétique couple la moyenne du champ à la moyenne du
gradient. La voie discrète conservative disponible reste donc le pas rationnel
ci-dessus, auquel s'ajoute maintenant le point milieu implicite ; l'autre voie
est la preuve d'existence globale du flot continu.

Un schéma discret conservatif distinct est maintenant formalisé :
`IsBurgersMidpointStep` exprime l'égalité vectorielle sur `Fin 3`, en prenant
la restriction des trois premiers modes de `burgers3Convection` (prolongement
nul des amplitudes aux indices naturels supérieurs ou égaux à 3).
`burgersMidpoint_conserves_energy` prouve la conservation exacte pour tout
`τ ∈ ℝ` en appliquant la neutralité énergétique de la convection au profil
milieu. `burgersMidpoint_outerSign_equivariant` établit l'équivariance de la
relation ; avec `project_outerSign`, cela garantit la compatibilité avec
`κ = project`. Cela ne prouve pas l'existence d'un point `b` satisfaisant le
pas pour chaque couple `(τ,a)` et ne remplace donc pas la construction du
flot continu global.

On peut cependant suivre **une famille physique précise de représentants**
le long d'un même état de Burgers. Le résultat déjà certifié
`burgersTensor3_gauge` montre que le tenseur modifié par `c` fois le tenseur
alterné donne le même champ et que son transfert vaut
`T_c = T_0 + 2cxyz C`, où `C` est le cycle à trois modes. En variables
enrichies, pour `c` constant :

```text
(T_c)₀₁ = 2v(u+cp)   (T_c)₀₂ = 2vp(1-c)   (T_c)₁₂ = 2vp(2+c)
```

Pour deux paramètres fixes `c,d`, la différence est donc à tout instant
`T_c-T_d = 2(c-d)vp C`, de divergence nulle. Sa dérivée reste un cycle :
`2(c-d)[(-u+2p)p + v²(p+w-3u)] C`. Le coefficient varie généralement ;
la circulation n'est pas nécessairement constante. Les formules explicites
et leurs bilans ont été contrôlés par substitution et sur 3 125 cas
entiers ; leur version dynamique reste à formaliser dans Lean.

Cette invariance concerne deux choix de tenseur évalués sur **le même état
physique évoluant**. Elle ne définit pas une application autonome sur
l'ensemble des transferts et ne prouve pas sa fermeture pour deux états
physiques distincts de même divergence. Quand `vp=0`, cette famille
particulière de modifications est momentanément nulle ; cela n'élimine pas
pour autant les autres cycles algébriques compatibles avec le bilan.

#### Jauge et indiscernabilité future

Pour une application autonome quelconque `Φ : C₁ → C₁`, on peut définir
une relation d'indiscernabilité future du profil par

```text
T ~futur U  si et seulement si
  pour tout n ∈ ℕ, ∂₁(Φⁿ(T)) = ∂₁(Φⁿ(U)).
```

Cette relation est une équivalence, elle implique la jauge instantanée
en prenant `n = 0`, et elle est toujours préservée par `Φ` : il suffit de
décaler l'indice de temps. La dynamique et le profil descendent donc sur
ce quotient même quand la jauge instantanée n'est pas préservée.

Les deux relations coïncident **exactement si** `Φ` préserve toutes les
classes de jauge. Dans un sens, l'égalité initiale des profils se propage
par récurrence ; dans l'autre, la coïncidence des relations impose
l'égalité des profils après un pas. Ainsi, l'indiscernabilité future est
un raffinement possible lorsque le profil instantané n'est pas fermé, et
ne réclame pas a priori de dynamique autonome sur ce seul profil.

Par exemple, pour `∂₁(x,y)=x` et `Φ(x,y)=(xy,0)`, les profils futurs
sont `x`, puis `xy`, puis `0` à chaque pas suivant. Deux états sont donc
indiscernables exactement lorsque leurs valeurs de `x` **et** de `xy`
coïncident. Le raffinement est strict : `(1,0)` et `(1,1)` ont le même
profil présent, mais des profils futurs différents. Le contre-exemple est
certifié dans `SpectralGaugeDynamics.lean`.

Le pont générique est désormais formalisé dans
[SpectralGaugeDynamics.lean](SpectralGaugeDynamics.lean) : si un pas source
se semi-conjugue à un pas réduit par `κ`, et si le bilan factorise par `κ`,
alors l'égalité des valeurs de `κ` implique l'égalité de tous les bilans
futurs. Le quotient par le noyau de `κ` admet donc une application canonique
surjective vers le quotient de Nerode défini par ces observations. La
construction ressemble à
`NerodeIndiscernible` dans
[SpectralEvolutionSystem.lean](SpectralEvolutionSystem.lean), mais ce
dernier compare les trajectoires futures complètes d'énergie, dissipation
et spectre d'une signature admissible. L'identification avec ce quotient
exige un raccord explicite de ces observables et d'un pas de dynamique.
Pour Burgers, le champ quotienté et ses Lie-dérivées sont fermés sur `κ`;
une application de temps d'écoulement globale n'est pas encore construite,
donc l'instanciation au quotient de Nerode de trajectoires reste
conditionnelle à cette étape analytique.

Les résultats `spectralQWeighted_gauge_invariant` et
`spectralFlux_gauge_invariant` s'appliquent lorsqu'un transfert représente
respectivement le profil d'énergie ou le profil de flux considéré. Cette
hypothèse est essentielle : `Qψ` est défini sur l'état physique, et une
énergie modale absolue n'est pas en général la divergence d'un transfert.
Sur le graphe fermé de la triade, le profil d'énergie constant égal à 1
n'est ainsi pas une divergence (`triad_unit_profile_not_boundary`). Pour
un état physique fixé, remplacer seulement un représentant de transfert ne
change pas cet état ; cela ne prouve pas l'invariance de `Qψ` lorsque l'état
lui-même est modifié.

En revanche, la neutralité cinétique ne vaut pas pour tous les états du
générateur réduit : sur l'état réel `(-1, -1, -1)`, son flux vaut `51/20`.
`counterexample_no_kinetic_graph_transfer` établit donc l'impossibilité
d'un transfert cinétique antisymétrique sur ce graphe pour cet état. La
conclusion conditionnelle ci-dessus ne transforme pas le modèle réduit en
générateur d'Euler 2D complet.

Le générateur réduit satisfait un bilan exact d'enstrophie
(`ns2dFourierGenerator_enstrophy_flux`), mais ne conserve pas toujours
l'énergie cinétique même pour `ν = 0`
(`ns2dFourierKineticEnergy_euler_flux_counterexample`). Ce n'est donc pas une
certification du modèle complet d'Euler ou de Navier–Stokes 2D.
La définition `ns2dFullGalerkinGenerator` n'a pas été trouvée dans le corpus
du dépôt. L'extraction d'un transfert compatible avec les modes complexes
et la comparaison avec un véritable générateur complet restent ouvertes.

## Structures voisines dans le corpus

| Structure préexistante | Correspondance et limite |
|---|---|
| `skew_symmetric_bilinear_nonlinearity_vanishes` dans [SpectralDissipationInvariant.lean](SpectralDissipationInvariant.lean) | Neutralité énergétique globale d'une non-linéarité bilinéaire sous une antisymétrie pondérée du tenseur. Elle ne démontre pas les transferts AVF quartiques ci-dessus. |
| `burgers3Tensor_skew`, `burgers3Convection_energy_neutral` dans [SpectralDissipationInvariant.lean](SpectralDissipationInvariant.lean) | Exemple fini de convection à trois modes avec neutralité énergétique. |
| `SpectralPhysicalBridge`, `parseval_identity`, `fourierPi_parseval_identity` dans [SpectralEvolutionSystem.lean](SpectralEvolutionSystem.lean) | Synthèse orthonormale et identité de Parseval, finies ou en espace de Fourier sous leurs hypothèses de sommabilité. Elles ne suffisent pas à établir la dynamique modale 079. |
| `triadModeRate`, `triadWeightedRate`, `threeWave_manley_rowe_invariants` dans [SpectralEvolutionSystem.lean](SpectralEvolutionSystem.lean) | Autres notions de taux d'interaction et d'invariants ; leurs hypothèses et leur modèle doivent être raccordés avant toute identification avec les transferts 079. |

## Feuille de route et verrous ouverts

- **Terminé et certifié :** [SpectralGaugeDynamics.lean](SpectralGaugeDynamics.lean)
  formalise le critère non linéaire de descente, l'équivalence entre
  préservation de la jauge et coïncidence avec l'indiscernabilité future,
  l'exemple où le noyau est préservé mais pas toutes les classes, et le
  contre-exemple de fermeture de Burgers. Les nouveaux raccords de triade
  dans [SpectralPairwiseTransfer.lean](SpectralPairwiseTransfer.lean)
  expriment désormais les modes avec leur type `Fin 3` explicite.
  **Vérification :** `lake build MCDS.SpectralGaugeDynamics` réussit
  (18 191 tâches) ; aucune preuve incomplète n'a été trouvée dans ces deux
  fichiers.
- **Jalon 1 terminé — fermeture enrichie de Burgers :** le candidat est
  `κ(a) = (a₀², a₁, a₂², a₀a₂)`. Le module
  [SpectralBurgersClosure.lean](SpectralBurgersClosure.lean) formalise
  le champ réduit
  `(2v(u+p), -u+2p, -6vp, v(p+w-3u))`, son identité exacte avec le
  pushforward du champ de convection, la contrainte de réalisation
  `p² = uw` et la tangence du champ à cette surface, la neutralité de
  `u+v²+w` et la reconstruction des arêtes du transfert choisi. Le champ
  induit sur le quotient existe et est unique. Le module prouve aussi que
  tout encodage décodant les quatre coordonnées induit un quotient au moins
  aussi fin. **Certifié par `lake build
  MCDS.SpectralBurgersClosure`.** L'identité de poussée prouve la fermeture
  au niveau du champ ; elle ne prétend pas construire à elle seule des
  trajectoires globales d'EDO.
- **Verrou de minimalité :** le transfert seul ne ferme pas la dynamique
  (contre-exemple formalisé dans `SpectralGaugeDynamics.lean`). La
  minimalité certifiée de `κ` est relative aux encodages devant restituer
  les quatre coordonnées ; l'existence éventuelle d'un facteur autonome
  encore plus petit pour le seul transfert reste à caractériser. Les [fibres de `κ`
  à la symétrie de signe près](./SpectralBurgersClosure.lean#L464) sont déjà caractérisées
  dans le module de travail ; cela ne démontre ni la minimalité absolue ni l'évolution de `T_c-T_d`.
- **Jalon 2 — pont Nerode :** le théorème abstrait de fermeture autonome,
  le facteur de bilan et l'implication vers `FutureObsEquiv` sont certifiés ;
  le quotient par le noyau d'une fermeture admet une surjection canonique
  vers le quotient futur de Nerode pour le bilan choisi. Les Lie-dérivées
  de tous ordres des transferts sélectionnés et des bilans quotientés sont
  égales sur chaque fibre de `κ`.
- **Jalon 3 — verrou analytique, partiellement avancé :** la conservation
  existence locale, la conservation exacte de l'énergie et la borne uniforme
  de chaque coordonnée le long de toute solution, la propagation conditionnelle
  par un flot entrelacé, le pas rationnel explicite et le point milieu
  implicite conservatifs sont formalisés dans `SpectralBurgersClosure.lean`.
  Le point milieu préserve aussi `outerSign`, donc le quotient `κ`; ni lui ni
  le pas rationnel ne constituent le flot continu exact. La moyenne AVF
  algébrique est formalisée, mais un contre-exemple certifié montre que son pas
  implicite ne conserve pas l'énergie cinétique pour ce champ quadratique.
  Il reste à construire sans axiome une trajectoire globale pour chaque donnée
  initiale et à raccorder le résultat au flot réduit. Le pont au quotient des
  trajectoires continues n'est donc pas encore certifié.
- **Jalon 3 — premier contrôle uniforme en dimension pour l'EDP 079 :**
  [EDP079GalerkinUniformity.lean](EDP079GalerkinUniformity.lean) déduit d'une
  borne d'énergie et de la coercivité des estimations `L²` de la vitesse et de
  la dérivée spatiale seconde, avec constantes indépendantes du nombre `n` de
  modes. Sous l'hypothèse supplémentaire d'une matrice de masse identité, la
  vitesse modale est aussi bornée en norme `ℓ²`, uniformément en `n`.
  `edp079Galerkin_trajectory_uniform_L2_bounds` formule ces contrôles
  uniformément en temps sous l'hypothèse que l'énergie de la trajectoire reste
  sous `E`. La borne modale implique alors
  `edp079Galerkin_trajectory_mode_temporally_equicontinuous`; pour une suite de
  espaces de Galerkin, `edp079Galerkin_family_mode_temporally_equicontinuous`
  donne le même module temporel Lipschitz aux traces d'un mode fixe, en
  prolongeant les modes absents par zéro. C'est un raccord effectif entre les
  estimations énergétiques et une hypothèse d'équicontinuité temporelle des
  coefficients, mais pas l'équicontinuité en espace-temps des champs ou de
  leurs dérivées.
- **Trace clamped et contrôle de `u_x` en `L³` :** les traces nécessaires sont
  effectivement héritées par les approximations :
  `EDP079RegularClampedTest` impose `phix(0) = phix(L) = 0`, et
  `edp079GalerkinApproximationX_zero_left/right` ainsi que
  `edp079GalerkinFieldX_zero_left/right` prouvent les annulations pour toute
  combinaison finie et toute trajectoire Galerkin. La preuve
  `edp079_intervalIntegral_abs_le_sqrt_integral_sq` donne Cauchy–Schwarz sur
  tout intervalle; `edp079_clamped_poincare_pointwise_L2` en déduit, depuis
  `u_x(0)=0` et `∫₀ᴸ |u_xx|² ≤ E`, la borne
  `|u_x(x)| ≤ sqrt(L E)`, sans hypothèse `L∞` sur `u_xx`.
  `edp079_clamped_poincare_L3_from_L2` conclut
  `∫₀ᴸ |u_x|³ ≤ L (sqrt(L E))³`. Le raccord énergétique est maintenant
  explicite : `edp079GalerkinApproximationX_L3_from_energy` et
  `edp079GalerkinApproximationX_uniform_L3_from_energy` combinent la
  coercivité `edp079Galerkin_coercive_L2_bounds` à cette inégalité et donnent
  la constante uniforme `L (sqrt(L * (2 E / ε)))³` sous une borne d'énergie
  `E`, `ε > 0` et les hypothèses de positivité/coercivité déclarées. C'est un
  contrôle conditionnel à la borne d'énergie; sa validité uniforme le long
  d'une trajectoire dépend encore de prouver cette borne en temps.
- **Compacité forte de `u_x` :** la borne uniforme de `u_xx` en `L²` et la
  trace `u_x(0)=0` donnent le module commun
  `|u_x(x)-u_x(y)| ≤ sqrt(E) * sqrt(|x-y|)`. Le théorème
  `edp079GalerkinApproximationX_uniform_subsequence_from_curvature_L2`
  applique Arzelà–Ascoli aux approximations de Galerkin et extrait une
  sous-suite convergeant uniformément en espace, donc fortement dans `L∞`
  spatial, à temps fixé. Le raccord
  `edp079GalerkinTrajectory_uX_uniform_subsequence_from_energy_at_time`
  obtient ce résultat sous une borne d'énergie uniforme sur la famille à ce
  temps. Il ne donne pas une sous-suite unique convergeant uniformément sur
  tout l'intervalle de temps.
- **Bornes uniformes des flux cubiques :**
  `edp079_clamped_cubic_fluxes_L1_bound` montre, depuis seulement
  `u_x(0)=0` et `∫₀ᴸ |u_xx|² ≤ E`, que
  ```text
  ∫₀ᴸ |c u_x u_xx²| ≤ |c| sqrt(L E) E
  ∫₀ᴸ |c u_x² u_xx| ≤ |c| (sqrt(L E))³.
  ```
  Le premier flux utilise `u_x ∈ L∞`, le second utilise aussi
  `u_xx ∈ L¹`, obtenu par Cauchy–Schwarz. Les théorèmes
  `edp079GalerkinTrajectory_uniform_cubic_flux_L1_bounds` et
  `edp079GalerkinFamily_uniform_cubic_flux_L1_bounds` raccordent ces
  estimations à la coercivité de l'énergie et donnent des bornes uniformes
  en temps et en dimension, **si** une borne commune de l'énergie est
  supposée le long des trajectoires.
- **Module de Hölder issu de `H³` :**
  `edp079_interval_difference_le_sqrt_integral_sq` formalise
  `|f(b)-f(a)| ≤ sqrt((b-a) ∫ₐᵇ |f'|²)`, donc le module de Hölder d'exposant
  `1/2` pour une fonction dont la dérivée est uniformément bornée en `L²`.
  Appliqué à `f=u_xx`, il donne l'équicontinuité spatiale de `u_xx` dès que
  `u_xxx` est contrôlé en `L²`. Cela ne prouve pas encore une estimation
  `H³` issue du système de Galerkin, ni ne construit l'espace Sobolev et
  l'inclusion compacte concrets.
- **Compacité de `u_xx` et identification des flux :**
  une convergence forte de `u_xx` dans `L²`, combinée à la convergence forte
  de `u_x` dans `L∞`, suffit pour faire converger les deux flux dans `L¹` :
  `u_xx²` converge alors dans `L¹`, tandis que les coefficients `u_x` et
  `u_x²` convergent dans `L∞`. La seule convergence faible de `u_xx` ne
  suffit pas pour le flux `u_x u_xx²`, qui n'est pas monotone en `u_xx`.
  Pour `c u_x² u_xx`, la monotonie en `u_xx` (si `c ≥ 0` et `u_x` est fixé)
  permet en principe une identification de type Minty avec seulement une
  convergence faible de `u_xx`; le lemme scalaire
  `edp079_induration_second_flux_minty_identification` formalise cette
  identification ponctuelle, mais pas encore l'argument fonctionnel
  intégré pour une suite de fonctions. Si `u_xx` converge fortement en
  `L²`, Minty est inutile pour les deux flux.
- **Verrous des flux cubiques :** `edp079_h3_second_derivative_strong_L2_L3_subsequence`
  formalise la compacité de la dérivée seconde dans `L² × L³` sous l'hypothèse
  explicite d'une inclusion compacte représentant `H³ → (L² × L³)`. Cela ne
  construit pas les espaces Sobolev ni ne démontre encore la borne `H³` des
  approximations. Pour la route Minty, `edp079_induration_second_flux_monotone`
  et `edp079_induration_second_flux_minty_identification` établissent le
  résultat scalaire pour `u_x` fixé et le flux `c u_x² u_xx`;
  `edp079_induration_first_flux_not_globally_monotone` montre que le flux
  `u_x u_xx²` n'est pas monotone globalement en `u_xx`, même à `u_x = c = 1`.
  Minty seul ne ferme donc pas le passage des deux flux couplés.
  **Obstacle au test d'ordre supérieur :** `EDP079GalerkinTrajectorySystem`
  annule le résidu faible uniquement contre les modes de
  `EDP079GalerkinFamily`; chaque mode n'encode que `phi`, `phix` et `phixx`.
  La structure ne contient ni `mu_k`, ni relation `phi'''' = mu_k phi`, ni
  dérivées spatiales d'ordre trois ou quatre. L'interface conditionnelle
  `EDP079BiharmonicEigenGalerkinFamily` dans `EDP079GalerkinLimit.lean`
  décrit maintenant les données requises : dérivées `phi'''` et `phi''''`,
  relation `phi'''' = mu phi`, `mu ≥ 0` et orthonormalité de masse. Le lemme
  `edp079GalerkinApproximationXXXX_eq_weighted_modes` identifie alors
  algébriquement `u_xxxx` à la combinaison de modes de coefficients `mu_k d_k`;
  le système projeté donne aussi l'annulation correspondante des résidus
  pondérés. Cette interface ne construit pas de famille propre complète et
  ne fournit aucune trajectoire satisfaisant ces hypothèses.
  Elle ne justifie donc toujours pas l'estimation `H³` depuis le système.
  Même avec une famille propre adaptée, l'absorption des termes d'induration
  réclamerait des estimations supplémentaires : le terme `u_x u_xx²` n'a pas
  le signe monotone utile, et l'énergie contrôle `u_xx` seulement en `L²`
  et `u_x u_xx` en `L²`. Aucun contrôle `H³` n'est revendiqué.
- **Chaîne de compacité désormais assemblée à temps fixé :**
  `edp079GalerkinTrajectory_uX_strong_L3_subsequence_from_energy_at_time`
  compose la coercivité de l'énergie (`u_xx` uniformément borné en `L²`),
  la trace clamped et le module spatial de Hölder de `u_x`, Arzelà–Ascoli
  (`u_x` converge uniformément sur `[0,L]`), puis la continuité de
  l'application `BoundedContinuousFunction.toLp` (convergence forte `L³`
  sur tout espace de mesure fini fixé). L'hypothèse d'énergie commune reste
  explicite. La sous-suite dépend du temps fixé : ceci ne donne ni convergence
  forte de `u_xx`, ni compacité espace-temps, ni le passage du flux
  `u_x u_xx²`.
- **Bilan par test vitesse — identité obtenue et obstruction exacte :**
  `edp079GalerkinTrajectorySystem_velocity_test` pondère les équations modales
  par `dVelocity(t,k)` et annule leur somme finie. C'est l'identité modale
  nécessaire au test par `u_t`, sans famille propre ni poids `mu_k`; elle ne
  constitue pas encore une preuve de décroissance de l'énergie.
  `edp079ContinuousWeakResidualDensity_finset_sum_test` prouve la linéarité
  du résidu en son triple test, et
  `edp079GalerkinTrajectory_velocity_residual_eq` identifie le résidu
  continu testé par le champ vitesse à la somme modale pondérée, sous
  l'intégrabilité de chaque densité modale. Le corollaire
  `edp079GalerkinTrajectorySystem_continuous_velocity_test` en déduit son
  annulation pour une trajectoire satisfaisant le système projeté.
  `edp079GalerkinEnergyDensityPath_hasDerivAt` prouve la règle de chaîne
  ponctuelle pour la densité d'énergie sous les hypothèses explicites de
  dérivabilité des champs et de la convention `P' = -Vprime`.
  `edp079GalerkinEnergyDensity_velocity_residual_split` décompose ensuite
  algébriquement la densité du résidu testée par la vitesse en taux d'énergie,
  dissipation visqueuse, amortissement et terme `κ`. Ces résultats sont
  ponctuels. `edp079ContinuousVelocityTest_energyRate_integral` intègre cette
  décomposition en espace, sous l'hypothèse explicite d'annulation du résidu
  continu testé par `u_t` et l'intégrabilité des termes.
  Le théorème `edp079EnergyIntegralPath_hasDerivAt_of_dominated` applique le
  théorème de différentiation sous l'intégrale de Mathlib et identifie cette
  dérivée à l'intégrale du taux, sous les hypothèses explicites de
  différentiabilité ponctuelle, mesurabilité et majoration locale intégrable.
  Les deux raccords au système fini sont maintenant compilés :
  `edp079GalerkinModeResidual_intervalIntegrable_of_fields` obtient
  l'intégrabilité de chaque résidu modal depuis la continuité des champs et
  des modes, puis
  `edp079GalerkinEnergyIntegralPath_hasDerivAt_of_trajectorySystem` donne
  l'identité exacte
  `E'(t) = -ν ∫ |u_xt|² - γ ∫ |u_t|² - κ ∫ u_x u_t`.
  Le lemme `edp079EnergyRatePath_uniform_bound_of_continuousOn` fournit un
  majorant constant sur tout rectangle compact temps-espace où le taux est
  conjointement continu; `edp079EnergyRatePath_dominated_of_continuousOn`
  donne alors la domination presque partout requise sur `[0,L]`.
  `edp079GalerkinEnergyIntegralPath_hasDerivAt_of_regularTrajectory` en déduit
  localement la dérivabilité de l'énergie intégrée et les hypothèses
  d'intégrabilité à partir des modes, des dérivées modales et de l'accélération
  continue. La continuité de la seconde composante du champ résolu est
  maintenant prouvée sur l'intervalle d'une solution locale de Picard–Lindelöf
  par `edp079GalerkinConcrete_localCauchyProblem_exists_with_continuous_acceleration`.
  Une extension régulière auxiliaire relie maintenant cette courbe locale au
  type `EDP079GalerkinTrajectory` sans exiger qu'elle résolve l'EDO hors de
  l'intervalle ; le bilan local en résulte.
  Le théorème
  `edp079GalerkinEnergyIntegralPath_groenwall_of_trajectorySystem` compose
  cependant déjà le bilan et le contrôle clamped du transport pour obtenir,
  sous `ρ₀, ε > 0`, `c ≥ 0`, `P(u) ≥ 0`, `ν, γ ≥ 0` et cette régularité,
  `E(t) ≤ E(0) exp((|κ|L/√(ρ₀ε))t)` sur `[0,T]`. La constante et l'énergie
  sont celles des définitions déclarées, sans fonctionnelle auxiliaire.
  La densité d'énergie déclarée contient `ρ₀/2 |u_t|²`, `ε/2 |u_xx|²`,
  `c/2 |u_x|² |u_xx|²` et `P(u)`. Le résidu contient en plus
  `κ u_x φ` et `-Vprime(u) φ`; la convention utilisée est `P' = -Vprime`.
  Le terme `κ u_x u_t` n'est ni supprimé ni de signe fixé. Le théorème le
  contrôle dans le régime coercif et donne une croissance exponentielle;
  il ne prouve pas de décroissance lorsque `κ ≠ 0`. La recherche d'une
  fonctionnelle corrigée pour obtenir une décroissance ou un meilleur taux
  demeure donc une question distincte, non tranchée.
- **Hypothèses manquantes précises pour `H³` :**
  (1) une famille de modes clamped réellement construite, avec régularité
  d'ordre quatre, traces aux bords, relation propre et constantes spectrales
  compatibles avec les normes Sobolev; l'interface conditionnelle seule ne
  suffit pas;
  (2) vérifier que les familles concrètes et le potentiel choisi satisfont
  les hypothèses de régularité, de coercivité et de positivité utilisées
  pour l'existence globale de chaque système fini; les constantes utiles
  pour le passage à la limite doivent être contrôlées uniformément en `n`;
  (3) une estimation indépendante de `u_xxx` en `L²`, uniforme en temps et
  dans le nombre de modes, ou un contrôle équivalent de la norme `H³`;
  (4) une preuve d'absorption, avec constantes uniformes, des contributions
  non linéaires après le test d'ordre supérieur — en particulier le terme
  quadratique non monotone `u_x u_xx²`; l'énergie disponible ne fournit que
  `u_xx ∈ L²` et ne donne pas sa norme carrée en `L²`;
  (5) des estimations temporelles et une réalisation des espaces Sobolev
  permettant d'appliquer Rellich/Aubin–Lions. Aucune de ces estimations de
  régularité supérieure n'est déduite par les théorèmes actuels.
- **Voie alternative sans `mu_k d_k` :**
  poursuivre le test vitesse, établir d'abord le bilan (ou une inégalité de
  Grönwall en présence du terme κ), puis éviter `H³` par une fermeture
  d'énergie : extraire `u_xx` faiblement, traiter `u_xx²` comme une mesure
  limite, et prouver l'absence de défaut d'énergie afin d'obtenir la
  convergence forte pondérée de `u_xx` (`ε + c u_x² ≥ ε`). Cela suffirait
  ensuite à passer les deux flux cubiques avec `u_x` fort en `L∞`. Cette route
  demande encore une identité d'énergie du problème limite et une preuve de
  convergence des autres composantes énergétiques; elle n'est pas formalisée
  et ne doit pas être présentée comme acquise.
  `edp079ContinuousClampedWeakEquation_of_residual_limit` raccorde enfin la
  convergence des résidus aux tests `EDP079RegularClampedTest` à la formulation
  faible continue encastrée, sous les deux hypothèses explicites d'annulation
  des résidus et de convergence vers le résidu limite.
- **Passage à la limite — lemme de compacité et deux critères de fermeture :**
  [EDP079GalerkinLimit.lean](EDP079GalerkinLimit.lean) formalise désormais
  l'extraction d'une sous-suite **coordonnée par coordonnée** des coefficients
  modaux uniformément bornés en norme `ℓ²`, après prolongement par zéro dans un
  espace de suites fixe. Le lemme `edp079_limit_partial_energy_bound` montre
  ensuite que toute borne uniforme sur les sommes partielles d'énergie passe
  à la limite coordonnée par coordonnée. `edp079GalerkinPad_partial_energy_le`
  établit cette borne pour les prolongements par zéro, et
  `edp079_galerkin_limit_partial_energy_bound` la déduit des estimations
  uniformes d'énergie complète; `edp079_galerkin_limit_coefficients_square_summable`
  conclut alors la sommabilité des carrés, donc l'appartenance du profil
  limite à `ℓ²`. Ce résultat n'est pas une convergence forte des champs.
  Le passage modal est maintenant explicite : `edp079_finiteSupport_modal_pairing_tendsto`
  transmet la convergence mode par mode à toute somme test à support fini;
  `edp079_finiteSupport_modes_eventually` utilise `modeCount → ∞`, et
  `edp079_finiteSupport_modal_test_limit_zero` conclut que le résidu limite
  s'annule contre chaque test modal à support fini si les équations projetées
  s'annulent sur les modes retenus. `edp079_product_tendsto_coordinate`
  explicite la projection de l'extraction dans le produit compact vers la
  convergence de chaque mode réel. La densité des combinaisons finies des
  tests coordonnés dans l'espace modal `ℓ²` est certifiée par
  `edp079_finite_modal_tests_dense_in_l2`. Cela ne démontre pas à lui seul la
  densité dans l'espace de tests spatiaux de l'EDP 079 : il reste à établir
  que la représentation modale choisie est complète et contrôle la topologie
  de test utilisée dans la formulation faible. Le lemme
  `edp079_continuous_modal_functional_zero_of_coordinate_tests` formalise
  l'étape abstraite suivante : un fonctionnel linéaire continu sur `ℓ²` qui
  s'annule sur tous les tests coordonnés s'annule sur tout `ℓ²`. Il ne
  construit pas le fonctionnel résiduel de l'EDP ni ne prouve sa continuité;
  ces hypothèses doivent encore être dérivées des estimations analytiques.
  Le module contient aussi le critère d'Arzelà–Ascoli pour les champs continus
  bornés (compacité ponctuelle et équicontinuité uniformes en `n`), le passage
  à l'équation faible lorsque les résidus convergent pour chaque test, et la
  stabilité de l'équivalence de jauge sous limite si la frontière linéaire est
  continue.
  **Passage des flux cubiques, désormais formalisé conditionnellement :**
  `edp079LpMultiply33` et `edp079LpMultiply321` construisent les applications
  de Hölder `L³ × L³ → L^(3/2)` et `L^(3/2) × L³ → L¹`.
  `edp079LpCubicFluxFirst_ae` et `edp079LpCubicFluxSecond_ae` identifient
  presque partout les deux sorties avec `ux * uxx²` et `ux² * uxx`.
  `edp079LpCubicFluxFirst_tendsto` et
  `edp079LpCubicFluxSecond_tendsto` prouvent que la convergence forte de `ux`
  et `uxx` dans `L³` entraîne la convergence forte des flux dans `L¹`.
  `edp079LpIntegralPairing_eq_integral` identifie ensuite leur dualité
  `L¹`–`L∞` à l'intégrale du produit, et
  `edp079LpCubicWeakTerms_tendsto` conclut la convergence des deux termes
  cubiques contre des dérivées de tests fixes appartenant à `L∞`.
  `edp079LpNonlinearWeakTerms_tendsto` assemble maintenant cette convergence
  avec celle du terme potentiel dans le résidu faible non linéaire complet,
  sous les hypothèses explicites de convergence forte `L³`/`L¹` et de
  lipschitzianité globale de `Vprime`.
  `edp079_galerkin_ascoli_strong_L3_subsequence` relie aussi une extraction
  d'Arzelà–Ascoli, sous compacité de l'espace, borne uniforme des valeurs,
  équicontinuité et mesure finie borélienne, à la convergence forte `L³`.
  `edp079_galerkin_ascoli_strong_L1_subsequence` donne le critère parallèle
  en `L¹` pour l'état, requis par le résultat de stabilité du potentiel.
  **Verrou Rellich–Aubin–Lions formalisé abstraitement :** la version Mathlib
  utilisée par ce dépôt n'expose pas de théorème nommé Rellich–Kondrachov ou
  Aubin–Lions. `edp079_rellich_compact_embedding_subsequence` formalise la
  conséquence Rellich via `IsCompactOperator` : une inclusion linéaire compacte
  transforme une suite bornée en suite ayant une sous-suite convergente.
  `edp079_rellich_ascoli_compactness` combine une telle inclusion, une borne
  uniforme dans l'espace fort et l'équicontinuité temporelle dans l'espace
  faible pour obtenir la convergence uniforme en temps. C'est un critère
  Rellich–Arzelà, plus fort que la conclusion habituelle d'Aubin–Lions; il ne
  déduit pas l'équicontinuité d'une borne faible de la dérivée temporelle.
  **Vérification des hypothèses pour les flux 079 :** sur un intervalle borné
  de longueur strictement positive, les inclusions unidimensionnelles
  `H¹ → L³`, `H² → W¹,³` et `H³ → W²,³` sont les choix naturels pour obtenir
  la compacité requise. Une borne de `u` dans `H²` pourrait ainsi compacter
  `u_x` en `L³`, mais pas `u_xx` en `L³`; cette dernière demande au moins un
  contrôle spatial supplémentaire de type `u_xxx ∈ L²`, avec les normes
  inférieures nécessaires. Une voie Aubin–Lions adaptée serait
  `u ∈ L∞(0,T; W³,²)`, `u_t ∈ L²(0,T; L²)`, avec l'inclusion compacte
  `W³,² → W²,³` et l'inclusion continue `W²,³ → L²`; elle donne d'abord la
  compacité forte en `L²(0,T; W²,³)`. Pour atteindre le `L³` espace-temps
  utilisé par les flux, il faut encore exploiter la borne uniforme
  `L∞(0,T; W²,³)` (ou une autre estimation d'intégrabilité/interpolation).
  Aucune de ces inclusions Sobolev concrètes n'est encore définie ni prouvée
  dans le dépôt, donc elles ne sont pas présentées comme des faits Lean établis.
  **Estimations uniformes encore manquantes par comparaison avec l'énergie actuelle :**
  sous la trace clamped, le contrôle `L²` de `uxx` donne maintenant aussi
  `ux` en `L²` et `L³`; cette partie ne requiert ni `H³` ni une borne `L∞`.
  En revanche, le terme spatial `ux² * uxx²` ne fournit pas une norme
  coercive `L²` de `uxx` avec une dérivée supplémentaire. Le bilan énergétique
  et le prolongement global sont désormais établis à dimension fixée, mais
  l'uniformité de leurs constantes en nombre de modes reste à établir. Il manque donc
  (i) un contrôle uniforme en nombre de modes de `uxxx` en `L²` pour compacter
  `uxx` fortement en `L²` ou `L³`, (ii) la réalisation Sobolev et l'inclusion
  compacte concrètes correspondantes, (iii) le contrôle temporel de `u_t`
  dans l'espace faible adapté et (iv) l'intégrabilité temporelle/interpolation
  nécessaire pour passer de `L²_t W²,³_x` à la convergence forte `L³`
  espace-temps. Le module ne prouve pas que ces estimations uniformes
  résultent du modèle ; elles concernent cette **voie alternative en `L³`**, pas la voie P3 sous petitesse.
  **Ce résultat est un critère, pas encore l'extraction des dérivées de la
  famille Galerkin 079 en espace-temps :** pour chaque temps fixé, la borne
  d'énergie commune donne maintenant une sous-suite de `u_x` convergeant
  uniformément en espace. Elle ne fournit pas une sous-suite unique
  convergeant uniformément sur tout l'intervalle de temps. La coercivité
  contrôle à elle seule `u_t` et `u_xx` seulement en `L²`. Pour la famille spectrale sous petitesse,
  la [carte P3](#carte-p3) et le [raccord non linéaire](#audit-p3-p4) donnent au contraire les limites fortes voulues.
  **Terme potentiel :** `edp079LpPotential_ae` identifie la représentation
  `L¹` de `Vprime(u)`, et `edp079LpPotential_tendsto` ainsi que
  `edp079LpPotentialPairing_tendsto` prouvent le passage contre un test
  `L∞` si la mesure est finie, si `u_n → u` fortement dans `L¹` et si
  `Vprime` est globalement lipschitzienne. Cette régularité est une hypothèse
  suffisante explicite, non une conséquence du modèle ni de la borne d'énergie.
  Sur la famille P3, la borne commune sur les valeurs de `u_n` et la convergence forte du déplacement
  donnent désormais le [passage dans `L²` sous simple continuité sur cette plage](./EDP079GalerkinP4Nonlinear.lean#L154).
  Le terme potentiel ne suit pas des seules
  convergences de `ux` et `uxx`. La jauge reste couplée seulement au niveau de
  la fermeture topologique, pas encore à une limite continue construite.
- Pour chaque modèle concret (EDP 079, Navier–Stokes 2D ou autre), chercher
  ensuite une réalisation spectrale de son générateur complet et vérifier
  séparément la compatibilité avec les observables et les classes de jauge.
  Si le transfert ne ferme pas, retenir le quotient des profils futurs ou
  enrichir l'état ; ne pas attribuer au générateur complet les propriétés du
  modèle réduit. Cette étape teste la portée de la loi générale, sans réduire
  le programme à un modèle physique particulier.

- Étendre le bilan aux modes de Fourier d'une discrétisation 079 générale :
  transformation de la force, interactions non linéaires, dissipation et
  choix explicite de répartition de l'énergie d'interaction.
- Établir les hypothèses permettant une limite en nombre de modes puis,
  séparément, une limite continue ; le résultat à deux modes ne les implique pas.
- Examiner l'injection ou le forçage dans un modèle 079 explicitement forcé :
  le pont AVF ci-dessus n'établit pas à lui seul un tel terme.
- **Verrous de recherche — loi spectrale générale et réalisations :**
  **Verrou A — cadre spectral :** le squelette `SpectralEvolutionSystem` /
  `AbstractSpectralGenerator` / `IsSpectralTrajectory` est disponible. Il
  reste à préciser les structures qui donnent un contenu non tautologique à
  « universel » : topologie et complétude spectrale, classe admissible de
  générateurs, observables et équivalences/jauges compatibles.
  **Verrou B — loi d'évolution :** `universal_spectral_observable_transport`,
  `ConservativeDissipativeSpectralLaw` et
  `ContinuousDissipationBalanceCertificate` fournissent des bilans abstraits
  conditionnels. Pour un nombre fini de modes,
  `zero_sum_iff_pairwise` / `spectralFlux_zero_iff_pairwise` expriment la
  neutralité comme transfert antisymétrique, avec le choix équilibré et la
  liberté de circulation décrits dans le tableau. Il reste à caractériser ou
  justifier ces structures depuis une classe mathématique substantielle de
  générateurs. Pour le Galerkin fini de l'EDP 079, l'existence globale future,
  l'unicité et le bilan de Grönwall sont établis sous les hypothèses explicites
  indiquées plus haut; cela ne donne ni une loi pour une classe générale de
  générateurs ni une limite quand le nombre de modes croît. Aucune conclusion
  positive ou négative n'est présupposée.
  **Verrou C — réalisations EDP :** construire les correspondances entre la
  loi spectrale et les générateurs complets de modèles tels que l'EDP 079 ou
  Navier–Stokes 2D, sans extrapoler depuis un modèle réduit. Le pont Lean
  encode les coordonnées déplacement/vitesse du système de Galerkin complet
  dans un `SpectralEvolutionSystem`. En plus du cas orthonormal, le générateur
  `galerkinFullPhaseResolvedGenerator` et son théorème de trajectoire
  `galerkin_projected_solution_is_full_phase_resolved_spectral_trajectory`
  couvrent une matrice de masse générale inversible, sous les hypothèses
  déclarées; `galerkin_projected_resolved_full_phase_transport` instancie
  effectivement le transport universel des observables quadratiques. C'est un
  raccord du système fini, pas encore une base propre de Fourier ni une
  réalisation du générateur continu. L'énergie totale, avec potentiel et
  induration, est une observable générale sur l'état du générateur résolu;
  son flux directionnel est identifié au bilan physique complet, y compris le
  transport en `κ`, sans prétendre que cette énergie soit quadratique. Le
  prolongement global futur et l'unicité du Galerkin fini sont établis sous
  `ContDiff ℝ 1 Vprime`, coercivité et positivité globale de `P`. Sous les hypothèses
  de [P5](#carte-p5), la limite faible physique est construite sur `[0,T]`.
  L'identifier à une trajectoire du générateur **spectral complet** reste le verrou de P7.
  **Verrou D — limite :** les flux du résidu passent déjà à la limite dans le régime P4 ;
  il reste à passer les flux et les invariants des observables spectrales revendiquées.
  **Verrou E — applications physiques (distinctes) :** pour toute
  application visée, identifier le modèle et établir séparément que la
  réalisation spectrale le décrit. Le vide actif est une possibilité parmi
  d'autres ; cette étape n'est ni une prémisse ni le critère de validité de la
  loi mathématique générale. Les résultats actuels de coercivité, compacité
  et passage modal alimentent surtout C et D ; pour A et B, il faut vérifier sur une
  classe concrète les hypothèses du [théorème maître abstrait](./SpectralEvolutionSystem.lean#L13484).

<a id="conclusion-079"></a>
## Après P5 : quelle conclusion veut-on certifier ?

**Le dernier jalon analytique pour l'EDP 079 est le problème de Cauchy bien posé dans une classe annoncée.**
Pour chaque donnée admissible, obtenir une solution d'énergie avec les traces et le résidu de P4,
l'inégalité de P5, l'unicité **dans cette classe** et la dépendance continue en norme d'énergie.
« Globale en temps » exige de construire un même objet sur `t ≥ 0` : si les hypothèses
persistent sur tout horizon fini, prouver la compatibilité des restrictions et les recoller.
`∀ T, ∃ u_T` n'est pas encore `∃ u, ∀ T`. L'égalité des champs s'entend p.p., pas pour des
représentants `Lp` arbitraires. La réalisation spectrale du problème ainsi posé est une autre conclusion.

| Nœud | Ce qui est établi | Obligation restante et critère de sortie |
|---|---|---|
| Socle P0–P5 | Viriel et Lyapunov finis, bornes P2 ; sous petitesse, P3 extrait les champs ; sous densité et préparation initiale, [P5](./EDP079GalerkinP5Energy.lean#L418) donne la solution sur `[0,T]`. | Ce sont des implications, pas une existence pour toute donnée brute. Pour une instance physique non vacante, construire la [famille propre cohérente](./EDP079SpectralEigenGalerkin.lean#L78), prouver sa [densité en norme de courbure](./EDP079GalerkinP4WeakSolution.lean#L47), préparer les données et produire les trajectoires, P2 et la petitesse sur les horizons revendiqués. |
| P6 ← P5 : dynamique continue | [Unicité faible–forte sur le cylindre](./EDP079GalerkinP6Uniqueness.lean#L1891), distincte de l'[unicité à dimension fixée](./EDP079GalerkinLimit.lean#L6737). Deux limites P5 comparables à la même référence de mêmes données coïncident p.p. | En l'absence de référence forte, P6 ne donne ni unicité faible–faible ni semi-flot sur tout l'espace d'énergie. |
| P7 ← P5 + SES : réalisation 079 | [Coordonnées de la limite et Parseval cinétique/flexion](#carte-p7). Le [générateur de phase résolu](./EDP079SpectralBridge.lean#L299) et le [flux physique](./EDP079GalerkinLimit.lean#L6875) restent finis. Même le [pont `InfIsSpectralTrajectory` de l'oscillateur](./EDP079SpectralBridge.lean#L102) a `Mode = Fin 3`. | Identifier les taux de vitesse, la dissipation en pente, les flux et leur sommabilité ; dériver la série ou prouver un bilan intégré. Traiter potentiel, induration et travail signé en `κ`. Vérifier la compatibilité des transferts avec la jauge. P6 n'est pas requis pour des coordonnées le long d'une trajectoire donnée. |
| P8 ← P7 + autres réalisations | Le [théorème maître SES](./SpectralEvolutionSystem.lean#L13484) **existe déjà** ; la [chaleur forcée](./SpectralEvolutionSystem.lean#L13578) illustre son confinement sur trajectoire admissible. | Verrous A/B : définir une classe substantielle, son spectre et ses topologies, et **déduire** les hypothèses de bilan des générateurs. C/D : exhiber les réalisations EDP non réduites et contrôler leurs limites. Indiquer aussi où la fermeture échoue. Une réalisation ne prouve pas une loi pour toutes les EDP. |
| P9 ← P0…P8 : conclusion du programme spectral | Le build valide les implications écrites, non leurs applications. | Livrer des exemples satisfaisant simultanément les hypothèses, les exclusions, les dépendances disponibles dans un checkout reproductible, le build strict et l'audit d'axiomes. Le verrou E (interprétation physique, dont le vide actif) est **séparé**, pas un P10 mathématique. |

**Quel « théorème maître » ?** Dans [la loi 079](./loi_079.lean#L26925), le champ de phase dit
« master » est une définition sur une grille finie. L'[identité B2](./loi_079.lean#L18844) suppose
une solution classique et les données de dérivation de son énergie. L'[équation encastrée](./loi_079.lean#L32626)
prend six champs *spatiaux*, dont `utt` ; le [raccord](./loi_079.lean#L33004) va du continu vers
Galerkin. À partir de P4, un raccord à cette formulation par tranches demanderait une accélération
représentable et une désintégration de l'identité ; la [formulation espace-temps](./EDP079GalerkinP4WeakSolution.lean#L257)
ne l'exige pas. Le [dernier théorème du fichier](./loi_079.lean#L43110) borne l'énergie d'une
**orbite AVF discrète déjà donnée** par celle du pas zéro. Aucun de ces énoncés n'est le théorème de Cauchy continu.

Le [paquet maître spectral](./SpectralEvolutionSystem.lean#L13448) comporte quatre conclusions :
représentation à partir de séries sommables et d'une inégalité de flux, bilan différentiel sur
trajectoire admissible, confinement sous coercivité et borne de source, compatibilité des expressions
finies et infinies **sur un type de modes fini**. Cette dernière n'est pas un théorème de passage
`N → ∞` pour les solutions. Son [admissibilité infinie](./SpectralEvolutionSystem.lean#L13161)
exige `HasDerivAt` de l'observable avec le flux prescrit à **tout** `t : ℝ`. P5 ne fournit
qu'une inégalité intégrée sur le futur. Pour P7 : prouver cette régularité sur le domaine pertinent,
ou établir une version future/faible du maître ; ne pas postuler le raccord comme hypothèse.

<a id="carte-p6"></a>
### P6 : comparaison faible–forte démontrée

**Hypothèses du théorème.** Sur `[0,T]`, `T ≥ 0`, `L > 0`, la solution faible est une limite modale
P4 de trajectoires du même système, avec densité spatiale, bornes P2 de courbure et de vitesse, et
les quatre données préparées de P5. La [référence forte](./EDP079GalerkinP6Uniqueness.lean#L1140)
décrit les jets encastrés de `U, Uₜ, Uₜₜ`, leur continuité sur le rectangle, les dérivations
temporelles et spatiales nécessaires et l'équation classique en divergence ; c'est la version par
jets de la régularité demandée, pas un théorème d'existence en `C²ₜ C⁴ₓ`. Les données peuvent différer.
On suppose `ρ,ν > 0`, `γ ≥ 0`, `κ,c` signés, `P′ = −Vprime`, `Vprime` continue et lipschitzienne
sur chaque intervalle borné symétrique (seul celui contenant les deux déplacements est utilisé).
`B` majore la courbure **au carré** des approximants et de la référence sur l'intervalle fermé.
Il suffit que `6 |c| L B < ε` :
la petitesse P5 `4 |c| L B C₃ < ε` l'implique **pour ce même `B`**, car la
[constante explicite](./EDP079GalerkinVirialA2.lean#L74) vérifie `C₃ ≥ 3/2`.
Il ne suffit pas de connaître cette petitesse pour la seule solution faible si la référence sort de la boule.
La [borne par tranche](./EDP079GalerkinP6Uniqueness.lean#L403) se transmet par semi-continuité P5 et
localisation, même pour une vitesse seulement faiblement convergente : ce n'est pas une conséquence
de la seule norme `L²(Q_T)`.

**Pourquoi corriger la fonctionnelle ?** Prenons `L=1`, les deux déplacements initiaux nuls,
`c=P=0`, et les vitesses opposées `±x²(1−x)²`. Le [contre-exemple avec l'énergie P5](./EDP079GalerkinP6Uniqueness.lean#L25)
donne `E(u)−E(U)=0`, la tangente spatiale est appliquée à zéro, mais `ρ‖v−Uₜ‖₂²/2 > 0`.
La petitesse n'y change rien. Même après soustraction de la tangente **cinétique**, un potentiel
à dérivée lipschitzienne n'est pas forcément convexe (par exemple `P(y)=1+cos y`, même non négatif).
On conserve donc le potentiel dans le **travail** par la règle de chaîne, plutôt que
d'attribuer un signe à son reste. Il s'agit d'une obstruction à la formule initialement proposée,
pas d'un contre-exemple à l'unicité de l'EDP.

1. **Coercivité à temps fixé.** Poser `p=uₓ`, `w=uₓₓ`, `r=Uₓ`, `s=Uₓₓ`,
   `δv=uₜ−Uₜ`, `δp=p−r`, `δw=w−s`. Pour `F(p,w)=εw²/2 + c p²w²/2`, soustraire la tangente en `(r,s)` :
   ```text
   F(p,w) − F(r,s) − DF(r,s)·(δp,δw)
     = ε δw²/2 + (c/2)(pw−rs)² + c rs δp δw.
   ```
   `R` est l'intégrale de ce reste plus `ρ‖δv‖₂²/2`. Poincaré donne
   `‖δp‖∞ ≤ √L ‖δw‖₂`, `‖p‖∞, ‖r‖∞ ≤ √(LB)` ; ainsi `‖pw−rs‖₂ ≤ 2√(LB) ‖δw‖₂`.
   On obtient `R ≥ ρ‖δv‖₂²/2 + (ε−6|c|LB)‖δw‖₂²/2`.
   La [factorisation des forces](./loi_079.lean#L31082) est réutilisable ; son
   [estimée ponctuelle](./loi_079.lean#L31119) suppose aussi les courbures bornées ponctuellement,
   ce que P5 ne dit pas. Contrôle de base : si `c=0`, le reste est exactement `ε δw²/2`.
2. **P6.4 — test et bilan.** Pour `V=Uₜ`, les [coefficients temporels](./EDP079GalerkinP6Uniqueness.lean#L732)
   sont `−η⟨V,φₖ⟩`, de dérivée `−η′⟨V,φₖ⟩−η⟨Uₜₜ,φₖ⟩`, et nuls en `T`.
   L'[orthogonalité en flexion](./EDP079GalerkinP6Uniqueness.lean#L752) donne la meilleure
   approximation en courbure de la projection de masse : la densité P4 n'a pas à fournir de coefficients `C¹` en temps.
   La convergence dominée en temps pour l'erreur quadratique contrôle la flexion et le flux `p²w` testés en courbure ;
   pour `pw² ∈ L¹`, Poincaré donne le dominant uniforme et la convergence des pentes tests sur chaque tranche.
   La convergence en `t=0` s'applique à `u₁`, pas à une valeur ponctuelle de `v`. Dans le résidu du
   test `−ηV`, la trace vaut **`+ρη(0)⟨u₁,V(0)⟩`** ; c'est le résidu **avec** cette trace qui s'annule.
   Le [bilan avant absorption](./EDP079GalerkinP6Uniqueness.lean#L1628) conserve le travail signé
   `−κ⟨δp,δv⟩`, la force `[Vprime(u)−Vprime(U)]δv` et les restes de Taylor élastiques.
   La contribution énergétique forte est dérivée du correcteur et de l'équation de quantité de mouvement ;
   elle n'est pas postulée. La trace combinée donne `+η(0)R_initial` au membre de droite.
3. **P6.5–P6.6 — Grönwall et séparation.** Pour tout poids continu `ψ ≥ 0` et `η(t)=∫ₜᵀψ`,
   le [bilan absorbé](./EDP079GalerkinP6Uniqueness.lean#L1842) donne
   `∫ψR + ∫η(ν‖δq‖₂²+γ‖δv‖₂²) ≤ η(0)R_initial + C∫ηR`.
   Le [taux uniforme](./EDP079GalerkinP6Uniqueness.lean#L1805) n'a **aucune donnée faible** en argument :
   pour `H` majorant `|p|,|r|,|s|`, `J` majorant `|Uₓₜ|,|Uₓₓₜ|` et `k` constante de Lipschitz sur la plage,
   on peut prendre `C=(k+|κ|)/ρ + [kL⁴+|κ|L²+6|c|JH(L²+1)]/(ε−6|c|LB)`.
   Grönwall donne `R(t) ≤ R_initial exp(Ct)` p.p. ; si `R_initial=0`, la dissipation relative
   s'annule aussi. La coercivité, les primitives encastrées et Fubini donnent l'égalité des cinq champs
   p.p. sur le cylindre, sans hypothèse sur `δvₓₓ`.

**État des preuves dans le [module P6](./EDP079GalerkinP6Uniqueness.lean).**

| Étape | Ce que Lean démontre | Ce que l'énoncé ne suppose pas acquis |
|---|---|---|
| 1 — Tranches | [Taylor et terme initial](./EDP079GalerkinP6Uniqueness.lean#L47), [Poincaré](./EDP079GalerkinP6Uniqueness.lean#L68), [positivité sous la petitesse P5](./EDP079GalerkinP6Uniqueness.lean#L187). Les [primitives encastrées de la limite](./EDP079GalerkinP6Uniqueness.lean#L570) et la borne commune donnent la [coercivité p.p. sur les champs extraits](./EDP079GalerkinP6Uniqueness.lean#L606). | La référence doit appartenir à la même boule de courbure. Aucune valeur ponctuelle n'est imposée au représentant `Lp` de la limite. |
| 2 — Termes mixtes | [Test dynamique P4](./EDP079GalerkinP6Uniqueness.lean#L1009), [trace initiale du moment de flexion](./EDP079GalerkinP6Uniqueness.lean#L1059), [travail élastique croisé](./EDP079GalerkinP6Uniqueness.lean#L1234), [équation forte contre la différence de vitesses](./EDP079GalerkinP6Uniqueness.lean#L1253), [inégalité mécanique issue de P5](./EDP079GalerkinP6Uniqueness.lean#L1539). | Aucune borne `L∞` sur la courbure faible, aucune convergence supposée du résidu dynamique. |
| 3 — Comparaison | [Stabilité continue](./EDP079GalerkinP6Uniqueness.lean#L1878) et [unicité faible–forte](./EDP079GalerkinP6Uniqueness.lean#L1891) sous les hypothèses ci-dessus. | Ni l'inégalité relative ni l'égalité des champs ne sont des prémisses ; la référence forte est fournie, non construite. |

**Portée du socle spectral.** Le [champ d'orthonormalité de masse](./EDP079GalerkinLimit.lean#L2009)
porte sur la famille héritée de **cet** objet. L'ancien identifiant non qualifié introduisait dans la
signature Lean une seconde famille implicite arbitraire. Corriger la portée ne construit pas une
famille propre complète ; la non-vacuité physique reste une obligation distincte.

**Validation :** `lake -f lakefile.lean --wfail build` réussit (18 268 tâches). L'audit
`#print axioms` des 102 déclarations explicites du module P6, dont 79 théorèmes (privés inclus),
ne relève que `propext`, `Classical.choice` et `Quot.sound` ; aucun `sorry`.

**Branches ouvertes, sans en faire des prérequis de P6.**

- **Égalité d'énergie et temps long.** Éliminer le défaut potentiel de semi-continuité des carrés
  de vitesse et de dissipation, ou justifier le test vitesse à la régularité limite. Pour un
  attracteur global au sens usuel : définir l'espace de phase et un semi-flot global, prouver
  une absorption uniforme des ensembles bornés et la compacité asymptotique. Le
  [théorème d'attracteur spectral](./EDP079GronwallChain.lean#L1572) concerne au contraire
  `Q(t)/M(t)` pour `N` modes explicites `aₖ(0) exp(−σₖt)` et un écart de taux strict.
  Ni ce résultat, ni la décroissance de Lyapunov finie, ni le confinement SES ne prouvent
  un attracteur compact pour l'EDP 079 non linéaire. Aucun n'est exigé par la définition de P5 ou de P6.
- **Autres régimes analytiques.** Affaiblir la positivité du potentiel ou la petitesse, établir
  les bornes uniformes d'ordre supérieur et contrôler les commutateurs/bords du test projeté,
  réaliser les espaces Sobolev et l'inclusion compacte pour la route `L³`, ou exclure un défaut
  d'énergie par une autre méthode. Ce sont des voies alternatives ; les flux P4 ne sont pas à refaire.
- **Branches spectrales et autres EDP.** Pour la discrétisation Fourier générale de 079 : force,
  dissipation, partage de l'énergie d'interaction, sélection ou non-unicité de la jauge à trois modes
  ou plus ; forçage seulement dans un modèle explicitement forcé. Un relèvement quadratique de
  l'énergie complète est facultatif si l'on traite les observables non quadratiques. Pour Burgers :
  minimalité absolue du facteur de transfert, dynamique de la circulation, existence/entrelacement
  du flot global et raccord aux observations futures de Nerode. La conservation d'un pas implicite
  ne donne pas son existence pour toute donnée. Pour NS/Euler 2D : réaliser le générateur complet
  et ses transferts complexes ; la triade réduite, qui peut manquer la neutralité cinétique, ne suffit pas.

<a id="carte-p7"></a>
## P7 — des coordonnées physiques au générateur spectral

**Point de départ.** P6 est figé au commit `25214e2`. Pour P7 on peut partir du seul
[paquet modal](./EDP079GalerkinP4ModalWeak.lean#L490) fourni sur les **mêmes indices** par
[P5](./EDP079GalerkinP5Energy.lean#L418). Aucune référence forte n'est nécessaire. P6
identifie deux extractions lorsqu'elles sont toutes deux comparables à la même solution forte.

### P7.1 — coordonnées et énergies quadratiques (démontré)

`edp079P7_simultaneous_modal_representatives` choisit une famille commune de
représentants modaux absolument continus, avec leurs traces et bilans exacts,
et les identifie simultanément aux coefficients et aux deux sommes de Parseval
hors d'un unique ensemble négligeable. Sous les bornes P2,
`edp079P7_modal_representatives_bounded_of_P2` établit la sommabilité des
énergies modales à tout temps et `aₖ′ = bₖ` à tout temps intérieur ; la
dérivabilité de l'énergie infinie reste ouverte.

### Feuille de route — dynamique spectrale primaire

Le module [`EDP079IntrinsicSpectralP9.lean`](./EDP079IntrinsicSpectralP9.lean)
construit l'espace hilbertien des séquences normalisées et une synthèse
linéaire isométrique vers la phase spatiale normalisée. Pour `ε,ρ > 0`,
les théorèmes d'énergie relient cette norme aux poids `ε λₖ` et `ρ`.
Pour toute trajectoire supposée cinématiquement admissible,
`edp079_intrinsic_cylindrical_transport` donne presque partout la règle de
transport des observables différentiables à un nombre fini de coordonnées.
Elle ne ferme pas l'équation d'accélération. Sous les hypothèses P2–P7,
`edp079P7_intrinsic_trajectory_of_P2` construit la trajectoire et
`edp079P7_intrinsic_modal_rate` lui transmet l'accélération presque partout,
avec un terme d'échange dépendant encore des champs spatiaux. Il reste à fermer
le couplage et le bilan énergétique infini, puis à prouver les deux sens de la
correspondance avec les solutions faibles et traiter les états d'énergie finie
hors du domaine biharmonique. Une équivalence mathématique ne prouve ni une
primauté physique du spectre ni la nouveauté scientifique du cadre.

| Énoncé Lean | Portée exacte |
|---|---|
| [`edp079P7Coeff`](./EDP079SpectralRealizationP7.lean#L28), [`edp079P7_modal_kinematics`](./EDP079SpectralRealizationP7.lean#L158) | `edp079P7Coeff F u k t = ∫ u(t,x) φₖ(x) dx` et `bₖ = edp079P7Coeff F v k`. Le représentant absolument continu `Aₖ(t) = ⟨u₀,φₖ⟩ + ∫₀ᵗ bₖ` vaut `aₖ` p.p. et vérifie `HasDerivAt Aₖ (bₖ t) t` p.p. Pour **tout** `t ∈ [0,T]`, la coordonnée finie de déplacement (prolongée par zéro tant que `k ≥ s j`) tend vers `Aₖ(t)`. Le [champ `velocityTrace`](./EDP079GalerkinP4ModalWeak.lean#L504) fournit aussi un représentant AC de `bₖ` de valeur initiale `⟨u₁,φₖ⟩`. On n'évalue pas une classe `Lp` à l'instant initial. |
| [`edp079P7_coefficient_contraction`](./EDP079SpectralRealizationP7.lean#L140), [`edp079P7_displacement_coeff_strong`](./EDP079SpectralRealizationP7.lean#L235), [`edp079P7_velocity_coeff_weak`](./EDP079SpectralRealizationP7.lean#L183) | Pour un mode de masse normalisé, `‖⟨f,φₖ⟩ₓ‖₂,ₜ ≤ ‖f‖₂,ₜₓ`. Donc l'erreur quadratique temporelle du déplacement tend vers zéro. Pour les vitesses finies, la limite contre **tout** `g ∈ L²(0,T)` est `∫ bₖ g` : test tensoriel `g(t)φₖ(x)`, sans convergence forte des vitesses. |
| [`edp079P7_bending_moment`](./EDP079SpectralRealizationP7.lean#L207), [`edp079P7_energy_parseval`](./EDP079SpectralRealizationP7.lean#L339) | L'identité finie de flexion passe à `⟨w,φₖ″⟩ = λₖ aₖ` p.p. Les familles orthonormales sont respectivement `φₖ` et `φₖ″/√λₖ`. Pour presque tout `t`, Lean démontre **deux `HasSum`** : `∑ bₖ² = ∫ v²` et `∑ λₖ aₖ² = ∫ w²`. Les énergies physiques correspondantes s'obtiennent avec les facteurs `ρ/2` et `ε/2`. |
| [`edp079P7_bessel_and_tail`](./EDP079SpectralRealizationP7.lean#L372) | Toute somme partielle est majorée par l'intégrale physique correspondante. Sur tout ensemble fini d'indices `I ⊂ {k ≥ K}`, `∑_{k∈I} aₖ² ≤ (∫ w²)/λ_K`. Le facteur tend vers zéro par divergence des valeurs propres. Ce n'est pas une vitesse de convergence en `j` des trajectoires. |

**Pourquoi l'égalité, et pas seulement Bessel ?** Une famille orthonormale arbitraire ne suffit pas.
Les tranches finies appartiennent à leur espace modal. Pour chaque vecteur de l'orthogonal,
les tests tensoriels transmettent à la limite la nullité du moment spatial. La séparabilité
permet de choisir un même ensemble de temps de pleine mesure pour une famille dense de ces vecteurs ;
la continuité du produit scalaire donne alors l'appartenance des tranches au
[sous-espace fermé engendré](./EDP079SpectralRealizationP7.lean#L291). Parseval s'y applique.
La preuve ne postule ni la complétude dans tout `L²(0,L)` — en particulier pour les courbures —
ni la convergence des normes des vitesses approchées vers la norme de la vitesse limite.

### P7.2–P7.3 — plan formel et critères de sortie (ouverts)

1. **P7.2, taux et dissipation.** Extraire du [résidu modal P4](./EDP079GalerkinP4ModalBalance.lean#L29)
   la formule p.p. pour `ρ bₖ′` : opposé des tests de `νq, γv, εw, κp, c p w², c p²w`,
   plus le test de `Vprime(u)`. Dans le système de phase, les deux taux sont `bₖ` et `bₖ′`.
   Pour une projection finie de vitesse, l'énergie de sa pente est
   `∑ᵢⱼ bᵢ bⱼ ⟨φᵢ′,φⱼ′⟩`. Justifier sa convergence vers `∫ q²` (ou établir les bornes
   nécessaires au bilan faible). **Ne pas** la remplacer par `∑ λₖ bₖ²` : `λₖ`
   diagonalise la flexion, pas la viscosité. Le terme `γ∫v²` est déjà identifié par P7.1.
2. **P7.3, observable et transport.** Définir l'espace de phase dénombrable, par exemple avec
   modes `ℕ × Bool` et coordonnées pondérées pour les deux énergies. Le
   [modèle fini](./EDP079SpectralBridge.lean#L249) a `Fin n × Bool` et `eigenvalue _ := 0` :
   ce n'est pas le spectre physique à recopier. L'[énergie SES par mode](./SpectralEvolutionSystem.lean#L33)
   est le carré de l'amplitude. Traiter séparément `∫P(u)` et `c/2 ∫p²w²` ;
   dans le [bilan P5](./EDP079GalerkinP5Energy.lean#L158), `κ∫pv` est signé.
   Pour la [loi forcée](./SpectralEvolutionSystem.lean#L12823), établir la décomposition du taux,
   les trois séries de flux pondérés `ψ(λₖ) coeffₖ rateₖ`, la neutralité de la partie
   conservative, le signe dissipatif et le contrôle de source sur l'espace d'états annoncé.
   Puis justifier une dérivation de la série : l'[admissibilité SES](./SpectralEvolutionSystem.lean#L13161)
   exige une dérivée à **tout** `t : ℝ`. Une version intégrée sur `[0,T]` doit être énoncée
   comme telle ; le [théorème maître](./SpectralEvolutionSystem.lean#L13448) ne fait pas cette extension.
3. **P7.3, jauge.** Construire le complexe des transferts de 079 et identifier sa divergence
   avec les taux modaux. Deux transferts sont [équivalents pour l'observation](./SpectralGaugeQuotient.lean#L29)
   si leur différence appartient à `ker ∂₁` ; [l'équivalence homologique](./SpectralGaugeQuotient.lean#L76)
   utilise `im ∂₂`, potentiellement plus petit. Vérifier l'invariance de chaque observable revendiquée.
   Pour un générateur de transferts **linéaire**, [la descente](./SpectralGaugeQuotient.lean#L101)
   demande `X(ker ∂₁) ⊆ ker ∂₁`. Pour un taux non linéaire, prouver directement que
   des représentants équivalents ont des images équivalentes. P7.1 ne choisit pas de jauge.

**Validation de P7.1.** `lake -f lakefile.lean --wfail build` : `Build completed successfully (18270 jobs).`
L'audit `#print axioms` des 28 déclarations du module (24 théorèmes, privés inclus) et du lemme
de tranches partagé avec P4/P6 ne relève que `propext`, `Classical.choice` et `Quot.sound` ; aucun `sorry`.

### Réalisation P7 formalisée — taux, énergie et jauge sur fenêtres

Le module [`EDP079SpectralRealizationP7.lean`](./EDP079SpectralRealizationP7.lean) établit :

1. **Taux modaux et dissipation (`P7.2`) :** Extraction des taux modaux infinis à partir du résidu modal P4, conservation des bornes faibles de dissipation en pente sans confusion avec le spectre biharmonique $\lambda_k$, et vérification du bilan énergétique spectral infini (`edp079_spectral_realization_of_virial_smallness`).
2. **Espace de phase dénombrable et observables (`P7.3`) :** Représentation sur $\mathbb{N} \times \mathrm{Bool}$ avec poids physiques $(\varepsilon \lambda_k, \rho)$, séparation des termes non quadratiques ($\int P(u)$ et $\frac{c}{2}\int p^2 w^2$) et du travail convectif signé $\kappa \int p v$.
3. **Jauge sur fenêtres finies (`P7.3`, [`SpectralGaugeQuotient.lean`](./SpectralGaugeQuotient.lean)) :** Pour chaque fenêtre modale, existence de transferts et équivalence de jauge caractérisée par leur frontière. Aucun quotient de jauge infini ni loi globale de transport du générateur n'est construit ici.

**Validation de P7 complet.** `lake -f lakefile.lean --wfail build MCDS.EDP079SpectralRealizationP7` : `Build completed successfully`, zéro `sorry`, axiomes standards uniquement (`propext`, `Classical.choice`, `Quot.sound`).

---

## P8 — Raccord au théorème maître SES (`EDP079MasterSESInstanceP8.lean`)

Formalisé dans [`EDP079MasterSESInstanceP8.lean`](./EDP079MasterSESInstanceP8.lean) :

* **Système spectral infini de l'EDP 079 (`edp079SpectralSystem`) :** Instanciation explicite de `SpectralEvolutionSystem` sur `Mode := ℕ × Bool` avec poids d'inertie $\rho$ sur `(k, true)` et poids de rigidité de flexion $\varepsilon \lambda_k$ sur `(k, false)`. Sous le poids $\psi(x) = x/2$ (`edp079HalfWeight`), `infSpectralQWeighted` coïncide exactement avec l'énergie mécanique quadratique infinie (`edp079_infSpectralQWeighted_eq_phase_energy`).
* **Énoncé faible/intégré (`WeakIntegralPDEMasterTheorem`) :** Le théorème associe le résultat ponctuel à une implication qui restitue l'inégalité déjà supposée dans `IsWeakIntegratedSpectralTrajectory`. Il ne dérive pas cette hypothèse pour la trajectoire P7.
* **Raccord P7–SES (`edp079_master_ses_instance`) :** Le théorème associe à une réalisation P7 fournie le théorème maître intégré générique. Il ne prouve pas une loi de transport de la trajectoire P7 pour le générateur infini `edp079SpectralSystem`.
  `edp079P7_phase_energy_ae` identifie par Parseval l'énergie quadratique du système
  spectral infini aux énergies cinétique et de flexion physiques presque partout,
  sans hypothèse de sommabilité supplémentaire. `edp079P7_ses_corrected_energy_inequality`
  établit le bilan intégré avec les corrections non quadratiques et de transport ;
  `edp079P7_full_integrated_energy_inequality` le formule en énergie totale et
  travail signé lorsque les densités non quadratiques sont intégrables. Cette
  intégrabilité suit d'une limite modale avec borne de courbure P4, et
  `edp079P9_full_ses_realization_of_energy_bound_on_interval` construit la
  réalisation correspondante sous borne énergétique et petitesse virielle.
  `edp079P9_full_ses_energy_realization_of_exact_smallness` la construit pour
  toute donnée de la complétion énergétique sous une condition explicite sur
  l'énergie exacte et l'énergie de la phase nulle, sans trajectoire ni borne de
  courbure externe. Si `P 0 = 0`, seul le contrôle de l'énergie exacte est requis.
  Pour `c = 0`, `edp079P9_full_ses_linear_energy_realization` ne nécessite aucune
  petitesse, même avec potentiel et transport non nuls.
  pour `c = κ = 0` et `P = 0`, `edp079P7_quadratic_integrated_ses` déduit
  directement la trajectoire intégrée SES. Ce n'est pas une loi de transport modale
  infinie : `edp079_weak_integrated_does_not_imply_pointwise_transport` donne un
  contre-exemple par modification à un instant. Il porte sur le bilan intégré
  seul, sans prétendre construire une réalisation P7.

---

## P9 — Instance biharmonique encastrée et non-vacuité (`EDP079ConcreteBiharmonicP9.lean`)

Formalisé dans [`EDP079ConcreteBiharmonicP9.lean`](./EDP079ConcreteBiharmonicP9.lean) :

* **Racines caractéristiques encastrées (`clampedDimlessRoot`, `clampedBeta`, `clampedEigenvalue`) :** La suite utilise la sélection alternée de `edp079P9Root` : l'indice `2m` est dans $\bigl(2\pi(m+1)-\tfrac{\pi}{2},\,2\pi(m+1)\bigr)$ et l'indice `2m+1` dans $\bigl(2\pi(m+1),\,2\pi(m+1)+\tfrac{\pi}{2}\bigr)$. `clampedCharFn_left_root_eq` et `clampedCharFn_right_root_eq` prouvent l'unicité dans chacun de ces intervalles. `clampedCharFn_positive_root_exhaustive` prouve que toute racine strictement positive de $\cosh(y)\cos(y)=1$ figure dans la suite ; `clampedBeta_exhaustive` en déduit l'exhaustion des nombres d'onde positifs. Chaque racine donne $\beta_k=y_k/L>0$ et $\lambda_k=\beta_k^4>0$. Cette exhaustion des racines ne prouve pas à elle seule que tous les vecteurs propres du résolvant satisfont l'ODE classique.
  `clamped_boundary_coefficients_classification` démontre aussi que toute combinaison non nulle des deux profils encastrés à gauche, satisfaisant les deux conditions à droite, utilise une racine de la suite et le coefficient modal correspondant.
  [`EDP079BiharmonicODEP9.lean`](./EDP079BiharmonicODEP9.lean) prouve l'unicité par Grönwall et classe les solutions classiques. [`EDP079SpectralClassificationP9.lean`](./EDP079SpectralClassificationP9.lean) prouve la régularité faible–classique, la classification des vecteurs propres, l'exhaustion des valeurs propres et `EDP079P4SpatialDensity`, sans hypothèse externe de densité.
* **Modes propres encastrés explicites (`clampedRawPhi`, `clampedPhi`) :**
  $$\psi_k(x) = \cosh(\beta_k x) - \cos(\beta_k x) - \sigma_k\bigl(\sinh(\beta_k x) - \sin(\beta_k x)\bigr), \qquad \sigma_k = \frac{\cosh y_k - \cos y_k}{\sinh y_k - \sin y_k},$$
  avec preuves formelles des 4 dérivées (`HasDerivAt` jusqu'à $\psi_k^{(4)} = \lambda_k \psi_k$), des 4 conditions aux limites encastrées $\psi_k(0) = \psi_k'(0) = \psi_k(L) = \psi_k'(L) = 0$, de la positivité stricte de $\int_0^L \psi_k^2\,dx$, de l'orthonormalité $L^2$ et de l'orthogonalité de courbure $\int_0^L \varphi_i''\varphi_j''\,dx = \lambda_i \delta_{ij}$ par intégration par parties quadruplée (`clampedPhi_stiffness_eq_eigenvalue_mass`, `clampedPhi_orthonormal`).
* **Complétude et certification :** `edp079P9_biharmonicCompleteness` démontre la complétude requise pour tout $L>0$. `edp079P9_end_to_end_without_completeness_assumption` suppose une réalisation P7 fournie. `edp079P9_spectral_realization_of_virial_smallness` construit cette réalisation et une solution faible à partir d'une suite de Galerkin préparée, de ses bornes et de la petitesse virielle, sans hypothèse de densité. La construction de cette suite reste une hypothèse.
  `edp079P9_spectral_realization_of_energy_bound` déduit les deux bornes de champs
  d'une seule borne d'énergie coercive ; la suite préparée et la borne restent supposées.
  `edp079P9_energy_bound_of_lyapunov` déduit une borne uniforme d'une borne initiale
  commune sous les hypothèses de Lyapunov ; `edp079P9_spectral_realization_of_initial_energy`
  l'applique à P9. Les trajectoires, la préparation des données et la petitesse
  virielle restent supposées ; la continuité des accélérations découle du système fini.
  `edp079P9_spectral_realization_of_initial_energy_gronwall` utilise une borne
  sur `[0,T]` sans les hypothèses additionnelles de Lyapunov, avec petitesse
  dépendant de `T`. Si `c = 0`, `edp079P9_spectral_realization_linear_bending`
  ne requiert aucune petitesse virielle, même avec potentiel et transport non nuls.
  `edp079P9_finite_time_trajectory_family` construit les trajectoires pour toute suite
  de phases initiales finies, avec résidu modal nul et borne d'énergie sur `[0,T]`,
  sous force `C¹` et potentiel positif.
  Les versions P3–P9 `..._on_interval` permettent d'utiliser ces trajectoires sans
  supposer l'équation sur tout `ℝ`. `edp079P9_realization_of_prepared_initial_phases`
  construit la solution et P7 à partir de phases finies dont les quatre champs
  convergent fortement et dont les énergies sont uniformément bornées, sous la
  petitesse virielle indiquée. `edp079P5_prepared_initial_energy_bounded` déduit
  une borne initiale uniforme de la préparation forte. Lorsque `c = 0`,
  `edp079P9_linear_prepared_phase_realization` ne suppose ni borne initiale
  distincte ni petitesse virielle. `edp079P9_regular_zero_velocity_prepared` construit
  des phases pour un déplacement encastré régulier et une vitesse nulle.
  `edp079P9_velocity_prepared` approche toute vitesse `L²`, et
  `edp079P9_linear_regular_realization` fournit la solution et P7 pour ces données
  lorsque `c = 0`. `edp079P9_energy_prepared` étend la préparation à toute la
  complétion énergétique et `edp079P9_linear_energy_realization` donne la
  réalisation correspondante sans petitesse lorsque `c = 0`.
  `edp079P9_quadratic_energy_ses_realization` fournit aussi la trajectoire SES
  faible intégrée pour toute donnée énergétique lorsque `c = κ = 0` et
  `P = Vprime = 0`. Pour `c ≥ 0`,
  `edp079P9_energy_realization_under_smallness` fournit une borne initiale finie
  dont la petitesse implique la réalisation.
  `edp079P9_energy_realization_of_exact_smallness` donne une condition explicite
  sur le maximum de l'énergie initiale exacte et de `L * P 0`, obtenue en mettant
  à zéro un nombre fini d'approximants. Si `P 0 = 0`,
  `edp079P9_energy_realization_zero_baseline` ne nécessite que la petitesse
  exprimée par l'énergie exacte.
* **Ordre des paramètres :** les raccords P8, P9 et unifié utilisent l'ordre effectif de P7 : `T ρ ν γ ε κ c Vprime P`.
* **Instance nulle :** `edp079P9_zero_data_realization` réalise le cas des données nulles si `Vprime 0 = 0`. Pour `c = 0`, `edp079P9_linear_energy_realization` donne séparément l'existence pour toute donnée énergétique admissible.
* **Complétion et espace faible :** `edp079P9_curvatureCompletion_iff_zero_moments` caractérise la complétion par l'annulation des moments d'ordre zéro et un. [`EDP079WeakSobolevP9.lean`](./EDP079WeakSobolevP9.lean) l'identifie aux triplets `L²` ayant des représentants continus encastrés et deux dérivées faibles contre les tests réguliers encastrés, avec équivalence quantitative des normes. [`EDP079DistributionalPrimitiveP9.lean`](./EDP079DistributionalPrimitiveP9.lean) construit les représentants absolument continus à partir des dérivées distributionnelles `L²` et établit l'unicité des traces. [`EDP079DistributionalSobolevP9.lean`](./EDP079DistributionalSobolevP9.lean) démontre avec `edp079P9_sobolevH02_iff_distributional_clamped` l'équivalence réciproque avec les triplets définis par les tests `C_c^∞(0,L)` et les traces nulles, sans supposer ces représentants.
* **Résolvant :** l'inclusion concrète est compacte ; `edp079P9_sobolevGreenSolution_weak` et `edp079P9_sobolevGreenSolution_unique` donnent l'existence et l'unicité variationnelles. L'opérateur `J J*` est compact et auto-adjoint. `edp079P9BiharmonicOperator` en est l'inverse sur son image dense. `edp079P9_biharmonicDomain_iff_classical_chain` caractérise exactement cette image par les représentants encastrés à trois dérivées classiques, dont la troisième est absolument continue avec dérivée `L²` ; son graphe est fermé et égal à son graphe adjoint. `edp079P9_biharmonicDomain_iff_distributional` identifie aussi ce domaine à la définition indépendante de `H⁴ ∩ H²₀` par quatre dérivées `L²` au sens des tests `C_c^∞` et traces encastrées ; `edp079P9_biharmonicOperator_eq_distributional` identifie l'opérateur à la quatrième dérivée distributionnelle.
* **Statut épistémologique (`Verrou E`) :** La chaîne `P0 → P9` démontre les implications sous leurs hypothèses, sans existence générale ni loi de transport infinie établie. Elle ne démontre pas à elle seule une physique effective du vide actif.

**Audit spectral ciblé.** Les modules P9 compilent avec `--wfail` ; leurs résultats finaux utilisent `propext`, `Classical.choice` et `Quot.sound`, sans `sorry`. Le build strict de toute la bibliothèque reste bloqué par des avertissements d'import préexistants dans `GeometrieEffectiveSystemesDissipatifs.lean` et `EDP079Unifie.lean`.

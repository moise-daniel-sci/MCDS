# Programme spectral et correspondance de l'EDP 079

Cette table accompagne [EDP079SpectralBridge.lean](EDP079SpectralBridge.lean).
L'EDP 079 est ici un cas d'étude et une réalisation candidate, pas la
définition du programme spectral tout entier.

### [RÉSULTAT CERTIFIÉ] Saturation intégrée et loi d'échelle quartique

[EDP079GalacticScalingP10.lean](./EDP079GalacticScalingP10.lean), importé
par [EDP079Unifie.lean](./EDP079Unifie.lean), formalise une borne de
l'intégrale
\[
\int u_x^2u_{xx}^2\,dx
\]
à partir d'une borne `E₀` de l'énergie mécanique spectrale et de `c>0`.
La définition réellement présente dans le dépôt est
`edp079SpectralIndurationEnergy = c/2 · ∫uₓ²uₓₓ²`, et non `c/6` :
Lean donne donc la borne plus forte `2 E₀ / c`, dont `6 E₀ / c` est une
conséquence. Ce contrôle est intégré ; il ne donne pas de borne ponctuelle
sur `uₓₓ` et n'exclut pas à lui seul des concentrations locales.

Le même module prouve conditionnellement l'identité algébrique
`α v⁴ = β M_b`, pour `α, β > 0`, `v, M_b ≥ 0`, puis la loi de changement
d'échelle `v(r M_b) = √(√r) v(M_b)` pour `r>0`. La racine quatrième est
représentée par `Real.sqrt (Real.sqrt ·)`. Ces théorèmes ne déduisent pas
l'équilibre quartique à partir de l'EDP, ne déterminent pas `α` ou `β` à
partir d'une source baryonique, et ne constituent pas une dérivation
astrophysique.

Sous une borne explicite `ε/2 ‖uₓₓ‖₂² ≤ E₀`, `ε,L>0`, le
représentant continu de pente encastrée est borné par
`√(2 L E₀/ε)` et Hölder 1/2 avec constante `√(2 E₀/ε)` ; ceci ne
contrôle pas ponctuellement la courbure.

### [RÉSULTAT CERTIFIÉ] Enveloppe algébrique de demi-puissance

Pour `W_amp(ν)=2ν/(1+ν²)`, le module prouve pour `ν>0` que
`0 ≤ W_amp ≤ 1` et que l'égalité à 1 équivaut à `ν=1`. Il établit
`W_amp ≥ 1/√2 ↔ √2−1 ≤ ν ≤ √2+1`, ainsi que les bornes des queues
`W_amp ≤ 2ν` et `W_amp ≤ 2/ν`. Il s'agit d'énoncés algébriques ;
ils ne démontrent pas de seuil astrophysique ni de compatibilité orbitale.

### [PISTE EXPLORATOIRE — MODÉLISATION COSMOLOGIQUE] Équilibre radial

Le simulateur
[mcds_galactic_rotation_sim.py](./mcds_galactic_rotation_sim.py) utilise
deux modes distincts. À `ν` fixé, le gain choisi est `W_amp²` et la
fermeture locale conduit à `v_flat⁴=(κ W_amp²)² G a₀ M_b`, donc à
l'exposant asymptotique `0,25`. Dans le nouveau mode
`ν_eff=√(g_bar/a₀)`, le gain est `W_amp(ν_eff)` et, pour `ν_c=1`,
`g_vac/g_bar=2κ/(1+g_bar/a₀)` : la correction à 1 UA vaut
`4,047×10⁻⁸` relativement, sans démonstration de compatibilité orbitale.
À faible accélération, ce rapport tend vers `2κ` et la vitesse décroît
asymptotiquement, sans plateau. Sur 15–50 kpc la pente du disque de
référence vaut `−0,5144`. Ces fermetures et l'identification de `a₀`
restent hypothétiques ; voir
[NOTE_THEORIQUE_MCDS_VIDE_ACTIF.md](../NOTE_THEORIQUE_MCDS_VIDE_ACTIF.md)
et la [figure d'échelle](./MCDS_Scale_Selection_300dpi.png).

Validation : `lake --wfail build` réussi sans avertissement (18 446
tâches), axiomes standards uniquement et aucun `sorry` actif ;
`python -m pytest -q MCDS` : 92 tests et 4 sous-tests réussis, avec un
avertissement externe `anyio`.

## Etat des jalons continus

### [RÉSULTAT CERTIFIÉ] Dimension spectrale finie

[EDP079SpectralDimensionP10.lean](./EDP079SpectralDimensionP10.lean),
importé par [EDP079Unifie.lean](./EDP079Unifie.lean), définit
`D_eff(E)=(∑Eᵢ)²/∑Eᵢ²` sur `Fin N`. Pour une somme strictement
positive, le dénominateur est positif et l'expression est invariante
par multiplication par un réel strictement positif. Si en outre les
énergies sont non négatives, `1 ≤ D_eff ≤ N`. Un mode actif donne
`D_eff=1` ; deux modes distincts d'énergies positives égales donnent
`D_eff=2`. La définition est totale, mais ces garanties supposent les
hypothèses indiquées. Aucun de ces résultats ne prouve l'apparition
d'une condensation ni une bifurcation de Hopf.

### [PISTE EXPLORATOIRE] Comparaison A/B à transport fort

Le balayage numérique documenté dans
[EDP_Universal_Law_Exploration.md](./EDP_Universal_Law_Exploration.md)
compare les deux familles sur cinq fractions de leurs fenêtres, avec
quatre et six modes et un contrôle de durée. Les dimensions et entropies
moyennes varient selon la viscosité et l'observable ; un plateau
universel n'est pas établi. Les exposants aux deux bords sont des
ajustements d'équilibrage harmonique, sans certification de stabilité
ni de limite EDP.

### Intégrabilité temporelle du dual d'accélération

[EDP079GalerkinAccelerationTimeP10.lean](./EDP079GalerkinAccelerationTimeP10.lean)
certifie, pour chaque dimension et sous la continuité de l'accélération
modale déjà exigée par les estimations d'énergie considérées, la
continuité de `t ↦ ρ · (⟨acc_N(t), ·⟩ ∘ J)` comme fonction à valeurs
dans le dual du complété de courbure. Le carré de sa norme est donc
intégrable sur tout intervalle de temps fini. Ce résultat ne suppose
pas l'ODE ni ne divise par `ρ`.

`edp079_galerkin_acceleration_curvature_dual_uniform_L2_virial`
obtient maintenant une borne de l'intégrale du carré de cette norme,
uniforme en `N`, en transférant le majorant dual de gradient viriel
préexistant vers le complété de courbure. Elle suppose les équations
modales, la continuité de l'accélération et de `Vprime`, les bornes
uniformes de courbure et de vitesse, `ρ,ν>0`, `γ≥0`, l'existence
du potentiel et la petitesse
`4|c|LU·edp079VirialA2Constant < ε`. La constante est construite à
partir du majorant viriel intégré et de la norme de la reconstruction
de pente ; le théorème l'énonce existentiellement. Le forçage potentiel
est conservé via les hypothèses du majorant existant.

Ce résultat conditionnel ne démontre ni les bornes d'énergie initiales
à partir des seules données, ni une borne sans petitesse virielle. Il ne
constitue pas encore l'intégration directe du majorant spatial de
`EDP079GalerkinForceDualP10.lean` et n'ouvre aucun passage à la limite.

### [RÉSULTAT CERTIFIÉ] Transfert d'énergie uniforme vers l'accélération

[EDP079GalerkinPotentialUniformP10.lean](./EDP079GalerkinPotentialUniformP10.lean),
importé par [EDP079Unifie.lean](./EDP079Unifie.lean), ajoute
`edp079_galerkin_acceleration_curvature_dual_uniform_L2_of_energy_bound`.
Son hypothèse d'énergie uniforme en temps et en dimension, combinée à
`P≥0`, `P'=-Vprime` avec `P` différentiable et `Vprime` continue, donne
les bornes uniformes des champs vitesse et courbure par
`edp079GalerkinEnergy_coercive_fields`. Ces bornes alimentent ensuite
le théorème d'accélération temporelle déjà certifié ; il reste soumis
à ses hypothèses exactes, notamment aux équations modales, à la
continuité de l'accélération et à
`4|c|L(2E₀/ε)·edp079VirialA2Constant < ε`.
La constante finale est existentielle et indépendante de `N`.

L'instance
`edp079_galerkin_quartic_induration_acceleration_uniform_L2` couvre
la Famille A avec `P=0` : l'énergie de dépôt conserve bien le terme
d'induration positif `c/2 ∫uₓ²uₓₓ²` pour `c≥0`. Elle suppose toutefois
explicitement une borne d'énergie uniforme ; elle ne la déduit pas de
données initiales. L'énoncé abstrait ne suppose pas de coercivité
supplémentaire du potentiel : la coercivité utilisée est celle déjà
prouvée pour l'énergie cinétique et de flexion, plus la non-négativité
des termes restants.

### [RÉSULTAT CERTIFIÉ] Potentiel et force faibles de la Famille B

[EDP079CubicBeamFamilyBP10.lean](./EDP079CubicBeamFamilyBP10.lean),
importé par [EDP079Unifie.lean](./EDP079Unifie.lean), définit sur le
complété de courbure
`V_B(u)=c/4·‖S u‖ₗ₂⁴`, où `S` est l'application pente déjà bornée par
`‖S u‖≤L‖u‖`. Le théorème
`edp079_cubic_beam_potentialB_nonneg` certifie `V_B(u)≥0` pour `c≥0`.
La forme
`edp079CubicBeamForcePairingB` est exactement la dérivée directionnelle
de `V_B` et représente
`c(∫uₓ²)(∫uₓφₓ)` via le produit scalaire `L²` des pentes.
Elle s'étend en une forme linéaire continue
`edp079CubicBeamForceB`; sa norme vérifie
`‖F_B(u)‖≤|c|L⁴‖u‖³`, sans norme `H⁴` ni constante de rang.

L'énergie propre B
`E_B=ρ/2‖v‖²+ε/2‖u‖²+V_B(u)` est également définie. En réutilisant
`edp079_nonnegative_potential_energy_controls_norms` de
`EDP079GalerkinPotentialUniformP10.lean`, le théorème
`edp079_cubic_beam_energyB_uniform_fields` transfère toute borne
uniforme de cette énergie vers les bornes uniformes des champs vitesse
et courbure. Cela certifie le transfert coercif énergétique, pas une
estimation d'accélération B.

**Mise à jour du statut :** le raccord Galerkin B a depuis été ajouté
dans ce même module : `edp079CubicBeamGalerkinModeResidualB` définit le
résidu, `edp079CubicBeamGalerkinSystemB` le système modal non forcé, et
`edp079_cubic_beam_galerkin_acceleration_weak_forceB` ainsi que
`edp079_cubic_beam_galerkin_acceleration_dual_boundB` certifient le
raccord projeté et la borne ponctuelle indépendante de `N`.
`edp079_cubic_beam_galerkin_energyB_hasDerivAt` dérive maintenant du
résidu modal l'équation faible testée par la vitesse : l'invariance de
la vitesse par le projecteur de masse fournit le terme cinétique, et le
pairing induration linéaire s'annule car le système B est non forcé.

**[RÉSULTAT CERTIFIÉ] Fermeture énergie–accélération de B.** Le lemme
`edp079_cubic_beam_transport_power_le_energyB` raffine la borne de
transport existante en
`|κ| |⟨Su,Jv⟩| ≤ K E_B`, avec
`K=|κ|‖S‖(1/ε+1/ρ)`. Sous `ρ,ε,ν>0`, `γ,c≥0` et une borne initiale
uniforme `E_B(0)≤Einit` avec `Einit≥0`, le théorème
`edp079_cubic_beam_energyB_uniform_bounds_from_initial_energy` déduit,
pour tout `N` et `t∈[0,T]`,
`E_B(t)≤E₀=Einit exp(KT)` et
`∫₀ᵀ‖S v_N‖²≤D=(Einit+KT E₀)/ν`. Le terme de transport n'est donc
pas supprimé : il intervient dans le taux explicite de Grönwall et dans
la constante de dissipation ; contrairement au relais de la Famille A,
aucune petitesse virielle n'est requise pour B. Enfin,
`edp079_cubic_beam_acceleration_curvature_dual_uniform_L2_from_initial_energy`
instancie la borne temporelle précédente avec ces constantes et donne
`B≤2T C₀²+2C₁²D`. L'énoncé requiert encore le résidu modal B sur
`[0,T]`, la continuité de l'accélération modale, les hypothèses de signe
ci-dessus et une borne uniforme des données initiales ; il ne prétend
pas couvrir un système forcé ni des données initiales non uniformes.
Les alias maître `edp079_unifie_familyA_acceleration_uniform_L2` et
`edp079_unifie_familyB_acceleration_uniform_L2` exposent les théorèmes
finaux A et B depuis `EDP079Unifie.lean`.

### Exploration : structure commune et limites des bilans

Piste à examiner, non loi universelle certifiée : combiner un bilan
modal, des transferts internes conservatifs, la dissipation et le
forçage. Dans [SpectralPairwiseTransfer.lean](./SpectralPairwiseTransfer.lean),
une somme modale finie nulle équivaut à l'existence d'un transfert
antisymétrique, mais ce transfert n'est pas unique à partir de trois
modes : un cycle peut modifier les arêtes sans changer les bilans.
L'exemple Burgers dans [SpectralBurgersTransfer.lean](./SpectralBurgersTransfer.lean)
montre cette ambiguïté même avec la règle des triades. Ce fait exclut
une identification unique des transferts physiques depuis les seuls
bilans, sans règle supplémentaire. Les résultats de
[SpectralDissipationInvariant.lean](./SpectralDissipationInvariant.lean)
utilisent quant à eux des poids coercifs, un trou spectral et une
condition de neutralité ; ils ne couvrent pas toutes les EDP.
Autre contre-exemple certifié : dans
[EDP079InfiniteSpectrumBridgeP10.lean](./EDP079InfiniteSpectrumBridgeP10.lean),
`edp079_small_residual_far_from_eigenvalue` construit un crayon
non normal à deux dimensions dont le résidu normalisé en zéro est
arbitrairement petit alors que son unique valeur propre est `1`.
Une loi ou un critère de stabilité fondé uniquement sur la distance
aux valeurs propres doit donc tenir compte de la non-normalité ; ce
résultat ne prétend pas résoudre le problème spectral de toutes les EDP.

**[PISTE EXPLORATOIRE]** Le balayage A/B près du seuil supérieur à
`N=6,8` et jusqu'à `T=24` est détaillé dans
[EDP_Universal_Law_Exploration.md](./EDP_Universal_Law_Exploration.md).
Le critère de stationnarité numérique est satisfait pour les deux
familles à la fraction `0,99` seulement ; les moyennes de `D_eff` y sont
proches de deux, mais l'entropie et les résolutions restent distinctes.
Cela ne certifie aucune limite asymptotique universelle.

### Force duale et accélération de Galerkin à temps fixé

[EDP079GalerkinForceDualP10.lean](./EDP079GalerkinForceDualP10.lean)
identifie la force faible physique sur les tests réguliers à la force
duale intrinsèque, puis, par linéarité, sa somme modale pondérée à
`F_dual(P_N φ)` pour tout test `φ` du complété. Sous l'ODE modale et
`Continuous Vprime`, l'identité certifiée est
`ρ⟨∂tt u_N,Jφ⟩ = −F_dual(P_N φ)`. La symétrie de masse déjà établie
donne aussi l'égalité avec le test projeté dans le membre de gauche.

La borne duale ponctuelle en découle par contraction de `P_N`, avec la
constante explicite de la force spatiale, indépendante de `N`, incluant
le terme de charge `‖J‖ ‖Vprime(u_N)‖₂` et l'induration cubique.
Elle concerne l'accélération pondérée par `ρ`, sans division par la masse,
et vaut aussi pour `N=0`. Aucun contrôle temporel de la charge, aucune
intégration Bochner et aucune extraction de sous-suite ne sont déduits.
Les étapes précédentes ci-dessous sont historiques lorsque leurs verrous
ont été levés par ce résultat.

### Raccord des coordonnées modales à l'accélération reconstruite

[EDP079GalerkinModalBridgeP10.lean](./EDP079GalerkinModalBridgeP10.lean)
certifie à temps fixé, pour tout test `φ` du complété de courbure et
`J` la reconstruction du déplacement :

- `edp079_galerkin_acceleration_coordinates_pairing` identifie
  `⟨∂tt u_N,Jφ⟩L²` à la somme des coefficients d'accélération multipliés
  par les moments `⟨Jφ,e_i⟩L²`.
- `edp079_galerkin_acceleration_projected_pairing` démontre exactement
  `⟨∂tt u_N,Jφ⟩L² = ⟨∂tt u_N,J(P_N φ)⟩L²`, en utilisant
  l'orthonormalité de masse et la symétrie de masse déjà certifiées.
- `edp079_galerkin_mode_residual_coordinates` identifie le résidu ODE
  modal à `ρ a_i″` plus la somme faible physique sans inertie.
  `edp079_galerkin_ode_acceleration_coordinates` en déduit, si tous les
  résidus modaux s'annulent et si `Vprime` est continue :
  `ρ⟨∂tt u_N,Jφ⟩L² = −∑ᵢ⟨Jφ,e_i⟩L² Fᵢ`, où `Fᵢ` est
  la somme faible physique complète sans inertie sur le mode `i`,
  avec flexion, viscosité, amortissement, transport, potentiel et
  induration. Le résultat vaut pour tout `N`, y compris `N=0`.

La continuité de `Vprime` est celle exigée par l'identification existante
du résidu physique, pas une hypothèse analytique supplémentaire. Aucune
division par `ρ` n'est nécessaire pour cette identité massique ; le
passage à l'accélération non pondérée demanderait `ρ ≠ 0`.
Le module est importé par [EDP079Unifie.lean](./EDP079Unifie.lean).

**Arrêt au garde-fou demandé.** La correspondance coordonnées/champ
reconstruit est établie, mais la somme `∑ᵢ⟨Jφ,e_i⟩ Fᵢ` n'est pas encore
identifiée dans ce module à
`edp079CurvatureWeakForceDual … (P_N φ)` ; il reste notamment à raccorder
les termes physiques, y compris le potentiel et l'induration, aux
représentants intrinsèques de
[EDP079WeakDualEstimateP10.lean](./EDP079WeakDualEstimateP10.lean).
La majoration duale ponctuelle indépendante de `N` et toute intégration
temporelle ne sont donc pas revendiquées dans cette passe.

Validation : `lake --wfail build` réussi (18 434 tâches), sans
avertissement ; les quatre nouveaux `#print axioms` ne relèvent que
`propext`, `Classical.choice`, `Quot.sound`. Aucun `sorry`, `admit`,
`sorryAx` ou `axiom` actif dans les 128 fichiers Lean de `MCDS` et
`src`. `python -m pytest -q MCDS` : 55 tests et 4 sous-tests réussis ;
un avertissement externe préexistant du plugin `anyio`. Import maître,
UTF-8 sans BOM et `git diff --check` vérifiés ; aucun commit ni push.

### Auto-adjonction du projecteur sur le complété de courbure

[EDP079GalerkinH02AdjointP10.lean](./EDP079GalerkinH02AdjointP10.lean)
ferme le lemme d'adjonction manquant du projecteur physique `P_N` :
`edp079_galerkin_h02_projection_isSymmetric` certifie
`⟨P_N z,w⟩H = ⟨z,P_N w⟩H`, et
`edp079_galerkin_h02_projection_adjoint_eq` certifie exactement
`P_N.adjoint = P_N` sur **tout** le complété de courbure.
Ces résultats valent pour tout `N`, y compris `N=0`.

Le raccord réutilise l'identité propre biharmonique faible régulière
de [EDP079SpectralFractionH1.lean](./EDP079SpectralFractionH1.lean).
`edp079_galerkin_mode_curvature_inner` la prolonge par densité du cœur :
`⟨e_i″,z⟩H = λ_i⟨e_i,Jz⟩L²`. La symétrie de la somme modale
en découle directement. Aucune hypothèse de petitesse, de densité
spectrale globale ou de signe supplémentaire n'est introduite.

**Les deux accouplements sont distingués.**
`edp079_galerkin_h02_projection_mass_symmetric` certifie aussi
`⟨J P_N z,Jw⟩L² = ⟨Jz,J P_N w⟩L²`, où `J` reconstruit le
déplacement. C'est l'identité d'adjonction pertinente pour l'accélération
physique ; elle n'est pas confondue avec le produit scalaire de courbure.
Le module est importé par [EDP079Unifie.lean](./EDP079Unifie.lean).

**Arrêt au garde-fou de la passe ponctuelle.** Seul ce bloc d'adjonction
est fermé. La majoration duale ponctuelle de `∂tt u_N` n'est pas encore
revendiquée : reste à identifier, depuis les équations modales,
`ρ⟨∂tt u_N,Jφ⟩L² = −F_N(P_N φ)` sur tous les tests du complété,
puis à appliquer la contraction et la borne duale spatiale.
La constante devra conserver le facteur de masse `|ρ|⁻¹` pour `ρ≠0`
et le terme de charge `‖J‖‖f‖` déjà présent dans
[EDP079WeakDualEstimateP10.lean](./EDP079WeakDualEstimateP10.lean) ;
on ne peut les supprimer sans un contrôle déjà certifié.
Aucune intégration temporelle Bochner ni extraction de sous-suite
n'est entreprise.

Validation de cette marche : `lake --wfail build` réussi (18 432 tâches),
sans avertissement ; les quatre nouveaux `#print axioms` ne relèvent que
`propext`, `Classical.choice` et `Quot.sound`. Aucun `sorry`, `admit`,
`sorryAx` ou `axiom` actif dans les 127 fichiers Lean de `MCDS` et `src`.
`python -m pytest -q MCDS` : 55 tests et 4 sous-tests réussis, avec
l'avertissement externe préexistant du plugin `anyio`. UTF-8 sans BOM,
import maître et `git diff --check` vérifiés ; aucun commit ni push.

### Projection modale bornée sur le complété de courbure

[EDP079GalerkinH02ProjectionP10.lean](./EDP079GalerkinH02ProjectionP10.lean)
réalise la projection physique de masse `P_N` comme application linéaire
continue du complété de courbure `H` dans lui-même. Ses coefficients sont
les moments `⟨Jz,e_i⟩L²`, où `J` est la reconstruction du déplacement ;
la sortie est la somme des courbures modales correspondantes.
`edp079_galerkin_h02_projection_regular` identifie exactement cette
application avec les coefficients de projection `L²` déjà utilisés par
Galerkin, sur chaque test régulier encastré.

`edp079_galerkin_h02_projection_norm_le` et
`edp079_galerkin_h02_projection_opNorm_le` certifient
`‖P_N z‖H ≤ ‖z‖H` et `‖P_N‖H→H ≤ 1`, pour tout `N`, y compris
`N=0`. La norme est **la norme de courbure du complété**, et non une
nouvelle instance de norme Sobolev avec traces. La contraction régulière
préexistante de
[EDP079SpectralFractionH1.lean](./EDP079SpectralFractionH1.lean)
est prolongée par densité du cœur ; son lemme de densité déjà prouvé dans
[EDP079H02CurvatureP9.lean](./EDP079H02CurvatureP9.lean) est rendu public.
Aucune hypothèse de petitesse, de densité spectrale globale ou de signe
sur les coefficients de l'EDP n'est ajoutée à cette borne de projecteur.
Le module est importé par [EDP079Unifie.lean](./EDP079Unifie.lean).

**Arrêt au garde-fou de la passe temporelle.** Cette marche ferme
uniquement la continuité uniforme du projecteur dans l'espace utilisé
par la borne duale sans `H⁴`. Elle ne certifie pas encore
`∫₀ᵀ‖∂tt u_N‖H⁻²² ≤ C(T,E₀,…)` à partir de cette borne spatiale.
Le raccord restant consiste à identifier sur tous les tests du complété
l'accélération modale massique avec la force faible composée avec `P_N`,
puis à intégrer son majorant, en conservant le facteur de masse `ρ⁻¹`,
la mesurabilité et le contrôle temporel de la charge `f` (ou du potentiel
`Vprime`). Le bilan énergétique signé seul ne doit pas être présenté
comme une borne coercive uniforme déjà dérivée de `E₀` pour des
coefficients ou potentiels arbitraires.

Les majorants temporels préexistants de
[EDP079GalerkinDualProjectionP9.lean](./EDP079GalerkinDualProjectionP9.lean)
restent valides dans leur régime viriel explicitement conditionnel,
notamment `4|c|LU·edp079VirialA2Constant < ε`. Ils ne constituent pas
le raccord demandé entre la borne duale de courbure et le bilan
énergétique. Aucune extraction de
sous-suite ni identification de limite non linéaire n'est entreprise.

Validation de cette marche : `lake --wfail build` réussi (18 430 tâches),
sans avertissement ; tous les nouveaux `#print axioms` et le lemme de
densité exposé ne relèvent que `propext`, `Classical.choice` et `Quot.sound`.
L'audit de 126 fichiers Lean dans `MCDS` et `src` ne trouve aucun
`sorry`, `admit`, `sorryAx` ou `axiom` actif. `python -m pytest -q MCDS` :
55 tests et 4 sous-tests réussis ; un avertissement externe du plugin
`anyio` signale une API pytest dépréciée. Les cinq fichiers concernés
sont UTF-8 sans BOM ; l'import maître et `git diff --check` sont validés.

### Bilan énergétique décalé du graphe d'ordre deux

[EDP079ShiftedDissipativityP10.lean](./EDP079ShiftedDissipativityP10.lean)
certifie l'identité exacte, pour `(x,q)` dans le graphe réel et `v=q.1` :
`K₀(v,u)+ρ⟨q.2,x.2⟩ = −κ⟨uₓ,x.2⟩−ν‖vₓ‖²−γ‖x.2‖²`.
Sous les hypothèses coercives existantes, `ρ>0`, `γ≥0` et `ν≥0`,
la partie réelle sur les deux composantes est majorée par `ω E`, avec
`E=K₀(u,u)+ρ‖x.2‖²` sommé sur les deux composantes et
`ω=|κ| L ((ε−3cP²)⁻¹+ρ⁻¹) ≥ 0`. Cette borne explicite dépend donc
aussi de `L`, `ρ`, `c` et `P`, et ne justifie pas une constante
dépendant uniquement de `κ`, `ε` et `γ`. Les hypothèses de signe
utilisées sont celles du crayon réel coercif déjà certifié ; elles ne
suivent pas de la définition du graphe pour des coefficients arbitraires.

**Borne a priori réelle désormais certifiée.** Le même module définit la
forme bilinéaire symétrique
`B(U,V)=K₀(u,φ)+ρ⟨v,ψ⟩` et sa norme
`‖U‖E=√B(U,U)`, distincte de la norme maximum préexistante sur le
produit. Positivité, séparation de zéro, homogénéité, inégalité triangulaire
et Cauchy–Schwarz sont prouvées sous les seules hypothèses coercives et
`ρ>0` déjà utilisées. Aucune instance de norme existante n'est remplacée.

`edp079_phase_energy_residual_identity` identifie exactement
`B(λU−q,U)=λE(U)−B(q,U)` pour la sortie `q=AU` du graphe.
`edp079_transport_phase_real_resolvent_energy_bound` en déduit
`(λ−ω)‖U‖E≤‖λU−q‖E` pour tout paramètre réel `λ` ; cette
borne est coercive pour `λ>ω`. La stabilité du graphe par soustraction
et la séparation de zéro donnent
`edp079_transport_phase_real_resolvent_injective` : deux états du domaine
avec le même résidu réel sont égaux.

Le raccord énergétique réel est donc fermé sans hypothèse analytique
supplémentaire. Cette estimation seule ne prouve pas la surjectivité ;
le raccord de Fredholm ci-dessous fournit désormais cette conséquence.

Validation de cette marche : `lake --wfail build` réussi (18 428 tâches),
sans avertissement ; les nouveaux `#print axioms` ne relèvent que
`propext`, `Classical.choice` et `Quot.sound`. Aucun `sorry` actif dans
les fichiers Lean de `MCDS` et `src`. `python -m pytest -q MCDS` :
55 tests réussis et 4 sous-tests, avec un avertissement externe du plugin
`anyio` concernant une API pytest dépréciée.

### Surjectivité réelle au-dessus du décalage par Fredholm

Dans [EDP079ShiftedDissipativityP10.lean](./EDP079ShiftedDissipativityP10.lean),
`edp079_transport_phase_real_eigenpair_zero` applique le noyau trivial
réel à chacune des deux composantes de la représentation complexe au
paramètre `(λ,0)`. Aucun lemme de plongement analytique supplémentaire
n'est nécessaire : les équations existantes se réduisent directement
aux deux graphes réels lorsque la partie imaginaire du paramètre est nulle.

Sous exactement les hypothèses coercives et de signe de la borne
énergétique précédente, pour tout `λ>ω`, la branche propre de
`edp079_complex_phase_fredholm_alternative` est donc impossible.
`edp079_transport_phase_real_pencil_bijective` certifie la bijectivité
du crayon réel–imaginaire `I+λB`, où `B=(−A)⁻¹`.
`edp079TransportPhaseRealResolvent` est l'application linéaire continue
obtenue en appliquant la résolvante de ce crayon au forçage `(f,0)`,
puis en prenant la composante réelle.

`edp079_transport_phase_real_resolvent_solves` et
`edp079_transport_phase_real_resolvent_unique` prouvent que tout forçage
réel `f` admet exactement un état `U` du domaine tel que
`(U,λU−f)` appartienne au graphe : `(λI−A)` est ainsi surjectif
et bijectif sur son domaine réel exact. Le théorème
`edp079_transport_phase_real_resolvent_left_inverse` certifie également
`Rλ(λU−AU)=U` sur ce domaine.

Enfin, `edp079_transport_phase_real_resolvent_inverse_energy_bound`
donne, pour **tout** `f`,
`‖Rλ f‖E≤(λ−ω)⁻¹‖f‖E`, soit la borne opératorielle
énergétique `‖Rλ‖E≤(λ−ω)⁻¹`. L'énoncé Lean utilise directement
la norme énergétique déjà certifiée, pas la norme opératorielle de
l'instance de produit préexistante. Aucune nouvelle hypothèse analytique,
aucun théorème de génération de semi-groupe ni extension au modèle
d'ordre quatre n'intervient dans ce raccord.

Validation du raccord Fredholm : `lake --wfail build` réussi sans
avertissement (18 428 tâches), axiomes standards uniquement pour tous
les nouveaux résultats, aucun `sorry` actif dans `MCDS` et `src`.
Les tests Python restent à 55 réussites et 4 sous-tests, avec le seul
avertissement externe `anyio` déjà signalé ci-dessus.

### Spectre complexe : graphe exact et alternative de Fredholm

**A. Certifié sous Lean.** [EDP079ComplexPhaseP10.lean](./EDP079ComplexPhaseP10.lean)
travaille sur `H × L²` et représente les parties réelle et imaginaire
d'un état complexe par deux états réels. Le graphe impose que la vitesse
soit un relèvement dans `H` et que l'accélération satisfasse l'équation
faible ; le terme visqueux est `ν⟨vₓ,φₓ⟩`, donc d'ordre **deux**, et
non `ν⟨vₓₓ,φₓₓ⟩`. Pour `ρ ≠ 0`, le graphe est univoque.

La notation du module existant est `B = (−A)⁻¹`, et non `A⁻¹`.
Lean prouve que `range B = D(A)` au sens de ce graphe, ainsi que
l'injectivité de `B` lorsque `ρ ≠ 0`. Avec `T₀ = −B = A⁻¹`,
la factorisation sur le domaine s'écrit
`λI − A = −A(I − λT₀) = −A(I + λB)`.
L'égalité est formalisée sous forme d'équivalence des deux équations
réelles, y compris pour un forçage quelconque ; elle n'applique pas `A`
hors de son domaine.

Pour tous `a,b,ν ∈ ℝ` et sous les hypothèses structurelles de coercivité,
la partie non identitaire du crayon réel–imaginaire associé à
`λ=a+ib` est compacte. L'alternative de Fredholm certifiée donne soit
une paire propre non nulle, soit la bijectivité du crayon borné et
l'unique solution de l'équation faible pour tout forçage. Dans ce second
cas, une application résolvante linéaire continue explicite est construite
et prouvée compacte. L'espace propre réel–imaginaire est de dimension
finie sur `ℝ`, donc la multiplicité **géométrique** est finie.

Pour un opérateur compact réel `T` sur un espace de Banach, Lean prouve
maintenant qu'il existe `N ≥ 1` tel que les noyaux successifs de `I−T`
se stabilisent et que leur réunion est exactement `ker (I−T)^N`, de
dimension finie. Ce résultat est appliqué au crayon réel–imaginaire de
l'EDP 079. De plus, le crayon induit sur le quotient par ce noyau
stabilisé est bijectif ; la preuve utilise la compacité descendue au
quotient. Le crayon a une image fermée, il est Fredholm et son indice
est nul : les dimensions réelles de son noyau et de son conoyau sont
égales et finies. Les chaînes généralisées du graphe sont raccordées aux
noyaux itérés du crayon : l'espace réel engendré par leurs extrémités
est de dimension finie.

Pour un opérateur compact sur un espace de Banach complexe abstrait, Lean
démontre que toute suite injective de valeurs propres tend vers zéro et
que tout point spectral non nul et ses paramètres inverses sont isolés.
La complexification concrète est construite comme l'espace de Banach
`ℂ →L[ℝ] (H × L²)`, avec action complexe par précomposition. L'encodage des
paires réel–imaginaire est bijectif ; le prolongement de l'inverse
compact reste compact et les paires propres fournissent des valeurs
spectrales réciproques. Lean démontre ainsi que les paramètres où le
crayon faible n'est pas bijectif sont des valeurs propres isolées, sans
point d'accumulation fini, pour tout `ν ∈ ℝ` sous coercivité. Un
voisinage de zéro ne contient aucune valeur propre. L'espace complexe
engendré par les extrémités des chaînes de Jordan du graphe est de
dimension finie : c'est la finitude algébrique certifiée pour cette
réalisation faible.

**B. Portée et limites.** Le spectre considéré est celui défini par la
non-bijectivité du crayon faible réel–imaginaire ; l'identification
séparée avec un générateur de semi-groupe et un domaine différentiel fort,
notamment la densité de ce domaine, reste à établir. La localisation des
valeurs propres critiques à `κ=6500` n'est pas certifiée. L'existence faible
globale non linéaire sans petitesse reste un verrou distinct.

Un amortissement d'ordre quatre est un modèle différent. Par exemple,
dans un modèle diagonal de flexion constante avec `ρ,ε,ν>0` et fréquences
biharmoniques `mₙ→∞`, les racines de
`ρλ² + νmₙλ + εmₙ = 0` ont une branche tendant vers `−ε/ν` ;
ce calcul classique ne s'applique pas au terme de pente actuellement
formalisé et n'est pas ici une certification Lean de cet autre modèle.

### Transport réel : résolvante faible et crayon réel

**A. Théorèmes Lean.** [EDP079TransportResolventP10.lean](./EDP079TransportResolventP10.lean)
travaille sur le complété de courbure `H`, avec les applications déplacement
`J:H→L²` et pente `S:H→L²`. Il établit l'identité antisymétrique
`⟨Sz,Jy⟩=−⟨Jz,Sy⟩`. Pour la forme flexion–induration coercive `B₀`,
la forme `Bκ(z,y)=B₀(z,y)+κ⟨Sz,Jy⟩` conserve donc exactement la même
constante de coercivité pour tout `κ ∈ ℝ`.

Le relèvement `A₀=B₀⁻¹J* : L²→H` est compact ; il ne suffit pas
d'invoquer la compacité de `R₀=JA₀`, car la dérivation n'est pas bornée
sur `L²`. Lean démontre cette compacité du relèvement par l'estimation
d'énergie et la compacité de `R₀`. Il en déduit que `T₀=κSA₀` est
compact, ainsi que l'extension duale `J B₀⁻¹ (−κS*)` de `R₀κ∂ₓ`.
La résolvante faible spatiale `Rκ=JBκ⁻¹J*` est compacte et vérifie
`‖Rκ f‖₂≤‖J‖²‖f‖₂/(ε−3cP²)`. Avec `Tκ=κSBκ⁻¹J*`, Lean vérifie
les deux identités inverses `(I−Tκ)(I+T₀)=I=(I+T₀)(I−Tκ)` et la
formule `Rκ=R₀(I−Tκ)`. Ces résultats valent pour **tout κ réel**, sans
petitesse et sans valeurs critiques pour ce problème elliptique à zéro.
Ils sont instanciés pour `u₀=x²(1−x)²`, `L=1`, `ε=13`, `c=1`.

Le crayon faible réel à viscosité de gradient
`Bκ + sν⟨S·,S·⟩ + (sγ+s²ρ)⟨J·,J·⟩` est coercif pour `s,ν,γ,ρ≥0`.
Son inverse spatial faible est compact et son noyau est nul. Cela exclut
les modes **réels** `s≥0` pour ce crayon sous les hypothèses indiquées ;
cela n'exclut pas les modes complexes instables.

Le graphe faible de la dynamique sur `H×L²` est défini avec vitesse
relevée dans `H` et accélération faible ; il est univoque si `ρ≠0`.
Lean construit une application linéaire continue qui donne l'unique
solution de `−A x=f` pour tout `f`, donc l'inverse en zéro de ce graphe.
La pente possède une réalisation linéaire continue dans un graphe
`L²×L²` : sa dérivée distributionnelle est la courbure et ses traces
aux deux extrémités sont nulles. Ce graphe est un sous-espace de
`H₀¹`, pas nécessairement tout `H₀¹`. Les représentants de pente des
boules bornées de `H` sont uniformément bornés et demi-Hölderiens ;
Arzelà–Ascoli donne la compacité de `S:H→L²`.
L'inverse en zéro est donc compact pour **tout `ν ∈ ℝ`**, sans hypothèse
supplémentaire sur `ν`, sous les hypothèses de coercivité du fond déjà
indiquées.

**B. Limites ouvertes.** La discrétion spectrale faible et la finitude des
chaînes sont certifiées ci-dessus. L'identification
du complété à l'espace usuel à traces et celle du domaine différentiel
fort restent également séparées. La fenêtre réentrante numérique ne
prouve pas l'existence ni le franchissement d'une valeur propre de
l'opérateur infini ; l'identification à un générateur de semi-groupe
reste séparée. La source et les paramètres
doivent être identifiés avant de transférer l'instance polynomiale aux
calculs numériques à `κ=6500`.

### Nouveaux résultats : dual, résolvante et Gram

**A. Théorèmes Lean.** Dans le complété de courbure `H` déjà construit
(son identification au `H₀²` usuel reste séparée),
`edp079_curvature_induration_force_norm_le` construit le fonctionnel
d'induration et établit `‖F_c(u)‖H* ≤ 2|c|L‖u‖H³`, sans `H⁴` ni
constante dépendant du rang. `edp079_curvature_weak_force_dual_norm`
ajoute flexion, transport, amortissement et charge `f`. Avec les
applications bornées `J:H→L²` (déplacement) et `S:H→L²` (pente), sa
majoration est

```text
‖F‖H* ≤ |ε|‖u‖H + |ν|‖S‖‖vₓ‖₂ + |γ|‖J‖‖v‖₂
       + |κ|‖S‖‖J‖‖u‖H + ‖J‖‖f‖₂ + 2|c|L‖u‖H³.
```

Le modèle effectivement formalisé utilise `ν∫vₓφₓ`, et non
`ν∫vₓₓφₓₓ`. La borne est spatiale : il reste à identifier la
projection Galerkin et l'accélération à ce fonctionnel, puis à établir
les hypothèses temporelles, notamment sur `vₓ` et `f`.

`edp079CoerciveSpatialResolvent` réalise, pour une forme bilinéaire
bornée coercive **fournie en hypothèse**, `J B⁻¹ J*` par Lax–Milgram.
Lean certifie l'équation variationnelle, la compacité de cet opérateur
sur le `L²` spatial et la borne `‖R f‖₂ ≤ ‖J‖²‖f‖₂/α` si la forme est
coercive avec constante `α` en norme de courbure. La forme de flexion
pure `c=0` est construite et coercive.

`EDP079TangentResolventP10.lean` construit également sur le complété la
forme bornée flexion–induration, pour des pente et courbure de fond
`p,w ∈ L∞`, par le carré `w S z + 2 p z`. Lean identifie sa
polarisation à l'intégrale de la hessienne faible et prouve sa
coercivité avec constante `ε−3cP²` lorsque `c≥0`, `‖p‖∞≤P` et
`3cP²<ε`. La résolvante spatiale correspondante est compacte et vérifie
`‖R f‖₂≤‖J‖²‖f‖₂/(ε−3cP²)`. Pour le fond forcé
`u₀=x²(1−x)²`, `L=1`, `ε=13`, `c=1`, la borne certifiée `P=2`
donne la constante de courbure `1`. L'identification au domaine
différentiel fort reste à établir. Cette forme exclut le transport, le
potentiel et l'amortissement ; elle ne certifie pas le spectre du
crayon dynamique complet.

`EDP079GramAmbiguityP10.lean` certifie qu'une même forme quartique
positive peut posséder une Gram indéfinie : une direction négative de
la Gram peut violer la contrainte `zᵢⱼ=aᵢaⱼ` et ne constitue donc pas
un contre-exemple modal.

**B. Numérique, non certifié.** Une représentation symétrique choisie du
flux demi-spectral dans les monômes quadratiques normalisés par la
courbure est calculée par `edp079_biharmonic_virial_search.py
--gram-diagnostic`. Le fichier `edp079_half_spectral_gram_results.json`
contient les valeurs propres numériques. Les signatures observées
`(positives, négatives, nulles)` sont `(1,2,0)`, `(3,3,0)`,
`(4,6,0)` et `(10,11,0)` pour `N=2,3,4,6`. Les valeurs propres
concordent entre quadratures d'ordre 100 et 160 à `2,2·10⁻¹⁴` près au
maximum. Ce n'est pas une signature exacte ni un certificat
d'intervalle, et les Gram ne sont pas uniques ; leurs vecteurs négatifs
ne prouvent pas que le flux est négatif sur les vecteurs modaux.
Les minima trouvés par recherche locale ne sont pas des minima globaux.

**C. Existence faible.** La borne duale spatiale nouvelle ne prouve ni
l'estimation `L²` temporelle de l'accélération ni les hypothèses
d'Aubin–Lions. Une compacité forte de la seule pente ne suffit pas en
général pour identifier le carré de la courbure faible dans le terme
non linéaire : une récupération forte, une structure supplémentaire ou
un contrôle du défaut reste nécessaire. Le théorème d'existence
existant conserve ses hypothèses explicites, notamment la petitesse
virielle ; aucune existence globale inconditionnelle n'est revendiquée.

| Jalon | Certifie actuellement | Reste ouvert |
|---|---|---|
| Régularité elliptique et spectre | Une inégalité de norme de graphe \(H^4\) pour des profils lisses encastrés, une croissance d'ordre quatre des valeurs propres biharmoniques et des estimations de queue duale finies sous hypothèses explicites. | L'estimation de la quatrième dérivée à partir de l'équation propre tangentielle, l'identification du résidu avec l'opérateur continu et une borne de résolvante/séparation spectrale uniforme. La petitesse du résidu seule ne donne pas une localisation spectrale pour un opérateur non normal. |
| Flux viriel multimodal | Pour un test \(a u\), l'identité exacte est \(2ca\int (u_xu_{xx})^2\). Sur le monôme quadratique \(z=u_xu_{xx}\), la matrice de Gram est \(M=[2ca]\) : signature \((+)\) si \(ca>0\), nulle si \(ca=0\), négative si \(ca<0\). Le cas physique \(c,a\ge0\) est donc SOS. | Le test demi-spectral \(A^{1/2}u\) n'est généralement pas \(a u\). Il dépend globalement des coefficients modaux ; l'identité précédente ne donne ni matrice de Gram locale fixe sur \((u_x,u_{xx},u_{xxx})\), ni signe pour le flux demi-spectral multimodal. |
| Générateur et existence faible | L'énergie Galerkin contient le terme quartique positif \(c\int u_x^2u_{xx}^2/2\) si \(c\ge0\), et l'identité énergétique pondérée est formalisée à dimension finie. Des théorèmes de limite Galerkin et d'existence faible sont prouvés sous hypothèses explicites de trajectoires, petitesse virielle, bornes uniformes, compacité et densité des tests. | La fermeture d'une estimation uniforme \(H_0^2\) sous le travail du transport et du potentiel, la borne de \(\partial_t v_N\) dans \(L^2(0,T;H^{-2})\) à partir de seules bornes \(H_0^2\) et \(L^2\), puis le passage à la limite sans petitesse virielle restent à démontrer. |
| Résolvante compacte | La forme faible avec transport réel arbitraire, sa résolvante spatiale et le crayon faible réel pour `s≥0` sont certifiés sous coercivité ; la pente est compacte et l'inverse de phase en zéro est compact pour tout `ν ∈ ℝ`. | Raccorder le complété et le domaine différentiel fort aux espaces usuels, puis la complexification et la théorie spectrale du générateur. Son spectre dynamique complet n'est pas encore certifié. |

L'import de ces certificats dans `EDP079Unifie.lean` ne change pas leur
portée logique : aucun des points encore ouverts n'est affirmé comme un
théorème de l'opérateur continu complet.

## Bilan des trois verrous : extension et limites

### A. Théorèmes Lean

Dans [EDP079TwoModeVirialP10.lean](./EDP079TwoModeVirialP10.lean),
pour `φ₁=x²(1−x)²`, `φ₂=(2x−1)φ₁`, `u=aφ₁+bφ₂` et le test
`ψ=h₁aφ₁+h₂bφ₂`, l'intégrale exacte du flux d'induration vaut

```text
(16/15015)(13a⁴h₁ + 12a²b²h₁ + 12a²b²h₂ + 3b⁴h₂).
```

Elle est positive ou nulle pour `h₁,h₂≥0`, sans restriction sur les
amplitudes. En particulier, les matrices de masse et de flexion sont
diagonales dans cet espace de Ritz, donc son test demi-spectral appartient
à cette famille. Ce résultat **ne traite pas** les mélanges de trois modes
ou plus, ni tous les sous-espaces des vrais modes biharmoniques.
Le même module certifie aussi `edp079_sqrt_residual_bound`,
`edp079_finite_sqrt_virial_transfer` et `edp079_finite_trace_virial_transfer` :
sous leurs hypothèses explicites, ils transfèrent une borne de résidu ou
de somme de résidus carrés à un accouplement viriel fini. Le raccord de
ces hypothèses au certificat Hermite ci-dessous n'est pas encore formalisé.

Dans [EDP079PolynomialVirialWitnessP10.lean](./EDP079PolynomialVirialWitnessP10.lean),
Lean certifie les traces encastrées de deux polynômes rationnels explicites
`U` et `V`, ainsi que l'accouplement d'induration strictement négatif
`∫(U′U″²V′+U′²U″V″) = −4052850555889930772584/9495552579437925`.
Il vérifie que les trois fonctions polynomiales explicites sont encastrées
et indépendantes et que `V/1000` appartient à leur espace de Ritz avec les
coordonnées `(88,607 ; 416,109 ; 467,057)` du certificat compact ci-dessous.
Il certifie aussi `∫U²=369019/5624190<(13/50)²` et
`∫(U″)²=3767668/74613`.
Le test `V` est une approximation rationnelle : son identité avec le test
demi-spectral Ritz n'est pas démontrée. Cette seule négativité ne certifie
donc pas le signe du flux demi-spectral.

Dans [EDP079CompactRitzCertificateP10.lean](./EDP079CompactRitzCertificateP10.lean),
Lean vérifie pour des matrices rationnelles explicites `MA=K`, l'inverse de
`M`, `B=p(A)`, les coordonnées de `Be₁`, la borne de trace
`tr((A−B²)²)<4`, la borne duale de force et la marge négative de
l'intégrale physique. Il démontre aussi que les formes réelles de `M`,
`K` et `M(B−I)` sont strictement positives sur les vecteurs non nuls. Ces vérifications
portent sur les matrices rationnelles données : l'identification Lean de
toutes leurs entrées aux intégrales, ainsi que l'application du théorème
spectral à la vraie racine carrée Ritz, restent ouvertes.
La première coordonnée du vecteur de force est toutefois raccordée
exactement à son intégrale physique ; la masse et la flexion du premier
profil le sont aussi dans le module de témoin polynomial.
Le lemme `edp079_finite_l2_sqrt_virial_transfer` démontre en outre le
transfert spectral fini avec la marge `G·U·δ`, sans le facteur de dimension
de la borne antérieure ; il suppose explicitement une base propre commune.
`edp079_compact_conditional_spectral_negative` combine cette marge avec
l'intégrale négative et conclut au signe strict, **sous les hypothèses
explicites** reliant les coordonnées spectrales aux données du certificat.

Dans [EDP079ClampedGraphP10.lean](./EDP079ClampedGraphP10.lean), pour
des profils réels suffisamment lisses encastrés sur `[0,1]`, Lean démontre
par Rolle un zéro de `u‴`, puis `‖u‴‖₂≤‖u⁗‖₂` sous forme d'intégrales
de carrés. Il en déduit la borne de graphe
`‖u‖H⁴²≤3‖u″‖₂²+2‖u⁗‖₂²`. Elle ne majore pas encore `‖u⁗‖₂`
par la seule courbure.
`edp079_absorbed_graph_dual_tail`, dans
[EDP079InfiniteSpectrumBridgeP10.lean](./EDP079InfiniteSpectrumBridgeP10.lean),
formalise une absorption scalaire et une queue duale **finie**, sous ses
hypothèses explicites. `edp079_projected_graph_bound` déduit la majoration
de graphe de l'équation projetée pour une projection contractante complexe ;
`edp079_projected_absorbed_dual_tail` la raccorde à cette queue finie.
Ils ne construisent ni la projection physique ni le résidu infini.

### B. Calcul elliptique et diagnostics numériques

Pour les coefficients physiques de la section suivante, un calcul
analytique extérieur à Lean donne, pour un mode Galerkin biharmonique et
les projections et normes supposées justifiées,

```text
K = |λ|² + (1+ν)|λ| + |κ| + 156
13‖u⁗‖₂ ≤ ‖B(λ)u‖₂ ≤ (17/4)‖u⁗‖₂ + K‖u″‖₂
‖u⁗‖₂ ≤ (4/35)K‖u″‖₂
‖T(λ)u‖H⁻² ≤ (52/35)K‖u″‖₂/(N+1)².
```

Le calcul utilise notamment l'inégalité de Rolle ci-dessus, appliquée aux
parties réelle et imaginaire. Les passages aux classes complexes, aux
projections, à la série infinie et au résidu de l'EDP ne sont pas encore
raccordés formellement. Une borne uniforme exige aussi `|λ_N|` borné.
À `κ=6500`, `ν=0,2`, `N=12` et `‖u″‖₂=1`, les
[diagnostics](./edp079_critical_residual_results.json) donnent
`λ≈0,053881+138,627976i`, `‖u⁗‖₂≈68,954`, résidu fort `≈60,110`
et somme duale sur 16 modes de queue `≈0,02360`. La borne analytique
conditionnelle grossière vaut `≈228,92` ; le proxy numérique de borne
duale `≈0,03342` n'est pas certifié par arrondis dirigés. Aucun de ces
chiffres ne majore la distance au spectre non normal.

À `N=12`, cinq harmoniques et `ν₂≈2,760384575`, l'ajustement à la sonde
`x≈0,368706` donne `A≈0,22357(ν₂−ν)^0,498931` sur cinq points proches
du seuil. Le premier seuil donne l'exposant `0,499813` décrit ci-dessous.
La [continuation](./edp079_reentrant_branch_results.json) suit une branche
non nulle sur 28 points de la fenêtre, représentée dans ce
[graphique](./edp079_reentrant_branch.png), avec multiplicateurs transverses
numériques inférieurs à un sur ces points. Pour une sonde commune `x=0,37`,
la comparaison à [Hermite complet M=40](./edp079_reentrant_branch_hermite40_full_h5_results.json)
(78 degrés de liberté, cinq harmoniques, 11 points) donne :

| ν | A modal N=12 | A Hermite M=40 | fréquence Hermite |
|---:|---:|---:|---:|
| 0,2 | 0,058161 | 0,058174 | 22,02618 |
| 1,1 | 0,228577 | 0,228829 | 21,55866 |
| 2,7 | 0,055433 | 0,055440 | 20,66182 |

L'écart d'amplitude maximal sur les 11 points comparés est `≈0,111 %`.
Ces données suggèrent une arche rejoignant les équilibres aux deux
seuils ; elles ne certifient ni les orbites ni la stabilité entre points.
Une telle branche raccordée aux équilibres n'est pas nécessairement une
*isola* au sens strict. Les intégrales rationnelles et recherches
numériques pour `N=2,3,4` sont dans
[edp079_virial_multimodal_results.json](./edp079_virial_multimodal_results.json) ;
les optimisations ne certifient pas de minimum global.

**Témoins numériques de signe défavorable.** Une recherche distincte dans
les vrais modes biharmoniques encastrés donne, pour `‖u″‖₂=1`, les flux
demi-spectraux `≈−0,03735` à `N=32` et `≈−0,26637` à `N=40`. Après
arrondi des coefficients modaux à 12 décimales, les valeurs restent
négatives aux chiffres affichés. À `N=40`, le même profil dans l'espace
de Ritz de dimension 3 engendré par `u`, `A¹ᐟ²u`, `Au` donne `≈−0,18760` ;
l'ajout de `A³ᐟ²u` donne `≈−0,28160` en dimension 4. Chaque flux utilise
le demi-opérateur **de l'espace réduit correspondant**. Ces espaces ne
sont pas ceux des trois ou quatre premiers modes. Les évaluations
sont recoupées avec 240 points de quadrature et 110 chiffres pour les
fonctions modales ; les matrices et optimisations restent en double
précision. Les coefficients sont fournis dans les
[résultats reproductibles](./edp079_biharmonic_virial_search_results.json).
Ces chiffres concernant les modes biharmoniques sont des indices, **pas
un contre-exemple certifié** : il reste à borner leurs erreurs d'arrondi
et de quadrature et à formaliser ce témoin.
La positivité exacte à deux modes polynomiaux ci-dessus n'est pas
contredite, car il s'agit d'un autre espace.

**Contre-exemple polynomial lisse, exact hors Lean.** Le
[certificat polynomial](./edp079_virial_polynomial_certificate_results.json)
donne explicitement trois fonctions de la forme
`x²(1−x)² ∑ⱼ₌₀¹¹ aⱼPⱼ(2x−1)`, avec coefficients rationnels. Elles sont
lisses et satisfont exactement les quatre traces encastrées. En
recalculant leurs intégrales polynomiales dans `ℚ` et en vérifiant les
mêmes inégalités spectrales que ci-dessous, le
[vérificateur](./edp079_virial_polynomial_certificate.py) établit un flux
demi-spectral Ritz `<−0,16` après normalisation `‖u″‖₂=1`. Par homogénéité
quartique, le signe défavorable persiste à toute amplitude non nulle.
Le test est le demi-opérateur du **sous-espace polynomial construit**,
pas celui de l'opérateur infini ni la projection sur ses trois premiers
modes. Les vérifications rationnelles et l'argument spectral ne sont pas
encore raccordés intégralement dans Lean.

Le même vérificateur recalcule aussi un certificat rationnel plus compact :
le test approché a pour coordonnées `(88,607 ; 416,109 ; 467,057)` et
provient d'un polynôme rationnel en `A=M⁻¹K`. Il vérifie exactement
`tr((A−B²)²)<4`, `‖g‖M⁻¹<798`, `‖u‖M<13/50` et `B>I` dans le
produit scalaire de masse ; la borne de flux résultante est `<−11,855`.
Ces mêmes inégalités matricielles rationnelles et la positivité réelle de
`M(B−I)` sont maintenant vérifiées dans Lean, mais le raccord spectral et
l'identification complète aux intégrales restent à faire.

**Contre-exemple Ritz Hermite à trois dimensions, arithmétique exacte hors
Lean.** Un autre témoin est construit sur 40 éléments Hermite `C¹` : ses
trois fonctions encastrées sont entièrement définies par des valeurs et
pentes nodales rationnelles. Pour les matrices de masse `M` et flexion
`K` et le premier vecteur de coordonnées `u=e₁`, posons `A=M⁻¹K` et
`gⱼ=∫(u′u″²φⱼ′+u′²u″φⱼ″)`. Toutes les intégrales élémentaires sont
calculées exactement dans `ℚ`.

Le [certificat](./edp079_virial_rational_certificate_results.json)
fournit un polynôme rationnel `B=p(A)` ; le
[vérificateur](./edp079_virial_rational_certificate.py) recalcule sans
arrondi `M`, `K`, `g`, et vérifie par mineurs principaux que `M`, `K`
et `M(B−I)` sont définies positives. Il vérifie également

```text
tr((A−B²)²) ≤ (10⁻³⁵)²,  ‖u‖M ≤ 1,  ‖g‖M⁻¹ ≤ 258011,
gᵀBu + 258011·10⁻³⁵ < −328325.
```

Justification analytique : `A` et `B=p(A)` sont autoadjoints et
simultanément diagonalisables pour le produit scalaire `M` ; les valeurs
propres de `B` sont `>1`. Pour chaque valeur propre `λ>0` et son
approximation `b>1`, `|√λ−b|=|λ−b²|/(√λ+b)≤|λ−b²|`. La borne de trace
et Cauchy–Schwarz donnent donc
`gᵀA¹ᐟ²u ≤ gᵀBu + 258011·10⁻³⁵ < −328325`.
C'est un contre-exemple à la positivité générale dans un espace Ritz
encastré à **trois fonctions**, pour un test demi-spectral défini par les
formes de cet espace. Après normalisation `‖u″‖₂=1`, le même calcul
exact donne un flux `<−0,16`. Le flux reste négatif après multiplication de `u`
par toute amplitude non nulle, par homogénéité quartique. Les fonctions
sont Hermite `C¹` par morceaux, donc dans `H²₀`, pas individuellement
des vecteurs propres biharmoniques classiques `H⁴`. Par densité de
`C_c^∞` dans `H²₀`, on peut néanmoins approcher les trois fonctions en
norme `H²` par des fonctions lisses encastrées. En dimension un,
`H²⊂W¹,∞` rend le flux continu pour cette convergence ; `M`, `K` et leur
demi-opérateur Ritz varient aussi continûment tant que `M` et `K` sont
définies positives. Le signe strict persiste donc pour un espace Ritz
engendré par trois fonctions lisses. Cette déduction d'existence reste
analytique, non formalisée ici ; elle ne concerne pas automatiquement les
trois premiers vecteurs propres biharmoniques. Le certificat exact et son
argument spectral ne sont **pas encore entièrement formalisés sous Lean** ;
ils ne prouvent ni explosion ni absence d'existence globale.

Commandes de reproduction, depuis la racine :

```text
python MCDS\edp079_hopf_branch.py --crossing upper --modes 12 --harmonics 5 --output MCDS\edp079_hopf_upper_results.json
python MCDS\edp079_reentrant_branch.py --modes 12 --harmonics 5 --floquet --plot MCDS\edp079_reentrant_branch.png
python MCDS\edp079_reentrant_branch.py --hermite-elements 40 --modes 78 --harmonics 5 --viscosities 0.2 0.3 0.5 0.7 0.9 1.1 1.4 1.8 2.2 2.5 2.7 --output MCDS\edp079_reentrant_branch_hermite40_full_h5_results.json
python MCDS\edp079_virial_multimodal.py
python MCDS\edp079_biharmonic_virial_search.py
python MCDS\edp079_virial_rational_certificate.py --verify-only
python MCDS\edp079_virial_polynomial_certificate.py --verify-only
python MCDS\edp079_critical_residual.py
```

### C. Questions ouvertes

Restent notamment la certification Lean du témoin Hermite et le signe du
flux pour les projections sur les premiers modes biharmoniques, la
fermeture globale H1–H4, la formalisation du raccord elliptique à
l'opérateur infini et un contrôle de résolvante pour sa localisation
spectrale. Une preuve de Hopf et de convergence uniforme de la branche,
ainsi qu'une validation expérimentale, restent ouvertes.

## Trois axes : régularité, branche de Hopf et viriel

### Résidu dual et hypothèse H⁴

Le théorème Lean `edp079_biharmonic_dual_residual_tail` dans
[EDP079InfiniteSpectrumBridgeP10.lean](./EDP079InfiniteSpectrumBridgeP10.lean)
prouve, pour tout ensemble **fini** d'indices `k≥N`, tout `L>0` et des
coefficients réels `rₖ`,

```text
∑ |rₖ|² / λₖ ≤ [L/(N+1)]⁴ ∑ |rₖ|².
```

Il utilise les véritables valeurs propres biharmoniques encastrées. C'est
une estimation de coefficients ; l'extension aux coefficients complexes
par parties réelle et imaginaire n'est pas formalisée ici. Le passage à une série infinie,
l'identification de `rₖ` au résidu et une borne H⁴ ne sont pas inclus
dans ce théorème.

**Calcul analytique conditionnel, non formalisé.** Pour `L=1`, posons
`p=u₀′`, `w=u₀″`, `r=u₀‴`, `s=u₀⁗`. La partie variable de la rigidité
tangente agit sur une fonction lisse par

```text
B_ind u = p²u⁗ + 4pw u‴ + (3w²+4pr)u″ + (4wr+2ps)u′.
```

Pour `u₀=x²(1−x)²`, les bornes `|p|≤1/2`, `|w|≤2`, `|r|≤12`,
`|s|≤24` donnent, pour `ν≥0`,

```text
‖B(λ)u‖₂ ≤ C(λ,κ,ν) ‖u‖H⁴,
C = |λ|² + |λ|(1+ν) + |κ| + 641/4,
T(λ) = 13 A + B(λ),    A = ∂ₓ⁴.
```

Ici `B` comprend l'induration tangente, la masse, la dissipation et le
transport ; la norme H⁴ est la racine de la somme des carrés des normes
des dérivées d'ordres zéro à quatre. Si `u_N` est un mode propre de
Galerkin biharmonique et si le résidu fort est dans `L²`, l'orthogonalité
de Galerkin et le caractère diagonal de `A` donnent formellement
`T(λ_N)u_N=(I−P_N)B(λ_N)u_N`. Parseval conduit alors à

```text
‖T(λ_N)u_N‖H⁻² ≤ C(λ_N,κ,ν) ‖u_N‖H⁴/(N+1)².
```

Cette majoration décroît seulement si `λ_N` et `‖u_N‖H⁴` sont
uniformément bornés sous la normalisation choisie. La lissité de chaque
mode ne suffit pas. Ces bornes, le raccord Lean à `B`, et une validation
de résolvante restent à établir ; aucun écart au spectre infini n'en
résulte à lui seul pour un crayon non normal.

### Branche périodique près du premier seuil

Le script [edp079_hopf_branch.py](./edp079_hopf_branch.py) utilise un
équilibrage harmonique désaliasé : il fixe la première harmonique à une
sonde `x≈0,368706`, puis résout pour les coefficients, la fréquence et
`ν`. Les amplitudes ci-dessous sont les demi-écarts crête-à-crête :

| N | harmoniques | seuil linéaire | exposant log–log | préfacteur |
|---:|---:|---:|---:|---:|
| 8 | 3 | 0,180165665 | 0,499666 | 0,40785 |
| 8 | 5 | 0,180165665 | 0,499677 | 0,40788 |
| 12 | 3 | 0,180141013 | 0,499800 | 0,40854 |
| 12 | 5 | 0,180141013 | 0,499813 | 0,40858 |

L'ajustement porte sur cinq premières harmoniques entre `0,01` et `0,05`
et utilise le seuil **propre à chaque troncature**. À `N=12`, 5
harmoniques, les extrémités correspondent à `ν≈0,180738635` et
`ν≈0,195119884`, pour des fréquences `≈22,06473` et `≈22,03534`.
La norme quadratique des harmoniques omises, après division par la
diagonale de rigidité et l'amplitude prescrite, est au plus `2,85e−6`
sur ces cinq points ; ce n'est pas une borne rigoureuse d'erreur sur
l'orbite.

Une intégration numérique de l'équation variationnelle sur la période
donne, à `N=12`, des modules transverses maximaux `0,999853`, `0,998702`
et `0,996516` pour les amplitudes prescrites `0,01`, `0,03` et `0,05`.
Le multiplicateur de phase est à moins de `1,1e−11` de un pour ces trois
points. Ces valeurs sont des diagnostics de Floquet **numériques**, pas
une preuve d'existence ou d'attraction. Les résultats suggèrent
`A≈0,409√(ν−ν₁(N))` dans cette gamme et à cette sonde ; ils ne prouvent
ni l'universalité, ni le théorème de Hopf, ni sa limite infinie. La
précédente intégration temporelle directe à `ν=0,2` apporte un contrôle
indépendant plus éloigné du seuil, mais le ralentissement critique rend
insuffisants des transitoires courts au voisinage immédiat de `ν₁`.

Reproduction :

```text
python MCDS\edp079_hopf_branch.py
python MCDS\edp079_hopf_branch.py --modes 8 12 --harmonics 5 --amplitudes 0.01 0.03 0.05 --floquet --output MCDS\edp079_hopf_floquet_results.json
```

Les [branches](./edp079_hopf_branch_results.json) et les
[diagnostics de Floquet](./edp079_hopf_floquet_results.json) conservent
les données. Les valeurs sont adimensionnelles.

### Limite de la petitesse virielle

Le théorème Lean `edp079_single_mode_half_virial_induration_nonneg` dans
[EDP079SingleModeVirialP10.lean](./EDP079SingleModeVirialP10.lean)
montre que, pour `c≥0`, le flux d'induration du test demi-spectral
effectif est **non négatif à un mode, quelle que soit l'amplitude**.
Dans ce cas particulier, l'absorption par une petite borne de courbure
n'est donc pas nécessaire pour contrôler le signe de ce flux. L'extension
à deux modes polynomiaux particuliers est décrite ci-dessus ; cela ne
supprime pas les autres hypothèses des estimations virielle et H1–H4 et
ne prouve pas une solution globale de l'EDP.

Par ailleurs, le théorème déjà certifié
`compact_scaled_negative_stiffness` dans
[EDP079IndurationNegativeP10.lean](./EDP079IndurationNegativeP10.lean)
montre une direction de rigidité tangente négative pour certains grands
fonds encastrés, même avec `c>0` : il réfute une convexité tangente
globale générale, mais pas la positivité du flux viriel ni l'existence
globale. La levée multimodale de la petitesse et un éventuel
contre-exemple dynamique restent ouverts.

## Fenêtre réentrante : raffinement et dynamique non linéaire

### Captures et code du notebook d'origine

[EDP079Captures.ipynb](./EDP079Captures.ipynb) conserve les trois captures
fournies, les cellules Python originales 2, 3 et 5 de `PROJET.ipynb` et
leurs sorties enregistrées. Les cellules appellent le solveur numérique
[edp079_reentrant_limit_cycle.py](./edp079_reentrant_limit_cycle.py) ; la
[continuation harmonique](./edp079_reentrant_branch.py) est une expérience
distincte. L'archive est historique : son code et ses figures n'ont pas
été corrigés et leur réexécution peut être très longue.

* **Signature réentrante :** la première cellule calcule des abscisses
  spectrales et des amplitudes sur une grille finie. Ses seuils `0,18014`
  et `2,76040` sont écrits en dur alors que la figure utilise `N=8` ;
  le balayage `N=8` ci-dessous donne environ `0,180166` et `2,759942`.
  Les amplitudes de durée finie ne prouvent pas une saturation.
* **Trajectoires :** la deuxième cellule intègre les trois cas
  `ν=0,01`, `0,20`, `3` jusqu'à `t=120` et mesure au point de
  quadrature le plus proche de `0,37`, pas nécessairement en `0,37`
  exactement. Elle ne vérifie pas `sol.success` avant de tracer.
* **Diagnostics :** la troisième cellule définit `D_eff=(ΣEₖ)²/ΣEₖ²`,
  `S=−Σpₖ log pₖ`, et `R=(vᵀDv)/D_eff`, puis lisse les valeurs
  échantillonnées. Les titres `2,028`, `0,832` et `254` ainsi que la
  ligne `254,5` sont fixés dans le code ; le tableau enregistré donne
  notamment `R≈250,26` et `256,67` selon les essais. L'étiquette
  « universel » et la référence `N → ∞` ne sont pas démontrées.
  Le pas de sortie est `0,05`, soit une fréquence de Nyquist de `10`,
  inférieure à la fréquence du déplacement proche de `22` cycles par
  unité de temps mesurée ci-dessous : les moyennes et tracés nécessitent
  une étude d'échantillonnage et de convergence. Le rapport instantané
  n'est pas établi comme invariant et la pente ajustée sur `N=12` ne
  démontre pas une loi spectrale asymptotique.

### Expériences Python corrigées

L'archive reste inchangée. Le script
[edp079_capture_analysis.py](./edp079_capture_analysis.py) fournit trois
expériences exécutables à partir du même modèle Galerkin et de l'intégrateur
Radau à jacobien analytique de
[edp079_reentrant_limit_cycle.py](./edp079_reentrant_limit_cycle.py).
L'échec du solveur, une condition initiale nulle et l'énergie modale nulle
sont signalés ; les légendes ne prétendent pas établir un attracteur ni un
invariant. La sonde à `x=0,37` est interpolée par Hermite à partir des modes
et de leurs pentes, sans extrapolation. Les seuils sont calculés pour le
nombre de modes choisi et non repris des captures ; le balayage reste fini.

Exemples courts depuis la racine du dépôt (la figure et son résumé JSON sont
créés aux chemins indiqués) :

```powershell
python MCDS\edp079_capture_analysis.py window --duration 0.1 --viscosity-points 3 --output MCDS\capture_window.png --summary MCDS\capture_window.json
python MCDS\edp079_capture_analysis.py trajectories --duration 0.1 --output MCDS\capture_trajectories.png --summary MCDS\capture_trajectories.json
python MCDS\edp079_capture_analysis.py diagnostics --duration 0.1 --output MCDS\capture_diagnostics.png --summary MCDS\capture_diagnostics.json
python MCDS\edp079_capture_analysis.py diagnostics --modes 12 --duration 0.1 --output MCDS\capture_diagnostics_n12.png --summary MCDS\capture_diagnostics_n12.json
```

Les diagnostics utilisent par défaut `ν=0,2` comme les captures ;
`--diagnostic-nu` permet de changer cette valeur. Pour retrouver aussi leur
amplitude initiale, spécifier `--amplitude 0.008`.

Le calcul `window` peut demander beaucoup de temps : la grille, la durée,
`--sample-step`, `--rtol`, l'amplitude et les modes sont paramétrables.
L'option `--workers 6` répartit les viscosités entre six processus ;
la valeur par défaut est un seul processus.
Une durée courte ne reproduit pas les régimes tardifs historiques.
Le pas par défaut est `0,0001`. Le programme refuse un pas dont la
fréquence de Nyquist n'excède pas la plus grande fréquence linéarisée
calculée ; cela ne garantit pas la résolution des harmoniques non
linéaires. Pour chaque diagnostic, le JSON compare les moyennes temporelles
sur le même intervalle final avec le pas choisi puis avec un échantillon
sur deux. C'est uniquement une comparaison de quadrature sur une même
trajectoire, **pas** une étude de convergence du solveur ou de troncature.
Il faut également raffiner `--rtol`, la durée et les modes pour étudier
la robustesse des résultats.

Contrôle court à `ν=0,2`, `t≤0,1` et `rtol=10⁻⁶` : les fréquences
linéarisées maximales sont environ `409,24` (`N=8`) et `885,24` (`N=12`),
contre une fréquence de Nyquist `5000` au pas `0,0001`. Les écarts absolus
des trois moyennes en passant à un échantillon sur deux sont respectivement
environ `(3,83×10⁻⁵, 1,48×10⁻⁵, 1,64×10⁻⁵)` dans les deux cas.
Ces tests courts ne démontrent ni les résultats tardifs ni leur convergence.

**Simulations longues, `ν=0,2`.** Les trois conditions initiales ont été
intégrées jusqu'à `t=180`, avec amplitude initiale `0,008`, pas de sortie
`0,0001`, `rtol=10⁻⁶`, et moyennes calculées sur `[150,180]` :

| Modes | Condition initiale | Moyenne D_eff | Moyenne S | Moyenne R |
|---|---|---:|---:|---:|
| 8 | Mode propre | 2,028169 | 0,831922 | 255,172 |
| 8 | Superposition | 2,028258 | 0,831976 | 255,067 |
| 8 | Paquet hautes fréquences | 2,028373 | 0,832016 | 250,720 |
| 12 | Mode propre | 2,028378 | 0,832441 | 256,204 |
| 12 | Superposition | 2,028459 | 0,832493 | 256,103 |
| 12 | Paquet hautes fréquences | 2,028653 | 0,832567 | 251,732 |

Les résultats complets et les comparaisons de pas sont dans
[N=8](./edp079_capture_diagnostics_n8_nu020_long.json) et
[N=12](./edp079_capture_diagnostics_n12_nu020_long.json), avec les figures
[N=8](./edp079_capture_diagnostics_n8_nu020_long.png) et
[N=12](./edp079_capture_diagnostics_n12_nu020_long.png). L'écart maximal
de `R` entre les deux échantillonnages est inférieur à `1,4×10⁻⁵`, sur une
même intégration ; il ne mesure pas l'erreur du solveur. Les différences
entre conditions initiales ne prouvent ni invariance ni absence de
convergence à plus long terme. Les moyennes ci-dessus portent sur
`[150,180]`, tandis que le tableau historique utilisait `[150,178]`.
La [figure des trajectoires](./edp079_capture_trajectories_long.png) et
son [résumé](./edp079_capture_trajectories_long.json) correspondent à
`N=8`, `t≤120`, `ν=0,01`, `0,2` et `3`, amplitude initiale `0,005`.

**Balayage temporel long.** La [figure](./edp079_capture_window_parallel_long.png)
et le [résumé complet](./edp079_capture_window_parallel_long.json)
rassemblent 21 viscosités uniformément espacées sur `[0,3,5]`, avec `N=8`,
`t≤110`, une amplitude initiale de `0,005`, `rtol=10⁻⁶`, un pas de sortie
de `0,0001` et une demi-amplitude mesurée sur le dernier quart. Les deux
changements de signe linéaires affinés sont `ν≈0,180166` et `ν≈2,759942` ;
sur la grille temporelle, la demi-amplitude maximale observée est
`≈0,22752` à `ν=1,05`. Le calcul parallèle à six processus utilise les mêmes
équations et paramètres que le calcul séquentiel ; leur équivalence est
testée sur une grille courte. Ces observations à temps et dimension finis
ne prouvent ni attracteur, ni convergence pour l'EDP infinie, ni absence
de fenêtres spectrales entre les points du balayage.

**Résultats numériques linéaires.** À `κ=6500`, `L=ρ=γ=c=1`,
`ε=13`, avec fond `u₀=x²(1-x)²` maintenu par une source fixe, le script
[edp079_reentrant_limit_cycle.py](./edp079_reentrant_limit_cycle.py)
balaye `ν∈[0,5]` par pas de `0,05`, puis affine les changements de signe
de l'abscisse spectrale par Brent. Il utilise un QZ dense de tout le crayon
pour chaque point. Les résultats sont enregistrés
[ici](./edp079_reentrant_windows_results.json) :

| Discrétisation | Premier passage observé | Second passage observé |
|---|---:|---:|
| Biharmonique N=2 | instable dès ν=0 | 4,212713 |
| Biharmonique N=4 | 0,176469 | 2,764781 |
| Biharmonique N=6 | 0,180114 | 2,758478 |
| Biharmonique N=8 | 0,180166 | 2,759942 |
| Biharmonique N=12 | 0,180141 | 2,760385 |
| Hermite M=40 | 0,180139 | 2,760377 |
| Hermite M=80 | 0,180136 | 2,760395 |
| Hermite M=120 | 0,180136 | 2,760395 |

À `M=120`, les pulsations sont `138,645` et `129,527` ; les signes de
croissance s'inversent aux déplacements `ν±0,001` autour des deux seuils.
Ce balayage fini ne garantit ni l'absence de fenêtres plus étroites ni la
convergence mathématique. Le conditionnement des matrices et les arrondis
en double précision limitent les chiffres : à `ν=0`, QZ donne par exemple
`−0,4964` à `M=120` au lieu de la valeur théorique `−0,5`.

**Simulation non linéaire.** Le même script intègre la première variation
complète de l'énergie d'induration, moins celle du fond, avec Radau et
jacobien analytique. Le test vérifie ce jacobien par différences finies et
son accord avec la hessienne tangente. Les résultats ci-dessous sont
sans dimension et ne sont pas une preuve d'attracteur :

* Avec `N=4`, `ν=0,2`, amplitude initiale maximale `0,005` et `t≤160`,
  une sonde au point de quadrature proche de `x=0,5` donne une
  demi-amplitude tardive `0,13403` et `f≈22,0613` cycles par unité de
  temps. La demi-amplitude maximale des deux derniers quarts diffère de
  `0,029 %` ; cela suggère une oscillation durable, pas une preuve de
  cycle limite.
* Avec amplitude initiale `0,1`, `t≤20` et une sonde proche de `x=0,379`,
  les demi-amplitudes tardives pour `N=4` et `N=8` sont `0,06055` et
  `0,05356`, et les fréquences `22,073` et `22,041`. La comparaison est
  encore transitoire et ne démontre pas la convergence des amplitudes.
* Avec `t≤60` et une sonde commune `x≈0,3687`, les mêmes troncatures
  donnent respectivement `A≈0,06324`, `f≈22,0613` et `A≈0,05726`,
  `f≈22,0279`. Les demi-amplitudes tardives des deux derniers quarts
  changent respectivement de `0,58 %` et `1,07 %`, mais l'écart de
  `9,5 %` entre `N=4` et `N=8` est encore notable. À `N=12`, la même
  sonde et les mêmes paramètres donnent `A≈0,05737`, `f≈22,0276` : l'écart
  d'amplitude entre `N=8` et `N=12` est d'environ `0,19 %`, indice
  numérique de convergence, sans preuve de la limite.
  Les résultats sont enregistrés
  [pour N=4,8](./edp079_reentrant_time_results.json) et
  [pour N=12](./edp079_reentrant_modal12_time_results.json).
  Avec `N=8`, diminuer la tolérance relative Radau de `10⁻⁶` à `10⁻⁷`
  modifie cette demi-amplitude d'environ `4,1e-9` ; la fréquence issue
  des échantillons de pas `0,001` est inchangée. Ce
  [contrôle](./edp079_reentrant_modal8_tight_results.json) ne borne pas
  l'erreur de discrétisation spatiale ni les erreurs globales du solveur.
  En prolongeant à `t=120` avec la même sonde, les
  [N=8](./edp079_reentrant_modal8_120_results.json) et
  [N=12](./edp079_reentrant_modal12_120_results.json) donnent
  `A≈0,057438` et `0,057551`, `f≈22,0268` et `22,0262` ; les variations
  entre les deux derniers quarts valent `0,0165 %` et `0,0176 %`.
  Ces vérifications sur durée finie ne prouvent pas la périodicité exacte.
  Un [contrôle supplémentaire](./edp079_reentrant_modal8_recurrence_results.json)
  à `N=8`, `t≤60`, compare les 20 derniers états complets `(u,uₜ)` à des
  maxima successifs interpolés : l'écart maximal relatif en norme
  masse-flexion est `0,038 %`. Cette mesure dépend de l'échantillonnage
  et ne constitue pas un théorème de point fixe de Poincaré.
* Pour cette même expérience courte, `ν=0,01` et `ν=3` donnent des
  amplitudes tardives respectivement `1,66e-5` et `7,14e-6` à `N=4`,
  `1,66e-5` et `6,41e-6` à `N=8`. Il s'agit d'une décroissance observée
  pour ces données initiales, non d'une preuve non linéaire générale.
* Une vérification spatiale indépendante construit les fonctions par
  éléments Hermite `C¹` à `M=40`, puis **les projette sur 4 ou 8 modes
  de flexion discrets** avant intégration ; ce n'est pas une simulation
  temporelle de tous les degrés de liberté Hermite. À `N=4`, `ν=0,2`,
  `t≤60`, amplitude initiale `0,1`, la sonde `x≈0,371` donne
  `A≈0,06428`, `f≈22,0613`, et une variation de `0,58 %` entre les deux
  derniers quarts. À `N=8`, les mêmes paramètres donnent `A≈0,05822`,
  `f≈22,0279` et une variation de `1,10 %`. Les amplitudes diffèrent
  encore d'environ `9,4 %` entre les deux réductions. Les données sont
  enregistrées [ici](./edp079_reentrant_hermite_time_results.json).
* À titre de vérification **sans réduction**, les 10 degrés de liberté
  libres de `M=6` et les 14 de `M=8` ont aussi été intégrés après un
  changement de base inversible. À `ν=0,2`, amplitude initiale `0,1` et
  `t≤10`, les fréquences observées sont respectivement `22,020` et
  `22,038`, les demi-amplitudes tardives `0,03410` et `0,03969`, aux sondes
  `x≈0,362` et `x≈0,371`. Ces maillages sont grossiers et ces amplitudes
  transitoires : ils ne démontrent aucune saturation après raffinement.
  Les sorties sont conservées pour
  [M=6](./edp079_reentrant_hermite_time_M6_results.json) et
  [M=8](./edp079_reentrant_hermite_time_M8_results.json). Pour
  [M=20](./edp079_reentrant_hermite_time_M20_results.json), les 38 degrés
  de liberté donnent `f≈22,047` et `A≈0,04067` à `x≈0,369` ;
  [M=40](./edp079_reentrant_hermite_full_M40_results.json) et 78 degrés
  donnent `f≈22,047` et `A≈0,04156` à `x≈0,371`, toujours sur le
  transitoire `t≤10` et à des sondes légèrement différentes.
  Pour le même `M=40`, la même sonde et des perturbations initiales
  construites séparément d'amplitude maximale `0,1`, les demi-amplitudes
  des quarts `[5;7,5]` puis `[7,5;10]` passent de `0,001823` à `0,000549`
  à [ν=0,01](./edp079_reentrant_hermite_full_M40_low_results.json),
  de `0,03880` à `0,04156` à `ν=0,2`, et de `0,001946` à `0,000464` à
  [ν=3](./edp079_reentrant_hermite_full_M40_high_results.json). Ce sont
  des réponses transitoires numériques, non des taux garantis.
  En prolongeant le [calcul complet](./edp079_reentrant_hermite_full_M40_long_results.json)
  à `t=60` pour `ν=0,2`, on obtient `A≈0,05835`, `f≈22,02761`, avec
  une variation de `1,08 %` entre les deux derniers quarts. À la même
  sonde et pour la même durée, l'écart de demi-amplitude avec le calcul
  Hermite réduit à 8 modes est d'environ `0,23 %`. En prolongeant le
  [calcul complet](./edp079_reentrant_hermite_full_M40_120_results.json)
  jusqu'à `t=120`, on obtient `A≈0,058535`, `f≈22,0262`, avec une
  variation de `0,0170 %` entre les deux derniers quarts.

Depuis la racine du dépôt, ces calculs se reproduisent respectivement avec
`python MCDS\edp079_reentrant_limit_cycle.py --windows`,
`python MCDS\edp079_reentrant_limit_cycle.py --time --modes 4 8 --duration 20 --amplitude 0.1 --quadrature-order 70 --precision 40`,
`python MCDS\edp079_reentrant_limit_cycle.py --time --modes 4 --viscosities 0.2 --duration 160 --amplitude 0.005 --probe-x 0.5`
et `python MCDS\edp079_reentrant_limit_cycle.py --hermite-time --duration 60 --amplitude 0.1`.
La comparaison modale tardive utilise
`python MCDS\edp079_reentrant_limit_cycle.py --time --modes 4 8 --viscosities 0.2 --duration 60 --amplitude 0.1`.
La variante complète s'exécute par exemple avec
`python MCDS\edp079_reentrant_limit_cycle.py --hermite-time --hermite-elements 8 --modes 14 --duration 10 --amplitude 0.1`.
Les valeurs rapportées dépendent des tolérances, de la sonde et des
données initiales ; la sortie JSON est réécrite à chaque exécution.

La périodicité exacte, l'attraction, la convergence temporelle et spatiale
des amplitudes, et leur borne globale par l'induration ne sont pas
démontrées. Les fréquences deviennent des hertz après division par l'unité
de temps physique : aucune mesure expérimentale n'a été effectuée.

**Pont Lean et limites.** Dans
[EDP079InfiniteSpectrumBridgeP10.lean](./EDP079InfiniteSpectrumBridgeP10.lean),
`edp079_approximate_null_resolvent_lower_bound` prouve qu'un résidu `≤δ`
sur un vecteur de norme un impose `1≤‖S‖δ` à tout inverse gauche borné
`S`. `edp079_fourth_order_weighted_tail` prouve une borne conditionnelle
`B/(N+1)^4` sur la somme des carrés d'une queue à poids d'ordre quatre.
Pour les **vraies valeurs propres biharmoniques encastrées**, le théorème
`edp079_clamped_eigenvalue_fourth_growth` établit
`((k+1)/L)^4 ≤ λₖ ≤ (π(k+2)/L)^4`, et
`edp079_biharmonic_weighted_tail` en déduit la borne
`B/((N+1)/L)^4` sous une hypothèse explicite de régularité pondérée.
Cette hypothèse et l'identification de la queue au résidu de l'EDP ne sont
pas établies. Enfin,
`edp079_small_residual_far_from_eigenvalue` construit un exemple non normal
à deux dimensions dont le résidu à zéro est arbitrairement petit alors
que sa seule valeur propre est un. Un petit résidu implique donc une
information pseudospectrale, **pas** une borne de distance au spectre.

Le certificat polynomial Lean à `ν=0,1` ne peut pas être transféré par
simple extrapolation : à ce même point, l'abscisse spectrale calculée vaut
`−0,22065` pour les 8 modes biharmoniques et `−0,22061` pour Hermite
`M=120`, alors que la projection polynomiale à deux modes est instable.
Pour cette dernière projection, la commande
`python MCDS\edp079_reentrant_limit_cycle.py --ritz-residual --precision 60`
calcule numériquement `λ≈0,87746+150,32543i` et, après normalisation de
`u` par `‖u″‖L²=1`, le résidu continu
`‖T(λ)u‖_(H²₀,‖·″‖L²)*≈3,92935`. Cette norme duale est obtenue en
résolvant le problème de Riesz biharmonique encastré par primitives
polynomiales et quadrature de Gauss à 16 points en multiprécision ; les
moments de Ritz, l'identité de Riesz et la forme faible tangente sont
contrôlés numériquement. Les valeurs publiées sont converties en double
précision. Les
[résultats](./edp079_reentrant_ritz_residual_results.json) ne constituent
ni une borne certifiée avec arrondis dirigés ni une distance au spectre.

Un second test cherche une borne de troncature uniforme : il prend le
dernier mode biharmonique encastré de `P_N`, normalisé par
`‖u″‖L²=1`, et mesure dans la norme duale de courbure les **12 premiers
coefficients** hors de `P_N` de `T(0)u`, pour `κ=6500`. Cette somme
partielle vaut environ `0,06420`, `0,03014`, `0,01305`, `0,01012` pour
`N=12,16,24,32`. La contribution de la seule hessienne d'induration vaut
respectivement `0,00975`, `0,00955`, `0,00938`, `0,00931`. Le calcul est
reproductible avec
`python MCDS\edp079_reentrant_limit_cycle.py --tail-probe` ; les
[données](./edp079_reentrant_tail_probe_results.json) et leur
[raffinement](./edp079_reentrant_tail_probe_refined_results.json)
utilisent respectivement 200/240 points de quadrature et 90/110 chiffres
pour les modes. Les erreurs maximales d'orthogonalité de masse et de
flexion sont inférieures à `5e-15` et `4e-13`, respectivement. Les
matrices et sorties finales sont en double précision.
Au paramètre `λ≈0,87746+150,32543i`, avec `ν=0,1`, le même calcul pour
le crayon complet donne `0,010121` à `N=32`.

Ces données suggèrent que la queue de l'induration ne décroît pas
uniformément sur tous les vecteurs normalisés de `P_N`, malgré la
régularité du fond. Elles ne concernent pas nécessairement la suite des
vecteurs propres approchés.

**Obstruction analytique hors Lean.** Cette absence de décroissance
uniforme se démontre effectivement pour le fond considéré, sans
déduire une limite des seuls chiffres précédents. Soient `φₙ` les modes
biharmoniques encastrés réels, normalisés dans `L²`, `βₙ` leurs nombres
d'onde, `uₙ=φₙ/βₙ²`, `vₙ=φₙ₊₄/βₙ₊₄²`, et `N=n+1`. Les deux fonctions
sont de norme de courbure un ; `uₙ∈P_N` et `vₙ` est orthogonale à
`P_N` dans cette norme. Les bandes encastrées et
`cos βₙ=sech βₙ` donnent `βₙ=(n+3/2)π+O(e⁻ᵝⁿ)`.

La formule explicite des modes utilise
`σₙ=(cosh βₙ−cos βₙ)/(sinh βₙ−sin βₙ)=1+O(e⁻ᵝⁿ)`.
Ses termes hyperboliques sont des couches de bord de norme `L²`
`O(βₙ⁻¹ᐟ²)` ; après normalisation,
`uₙ″=cos(βₙx)−sin(βₙx)+o(1)` dans `L²`. De plus
`‖uₙ′‖L²=O(βₙ⁻¹)` et `‖uₙ‖L²=O(βₙ⁻²)`. Les mêmes estimations valent
pour `vₙ`.

Posons `p=u₀′=2x(1−x)(1−2x)`. Dans la forme faible tangente, la
flexion pure entre ces deux modes est nulle par orthogonalité ; les
termes contenant une pente ou un déplacement, y compris le transport et
l'amortissement à `λ` fixé, tendent vers zéro. Le terme principal
`∫p²uₙ″vₙ″` tend, par identité trigonométrique et lemme de
Riemann–Lebesgue, vers

`J = ∫₀¹ p(x)² cos(4πx) dx = 9(5−2π²)/(16π⁶) ≈ −0,00862378`.

L'identité exacte de cette intégrale est certifiée par le théorème
`edp079_induration_fourier_witness` de
[EDP079FourierTailWitnessP10.lean](./EDP079FourierTailWitnessP10.lean).
Ce théorème ne formalise ni l'asymptotique des modes ni la limite de la
queue ci-dessous.

Le couplage discret correspondant vaut `−0,00870307` à `N=32` ; il
corrobore numériquement cette limite sans la certifier.

Par conséquent, pour tout `λ` et `ν` fixés, la norme opératorielle de
`(I−P_N)* T(λ) P_N : (H²₀,‖·″‖L²) → (H²₀,‖·″‖L²)*` a une limite
inférieure au moins `|J|` : elle ne peut pas être majorée uniformément
par une quantité tendant vers zéro sur **tous** les vecteurs normalisés
de `P_N`. Cette preuve analytique n'est pas formalisée dans Lean. Elle
n'exclut pas une petite queue pour une suite particulière de vecteurs
propres approchés, sous une régularité supplémentaire appropriée. Ici
`(I−P_N)*` désigne l'action adjointe sur le dual.

Pour l'opérateur infini restent notamment à construire le crayon et sa
résolvante sur les espaces adéquats, une borne **certifiée** du résidu du
mode considéré, et une validation spectrale adaptée à la non-normalité. Aucun
écart spectral maximal ni instabilité infinie n'est actuellement certifié.

## Signature proposée : déstabilisation puis restabilisation

**Résultats formels.** Dans
[EDP079TransportInstabilityP10.lean](./EDP079TransportInstabilityP10.lean),
les deux fonctions polynomiales encastrées, leurs dérivées et les
intégrales de masse, de pente, de transport et de la hessienne physique
sont maintenant prouvées exactement dans Lean. Le théorème
`edp079_physical_projected_exponential_growth` construit une solution
modale complexe exponentiellement croissante de la projection à deux
modes pour `κ=9000`, `ν=0`, sans hypothèse externe.

Dans [EDP079ZieglerP10.lean](./EDP079ZieglerP10.lean),
`edp079_ziegler_physical_damping_destabilizes` démontre directement,
pour la **même projection physique** à `κ=6500`, que toutes les racines
ont une partie réelle strictement négative quand `ν=0`, tandis qu'une
racine a une partie réelle strictement positive quand `ν=1/10`. Les
preuves utilisent des identités rationnelles et des arguments sur les
parties réelle et imaginaire ; elles ne supposent pas un critère de
Routh–Hurwitz. La source et le fond sont maintenus fixes quand `ν` varie.
Le résultat est rigoureux à deux modes, pas pour l'opérateur infini.

**Cartographie numérique Hermite `M=120`.** Les valeurs suivantes sont
des estimations sans dimension, pour `L=ρ=γ=c=1`, `ε=13` :

| ν | seuil observé κ | pulsation ω |
|---:|---:|---:|
| 0 | 8288,31 | 188,964 |
| 0,0001 | 8288,29 | 188,831 |
| 0,001 | 8286,27 | 187,658 |
| 0,005 | 8246,15 | 182,814 |
| 0,01 | 8153,83 | 177,563 |
| 0,02 | 7927,17 | 169,290 |
| 0,05 | 7361,47 | 155,061 |
| 0,1 | 6857,87 | 145,026 |
| 0,2 | 6447,17 | 137,738 |
| 0,5 | 6129,91 | 132,271 |
| 1 | 6063,11 | 130,284 |
| 2 | 6239,26 | 129,497 |
| 5 | 7664,10 | 130,556 |

Un minimum **numérique candidat**, recherché sur `[0,5; 2]`, vaut
`ν≈0,927`, `κ≈6061,88`, `ω≈130,44`. La remontée est observée sur la
grille, mais ni ce minimum, même sur cet intervalle, ni le minimum global
sur `ν≥0` ne sont certifiés. Les pulsations trouvées sont non nulles :
les passages détectés sont oscillants ; cela n'exclut pas un autre passage
non détecté. Les maillages `M=40,80,120` concordent aussi pour des
viscosités choisies autour du minimum et à `ν=5`. La
[figure](./edp079_viscosity_threshold.png) et
[les données](./edp079_independent_spectrum_results.json) conservent
la courbe et les contrôles QZ. Les résidus aux fortes viscosités
atteignent environ `2e-7` à `M=120` : il ne s'agit pas de bornes
certifiées. Le contrôle par spectre complet reste échantillonné, pas
une preuve de premier passage global.

**Observable falsifiable proposé.** À `κ=6500` fixé, le calcul QZ complet
à `M=120` prédit pour le mode le plus à droite :

| ν | Re λ | Im λ en valeur absolue | régime linéaire |
|---:|---:|---:|---|
| 0,1 | −0,221 | 138,696 | décroissance |
| 0,2 | +0,054 | 138,628 | croissance |
| 0,5 | +0,801 | 138,169 | croissance |
| 5 | −6,846 | 120,259 | décroissance |

Une expérience pourrait mesurer le signe de la pente de `log(amplitude)`
après une petite perturbation et la fréquence d'oscillation, en variant
l'amortissement interne tout en contrôlant indépendamment le transport,
la rigidité, les conditions de bord et le fond. La séquence attendue est
**stable → instable → stable**. Il faut calibrer les paramètres et le
temps physique `T₀` : la fréquence en hertz vaut `ω/(2πT₀)` et le temps
d'enveloppe vaut `T₀/|Re λ|`. Sans cette calibration, ces nombres ne sont
ni des hertz ni des secondes. Un résultat expérimental contradictoire
invaliderait la prédiction pour les conditions considérées ; un accord
ne prouverait pas l'unicité de l'EDP 079, car d'autres systèmes
non conservatifs peuvent partager cette signature.

## Vérification croisée Hermite et certificat rationnel

[edp079_independent_spectrum.py](./edp079_independent_spectrum.py) utilise
des éléments finis cubiques d'Hermite `C¹` sur un maillage uniforme, sans
fonction propre biharmonique. Les deux degrés de liberté de chaque extrémité
sont éliminés : déplacement et pente y sont exactement nuls. La quadrature
de Gauss à six points intègre exactement les polynômes élémentaires en
arithmétique exacte ; les calculs effectifs utilisent `float64`.
Les paramètres sont ceux de la section suivante, avec
`D = γM + ν ∫φᵢ'φⱼ'`, `γ=1` et un fond maintenu par une source fixe
à chaque valeur de `κ`.

| Éléments M | κ, ν=0 | ω, ν=0 | κ, ν=0,0001 | κ, ν=0,001 | κ, ν=0,01 |
|---:|---:|---:|---:|---:|---:|
| 20 | 8288,31123 | 188,96260 | 8288,29086 | 8286,26585 | 8153,839 |
| 40 | 8288,31141 | 188,96369 | 8288,29103 | 8286,26591 | 8153,830 |
| 80 | 8288,31149 | 188,96376 | 8288,29111 | 8286,26598 | 8153,829 |
| 120 | 8288,31149 | 188,96377 | 8288,29112 | 8286,26598 | 8153,829 |

À `M=120`, les fréquences pour les trois valeurs positives de `ν`
sont respectivement environ `188,83145`, `187,65789`, `177,56259`.
Les résultats à `ν=0` concordent avec la limite apparente de Galerkin
de la section suivante. Dans cette plage, augmenter `ν` **abaisse**
légèrement le seuil observé, sans supprimer l'instabilité ; ceci ne
démontre aucune monotonie générale ni l'existence ou l'absence d'un
éventuel `νcrit`.

La recherche cible huit valeurs propres proches de `190i`, échantillonne
`κ` par pas de 500 jusqu'à 30000 puis raffine le premier changement de
signe observé. Un QZ dense de tout le crayon vérifie la stabilité à `0`,
à la moitié du seuil et juste sous celui-ci, puis l'instabilité juste
au-dessus, pour `M=20,120` et chaque `ν` ; pour `M=20`, il contrôle
également tout le spectre aux points précoces espacés de 500. Les résidus et ces contrôles
sont conservés dans [les résultats JSON](./edp079_independent_spectrum_results.json).
Ces vérifications ne certifient pas l'absence d'un passage plus précoce
entre échantillons ou hors de la fenêtre spectrale ciblée, ni la limite
infinie. Le raffinement en maillage finit par subir le conditionnement
en double précision ; les chiffres affichés ne sont pas des intervalles.

[EDP079TransportInstabilityP10.lean](./EDP079TransportInstabilityP10.lean)
prouve qu'à `κ=9000`, le crayon rationnel
`M=diag(1/630,1/6930)`, `D=M`,
`K=diag(804/77,37244/5005)`, `G₁₂=1/630=-G₂₁`
possède une racine complexe de partie réelle strictement positive et un
vecteur propre non nul. Il s'agit d'une troncature de dimension deux,
distincte des deux premiers modes biharmoniques : les fonctions de Ritz
sont `f=x²(1-x)²`, `g=(2x-1)f`. L'identification des coefficients
aux intégrales de la hessienne exacte, de la masse et du transport est
maintenant aussi formalisée sous Lean, ainsi que l'existence d'une
trajectoire exponentielle de la projection. Le seuil de cette troncature
est numériquement `≈6782,76` ; il ne faut pas le confondre avec celui de
la base biharmonique à deux modes ou avec la limite estimée. Aucune
conclusion expérimentale ni preuve spectrale infinie n'en découle.

## Transport réel : subordination et stabilité tangentielle conditionnelle

[EDP079RealTransportP10.lean](./EDP079RealTransportP10.lean) démontre,
sur les tests réguliers encastrés `u, v` et indépendamment de la dimension
de Galerkin, les inégalités suivantes. Avec
`U²=∫(u²+uₓ²+uₓₓ²)` et `V²=∫v²` :

```text
|κ ∫ uₓ v| ≤ |κ| L (∫uₓₓ²)^(1/2) V ≤ |κ| L U V,
|κ ∫ uₓ v| ≤ η U² + κ² L²/(4η) V²       pour tout η > 0.
```

Le coefficient de forme devant `U²` étant arbitrairement petit, ceci est
une subordination infinitésimale **au sens de ces formes** ; ce n'est pas
encore un théorème de bornitude relative d'opérateurs fermés sur leur
domaine. L'identité `∫uₓu=0` et l'antisymétrie des entrées modales sont
formalisées dans `EDP079LinearSpectrumP10.lean`. Le terme
`∫uₓuₜ` ne s'annule pas en général.

### Décroissance certifiée pour les troncatures tangentes

`edp079_tangent_weak_lyapunov_derivative` démontre la dérivée exacte
depuis une équation tangentielle faible pour des formes bilinéaires
continues, en utilisant explicitement l'annulation diagonale de transport.
`edp079Galerkin_transport_self_eq_zero` démontre séparément cette annulation
pour les champs Galerkin encastrés. Les constantes `δ`, `κcrit`, `μ`,
leur positivité et les conditions algébriques d'absorption découlant
de `|κ|<κcrit` sont également certifiées. Enfin,
Dans [EDP079TangentGalerkinP10.lean](./EDP079TangentGalerkinP10.lean),
`edp079_tangent_galerkin_exact_hessian_decay` déduit la décroissance
uniforme de l'équation faible d'une trajectoire Galerkin et des identités
représentant les formes de masse, de dissipation, de transport et la
hessienne exacte par leurs intégrales physiques. Il démontre les bornes
de rigidité et utilise l'annulation diagonale, l'équivalence de Lyapunov
et l'absorption, sans les postuler. Les identités de représentation des
quatre formes et l'équation modale restent des hypothèses explicites :
leur construction à partir de matrices concrètes et l'existence des
trajectoires ne sont pas établies par ce théorème.
Sur un espace de Galerkin de fonctions régulièrement encastrées, supposons
la masse `ρ>0` constante, `γ,ν≥0`, `γ+ν>0`, `L>0`, et la forme
symétrique tangentielle `Q` telle que `α U² ≤ Q(u) ≤ β U²`, avec
`α,β>0`. Pour la flexion et l'induration sans potentiel supplémentaire,
le certificat précédent fournit `α`, et des bornes `|u₀ₓ|≤P`,
`|u₀ₓₓ|≤W` fournissent le majorant certifié
`β=ε+c(2W²+8P²)`, sous `c≥0`.
Si un potentiel est ajouté, sa hessienne et ses bornes doivent être
comptées séparément. Le fond est stationnaire avec une source convenable,
maintenue fixe lors de la linéarisation.

Pour `u'=v`, l'équation faible tangentielle a les termes
`ρv' + γv - νvₓₓ + K(u₀)u + κuₓ = 0`, projetés sur le même espace.
Posons

```text
d = γ + ν/(2L²)
δ = min{ (1/2)√(α/ρ), α/[4(νL²+1)],
         d/[4(ρ+γ²/α+1)] }
κcrit = √(δαd/(4L²))
c₁ = (1/4) min(ρ,1)
c₂ = (3/4) max(ρ,β/α)
r = min(d/2,δ/4),    μ = r/c₂
E = V² + αU²
ℒ = (ρV²+Q(u))/2 + δρ∫uv.
```

Toutes ces constantes nécessaires sont strictement positives. Par
Cauchy–Schwarz et le choix de `δ`, `c₁E ≤ ℒ ≤ c₂E`. En écrivant
`Vₓ²=∫vₓ²`, sa dérivée exacte est

```text
ℒ' = -γV² -νVₓ² -κ∫uₓv
     + δ[ρV² - Q(u) -γ∫uv -ν∫uₓvₓ -κ∫uₓu].
```

Le dernier terme est nul. L'encastrement de `v` donne
`V²≤L²Vₓ²`. On réserve la moitié de la viscosité à l'absorption
du terme `δν∫uₓvₓ`, et l'autre moitié contribue à `d`. Young donne
ensuite, avec `|κ|<κcrit`,

```text
ℒ' ≤ -[d-δρ-δγ²/α-κ²L²/(δα)]V²
      -[δα/2-δ²νL²/2]U²
    ≤ -(d/2)V² -(δα/4)U² ≤ -rE ≤ -μℒ.
```

Par intégration, `ℒ(t)≤ℒ(0) exp(-μt)`, et les constantes sont
indépendantes du nombre de modes. Le choix couvre aussi le cas
`γ=0, ν>0` ; il exige que les vitesses Galerkin appartiennent elles
aussi à l'espace encastré. Ce calcul ne prouve ni le passage à la
dimension infinie, ni la stabilité non linéaire locale, ni la génération
d'un semi-groupe. Pour le profil polynomial précédent avec `ρ=γ=L=1`,
`ν=0`, `α=1/3`, `P=W=2`, la formule certifiée donne `β=53`, `δ=1/20`,
`κcrit=1/√240≈0,0645497` et `μ=1/9540`.

### Frontière spectrale intrinsèque : expérience numérique reproductible

[edp079_real_transport_spectrum.py](./edp079_real_transport_spectrum.py)
assemble les intégrales des premières fonctions encastrées
biharmoniques effectivement définies dans
`EDP079ConcreteBiharmonicP9.lean`. Il utilise leurs racines positives de
`cosh(b) cos(b)=1`, leurs dérivées, la hessienne complète d'induration
autour de `u₀=x²(1−x)²` et le transport `Gᵢⱼ=∫φᵢφⱼ'`. La source
stationnaire doit être ajustée lorsque `κ` change ; à chaque point elle
est fixe pendant la linéarisation. Paramètres sans dimension :
`L=ρ=γ=c=1`, `ε=13`, `ν=0`, aucun potentiel supplémentaire.
Le crayon évalué est `λ²M+λM+K+κG`, et non le modèle diagonal en
`-κ∂ₓₓ`. Les fonctions hyperboliques, racines et matrices sont évaluées
en précision arbitraire avec Gauss–Legendre à `(120 points, 60 chiffres)`
et `(160 points, 80 chiffres)`. Les écarts absolus maximaux entre matrices
valent environ `9,4e-42` pour `M`, `1,3e-33` pour `K` et `2,6e-40`
pour `G`. Ces comparaisons ne sont pas des bornes d'erreur certifiées.

Le calcul détecte les candidats par le second composé additif du générateur
et un problème de valeurs propres généralisé QZ en double précision ;
il filtre ensuite les candidats par le spectre original, vérifie le signe
de part et d'autre et teste 65 points pré-critiques. Chaque croisement est
raffiné en résolvant le déterminant complexe à 70 chiffres de travail ;
la comparaison avec le calcul 120/60 donne un écart inférieur à `6e-40`
sur le seuil jusqu'à `N=16`. La sélection initiale des candidats et les
vecteurs propres demeurent en double précision : les candidats trouvés et
le caractère de premier passage sont numériques, pas certifiés.

| N | premier passage numérique κ | fréquence Im λ |
|---:|---:|---:|
| 2 | 6433,803918 | 167,436717 |
| 3 | 8633,663629 | 192,056899 |
| 4 | 8217,095615 | 188,207399 |
| 5 | 8298,151787 | 189,030014 |
| 6 | 8282,755503 | 188,903503 |
| 8 | 8287,507823 | 188,954822 |
| 10 | 8288,139396 | 188,961803 |
| 12 | 8288,263567 | 188,963207 |
| 16 | 8288,305274 | 188,963691 |

Un ajustement indicatif `κ∞ + a N^(-p)` donne `κ∞≈8288,316`, `p≈6,71`
pour `N≥6`, et `κ∞≈8288,312`, `p≈6,90` pour `N≥8`. Le petit nombre
de points ne permet ni de certifier la limite ni d'exclure une autre
asymptotique. Le conditionnement 2 de `M` est environ 1, celui de `K`
atteint `1,44e4` à `N=16` ; le conditionnement de la valeur propre
critique du générateur est alors environ `170`. Le résidu relatif du
crayon est inférieur à `1,4e-15` pour tous les rangs examinés.

Les profils complexes normalisés, leurs coefficients modaux, les fréquences,
conditionnements et ajustements sont conservés dans
[edp079_real_transport_spectrum_results.json](./edp079_real_transport_spectrum_results.json).
Le recouvrement en norme `L²` entre les profils `N=12` et `N=16`,
estimé sur 101 points, est `0,9999999983`. À `N=16`, les trois premiers
coefficients portent environ `99,87 %` de la norme modale, les trois
derniers environ `1,2e-9` : le mode critique observé n'est pas concentré
en bord de troncature. Ces observations **favorisent le cas B** plutôt
qu'un artefact de haute fréquence, mais ne tranchent pas rigoureusement
entre A et B pour l'opérateur infini : il faut une preuve de convergence
spectrale sans pollution ou un certificat validé de valeur propre, ainsi
que l'analyse du domaine de l'opérateur. Aucun résultat expérimental
n'est affirmé.

## Coercivité tangentielle locale et limites dynamiques

[EDP079LocalTangentCoercivityP10.lean](./EDP079LocalTangentCoercivityP10.lean)
complète les certificats particuliers déjà présents dans
`EDP079ForcedLinearizationP10.lean`. Pour `c ≥ 0`, une borne
`|u₀ₓ| ≤ P` et `3cP² < ε`, l'identité de carré donne, pour des jets
continus et des tests encastrés réguliers sur `[0,L]`,

```text
Q(v) ≥ (ε − 3cP²) ∫₀ᴸ |vₓₓ|²
     ≥ [(ε − 3cP²)/(1+L²+L⁴)] ∫₀ᴸ (|v|²+|vₓ|²+|vₓₓ|²).
```

Cette estimation est plus forte que la condition demandant aussi une
borne sur `u₀ₓₓ` : celle-ci n'intervient pas dans la minoration, car le
terme qui la contient est inclus dans un carré non négatif. Les énoncés
formalisés supposent ici des jets de fond continus ; ils ne démontrent
pas encore l'extension de la forme à tout le complété de courbure ni
son identification à l'espace usuel de traces `H₀²`.

Pour `u₀=x²(1−x)²`, `L=1`, `ε=13`, `c=1` et `P=2`, le profil est
non nul et encastré et le coefficient devant la norme complète vaut
exactement `1/3`. C'est un certificat uniforme sur les tests réguliers,
complémentaire du contre-exemple négatif ci-dessous ; ce n'est pas une
stabilité automatique de tous les fonds. Pour interpréter ce profil comme
solution stationnaire, la source extérieure explicite de
`EDP079StationaryForcedP10.lean` est nécessaire ; le certificat ne dit pas
qu'il résout l'équation non forcée.

`edp079_stationary_one_mode_exponential_decay` traite le système
**linéarisé à un mode** de ce fond polynomial. Sous masse modale et
intégrale de pente strictement positives, masse volumique positive,
coefficients d'amortissement non négatifs et au moins un strictement
positif, le théorème établit la décroissance exponentielle d'une
fonctionnelle positive définie. La trajectoire vérifie explicitement
l'oscillateur modal affiché dans l'énoncé ; ceci n'est pas une preuve
de stabilité non linéaire ni d'un semi-groupe infini.

La coercivité de la partie symétrique et un amortissement strictement
positif ne suffisent pas à eux seuls avec un transport positionnel
antisymétrique arbitraire : le même fichier certifie un contre-exemple
abstrait à deux modes `M=I`, `D=2I`, `K=I+[[0,8],[-8,0]]`, avec
racine `1+2i`. Il ne s'agit pas d'une projection réalisée de l'EDP.
Une preuve multimodale pour le transport de l'EDP exige des hypothèses
supplémentaires ou un argument de stabilité spécifique.

## Instabilité tangentielle de Galerkin avec induration positive

[EDP079IndurationNegativeP10.lean](./EDP079IndurationNegativeP10.lean)
construit sur `[0,2]` un fond et une direction polynomiaux encastrés.
Pour `ε = 1/2`, `c = 1` et sans potentiel, la direction est non nulle et
sa rigidité tangentielle vaut exactement `-804633594112/1673196525`.
La preuve Lean intègre une primitive polynomiale et vérifie les coefficients
par calcul exact ; elle ne repose pas sur une intégration numérique.
De plus, `compact_scaled_negative_stiffness` montre que pour tout coefficient
de flexion `ε ≥ 0` et tout `c > 0`, un multiple positif du même fond encastré
conserve une direction tangentielle de rigidité strictement négative. Cette
conclusion exclut une coercivité uniforme sur tous les fonds de ce type ;
elle ne dit pas que tous les fonds ou toutes les données sont instables.

[EDP079GalerkinRayleighP10.lean](./EDP079GalerkinRayleighP10.lean)
montre en dimension finie que, si `M` est symétrique définie positive,
`D` symétrique positive ou semi-définie, `K` symétrique et
`vᵀKv < 0`, le crayon `λ²M + λD + K` possède pour `λ > 0` un noyau
non trivial, donc un déterminant nul. La preuve utilise le minimum de la
forme quadratique sur une sphère compacte, pas l'annulation de sa valeur
sur un seul vecteur. Le noyau fournit une solution exponentiellement
croissante. `compact_p10_matrix_exponential_mode` applique ce résultat à la
projection sur la direction polynomiale, avec ses matrices de masse,
d'amortissement et de rigidité effectives.

[EDP079CompactForcedP10.lean](./EDP079CompactForcedP10.lean) donne une source
polynomiale continue et démontre l'équation stationnaire faible contre tous
les tests encastrés P10. Pour tout coefficient constant `κ`, le transport
disparaît exactement dans cette projection à un mode : des coefficients
initiaux de déplacement et de vitesse arbitrairement petits produisent une
solution exponentiellement croissante du système de Galerkin linéarisé.

Le résultat matriciel général ci-dessus suppose une rigidité symétrique.
Pour une troncature à plusieurs modes avec transport antisymétrique,
[EDP079GalerkinTransportObstructionP10.lean](./EDP079GalerkinTransportObstructionP10.lean)
étudie le modèle abstrait `M = I`, `D = 4I`, partie symétrique
`diag(-1,3)` et transport `[[0,a],[-a,0]]`. Son crayon n'a aucune racine
dans le demi-plan droit fermé exactement lorsque `3 < a² < 20`. Il possède
une racine réelle positive si `a² < 3` et un mode complexe croissant si
`a² > 20` ; les deux seuils admettent respectivement les racines `0` et `i`.
Au-dessus du seuil supérieur, la partie réelle ou imaginaire de ce mode
fournit une trajectoire réelle non bornée, même pour des données initiales
arbitrairement petites. Les composantes peuvent osciller : leur valeur
absolue n'est pas affirmée tendre vers l'infini.
[EDP079GalerkinTransportLyapunovP10.lean](./EDP079GalerkinTransportLyapunovP10.lean)
prouve en outre la décroissance exponentielle de toutes les trajectoires
de ce modèle pour `a = 2`.

Ces conclusions concernent les troncatures indiquées : le modèle abstrait
à deux modes n'est pas réalisé ici par une projection de l'EDP. Elles ne
démontrent ni l'instabilité de l'EDP complète, ni celle de toute troncature
ou du fond stationnaire polynomial étudié ailleurs ; elles n'affaiblissent
pas à elles seules les hypothèses du théorème H1–H4.

## Fermeture dissipative pour les données d'énergie

Le résultat de réalisation
`edp079Galerkin_energy_datum_spectral_H2_H3`, dans
[EDP079GalerkinBendingChainP9.lean](./EDP079GalerkinBendingChainP9.lean),
construit une seule suite extraite de Galerkin et une solution faible
spectrale. Il suppose `L,T,ρ,ν,ε > 0`, `γ,c ≥ 0`, un potentiel
`P ≥ 0` vérifiant `P' = -Vprime`, `Vprime ∈ C¹`, et une donnée initiale
dans la complétion d'énergie encastrée pour le déplacement et dans `L²`
pour la vitesse. Avec `E` l'énergie initiale exacte et `Cᵥ` la constante
`edp079VirialA2Constant`, la condition quantitative est

```text
4 |c| L · (2 max(L P(0), E) exp(|κ| L T / √(ρε)) / ε) · Cᵥ < ε.
```

Cette condition est automatique si `c = 0`. Les phases initiales préparées,
les trajectoires finies, leurs bornes et l'extraction sont construites dans
la preuve ; elles ne sont pas ajoutées comme hypothèses pour ce théorème.
Sur les mêmes indices, Lean établit :

- **H1** : les équations modales de Galerkin sur `[0,T]` ;
- **H4** : la limite modale, la solution faible et la réalisation spectrale
  P7, comprenant Parseval et les bilans modaux et de jauge ;
- **H2** : les convergences fortes de `uₙ,tx` vers `q` et de `uₙ,t` vers
  `v` dans `L²((0,T)×(0,L))` ;
- **H3** : pour tout `η > 0`, un `δ > 0` contrôle uniformément en `n`
  l'intégrale de `|uₙ,tx|²` sur `(t,T)×(0,L)` lorsque `T-t < δ`.
  Les énergies totales de Galerkin à `T` convergent aussi vers l'énergie
  de bilan de la limite évaluée à `T`.

Le bilan faible inclut le potentiel et le travail signé de transport :
pour chaque test temporel admissible `φ`, nul en `T`,

```text
∫₀ᵀ -φ'(t) E(t) dt
 + ∫₀ᵀ φ(t) ∫₀ᴸ [νq² + γv² + κpv] dx dt = φ(0) E,
E(t) = ∫₀ᴸ [ρv²/2 + εw²/2 + c p²w²/2 + P(u)] dx,
```

où `p = uₓ`, `w = uₓₓ`, `v = uₜ` et `q = uₜₓ` sont les champs
limites. Les tests sont ceux de `EDP079P5EnergyTest` : non négatifs et
non croissants. La trace physique terminale complète, potentiel compris,
est identifiée à l'énergie de bilan dans
`EDP079P4ModalLimit.terminal_full_energy_balance` sous les hypothèses
de trace et de bilan mécanique énoncées par ce lemme ; celles-ci sont
construites dans la preuve de récupération.

La conclusion H3 exclut un atome **de dissipation visqueuse** à `T` sur
cette extraction. Elle ne constitue pas, à elle seule, une assertion de
convergence forte de toutes les composantes d'énergie aux traces terminales.
Le résultat ne traite pas les données ou paramètres hors de la condition
de petitesse ci-dessus.

Validation locale : `lake -f lakefile.lean --wfail build` réussit. Le
théorème de réalisation et l'égalité spectrale sont accessibles depuis
`MCDS`, `MCDS.EDP079Unifie` et `MCDS.MCDSGrandUnification` ; les audits
`#print axioms` n'indiquent que `propext`, `Classical.choice` et
`Quot.sound`. Le certificat `mcds_grand_unified_certificate` a les mêmes
axiomes standards, mais son énoncé n'inclut pas le théorème H1–H4 :
l'accès par import ne signifie pas qu'il en dépend.

## Pilotage Fusion — ordre opérationnel du 6 décembre 2026

L'addendum Fusion transmis le 6 décembre fixe les priorités R0–R6
ci-dessous. Sa numérotation prévaut ici sur celle de la version
`roadmap_updated` également transmise : cette dernière emploie les
mêmes étiquettes pour d'autres chantiers. Les deux documents sont des
références de pilotage ; ce registre du dépôt conserve les résultats
plus récents et ne doit pas être remplacé par leur historique antérieur.

| Priorité | Périmètre et état | Critère ou limite |
|---|---|---|
| **R0** | Certification maître et état du dépôt. `MCDS/CLAUDE.md` rapporte la cible `MCDS.MCDSGrandUnification` et le certificat conditionnel `MCDS.GrandUnification.mcds_grand_unified_certificate`. | Après migration des imports, le build maître `--wfail` réussit ; le certificat utilise les trois axiomes standards. L'import racine est également vérifié par `lean -E warning`. Les hypothèses du certificat demeurent. |
| **R1 — sous hypothèses P2/P4/P7** | Limite Galerkin–EDP et inégalité sous les bornes indiquées dans les cartes P2–P6. | Les bornes uniformes restent à dériver hors des hypothèses P2 ; une hypothèse uniforme n'est pas une borne démontrée. |
| **R2 — loi primaire conditionnelle certifiée** | `edp079P7_intrinsic_modal_rate_closed_on_phase_of_P2` exprime la loi modale dans la phase ; `edp079P7_intrinsic_evolution_phase_energy_of_P2` donne l'inégalité visqueuse entièrement spectrale sous P2/P4/P7. La force d'induration est localement lipschitzienne et sa dérivée au zéro est nulle. | Générateur infini complet sans hypothèse P2, égalité exacte générale et passage dynamique hors des bornes restent ouverts. |
| **R3 — opérateur de base fermé** | `EDP079WeakSobolevP9.lean` définit le domaine de Green, son inverse biharmonique, sa densité, sa symétrie, son graphe fermé et l'identification faible vers `H⁴∩H₀²`. `edp079_stationary_full_spatial_tangent_coercive` ajoute la forme tangentielle conditionnelle. | Le domaine variable linéarisé complet, la génération d'un semigroupe autour d'un fond et la stabilité dynamique restent ouverts. |
| **R4 — modal/complet partiel** | Le biharmonique libre possède domaine dense, spectre propre encastré complété et résultat Weyl/Mercer. `EDP079LinearSpectrumP10.lean` certifie une référence diagonale tension–flexion distincte et l'antisymétrie de la matrice du transport de l'EDP. `EDP079GronwallChain.lean` traite des modèles réduits sous leurs hypothèses. | La référence hybride ne représente pas le terme `κ u_x` ; déterminer le spectre de l'opérateur complet couplé avant toute conclusion sur les modes instables. |
| **R5 — projection primaire + unicité inverse** | Raccord continu libre : norme conservée, dérivées modales exactes, transport cylindrique différentiable et isométrie physique. Sous P2, les théorèmes P7→primaire donnent projection, loi modale primaire et bilan spectral. À l'état fixé, les coefficients déterminent uniquement les champs spatial, pente, courbure, vitesse et dérivée visqueuse synthétisée. | Existence réciproque primaire→P7 générale, accélération faible infinie, traces limites et jauge infinie restent ouvertes. |
| **R6 — fond local certifié** | `edp079_stationary_nontrivial`, `edp079_stationary_source_square_integrable`, `edp079_stationary_forced_weak_equation` et `edp079_stationary_forced_coercive_example` certifient un profil, une source admissible et une tangente coercive pour des paramètres explicites. | Ni existence globale, stabilité dynamique, spectre complet ni interprétation gravitationnelle/THz ne s'ensuivent. |

### Avancement Kelvin–Voigt

Les paragraphes de cette section retracent les étapes successives. Les
mentions de verrous encore ouverts décrivent l'état de ces étapes, non
le résultat final sous petitesse donné dans la section précédente.

Sous les équations projetées, les bornes uniformes et la petitesse
virielle, la courbure limite `w` admet une dérivée spatiale faible
`k ∈ L²` sur une sous-suite supplémentaire, sans condition de trace sur
`w`. La borne quartique virielle donne `w² ∈ L²` ; la pente limite `p`
est dans `L∞`. Le théorème
`edp079Galerkin_curvature_and_cubic_flux_gradients_of_virial` réunit sur
les mêmes indices `p²w ∈ L²`, `2pw² + p²k ∈ L²` et l'identité faible
`∂ₓ(p²w) = 2pw² + p²k`, pour des tests `L²` à traces spatiales nulles.
La bornitude des tests n'est plus supposée : une extraction faible `L²`
des carrés de courbure et leur convergence forte `L¹` identifient la
limite. La force se ramène aux couplages avec la valeur et le gradient
du test. Sous les hypothèses de solution faible et d'identification
modale, `edp079Galerkin_virial_dual_force_variable_test` permet sur un
ensemble commun de temps de tester par tout gradient complété, en
particulier par le relèvement de la vitesse. Les coefficients sont
`A = -νq + εk + c(pw²+p²k)` et `B = -γv - κp + Vprime(u)`. La règle de
chaîne d'induration et le bilan énergétique complet restent à
établir.

Dans [EDP079GalerkinDualProjectionP9.lean](./EDP079GalerkinDualProjectionP9.lean),
la projection est contrôlée pour les tests réguliers à déplacement nul aux
bords. La complétion de leurs gradients possède une reconstruction de
valeur continue, d'image dense dans `L²`. Son adjoint injectif fournit un
représentant dual **canonique**, continu en temps : sous P2 et petitesse
virielle, les représentants de la vitesse et de l'accélération admettent
une même sous-suite faiblement convergente en `L²` temporel, et la limite
de l'accélération est la dérivée distributionnelle de celle de la vitesse.
Sur la même sous-suite, cette identité est reliée à toute limite physique
faible de vitesse pour les tests spatiaux réguliers et temporels nuls aux
deux extrémités. Les hypothèses des théorèmes restent explicites.
Pour `L>0`, la complétion est exactement le sous-espace des gradients
`L²` de moyenne nulle ; la reconstruction est injective et son image
est exactement l'ensemble des champs `L²` à dérivée distributionnelle
`L²` et représentant absolument continu à traces spatiales nulles,
c'est-à-dire `H¹₀` dans cette caractérisation unidimensionnelle.
L'injection du pivot dans le représentant hilbertien du dual est
injective et d'image dense, et son couplage avec chaque gradient complété
coïncide avec le produit scalaire du pivot.
Pour `T>0`, la vitesse duale limite admet un représentant vectoriel
continu, primitive de Bochner de l'accélération. La borne cinétique de
Galerkin passe à la limite faible grâce à la fermeture convexe de l'image
d'une boule bornée du pivot. On obtient ainsi une trace dans le pivot,
bornée par `|ρ|√V` et faiblement continue sur `[0,T]`, pour la même
sous-suite (`edp079Galerkin_gradientForce_kinetic_pivot_trace`).
Cette trace correspond à la vitesse pondérée par `ρ`, pas encore à une
trace forte. Pour chaque test spatial régulier fixé, son moment est
identifié presque partout à celui de la limite physique lorsque les deux
limites utilisent les mêmes indices
(`edp079Galerkin_velocityGradientForce_physical_slice_ae`). Une famille
dénombrable de tests partage un ensemble de temps de pleine mesure. Les
valeurs des tests encastrés sont denses dans le pivot, et une famille
dénombrable dense en est extraite. La trace est donc égale presque partout
à la tranche physique pondérée par `ρ`, sur la même sous-suite
(`edp079Galerkin_pivot_trace_eq_physical_slice_ae`), sans hypothèse
supplémentaire de densité.
La dérivée spatiale faible P3 identifie ensuite les tranches à `H¹₀` et
leur gradient à la limite physique. Le carré de leur norme est intégrable ;
la continuité de la trace duale permet de construire un relèvement
mesurable dans `L²(0,T;H¹₀)` de la vitesse pondérée par `ρ`
(`edp079Galerkin_pivot_trace_gradient_memLp`), sans hypothèse de
convergence forte des tranches.
Pour `K = J*J`, la résolvante coercive `Rε = (εI + K)⁻¹` est construite
par Lax–Milgram. Les contractions `RεK` dans l'espace des gradients et
`JRεJ*` dans le pivot convergent fortement vers l'identité quand `ε → 0+`.
Sur l'image de `K`, l'erreur de `RεK` est majorée par `ε‖x‖`
([EDP079GalerkinDualProjectionP9.lean](./EDP079GalerkinDualProjectionP9.lean)).
La résolvante est symétrique et l'identité de dérivation ponctuelle de
`⟨V,RεV⟩` est démontrée aux temps où `V` est dérivable.
La primitive vectorielle d'une accélération intégrable est absolument
continue, ce qui donne aussi le bilan intégré régularisé. Les termes
aux traces fixes et le couplage dual intégré convergent. Leur assemblage
donne `edp079H1_pivot_chain_rule`, sous les hypothèses explicitées sur la
trajectoire duale, son relèvement et les deux traces du pivot.
`edp079Galerkin_strong_pivot_trace_and_chain` raccorde ces données à la
même sous-suite de Galerkin et établit la continuité forte du pivot sur
`[0,T]`. La trace correspond à `ρ` fois la vitesse physique. Pour une
solution faible P4 correspondante et `ρ > 0`, cette trace vérifie
`U 0 = ρ • u₁` et son moment satisfait le bilan modal à tout temps.
L'accélération duale est l'opposé de la force modale presque partout en
temps pour chaque test régulier fixé ; l'ensemble exceptionnel peut
dépendre du test. Le théorème
`edp079Galerkin_weak_solution_kinetic_chain_and_force` rassemble ces
propriétés et la règle cinétique initialisée sur une même sous-suite.
Le test variable par la vitesse est désormais raccordé sous les
hypothèses virielle précisées ci-dessus. L'injectivité de la
reconstruction identifie le gradient du relèvement cinétique à `ρq` ;
son couplage avec la force vaut presque partout
`ρ(∫Aq + ∫Bv)`. Cette expression s'insère dans le bilan cinétique à
chaque temps, y compris aux extrémités
(`edp079P4_velocity_lift_gradient_ae`,
`edp079P4_dual_force_velocity_work_ae` et
`edp079P4_kinetic_balance_of_velocity_work`).
La dérivée temporelle faible de la pente et le relèvement mesurable de
`q` donnent maintenant une trace `P ∈ AC([0,T];L²_x)` avec `Pₜ=q` au
sens du relèvement. Sous la borne uniforme et la convergence de
courbure de Galerkin, cette trace possède à chaque temps une courbure
bornée, faiblement continue, qui coïncide presque partout avec la
courbure physique (`edp079P4_weak_solution_slope_time_trace` et
`edp079Galerkin_slope_curvature_weak_trace`).
Dans [EDP079GalerkinBendingChainP9.lean](./EDP079GalerkinBendingChainP9.lean),
une règle de chaîne faible obtenue par résolvante donne
`‖W(t)‖² - ‖W(s)‖² = -2∫ₛᵗ∫qk` et la continuité forte de la courbure
limite sur `[0,T]`. Le théorème
`edp079Galerkin_virial_weak_bending_balance` assemble ces propriétés sous
les hypothèses affichées de solution faible, de bornes de Galerkin et de
petitesse virielle. La convergence forte des traces des approximations
n'est pas établie.
Sous une décomposition explicite du travail cinétique avec reste
intégrable, `edp079P4_kinetic_bending_balance` combine les deux chaînes
et élimine le travail de flexion. Le reste contient l'induration et
n'est pas encore identifié comme une dérivée d'énergie.
Si la règle de chaîne d'induration et la décomposition du travail sont
fournies, `edp079P4_kinetic_bending_induration_balance` assemble aussi
l'énergie quartique ; cette conclusion reste conditionnelle.
La relation spatiale faible et la continuité de la pente imposent sa
moyenne nulle à tout temps ; la courbure limite appartient alors à
l'espace de courbure encastrée, avec ses deux contraintes de moments.
Sa trace y est fortement continue et ses deux reconstructions de pente
coïncident. `edp079P4_weak_solution_induration_energy_trace` en déduit
une trace continue de l'énergie quartique `c/2 ∫ p²w²`, égale presque
partout à l'énergie physique. Ces conclusions utilisent les hypothèses
explicites des traces faibles et fortes ; elles ne donnent pas encore
la dérivée temporelle de cette énergie.
Le passage à la limite du travail cubique est formalisé séparément par
`edp079P4_cubic_velocity_work_tendsto` : les pentes sont uniformément
bornées et convergent en mesure, tandis que les carrés de courbure,
les gradients de courbure et les gradients de vitesse convergent
fortement dans `L²`.
La convergence forte `L⁴` de la courbure entraîne celle de son carré
dans `L²` et suffit donc à ce passage au travail cubique
(`edp079P4_cubic_velocity_work_tendsto_of_L4`).
La mollification temporelle explicite de la trace de courbure encastrée
est lisse et converge uniformément en temps, donc aussi en pente
reconstruite uniforme en espace. Une intégration par parties spatiale
établit la dérivée de l'énergie régularisée sous des hypothèses
explicites sur les représentants ; son bilan intégré est donné par
`edp079P4_regularized_induration_energy_balance`.
`edp079P4_induration_balance_of_L4_regularization` passe ensuite à la
limite des bilans sous les convergences fortes et les hypothèses
affichées. Le raccord de la mollification concrète au bilan limite reste
à compléter.
Une partie de ce verrou est maintenant formalisée : la commutation avec
l'opérateur spatial dual et le relèvement `L²` du gradient est établie
sur les fenêtres intérieures. La moyenne des translations des classes
`L²` est identifiée à la convolution ponctuelle par Fubini et par
l'intégration continue sur les ensembles de mesure finie. Le théorème
`edp079P4_L2_lift_temporal_mollification_strong_on_interval` montre que
tout relèvement temporel `L²` prolongé par zéro converge fortement après
mollification, notamment les relèvements de `k` et `q`. L'estimation
`∫b⁴ ≤ 9 A²∫(b')²`, étendue aux représentants
absolument continus, donne un critère de convergence forte `L⁴` à partir
de la convergence uniforme de la différence de pente et d'une borne
uniforme des gradients de courbure
(`edp079P4_strong_L4_of_uniform_slope_and_gradient_bound`).
La dérivée temporelle mollifiée et des représentants spatiaux sont
identifiés sur les fenêtres intérieures. Le bilan régularisé à taux
continu et son identification ponctuelle au travail spatial sont réunis
dans `edp079P4_mollified_induration_balance_with_spatial_work`.
Les théorèmes `edp079P4_spacetime_memLp_of_bochnerslices` et
`edp079P4_spacetime_bochnerslice_norm_sq` relient les normes
espace-temps aux normes Bochner. En conséquence,
`edp079P4_mollified_bochnerslices_spacetime_strong` donne la
convergence forte espace-temps des relèvements mollifiés dès que leurs
représentants sont conjointement mesurables et identifiés par tranches.
`edp079P4_joint_weak_spatial_representative` construit maintenant un
représentant conjointement mesurable, absolument continu en espace
sur presque toute tranche et muni de la dérivée faible prescrite.
Sa dérivée spatiale est conjointement mesurable et sa norme `L²`
espace-temps coïncide avec celle du gradient Bochner.
`edp079P4_clamped_curvature_joint_memLp_four` donne `w ∈ L⁴` sans
hypothèse quartique supplémentaire.
`edp079P4_clamped_curvature_joint_strong_L4_of_uniform` obtient la
convergence forte `L⁴` à partir de la convergence uniforme des
courbures, de la convergence forte `L²` des gradients Bochner et de
leurs relations de dérivée faible.
`edp079P4_clamped_trace_mollified_joint_strong_L4_interior` applique ce
critère aux mollifications concrètes sur toute fenêtre strictement
intérieure, après translation du temps et suppression d'un nombre fini
d'indices ; les gradients de courbure convergent aussi fortement dans
`L²`. `edp079P4_mollified_cubic_work_tendsto_interior` construit les
représentants du gradient de vitesse et démontre la convergence ainsi
que l'intégrabilité du travail cubique. En combinant ce résultat au
bilan mollifié, `edp079P4_weak_induration_balance_interior` établit
la règle de chaîne de l'induration sur toute fenêtre fermée strictement
intérieure, sous les hypothèses explicites de l'énoncé.
`edp079P4_global_cubic_work_integrable` construit un représentant
commun de la vitesse et un travail cubique intégrable sur tout le
domaine. Par identification des représentants sur chaque tranche et
prolongement du bilan intérieur par continuité,
`edp079P4_weak_induration_balance_global` établit la règle de chaîne de
l'induration jusqu'aux deux extrémités, sous les hypothèses de trace et
de pivot de son énoncé. Sa variante
`edp079P4_weak_induration_balance_global_of_trace` construit le
prolongement et la convergence des mollifications à partir de la trace
continue sur l'intervalle. Sous identification des tranches,
`edp079P4_canonical_induration_fields_eq_physical` raccorde les
représentants aux champs physiques et
`edp079P4_weak_induration_balance_physical` donne leur bilan global.
`edp079P4_split_dual_velocity_work_ae` décompose le travail dual et
`edp079P4_residual_velocity_work_integrable` établit l'intégrabilité
du résidu physique.
`edp079P4_kinetic_bending_induration_balance_of_physical_trace`
assemble les énergies sans supposer séparément la règle d'induration,
à partir du travail dual physique de
`edp079P4_dual_force_velocity_work_ae` et des hypothèses affichées.
La convergence uniforme des mollifications de la trace de courbure n'est
plus une hypothèse distincte dans ce bilan ni dans les bilans
`edp079P4_weak_induration_balance_global` et
`edp079P4_weak_induration_balance_physical` :
`edp079P4_continuous_temporal_mollification_uniform` la déduit de la
continuité de la trace sur un intervalle compact.
Il reste à raccorder toutes ces hypothèses sur une même solution de
Galerkin, à identifier le potentiel à chaque temps, à fermer l'égalité
énergétique non linéaire complète et à exclure la concentration
terminale des approximations ; la continuité forte de la seule limite
ne suffit pas à les établir.

Un pont supplémentaire est formalisé dans
`EDP079GalerkinBendingChainP9.lean` par
`edp079P4_full_weak_energy_equality_same_subsequence` : il combine le
bilan mécanique testé et `edp079P6_potential_chain` pour obtenir l'égalité
pondérée avec `P(u)`. Le modal-limit `M` et les données préparées `I`
restent communs, donc aucun changement de sous-suite n'est introduit.
Le bilan mécanique testé demeure toutefois une hypothèse explicite et
n'est pas encore dérivé de la construction Galerkin jointe. De même,
`edp079Virial_terminal_dissipation_iff_energy_drop` caractérise la
disparition du défaut terminal par la petitesse uniforme des chutes
d'énergie, mais ne prouve pas cette petitesse. La récupération de
dissipation sur cette sous-suite et le contrôle de l'énergie terminale
des approximations restent ouverts ; aucune absence de concentration
terminale n'est donc revendiquée.

Un raccord modal terminal supplémentaire est maintenant formalisé dans
`EDP079GalerkinP4ModalWeak.lean`. Pour chaque mode, le coefficient de vitesse
de Galerkin converge à `t=T` vers la trace modale continue ; les sommes finies
de carrés convergent et une borne cinétique uniforme implique que la trace
terminale appartient à `ℓ²`. L'identité de Parseval identifie exactement le
reste après les `K` premiers modes à la queue finie de l'approximation.
`terminal_velocity_tail_vanishes_of_energy_recovery` prouve que cette queue
est uniformément petite si l'énergie cinétique totale terminale converge et
si sa limite est exactement la somme des carrés de la trace modale. Cette
récupération terminale totale n'est pas encore déduite des hypothèses P4/P5 :
le théorème est conditionnel et H3 reste ouvert.

Le pont abstrait `edp079P5_terminal_energy_tendsto_of_uniform_drop`,
dans `EDP079GalerkinEnergyDefectP9.lean`, précise une étape intermédiaire :
si les énergies convergent à chaque temps intérieur, si leur limite possède
une trace continue à gauche en `T`, si les chutes terminales sont petites
uniformément et si le drift opposé est linéaire en `T-s`, alors les énergies
totales convergent aussi à `T`. La borne de dissipation terminale uniforme
équivaut déjà à la petitesse uniforme des chutes par
`edp079Virial_terminal_dissipation_iff_energy_drop`. Il reste à établir ces
hypothèses à partir des équations de Galerkin et à identifier la limite
terminale à la somme modale ; ce pont abstrait ne ferme donc pas H3 à lui seul.

Le lemme `edp079P5_galerkin_terminal_energy_tendsto_of_uniform_dissipation`
instancie maintenant ce pont pour la famille de Galerkin : l'équivalence
virielle fournit la petitesse uniforme des chutes d'énergie, et la borne
virielle inférieure fournit le drift linéaire requis. Sous convergence de
l'énergie à chaque temps intérieur, trace gauche de l'énergie limite et
dissipation visqueuse uniformément petite sur les intervalles terminaux, il
conclut à la convergence de l'énergie totale à `T`. Il ne démontre pas à lui
seul la prémisse de petitesse uniforme de la dissipation terminale ; ce verrou
équivalent de H3, ainsi que l'identification de l'énergie terminale à la masse
modale, restent ouverts.

Un raccord H2–H3 plus précis est maintenant établi sur la même sous-suite.
`edp079P5_velocityX_strong_iff_full_terminal_tail_of_local_error`
prouve que, si la convergence forte du gradient de vitesse est acquise sur
chaque intervalle strictement intérieur, sa convergence forte globale est
équivalente à la petitesse uniforme de la dissipation terminale sur toute
la sous-suite. `edp079P5_terminal_tail_asymptotic_iff_uniform` montre que,
sur cette sous-suite, l'uniformité asymptotique à partir d'un rang `N` suffit :
les indices du préfixe fini sont traités par continuité absolue des intégrales.
Il ne s'agit pas d'une uniformité sur les indices de Galerkin extérieurs à
la sous-suite.

`edp079P5_viscous_strong_of_energy_equality_and_terminal_tail` obtient
la convergence forte intérieure à partir d'une seule égalité énergétique
pondérée par `T-t` ; avec la queue terminale asymptotiquement uniforme,
il récupère les deux champs de vitesse et de gradient de vitesse et toutes
les identités énergétiques pondérées admissibles. L'identité de bilan pour
`T-t` et le contrôle de queue restent des hypothèses : ce résultat ne
démontre donc pas H2 ou H3 pour les solutions construites.
Le théorème `edp079P5_viscous_strong_iff_energy_equality_and_terminal_tail`
formule également la réciproque : sous les hypothèses Galerkin et P4/P5
affichées, H2 équivaut à la conjonction de cette unique identité pondérée
et de H3 sur la même sous-suite. Il s'agit d'une caractérisation
conditionnelle, non d'une preuve indépendante de ses deux conditions.

Sous les hypothèses Galerkin et virielle affichées, la convergence des
énergies à chaque temps intérieur et l'existence d'une trace énergétique
gauche en `T`, `edp079P5_endpoint_energy_iff_uniform_terminal_dissipation`
équivaut la récupération de cette trace par les énergies terminales à H3,
sur la même sous-suite. Avec les hypothèses P4/P5 et la convergence de
l'énergie initiale, `edp079P5_viscous_strong_iff_energy_equality_and_endpoint_recovery`
caractérise alors H2 par l'identité pondérée par `T-t` et cette récupération
terminale. Ces équivalences ne prouvent pas leurs prémisses.

Sous ces mêmes hypothèses, `edp079P5_endpoint_energy_lower_iff_uniform_terminal_dissipation`
remplace la convergence de l'énergie terminale par la seule minoration
asymptotique `∀ η>0, E(T)-η < Eₙ(T)` à partir d'un certain rang.
La convergence des énergies intérieures et la trace gauche restent des
hypothèses explicites ; ce critère ne démontre pas à lui seul H3.

Pour la partie cinétique, `EDP079P4ModalLimit.velocity_trace_eq_pivot`
identifie les moments modaux terminaux à la trace cinétique physique.
`EDP079P4ModalLimit.concrete_terminal_kinetic_energy_lower` en déduit,
pour les modes biharmoniques concrets, la semi-continuité inférieure de
l'énergie cinétique en `T`, sur la même sous-suite et sous ses hypothèses
de trace. La minoration de l'énergie totale nécessite encore de traiter la
flexion, l'induration et le potentiel terminaux.
`edp079Galerkin_virial_elastic_weight_pos` établit aussi que le poids
combiné `ε + c uₙ,x²` est strictement positif à tout instant, y compris
en `T`, sous la petite condition virielle, même lorsque `c < 0`. Cette
positivité seule ne fournit pas la semi-continuité inférieure terminale.
Le lemme `edp079P5_variable_weight_square_lower` traite précisément les
carrés de courbure à poids variables : la convergence faible des courbures,
leur borne uniforme et la convergence uniforme essentielle des poids vers
un poids limite positif suffisent à la minoration asymptotique.
Sur la sous-suite modale originale, `EDP079P4ModalLimit.terminal_slope_weak`
établit maintenant la convergence faible des pentes en `T` vers leur
trace continue, à partir de la préparation initiale et de la convergence
faible du gradient de vitesse. Avec la borne de courbure,
`EDP079P4ModalLimit.terminal_slope_weight_compact` construit un raffinement
commun sur lequel les poids élastiques terminaux convergent uniformément
essentiellement vers un poids strictement positif, dont la pente représente
la trace faible. `EDP079P4ModalLimit.terminal_curvature_extraction` identifie
les courbures terminales faiblement sur un raffinement de toute sous-suite
prescrite, à condition de disposer de la trace de courbure associée à la
pente et d'une borne uniforme. `EDP079P4ModalLimit.terminal_elastic_lower`
combine les deux extractions et établit la minoration de l'énergie élastique
pondérée sur une même sous-suite. Un argument de sous-suites donne ensuite
`EDP079P4ModalLimit.terminal_curvature_weak` et
`EDP079P4ModalLimit.terminal_elastic_lower_full` sur toute la sous-suite
modale initiale.

`EDP079P4ModalLimit.concrete_terminal_total_lower` rassemble ces bornes
cinétique et élastique pour les modes concrets, sous l'hypothèse explicite
de convergence du potentiel terminal. Sous l'accord des traces de pente et
de courbure encastrée, `edp079P4_terminal_weighted_trace_energy` identifie
sa partie mécanique à l'énergie physique de trace.
`EDP079P4ModalLimit.terminal_displacement_strong` utilise ensuite la compacité
de l'inclusion encastrée pour obtenir la convergence forte du déplacement
terminal ; `EDP079P4ModalLimit.terminal_potential_tendsto` en déduit celle
de tout potentiel continu. Le théorème
`EDP079P4ModalLimit.concrete_terminal_physical_energy_lower` assemble la
minoration de l'énergie physique complète, sans supposer séparément la
convergence du potentiel. L'identification de cette énergie à la trace
gauche de la limite et la convergence des énergies intérieures restent
nécessaires pour appliquer le critère H3.
`EDP079P4ModalLimit.concrete_terminal_tail_of_physical_trace` assemble
ce critère et prouve la petitesse uniforme de la queue dissipative sur
la sous-suite modale, sous ces deux hypothèses explicites ; il ne les
établit pas et ne ferme donc pas H3 sans elles.

L'obstruction scalaire `edp079P5_terminal_energy_layer_obstruction` montre
que des énergies continues, décroissantes, bornées entre `0` et `1`, et
convergeant à chaque temps intérieur vers une limite de trace gauche `1`,
peuvent néanmoins valoir `0` en `T=1`. Le bilan scalaire est exact :
`edp079P5_terminal_layer_energy_eq_dissipation` identifie l'énergie restante
à l'intégrale d'une densité dissipative constante positive concentrée sur
une couche terminale. Le théorème
`edp079P5_terminal_layer_no_subsequence_uniform_drop` exclut même la
petitesse uniforme de la chute sur toute sous-suite tendant vers l'infini.
Cet exemple établit l'insuffisance des seules hypothèses scalaires ; ce
n'est ni une trajectoire de Galerkin ni un contre-exemple à l'EDP 079.

Le contre-exemple formel
`edp079P5_moving_mode_energy_concentration`, dans
`EDP079GalerkinEnergyDefectP9.lean`, précise la limite de l'argument par
compacité modale : une suite de norme `ℓ²` égale à `1` peut converger vers
zéro sur chaque coordonnée fixe tout en gardant toute son énergie dans des
modes de fréquence croissante. C'est un contre-exemple abstrait aux seules
bornes uniformes et convergences coordonnée par coordonnée, pas une solution
de l'EDP ; une estimation issue de la dynamique doit fournir la récupération
terminale manquante.

Un lemme scalaire complémentaire, dans
`EDP079GalerkinBendingChainP9.lean`, couvre maintenant le passage d'un bilan
de traces à sa forme testée : `edp079P4_integrated_energy_trace_test_balance`
déduit l'identité pondérée P5 d'un bilan point par point sur `[0,T]` et d'un
résidu intervalle-intégrable. `edp079P4_ac_energy_trace_test_balance` fournit
l'intégration par parties pour une énergie absolument continue, tandis que
`edp079P4_time_test_absolutelyContinuous` établit la régularité des tests
P5 même lorsque leur dérivée n'est spécifiée qu'à l'intérieur.
`edp079P4_physical_trace_test_balance` applique ce passage à l'énergie et au
résidu mécaniques physiques : sous l'hypothèse explicite du bilan de traces
point par point `htrace`, il donne l'identité scalaire testée. Les quatre
preuves compilent sans axiomes personnalisés. Le raccord de cette identité
scalaire aux intégrales espace-temps `edp079P5Energy` et
`edp079P5DissipationWork` est maintenant effectué par
`edp079P4_physical_trace_mechanical_test`, avec identification de l'énergie
de trace aux tranches physiques. Le lemme
`edp079P4_physical_trace_energy_slices` déduit cette identification des
représentants des tranches de vitesse, pente et courbure. Enfin
`edp079P4_full_energy_of_physical_trace_same_subsequence` inclut le potentiel
sur la même sous-suite et déduit les intégrabilités nécessaires des données
P4/P5. Le raccord
`edp079Galerkin_virial_induration_bending_chain` construit, sous les
hypothèses virielle et de relèvement cinétique affichées, une même extraction
portant la courbure, ses représentants, les chaînes de flexion et
d'induration, ainsi que l'identité de travail dual pour toute force modale
admissible. `edp079P4_full_energy_of_physical_work_same_subsequence` assemble
ces chaînes et le bilan cinétique pour obtenir l'égalité faible complète.
`edp079Galerkin_virial_full_weak_energy_refined` construit en outre les
limites duales cinétiques sur un raffinement commun de la sous-suite modale,
à partir des estimations virielle et cinétique, sans les supposer séparément.
Les traces initiales de pente et de courbure sont identifiées aux données
préparées ; le terme initial du bilan est alors l'énergie exacte préparée,
potentiel compris. Sous les hypothèses virielle et modale affichées,
`edp079Galerkin_virial_prepared_weak_energy` donne le bilan complet et
`edp079Galerkin_virial_local_viscous_recovery` établit la convergence forte
du gradient de vitesse sur tout intervalle `[0, T']` avec `T' < T`, sur la
sous-suite modale d'origine. Dans ce cadre,
`edp079Galerkin_virial_viscous_recovery_iff_terminal_tail` établit que la
récupération globale est équivalente à la petitesse uniforme de la queue
terminale. Cette dernière condition n'est pas encore démontrée.

## Principe de fermeture faible dissipative et spectrale

### Phase A — Théorie abstraite (aucune spécialisation à une EDP)

Sur \([0,T]\), soient \(E_n\) des énergies, \(D_n\ge0\) des densités de
dissipation et \(W_n\) des travaux, tous intégrables. Pour
\(\eta\in C^1([0,T])\), \(\eta\ge0\) et \(\eta(T)=0\), supposons l'identité
finie
\[
\int_0^T-\eta'E_n+\int_0^T\eta D_n
=\eta(0)E_n(0)+\int_0^T\eta W_n.
\]
Sur une même sous-suite, les hypothèses exactes de passage sont :
\[
\begin{aligned}
E_n(0)&\to E_0,\\
\int_0^T-\eta'E_n&\to\int_0^T-\eta'E,\\
\int_0^T\eta W_n&\to\int_0^T\eta W,\\
D_n(t)\,dt&\stackrel{*}{\rightharpoonup}D(t)\,dt
\quad\text{comme mesures finies sur }[0,T].
\end{aligned}
\]
Alors, pour chaque test admissible,
\[
\int_0^T-\eta'E+\int_0^T\eta D
=\eta(0)E_0+\int_0^T\eta W.
\]
La convergence de mesures vers \(D\,dt\) exprime la récupération exacte :
une simple semi-continuité inférieure autorise un défaut dissipatif et ne
suffit pas à cette égalité. Si, en outre,
\[
\lim_{\delta\downarrow0}\sup_n\int_{T-\delta}^T D_n(t)\,dt=0,
\]
la mesure limite n'a pas d'atome en \(T\).

Pour l'identité spectrale, soient \((e_k)\) orthonormés, \(\lambda_k>0\),
et \(a_{n,k}\) les coefficients des approximations. La convergence de
chaque coefficient en \(L^2(0,T)\), jointe à la queue spectrale uniforme
\[
\lim_{K\to\infty}\sup_n\int_0^T
\sum_{k>K}\lambda_k|a_{n,k}(t)|^2\,dt=0,
\]
permet de passer à la limite dans l'identité quadratique spectrale. Cette
queue spectrale est une hypothèse distincte de la queue terminale de
dissipation.

### Phase B — Preuve abstraite, dans cet ordre

1. **A1 Compacité :** extraire une sous-suite commune dans une topologie
   permettant les convergences testées requises.
2. **A2 Termes linéaires :** passer à la limite par convergence faible,
   continuité des opérateurs et convergence des données.
3. **A3 Termes non linéaires :** établir la convergence forte ou
   l'uniforme intégrabilité nécessaires; aucune convergence faible seule
   n'est présumée suffisante.
4. **A4 Bilan énergétique :** passer chaque terme de l'identité finie et
   prouver la récupération exacte de la dissipation.
5. **A5 Bord final :** déduire du contrôle uniforme de queue l'absence
   d'atome de dissipation en \(T\).
6. **A6 Identité spectrale :** combiner convergence des coefficients et
   queue spectrale uniforme pour exclure une perte d'énergie dans les modes
   hauts.

### Phase C — Réalisation EDP 079 : statut binaire

| Hypothèse | Statut | Portée vérifiée |
|---|---|---|
| **H1 Identité de Galerkin** | ✅ sous les hypothèses du théorème de réalisation | Les trajectoires et les équations modales finies sont construites sur `[0,T]`. |
| **H2 Dissipation avec récupération exacte** | ✅ sous les mêmes hypothèses | Le gradient de vitesse converge fortement dans `L²` sur l'extraction finale ; le bilan faible complet est une égalité. Le transport signé reste du travail, pas une dissipation positive. |
| **H3 Contrôle de queue terminale** | ✅ sous les mêmes hypothèses | La queue de dissipation visqueuse est uniformément petite près de `T` sur cette extraction. |
| **H4 Compacité commune** | ✅ sous les mêmes hypothèses | La solution faible, la limite modale et la réalisation spectrale sont obtenues sur la même extraction. |

### Phase D — Théorème de réalisation

Sous les signes, la régularité des données et la petitesse explicite
énoncés en tête de ce document, le théorème
`edp079Galerkin_energy_datum_spectral_H2_H3` construit H1–H4 sur une
même extraction et le bilan faible exact. Ce résultat ne revendique pas
la fermeture pour des données ou paramètres hors de ces hypothèses.

### Dossier technique détaillé

Les développements et preuves antérieurs restent ci-dessous comme éléments
de preuve et contexte ; leurs mentions de verrous ouverts sont historiques
et ne remplacent pas le statut précis du théorème ci-dessus.

Le pont scalaire est maintenant prolongé par
`edp079P4_trace_test_balance_to_spacetime`, compilé avec `--wfail` : sous
les identifications presque partout des tranches d'énergie et de résidu,
ainsi que les intégrabilités pondérées explicites, Fubini convertit le bilan
testé en une identité sur l'espace-temps. Ce lemme ne construit pas ces
identifications pour la limite Galerkin; cette obligation reste aux phases
C/H1–H2 et B/A4.

Les équations projetées donnent maintenant un contrôle complet de
`ρuₙ,tt` contre tout test Galerkin en semi-norme `H¹` :
`|ρ∫uₙ,tt φ| ≤ Mₙ‖φₓ‖₂`, avec `∫₀ᵀ Mₙ² ≤ B` uniformément en `n`.
Ce résultat conserve les termes visqueux, de traînée, de transport,
de potentiel, de flexion et d'induration, sous P2 et petitesse virielle
([EDP079GalerkinVirial.lean](./EDP079GalerkinVirial.lean),
[EDP079GalerkinVirialFlux.lean](./EDP079GalerkinVirialFlux.lean)).
L'identification spatiale de la reconstruction à `H¹₀`, la dérivée
temporelle duale et la règle de chaîne cinétique sont établies sous les
hypothèses indiquées ci-dessus.

La solution faible possède, pour chaque test spatial régulier encastré,
une trace scalaire de vitesse absolument continue dont la valeur en tout
temps est donnée par son moment initial et la primitive de la force
modale ([EDP079GalerkinP4WeakSolution.lean](./EDP079GalerkinP4WeakSolution.lean)).
L'énergie mécanique spectrale quadratique plus quartique est `C¹` et
admet une règle de chaîne intégrée pour les phases absolument continues
à dérivée presque partout ; les primitives de Bochner de taux intégrable
possèdent cette régularité et des traces continues
([EDP079IntrinsicIndurationRegularityP9.lean](./EDP079IntrinsicIndurationRegularityP9.lean)).
Ces résultats n'identifient pas la phase faible Galerkin à une telle
primitive ; ils ne comprennent pas non plus le potentiel et les travaux.
La règle de chaîne cinétique adaptée au triplet faible est démontrée ;
la règle de chaîne mécanique de la limite et l'égalité énergétique
complète restent à démontrer.

Les équations Galerkin, les bornes P2 et la petitesse virielle contrôlent
uniformément `∫∫|uₙ,xxx|²`. Le flux cubique admet une borne duale en
norme de gradient, à majorant temporel uniformément `L²`, et les
troncatures modales finies sont uniformément bornées en semi-norme `H¹`
([EDP079GalerkinVirial.lean](./EDP079GalerkinVirial.lean),
[EDP079GalerkinVirialFlux.lean](./EDP079GalerkinVirialFlux.lean),
[EDP079GalerkinP3Assembly.lean](./EDP079GalerkinP3Assembly.lean)).
Pour `ν>0`, les deux estimations d'énergie sur `[s,T]`, avec transport
conservé et bornes P2 uniformes, établissent que l'annulation uniforme
de `∫ₛᵀ∫|uₙ,tx|²` lorsque `s→T⁻` équivaut à celle de
`Eₙ(s)-Eₙ(T)`. Il s'agit d'une caractérisation, non d'une preuve de
l'absence de concentration. L'extension des projections à `H¹₀` et les
traces cinétiques sont établies ; la règle de chaîne de l'énergie
mécanique limite et le bilan exact général restent ouverts.

[EDP079GalerkinWeakForceBridgeP9.lean](./EDP079GalerkinWeakForceBridgeP9.lean)
raccorde, sur la même sous-suite, la solution faible P4, l'inégalité
énergétique pondérée P5 et la convergence `L¹` temporelle de la force
cubique intrinsèque. La courbure et la pente reconstruites représentent
les champs physiques normalisés presque partout. Pour chaque test spatial
encastré régulier, la force duale limite est égale presque partout en temps
à `c ∫ (p φₓ w² + p² w φₓₓ) dx` ; l'ensemble exceptionnel peut dépendre
du test. La densité des modes concrets est démontrée séparément. Les données
préparées, les bornes P2, `ε>0`, la petitesse virielle et les autres
hypothèses du théorème restent nécessaires. Une égalité énergétique
pondérée est démontrée dans
[EDP079GalerkinP5Energy.lean](./EDP079GalerkinP5Energy.lean) si la vitesse
et son gradient convergent fortement en espace-temps et si l'énergie
initiale converge ; ces convergences restent des hypothèses.
L'égalité énergétique générale et l'appartenance ponctuelle au graphe
fort restent ouvertes.

[EDP079GalerkinEnergyDefectP9.lean](./EDP079GalerkinEnergyDefectP9.lean)
caractérise le défaut quadratique : sous convergence faible, la récupération
d'un carré pondéré équivaut à l'annulation de l'erreur quadratique pondérée.
Pour le poids un, la récupération des carrés de vitesse et de gradient
implique leur convergence forte et donc l'égalité énergétique pondérée
sous les autres hypothèses P5. Grâce aux conditions encastrées et à
Poincaré, la récupération du seul carré du gradient visqueux suffit :
elle entraîne aussi la convergence forte de la vitesse. La récupération
du carré visqueux demeure à démontrer.
Plus précisément, pour `ν>0` et `γ≥0`, la récupération de la dissipation
totale `ν∫∫|uₙ,tx|² + γ∫∫|uₙ,t|²` implique celle du carré visqueux.
Sous les conditions encastrées, les deux critères sont équivalents, et
chacun suffit, avec les autres hypothèses P5, à obtenir le bilan pondéré
exact. La récupération de la dissipation totale reste elle-même ouverte ;
elle ne découle pas de cette équivalence.

Réciproquement, sous les hypothèses P4/P5, `ν>0`, `γ≥0` et convergence
de l'énergie initiale, l'égalité énergétique pondérée pour un test donné
entraîne la récupération du carré visqueux avec ce poids. Pour le poids
`T-t`, elle entraîne même la convergence forte locale du gradient visqueux
sur chaque `[0,T′]`, `0≤T′<T`. Cette égalité reste une hypothèse. La
concentration scalaire de densité `k` sur `[1-1/k,1]` a masse `1` mais
masse pondérée `1/(2k) → 0` : un contrôle supplémentaire est nécessaire
près de l'instant final. Cet exemple ne prétend pas résoudre les équations
de Galerkin.

[EDP079VelocityRegularityObstructionP9.lean](./EDP079VelocityRegularityObstructionP9.lean)
certifie une obstruction cinématique explicite à la borne de la première
composante du taux de phase. Pour des profils encastrés sur `[0,2π]`, la
famille `uₙ(t,x)=sin(k²t)vₙ(x)/k²`, `k=n+1`, possède des bornes
uniformes de vitesse et de courbure du déplacement, ainsi que
`∫∫|uₙ,tx|²=π²`. Pourtant `∫∫|uₙ,xx|²=π²/k² → 0` alors que
`∫∫|uₙ,txx|²=k²π² → ∞`. Les dérivées et les conditions au bord sont
formalisées. Il s'agit de champs cinématiques, non de solutions de l'EDP ;
ils démontrent que ces seules estimations ne suffisent pas, et non qu'une
estimation utilisant les équations serait impossible.

[EDP079KelvinVoigtP9.lean](./EDP079KelvinVoigtP9.lean) construit l'opérateur
faible linéaire flexion–Kelvin–Voigt–traînée en coordonnées énergétiques
normalisées. Pour `L > 0`, `k = √ε/√ρ > 0`, `d = ν/ρ ≥ 0` et `e = γ/ρ ≥ 0`,
son graphe est univoque, fermé, maximal dissipatif et de domaine dense ; toute
résolvante positive est bijective. La preuve utilise Lax–Milgram pour une
forme coercive et conserve les éventuelles compensations entre les termes
spatiaux non bornés. Sa puissance est exactement
`-d‖Sz‖² - e‖Jz‖²`, avec vitesse normalisée `Jz`.
La résolvante vérifie `s‖Rₛ f - Rₛ g‖ ≤ ‖f-g‖` ; les itérations de
`Jₛ = sRₛ` sont contractantes et, sur le domaine, satisfont la consistance
`s‖Jₛ p - p‖ ≤ ‖Ap‖`.

[EDP079KelvinVoigtEulerP9.lean](./EDP079KelvinVoigtEulerP9.lean) démontre
la convergence forte des `n+1` pas implicites à tout temps fixé `t > 0`
et pour toute donnée d'énergie finie. La limite `T(t)` est un opérateur
linéaire continu contractant, et sa trajectoire est continue en temps ; pour `p ∈ D(A)`, elle vérifie
`‖T(t)p - T(u)p‖ ≤ |t-u|‖Ap‖` et
`‖J_{(n+1)/t}^{n+1}p - T(t)p‖² ≤ t²‖Ap‖²/(n+1)`.
La loi générale `T(t+u)=T(t)T(u)` est certifiée pour `t,u ≥ 0`, d'abord
pour des grilles communes, puis par densité des rapports rationnels.
Le graphe est invariant : `(p,Ap)` entraîne `(T(t)p,T(t)Ap)` dans le graphe.
La dérivée à droite en zéro existe pour tout `p ∈ D(A)` et vaut `Ap` ;
réciproquement, l'existence de cette dérivée implique l'appartenance au
graphe. Le générateur infinitésimal est donc exactement `A`, et la dérivée à
droite de `T(t)p` vaut `T(t)Ap` pour `t ≥ 0`. L'extension identité aux
temps négatifs est un choix technique, pas un groupe physique.

Le build ciblé `--wfail` et l'import racine `lean -E warning` réussissent ;
les axiomes audités sont les trois axiomes classiques standards.
Le transport `κ u_x`, le potentiel et le forçage ne sont pas inclus dans
cet opérateur linéaire ; les jalons R1–R5 restent ouverts.

[EDP079KelvinVoigtIndurationP9.lean](./EDP079KelvinVoigtIndurationP9.lean)
construit séparément le graphe faible avec source et différentiel de l'énergie
quartique. L'accélération y est univoque ; lorsque le coefficient d'induration
et la source sont nuls, ce graphe coïncide avec le graphe linéaire. Pour les
trajectoires fortement différentiables qui satisfont le graphe, l'identité
exacte est `E′ = ⟪F,v⟫ - d‖Sz‖² - e‖v‖²`, en coordonnées normalisées ;
l'intégration exige l'intégrabilité explicite de la puissance. Sans source,
`E` décroît et, si `c ≥ 0`, contrôle la norme de phase. Ces résultats ne
prouvent pas l'existence générale de telles trajectoires : le différentiel
cubique vit a priori dans le dual de la phase de courbure, et sa représentation
par une accélération `L²` reste une hypothèse supplémentaire lorsqu'elle est
utilisée. Les témoins obtenus à l'état nul ne constituent pas une solution
non linéaire non triviale.

[EDP079KelvinVoigtEulerIndurationP9.lean](./EDP079KelvinVoigtEulerIndurationP9.lean)
raccorde le semi-groupe au graphe d'induration dans un cas compensé : si
la force cubique le long de la trajectoire admet à chaque temps un
représentant spatial `L²` et que la source lui est égale, la trajectoire
appartient au graphe forcé et sa dérivée à droite est certifiée. La source
compense exactement la force ; l'existence du représentant et son
intégrabilité temporelle ne sont pas prouvées. Ce résultat ne démontre pas
l'existence générale des trajectoires non linéaires non compensées.

Pour `p ∈ D(A)`, ce module démontre aussi
`T(b)p - T(a)p = ∫ₐᵇ T(s)Ap ds` pour `a,b ≥ 0`, puis la dérivabilité
forte bilatérale de `T(t)p` pour `t > 0`, de dérivée `T(t)Ap`. La
différentiabilité bilatérale en zéro n'est pas affirmée pour l'extension
identité aux temps négatifs. Le bilan énergétique intégré est raccordé à la
trajectoire compensée sur les intervalles à extrémités non négatives :
la représentation `L²` de la force, l'existence de `Z` représentant la
vitesse et l'intégrabilité de la puissance restent des hypothèses explicites.
La différentiabilité forte n'est plus une hypothèse indépendante dans ce cas.
Le représentant de vitesse `Z(t)=k⁻¹ (T(t)Ap).fst` est en fait construit
et continu. Si le représentant compensateur `g` est continu, les puissances
sont continues et donc intégrables sur tout intervalle borné ; le bilan
intégré ne requiert alors plus d'hypothèse séparée sur `Z` ou l'intégrabilité.
L'existence d'un tel représentant continu de la force cubique reste ouverte.
Pour `c = 0` et une source nulle, aucune hypothèse de représentation
non linéaire n'est nécessaire : pour toute donnée `p ∈ D(A)`, l'énergie
quadratique varie exactement comme l'opposé de l'intégrale des deux
dissipations, y compris depuis le temps initial. L'extension de cette
égalité aux données quelconques et au cas non linéaire reste ouverte.

Le raccord des graphes vaut également dans l'autre sens, pour une source
arbitraire, dès que la force cubique possède un représentant `L²`. Il permet
une estimation de stabilité pour deux trajectoires continues dérivables à
droite et soumises à la même source : si leurs représentants `G,H` vérifient le long des trajectoires
`‖G-H‖ ≤ K‖P-Q‖`, alors
`‖P(t)-Q(t)‖² ≤ ‖P(a)-Q(a)‖² exp(2K(t-a))`.
L'unicité en découle pour des données initiales égales dans cette classe.
La borne `L²` reste une hypothèse supplémentaire, pas une conséquence
établie de la régularité dans le dual ; aucune existence générale n'en résulte.

[EDP079KelvinVoigtIndurationClosedP9.lean](./EDP079KelvinVoigtIndurationClosedP9.lean)
établit, pour `L > 0` et `k ≠ 0`, la fermeture du graphe faible non
linéaire, même lorsque la source varie, sans représentant `L²` séparé de
la force cubique. En particulier, une suite d'éléments du graphe exact
admet une limite dans ce graphe si les états convergent fortement et si
les dérivées de phase et les sources convergent faiblement. Les signes
de `d`, `e` et `c` n'interviennent pas. Le module traite également des
résidus faibles : leur annulation sur les `n` premiers modes suffit pour
passer au graphe complet si la courbure converge fortement, si la vitesse,
les dérivées de phase et les sources convergent faiblement, et si la
cinématique est exacte pour les approximants. La densité de la base et
Banach–Steinhaus évitent une hypothèse séparée de borne uniforme des
résidus. Le graphe est équivalent à la cinématique et au résidu nul.
Sur une boule de courbure de rayon `R`, la force duale est lipschitzienne
avec constante `6 |c| L (sqrt ε)⁻⁴ R²`. Sa convergence temporelle intégrée
suit d'une convergence `L¹`, ou `L²` sur un intervalle fini, de la courbure
pour des trajectoires continues uniformément bornées.

Le raccord à P3 est certifié conditionnellement : la convergence forte
espace-temps `L²` des courbures Galerkin donne la convergence intégrée de
la force duale lorsque les phases continues satisfont la borne commune et
ont pour courbures normalisées `sqrt ε wₙ` et `sqrt ε w` presque partout
sur les tranches, avec `ε ≥ 0`. Le lemme de tranches en déduit
`‖pₙ.fst-q.fst‖² = ε ∫₀ᴸ |wₙ-w|²`. La continuité de la phase
limite complète reste une hypothèse de ce résultat intégré. La
normalisation linéaire est `k = sqrt ε / sqrt ρ`, `d = ν / ρ`,
`e = γ / ρ`. Le passage au graphe reste ponctuel en temps : il ne
démontre ni une trajectoire non linéaire ni son bilan d'énergie.

[EDP079GalerkinPhaseBridgeP9.lean](./EDP079GalerkinPhaseBridgeP9.lean)
construit effectivement les phases finies normalisées, leur dérivée et
la cinématique Kelvin–Voigt. Les coordonnées coïncident presque partout
avec `sqrt ε uₙ,xx`, `sqrt ρ uₙ,t` et `sqrt ρ uₙ,tt`. La pente finie
est aussi reconstruite, et la force intrinsèque est exactement la
variation cubique Galerkin ; le test Kelvin porte le facteur `1/sqrt ρ`.
Pour `Vprime` continue, la source normalisée transport–potentiel admet
un représentant spatial `L²` continu en temps ; la régularité de la
source limite reste à démontrer. L'intégrabilité des termes sur le compact permet
d'identifier leur somme au résidu faible physique, et le résidu
Kelvin–Voigt sur chaque mode vaut exactement `(sqrt ρ)⁻¹` fois le résidu
modal Galerkin. Le système projeté annule ainsi ce résidu sur les modes
de la base de courbure normalisée concrète. Pour une sous-suite
strictement croissante, le raccord au graphe complet est démontré à
temps fixé sous convergence forte de la courbure et convergences faibles
de la vitesse, des deux composantes de la dérivée de phase et de la
source. La convergence forte espace-temps P3 construit maintenant une
coordonnée de courbure limite dans `L²` temporel à valeurs dans la
complétion, identifiée à `sqrt ε w` presque partout sur les tranches ;
la suite P3 converge fortement vers elle en `L²` temporel et une sous-suite
converge fortement en courbure et en force duale pour presque tout temps.
Sous une borne P2 uniforme de courbure, la convergence de la force duale
est également intégrée en temps sur toute la suite P3, sans continuité
temporelle de la limite. Les bornes P2 de courbure et de vitesse et
l'estimation spectrale intégrée fournissent la sous-suite P3.
Pour la famille concrète, le graphe suit à ces temps
si les convergences faibles restantes sont satisfaites. Celles-ci ne sont
pas obtenues automatiquement de P3. Sous P2, la borne de courbure et les projections des approximants ne sont
donc plus des hypothèses supplémentaires du raccord P3. La construction
et l'identification d'une phase limite continue demeurent conditionnelles.

[EDP079KelvinVoigtDuhamelP9.lean](./EDP079KelvinVoigtDuhamelP9.lean)
établit la continuité jointe du semi-groupe via le module Euler, puis la
formule douce de Duhamel pour une source de phase continue, sa condition
initiale et ses bornes. Sous une borne Lipschitz `K` sur les différences des
forces le long de deux trajectoires, il certifie la stabilité
`‖X(t)-Y(t)‖ ≤ ‖p-q‖ exp(Kt)` et l'unicité à donnée initiale fixée.
Pour une perturbation
globalement `K`-lipschitzienne dans la phase, le point fixe est unique sur
`[0,T]` si `K T < 1` ; `T = 1/(K+1) > 0` fournit une durée explicite.
La projection temporelle utilisée pour prolonger les trajectoires est
l'identité sur cet intervalle. L'identité de redémarrage de Duhamel est
certifiée aux temps non négatifs avec translation de la source. Par causalité
et recollement, la solution douce est prolongée uniquement et continûment à
tous les temps positifs pour une perturbation globalement lipschitzienne.

[EDP079KelvinVoigtLocalLipschitzP9.lean](./EDP079KelvinVoigtLocalLipschitzP9.lean)
remplace cette hypothèse globale par une borne Lipschitz sur une boule
fermée de phase, avec une perturbation de phase continue. Sous les bornes
explicites de la source et du déplacement du semi-groupe, et `K T < 1`,
le point fixe de Duhamel existe et est unique parmi les trajectoires
restant dans cette boule. Pour tout rayon strictement positif, les
continuités garantissent l'existence d'un temps strictement positif
vérifiant ces bornes. Un corollaire traite directement toute perturbation
de phase localement lipschitzienne, en choisissant une telle boule.
La force cubique déjà construite étant à valeurs
dans le dual, ce résultat ne lui fournit pas pour autant un représentant
spatial `L²` et ne démontre pas l'existence physique non compensée.

Dans [EDP079IntrinsicIndurationRegularityP9.lean](./EDP079IntrinsicIndurationRegularityP9.lean),
la force cubique intrinsèque à valeurs dans le dual est homogène de degré
trois. Si un état d'énergie quartique non nulle existe, cette force ne peut
pas être globalement lipschitzienne ; il en va de même de tout représentant
relié au dual par une application linéaire continue. Pour `L = 2π` et
`ε = 1`, le profil encastré `1 - cos x` fournit un témoin explicite dont
l'énergie quartique est exactement `cπ/8` ; pour `c ≠ 0`, l'obstruction
s'applique donc à cet exemple. Le module
[EDP079StationaryIndurationWitnessP10.lean](./EDP079StationaryIndurationWitnessP10.lean)
utilise en outre le profil stationnaire encastré `x²(L-x)²` pour démontrer
la non-nullité de l'énergie quartique, et donc l'obstruction, pour tous
`L > 0`, `ε > 0` et `c ≠ 0`. Aucun représentant `L²` n'est construit ici.
La construction globale abstraite
ne résout donc ni l'existence non linéaire physique, ni son raccord au graphe
faible ou à l'égalité d'énergie.

Les commandes, audits et actions de reprise sont consignés dans
[AUTONOMOUS_PROGRESS.md](../AUTONOMOUS_PROGRESS.md).

## Point de situation — dynamique spectrale infinie

Les résultats récents et les verrous encore ouverts sont détaillés dans la
[feuille de route P7](#carte-p7) :

- **Complétude P4 :** la densité des modes encastrés est démontrée sans
  hypothèse externe de densité ; voir
  [EDP079SpectralClassificationP9.lean](./EDP079SpectralClassificationP9.lean).
- **Espaces spatiaux :** l'identification distributionnelle de `H₀²` et du
  domaine biharmonique est démontrée dans
  [EDP079DistributionalSobolevP9.lean](./EDP079DistributionalSobolevP9.lean).
- **Phase spectrale :** les suites normalisées d'énergie finie et leur
  synthèse linéaire isométrique sont définies dans
  [EDP079IntrinsicSpectralP9.lean](./EDP079IntrinsicSpectralP9.lean).
  Les coefficients physiques sont pondérés par `ε λₖ` et `ρ`.
- **Transport partiel :** sous une hypothèse explicite de cinématique, les
  observables différentiables dépendant d'un nombre fini de coordonnées
  satisfont une règle de transport presque partout. Pour les trajectoires
  P2/P4/P7, les taux modaux sont maintenant exprimés par la phase seule,
  y compris la viscosité ; cela ne construit pas encore un générateur
  autonome à valeurs dans l'espace de phase.
- **Raccord P7 :** sous les bornes P2 et les hypothèses du théorème,
  `edp079P7_intrinsic_trajectory_of_P2` construit une trajectoire dont les
  amplitudes coïncident presque partout avec les coefficients P7.
  `edp079P7_intrinsic_modal_rate_closed_on_phase_of_P2` y transfère la loi
  d'accélération modale presque partout avec ses termes reconstruits à
  partir de la phase.
- **À établir :** fermer le couplage non linéaire et le bilan énergétique infini,
  puis démontrer la correspondance dynamique dans les deux sens, y compris
  hors du domaine biharmonique.

Ces résultats mathématiques ne démontrent ni une primauté physique de la
trajectoire spectrale ni une nouveauté par rapport à la littérature.

Le jalon [P10 / Verrou E](#verrou-e-p10) progresse séparément : la variation
directionnelle de la densité du résidu faible et la variation intégrée du
terme d'induration sont établies, ainsi qu'un seuil exact de positivité
ponctuelle de leur forme tangente. Une métrique acoustique locale est
construite sous une condition explicite de signe ; sa validité globale et son
interprétation physique restent ouvertes.

## Programme Fusion — audit transversal et registre des verrous

Objectif : construire puis confronter un modèle de milieu à degrés de
liberté internes ; l'existence physique d'un « vide actif » n'est pas
présupposée. Les statuts ci-dessous distinguent théorèmes Lean, résultats
conditionnels, calculs numériques, hypothèses et obstructions.

| Périmètre | État vérifié dans les énoncés | Verrou restant |
|---|---|---|
| **P7 — démontré sous hypothèses** | Représentants modaux, Parseval, bilan modal et jauge sur fenêtres finies dans [EDP079SpectralRealizationP7.lean](./EDP079SpectralRealizationP7.lean) ; trajectoire spectrale associée sous les bornes P2 et loi modale exprimée par la phase reconstruite. | Les taux ne sont pas établis comme un générateur autonome à valeurs dans la phase ; aucun quotient de jauge infini n'est construit. |
| **P8 — démontré sous hypothèses** | [EDP079MasterSESInstanceP8.lean](./EDP079MasterSESInstanceP8.lean) donne une inégalité énergétique intégrée avec correction et travail de transport, sous intégrabilité explicite. `edp079_weak_integrated_does_not_imply_pointwise_transport` fournit une obstruction à la déduction d'une loi ponctuelle à partir de cette seule inégalité. | Identifier le couplage et les transferts dans la phase primaire, justifier les sommes et la descente à la jauge ; l'inégalité intégrée existante n'est pas un bilan exact autonome. |
| **P9 — démontré sous hypothèses** | Complétude modale sans hypothèse externe de densité ; espaces et domaine biharmonique identifiés ; synthèse de phase isométrique. Un flot libre fortement continu conserve l'énergie et satisfait les équations modales biharmoniques. Les réalisations faibles et leurs hypothèses sont détaillées dans les sections P5 et P9. | Le cas libre et l'équivalence statique des phases ne prouvent pas la correspondance dynamique bidirectionnelle EDP–SES non linéaire, ni l'unicité faible–faible générale. |
| **P10 — partiel et obstruction** | Variation ponctuelle du résidu ; variation intégrée complète et reste contrôlé pour le fond polynomial forcé et une force de potentiel affine ; métrique acoustique locale conditionnelle et obstruction à la positivité globale pour les fonds à extrémités égales et `c ≥ 0`. Une coercivité globale de la partie flexion–induration est démontrée sous une condition explicite de petitesse. Un autre fond encastré donne une instabilité de Galerkin à un mode, même pour `c > 0`. | Ces résultats ne déterminent ni la stabilité dynamique ni le spectre de l'EDP complète. Restent la variation intégrée pour des potentiels et fonds plus généraux, les contrôles uniformes dans des normes fonctionnelles, les traces faibles, le modèle physique et sa calibration. Le no-go scalaire est limité à son noyau et à ses hypothèses précisées plus bas. |
| **Numérique et physique** | Des pistes numériques et empiriques existent ; elles ne constituent pas une preuve Lean ni une validation expérimentale. | Reproductibilité, paramètres SI, incertitudes et protocole de réfutation restent à établir avant toute revendication sur le vide, la gravitation ou les THz. |

### Chantiers et critères de fermeture

| Chantier | Dépendances et étapes | Critère de validation |
|---|---|---|
| **A — SES** | P7–P9 : couplage non linéaire dans le dual énergétique, bilan infini, transport autonome, jauge et observables, puis deux sens de la correspondance. | Hypothèses et traces explicites, réalisations non vacantes et contre-exemples ; compilation stricte et audit des axiomes. |
| **B — fond entretenu** | Choisir le domaine, la force et un fond ; établir son équation, puis existence, stabilité et spectre linéarisé. Une source peut équilibrer la dissipation. | Source admissible et équation vérifiées ; la stabilité ne découle pas de la seule existence d'un fond. |
| **C — géométrie** | Variation intégrée complète et contrôle du reste et des bords ; positivité locale et obstruction globale ; modèles multicomposantes séparés. | Conditions de validité explicites et distinction entre analogie acoustique et interprétation gravitationnelle. |
| **D — forçage et spectre** | Forçage admissible, travail injecté, transferts et dissipation ; états stationnaires ; unités SI et calculs de bandes. | Bilans justifiés et calculs reproductibles IR/UV/THz sans supposer de maximum THz. |
| **E — confrontation** | Réponse de sonde pompée/non pompée après B–D ; étude Casimir séparée avec quantification et renormalisation. | Prédictions avec incertitudes et seuils de réfutation fixés avant les mesures ; aucun effet Casimir déduit de la seule EDP classique. |

Priorité immédiate : après l'audit R0, traiter E4/E5/E7 en parallèle avec
le bilan infini, un fond forcé et l'opérateur linéarisé, sans confondre ces
résultats partiels avec leur fermeture complète. Chaque cycle indique
résultat, état antérieur, hypothèses, validation, limites et prochaine étape.

### Cycle Fusion — transport et portée du spectre diagonal

* **Objectif et état antérieur :** distinguer le transport `κ u_x` de la
  tension `-κ u_xx`. La forme tangentielle et l'annulation du test sur le
  déplacement existaient déjà ; une formule modale hybride était attribuée
  à tort à la convention de transport.
* **Résultat sous hypothèses :** pour `L > 0` et les modes biharmoniques
  encastrés, `edp079_clamped_transport_skew` prouve
  `Tᵢⱼ = ∫ φⱼ' φᵢ = -Tⱼᵢ` et donc `Tₖₖ = 0`. Les couplages hors
  diagonale ne sont pas supprimés. `κ Gₖₖ`, avec `Gₖₖ = ∫ (φₖ')²`,
  correspond à la forme de tension, pas à ce transport.
* **Contre-exemple certifié :** pour `u=x²(1-x)²` et
  `v=x³(1-x)²` sur `[0,1]`, les deux champs et leurs premières dérivées
  s'annulent aux bords, mais `∫ u'v = -1/1260`. L'antisymétrie ne
  suffit donc pas à annuler le travail du transport dans le bilan
  d'énergie testé par la vitesse.
* **Portée :** l'oscillateur hybride et ses preuves restent valides sous
  leur EDO supposée ; ce n'est pas le spectre de l'EDP 079 ni celui de
  l'opérateur tangent complet. L'exemple ne démontre ni instabilité
  dynamique ni nouveauté par rapport à la littérature.
* **Validation et suite :** build strict et audit des axiomes du module ;
  reconstruire ensuite l'opérateur linéarisé couplé et ses domaines,
  puis justifier le bilan infini sans effacer le travail de transport.

### Cycle Fusion — énergie intrinsèque pour trajectoires régulières

* **État antérieur :** l'énergie quartique d'induration avait une dérivée
  directionnelle le long des droites et sa force était localement
  lipschitzienne ; pour P7, seule une inégalité énergétique était obtenue.
* **Résultat démontré :** sur toute la phase d'énergie,
  `edp079_spectral_induration_energy_remainder` borne le reste par
  `6 |c| L (sqrt ε)⁻⁴ (‖X‖+1)² ‖Y‖²` si `‖Y‖ ≤ 1`. Il en découle la
  dérivabilité de Fréchet de l'énergie quartique, de différentielle égale
  à la force intrinsèque, sans hypothèse de dérivée spatiale d'ordre 4.
* **Bilan exact sous hypothèses :** pour `X'(t)=V(t)` en norme de phase,
  la dérivée de `‖X‖²/2 + E_ind(X)` vaut
  `⟪X,V⟫ + F_ind(X)[V]`. Le premier terme est la somme convergente des
  produits des coordonnées modales normalisées. La version intégrée
  suppose l'intégrabilité de cette puissance ; pour `V` continue sur
  une trajectoire fortement différentiable, elle la déduit. Les chemins
  affines fournissent des exemples non vacants, sans prétendre résoudre
  l'EDP.
* **Limites :** l'énergie de potentiel n'est pas incluse. Aucune
  identification de la puissance avec le pompage, la dissipation ou le
  transport de l'EDP n'est déduite, et la régularité forte n'est pas
  démontrée pour les solutions faibles P7. L'égalité énergétique
  générale et la correspondance dynamique réciproque restent ouvertes.
* **Validation et suite :** compiler strictement
  [EDP079IntrinsicIndurationRegularityP9.lean](./EDP079IntrinsicIndurationRegularityP9.lean)
  et auditer les axiomes ; établir ensuite les domaines du générateur
  couplé et relier ses puissances au bilan faible, transport compris.

### Cycle Fusion — générateur spectral libre

* **Domaine visqueux modal :**
  [EDP079ViscousGraphP9.lean](./EDP079ViscousGraphP9.lean) construit les
  fonctionnelles continues des coefficients de dérivée, démontre que
  leur domaine de sommabilité est linéaire et que le graphe de la
  dérivée modale reconstruite est fermé. Le contre-exemple de vitesse
  constante a une phase non nulle mais une énergie visqueuse modale
  nulle : aucune coercivité positive par la norme de phase n'est possible
  sur ce domaine seul. Cette vitesse ne satisfait pas les traces
  homogènes. Toutefois, un second exemple utilise un déplacement encastré
  non nul et une vitesse nulle : même avec cette vitesse admissible, la
  dissipation instantanée ne contrôle pas toute la phase. Une estimation
  de la vitesse seule ou une décroissance temporelle par couplage restent
  possibles. La dérivée reconstruite est linéaire et son énergie vérifie
  l'identité quadratique avec produit scalaire croisé.
  `edp079SpectralPhysicalViscousDomain` spécifie une dérivée
  distributionnelle `L²` et des traces nulles de vitesse. Cette dérivée
  coïncide avec la reconstruction modale ; le domaine physique est
  strictement inclus dans le domaine modal, comme le montre la vitesse
  constante. Une vitesse nulle appartient au domaine physique et permet
  de certifier la non-coercivité de la dissipation sur toute la phase.
  En revanche, la borne de Poincaré certifiée `‖v‖² ≤ L² E_visc`
  contrôle la vitesse seule ; elle n'implique pas de décroissance
  temporelle sans analyse dynamique supplémentaire.
  Ce domaine est dense dans la phase d'énergie finie grâce au cœur des
  vitesses encastrées `H²` ; le domaine de l'opérateur modal fermé est
  donc aussi dense. La propriété de cœur en norme de graphe, le
  générateur Kelvin–Voigt, sa maximalité et son flot restent ouverts.
* **Existence locale douce :** les modules
  [EDP079FreeGroupP9.lean](./EDP079FreeGroupP9.lean) et
  [EDP079SpectralPerturbationP9.lean](./EDP079SpectralPerturbationP9.lean)
  établissent que le groupe libre est conjointement continu et agit par
  isométries linéaires. Pour toute perturbation bornée `B`, le champ
  d'interaction `U(-t) B U(t)` est continu et uniformément lipschitzien ;
  Picard–Lindelöf donne une solution locale unique en coordonnées
  d'interaction et l'identité de Duhamel
  `X(t)=U(t)X₀+∫₀ᵗ U(t-s) B X(s) ds` pour toute donnée finie. Ce
  résultat s'applique aux fréquences biharmoniques et au transport.
  [EDP079MildUniquenessP9.lean](./EDP079MildUniquenessP9.lean) démontre
  la réciproque en coordonnées d'interaction et l'unicité de toute solution
  douce continue, ainsi que la borne `‖X(t)‖ ≤ ‖X₀‖ exp(‖B‖t)` pour
  `0 ≤ t` dans l'intervalle de définition.
  [EDP079InteractionUniformP9.lean](./EDP079InteractionUniformP9.lean)
  démontre qu'une même durée locale `d = (2‖B‖ + 1)⁻¹` convient à
  toute phase initiale et, en coordonnées d'interaction, à tout temps
  initial. [EDP079InteractionGluingP9.lean](./EDP079InteractionGluingP9.lean)
  raccorde les solutions locales sur leurs recouvrements ;
  [EDP079InteractionGlobalP9.lean](./EDP079InteractionGlobalP9.lean)
  en déduit une trajectoire d'interaction globale unique.
  [EDP079GlobalMildP9.lean](./EDP079GlobalMildP9.lean) construit ensuite
  l'unique solution douce continue globale et étend la borne ci-dessus à
  tout `t ≥ 0`, notamment pour le transport biharmonique borné, avec
  `‖B‖ ≤ |κ| (sqrt ρ)⁻¹ L (sqrt ε)⁻¹`. Les
  fréquences sont arbitraires et aucune régularité forte de la donnée
  initiale n'est exigée. Les modules compilent strictement et leurs
  théorèmes audités n'utilisent que les axiomes standards. La
  dérivabilité forte de la solution de phase et l'EDP complète avec les
  autres termes restent ouvertes.
* **Frottement linéaire :**
  [EDP079SpectralDragP9.lean](./EDP079SpectralDragP9.lean) construit
  l'opérateur borné `X ↦ (0, -(γ/ρ) X.snd)` et certifie sa puissance
  `-(γ/ρ)‖X.snd‖²`, non positive lorsque `ρ > 0` et `γ ≥ 0`.
  Le transport et ce frottement ont ensemble une solution douce globale
  unique. La viscosité Kelvin–Voigt et les termes non linéaires ne sont
  pas inclus.
* **Bilan infini doux :**
  [EDP079MildEnergyP9.lean](./EDP079MildEnergyP9.lean) démontre, pour
  toute solution douce globale et toute perturbation bornée, que
  `d‖X‖²/dt = 2⟪X,BX⟫`, sans hypothèse de dérivabilité forte de `X`.
  Le bilan intégré spécialise cette identité au travail
  `-κ ∫ u_x u_t` et à la traînée `-(γ/ρ)‖X.snd‖²`. Si le transport est
  absent, la traînée seule rend l'énergie quadratique non croissante
  pour `ρ > 0` et `γ ≥ 0`. Cette égalité ne comprend ni viscosité
  Kelvin–Voigt, ni potentiel, ni induration, ni source ; elle n'est donc
  pas le bilan de l'EDP complète.
* **Dynamique modale :**
  [EDP079MildModesP9.lean](./EDP079MildModesP9.lean) déduit de toute
  solution douce globale avec perturbation bornée les équations
  `qₖ' = ωₖ pₖ + (BX).fstₖ` et `pₖ' = -ωₖ qₖ + (BX).sndₖ`, pour chaque
  mode et chaque temps. La spécialisation au transport et à la traînée
  fait apparaître le coefficient de transport projeté et le terme
  `-(γ/ρ)pₖ`. La dérivabilité coordonnée ne prouve pas la dérivabilité
  forte de la phase, et cette construction ne ferme pas la réciproque
  EDP–SES en présence des autres termes.
* **Réalisation cinématique non vacante :**
  [EDP079MildKinematicsP9.lean](./EDP079MildKinematicsP9.lean) établit
  que les coordonnées modales sont `C¹`. Pour `L > 0`, `ε > 0` et
  `ρ > 0`, la solution globale avec transport et traînée satisfait
  l'interface cinématique SES sur tout intervalle fini, pour toute phase
  initiale d'énergie finie ; son existence et son unicité sont
  démontrées. Le théorème de transport cylindrique précédemment conditionnel
  est donc applicable à cette réalisation. Cela ne démontre pas la
  correspondance réciproque avec l'EDP complète.
* **État antérieur :** le groupe de rotations était fortement continu sur
  toute la phase et possédait des dérivées coordonnée par coordonnée, sans
  identification de son domaine de dérivabilité en norme.
* **Résultat :** [EDP079IntrinsicSpectralP9.lean](./EDP079IntrinsicSpectralP9.lean)
  construit pour toute suite réelle `ω` le domaine dense
  `D(A) = {X : (ωₖ Xₖ.fst), (ωₖ Xₖ.snd) ∈ ℓ²}` et le champ
  `A(X)ₖ = (ωₖ Xₖ.snd, -ωₖ Xₖ.fst)`. L'identité intégrale du groupe
  démontre sa dérivabilité forte sur ce domaine ; l'évaluation continue
  des coordonnées fournit la réciproque. Le domaine est invariant, le
  générateur commute avec le groupe et `⟪X,AX⟫=0`.
* **Limites :** la suite `ω` peut être choisie comme la fréquence
  biharmonique libre déjà définie, mais la construction ne comprend ni
  transport, ni dissipation, ni induration. Elle ne démontre ni existence
  pour le couplage ni fermeture du bilan faible P7, et ne revendique pas
  de nouveauté bibliographique.
* **Couplage conditionnel :** dans
  [EDP079IntrinsicTransportP9.lean](./EDP079IntrinsicTransportP9.lean),
  deux trajectoires fortes existantes de `X'=AX+BX+F` avec même force
  et même donnée initiale sont égales. La borne quantitative de leur
  différence utilise le travail nul de `A` et la borne de `B`. Cette
  unicité ne prouve pas l'existence des trajectoires ni n'inclut les
  autres forces de l'EDP.
* **Validation :** compilation ciblée stricte et audit de chaque nouveau
  théorème ; seuls `propext`, `Classical.choice` et `Quot.sound` sont
  utilisés.

### Cycle Fusion — opérateur autonome du transport

* **Complément R2/R4 — contrôle conditionnel :** le travail satisfait
  `|⟪X,BX⟫| ≤ K ‖X‖²`, avec
  `K = |κ| (sqrt ρ)⁻¹ L (sqrt ε)⁻¹`. Pour deux trajectoires fortement
  différentiables `X'=BX+R`, `Y'=BY+S`, l'hypothèse explicite
  `⟪X-Y,R-S⟫ ≤ 0` fournit par Gronwall
  `‖X(t)-Y(t)‖² ≤ ‖X(a)-Y(a)‖² exp(2K(t-a))` sur `[a,b]`, puis
  l'unicité si les données initiales sont égales. La borne n'est pas
  présentée comme optimale. La dissipativité du résidu de l'EDP complète,
  l'existence des trajectoires fortes et l'application aux solutions faibles
  P7 restent à démontrer. Les quatre nouveaux théorèmes compilent avec
  `--wfail` et utilisent uniquement `propext`, `Classical.choice` et
  `Quot.sound`.
* **État antérieur :** le terme `κ u_x` était identifié coordonnée par
  coordonnée, sans preuve qu'il constituait un vecteur de phase dans `ℓ²`.
* **Construction certifiée :** pour `L > 0`, le module
  [EDP079IntrinsicTransportP9.lean](./EDP079IntrinsicTransportP9.lean)
  construit un opérateur linéaire borné `B` sur toute la phase. Il agit
  uniquement sur les coordonnées de vitesse, et sa `k`-ième coordonnée
  est exactement la projection de transport normalisée. Pour `ρ > 0`,
  elle est `sqrt(ρ)` fois le terme d'accélération physique de P7. Ses
  coefficients sont sommables au carré et
  `‖BX‖ ≤ |κ| (sqrt ρ)⁻¹ L (sqrt ε)⁻¹ ‖X‖`.
* **Structure et bilan :** `B²=0`, d'où le flot isolé exact
  `X(t)=X₀+t BX₀`, vérifié pour tout état initial et satisfaisant la
  loi de groupe et l'unicité parmi les trajectoires différentiables.
  Son énergie quadratique plus induration est exactement
  `E(X₀)+t ⟪X₀,BX₀⟫+(t²/2)‖BX₀‖²`. Pour une trajectoire fortement
  différentiable avec `X'=BX+R` et `R` continue, le bilan intégré
  conserve explicitement le travail `-κ ∫ u_x u_t` ; l'induration ne
  contribue pas dans la direction `BX`, car celle-ci a une composante
  de déplacement nulle.
* **Limites :** le flot isolé ne satisfait pas, en général, la cinématique
  de l'EDP complète : flexion, inertie couplée, viscosité, potentiel et
  induration dynamique ne sont pas inclus. Le résidu `R` n'est pas
  identifié à ces termes. Le résultat ne démontre ni stabilité ni
  existence globale de l'EDP, ni égalité énergétique pour les solutions
  faibles P7. Aucune nouveauté bibliographique n'est revendiquée.
* **Validation et suite :** compiler ce module avec `--wfail`, auditer ses
  axiomes et l'import racine ; construire l'existence du flot perturbé
  par `B`, sans négliger le domaine visqueux et les autres forces.

### Cycle Fusion — observables acoustiques et reprise R2

* **État antérieur :** le coefficient acoustique était établi localement,
  ainsi que l'existence de régions positives et d'une dégénérescence ; une
  force spectrale d'induration continue en le test était construite et
  majorée cubiquement, sans régularité établie en l'état.
* **E4 — référence libre :** [EDP079THzObservablesP10.lean](./EDP079THzObservablesP10.lean)
  définit les paramètres positifs et les fréquences biharmoniques libres en
  Hz, strictement positives et croissantes. `Q` est un proxy de mode isolé
  utilisant la diagonale de viscosité ; ni les fréquences propres ni les
  facteurs de qualité du système complet couplé ne sont ainsi démontrés.
* **Correction dimensionnelle :** dans la convention `u` en mètres et
  `κ u_x`, `ρ` est en kg/m, `ε` en N·m² et `κ` en N/m : `ε/κ` est en m³.
  L'échelle flexion–transport est `(ε/κ)^(1/3)`, pas `sqrt(ε/κ)`. Cette
  dernière exigerait un coefficient de tension d'une autre dimension et
  un autre terme spatial ; les deux conventions ne doivent pas être confondues.
* **E5 — fini sous hypothèses :** le travail d'une source projetée sur une
  fenêtre modale, les identités différentielle et intégrée et le signe de
  la dissipation sont établis pour une dynamique finie, sous équations
  modales, intégrabilité et positivité explicites. La matrice visqueuse est
  complète et les forces de transport/non-linéaires figurent dans un
  résidu de puissance : leur conservation et la limite infinie ne sont
  pas déduites. Une fenêtre d'indices n'est THz qu'après calibration.
* **E7 — acoustique gelée :** sur `[a,b]`, si `ρ > 0`, `C` est continue
  et `0 < Cmin ≤ C ≤ Cmax`, Lean borne le décalage entre
  `(b-a)/sqrt(Cmax/ρ) - τref` et
  `(b-a)/sqrt(Cmin/ρ) - τref`. Un résultat exclut une observation en
  dehors de cet intervalle élargi par la tolérance prescrite. Le cas
  uniforme est exact. `C=0` signifie ici dégénérescence de la métrique
  acoustique ; un horizon physique dispersif n'est pas établi. L'hypothèse
  `Cmin > 0` est locale, compatible avec l'obstruction globale encastrée.
* **Calcul reproductible, non expérimental :**
  [edp079_thz_observables.py](./edp079_thz_observables.py) réutilise le
  solveur modal existant. Pour les paramètres hypothétiques du script,
  `f₀ ≈ 0,213649 THz`, `Δτ ≈ -46,5374 fs` pour une zone uniforme
  supposée, et le seuil illustratif `3σ` vaut `21,2132 fs` pour deux
  erreurs indépendantes de `5 fs`, sans incertitude de modèle. Les quatre
  zéros du profil polynomial normalisé sont approximativement `0,0685718953`,
  `0,359457681`, `0,640542319`, `0,931428105`. Le profil et la zone uniforme
  sont deux exemples distincts ; aucun fond pompé réel n'est construit ici.
* **R2 — reprise :** [EDP079IntrinsicIndurationRegularityP9.lean](./EDP079IntrinsicIndurationRegularityP9.lean)
  déduit de la borne cubique que la force dans le dual énergétique et son
  représentant de Riesz sont différentiables au sens de Fréchet au zéro,
  avec dérivée nulle. Une décomposition en six termes et Cauchy–Schwarz
  démontrent ensuite qu'ils sont localement lipschitziens en tout état :
  sur la boule `‖X‖,‖Z‖ ≤ R`, la différence est bornée par
  `6 |c| L (sqrt ε)⁻⁴ R² ‖X-Z‖`. Aucun domaine `H⁴` n'est exigé.
  Ceci ne construit ni le générateur complet ni la dynamique dissipative.
* **Validation et suite :** les deux modules compilent avec `--wfail`,
  leurs axiomes sont `propext`, `Classical.choice`, `Quot.sound` ; syntaxe
  Python, trois tests numériques et l'exécution ont été vérifiés. Restent
  notamment le générateur et le bilan infini, la reconstruction dynamique,
  et une calibration expérimentale avec
  incertitudes et contrôle du régime acoustique.

### Cycle Fusion — bilan spectral et symbole gelé

* **Résultat visé et état antérieur :** raccorder l'inégalité intégrée P7–P8
  à la phase primaire, puis caractériser une propriété locale de l'opérateur
  linéarisé. L'inégalité précédente utilisait des champs faibles, et la
  métrique acoustique ne fournissait pas un spectre global.
* **Résultats conditionnels :** dans
  [EDP079IntrinsicEnergyBalanceP9.lean](./EDP079IntrinsicEnergyBalanceP9.lean),
  `edp079P7_intrinsic_phase_energy_ae` identifie presque partout l'énergie
  quadratique à `‖X t‖² / 2` ; `edp079P7_intrinsic_full_energy_of_P2`
  construit une trajectoire cinématiquement admissible et lui transfère
  l'inégalité intégrée complète. Dans
  [EDP079FrozenTangentP10.lean](./EDP079FrozenTangentP10.lean),
  `edp079_frozen_tangent_quadratures` identifie le symbole spatial gelé
  `c w₀² ξ² + (ε + c p₀²) ξ⁴` et
  `edp079_frozen_tangent_symbol_coercive` le minore par
  `μ(ξ² + ξ⁴)` pour un `μ > 0`, lorsque `ε,c > 0` et `w₀ ≠ 0`.
  Un exemple polynomial encastré vérifie ces conditions en un point.
* **Hypothèses :** le raccord énergétique exige les objets P4/P7, leurs
  bornes P2, `L,T,ε,ρ > 0` et un potentiel continu. Le symbole est calculé
  pour deux jets en quadrature à coefficients gelés ; il ne donne pas une
  coercivité de jets arbitraires ni une estimation globale.
* **Validation :** les deux modules compilent individuellement avec
  `lake -f lakefile.lean --wfail build MCDS.EDP079IntrinsicEnergyBalanceP9`
  et `lake -f lakefile.lean --wfail build MCDS.EDP079FrozenTangentP10` ;
  les axiomes imprimés sont `propext`, `Classical.choice` et `Quot.sound`.
* **Limites et suite :** la correction d'induration, le potentiel, la
  dissipation et le travail signé restent exprimés par les champs faibles :
  aucune fermeture autonome ni égalité énergétique infinie n'est démontrée.
  La coercivité gelée n'établit ni stabilité ni spectre de l'opérateur à
  coefficients variables ; ce module seul ne prouve pas que le fond
  polynomial satisfait une équation stationnaire. Prochaines étapes :
  identifier les forces et corrections intrinsèques et contrôler l'opérateur
  linéarisé autour du fond forcé construit ci-dessous.

### Cycle Fusion — fond stationnaire forcé

* **Résultat visé et état antérieur :** exhiber un fond encastré non trivial
  qui satisfait effectivement l'équation avec une source, plutôt qu'utiliser
  seulement un profil géométrique de test.
* **Construction :** dans
  [EDP079StationaryForcedP10.lean](./EDP079StationaryForcedP10.lean),
  `u₀(x) = a x²(L-x)²`, avec ses dérivées `p₀,w₀,r₀,s₀`, est encastré et
  non nul pour `L > 0`, `a ≠ 0`. La source statique est définie par
  `f = ε s₀ + κ p₀ - Vprime(u₀) + c(w₀³ + 4 p₀ w₀ r₀ + p₀² s₀)`.
  Les théorèmes `edp079_stationary_strong_equation` et
  `edp079_stationary_forced_weak_equation` établissent respectivement
  l'équation forte et sa formulation faible spatiale avec cette source.
  `edp079_stationary_forced_frozen_example` raccorde le même fond forcé à
  une rigidité acoustique positive en `x = 1/4` et au symbole gelé coercif.
* **Hypothèses :** `Vprime` continu assure une source continue et de carré
  intégrable sur l'intervalle ; la formulation faible utilise des tests
  globalement réguliers encastrés. L'exemple fixe `L = a = ε = c = 1`,
  `κ = 0`, `Vprime = 0` et sa source vaut `32` en `x = 0`.
* **Validation :** `lake -f lakefile.lean --wfail build
  MCDS.EDP079StationaryForcedP10` réussit ; les axiomes imprimés sont
  `propext`, `Classical.choice` et `Quot.sound`.
* **Limites et suite :** ce forçage spatial statique n'est pas un pompage
  THz. La vitesse étant nulle, les termes dissipatifs temporels s'annulent ;
  on n'a démontré ni stabilité, ni spectre sur le domaine, ni existence d'un
  état excité entretenu dynamiquement. Il reste à contrôler l'opérateur et
  le reste sur ce fond, puis les perturbations et leurs conditions aux bords.

### Cycle Fusion — linéarisation intégrée du fond forcé

* **État antérieur :** le résidu complet était linéarisé ponctuellement ;
  seule la variation de l'induration était intégrée. Le fond polynomial
  forcé satisfaisait la formulation faible pour des tests encastrés.
* **Résultat :** [EDP079ForcedLinearizationP10.lean](./EDP079ForcedLinearizationP10.lean)
  traite le résidu complet, source soustraite, autour de ce fond.
  `edp079_forced_perturbation_integral_expansion` donne son développement
  polynomial exact jusqu'à l'ordre trois ;
  `edp079_forced_perturbation_integral_hasDerivAt` identifie sa dérivée
  intégrée, y compris inertie, amortissement, transport, flexion, potentiel
  et induration. `edp079_forced_perturbation_residual_zero` vérifie la
  condition au fond, et `edp079_forced_perturbation_remainder_bound` borne
  le reste par `C τ²` pour `|τ| ≤ 1`.
* **Hypothèses :** force de potentiel affine `Vprime(z) = v₀ + v₁ z` ;
  jets de perturbation et de test continus pour la dérivée et la borne ;
  tests lisses encastrés pour l'annulation du résidu. La constante `C`
  dépend de la direction et du test : ce n'est pas une borne uniforme de
  Fréchet dans une norme d'énergie.
* **Coercivité conditionnelle :** sur `[0,1]`, pour `c ≥ 0` et
  `ε > 12 c a²`, `edp079_stationary_unit_integrated_tangent_coercive`
  minore la forme intégrée flexion–induration par
  `(ε - 12 c a²) ∫ |hₓₓ|²`. L'exemple `a = c = 1`, `ε = 13`
  est non trivial et possède une source non nulle.
* **Opérateur spatial complet sous signe :**
  [EDP079ForcedSpatialCoercivityP10.lean](./EDP079ForcedSpatialCoercivityP10.lean)
  ajoute le potentiel affine et le transport. Pour un déplacement testé
  par lui-même, `h(0) = h(1) = 0` implique `∫ κ hₓ h = 0` ; si
  `v₁ ≤ 0`, le terme `-v₁ ∫ h²` est non négatif.
  `edp079_stationary_full_spatial_tangent_coercive` conserve alors la
  même minoration en courbure sous `ε > 12 c a²`. Si `v₁ ≥ 0`, le
  théorème `edp079_stationary_full_spatial_tangent_coercive_positive_slope`
  absorbe aussi le potentiel pour des tests réguliers encastrés, sous
  `ε > 12 c a² + v₁`, grâce à l'estimation de Poincaré existante.
* **Contre-exemple :** pour `c = κ = 0`, `ε = 1`, `v₁ = 505` et le
  déplacement encastré `h(x) = x²(1-x)²`, le théorème
  `edp079_stationary_large_potential_negative_direction` calcule
  `∫₀¹ (hₓₓ² - 505 h²) dx = -1/630`. La positivité spatiale ne vaut
  donc pas sans condition sur le potentiel.
* **Validation et limites :** compilation stricte des deux modules et audit
  des axiomes standards ; pas de `sorry`. La constante du reste dépend de
  la direction. La coercivité est celle du formulaire spatial testé par
  le déplacement : elle ne contrôle pas le travail du transport testé par
  la vitesse et ne démontre ni stabilité temporelle, ni spectre, ni métrique
  acoustique globalement positive. Prochaine étape : estimations uniformes
  dans l'espace d'énergie et contrôle de l'évolution des perturbations.

### Cycle Fusion — induration sur la phase spectrale

* **État antérieur :** le bilan P7–P8 comportait une énergie d'induration
  exprimée par les champs faibles, sans fonctionnelle construite sur chaque
  état spectral fini.
* **Construction :** [EDP079IntrinsicIndurationP9.lean](./EDP079IntrinsicIndurationP9.lean)
  reconstruit la pente continue comme primitive de la courbure et démontre
  son unicité ainsi que son accord avec la projection `L²` existante.
  `edp079SpectralIndurationEnergy` définit l'énergie quartique à partir du
  seul état spectral, via sa synthèse ; sa densité est intégrable pour tout
  état d'énergie finie et l'énergie est positive pour `c ≥ 0`.
  L'égalité avec l'expression spatiale est démontrée lorsque les champs
  sont les projections correspondantes.
* **Bornes énergétiques certifiées :** la pente reconstruite vérifie
  `‖p_X‖∞ ≤ √L ‖w_X‖₂`, et la courbure
  `‖w_X‖₂ ≤ (√ε)⁻¹ ‖X‖`. Ainsi, pour `L > 0`,
  `|E_ind(X)| ≤ |c| L (√ε)⁻⁴ ‖X‖⁴ / 2`, sans hypothèse de
  sommabilité d'ordre quatre. Les coefficients non dégénérés physiquement
  correspondent à `ε > 0` ; la définition Lean utilise l'inverse total
  de `√ε` même hors de ce régime. Ces estimations ne sont pas un bilan
  temporel.
* **Couplage candidat :** `edp079SpectralIndurationPairing` construit les
  deux appariements non linéaires pour deux états d'énergie finie et démontre
  leur intégrabilité, leur identification aux projections et l'identité
  diagonale `N(X,X) = 4 E_ind(X)`. Pour `X` fixé,
  `edp079SpectralIndurationTestForce` est une fonctionnelle linéaire
  continue de `Y` pour tout `X`, avec la borne
  `|N(X,Y)| ≤ 2 |c| L (√ε)⁻⁴ ‖X‖³ ‖Y‖`. Aucune sommabilité
  supplémentaire d'ordre quatre n'est supposée.
  `edp079_spectral_induration_energy_has_directional_derivative`
  identifie de plus `N(X,Y)` à la dérivée de
  `t ↦ E_ind(X + t Y)` en `t = 0`, pour tous états d'énergie finie.
  `edp079_spectral_induration_energy_derivative_on_line` étend cette
  identité à chaque instant d'une trajectoire affine.
  Par représentation de Riesz, `edp079SpectralIndurationGradient` est un
  vecteur de phase dont le produit scalaire avec `Y` vaut `N(X,Y)` ; il
  satisfait la même borne cubique. L'appariement est nul pour tout test
  dont la courbure reconstruite est nulle, quelle que soit sa vitesse.
* **Raccord modal conditionnel :** pour `ε > 0`, chaque test encastré,
  donc chaque mode P7, possède un état spectral canonique de vitesse
  nulle dont les projections reproduisent sa pente et sa courbure.
  Dans [EDP079IntrinsicEnergyBalanceP9.lean](./EDP079IntrinsicEnergyBalanceP9.lean),
  `edp079P7_modal_rate_with_intrinsic_induration` réécrit alors la loi
  d'accélération P7 avec la force intrinsèque presque partout pour chaque
  mode ; l'identification des termes d'induration elle-même utilise un
  ensemble de temps commun à tous les modes. Avec la cinématique spectrale
  et l'identification des coefficients, le théorème
  `edp079P7_intrinsic_modal_rate_with_induration` donne la dérivée des
  coefficients de vitesse de la trajectoire `X`, sur un ensemble de temps
  commun à tous les modes. Ces énoncés généraux supposent explicitement
  que les tranches spatiales `p,w` coïncident presque partout avec les
  projections de `X`.
  Cette hypothèse de projection est réalisable pour toute phase fixe :
  `edp079P7_stationary_projection_slices_exist` construit les deux champs
  espace-temps `L²` associés. Il ne prétend pas que ces champs constituent
  une solution stationnaire de l'EDP.
  `edp079_spectral_displacement_coefficient` identifie les coefficients
  du déplacement reconstruit aux amplitudes spectrales, pour tout état.
  `edp079_spectral_sobolev_triplet_of_modal_coefficients` démontre que
  ces coefficients déterminent aussi la pente et la courbure dès que le
  triplet spatial appartient à la complétion Sobolev. Enfin,
  `edp079P7_projection_slices_of_sobolev_modal` en déduit l'hypothèse
  de projection presque partout en temps si ces conditions sont vérifiées
  pour les tranches effectives. `EDP079P4ModalLimit.sobolev_slices`
  établit maintenant cette appartenance pour les tranches P4 : les
  convergences fortes des trois champs donnent une sous-suite commune
  convergeant en `L²` spatial presque partout en temps, et l'espace des
  triplets encastrés est séquentiellement fermé. Le théorème
  `edp079P7_intrinsic_trajectory_with_sobolev_slices_of_P2` applique ce
  raccord à la trajectoire effectivement construite depuis P2 : les
  coefficients P7 fournissent l'identification modale, sans hypothèse
  supplémentaire de projection ou d'appartenance Sobolev des tranches.
  `edp079P7_displacement_velocity_projection_of_coefficients` identifie
  également le déplacement et la vitesse à leurs synthèses en `L²` presque
  partout, à partir des coefficients modaux correspondants.
  `edp079P7_intrinsic_modal_rate_with_induration_of_P2` en déduit une
  trajectoire satisfaisant les équations modales avec force d'induration
  intrinsèque sur un ensemble de temps commun à tous les modes.
  `edp079P4_velocity_derivative_modal_ae` transfère ensuite la viscosité
  vers la courbure du test par intégration par parties faible.
  `edp079P7_intrinsic_modal_rate_closed_on_phase` donne ainsi, pour une
  trajectoire satisfaisant ses hypothèses P7 et de dérivée faible spatiale,
  une loi de taux de chaque mode exprimée par l'état spectral seul, même
  lorsque `ν ≠ 0`. Le corollaire
  `edp079P7_intrinsic_modal_rate_closed_on_phase_of_P2` construit une
  telle trajectoire à partir des hypothèses P2 et des réalisations P4/P7.
  Cette fermeture coordonnée ne construit pas encore un générateur à valeurs
  dans `ℓ²`, un flot global, ni la réciproque SES–EDP.
* **Évolution et transport cylindrique :** `IntrinsicSpectralEvolution`
  regroupe la cinématique et la loi de taux intrinsèque ; si `Vprime` est
  continue, son appariement modal est intégrable pour tout état énergétique.
  `edp079P7_intrinsic_evolution_of_P2` construit une telle trajectoire sous
  les hypothèses P2/P4/P7, et
  `edp079_intrinsic_cylindrical_transport_closed` exprime le taux de toute
  observable cylindrique différentiable à partir de la seule phase courante.
  Les coefficients de cette loi utilisent encore des intégrales des champs
  reconstruits : leur calcul par sommes modales et la convergence de ces
  sommes ne sont pas établis ici.
  Le flot biharmonique libre donne une réalisation non vacante pour tout
  état initial, mais ne prouve pas l'existence générale du régime non linéaire.
  Sous cette même hypothèse et les hypothèses du bilan P7,
  `edp079P7_intrinsic_energy_inequality_with_induration` remplace aussi
  l'énergie d'induration spatiale par sa fonctionnelle spectrale dans
  l'inégalité intégrée. `edp079P7_intrinsic_induration_energy_of_P2`
  obtient cette inégalité pour la trajectoire construite sous P2 et les
  hypothèses P4/P7, sans ajouter l'hypothèse de projection. Le théorème
  `edp079P7_intrinsic_energy_inequality_with_projected_terms` réexprime
  aussi le potentiel, le frottement et le transport à partir de la phase
  et de ses projections, mais conserve le champ faible `q` dans sa
  représentation initiale de la dissipation.
  `edp079P7_intrinsic_evolution_energy_of_P2` établit cette inégalité
  et l'évolution intrinsèque pour une même trajectoire.
* **Dissipation intrinsèque — démontrée sous hypothèses P2/P4/P7 :**
  pour la vitesse reconstruite `v_X`, poser
  `d_k(X) = -∫ v_X φ'_k` et
  `D_visc(X) = ∑'_k d_k(X)²`. Le domaine explicite
  `edp079SpectralViscousDomain` exige la sommabilité de cette série :
  une phase d'énergie finie quelconque n'est pas supposée y appartenir.
  `edp079P4_weak_spatial_pair_ae` établit l'intégration par parties sur
  presque toute tranche sous l'hypothèse de dérivée faible spatiale P3 ;
  `edp079P4_intrinsic_viscous_parseval` utilise la base complète des
  valeurs modales pour prouver `∑ d_k(X(t))² = ∫ q(t,x)² dx`.
  Le résultat est indépendant de l'orthogonalité des pentes modales ;
  `edp079P4_weak_spatial_derivative_unique` assure l'unicité p.p. du
  champ dérivé parmi ceux satisfaisant la formulation faible P3.
  `edp079P7_intrinsic_evolution_phase_energy_of_P2` construit une même
  trajectoire satisfaisant l'évolution coordonnée, l'appartenance au
  domaine visqueux presque partout, et l'inégalité intégrée dont tous
  les termes dépendent de la phase et de ses projections, sans `q`.
  La sommabilité p.p. est essentielle : hors domaine, la convention
  Lean de `tsum` ne représente pas une énergie divergente.
  `edp079_spectral_viscous_domain_iff_modal_derivative` démontre que
  cette sommabilité équivaut à l'existence d'un unique élément `L²`
  ayant les coefficients `d_k` ; sa norme carrée est `D_visc`.
  Lorsqu'une dérivée faible P3 existe et que la vitesse coïncide p.p.
  avec la projection de la phase,
  `edp079P4_modal_derivative_reconstructs_weak_slice` identifie cet
  élément à la tranche `q(t,·)` en `L²`, pour presque tout temps.
  **Obstruction démontrée :** cette condition modale ne suffit pas pour
  la formulation faible P3 avec traces homogènes. Pour la phase de vitesse
  constante égale à 1, tous les `d_k` sont nuls car les modes sont
  encastrés. L'unique élément reconstruit est donc nul, mais le test
  spatial `x` donne une identité de bord impossible puisque `L > 0`
  (`edp079_spectral_constant_velocity_no_full_weak_derivative`).
  La réciproque exige donc explicitement les traces appropriées ; il ne
  serait pas correct d'identifier le domaine modal seul à celui de P3.
* **Continuité de la reconstruction de pente :** le choix du représentant
  continu est linéaire en la phase, et
  `edp079_spectral_slope_bounded_difference_le` démontre
  `‖p_X - p_Y‖∞ ≤ √L · (√ε)⁻¹ · ‖X - Y‖`. Cette borne résulte du
  raccord entre les primitives et les appariements `L²` avec les
  indicatrices d'intervalle. Elle constitue une étape vers la continuité
  de la force non linéaire, sans établir à elle seule une borne
  localement lipschitzienne de cette force.
* **Validation et limites :** compilation stricte du module, sans `sorry`,
  avec axiomes standards. La continuité est démontrée en la variable de
  test, à état fixé ; elle ne prouve pas encore la continuité ou le
  caractère localement lipschitzien de la force en `X`. La dérivée
  démontrée est directionnelle ; la différentiabilité de Fréchet et la
  règle de chaîne temporelle correspondante restent à établir. Le raccord
  des tranches est établi pour les limites P4 construites sous les hypothèses
  indiquées, pas pour toute solution faible arbitraire.
  Le nouveau bilan est une **inégalité pondérée**, pas une égalité
  dynamique exacte. Il ne prouve ni l'intégrabilité ou la régularité
  temporelle pour une trajectoire spectrale arbitraire, ni la réciproque
  SES–EDP, ni l'existence d'un générateur non linéaire dans la phase.
  La représentation des autres couplages par des sommes modales
  convergentes et la caractérisation du domaine visqueux **avec traces**
  restent à établir.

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
| **P10 — Verrou E** | Relier la dynamique spectrale à une géométrie effective et à des observables calibrées, notamment dans une bande THz candidate. | Fondements P4–P9 applicables, dynamique P7–P8 à fermer selon le résultat visé, modèle physique et calibration indépendants. | [Jalons P10](#verrou-e-p10) : linéarisation et forçage certifiés, domaine de validité explicite, analyse du no-go et prédictions quantitatives falsifiables ; aucune interprétation gravitationnelle n'est présupposée. |

### Graphe des dépendances

```text
Galerkin fini ──→ P0 ──→ P1
       │                   └ ─ ─→ P2  (seulement si utilisé)
       └────────────────────────→ P2 ──→ P3 ──→ P4 ──→ P5 ──→ P6
                                                           └──→ P7 ──→ P8
P0, P1, P2, P3, P4, P5, P6, P7, P8 ───────────────────────────────→ P9
P4–P9 et hypothèses propres au modèle ─────────────────────────────→ P10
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
| P9 ← P0…P8 : conclusion du programme spectral | Le build valide les implications écrites, non leurs applications. | Livrer des exemples satisfaisant simultanément les hypothèses, les exclusions, les dépendances disponibles dans un checkout reproductible, le build strict et l'audit d'axiomes. Le [verrou E / P10](#verrou-e-p10) reste une branche d'application séparée, avec ses propres résultats à établir. |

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
`edp079P7_modal_representatives_bounded_of_P2` construit ces représentants
avec des séries d'énergie sommables à **tout** temps de `[0,T]` et la cinématique
`aₖ′ = bₖ` à tout temps intérieur. Il ne démontre pas la dérivabilité
de l'énergie infinie.

### Feuille de route — dynamique spectrale primaire

1. **Phase et reconstruction.** Le module
   [`EDP079IntrinsicSpectralP9.lean`](./EDP079IntrinsicSpectralP9.lean)
   définit `SpectralPhaseSpace` comme produit hilbertien de deux espaces `ℓ²`
   de coordonnées normalisées en énergie. La complétude P4 donne
   `edp079SpectralSynthesis`, une équivalence linéaire isométrique vers le
   produit des espaces spatiaux de courbure et de vitesse, sans supposer de
   représentant spatial ponctuel. Pour `ε,ρ > 0`,
   `edp079_spectral_phase_has_energy` et
   `edp079_spectral_synthesis_physical_energy` relient exactement la norme
   aux poids physiques `ε λₖ` et `ρ`.
2. **Évolution intrinsèque faible.** Pour une trajectoire supposée
   cinématiquement admissible, `edp079_intrinsic_cylindrical_transport`
   donne presque partout la règle de transport de toute observable
   différentiable à un nombre fini de coordonnées. Ce résultat n'identifie
   pas l'accélération comme fonction fermée de l'état.
   `edp079P7_intrinsic_trajectory_of_P2` construit cette trajectoire à partir
   des représentants P7 sous les bornes P2 ; `edp079P7_intrinsic_modal_rate`
   lui transmet presque partout l'équation modale avec un terme d'échange
   exprimé par les champs faibles. Il reste à identifier directement sur les
   suites les couplages non linéaires et les transferts, puis passer à l'énergie
   infinie avec les hypothèses de sommabilité effectivement démontrées.
   Dans le **cas libre** sans couplage ni dissipation, les rotations de
   `edp079FreeSpectralEvolution` forment un groupe conservant exactement la
   norme et fortement continu pour toute suite de fréquences, même non bornée.
   Pour `freqₖ = √ε √λₖ / √ρ`, avec `L, ε, ρ > 0`,
   `edp079_free_biharmonic_modal_derivatives` démontre `aₖ′ = bₖ` et
   `ρ bₖ′ = -ε λₖ aₖ` à tout temps, sans supposer de sommabilité d'ordre
   quatre ; `edp079_free_biharmonic_kinematics` établit la cinématique
   intrinsèque sur tout intervalle fini. Ces résultats ne ferment pas
   l'évolution 079 forcée ou non linéaire.
3. **Dualité dynamique.** Prouver les deux implications entre trajectoires
   spectrales et solutions spatiales faibles dans des classes précisément
   définies, y compris les traces et le bilan énergétique. Exhiber un régime
   d'énergie finie hors du domaine biharmonique pour distinguer cette classe
   faible de la formulation spatiale forte.

Validation de la phase et du transport cylindrique :
`lake -f lakefile.lean --wfail build MCDS.EDP079IntrinsicSpectralP9`
réussit ; les `#print axioms` du module ne mentionnent que `propext`,
`Classical.choice` et `Quot.sound`. Le module est également importé par
[`MCDS.lean`](../MCDS.lean), vérifié avec `lake env lean -DwarningAsError=true MCDS.lean`.

Une équivalence de représentations ne démontre pas à elle seule une primauté
ontologique du spectre, une interprétation physique du vide ou une nouveauté
scientifique par rapport à la littérature.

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
3. **Jauge sur fenêtres finies (`P7.3`, [`SpectralGaugeQuotient.lean`](./SpectralGaugeQuotient.lean)) :** Pour chaque fenêtre modale, existence de transferts et équivalence de jauge caractérisée par leur frontière. Cela ne construit pas un quotient de jauge infini ni une loi de transport globale du générateur.

**Validation de P7 complet.** `lake -f lakefile.lean --wfail build MCDS.EDP079SpectralRealizationP7` : `Build completed successfully`, zéro `sorry`, axiomes standards uniquement (`propext`, `Classical.choice`, `Quot.sound`).

---

## P8 — Raccord au théorème maître SES (`EDP079MasterSESInstanceP8.lean`)

Formalisé dans [`EDP079MasterSESInstanceP8.lean`](./EDP079MasterSESInstanceP8.lean) :

* **Système spectral infini de l'EDP 079 (`edp079SpectralSystem`) :** Instanciation explicite de `SpectralEvolutionSystem` sur `Mode := ℕ × Bool` avec poids d'inertie $\rho$ sur `(k, true)` et poids de rigidité de flexion $\varepsilon \lambda_k$ sur `(k, false)`. Sous le poids $\psi(x) = x/2$ (`edp079HalfWeight`), `infSpectralQWeighted` coïncide exactement avec l'énergie mécanique quadratique infinie (`edp079_infSpectralQWeighted_eq_phase_energy`).
* **Énoncé faible/intégré (`WeakIntegralPDEMasterTheorem`) :** `weak_integral_universal_pde_law_theorem` couple le théorème maître ponctuel à une implication qui restitue l'inégalité déjà supposée dans `IsWeakIntegratedSpectralTrajectory`. Il ne dérive pas à lui seul cette hypothèse pour la trajectoire P7.
* **Raccord P7–SES (`edp079_master_ses_instance`) :** Le théorème associe à une réalisation P7 fournie le théorème maître intégré générique. Il n'établit pas à lui seul que la trajectoire P7 satisfait une loi de transport du générateur infini `edp079SpectralSystem`.
  Le théorème `edp079P7_phase_energy_ae` utilise désormais Parseval pour identifier,
  presque partout en temps, l'énergie quadratique du système spectral infini à la
  somme des énergies cinétique et de flexion physiques, sans hypothèse séparée de
  sommabilité. `edp079P7_ses_corrected_energy_inequality` démontre le bilan intégré
  SES avec les termes non quadratiques et de transport signés explicitement conservés.
  `edp079P7_full_integrated_energy_inequality` regroupe ces termes en une énergie
  totale et un travail de transport dépendant du temps, sous intégrabilité des
  deux densités non quadratiques. Cette intégrabilité découle d'une limite modale
  et de la borne de courbure P4 (`edp079P7_full_integrated_energy_of_modal_limit`).
  `edp079P9_full_ses_realization_of_energy_bound_on_interval` construit une
  telle réalisation sous la borne énergétique et la petitesse virielle explicites.
  `edp079P9_full_ses_energy_realization_of_exact_smallness` construit cette même
  réalisation pour toute donnée de la complétion énergétique, sous la condition
  explicite sur son énergie et l'énergie de la phase nulle, sans imposer de
  trajectoires ni de borne de courbure externes. Si `P 0 = 0`, le théorème
  `..._zero_baseline` utilise seulement l'énergie exacte. Si `c = 0`,
  `edp079P9_full_ses_linear_energy_realization` n'exige aucune petitesse,
  même en présence du potentiel et du transport signé.
  Lorsque `c = κ = 0` et `P = 0`, `edp079P7_quadratic_integrated_ses` déduit de P7
  la propriété `IsWeakIntegratedSpectralTrajectory` ; la dissipation correspondante
  est non négative si `ν, γ ≥ 0`. Cela ne démontre pas une loi de transport modale
  infinie pour le générateur SES. Le contre-exemple
  `edp079_weak_integrated_does_not_imply_pointwise_transport` formalise cette
  distinction : modifier une trajectoire en un seul instant préserve le bilan
  intégré mais peut détruire la dérivabilité ponctuelle de l'énergie. Il concerne
  le bilan intégré seul et ne prétend pas être une réalisation P7.

---

## P9 — Instance biharmonique encastrée et non-vacuité (`EDP079ConcreteBiharmonicP9.lean`)

Formalisé dans [`EDP079ConcreteBiharmonicP9.lean`](./EDP079ConcreteBiharmonicP9.lean) :

* **Racines caractéristiques encastrées (`clampedDimlessRoot`, `clampedBeta`, `clampedEigenvalue`) :** La suite utilise la sélection alternée de `edp079P9Root` : l'indice `2m` est dans $\bigl(2\pi(m+1)-\tfrac{\pi}{2},\,2\pi(m+1)\bigr)$ et l'indice `2m+1` dans $\bigl(2\pi(m+1),\,2\pi(m+1)+\tfrac{\pi}{2}\bigr)$. `clampedCharFn_left_root_eq` et `clampedCharFn_right_root_eq` prouvent l'unicité dans chacun de ces intervalles. `clampedCharFn_positive_root_exhaustive` prouve que toute racine strictement positive de $\cosh(y)\cos(y)=1$ figure dans la suite ; `clampedBeta_exhaustive` en déduit l'exhaustion des nombres d'onde positifs. Chaque racine donne $\beta_k=y_k/L>0$ et $\lambda_k=\beta_k^4>0$. Cette exhaustion des racines ne prouve pas à elle seule que tous les vecteurs propres du résolvant satisfont l'ODE classique.
  `clamped_boundary_coefficients_classification` démontre aussi que toute combinaison non nulle des deux profils encastrés à gauche, satisfaisant les deux conditions à droite, utilise une racine de la suite et le coefficient modal correspondant.
  Dans [`EDP079BiharmonicODEP9.lean`](./EDP079BiharmonicODEP9.lean), l'unicité de l'ODE par Grönwall et `edp079P9_classical_clamped_classification` classent toute solution **déjà classique** non nulle et encastrée, avec des dérivées aux extrémités, comme multiple d'un mode explicite.
* **Modes propres encastrés explicites (`clampedRawPhi`, `clampedPhi`) :**
  $$\psi_k(x) = \cosh(\beta_k x) - \cos(\beta_k x) - \sigma_k\bigl(\sinh(\beta_k x) - \sin(\beta_k x)\bigr), \qquad \sigma_k = \frac{\cosh y_k - \cos y_k}{\sinh y_k - \sin y_k},$$
  avec preuves formelles des 4 dérivées (`HasDerivAt` jusqu'à $\psi_k^{(4)} = \lambda_k \psi_k$), des 4 conditions aux limites encastrées $\psi_k(0) = \psi_k'(0) = \psi_k(L) = \psi_k'(L) = 0$, de la positivité stricte de $\int_0^L \psi_k^2\,dx$, de l'orthonormalité $L^2$ et de l'orthogonalité de courbure $\int_0^L \varphi_i''\varphi_j''\,dx = \lambda_i \delta_{ij}$ par intégration par parties quadruplée (`clampedPhi_stiffness_eq_eigenvalue_mass`, `clampedPhi_orthonormal`).
* **Complétude et certification :** `edp079P9_biharmonicCompleteness` démontre `EDP079BiharmonicCompletenessHypothesis` pour tout $L>0$. `edp079P9_end_to_end_without_completeness_assumption` applique le raccord P9 à une réalisation P7 fournie. `edp079P9_spectral_realization_of_virial_smallness` construit cette réalisation, ainsi que la solution faible et son raccord au théorème maître intégré, à partir d'une suite de Galerkin préparée, de ses bornes et de la petitesse virielle ; aucune hypothèse de densité n'est alors nécessaire. La production de cette suite et de ces bornes reste une hypothèse.
  `edp079P9_spectral_realization_of_energy_bound` remplace les deux bornes de vitesse
  et de courbure par une seule borne d'énergie coercive, sous positivité du potentiel
  et petitesse virielle correspondante. La suite préparée et sa borne restent supposées.
  `edp079P9_energy_bound_of_lyapunov` déduit cette borne uniforme d'une borne initiale
  commune sous les hypothèses coercives et de dissipation de Lyapunov.
  `edp079P9_spectral_realization_of_initial_energy` combine ce résultat avec P9 :
  la suite de trajectoires, la préparation des données et la petitesse virielle restent
  des hypothèses ; la continuité des accélérations découle du système fini.
  `edp079P9_spectral_realization_of_initial_energy_gronwall` utilise à la place une
  borne de Grönwall sur `[0,T]`, sans les hypothèses additionnelles de Lyapunov,
  mais avec une condition de petitesse virielle dépendant de `T`.
  Pour `c = 0`, `edp079P9_spectral_realization_linear_bending` supprime cette
  condition de petitesse, sans supposer que le potentiel ou le transport sont nuls.
  `edp079P9_finite_time_trajectory_family` construit pour toute suite de phases
  initiales finies des trajectoires régulières, avec résidu modal nul sur `[0,T]`
  et borne de Grönwall, sous force `C¹` et potentiel positif.
  Les variantes `..._on_interval` des étapes P3–P7 et
  `edp079P9_spectral_realization_of_energy_bound_on_interval` n'exigent les équations
  que sur `[0,T]`. `edp079P9_realization_of_prepared_initial_phases` les combine :
  pour des phases initiales finies dont les quatre champs convergent fortement et dont
  les énergies sont uniformément bornées, elle construit les trajectoires, la limite
  faible et P7 sous la petitesse virielle explicite. La préparation forte implique
  automatiquement une borne uniforme des énergies initiales
  (`edp079P5_prepared_initial_energy_bounded`). Pour `c = 0`,
  `edp079P9_linear_prepared_phase_realization` utilise cette borne et ne suppose
  ni borne initiale distincte ni petitesse virielle.
  `edp079P9_regular_zero_velocity_prepared` construit les phases pour un déplacement
  encastré régulier et une vitesse nulle. `edp079P9_velocity_prepared` approche
  toute vitesse dans `L²` ; `edp079P9_regular_prepared` combine ces résultats.
  Pour `c = 0`, `edp079P9_linear_regular_realization` fournit ainsi la solution
  et P7 pour un déplacement régulier et une vitesse `L²` arbitraire.
  `edp079P9_energy_prepared` construit maintenant des phases pour toute courbure
  de la complétion énergétique et toute vitesse `L²` ; pour `c = 0`,
  `edp079P9_linear_energy_realization` fournit la solution et P7 sans petitesse.
  Dans le cas purement quadratique (`c = κ = 0`, `P = Vprime = 0`),
  `edp079P9_quadratic_energy_ses_realization` fournit aussi une trajectoire SES
  faible intégrée pour toutes ces données.
  Pour `c ≥ 0`, `edp079P9_energy_realization_under_smallness` construit une borne
  initiale finie dont la petitesse virielle implique la réalisation.
  `edp079P9_energy_realization_of_exact_smallness` supprime cette borne
  existentielle : la condition stricte utilise le maximum de l'énergie initiale
  exacte et de l'énergie de la phase nulle `L * P 0`. La preuve met à zéro un
  nombre fini d'approximants, puis utilise la convergence des énergies.
  Si `P 0 = 0`, `edp079P9_energy_realization_zero_baseline` réduit cette
  condition à la seule énergie initiale exacte.
* **Ordre des paramètres :** les raccords P8, P9 et unifié utilisent l'ordre effectif de P7 : `T ρ ν γ ε κ c Vprime P`. Ils ne confondent ni la longueur avec la densité, ni le potentiel avec sa force.
* **Instance nulle :** `edp079P9_zero_data_realization` construit une réalisation pour des données initiales nulles lorsque `Vprime 0 = 0`, avec une suite de Galerkin identiquement nulle. L'existence pour des données énergétiques arbitraires dans le régime `c = 0` est fournie séparément par `edp079P9_linear_energy_realization`.
* **Statut épistémologique (`Verrou E`) :** La chaîne `P0 → P9` certifie les implications mathématiques effectivement démontrées, et non une théorie complète du vide actif. Le fait que cette architecture spectrale n'introduise pas la gravité comme hypothèse ne démontre pas qu'elle en émerge; cette possibilité reste une conjecture distincte qui exigerait une dérivation géométrique effective et des conséquences observables testables.

**Audit spectral ciblé.** Les modules P9 de régularité et de classification compilent avec `--wfail` ; les résultats finaux dépendent uniquement de `propext`, `Classical.choice` et `Quot.sound`, sans `sorry`. Le build strict de toute la bibliothèque reste bloqué par des avertissements d'import préexistants dans `GeometrieEffectiveSystemesDissipatifs.lean` et `EDP079Unifie.lean`, indépendants de ce raccord spectral.

## Diagnostic de positivité de réflexion : portée du résultat

Dans [`EDP079Unifie.lean`](./EDP079Unifie.lean), le théorème
[`biharmonic_propagator_eq_schwinger_even_fourier_transform`](./EDP079Unifie.lean#L1597)
identifie le propagateur euclidien à la transformée cosinus de l'extension paire du noyau
de Schwinger explicite, sous les hypothèses `κ > 0`, `ε > 0`, `m ≠ 0` et
`κ² − 4 ε m² > 0` (régime de deux pôles réels positifs). Le même module construit un test
lisse à support strictement positif dont la forme de réflexion est négative. Cela exclut la
positivité de réflexion de **cet ansatz scalaire rationnel à deux pôles** dans le régime visé.
Ce n'est pas un no-go pour l'EDP 079 en général, pour une théorie de jauge, ni pour une
covariance différente ou un mécanisme alternatif satisfaisant d'autres hypothèses.

Le résultat [`schwinger_biharmonic_no_finite_positive_pole_representation`](./EDP079Unifie.lean#L2019)
renforce ce diagnostic pour le test matriciel fini : une somme finie de pôles de masse
strictement positive et de poids non négatifs donne une forme de réflexion égale à une
somme de carrés, et ne peut donc reproduire les trois valeurs du noyau à deux pôles qui
forment sa matrice négative. Cette conclusion est limitée aux représentations discrètes
finies et à ces entrées. Le résultat distinct
[`schwinger_biharmonic_no_continuous_positive_pole_representation`](./EDP079Unifie.lean#L2047)
exclut aussi une mesure positive sur les masses strictement positives, sous les
hypothèses d'intégrabilité et d'égalité exacte aux trois entrées `2`, `3`, `4`.

<a id="verrou-e-p10"></a>
## P10 / Verrou E — géométrie effective et fenêtre THz

### Statuts et périmètre

**Déjà certifié, sous les hypothèses de chaque énoncé :** les résultats P4–P9
décrits ci-dessus, notamment la complétude P4, l'identification des espaces
énergétiques, les réalisations faibles P4–P5, la comparaison faible–forte P6,
les résultats modaux P7 et les raccords SES effectivement établis. La
fermeture autonome du transport spectral infini et la dualité dynamique
complète ne sont pas encore démontrées. Le no-go scalaire ci-dessus est un
résultat distinct sur un noyau euclidien particulier.

**Hypothèses physiques à éprouver, non théorèmes :** un fond spectral excité
pourrait modifier la propagation d'une perturbation et admettre une
description par géométrie analogue ; une bande THz pourrait jouer un rôle
particulier dans un système calibré. Rien ne démontre ici que ce système
représente le vide, que la gravitation en émerge, ou que la bande THz soit
universelle. Les comptes rendus [GateE_Empirical_Benchmarks.md](./GateE_Empirical_Benchmarks.md)
et [GateE_Python_Pipeline.md](./GateE_Python_Pipeline.md) sont des pistes à
auditer et reproduire, non des certificats Lean de ces interprétations.

### Jalons et dépendances

| Priorité | Jalon | Dépendances amont | Critères de validation analytique et Lean |
|---|---|---|---|
| **E1** | Fixer le modèle dimensionné, le fond et les observables. | Paramètres et conventions de l'EDP, domaine et conditions aux limites ; choix explicite du milieu. | Dimensions et signes cohérents de `ρ, ε, ν, γ, κ, c`, du champ et de `Vprime` ; données et incertitudes publiées ; hypothèses du fond énoncées dans Lean. |
| **E2 — partiel** | Linéariser autour d'un fond régulier. | E1 ; résidu faible et énergie d'induration existants. | Dérivée ponctuelle générale et variation intégrée de l'induration dans [EDP079EffectiveLinearizationP10.lean](./EDP079EffectiveLinearizationP10.lean) ; résidu complet intégré, annulation et reste quadratique directionnel sur fond polynomial forcé avec potentiel affine dans [EDP079ForcedLinearizationP10.lean](./EDP079ForcedLinearizationP10.lean). Restent les potentiels non affines, le contrôle uniforme en norme d'énergie et les traces faibles. |
| **E3 — local conditionnel** | Extraire une géométrie analogue, si possible. | E2 ; région où la rigidité effective et `ρ` sont strictement positives ; fond et perturbation suffisamment réguliers. | [EDP079AcousticMetricP10.lean](./EDP079AcousticMetricP10.lean) donne métrique, corrections, bilan local et estimation temporelle conditionnelle de l'énergie acoustique ; un théorème interdit sa positivité globale pour les fonds à déplacements égaux aux bords lorsque `c ≥ 0`. Restent le contrôle des termes correctifs et des flux pour des solutions admissibles, le passage aux solutions faibles, et l'examen d'autres modèles pour une géométrie globale. |
| **E4 — partiel** | Calibrer IR, UV et bande THz. | E1–E2 ; spectre encastré P9 ; paramètres mesurés. | Fréquences de référence et `Q` de mode isolé, exemple numérique hypothétique ; convertir et valider le système complet avec des données et incertitudes. Aucun maximum de transfert THz n'est postulé. |
| **E5 — fini conditionnel** | Ajouter un pompage spectral et son bilan. | P5/P7, E1 et définition d'une source admissible ; E4 pour une source THz. | Identités finies forcées avec matrice visqueuse et résidu explicite ; établir les estimations et le passage faible, la source THz admissible et la comparaison des fonds. |
| **E6** | Examiner l'option EFT et le secteur de jauge. | Diagnostic de positivité, E1 ; pour la jauge, modèle et contraintes indépendants. | Pour l'EFT, estimer l'erreur sous coupure et vérifier la positivité du modèle effectif retenu ; pour la jauge, construire l'espace physique, les contraintes et la forme de positivité. Aucun contournement n'est présumé. |
| **E7 — acoustique conditionnel** | Prédire et confronter les réponses de sonde. | E3–E5 et protocole expérimental. | Temps de transit local, bornes et critère de rejet hypothétiques certifiés ; justifier l'approximation pour le système dispersif, définir incertitudes physiques et seuil avant mesure. |
| **E8** | Étudier une observable de type Casimir. | E1–E3, E6 et théorie quantique supplémentaire. | Définir état, quantification, conditions aux limites et soustraction/renormalisation ; démontrer l'existence de l'écart de pression ou d'énergie et fournir un protocole comparatif. Le résultat classique ne suffit pas. |

### E2–E3 — linéarisation et candidat géométrique

Écrire `u = u₀ + δu`, où `u₀` est un fond stationnaire ou
quasi-stationnaire, éventuellement maintenu par une source. Une dissipation
positive n'assure pas l'existence d'un fond excité stationnaire sans
pompage. Avec `p₀ = ∂ₓu₀`, `w₀ = ∂ₓₓu₀`, la variation de la
densité du résidu d'induration est démontrée dans
[EDP079EffectiveLinearizationP10.lean](./EDP079EffectiveLinearizationP10.lean).
Sous les hypothèses d'intégrabilité explicites du théorème, sa variation
intégrée est, pour une perturbation `h` et un test `φ`,

```text
∫ c [(w₀² hₓ + 2 p₀ w₀ hₓₓ) φₓ
   + (2 p₀ w₀ hₓ + p₀² hₓₓ) φₓₓ] dx.
```

Le terme de flexion ajoute `∫ ε hₓₓ φₓₓ dx`. Les coefficients dépendent du
fond et peuvent varier dans l'espace et le temps ; leur lien avec une
**densité spectrale locale** exige une définition et une limite de
coarse-graining, non fournies par les seules énergies modales globales.
La dérivation intégrée devra aussi traiter le potentiel, les termes
dissipatifs, le transport, les traces et le résidu du fond non exact.

**Résultats E2 précis.** `edp079_induration_tangent_exact` établit une
décomposition ponctuelle exacte avec reste quadratique ; sa forme intégrée
est utilisée par `edp079_induration_integral_tangent_hasDerivAt`, sous quatre
hypothèses explicites d'intégrabilité. La densité tangente est symétrique.
`edp079_weak_residual_tangent_hasDerivAt` dérive ponctuellement le résidu
faible complet, avec `Vprime` dérivable à la valeur du fond. Ces énoncés ne
supposent pas que les champs soient les dérivées d'un même `u₀`, ne traitent
pas les traces et ne prouvent pas encore la dérivabilité de l'intégrale du
résidu complet.

Pour la forme tangentielle locale flexion–induration, Lean démontre aussi
la complétion du carré

```text
ε hₓₓ² + tangente_induration(h,h)
  = c (w₀ hₓ + 2 p₀ hₓₓ)² + (ε − 3 c p₀²) hₓₓ².
```

Si `c ≥ 0`, le seuil `ε ≥ 3 c p₀²` assure la non-négativité ponctuelle ;
quand `w₀ ≠ 0`, il est aussi nécessaire pour qu'elle vaille pour tous les
couples de jets. La violation donne une direction locale négative :
ce n'est **pas** à elle seule une preuve d'instabilité pour des champs
encastrés ni une obstruction définitive à une géométrie effective.
Le module P10 compile avec
`lake -f lakefile.lean --wfail build MCDS.EDP079EffectiveLinearizationP10` ;
ses audits `#print axioms` ne rapportent que `propext`, `Classical.choice`
et `Quot.sound`. Les imports dans `MCDS.lean` et `EDP079Unifie.lean` sont
vérifiés avec `lake env lean -DwarningAsError=true`.

### E3 — métrique locale et corrections certifiées

Pour un fond spatial régulier, poser `p = ∂ₓu₀`, `w = ∂ₓp`,
`r = ∂ₓw` et `s = ∂ₓr`. Les coefficients de la forme faible sont
`A = c w²`, `B = 2 c p w` et `D = ε + c p²`. Les théorèmes
`edp079_acoustic_weak_flux` et `edp079_acoustic_strong_background`
démontrent, sous les hypothèses explicites de dérivation des champs, que
la partie spatiale linéarisée vaut

```text
D hₓₓₓₓ + 4 c p w hₓₓₓ − C hₓₓ + E hₓ
C = A − ∂ₓB − ∂ₓₓD = −c (3 w² + 4 p r)
E = 2 c (2 w r + p s).
```

Il est donc incorrect d'identifier généralement `C` à `A` en gelant les
coefficients mixtes : leurs dérivées contribuent elles aussi à l'ordre deux.
En particulier, pour `c > 0`, `p = 0` et `w ≠ 0`, Lean démontre que `C < 0`.
La positivité de `c` ne suffit donc pas à garantir un cône acoustique.
La région `C > 0` n'est toutefois pas vide : pour le fond encastré régulier
`u₀(x) = x²(1−x)²/2` sur `[0,1]`, avec `c = 1`, Lean vérifie `C(1/4) = 69/64`.
Par continuité, `edp079_acoustic_clamped_positive_region` fournit même
un intervalle ouvert intérieur où `C > 0`. En revanche,
`edp079_acoustic_clamped_metric_degeneracy` établit aussi que `C` s'annule
entre `0` et `1/4` : ce même exemple ne fournit donc pas une métrique
acoustique non dégénérée sur tout l'intervalle. Il ne prouve pas non plus que
le fond soit une solution stationnaire de l'EDP.

**Obstruction générale à la positivité globale.** Pour tout intervalle
`a < b`, si `u₀` est continu sur `[a,b]`, dérivable sur `(a,b)` et
`u₀(a) = u₀(b)`, le théorème de Rolle fournit un point intérieur où
`p = u₀,x = 0`. Ainsi, pour `c ≥ 0`, le coefficient exact satisfait
`C = −3 c w² ≤ 0` en ce point. C'est le contenu de
`edp079_acoustic_equal_endpoints_nonpositive` ; les conditions encastrées
impliquent l'égalité des déplacements, mais ne sont pas nécessaires à cette
conclusion. `edp079_acoustic_no_global_positive_speed` en déduit qu'il
n'existe pas de vitesse strictement positive sur tout `(a,b)` vérifiant
`ρ v² = C` si `ρ > 0`. Si, de plus, `C` est continu sur `(a,b)` et
positif quelque part, `edp079_acoustic_equal_endpoints_degeneracy` établit
qu'il s'annule aussi en un point intérieur.

Cette obstruction concerne la métrique locale extraite du coefficient
d'ordre deux décrit ici ; elle ne démontre ni l'instabilité du problème
biharmonique complet, ni l'impossibilité d'une autre géométrie effective.
Elle impose de travailler par régions, ou de modifier explicitement les
hypothèses ou le modèle pour rechercher une description globale.

Sur une région où `ρ > 0` et `C > 0`, le module
[EDP079AcousticMetricP10.lean](./EDP079AcousticMetricP10.lean) construit
`v = √(C/ρ) > 0` et les matrices réciproques

```text
g_eff = diag(-1, v⁻²),   g_eff⁻¹ = diag(-1, v²).
```

Il établit leur signature lorentzienne, leur densité volumique `1/v`, le
symbole d'ordre deux `−ρ ω² + C ξ²` et le cône correspondant. La vitesse
est différentiable là où `C` est positif et différentiable.
`edp079_acoustic_wave_box_divergence` identifie l'expression divergente
de `□g` et `edp079_acoustic_residual_metric_split` donne exactement

```text
R_lin = −ρ □g h + D hₓₓₓₓ + 4 c p w hₓₓₓ
      + (κ + E + ρ v vₓ) hₓ + (γ + ρ vₜ/v) hₜ
      − ν hₓₓₜ − Vsecond h.
```

Les signes et termes correspondent au résidu faible existant ; `Vsecond`
est la dérivée de `Vprime` au fond. Le théorème de séparation est une
identité locale sur les jets et suppose `ρ v² = C`. Le raccord entre les
deux flux spatiaux faibles et leur opérateur fort est aussi démontré par
intégrations par parties pour des tests encastrés réguliers
(`edp079_acoustic_weak_strong_flux`). Le théorème
`edp079_acoustic_residual_metric_error_bound` borne explicitement la valeur
absolue de la différence par la somme des produits des valeurs absolues
des coefficients et jets correctifs. Pour `|ξ| ≤ K`, les bornes démontrées
sur les symboles sont `|D ξ⁴| ≤ |D| K² ξ²` et
`|J ξ³| ≤ |J| K ξ²`, avec `J = 4 c p w`. Si
`|D| K² ≤ η C`, le terme d'ordre quatre est au plus `η C ξ²`.
Il s'agit d'une comparaison au **terme spatial** du symbole acoustique,
pas d'une borne relative au symbole complet qui s'annule sur le cône.
La petitesse des gradients, de l'amortissement, du potentiel et du terme
visqueux requiert des hypothèses supplémentaires.

**Bilan local d'énergie acoustique.** Pour une perturbation régulière `h`,
poser `e = (ρ hₜ² + C hₓ²)/2` et `j = −C hₜ hₓ`. Les théorèmes
`edp079_acoustic_local_energy_identity` et
`edp079_acoustic_local_energy_full` établissent, lorsque les dérivées mixtes
requises coïncident et que le résidu linéarisé vaut une source `f`,

```text
∂ₜe + ∂ₓj = hₜ S + (Cₜ/2) hₓ² − Cₓ hₜ hₓ
S = f + ν hₓₓₜ − γ hₜ − (κ + E) hₓ
    + Vsecond h − D hₓₓₓₓ − J hₓₓₓ,
J = 4 c p w,  E = 2 c (2 w r + p s).
```

Le flux `j` doit être conservé aux frontières d'une région locale ; rien ne
garantit qu'il y soit nul. Si `m > 0`, `ρ ≥ m`, `C ≥ m`, `A ≥ 0`,
`Cₜ ≤ A` et `|Cₓ| ≤ B`, Lean démontre aussi la borne ponctuelle

```text
∂ₜe + ∂ₓj ≤ ((1 + A + B)/m) e + S²/2.
```

Sous les hypothèses explicites de continuité et d'intégrabilité du théorème
`edp079_acoustic_integrated_production_bound`, l'intégration spatiale sur
`[a,b]` donne la forme

```text
∫ₐᵇ ∂ₜe dx + j(b) − j(a) ≤
  ((1 + A + B)/m) ∫ₐᵇ e dx + (1/2) ∫ₐᵇ S² dx.
```

Le théorème `edp079_acoustic_energy_integral_hasDerivAt` justifie la
permutation `∫ ∂ₜe = d/dt ∫ e` pour une densité et un taux continus sur
le plan et dérivables suivant l'hypothèse explicite de l'énoncé. Le
théorème `edp079_acoustic_fields_energy_gronwall` raccorde ensuite les
champs réguliers et leurs dérivées mixtes à la borne temporelle : pour
`0 ≤ t ≤ T`, si la puissance totale source plus flux entrant est bornée
par `Q` sur `[0,T)`, alors

```text
Eₐ(t) ≤ gronwallBound(Eₐ(0), K, Q, t),
Eₐ(t) = ∫ₐᵇ e(t,x) dx,   K = (1 + A + B)/m,
(1/2) ∫ₐᵇ S² dx + j(a) − j(b) ≤ Q.
```

Le résultat est conditionnel : les champs et taux requis sont supposés
continus globalement et `ρ hₜₜ − C hₓₓ = S` doit être vérifiée sur le
rectangle considéré. Les hypothèses du théorème assurent `C ≥ m > 0`
sur `[0,T) × [a,b]`, majorent `Cₜ` et bornent `|Cₓ|` sur cette région. Un
exemple formel avec source constante non nulle et flux de bord nul
vérifie que ces hypothèses ne sont pas vides ; il ne s'agit pas d'une
solution encastrée certifiée de l'EDP 079 complète. La constante correspond à une
normalisation mathématique donnée, non à une calibration dimensionnelle
physique. La borne conserve tous les termes correctifs dans `S` : elle
**ne contrôle pas** les dérivées d'ordres supérieurs par la seule énergie
acoustique. Le contrôle effectif de `S` et des flux de bord pour la
linéarisation complète, et le passage aux solutions faibles, restent à
établir.

La métrique est donc **conditionnelle et locale**, et le symbole complet
conserve ses ordres supérieurs. Sous les hypothèses du résultat précédent,
la persistance de `C > 0` sur tout l'intervalle spatial est exclue ; ses
estimations sur des régions strictement positives restent à établir. Le
raccord aux traces des solutions faibles énergétiques, la calibration et
toute interprétation gravitationnelle restent également à démontrer. Une géométrie analogue
en `1+1` ne prouve pas une dynamique d'Einstein en `3+1`.

Validation : `lake -f lakefile.lean --wfail build MCDS.EDP079AcousticMetricP10`
réussit et les `#print axioms` du module ne mentionnent que `propext`,
`Classical.choice` et `Quot.sound`. Les imports dans `MCDS.lean` et
`EDP079Unifie.lean` sont vérifiés avec `lake env lean -DwarningAsError=true`.

### E4–E5 — échelles, dissipation et pompage

1. Calibrer `L`, la normalisation des modes et toutes les unités. Dans le
   seul modèle de référence non amorti et sans autres couplages, on peut
   définir `ωₖ = √(ε λₖ / ρ)` et `fₖ = ωₖ/(2π)` ; cette formule n'est pas
   d'emblée la fréquence observée du système amorti et couplé. Distinguer
   fréquence en Hz, pulsation en rad/s, indice modal `k` et nombre d'onde.
2. **IR :** étudier les modes de faible fréquence pour lesquels les termes
   d'ordre inférieur dominent, et démontrer si une propagation classique est
   effectivement obtenue. Sur un intervalle encastré fini, le spectre est
   discret et son premier mode est strictement positif : `k → 0` ne représente
   pas automatiquement une limite continue de grande longueur d'onde.
3. **UV :** analyser le semi-groupe ou le système modal complet avec
   `ν, γ ≥ 0`, y compris les couplages visqueux ; établir les taux pertinents.
   Une dissipation d'énergie ne prouve pas, à elle seule, une suppression
   exponentielle uniforme de chaque mode ni une seule échelle de relaxation.
4. **Bande candidate :** `10¹¹–10¹³ Hz` (soit `0,1–10 THz`). Pour des
   paramètres mesurés, comparer dispersion, taux dissipatifs et transferts
   intermodaux et rechercher un maximum s'il existe. Aucun des calculs P0–P9
   ne sélectionne aujourd'hui cette bande ni n'y prouve un maximum.
5. Introduire une source `f(t,x)` dont les projections modales sont supportées
   ou quantitativement concentrées dans la bande calibrée. Démontrer d'abord
   à dimension finie le terme de travail `∫₀ᵗ ⟨f(s),uₜ(s)⟩ ds`, puis les
   estimations et le passage à la limite appropriés. Mesurer l'énergie injectée,
   les flux sortant de la bande et la variation des coefficients du fond ;
   la forme exacte du bilan dépend des conventions du modèle forcé.

### E6 — portée du no-go et pistes, sans contournement présumé

Le noyau scalaire libre rationnel à deux pôles réels distincts, dans le régime
précisé par le diagnostic, possède une direction de réflexion négative. Les
théorèmes de non-représentation portent déjà sur **trois valeurs exactes** :
il n'est pas nécessaire de supposer une égalité sur tout le spectre. Ils ne
prouvent pas un no-go pour toute EDP 079, toute covariance modifiée, ni toute
théorie tensorielle ou de jauge.

- **EFT :** proposer une coupure inférieure à l'échelle du pôle lourd, avec
  erreur et domaine de fréquence contrôlés. Identifier cette coupure à une
  fréquence THz ou à une échelle microstructurale nécessite une conversion
  dimensionnelle et une calibration indépendantes. Restreindre formellement
  les fréquences ou approximer le noyau n'efface pas la négativité exacte
  démontrée ; une théorie effective positive doit être construite et vérifiée.
- **Jauge/tenseur :** construire un modèle tensoriel ou de jauge distinct,
  ses contraintes et son quotient physique, puis étudier la positivité sur
  les observables physiques. `SpectralGaugeQuotient` seul ne démontre ni
  l'élimination d'un mode négatif ni l'unitarité.

### E7–E8 — observables et falsification

- **Sonde basse fréquence :** définir, à géométrie et paramètres fixés, la
  différence pompe activée/désactivée de la relation de dispersion, de la
  vitesse de phase ou de groupe, ou de la fonction de réponse complexe en
  présence d'atténuation. Tester une réponse linéaire en `c` seulement dans
  le régime perturbatif où elle est démontrée ; spécifier fréquence de sonde,
  bande et intensité de pompe, bruit, témoins et seuil expérimental. Par
  exemple, si un nombre d'onde effectif complexe `q(ω)` est défini et
  `Re q > 0`, poser `v_ph(ω) = ω / Re q(ω)` et
  `Δv_ph = v_ph,pompé − v_ph,témoin`. L'hypothèse falsifiable à vérifier,
  à protocole fixé et sous différentiabilité en `c`, est
  `Δv_ph(c) − Δv_ph(0) = c χ(ω, I_pompe) + o(c)` ; aucune valeur ni signe
  de `χ` n'est encore établi.
- **Casimir modulé :** pour une quantification et un état précisés, comparer
  l'énergie spectrale renormalisée ou la pression entre configurations
  pompée et témoin, à géométrie et conditions aux limites identiques.
  Si la dérivée par rapport à la séparation `L` existe dans le protocole
  retenu, définir `ΔP(L) = -∂L [E_pompée(L) − E_témoin(L)]_ren`.
  Calculer une prédiction finie avec barre d'incertitude et système de
  référence, puis confronter aux mesures. Une énergie classique de modes
  finis ne constitue pas, à elle seule, une prédiction de fluctuations du vide.

Chaque résultat futur devra indiquer hypothèses, unités, domaine de validité,
commandes de reproduction et audit `--wfail`/axiomes pour les énoncés Lean
concernés ; une mesure incompatible invalide la prédiction du modèle dans ce
domaine, sans invalider les théorèmes mathématiques indépendants.

## Fondements fonctionnels P9 — état réel et ordre des preuves

La complétude modale nécessaire à P4 est démontrée dans
[`EDP079SpectralClassificationP9.lean`](./EDP079SpectralClassificationP9.lean).
Dans
[`EDP079ConcreteBiharmonicP9.lean`](./EDP079ConcreteBiharmonicP9.lean#L638),
`EDP079BiharmonicCompletenessHypothesis` est exactement `EDP079P4SpatialDensity` pour
la famille explicite. Cette dernière demande que chaque test régulier encastré soit limite
de sommes modales en norme `‖φ″‖₂`. L'identification de la complétion avec
l'espace de triplets faibles à représentants continus encastrés est aussi démontrée
dans [`EDP079WeakSobolevP9.lean`](./EDP079WeakSobolevP9.lean). Le module
[`EDP079BiharmonicModesP9.lean`](./EDP079BiharmonicModesP9.lean) avertit aussi explicitement
ne prétend pas à lui seul prouver l'exhaustion du spectre ni la complétude ; ces
résultats sont désormais obtenus par les modules P9 en aval.

### Chaîne fonctionnelle à formaliser

**Première brique compilée** dans [`EDP079H02CurvatureP9.lean`](./EDP079H02CurvatureP9.lean) :
`edp079H02CurvatureCompletion` est la fermeture du sous-espace des courbures des tests
réguliers encastrés dans `L²(0,L)`, et `edp079H02_curvatureCompletion_complete` prouve
qu'elle est complète comme sous-espace fermé. Le théorème
`edp079H02_regular_test_curvature_controls_lower_orders` prouve explicitement
`‖φ′‖₂² ≤ L²‖φ″‖₂²` et `‖φ‖₂² ≤ L⁴‖φ″‖₂²` pour les tests encastrés; le
semi-norme de courbure contrôle donc les deux termes d'ordre inférieur de la norme
`H²` sur ce cœur régulier. `edp079H02_curvature_error_controls_uniform_C1` renforce
ce contrôle au niveau ponctuel : deux tests dont les courbures sont proches en `L²`
ont des pentes et déplacements uniformément proches sur `[0,L]`. C'est le contrôle
nécessaire pour prolonger les représentants par limite uniforme et conserver les traces;
`edp079H02_curvatureCompletion_has_clamped_representatives` fournit maintenant, pour
chaque élément de la complétion, des représentants continus `u` et `v` avec les quatre
traces encastrées. Le théorème `edp079H02_regular_cauchy_limits_are_C1` raccorde en plus
`v` à la dérivée de `u` sur `(0,L)` par convergence uniforme des dérivées; ainsi `u` est
`C¹` à l'intérieur et sa dérivée se prolonge continûment jusqu'aux bords. Enfin,
`edp079H02_curvatureCompletion_has_clamped_representatives` prouve l'identité intégrale
`v(x) = ∫₀ˣ z(y) dy` pour tout `x ∈ [0,L]`, où `z` est la coordonnée de courbure de
l'élément complété. La preuve passe par la continuité du produit scalaire `L²` contre
l'indicatrice de `[0,x]` et le théorème fondamental du calcul pour les tests. La
courbure limite est donc raccordée à la pente sous forme de primitive et par une
identité de dérivée faible contre les tests réguliers encastrés.
Le nouveau théorème `edp079H02_curvatureCompletion_representatives_have_moduli` fournit
les estimations quantitatives nécessaires à la voie directe de compacité :
`|v(y)-v(x)| ≤ ‖z‖₂√(y-x)`, `|v(x)| ≤ ‖z‖₂√L` et
`|u(y)-u(x)| ≤ ‖z‖₂√L (y-x)` pour `x ≤ y`. Ainsi, sur toute boule de courbure `L²`
bornée, les représentants `u` et `v` sont uniformément bornés et équicontinus. Le
théorème `edp079H02_curvatureBounded_sequence_has_uniform_subsequence` applique
maintenant Arzelà–Ascoli à toute suite de courbures bornée : il produit une sous-suite
de représentants `u` convergeant uniformément sur `[0,L]`, ainsi que sa limite dans
l'adhérence de la famille dans l'espace des fonctions continues bornées. Le théorème
compose maintenant cette extraction avec `BoundedContinuousFunction.toLp` à valeurs
dans `Lp ℝ 2 (edp079P4SpaceMeasure L)`: il prolonge chaque représentant par la
projection `Set.projIcc`, puis utilise que la mesure spatiale est restreinte à `[0,L]`.
Le raccord de mesure est ainsi établi pour les représentants extraits, sans supposer
une identification globale des classes `Lp` sur le sous-type et sur `ℝ`. L'application
linéaire bornée de la complétion vers le `L²` spatial est maintenant construite; la
preuve `edp079H02_curvatureCompletionToValueLp_compact` combine l'extraction
d'Arzelà–Ascoli avec l'égalité des classes `Lp` pour certifier qu'elle est un
`IsCompactOperator`. L'injectivité de cet opérateur est maintenant prouvée par
`edp079H02_curvatureCompletionToValueLp_eq_zero` : un déplacement nul donne un
représentant continu nul sur `[0,L]`, puis la dérivée de la primitive force la courbure
nulle presque partout. Le théorème `edp079H02_curvatureCompletionToValueLp_injective`
en déduit l'injectivité générale. Le théorème
`edp079H02_regular_displacement_mem_curvatureCompletion_range` montre également que
tout déplacement d'un test régulier encastré appartient à l'image. L'inclusion
depuis l'espace concret de triplets faibles est identifiée plus loin.
Le théorème `edp079H02_curvatureCompletionToValueLp_denseRange` établit maintenant
que cette image est dense dans le `L²` spatial : il approxime d'abord par des fonctions
lisses à support compact, puis applique des coupures quadratiques aux bords et la
convergence dominée. Le composé `edp079H02SpatialGreenOperator = J J*` est également
construit et certifié compact, auto-adjoint et positif. Il est injectif, à image dense,
strictement positif sur les vecteurs non nuls, et ses valeurs propres réelles sont
strictement positives. Le théorème spectral compact de Mathlib donne une somme dense de
ses espaces propres. La classification en modes explicites est établie dans le module
de classification. L'inverse abstrait sur l'image de `J J*` est construit dans le
module Sobolev et son domaine est caractérisé par les représentants classiques
encastrés décrits plus loin. Il est également identifié au domaine
distributionnel indépendant `H⁴ ∩ H²₀`.
La pente dispose désormais elle aussi d'un prolongement linéaire continu depuis la
complétion, avec `‖v‖₂ ≤ L‖z‖₂`. Le théorème
`edp079H02_curvatureCompletion_graph_norm_equiv` établit sur toute la complétion
l'équivalence quantitative entre la norme de courbure et la norme du triplet
déplacement/pente/courbure. `edp079H02_curvatureCompletion_value_weak_derivative`
établit en outre l'identité de Green entre déplacement et pente contre tout test régulier
encastré. `edp079H02_curvatureCompletion_slope_weak_derivative` établit également
l'identité faible entre pente et courbure sur cette même classe de tests, en utilisant
l'absolue continuité des primitives et le théorème de différentiation de Lebesgue.
Le raccord est surjectif vers l'espace de triplets avec représentants continus,
traces nulles et ces deux identités faibles.
`edp079H02_curvatureLp_eq_implies_eq_on_interval` montre en outre que deux tests
ayant exactement la même coordonnée de courbure représentent le même déplacement et la
même pente sur l'intervalle physique : l'identification est donc sans ambiguïté au niveau
des champs restreints, malgré la définition globale des fonctions tests. Le théorème
`edp079H02_regular_curvature_mem_modalClosure` convertit la densité P4 en convergence
forte `L²` des courbures; `edp079H02_modalClosure_eq_curvatureCompletion` identifie alors
la fermeture des sommes modales à cette complétion **sous la prémisse P4**. La prémisse
est déchargée par la classification spectrale ultérieure.

1. **Raccord avec le représentant continu et compacité de l'opérateur :**
   `edp079H02_curvatureCompletionToValueLp_has_representative` prouve l'égalité dans
   `Lp` avec le représentant continu construit par primitives, et le lemme
   `..._eq_of_primitives` assure l'indépendance du choix des représentants.
   `edp079H02_curvatureCompletionToValueLp_compact` certifie ensuite la compacité de
   l'opérateur par Arzelà–Ascoli. `..._eq_zero` et `..._injective` établissent son
   injectivité, et `edp079H02_regular_displacement_mem_curvatureCompletion_range`
   place tous les déplacements réguliers encastrés dans son image.
   `edp079H02_curvatureCompletionToValueLp_denseRange` établit désormais aussi la
   densité de l'image dans `L²(0,L)` par approximation lisse et coupures quadratiques.
   Le candidat `edp079H02SpatialGreenOperator = J J*` est compact, auto-adjoint,
   strictement positif, injectif et à image dense. Son théorème
   `edp079H02_spatialGreenOperator_spectralCompleteness` applique le théorème spectral
   compact pour obtenir la densité de la somme de ses espaces propres. La classification
   ultérieure identifie ces espaces propres aux modes encastrés explicites. Le transfert
   variationnel est prouvé pour chaque mode explicite :
   `edp079H02_spatialGreenOperator_clampedMode_eigenvector` montre que le mode `k` est
   vecteur propre de `J J*` avec valeur propre `1 / clampedEigenvalue L k`;
   `..._adjoint_clampedMode` identifie aussi son image par `J*` à la courbure du mode,
   avec le même facteur réciproque, et
   `..._clampedMode_hasEigenvalue` certifie qu'il est non nul. La preuve prolonge l'identité
   faible du mode des tests réguliers à toute la complétion par continuité et densité du cœur.
   Les lemmes `edp079H02_clampedModeCurvature_maps_to_value` et
   `edp079H02_clampedModeCurvature_inner` établissent maintenant que l'inclusion envoie
   chaque courbure modale sur son déplacement et que les courbures modales sont
   orthogonales, avec norme énergétique carrée `clampedEigenvalue L k`.
   Le nouveau lemme conditionnel
   `edp079H02_clampedCurvatureCompletionSpan_dense_of_valueSpan_dense` établit le transfert
   suivant : si les déplacements clamped explicites sont denses dans `L²`, alors leurs
   courbures sont denses dans la complétion énergétique. Il exploite l'identité d'adjoint
   modale et l'injectivité de `J`; il ne prouve pas cette densité des déplacements et ne
   ne démontre pas à lui seul P4.
   Pour un vecteur propre abstrait quelconque, `..._eigenvector_weak_integral` donne aussi
   `μ ∫ (J* f) φ″ = ∫ (J J* f) φ` contre tout test régulier encastré : c'est l'équation
   biharmonique faible à partir de laquelle établir la régularité et l'ODE caractéristique.
   `..._eigenvector_has_weak_representative` regroupe cette identité avec les représentants
   continus `u,v`, leurs quatre traces encastrées, `u′ = v` à l'intérieur et
   `v(x) = ∫₀ˣ J* f`.
   [`EDP079SpectralClassificationP9.lean`](./EDP079SpectralClassificationP9.lean)
   raccorde cette classification aux classes `L²` et identifie aussi leurs valeurs
   propres. `edp079P9_green_eigenvector_has_C1_representative` prouve directement
   qu'un vecteur propre non nul, lui-même, admet un représentant continu avec
   dérivée continue à l'intérieur et quatre traces encastrées ; sa valeur propre
   est strictement positive.
   `EDP079P9GreenEigenvectorClassicalRegularity` énonce la régularité désormais
   prouvée par `edp079P9_greenEigenvectorClassicalRegularity`. La preuve décompose
   les courbures continues à une fonction affine près, identifie le résidu faible
   comme affine, puis utilise des primitives pour obtenir quatre dérivées, y
   compris aux bornes. Les théorèmes
   `edp079P9_green_eigenvalues_of_classical_regularity` et
   `edp079P9_modal_density_of_classical_regularity` donnent respectivement
   l'exhaustion des valeurs propres et la densité des modes en déplacement et en
   énergie. `edp079P9_spatialDensity_of_curvatureSpan_dense` raccorde ensuite
   cette densité énergétique à la définition de P4 : les courbures modales
   normalisées forment une base hilbertienne, dont les sommes partielles
   fournissent des coefficients pour chaque coupure. Les théorèmes
   `edp079P9_green_eigenvector_classification`,
   `edp079P9_green_eigenvector_classical_ode`,
   `edp079P9_green_eigenvalues_exhaustive` et `edp079P9_spatialDensity`
   donnent ces conclusions sans hypothèse externe de régularité ou de densité.
2. **Contrôle de la norme de Sobolev :**
   `edp079H02_regular_test_graph_norm_equiv` donne les bornes sur le cœur régulier,
   et `edp079H02_curvatureCompletion_graph_norm_equiv` les prolonge à la complétion
   pour le triplet déplacement/pente/courbure. La première identité faible
   `u′ = v` et la seconde `v′ = z` sont établies contre les tests réguliers encastrés.
   `edp079P9_curvatureCompletion_iff_zero_moments` caractérise exactement la complétion :
   sa courbure est dans `L²` et ses moments contre `1` et `x` sont nuls.
   `edp079P9_clamped_AC_primitives_in_completion` fournit réciproquement un élément
   de cette complétion et son déplacement pour toute paire de primitives absolument
   continues à dérivées p.p. et traces encastrées. Réciproquement,
   `edp079P9_completion_has_clamped_AC_primitives` construit de tels représentants
   pour chaque élément de la complétion. Dans `EDP079WeakSobolevP9.lean`,
   `edp079P9_sobolevH02_iff_weak_clamped` identifie exactement la complétion aux
   triplets `L²` dotés de représentants continus encastrés et satisfaisant les deux
   identités faibles contre les tests réguliers encastrés. L'équivalence des normes
   est quantitative. `edp079P9_sobolevH02_has_smooth_weak_derivatives` démontre
   aussi les deux identités distributionnelles contre tous les tests `C_c^∞(0,L)`.
   `edp079P9_sobolevH02_Lp_smooth_weak_derivatives` les exprime directement
   avec les trois classes `L²`, indépendamment du choix de leurs représentants.
   [`EDP079DistributionalPrimitiveP9.lean`](./EDP079DistributionalPrimitiveP9.lean)
   construit les représentants absolument continus à partir des dérivées
   distributionnelles `L²` seules et prouve l'unicité de leurs traces.
   [`EDP079DistributionalSobolevP9.lean`](./EDP079DistributionalSobolevP9.lean)
   définit indépendamment les triplets par les tests `C_c^∞` et les traces nulles ;
   `edp079P9_sobolevH02_iff_distributional_clamped` démontre l'équivalence
   réciproque avec la complétion, sans supposer de représentants continus.
3. `edp079P9_sobolevValueInclusion_compact` établit la compacité de l'inclusion
   concrète. `edp079P9_sobolevGreenSolution_weak` et
   `edp079P9_sobolevGreenSolution_unique` établissent existence et unicité pour la
   forme `a(u,v) = ∫₀ᴸ u″ v″`. Le déplacement est `J J* f`, opérateur compact
   auto-adjoint déjà construit. L'inverse est défini sur son image dense par
   `edp079P9BiharmonicOperator`. `edp079P9_biharmonicDomain_iff_variational`
   caractérise ce domaine dense par l'existence d'une charge `L²` représentant la
   forme de courbure. `edp079P9_biharmonicDomain_iff_classical_chain` caractérise
   ce domaine exactement par les représentants encastrés possédant trois dérivées
   classiques, la troisième étant absolument continue et sa dérivée dans `L²`.
   `edp079P9_biharmonicOperator_fourth_derivative` identifie l'opérateur à cette
   quatrième dérivée presque partout. Son domaine est dense, son graphe est fermé,
   et `edp079P9_biharmonicOperator_adjoint_graph` démontre l'égalité du graphe et
   du graphe adjoint, donc l'auto-adjonction au sens non borné.
   `EDP079DistributionalBiharmonicDomain` définit indépendamment `H⁴ ∩ H²₀`
   par quatre classes de dérivées `L²`, les tests `C_c^∞` et les traces encastrées.
   `edp079P9_biharmonicDomain_iff_distributional` démontre l'égalité des domaines ;
   `edp079P9_biharmonicOperator_eq_distributional` identifie l'opérateur à la
   quatrième dérivée distributionnelle.
4. Appliquer le théorème spectral compact auto-adjoint de Mathlib
   (`ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot`,
   dans `Mathlib/Analysis/InnerProductSpace/Spectrum.lean`) : l'orthogonalité complète
   des espaces propres du candidat `J J*` est maintenant établie et ses vecteurs
   propres sont identifiés aux modes `cosh/cos/sinh/sin`. Le lemme
   `edp079H02_clampedValueSpan_dense_of_eigenvector_classification` fournit le transfert
   conditionnel de cette identification vers la densité en déplacement. La complétude en norme de flexion suit
   ensuite de l'identité de rigidité avec les poids `λₖ`.
5. `edp079P9_spatialDensity` fournit `EDP079P4SpatialDensity` pour la famille
   concrète sans prémisse de densité. Les raccords P5–P7 donnent la solution faible
   intégrée et les
   coordonnées modales limites; une convergence forte de tous les champs et une théorie
   d'existence/unicité pour des données générales ne suivent pas de ces seuls résultats.

### Représentations spectrales et physiques : statut

| Classe | Statut exact |
|---|---|
| Pôles discrets positifs à poids non négatifs | Une somme finie ne peut reproduire les trois entrées du témoin négatif : le test est une somme de carrés. C'est le résultat Lean `schwinger_biharmonic_no_finite_positive_pole_representation`, pas encore un théorème d'approximation uniforme sur toutes les mesures. |
| Mesure spectrale continue positive (Källén–Lehmann standard) | Le résultat Lean `schwinger_biharmonic_no_continuous_positive_pole_representation` exclut `S(τ)=∫e^{-Mτ}/M\,dμ(M)` pour une mesure sur `M>0` si les trois intégrales aux temps `2,3,4` sont intégrables et reproduisent les entrées du noyau : la forme est l'intégrale d'un carré positif. Le facteur positif conventionnel `1/2` de la variable `s=M²` s'absorbe dans `μ`. Une mesure avec soustractions ou termes de contact n'est pas cette hypothèse. |
| Mesure / résidus signés | Compatibles avec la décomposition algébrique deux pôles (résidu léger positif, résidu lourd négatif). Ils ne donnent pas la positivité OS standard; leur interprétation physique exige une structure supplémentaire, par exemple un espace à métrique indéfinie et une prescription de reconstruction. |
| Prescription Lee–Wick | Seuls la décomposition des pôles et un lemme de séparation de seuil sont modélisés. Le choix de contour, les amplitudes de diffusion, l'unitarité de la matrice `S` et la causalité ne sont pas dérivés; ce secteur reste ouvert. |
| Secteur BRST physique | Le calcul présent prouve seulement la nilpotence d'un triplet abélien jouet. Il ne construit ni charge BRST d'une théorie de jauge, ni cohomologie physique, ni produit scalaire positif ni théorème de découplage des états exacts. |
| Constructions non locales / form factors | Elles ne sont pas couvertes par le no-go à deux pôles. Il faut spécifier la covariance complète et tester indépendamment positivité OS, singularités, causalité et unitarité; elles restent entièrement ouvertes ici. |

**Prochains jalons :** établir une éventuelle loi de transport du générateur
infini avec la régularité nécessaire. La densité spectrale P4 et les
identifications distributionnelles de `H²₀` et `H⁴ ∩ H²₀` sont déjà démontrées. Les réalisations
énergétiques ci-dessus construisent les trajectoires préparées sous leurs hypothèses
explicites ; elles ne donnent pas une existence générale sans condition de petitesse
pour la flexion non linéaire.

## Raccord ponctuel de la Famille B — force duale et accélération

**[RÉSULTAT CERTIFIÉ]** `EDP079CubicBeamFamilyBP10.lean`, importé par
`EDP079Unifie.lean`, formalise le potentiel de Von Kármán
`V_B(u)=c/4 ‖u_x‖₂⁴`, sa force faible continue et sa borne
`‖F_B(u)‖ ≤ |c| L⁴ ‖u‖_{H₀²}³`. Le module définit le résidu modal B
`ρ a_i'' + F_B^{total}(u_N,v_N)(e_i)=0` et le système fini associé.
Sous ce résidu, la reconstruction des coordonnées et la contraction du
projecteur donnent, pour tout test `φ` du complété de courbure,
`ρ⟨∂tt u_N,Jφ⟩ = −F_B^{total}(u_N,v_N)(P_N φ)`.
La majoration obtenue est uniforme en `N` :

`|ρ⟨∂tt u_N,Jφ⟩| ≤ (|ε|‖u_N‖ + |ν|‖S‖‖S v_N‖ + |γ|‖J‖‖J v_N‖ + |κ|‖S‖‖J‖‖u_N‖ + |c|L⁴‖u_N‖³)‖φ‖`.

Ici `J` est l'inclusion en valeur `L²` et `S` l'application pente `L²`.
Les bornes d'énergie B disponibles contrôlent `‖u_N‖` et `‖v_N‖`,
mais non ponctuellement `‖S v_N‖`; le membre droit conserve donc ce terme.
Le relais temporel uniforme existant repose sur une hypothèse virielle
spécifique à l'induration A et n'a pas été transféré à B. Aucune borne
uniforme en `N` de l'intégrale temporelle de l'accélération B n'est
revendiquée. Les neuf théorèmes B concernés dépendent uniquement de
`propext`, `Classical.choice` et `Quot.sound`.

Validation de cette marche : `lake --wfail build` réussi (18 444 tâches),
`python -m pytest -q MCDS` : 79 tests et 4 sous-tests réussis. L'unique
avertissement pytest provient du plugin externe `anyio`. La recherche de
jetons `sorry`/`admit` actifs dans les sources Lean n'a trouvé aucune
admission; aucune modification de l'historique Git n'a été effectuée.

## Viriel de la Famille B et intégration temporelle conditionnelle

**[RÉSULTAT CERTIFIÉ]** Le même module établit l'identité de viriel en
testant la force cubique par le déplacement :
`F_B(u)(u)=4 V_B(u)≥0` lorsque `c≥0`, sans condition de petitesse.
`edp079_cubic_beam_acceleration_curvature_dual_uniform_L2_of_bounds`
intègre ensuite la borne duale ponctuelle sous les hypothèses explicites
`‖u_N(t)‖≤U`, `‖Jv_N(t)‖≤V`, continuité de l'accélération modale,
équations modales et `∫₀ᵀ‖S v_N(t)‖²dt≤D`, uniformément en `N`.
Avec
`C₀=|ε|U+|γ|‖J‖V+|κ|‖S‖‖J‖U+|c|L⁴U³` et
`C₁=|ν|‖S‖`, le majorant certifié est
`∫₀ᵀ‖ρ·acc_N(t)‖²_{H⁻²}dt≤2T C₀²+2C₁²D`.

**Limite de portée.** Le résultat générique de continuité et
d'intégrabilité du dual pour chaque `N` était déjà disponible ; le
nouveau théorème n'en déduit pas la borne uniforme sans `D`. Les lemmes
d'énergie B contrôlent les champs à partir d'une borne d'énergie, mais
aucun bilan d'énergie B fournissant cette borne et la dissipation intégrée
n'est encore raccordé ici. En particulier, `F_B(u)(u)≥0` ne donne pas
un signe pour la force testée contre le test demi-spectral utilisé par le
relais A. La borne temporelle B inconditionnelle reste donc ouverte. Les
nouveaux résultats ont été audités par `#print axioms` : uniquement
`propext`, `Classical.choice` et `Quot.sound`.

Validation de cette passe : `lake --wfail build` réussi (18 444 tâches,
aucun avertissement) ; `python -m pytest -q MCDS` : 79 tests et
4 sous-tests réussis, avec un avertissement externe du plugin `anyio`.
L'audit lexical des 133 fichiers Lean de `MCDS` et `src` ne trouve aucun
`sorry`, `admit` ou `axiom` actif. Les nouveaux théorèmes affichent
uniquement les axiomes standards autorisés. Les fichiers touchés sont
UTF-8 sans BOM ; aucun commit ni push n'a été effectué.

## Bilan différentiel B et synthèse comparative A/B

**[RÉSULTAT CERTIFIÉ]** `edp079_cubic_beam_energyB_hasDerivAt_of_weak_balance`
formalise la dérivée de l'énergie B sous l'hypothèse explicite de
l'équation faible testée contre la vitesse :
`E'_B=−ν‖Sv‖²−γ‖Jv‖²−κ⟨Su,Jv⟩+⟨f,Jv⟩`.
Le résultat est établi pour des trajectoires différentiables et un
forçage abstrait `f`; il ne prétend pas dériver cette hypothèse de
l'ODE modale existante. `edp079_cubic_beam_transport_power_bound_from_energyB`
majore le travail de transport sous une borne d'énergie `E₀` par
`|κ|‖S‖√(2E₀/ε)√(2E₀/ρ)`, indépendamment de `N`.

**Garde-fou et verrou exact.** Le résidu
`edp079CubicBeamGalerkinModeResidualB` encode le transport et les
amortissements `ν,γ`, mais le système déclaré est non forcé : le
constructeur `edp079CubicBeamWeakForceDualB` fixe la charge scalaire à
zéro et le résidu n'a pas de paramètre `f`. En outre, l'identité faible
de l'ODE projetée n'est pas encore spécialisée ici au test `v_N` pour
produire l'hypothèse `hbalance`. Ainsi, aucun `E₀` uniforme ni aucune
dissipation intégrée `D` n'est dérivé des données initiales; la borne
temporelle d'accélération B reste conditionnelle à ces contrôles.
Instancier l'équation forcée et fermer ce test projeté sont les étapes
requises avant de conclure à un bilan dynamique complet. Aucune
hypothèse supplémentaire n'est admise.

**[PISTE EXPLORATOIRE]** La comparaison A/B à `κ=6500` est synthétisée
dans [EDP_Universal_Law_Exploration.md](./EDP_Universal_Law_Exploration.md) :
les fenêtres réentrantes sont observées pour `N=6,8`, les exposants
ajustés aux bords sont proches de `1/2`, et `D_eff` stationnaire est
proche de `2` à `0,99` et `0,995`. Toutefois, les quatre points
stationnaires donnent des pentes ajustées de signes opposés, avec
`R²=0,3654–0,7779`, et les excès `Δ₂` ne sont pas monotones. L'écart
central `|D_eff^A−D_eff^B|` vaut `0,057758` (`N=6`) et `0,053458`
(`N=8`) à `T=16`, mais ce régime n'est pas stationnaire. La topologie
partagée et la géométrie intérieure sensible à la non-linéarité restent
une loi candidate, non un résultat démontré.

Validation de cette marche : `lake --wfail build` réussi (18 444 tâches,
aucun avertissement Lean) ; les deux nouveaux théorèmes n'utilisent que
`propext`, `Classical.choice` et `Quot.sound`. `python -m pytest -q MCDS` :
79 tests et 4 sous-tests réussis ; un avertissement externe préexistant
du plugin `anyio` subsiste. L'audit des sources Lean ne trouve aucune
admission active. Les quatre fichiers modifiés sont UTF-8 sans BOM ;
aucun commit ni push n'a été effectué.

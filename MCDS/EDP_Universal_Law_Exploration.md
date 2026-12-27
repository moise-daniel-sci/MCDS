# Registre exploratoire : lois spectrales et familles d'EDP

> La section galactique ajoutée en fin de document est **[PISTE
> EXPLORATOIRE — MODÉLISATION COSMOLOGIQUE]**. Elle utilise une fermeture
> phénoménologique et n'est pas un théorème Lean. Les résultats formels
> antérieurs restent séparés dans leurs sections **[RÉSULTAT CERTIFIÉ]**.

## [RÉSULTAT CERTIFIÉ] Résultats Lean existants

- Dans [EDP079SpectralDimensionP10.lean](./EDP079SpectralDimensionP10.lean),
  `D_eff=(∑Eᵢ)²/∑Eᵢ²` est invariant par échelle positive lorsque
  `∑Eᵢ>0`, et vérifie `1≤D_eff≤N` pour `Eᵢ≥0`. Un mode actif
  donne 1 ; deux modes distincts d'énergies égales strictement
  positives donnent 2. Ces énoncés finis n'établissent aucune
  condensation dynamique ni valeur universelle d'entropie.
- Dans [SpectralPairwiseTransfer.lean](./SpectralPairwiseTransfer.lean),
  `zero_sum_iff_pairwise` démontre, pour un ensemble fini de modes,
  l'équivalence entre bilan total nul et existence d'un transfert
  antisymétrique. `threeCycle_properties` montre qu'un cycle non nul
  peut être ajouté sans modifier les bilans. Les transferts par paire ne
  sont donc pas identifiés de manière unique par les seuls bilans.
- Dans [SpectralBurgersTransfer.lean](./SpectralBurgersTransfer.lean),
  `burgersTensor3_gauge` conserve le champ quadratique et les bilans tout
  en modifiant les transferts ; `burgersTensor3_gauge_triad_rule`
  conserve également la règle de triades. Une règle de sélection ne
  suffit donc pas ici à éliminer l'ambiguïté.
- Dans [EDP079InfiniteSpectrumBridgeP10.lean](./EDP079InfiniteSpectrumBridgeP10.lean),
  `edp079_small_residual_far_from_eigenvalue` construit un exemple non
  normal avec résidu normalisé arbitrairement petit en zéro et unique
  valeur propre égale à 1. Un résidu petit ne borne pas à lui seul la
  distance au spectre.
- Dans [EDP079GalerkinAccelerationTimeP10.lean](./EDP079GalerkinAccelerationTimeP10.lean),
  `edp079_galerkin_acceleration_curvature_dual_uniform_L2_virial`
  borne l'accélération massique uniformément en dimension **sous** les
  hypothèses indiquées dans son énoncé, notamment les bornes a priori et
  la petitesse virielle. Ce n'est pas une existence générale sans petitesse.

## [PISTE EXPLORATOIRE] Lois candidates et questions ouvertes

1. Un bilan par modes pourrait combiner variation d'énergie, dissipation,
   travail du transport et de la non-linéarité, et forçage. Son domaine
   de validité et ses observables restent à préciser ; un bilan d'énergie
   n'identifie pas automatiquement les transferts physiques par paire.
2. L'apparition d'une dimension effective proche de deux et d'une fenêtre
   réentrante pourrait caractériser certains régimes hyperboliques. Les
   calculs ci-dessous testent cette hypothèse, sans démontrer sa validité
   ni son éventuel échec asymptotique pour l'EDP continue.
3. La non-normalité impose de distinguer valeurs propres, résidus et
   amplification transitoire. La présente campagne ne calcule pas de
   pseudospectre ni de borne d'amplification.

## [PISTE EXPLORATOIRE] Protocole reproductible

[edp_family_universality_benchmark.py](./edp_family_universality_benchmark.py)
utilise les mêmes modes biharmoniques encastrés sur `[0,1]`, normalisés
en masse, pour les trois familles. Les résultats sont des troncatures
numériques de Galerkin et non des certificats Lean.

Le fond commun est `u₀=x²(1−x)²`, et `q` est la perturbation. Chaque
famille utilise une charge extérieure choisie pour que ce fond soit un
équilibre : cette charge est constante dans le temps et, pour C, dépend
de `ν`. Les coefficients sont `ε=13`, `c=1` et, pour les poutres,
`ρ=γ=1`. Les équations discrétisées sont les formes faibles de :

- A : poutre inertielle, flexion, transport, amortissement et induration
  issue de l'énergie `c/2 ∫ uₓ²uₓₓ²`. C'est le modèle de référence
  [edp079_reentrant_limit_cycle.py](./edp079_reentrant_limit_cycle.py).
- B : même poutre, mais énergie de Von Kármán
  `c/4 (∫ uₓ²)²`, dont la force forte est `−c(∫uₓ²)uₓₓ`.
- C : `uₜ + εuₓₓₓₓ − νuₓₓ + κuₓ + cu³ = fν`. Ici `ν` est une
  diffusion d'ordre deux ajoutée au modèle parabolique ; **ce n'est pas**
  la viscosité interne inertielle `−νuₓₓₜ` des familles A et B.

Pour les trois familles on mesure les mêmes probabilités de **courbure
de perturbation** `pᵢ=Kᵢᵢqᵢ²/∑ⱼKⱼⱼqⱼ²`, puis
`D_eff=1/∑pᵢ²` et `S=−∑pᵢ log pᵢ`. Il ne s'agit pas de la mesure
incluant l'énergie cinétique utilisée dans certaines expériences
historiques du dépôt. Si l'énergie tombe sous `10⁻¹⁴` de son maximum
échantillonné, les valeurs normalisées sont déclarées indéfinies ;
une moyenne de queue n'est publiée que si toute la queue est valide.

Les abscisses sont celles de la **linéarisation autour du fond forcé**,
pas d'une trajectoire non linéaire. La grille `ν∈[0,5]` a 101 points ;
les changements de signe détectés sont affinés par Brent. Une fenêtre
non détectée peut se trouver entre deux points de grille. Les
trajectoires démarrent dans le premier mode de déplacement, de maximum
spatial `0,005`, avec vitesse nulle pour A et B ; l'intégration utilise
Radau, `rtol=10⁻⁷`, un contrôle de Nyquist linéaire et des points
supplémentaires aux temps courts pour les transitoires raides.

Les puissances modales sont séparées en flexion parabolique, dissipation
ou diffusion, travail du transport et travail non linéaire. Les deux
derniers termes ne sont pas déclarés automatiquement conservatifs ni
identifiés à un transfert unique entre paires. Le bilan intégré compare
leur somme à la variation de l'énergie quadratique : énergie de flexion
plus énergie cinétique pour A/B, énergie de flexion seule pour C.

## [PISTE EXPLORATOIRE] Résultats obtenus

À `κ=6500`, `ν=0,2`, sur la dernière fraction `[0,75,1]` du temps :

| Modes | Famille | Transitions de signe de l'abscisse | α(0,2) | Moyenne `D_eff` | Moyenne `S` |
|---:|:---:|:---|---:|---:|---:|
| 4 | A | `0,176469 ; 2,764781` | `0,065166` | `2,04548` | `0,89279` |
| 4 | B | `0,173236 ; 2,788204` | `0,075514` | `2,04388` | `0,89243` |
| 4 | C | aucune détectée | `−19312,83` | indéfinie | indéfinie |
| 6 | A | `0,180114 ; 2,758478` | `0,053960` | `2,05283` | `0,90728` |
| 6 | B | `0,176825 ; 2,781545` | `0,064065` | `2,05168` | `0,90592` |
| 6 | C | aucune détectée | `−19248,35` | indéfinie | indéfinie |

Pour A et B, les signes échantillonnés sont négatifs à `ν=0`,
positifs à `ν=0,2`, négatifs à `ν=5` : une fenêtre linéaire
réentrante est donc **observée sur ces troncatures**. Pour C, l'énergie
de perturbation tombe sous le seuil avant la queue : il serait incorrect
d'attribuer une condensation à ses valeurs de fin de calcul. L'absence
de transition détectée sur cette grille ne prouve pas une absence pour
tous les paramètres ou toutes les variantes paraboliques.

À `κ=50` non nul, quatre modes, `ν=0,2` et `T=5`, les moyennes sur
`[3,75,5]` sont `D_eff≈1,00601` pour A et `1,00542` pour B, et les
abscisses valent respectivement `−1,73024` et `−1,73022`. Aucune fenêtre
réentrante n'est détectée sur la grille. Ce cas numérique rompt la
proposition selon laquelle une dimension proche de deux apparaîtrait
pour **tous** les paramètres et toutes les trajectoires finies de cette
classe. Comme l'énergie décroît, il ne prouve pas l'existence d'un
attracteur non trivial de dimension un ni un résultat asymptotique sur
les EDP continues.

Pour `κ=6500`, quatre modes et la queue ci-dessus, les puissances
moyennes de dissipation et de transport valent environ `−1,55781` et
`+1,61655` pour A, `−1,59649` et `+1,66262` pour B. Le travail
non linéaire moyen vaut respectivement `−4,85·10⁻⁴` et `−3,17·10⁻⁶`.
Leur proximité ne prouve pas un équilibre stationnaire ni une loi
universelle : la trajectoire est courte et ces puissances dépendent de
la convention d'énergie choisie.

Le raffinement temporel de `0,001` à `0,0005` modifie les moyennes
`D_eff` de `0,00124` pour A et `0,00150` pour B à quatre modes.
Les résidus relatifs des bilans intégrés sont inférieurs à `4·10⁻⁵`
pour les quatre campagnes rapportées ; ils contrôlent la cohérence
numérique du bilan, pas l'erreur de troncature de l'EDP. Le passage de
4 à 6 modes donne un premier test de sensibilité, pas une preuve de
convergence spectrale. Une étude de durée, de données initiales et de
résolution plus large reste nécessaire.

## [PISTE EXPLORATOIRE] Données et commandes

### Comparaison A/B à transport fort : fenêtre échantillonnée

L'option `--strong-comparison` repère pour chaque famille ses deux
changements de signe, puis simule les fractions `0,02`, `0,25`, `0,50`,
`0,75`, `0,98` de sa propre fenêtre. Cinq points ne couvrent pas
mathématiquement tous les `ν`. Les deux familles démarrent avec la
même perturbation ; les moyennes portent sur le dernier quart de
`[0,T]`. Le script fournit à la fois le diagnostic de flexion ci-dessus
et celui de l'**énergie totale diagonale** `Kᵢᵢqᵢ²/2+Mᵢᵢvᵢ²/2`,
comparable aux expériences historiques. L'entropie utilise le logarithme
naturel. Une moyenne finie n'est pas nécessairement un plateau asymptotique.

À `κ=6500`, `N=4`, `T=1` et un pas de sortie `0,0005` :

| Fraction | `D_eff` total A / B | `S` total A / B | `D_eff` flexion A / B |
|---:|:---:|:---:|:---:|
| 0,02 | 2,03662 / 2,03795 | 0,82881 / 0,82966 | 2,04040 / 2,03856 |
| 0,25 | 2,02986 / 2,03145 | 0,82467 / 0,82565 | 1,99178 / 1,99231 |
| 0,50 | 2,01705 / 2,01883 | 0,81562 / 0,81666 | 1,94614 / 1,94524 |
| 0,75 | 2,00556 / 2,00526 | 0,80864 / 0,80848 | 1,91316 / 1,91003 |
| 0,98 | 2,00557 / 2,00589 | 0,80677 / 0,80699 | 1,88105 / 1,88120 |

Les familles sont proches mais non identiques dans ces calculs. La
variation avec `ν` et avec l'observable empêche d'identifier sur toute
la fenêtre un plateau constant égal à `2,03` et `0,832` ; elle ne
constitue pas une preuve de rupture asymptotique. Les fractions
correspondent à des `ν` légèrement différents pour A et B. Les
énergies de flexion finale et initiale diffèrent d'un facteur
approximativement compris entre 4 et 192 : les queues ne doivent pas
être traitées comme des régimes stationnaires sans autre contrôle.

Près de chaque bord, une continuation par équilibrage harmonique
utilise la force et la jacobienne propres à chaque famille. Elle impose
quatre amplitudes de première harmonique à une sonde proche de `0,37`,
de `0,02` à `0,12`, puis ajuste
`amplitude ∝ |ν−ν*|^p`. Avec `N=4`, trois harmoniques et les quatre
points, les exposants numériques inférieurs / supérieurs sont
`0,48802 / 0,49081` pour A et `0,49995 / 0,49990` pour B.
Les déplacements des seuils sont beaucoup plus petits pour B ; les
plages de `|ν−ν*|` ne sont donc pas identiques. Les plus grands défauts
RMS des harmoniques omises, normalisés par l'amplitude et l'échelle
modale utilisée par le solveur, sont respectivement `1,65·10⁻³` et
`5,31·10⁻⁴` pour A, `2,01·10⁻⁷` et `4,18·10⁻⁸` pour B.
Ces ajustements ne prouvent ni l'existence, ni la stabilité, ni
l'exposant limite des branches de l'EDP.

À six modes et `T=1`, les moyennes totales vont de `2,00868` à
`2,03910` pour A et de `2,00696` à `2,04030` pour B sur les cinq
points. Les exposants inférieur / supérieur deviennent
`0,48922 / 0,49262` pour A et `0,49991 / 0,49992` pour B. Ce seul
raffinement ne démontre pas la convergence en dimension.

À quatre modes, le passage de `T=1` à `T=2` déplace notamment la
moyenne totale au milieu de fenêtre de `2,01705` à `2,00444` pour A
et de `2,01883` à `2,01838` pour B. Les rapports entre énergies de
flexion finale et initiale y atteignent environ `5 049` et `7 744` :
la durée et le transitoire importent. Cette différence finie ne
démontre pas une différence de plateau asymptotique.

### Durée et échantillonnage, haut de fenêtre, `N=4,6,8`

Le balayage suivant utilise `κ=6500`, `T∈{1,2,4}`, des pas de sortie
`0,0005` et `0,00025`, les fractions `0,75` et `0,98` de chaque fenêtre
A/B calculée à la résolution concernée, `rtol=10⁻⁷` et la moyenne du
dernier quart de la trajectoire. Les valeurs ci-dessous sont celles de
`T=4`, pas `0,00025`; `D_eff` et `S` sont calculés sur l'énergie modale
totale diagonale. Le pas est le pas d'échantillonnage des diagnostics,
pas le pas interne adaptatif de l'intégrateur.

| Modes | Fraction | A: `D_eff / S` | B: `D_eff / S` |
|---:|---:|:---:|:---:|
| 4 | 0,75 | 1,96944 / 0,78732 | 2,01008 / 0,81079 |
| 4 | 0,98 | 2,00049 / 0,80397 | 2,00061 / 0,80402 |
| 6 | 0,75 | 1,97598 / 0,79655 | 2,01308 / 0,81830 |
| 6 | 0,98 | 2,00337 / 0,81185 | 2,00239 / 0,81120 |
| 8 | 0,75 | 1,97772 / 0,79975 | 2,01328 / 0,81938 |
| 8 | 0,98 | 2,00362 / 0,81312 | 2,00243 / 0,81235 |

À `0,75`, l'écart A/B persiste nettement : `D_eff` diffère d'environ
`0,036–0,041` et `S` d'environ `0,020–0,023`. À `0,98`, les familles
sont beaucoup plus proches, mais les diagnostics évoluent encore avec
`N` et ne convergent pas ici vers les valeurs fixes `2,005` et `0,807`.
La comparaison `T=1` contre `T=4` au pas fin donne, selon le cas, des
écarts de durée allant jusqu'à `0,03612` sur `D_eff` et `0,02132` sur
`S` (le maximum est à `A,N=4,f=0,75`). En revanche, changer le pas de
sortie à durée fixée ne déplace les moyennes que d'au plus `2,6·10⁻⁶`
pour `D_eff` et `1,2·10⁻⁶` pour `S`. Cela établit la stabilité par
rapport à cet échantillonnage, mais pas la convergence temporelle vers
un attracteur ni une limite en `N`. Tous les diagnostics de queue de
ce balayage sont définis (`tail_valid_fraction=1`).

Conclusion exploratoire : ces calculs ne confirment pas un invariant
asymptotique partagé égal à `2,005/0,807`. La proximité à `f=0,98`
est une observation sur des fenêtres finies ; le désaccord à `f=0,75`
et la sensibilité à la durée excluent d'en faire une loi démontrée.

Résultats complets et reproductibilité :

```powershell
python MCDS\edp_family_universality_benchmark.py --strong-comparison --modes 4 --quadrature 60 --duration 1 --sample-step 0.0005 --output MCDS\edp_family_universality_strong_n4_results.json
python MCDS\edp_family_universality_benchmark.py --strong-comparison --modes 6 --quadrature 80 --precision 50 --duration 1 --sample-step 0.0005 --output MCDS\edp_family_universality_strong_n6_results.json
python MCDS\edp_family_universality_benchmark.py --strong-comparison --modes 4 --quadrature 60 --duration 2 --sample-step 0.0005 --output MCDS\edp_family_universality_strong_n4_t2_results.json
python MCDS\edp_family_universality_benchmark.py --upper-convergence --convergence-modes 4 6 8 --convergence-durations 1 2 4 --convergence-sample-steps 0.0005 0.00025 --quadrature 80 --precision 50 --output MCDS\edp_family_universality_upper_convergence_n4_n6_n8.json
```

Les données à [4 modes, T=1](./edp_family_universality_strong_n4_results.json),
[6 modes, T=1](./edp_family_universality_strong_n6_results.json) et
[4 modes, T=2](./edp_family_universality_strong_n4_t2_results.json)
contiennent les séries, les résidus, les seuils et les points de branche.
Les 72 trajectoires du nouveau balayage, les seuils modaux et les
écarts de durée/échantillonnage sont dans
[le résultat N=4/6/8](./edp_family_universality_upper_convergence_n4_n6_n8.json).

Validation de cette passe : `lake --wfail build` réussi ; les nouveaux
énoncés n'utilisent que `propext`, `Classical.choice` et `Quot.sound`.
L'audit lexical des 131 fichiers Lean de `MCDS` et `src` n'a trouvé
aucune admission ni déclaration `axiom` active. `python -m pytest -q
MCDS` : 74 tests et 4 sous-tests réussis ; un avertissement externe
`anyio` subsiste.

Le chemin `./MCDS` figure déjà dans `python.analysis.extraPaths` de
[settings.json](../.vscode/settings.json). L'outil MCP Pylance ne
reconnaît cependant pas de racine de workspace pour le test et retourne
`extraPaths=[]` avec `reportMissingImports` ; la disparition effective
de l'alerte dans VS Code n'a donc pas été vérifiée.

Les séries `D_eff(t)`, `S(t)`, les grilles spectrales, les puissances
modales intégrées, paramètres et versions logicielles sont dans :

- [référence à 4 modes](./edp_family_universality_benchmark_results.json) ;
- [raffinement à 6 modes](./edp_family_universality_benchmark_n6_results.json) ;
- [transport faible](./edp_family_universality_benchmark_weak_transport_results.json) ;
- [échantillonnage temporel moins fin](./edp_family_universality_benchmark_coarse_results.json).

Depuis la racine `MCDS_Lean`, reproduire par exemple :

```powershell
python MCDS\edp_family_universality_benchmark.py --modes 4 --quadrature 60 --duration 1 --sample-step 0.0005 --output MCDS\edp_family_universality_benchmark_results.json
python MCDS\edp_family_universality_benchmark.py --modes 6 --quadrature 80 --precision 50 --duration 1 --sample-step 0.0005 --output MCDS\edp_family_universality_benchmark_n6_results.json
python MCDS\edp_family_universality_benchmark.py --modes 4 --quadrature 60 --kappa 50 --duration 5 --sample-step 0.001 --output MCDS\edp_family_universality_benchmark_weak_transport_results.json
python MCDS\edp_family_universality_benchmark.py --modes 4 --quadrature 60 --duration 1 --sample-step 0.001 --output MCDS\edp_family_universality_benchmark_coarse_results.json
```

Validation de cette campagne : `lake --wfail build` réussi sans
avertissement ; `python -m pytest -q MCDS` : 70 tests et 4 sous-tests
réussis, avec un avertissement externe du plugin `anyio`. Aucun jeton
d'admission actif détecté dans `MCDS` et `src`. L'outil MCP Pylance
signale encore `reportMissingImports` pour l'import local du nouveau
script dans son test, bien que l'import et les tests fonctionnent dans
Python ; les paramètres retournés par cet outil indiquent `extraPaths=[]`.

## [PISTE EXPLORATOIRE] Approche du bord supérieur : durées et résolution

Le balayage A/B à `κ=6500` a utilisé les mêmes troncatures encastrées,
la même donnée initiale d'amplitude `0,005`, `rtol=10⁻⁷`, un pas de
diagnostic `0,001`, quadrature `80` et précision `50`. Pour `N=6,8`,
les fractions `0,50`, `0,90`, `0,95`, `0,98`, `0,99` ont été prises
dans la fenêtre réentrante propre à chaque famille ; les seuils
supérieurs obtenus sont `2,758478` (A) / `2,781545` (B) pour `N=6`,
et `2,759942` (A) / `2,783023` (B) pour `N=8`. Les diagnostics sont
calculés sur l'énergie modale diagonale totale et moyennés sur le dernier
quart de chaque trajectoire.

Le premier balayage compare `T=4,8,16`. Pour la partie supérieure, un
calcul complémentaire à `T=24` a été exécuté aux fractions `0,90`,
`0,95`, `0,98`, `0,99`. Le critère numérique de stationnarité exige que
les deux changements successifs de durée pour **chacun** de `D_eff` et
`S` soient au plus `0,001`, et que les trois dernières queues soient
entièrement valides. Ce critère est un contrôle fini, non une preuve
d'attracteur.

| N | Fraction | A à T=24 : `D_eff / S` | B à T=24 : `D_eff / S` | Écart A/B de `D_eff` | Stationnarité A/B |
|---:|---:|---:|---:|---:|:---:|
| 6 | 0,90 | 1,978842 / 0,797789 | 1,995982 / 0,808370 | 0,017141 | non / non |
| 6 | 0,95 | 1,989311 / 0,803799 | 1,999970 / 0,810153 | 0,010660 | non / non |
| 6 | 0,98 | 2,000118 / 0,810014 | 2,002451 / 0,811251 | 0,002333 | non / non |
| 6 | 0,99 | 2,001777 / 0,810881 | 2,002429 / 0,811166 | 0,000652 | oui / oui |
| 8 | 0,90 | 1,980011 / 0,800360 | 1,996263 / 0,809620 | 0,016252 | non / non |
| 8 | 0,95 | 1,989808 / 0,805585 | 2,000174 / 0,811376 | 0,010366 | non / non |
| 8 | 0,98 | 2,000415 / 0,811357 | 2,002569 / 0,812418 | 0,002154 | non / non |
| 8 | 0,99 | 2,001925 / 0,812136 | 2,002670 / 0,812412 | 0,000745 | oui / oui |

À `0,99`, les changements `T=8→16` puis `16→24` restent sous le seuil
`0,001` pour `D_eff` et `S` dans les deux familles et pour les deux
résolutions ; toutes les queues utilisées sont valides. Les moyennes
stationnaires selon ce critère sont donc proches de `2`, entre
`2,001777` et `2,002670`, tandis que `S` varie entre `0,810881` et
`0,812412` et n'atteint pas la valeur candidate `0,807`. À `0,98`, les
valeurs de dimension sont également proches de deux, mais au moins un
changement `8→16` dépasse le seuil ; elles ne sont donc pas classées
stationnaires. Les fractions `0,90` et `0,95` restent sensiblement
différentes entre A et B et ne satisfont pas le critère à ces durées.

Au centre (`fraction=0,50`), les moyennes à `T=16` donnent
`|D_eff^A−D_eff^B|=0,057758` et `|S^A−S^B|=0,034646` pour `N=6`,
respectivement `0,053458` et `0,028311` pour `N=8`. Ces valeurs
centrales ne satisfont pas le contrôle temporel et restent des écarts
finis, pas des plateaux établis. La diminution de l'écart A/B près de
`0,99` et la proximité de `D_eff` à deux sont compatibles avec une
signature bimodale près du seuil, mais seulement à deux résolutions et
selon un critère numérique. Elles ne démontrent ni la limite exacte
`D_eff→2`, ni son indépendance du degré non linéaire, ni la convergence
en dimension ou vers l'EDP continue.

Les données détaillées et les résidus sont conservés dans
[le balayage T=4/8/16](./edp_family_universality_bifurcation_edge_n6_n8.json)
et [l'extension T=24](./edp_family_universality_bifurcation_edge_t24.json).
Reproduction complète avec l'interface CLI :

```powershell
python MCDS\edp_family_universality_benchmark.py --bifurcation-edge --edge-modes 6 8 --edge-fractions 0.5 0.9 0.95 0.98 0.99 --edge-durations 4 8 16 --edge-sample-step 0.001 --stationarity-tolerance 0.001 --quadrature 80 --precision 50 --output MCDS\edp_family_universality_bifurcation_edge_n6_n8.json
python MCDS\edp_family_universality_benchmark.py --bifurcation-edge --edge-modes 6 8 --edge-fractions 0.9 0.95 0.98 0.99 --edge-durations 8 16 24 --edge-sample-step 0.001 --stationarity-tolerance 0.001 --quadrature 80 --precision 50 --output MCDS\edp_family_universality_bifurcation_edge_upper_t24_full.json
```

Validation courante de cette passe : `lake --wfail build` réussi sur
18 444 tâches sans avertissement ; les nouveaux théorèmes de Famille B
n'utilisent que `propext`, `Classical.choice` et `Quot.sound`.
`python -m pytest -q MCDS` : 78 tests et 4 sous-tests réussis ; un
avertissement externe du plugin `anyio` subsiste. Les 16 queues du
complément `T=24` sont valides et le résidu relatif maximal du bilan
intégré est `1,77·10⁻⁶`. Ces vérifications numériques ne sont pas des
certificats Lean.

## [PISTE EXPLORATOIRE] Excès bimodal près du bord : `Δ₂ = D_eff − 2`

Le balayage précédent a été prolongé jusqu'à la fraction `0,995` pour
A et B à `N=6,8`. Pour `0,95`, `0,98` et `0,99`, les trajectoires
`T=4,8,16` du premier jeu ont été complétées avec `T=24`; pour `0,995`,
les durées sont `T=16,24,32`. Le même critère de stationnarité est
appliqué : les deux derniers écarts successifs doivent être au plus
`0,001` pour `D_eff` et `S`, et chacune des trois queues comparées doit
être entièrement valide. Les observables sont les probabilités d'énergie
modale totale (cinétique plus flexion), pas une dimension de sous-espace
dynamique.

| N | Fraction | Distance au seuil A / B | `Δ₂_A / Δ₂_B` | `S_A / S_B` | Stationnaire A / B |
|---:|---:|---:|---:|---:|:---:|
| 6 | 0,95 | 0,128918 / 0,130236 | −0,010689 / −0,000030 | 0,803799 / 0,810153 | non / non |
| 6 | 0,98 | 0,051567 / 0,052094 | +0,000118 / +0,002451 | 0,810014 / 0,811251 | non / non |
| 6 | 0,99 | 0,025784 / 0,026047 | +0,001777 / +0,002429 | 0,810881 / 0,811166 | oui / oui |
| 6 | 0,995 | 0,012892 / 0,013024 | +0,001230 / +0,002243 | 0,810582 / 0,811014 | oui / oui |
| 8 | 0,95 | 0,128989 / 0,130308 | −0,010192 / +0,000174 | 0,805585 / 0,811376 | non / non |
| 8 | 0,98 | 0,051596 / 0,052123 | +0,000415 / +0,002569 | 0,811357 / 0,812418 | non / non |
| 8 | 0,99 | 0,025798 / 0,026062 | +0,001925 / +0,002670 | 0,812136 / 0,812412 | oui / oui |
| 8 | 0,995 | 0,012899 / 0,013031 | +0,001533 / +0,002470 | 0,811897 / 0,812266 | oui / oui |

`D_eff = 2 + Δ₂`. À `0,995`, les écarts entre durées `16→24→32`
restent sous les tolérances : le maximum observé est `0,000616` pour
`D_eff` et `0,000313` pour `S`; les quatre queues sont valides et le
résidu relatif maximal du bilan intégré est `1,32·10⁻⁶`. À `0,99`,
les deux derniers changements `8→16→24` satisfont également le critère.
À `0,95` et `0,98`, au moins un changement dépasse la tolérance, donc
leurs valeurs ne sont pas retenues comme stationnaires.

Les excès validés diminuent entre `0,99` et `0,995`, mais restent
strictement positifs dans ces calculs : pour A ils sont
`0,001230–0,001533` à `0,995`, contre `0,001777–0,001925` à `0,99`;
pour B, `0,002243–0,002470` contre `0,002429–0,002670`. Il n'y a que
deux fractions stationnaires par paire famille/résolution. Le protocole
de régression exige au moins trois points validés ; il ne fournit donc
pas de pente ni de `R²` interprétables. Les données suggèrent une baisse
près du bord, mais ne vérifient pas une loi linéaire en distance au
seuil, ni la limite asymptotique exacte `D_eff→2`. L'écart A/B résiduel
à `0,995` vaut `0,001013` pour `N=6` et `0,000938` pour `N=8` ; il
diminue par rapport à `0,99` mais reste une observation finie.

La campagne détaillée à `0,995` est conservée dans
[le JSON des queues validées à 0,995](./edp_family_universality_bifurcation_edge_delta_two_f995_n6_n8.json).
Reproduction de cette extension :

```powershell
python MCDS\edp_family_universality_benchmark.py --bifurcation-edge --edge-modes 6 8 --edge-fractions 0.995 --edge-durations 16 24 32 --edge-sample-step 0.001 --stationarity-tolerance 0.001 --quadrature 80 --precision 50 --output MCDS\edp_family_universality_bifurcation_edge_delta_two_f995_n6_n8.json
```

Le script ajoute `tail_delta_two` à chaque mesure, expose
`validated_delta_two` uniquement lorsqu'un cas satisfait la
stationnarité, et ne calcule la régression linéaire que sur au moins
trois fractions stationnaires. Cela évite d'ajuster les transitoires
`0,95` et `0,98`.

**Statut :** ces résultats restent une simulation de troncatures
finies; ils ne démontrent ni une forme normale de Hopf universelle, ni
la convergence vers l'EDP continue. Le volet Lean certifié est distinct
et décrit dans [EDP079SpectralBridge.md](./EDP079SpectralBridge.md).

### Extension aux fractions `0,985` et `0,9925` et ajustement sur quatre points

Les familles A et B ont été simulées à `N=6,8`, `κ=6500`, aux fractions
`0,985` et `0,9925`, sur `T=16,24,32`. Elles satisfont toutes le même
critère de stationnarité (`|ΔD_eff|, |ΔS|≤0,001` entre chaque paire de
durées comparée, queues entièrement valides). Pour disposer de quatre
points stationnaires, `0,99` est réévalué avec les queues `T=8,16,24`
issues des campagnes précédentes, et `0,995` reprend les queues `T=16,
24,32`. L'ajustement est `Δ₂ = m(ν₂*−ν)+b`, séparément pour chaque
famille et résolution, avec les quatre seuls points stationnaires.

| N | Fraction | `Δ₂_A` | `S_A` | `Δ₂_B` | `S_B` |
|---:|---:|---:|---:|---:|---:|
| 6 | 0,985 | 0,000350 | 0,810099 | 0,002456 | 0,811202 |
| 6 | 0,990 | 0,001777 | 0,810881 | 0,002429 | 0,811166 |
| 6 | 0,9925 | 0,001290 | 0,810617 | 0,001915 | 0,810870 |
| 6 | 0,995 | 0,001230 | 0,810582 | 0,002243 | 0,811014 |
| 8 | 0,985 | 0,000560 | 0,811395 | 0,002736 | 0,812462 |
| 8 | 0,990 | 0,001925 | 0,812136 | 0,002670 | 0,812412 |
| 8 | 0,9925 | 0,001574 | 0,811933 | 0,002426 | 0,812255 |
| 8 | 0,995 | 0,001533 | 0,811897 | 0,002470 | 0,812266 |

| Famille / N | Pente `m` | Interception `b` | `R²` | Résidus dans l'ordre des quatre fractions |
|:---:|---:|---:|---:|:---|
| A / 6 | −0,033497 | 0,001971 | 0,3854 | [−0,000326; +0,000669; −0,000033; −0,000309] |
| B / 6 | +0,013552 | 0,001930 | 0,3654 | [−0,000003; +0,000146; −0,000280; +0,000137] |
| A / 8 | −0,037610 | 0,002307 | 0,5001 | [−0,000292; +0,000588; −0,000005; −0,000290] |
| B / 8 | +0,011966 | 0,002283 | 0,7779 | [−0,000015; +0,000075; −0,000091; +0,000031] |

Les huit nouveaux cas (`0,985`, `0,9925`, `N=6,8`, A/B) sont
stationnaires selon le critère annoncé. Les déplacements maximaux entre
durées parmi ces huit cas sont `≤0,000831` pour `D_eff` et
`≤0,000464` pour `S`; le résidu relatif maximal du bilan intégré sur les
queues retenues est `1,30·10⁻⁶`. Les valeurs de `Δ₂` restent positives et ne décroissent
pas de façon monotone sur ces quatre fractions. Les pentes ajustées
changent de signe entre les familles A et B; les `R²` vont de `0,3654`
à `0,7779`, et les résidus ne sont pas nuls. Ces quatre points ne
confirment donc pas une loi linéaire commune ni une tendance asymptotique
indépendante de la non-linéarité. Les écarts ne réfutent pas non plus une
limite plus près du seuil que les fractions échantillonnées.

Le détail par trajectoire, les critères de stationnarité, les `R²` et
les résidus sont dans
[le JSON d'ajustement sur quatre fractions](./edp_family_universality_bifurcation_edge_delta_two_fit_f985_f9925_f99_f995_n6_n8.json).
Le résultat est fusionné à partir des données référencées dans ses
paramètres. Pour recalculer la campagne intermédiaire :

```powershell
python MCDS\edp_family_universality_benchmark.py --bifurcation-edge --edge-modes 6 8 --edge-fractions 0.985 0.9925 --edge-durations 16 24 32 --edge-sample-step 0.001 --stationarity-tolerance 0.001 --quadrature 80 --precision 50 --output MCDS\edp_family_universality_bifurcation_edge_delta_two_fintermediate_n6_n8.json
```

Le script `fit_delta_two_edge_points` n'ajuste que les cas transmis comme
stationnaires et conserve les valeurs ajustées ainsi que les résidus dans
le JSON. L'interprétation reste exploratoire, finie en temps et en
dimension.

## [PISTE EXPLORATOIRE] Synthèse comparative des lois candidates A/B

Le tableau distingue les motifs communs observés des différences de
géométrie intérieure. Les données proviennent des troncatures finies
précédentes à `κ=6500`; elles ne certifient ni un attracteur continu ni
une limite lorsque `N→∞`.

| Diagnostic | Famille A — induration quartique | Famille B — Von Kármán cubique | Portée |
|:---|:---|:---|:---|
| Fenêtre réentrante en `ν` | Observée à `N=6,8`; seuil supérieur `2,758478` (`N=6`), `2,759942` (`N=8`) | Observée à `N=6,8`; seuil supérieur `2,781545` (`N=6`), `2,783023` (`N=8`) | Motif partagé dans ces résolutions |
| Exposants de Hopf aux bords | `N=4`: `0,48802 / 0,49081`; `N=6`: `0,48922 / 0,49262` | `N=4`: `0,49995 / 0,49990`; `N=6`: `0,49991 / 0,49992` | Ajustements numériques proches de `1/2`, non preuve d'une forme normale universelle |
| Proximité bimodale près du seuil supérieur | Aux points stationnaires `0,99` et `0,995`, `Δ₂` varie de `0,001230` à `0,001925` | Aux mêmes fractions, `Δ₂` varie de `0,002243` à `0,002670` | `D_eff=2+Δ₂` est proche de 2, mais l'égalité et la limite `D_eff→2` ne sont pas établies |
| Pente ajustée sur quatre fractions stationnaires | `m=-0,033497` (`N=6`, `R²=0,3854`), `m=-0,037610` (`N=8`, `R²=0,5001`) | `m=+0,013552` (`N=6`, `R²=0,3654`), `m=+0,011966` (`N=8`, `R²=0,7779`) | Pour `Δ₂=m(ν₂*−ν)+b`, les signes suggèrent `∂νD_eff≈−m` positif en A et négatif en B; les `R²` faibles/modérés et la non-monotonicité interdisent d'y voir des dérivées locales établies |
| Écart au centre, fraction `0,50`, `T=16` | — | `|D_eff^A−D_eff^B|=0,057758` (`N=6`) et `0,053458` (`N=8`) | Écart transitoire fini; le critère de stationnarité n'est pas satisfait au centre |

Les quatre points de régression sont les fractions `0,985`, `0,990`,
`0,9925` et `0,995`; leurs résidus, leurs valeurs ajustées et les
diagnostics de stationnarité sont conservés dans le JSON d'ajustement à
quatre points référencé plus haut. Les entropies mesurées aux queues
stationnaires proches du seuil restent autour de `0,8106–0,8124`, plutôt
que la valeur candidate antérieure `0,807`. Les valeurs et pentes sont
donc sensibles à la famille et à la résolution dans les données
disponibles.

**Loi candidate affinée (conjecture exploratoire).** La classe des
systèmes hyperboliques-dissipatifs d'ordre quatre avec transport
antisymétrique pourrait partager une topologie de bifurcation — fenêtre
réentrante et transition proche d'un régime bimodal — tandis que la
géométrie intérieure de l'état spectral dépendrait du degré et de la
forme de la non-linéarité. Les fenêtres et les exposants proches de
`1/2` constituent des indices comparatifs; la convergence exacte vers
un attracteur bimodal, l'universalité entre familles et le rôle causal
du degré non linéaire restent à tester. Ce n'est pas un théorème Lean ni
une loi universelle établie.

## [PISTE EXPLORATOIRE — MODÉLISATION COSMOLOGIQUE] Courbes de rotation

Le calcul reproductible est dans
[mcds_galactic_rotation_sim.py](./mcds_galactic_rotation_sim.py). Il
génère [MCDS_Galactic_Rotation_300dpi.png](./MCDS_Galactic_Rotation_300dpi.png)
et [MCDS_Renzo_Rule_300dpi.png](./MCDS_Renzo_Rule_300dpi.png).
Cette étude n'est ni une conséquence des résultats certifiés de l'EDP 079,
ni une comparaison à des données galactiques.

### Fermeture locale supposée

Pour le disque exponentiel et, le cas échéant, l'anneau adouci, le modèle
calcule l'accélération baryonique newtonienne locale, puis pose
\[
g_{\rm bar}=v_N^2/r,\qquad
g_{\rm vac}=\chi\sqrt{a_0g_{\rm bar}},\qquad
g_{\rm tot}=g_{\rm bar}+g_{\rm vac},\qquad
\chi=\kappa W(\nu),\quad 0\le\kappa\le1.
\]
Un profil où \(g_{\rm bar}<0\) est rejeté : la racine réelle choisie ne
s'étend pas sans hypothèse supplémentaire à une force baryonique dirigée
vers l'extérieur. La valeur centrale est prolongée par zéro. La réponse
adimensionnelle est
\[
W(\nu)=\frac{4x^2}{(1+x^2)^2},\quad x=\nu/\nu_c,\quad
\nu_1^*=(\sqrt2-1)\nu_c,\quad \nu_2^*=(\sqrt2+1)\nu_c.
\]
Ces seuils sont les demi-hauteurs d'une enveloppe imposée, non les seuils
d'une bifurcation cosmologique démontrée. \(a_0=1,2\times10^{-10}\)
\(\mathrm{m\,s^{-2}}\) est choisi, pas dérivé du bilan du vide.

La limite \(g_{\rm bar}\sim GM_b/r^2\) implique dans cette fermeture
\(v_{\rm flat}^4=\chi^2GM_ba_0\), donc une pente \(1/4\) pour
\(\log v_{\rm flat}\) en fonction de \(\log M_b\). Cette égalité est
asymptotique : pour \(M_b=5\times10^{10}M_\odot\) et \(\nu=1\), à
1 000 kpc, \(v_{\rm vac}=167,985\) km/s et \(v_{\rm tot}=168,624\) km/s,
contre une limite de 167,983 km/s. La pente des moyennes de vitesse
totale sur 700–1 000 kpc vaut 0,251827 ; sur 30–50 kpc, elle vaut
0,284170. Les vitesses moyennes sur 30–50 kpc pour
\(10^{10},5\times10^{10},10^{11}M_\odot\) valent 118,122, 185,288 et
227,748 km/s. Sur 15–50 kpc, la pente radiale pour la masse centrale est
−0,15287 dans la fenêtre et −0,56902 à \(\nu=100\).

Le champ de tracé est \(u=g_{\rm vac}/a_0\), et
\(e_{\rm proxy}=u^2/2+(c_{\rm ind}/2)u^4/4\) est un indicateur arbitraire,
non l'énergie d'une EDP cosmologique. Le \(D_{\rm eff}\) radial, environ
1,108 sur le maillage de référence, est un rapport de participation Fourier
avec fenêtre de Hann : il ne représente pas la dimension modale Lean.

### Test de Renzo à masse totale fixée

Un anneau gaussien de \(5\times10^9M_\odot\), centré à 12 kpc,
de largeur 1 kpc et d'adoucissement gravitationnel 0,3 kpc, est ajouté
en retranchant sa masse au disque de masse totale
\(5\times10^{10}M_\odot\). Sur 5–20 kpc :

| Régime | \(\Delta v_{\rm vac}(12\,\mathrm{kpc})\) | \(\max|\Delta v_{\rm vac}|\) | Corrélation \(\Delta g_{\rm bar},\Delta g_{\rm vac}\) |
|---|---:|---:|---:|
| \(\nu=1\) | −2,579 km/s | 10,587 km/s | 0,98316 |
| \(\nu=100\) | −0,0516 km/s | 0,2117 km/s | 0,98316 |
| \(\nu=0\) | 0 | 0 | indéfinie |

Le signe à 12 kpc est négatif pour cet anneau et cette redistribution :
le reflet de l'inflexion ne constitue pas une bosse positive centrée à
12 kpc. La réponse à \(\nu=100\) est faible mais non nulle ; elle tend
vers zéro lorsque \(\nu\to\infty\). Sa corrélation normalisée ne diminue
pas avec son amplitude. L'effet baryonique direct persiste hors fenêtre.

### Limites et validation

La réponse locale, la normalisation et la fenêtre sont choisies : la
corrélation est une conséquence du modèle, non une démonstration
observationnelle de la règle de Renzo ou de Tully–Fisher. Lean certifie
des conséquences algébriques conditionnelles, pas l'identification de
ces lois au vide physique. Le modèle omet la dynamique, l'incertitude sur
les composantes baryoniques, les effets relativistes et le lentillage.
Les tests vérifient la limite newtonienne, la formule locale, son domaine
de validité, la convergence asymptotique et la réponse de l'anneau.

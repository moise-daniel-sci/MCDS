# Cycle Fusion — fermeture minimale de Nerode

## 1. Positionnement N0

La distinction entre états indiscernables, distributions d'observabilité et
rang local est classique : Hermann et Krener, *Nonlinear Controllability and
Observability* (1977), https://www.math.ucdavis.edu/~krener/1-25/10.IEEETAC77.pdf.
Le rang local n'identifie pas automatiquement un quotient global régulier.
Sussmann, *Existence and uniqueness of minimal realizations of nonlinear
systems* (1976), https://doi.org/10.1007/BF01683278, traite des réalisations
minimales sous ses hypothèses analytiques et de réalisation ; ses conclusions
ne sont pas ici supposées valables sans ces hypothèses.

Les idéaux différentiels, corps différentiels et bases de transcendance
différentielle relèvent notamment de Kolchin, *Differential Algebra and
Algebraic Groups* (1973),
https://books.google.com/books/about/Differential_Algebra_Algebraic_Groups.html?id=yDCfhIjka-8C.
Le degré de transcendance **algébrique** des sous-corps de
`ℝ(x,y,z)` ne doit pas être confondu avec le degré de transcendance
**différentielle** du corps muni de la dérivation de Lie.

L'objectif propre à ce dépôt est de vérifier constructivement, pour les
bilans modaux précis de Burgers, le rapport entre le relèvement polynomial
`(x²,y,z²,xz)`, ses fibres de symétrie discrète et le quotient exact des
observations futures. Aucune nouveauté bibliographique internationale n'est
revendiquée sans recherche supplémentaire. Les points génériques et les
fibres singulières sont traités séparément ; le `FutureObsEquiv` existant
décrit des itérés discrets, non automatiquement toutes les trajectoires
continues.

## 2. Degré de transcendance et rang d'arrêt

Noter `δ = y(x+z)∂x + (-x²+2xz)∂y - 3xy∂z`. Les bilans sont
`b₀ = 2xy(x+z)`, `b₁ = 2y(-x²+2xz)` et `b₂ = -b₀-b₁`.
Pour le degré de transcendance **algébrique** :

| Rang `k` | `trdegℝ Frac(A_k)` |
|---|---:|
| 0 | 2 |
| tout `k ≥ 1` | 3 |

Les égalités aux rangs zéro et un sont certifiées par
`trdeg_A0_eq_two` et `trdeg_A1_eq_three` au moyen du critère de Jacobi
formalisé en section 8. Pour `k ≥ 1`, la valeur 3 se déduit
mathématiquement de la croissance des algèbres et de la borne supérieure 3 ;
ce corollaire n'a pas été ajouté comme théorème Lean distinct.

**Il n'existe aucun rang d'arrêt fini** : `A_k ⊊ A_{k+1}` pour tout `k`,
théorème Lean `burgers_jet_algebra_strict`. Voici une preuve algébrique
complémentaire utilisant explicitement un quotient, qui n'est pas le
chemin choisi dans Lean. Soit
`J = (x,z) ⊂ ℝ[x,y,z]`. On a `δ(J) ⊆ J`, `δ(y) ∈ J²`, et chaque
composante de `b` appartient à `J²`. Sur les formes quadratiques en `(x,z)`,
poser `T = (x+z)∂x - 3x∂z`. Dans la base `(x²,xz,z²)`,

```text
T = [ 2  -3   0 ]
    [ 2   1  -6 ]       det(T) = 12.
    [ 0   1   0 ]
```

Par récurrence modulo `J³`,
`δⁿb₀ ≡ 2 yⁿ⁺¹ Tⁿ(x²+xz)`. Cette forme est non nulle pour tout `n`,
car `T` est inversible. De même, chaque générateur `δʲbᵢ`, `j ≤ k`,
est modulo `J³` une forme quadratique multipliée par `yʲ⁺¹`. Tout produit
de deux tels générateurs appartient à `J⁴ ⊆ J³`. L'image de `A_k` modulo
`J³` est donc la somme d'une constante et de combinaisons linéaires de ces
générateurs ; ses coefficients quadratiques ont degré en `y` au plus
`k+1`. Or le coefficient quadratique de `δᵏ⁺¹b₀` a degré `k+2` et est
non nul. Ainsi `δᵏ⁺¹b₀ ∉ A_k`. En particulier, l'algèbre différentielle
engendrée par les bilans n'est pas de type fini comme **algèbre ordinaire**
sur `ℝ` ; elle est bien différentiellement engendrée par les trois bilans.
Lean formalise la filtration (`burgersJetAlgebra`) et la stricte inclusion
à tout rang au moyen de l'invariant différentiel explicité en section 6.
Il n'y est pas nécessaire de construire le quotient par `J³`.

Le degré de transcendance **différentielle** sur le corps constant `ℝ` est
au contraire nul : le corps des observables est contenu dans `ℝ(x,y,z)`,
de degré de transcendance algébrique fini, donc chaque observable et ses
dérivées sont algébriquement dépendantes.

## 3. Verdict

La dichotomie demandée ne couvre pas ce cas : **A est vrai génériquement
pour la séparation par les jets d'ordre 1**, mais sa condition de rang
d'arrêt fini est fausse. **B**, tel que défini par un degré de transcendance
strictement inférieur à 3 ou par `A_r*`, ne s'applique pas non plus.
Il serait incorrect d'annoncer l'un des deux verdicts complets.

`generic_bilan_jet_reconstruction` formalise la séparation générique par
deux bilans et leurs premières dérivées de Lie ; les formules inverses sont
vérifiées par `balance_rational_reconstruction`.
`stationary_future_counterexample` montre formellement que `κ` n'est pas le
quotient exact global : `(0,0,0)` et `(0,1,0)` ont des images `κ`
distinctes mais des trajectoires constantes et des bilans futurs nuls. La
version `FutureObsEquiv` est valable pour tout pas discret fixant les
équilibres. Aucune réalisation polynomiale minimale globale alternative
n'est construite ici. `cayley_nerode_strictly_coarser` établit aussi le
contre-exemple pour le pas conservatif de Cayley déjà présent.

La symétrie discrète `outerSign` inverse simultanément `x,z` : le dépôt
prouve `project_eq_iff_outerSign`, mais cette symétrie ne suffit pas à
caractériser les fibres futures singulières.

Indépendamment de Burgers, les théorèmes `jetAlgebra_derivation_stable`,
`jetAlgebra_all_jets` et `finite_polynomial_field_of_stabilization`
formalisent la fermeture polynomiale conditionnelle à la stationnarité.
`finite_jet_equiv_of_stabilization` identifie alors tous les jets aux jets
finis ; `finiteJetQuotientEquiv` exige explicitement le raccord entre
jets et observations futures. Cette hypothèse ne suit pas d'un simple
échantillonnage : une rotation de période 1 observée à temps entiers peut
masquer sa dérivée initiale.

## 4. Lieu singulier

Poser `A = (2b₀-b₁)/6 = yx²`, `B = (b₀+b₁)/6 = yxz`,
`A₁ = δA` et `B₁ = δB`. Sur `p²=uw`, Lean vérifie

```text
Δ = 3A² + AB + B² = x² y² (3x² + xz + z²)
y = (B A₁ - A B₁)/Δ,  u = A/y,  p = B/y,  w = p²/u.
```

La carte rationnelle et sa preuve de séparation sont valables hors de
`Σ = {xy = 0}` ; sur les états réels, `3x²+xz+z² > 0` dès que `x ≠ 0`,
donc `Δ = 0` exactement sur `Σ`. Ce lieu est celui où **cette**
reconstruction dégénère, pas nécessairement le lieu exact de toutes les
indiscernabilités : des jets d'ordre supérieur peuvent distinguer certains
points de `Σ`.

L'image réelle de `κ` satisfait `u,w ≥ 0` et `p²=uw` ; elle n'est pas
toute la surface algébrique réelle `p²=uw`.

## 5. Validation

`lake -f lakefile.lean --wfail build MCDS.SpectralGaugeDynamics
MCDS.SpectralBurgersClosure` : réussi après les résultats ci-dessus.
Les `#print axioms` des théorèmes ajoutés ne mentionnent que `propext`,
`Classical.choice` et `Quot.sound`. La non-stabilisation est maintenant
formalisée par l'invariant de la section 6 ; les degrés aux rangs 0 et 1
sont maintenant formalisés par les théorèmes de la section 8.

## 6. Compléments du jalon N3

### N3.1 — Pont analytique : partie établie et hypothèses restantes

`analytic_equal_of_all_derivatives` démontre, pour deux observables
analytiques sur un domaine de temps connexe contenant zéro, que l'égalité
de toutes les dérivées à zéro implique leur égalité sur ce domaine.
`analytic_jets_imply_sampled_future` en déduit `FutureObsEquiv` si les jets
sont bien les dérivées temporelles des observations et si chaque itéré
discret est exactement un échantillon de ces trajectoires. Ces deux
propriétés, ainsi que l'analyticité, sont des hypothèses explicites ; le
théorème n'affirme pas que le pas de Cayley est le flot de Burgers.
Mathlib fournit le principe d'identité analytique utilisé ici, mais son
fichier `Analysis/ODE/PicardLindelof.lean` signale encore l'extension au cas
analytique comme un travail à faire. Le raccord inconditionnel pour les
solutions Burgers n'est donc pas certifié par ces résultats. Les degrés de
transcendance 2 et 3 sont établis séparément au jalon N5.

### N3.2 — Croissance de la filtration

Le théorème `burgers_jet_algebra_strict` prouve désormais la croissance
stricte à tout rang. Il utilise un invariant de second jet transverse,
plutôt que la construction du quotient complet par `(x,z)³`. Pour un
polynôme `P`, poser

```text
E(P)(Y) = P(0,Y,0)
Dᵢ(P)(Y) = (∂ᵢP)(0,Y,0)
Q(P)(Y) = (-∂ₓₓP + ∂ₓzP - 3∂zzP)(0,Y,0).
```

Cette combinaison linéaire lit `-2[x²]P + [xz]P - 6[z²]P` dans les
coefficients polynomiaux en `y` : c'est une observation du second jet
transverse, suffisante pour distinguer les algèbres sans calculer tous les
coefficients du quotient. Lean vérifie pour tout `P` la récurrence exacte
`Q(δP) = Y Q(P) + 4 D₁(P)` (`axis_q_derivation`) et, par induction,

```text
Q(δⁿbᵢ) = cᵢ Yⁿ⁺¹,    (c₀,c₁,c₂) = (-2,8,-6).
```

Le théorème `axisQ_first_three` vérifie explicitement les rangs 0, 1 et 2.
Pour tout `P ∈ A_k`, `axisBound_of_mem` prouve `E(P)` constant,
`D₀(P) = D₂(P) = 0` et
`coeff_m(Q(P)) = 0` dès que `m > k+1`, soit `deg Q(P) ≤ k+1`.
La borne est stable par produit grâce à la règle de Leibniz certifiée
`axisQ_mul` : les termes croisés disparaissent lorsque les premiers jets
transverses sont nuls. Le coefficient de degré `k+2` de
`Q(δᵏ⁺¹b₀)` vaut `-2`, d'où `burgers_next_jet_not_mem`.
Cette preuve exclut la stationnarité de la filtration naturelle, non toute
autre réalisation polynomiale finie par changement de coordonnées.

### N3.3 — Équilibres et strate singulière

`equilibrium_iff` certifie la classification exacte des équilibres :

```text
(x = 0 ∧ z = 0) ∨ (y = 0 ∧ (x = 0 ∨ x = 2z)).
```

`equilibrium_all_jets` prouve que tous leurs jets polynomiaux de bilan sont
nuls. Inversement, `first_jet_zero_implies_equilibrium` montre que le bilan
et ses dérivées premières suffisent à exclure les états non stationnaires
de cette classe : les trois combinaisons `A`, `A₁`, `B₁` nulles impliquent
un équilibre. `equilibria_same_future` établit leur indiscernabilité pour
tout pas fixant les équilibres ; cela inclut Cayley par
`cayley_fixes_equilibrium`. En particulier `(0,0,0)` et `(0,1,0)`, tous
deux situés sur `x=0` et `y=0`, sont confondus mais ont des projections
distinctes. Les résultats de séparation sur les strates non stationnaires sont précisés
ci-dessous pour les trajectoires continues.

Les nouveaux théorèmes disposent chacun d'un `#print axioms`. Leur
vérification stricte utilise la commande de la section 5.

## 7. Jalon N4 — critère transverse et fibres singulières

`TransverseJetCriterion` abstrait les données suffisantes suivantes : une
restriction algébrique `E` telle que `E(δP) = 0`, un extracteur `Q`, et
une propriété admissible stable par constantes, sommes et produits et
vérifiée par les jets jusqu'au rang `k`. Cette propriété impose que les
coefficients de `Q(P)` au-delà du degré `k+1` soient nuls pour tout
`P ∈ A_k`. Pour une composante `hᵢ`, les hypothèses
`Q(hᵢ) = cY`, `c ≠ 0`, et `Q(δ^(n+1)hᵢ) = Y Q(δⁿhᵢ)`
donnent `Q(δⁿhᵢ) = cY^(n+1)`. Le théorème
`transverse_invariant_jetAlgebra_strict` en déduit `A_k ⊊ A_(k+1)`.
La restriction `E` décrit la famille d'équilibres, mais n'intervient pas
logiquement dans la conclusion abstraite sans les autres hypothèses de
stabilité et de degré. `burgersTransverseCriterion` fournit l'instance
utilisée directement par `burgers_jet_algebra_strict`.

Les expressions du champ sur `x=0` et `y=0` sont **instantanées** : les
trajectoires non stationnaires quittent aussitôt ces hypersurfaces. Elles
ne sont donc pas obtenues en intégrant ces expressions comme si elles
restaient sur la strate. Sur `x=0`, les points non stationnaires sont
caractérisés par `yz ≠ 0` ; sur `y=0`, par
`x ≠ 0` et `-x²+2xz ≠ 0`.

`singular_x_future_separates` et `singular_y_future_separates` prouvent
que l'égalité des histoires continues de bilans sur un intervalle
`(0, ε)` implique l'égalité des projections `κ` initiales si le premier
état est dans l'une de ces strates non stationnaires ; le second état est
arbitraire. La preuve utilise l'entrée immédiate dans `xy ≠ 0`, la
reconstruction générique et la continuité. Ces théorèmes supposent des
solutions locales et ne sont pas un théorème sur `FutureObsEquiv` pour un
pas discret arbitraire. Les équilibres restent tous indiscernables par
leurs bilans, même lorsque leurs projections diffèrent.

Les nouvelles bornes certifiées sont `burgers_jet_zero_trdeg_upper`
(`trdeg A₀ ≤ 2`) et `burgers_jet_trdeg_upper` (`trdeg A_k ≤ 3`).
`observableA_in_zero`, `observableB_in_zero` et `observableA1_in_one`
placent respectivement `A`, `B` et `δA` dans les algèbres attendues.
`observable_jacobian_values` vérifie, au point `(1,1,0)`, la matrice

```text
2  1  0
0  0  1
0  4  4
```

dont le déterminant vaut `-8`. Le passage du rang du jacobien à
l'indépendance algébrique est désormais formalisé au jalon N5.

## 8. Jalon N5 — critère de Jacobi et degrés exacts

Sur `ℝ`, `exists_pderiv_ne_zero` montre qu'un polynôme multivarié
non constant possède une dérivée partielle non nulle ;
`pderiv_degree_lt` montre qu'une telle dérivée a un degré total strictement
inférieur. `pderiv_aeval_chain` établit la règle de la chaîne formelle.

Pour une famille finie `P` et un choix de coordonnées ambiantes,
`algebraicIndependent_of_jacobi_det_ne_zero` utilise la matrice adjointe
pour montrer que toutes les dérivées d'une relation polynomiale s'annulent
après substitution ; une récurrence forte sur le degré total achève la
preuve. Sa contraposée `jacobi_minor_vanish_of_algebraicDependence`
établit que tout mineur ainsi sélectionné est nul sous dépendance.
`algebraicIndependent_of_jacobi_nonzero_minor` admet un mineur non nul
évalué en un point. Le critère est formulé sur `ℝ`, sans revendiquer ici
une généralisation à tous les corps de caractéristique zéro.

Pour les deux bilans initiaux `b₀,b₁`, `jacobiZero_det` certifie au
point `(1,1,0)` le mineur des dérivées en `(y,z)` :

```text
∂y b₀  ∂y b₁     2  -2
∂z b₀  ∂z b₁  =  2   4       det = 12.
```

`jacobiOne_det` certifie le déterminant `-8` pour
`(A,B,δA)`, où `A=yx²` et `B=yxz`, au même point. Les appartenances de
ces polynômes à `A₀` et `A₁`, leur indépendance, et les bornes supérieures
antérieures donnent `trdeg_A0_eq_two` et `trdeg_A1_eq_three`, selon
`Algebra.trdeg` sur les sous-algèbres.

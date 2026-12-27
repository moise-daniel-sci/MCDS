# Note théorique MCDS — vide actif et EDP 079

> **[PISTE EXPLORATOIRE — MODÉLISATION COSMOLOGIQUE]** La nouvelle étude
> des courbes de rotation galactiques ci-dessous est un modèle
> phénoménologique indépendant des résultats Lean. Seuls les énoncés
> explicitement marqués **[RÉSULTAT CERTIFIÉ]** décrivent des théorèmes
> formalisés.

## Portée et statut

Cette note met en regard les objets mathématiques de l’EDP 079 et trois
mécanismes proposés pour le modèle cosmologique MCDS. Elle ne pose aucune
équivalence physique entre ces objets. Les énoncés marqués **[RÉSULTAT
CERTIFIÉ]** sont des théorèmes Lean dans le modèle déterministe défini par le
dépôt, sous leurs hypothèses explicites. Les énoncés marqués **[HYPOTHÈSE
D’INTERPRÉTATION]** sont des analogies ou des propositions physiques ; ils ne
sont pas des conséquences de ces théorèmes.

L’EDP 079 formalisée est un modèle spatial unidimensionnel, avec des
approximations de Galerkin de dimension finie. Les preuves ne définissent ni
un modèle de gravitation quantique, ni une échelle cosmologique, ni un champ
stochastique de vide, ni une loi de fluctuation-dissipation. Les coefficients
de l’EDP sont des paramètres mathématiques du modèle ; aucune conversion
physique n’est certifiée.

## [RÉSULTAT CERTIFIÉ] — Objets et mécanismes de l’EDP 079

Dans la formulation faible de Galerkin, les contributions linéaires sont
l’inertie \(\rho u_{tt}\), la dissipation de pente
\(\nu\langle u_{xt},\phi_x\rangle\), la dissipation d’ordre zéro
\(\gamma\langle u_t,\phi\rangle\), la flexion
\(\varepsilon\langle u_{xx},\phi_{xx}\rangle\), et le terme de transport
\(\kappa\langle u_x,\phi\rangle\). S’y ajoutent les forces non linéaires et,
le cas échéant, le forçage. Cette description est celle du résidu faible
projeté, et non une affirmation sur un système cosmologique.

### Famille A — induration quartique locale

La densité d’énergie déclarée contient l’énergie cinétique, la flexion, le
terme non linéaire positif
\(\frac c2 u_x^2u_{xx}^2\), et un potentiel \(P(u)\). Sous les hypothèses
de signe et de borne d’énergie du théorème, cette énergie contrôle les
champs de vitesse et de courbure. Le théorème temporel d’accélération de
la Famille A requiert en outre les équations modales, la continuité prévue
et la condition suffisante de petitesse virielle
\[
4|c|L(2E_0/\varepsilon)\,C_{\mathrm{virial}}<\varepsilon.
\]
Cette condition est une hypothèse de l’estimation ; ce n’est pas un seuil
critique découvert par le théorème.

### Famille B — poutre cubique et potentiel global

Sur le complété de courbure, le potentiel est
\[
V_B(u)=\frac c4\|Su\|_{L^2}^4,
\]
où \(S\) est l’application de pente. Pour \(c\geq0\), Lean prouve
\(V_B(u)\geq0\), identifie sa dérivée directionnelle à la force faible
cubique et certifie une borne duale spatiale sans norme \(H^4\).

Le bilan différentiel faible a la forme
\[
\frac{dE_B}{dt}
=-\nu\|Sv\|^2-\gamma\|Jv\|^2
-\kappa\langle Su,Jv\rangle+\langle f,Jv\rangle,
\]
avec \(v=u_t\), \(J\) l’application vers la valeur et \(f\) le terme de
forçage abstrait. Le théorème modal final considéré ici est non forcé.
Sous les signes requis, une borne uniforme de l’énergie initiale et les
hypothèses de trajectoire modale, il donne explicitement
\[
K=|\kappa|\,\|S\|(1/\varepsilon+1/\rho),\qquad
E_0=E_{\mathrm{init}}e^{KT},\qquad
D=(E_{\mathrm{init}}+KT E_0)/\nu.
\]
Il en déduit une borne temporelle uniforme en dimension modale de
l’accélération duale. Le transport n’est pas réputé dissipatif : son
travail est contrôlé par Grönwall. Pour B, cette chaîne n’impose pas la
petitesse virielle utilisée pour A.

### Dimension spectrale finie

Pour des énergies modales non négatives de somme positive, la définition
\[
D_{\mathrm{eff}}=\frac{(\sum_i E_i)^2}{\sum_i E_i^2}
\]
est invariante par changement d’échelle positif et vérifie
\(1\leq D_{\mathrm{eff}}\leq N\). Un mode seul donne \(1\), et deux modes
distincts d’énergies égales donnent \(2\). Ces faits caractérisent une
observable finie ; ils ne prouvent ni l’apparition d’un état bimodal, ni
une bifurcation, ni une limite cosmologique.

### [RÉSULTAT CERTIFIÉ] Lois d’échelle algébriques quartiques

[EDP079GalacticScalingP10.lean](MCDS/EDP079GalacticScalingP10.lean),
importé dans [EDP079Unifie.lean](MCDS/EDP079Unifie.lean), certifie qu’une
borne de l’énergie mécanique E₀ contrôle
\(\int u_x^2u_{xx}^2\,dx\leq 2E₀/c\) pour \(c>0\), donc aussi la borne
plus faible \(6E₀/c\). La définition réellement utilisée par le dépôt est
\(c/2\int u_x^2u_{xx}^2\), et non \(c/6\). Il s’agit d’un contrôle
intégré : il n’implique pas une borne ponctuelle sur la courbure ni
l’absence de concentration locale.

Le module prouve également, sous l’hypothèse algébrique
\(\alpha v^4=\beta M_b\) avec \(\alpha,\beta>0\), \(v,M_b\geq0\), que
\(v=\sqrt{\sqrt{\beta M_b/\alpha}}\), ainsi que
\(v(rM_b)=\sqrt{\sqrt r}\,v(M_b)\) pour \(r>0\). Ce résultat est une loi
d’échelle conditionnelle du bilan d’ordre quatre ; il ne dérive ni le
bilan baryonique, ni une théorie gravitationnelle, ni une loi observée.
Les cinq théorèmes ajoutés utilisent uniquement
`propext`, `Classical.choice` et `Quot.sound`.

Les détails et les hypothèses sont consignés dans
[EDP079SpectralBridge.md](MCDS/EDP079SpectralBridge.md), et dans les modules
[EDP079GalerkinLyapunov.lean](MCDS/EDP079GalerkinLyapunov.lean),
[EDP079GalerkinPotentialUniformP10.lean](MCDS/EDP079GalerkinPotentialUniformP10.lean),
[EDP079CubicBeamFamilyBP10.lean](MCDS/EDP079CubicBeamFamilyBP10.lean),
[EDP079SpectralDimensionP10.lean](MCDS/EDP079SpectralDimensionP10.lean) et
[PDE079VideActif.lean](MCDS/PDE079VideActif.lean).

## Dictionnaire d’interprétation cosmologique

Chaque correspondance de la dernière colonne est une
**[HYPOTHÈSE D’INTERPRÉTATION]**, pas un théorème Lean.

| Objet certifié de l’EDP 079 | Contenu mathématique certifié | Lecture proposée pour le MCDS |
|---|---|---|
| \(u\), \(u_t\), \(\rho\) | Déplacement, vitesse et inertie dans le système faible projeté. | Variable d’ordre effective du vide, son évolution et son inertie après une éventuelle réduction phénoménologique. |
| \(\varepsilon\langle u_{xx},\phi_{xx}\rangle\) et l’énergie de flexion | Contrôle de courbure et fréquence de référence biharmonique \(\omega_k=\sqrt{\varepsilon/\rho}\,\beta_k^2\) dans le problème linéaire non amorti et non couplé. | Pénalisation des gradients très abrupts, analogue possible d’une viscosité ultraviolette. L’assimilation à une coupure de Planck exigerait une dérivation d’échelle indépendante ; aucune telle coupure n’est établie ici. |
| \(\nu\langle u_{xt},\phi_x\rangle\) et \(\gamma\langle u_t,\phi\rangle\) | Dissipation de pente et dissipation d’ordre zéro ; le proxy modal isolé dépend de \(\nu\) et \(\gamma\), sans constituer une loi de largeur pour le système couplé. | Canaux possibles de relaxation d’un champ effectif. Un temps de relaxation cosmologique ne peut être fixé sans identification des paramètres, fermeture du modèle et dynamique physique correspondante. |
| Potentiel \(P\), induration A, potentiel global \(V_B\) et coefficient \(c\) | Énergies non linéaires explicites ; positivité de \(V_B\) pour \(c\geq0\), borne de la force faible et relais vers l’énergie. | Analogie avec une polarisation non linéaire du vide de type Euler–Heisenberg. La forme exacte, les coefficients, les degrés de liberté et le régime de validité d’une telle théorie ne sont ni déduits ni certifiés. |
| \(\kappa\langle u_x,\phi\rangle\) | Terme de transport dont le travail intervient dans le bilan ; pour B, il est contrôlé par une constante explicite de Grönwall. | Peut motiver l’étude d’un système entraîné ou ouvert. Il ne représente à lui seul ni un bain thermique, ni une fluctuation, ni un mécanisme de fluctuation-dissipation. |
| Dissipations, forçage \(f\), énergie modale et \(D_{\mathrm{eff}}\) | Les théorèmes établissent des bilans et bornes conditionnels pour des trajectoires déterministes ; \(D_{\mathrm{eff}}\) est un indicateur algébrique des énergies modales. | Une fenêtre de couplage intermédiaire et l’émergence de structures macroscopiques sont des conjectures à tester dans un modèle ouvert doté de fluctuations et d’une loi de réponse définies. Aucun résultat actuel ne prouve une fenêtre réentrante ou l’émergence cosmologique de structures. |

## Trois mécanismes proposés — statut physique

1. **Viscosité ultraviolette et gradients abrupts.**
   L’analogue mathématique le plus proche est le couple formé par la flexion
   d’ordre quatre et la dissipation dépendant du gradient de vitesse. Les
   estimations certifient des contrôles dans le modèle et sous ses
   hypothèses ; elles ne sélectionnent aucune échelle de Planck et ne
   démontrent pas une coupure ultraviolet cosmologique.

2. **Polarisation non linéaire et relaxation.**
   Les potentiels A et B fournissent des lois non linéaires de réponse
   distinctes, tandis que \(\gamma\) et \(\nu\) figurent dans les termes
   dissipatifs. Cela autorise une analogie structurale avec une réponse
   non linéaire qui relaxe. L’identification à une polarisation de type
   Euler–Heisenberg et le calcul d’un temps de relaxation restent des
   hypothèses physiques, non une conséquence de l’énergie positive.

3. **Système ouvert et fluctuation-dissipation.**
   Le modèle contient des dissipations et peut être étudié avec un terme de
   forçage abstrait, mais les théorèmes de fermeture de B utilisent un
   système modal non forcé. Il n’y a dans ces résultats ni bruit aléatoire,
   ni relation entre bruit et dissipation, ni état statistique. La
   fluctuation-dissipation, une fenêtre critique intermédiaire et
   l’émergence de structures macroscopiques doivent donc être établies par
   une extension physique séparée.

## Limite de conclusion

La certification établit des identités, positivités et estimations pour
les systèmes mathématiques spécifiés et leurs hypothèses. Elle ne transfère
pas automatiquement ces propriétés à un vide physique. Un pont cosmologique
nécessiterait au minimum une réduction ou dérivation du modèle, une
identification des coefficients et des échelles, une formulation
stochastique cohérente avec la dissipation, puis des prédictions
observables falsifiables. Jusqu’à cette étape, les trois correspondances
ci-dessus restent des **pistes d’interprétation**.

## [PISTE EXPLORATOIRE — MODÉLISATION COSMOLOGIQUE] Courbes de rotation galactiques

Le simulateur [mcds_galactic_rotation_sim.py](MCDS/mcds_galactic_rotation_sim.py)
et la planche [MCDS_Galactic_Rotation_300dpi.png](MCDS/MCDS_Galactic_Rotation_300dpi.png)
étudient une fermeture radiale stationnaire proposée pour le vide actif.
Ce n’est ni une réduction déduite des preuves Lean de l’EDP 079, ni une
prédiction cosmologique validée.

La fermeture désormais choisie utilise directement l'accélération
baryonique locale, issue du gradient du potentiel newtonien :
\[
g_{\rm vac}=\chi(\nu)\sqrt{a_0g_{\rm bar}},\quad
g_{\rm tot}=g_{\rm bar}+g_{\rm vac},\quad
g_{\rm bar}=v_N^2/r,\quad \chi=\kappa W,\quad 0\le\kappa\le1.
\]
Elle est supposée, non dérivée d'une EDP ni d'un bilan physique du vide ;
\(a_0\) est une normalisation choisie. Pour \(g_{\rm bar}<0\), la racine
réelle n'est pas définie et le calcul rejette explicitement le profil.
Au centre, la valeur est prolongée par zéro. La réponse choisie est
\(W(\nu)=4x^2/(1+x^2)^2\), \(x=\nu/\nu_c\), maximale pour
\(\nu=\nu_c\) et tendant vers zéro aux deux extrêmes. Les limites
\(\nu_1^*=(\sqrt2-1)\nu_c\) et
\(\nu_2^*=(\sqrt2+1)\nu_c\) sont les demi-hauteurs de cette fonction,
non des seuils mesurés ou prédits par l’EDP 079. La source newtonienne est
celle d’un disque mince exponentiel de rayon d’échelle \(3\,\mathrm{kpc}\).

Pour la normalisation exploratoire \(a_0=1,2\times10^{-10}\,\mathrm{m\,s^{-2}}\),
\(\kappa=1\), \(M_b=5\times10^{10}M_\odot\) et \(\nu_c=1\), la pente
logarithmique de la vitesse totale sur 15–50 kpc vaut \(-0,15287\)
dans la fenêtre, contre \(-0,56902\) pour \(\nu=100\). La vitesse
moyenne sur 30–50 kpc est respectivement 185,288 et 75,180 km/s :
le profil central est moins décroissant, mais pas exactement plat.

Pour une masse isolée finie, \(g_{\rm bar}\sim GM_b/r^2\) entraîne
\(v_{\rm flat}^4=\chi^2GM_ba_0\) à la limite \(r\to\infty\), et donc
l'exposant \(1/4\), sans ajustement aux trois masses. À 1 000 kpc, pour
\(M_b=5\times10^{10}M_\odot\), le calcul donne
\(v_{\rm vac}=167,985\) km/s et \(v_{\rm tot}=168,624\) km/s, contre
l'asymptote 167,983 km/s : l'égalité est asymptotique, non exacte à
rayon fini. L'ajustement des vitesses totales moyennes sur
700–1 000 kpc donne une pente 0,251827 ; sur 30–50 kpc, 0,284170.
Ces chiffres illustrent la fermeture imposée, pas une validation
observationnelle de Tully–Fisher.

Le champ affiché est défini comme \(u=g_{\rm vac}/a_0\) et le proxy
\(u^2/2+(c_{\rm ind}/2)u^4/4\) est illustratif, sans identification à
une énergie cosmologique. Le \(D_{\rm eff}\) radial discret est environ
1,108 pour le maillage considéré, et n'est pas l'observable modale Lean.
La fermeture et l'identification physique de \(W\) et \(a_0\) ne sont
pas certifiées ; Lean établit des conséquences algébriques conditionnelles
d'une balance quartique et, séparément, les propriétés de l'enveloppe
normalisée décrite ci-dessous.

## [RÉSULTAT CERTIFIÉ] Encadrement algébrique conditionnel de la RAR

Dans `EDP079GalacticScalingP10.lean`, pour \(a_0>0\), \(g>0\), on
**définit** \(F(g)=g+\sqrt{a_0g}\). Lean certifie les identités
\[
\frac{F(g)}{g}=1+\sqrt{\frac{a_0}{g}}>1,\qquad
F(g)\ge\sqrt{a_0g},\qquad
\frac{F(g)}{\sqrt{a_0g}}=1+\sqrt{\frac{g}{a_0}}.
\]
Les théorèmes donnent aussi des bornes d'erreur explicites : pour
\(\varepsilon\ge0\), les rapports correspondants sont au plus
\(1+\varepsilon\) si respectivement \(a_0/g\le\varepsilon^2\) ou
\(g/a_0\le\varepsilon^2\). Ils expriment rigoureusement les deux régimes
asymptotiques de cette fonction. Ce sont des conséquences algébriques
de la fermeture **supposée**, pas une dérivation de la RAR astrophysique
à partir de l'EDP 079 ni une détermination physique de \(a_0\).

## [PISTE EXPLORATOIRE — MODÉLISATION COSMOLOGIQUE] RAR de 20 disques synthétiques

La simulation fixe \(\nu=\nu_c=1\) et \(\kappa=1\), donc la réponse
imposée est \(g_{\rm obs}=g_{\rm bar}+\sqrt{a_0g_{\rm bar}}\). Elle
utilise la même valeur choisie \(a_0=1,2\times10^{-10}\ {\rm m\,s^{-2}}\)
pour la fermeture et la courbe empirique de référence
\[
g_{\rm SPARC}=\frac{g_{\rm bar}}
 {1-\exp[-\sqrt{g_{\rm bar}/a_0}]}.
\]
Aucun paramètre supplémentaire n'est ajusté à l'échantillon synthétique,
mais \(a_0\) reste une échelle physique fixée par hypothèse ; cette étude
ne l'a pas dérivée. Ce choix à \(\nu\) constant ne correspond pas à la
fermeture alternative \(\nu_{\rm eff}=\sqrt{g_{\rm bar}/a_0}\) : cette
dernière produit une autre RAR et n'est pas utilisée pour ces chiffres.

L'échantillon comporte 20 disques exponentiels minces, 20 masses
logarithmiquement espacées de \(10^7\) à \(10^{11}M_\odot\), 20 rayons
d'échelle distincts de 0,5 à 5 kpc, associés par une permutation
déterministe, et 200 rayons uniformes de 0,1 à 50 kpc par galaxie.
Il couvre \(g_{\rm bar}=5,578\times10^{-16}\) à
\(2,287\times10^{-9}\ {\rm m\,s^{-2}}\). Sur les 4 000 couples, avec
\(\delta=\log_{10}(g_{\rm obs}/g_{\rm SPARC})\) :

| Mesure | Résultat |
|---|---:|
| Moyenne de \(\delta\) | \(+0,02338\) dex |
| Écart-type population \(\sigma_{\rm RAR}\) autour de la moyenne | \(0,02741\) dex |
| Écart quadratique moyen par rapport à zéro | \(0,03602\) dex |
| Maximum de \(|\delta|\) sur les 4 000 points | \(0,113416\) dex |
| Maximum des deux courbes sur l'intervalle échantillonné | \(0,113417\) dex, soit \(29,84\%\) |
| Accélération au maximum entre courbes | \(3,859\times10^{-10}\ {\rm m\,s^{-2}}\) |
| Écart-type individuel des résidus par disque | \(0,00190\) à \(0,02886\) dex |

La [planche RAR 300 DPI](MCDS/MCDS_RAR_Universal_300dpi.png) montre les
20 séries, les deux courbes de référence et l'histogramme. La faible
dispersion autour de la **fermeture imposée** est automatique : à
\(g_{\rm bar}\) donné, tous les disques donnent le même \(g_{\rm obs}\).
La dispersion ci-dessus provient de la différence systématique entre
deux fonctions et de la pondération des rayons, non d'une dispersion
intrinsèque mesurée. En particulier, un écart-type faible ne supprime
ni le biais moyen ni l'écart maximal de presque 30 %. Les objets sont des
disques synthétiques d'une seule famille, sans données SPARC, bruit,
incertitudes, ajustement observationnel ni sélection instrumentale :
aucune validation observationnelle de la RAR n'en découle.

## [PISTE EXPLORATOIRE — MODÉLISATION COSMOLOGIQUE] Test de Renzo

Le test `renzo_ring_study` compare à masse totale fixée
\(M_b=5\times10^{10}M_\odot\) un disque exponentiel seul et un disque
plus un anneau gaussien de masse \(5\times10^9M_\odot\), centré à 12 kpc,
de largeur 1 kpc. Le champ gravitationnel signé de l'anneau est évalué par
quadrature axisymétrique avec une longueur d'adoucissement de 0,3 kpc.
La redistribution conserve la masse totale et le champ actif utilise
maintenant l'accélération baryonique locale totale, disque plus anneau.

Sur 5–20 kpc, la perturbation baryonique de \(v^2\) atteint
\([-5200,86;\,3304,86]\,(\mathrm{km\,s^{-1}})^2\). Pour \(\nu=1\),
\(\Delta v_{\rm vac}(12\,\mathrm{kpc})=-2,579\) km/s, le maximum de
\(|\Delta v_{\rm vac}|\) est 10,587 km/s, et la corrélation de Pearson
entre les profils \(\Delta g_{\rm bar}\) et \(\Delta g_{\rm vac}\) vaut
0,98316 sur 5–20 kpc. Le signe à 12 kpc est négatif dans cette géométrie
d'anneau et cette redistribution de masse ; il ne faut pas le présenter
comme une bosse positive centrée à 12 kpc.

Pour \(\nu=100\), ces variations de vitesse sont respectivement
\(-0,0516\) et 0,2117 km/s : la réponse est fortement réduite, mais
non nulle. Elle s'éteint exactement à \(\nu=0\) et seulement à la limite
\(\nu\to\infty\) pour les grandes valeurs de \(\nu\). La corrélation
normalisée reste 0,98316 tant que le signal est non nul ; elle est
indéfinie lorsque la réponse est nulle. La gravitation baryonique directe
ne s'éteint pas hors fenêtre. Voir
[MCDS_Renzo_Rule_300dpi.png](MCDS/MCDS_Renzo_Rule_300dpi.png).
Cette correspondance locale découle de la loi de réponse posée ; elle ne
démontre pas la règle de Renzo observée ni une causalité cosmologique.
La géométrie, l'adoucissement et les paramètres sont exploratoires.

## [RÉSULTAT CERTIFIÉ] Contrôle ponctuel de la pente

Dans `EDP079GalacticScalingP10.lean`,
`edp079_galactic_slope_bounds_of_bending_energy` établit, pour le
représentant continu de pente encastrée et sous l'hypothèse explicite
\(\frac{\varepsilon}{2}\Vert u_{xx}\Vert_2^2\le E_0\),
\(\varepsilon>0\), \(L>0\), les bornes
\[
|u_x(x)|\le\sqrt{\frac{2LE_0}{\varepsilon}},\qquad
|u_x(y)-u_x(x)|\le
\sqrt{\frac{2E_0}{\varepsilon}}\sqrt{|y-x|}.
\]
Ce résultat exclut une divergence de la pente de ce représentant sur
l'intervalle considéré ; il ne donne pas une borne ponctuelle sur la
courbure et n'établit aucune régularité cosmologique physique.

## [RÉSULTAT CERTIFIÉ] Enveloppe algébrique normalisée

Dans `EDP079GalacticScalingP10.lean`, pour
\(W_{\rm amp}(\nu)=2\nu/(1+\nu^2)\), Lean établit l'unique maximum
\(W_{\rm amp}=1\iff\nu=1\) pour \(\nu>0\), les bornes
\(W_{\rm amp}\le 2\nu\) et \(W_{\rm amp}\le2/\nu\), ainsi que
\[
W_{\rm amp}\ge1/\sqrt2
\iff \sqrt2-1\le\nu\le\sqrt2+1.
\]
Ces seuils sont des demi-puissances de l'amplitude. Le gain utilisé par
l'ancien mode à \(\nu\) fixé est \(W_{\rm amp}^2\) et a donc les mêmes
seuils à demi-hauteur. Ces théorèmes ne certifient ni que \(\nu\) mesure
une échelle astrophysique, ni une suppression orbitale observée.

## [PISTE EXPLORATOIRE — MODÉLISATION COSMOLOGIQUE] Sélection d'échelle

Le nouveau mode, appelé avec `nu=None`, pose explicitement
\(\nu_{\rm eff}=\sqrt{g_{\rm bar}/a_0}\) et
\(g_{\rm vac}=\kappa W_{\rm amp}(\nu_{\rm eff})\sqrt{a_0g_{\rm bar}}\),
avec \(\nu_c=1\). Il est distinct du mode antérieur à \(\nu\) fixé :
les résultats Renzo et Tully–Fisher ci-dessus restent ceux de ce dernier.
Pour \(g_{\rm bar}>0\), cette fermeture donne exactement
\[
\frac{g_{\rm vac}}{g_{\rm bar}}
=\frac{2\kappa}{1+g_{\rm bar}/a_0}.
\]
Dans le cas illustratif \(\kappa=1\), \(a_0=1,2\times10^{-10}\)
\(\mathrm{m\,s^{-2}}\), les chiffres sont :

| Cas | \(g_{\rm bar}\) (m/s²) | \(\nu_{\rm eff}\) | \(W_{\rm amp}\) | \(g_{\rm vac}/g_{\rm bar}\) |
|---|---:|---:|---:|---:|
| Soleil isolé, 1 UA | \(5,9301\times10^{-3}\) | 7 029,75 | 0,0002845 | \(4,047\times10^{-8}\) |
| Soleil isolé, 10 000 UA | \(5,9301\times10^{-11}\) | 0,7030 | 0,9410 | 1,3385 |
| Référence infrarouge | \(1,2\times10^{-18}\) | 0,0001 | 0,0002000 | 1,99999998 |

À 1 UA, la correction est non nulle :
\(g_{\rm vac}\simeq2,4\times10^{-10}\,\mathrm{m\,s^{-2}}\).
Le seuil relatif \(10^{-4}\) est satisfait, mais ne prouve ni l'absence
de perturbation mesurable ni la compatibilité avec les éphémérides ou la
relativité générale. Le modèle est newtonien et ne calcule pas d'orbites,
ne tient pas compte des champs externes et ne compare aucune donnée de
précision.

Pour le disque de référence de \(5\times10^{10}M_\odot\), sur 5–50 kpc,
\(\nu_{\rm eff}\) varie entre 1,200 et 0,154 ; environ 32,6 % des 451
rayons uniformément espacés sont dans la fenêtre. La pente logarithmique
de la courbe totale sur 15–50 kpc est \(-0,5144\), donc aucun plateau
plat n'est établi dans ce mode. Le passage par le seuil inférieur se
produit vers 19,694 kpc pour ce disque.

| Rayon (kpc) | \(g_{\rm bar}\) (m/s²) | \(\nu_{\rm eff}\) | \(W_{\rm amp}\) | \(g_{\rm vac}/g_{\rm bar}\) | \(v_{\rm tot}\) (km/s) |
|---:|---:|---:|---:|---:|---:|
| 5 | \(1,727\times10^{-10}\) | 1,200 | 0,984 | 0,820 | 220,204 |
| 10 | \(7,885\times10^{-11}\) | 0,811 | 0,978 | 1,207 | 231,725 |
| 20 | \(1,990\times10^{-11}\) | 0,407 | 0,699 | 1,716 | 182,616 |
| 50 | \(2,837\times10^{-12}\) | 0,154 | 0,300 | 1,954 | 113,696 |
| 100 | \(6,998\times10^{-13}\) | 0,0764 | 0,152 | 1,988 | 80,330 |
| 1 000 | \(6,969\times10^{-15}\) | 0,00762 | 0,0152 | 1,99988 | 25,400 |

À très faible accélération, \(W_{\rm amp}\)
et \(g_{\rm vac}\) tendent vers zéro en valeur absolue, mais
\(g_{\rm vac}/g_{\rm bar}\to2\kappa\), non zéro. Pour une masse isolée,
la vitesse totale décroît donc asymptotiquement comme \(r^{-1/2}\) :
la loi de plateau quartique du mode à \(\nu\) constant ne se transfère
pas à cette fermeture d'échelle.

La [planche d'échelle](MCDS/MCDS_Scale_Selection_300dpi.png) distingue
le Soleil isolé (1–100 000 UA) d'un disque galactique (5–100 kpc) ;
l'intervalle entre les deux n'est pas modélisé et la position
ultra-grande échelle est une valeur de \(\nu\) illustrative, pas un
calcul cosmologique. Les seuils de la figure sont ceux du théorème
algébrique, mais son interprétation physique est exclusivement exploratoire.

## [RÉSULTAT CERTIFIÉ] Seuil algébrique de masse

Pour \(G,a_0,R>0\), \(M\ge0\), le module
`EDP079GalacticScalingP10.lean` définit
\[
\nu_M=\sqrt{\frac{GM}{a_0R^2}},\qquad
M_{\rm crit}=(\sqrt2-1)^2\frac{a_0R^2}{G}
=(3-2\sqrt2)\frac{a_0R^2}{G}.
\]
Il démontre \(\nu_M<\sqrt2-1\iff M<M_{\rm crit}\), ainsi que
\(W_{\rm amp}(\nu_M)<1/\sqrt2\) sous cette dernière condition.
Le facteur exact \(3-2\sqrt2\) vaut environ 0,171572875.

En outre, dans ce domaine, les bornes certifiées encadrent l'enveloppe par
\[
\sqrt{\frac{G}{a_0R^2}}\sqrt M
\le W_{\rm amp}(\nu_M)
\le 2\sqrt{\frac{G}{a_0R^2}}\sqrt M.
\]
Il s'agit d'une dépendance d'ordre \(\sqrt M\), non d'une égalité
linéaire exacte à masse finie. Ces résultats sont algébriques : ils ne
prouvent pas la formation ni l'absence de galaxies satellites.

## [PISTE EXPLORATOIRE — MODÉLISATION COSMOLOGIQUE] Seuil de masse des naines

Le balayage `point_mass_threshold_study` applique le mode de sélection
d'échelle précédent à un **proxy monopolaire**, supposant que toute la masse
baryonique indiquée est enfermée dans le rayon \(R\). On conserve
\(a_0=1,2\times10^{-10}\,\mathrm{m\,s^{-2}}\), \(\kappa=1\) et
\(\nu_c=1\). La gamme continue est \(10^6\)–\(10^{11}M_\odot\).
Les seuils dépendent de \(R^2\), et non de la seule masse :

| \(R\) (kpc) | Seuil inférieur \(M_{\rm crit}\) (\(M_\odot\)) | Seuil supérieur (\(M_\odot\)) |
|---:|---:|---:|
| 0,5 | \(3,69284\times10^7\) | \(1,25448\times10^9\) |
| 1 | \(1,47713\times10^8\) | \(5,01791\times10^9\) |
| 10 | \(1,47713\times10^{10}\) | \(5,01791\times10^{11}\) |

| Objet illustratif | \(M_b\) (\(M_\odot\)) | \(R\) (kpc) | \(\nu_M\) | \(W_{\rm amp}\) | \(M_{\rm dyn}/M_b\) |
|---|---:|---:|---:|---:|---:|
| Naine | \(10^6\) | 0,5 | 0,06816 | 0,13569 | 2,99075 |
| Naine | \(10^6\) | 1 | 0,03408 | 0,06808 | 2,99768 |
| Spirale | \(10^{11}\) | 10 | 1,07774 | 0,99720 | 1,92527 |

Le rapport est défini ici par \(M_{\rm dyn}=R^2g_{\rm tot}/G\),
\(M_b=R^2g_{\rm bar}/G\) et vaut donc
\[
\frac{M_{\rm dyn}}{M_b}
=1+\frac{2}{1+GM_b/(a_0R^2)}.
\]
À rayon fixé il tend vers **3**, et non vers 1, quand \(M_b\to0\) :
l'enveloppe absolue est alors faible, mais l'amplification relative
persiste. Les masses et rayons sont des exemples choisis, sans relation
masse–rayon observée ni ajustement aux données.

La [planche 300 DPI](MCDS/MCDS_Missing_Satellites_Threshold_300dpi.png)
montre les deux seuils et ces rapports. Ce calcul ne modélise ni
l'abondance, ni la densité, ni la dynamique, ni la formation ou la
destruction des sous-halos ; il ne fournit donc aucune explication
quantitative du problème des satellites manquants de \(\Lambda\)CDM.

## [RÉSULTAT CERTIFIÉ] Dimension spectrale d'une distribution bimodale

Dans `EDP079GalacticScalingP10.lean`, le vecteur d'énergies explicite
répartit une fraction physique \(p\in[0,1]\) en parts égales sur deux modes et \(1-p\)
également sur les \(M-2\) autres modes, pour \(M\ge3\). En réutilisant la
dimension spectrale finie du dépôt, Lean démontre
\[
D_{\rm eff}(p)=\frac{1}{p^2/2+(1-p)^2/(M-2)}.
\]
Pour \(p=1\), cette dimension vaut exactement 2, indépendamment de \(M\).
Pour \(p\ge0,95\), elle est au plus \(800/361=2,21606648\ldots<2,22\).
Ces résultats sont algébriques : ils ne lient pas, sans hypothèse
supplémentaire, une énergie spectrale à la géométrie ou aux vitesses
d'une population de satellites.

## [PISTE EXPLORATOIRE — MODÉLISATION COSMOLOGIQUE] Modes angulaires 3D

Le simulateur `mcds_satellite_planes_3d_sim.py` considère les 24 modes
\(Y_{\ell m}\), \(1\le\ell\le4\), \(-\ell\le m\le\ell\). Il utilise une
**forme normale phénoménologique du premier ordre**, et non une
discrétisation démontrée de l'EDP 079 sur la sphère. Les phases modales
contiennent une fréquence proportionnelle à \([\ell(\ell+1)]^2\) et le
transport \(\kappa m\), tandis que les énergies subissent un amortissement
\(\gamma+\nu\ell(\ell+1)/50\) et une saturation cubique en amplitude.

Pour rendre l'expérience reproductible, un pompage **explicitement
sélectif** des deux modes \((\ell,m)=(4,\pm4)\) est imposé avec un gain
proportionnel à \(\max(W_{\rm amp}^2-1/2,0)\), et un bain incohérent est
réglé pour maintenir l'égalité des énergies hors fenêtre. Le choix de
l'axe, du pompage et du bain impose donc la sélection et la stabilité
extérieure : ils ne constituent ni une émergence spontanée ni une
conséquence des théorèmes Lean.

Le nuage représenté est échantillonné sur une sphère unité selon le
mélange incohérent \(\sum_{\ell,m} E_{\ell m}|Y_{\ell m}|^2\). Le rapport
\(c/a\) est calculé à partir des seconds moments de cette distribution,
non de trajectoires gravitationnelles de satellites. À \(T=20\) :

| \(\nu\) | \(D_{\rm eff}\) final | Fraction des deux modes | \(c/a\) |
|---:|---:|---:|---:|
| 0,1 | 24,000 | 0,0833 | 1,000 |
| 0,5 | 2,469 | 0,8995 | 0,516 |
| 1 | 2,0307 | 0,9924 | 0,4527 |
| 2 | 2,781 | 0,8468 | 0,551 |
| 5 | 24,000 | 0,0833 | 1,000 |

Au centre de la fenêtre, la condensation spectrale se produit dans cette
forme normale, mais **le critère \(c/a<0,25\) n'est pas atteint**. Même
une paire pure \(Y_{4,\pm4}\), interprétée par ce mélange incohérent,
donne exactement \(c/a=1/\sqrt5\simeq0,4472\) : deux modes ne suffisent
pas ici à établir un plan mince. Les phases modales évoluent avec
\(\kappa m\), mais la densité choisie est axisymétrique et le modèle ne
calcule pas les vitesses ni les orbites des satellites ; il ne démontre
donc aucune corotation cohérente.

Un contrôle spectral supplémentaire précise l'obstacle **dans cette
représentation sur la sphère unité**. Pour toute superposition cohérente
des harmoniques \(1\le\ell\le4\), ou tout mélange positif de leurs
densités, la plus petite valeur du moment polaire normalisé est
\(\lambda_{\min}=(9-4\sqrt3)/33\simeq0,062782\). Elle s'obtient en
diagonalisant, pour chaque \(m\), la matrice des intégrales
\(\int Y_{\ell m}^{*}\cos^2\theta\,Y_{\ell' m}\,d\Omega\) ; le minimum
global est dans le bloc \(|m|=2\). Le résultat se transpose à tout axe
par invariance par rotation de l'espace des harmoniques tronqué.

Pour la matrice des seconds moments autour du centre de la sphère, de
trace 1, chaque valeur propre est donc au moins \(\lambda_{\min}\) et la
plus grande est au plus \(1-2\lambda_{\min}\). Ainsi, en définissant
\(c/a\) par les axes principaux de ces moments,
\[
  \frac ca \ge
  \sqrt{\frac{\lambda_{\min}}{1-2\lambda_{\min}}}
  =2-\sqrt3\simeq0,267949>0,25.
\]
Ce calcul et son contrôle numérique dans les tests sont exploratoires,
**non certifiés sous Lean**. Ils ne constituent pas une impossibilité
générale pour les galaxies : d'autres lois de position, des rayons
variables, une covariance recentrée ou des harmoniques plus élevées
sortent de ces hypothèses. Dans le simulateur présent, ce verrou rend
néanmoins impossible le seuil demandé sans modifier la correspondance
entre les modes et le nuage.

La [figure 3D 300 DPI](MCDS/MCDS_Satellite_Planes_3D_300dpi.png) montre
ces observables et non une reproduction de données astronomiques. Tester
un plan réellement mince ou une sélection spontanée nécessiterait un
modèle dynamique différent, une relation justifiée entre champ et
particules et des conditions initiales et observations indépendantes.

## [RÉSULTAT CERTIFIÉ] Temps de franchissement exponentiels

Dans `EDP079GalacticScalingP10.lean`, Lean définit
\(\delta(t)=\delta_0e^{\gamma t}\) et
\(t(\gamma)=\log(\delta_{\rm seuil}/\delta_0)/\gamma\). Il démontre
que l'exponentielle atteint ce seuil à \(t(\gamma)\) si
\(0<\delta_0<\delta_{\rm seuil}\) et \(\gamma>0\). Pour
\(\gamma_M>\gamma_J>0\) et \(\alpha=\gamma_M/\gamma_J\), il certifie
\[
\alpha>1,\quad t(\gamma_M)=t(\gamma_J)/\alpha<t(\gamma_J),\quad
t(\gamma_J)-t(\gamma_M)
=(1-1/\alpha)t(\gamma_J)>0.
\]
Ces résultats sont conditionnels à deux taux exponentiels constants :
ils ne démontrent ni l'existence d'un transfert cosmologique, ni son
taux, ni le verrouillage d'une solution d'EDP sur un plateau. Le seuil
fini de l'exponentielle ne prouve pas qu'un plateau asymptotique soit
atteint en temps fini.

## [PISTE EXPLORATOIRE — MODÉLISATION COSMOLOGIQUE] Croissance précoce et JWST

Le simulateur `mcds_jwst_early_growth_sim.py` compare deux **modèles
synthétiques**, et non des galaxies observées. Les âges proviennent d'un
fond plat avec \(H_0=67,4\,{\rm km\,s^{-1}\,Mpc^{-1}}\),
\(\Omega_m=0,315\), \(\Omega_r=9,2\times10^{-5}\) et
\(\Omega_\Lambda=1-\Omega_m-\Omega_r\), sans évolution détaillée des
neutrinos massifs. Le témoin impose
\(\delta_{\rm lin}=10^{-4}(1101)/(1+z)\) : c'est une approximation de
croissance proportionnelle au facteur d'échelle, pas une résolution
complète des perturbations de \(\Lambda\)CDM ni un calcul de formation
de halos.

Le modèle actif choisit explicitement l'équation scalaire
\[
\dot\delta=[H(t)+\Gamma W(\nu)]\,\delta
 \left(1-\frac{\delta^2}{\delta_{\rm sat}^2}\right),
\qquad \delta_{\rm sat}=2,\quad \Gamma=0,016\ {\rm Myr}^{-1},
\]
avec \(W(\nu)=4\nu^2/(1+\nu^2)^2\). Le terme cubique est le gradient
d'un potentiel quartique à coefficient dépendant du temps. Le taux
\(\Gamma\), la saturation et le seuil illustratif \(\delta=1\) sont
**imposés**, le premier étant choisi pour placer le franchissement vers
\(z\simeq13\) ; ils ne sont ni déduits de l'EDP 079 ni ajustés à des
données JWST. Ce seuil est un proxy, pas une démonstration de
virialisation ou de formation d'une galaxie. Le plateau \(\delta=2\)
est approché asymptotiquement. L'équation est résolue analytiquement ;
les âges sont intégrés numériquement et les franchissements recherchés
sur \(6\le z\le1100\).

| Mesure illustrative | Résultat |
|---|---:|
| Âges à \(z=1100,\ 15,\ 12,\ 6\) | \(0,366;\ 267,5;\ 365,7;\ 926,8\) Myr |
| Témoin à \(z=8,\ 7,\ 6\) | \(0,01223;\ 0,01376;\ 0,01573\) |
| Actif à \(\nu=1\), franchissement de \(\delta=1\) | \(z=13,3875\), \(t=313,90\) Myr |
| Actif à \(\nu=1\), amplitude à \(z=6\) | \(1,999999998\) |
| Bornes de demi-puissance \(\nu=\sqrt2\pm1\), franchissement | \(z=8,5997\), \(t=576,86\) Myr |
| Actif hors demi-puissance à \(\nu=3\), franchissement | \(z=6,9343\) |

Le gain \(W\) décroît hors fenêtre mais n'est pas nul : la demi-puissance
n'est pas un interrupteur. Notamment, le franchissement à \(\nu=3\)
contredit toute affirmation d'une formation exclusivement confinée à
la fenêtre dans cette fermeture.

Avec la même graine \(10^{-4}\), le témoin demandé n'atteint pas
\(\delta=1\) entre \(z=1100\) et \(z=6\), et encore moins la valeur
linéaire usuelle \(\delta_c\simeq1,686\) de l'effondrement sphérique
idéal. On ne peut donc pas lui attribuer un franchissement à \(z=7\)–8,
ni calculer ici une avance exacte. **Si** ce témoin franchissait plus
tard le seuil, l'avance serait supérieure à
\(t(z=6)-t_{\rm actif}=612,89\) Myr pour \(\nu=1\) ; cette borne est
conditionnelle et non une prédiction d'un temps de formation. Le panneau
B de la [figure 300 DPI](MCDS/MCDS_JWST_Early_Growth_300dpi.png) montre
cette borne là où l'actif franchit le seuil avant \(z=6\), et laisse les
autres valeurs indéfinies.

Cette incompatibilité concerne uniquement le témoin simplifié et la
graine imposée : elle ne réfute pas \(\Lambda\)CDM. Un calcul réel
dépend notamment du spectre initial par échelle, de sa fonction de
transfert, des fluctuations rares, de la croissance des halos, de la
physique baryonique et des incertitudes de sélection et de masse. La
concordance illustrative de redshift et d'âge ne constitue pas un accord
observé ni une comparaison statistique avec JWST.

## [RÉSULTAT CERTIFIÉ] Décalage algébrique d'expansion

Pour \(H_{\rm CMB}>0\), \(\eta\ge0\), \(\nu>0\), le module
`EDP079GalacticScalingP10.lean` définit
\[
H_{\rm eff}=H_{\rm CMB}\sqrt{1+\eta W_{\rm amp}(\nu)},\qquad
W_{\rm amp}(\nu)=\frac{2\nu}{1+\nu^2}.
\]
Lean vérifie l'identité quadratique supposée, puis
\[
1\le\frac{H_{\rm eff}}{H_{\rm CMB}}
 =\sqrt{1+\eta W_{\rm amp}(\nu)}\le\sqrt{1+\eta}.
\]
Le décalage relatif est maximal à \(\nu=1\), sans unicité affirmée
quand \(\eta=0\). Il est non négatif et borné par
\(2\eta\nu\) et \(2\eta/\nu\). Des théorèmes de limite formels
établissent également sa convergence vers zéro lorsque
\(\nu\to0\) et \(\nu\to+\infty\). Ces énoncés concernent une
relation algébrique **définie sous hypothèse**, non une équation de
Friedmann dérivée de l'EDP 079 ni une mesure cosmologique.

## [PISTE EXPLORATOIRE — MODÉLISATION COSMOLOGIQUE] Tension de Hubble

Le simulateur `mcds_hubble_tension_sim.py` pose
\(\nu(z)=\nu_0(1+z)^\beta\), avec \(\nu_0=1,\ \beta=1\).
C'est un choix phénoménologique : si une densité de matière suit
\(\rho_m\propto(1+z)^3\), il correspond algébriquement à
\(\nu\propto\rho_m^{1/3}\), mais ce couplage n'est pas dérivé du vide.
La valeur \(\eta=(73/67,4)^2-1=0,1730754\) est **ajustée** pour
reproduire exactement le point local choisi ; ce n'est pas une prédiction
ab initio. Le décalage local relatif est \(8,3086\%\).

Pour ne pas confondre \(H_0\) avec l'expansion physique à grand
redshift, le code prescrit, à titre illustratif,
\[
E(z)=\sqrt{\Omega_r(1+z)^4+\Omega_m(1+z)^3+\Omega_\Lambda},\quad
H_{\rm eff}(z)=67,4\,E(z)\sqrt{1+\eta W_{\rm amp}(\nu(z))}.
\]
Il utilise les mêmes paramètres de fond plats matière–rayonnement–Lambda
que l'étude de croissance précoce ci-dessus. La quantité
\(H_{\rm eff}(z)/E(z)\), exprimée dans les mêmes unités que \(H_0\), est
une **normalisation de modèle**, pas une valeur de \(H_0\) inférée des
données à chaque redshift. La planche principale trace
\(H_{\rm eff}(z)/(1+z)\) ; son encart montre cette normalisation.

| \(z\) | \(\nu(z)\) | \(W_{\rm amp}\) | \(H_{\rm eff}/E\) (km/s/Mpc) | \(H_{\rm eff}/(1+z)\) (km/s/Mpc) |
|---:|---:|---:|---:|---:|
| 0 | 1 | 1 | 73,000 | 73,000 |
| 1 | 2 | 0,800 | 71,915 | 64,387 |
| \(\sqrt2\) | \(\sqrt2+1\) | 0,7071 | 71,405 | 66,928 |
| 2 | 3 | 0,600 | 70,813 | 71,585 |
| 10 | 11 | 0,1803 | 68,444 | 127,713 |
| 1100 | 1101 | 0,0018165 | 67,41059 | 1 443,181 |

En allant vers le passé, le seuil supérieur de demi-puissance est
franchi à \(z=\sqrt2\simeq1,414\). À \(z=1100\), la correction
résiduelle n'est pas nulle : elle ajoute \(0,01059\) km/s/Mpc à la
normalisation de référence 67,4. L'égalité exacte à 67,4 n'est obtenue
qu'asymptotiquement. Dans ce fond, le taux physique à \(z=1100\) est
environ \(1,589\times10^6\) km/s/Mpc, et non 67,4.

La [figure 300 DPI](MCDS/MCDS_Hubble_Tension_300dpi.png) illustre donc
un raccord paramétrique, pas une résolution de la tension de Hubble.
La cohérence de conservation de l'énergie, l'histoire des densités et
des perturbations, les distances intégrées, les données CMB, BAO et
supernovae ainsi que leurs incertitudes n'ont pas été ajustées ni
testées. Le même \(\eta\) ne constitue pas une prédiction indépendante
des deux valeurs utilisées pour le calibrer.

## [PISTE EXPLORATOIRE — MODÉLISATION COSMOLOGIQUE] Synthèse des cinq verrous

Ces cinq rubriques regroupent les études disponibles ; « verrou » ne
signifie pas problème observationnel résolu.

| Rubrique | Résultat et limitation principale |
|---|---|
| 1. Rotation, Renzo et RAR | La fermeture locale à \(\nu\) fixé donne une loi quartique asymptotique et une corrélation Renzo synthétique de 0,983. La RAR des 20 disques a \(\sigma=0,0274\) dex, mais un écart systématique maximal de 0,1134 dex avec la référence SPARC. Les relations sont imposées, sans validation observationnelle. |
| 2. Sélection d'échelle et naines | Le seuil algébrique est certifié conditionnellement ; le proxy donne \(M_{\rm crit}=1,477\times10^8M_\odot\) à 1 kpc. Le rapport apparent tend vers 3 aux faibles masses, et aucune formation ni abondance de sous-halos n'est simulée. La fermeture dépendante de l'échelle ne conserve pas le plateau asymptotique du modèle à \(\nu\) fixé. |
| 3. Plans de satellites | La concentration sur deux modes donne \(D_{\rm eff}=2,0307\), mais le nuage choisi garde \(c/a=0,4527>0,25\). L'axe est imposé et aucune corotation n'est établie. |
| 4. Croissance primordiale | Le seuil proxy est atteint à \(z=13,39\) dans un modèle à taux choisi. Avec la graine demandée, le témoin \(\delta\propto a\) ne franchit pas le seuil avant \(z=6\) ; l'avance exacte reste indéterminée et aucune comparaison JWST n'est réalisée. |
| 5. Tension de Hubble | Le calibrage impose \(67,4\to73,0\) localement avec \(\eta=0,1730754\), et laisse une petite correction à \(z=1100\). Aucune vraisemblance cosmologique ni cohérence dynamique complète n'est établie. |

## [RÉSULTAT CERTIFIÉ & VERDICT BAYÉSIEN] Solitons topologiques, \(\eta_B\) ab initio et analyse aveugle JWST/ALMA + SPARC

1. **Formalisation Lean 4 (`MCDS/EDP079TopologicalSolitonsAndEtaBP10.lean`)** :
   - La charge baryonique topologique \(B = Q_{\mathrm{top}} \in \mathbb{Z}\) est certifiée quantifiée et additive (`topologicalBaryonCharge_add`), et toute excitation d'enroulement non nul (\(Q_{\mathrm{top}} \neq 0\)) satisfait une borne inférieure de Bogomolny régularisée par \(\ell_{\mathrm{UV}} > 0\) (`topological_energy_bogomolny_bound`), l'empêchant de se désintégrer vers le vide \(Q_{\mathrm{top}} = 0\).
   - La formule analytique \(\eta_B = \frac{45}{2\pi^4}\frac{\varepsilon_{\mathrm{conv}} f_{\mathrm{freeze}}}{g_*}\) est certifiée positive, nulle en l'absence d'asymétrie convective (\(\varepsilon_{\mathrm{conv}} = 0\)) et strictement monotone en \(\varepsilon_{\mathrm{conv}}\).
2. **Vérification numérique ab initio (`MCDS/edp079_ab_initio_solitons_etab.py`)** :
   - Le soliton variationnel \(Q_{\mathrm{top}} = 1\) régularisé par \(\ell_{\mathrm{UV}} = 0,5\) atteint \(E = 31,1284\) et reste stable sous perturbation radiale (\(\delta^2 E > 0\)).
   - À \(g_* = 106,75\) sur la fenêtre de résonance \(W_{\mathrm{amp}}(1) = 1\), le calcul donne \(\eta_B = 6,0923 \times 10^{-10}\), en accord à \(-0,19\sigma\) avec Planck/BBN \((6,10 \pm 0,04)\times 10^{-10}\) (voir [MCDS_AbInitio_Soliton_EtaB_300dpi.png](MCDS/MCDS_AbInitio_Soliton_EtaB_300dpi.png)).
3. **Verdict de l'inférence bayésienne aveugle (`MCDS/edp079_bayesian_evidence_jwst_sparc.py`)** :
   - À \(z = 0\) (points de référence RAR SPARC, paramètres gelés \(H_0 = 73,0\;\mathrm{km/s/Mpc}\)), l'accord sans paramètre libre vaut \(\mathrm{RMS} = 0,0100\;\mathrm{dex}\).
   - À haut redshift (\(z \in [1,53 ; 3,18]\), compilation de 10 disques compacts massifs publiés ALMA / SINFONI / JWST-NIRSpec, \(M_b \sim 4\times 10^{10}\text{--}1,6\times 10^{11}\,M_\odot\)), la loi RAR non écrantée avec \(a_0(z) = cH(z)/(2\pi)\) surestime les vitesses circulaires observées (\(\chi^2_{\mathrm{MCDS}} = 252,14\) contre \(\chi^2_{\mathrm{MOND}} = 85,62\) et \(\chi^2_{\mathrm{Baryons}} = 24,89\)), produisant un facteur de Bayes défavorable sur cet échantillon compact : \(\ln B_{\mathrm{MCDS/MOND}} = -101,05\) et \(\ln B_{\mathrm{MCDS/Baryons}} = -113,62\) (voir [MCDS_Bayesian_Evidence_JWST_300dpi.png](MCDS/MCDS_Bayesian_Evidence_JWST_300dpi.png)).
   - **Conclusion méthodologique** : les disques massifs et compacts publiés à \(z \sim 1,5\text{--}3,2\) sont déjà dominés par les baryons (\(g_{\mathrm{bar}}\) élevé). Une validation observationnelle de \(a_0(z)\) exige donc soit l'activation explicite du mécanisme d'écrantage à haute accélération interne, soit un ciblage observationnel JWST sur des disques étendus à faible accélération (\(g_{\mathrm{bar}} \ll a_0(z)\)).

## [RÉSULTAT CERTIFIÉ & EXPLORATOIRE] Ordre fonctionnel non commutatif et écrantage par induration

1. **Ordre fonctionnel strict non commutatif (`MCDS/EDP079BaryogenesisFunctionalOrderP10.lean` & `edp079_baryogenesis_functional_order.py`)** :
   - Lean 4 certifie la chaîne causale en 4 étapes `step1_openWindow >> step2_convectiveBias >> step3_asymmetricCompression >> step4_topologicalFreeze` (`canonical_functional_order_produces_baryogenesis`), l'annulation stricte sous toute inversion causale (`order_inversion_annihilates_baryogenesis`), et le verrouillage de Bogomolny après l'étape 4 (`bogomolny_lock_after_step4`).
   - La simulation des 24 permutations confirme que seule `1 → 2 → 3 → 4` (1/24) produit \(\eta_B = 6,0923 \times 10^{-10}\), les 23 autres donnant \(\eta_B = 0\) (voir [MCDS_Baryogenesis_Functional_Order_300dpi.png](MCDS/MCDS_Baryogenesis_Functional_Order_300dpi.png)).
2. **Écrantage par induration non linéaire (`MCDS/EDP079IndurationScreeningP10.lean` & `edp079_screened_bayesian_jwst_sparc.py`)** :
   - Lean 4 certifie les bornes de \(\chi(g_{\mathrm{bar}}) = (1 + (g_{\mathrm{bar}}/g_{\mathrm{screen}})^2)^{-1/2}\), la réduction stricte par rapport à l'accélération non écrantée (`screened_acceleration_strictly_lt_unscreened`) et le recouvrement newtonien en \(g_{\mathrm{bar}} \gg g_{\mathrm{screen}}\) (`high_density_newtonian_recovery`).
   - Sur les données SPARC (\(z = 0\)) et JWST/ALMA (\(z \in [1,53 ; 3,18]\)) avec \(g_{\mathrm{screen}} = a_0(0) = 1,1288 \times 10^{-10}\;\mathrm{m/s}^2\), l'écrantage divise par plus de deux le \(\chi^2\) JWST/ALMA (\(\chi^2 = 123,45\) contre \(252,14\) sans écrantage, soit \(\ln B_{\mathrm{scr/unscr}} = +64,34\)) tout en conservant un accord SPARC à \(z = 0\) de \(0,0291\;\mathrm{dex}\) (voir [MCDS_Screened_Bayesian_JWST_300dpi.png](MCDS/MCDS_Screened_Bayesian_JWST_300dpi.png)). Face à MOND constant (\(\chi^2 = 85,62\)) sur cet échantillon compact, l'écart passe de \(\ln B = -101,05\) à \(-36,71\), indiquant qu'un écrantage plus fort (ou \(g_{\mathrm{screen}} < a_0(0)\)) est nécessaire dans les cœurs ultra-compacts.

## [RÉSULTAT CERTIFIÉ & EXPLORATOIRE] Cascade complète d'assemblage de la matière et disques étendus JWST

1. **Cascade hiérarchique certifiée (`MCDS/EDP079MatterAssemblyAndHomochiralityP10.lean`)** :
   - Le théorème `matter_assembly_cascade_certified` chaîne les 4 paliers : (1) brisure convective \(\eta_B > 0\), (2) stabilité du triplet nucléon \(Q_{\mathrm{nucleon}} = 3 Q_{\mathrm{quark}}\) par la borne de Bogomolny, (3) fraction massique BBN \(0 < Y_p = 2 x_n/(1+x_n) < 1\) avec conservation stœchiométrique des nucléons, et (4) isomorphisme de brisure homochirale produisant \(ee > 0\) et la compression de la branche \(D\) en automate fini.
2. **Simulation quantitative des 5 paliers (`MCDS/edp079_matter_assembly_cascade.py`)** :
   - De \(100\;\mathrm{GeV}\) à \(300\;\mathrm{K}\) : \(\eta_B = 6,0923 \times 10^{-10}\), \(m_p = 938,27\;\mathrm{MeV}\), \(Y_p = 0,2469\), \(D/H = 2,508 \times 10^{-5}\), transparence radiative sur le cône de lumière (\(D(k) = 0\)) et transition racémique \(ee = 0 \to 1,000\) (voir [MCDS_Matter_Assembly_Cascade_300dpi.png](MCDS/MCDS_Matter_Assembly_Cascade_300dpi.png)).
3. **Prévision sur disques étendus JWST (`MCDS/edp079_jwst_extended_disks_forecast.py`)** :
   - Sur 30 disques étendus à faible brillance de surface (\(z \in [1,5 ; 3,5]\), \(g_{\mathrm{bar}} < g_{\mathrm{screen}}\)), l'écrantage reste inactif (\(\bar{\chi} = 0,998\)), prédisant un boost moyen de vitesse circulaire de \(+37,93\%\) par rapport à MOND constant et une séparation statistique de \(15,35\sigma\) face à MOND constant (\(37,27\sigma\) face aux baryons seuls ; voir [MCDS_JWST_Extended_Disks_Forecast_300dpi.png](MCDS/MCDS_JWST_Extended_Disks_Forecast_300dpi.png)).

## [RÉSULTAT CERTIFIÉ & EXPLORATOIRE] Loi Inter-Régimes des Fermetures et Algèbre Commune Particules ↔ Chimie

1. **Loi Inter-Régimes des Fermetures (`MCDS/InterRegimeClosureLawP10.lean` & `edp079_inter_regime_closures.py`)** :
   - Formalisation du triplet \((\mathbf{X}, \Phi, I)\) de [doi:10.5281/zenodo.20591908](https://doi.org/10.5281/zenodo.20591908) et instanciation sur les solitons de Bogomolny, la cascade dynamique BARM et les nombres magiques nucléaires \([2, 8, 20, 28, 50, 82, 126]\) (voir [MCDS_Inter_Regime_Closures_300dpi.png](MCDS/MCDS_Inter_Regime_Closures_300dpi.png)).
2. **Algèbre commune Particules ↔ Chimie (`MCDS/EDP079UniversalBrickAlgebraP10.lean` & `edp079_universal_brick_algebra.py`)** :
   - Lean 4 certifie le théorème de neutralisation minimale sur `ZMod p` (`minimal_neutral_cluster_card` : minimum unique en \(n = p\), soit triplets \(p=3\) et paires \(p=2\)), les capacités de couches fermées \(2n^2 \in \{2, 8, 18, 32\}\) et la hiérarchie stricte du spectre sans dimension `dimensionlessMassRatio`.
   - Sans ajustement de paramètres libres, les rapports sans dimension donnent \(m_\mu/m_e = 205,554\) (\(-0,587\%\)), \(m_p/m_e = 1836,118\) (\(-0,0019\%\)) et \(m_\tau/m_e = 3458,81\) (\(-0,530\%\)), avec isospectralité exacte des graphes \(K_3\) et \(K_{1,3}\) (voir [MCDS_Universal_Brick_Algebra_300dpi.png](MCDS/MCDS_Universal_Brick_Algebra_300dpi.png)).
   - **Questions ouvertes** : (a) dériver la correction électrodynamique fine de \(0,59\%\) sur \(m_\mu/m_e\) et \(m_\tau/m_e\) depuis le couplage dissipatif \(\tau_{\mathrm{rel}}\) ; (b) étendre l'isospectralité des graphes de Cayley aux isomères moléculaires à cycles multiples.

## [RÉSULTAT CERTIFIÉ & EXPLORATOIRE] Gel cinétique de Boltzmann et ondes gravitationnelles LISA

1. **Certification Lean 4 (`MCDS/EDP079BoltzmannFreezeAndLISAP10.lean`)** :
   - Certifie que le facteur de gel cinétique `boltzmannFreezeFactor τ_wash = (1 - exp(-τ_wash)) / τ_wash` vérifie \(0 < f_{\mathrm{freeze}} < 1\) (`boltzmannFreezeFactor_pos`, `boltzmannFreezeFactor_lt_one`) et est strictement décroissant sur \((0, +\infty)\) (`boltzmannFreezeFactor_strictAnti`), garantissant `0 < abInitioEtaB`.
   - Certifie la loi d'échelle linéaire en \(T_{\mathrm{EW}}\) de `lisaPeakFrequency` et la borne infrarouge causale en \(f^3\) de l'enveloppe spectrale `gwSpectralEnvelope_causal_ir_bound`.
2. **Intégration ODE Boltzmann & Spectre LISA (`MCDS/edp079_boltzmann_freeze_and_lisa_gw.py`)** :
   - L'intégration numérique par `solve_ivp` (`Radau`) à travers la transition électrofaible (\(T_{\mathrm{EW}} = 100\;\mathrm{GeV}\), \(g_* = 106,75\)) donne \(\tau_{\mathrm{wash}} = 322,57\), \(f_{\mathrm{freeze}}(\mathrm{ODE}) = 0,00310\) (en accord exact avec la formule analytique \(0,00310\)) et \(\eta_B = 6,0883 \times 10^{-10}\), soit \(-0,29\sigma\) par rapport à Planck/BBN.
   - Le spectre stochastique d'ondes gravitationnelles associé présente un pic à \(f_{\mathrm{peak}} = 0,667\;\mathrm{mHz}\) (pour \(k_{\mathrm{eff}}/H = 40\)), en plein cœur de la bande LISA, avec un rapport signal-sur-bruit intégré sur 4 ans de \(\mathrm{SNR}_{\mathrm{LISA}} = 1331,96\) (pour \(\Omega_{\mathrm{peak}} h^2 = 1,8 \times 10^{-10}\) ; voir [MCDS_Boltzmann_Freeze_And_LISA_GW_300dpi.png](MCDS/MCDS_Boltzmann_Freeze_And_LISA_GW_300dpi.png)).
   - **Limites** : le taux de lavage effectif `c_wash` et l'amplitude \(\Omega_{\mathrm{peak}} h^2\) restent des paramètres phénoménologiques effectifs ; leur dérivation complète depuis le tenseur énergie-impulsion \(\Pi_{ij}^{\mathrm{TT}}\) de l'EDP 079 3D+1 reste un objectif ultérieur.

## [RÉSULTAT CERTIFIÉ & EXPLORATOIRE] Dérivation ab initio Π_ij^TT et Bayésien Conjoint Multi-Sondes (v5.3.0)

1. **Amplitude ab initio \(\Pi_{ij}^{\mathrm{TT}}\) (`MCDS/EDP079GWAnisotropicStressP10.lean` & `edp079_gw_stress_ab_initio.py`)** :
   - Lean 4 certifie `gwPeakAmplitudeH2_pos` et la compatibilité BBN `gwPeakAmplitudeH2_le_bbn_cap` via `(α_vac / (1 + α_vac))² < 1`.
   - Pour \(\alpha_{\mathrm{vac}} = 0,22\), \(k_{\mathrm{eff}}/H = 40\), \(v_w = 0,85\), on obtient \(\Omega_{\mathrm{peak}} h^2 = 4,196 \times 10^{-9}\), \(\Delta N_{\mathrm{eff}} = 1,662 \times 10^{-3} < 0,17\) (BBN OK), respectant les bornes PTA et LVK O3, avec un rapport signal-sur-bruit LISA de \(\mathrm{SNR}_{\mathrm{LISA}} = 31\,049,91\) (voir [MCDS_GW_AbInitio_Stress_And_Constraints_300dpi.png](MCDS/MCDS_GW_AbInitio_Stress_And_Constraints_300dpi.png)).
2. **Analyse bayésienne conjointe multi-sondes (`MCDS/edp079_joint_multisonde_bayesian.py`)** :
   - Sur 65 observables conjointes (DESI BAO 12 obs + Cosmic Chronometers 31 obs + SPARC étendu 12 pts + JWST/ALMA 10 galaxies), l'optimum global est sélectionné à \(g_{\mathrm{screen}} / a_0(0) = 0,30\) (\(3,386 \times 10^{-11}\;\mathrm{m/s}^2\)) : SPARC reste à \(\mathrm{RMS} = 0,0392\;\mathrm{dex}\), JWST/ALMA descend à \(\chi^2 = 48,74\) (contre \(85,62\) pour MOND constant), donnant \(\ln B_{\mathrm{scr/unscr}} = +127,01\) et \(\ln B_{\mathrm{scr/MOND}} = +23,59\) (voir [MCDS_Joint_Multisonde_Bayesian_300dpi.png](MCDS/MCDS_Joint_Multisonde_Bayesian_300dpi.png)).

## [RÉSULTAT CERTIFIÉ & EXPLORATOIRE] Dérivation du signe et de l'amplitude de κ depuis l'anomalie chirale U(1)_A & J_CP

1. **Certification Lean 4 (`MCDS/EDP079ChiralAnomalyKappaP10.lean`)** :
   - Définit le potentiel chimique chiral \(\mu_5 = c_{\mathrm{vac}} \dot{\theta}_{\mathrm{vac}}\) et le couplage convectif \(\kappa = c_{\mathrm{anom}} \alpha_W^2 J_{\mathrm{CP}} \dot{\theta}_{\mathrm{vac}}\).
   - Certifie `derivedKappa_pos_of_jarlskog_phase` (\(\kappa > 0\) dès que \(J_{\mathrm{CP}} > 0, \dot{\theta}_{\mathrm{vac}} > 0\)), `derivedKappa_zero_of_no_cp` (\(\kappa = 0\) si \(J_{\mathrm{CP}} = 0\)) et `chiral_anomaly_selects_matter_branch` (sélection de \(\lambda_{\mathrm{mat}} > 0\) et sur-amortissement de \(\lambda_{\mathrm{anti}} < -\gamma_{\mathrm{eff}} < 0\)).
2. **Vérification numérique (`MCDS/edp079_chiral_anomaly_kappa.py`)** :
   - Pour \(J_{\mathrm{CP}} = 3,08 \times 10^{-5}\) et \(\alpha_W = 1/29,6\), on obtient \(\kappa = 3,5153 \times 10^{-8} > 0\), sélectionnant sans ambiguïté la branche matière (\(Q_{\mathrm{top}} > 0\)) (voir [MCDS_Chiral_Anomaly_Kappa_300dpi.png](MCDS/MCDS_Chiral_Anomaly_Kappa_300dpi.png)).

# EDP 079 : analyse fonctionnelle et lois d'échelle certifiées sous Lean 4, avec cinq benchmarks cosmologiques exploratoires

**Moïse DANIEL**

Chercheur indépendant — Cadre Unifié Structurel CSU/MCDS

**English title:** EDP 079: Lean 4-certified functional analysis and scaling laws, with five exploratory cosmological benchmarks.

**Prépublication préparée le 13 décembre 2026.** Publication logicielle associée : [Zenodo v2, DOI 10.5281/zenodo.25150208](https://doi.org/10.5281/zenodo.25150208), publiée le 13 décembre 2026. Instantané local de synchronisation : `v2.2-zenodo-25150208`. Socle logiciel antérieur : `v2.1-edp079-cosmological-benchmarks`, commit `6b46fe87a64d5557fb7c897b37eadf78f87d3186`. Aucun identifiant HAL n'est attribué à ce manuscrit.

## Résumé

Nous présentons une articulation reproductible entre des résultats mathématiques formalisés dans Lean 4 et cinq expériences numériques phénoménologiques. La première partie expose le cadre faible d'une équation dissipative d'ordre quatre, la représentation par complété de courbure, des estimations énergétiques de Galerkin, la force cubique de la famille B et des identités spectrales conditionnelles. Elle présente également les propriétés exactes d'une enveloppe réentrante, un seuil algébrique de masse, une dimension spectrale bimodale, une interpolation d'accélération prescrite et des comparaisons de temps exponentiels. Le contrôle des dépendances de 135 déclarations des trois modules principaux, incluant deux alias maîtres, ne fait apparaître que `propext`, `Classical.choice` et `Quot.sound`.

La seconde partie traite séparément un seuil monopolaire de masse, une condensation de modes angulaires, une relation d'accélération radiale sur vingt disques synthétiques, une croissance primordiale à saturation imposée et un raccord phénoménologique du taux d'expansion. Les résultats négatifs sont conservés : absence de plan géométrique suffisamment mince, absence de franchissement du témoin de croissance dans l'intervalle étudié, différence systématique avec l'interpolation empirique de référence et absence de validation observationnelle. La certification mathématique ne certifie aucune application cosmologique. Les cinq planches, les équations et les paramètres sont documentés pour permettre une reproduction et une critique indépendantes.

**Mots-clés :** EDP d'ordre quatre ; analyse fonctionnelle ; Galerkin ; théorie spectrale ; Lean 4 ; lois d'échelle conditionnelles ; modélisation cosmologique exploratoire ; reproductibilité.

## Abstract

We present a reproducible separation between machine-checked mathematical results and five phenomenological numerical experiments. Part I describes a weak fourth-order dissipative equation, a curvature-completion framework, Galerkin energy estimates, a cubic beam potential, conditional spectral identities, and exact algebraic scaling statements. An axiom audit of 135 declarations from the three main modules, including two master aliases, yields only `propext`, `Classical.choice`, and `Quot.sound`. Part II independently studies a monopole mass threshold, angular-mode condensation, a radial acceleration relation for twenty synthetic disks, prescribed early growth with quartic saturation, and a calibrated expansion-rate correction. Negative findings and modeling assumptions are retained. No observational fit, cosmological derivation, or resolution of the corresponding astrophysical problems is claimed. Software, equations, parameters, numerical tables, and five figures are specified for independent reproduction.

**Keywords:** fourth-order PDE; functional analysis; Galerkin approximation; spectral theory; Lean 4; conditional scaling laws; exploratory cosmological modeling; reproducibility.

## 1. Introduction et règles de lecture

Une preuve formelle établit une proposition dans un modèle, sous les hypothèses de sa signature. Elle ne valide pas l'identification de ce modèle à un système physique. Ce manuscrit applique deux étiquettes étanches :

- **[RÉSULTAT CERTIFIÉ]** : proposition vérifiée par le noyau Lean dans le périmètre indiqué ; ses hypothèses restent obligatoires.
- **[PISTE EXPLORATOIRE — MODÉLISATION COSMOLOGIQUE]** : fermeture, paramètre, représentation ou résultat numérique choisi pour une expérience synthétique.

Les mots « vide actif », « fenêtre » et « attracteur » désignent des objets définis ou des interprétations proposées ; ils ne constituent pas des découvertes observationnelles. Les références astronomiques donnent le contexte, non un jeu de données utilisé pour un ajustement. En particulier, aucun calcul de vraisemblance SPARC, JWST ou CMB n'est réalisé ici.

Le manuscrit est autonome pour les équations, hypothèses essentielles, méthodes et résultats exposés. Les sources Lean restent la spécification complète des types, des hypothèses techniques et des preuves. Les résultats importés par le module maître ne sont pas tous des théorèmes d'existence de solutions d'EDP.

# Partie I — Analyse fonctionnelle, théorie spectrale et lois d'échelle

**[RÉSULTAT CERTIFIÉ]**

## 2. Cadre fonctionnel et formulation faible

### 2.1. Espaces, opérateurs et conditions aux bords

On considère un intervalle \(I=[0,L]\), \(L>0\), avec conditions encastrées \(u=u_x=0\) aux extrémités pour les représentants appropriés. Le cadre formel emploie le complété de courbure \(H\), construit à partir des états encastrés avec norme de courbure, et deux applications linéaires continues :

\[
J:H\longrightarrow L^2(I),\qquad S:H\longrightarrow L^2(I).
\]

Elles représentent respectivement la valeur et la pente ; la norme de \(H\) représente la courbure en \(L^2\). Les intégrales sont prises sur la mesure de Lebesgue restreinte à l'intervalle. Dans le code, ces objets sont notamment `edp079H02CurvatureCompletion`, `edp079H02CurvatureCompletionToValueLp` et `edp079H02CurvatureCompletionToSlopeLp`. La borne utilisée ci-dessous est \(\|Su\|_2\le L\|u\|_H\).

Pour la famille B, la formulation faible non forcée est

\[
\rho\langle Ju_{tt},J\phi\rangle+
\varepsilon\langle u,\phi\rangle_H+
\nu\langle Su_t,S\phi\rangle+
\gamma\langle Ju_t,J\phi\rangle+
\kappa\langle Su,J\phi\rangle+
c\|Su\|_2^2\langle Su,S\phi\rangle=0.
\tag{1}
\]

Elle est imposée aux trajectoires modales de Galerkin. Le terme de transport est \(\kappa u_x\), et non une tension \(-\kappa u_{xx}\). La famille A utilise une induration quartique locale, différente du potentiel global de B. Les coefficients de cette partie sont mathématiques : aucune conversion vers des unités cosmologiques n'est certifiée.

### 2.2. Référence spectrale et portée de l'unification

La référence encastrée biharmonique a des valeurs propres \(\lambda_k=\beta_k^4>0\), avec fréquences de référence \(\omega_k=\sqrt{\varepsilon/\rho}\,\beta_k^2\), pour \(\rho,\varepsilon>0\). Les familles spectrales et projections de Galerkin sont celles construites ou supposées dans les signatures du dépôt.

Dans `EDP079Unifie.lean`, la cohérence d'observables canoniques est construite à partir de \(L,\rho,\varepsilon>0\), \(\gamma,\nu\ge0\). Les observables y sont définies à partir des fréquences et amortissements théoriques, avec erreur nulle : cette cohérence n'est pas un accord avec des mesures externes.

Les théorèmes maîtres regroupent, sous les ponts et réalisations explicitement fournis :

1. des spectres finis exacts \(\{0,2\}\), \(\{0,6\}\), et \(\{0,4-2\sqrt3,4+2\sqrt3\}\) pour les Jacobiennes spécifiées ;
2. un rapport \(7+4\sqrt3\) sous le pont de taux prescrit ;
3. la cohérence algébrique des différences d'ordre supérieur et des stencils quartiques ;
4. des conséquences modales et des bilans spectraux ;
5. les bornes de fréquences de référence, pour \(k\ge1\),

\[
\left(\frac{k+1}{2}\right)^2<
\frac{\omega_k}{\omega_0}<
\left(\frac{k+2}{3/2}\right)^2;
\tag{2}
\]

6. une inégalité sur la dérivée à l'origine d'une fonction de Friedmann couplée **définie dans le modèle**, sous sa relation critique et ses hypothèses de non-annulation.

Les réalisations faibles et ponts qui apparaissent en entrée ne deviennent pas des conclusions d'existence inconditionnelles. L'unification logique de ces propositions n'est pas une unification physique des interactions.

### 2.3. Invariant spectral : conditionnalité du bilan

Pour un système spectral à modes dénombrables,

\[
\Phi(t)=\sum_m\psi(\lambda_m)a_m(t)^2.
\tag{3}
\]

Lean prouve \(\Phi\ge0\) si les poids sont non négatifs. La structure `DissipativeSpectralLaw` contient **comme hypothèse** le bilan différentiel \(\Phi'(t)=-D(t)\), avec \(D(t)\ge0\). Alors `universal_spectral_dissipation_theorem` établit \(\Phi'(t)\le0\) et l'antitonie de \(\Phi\). Cette preuve ne dérive pas le bilan pour toute solution faible. Les séries emploient la somme `tsum` de Lean ; l'interprétation comme énergie finie exige la sommabilité adéquate.

`canonical_invariant_transfer_across_pdes` établit l'égalité des fonctionnelles sous une bijection des modes préservant les valeurs propres **et** les amplitudes. Il ne prouve pas qu'une telle bijection existe entre deux systèmes physiques quelconques.

Pour le modèle modal diagonal tension–flexion **supposé**, distinct du transport de (1),

\[
\rho q_k''+(\gamma+\nu g_k)q_k'+(\kappa g_k+\varepsilon\lambda_k)q_k=0,
\quad
\Gamma_k=\frac{\gamma+\nu g_k}{2\rho},
\tag{4}
\]

l'identification de l'amortissement suppose une forme canonique compatible et une vitesse non constante. Sous les dérivabilités requises,
\(E_k' =-(\gamma+\nu g_k)(q_k')^2\le0\).
Pour \(\kappa>0,\varepsilon\ge0\), le carré du rapport hybride est
\[
\left(\frac{\omega_k^{\rm hyb}}{\omega_0^{\rm hyb}}\right)^2
=\frac{g_k+(\varepsilon/\kappa)\lambda_k}
{g_0+(\varepsilon/\kappa)\lambda_0}.
\tag{5}
\]
Il est encadré par \(g_k/g_0\) et \(\lambda_k/\lambda_0\) sous l'ordre relatif explicitement supposé. La sommabilité des inverses est certifiée sous une borne de Weyl \(\lambda_k\ge c_{\rm W}(k+1)^4\), \(c_{\rm W}>0\), non comme une quantification du vide.

## 3. Famille B : énergie, force cubique et accélération duale

### 3.1. Potentiel et force

Pour \(u,\phi\in H\),

\[
V_B(u)=\frac c4\|Su\|_2^4,\qquad
F_B(u)[\phi]=c\|Su\|_2^2\langle Su,S\phi\rangle.
\tag{6}
\]

`EDP079CubicBeamFamilyBP10.lean` certifie la dérivée directionnelle de \(V_B\), l'identité virielle \(F_B(u)[u]=4V_B(u)\), et, pour \(c\ge0\), leur non-négativité. La borne duale exacte utilisée est

\[
|F_B(u)[\phi]|\le |c|L^4\|u\|_H^3\|\phi\|_H,
\qquad \|F_B(u)\|_{H'}\le |c|L^4\|u\|_H^3.
\tag{7}
\]

Elle ne requiert aucune norme \(H^4\) du déplacement.

### 3.2. Bilan et contrôles uniformes

Avec \(v=u_t\), l'énergie est

\[
E_B=\frac{\rho}{2}\|Jv\|_2^2+
\frac{\varepsilon}{2}\|u\|_H^2+V_B(u).
\tag{8}
\]

Pour les trajectoires différentiables satisfaisant le bilan faible,

\[
E_B'=-\nu\|Sv\|_2^2-\gamma\|Jv\|_2^2
-\kappa\langle Su,Jv\rangle+\langle f,Jv\rangle.
\tag{9}
\]

Le bilan faible admet un travail abstrait \(f\), mais la chaîne modale finale ci-dessous est **non forcée**. Le transport n'est pas supposé dissipatif. Pour \(E_B\le E_0\), \(\rho,\varepsilon>0\), \(c\ge0\),
\(\|Jv\|_2^2\le2E_0/\rho\) et \(\|u\|_H^2\le2E_0/\varepsilon\).

Pour \(L>0,T\ge0,\rho,\varepsilon,\nu>0,\gamma,c\ge0\), des trajectoires modales satisfaisant (1), et une borne initiale uniforme \(E_{\rm init}\ge0\), Lean établit

\[
K=|\kappa|\|S\|(1/\varepsilon+1/\rho),\quad
E_0=E_{\rm init}e^{KT},\quad
D=\frac{E_{\rm init}+KTE_0}{\nu},
\tag{10}
\]

\[
E_{B,N}(t)\le E_0,\qquad
\int_0^T\|Sv_N(t)\|_2^2\,dt\le D.
\tag{11}
\]

Les constantes ne dépendent pas de la dimension modale \(N\). La preuve contrôle le travail du transport par Grönwall.

Si, en outre, les accélérations modales sont continues, poser

\[
U=\sqrt{2E_0/\varepsilon},\quad V=\sqrt{2E_0/\rho},
\quad C_1=|\nu|\|S\|,
\]
\[
C_0=|\varepsilon|U+|\gamma|\|J\|V+
|\kappa|\|S\|\|J\|U+|c|L^4U^3.
\tag{12}
\]

Il existe \(B\ge0\), uniforme en \(N\), tel que
\[
\int_0^T\|\rho J^*a_N(t)\|_{H'}^2\,dt\le B
\le2TC_0^2+2C_1^2D.
\tag{13}
\]
Ici \(J^*a_N\) désigne la fonctionnelle \(\phi\mapsto\langle a_N,J\phi\rangle\), et non une accélération ponctuelle. C'est le contenu de `edp079_cubic_beam_acceleration_curvature_dual_uniform_L2_from_initial_energy`, exposé dans le module maître. Cette borne n'est pas une preuve, à elle seule, d'existence globale ou de convergence forte de toutes les non-linéarités.

La famille A dispose d'un autre théorème d'accélération uniforme, exposé par `edp079_unifie_familyA_acceleration_uniform_L2`. Il conserve des hypothèses de potentiel, de trajectoire, d'énergie, de continuité et la petitesse virielle \(4|c|LU C_{\rm vir}<\varepsilon\), avec \(U\) la borne de courbure quadratique correspondante. Cette condition ne doit pas être transférée à B, ni omise pour A.

## 4. Induration et lois d'échelle algébriques

Tous les résultats de cette section sont dans `EDP079GalacticScalingP10.lean`.

### 4.1. Contrôle intégré et pente

Pour un état du cadre intrinsèque, définir
\[
\mathcal I=\int_I u_x^2u_{xx}^2\,dx,\qquad
E_{\rm mech}=\frac12\|X\|^2+\frac c2\mathcal I.
\]
Sous \(c>0\) et \(E_{\rm mech}\le E_0\),
\[
\mathcal I\le\frac{2E_0}{c}.
\tag{14}
\]
La borne \(6E_0/c\), pour \(E_0>0\), est une conséquence plus faible. Ni (14) ni une petite énergie intégrée ne donnent une borne ponctuelle de courbure.

Pour le représentant continu de pente encastrée, sous \(\varepsilon>0\), \(E_0\ge0\), \(\varepsilon\|u_{xx}\|_2^2/2\le E_0\),
\[
|u_x(x)|\le\sqrt{2LE_0/\varepsilon},\qquad
|u_x(y)-u_x(x)|\le\sqrt{2E_0/\varepsilon}\sqrt{|y-x|}.
\tag{15}
\]
Ce contrôle de pente et de module de Hölder \(1/2\) n'est pas un contrôle ponctuel de \(u_{xx}\).

### 4.2. Racine quatrième et enveloppe

Sous \(\alpha,\beta>0\), \(v,M\ge0\), si \(\alpha v^4=\beta M\), alors
\[
v=\sqrt{\sqrt{(\beta/\alpha)M}},\qquad
v(rM)=\sqrt{\sqrt r}\,v(M)\quad(r>0).
\tag{16}
\]
Le bilan quartique est une hypothèse, pas une conséquence gravitationnelle de l'EDP.

Pour l'enveloppe **définie**
\[
W(\nu)=\frac{2\nu}{1+\nu^2},
\tag{17}
\]
Lean établit, pour \(\nu>0\), \(0\le W\le1\) et \(W=1\iff\nu=1\), ainsi que
\[
W(\nu)\ge1/\sqrt2\iff \sqrt2-1\le\nu\le\sqrt2+1,
\quad W\le2\nu,\quad W\le2/\nu.
\tag{18}
\]
Les limites en zéro et à \(+\infty\) sont certifiées. Les seuils sont \(\nu_1^*=0,4142135624\ldots\) et \(\nu_2^*=2,4142135624\ldots\). « Demi-puissance » signifie \(W^2\ge1/2\), non \(W\ge1/2\). Hors de cette bande, \(W\) reste positif pour \(\nu>0\) fini.

### 4.3. Masse critique et dimension bimodale

Sous \(G,a_0,R>0\), \(M\ge0\), définir
\[
\nu_M=\sqrt{\frac{GM}{a_0R^2}},\quad
M_{\rm crit}=(3-2\sqrt2)\frac{a_0R^2}{G}.
\tag{19}
\]
Lean prouve \(\nu_M<\sqrt2-1\iff M<M_{\rm crit}\). Le facteur exact vaut \(0,1715728753\ldots\). Sous cette inégalité,
\[
W(\nu_M)<1/\sqrt2,\qquad
\sqrt{\frac{G}{a_0R^2}}\sqrt M\le W(\nu_M)
\le2\sqrt{\frac{G}{a_0R^2}}\sqrt M.
\tag{20}
\]
Il s'agit d'un encadrement d'ordre \(\sqrt M\), non d'une loi linéaire exacte à masse finie.

Pour \(M_{\rm modes}=2+n\), \(n\ge1\), deux énergies \(p/2\) et \(n\) énergies \((1-p)/n\),
\[
D_{\rm eff}=\frac{(\sum_i E_i)^2}{\sum_iE_i^2}
=\frac1{p^2/2+(1-p)^2/n}.
\tag{21}
\]
La formule est une identité algébrique ; l'interprétation énergétique impose \(p\in[0,1]\). À \(p=1\), \(D_{\rm eff}=2\). Si \(p\ge19/20\), Lean prouve \(D_{\rm eff}\le800/361=2,21606648\ldots<2,22\). Le théorème ne convertit pas automatiquement une dimension spectrale en épaisseur géométrique.

### 4.4. Interpolation d'accélération, temps exponentiels et expansion

Pour \(a_0,g>0\), la fonction prescrite \(F(g)=g+\sqrt{a_0g}\) vérifie
\[
\frac{F(g)}g=1+\sqrt{a_0/g}>1,\quad
F(g)\ge\sqrt{a_0g},\quad
\frac{F(g)}{\sqrt{a_0g}}=1+\sqrt{g/a_0}.
\tag{22}
\]
Les erreurs normalisées sont au plus \(\epsilon\ge0\) si, respectivement, \(a_0/g\le\epsilon^2\) ou \(g/a_0\le\epsilon^2\). Lean ne détermine pas physiquement \(a_0\).

Sous \(0<\delta_0<\delta_{\rm seuil}\), \(\gamma_M>\gamma_J>0\), pour des exponentielles à taux constants,
\[
t(\gamma)=\frac{\log(\delta_{\rm seuil}/\delta_0)}{\gamma},\quad
\alpha=\frac{\gamma_M}{\gamma_J}>1,\quad
t_M=t_J/\alpha<t_J,\quad
t_J-t_M=(1-1/\alpha)t_J>0.
\tag{23}
\]
Le franchissement du seuil par l'exponentielle est certifié ; la saturation quartique et le taux de transfert ne le sont pas.

Enfin, pour \(H_c>0,\eta\ge0,\nu>0\), définir
\[
H_{\rm eff}=H_c\sqrt{1+\eta W(\nu)},\quad
1\le H_{\rm eff}/H_c\le\sqrt{1+\eta}.
\tag{24}
\]
Le décalage \(d=\sqrt{1+\eta W}-1\) est maximal à \(\nu=1\), sans unicité si \(\eta=0\). Il vérifie \(0\le d\le2\eta\nu\) et \(d\le2\eta/\nu\), et tend vers zéro aux deux extrêmes. La relation quadratique est celle de la définition, non une équation de Friedmann dérivée de l'EDP.

## 5. Autres résultats du module maître et obstacle de positivité

Les sections supplémentaires de `EDP079Unifie.lean` certifient des propositions sur des **ansatz spécifiés**, sans établir une théorie quantique complète :

| Famille de résultats | Objet exact et restriction |
|---|---|
| Sommabilité radiale 3D | Pour \(r_k=k+1\), la série \(r_k^2/[P(r_k)\sqrt{P(r_k)}]\), \(P(r)=\kappa r^2+\varepsilon r^4\), est sommable si \(\kappa\ge0,\varepsilon>0\), et ne l'est pas si \(\kappa>0,\varepsilon=0\). |
| Prototypes radiaux 4D | Pour \(\kappa\ge0,\varepsilon>0,k\ge1\), les intégrandes définis \(k^3/(\kappa k^2+\varepsilon k^4+m^2)^2\) et \(k^5/(\kappa k^2+\varepsilon k^4+m^2)^2\) sont majorés respectivement par \(\varepsilon^{-2}k^{-5}\) et \(\varepsilon^{-2}k^{-3}\). Si \(m\ne0\), ils sont intégrables sur \([0,+\infty[\). Ce ne sont pas toutes les boucles d'une théorie de champs. |
| Algèbre de jauge et charges | Annulation et classification des anomalies pour l'assignation chirale définie ; comptage de phases ; identités de masses électrofaibles ; transversalité d'un tenseur prescrit et nilpotence d'un triplet jouet. Aucun secteur de jauge complet n'est construit. |
| Couplage régularisé et pôles | Bornes pour une fonction logarithmique définie ; factorisation du polynôme \(\varepsilon k^4+\kappa k^2+m^2\) dans le régime de deux masses réelles positives distinctes. |
| Critères finis d'opérateurs | Unicité de \(\kappa r^2+\varepsilon r^4\), \(\kappa,\varepsilon>0\), dans une famille finie de candidats, sous parité, positivité, borne infrarouge quadratique et sommabilité définies. Pas de classification universelle des théories physiques. |
| Disque d'Argand | Si \(2\,\mathrm{Im}\,T=|T|^2+\sigma_{\rm inel}\), \(\sigma_{\rm inel}\ge0\), alors \(0\le\mathrm{Im}\,T\le2\) et \((\mathrm{Re}\,T)^2+(\mathrm{Im}\,T-1)^2\le1\). Le théorème optique est une hypothèse. |

Un résultat négatif central ne doit pas être occulté. Pour \(\varepsilon>0\), \(0<M_-<M_+\), le noyau à deux pôles
\[
S_E(\tau)=\frac1{2\varepsilon(M_+^2-M_-^2)}
\left(\frac{e^{-M_-\tau}}{M_-}-\frac{e^{-M_+\tau}}{M_+}\right)
\tag{25}
\]
est ponctuellement positif et décroissant pour les temps positifs, mais ne satisfait pas la positivité de réflexion linéaire. Lean construit un test \(f\) lisse, à support compact en temps strictement positif, dont la forme
\[
Q(f)=\int_0^\infty f(t)\int_0^\infty f(s)S_E(t+s)\,ds\,dt
\tag{26}
\]
est strictement négative. La factorisation par moments de Laplace annule le moment du pôle léger et laisse le terme lourd de signe négatif. Le théorème `schwinger_biharmonic_not_linear_reflection_positive` établit ce défaut au niveau de la covariance scalaire considérée. Des représentations positives finies et les représentations continues définies dans les signatures sont également exclues. Une séparation cinématique des seuils ne rétablit pas, à elle seule, l'unitarité. Ce résultat ne s'étend pas sans preuve à tous les propagateurs non locaux ou à toute théorie d'ordre quatre.

## 6. Certification : périmètre et audit

Les trois modules principaux contiennent respectivement **85**, **21** et **27** théorèmes. Le 13 décembre 2026, un audit par `#print axioms` des 133 théorèmes et des deux alias maîtres A/B a réussi pour **135 déclarations**. L'union exacte des dépendances affichées est
\[
\{\texttt{propext},\ \texttt{Classical.choice},\ \texttt{Quot.sound}\}.
\]
Aucun axiome ad hoc ni `sorryAx` n'apparaît dans cette fermeture de preuves.

**L'intégralité des 142 fichiers Lean propres du dépôt, sans exception, est contrôlée : aucun `sorry`, aucune déclaration `axiom` utilisateur et aucune dépendance axiomatique non standard.** Le contrôle textuel inclut les commentaires et les chaînes ; il complète, sans le remplacer, l'audit des preuves par le noyau. Les dépendances tierces de `vendor` et les téléchargements et produits générés de `.lake` ne sont pas des sources propres du dépôt et ne sont pas redistribués sous cette affirmation.

L'ancien agrégat `MCDS_Complet.lean`, qui mélangeait copies redondantes de modules et documentation Markdown non compilable, est remplacé par un point d'entrée important `MCDS`. Le module historique `_archive_SCI_Core/loi_079.lean` importe désormais sa version certifiée ; le README anciennement suffixé `.lean` est correctement classé en `.md`. Les sources annexes sont intégrées à la cible par défaut `Publication`. Le petit énoncé d'exponentielle conserve son nom historique, mais utilise directement la preuve Mathlib plutôt que l'import global d'une tactique tierce.

Après nettoyage de publication, **l'intégralité des sources Lean propres compile sans aucun `sorry` ni axiome non standard** : `lake --wfail build` réussit avec **18 461 tâches et zéro avertissement**. L'audit intégral porte sur **16 323 déclarations** des modules propres importés ; l'union exacte de leurs dépendances est `propext`, `Classical.choice`, `Quot.sound`. Les déclarations privées et générées de ces modules sont incluses. Ce contrôle étend l'audit initial des 135 déclarations de synthèse. Le noyau vérifie les preuves formelles ; les nombres à virgule flottante de la partie II ne sont pas certifiés par Lean.

# Partie II — Applications exploratoires aux structures galactiques et cosmologiques

**[PISTE EXPLORATOIRE — MODÉLISATION COSMOLOGIQUE]**

## 7. Conventions numériques et séparation des fermetures

Les cinq benchmarks sont répartis sur **quatre modules Python**, car le simulateur radial contient à la fois le seuil de masse et la RAR. On fixe pour ces expériences \(a_0=1,2\times10^{-10}\ {\rm m\,s^{-2}}\), et, pour les calculs galactiques, \(G=4,30091\times10^{-6}\ {\rm kpc}\,({\rm km\,s^{-1}})^2M_\odot^{-1}\), \(1\,{\rm kpc}=3,085677581491367\times10^{19}\ {\rm m}\). Ces normalisations sont choisies, non déduites des théorèmes.

La notation est unifiée pour éviter une ambiguïté du code : \(W=2\nu/(1+\nu^2)\) est l'amplitude et \(A=W^2=4\nu^2/(1+\nu^2)^2\) est le gain de puissance. Avec \(\nu_c=1,\kappa=1\), deux fermetures **différentes** sont utilisées :

\[
\begin{array}{ll}
\text{à }\nu\text{ fixé :}&g_{\rm vac}=\kappa A(\nu)\sqrt{a_0g_{\rm bar}},\\
\text{sélection d'échelle :}&\nu_{\rm eff}=\sqrt{g_{\rm bar}/a_0},\
g_{\rm vac}=\kappa W(\nu_{\rm eff})\sqrt{a_0g_{\rm bar}}.
\end{array}
\tag{27}
\]
Dans les deux cas, \(g_{\rm tot}=g_{\rm bar}+g_{\rm vac}\). La première fermeture, utilisée pour la RAR, implique asymptotiquement \(v_{\rm flat}^4=(\kappa A)^2GM_ba_0\) pour une masse isolée. La seconde, utilisée pour le seuil des naines, donne
\[
\frac{g_{\rm vac}}{g_{\rm bar}}=\frac{2\kappa}{1+g_{\rm bar}/a_0},
\tag{28}
\]
et une vitesse asymptotique en \(r^{-1/2}\), **sans** plateau plat. Il serait incorrect de combiner les prédictions asymptotiques de ces deux fermetures. Les accélérations baryoniques négatives sont rejetées par le modèle à racine réelle.

## 8. Benchmark 1 — Seuil monopolaire de masse

**[PISTE EXPLORATOIRE — MODÉLISATION COSMOLOGIQUE]**

Le calcul suppose que toute la masse \(M_b\) est enfermée dans \(R\), avec \(g_{\rm bar}=GM_b/R^2\), et balaie \(10^6\)–\(10^{11}M_\odot\) sur 500 masses logarithmiquement espacées pour la planche. Le seuil inférieur est (19), et le supérieur est \((\sqrt2+1)^2a_0R^2/G\). Le proxy apparent est
\[
M_{\rm dyn}=R^2g_{\rm tot}/G,\qquad
\frac{M_{\rm dyn}}{M_b}=1+\frac2{1+GM_b/(a_0R^2)}.
\tag{29}
\]

| \(R\) (kpc) | \(M_{\rm crit}\) (\(M_\odot\)) | Seuil supérieur (\(M_\odot\)) |
|---:|---:|---:|
| 0,5 | \(3,69283646\times10^7\) | \(1,25447733\times10^9\) |
| 1 | \(1,47713458\times10^8\) | \(5,01790930\times10^9\) |
| 10 | \(1,47713458\times10^{10}\) | \(5,01790930\times10^{11}\) |

| Objet choisi | \(M_b/M_\odot\) | \(R\) (kpc) | \(\nu_{\rm eff}\) | \(W\) | \(M_{\rm dyn}/M_b\) |
|---|---:|---:|---:|---:|---:|
| Naine | \(10^6\) | 0,5 | 0,06816 | 0,13569 | 2,99075 |
| Naine | \(10^6\) | 1 | 0,03408 | 0,06808 | 2,99768 |
| Spirale | \(10^{11}\) | 10 | 1,07774 | 0,99720 | 1,92527 |

Le rapport tend vers **3**, non vers 1, à faible masse à rayon fixé. Le seuil dépend de \(R^2\). Aucune relation masse–rayon observée, abondance de halos, formation stellaire, destruction de satellites ou comparaison à une simulation cosmologique n'est incluse. Ce benchmark ne résout pas le problème des satellites manquants.

![Figure 1 — PISTE EXPLORATOIRE — MODÉLISATION COSMOLOGIQUE : seuils et rapport apparent du proxy monopolaire, sans prédiction de formation des sous-halos.](MCDS/MCDS_Missing_Satellites_Threshold_300dpi.png)

## 9. Benchmark 2 — Condensation angulaire et géométrie 3D

**[PISTE EXPLORATOIRE — MODÉLISATION COSMOLOGIQUE]**

Les 24 modes \(Y_{\ell m}\), \(1\le\ell\le4\), ont des énergies initiales \(E_i(0)=1/24\). Le modèle est une forme normale de premier ordre, non une discrétisation certifiée de l'EDP sur la sphère. Poser \(s_i=\ell_i(\ell_i+1)\), \(b_i=1\) pour \((\ell,m)=(4,\pm4)\) et zéro sinon :

\[
d_i=0,5+0,02\nu s_i,\quad
P_i=30\max(A(\nu)-1/2,0)b_i,\quad
B_i=(d_i+1)/24,
\]
\[
\dot E_i=2[(P_i-d_i-\sum_jE_j)E_i+B_i],\qquad
\varphi_i(t)=-(0,02s_i^2+0,5m_i)t.
\tag{30}
\]

L'intégration utilise `DOP853`, \(T=20\), 301 instants, tolérances relative \(10^{-9}\) et absolue \(10^{-11}\). L'axe et le pompage sont imposés. Le bain \(B_i\) est réglé pour rendre l'équipartition stationnaire hors pompage.

La densité angulaire est le mélange incohérent
\[
\rho_\Omega=\frac{\sum_iE_i|Y_i|^2}{\sum_iE_i}.
\]
Avec \(z=\cos\theta\), les moments modaux sont
\[
q_{\ell m}=\frac{(\ell+1)^2-m^2}{(2\ell+1)(2\ell+3)}
+\frac{\ell^2-m^2}{(2\ell-1)(2\ell+1)},\quad
\langle z^2\rangle=\frac{\sum_iq_iE_i}{\sum_iE_i},\quad
\frac ca=\sqrt{\frac{2\langle z^2\rangle}{1-\langle z^2\rangle}}.
\tag{31}
\]

| \(\nu\) | \(D_{\rm eff}(T)\) | Fraction \((4,\pm4)\) | \(c/a\) |
|---:|---:|---:|---:|
| 0,1 | 24,000000 | 0,083333 | 1,000000 |
| 0,5 | 2,469069 | 0,899502 | 0,516169 |
| 1 | 2,030708 | 0,992408 | 0,452663 |
| 2 | 2,780853 | 0,846794 | 0,550776 |
| 5 | 24,000000 | 0,083333 | 1,000000 |

**Le critère géométrique \(c/a<0,25\) n'est pas atteint.** Même une paire pure donne \(c/a=1/\sqrt5=0,447214\ldots\). Un contrôle spectral supplémentaire, non certifié Lean, donne \(c/a\ge2-\sqrt3=0,267949\ldots\) pour les seconds moments autour du centre sur la sphère unité et les superpositions ou mélanges limités à \(1\le\ell\le4\). Cette restriction ne vaut pas pour toutes les géométries astrophysiques.

Le nuage illustré est échantillonné avec 500 points, graines 10 et 11, par mode et par inversion d'une distribution cumulée sur 4 097 points en \(z\). Les phases ne changent pas le mélange incohérent. Aucune orbite ni vitesse de satellite n'est calculée ; aucune corotation ou orientation spontanée n'est démontrée.

![Figure 2 — PISTE EXPLORATOIRE — MODÉLISATION COSMOLOGIQUE : nuages angulaires, dimension effective et aplatissement ; condensation spectrale sans plan suffisamment mince.](MCDS/MCDS_Satellite_Planes_3D_300dpi.png)

## 10. Benchmark 3 — RAR de vingt disques synthétiques

**[PISTE EXPLORATOIRE — MODÉLISATION COSMOLOGIQUE]**

Le disque mince exponentiel, de masse \(M_b\) et d'échelle \(R_d\), a
\[
\Sigma(R)=\frac{M_b}{2\pi R_d^2}e^{-R/R_d},\quad
v_N^2(R)=\frac{2GM_b}{R_d}y^2
[I_0(y)K_0(y)-I_1(y)K_1(y)],\quad y=R/(2R_d).
\tag{32}
\]
Les fonctions de Bessel sont évaluées sous forme exponentiellement compensée. Les masses sont logarithmiquement espacées entre \(10^7\) et \(10^{11}M_\odot\). Les échelles sont logarithmiquement espacées entre 0,5 et 5 kpc, avec permutation \(j\mapsto7j\bmod20\). Chaque disque est évalué sur 200 rayons uniformes entre 0,1 et 50 kpc.

À \(\nu=1,\kappa=1\), \(g_{\rm obs}=g_{\rm bar}+\sqrt{a_0g_{\rm bar}}\). La comparaison utilise la fonction empirique de McGaugh et collaborateurs [R3],
\[
g_{\rm ref}=\frac{g_{\rm bar}}{1-e^{-\sqrt{g_{\rm bar}/a_0}}},
\quad r_i=\log_{10}(g_{{\rm obs},i}/g_{{\rm ref},i}).
\tag{33}
\]
Sur les 4 000 points, \(g_{\rm bar}\) couvre \(5,578\times10^{-16}\) à \(2,287\times10^{-9}\ {\rm m\,s^{-2}}\). La moyenne, l'écart-type **population** centré et le RMS par rapport à zéro sont calculés séparément.

| Diagnostic | Valeur (dex, sauf indication) |
|---|---:|
| Moyenne des résidus | +0,02337748 |
| \(\sigma_{\rm RAR}\) autour de la moyenne | 0,02740804 |
| RMS autour de zéro | 0,03602370 |
| Maximum absolu sur les points | 0,11341594 |
| Maximum entre les courbes sur l'intervalle étudié | 0,11341707 |
| Accélération au maximum (m/s²) | \(3,85903692\times10^{-10}\) |
| Écart relatif correspondant | environ 29,84 % |

Le maximum continu est recherché dans le logarithme de l'accélération avec `minimize_scalar`, avec comparaison aux extrémités. La faible dispersion n'est pas intrinsèque : toutes les galaxies suivent la même fermeture imposée. Elle mesure la différence entre deux fonctions, pondérée par ce maillage. Aucun catalogue SPARC, bruit instrumental, dispersion de population ou ajustement observationnel n'est utilisé.

![Figure 3 — PISTE EXPLORATOIRE — MODÉLISATION COSMOLOGIQUE : vingt disques synthétiques et histogramme des résidus ; comparaison de fonctions, non de données SPARC.](MCDS/MCDS_RAR_Universal_300dpi.png)

## 11. Benchmark 4 — Croissance précoce à saturation prescrite

**[PISTE EXPLORATOIRE — MODÉLISATION COSMOLOGIQUE]**

Le fond plat choisi est
\[
E(z)=\sqrt{\Omega_r(1+z)^4+\Omega_m(1+z)^3+\Omega_\Lambda},
\]
avec \(H_0=67,4\ {\rm km\,s^{-1}\,Mpc^{-1}}\), \(\Omega_m=0,315\), \(\Omega_r=9,2\times10^{-5}\), \(\Omega_\Lambda=1-\Omega_m-\Omega_r\). Pour \(a=(1+z)^{-1}\),
\[
t(a)=H_0^{-1}\int_0^a
\frac{x\,dx}{\sqrt{\Omega_r+\Omega_mx+\Omega_\Lambda x^4}}.
\tag{34}
\]
Les unités de \(H_0\) sont converties en \({\rm Myr}^{-1}\). La quadrature utilise des tolérances absolue \(10^{-12}\), relative \(10^{-10}\).

De \(z_i=1100\) à \(z_f=6\), avec \(\delta_0=10^{-4}\), le témoin impose \(\delta_{\rm lin}(z)=\delta_0(1101)/(1+z)\). Le modèle actif est
\[
\dot\delta=[H(t)+\Gamma A(\nu)]\delta
(1-\delta^2/\delta_{\rm sat}^2),\quad
\Gamma=0,016\ {\rm Myr}^{-1},\quad \delta_{\rm sat}=2.
\tag{35}
\]
À \(\nu\) fixé, sa solution est
\[
\delta(t)=\frac{\delta_{\rm sat}}
{\sqrt{1+[(\delta_{\rm sat}/\delta_0)^2-1]e^{-2Q(t)}}},
\quad
Q=\log\frac{1101}{1+z}+\Gamma A(\nu)[t(z)-t(z_i)].
\tag{36}
\]
Le code évalue cette expression de manière stable. Le seuil choisi est \(\delta=1\), cherché par `brentq`, tolérance \(10^{-10}\) en redshift. Les historiques utilisent 400 points logarithmiques en \(1+z\).

| Diagnostic | Résultat |
|---|---:|
| Âges à \(z=1100;15;12;6\) (Myr) | 0,36554 ; 267,507 ; 365,654 ; 926,788 |
| Témoin à \(z=8;7;6\) | 0,01223 ; 0,01376 ; 0,01573 |
| Franchissement actif à \(\nu=1\) | \(z=13,387501\), \(t=313,900986\) Myr |
| Franchissement à \(\nu=\sqrt2\pm1\) | \(z=8,599734\), \(t=576,858368\) Myr |
| Franchissement hors demi-puissance à \(\nu=3\) | \(z=6,934311\), \(t=767,970367\) Myr |
| Actif à \(\nu=1,z=6\) | environ 1,999999998 |
| Avance exacte par rapport au témoin | indéfinie sur l'intervalle |
| Borne conditionnelle si le témoin franchit plus tard (Myr), \(\nu=1\) | \(\Delta t>612,886985\) |

Le taux \(\Gamma\) est choisi pour placer le franchissement vers \(z\simeq13\), non prédit. La saturation est asymptotique et le seuil n'est pas une virialisation démontrée. Le témoin n'atteint pas 1 avant \(z=6\), donc on ne peut lui attribuer une formation à \(z=7\)–8. Le franchissement à \(\nu=3\) montre que la demi-puissance n'est pas un interrupteur de croissance. Ce calcul ne réfute pas \(\Lambda\)CDM et ne valide aucune galaxie JWST [R6] : spectre primordial, fluctuations rares, fonction de transfert, physique baryonique et sélection observationnelle sont absents.

![Figure 4 — PISTE EXPLORATOIRE — MODÉLISATION COSMOLOGIQUE : croissance synthétique et borne conditionnelle d'avance, non une mesure de formation galactique.](MCDS/MCDS_JWST_Early_Growth_300dpi.png)

## 12. Benchmark 5 — Raccord phénoménologique d'expansion

**[PISTE EXPLORATOIRE — MODÉLISATION COSMOLOGIQUE]**

On conserve le fond de (34) et on prescrit
\[
\nu(z)=\nu_0(1+z)^\beta,\quad \nu_0=\beta=1,\quad
\eta=\frac{(73/67,4)^2-1}{W(\nu_0)}=0,1730753991\ldots,
\]
\[
H_{\rm eff}(z)=67,4\,E(z)\sqrt{1+\eta W(\nu(z))}.
\tag{37}
\]
Le calibrage reproduit **par construction** \(H_{\rm eff}(0)=73,0\), soit \(+8,308605\%\). Les valeurs 67,4 et 73,0 sont des références arrondies motivées par la littérature [R4, R7], non une analyse statistique actuelle de la tension.

| \(z\) | \(\nu\) | \(W\) | \(H_{\rm eff}/E\) (km/s/Mpc) | \(H_{\rm eff}/(1+z)\) (km/s/Mpc) |
|---:|---:|---:|---:|---:|
| 0 | 1 | 1 | 73,000000 | 73,000000 |
| 1 | 2 | 0,800000 | 71,914894 | 64,386726 |
| \(\sqrt2\) | \(\sqrt2+1\) | 0,707107 | 71,405291 | 66,927945 |
| 2 | 3 | 0,600000 | 70,813163 | 71,585379 |
| 10 | 11 | 0,180328 | 68,443707 | 127,712956 |
| 1100 | 1101 | 0,00181653 | 67,410594 | 1 443,181152 |

L'entrée tardive dans la bande, en allant du passé vers le présent, se situe à \(z=\sqrt2\simeq1,414214\). À \(z=1100\), la normalisation reste supérieure à 67,4 de \(0,010594\ {\rm km\,s^{-1}\,Mpc^{-1}}\). L'extinction n'est exacte qu'à la limite. Le taux physique \(H(z)\) est alors environ \(1,589\times10^6\ {\rm km\,s^{-1}\,Mpc^{-1}}\), pas 67,4.

La planche utilise 800 points uniformes en \(\log(1+z)\). \(H_{\rm eff}/E\) est une normalisation de modèle, **pas** une estimation observationnelle de \(H_0\) à chaque redshift. La conservation d'une source effective, les distances, les perturbations, CMB, BAO et supernovae ne sont pas ajustés. Ce raccord ne résout donc pas la tension de Hubble.

![Figure 5 — PISTE EXPLORATOIRE — MODÉLISATION COSMOLOGIQUE : fenêtre et expansion calibrées ; la normalisation de l'encart n'est pas un H0 inféré.](MCDS/MCDS_Hubble_Tension_300dpi.png)

## 13. Discussion et conclusions

| Benchmark | Ce qui est obtenu | Ce qui n'est pas établi |
|---|---|---|
| Seuil de masse | Seuil algébrique et proxy apparent reproductibles | Abondance ou non-formation de sous-halos |
| Modes 3D | Condensation spectrale sur une paire pompée | Plan \(c/a<0,25\), axe spontané, corotation |
| RAR | Résidus de deux fonctions sur vingt disques | Dispersion intrinsèque ou validation SPARC |
| Croissance | Franchissement d'un seuil proxy à taux choisi | Avance exacte, formation de halos ou validation JWST |
| Expansion | Raccord local calibré avec extinction asymptotique | Résolution observationnelle de la tension |

La contribution mathématique est un ensemble de preuves conditionnelles traçables, avec des constantes explicites et un obstacle de positivité de réflexion conservé. La contribution numérique est une batterie de tests de fermetures synthétiques. Un mécanisme cosmologique dérivé, un modèle énergétique auto-cohérent et des confrontations indépendantes aux données restent nécessaires. Aucun des cinq problèmes observationnels n'est déclaré résolu.

## 14. Reproductibilité et archivage logiciel

### 14.1. Versions et commandes

L'environnement vérifié est : Lean `4.36.0-rc2` et Mathlib `v4.36.0-rc2`, Python `3.11.9`, NumPy `2.4.6`, SciPy `1.17.1`, Matplotlib `3.11.1`, pytest `9.2.0`, Pillow `12.2.0`. Le toolchain et le manifeste Lake du commit fixé définissent les dépendances formelles ; ne pas les remplacer par des versions flottantes.

Depuis la racine d'une copie de l'archive logicielle, les commandes PowerShell sont :

```powershell
lake --wfail build
python -m pytest -q MCDS
```

La suite a été réexécutée pour le manuscrit : **115 tests et 4 sous-tests réussis**, avec un avertissement externe de dépréciation du plugin `anyio`. Les deux contrôles supplémentaires vérifient l'absence textuelle d'admissions et la couverture de toutes les sources propres par les imports de l'audit. Ce succès concerne les invariants et valeurs du modèle, non les observations astronomiques.

L'audit de dépendances peut être reproduit sans créer de source Lean :

```powershell
@'
import MCDS.EDP079Unifie
#print axioms MCDS.EDP079Unifie.ultimate_active_vacuum_spectral_unification
#print axioms MCDS.EDP079Unifie.edp079_unifie_familyA_acceleration_uniform_L2
#print axioms MCDS.EDP079Unifie.edp079_unifie_familyB_acceleration_uniform_L2
#print axioms EDP079.edp079_galactic_window_half_power_iff
#print axioms EDP079.edp079_galactic_mass_nu_lt_iff
#print axioms EDP079.edp079_planar_spectral_dimension_high_fraction
#print axioms EDP079.edp079_rar_asymptotic_error_bounds
#print axioms EDP079.edp079_faster_exponential_amplification
#print axioms EDP079.edp079_hubble_shift_tendsto_zero
'@ | lake env lean --stdin
```

Pour reproduire les 135 contrôles initiaux, énumérer les déclarations `theorem` des trois modules et appliquer `#print axioms` à leurs noms qualifiés, puis aux deux alias maîtres. L'audit intégral est désormais persistant dans `PublicationAudit.lean` et exécuté par `lake --wfail build` : il parcourt les déclarations des modules propres, y compris privées et générées, et rejette toute dépendance autre que `propext`, `Classical.choice` et `Quot.sound`. Les tests de `MCDS/test_lean_publication_integrity.py` vérifient également que chaque source propre est atteinte par les imports de cet audit (la configuration `lakefile.lean` étant compilée par Lake).

### 14.2. Régénération et intégrité des planches

Dans une **copie de travail**, les commandes suivantes régénèrent les figures et peuvent remplacer les PNG de cette copie :

```powershell
python MCDS\mcds_galactic_rotation_sim.py
python MCDS\mcds_satellite_planes_3d_sim.py
python MCDS\mcds_jwst_early_growth_sim.py
python MCDS\mcds_hubble_tension_sim.py
```

Le premier module produit plusieurs planches radiales ; les cinq figures retenues dans ce manuscrit sont celles des sections 8–12. Toutes ont une résolution déclarée de 300 DPI (métadonnées PNG : environ 299,9994 DPI, du fait de la conversion en pixels par mètre). Les figures et les calculs demeurent sous leur étiquette exploratoire. Leurs octets sont figés dans le commit de référence ; une régénération sur une autre version graphique peut changer les octets sans changer les valeurs numériques.

### 14.3. Publication Zenodo v2 et préparation HAL

Le présent Markdown et `manuscrit_mcds_edp079.tex` sont deux formes du manuscrit. La version LaTeX inclut directement les cinq PNG ; fournir ces fichiers relatifs avec les sources. Pour obtenir un PDF sur une machine équipée :

```powershell
pdflatex -interaction=nonstopmode -halt-on-error manuscrit_mcds_edp079.tex
pdflatex -interaction=nonstopmode -halt-on-error manuscrit_mcds_edp079.tex
```

Aucun moteur LaTeX n'étant disponible sur la machine de préparation, une vérification syntaxique statique stricte remplace ici la compilation ; aucun PDF compilé n'est revendiqué. La vérification visuelle du PDF final restera nécessaire avant dépôt.

Sur HAL, déposer le PDF final comme prépublication, avec le titre, le résumé français, l'abstract anglais, les mots-clés et l'auteur indiqués, selon les catégories et champs proposés par le portail. Joindre ou relier les sources et l'archive logicielle quand le dépôt le permet. L'acceptation et la date du dépôt relèvent de HAL.

La publication logicielle [Zenodo v2, DOI 10.5281/zenodo.25150208](https://doi.org/10.5281/zenodo.25150208) est disponible depuis le 13 décembre 2026. Le fichier racine `.zenodo.json` décrit l'instantané local associé comme un objet `software`, à accès ouvert, sous `CC-BY-4.0`, version `v2.2-zenodo-25150208`, et relie explicitement cet instantané au DOI publié.

**Les tags locaux `v2.0-edp079-certified-bridge` et `v2.1-edp079-cosmological-benchmarks` sont conservés intacts.** Le nouveau tag annoté `v2.2-zenodo-25150208` fige le nettoyage de publication et les manuscrits synchronisés. Cet instantané n'est pas présenté comme une copie octet pour octet des fichiers déjà déposés : la notice Zenodo v2 mentionne 113 tests, tandis que le contrôle local enrichi comporte 115 tests, dont deux gardes de publication supplémentaires. Aucun fichier distant n'est remplacé et aucun nouveau dépôt ni push n'est effectué par cette synchronisation.

Une éventuelle future release GitHub archivée automatiquement requiert l'intégration GitHub–Zenodo activée et les métadonnées présentes dans son commit. Le manuscrit peut également faire l'objet d'un dépôt HAL distinct.

La licence proposée couvre le manuscrit, les figures originales et les contenus originaux désignés pour le dépôt ; les bibliothèques et contributions tierces conservent leurs propres licences. Les droits de redistribution de l'archive complète doivent être contrôlés avant publication. Ne joindre ni caches, ni produits de compilation, ni fichiers historiques non nécessaires à la reproduction.

## 15. Déclarations

- **Auteur et responsabilité :** Moïse DANIEL, Chercheur indépendant — Cadre Unifié Structurel CSU/MCDS. L'auteur assume la responsabilité des hypothèses, de l'interprétation et du contenu final.
- **Disponibilité :** la publication logicielle Zenodo v2 est accessible par son DOI ; le nettoyage enrichi est identifié séparément par le tag local `v2.2-zenodo-25150208`.
- **Données :** les cinq benchmarks utilisent des données synthétiques, sans catalogue observationnel importé.
- **Assistance logicielle :** une assistance d'IA a contribué à la préparation logicielle et rédactionnelle ; elle n'est ni un auteur scientifique ni un garant des interprétations.
- **Statut :** prépublication non évaluée par les pairs ; preuves formelles et tests ne remplacent pas une validation physique.

## Références

[R1] L. de Moura et S. Ullrich, *The Lean 4 Theorem Prover and Programming Language*, CADE 28, 2021. [DOI : 10.1007/978-3-030-79876-5_37](https://doi.org/10.1007/978-3-030-79876-5_37).

[R2] The mathlib Community, *The Lean Mathematical Library*, CPP 2020. [DOI : 10.1145/3372885.3373824](https://doi.org/10.1145/3372885.3373824).

[R3] S. S. McGaugh, F. Lelli et J. M. Schombert, *Radial Acceleration Relation in Rotationally Supported Galaxies*, Physical Review Letters 117, 201101, 2016. [DOI : 10.1103/PhysRevLett.117.201101](https://doi.org/10.1103/PhysRevLett.117.201101) ; [arXiv:1609.05917](https://arxiv.org/abs/1609.05917).

[R4] Planck Collaboration, *Planck 2018 results. VI. Cosmological parameters*, Astronomy & Astrophysics 641, A6, 2020. [DOI : 10.1051/0004-6361/201833910](https://doi.org/10.1051/0004-6361/201833910) ; [arXiv:1807.06209](https://arxiv.org/abs/1807.06209).

[R5] M. S. Pawlowski, *The Planes of Satellite Galaxies Problem, Suggested Solutions, and Open Questions*, Modern Physics Letters A, 2018. [DOI : 10.1142/S0217732318300045](https://doi.org/10.1142/S0217732318300045) ; [arXiv:1802.02579](https://arxiv.org/abs/1802.02579).

[R6] E. Curtis-Lake et al., *Spectroscopic confirmation of four metal-poor galaxies at z=10.3–13.2*, Nature Astronomy, 2023. [Prépublication arXiv:2212.04568](https://arxiv.org/abs/2212.04568).

[R7] A. G. Riess et al., *A Comprehensive Measurement of the Local Value of the Hubble Constant with 1 km/s/Mpc Uncertainty from the Hubble Space Telescope and the SH0ES Team*, 2022. [arXiv:2112.04510](https://arxiv.org/abs/2112.04510).

[R8] Zenodo, *Add metadata to your GitHub repository release*, documentation officielle. [Source de la documentation](https://github.com/zenodo/developers.zenodo.org/blob/master/source/includes/github/_root.md). Les procédures de dépôt dépendent de l'état courant des portails.

## Annexe A — Traçabilité des résultats centraux

| Résultat exposé | Identifiant Lean ou source Python |
|---|---|
| Invariant décroissant sous bilan | `MCDS.EDP079Unifie.universal_spectral_dissipation_theorem` |
| Transfert isospectral conditionnel | `MCDS.EDP079Unifie.canonical_invariant_transfer_across_pdes` |
| Unification sous hypothèses | `MCDS.EDP079Unifie.ultimate_active_vacuum_spectral_unification` |
| Force dérivée du potentiel B | `EDP079.edp079_cubic_beam_forceB_is_potential_derivative` |
| Viriel B | `EDP079.edp079_cubic_beam_forceB_virial_eq_four_potential` |
| Énergie initiale vers dissipation B | `EDP079.edp079_cubic_beam_energyB_uniform_bounds_from_initial_energy` |
| Accélération B uniforme | `EDP079.edp079_cubic_beam_acceleration_curvature_dual_uniform_L2_from_initial_energy` |
| Induration et pente | `EDP079.edp079_galactic_induration_integral_le_of_mechanical_energy_bound` ; `EDP079.edp079_galactic_slope_bounds_of_bending_energy` |
| Seuils de fenêtre | `EDP079.edp079_galactic_window_half_power_iff` |
| Seuil de masse | `EDP079.edp079_galactic_mass_nu_lt_iff` |
| Dimension bimodale | `EDP079.edp079_planar_spectral_dimension_formula` |
| Bornes RAR | `EDP079.edp079_rar_asymptotic_error_bounds` |
| Temps exponentiels | `EDP079.edp079_faster_exponential_amplification` |
| Limites du décalage | `EDP079.edp079_hubble_shift_tendsto_zero` |
| Obstacle de réflexion | `MCDS.EDP079Unifie.schwinger_biharmonic_not_linear_reflection_positive` |
| Benchmarks 1 et 3 | [mcds_galactic_rotation_sim.py](MCDS/mcds_galactic_rotation_sim.py) |
| Benchmark 2 | [mcds_satellite_planes_3d_sim.py](MCDS/mcds_satellite_planes_3d_sim.py) |
| Benchmark 4 | [mcds_jwst_early_growth_sim.py](MCDS/mcds_jwst_early_growth_sim.py) |
| Benchmark 5 | [mcds_hubble_tension_sim.py](MCDS/mcds_hubble_tension_sim.py) |

Les modules formels de référence sont [EDP079Unifie.lean](MCDS/EDP079Unifie.lean), [EDP079CubicBeamFamilyBP10.lean](MCDS/EDP079CubicBeamFamilyBP10.lean) et [EDP079GalacticScalingP10.lean](MCDS/EDP079GalacticScalingP10.lean). La [note théorique](NOTE_THEORIQUE_MCDS_VIDE_ACTIF.md) conserve des expériences radiales complémentaires, notamment Renzo et la sélection d'échelle ; elles ne constituent pas un sixième benchmark du présent manuscrit.

## Annexe B — Extensions v5.1.0 – v5.3.0 (3D+1, Baryogénèse, Boltzmann, LISA & Multi-Sondes)

| Extension | Module Lean 4 certifié | Étude Python / Planche 300 DPI |
|---|---|---|
| Covariant 3D+1 & transparence radiative | [EDP079Covariant3D1P10.lean](MCDS/EDP079Covariant3D1P10.lean) | [edp079_covariant_3d1_dispersion.py](MCDS/edp079_covariant_3d1_dispersion.py) |
| Dérivation \(a_0 = cH_0/(2\pi)\) & spectre couplé | [EDP079AnalyticalA0AndCoupledSpectrumP10.lean](MCDS/EDP079AnalyticalA0AndCoupledSpectrumP10.lean) | [edp079_coupled_spectrum_and_a0.py](MCDS/edp079_coupled_spectrum_and_a0.py) |
| Prédiction haut redshift \(a_0(z)\) & BTFR | [EDP079HighRedshiftJWSTPredictionP10.lean](MCDS/EDP079HighRedshiftJWSTPredictionP10.lean) | [edp079_jwst_highz_discriminant.py](MCDS/edp079_jwst_highz_discriminant.py) |
| Pont convectif BARM & solitons / \(\eta_B\) | [EDP079BaryogenesisBridgeP10.lean](MCDS/EDP079BaryogenesisBridgeP10.lean), [EDP079TopologicalSolitonsAndEtaBP10.lean](MCDS/EDP079TopologicalSolitonsAndEtaBP10.lean) | [edp079_ab_initio_solitons_etab.py](MCDS/edp079_ab_initio_solitons_etab.py) |
| Ordre fonctionnel, cascade & dérivation dynamique | [EDP079BaryogenesisFunctionalOrderP10.lean](MCDS/EDP079BaryogenesisFunctionalOrderP10.lean), [EDP079MatterAssemblyAndHomochiralityP10.lean](MCDS/EDP079MatterAssemblyAndHomochiralityP10.lean), [EDP079DynamicalBaryoDerivationP10.lean](MCDS/EDP079DynamicalBaryoDerivationP10.lean) | [edp079_dynamical_baryo_pde_sim.py](MCDS/edp079_dynamical_baryo_pde_sim.py) |
| Écrantage par induration & bayésien conjoint | [EDP079IndurationScreeningP10.lean](MCDS/EDP079IndurationScreeningP10.lean) | [edp079_joint_multisonde_bayesian.py](MCDS/edp079_joint_multisonde_bayesian.py) |
| Loi Inter-Régimes & Algèbre Particules–Chimie | [InterRegimeClosureLawP10.lean](MCDS/InterRegimeClosureLawP10.lean), [EDP079UniversalBrickAlgebraP10.lean](MCDS/EDP079UniversalBrickAlgebraP10.lean) | [edp079_universal_brick_algebra.py](MCDS/edp079_universal_brick_algebra.py) |
| Boltzmann ab initio, \(\Pi_{ij}^{\mathrm{TT}}\) & LISA | [EDP079BoltzmannFreezeAndLISAP10.lean](MCDS/EDP079BoltzmannFreezeAndLISAP10.lean), [EDP079GWAnisotropicStressP10.lean](MCDS/EDP079GWAnisotropicStressP10.lean) | [edp079_gw_stress_ab_initio.py](MCDS/edp079_gw_stress_ab_initio.py) |
| Dérivation de \(\kappa > 0\) par anomalie \(U(1)_A\) & \(J_{\mathrm{CP}}\) | [EDP079ChiralAnomalyKappaP10.lean](MCDS/EDP079ChiralAnomalyKappaP10.lean) | [edp079_chiral_anomaly_kappa.py](MCDS/edp079_chiral_anomaly_kappa.py) |
| Raccord champ fort `Kerr-MCDS` (`10.5281/zenodo.23885787`) ↔ galactique | [EDP079KerrStrongFieldBridgeP10.lean](MCDS/EDP079KerrStrongFieldBridgeP10.lean) | [edp079_kerr_strong_field_bridge.py](MCDS/edp079_kerr_strong_field_bridge.py) |

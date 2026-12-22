# Instructions Projet — MCDS_Lean (Lean 4.36 / Mathlib)

## 1. Philosophie du projet et posture épistémologique (À LIRE EN PRIORITÉ)
Le projet **MCDS** (*Modélisation Cohérente des Dynamiques Structurelles*) est un programme de recherche mathématique formelle mené sous **Lean 4** par **Moïse Daniel**.

Toute IA prenant le relais sur ce dépôt doit intégrer ces quatre principes fondamentaux :

1. **L'objectif mathématique réel** : Établir une grammaire spectrale et dynamique commune (`SpectralEvolutionSystem`) capable de décrire, sous un même formalisme d'échanges modaux, d'invariants et de structures de jauge, le fonctionnement des **EDP linéaires et non linéaires** (systèmes dispersifs-dissipatifs, Burgers, triades d'Euler/Navier–Stokes 2D, équation de la chaleur).
2. **Origine historique vs statut actuel (neutralité physique)** : Le projet est né d'une intuition issue du cadre **CSU/RSU** (*Cohérence Structurelle Unifiée*), envisageant le vide actif comme modèle de base. **Cette hypothèse physique n'est plus présupposée ni défendue comme une conviction préalable** : aucune interprétation sur le vide quantique ou la gravitation n'est revendiquée à ce stade. Si une piste physique échoue ou s'avère complexe, seule compte la solidité des théorèmes mathématiques produits.
3. **L'EDP 079 est un « patron », pas un dogme** : L'EDP 079 n'est ni une formule magique ni un but à valider coûte que coûte. C'est un **patron de couture**, un squelette de travail concret en dimension $1+1$ utilisé pour tailler, tester et certifier les outils d'analyse fonctionnelle et spectrale :
   $$\rho u_{tt} + \gamma u_t - \nu u_{xxt} + \varepsilon u_{xxxx} + \kappa u_x - V'(u) - c\partial_x(u_x u_{xx}^2) + c\partial_{xx}(u_x^2 u_{xx}) = f$$
   *Lorsqu'une obstruction mathématique apparaît (ex. annulation intérieure de la métrique acoustique $C(x)$, défaut de positivité d'un ansatz scalaire), elle sert à **ajuster le patron**, jamais à masquer la limite.*
4. **Signature observée : un système auto-régulé (information–réponse)** : Ce que les preuves Lean dégagent objectivement est un système dynamique **auto-régulé par sa propre géométrie** :
   * **Rétroaction géométrique** : Le terme d'induration quartique $\frac{c}{2}\int u_x^2 u_{xx}^2\,dx$ module dynamiquement la rigidité effective ($\varepsilon + c u_x^2$), verrouillant la compacité sous un seuil de petitesse virielle (**H1–H4**) ou inversant la rigidité tangentielle au-delà (**P10**).
   * **Interface de réponse** : La linéarisation autour d'un fond $u_0(x)$ induit une métrique acoustique locale $C(x) = -c(3w_0^2 + 4p_0 r_0)$ dictant la propagation des perturbations.
   * **Observabilité et jauge** : La théorie de jauge et d'homologie (`SpectralGaugeQuotient`, quotient de Nerode) sépare les degrés de liberté internes cachés (cycles de circulation) de la réponse observable filtrée par les bilans modaux.

## 2. Discipline de communication et de preuve
Séparer strictement trois niveaux dans chaque bilan ou documentation :
* **Théorèmes Lean certifiés** : Toujours préciser les hypothèses exactes (condition de petitesse virielle, régularité des données, dimension finie vs infinie). Ne jamais présenter un résultat conditionnel ou réduit comme une propriété inconditionnelle de l'EDP complète.
* **Simulations numériques (Python)** : Outils d'exploration et de calibration (ex. bande THz), jamais des preuves mathématiques ni des validations expérimentales.
* **Conjectures et pistes ouvertes** : Formuler explicitement ce qui reste à prouver sans jamais anticiper le résultat.

## 3. Statut de certification et carte des modules
* **Point d'entrée maître** : `MCDS/MCDSGrandUnification.lean` (`MCDS.GrandUnification.mcds_grand_unified_certificate`)
* **Validation globale** : `lake -f lakefile.lean --wfail build` (zéro erreur, zéro avertissement, zéro `sorry`).
* **Base axiomatique** : Exclusivement les 3 axiomes standards `[propext, Classical.choice, Quot.sound]`.
* **Architecture des jalons** :
  * **Socle universel SES & Jauge** : `SpectralEvolutionSystem.lean`, `SpectralPairwiseTransfer.lean`, `SpectralGaugeDimension.lean`, `SpectralGaugeQuotient.lean`, `SpectralTriadHomology.lean`, `SpectralGaugeDynamics.lean`, `SpectralBurgersClosure.lean`.
  * **Patron EDP 079 — Fermeture analytique (P0–P6)** : Viriel et Lyapunov finis, bornes uniformes P2, compacité espace-temps P3, équation faible P4, inégalité d'énergie P5, unicité faible–forte P6 (`EDP079GalerkinP6Uniqueness.lean`), et fermeture dissipative **H1–H4** sous condition explicite de petitesse virielle (`EDP079GalerkinBendingChainP9.lean`).
  * **Patron EDP 079 — Réalisation spectrale et fondements (P7–P9)** : Réalisation spectrale P7 (`EDP079SpectralRealizationP7.lean`), instance SES P8 (`EDP079MasterSESInstanceP8.lean`), complétude biharmonique encastrée et Sobolev (`EDP079ConcreteBiharmonicP9.lean`, `EDP079WeakSobolevP9.lean`), semi-groupe Kelvin–Voigt (`EDP079KelvinVoigtP9.lean`, `EDP079KelvinVoigtEulerP9.lean`).
  * **Patron EDP 079 — Linéarisation, métrique et sélection (P10 / Verrou E)** : Linéarisation autour d'un fond forcé (`EDP079ForcedLinearizationP10.lean`), métrique acoustique locale et obstruction à la positivité globale (`EDP079AcousticMetricP10.lean`), instabilité de troncature à un mode (`EDP079IndurationNegativeP10.lean`, `EDP079GalerkinRayleighP10.lean`), synthèse dans `EDP079Unifie.lean`.
  * **Priorités ouvertes (R0–R6)** : Extension hors petitesse virielle, générateur autonome infini dans $\ell^2$, spectre de l'opérateur complet couplé avec transport antisymétrique $\kappa u_x$, et généralisation du pont SES–EDP à d'autres classes d'EDP non linéaires.

## 4. Règles techniques absolues pour toute extension Lean
1. **Zéro `sorry`, zéro `axiom` personnalisé** : Vérifier systématiquement chaque nouveau théorème par `#print axioms <nom>`.
2. **Compatibilité `module` / non-`module`** :
   * Les fichiers déclarant `module` en ligne 1 (`PDE079VideActif.lean`, `EDP079MasterSESInstanceP8.lean`, `EDP079SpectralBridge.lean`, `EDP079GalerkinLimit.lean`) ne peuvent importer que d'autres fichiers `module`.
   * Les fichiers standards (`MCDSGrandUnification.lean`, `EDP079Unifie.lean`, `SpectralEvolutionSystem.lean`, etc.) peuvent importer l'ensemble du dépôt via `import MCDS.<Nom>`.
3. **Encodage** : Toujours enregistrer les fichiers `.lean` en **UTF-8 sans BOM** et vérifier les imports avec `lake env lean -DwarningAsError=true`.
## 3. Statut de certification et carte des modules
* **Point d'entrée maître** : `MCDS/MCDSGrandUnification.lean` (`MCDS.GrandUnification.mcds_grand_unified_certificate`)
* **Validation globale** : `lake -f lakefile.lean --wfail build` (zéro erreur, zéro avertissement, zéro `sorry`).
* **Base axiomatique** : Exclusivement les 3 axiomes standards `[propext, Classical.choice, Quot.sound]`.
* **Architecture des jalons** :
  * **Socle universel SES & Jauge** : `SpectralEvolutionSystem.lean`, `SpectralPairwiseTransfer.lean`, `SpectralGaugeDimension.lean`, `SpectralGaugeQuotient.lean`, `SpectralTriadHomology.lean`, `SpectralGaugeDynamics.lean`.
  * **Branche Fermée — Filtration Observable, Transcendance et Stratification (`SpectralBurgersClosure.lean`, `SpectralGaugeDynamics.lean`)** :
    * *Critère de Jacobi algébrique* : `exists_pderiv_ne_zero`, `pderiv_degree_lt`, `jacobi_minor_vanish_of_algebraicDependence`, `algebraicIndependent_of_jacobi_nonzero_minor`.
    * *Saturation birationnelle vs croissance polynomiale infinie* : `trdeg_A0_eq_two` (témoin mineur $12$ en $(1,1,0)$), `trdeg_A1_eq_three` ($\det J = -8$), et croissance stricte infinie $\forall k,\; \mathcal{A}_k \subsetneq \mathcal{A}_{k+1}$ via `burgers_jet_algebra_strict` et le mécanisme abstrait d'extracteur transverse `transverse_invariant_jetAlgebra_strict`.
    * *Stratification singulière ($xy = 0$)* : Reconstruction sur les strates non stationnaires $S_x$ et $S_y$ par histoires continues locales (`singular_x_future_separates`, `singular_y_future_separates`) ; indiscernabilité résiduelle confinée à la sous-variété d'équilibres $E = \{(0,y,0)\}$.
  * **Patron EDP 079 — Fermeture analytique (P0–P6)** : Viriel et Lyapunov finis, bornes uniformes P2, compacité espace-temps P3, équation faible P4, inégalité d'énergie P5, unicité faible–forte P6 (`EDP079GalerkinP6Uniqueness.lean`), et fermeture dissipative **H1–H4** sous condition explicite de petitesse virielle (`EDP079GalerkinBendingChainP9.lean`).
  * **Patron EDP 079 — Réalisation spectrale et fondements (P7–P9)** : Réalisation spectrale P7 (`EDP079SpectralRealizationP7.lean`), instance SES P8 (`EDP079MasterSESInstanceP8.lean`), complétude biharmonique encastrée et Sobolev (`EDP079ConcreteBiharmonicP9.lean`, `EDP079WeakSobolevP9.lean`), semi-groupe Kelvin–Voigt (`EDP079KelvinVoigtP9.lean`, `EDP079KelvinVoigtEulerP9.lean`).
  * **Patron EDP 079 — Linéarisation, métrique et sélection (P10 / Verrou E)** : Linéarisation autour d'un fond forcé (`EDP079ForcedLinearizationP10.lean`), métrique acoustique locale et obstruction à la positivité globale (`EDP079AcousticMetricP10.lean`), instabilité de troncature à un mode (`EDP079IndurationNegativeP10.lean`, `EDP079GalerkinRayleighP10.lean`), synthèse dans `EDP079Unifie.lean`.

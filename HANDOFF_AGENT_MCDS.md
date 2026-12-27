# Dossier de Passation & Cartographie du Dépôt `MCDS_Lean` (EDP 079)

## 1. Contexte Théorique et Généalogie (à ne jamais dissocier du code)
- **Genèse complète** : voir `GENESE_ET_RESEAU_DES_LOIS.md` et `Feuille_de_Route_MCDS_EDP079_Acte_II-v2.docx`.
- **Recueils extraits des notebooks Jupyter** : `RECUEIL_45_LOIS_COMPLET.md` (106 occurrences de lois liées) et `EXTRACTION_LOIS_JUPYTER.md` (formulation analytique régularisée de la Loi 079 : $J_{\text{effective}}(r) = (V_0 + \alpha \tanh(\beta r)/r)(1 - e^{-5r})$).
- **Double finalité** :
  1. Certifier rigoureusement les propriétés spectrales et non linéaires de l'**EDP 079** (projection métrique-spectrale de la Loi 079 sur 86 du cadre RSU/CSU).
  2. Extraire et prouver dans Lean 4 les **lois universelles gouvernant toute classe d'EDP dissipatives-convectives non auto-adjointes**.

## 2. État Certifié du Dépôt (`0 sorry`, axiomes standards `[propext, Classical.choice, Quot.sound]`)
### Socle & Acte I (Phases I à VII)
- Piliers I–XXXI, Chaîne Génératrice (`MasterStructuralLaw.lean`, `CoupledModalGenerator.lean`), `EDP079Unifie.lean`
- `MCDS/EDP079ContinuousPencil.lean` (Phase I : équivalence faible ↔ forte)
- `MCDS/EDP079FlutterDeterminantBridge.lean` & `MCDS/EDP079FundamentalMatrixBridge.lean` (Phase II : déterminant fondamental 2×2)
- `MCDS/EDP079CriticalThresholdPhaseIII.lean` (Phase III : seuil à $\nu = 0$)
- `MCDS/EDP079ReentrantWindowPhaseIV.lean` (Phase IV : fenêtre réentrante à $\kappa = 6500$)
- `MCDS/EDP079AnalyticalMechanismPhaseV.lean` (Phase V : critère biorthogonal & minimum critique)
- `MCDS/EDP079HopfCenterManifoldPhaseVI.lean` (Phase VI : variété centrale, Hopf supercritique $l_1 < 0$, nœud invariant $x_0 \in (0,35 ; 0,36)$)
- `MCDS/EDP079GeneralStructuralLawPhaseVII.lean` (Phase VII : invariants sans dimension et loi générale de sélection)

### Acte II — Chantier A (Résolvante de Peano–Baker sur $[0, 1]$ — Terminé)
- `MCDS/EDP079PicardResolventChantierA.lean` : opérateur intégral de Picard composante par composante et identité factorielle.
- `MCDS/EDP079PeanoBakerConvergenceChantierA.lean` : décroissance factorielle $\|(Φ_{n+1}(x) - Φ_n(x))_{i,j}\| \le \frac{(4Mx)^{n+1}}{(n+1)!}$.
- `MCDS/EDP079ResolventExistenceChantierA.lean` : sommabilité normale, condition initiale $\Phi(0) = I_4$ et décomposition du reste tronqué.
- `MCDS/EDP079ResolventVolterraBridgeChantierA.lean` : majoration uniforme du reste tronqué $\varepsilon_N(M)$ et convergence des itérés.
- `MCDS/EDP079VolterraOdeExactChantierA.lean` : équation intégrale de Volterra exacte sur $[0, 1]$.
- `MCDS/EDP079ContinuityAndOdeChantierA.lean` : dérivation exacte $\Phi'(x)_{i,j} = (A(x)\Phi(x))_{i,j}$ sur $(0, 1)$.

## 3. Prochaine Étape Prioritaire pour l'Agent (Acte II — Chantier B)
- **Objectif** : Certifier numériquement dans Lean 4 (par arithmétique d'intervalles rationnels et troncature de Peano–Baker à l'ordre $N$ contrôlée par `peanoBakerResolvent_tail_norm_bound`) les changements de signe de $\det B(i\omega, \kappa, \nu)$ sur le continu vrai ($\kappa_{\text{crit}} \approx 8288,31$ à $\nu = 0$, et $\nu_1 \approx 0,1801$, $\nu_2 \approx 2,7604$ à $\kappa = 6500$).
- **Règle d'hygiène** : Ne jamais modifier les modules déjà compilés ; créer des fichiers autonomes `MCDS/EDP079IntervalCertChantierB*.lean` et maintenir la séparation stricte `[RÉSULTAT CERTIFIÉ]` vs `[PISTE EXPLORATOIRE]`.
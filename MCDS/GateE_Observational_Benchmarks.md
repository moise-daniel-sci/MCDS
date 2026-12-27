# Protocole Verrou E (Gate E) — Rapport des Premiers Tests Observables (PDE 079)

**Réserve épistémologique préalable :** Les preuves formelles dans Lean 4 (`P0 → P9` et `PDE079VideActif.lean`) garantissent la cohérence mathématique interne de l'EDP 079 et verrouillent ses prédictions sans paramètre libre caché. Elles ne prouvent pas à elles seules une réalité physique : seule la confrontation quantitative aux mesures expérimentales et observationnelles permet d'évaluer le domaine de validité du modèle.

---

## 1. Signatures spectrales de référence à 50 chiffres significatifs (`k = 0 .. 4`)

Résolution multi-précision (`mpmath`, 50 chiffres) de l'équation caractéristique encastrée $\cosh(y_k)\cos(y_k) = 1$, vérifiant les bornes certifiées dans `MCDS/PDE079VideActif.lean` (`clampedFreqRatio_bounds`) et la rigidité biharmonique $\int_0^1 (\varphi_k'')^2\,d\xi = y_k^4$ :

| Mode $k$ (symétrique) | Racine $y_k = \beta_k L$ | Rapport $\omega_k / \omega_0$ | Encadrement Lean 4 | Dissipation $g_k = \int_0^1 (\varphi_k')^2 d\xi$ | Induration $s_k = \int_0^1 (\varphi_k')^2(\varphi_k'')^2 d\xi$ |
| :---: | :---: | :---: | :---: | :---: | :---: |
| **0** | `4.73004074486270403` | `1.000000000000000` | Référence | `12.3026186229659675` | `2846.49751595006825` |
| **1** | `10.9956078380016709` | `5.403917632383322` | `[3.0625, 7.1111]` | `98.9048046910324829` | `1240560.62511536446` |
| **2** | `17.2787596573994814` | `13.34428669366689` | `[7.5625, 16.0000]` | `263.297434893556065` | `20377531.6901164148` |
| **3** | `23.5619449019234493` | `24.81375607027691` | `[14.0625, 28.4444]` | `506.663413684145966` | `135840568.599322111` |
| **4** | `29.8451302091030356` | `39.81229307093910` | `[22.5625, 44.4444]` | `829.005482834005756` | `573808763.930187570` |

---

## 2. Banc 1 — Résonateurs nanomécaniques encastrés-encastrés (Poutres SiN, Ma et al. 2026)

Confrontation aux 4 premiers modes consécutifs (symétriques et antisymétriques) mesurés sous vide sur une poutre suspendue de nitrure de silicium ($\text{SiN}$, $30\ \mu\text{m} \times 900\ \text{nm} \times 100\ \text{nm}$) :

| Mode $n$ (parité) | $f_n^{\text{exp}}$ (MHz) | Facteur $Q_n^{\text{exp}}$ | $\Gamma_n^{\text{exp}} = \pi f_n / Q_n$ ($\text{s}^{-1}$) | Rapport mesuré $f_n / f_1$ | EDP 079 pur ($\kappa = 0$) |
| :---: | :---: | :---: | :---: | :---: | :---: |
| **1 (sym.)** | `2.37` | `8 700` | `855.8` | **`1.0000`** | `1.0000` |
| **2 (antisym.)** | `4.90` | `6 100` | `2 523.6` | **`2.0675`** | `2.7565` |
| **3 (sym.)** | `8.01` | `3 200` | `7 863.8` | **`3.3797`** | `5.4039` |
| **4 (antisym.)** | `10.50` | `1 800` | `18 326.0` | **`4.4304`** | `8.9330` |

* **Verdict du Verrou E :** Le théorème `not_activeVacuumConsistency_of_spectrum_violation` **réfute** la limite sans tension ($\kappa = 0$). L'inclusion du terme de tension $-\kappa u_{xx}$ déjà présent dans l'EDP 079 ($U = \kappa L^2/\varepsilon \approx 185$, précontrainte résiduelle du SiN) restitue le spectre observé (`1 : 2.09 : 3.31 : 4.65`), tandis que la dissipation croît avec l'invariant géométrique $g_n$.

---

## 3. Banc 2 — Cavités QED supraconductrices & Effet Casimir dynamique (Wilson et al. 2011)

* **Observation expérimentale :** Les cavités micro-ondes coplanaires supraconductrices terminées par un SQUID ($f_d \approx 10.3\ \text{GHz}$) présentent une progression harmonique linéaire $\omega_n / \omega_1 = n$ ($1 : 2 : 3 : 4\dots$) et émettent des paires de photons corrélées autour de $\omega_d / 2$.
* **Verdict du Verrou E :** Réfutation du régime biharmonique pur ($\kappa = 0$) à l'échelle macroscopique centimétrique. Dans l'EDP 079, la rigidité biharmonique $\varepsilon$ est donc associée à une longueur caractéristique microscopique $\ell_0 = \sqrt{\varepsilon / \kappa} \ll L$ telle que $\omega_n / \omega_1 = n \sqrt{1 + (n\pi \ell_0 / L)^2} \approx n$ aux fréquences micro-ondes.

---

## 4. Banc 3 — Supernovae Ia Pantheon+ (`1 590` SNe Ia, matrice de covariance complète `STAT+SYS`)

Évaluation directe sur le catalogue officiel `Pantheon+SH0ES.dat` ($z \ge 0.01$, inversion exacte de la sous-matrice de covariance $1590 \times 1590$ `STAT+SYS`) :

1. **Loi $H_{\text{eff}}(a)$ seule sans matière :** Sature vers un univers de De Sitter pur ($E(z) \approx 1$, $\Delta\chi^2 = +792.85$ face à $\Lambda\text{CDM}$), démontrant que $H_{\text{eff}}(a)$ décrit le **secteur du vide actif** et doit être couplé à la densité de matière $\Omega_m (1+z)^3$.
2. **Équation de Friedmann couplée** $E^2(z) = \Omega_m (1+z)^3 + (1 - \Omega_m)\,E_{\text{vac}, 079}(z)$ (certifiée dans `MCDS/PDE079VideActif.lean` via `coupledFriedmannE2`) :

| Modèle cosmologique | Paramètres libres | $\chi^2$ | $\chi^2 / \text{dof}$ | $\Delta \chi^2$ | $\Delta \text{AIC}$ | $\Delta \text{BIC}$ | Paramètres optimaux |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| **$\Lambda\text{CDM}$ plat (référence)** | `2` | **`1403.70`** | `0.8839` | `0.00` | `0.00` | `0.00` | $\Omega_m = 0.33061$ |
| **Friedmann couplé + PDE 079 Critique** ($\alpha\beta = \frac{5}{2}V_0$) | `3` | **`1403.72`** | `0.8845` | **`+0.02`** | `+2.02` | `+7.39` | $\Omega_m = 0.33964,\; \beta = 3.87719,\; \alpha/V_0 = 0.64480$ |
| **Friedmann couplé + PDE 079 Libre** | `4` | **`1403.68`** | `0.8850` | **`-0.03`** | `+3.97` | `+14.71` | $\Omega_m = 0.34383,\; \alpha/V_0 = -2.00026,\; \beta = 3.87844$ |

---

## 5. Banc 4 — Ajustement conjoint multi-sondes (`1 633` observations : Pantheon+ + DESI BAO + Chronomètres cosmiques $H(z)$)

Combinaison simultanée des **1 590 SNe Ia Pantheon+** (covariance complète `STAT+SYS`), des **12 observables BAO DESI DR1** (7 bins de redshift $z \in [0.295, 2.330]$ avec corrélations $r_{MH}$) et des **31 chronomètres cosmiques $H(z)$** ($z \in [0.07, 1.965]$) :

| Modèle cosmologique | $k$ | $\chi^2_{\text{tot}}$ | Détail (`SN + BAO + CC`) | $\Delta \chi^2$ | $\Delta \text{AIC}$ | $\Delta \text{BIC}$ | Paramètres ajustés |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| **$\Lambda\text{CDM}$ plat (référence)** | `4` | **`1433.43`** | `1405.1 + 13.85 + 14.53` | `0.00` | `0.00` | `0.00` | $H_0 = 68.50,\; \Omega_m = 0.3098,\; r_d = 147.00\ \text{Mpc}$ |
| **Friedmann couplé + PDE 079 Critique** ($\alpha\beta = \frac{5}{2}V_0$) | `5` | **`1433.97`** | `1405.3 + 14.10 + 14.53` | **`+0.54`** | `+2.54` | `+7.94` | $H_0 = 68.64,\; \Omega_m = 0.3167,\; \beta = 4.4325,\; r_d = 146.76\ \text{Mpc}$ |
| **Friedmann couplé + PDE 079 Libre** | `6` | **`1429.92`** | `1403.3 + 11.52 + 15.14` | **`-3.50`** | **`+0.50`** | `+11.29` | $H_0 = 68.28,\; \Omega_m = 0.3786,\; \alpha/V_0 = -1.0246,\; \beta = 4.6553,\; r_d = 146.60\ \text{Mpc}$ |

* **Enseignement clé :** Sur les 1 633 observations, le modèle couplé critique reste statistiquement équivalent à $\Lambda\text{CDM}$ ($\Delta\chi^2 = +0.54$) tout en régularisant le rebond ($a \to 0^+$), tandis que le régime libre améliore le $\chi^2$ global de $\Delta\chi^2 = -3.50$ (dont $-2.33$ sur les BAO DESI) via une branche $\alpha/V_0 = -1.0246 < 0$ reproduisant une décroissance tardive de l'énergie du vide actif.

---

## 6. Banc 5 — Perturbations linéaires $f\sigma_8(z)$ & Ajustement conjoint 4 sondes (`1 655` observations)

Intégration numérique de l'équation différentielle exacte de croissance linéaire des perturbations de matière :
$$D''(a) + \left(\frac{3}{a} + \frac{E'(a)}{E(a)}\right) D'(a) - \frac{3\,\Omega_m}{2\,a^5\,E^2(a)}\,D(a) = 0, \qquad f\sigma_8(z) = \sigma_{8,0}\,\frac{a\,D'(a)}{D(1)},$$
avec correction d'Alcock-Paczyński sur **22 mesures RSD indépendantes** ($z \in [0.02, 1.944]$), combinées aux **1 590 SNe Ia Pantheon+** (covariance complète `STAT+SYS`), aux **12 points BAO DESI** et aux **31 chronomètres cosmiques $H(z)$** (`1 655` observations au total) :

### Partie A — Croissance RSD $f\sigma_8(z)$ seule (`22` observations)

| Modèle | $\chi^2_{\text{RSD}}$ | $\text{dof}$ | $\Omega_m$ | $\sigma_8$ | $S_8 = \sigma_8 \sqrt{\Omega_m / 0.3}$ |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **$\Lambda\text{CDM}$ plat** | `15.54` | `20` | `0.1753` | `0.9489` | `0.7254` |
| **Friedmann couplé + PDE 079 Critique** ($\alpha\beta = \frac{5}{2}V_0$) | `15.61` | `19` | `0.1767` ($\beta = 7.6348$) | `0.9415` | `0.7226` |

### Partie B — Ajustement conjoint 4 sondes (`1 655` observations)

| Modèle cosmologique | $k$ | $\chi^2_{\text{tot}}$ | Détail (`SN + BAO + CC + RSD`) | $\Delta \chi^2$ | $\Delta \text{AIC}$ | $\Delta \text{BIC}$ | Paramètres ajustés ($\Omega_m, \sigma_8, S_8$) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| **$\Lambda\text{CDM}$ plat (référence)** | `5` | **`1453.91`** | `1405.6 + 13.43 + 14.55 + 20.37` | `0.00` | `0.00` | `0.00` | $H_0 = 68.75,\; \Omega_m = 0.3063,\; \sigma_8 = 0.7773,\; S_8 = 0.7854$ |
| **Friedmann couplé + PDE 079 Critique** ($\alpha\beta = \frac{5}{2}V_0$) | `6` | **`1454.84`** | `1406.0 + 13.58 + 14.57 + 20.74` | **`+0.93`** | `+2.93` | `+8.34` | $H_0 = 68.69,\; \Omega_m = 0.3126,\; \beta = 4.7676,\; \sigma_8 = 0.7697,\; S_8 = 0.7858$ |
| **Friedmann couplé + PDE 079 Libre** | `7` | **`1450.87`** | `1403.5 + 12.47 + 14.83 + 20.10` | **`-3.04`** | **`+0.96`** | `+11.78` | $H_0 = 68.31,\; \Omega_m = 0.3025,\; \alpha/V_0 = -4.8564,\; \beta = 0.0503,\; \sigma_8 = 0.7867,\; S_8 = 0.7900$ |

* **Enseignement clé du Banc 5 :** L'ajout des 22 mesures RSD $f\sigma_8(z)$ lève immédiatement la dégénérescence sur $\Omega_m$ en régime libre ($\Omega_m = 0.3025$ au lieu de $0.3786$), maintient un gain global de $\Delta\chi^2 = -3.04$ (`1450.87` contre `1453.91`) et confirme une amplitude de croissance $S_8 \approx 0.786\text{–}0.790$ pleinement compatible avec les relevés de lentilles faibles et de cisaillement cosmique.

---

## 6. Banc 5 — Perturbations linéaires $f\sigma_8(z)$ & Ajustement conjoint 4 sondes (`1 655` observations)

Intégration numérique de l'équation différentielle exacte de croissance linéaire des perturbations de matière :
$$D''(a) + \left(\frac{3}{a} + \frac{E'(a)}{E(a)}\right) D'(a) - \frac{3\,\Omega_m}{2\,a^5\,E^2(a)}\,D(a) = 0, \qquad f\sigma_8(z) = \sigma_{8,0}\,\frac{a\,D'(a)}{D(1)},$$
avec correction d'Alcock-Paczyński sur **22 mesures RSD indépendantes** ($z \in [0.02, 1.944]$), combinées aux **1 590 SNe Ia Pantheon+** (covariance complète `STAT+SYS`), aux **12 points BAO DESI** et aux **31 chronomètres cosmiques $H(z)$** (`1 655` observations au total) :

### Partie A — Croissance RSD $f\sigma_8(z)$ seule (`22` observations)

| Modèle | $\chi^2_{\text{RSD}}$ | $\text{dof}$ | $\Omega_m$ | $\sigma_8$ | $S_8 = \sigma_8 \sqrt{\Omega_m / 0.3}$ |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **$\Lambda\text{CDM}$ plat** | `15.54` | `20` | `0.1753` | `0.9489` | `0.7254` |
| **Friedmann couplé + PDE 079 Critique** ($\alpha\beta = \frac{5}{2}V_0$) | `15.61` | `19` | `0.1767` ($\beta = 7.6348$) | `0.9415` | `0.7226` |

### Partie B — Ajustement conjoint 4 sondes (`1 655` observations)

| Modèle cosmologique | $k$ | $\chi^2_{\text{tot}}$ | Détail (`SN + BAO + CC + RSD`) | $\Delta \chi^2$ | $\Delta \text{AIC}$ | $\Delta \text{BIC}$ | Paramètres ajustés ($\Omega_m, \sigma_8, S_8$) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| **$\Lambda\text{CDM}$ plat (référence)** | `5` | **`1453.91`** | `1405.6 + 13.43 + 14.55 + 20.37` | `0.00` | `0.00` | `0.00` | $H_0 = 68.75,\; \Omega_m = 0.3063,\; \sigma_8 = 0.7773,\; S_8 = 0.7854$ |
| **Friedmann couplé + PDE 079 Critique** ($\alpha\beta = \frac{5}{2}V_0$) | `6` | **`1454.84`** | `1406.0 + 13.58 + 14.57 + 20.74` | **`+0.93`** | `+2.93` | `+8.34` | $H_0 = 68.69,\; \Omega_m = 0.3126,\; \beta = 4.7676,\; \sigma_8 = 0.7697,\; S_8 = 0.7858$ |
| **Friedmann couplé + PDE 079 Libre** | `7` | **`1450.87`** | `1403.5 + 12.47 + 14.83 + 20.10` | **`-3.04`** | **`+0.96`** | `+11.78` | $H_0 = 68.31,\; \Omega_m = 0.3025,\; \alpha/V_0 = -4.8564,\; \beta = 0.0503,\; \sigma_8 = 0.7867,\; S_8 = 0.7900$ |

* **Enseignement clé du Banc 5 :** L'ajout des 22 mesures RSD $f\sigma_8(z)$ lève immédiatement la dégénérescence sur $\Omega_m$ en régime libre ($\Omega_m = 0.3025$ au lieu de $0.3786$), maintient un gain global de $\Delta\chi^2 = -3.04$ (`1450.87` contre `1453.91`) et confirme une amplitude de croissance $S_8 \approx 0.786\text{–}0.790$ pleinement compatible avec les relevés de lentilles faibles et de cisaillement cosmique.

---

## 6. Banc 5 — Perturbations linéaires $f\sigma_8(z)$ & Ajustement conjoint 4 sondes (`1 655` observations)

Intégration numérique de l'équation différentielle exacte de croissance linéaire des perturbations de matière :
$$D''(a) + \left(\frac{3}{a} + \frac{E'(a)}{E(a)}\right) D'(a) - \frac{3\,\Omega_m}{2\,a^5\,E^2(a)}\,D(a) = 0, \qquad f\sigma_8(z) = \sigma_{8,0}\,\frac{a\,D'(a)}{D(1)},$$
avec correction d'Alcock-Paczyński sur **22 mesures RSD indépendantes** ($z \in [0.02, 1.944]$), combinées aux **1 590 SNe Ia Pantheon+** (covariance complète `STAT+SYS`), aux **12 points BAO DESI** et aux **31 chronomètres cosmiques $H(z)$** (`1 655` observations au total) :

### Partie A — Croissance RSD $f\sigma_8(z)$ seule (`22` observations)

| Modèle | $\chi^2_{\text{RSD}}$ | $\text{dof}$ | $\Omega_m$ | $\sigma_8$ | $S_8 = \sigma_8 \sqrt{\Omega_m / 0.3}$ |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **$\Lambda\text{CDM}$ plat** | `15.54` | `20` | `0.1753` | `0.9489` | `0.7254` |
| **Friedmann couplé + PDE 079 Critique** ($\alpha\beta = \frac{5}{2}V_0$) | `15.61` | `19` | `0.1767` ($\beta = 7.6348$) | `0.9415` | `0.7226` |

### Partie B — Ajustement conjoint 4 sondes (`1 655` observations)

| Modèle cosmologique | $k$ | $\chi^2_{\text{tot}}$ | Détail (`SN + BAO + CC + RSD`) | $\Delta \chi^2$ | $\Delta \text{AIC}$ | $\Delta \text{BIC}$ | Paramètres ajustés ($\Omega_m, \sigma_8, S_8$) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| **$\Lambda\text{CDM}$ plat (référence)** | `5` | **`1453.91`** | `1405.6 + 13.43 + 14.55 + 20.37` | `0.00` | `0.00` | `0.00` | $H_0 = 68.75,\; \Omega_m = 0.3063,\; \sigma_8 = 0.7773,\; S_8 = 0.7854$ |
| **Friedmann couplé + PDE 079 Critique** ($\alpha\beta = \frac{5}{2}V_0$) | `6` | **`1454.84`** | `1406.0 + 13.58 + 14.57 + 20.74` | **`+0.93`** | `+2.93` | `+8.34` | $H_0 = 68.69,\; \Omega_m = 0.3126,\; \beta = 4.7676,\; \sigma_8 = 0.7697,\; S_8 = 0.7858$ |
| **Friedmann couplé + PDE 079 Libre** | `7` | **`1450.87`** | `1403.5 + 12.47 + 14.83 + 20.10` | **`-3.04`** | **`+0.96`** | `+11.78` | $H_0 = 68.31,\; \Omega_m = 0.3025,\; \alpha/V_0 = -4.8564,\; \beta = 0.0503,\; \sigma_8 = 0.7867,\; S_8 = 0.7900$ |

* **Enseignement clé du Banc 5 :** L'ajout des 22 mesures RSD $f\sigma_8(z)$ lève immédiatement la dégénérescence sur $\Omega_m$ en régime libre ($\Omega_m = 0.3025$ au lieu de $0.3786$), maintient un gain global de $\Delta\chi^2 = -3.04$ (`1450.87` contre `1453.91`) et confirme une amplitude de croissance $S_8 \approx 0.786\text{–}0.790$ pleinement compatible avec les relevés de lentilles faibles et de cisaillement cosmique.

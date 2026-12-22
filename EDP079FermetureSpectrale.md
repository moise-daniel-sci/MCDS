# Fermeture spectrale dissipative de l'EDP 079

## Résultat et domaine de validité

On considère l'EDP 079 sur `(0,T) × (0,L)`, avec conditions encastrées
et base propre biharmonique encastrée. Le résultat suivant concerne le
régime coercif et la condition de petitesse virielle explicite ci-dessous ;
il ne prétend pas résoudre le problème pour des données arbitraires hors
de ce régime.

Soient `L,T,ρ,ν,ε > 0`, `γ,c ≥ 0` et `κ ∈ ℝ`. On suppose
`P : ℝ → ℝ` dérivable, `P ≥ 0`, `P' = -Vprime` et
`Vprime ∈ C¹(ℝ)`. Le déplacement initial est donné dans la complétion
encastrée pour la norme de courbure et la vitesse initiale dans
`L²(0,L)`. Leur énergie exacte est

```text
E₀ = ∫₀ᴸ [ρ |u₁|²/2 + ε |u₀,xx|²/2
           + c |u₀,x|² |u₀,xx|²/2 + P(u₀)] dx.
```

Posons `Cᵥ = edp079VirialA2Constant` et supposons

```text
4 |c| L · (2 max(L P(0), E₀) exp(|κ| L T / √(ρε)) / ε) · Cᵥ < ε.   (1)
```

**Théorème de réalisation.** Sous ces hypothèses, il existe une famille
de trajectoires de Galerkin et une extraction strictement croissante sur
laquelle :

1. chaque trajectoire satisfait les équations modales de Galerkin sur
   `[0,T]` ;
2. les cinq champs limites `(u,p,w,v,q)` définissent une solution faible,
   avec `p = uₓ`, `w = uₓₓ`, `v = uₜ` et `q = uₜₓ` au sens faible ;
3. cette solution possède la réalisation spectrale P7 : identités de
   Parseval, équations et bilans modaux exacts et bilans de jauge sur
   chaque fenêtre finie ;
4. `uₙ,tx → q` et `uₙ,t → v` fortement dans `L²((0,T) × (0,L))` ;
5. pour tout `η > 0`, il existe `δ > 0` tel que, pour tous les indices
   de l'extraction et tous `t ∈ [0,T]` vérifiant `T-t < δ`,

   ```text
   ∫ₜᵀ ∫₀ᴸ |uₙ,tx|² dx ds < η ;
   ```

6. le bilan énergétique faible complet, potentiel et travail de transport
   compris, est une égalité : pour tout test `φ` de
   `EDP079P5EnergyTest T`,

   ```text
   ∫₀ᵀ -φ'(t) E(t) dt
     + ∫₀ᵀ φ(t) ∫₀ᴸ [νq² + γv² + κpv] dx dt = φ(0) E₀,
   E(t) = ∫₀ᴸ [ρv²/2 + εw²/2 + c p²w²/2 + P(u)] dx.
   ```

7. l'énergie totale des approximations au temps `T` converge vers
   l'énergie de bilan

   ```text
   E₀ - ∫₀ᵀ ∫₀ᴸ [νq² + γv² + κpv] dx dt.
   ```

Les tests sont réguliers au sens de la structure Lean, non négatifs,
non croissants et nuls en `T`. La présence du terme signé `κpv` est
essentielle : il n'est pas assimilé à une dissipation positive.
La condition (1) est automatiquement satisfaite lorsque `c = 0`.
Le théorème `edp079P7_spectral_energy_equality_of_physical_balance`
transpose cette égalité en séries modales par Parseval, sur la même limite ;
les termes de potentiel, d'induration et de transport restent explicites.

L'énoncé formel exact est
[`edp079Galerkin_energy_datum_spectral_H2_H3`](./EDP079GalerkinBendingChainP9.lean).
Il ne suppose ni solution limite préalable, ni bornes de Galerkin
externes, ni récupération dissipative ou contrôle de queue en entrée.
La donnée initiale, les signes et (1) sont des hypothèses effectives,
non des conclusions du théorème.

## Mécanisme de preuve

La préparation spectrale des données conserve la petitesse stricte après
une modification d'un nombre fini de phases. Les équations finies et une
estimation d'énergie avec le facteur exponentiel de (1) donnent les bornes
uniformes de courbure et de vitesse. La compacité virielle et la densité
de la base produisent les cinq champs, l'équation faible et la réalisation
spectrale sur une première extraction.

Les chaînes cinétique, de flexion et d'induration, ainsi que la chaîne du
potentiel, donnent le bilan faible énergétique exact. La récupération
visqueuse est d'abord obtenue sur tout sous-cylindre strictement intérieur.
Le bilan de Galerkin à temps fixé identifie alors la limite des énergies
intérieures à une énergie de bilan continue jusqu'à `T`.

La chaîne du potentiel jusqu'à `T` et le bilan mécanique des traces
identifient l'énergie physique terminale complète à cette énergie de
bilan. La minoration de l'énergie terminale par les énergies de Galerkin
et le bilan fini excluent ensuite la queue dissipative terminale. Le
raccord de cette queue avec la récupération intérieure donne la convergence
forte globale de `uₙ,tx`. Les extractions nécessaires sont composées dans
le même indice final.

Les étapes terminales sont formalisées notamment par
[`EDP079P4ModalLimit.terminal_full_energy_balance`](./EDP079GalerkinBendingChainP9.lean),
[`EDP079P4ModalLimit.concrete_terminal_tail_of_terminal_balance`](./EDP079GalerkinBendingChainP9.lean)
et [`edp079Galerkin_concrete_H2_H3_refined`](./EDP079GalerkinBendingChainP9.lean).
Le théorème de trace terminale énonce explicitement ses hypothèses de
trace et de bilan mécanique ; celles-ci sont construites dans la preuve de
récupération.

## Portée exacte

Dans le cadre de (1), H1, H2, H3 et H4 sont obtenus sur une même
extraction et la dynamique faible hérite des identités spectrales P7.
H3 exclut une concentration terminale **de dissipation visqueuse** sur
cette extraction. Cette conclusion ne dit pas, à elle seule, que toutes
les composantes des traces énergétiques terminales convergent fortement.
L'égalité énergétique affichée est une égalité faible testée ; il ne faut
pas la confondre avec une assertion non formulée de convergence forte
terminale de chaque champ. Le cas général hors des hypothèses du théorème
et l'unicité ne sont pas établis par cet énoncé.

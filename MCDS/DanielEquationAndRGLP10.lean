module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import MCDS.EDP079AcousticMetricP10

@[expose] public section

/-!
# DanielEquationAndRGLP10.lean
Formalisation Lean 4 de la **Relativité Gravitationnelle Locale (RGL)** et de
**l'Équation de Daniel** : `m = E / (c_loc)²` (Moïse Daniel, Zenodo 2026,
DOI : 10.5281/zenodo.21505742 / 10.5281/zenodo.21502142).

Certifie :
1. L'équation fondamentale de Daniel `danielEffectiveMass E c_loc = E / c_loc ^ 2`.
2. L'amplification quadratique d'inertie par l'indice de réfraction du vide actif
   `n = c / c_loc` (`danielMass_eq_refractive_sq`).
3. Le Principe de Correspondance (`correspondence_cold_vacuum_limit` : pour `n = 1`,
   `m = E / c²`).
4. L'identité exacte entre le Potentiel Effectif Réfractif de Daniel et le potentiel
   effectif géométrique de Schwarzschild pour `n(r)² = (1 - R_s / r)⁻¹`.
-/

namespace DanielRGL

/-- Équation de Daniel : masse effective perçue d'une énergie confinée `E`
    dans un vide actif de vitesse de phase locale `c_loc`. -/
noncomputable def danielEffectiveMass (E c_loc : ℝ) : ℝ :=
  E / c_loc ^ 2

/-- Indice de réfraction scalaire effectif du vide actif : `n = c / c_loc`. -/
noncomputable def vacuumRefractiveIndex (c c_loc : ℝ) : ℝ :=
  c / c_loc

/-- Potentiel effectif réfractif de Daniel :
    `V_eff(r) = (L₀² / (2 * m₀² * n_sq * r²)) - (G * M / r)`. -/
noncomputable def danielRefractivePotential (L0 m0 G M r n_sq : ℝ) : ℝ :=
  (L0 ^ 2 / (2 * m0 ^ 2 * n_sq * r ^ 2)) - (G * M / r)

/-- Potentiel effectif géométrique de Schwarzschild en Relativité Générale :
    `V_GR(r) = (L₀² / (2 * m₀² * r²)) * (1 - R_s / r) - (G * M / r)`. -/
noncomputable def schwarzschildEffectivePotential (L0 m0 G M R_s r : ℝ) : ℝ :=
  (L0 ^ 2 / (2 * m0 ^ 2 * r ^ 2)) * (1 - R_s / r) - (G * M / r)

-- THÉORÈME 1 (Amplification Quadratique d'Inertie par l'Indice de Réfraction du Vide) :
-- `m_eff = n² * (E / c²)` dès que `c ≠ 0` et `c_loc ≠ 0`.
theorem danielMass_eq_refractive_sq {E c c_loc : ℝ} (hc : c ≠ 0) (hcloc : c_loc ≠ 0) :
    danielEffectiveMass E c_loc = (vacuumRefractiveIndex c c_loc) ^ 2 * (E / c ^ 2) := by
  unfold danielEffectiveMass vacuumRefractiveIndex
  field_simp [hc, hcloc]

-- THÉORÈME 2 (Collapse de `c_loc` ⇒ Alourdissement de l'Énergie Confinée) :
-- Si l'activité du vide ralentit localement la lumière (`0 < c_loc < c`) et `E > 0`,
-- alors la masse effective dépasse strictement la masse asymptotique `E / c²`.
theorem vacuum_slowdown_amplifies_mass {E c c_loc : ℝ}
    (hE : 0 < E) (hcloc_pos : 0 < c_loc) (hslow : c_loc < c) :
    E / c ^ 2 < danielEffectiveMass E c_loc := by
  unfold danielEffectiveMass
  have hc_pos : 0 < c := lt_trans hcloc_pos hslow
  have hsq : c_loc ^ 2 < c ^ 2 := sq_lt_sq.mpr (by
    rw [abs_of_pos hcloc_pos, abs_of_pos hc_pos]
    exact hslow)
  exact div_lt_div_of_pos_left hE (sq_pos_of_pos hcloc_pos) hsq

-- THÉORÈME 3 (Principe de Correspondance — Limite du Vide Froid Asymptotique `c_loc = c`) :
theorem correspondence_cold_vacuum_limit (E c : ℝ) :
    danielEffectiveMass E c = E / c ^ 2 := rfl

-- THÉORÈME 4 (Isomorphisme Exact avec le Potentiel Effectif de Schwarzschild) :
-- Lorsque l'indice réfractif du vide actif vérifie `n(r)² = (1 - R_s / r)⁻¹`
-- (avec `1 - R_s / r ≠ 0`), le potentiel réfractif de Daniel est identique au potentiel
-- effectif de Schwarzschild sans courbure d'espace-temps postulée.
theorem daniel_potential_equals_schwarzschild
    {L0 m0 G M R_s r n_sq : ℝ}
    (hm0 : m0 ≠ 0) (hr : r ≠ 0)
    (h_lapse : 1 - R_s / r ≠ 0)
    (h_index : n_sq = (1 - R_s / r)⁻¹) :
    danielRefractivePotential L0 m0 G M r n_sq =
      schwarzschildEffectivePotential L0 m0 G M R_s r := by
  unfold danielRefractivePotential schwarzschildEffectivePotential
  rw [h_index]
  have hnsq : (1 - R_s / r)⁻¹ ≠ 0 := inv_ne_zero h_lapse
  field_simp [hm0, hr, hnsq]

-- THÉORÈME 5 (Pont avec la Métrique Acoustique du Vide Actif — EDP079AcousticMetricP10) :
-- Si le vide actif possède une densité `ρ > 0` et une raideur acoustique `C > 0`
-- (avec `C < ρ * c²`), la vitesse acoustique issue de `edp079_acoustic_speed_exists`
-- donne directement `m_eff = E * ρ / C` et amplifie strictement la masse effective.
theorem danielMass_of_acoustic_stiffness
    {E c ρ C : ℝ} (hE : 0 < E) (hc : 0 < c)
    (hρ : 0 < ρ) (hC : 0 < C) (h_subluminal : C < ρ * c ^ 2) :
    ∃ c_loc : ℝ, 0 < c_loc ∧ ρ * c_loc ^ 2 = C ∧
      danielEffectiveMass E c_loc = E * ρ / C ∧
      E / c ^ 2 < danielEffectiveMass E c_loc := by
  obtain ⟨c_loc, hc_loc_pos, h_sq⟩ := EDP079.edp079_acoustic_speed_exists hρ hC
  refine ⟨c_loc, hc_loc_pos, h_sq, ?_, ?_⟩
  · unfold danielEffectiveMass
    have hc_loc_sq : c_loc ^ 2 = C / ρ := by
      have hρ_ne : ρ ≠ 0 := ne_of_gt hρ
      field_simp [hρ_ne]
      linarith
    rw [hc_loc_sq]
    have hC_ne : C ≠ 0 := ne_of_gt hC
    have hρ_ne : ρ ≠ 0 := ne_of_gt hρ
    field_simp [hC_ne, hρ_ne]
  · have h_lt_sq : c_loc ^ 2 < c ^ 2 := by
      nlinarith
    have h_slow : c_loc < c := by
      by_contra h_ge
      have h_le : c ≤ c_loc := not_lt.mp h_ge
      have : c ^ 2 ≤ c_loc ^ 2 := by nlinarith
      linarith
    exact vacuum_slowdown_amplifies_mass hE hc_loc_pos h_slow

#print axioms danielMass_eq_refractive_sq
#print axioms vacuum_slowdown_amplifies_mass
#print axioms correspondence_cold_vacuum_limit
#print axioms daniel_potential_equals_schwarzschild
#print axioms danielMass_of_acoustic_stiffness

/-!
## Dérivation analytique de l'Équation de Daniel depuis la relation de dispersion

On définit indépendamment :
1. L'énergie d'un mode confiné de nombre d'onde `k` dans un vide actif de vitesse
   locale `c_loc` : `E(k) = ℏ * √(c_loc² * k² + ω₀²)`.
2. L'énergie au repos du mode : `E₀ = E(0) = ℏ * ω₀`.
3. La masse inertielle effective définie par la courbure de dispersion
   (inverse de `d²E / dp²` en `p = ℏ k = 0`) :
   `m_inert = ((1 / ℏ²) * deriv (deriv E) 0)⁻¹`.

On **démontre** alors comme un théorème que `m_inert = E₀ / c_loc²`.
-/

/-- Énergie d'un mode confiné de pulsation de coupure `ω₀` dans un vide actif
    de vitesse de phase locale `c_loc` en fonction du nombre d'onde `k`. -/
noncomputable def confinedModeEnergy (hbar omega0 c_loc k : ℝ) : ℝ :=
  hbar * Real.sqrt (c_loc ^ 2 * k ^ 2 + omega0 ^ 2)

/-- Énergie confinée au repos (`k = 0`). -/
noncomputable def confinedModeRestEnergy (hbar omega0 c_loc : ℝ) : ℝ :=
  confinedModeEnergy hbar omega0 c_loc 0

/-- Masse inertielle effective définie indépendamment par la dérivée seconde
    de la relation de dispersion par rapport à l'impulsion `p = ℏ * k` en `k = 0`. -/
noncomputable def dispersiveEffectiveMass (hbar omega0 c_loc : ℝ) : ℝ :=
  ((1 / hbar ^ 2) * deriv (deriv (confinedModeEnergy hbar omega0 c_loc)) 0)⁻¹

lemma confinedModeRestEnergy_eq {hbar omega0 c_loc : ℝ} (homega : 0 < omega0) :
    confinedModeRestEnergy hbar omega0 c_loc = hbar * omega0 := by
  unfold confinedModeRestEnergy confinedModeEnergy
  simp [Real.sqrt_sq homega.le]

lemma confinedModeEnergy_hasDerivAt (hbar omega0 c_loc k : ℝ) (homega : 0 < omega0) :
    HasDerivAt (confinedModeEnergy hbar omega0 c_loc)
      (hbar * (c_loc ^ 2 * k / Real.sqrt (c_loc ^ 2 * k ^ 2 + omega0 ^ 2))) k := by
  have h_pos_val : 0 < c_loc ^ 2 * k ^ 2 + omega0 ^ 2 := by
    have h1 : 0 ≤ c_loc ^ 2 * k ^ 2 := by positivity
    have h2 : 0 < omega0 ^ 2 := sq_pos_of_pos homega
    linarith
  have h_pos : c_loc ^ 2 * k ^ 2 + omega0 ^ 2 ≠ 0 := ne_of_gt h_pos_val
  have h_sqrt_ne : Real.sqrt (c_loc ^ 2 * k ^ 2 + omega0 ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr h_pos_val)
  have h_inner : HasDerivAt (fun x : ℝ => c_loc ^ 2 * x ^ 2 + omega0 ^ 2)
      (2 * c_loc ^ 2 * k) k := by
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * k) k := by
      simpa using (hasDerivAt_pow 2 k)
    have hmul := (hsq.const_mul (c_loc ^ 2)).add (hasDerivAt_const k (omega0 ^ 2))
    convert hmul using 1
    ring
  have h_sqrt := (h_inner.sqrt h_pos).const_mul hbar
  unfold confinedModeEnergy
  convert h_sqrt using 1
  field_simp [h_sqrt_ne]

-- THÉORÈME 6 (Dérivation de l'Équation de Daniel depuis la relation de dispersion) :
-- La masse inertielle effective `((1 / ℏ²) * E''(0))⁻¹` d'un mode confiné satisfaisant
-- `E(k) = ℏ * √(c_loc² * k² + ω₀²)` est rigoureusement égale à `E₀ / c_loc²`.
theorem daniel_equation_derived_from_dispersion
    {hbar omega0 c_loc : ℝ} (hhbar : 0 < hbar) (homega : 0 < omega0) (hcloc : 0 < c_loc) :
    dispersiveEffectiveMass hbar omega0 c_loc =
      danielEffectiveMass (confinedModeRestEnergy hbar omega0 c_loc) c_loc := by
  have h_deriv_fun :
      deriv (confinedModeEnergy hbar omega0 c_loc) =
        fun k : ℝ => hbar * (c_loc ^ 2 * k / Real.sqrt (c_loc ^ 2 * k ^ 2 + omega0 ^ 2)) := by
    ext k
    exact (confinedModeEnergy_hasDerivAt hbar omega0 c_loc k homega).deriv
  have h_num : HasDerivAt (fun k : ℝ => c_loc ^ 2 * k) (c_loc ^ 2) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (c_loc ^ 2)
  have h_den : HasDerivAt (fun k : ℝ => Real.sqrt (c_loc ^ 2 * k ^ 2 + omega0 ^ 2)) 0 0 := by
    have h_pos : c_loc ^ 2 * (0 : ℝ) ^ 2 + omega0 ^ 2 ≠ 0 := by
      simpa using ne_of_gt (sq_pos_of_pos homega)
    have h_inner : HasDerivAt (fun x : ℝ => c_loc ^ 2 * x ^ 2 + omega0 ^ 2)
        (2 * c_loc ^ 2 * (0 : ℝ)) 0 := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * (0 : ℝ)) 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ))
      convert ((hsq.const_mul (c_loc ^ 2)).add (hasDerivAt_const (0 : ℝ) (omega0 ^ 2))) using 1
      ring
    simpa using h_inner.sqrt h_pos
  have h_den_ne : Real.sqrt (c_loc ^ 2 * (0 : ℝ) ^ 2 + omega0 ^ 2) ≠ 0 := by
    simp [Real.sqrt_sq homega.le, homega.ne']
  have h_quot : HasDerivAt
      (fun k : ℝ => hbar * (c_loc ^ 2 * k / Real.sqrt (c_loc ^ 2 * k ^ 2 + omega0 ^ 2)))
      (hbar * (c_loc ^ 2 / omega0)) 0 := by
    have hq := (h_num.div h_den h_den_ne).const_mul hbar
    have h_val :
        hbar * ((c_loc ^ 2 * Real.sqrt (c_loc ^ 2 * (0 : ℝ) ^ 2 + omega0 ^ 2) -
          c_loc ^ 2 * (0 : ℝ) * 0) /
          Real.sqrt (c_loc ^ 2 * (0 : ℝ) ^ 2 + omega0 ^ 2) ^ 2) =
        hbar * (c_loc ^ 2 / omega0) := by
      rw [show c_loc ^ 2 * (0 : ℝ) ^ 2 + omega0 ^ 2 = omega0 ^ 2 by ring,
        Real.sqrt_sq homega.le]
      field_simp [homega.ne']
      ring
    rw [← h_val]
    exact hq
  have h_d2 : deriv (deriv (confinedModeEnergy hbar omega0 c_loc)) 0 =
      hbar * (c_loc ^ 2 / omega0) := by
    rw [h_deriv_fun]
    exact h_quot.deriv
  unfold dispersiveEffectiveMass danielEffectiveMass
  rw [h_d2, confinedModeRestEnergy_eq homega]
  have hhbar_ne : hbar ≠ 0 := ne_of_gt hhbar
  have homega_ne : omega0 ≠ 0 := ne_of_gt homega
  have hcloc_ne : c_loc ≠ 0 := ne_of_gt hcloc
  field_simp [hhbar_ne, homega_ne, hcloc_ne]

#print axioms daniel_equation_derived_from_dispersion

end DanielRGL

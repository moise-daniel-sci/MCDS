import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Passerelle Supraconductivité : Vitesse de Swihart, Effet Meissner & Équation de Daniel
Module : MCDS.MeissnerSwihartBridge
Auteur : Moïse DANIEL — Décembre 2026
-/

namespace MCDS.MeissnerSwihart

structure JosephsonMeissnerParams where
  c        : ℝ
  hbar     : ℝ
  eps_r    : ℝ
  lambda_L : ℝ
  d_ox     : ℝ
  E0       : ℝ
  h_c      : 0 < c
  h_hbar   : 0 < hbar
  h_eps    : 1 < eps_r
  h_lam    : 0 < lambda_L
  h_d      : 0 < d_ox
  h_E0     : 0 < E0

noncomputable def swihartIndexSq (p : JosephsonMeissnerParams) : ℝ :=
  p.eps_r * (1 + 2 * p.lambda_L / p.d_ox)

lemma swihartIndexSq_gt_one (p : JosephsonMeissnerParams) :
    1 < swihartIndexSq p := by
  unfold swihartIndexSq
  have h_ratio : 0 < 2 * p.lambda_L / p.d_ox :=
    div_pos (mul_pos (by norm_num) p.h_lam) p.h_d
  have h_fac : 1 < 1 + 2 * p.lambda_L / p.d_ox := by linarith
  nlinarith [p.h_eps]

lemma swihartIndexSq_pos (p : JosephsonMeissnerParams) :
    0 < swihartIndexSq p := by
  linarith [swihartIndexSq_gt_one p]

noncomputable def swihartVelocity (p : JosephsonMeissnerParams) : ℝ :=
  p.c / Real.sqrt (swihartIndexSq p)

theorem swihart_velocity_subluminal_and_pos (p : JosephsonMeissnerParams) :
    0 < swihartVelocity p ∧ swihartVelocity p < p.c := by
  unfold swihartVelocity
  have hn_pos : 0 < swihartIndexSq p := swihartIndexSq_pos p
  have h_sqrt_pos : 0 < Real.sqrt (swihartIndexSq p) := Real.sqrt_pos.mpr hn_pos
  have h_sqrt_gt1 : 1 < Real.sqrt (swihartIndexSq p) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (swihartIndexSq_gt_one p)
  constructor
  · exact div_pos p.h_c h_sqrt_pos
  · exact (div_lt_iff₀ h_sqrt_pos).mpr (by nlinarith [p.h_c])

noncomputable def danielEffectiveMass (E0 c_loc : ℝ) : ℝ :=
  E0 / (c_loc ^ 2)

theorem fluxon_daniel_mass_amplification (p : JosephsonMeissnerParams) :
    danielEffectiveMass p.E0 (swihartVelocity p) =
      swihartIndexSq p * danielEffectiveMass p.E0 p.c ∧
    danielEffectiveMass p.E0 p.c < danielEffectiveMass p.E0 (swihartVelocity p) := by
  unfold danielEffectiveMass swihartVelocity
  have hn_pos : 0 < swihartIndexSq p := swihartIndexSq_pos p
  have hc_ne : p.c ≠ 0 := p.h_c.ne'
  have h_sq_sqrt : (Real.sqrt (swihartIndexSq p)) ^ 2 = swihartIndexSq p :=
    Real.sq_sqrt hn_pos.le
  have h_eq :
      p.E0 / (p.c / Real.sqrt (swihartIndexSq p)) ^ 2 =
        swihartIndexSq p * (p.E0 / p.c ^ 2) := by
    rw [div_pow, h_sq_sqrt]
    field_simp [hc_ne, hn_pos.ne']
  refine ⟨h_eq, ?_⟩
  rw [h_eq]
  have hm0_pos : 0 < p.E0 / p.c ^ 2 := div_pos p.h_E0 (sq_pos_of_pos p.h_c)
  nlinarith [swihartIndexSq_gt_one p]

noncomputable def londonPhotonMass (p : JosephsonMeissnerParams) : ℝ :=
  p.hbar / (p.lambda_L * p.c)

noncomputable def londonPlasmaFreq (p : JosephsonMeissnerParams) : ℝ :=
  p.c / p.lambda_L

theorem london_photon_mass_daniel_identity (p : JosephsonMeissnerParams) :
    londonPhotonMass p = danielEffectiveMass (p.hbar * londonPlasmaFreq p) p.c ∧
    0 < londonPhotonMass p := by
  unfold londonPhotonMass danielEffectiveMass londonPlasmaFreq
  have hc_ne : p.c ≠ 0 := p.h_c.ne'
  have hlam_ne : p.lambda_L ≠ 0 := p.h_lam.ne'
  constructor
  · field_simp [hc_ne, hlam_ne]
  · exact div_pos p.h_hbar (mul_pos p.h_lam p.h_c)

#print axioms swihart_velocity_subluminal_and_pos
#print axioms fluxon_daniel_mass_amplification
#print axioms london_photon_mass_daniel_identity

end MCDS.MeissnerSwihart

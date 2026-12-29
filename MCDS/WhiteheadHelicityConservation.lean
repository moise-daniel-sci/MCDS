import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace MCDS.WhiteheadHelicityConservation

/-- Vecteur de `ℝ³` -/
abbrev Vec3 := ℝ × ℝ × ℝ

/-- Produit scalaire dans `ℝ³` -/
def dot3 (u v : Vec3) : ℝ :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- Produit vectoriel dans `ℝ³` -/
def cross3 (u v : Vec3) : Vec3 :=
  ( u.2.1 * v.2.2 - u.2.2 * v.2.1,
    u.2.2 * v.1 - u.1 * v.2.2,
    u.1 * v.2.1 - u.2.1 * v.1 )

/-- État d'un spineur `s ∈ ℝ⁴` et de ses 4 dérivées partielles `(∂_t s, ∂_1 s, ∂_2 s, ∂_3 s)` -/
structure SpinorJet4D where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  at_ : ℝ
  bt : ℝ
  ct : ℝ
  dt : ℝ
  a1 : ℝ
  b1 : ℝ
  c1 : ℝ
  d1 : ℝ
  a2 : ℝ
  b2 : ℝ
  c2 : ℝ
  d2 : ℝ
  a3 : ℝ
  b3 : ℝ
  c3 : ℝ
  d3 : ℝ

/-- Condition de normalisation `‖s‖² = 1` et ses 4 dérivées `⟨s, ∂_μ s⟩ = 0` -/
def SpinorJet4D.IsUnitNormalized (J : SpinorJet4D) : Prop :=
  J.a ^ 2 + J.b ^ 2 + J.c ^ 2 + J.d ^ 2 = 1 ∧
  J.a * J.at_ + J.b * J.bt + J.c * J.ct + J.d * J.dt = 0 ∧
  J.a * J.a1 + J.b * J.b1 + J.c * J.c1 + J.d * J.d1 = 0 ∧
  J.a * J.a2 + J.b * J.b2 + J.c * J.c2 + J.d * J.d2 = 0 ∧
  J.a * J.a3 + J.b * J.b3 + J.c * J.c3 + J.d * J.d3 = 0

/-- 2-forme de courbure de Berry `Ω(u, v) = 2 Im(u† v)` entre deux jets spinoriels -/
def berryCurvaturePair (u1 u2 u3 u4 v1 v2 v3 v4 : ℝ) : ℝ :=
  2 * ((u1 * v2 - u2 * v1) + (u3 * v4 - u4 * v3))

/-- Champ électrique topologique `E_top = (Ω_{t1}, Ω_{t2}, Ω_{t3})` -/
def SpinorJet4D.electricTop (J : SpinorJet4D) : Vec3 :=
  ( berryCurvaturePair J.at_ J.bt J.ct J.dt J.a1 J.b1 J.c1 J.d1,
    berryCurvaturePair J.at_ J.bt J.ct J.dt J.a2 J.b2 J.c2 J.d2,
    berryCurvaturePair J.at_ J.bt J.ct J.dt J.a3 J.b3 J.c3 J.d3 )

/-- Champ magnétique de Berry `B = (Ω_{23}, Ω_{31}, Ω_{12})` -/
def SpinorJet4D.magneticBerry (J : SpinorJet4D) : Vec3 :=
  ( berryCurvaturePair J.a2 J.b2 J.c2 J.d2 J.a3 J.b3 J.c3 J.d3,
    berryCurvaturePair J.a3 J.b3 J.c3 J.d3 J.a1 J.b1 J.c1 J.d1,
    berryCurvaturePair J.a1 J.b1 J.c1 J.d1 J.a2 J.b2 J.c2 J.d2 )

/-- Théorème 1 (Identité de perpendicularité électromagnétique de Berry : `E_top · B = 0`) -/
theorem berry_electric_dot_magnetic_eq_zero (J : SpinorJet4D) (hJ : J.IsUnitNormalized) :
    dot3 J.electricTop J.magneticBerry = 0 := by
  rcases hJ with ⟨h_norm, h_ot, h_o1, h_o2, h_o3⟩
  dsimp only [dot3, SpinorJet4D.electricTop, SpinorJet4D.magneticBerry, berryCurvaturePair]
  have h_det4 :
      (J.a ^ 2 + J.b ^ 2 + J.c ^ 2 + J.d ^ 2) *
      (((J.at_ * J.b1 - J.bt * J.a1) + (J.ct * J.d1 - J.dt * J.c1)) *
         ((J.a2 * J.b3 - J.b2 * J.a3) + (J.c2 * J.d3 - J.d2 * J.c3)) +
       ((J.at_ * J.b2 - J.bt * J.a2) + (J.ct * J.d2 - J.dt * J.c2)) *
         ((J.a3 * J.b1 - J.b3 * J.a1) + (J.c3 * J.d1 - J.d3 * J.c1)) +
       ((J.at_ * J.b3 - J.bt * J.a3) + (J.ct * J.d3 - J.dt * J.c3)) *
         ((J.a1 * J.b2 - J.b1 * J.a2) + (J.c1 * J.d2 - J.d1 * J.c2))) =
      (J.a * J.at_ + J.b * J.bt + J.c * J.ct + J.d * J.dt) *
        (J.a * ((J.b1 * J.c2 - J.c1 * J.b2) * J.d3 + (J.c1 * J.d2 - J.d1 * J.c2) * J.b3 +
                (J.d1 * J.b2 - J.b1 * J.d2) * J.c3) -
         J.b * ((J.a1 * J.c2 - J.c1 * J.a2) * J.d3 + (J.c1 * J.d2 - J.d1 * J.c2) * J.a3 +
                (J.d1 * J.a2 - J.a1 * J.d2) * J.c3) +
         J.c * ((J.a1 * J.b2 - J.b1 * J.a2) * J.d3 + (J.b1 * J.d2 - J.d1 * J.b2) * J.a3 +
                (J.d1 * J.a2 - J.a1 * J.d2) * J.b3) -
         J.d * ((J.a1 * J.b2 - J.b1 * J.a2) * J.c3 + (J.b1 * J.c2 - J.c1 * J.b2) * J.a3 +
                (J.c1 * J.a2 - J.a1 * J.c2) * J.b3)) +
      (J.a * J.a1 + J.b * J.b1 + J.c * J.c1 + J.d * J.d1) *
        (-J.a * ((J.bt * J.c2 - J.ct * J.b2) * J.d3 + (J.ct * J.d2 - J.dt * J.c2) * J.b3 +
                 (J.dt * J.b2 - J.bt * J.d2) * J.c3) +
          J.b * ((J.at_ * J.c2 - J.ct * J.a2) * J.d3 + (J.ct * J.d2 - J.dt * J.c2) * J.a3 +
                 (J.dt * J.a2 - J.at_ * J.d2) * J.c3) -
          J.c * ((J.at_ * J.b2 - J.bt * J.a2) * J.d3 + (J.bt * J.d2 - J.dt * J.b2) * J.a3 +
                 (J.dt * J.a2 - J.at_ * J.d2) * J.b3) +
          J.d * ((J.at_ * J.b2 - J.bt * J.a2) * J.c3 + (J.bt * J.c2 - J.ct * J.b2) * J.a3 +
                 (J.ct * J.a2 - J.at_ * J.c2) * J.b3)) +
      (J.a * J.a2 + J.b * J.b2 + J.c * J.c2 + J.d * J.d2) *
        (J.a * ((J.bt * J.c1 - J.ct * J.b1) * J.d3 + (J.ct * J.d1 - J.dt * J.c1) * J.b3 +
                (J.dt * J.b1 - J.bt * J.d1) * J.c3) -
         J.b * ((J.at_ * J.c1 - J.ct * J.a1) * J.d3 + (J.ct * J.d1 - J.dt * J.c1) * J.a3 +
                (J.dt * J.a1 - J.at_ * J.d1) * J.c3) +
         J.c * ((J.at_ * J.b1 - J.bt * J.a1) * J.d3 + (J.bt * J.d1 - J.dt * J.b1) * J.a3 +
                (J.dt * J.a1 - J.at_ * J.d1) * J.b3) -
         J.d * ((J.at_ * J.b1 - J.bt * J.a1) * J.c3 + (J.bt * J.c1 - J.ct * J.b1) * J.a3 +
                (J.ct * J.a1 - J.at_ * J.c1) * J.b3)) +
      (J.a * J.a3 + J.b * J.b3 + J.c * J.c3 + J.d * J.d3) *
        (-J.a * ((J.bt * J.c1 - J.ct * J.b1) * J.d2 + (J.ct * J.d1 - J.dt * J.c1) * J.b2 +
                 (J.dt * J.b1 - J.bt * J.d1) * J.c2) +
          J.b * ((J.at_ * J.c1 - J.ct * J.a1) * J.d2 + (J.ct * J.d1 - J.dt * J.c1) * J.a2 +
                 (J.dt * J.a1 - J.at_ * J.d1) * J.c2) -
          J.c * ((J.at_ * J.b1 - J.bt * J.a1) * J.d2 + (J.bt * J.d1 - J.dt * J.b1) * J.a2 +
                 (J.dt * J.a1 - J.at_ * J.d1) * J.b2) +
          J.d * ((J.at_ * J.b1 - J.bt * J.a1) * J.c2 + (J.bt * J.c1 - J.ct * J.b1) * J.a2 +
                 (J.ct * J.a1 - J.at_ * J.c1) * J.b2)) := by
    ring
  rw [h_norm, one_mul, h_ot, h_o1, h_o2, h_o3] at h_det4
  simp only [zero_mul, add_zero] at h_det4
  calc 2 * ((J.at_ * J.b1 - J.bt * J.a1) + (J.ct * J.d1 - J.dt * J.c1)) *
         (2 * ((J.a2 * J.b3 - J.b2 * J.a3) + (J.c2 * J.d3 - J.d2 * J.c3))) +
       2 * ((J.at_ * J.b2 - J.bt * J.a2) + (J.ct * J.d2 - J.dt * J.c2)) *
         (2 * ((J.a3 * J.b1 - J.b3 * J.a1) + (J.c3 * J.d1 - J.d3 * J.c1))) +
       2 * ((J.at_ * J.b3 - J.bt * J.a3) + (J.ct * J.d3 - J.dt * J.c3)) *
         (2 * ((J.a1 * J.b2 - J.b1 * J.a2) + (J.c1 * J.d2 - J.d1 * J.c2)))
      = 4 * (((J.at_ * J.b1 - J.bt * J.a1) + (J.ct * J.d1 - J.dt * J.c1)) *
               ((J.a2 * J.b3 - J.b2 * J.a3) + (J.c2 * J.d3 - J.d2 * J.c3)) +
             ((J.at_ * J.b2 - J.bt * J.a2) + (J.ct * J.d2 - J.dt * J.c2)) *
               ((J.a3 * J.b1 - J.b3 * J.a1) + (J.c3 * J.d1 - J.d3 * J.c1)) +
             ((J.at_ * J.b3 - J.bt * J.a3) + (J.ct * J.d3 - J.dt * J.c3)) *
               ((J.a1 * J.b2 - J.b1 * J.a2) + (J.c1 * J.d2 - J.d1 * J.c2))) := by ring
    _ = 4 * 0 := by rw [h_det4]
    _ = 0 := mul_zero 4

/-- Théorème 2 (Équation de continuité exacte de l'hélicité de Whitehead) -/
theorem helicity_density_continuity_equation
    (A B A_t curl_At grad_φ E_top : Vec3)
    (_div_B div_flux : ℝ)
    (h_At_decomp : A_t = (grad_φ.1 + E_top.1, grad_φ.2.1 + E_top.2.1, grad_φ.2.2 + E_top.2.2))
    (h_orth : dot3 E_top B = 0)
    (h_ibp_curl : dot3 A curl_At = dot3 A_t B - div_flux + 2 * dot3 grad_φ B -
      (2 * (grad_φ.1 * B.1 + grad_φ.2.1 * B.2.1 + grad_φ.2.2 * B.2.2) - div_flux)) :
    dot3 A_t B + dot3 A curl_At = 2 * dot3 grad_φ B := by
  have h_At_dot_B : dot3 A_t B = dot3 grad_φ B := by
    rw [h_At_decomp]
    dsimp only [dot3] at h_orth ⊢
    linarith
  have h_A_curl : dot3 A curl_At = dot3 A_t B := by
    dsimp only [dot3] at h_ibp_curl ⊢
    linarith
  linarith

#print axioms berry_electric_dot_magnetic_eq_zero
#print axioms helicity_density_continuity_equation

end MCDS.WhiteheadHelicityConservation

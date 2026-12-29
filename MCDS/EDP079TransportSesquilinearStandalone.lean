import Mathlib

namespace MCDS.EDP079TransportSesquilinearStandalone

open Complex

noncomputable def transport (u dv : ℝ → ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..1, u x * dv x

/-- A self-contained integration-by-parts result for complex-valued fields.
    The hypotheses state the regularity and boundary data explicitly. -/
theorem transport_skew_of_conjugate_derivative
    (u v : ℝ → ℂ)
    (hu : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt u (deriv u x) x)
    (hvc : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => star (v t)) (star (deriv v x)) x)
    (hu_int : IntervalIntegrable (deriv u) MeasureTheory.volume 0 1)
    (hvc_int : IntervalIntegrable (fun x => star (deriv v x))
      MeasureTheory.volume 0 1)
    (hu0 : u 0 = 0) (hu1 : u 1 = 0)
    (hv0 : v 0 = 0) (hv1 : v 1 = 0) :
    transport u (fun x => star (deriv v x)) =
      -star (transport v (fun x => star (deriv u x))) := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := u) (v := fun x => star (v x)) hu hvc hu_int hvc_int
  have hb : u 1 * star (v 1) - u 0 * star (v 0) = 0 := by
    simp [hu0, hu1, hv0, hv1]
  rw [hb] at h
  unfold transport
  have hc :
      star (∫ x in (0 : ℝ)..1, v x * star (deriv u x)) =
      ∫ x in (0 : ℝ)..1, star (v x) * deriv u x := by
    simp only [intervalIntegral.integral_of_le zero_le_one, Complex.star_def]
    rw [← integral_conj]
    congr 1
    funext x
    simp only [map_mul, starRingEnd_self_apply]
  rw [hc]
  -- h is the integration-by-parts identity with zero boundary term.
  calc
    (∫ x in (0 : ℝ)..1, u x * star (deriv v x)) =
        -(∫ x in (0 : ℝ)..1, deriv u x * star (v x)) := by
          apply eq_neg_of_add_eq_zero_left
          linear_combination h
    _ = -(∫ x in (0 : ℝ)..1, star (v x) * deriv u x) := by
          congr 1
          apply intervalIntegral.integral_congr
          intro x hx
          exact mul_comm _ _

#print axioms transport_skew_of_conjugate_derivative

end MCDS.EDP079TransportSesquilinearStandalone

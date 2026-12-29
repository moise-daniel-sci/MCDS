import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace MCDS.DissipativeComplexStructure

open Matrix

variable {R : Type*} [CommRing R]

def phaseGenerator (K G : R) : Matrix (Fin 2) (Fin 2) R :=
  !![0, 1; -K, -2 * G]

def dissipativeComplexJ (K G Ω_inv : R) : Matrix (Fin 2) (Fin 2) R :=
  !![Ω_inv * G, Ω_inv; -K * Ω_inv, -Ω_inv * G]

theorem dissipativeComplexJ_sq_eq_neg_one
    (K G Ω Ω_inv : R) (h_disc : Ω ^ 2 = K - G ^ 2) (h_inv : Ω * Ω_inv = 1) :
    dissipativeComplexJ K G Ω_inv * dissipativeComplexJ K G Ω_inv = -1 := by
  have hK : K = Ω ^ 2 + G ^ 2 := by
    calc K = (K - G ^ 2) + G ^ 2 := by ring
      _ = Ω ^ 2 + G ^ 2 := by rw [← h_disc]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dissipativeComplexJ, hK]
  · calc _ = -(Ω * Ω_inv) ^ 2 := by ring
      _ = -1 := by rw [h_inv]; ring
  · ring
  · ring
  · calc _ = -(Ω * Ω_inv) ^ 2 := by ring
      _ = -1 := by rw [h_inv]; ring

theorem phaseGenerator_eq_scalar_plus_omega_J
    (K G Ω Ω_inv : R) (h_inv : Ω * Ω_inv = 1) :
    phaseGenerator K G = (-G) • (1 : Matrix (Fin 2) (Fin 2) R) + Ω • dissipativeComplexJ K G Ω_inv := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phaseGenerator, dissipativeComplexJ]
  · calc (0 : R) = -G + (Ω * Ω_inv) * G := by rw [h_inv]; ring
      _ = _ := by ring
  · exact h_inv.symm
  · calc K = K * (Ω * Ω_inv) := by rw [h_inv]; ring
      _ = _ := by ring
  · calc -(2 * G) = -G + -(Ω * Ω_inv) * G := by rw [h_inv]; ring
      _ = _ := by ring

theorem dissipativeComplexJ_comm_phaseGenerator
    (K G Ω Ω_inv : R) (h_inv : Ω * Ω_inv = 1) :
    dissipativeComplexJ K G Ω_inv * phaseGenerator K G -
      phaseGenerator K G * dissipativeComplexJ K G Ω_inv = 0 := by
  rw [phaseGenerator_eq_scalar_plus_omega_J K G Ω Ω_inv h_inv]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul]
  abel

#print axioms dissipativeComplexJ_sq_eq_neg_one
#print axioms dissipativeComplexJ_comm_phaseGenerator

end MCDS.DissipativeComplexStructure

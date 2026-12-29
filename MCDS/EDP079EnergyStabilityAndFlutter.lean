import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith


namespace MCDS.EDP079EnergyStabilityAndFlutter

open Complex

/-- Évaluation diagonale du crayon spectral sesquilinéaire P(λ) u · ū
    où M > 0 (masse L²), G ≥ 0 (dissipation H¹), K > 0 (rigidité tangente),
    et i * τ (avec τ ∈ ℝ) représente le transport antisymétrique ⟨u', u⟩. -/
noncomputable def diagonalSpectralPencil
    (nu kappa M G K tau : ℝ) (lam : ℂ) : ℂ :=
  (lam ^ 2 + lam) * (M : ℂ) +
  ((nu : ℂ) * lam) * (G : ℂ) +
  (K : ℂ) +
  (kappa : ℂ) * (Complex.I * (tau : ℂ))

/-- Décomposition en parties réelle et imaginaire pour λ = σ + i ω -/
theorem diagonal_pencil_re_im
    (nu kappa M G K tau sigma omega : ℝ) :
    let lam : ℂ := (sigma : ℂ) + Complex.I * (omega : ℂ)
    (diagonalSpectralPencil nu kappa M G K tau lam).re =
      (sigma ^ 2 - omega ^ 2 + sigma) * M + nu * sigma * G + K ∧
    (diagonalSpectralPencil nu kappa M G K tau lam).im =
      (2 * sigma * omega + omega) * M + nu * omega * G + kappa * tau := by
  dsimp [diagonalSpectralPencil]
  constructor
  · simp [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, sq]
  · simp [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, sq]
    left
    ring

/-- Lemme d'annulation : si P(λ) u · ū = 0, alors les bilans réel et imaginaire s'annulent -/
theorem eigenvalue_energy_balance
    (nu kappa M G K tau sigma omega : ℝ)
    (heig : diagonalSpectralPencil nu kappa M G K tau
      ((sigma : ℂ) + Complex.I * (omega : ℂ)) = 0) :
    (sigma ^ 2 - omega ^ 2 + sigma) * M + nu * sigma * G + K = 0 ∧
    (2 * sigma * omega + omega) * M + nu * omega * G + kappa * tau = 0 := by
  have hre := congr_arg Complex.re heig
  have him := congr_arg Complex.im heig
  have hdecomp := diagonal_pencil_re_im nu kappa M G K tau sigma omega
  dsimp at hdecomp
  rw [hdecomp.1, Complex.zero_re] at hre
  rw [hdecomp.2, Complex.zero_im] at him
  exact ⟨hre, him⟩

/-- Théorème IV.1 (Flottement pur à ν = 0) :
    À viscosité nulle, pour toute rigidité coercive K > 0 et masse M > 0,
    une instabilité (σ ≥ 0) ne peut jamais être statique (ω = 0) :
    toute instabilité est nécessairement oscillante (ω ≠ 0). -/
theorem inviscid_instability_is_oscillatory
    (kappa M G K tau sigma omega : ℝ)
    (hM : 0 < M)
    (hK : 0 < K)
    (hsigma : 0 ≤ sigma)
    (heig : diagonalSpectralPencil 0 kappa M G K tau
      ((sigma : ℂ) + Complex.I * (omega : ℂ)) = 0) :
    omega ≠ 0 := by
  intro homega
  obtain ⟨hre, _⟩ := eigenvalue_energy_balance 0 kappa M G K tau sigma omega heig
  rw [homega] at hre
  have hpos1 : 0 ≤ (sigma ^ 2 + sigma) * M := by
    have : 0 ≤ sigma ^ 2 + sigma := by nlinarith
    exact mul_nonneg this (le_of_lt hM)
  linarith

/-- Théorème IV.2 (Restabilisation à forte viscosité — Phase IV.3, sans sorry) :
    Pour tout M > 0, G > 0, K > 0, dès que le transport est borné (|κ * τ| ≤ C_T * G)
    et que la viscosité ν est suffisamment grande (C_T ^ 2 * M ≤ ν ^ 2 * K),
    aucune valeur propre instable (σ ≥ 0) ne peut exister. -/
theorem high_viscosity_restabilization
    (nu kappa M G K tau C_T sigma omega : ℝ)
    (hM : 0 < M)
    (hG : 0 < G)
    (hK : 0 < K)
    (hnu : 0 < nu)
    (hCT : 0 ≤ C_T)
    (htrans : |kappa * tau| ≤ C_T * G)
    (hdom : C_T ^ 2 * M ≤ nu ^ 2 * K)
    (heig : diagonalSpectralPencil nu kappa M G K tau
      ((sigma : ℂ) + Complex.I * (omega : ℂ)) = 0) :
    sigma < 0 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hre, him⟩ := eigenvalue_energy_balance nu kappa M G K tau sigma omega heig
  -- 1. Du bilan réel, ω² * M ≥ K > 0
  have homega_sq : omega ^ 2 * M = (sigma ^ 2 + sigma) * M + nu * sigma * G + K := by
    linarith
  have hpos_terms : 0 ≤ (sigma ^ 2 + sigma) * M + nu * sigma * G := by
    have h1 : 0 ≤ (sigma ^ 2 + sigma) * M := mul_nonneg (by nlinarith) (le_of_lt hM)
    have h2 : 0 ≤ nu * sigma * G := mul_nonneg (mul_nonneg (le_of_lt hnu) hnot) (le_of_lt hG)
    linarith
  have hK_le : K ≤ omega ^ 2 * M := by linarith
  have homega_ne : omega ≠ 0 := by
    intro homega
    rw [homega] at hK_le
    linarith
  -- 2. Du bilan imaginaire, |ω| * ((2σ + 1) M + ν G) = |κ * τ| ≤ C_T * G
  have hcoeff_pos : 0 < (2 * sigma + 1) * M + nu * G := by
    have h1 : 0 < (2 * sigma + 1) * M := mul_pos (by linarith) hM
    have h2 : 0 < nu * G := mul_pos hnu hG
    linarith
  have him_eq : omega * ((2 * sigma + 1) * M + nu * G) = -(kappa * tau) := by
    linarith
  have habs : |omega| * ((2 * sigma + 1) * M + nu * G) = |kappa * tau| := by
    calc |omega| * ((2 * sigma + 1) * M + nu * G)
        = |omega| * |(2 * sigma + 1) * M + nu * G| := by rw [abs_of_pos hcoeff_pos]
      _ = |omega * ((2 * sigma + 1) * M + nu * G)| := (abs_mul _ _).symm
      _ = |-(kappa * tau)| := by rw [him_eq]
      _ = |kappa * tau| := abs_neg _
  -- 3. Donc |ω| * (ν * G) < C_T * G, d'où |ω| * ν < C_T
  have h1 : |omega| * (nu * G) < |omega| * ((2 * sigma + 1) * M + nu * G) := by
    apply mul_lt_mul_of_pos_left _ (abs_pos.mpr homega_ne)
    have : 0 < (2 * sigma + 1) * M := mul_pos (by linarith) hM
    linarith
  have h2 : |omega| * (nu * G) < C_T * G := by linarith
  have h2' : (|omega| * nu) * G < C_T * G := by linarith
  have h3 : |omega| * nu < C_T := lt_of_mul_lt_mul_right h2' (le_of_lt hG)
  -- 4. En élevant au carré et en multipliant par M : ω² * ν² * M < C_T² * M ≤ ν² * K
  have h4 : (|omega| * nu) ^ 2 < C_T ^ 2 := by
    have hnonneg : 0 ≤ |omega| * nu := mul_nonneg (abs_nonneg omega) (le_of_lt hnu)
    nlinarith
  have h5 : omega ^ 2 * nu ^ 2 * M < C_T ^ 2 * M := by
    have heq : (|omega| * nu) ^ 2 = omega ^ 2 * nu ^ 2 := by
      calc (|omega| * nu) ^ 2 = |omega| ^ 2 * nu ^ 2 := by ring
        _ = omega ^ 2 * nu ^ 2 := by rw [sq_abs]
    rw [heq] at h4
    exact mul_lt_mul_of_pos_right h4 hM
  have h6 : nu ^ 2 * (omega ^ 2 * M) < nu ^ 2 * K := by
    linarith
  have h7 : omega ^ 2 * M < K :=
    lt_of_mul_lt_mul_left h6 (sq_nonneg nu)
  linarith

#print axioms diagonal_pencil_re_im
#print axioms eigenvalue_energy_balance
#print axioms inviscid_instability_is_oscillatory
#print axioms high_viscosity_restabilization

end MCDS.EDP079EnergyStabilityAndFlutter

import math
import numpy as np


def kyungu_laplace_inverse_series(phi_derivs, t, N_terms=30):
  """Évalue la partie régulière de la formule de Kyungu (Laplace inverse) :

  f_reg(t) = sum_{n=1}^{N_terms} (n / (n!)^2) * phi^(n)(0) * t^(n-1)
  """
  t = np.asarray(t, dtype=np.float64)
  acc = np.zeros_like(t)
  for n in range(1, N_terms + 1):
    # Coefficient de la suite de Kyungu : n / (n!)^2 = 1 / (n! * (n-1)!)
    coeff_kyungu = 1.0 / (math.factorial(n) * math.factorial(n - 1))
    acc += coeff_kyungu * phi_derivs(n) * (t ** (n - 1))
  return acc


def test_mode_amorti_edp079():
  # Paramètre spectral d'un mode propre (ex. amortissement Kelvin-Voigt / RSU)
  lam = 2.5
  t_grid = np.linspace(0.0, 2.0, 200)

  # F(p) = 1 / (p + lam)  =>  phi(x) = x / (1 + lam * x)
  # phi^(n)(0) = n! * (-lam)^(n-1) pour n >= 1
  phi_n = lambda n: math.factorial(n) * ((-lam) ** (n - 1))

  f_kyungu = kyungu_laplace_inverse_series(phi_n, t_grid, N_terms=35)
  f_exact = np.exp(-lam * t_grid)

  err_max = np.max(np.abs(f_kyungu - f_exact))
  print(f"[MODE AMORTI F(p)=1/(p+{lam})]")
  print(f"  Erreur max L_inf sur [0, 2] (N=35) : {err_max:.3e}")
  assert err_max < 1e-12, "Convergence insuffisante sur le mode amorti"


def test_noyau_couplage_dispersif():
  # Noyau de couplage singulier à l'origine : F(p) = (1/p) * exp(-alpha / p)
  # phi(x) = x * exp(-alpha * x) => phi^(n)(0) = n * (-alpha)^(n-1)
  alpha = 1.8
  t_grid = np.linspace(0.0, 3.0, 200)

  phi_n = lambda n: n * ((-alpha) ** (n - 1))
  f_kyungu = kyungu_laplace_inverse_series(phi_n, t_grid, N_terms=35)

  # Solution analytique exacte : J_0(2 * sqrt(alpha * t))
  from scipy.special import j0

  f_exact = j0(2.0 * np.sqrt(alpha * t_grid))

  err_max = np.max(np.abs(f_kyungu - f_exact))
  print(f"[NOYAU DISPERSIF F(p)=(1/p)exp(-{alpha}/p)]")
  print(f"  Erreur max L_inf sur [0, 3] (N=35) : {err_max:.3e}")
  assert err_max < 1e-12, "Convergence insuffisante sur le noyau dispersif"


if __name__ == "__main__":
  test_mode_amorti_edp079()
  test_noyau_couplage_dispersif()
  print("[OK] Validation numérique KL terminée.")

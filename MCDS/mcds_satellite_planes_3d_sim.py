"""[PISTE EXPLORATOIRE — MODÉLISATION COSMOLOGIQUE] Angular-mode toy model.

The selected l=4, |m|=4 pair receives an explicitly axis-selective pump
inside a prescribed window. A tuned incoherent bath maintains equal mode
energies outside it. This first-order amplitude normal form is not an EDP
079 discretization, a spontaneous orientation selection, or an N-body model.

Angular positions are sampled from an incoherent mixture of |Y_lm|^2 on a
unit sphere. Spectral condensation does not by itself imply a thin plane or
co-rotating satellites; the modeled angular density is axisymmetric.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import math
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy.integrate import solve_ivp
from scipy.special import lpmv

from mcds_galactic_rotation_sim import (
    STATUS_LABEL,
    critical_viscosity_window,
    dispersive_window_gain,
)


DEFAULT_OUTPUT = Path(__file__).with_name("MCDS_Satellite_Planes_3D_300dpi.png")


@dataclass(frozen=True)
class AngularModel:
    """Dimensionless normal-form parameters, selected for illustration."""

    l_max: int = 4
    gamma: float = 0.5
    viscosity_scale: float = 0.02
    quartic_saturation: float = 1.0
    equatorial_pump: float = 30.0
    stiffness: float = 0.02
    rotation: float = 0.5

    def __post_init__(self) -> None:
        if self.l_max != 4:
            raise ValueError("This experiment uses the l=4 equatorial pair")
        positive = (self.gamma, self.viscosity_scale, self.quartic_saturation,
                    self.equatorial_pump, self.stiffness)
        if any(not np.isfinite(value) or value <= 0 for value in positive):
            raise ValueError("Damping, pump, saturation and stiffness must be positive and finite")
        if not np.isfinite(self.rotation):
            raise ValueError("rotation must be finite")


def angular_modes(model: AngularModel = AngularModel()) -> tuple[np.ndarray, np.ndarray]:
    """Return all nonconstant spherical-harmonic labels."""
    pairs = [(ell, m) for ell in range(1, model.l_max + 1)
             for m in range(-ell, ell + 1)]
    return np.asarray(pairs, dtype=int).T


def modal_diagnostics(
    energies: np.ndarray, ell: np.ndarray, order: np.ndarray
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """D_eff, equatorial fraction and RMS c/a of the incoherent angular mixture."""
    values = np.asarray(energies, dtype=float)
    if values.ndim == 1:
        values = values[:, None]
    if values.ndim != 2 or values.shape[0] != ell.size or order.shape != ell.shape:
        raise ValueError("Modal energies and angular labels have incompatible shapes")
    if np.any(~np.isfinite(values)) or np.any(values < 0):
        raise ValueError("Modal energies must be finite and nonnegative")
    total = np.sum(values, axis=0)
    if np.any(total <= 0):
        raise ValueError("Modal energy must be positive")
    planar = (ell == 4) & (np.abs(order) == 4)
    dimension = total**2 / np.sum(values**2, axis=0)
    fraction = np.sum(values[planar], axis=0) / total
    polar_moment = (
        ((ell + 1)**2 - order**2) / ((2 * ell + 1) * (2 * ell + 3))
        + (ell**2 - order**2) / ((2 * ell - 1) * (2 * ell + 1))
    )
    z2 = polar_moment @ values / total
    axis_ratio = np.sqrt(2 * z2 / (1 - z2))
    return dimension, fraction, axis_ratio


def simulate_angular_modes(
    nu: float, duration: float = 20.0, samples: int = 301,
    model: AngularModel = AngularModel(),
) -> dict[str, np.ndarray | float]:
    """Integrate modal energies with a selected pump and incoherent bath.

    The amplitude normal form has damping gamma+viscosity_scale*nu*l(l+1),
    quartic-energy saturation proportional to total energy, and selected
    gain proportional to max(W(nu)^2-1/2, 0). The bath is tuned so the
    equal-energy state is stationary when the selected pump is zero.
    Biharmonic stiffness and rotation enter modal phases only.
    """
    if not np.isfinite(nu) or nu < 0 or not np.isfinite(duration) or duration <= 0:
        raise ValueError("nu must be nonnegative and duration must be positive")
    if not isinstance(samples, int) or samples < 2:
        raise ValueError("samples must be an integer of at least two")
    ell, order = angular_modes(model)
    eigenvalue = ell * (ell + 1)
    selected = (ell == 4) & (np.abs(order) == 4)
    damping = model.gamma + model.viscosity_scale * nu * eigenvalue
    gain = model.equatorial_pump * max(float(dispersive_window_gain(nu)) - 0.5, 0.0) * selected
    bath = (damping + model.quartic_saturation) / ell.size

    def rhs(_time: float, energy: np.ndarray) -> np.ndarray:
        return 2 * ((gain - damping - model.quartic_saturation * np.sum(energy)) * energy + bath)

    time = np.linspace(0.0, duration, samples)
    solution = solve_ivp(rhs, (0.0, duration), np.full(ell.size, 1.0 / ell.size),
                         t_eval=time, method="DOP853", rtol=1e-9, atol=1e-11)
    if not solution.success:
        raise RuntimeError(f"Angular-mode integration failed: {solution.message}")
    energies = solution.y
    if np.any(energies < 0):
        raise FloatingPointError("Numerical integration produced a negative modal energy")
    dimension, fraction, axis_ratio = modal_diagnostics(energies, ell, order)
    phase = -(model.stiffness * eigenvalue[:, None]**2
              + model.rotation * order[:, None]) * time
    return {
        "time": time, "ell": ell, "order": order, "energies": energies,
        "dimension": dimension, "planar_fraction": fraction, "axis_ratio": axis_ratio,
        "phase": phase, "nu": nu, "selected_gain": float(gain[selected][0]),
    }


def sample_angular_cloud(
    energies: np.ndarray, ell: np.ndarray, order: np.ndarray,
    count: int = 1000, seed: int = 42,
) -> np.ndarray:
    """Sample a unit sphere from the incoherent modal probability mixture."""
    values = np.asarray(energies, dtype=float)
    modal_diagnostics(values, ell, order)
    if values.ndim != 1 or not isinstance(count, int) or count <= 0:
        raise ValueError("Provide one energy vector and a positive integer count")
    rng = np.random.default_rng(seed)
    modes = rng.choice(ell.size, size=count, p=values / np.sum(values))
    xgrid = np.linspace(-1.0, 1.0, 4097)
    z = np.empty(count)
    for index in np.unique(modes):
        ell_i = int(ell[index])
        m_i = abs(int(order[index]))
        density = ((2 * ell_i + 1) / 2 * math.factorial(ell_i - m_i)
                   / math.factorial(ell_i + m_i) * lpmv(m_i, ell_i, xgrid)**2)
        cumulative = np.r_[0.0, np.cumsum((density[1:] + density[:-1]) / 2 * np.diff(xgrid))]
        cumulative /= cumulative[-1]
        mask = modes == index
        z[mask] = np.interp(rng.random(np.count_nonzero(mask)), cumulative, xgrid)
    phi = rng.uniform(0.0, 2 * np.pi, count)
    equatorial = np.sqrt(1 - z**2)
    return np.column_stack((equatorial * np.cos(phi), equatorial * np.sin(phi), z))


def make_figure(output: Path = DEFAULT_OUTPUT) -> Path:
    """Render the illustrative modal evolution and sampled angular clouds."""
    result = simulate_angular_modes(1.0)
    ell = np.asarray(result["ell"])
    order = np.asarray(result["order"])
    energy = np.asarray(result["energies"])
    initial = sample_angular_cloud(energy[:, 0], ell, order, count=500, seed=10)
    final = sample_angular_cloud(energy[:, -1], ell, order, count=500, seed=11)
    nu_sweep = np.geomspace(0.1, 10.0, 121)
    ratios = np.array([simulate_angular_modes(float(nu), samples=2)["axis_ratio"][-1]
                       for nu in nu_sweep])
    lower, upper = critical_viscosity_window()
    fig = plt.figure(figsize=(15, 6), constrained_layout=True)
    grid = fig.add_gridspec(2, 3, width_ratios=(1.1, 1, 1))
    fig.suptitle(STATUS_LABEL, fontsize=11, fontweight="bold")
    for row, cloud, title in (
        (0, initial, "A — Initial : isotrope"),
        (1, final, "A — Final : aplati, non mince"),
    ):
        ax = fig.add_subplot(grid[row, 0], projection="3d")
        ax.scatter(cloud[:, 0], cloud[:, 1], cloud[:, 2], s=3, alpha=0.5)
        ax.set(xlim=(-1, 1), ylim=(-1, 1), zlim=(-1, 1), title=title)
        ax.set_box_aspect((1, 1, 1))
        ax.set_xticks([]); ax.set_yticks([]); ax.set_zticks([])
        ax.view_init(elev=15, azim=35)
    ax_d = fig.add_subplot(grid[:, 1])
    ax_d.plot(result["time"], result["dimension"], color="#1b9e77")
    ax_d.axhline(2, color="gray", ls="--", label="2 modes")
    ax_d.set(xlabel="Temps sans dimension", ylabel="D_eff",
             title="B — Concentration spectrale")
    ax_d.legend(fontsize=8); ax_d.grid(alpha=0.25)
    ax_c = fig.add_subplot(grid[:, 2])
    ax_c.semilogx(nu_sweep, ratios, color="#d95f02", label="c/a, moment angulaire")
    ax_c.axvspan(lower, upper, color="#1b9e77", alpha=0.13, label="Fenêtre imposée")
    ax_c.axhline(0.25, color="black", ls="--", label="Critère demandé : 0,25")
    ax_c.set(xlabel="ν sans dimension", ylabel="c/a",
             title="C — Pas de plan mince dans ce modèle")
    ax_c.legend(fontsize=8); ax_c.grid(alpha=0.25, which="both")
    output.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(output, dpi=300, bbox_inches="tight")
    plt.close(fig)
    return output


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=DEFAULT_OUTPUT)
    args = parser.parse_args()
    result = simulate_angular_modes(1.0)
    print(STATUS_LABEL)
    print(f"D_eff: {result['dimension'][0]:.6f} -> {result['dimension'][-1]:.6f}")
    print(f"Fraction équatoriale finale: {result['planar_fraction'][-1]:.6f}")
    print(f"c/a final: {result['axis_ratio'][-1]:.6f}")
    print(f"Figure: {make_figure(args.output)} (300 DPI)")


if __name__ == "__main__":
    main()

"""[PISTE EXPLORATOIRE — MODÉLISATION COSMOLOGIQUE] Hubble-rate toy model.

The late-time correction is imposed and fitted to the two requested H0
values. It is not derived from EDP 079, a self-consistent Friedmann fluid,
or a fit to CMB, distance-ladder, BAO or supernova observations.
"""

from __future__ import annotations

import argparse
import json
from dataclasses import dataclass
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

from mcds_galactic_rotation_sim import (
    STATUS_LABEL,
    critical_viscosity_window,
    normalized_window_amplitude,
)
from mcds_jwst_early_growth_sim import OMEGA_LAMBDA, OMEGA_M, OMEGA_R


DEFAULT_OUTPUT = Path(__file__).with_name("MCDS_Hubble_Tension_300dpi.png")


@dataclass(frozen=True)
class HubbleParameters:
    """Illustrative expansion background and empirical endpoint calibration."""

    h_cmb: float = 67.4
    h_local: float = 73.0
    nu0: float = 1.0
    beta: float = 1.0

    def __post_init__(self) -> None:
        if not all(np.isfinite(v) for v in (self.h_cmb, self.h_local, self.nu0, self.beta)):
            raise ValueError("Parameters must be finite")
        if not 0 < self.h_cmb <= self.h_local:
            raise ValueError("Require 0 < h_cmb <= h_local for nonnegative coupling")
        if self.beta <= 0:
            raise ValueError("beta must be positive")
        lower, upper = critical_viscosity_window()
        if not lower <= self.nu0 <= upper:
            raise ValueError("nu0 must be inside the half-power window")

    @property
    def eta(self) -> float:
        """Fit eta to the local endpoint, using h_cmb as the asymptotic baseline."""
        w0 = float(normalized_window_amplitude(self.nu0))
        return ((self.h_local / self.h_cmb)**2 - 1) / w0

    @property
    def window_exit_redshift(self) -> float:
        """Redshift of the upper half-power boundary, moving into the past."""
        _, upper = critical_viscosity_window()
        return (upper / self.nu0)**(1 / self.beta) - 1


def expansion_history(
    redshift: float | np.ndarray,
    parameters: HubbleParameters = HubbleParameters(),
) -> dict[str, np.ndarray]:
    """Return both physical H(z) and its H0-like normalization H(z)/E(z).

    E(z) is a prescribed flat radiation+matter+Lambda background. Multiplying
    it by the fitted correction is phenomenological, not a cosmological fit.
    """
    z = np.asarray(redshift, dtype=float)
    if np.any(~np.isfinite(z)) or np.any(z < 0):
        raise ValueError("redshift must be finite and nonnegative")
    with np.errstate(over="raise", invalid="raise"):
        one_plus_z = 1 + z
        nu = parameters.nu0 * one_plus_z**parameters.beta
        window = np.asarray(normalized_window_amplitude(nu))
        background_e = np.sqrt(
            OMEGA_R * one_plus_z**4 + OMEGA_M * one_plus_z**3 + OMEGA_LAMBDA
        )
        h0_like = parameters.h_cmb * np.sqrt(1 + parameters.eta * window)
        physical_h = h0_like * background_e
    return {
        "redshift": z, "nu": np.asarray(nu), "window": window,
        "background_e": np.asarray(background_e),
        "h0_like_km_s_mpc": np.asarray(h0_like),
        "physical_h_km_s_mpc": np.asarray(physical_h),
        "physical_h_over_1_plus_z": np.asarray(physical_h / one_plus_z),
        "baseline_h_over_1_plus_z": np.asarray(parameters.h_cmb * background_e / one_plus_z),
    }


def make_figure(output: Path = DEFAULT_OUTPUT) -> Path:
    """Render the phenomenological correction and expansion history."""
    parameters = HubbleParameters()
    z = np.expm1(np.linspace(0, np.log1p(1100.0), 800))
    study = expansion_history(z, parameters)
    x = 1 + z
    end = parameters.window_exit_redshift
    lower, upper = critical_viscosity_window()
    fig, axes = plt.subplots(1, 2, figsize=(15, 5.5), constrained_layout=True)
    fig.suptitle(STATUS_LABEL, fontsize=11, fontweight="bold")
    ax = axes[0]
    ax.semilogx(x, study["nu"], color="#386cb0", label="ν(z)")
    ax.set_yscale("log")
    ax.axhspan(lower, upper, color="#1b9e77", alpha=0.14,
               label="Fenêtre demi-puissance")
    ax.axvline(1 + end, color="gray", ls=":", lw=1)
    ax.set_ylim(lower / 2, 2000)
    ax.set(ylabel="ν(z)", title="A — Couplage et fenêtre")
    right = ax.twinx()
    right.semilogx(x, study["window"], color="#d95f02", label="W(ν)")
    right.set(ylabel="Amplitude W", ylim=(0, 1.08))
    left_lines, left_labels = ax.get_legend_handles_labels()
    right_lines, right_labels = right.get_legend_handles_labels()
    ax.legend(left_lines + right_lines, left_labels + right_labels,
              fontsize=8, loc="center right")

    ax = axes[1]
    ax.loglog(x, study["physical_h_over_1_plus_z"], color="#1b9e77",
              label="H_eff(z)/(1+z)")
    ax.loglog(x, study["baseline_h_over_1_plus_z"], color="gray", ls="--",
              label="H_CMB E(z)/(1+z)")
    ax.set(ylabel="H(z)/(1+z) (km/s/Mpc)", title="B — Expansion et normalisation")
    ax.legend(fontsize=8, loc="upper left")
    inset = ax.inset_axes([0.11, 0.25, 0.76, 0.40])
    inset.semilogx(x, study["h0_like_km_s_mpc"], color="#1b9e77", lw=1.5)
    inset.axhline(parameters.h_cmb, color="gray", ls="--", lw=0.8)
    inset.axhline(parameters.h_local, color="#d95f02", ls=":", lw=0.8)
    inset.set(title="H_eff(z)/E(z) : normalisation H₀", ylabel="km/s/Mpc",
              ylim=(66.8, 73.8))
    inset.text(0.03, 0.91, "73,0 : calibrage local", transform=inset.transAxes,
               fontsize=7, va="top")
    inset.text(0.98, 0.07, "67,4 : référence asymptotique",
               transform=inset.transAxes, fontsize=7, ha="right")
    inset.tick_params(labelsize=7)
    inset.grid(alpha=0.2, which="both")
    redshift_ticks = np.array([0, 1, 2, 10, 100, 1100])
    for ax in axes:
        ax.set_xlim(1, 1101)
        ax.set_xticks(1 + redshift_ticks)
        ax.set_xticklabels([str(value) for value in redshift_ticks])
        ax.set_xlabel("Décalage vers le rouge z")
        ax.grid(alpha=0.22, which="both")
    output.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(output, dpi=300, bbox_inches="tight")
    plt.close(fig)
    return output


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=DEFAULT_OUTPUT)
    args = parser.parse_args()
    parameters = HubbleParameters()
    study = expansion_history(np.array([0.0, 1100.0]), parameters)
    output = make_figure(args.output)
    summary = {
        "eta_fit": parameters.eta,
        "relative_local_shift": parameters.h_local / parameters.h_cmb - 1,
        "upper_window_redshift": parameters.window_exit_redshift,
        "nu_cmb": float(study["nu"][-1]),
        "window_cmb": float(study["window"][-1]),
        "h0_like_cmb_km_s_mpc": float(study["h0_like_km_s_mpc"][-1]),
        "physical_h_cmb_km_s_mpc": float(study["physical_h_km_s_mpc"][-1]),
    }
    print(STATUS_LABEL)
    print(f"Figure: {output} (300 DPI)")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()

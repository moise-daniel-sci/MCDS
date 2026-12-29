"""[PISTE EXPLORATOIRE — MODÉLISATION COSMOLOGIQUE] Early-growth toy model.

The extra growth rate and quartic saturation are imposed, not derived from
EDP 079 or fitted to JWST data. The reference delta proportional to a is a
matter-era approximation, not a full Lambda-CDM perturbation calculation.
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
from scipy.integrate import quad
from scipy.optimize import brentq

from mcds_galactic_rotation_sim import (
    STATUS_LABEL,
    critical_viscosity_window,
    dispersive_window_gain,
)


DEFAULT_OUTPUT = Path(__file__).with_name("MCDS_JWST_Early_Growth_300dpi.png")
H0_PER_MYR = 67.4 / 3.085677581491367e19 * (365.25 * 86400 * 1e6)
OMEGA_M = 0.315
OMEGA_R = 9.2e-5
OMEGA_LAMBDA = 1.0 - OMEGA_M - OMEGA_R


@dataclass(frozen=True)
class GrowthParameters:
    """Illustrative amplitudes and a deliberately chosen transfer rate."""

    z_initial: float = 1100.0
    z_final: float = 6.0
    delta_initial: float = 1e-4
    structure_threshold: float = 1.0
    saturation: float = 2.0
    transfer_rate_per_myr: float = 0.016

    def __post_init__(self) -> None:
        values = (self.z_initial, self.z_final, self.delta_initial,
                  self.structure_threshold, self.saturation, self.transfer_rate_per_myr)
        if not all(np.isfinite(value) for value in values):
            raise ValueError("Growth parameters must be finite")
        if not 0 <= self.z_final < self.z_initial:
            raise ValueError("Redshifts must satisfy 0 <= z_final < z_initial")
        if not 0 < self.delta_initial < self.structure_threshold < self.saturation:
            raise ValueError("Require 0 < initial amplitude < threshold < saturation")
        if self.transfer_rate_per_myr < 0:
            raise ValueError("Transfer rate must be nonnegative")


def cosmic_age_myr(redshift: float | np.ndarray) -> float | np.ndarray:
    """Flat radiation+matter+Lambda background; no massive-neutrino evolution."""
    z = np.asarray(redshift, dtype=float)
    if np.any(~np.isfinite(z)) or np.any(z < 0):
        raise ValueError("Redshift must be finite and nonnegative")

    def age(value: float) -> float:
        a = 1 / (1 + value)
        integral, _ = quad(
            lambda x: x / np.sqrt(OMEGA_R + OMEGA_M * x + OMEGA_LAMBDA * x**4),
            0.0, a, epsabs=1e-12, epsrel=1e-10,
        )
        return integral / H0_PER_MYR

    result = np.array([age(float(value)) for value in z.flat]).reshape(z.shape)
    return float(result) if z.ndim == 0 else result


def _validate_redshift(z: np.ndarray, parameters: GrowthParameters) -> None:
    if (np.any(~np.isfinite(z)) or np.any(z < parameters.z_final)
            or np.any(z > parameters.z_initial)):
        raise ValueError("Redshift must be within the modeled interval")


def linear_reference(
    redshift: float | np.ndarray, parameters: GrowthParameters = GrowthParameters(),
) -> float | np.ndarray:
    """Unbounded delta proportional to scale factor, not a full LCDM solver."""
    z = np.asarray(redshift, dtype=float)
    _validate_redshift(z, parameters)
    result = parameters.delta_initial * (1 + parameters.z_initial) / (1 + z)
    return float(result) if z.ndim == 0 else result


def active_amplitude(
    redshift: float | np.ndarray, nu: float,
    parameters: GrowthParameters = GrowthParameters(),
) -> float | np.ndarray:
    """Exact solution of delta'=(H+Gamma*gain)*delta*(1-delta²/sat²).

    The cubic term is the gradient of an imposed quartic potential. Its
    time-dependent coefficient is a modeling choice, not a certified EDP.
    """
    z = np.asarray(redshift, dtype=float)
    _validate_redshift(z, parameters)
    gain = float(dispersive_window_gain(nu))
    elapsed = np.asarray(cosmic_age_myr(z)) - float(cosmic_age_myr(parameters.z_initial))
    integrated_rate = (
        np.log((1 + parameters.z_initial) / (1 + z))
        + parameters.transfer_rate_per_myr * gain * elapsed
    )
    log_initial_odds = np.log((parameters.saturation / parameters.delta_initial)**2 - 1)
    result = parameters.saturation * np.exp(
        -0.5 * np.logaddexp(0.0, log_initial_odds - 2 * integrated_rate)
    )
    return float(result) if z.ndim == 0 else result


def crossing_redshift(
    nu: float, parameters: GrowthParameters = GrowthParameters(),
) -> float | None:
    """Return the first modeled threshold crossing, or None by z_final."""
    if active_amplitude(parameters.z_final, nu, parameters) < parameters.structure_threshold:
        return None
    return float(brentq(
        lambda z: float(active_amplitude(z, nu, parameters)) - parameters.structure_threshold,
        parameters.z_final, parameters.z_initial, xtol=1e-10,
    ))


def growth_study(
    nu: float = 1.0, samples: int = 400,
    parameters: GrowthParameters = GrowthParameters(),
) -> dict[str, object]:
    """Produce both histories and report censored reference crossing times."""
    if not isinstance(samples, int) or samples < 16:
        raise ValueError("samples must be an integer of at least 16")
    z = np.geomspace(1 + parameters.z_initial, 1 + parameters.z_final, samples) - 1
    age = np.asarray(cosmic_age_myr(z))
    baseline = np.asarray(linear_reference(z, parameters))
    active = np.asarray(active_amplitude(z, nu, parameters))
    crossed_at = crossing_redshift(nu, parameters)
    active_age = None if crossed_at is None else float(cosmic_age_myr(crossed_at))
    reference_age = None
    if baseline[-1] >= parameters.structure_threshold:
        reference_z = (parameters.delta_initial * (1 + parameters.z_initial)
                       / parameters.structure_threshold - 1)
        reference_age = float(cosmic_age_myr(reference_z))
    time_advantage = (
        None if active_age is None or reference_age is None else reference_age - active_age
    )
    lower_bound = (
        None if active_age is None or reference_age is not None
        else float(age[-1] - active_age)
    )
    return {
        "redshift": z, "age_myr": age, "linear_delta": baseline,
        "active_delta": active, "nu": nu, "crossing_redshift": crossed_at,
        "crossing_age_myr": active_age, "reference_crossing_age_myr": reference_age,
        "time_advantage_myr": time_advantage,
        "conditional_advantage_lower_bound_myr": lower_bound,
    }


def make_figure(output: Path = DEFAULT_OUTPUT) -> Path:
    """Render the illustrative history and conditional time-advance bound."""
    parameters = GrowthParameters()
    study = growth_study(parameters=parameters)
    age = np.asarray(study["age_myr"])
    viscosity = np.geomspace(0.1, 10.0, 121)
    baseline_at_end = float(linear_reference(parameters.z_final, parameters))
    if baseline_at_end >= parameters.structure_threshold:
        raise ValueError("The plotted lower bound requires a censored reference")
    end_age = float(cosmic_age_myr(parameters.z_final))
    crossing = [crossing_redshift(float(nu), parameters) for nu in viscosity]
    bound = np.array([
        np.nan if z is None else end_age - float(cosmic_age_myr(z))
        for z in crossing
    ])
    lower, upper = critical_viscosity_window()
    fig, axes = plt.subplots(1, 2, figsize=(14.5, 5.3), constrained_layout=True)
    fig.suptitle(STATUS_LABEL, fontsize=11, fontweight="bold")
    axes[0].loglog(age, study["linear_delta"], color="#d95f02", ls="--",
                   label="Témoin δ ∝ a")
    axes[0].loglog(age, study["active_delta"], color="#1b9e77",
                   label="Transfert imposé, ν = 1")
    axes[0].axhline(parameters.structure_threshold, color="black", ls=":",
                    label="Seuil proxy δ = 1")
    axes[0].axhline(parameters.saturation, color="gray", ls="-.",
                    label="Saturation imposée δ = 2")
    if study["crossing_age_myr"] is not None:
        axes[0].plot(study["crossing_age_myr"], parameters.structure_threshold,
                     "o", color="#1b9e77")
    axes[0].set(xlabel="Âge cosmique (Myr)", ylabel="Amplitude δ",
                title="A — Croissance et saturation illustratives")
    axes[0].legend(fontsize=8, loc="lower right")
    top = axes[0].twiny()
    top.set_xscale("log")
    top.set_xlim(axes[0].get_xlim())
    redshift_ticks = np.array([1100, 100, 30, 15, 10, 6])
    top.set_xticks(cosmic_age_myr(redshift_ticks))
    top.set_xticklabels([str(z) for z in redshift_ticks])
    top.set_xlabel("Décalage vers le rouge z")
    axes[1].semilogx(viscosity, bound, color="#7570b3")
    axes[1].axvspan(lower, upper, color="#1b9e77", alpha=0.15,
                    label="Fenêtre demi-puissance")
    axes[1].set(xlabel="ν sans dimension", ylabel="t(z=6) − t_actif (Myr)",
                title="B — Borne conditionnelle sur l'avance",
                xlim=(viscosity[0], viscosity[-1]))
    axes[1].text(0.03, 0.04, "Témoin non franchi à z=6 : Δt exact inconnu\n"
                 "Courbe absente si le seuil actif n'est pas atteint",
                 transform=axes[1].transAxes, fontsize=8, va="bottom")
    axes[1].legend(fontsize=8, loc="upper right")
    for ax in axes:
        ax.grid(alpha=0.25, which="both")
    output.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(output, dpi=300, bbox_inches="tight")
    plt.close(fig)
    return output


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=DEFAULT_OUTPUT)
    args = parser.parse_args()
    study = growth_study()
    output = make_figure(args.output)
    summary = {key: study[key] for key in (
        "crossing_redshift", "crossing_age_myr", "reference_crossing_age_myr",
        "time_advantage_myr", "conditional_advantage_lower_bound_myr",
    )}
    summary["linear_delta_at_z6"] = float(np.asarray(study["linear_delta"])[-1])
    print(STATUS_LABEL)
    print(f"Figure: {output} (300 DPI)")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()

"""[PISTE EXPLORATOIRE — MODÉLISATION COSMOLOGIQUE]

Phenomenological local acceleration closure for galactic rotation curves:

    g_vac = chi(nu) * sqrt(a0 * g_bar),  chi = kappa * W(nu).

For constant nonzero chi this implies v_flat**4 = chi**2 * G * M_b * a0.
The optional scale-selected closure instead uses nu_eff = sqrt(g_bar/a0)
and the certified algebraic envelope 2*nu/(1+nu**2); it has no
asymptotically flat rotation curve. All physical identifications remain
exploratory choices, not consequences of the Lean theorems or observations.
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
from scipy.optimize import minimize_scalar
from scipy.special import ive, kve


STATUS_LABEL = "[PISTE EXPLORATOIRE — MODÉLISATION COSMOLOGIQUE]"
G_KPC_KMS2_PER_MSUN = 4.30091e-6
KPC_METERS = 3.085677581491367e19
A0_M_S2 = 1.2e-10
A0_KMS2_PER_KPC = A0_M_S2 * KPC_METERS / 1e6
DEFAULT_BARYON_MASSES_MSUN = (1e10, 5e10, 1e11)
DEFAULT_OUTPUT = Path(__file__).with_name("MCDS_Galactic_Rotation_300dpi.png")
DEFAULT_RENZO_OUTPUT = Path(__file__).with_name("MCDS_Renzo_Rule_300dpi.png")
DEFAULT_SCALE_OUTPUT = Path(__file__).with_name("MCDS_Scale_Selection_300dpi.png")
DEFAULT_MISSING_SATELLITES_OUTPUT = Path(__file__).with_name(
    "MCDS_Missing_Satellites_Threshold_300dpi.png"
)
DEFAULT_RAR_OUTPUT = Path(__file__).with_name("MCDS_RAR_Universal_300dpi.png")
AU_METERS = 149_597_870_700.0
SOLAR_GM_M3_S2 = 1.32712440018e20


@dataclass(frozen=True)
class RadialModel:
    """Dimensionless response parameters for the exploratory closure."""

    disk_scale_kpc: float = 3.0
    a0_m_s2: float = A0_M_S2
    kappa: float = 1.0
    induration_coefficient: float = 2.0
    nu_center: float = 1.0

    def __post_init__(self) -> None:
        positive = (self.disk_scale_kpc, self.a0_m_s2, self.nu_center)
        if not all(np.isfinite(value) and value > 0 for value in positive):
            raise ValueError("Disk scale, a0 and nu_center must be positive and finite")
        if not np.isfinite(self.kappa) or not 0 <= self.kappa <= 1:
            raise ValueError("kappa must be finite and between zero and one")
        if (not np.isfinite(self.induration_coefficient)
                or self.induration_coefficient <= 0):
            raise ValueError("induration_coefficient must be positive and finite")

    @property
    def balance_alpha(self) -> float:
        """Quartic energy coefficient c/2 used by the certified EDP model."""
        return self.induration_coefficient / 2.0

    @property
    def quartic_hardening(self) -> float:
        """Coefficient used in the dimensionless illustrative energy proxy."""
        return self.balance_alpha


def critical_viscosity_window(nu_center: float = 1.0) -> tuple[float, float]:
    """Half-maximum limits of the chosen band-pass response."""
    if not np.isfinite(nu_center) or nu_center <= 0:
        raise ValueError("nu_center must be positive and finite")
    root_two = np.sqrt(2.0)
    return ((root_two - 1.0) * nu_center, (root_two + 1.0) * nu_center)


def dispersive_window_gain(nu: float | np.ndarray,
                           nu_center: float = 1.0) -> float | np.ndarray:
    """Exploratory band-pass gain, normalized to one at nu_center."""
    if not np.isfinite(nu_center) or nu_center <= 0:
        raise ValueError("nu_center must be positive and finite")
    values = np.asarray(nu, dtype=float)
    if np.any(~np.isfinite(values)) or np.any(values < 0):
        raise ValueError("nu must be finite and nonnegative")
    ratio = values / nu_center
    inverse = np.divide(1.0, ratio, out=np.full_like(ratio, np.inf), where=ratio > 0)
    scaled = np.minimum(ratio, inverse)
    gain = 4.0 * scaled**2 / (1.0 + scaled**2)**2
    if values.ndim == 0:
        return float(gain)
    return gain


def normalized_window_amplitude(nu: float | np.ndarray,
                                nu_center: float = 1.0) -> float | np.ndarray:
    """Amplitude W; the previous fixed-nu gain is its square."""
    return np.sqrt(dispersive_window_gain(nu, nu_center))


def scale_selected_response(
    baryon_acceleration: float | np.ndarray,
    a0: float,
    kappa: float = 1.0,
    nu_center: float = 1.0,
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Return nu_eff, g_vac and g_vac/g_bar in any consistent acceleration units.

    At zero acceleration the ratio is its continuous extension, not a
    defined quotient. The response is a phenomenological closure.
    """
    gbar = np.asarray(baryon_acceleration, dtype=float)
    if np.any(~np.isfinite(gbar)) or np.any(gbar < 0):
        raise ValueError("Baryonic acceleration must be finite and nonnegative")
    if not np.isfinite(a0) or a0 <= 0:
        raise ValueError("a0 must be positive and finite")
    if not np.isfinite(kappa) or not 0 <= kappa <= 1:
        raise ValueError("kappa must be finite and between zero and one")
    if not np.isfinite(nu_center) or nu_center <= 0:
        raise ValueError("nu_center must be positive and finite")
    nu_eff = np.sqrt(gbar / a0)
    ratio = (2 * kappa / nu_center) / (1 + (nu_eff / nu_center)**2)
    return nu_eff, ratio * gbar, ratio


def point_mass_threshold_study(
    masses_msun: np.ndarray,
    radius_kpc: float,
    model: RadialModel = RadialModel(),
) -> dict[str, np.ndarray | float]:
    """Monopole proxy with all baryonic mass enclosed at a fixed radius."""
    masses = np.asarray(masses_msun, dtype=float)
    if masses.ndim != 1 or masses.size == 0 or np.any(~np.isfinite(masses)) or np.any(masses <= 0):
        raise ValueError("Masses must be a nonempty array of positive finite values")
    if not np.isfinite(radius_kpc) or radius_kpc <= 0:
        raise ValueError("Radius must be positive and finite")
    a0 = model.a0_m_s2 * KPC_METERS / 1e6
    lower, upper = critical_viscosity_window(model.nu_center)
    mass_scale = a0 * radius_kpc**2 / G_KPC_KMS2_PER_MSUN
    gbar = G_KPC_KMS2_PER_MSUN * masses / radius_kpc**2
    nu, _, ratio = scale_selected_response(gbar, a0, model.kappa, model.nu_center)
    return {
        "mass_msun": masses,
        "radius_kpc": radius_kpc,
        "critical_mass_msun": lower**2 * mass_scale,
        "upper_mass_msun": upper**2 * mass_scale,
        "nu_eff": nu,
        "window_amplitude": np.asarray(normalized_window_amplitude(nu, model.nu_center)),
        "apparent_mass_ratio": 1 + ratio,
    }


def radial_grid(samples: int = 800) -> np.ndarray:
    """Uniform computational grid on the requested annulus [0.1, 50] kpc."""
    if not isinstance(samples, int) or samples < 16:
        raise ValueError("samples must be an integer of at least 16")
    return np.linspace(0.1, 50.0, samples)


def exponential_disk_v2_kms2(
    radius_kpc: float | np.ndarray,
    baryon_mass_msun: float,
    disk_scale_kpc: float = 3.0,
) -> float | np.ndarray:
    """Exact thin exponential-disk Newtonian circular speed squared."""
    radius = np.asarray(radius_kpc, dtype=float)
    if np.any(~np.isfinite(radius)) or np.any(radius < 0):
        raise ValueError("Radius must be finite and nonnegative")
    if not np.isfinite(baryon_mass_msun) or baryon_mass_msun <= 0:
        raise ValueError("Baryon mass must be positive and finite")
    if not np.isfinite(disk_scale_kpc) or disk_scale_kpc <= 0:
        raise ValueError("Disk scale must be positive and finite")

    result = np.zeros_like(radius)
    positive = radius > 0
    y = radius[positive] / (2.0 * disk_scale_kpc)
    bessel_difference = ive(0, y) * kve(0, y) - ive(1, y) * kve(1, y)
    result[positive] = (
        2.0 * G_KPC_KMS2_PER_MSUN * baryon_mass_msun / disk_scale_kpc
        * y**2 * bessel_difference
    )
    result = np.maximum(result, 0.0)
    if radius.ndim == 0:
        return float(result)
    return result


def gaussian_ring_v2_kms2(
    radius_kpc: np.ndarray,
    ring_mass_msun: float,
    center_kpc: float = 12.0,
    width_kpc: float = 1.0,
    softening_kpc: float = 0.3,
) -> np.ndarray:
    """Signed Newtonian r*g_r of a finite-width, softened axisymmetric ring."""
    radius = np.asarray(radius_kpc, dtype=float)
    if radius.ndim != 1 or np.any(~np.isfinite(radius)) or np.any(radius < 0):
        raise ValueError("radius_kpc must be a finite nonnegative one-dimensional array")
    if not np.isfinite(ring_mass_msun) or ring_mass_msun < 0:
        raise ValueError("ring_mass_msun must be finite and nonnegative")
    if not all(np.isfinite(v) and v > 0 for v in (center_kpc, width_kpc, softening_kpc)):
        raise ValueError("Ring center, width and softening must be finite and positive")
    if ring_mass_msun == 0:
        return np.zeros_like(radius)

    nodes, weights = np.polynomial.legendre.leggauss(120)
    lower, upper = max(0.0, center_kpc - 8 * width_kpc), center_kpc + 8 * width_kpc
    ring_radius = (upper - lower) * nodes / 2 + (upper + lower) / 2
    weights = weights * (upper - lower) / 2
    radial_mass = ring_radius * np.exp(-0.5 * ((ring_radius - center_kpc) / width_kpc)**2)
    radial_mass *= ring_mass_msun / np.dot(weights, radial_mass)
    angle = 2 * np.pi * (np.arange(192) + 0.5) / 192
    cosine = np.cos(angle)
    result = np.empty_like(radius)
    for i, r in enumerate(radius):
        displacement = r - ring_radius[:, None] * cosine
        distance_sq = (
            r**2 + ring_radius[:, None]**2
            - 2 * r * ring_radius[:, None] * cosine + softening_kpc**2
        )
        angular_force = np.mean(displacement / distance_sq**1.5, axis=1)
        result[i] = G_KPC_KMS2_PER_MSUN * r * np.dot(weights * radial_mass, angular_force)
    return result


def quartic_balance_vflat_kms(
    baryon_mass_msun: float,
    nu: float,
    model: RadialModel = RadialModel(),
) -> float:
    """Asymptotic speed from the exploratory quartic balance, without fitting."""
    if not np.isfinite(baryon_mass_msun) or baryon_mass_msun <= 0:
        raise ValueError("Baryon mass must be positive and finite")
    window = float(dispersive_window_gain(nu, model.nu_center))
    coupling = model.kappa * window
    a0 = model.a0_m_s2 * KPC_METERS / 1e6
    beta = model.balance_alpha * coupling**2 * G_KPC_KMS2_PER_MSUN * a0
    return float((beta * baryon_mass_msun / model.balance_alpha) ** 0.25)


def solve_radial_equilibrium(
    radius_kpc: float | np.ndarray,
    baryon_mass_msun: float,
    nu: float | None,
    model: RadialModel = RadialModel(),
    *,
    ring_mass_msun: float = 0.0,
    ring_center_kpc: float = 12.0,
    ring_width_kpc: float = 1.0,
    ring_softening_kpc: float = 0.3,
) -> dict[str, np.ndarray | float | None]:
    """Evaluate the closure; nu=None selects the local scale-dependent mode."""
    radius = np.asarray(radius_kpc, dtype=float)
    if radius.ndim != 1 or radius.size < 2:
        raise ValueError("radius_kpc must be a one-dimensional array with at least two points")
    if np.any(~np.isfinite(radius)) or np.any(radius < 0):
        raise ValueError("Radius must be finite and nonnegative")
    if np.any(np.diff(radius) <= 0):
        raise ValueError("Radius values must be strictly increasing")

    if not np.isfinite(ring_mass_msun) or not 0 <= ring_mass_msun < baryon_mass_msun:
        raise ValueError("Ring mass must be nonnegative and less than the total baryonic mass")
    newtonian_v2 = (
        np.asarray(exponential_disk_v2_kms2(
            radius, baryon_mass_msun - ring_mass_msun, model.disk_scale_kpc
        ))
        + gaussian_ring_v2_kms2(
            radius, ring_mass_msun, ring_center_kpc, ring_width_kpc, ring_softening_kpc
        )
    )
    if np.any(newtonian_v2 < 0):
        raise ValueError("Local baryonic acceleration is outward; square-root closure is undefined")
    a0 = model.a0_m_s2 * KPC_METERS / 1e6
    hardening = model.quartic_hardening
    transition_radius = np.sqrt(
        G_KPC_KMS2_PER_MSUN * baryon_mass_msun / a0
    )
    baryon_acceleration = np.divide(
        newtonian_v2, radius, out=np.zeros_like(radius), where=radius > 0
    )
    if nu is None:
        nu_eff, active_acceleration, _ = scale_selected_response(
            baryon_acceleration, a0, model.kappa, model.nu_center
        )
        window = np.asarray(normalized_window_amplitude(nu_eff, model.nu_center))
        coupling = model.kappa * window
        v_flat_asymptotic = 0.0
        balance_beta = 0.0
    else:
        window = float(dispersive_window_gain(nu, model.nu_center))
        coupling = model.kappa * window
        active_acceleration = coupling * np.sqrt(a0 * baryon_acceleration)
        v_flat_asymptotic = quartic_balance_vflat_kms(baryon_mass_msun, nu, model)
        balance_beta = model.balance_alpha * coupling**2 * G_KPC_KMS2_PER_MSUN * a0
    active_v2 = radius * active_acceleration
    field = active_acceleration / a0
    circular_v2 = newtonian_v2 + active_v2
    energy_density = (
        0.5 * field**2 + 0.25 * hardening * field**4
    )
    velocity = np.sqrt(circular_v2)
    dimension = radial_spectral_dimension(radius, field) if radius.size >= 4 else None
    return {
        "radius_kpc": radius,
        "field_u": field,
        "energy_density_proxy": energy_density,
        "newtonian_v2_kms2": newtonian_v2,
        "baryon_acceleration_kms2_per_kpc": baryon_acceleration,
        "active_v2_kms2": active_v2,
        "active_velocity_kms": np.sqrt(active_v2),
        "active_acceleration_kms2_per_kpc": active_acceleration,
        "circular_velocity_kms": velocity,
        "window_gain": window,
        "effective_coupling": coupling,
        "transition_radius_kpc": transition_radius,
        "asymptotic_v_flat_kms": v_flat_asymptotic,
        "quartic_balance_alpha": model.balance_alpha,
        "quartic_balance_beta": balance_beta,
        "spectral_dimension": dimension,
    }


def sparc_rar_acceleration(
    baryon_acceleration: float | np.ndarray, a0: float = A0_M_S2,
) -> float | np.ndarray:
    """Empirical SPARC interpolation in any consistent acceleration units."""
    gbar = np.asarray(baryon_acceleration, dtype=float)
    if np.any(~np.isfinite(gbar)) or np.any(gbar <= 0):
        raise ValueError("Baryonic acceleration must be positive and finite")
    if not np.isfinite(a0) or a0 <= 0:
        raise ValueError("a0 must be positive and finite")
    x = np.sqrt(gbar) / np.sqrt(a0)
    result = gbar / -np.expm1(-x)
    return float(result) if gbar.ndim == 0 else result


def rar_study(samples_per_galaxy: int = 200) -> dict[str, object]:
    """Compare 20 synthetic exponential disks at fixed nu=1, kappa=1.

    The residual spread is relative to the empirical interpolation, not an
    intrinsic scatter or a comparison with observed SPARC measurements.
    """
    radius = radial_grid(samples_per_galaxy)
    masses = np.geomspace(1e7, 1e11, 20)
    scales = np.geomspace(0.5, 5.0, 20)[(7 * np.arange(20)) % 20]
    baryon, observed = [], []
    for mass, scale in zip(masses, scales):
        profile = solve_radial_equilibrium(
            radius, float(mass), 1.0, RadialModel(disk_scale_kpc=float(scale))
        )
        conversion = 1e6 / KPC_METERS
        baryon.append(np.asarray(profile["baryon_acceleration_kms2_per_kpc"]) * conversion)
        observed.append(
            (np.asarray(profile["baryon_acceleration_kms2_per_kpc"])
             + np.asarray(profile["active_acceleration_kms2_per_kpc"])) * conversion
        )
    gbar = np.asarray(baryon)
    gobs = np.asarray(observed)
    residual = np.log10(gobs / sparc_rar_acceleration(gbar))

    def negative_residual(log_g: float) -> float:
        acceleration = np.exp(log_g)
        predicted = acceleration + np.sqrt(A0_M_S2 * acceleration)
        return -abs(float(np.log10(predicted / sparc_rar_acceleration(acceleration))))

    limits = (float(np.log(np.min(gbar))), float(np.log(np.max(gbar))))
    optimum = minimize_scalar(negative_residual, bounds=limits, method="bounded")
    if not optimum.success:
        raise RuntimeError(f"RAR curve comparison failed: {optimum.message}")
    candidates = (limits[0], float(optimum.x), limits[1])
    peak_log_g = min(candidates, key=negative_residual)
    return {
        "mass_msun": masses, "disk_scale_kpc": scales, "radius_kpc": radius,
        "gbar_m_s2": gbar, "gobs_m_s2": gobs, "residual_dex": residual,
        "mean_residual_dex": float(np.mean(residual)),
        "sigma_rar_dex": float(np.std(residual)),
        "rms_residual_dex": float(np.sqrt(np.mean(residual**2))),
        "max_abs_sample_residual_dex": float(np.max(np.abs(residual))),
        "max_curve_difference_dex": -negative_residual(peak_log_g),
        "max_curve_difference_at_gbar_m_s2": float(np.exp(peak_log_g)),
    }


def make_rar_figure(study: dict[str, object], output: Path = DEFAULT_RAR_OUTPUT) -> Path:
    """Render synthetic fixed-window RAR curves and residuals at 300 DPI."""
    gbar = np.asarray(study["gbar_m_s2"])
    gobs = np.asarray(study["gobs_m_s2"])
    residual = np.asarray(study["residual_dex"])
    masses = np.asarray(study["mass_msun"])
    fig, axes = plt.subplots(1, 2, figsize=(13.5, 5.2), constrained_layout=True)
    fig.suptitle(f"{STATUS_LABEL} — 20 disques synthétiques, ν = 1",
                 fontsize=11, fontweight="bold")
    norm = matplotlib.colors.Normalize(vmin=7, vmax=11)
    cmap = plt.get_cmap("viridis")
    curve_x = np.geomspace(np.min(gbar), np.max(gbar), 500)
    axes[0].loglog(curve_x, curve_x, color="gray", ls=":", label="Newton")
    axes[0].loglog(curve_x, curve_x + np.sqrt(A0_M_S2 * curve_x),
                   color="black", lw=1.6, label="Fermeture imposée", zorder=2)
    axes[0].loglog(curve_x, sparc_rar_acceleration(curve_x),
                   color="#d95f02", ls="--", lw=1.6, label="Interpolation SPARC")
    for mass, x, y in zip(masses, gbar, gobs):
        axes[0].scatter(x, y, s=5, alpha=0.6, color=cmap(norm(np.log10(mass))),
                        rasterized=True, zorder=3)
    axes[0].set(xlabel="g_bar (m/s²)", ylabel="g_obs (m/s²)",
                title="A — Accélérations des modèles")
    axes[0].legend(fontsize=8, loc="upper left")
    fig.colorbar(matplotlib.cm.ScalarMappable(norm=norm, cmap=cmap), ax=axes[0],
                 label="log₁₀(M_b / M☉)")
    axes[1].hist(residual.ravel(), bins=35, color="#1b9e77", edgecolor="white")
    axes[1].axvline(0, color="black", ls=":", label="Accord exact")
    axes[1].axvline(study["mean_residual_dex"], color="#d95f02", ls="--",
                    label=f"Moyenne = {study['mean_residual_dex']:.4f} dex")
    axes[1].set(xlabel="log₁₀(g_obs / g_SPARC) (dex)", ylabel="Nombre de rayons",
                title=f"B — Résidus : σ = {study['sigma_rar_dex']:.4f} dex")
    axes[1].legend(fontsize=8)
    for ax in axes:
        ax.grid(alpha=0.2, which="both")
    output.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(output, dpi=300, bbox_inches="tight")
    plt.close(fig)
    return output


def renzo_ring_study(
    nu: float,
    radius_kpc: np.ndarray | None = None,
    total_mass_msun: float = 5e10,
    ring_mass_msun: float = 5e9,
    model: RadialModel = RadialModel(),
) -> dict[str, np.ndarray | float | None]:
    """Compare equal-total-mass disks, with and without a gas/stellar ring."""
    radius = np.linspace(5.0, 20.0, 301) if radius_kpc is None else np.asarray(radius_kpc)
    if radius.ndim != 1 or radius.size < 2 or not radius[0] <= 12.0 <= radius[-1]:
        raise ValueError("The study grid must include or bracket 12 kpc")
    smooth = solve_radial_equilibrium(radius, total_mass_msun, nu, model)
    ring = solve_radial_equilibrium(
        radius, total_mass_msun, nu, model, ring_mass_msun=ring_mass_msun
    )
    delta_baryon_v2 = np.asarray(ring["newtonian_v2_kms2"]) - np.asarray(smooth["newtonian_v2_kms2"])
    delta_active_v2 = np.asarray(ring["active_v2_kms2"]) - np.asarray(smooth["active_v2_kms2"])
    delta_active_v = np.asarray(ring["active_velocity_kms"]) - np.asarray(smooth["active_velocity_kms"])
    delta_baryon_g = np.asarray(ring["baryon_acceleration_kms2_per_kpc"]) - np.asarray(smooth["baryon_acceleration_kms2_per_kpc"])
    delta_active_g = np.asarray(ring["active_acceleration_kms2_per_kpc"]) - np.asarray(smooth["active_acceleration_kms2_per_kpc"])
    delta_total_v = np.asarray(ring["circular_velocity_kms"]) - np.asarray(smooth["circular_velocity_kms"])
    correlation = None
    if np.std(delta_baryon_g) > 0 and np.std(delta_active_g) > 0:
        correlation = float(np.corrcoef(delta_baryon_g, delta_active_g)[0, 1])
    return {
        "radius_kpc": radius,
        "delta_baryon_v2_kms2": delta_baryon_v2,
        "delta_active_v2_kms2": delta_active_v2,
        "delta_active_velocity_kms": delta_active_v,
        "delta_baryon_acceleration_kms2_per_kpc": delta_baryon_g,
        "delta_active_acceleration_kms2_per_kpc": delta_active_g,
        "smooth_active_velocity_kms": np.asarray(smooth["active_velocity_kms"]),
        "ring_active_velocity_kms": np.asarray(ring["active_velocity_kms"]),
        "active_velocity_at_12_kms": float(np.interp(12.0, radius, delta_active_v)),
        "active_peak_abs_velocity_kms": float(np.max(np.abs(delta_active_v))),
        "acceleration_correlation": correlation,
        "delta_total_velocity_kms": delta_total_v,
        "baryon_peak_abs_v2_kms2": float(np.max(np.abs(delta_baryon_v2))),
        "active_peak_abs_v2_kms2": float(np.max(np.abs(delta_active_v2))),
        "total_peak_abs_velocity_kms": float(np.max(np.abs(delta_total_v))),
        "window_gain": float(ring["window_gain"]),
    }


def radial_spectral_dimension(radius_kpc: np.ndarray,
                              field: np.ndarray) -> float | None:
    """Non-DC radial Fourier participation ratio after uniform resampling."""
    radius = np.asarray(radius_kpc, dtype=float)
    values = np.asarray(field, dtype=float)
    if radius.ndim != 1 or values.shape != radius.shape or radius.size < 4:
        raise ValueError("radius and field must be matching one-dimensional arrays")
    if (np.any(~np.isfinite(radius)) or np.any(np.diff(radius) <= 0)
            or np.any(~np.isfinite(values))):
        raise ValueError("Radius must increase and radius/field values must be finite")
    if np.max(np.abs(values)) <= 1e-14:
        return None
    uniform_radius = np.linspace(radius[0], radius[-1], radius.size)
    uniform_values = np.interp(uniform_radius, radius, values)
    centered = uniform_values - np.mean(uniform_values)
    spectrum = np.fft.rfft(centered * np.hanning(values.size))[1:]
    modal_energy = np.abs(spectrum)**2
    total = float(np.sum(modal_energy))
    if not np.isfinite(total) or total <= 0:
        return None
    return float(total**2 / np.sum(modal_energy**2))


def plateau_diagnostics(
    profile: dict[str, np.ndarray | float | None],
    fit_min_kpc: float = 15.0,
    fit_max_kpc: float = 50.0,
    flat_min_kpc: float = 30.0,
) -> dict[str, float]:
    """Measure the log-slope and mean outer speed on explicitly selected intervals."""
    radius = np.asarray(profile["radius_kpc"])
    velocity = np.asarray(profile["circular_velocity_kms"])
    fit_mask = (radius >= fit_min_kpc) & (radius <= fit_max_kpc) & (velocity > 0)
    flat_mask = (radius >= flat_min_kpc) & (radius <= fit_max_kpc)
    if np.count_nonzero(fit_mask) < 3 or not np.any(flat_mask):
        raise ValueError("Radial grid does not resolve the requested outer intervals")
    slope = float(np.polyfit(np.log(radius[fit_mask]), np.log(velocity[fit_mask]), 1)[0])
    return {
        "v_flat_kms": float(np.mean(velocity[flat_mask])),
        "log_slope_15_50": slope,
    }


def fit_tully_fisher(
    masses_msun: np.ndarray,
    flat_speeds_kms: np.ndarray,
) -> dict[str, float | list[float]]:
    """Fit log(v_flat) = intercept + slope*log(M_b); expected slope is 1/4."""
    masses = np.asarray(masses_msun, dtype=float)
    speeds = np.asarray(flat_speeds_kms, dtype=float)
    if (masses.ndim != 1 or speeds.shape != masses.shape or masses.size < 3
            or np.any(~np.isfinite(masses)) or np.any(masses <= 0)
            or np.any(~np.isfinite(speeds)) or np.any(speeds <= 0)):
        raise ValueError("At least three positive finite masses and speeds are required")
    x, y = np.log(masses), np.log(speeds)
    slope, intercept = np.polyfit(x, y, 1)
    fitted = intercept + slope * x
    residuals = y - fitted
    total_variation = float(np.sum((y - np.mean(y))**2))
    r_squared = 1.0 - float(np.sum(residuals**2)) / total_variation
    return {
        "log_slope": float(slope),
        "r_squared": float(r_squared),
        "log_residuals": residuals.tolist(),
        "v4_over_mass": (speeds**4 / masses).tolist(),
    }


def tully_fisher_convergence(
    model: RadialModel = RadialModel(),
    outer_radii_kpc: tuple[float, ...] = (50.0, 100.0, 250.0, 1000.0),
    samples: int = 240,
) -> list[dict[str, float]]:
    """Measure convergence of finite-radius fits toward the imposed asymptotic law."""
    if samples < 16:
        raise ValueError("samples must be at least 16")
    if (not outer_radii_kpc or any(
        not np.isfinite(value) or value <= 0 for value in outer_radii_kpc
    )):
        raise ValueError("outer_radii_kpc must contain positive finite values")
    results = []
    for outer_radius in outer_radii_kpc:
        radius = np.linspace(0.7 * outer_radius, outer_radius, samples)
        speeds = []
        for mass in DEFAULT_BARYON_MASSES_MSUN:
            profile = solve_radial_equilibrium(radius, mass, model.nu_center, model)
            speeds.append(float(np.mean(profile["circular_velocity_kms"])))
        fit = fit_tully_fisher(np.asarray(DEFAULT_BARYON_MASSES_MSUN),
                               np.asarray(speeds))
        results.append({
            "outer_radius_kpc": float(outer_radius),
            "log_slope": fit["log_slope"],
            "absolute_slope_error": abs(fit["log_slope"] - 0.25),
        })
    return results


def run_study(samples: int = 800) -> dict[str, object]:
    """Run the three-regime sweep and the baryonic-mass comparison."""
    model = RadialModel()
    radius = radial_grid(samples)
    nu_lower, nu_upper = critical_viscosity_window(model.nu_center)
    sweep = np.geomspace(0.01 * model.nu_center, 100.0 * model.nu_center, 121)
    sweep_profiles = [
        solve_radial_equilibrium(radius, DEFAULT_BARYON_MASSES_MSUN[1], float(nu), model)
        for nu in sweep
    ]
    dimension_values = [
        np.nan if p["spectral_dimension"] is None else float(p["spectral_dimension"])
        for p in sweep_profiles
    ]
    nu_weak = 0.01 * model.nu_center
    nu_critical = model.nu_center
    nu_overdamped = 100.0 * model.nu_center
    baseline_mass = DEFAULT_BARYON_MASSES_MSUN[1]
    regimes = {
        "quasi_frictionless": solve_radial_equilibrium(
            radius, baseline_mass, nu_weak, model
        ),
        "critical_window": solve_radial_equilibrium(
            radius, baseline_mass, nu_critical, model
        ),
        "overdamped": solve_radial_equilibrium(
            radius, baseline_mass, nu_overdamped, model
        ),
    }

    mass_results = []
    for mass in DEFAULT_BARYON_MASSES_MSUN:
        profile = solve_radial_equilibrium(radius, mass, nu_critical, model)
        diagnostics = plateau_diagnostics(profile)
        mass_results.append({
            "baryon_mass_msun": mass,
            **diagnostics,
            "asymptotic_v_flat_kms": profile["asymptotic_v_flat_kms"],
            "spectral_dimension": profile["spectral_dimension"],
        })
    tf_fit = fit_tully_fisher(
        np.asarray([row["baryon_mass_msun"] for row in mass_results]),
        np.asarray([row["v_flat_kms"] for row in mass_results]),
    )
    asymptotic_tf_fit = fit_tully_fisher(
        np.asarray([row["baryon_mass_msun"] for row in mass_results]),
        np.asarray([row["asymptotic_v_flat_kms"] for row in mass_results]),
    )

    return {
        "status": STATUS_LABEL,
        "model": model,
        "radius_kpc": radius,
        "nu_lower": nu_lower,
        "nu_upper": nu_upper,
        "nu_sweep": sweep,
        "sweep_spectral_dimension": np.asarray(dimension_values),
        "regime_nu": {
            "quasi_frictionless": nu_weak,
            "critical_window": nu_critical,
            "overdamped": nu_overdamped,
        },
        "regimes": regimes,
        "mass_results": mass_results,
        "tully_fisher_fit": tf_fit,
        "asymptotic_tully_fisher_fit": asymptotic_tf_fit,
        "tully_fisher_convergence": tully_fisher_convergence(model),
    }


def make_figure(study: dict[str, object], output: Path = DEFAULT_OUTPUT) -> Path:
    """Write the three-panel 300-DPI exploratory figure."""
    model = study["model"]
    radius = np.asarray(study["radius_kpc"])
    regimes = study["regimes"]
    nu_values = study["regime_nu"]
    assert isinstance(model, RadialModel)
    assert isinstance(regimes, dict) and isinstance(nu_values, dict)

    mass = DEFAULT_BARYON_MASSES_MSUN[1]
    newtonian_v = np.sqrt(np.asarray(exponential_disk_v2_kms2(
        radius, mass, model.disk_scale_kpc
    )))
    plot_radius = np.r_[0.0, radius]
    weak = regimes["quasi_frictionless"]
    critical = regimes["critical_window"]
    overdamped = regimes["overdamped"]

    fig, axes = plt.subplots(1, 3, figsize=(16, 5.2), constrained_layout=True)
    fig.suptitle(f"{STATUS_LABEL} — équilibre radial phénoménologique",
                 fontsize=12, fontweight="bold")

    axes[0].plot(plot_radius, np.r_[0.0, newtonian_v], color="black", lw=2,
                 label="Disque baryonique newtonien seul")
    axes[0].plot(plot_radius, np.r_[0.0, overdamped["circular_velocity_kms"]], color="#d95f02",
                 ls="--", lw=2, label=f"Hors fenêtre, ν={nu_values['overdamped']:.0f}")
    axes[0].plot(plot_radius, np.r_[0.0, critical["circular_velocity_kms"]], color="#1b9e77",
                 lw=2.2, label=f"Fenêtre active, ν={nu_values['critical_window']:.2g}")
    axes[0].set(title="A — Courbes de rotation",
                xlabel="Rayon (kpc)", ylabel="Vitesse circulaire (km/s)",
                xlim=(0, 50))
    axes[0].grid(alpha=0.25)
    axes[0].legend(fontsize=8)

    for key, label, color in (
        ("quasi_frictionless", "ν bas", "#7570b3"),
        ("critical_window", "fenêtre", "#1b9e77"),
        ("overdamped", "ν élevé", "#d95f02"),
    ):
        profile = regimes[key]
        axes[1].plot(
            profile["radius_kpc"], profile["energy_density_proxy"],
            label=label, color=color, lw=2,
        )
    axes[1].set(title="B — Énergie radiale et spectre",
                xlabel="Rayon (kpc)", ylabel="Densité d’énergie proxy (sans dimension)",
                xlim=(0, 50))
    axes[1].grid(alpha=0.25)
    axes[1].legend(loc="upper left", fontsize=7)
    inset = axes[1].inset_axes([0.54, 0.54, 0.43, 0.4])
    sweep = np.asarray(study["nu_sweep"])
    dimensions = np.asarray(study["sweep_spectral_dimension"])
    valid = np.isfinite(dimensions)
    inset.plot(sweep[valid], dimensions[valid], color="#386cb0", lw=1.6)
    inset.axvspan(study["nu_lower"], study["nu_upper"], color="#1b9e77", alpha=0.16)
    inset.set_xscale("log")
    inset.set(title="D_eff(ν)",
              xlabel="ν (sans dimension)", ylabel="D_eff")
    inset.tick_params(labelsize=7)
    inset.grid(alpha=0.2)

    mass_rows = study["mass_results"]
    masses = np.asarray([row["baryon_mass_msun"] for row in mass_rows])
    speeds = np.asarray([row["v_flat_kms"] for row in mass_rows])
    fit = study["tully_fisher_fit"]
    log_x = np.log(masses)
    fitted = np.exp(np.polyval(np.polyfit(log_x, np.log(speeds), 1), log_x))
    axes[2].loglog(masses, speeds, "o", ms=7, color="#386cb0",
                   label="Moyenne mesurée 30–50 kpc")
    asymptotic_speeds = np.asarray([
        row["asymptotic_v_flat_kms"] for row in mass_rows
    ])
    axes[2].loglog(masses, asymptotic_speeds, "s", ms=6, mfc="white",
                   color="#1b9e77", label="Équilibre quartique asymptotique")
    axes[2].loglog(masses, fitted, "-", color="#f0027f",
                   label=f"Ajustement fini, pente={fit['log_slope']:.3f}")
    axes[2].set(title="C — Relation baryonique v_flat–M_b",
                xlabel="Masse baryonique (M☉)", ylabel="v_flat (km/s)")
    axes[2].grid(alpha=0.25, which="both")
    axes[2].legend(fontsize=8)
    axes[2].text(
        0.04, 0.96,
        f"R²={fit['r_squared']:.5f}\nPente BTFR attendue: 0,25",
        transform=axes[2].transAxes, va="top", fontsize=9,
    )

    output.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(output, dpi=300, bbox_inches="tight")
    plt.close(fig)
    return output


def make_renzo_figure(output: Path = DEFAULT_RENZO_OUTPUT) -> Path:
    """Compare local baryonic and active responses inside and outside the window."""
    inside = renzo_ring_study(1.0)
    outside = renzo_ring_study(100.0)
    radius = np.asarray(inside["radius_kpc"])
    fig, axes = plt.subplots(1, 3, figsize=(15, 4.7), constrained_layout=True)
    fig.suptitle(STATUS_LABEL, fontsize=11, fontweight="bold")
    axes[0].plot(radius, np.exp(-0.5 * ((radius - 12.0) / 1.0)**2), color="#7b3294")
    axes[0].set(title="A — Anneau gaussien ajouté",
                xlabel="Rayon (kpc)", ylabel="Densité surfacique relative")
    axes[1].plot(radius, inside["smooth_active_velocity_kms"], label="Disque seul")
    axes[1].plot(radius, inside["ring_active_velocity_kms"], label="Disque + anneau")
    axes[1].set(title="B — Vitesse active, ν = 1",
                xlabel="Rayon (kpc)", ylabel="v_vac (km/s)")
    axes[1].legend(fontsize=8)
    axes[2].plot(radius, inside["delta_baryon_acceleration_kms2_per_kpc"],
                 color="black", label="Δg baryonique")
    axes[2].plot(radius, inside["delta_active_acceleration_kms2_per_kpc"],
                 color="#1b9e77", label="Δg actif, ν = 1")
    axes[2].plot(radius, outside["delta_active_acceleration_kms2_per_kpc"],
                 color="#d95f02", ls="--", label="Δg actif, ν = 100")
    axes[2].axhline(0, color="gray", lw=0.8)
    axes[2].set(title="C — Réponse locale et extinction",
                xlabel="Rayon (kpc)", ylabel="Δg ((km/s)²/kpc)")
    axes[2].legend(fontsize=8)
    for ax in axes:
        ax.axvline(12.0, color="gray", ls=":", lw=0.8)
        ax.grid(alpha=0.25)
    output.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(output, dpi=300, bbox_inches="tight")
    plt.close(fig)
    return output


def make_scale_selection_figure(output: Path = DEFAULT_SCALE_OUTPUT) -> Path:
    """Illustrate scale selection for separate Sun and galaxy toy sources."""
    nu = np.geomspace(1e-4, 3e4, 600)
    earth_g = SOLAR_GM_M3_S2 / AU_METERS**2
    oort_g = SOLAR_GM_M3_S2 / (1e4 * AU_METERS)**2
    earth_nu = float(np.sqrt(earth_g / A0_M_S2))
    oort_nu = float(np.sqrt(oort_g / A0_M_S2))
    galaxy_radius = np.geomspace(5.0, 100.0, 400)
    galaxy = solve_radial_equilibrium(galaxy_radius, 5e10, None)
    galaxy_g = np.asarray(galaxy["baryon_acceleration_kms2_per_kpc"])
    galaxy_nu, _, galaxy_ratio = scale_selected_response(galaxy_g, A0_KMS2_PER_KPC)
    solar_radius_au = np.geomspace(1.0, 1e5, 400)
    solar_g = SOLAR_GM_M3_S2 / (solar_radius_au * AU_METERS)**2
    _, _, solar_ratio = scale_selected_response(solar_g, A0_M_S2)
    galaxy_region = (galaxy_radius >= 5) & (galaxy_radius <= 50)
    lower, upper = critical_viscosity_window()
    fig, axes = plt.subplots(1, 2, figsize=(14, 5.2), constrained_layout=True)
    fig.suptitle(STATUS_LABEL, fontsize=11, fontweight="bold")
    axes[0].semilogx(nu, normalized_window_amplitude(nu), color="#1b9e77")
    axes[0].axhline(1 / np.sqrt(2), color="gray", ls="--", label="Demi-puissance")
    axes[0].axvline(lower, color="gray", ls=":", label="ν₁ = √2 − 1")
    axes[0].axvline(upper, color="gray", ls=":", label="ν₂ = √2 + 1")
    axes[0].axvspan(lower, upper, color="#1b9e77", alpha=0.1)
    axes[0].axvspan(float(np.min(galaxy_nu[galaxy_region])),
                    float(np.max(galaxy_nu[galaxy_region])),
                    color="#7570b3", alpha=0.17, label="Disque modèle 5–50 kpc")
    for x, label, offset in (
        (earth_nu, "Terre", (-8, 28)),
        (oort_nu, "Oort (10⁴ UA)", (10, -25)),
        (1e-3, "ν ≪ 1\nillustratif", (8, 28)),
    ):
        y = float(normalized_window_amplitude(x))
        axes[0].plot(x, y, "o", ms=5)
        axes[0].annotate(label, (x, y), xytext=offset, textcoords="offset points",
                         ha="right" if x == earth_nu else "left", fontsize=8,
                         arrowprops={"arrowstyle": "-", "color": "gray"})
    axes[0].set(xlabel="ν effectif", ylabel="Amplitude W(ν)",
                title="A — Fenêtre algébrique")
    axes[0].legend(fontsize=8, loc="upper right")
    axes[1].loglog(solar_radius_au * AU_METERS / KPC_METERS, solar_ratio,
                   label="Soleil isolé : 1–10⁵ UA")
    axes[1].loglog(galaxy_radius, galaxy_ratio, label="Disque galactique : 5–100 kpc")
    axes[1].axhline(1e-4, color="gray", ls="--", lw=1, label="Repère 10⁻⁴ (pas une borne orbitale)")
    axes[1].set(xlabel="Rayon autour de chaque source (kpc)",
                ylabel="g_vac / g_bar", title="B — Écart relatif, sources distinctes")
    axes[1].text(0.5, 0.03, "Gap non modélisé ; précision orbitale non établie",
                 transform=axes[1].transAxes, ha="center", fontsize=8)
    axes[1].legend(fontsize=7, loc="upper left")
    for ax in axes:
        ax.grid(alpha=0.25, which="both")
    output.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(output, dpi=300, bbox_inches="tight")
    plt.close(fig)
    return output


def make_missing_satellites_figure(
    output: Path = DEFAULT_MISSING_SATELLITES_OUTPUT,
) -> Path:
    """Illustrate a mass threshold, not a simulation of halo formation."""
    masses = np.geomspace(1e6, 1e11, 500)
    fig, axes = plt.subplots(1, 2, figsize=(14, 5), constrained_layout=True)
    fig.suptitle(STATUS_LABEL, fontsize=11, fontweight="bold")
    for radius, color in ((0.5, "#7570b3"), (1.0, "#1b9e77"), (10.0, "#d95f02")):
        study = point_mass_threshold_study(masses, radius)
        label = f"R = {radius:g} kpc ; Mcrit = {study['critical_mass_msun']:.2g} M☉"
        axes[0].loglog(masses, study["nu_eff"], color=color, label=label)
        axes[1].semilogx(masses, study["apparent_mass_ratio"], color=color,
                        label=f"R = {radius:g} kpc")
        axes[0].axvline(study["critical_mass_msun"], color=color, ls=":", alpha=0.6)
    lower, upper = critical_viscosity_window()
    axes[0].axhline(lower, color="black", ls="--", label="ν₁ = √2 − 1")
    axes[0].axhline(upper, color="gray", ls="--", label="ν₂ = √2 + 1")
    for mass, radius, label, offset in (
        (1e6, 0.5, "Naine illustrative", (7, 8)),
        (1e11, 10.0, "Spirale illustrative", (-110, 9)),
    ):
        point = point_mass_threshold_study(np.array([mass]), radius)
        axes[0].plot(mass, point["nu_eff"][0], "o", color="black")
        axes[0].annotate(label, (mass, point["nu_eff"][0]), xytext=offset,
                         textcoords="offset points", fontsize=8)
    axes[0].set(xlabel="Masse baryonique supposée enfermée (M☉)",
                ylabel="ν_eff = √(GM / a₀R²)", title="A — Position par rapport aux seuils")
    axes[1].set(xlabel="Masse baryonique supposée enfermée (M☉)",
                ylabel="M_dyn / M_b (proxy monopolaire)",
                title="B — Rapport apparent dans la fermeture")
    axes[1].text(0.5, 0.05, "Aucune prédiction de formation des sous-halos",
                 transform=axes[1].transAxes, ha="center", fontsize=8)
    for ax in axes:
        ax.grid(alpha=0.25, which="both")
        ax.legend(fontsize=8, loc="best")
    output.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(output, dpi=300, bbox_inches="tight")
    plt.close(fig)
    return output


def summary_for_report(study: dict[str, object]) -> dict[str, object]:
    """Return JSON-serializable results, excluding raw radial arrays."""
    regimes = {}
    for name, profile in study["regimes"].items():
        diagnostics = plateau_diagnostics(profile)
        regimes[name] = {
            "nu": study["regime_nu"][name],
            "window_gain": profile["window_gain"],
            "D_eff_radial_spectral": profile["spectral_dimension"],
            **diagnostics,
        }
    return {
        "status": study["status"],
        "nu1_star": study["nu_lower"],
        "nu2_star": study["nu_upper"],
        "regimes": regimes,
        "mass_results": study["mass_results"],
        "tully_fisher_fit": study["tully_fisher_fit"],
        "asymptotic_tully_fisher_fit": study["asymptotic_tully_fisher_fit"],
        "tully_fisher_convergence": study["tully_fisher_convergence"],
        "closure": (
            "g_vac=chi*sqrt(a0*g_bar); chi=kappa*W(nu); "
            "v_flat^4=chi^2*G*M_b*a0 asymptotically"
        ),
        "scope": (
            "The quartic balance implication is algebraically Lean-certified; "
            "the physical balance and radial closure remain exploratory."
        ),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=DEFAULT_OUTPUT)
    parser.add_argument("--renzo-output", type=Path, default=DEFAULT_RENZO_OUTPUT)
    parser.add_argument("--scale-output", type=Path, default=DEFAULT_SCALE_OUTPUT)
    parser.add_argument("--missing-satellites-output", type=Path,
                        default=DEFAULT_MISSING_SATELLITES_OUTPUT)
    parser.add_argument("--rar-output", type=Path, default=DEFAULT_RAR_OUTPUT)
    parser.add_argument("--samples", type=int, default=800)
    args = parser.parse_args()
    study = run_study(args.samples)
    output = make_figure(study, args.output)
    renzo_output = make_renzo_figure(args.renzo_output)
    scale_output = make_scale_selection_figure(args.scale_output)
    missing_satellites_output = make_missing_satellites_figure(args.missing_satellites_output)
    rar = rar_study()
    rar_output = make_rar_figure(rar, args.rar_output)
    print(f"{STATUS_LABEL}")
    print(f"Figure: {output} (300 DPI)")
    print(f"Renzo figure: {renzo_output} (300 DPI)")
    print(f"Scale figure: {scale_output} (300 DPI)")
    print(f"Mass-threshold figure: {missing_satellites_output} (300 DPI)")
    print(f"RAR figure: {rar_output} (300 DPI)")
    report = summary_for_report(study)
    report["rar_fixed_nu_1"] = {
        key: rar[key] for key in (
            "mean_residual_dex", "sigma_rar_dex", "rms_residual_dex",
            "max_abs_sample_residual_dex", "max_curve_difference_dex",
            "max_curve_difference_at_gbar_m_s2",
        )
    }
    print(json.dumps(report, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()

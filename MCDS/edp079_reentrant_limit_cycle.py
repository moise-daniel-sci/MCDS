"""Reentrant linear windows and forced, nonlinear EDP079 Galerkin dynamics.

All parameters and outputs are dimensionless. Numerical periodicity tests
are evidence, not proofs of a limit cycle or of an infinite-dimensional result.
"""

import argparse
import json
from pathlib import Path

import mpmath as mp
import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import eig, eigh, eigvals, solve
from scipy.optimize import brentq
from scipy.signal import find_peaks

import edp079_independent_spectrum as hermite
import edp079_real_transport_spectrum as modes

KAPPA = 6500.0
NU_GRID = np.linspace(0, 5, 101)


def high_mode_tail_probe(counts=(4, 8, 12, 16, 24, 32), tail_count=12,
                         order=200, dps=90):
    """Finite dual-tail samples for curvature-normalized high clamped modes."""
    nodes, weights = np.polynomial.legendre.leggauss(order)
    x, weights = (nodes+1)/2, weights/2
    fields = [[], [], []]
    with mp.workdps(dps):
        for j in range(max(counts) + tail_count):
            root = mp.findroot(lambda b: mp.cos(b) - 1/mp.cosh(b),
                               (j+mp.mpf("1.5"))*mp.pi)
            samples = np.array([[float(value) for value in modes.mode_fields(root, mp.mpf(point))]
                                for point in x])
            samples /= np.sqrt(np.dot(weights, samples[:, 0]**2))
            for derivative in range(3):
                fields[derivative].append(samples[:, derivative])
    phi, slope, curve = (np.array(field) for field in fields)
    mass, stiffness, transport, gradient, bending = matrices(x, weights, phi, slope, curve)
    background_slope = 2*x*(1-x)*(1-2*x)
    fourier = float(np.sum(weights*background_slope**2*np.cos(4*np.pi*x)))
    fourier_exact = 9*(5-2*np.pi**2)/(16*np.pi**6)
    if abs(fourier-fourier_exact) > 1e-11:
        raise ArithmeticError("Background Fourier coefficient check failed")
    ritz = polynomial_ritz_residual(50)
    z = complex(ritz["lambda_real"], ritz["lambda_imag"])
    nu = 0.1
    induration = stiffness-bending
    curve_norms = np.sqrt(np.sum((curve*curve)*weights, axis=1))
    normalized_bending = bending / curve_norms[:, None] / curve_norms[None, :]
    normalized_mass = mass - np.eye(len(mass))
    samples = []
    for n in counts:
        source = n-1
        tail = slice(n, n+tail_count)
        normalization = curve_norms[source] * curve_norms[tail]
        tangent = induration[tail, source] / normalization
        total = ((stiffness[tail, source] + KAPPA*transport[tail, source])
                 / normalization)
        pencil = ((stiffness[tail, source] + KAPPA*transport[tail, source]
                   + z*(mass[tail, source] + nu*gradient[tail, source])
                   + z*z*mass[tail, source]) / normalization)
        sample = {"N": n, "tail_count": tail_count,
                  "partial_residual_dual_norm": float(np.linalg.norm(total)),
                  "partial_pencil_residual_dual_norm": float(np.linalg.norm(pencil)),
                  "partial_induration_dual_norm": float(np.linalg.norm(tangent))}
        if tail_count >= 4:
            sample["induration_four_mode_coupling"] = float(tangent[3])
        samples.append(sample)
    return {"kappa": KAPPA, "nu": nu, "lambda_real": z.real, "lambda_imag": z.imag,
            "quadrature_order": order, "decimal_precision": dps,
            "background_fourier_coefficient_4pi": fourier,
            "background_fourier_closed_form": float(fourier_exact),
            "maximum_mass_orthogonality_error": float(np.max(np.abs(normalized_mass))),
            "maximum_bending_orthogonality_error": float(np.max(
                np.abs(normalized_bending - 13*np.eye(len(mass))))),
            "samples": samples}


def polynomial_ritz_residual(dps=60):
    """Numerical continuous H^-2 residual of the two-polynomial Ritz mode."""
    with mp.workdps(dps):
        nu = mp.mpf(1) / 10
        kappa = mp.mpf(6500)
        a = mp.mpf(72360) / 11
        b = mp.mpf(670392) / 13
        pencil = lambda z: ((z*z + (1+12*nu)*z + a)
                            * (z*z + (1+44*nu)*z + b) + 464750000)
        z = mp.findroot(pencil, (mp.mpc(1, 150), mp.mpc(2, 150)))
        ratio = -(z*z + (1+12*nu)*z + a) / kappa

        def f(x):
            return x*x*(1-x)**2

        def g(x):
            return (2*x-1)*f(x)

        def u(x):
            return f(x) + ratio*g(x)

        nodes, weights = mp.gauss_quadrature(16, "legendre")
        nodes = [(node+1)/2 for node in nodes]
        weights = [weight/2 for weight in weights]

        def integral(function):
            return mp.fsum(weight*function(x) for x, weight in zip(nodes, weights))

        norm = mp.sqrt(integral(lambda x: abs(mp.diff(u, x, 2))**2))

        def residual(x):
            p = 2*x*(1-x)*(1-2*x)
            w = 2*(1-6*x+6*x*x)
            wp = -12+24*x
            return ((13+p*p)*mp.diff(u, x, 4)
                    + 4*p*w*mp.diff(u, x, 3)
                    + (3*w*w+4*p*wp-nu*z)*mp.diff(u, x, 2)
                    + (4*w*wp+48*p+kappa)*mp.diff(u, x)
                    + (z*z+z)*u(x)) / norm

        i4 = integral(lambda x: (1-x)**3 * residual(x) / 6)
        i3 = integral(lambda x: (1-x)**2 * residual(x) / 2)
        cubic = 2*i4-i3
        quadratic = i3-3*i4

        def riesz_curvature(x):
            primitive = mp.fsum(weight*x*(x-x*node)*residual(x*node)
                                for node, weight in zip(nodes, weights))
            return primitive + 6*cubic*x + 2*quadratic

        dual_norm = mp.sqrt(integral(lambda x: abs(riesz_curvature(x))**2))
        moments = [abs(integral(lambda x: residual(x)*v(x))) for v in (f, g)]
        test = lambda x: x*x*f(x)
        weak_value = integral(lambda x: residual(x)*test(x))
        riesz_value = integral(lambda x: riesz_curvature(x)*mp.diff(test, x, 2))
        mismatch = abs(weak_value-riesz_value)
        if mismatch > mp.sqrt(mp.eps) * (1 + abs(weak_value)):
            raise ArithmeticError("Continuous Riesz representation check failed")

        def weak_density(x):
            p = mp.diff(f, x)
            w = mp.diff(f, x, 2)
            ux, uxx = mp.diff(u, x), mp.diff(u, x, 2)
            vx, vxx = mp.diff(test, x), mp.diff(test, x, 2)
            return ((13*uxx*vxx + w*w*ux*vx + 2*p*w*(ux*vxx+uxx*vx)
                     + p*p*uxx*vxx + nu*z*ux*vx + kappa*ux*test(x)
                     + (z*z+z)*u(x)*test(x)) / norm)

        weak_error = abs(weak_value-integral(weak_density))
        if weak_error > mp.sqrt(mp.eps) * (1 + abs(weak_value)):
            raise ArithmeticError("Continuous tangent weak-form check failed")
        return {"kappa": 6500, "nu": 0.1, "decimal_precision": dps,
                "lambda_real": float(z.real), "lambda_imag": float(z.imag),
                "normalization": "curvature norm of the polynomial Ritz vector is one",
                "residual_Hminus2_curvature_dual": float(dual_norm),
                "ritz_test_moments": [float(value) for value in moments],
                "riesz_weak_check_error": float(mismatch),
                "tangent_weak_check_error": float(weak_error)}


def modal_data(count, order=100, dps=50):
    """Clamped biharmonic modes evaluated in arbitrary precision."""
    with mp.workdps(dps):
        nodes, weights = mp.gauss_quadrature(order, "legendre")
        x = [(node + 1) / 2 for node in nodes]
        weights = [weight / 2 for weight in weights]
        roots = [mp.findroot(lambda b: mp.cos(b) - 1 / mp.cosh(b),
                             (j + mp.mpf("1.5")) * mp.pi)
                 for j in range(count)]
        fields = [[], [], []]
        for root in roots:
            samples = [modes.mode_fields(root, value) for value in x]
            scale = mp.sqrt(mp.fsum(weight * value[0]**2
                                    for weight, value in zip(weights, samples)))
            for derivative in range(3):
                fields[derivative].append(
                    [float(value[derivative] / scale) for value in samples])
        return (np.array([float(v) for v in x]), np.array([float(v) for v in weights]),
                *(np.array(field) for field in fields))


def hermite_reduced_data(elements, count):
    """C1 Hermite fields projected onto the first discrete bending modes."""
    nodes, gauss_weights = np.polynomial.legendre.leggauss(6)
    h = 1.0 / elements
    dofs = 2 * (elements + 1)
    x = np.empty(6 * elements)
    weights = np.empty_like(x)
    fields = [np.zeros((dofs, len(x))) for _ in range(3)]
    for element in range(elements):
        indices = np.arange(2 * element, 2 * element + 4)
        for j, (node, weight) in enumerate(zip(nodes, gauss_weights)):
            s = (node + 1) / 2
            k = 6 * element + j
            x[k] = (element + s) * h
            weights[k] = weight * h / 2
            fields[0][indices, k] = [1-3*s*s+2*s**3, s-2*s*s+s**3,
                                      3*s*s-2*s**3, -s*s+s**3]
            fields[1][indices, k] = np.array([-6*s+6*s*s, 1-4*s+3*s*s,
                                              6*s-6*s*s, -2*s+3*s*s]) / h
            fields[2][indices, k] = np.array([-6+12*s, -4+6*s,
                                              6-12*s, -2+6*s]) / h**2
    phi, slope, curve = (field[2:-2] for field in fields)
    mass = (phi * weights) @ phi.T
    bending = (curve * weights) @ curve.T
    _, vectors = eigh(bending, mass, subset_by_index=(0, count-1))
    return x, weights, vectors.T @ phi, vectors.T @ slope, vectors.T @ curve


def matrices(x, weights, phi, slope, curve):
    """Mass, exact tangent stiffness, real transport and gradient matrices."""
    p = 2*x*(1-x)*(1-2*x)
    w = 2*(1-6*x+6*x*x)
    mass = (phi * weights) @ phi.T
    gradient = (slope * weights) @ slope.T
    transport = (phi * weights) @ slope.T
    bending = 13 * (curve * weights) @ curve.T
    tangent = ((slope * (weights*w*w)) @ slope.T
               + (slope * (weights*2*p*w)) @ curve.T
               + (curve * (weights*2*p*w)) @ slope.T
               + (curve * (weights*p*p)) @ curve.T)
    return mass, bending + tangent, transport, gradient, bending


def spectral_abscissa(mass, stiffness, transport, gradient, nu):
    n = len(mass)
    zero = np.zeros_like(mass)
    eye = np.eye(n)
    left = np.block([[zero, eye], [-stiffness-KAPPA*transport, -mass-nu*gradient]])
    right = np.block([[eye, zero], [zero, mass]])
    values = eigvals(left, right)
    if not np.all(np.isfinite(values)):
        raise ArithmeticError("Non-finite Galerkin eigenvalue")
    return float(np.max(values.real))


def windows(rate):
    """Find all sign changes observed on the prescribed finite viscosity grid."""
    samples = [(float(nu), rate(float(nu))) for nu in NU_GRID]
    transitions = []
    nonzero = [(nu, value) for nu, value in samples if value != 0]
    for (a, fa), (b, fb) in zip(nonzero, nonzero[1:]):
        if fa * fb < 0:
            root = brentq(rate, a, b, xtol=2e-7)
            transitions.append({"nu": float(root), "before": float(fa), "after": float(fb)})
    stable_at_zero = None if samples[0][1] == 0 else samples[0][1] < 0
    return {"stable_at_zero": stable_at_zero, "rate_at_zero": samples[0][1],
            "transitions": transitions, "scan_max": float(NU_GRID[-1]),
            "scan_step": float(NU_GRID[1])}


def nonlinear_force(q, x, weights, slope, curve):
    """Weak induration minus its fixed-background value."""
    p0 = 2*x*(1-x)*(1-2*x)
    w0 = 2*(1-6*x+6*x*x)
    p = p0 + q @ slope
    w = w0 + q @ curve
    return (slope @ (weights * (p*w*w - p0*w0*w0))
            + curve @ (weights * (p*p*w - p0*p0*w0)))


def nonlinear_jacobian(q, x, weights, slope, curve):
    p = 2*x*(1-x)*(1-2*x) + q @ slope
    w = 2*(1-6*x+6*x*x) + q @ curve
    return ((slope * (weights*w*w)) @ slope.T
            + (slope * (weights*2*p*w)) @ curve.T
            + (curve * (weights*2*p*w)) @ slope.T
            + (curve * (weights*p*p)) @ curve.T)


def peak_state_recurrence(times, states, probe, peaks, mass, bending):
    """Relative energy-norm mismatch between the last interpolated peaks."""
    peaks = peaks[(peaks > 0) & (peaks < len(times)-1)][-21:]
    if len(peaks) < 2:
        return None
    left, middle, right = probe[peaks-1], probe[peaks], probe[peaks+1]
    offset = 0.5*(left-right)/(left-2*middle+right)
    if np.any(np.abs(offset) > 0.5):
        raise ArithmeticError("Peak interpolation left its sample interval")
    before, center, after = states[:, peaks-1], states[:, peaks], states[:, peaks+1]
    interpolated = (center + 0.5*offset*(after-before)
                    + 0.5*offset**2*(after-2*center+before))
    n = len(mass)

    def energies(values):
        q, v = values[:n], values[n:]
        return np.sqrt(np.sum(q*(bending @ q), axis=0) + np.sum(v*(mass @ v), axis=0))

    magnitude = energies(interpolated)
    difference = energies(np.diff(interpolated, axis=1))
    denominators = np.maximum(magnitude[:-1], magnitude[1:])
    if np.any(denominators == 0):
        return None
    return float(np.max(difference/denominators))


def integrate_trajectory(data, nu, duration, initial_amplitude, rtol,
                         sample_step=0.001, initial_type="eigenmode"):
    """Integrate the forced-background Galerkin model on a uniform output grid."""
    if not all(np.isfinite(v) for v in (nu, duration, initial_amplitude, rtol, sample_step)):
        raise ValueError("Simulation parameters must be finite")
    if duration <= 0 or initial_amplitude <= 0 or rtol <= 0 or sample_step <= 0:
        raise ValueError("Duration, amplitude, rtol and sample step must be positive")
    x, weights, phi, slope, curve = data
    mass, stiffness, transport, gradient, bending = matrices(*data)
    n = len(mass)
    damping = mass + nu*gradient
    klinear = bending + KAPPA*transport
    gen = np.block([[np.zeros_like(mass), np.eye(n)],
                    [-solve(mass, stiffness+KAPPA*transport, assume_a="pos"),
                     -solve(mass, damping, assume_a="pos")]])
    values, vectors = eig(gen)
    idx = np.argmax(values.real)
    if initial_type == "eigenmode":
        q0 = vectors[:n, idx].real.copy()
    elif initial_type == "multimodal_shock":
        q0 = np.array([(-1)**k / (k + 1)**1.5 for k in range(n)])
    elif initial_type == "high_freq_packet":
        q0 = np.zeros(n)
        start, stop = 2, min(6, n)
        q0[start:stop] = [0.5, -1.0, 0.8, -0.4][:max(0, stop-start)]
    else:
        raise ValueError(f"Unknown initial condition: {initial_type}")
    scale = np.max(np.abs(q0 @ phi))
    if not np.isfinite(scale) or scale == 0:
        raise ValueError("Initial condition has zero or non-finite displacement")
    q0 *= initial_amplitude / scale
    y0 = np.r_[q0, np.zeros(n)]

    def rhs(_t, y):
        q, velocity = y[:n], y[n:]
        force = klinear @ q + damping @ velocity + nonlinear_force(q, x, weights, slope, curve)
        return np.r_[velocity, solve(mass, -force, assume_a="pos")]

    def jacobian(_t, y):
        tangent = klinear + nonlinear_jacobian(y[:n], x, weights, slope, curve)
        return np.block([[np.zeros_like(mass), np.eye(n)],
                         [-solve(mass, tangent, assume_a="pos"),
                          -solve(mass, damping, assume_a="pos")]])

    times = np.linspace(0, duration, max(2, int(np.ceil(duration / sample_step)) + 1))
    sol = solve_ivp(rhs, (0, duration), y0, method="Radau", jac=jacobian,
                    rtol=rtol, atol=rtol*0.001, t_eval=times)
    if not sol.success:
        raise RuntimeError(f"Nonlinear integration failed: {sol.message}")
    if not np.all(np.isfinite(sol.y)):
        raise ArithmeticError("Nonlinear integration produced non-finite states")
    return sol.t, sol.y, values, int(sol.nfev)


def simulate(data, nu, duration, initial_amplitude, rtol, probe_x=0.37):
    x, _, phi, _, _ = data
    mass, _, _, _, bending = matrices(*data)
    n = len(mass)
    times, states, values, steps = integrate_trajectory(
        data, nu, duration, initial_amplitude, rtol)
    idx = np.argmax(values.real)
    sample_idx = int(np.argmin(abs(x-probe_x)))
    probe = phi[:, sample_idx] @ states[:n]
    peaks, _ = find_peaks(probe)
    peaks = peaks[times[peaks] >= duration/2]
    recurrence = peak_state_recurrence(times, states, probe, peaks, mass, bending)
    periods = np.diff(times[peaks])
    tail = probe[times >= duration*0.75]
    previous = probe[(times >= duration*0.5) & (times < duration*0.75)]
    amplitude = (np.max(tail)-np.min(tail))/2
    prev_amplitude = (np.max(previous)-np.min(previous))/2
    result = {"nu": nu, "duration": duration, "initial_amplitude": initial_amplitude,
              "probe_x": float(x[sample_idx]),
              "linear_rightmost": [float(values[idx].real), float(abs(values[idx].imag))],
              "tail_amplitude": float(amplitude), "previous_amplitude": float(prev_amplitude),
              "tail_peak_count": int(len(peaks)), "peak_frequency": float(1/np.mean(periods))
              if len(periods) else None,
              "period_relative_std": float(np.std(periods)/np.mean(periods))
              if len(periods) else None, "steps": steps,
              "max_last_peak_state_recurrence": recurrence,
              "max_abs_probe": float(np.max(np.abs(probe))),
              "tail_relative_change": float(abs(amplitude-prev_amplitude)/max(amplitude, 1e-300))}
    return result


def run_windows(data):
    output = {"kappa": KAPPA, "modal": [], "hermite": []}
    for n in (2, 4, 6, 8, 12):
        x, weights, phi, slope, curve = data
        mat = matrices(x, weights, phi[:n], slope[:n], curve[:n])[:4]
        result = {"N": n, **windows(lambda nu: spectral_abscissa(*mat, nu))}
        output["modal"].append(result)
        print("modal", result, flush=True)
    for elements in (40, 80, 120):
        mat = hermite.assemble(elements)
        result = {"M": elements, **windows(lambda nu: hermite.full_spectrum_rate(mat, nu, KAPPA))}
        output["hermite"].append(result)
        print("hermite", result, flush=True)
    return output


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--windows", action="store_true")
    parser.add_argument("--time", action="store_true")
    parser.add_argument("--hermite-time", action="store_true")
    parser.add_argument("--ritz-residual", action="store_true")
    parser.add_argument("--tail-probe", action="store_true")
    parser.add_argument("--duration", type=float, default=160)
    parser.add_argument("--amplitude", type=float, default=0.005)
    parser.add_argument("--rtol", type=float, default=1e-6)
    parser.add_argument("--modes", type=int, nargs="+", default=[4, 8])
    parser.add_argument("--viscosities", type=float, nargs="+", default=[0.01, 0.2, 3.0])
    parser.add_argument("--hermite-elements", type=int, default=40)
    parser.add_argument("--hermite-viscosity", type=float, default=0.2)
    parser.add_argument("--quadrature-order", type=int, default=100)
    parser.add_argument("--precision", type=int, default=50)
    parser.add_argument("--probe-x", type=float, default=0.37)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--tail-order", type=int, default=200)
    parser.add_argument("--tail-precision", type=int, default=90)
    args = parser.parse_args()
    if not (args.windows or args.time or args.hermite_time or args.ritz_residual or args.tail_probe):
        parser.error("Specify --windows, --time, --hermite-time, --ritz-residual, or --tail-probe")
    if any(n <= 0 for n in args.modes):
        parser.error("Mode counts must be positive")
    if (args.windows or args.time) and max(args.modes) > 12:
        parser.error("Modal calculations support at most 12 modes")
    if args.hermite_elements < 2 or (args.hermite_time and
                                     max(args.modes) > 2 * (args.hermite_elements - 1)):
        parser.error("Hermite mode count exceeds the number of free degrees of freedom")
    if args.duration <= 0 or args.amplitude <= 0 or args.rtol <= 0:
        parser.error("Duration, initial amplitude and rtol must be positive")
    if args.quadrature_order <= 0 or args.precision < 15:
        parser.error("Quadrature order must be positive and precision at least 15 digits")
    if args.tail_probe and (args.tail_order < 150 or args.tail_precision < 80):
        parser.error("The high-mode tail probe requires order >= 150 and precision >= 80")
    if not 0 < args.probe_x < 1:
        parser.error("Probe position must lie inside the interval")
    data = modal_data(max(12 if args.windows else 0, *args.modes),
                      args.quadrature_order, args.precision) \
        if args.windows or args.time else None
    output = {}
    selections = sum((args.windows, args.time, args.hermite_time, args.ritz_residual,
                      args.tail_probe))
    suffix = ("combined" if selections > 1 else
              "windows" if args.windows else "time" if args.time else
              "hermite_time" if args.hermite_time else
              "ritz_residual" if args.ritz_residual else "tail_probe")
    if args.hermite_time and args.hermite_elements != 40:
        suffix += f"_M{args.hermite_elements}"
    path = args.output or Path(__file__).with_name(f"edp079_reentrant_{suffix}_results.json")

    def save():
        path.write_text(json.dumps(output, indent=2, allow_nan=False) + "\n", encoding="utf-8")

    if args.ritz_residual:
        output["ritz_residual"] = polynomial_ritz_residual(args.precision)
        save()
        print("ritz_residual", output["ritz_residual"], flush=True)
    if args.tail_probe:
        output["tail_probe"] = high_mode_tail_probe(order=args.tail_order, dps=args.tail_precision)
        save()
        print("tail_probe", output["tail_probe"], flush=True)
    if args.windows:
        output["windows"] = run_windows(data)
        save()
    if args.time:
        output["time"] = []
        x, weights, phi, slope, curve = data
        for n in args.modes:
            for nu in args.viscosities:
                result = {"N": n, **simulate((x, weights, phi[:n], slope[:n], curve[:n]),
                                              nu, args.duration, args.amplitude, args.rtol,
                                              args.probe_x)}
                output["time"].append(result)
                save()
                print("time", result, flush=True)
    if args.hermite_time:
        output["hermite_time"] = []
        for n in args.modes:
            result = {"M": args.hermite_elements, "N": n,
                      **simulate(hermite_reduced_data(args.hermite_elements, n),
                                 args.hermite_viscosity, args.duration, args.amplitude,
                                 args.rtol, args.probe_x)}
            output["hermite_time"].append(result)
            save()
            print("hermite_time", result, flush=True)


if __name__ == "__main__":
    main()

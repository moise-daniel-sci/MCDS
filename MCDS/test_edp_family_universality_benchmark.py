import json
import subprocess
import sys
from pathlib import Path

import numpy as np
import pytest

import edp079_reentrant_limit_cycle as reference
import edp_family_universality_benchmark as benchmark


@pytest.fixture(scope="module")
def model():
    return benchmark.Comparison(reference.modal_data(4, order=50, dps=35))


def test_reference_tangent_and_equilibrium(model):
    matrices = reference.matrices(model.x, model.weights, model.phi, model.slope, model.curve)
    np.testing.assert_allclose(model.bending + model.tangent("A", np.zeros(4)),
                               matrices[1], rtol=1e-12, atol=1e-9)
    for family in ("A", "B", "C"):
        np.testing.assert_allclose(model.force(family, np.zeros(4)), 0, atol=1e-14)
    assert np.linalg.norm(model.transport + model.transport.T, ord=np.inf) < 1e-10


@pytest.mark.parametrize("family", ["A", "B", "C"])
def test_analytic_tangent_and_generator(model, family):
    q = np.array([0.001, -0.0007, 0.0002, -0.0001])
    n = len(q)
    h = 1e-7
    numeric = np.column_stack([(model.force(family, q + h*np.eye(n)[i])
                                - model.force(family, q - h*np.eye(n)[i])) / (2*h)
                               for i in range(n)])
    np.testing.assert_allclose(model.tangent(family, q), numeric, rtol=2e-6, atol=1e-8)
    state = q if family == "C" else np.r_[q, np.zeros(n)]
    numeric_rhs = np.column_stack([(model.rhs(family, 0.2, state + h*np.eye(len(state))[i])
                                    - model.rhs(family, 0.2, state - h*np.eye(len(state))[i]))
                                   / (2*h) for i in range(len(state))])
    np.testing.assert_allclose(model.jacobian(family, 0.2, state), numeric_rhs,
                               rtol=2e-6, atol=1e-5)
    zero = np.zeros_like(state)
    np.testing.assert_allclose(model.jacobian(family, 0.2, zero),
                               model.generator(family, 0.2), atol=1e-9)


@pytest.mark.parametrize("family", ["A", "B", "C"])
def test_force_is_difference_of_declared_potential_gradients(model, family):
    q = np.array([0.001, -0.0007, 0.0002, -0.0001])
    direction = np.array([0.2, -0.3, 0.1, 0.4])

    def potential(z):
        if family == "A":
            p, w = model.p0 + z @ model.slope, model.w0 + z @ model.curve
            return 0.5 * model.c * np.dot(model.weights, p**2 * w**2)
        if family == "B":
            p = model.p0 + z @ model.slope
            return 0.25 * model.c * np.dot(model.weights, p**2)**2
        u = model.u0 + z @ model.phi
        return 0.25 * model.c * np.dot(model.weights, u**4)

    h = 1e-6
    derivative = lambda z: (potential(z + h * direction) - potential(z - h * direction)) / (2*h)
    assert model.force(family, q) @ direction == pytest.approx(
        derivative(q) - derivative(np.zeros(4)), rel=2e-6, abs=1e-9)


def test_window_finds_both_crossings_and_rejects_bad_grid():
    class Fake:
        def abscissa(self, _, nu):
            return (nu - 1) * (2 - nu)

    result = benchmark.spectral_window(Fake(), "A", [0, 0.5, 1, 1.5, 2, 2.5])
    assert result["reentrant_detected"]
    np.testing.assert_allclose([x["nu"] for x in result["transitions"]], [1, 2])
    assert result["unresolved_samples"] == 2
    with pytest.raises(ValueError, match="strictly increasing"):
        benchmark.spectral_window(Fake(), "A", [0, 1, 1])


def test_spectral_parabolic_dissipation_and_reference(model):
    for nu in (0, 0.2, 5):
        assert model.abscissa("C", nu) < 0
        ref = reference.spectral_abscissa(
            model.mass, model.bending + model.tangent("A", np.zeros(4)),
            model.transport, model.gradient, nu)
        assert model.abscissa("A", nu) == pytest.approx(ref, abs=1e-8)


@pytest.mark.parametrize("family", ["A", "B", "C"])
def test_trajectory_diagnostics_and_power_balance(model, family):
    result = benchmark.trajectory(model, family, 0.2, 0.01, 0.001, 0.0001, 1e-6)
    assert result["effective_dimension"][0] == pytest.approx(1)
    assert result["entropy"][0] == pytest.approx(0)
    assert len(result["times"]) == len(result["entropy"]) == len(result["bending_energy"])
    assert result["max_relative_power_balance_residual"] < 1e-10
    assert result["integrated_balance_relative_residual"] < 0.01
    np.testing.assert_allclose(np.sum(result["integrated_modal_powers"], axis=1),
                               result["integrated_powers"], rtol=1e-11, atol=1e-12)
    assert np.isfinite(result["spectral_abscissa"])
    if family in ("A", "B"):
        assert 1 <= result["tail_mean_total_energy_dimension"] <= len(model.mass)
        assert result["tail_mean_total_energy_entropy"] >= 0


@pytest.mark.parametrize("family", ["A", "B"])
def test_harmonic_branch_uses_family_force(model, family):
    window = benchmark.spectral_window(model, family, [0, 0.1, 0.3, 3, 5])
    lower = window["transitions"][0]["nu"]
    branch = benchmark.harmonic_branch(model, family, lower, [0.02, 0.04], harmonics=2)
    assert 0.45 < branch["loglog_exponent"] < 0.55
    assert all(row["scaled_retained_residual"] < 1e-9 for row in branch["samples"])
    assert all(row["scaled_omitted_rms_relative_to_amplitude"] < 1e-2
               for row in branch["samples"])


def test_harmonic_branch_rejects_bad_amplitudes(model):
    with pytest.raises(ValueError, match="distinct positive amplitudes"):
        benchmark.harmonic_branch(model, "A", 0.2, [0.1, 0.1])


def test_strong_comparison_samples_each_family_window(monkeypatch, model):
    transitions = [{"nu": 1.0, "from": -1, "to": 1},
                   {"nu": 3.0, "from": 1, "to": -1}]
    monkeypatch.setattr(benchmark, "spectral_window",
                        lambda model, family, grid: {"transitions": transitions})
    monkeypatch.setattr(benchmark, "trajectory",
                        lambda model, family, nu, *args: {"family": family, "nu": nu})
    monkeypatch.setattr(benchmark, "harmonic_branch",
                        lambda model, family, threshold, amplitudes:
                        {"family": family, "threshold": threshold})
    result = benchmark.strong_comparison(model, [0, 5], 1, 0.005, 0.001, 1e-7)
    for family, case in result.items():
        np.testing.assert_allclose([t["nu"] for t in case["trajectories"]],
                                   [1.04, 1.5, 2, 2.5, 2.96])
        assert case["branches"]["lower"] == {"family": family, "threshold": 1}
        assert case["branches"]["upper"] == {"family": family, "threshold": 3}


def test_upper_window_convergence_records_duration_and_resolution(monkeypatch, model):
    data = (model.x, model.weights, model.phi, model.slope, model.curve)
    monkeypatch.setattr(benchmark.reference, "modal_data", lambda *args, **kwargs: data)
    monkeypatch.setattr(benchmark, "spectral_window", lambda model, family, grid: {
        "transitions": [{"nu": 1.0, "from": -1, "to": 1},
                        {"nu": 3.0, "from": 1, "to": -1}]})

    def fake_trajectory(model, family, nu, duration, amplitude, sample_step, rtol):
        return {
            "tail_mean_total_energy_dimension":
                2 + duration / 100 + sample_step + len(model.mass) / 1000,
            "tail_mean_total_energy_entropy": 0.8 + duration / 1000 + sample_step,
            "tail_mean_effective_dimension": 1.9,
            "tail_mean_entropy": 0.7,
            "tail_valid_fraction": 1.0,
            "final_bending_energy": 2.0,
            "initial_bending_energy": 1.0,
            "integrated_balance_relative_residual": 1e-8,
            "nfev": 20,
        }

    monkeypatch.setattr(benchmark, "trajectory", fake_trajectory)
    result = benchmark.upper_window_convergence(
        mode_counts=(4,), fractions=(0.75,), durations=(1, 2),
        sample_steps=(0.001, 0.0005), quadrature=50, precision=30)
    assert set(result["results"]) == {"A_N4_f0.75", "B_N4_f0.75"}
    case = result["results"]["A_N4_f0.75"]
    assert case["nu"] == pytest.approx(2.5)
    assert len(case["runs"]) == 4
    sensitivity = result["sensitivity"]["A_N4_f0.75"]
    assert sensitivity["absolute_resolution_delta_D_eff"] == pytest.approx(0.0005)
    assert sensitivity["absolute_duration_delta_D_eff"] == pytest.approx(0.01)


def test_upper_window_convergence_requires_multiple_durations_and_steps():
    with pytest.raises(ValueError, match="Durations must be distinct"):
        benchmark.upper_window_convergence(durations=(1,), sample_steps=(0.1, 0.05))
    with pytest.raises(ValueError, match="Sample steps must be distinct"):
        benchmark.upper_window_convergence(durations=(1, 2), sample_steps=(0.1,))


def test_bifurcation_edge_stationarity_checks_two_duration_shifts(monkeypatch, model):
    data = (model.x, model.weights, model.phi, model.slope, model.curve)
    monkeypatch.setattr(benchmark.reference, "modal_data", lambda *args, **kwargs: data)
    monkeypatch.setattr(benchmark, "spectral_window", lambda model, family, grid: {
        "transitions": [{"nu": 1.0, "from": -1, "to": 1},
                        {"nu": 3.0, "from": 1, "to": -1}]})

    def fake_trajectory(model, family, nu, duration, amplitude, sample_step, rtol):
        return {
            "tail_mean_total_energy_dimension": 2 + 0.001 / duration,
            "tail_mean_total_energy_entropy": 0.8 + 0.001 / duration,
            "tail_valid_fraction": 1.0,
            "final_bending_energy": 1.0,
            "initial_bending_energy": 2.0,
            "integrated_balance_relative_residual": 1e-8,
            "nfev": 20,
        }

    monkeypatch.setattr(benchmark, "trajectory", fake_trajectory)
    result = benchmark.bifurcation_edge_stationarity(
        mode_counts=(4,), fractions=(0.5, 0.99), durations=(1, 2, 4),
        sample_step=0.001, stationarity_tolerance=0.01)
    case = result["cases"]["A_N4_f0.99"]
    assert case["stationarity_validated"]
    assert case["validated_D_eff"] == pytest.approx(2.00025)
    assert case["validated_delta_two"] == pytest.approx(0.00025)
    assert case["runs"][-1]["tail_delta_two"] == pytest.approx(0.00025)
    assert len(case["successive_duration_deltas"]) == 2
    assert result["validated_delta_two_linear_fits"]["A_N4"]["slope"] is None
    assert result["paired_family_gaps"]["N4_f0.5"]["absolute_D_eff_gap_at_max_duration"] == 0


def test_delta_two_fit_uses_only_stationarity_validated_points(monkeypatch, model):
    data = (model.x, model.weights, model.phi, model.slope, model.curve)
    monkeypatch.setattr(benchmark.reference, "modal_data", lambda *args, **kwargs: data)
    monkeypatch.setattr(benchmark, "spectral_window", lambda model, family, grid: {
        "transitions": [{"nu": 1.0, "from": -1, "to": 1},
                        {"nu": 3.0, "from": 1, "to": -1}]})

    def fake_trajectory(model, family, nu, duration, amplitude, sample_step, rtol):
        return {
            "tail_mean_total_energy_dimension": 2 + 0.5 * (3 - nu),
            "tail_mean_total_energy_entropy": 0.8,
            "tail_valid_fraction": 1.0,
            "final_bending_energy": 1.0,
            "initial_bending_energy": 1.0,
            "integrated_balance_relative_residual": 0.0,
            "nfev": 20,
        }

    monkeypatch.setattr(benchmark, "trajectory", fake_trajectory)
    result = benchmark.bifurcation_edge_stationarity(
        mode_counts=(4,), fractions=(0.95, 0.98, 0.99, 0.995),
        durations=(1, 2, 3), sample_step=0.001)
    for family in ("A", "B"):
        fit = result["validated_delta_two_linear_fits"][f"{family}_N4"]
        assert fit["validated_point_count"] == 4
        assert fit["linear_fit_available"]
        assert fit["slope"] == pytest.approx(0.5)
        assert fit["r_squared"] == pytest.approx(1.0)
        assert fit["fractions"] == [0.95, 0.98, 0.99, 0.995]
        assert fit["fitted_delta_two"] == pytest.approx(fit["validated_delta_two"])
        assert fit["residuals"] == pytest.approx([0.0] * 4, abs=1e-12)


def test_bifurcation_edge_stationarity_requires_three_increasing_durations():
    with pytest.raises(ValueError, match="three strictly increasing"):
        benchmark.bifurcation_edge_stationarity(durations=(4, 8))
    with pytest.raises(ValueError, match="three strictly increasing"):
        benchmark.bifurcation_edge_stationarity(durations=(4, 8, 8))


def test_undefined_late_diagnostics_are_not_reported_as_condensation(model):
    result = benchmark.trajectory(model, "C", 0.2, 0.1, 0.001, 0.001, 1e-6)
    assert result["tail_valid_fraction"] < 1
    assert result["tail_mean_effective_dimension"] is None
    assert result["effective_dimension"][-1] is None


def test_reject_invalid_physical_and_solver_inputs(model):
    with pytest.raises(ValueError, match="nu"):
        model.generator("A", -1)
    with pytest.raises(ValueError, match="Unknown family"):
        model.force("bad", np.zeros(4))
    with pytest.raises(ValueError, match="positive"):
        benchmark.trajectory(model, "A", 0.2, 0, 0.001, 0.001, 1e-6)


def test_cli_writes_reproducible_json(tmp_path):
    output = tmp_path / "result.json"
    script = Path(benchmark.__file__)
    subprocess.run([sys.executable, str(script), "--modes", "2", "--quadrature", "30",
                    "--precision", "30", "--nu-points", "3", "--duration", "0.002",
                    "--sample-step", "0.00005", "--output", str(output)],
                   check=True, capture_output=True, text=True)
    result = json.loads(output.read_text(encoding="utf-8"))
    assert set(result["families"]) == {"A", "B", "C"}
    assert result["parameters"]["modes"] == 2
    assert result["status"].startswith("exploratory")

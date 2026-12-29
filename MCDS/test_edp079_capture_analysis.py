import argparse
import json

import numpy as np
import pytest

import edp079_capture_analysis as analysis
import edp079_reentrant_limit_cycle as model


@pytest.fixture(scope="module")
def data():
    return model.modal_data(4, order=50, dps=35)


def test_diagnostics_and_undefined_energy():
    state = np.array([[1.0], [1.0], [0.0], [0.0]])
    dimension, entropy, ratio = analysis.modal_diagnostics(
        state, np.eye(2), np.eye(2), np.eye(2))
    np.testing.assert_allclose(dimension, [2])
    np.testing.assert_allclose(entropy, [np.log(2)])
    np.testing.assert_allclose(ratio, [0])
    with pytest.raises(ValueError, match="undefined"):
        analysis.modal_diagnostics(np.zeros((4, 1)), np.eye(2), np.eye(2), np.eye(2))


def test_integration_failures_and_initial_conditions(data, monkeypatch):
    with pytest.raises(ValueError, match="Unknown initial"):
        model.integrate_trajectory(data, 0.2, 0.01, 0.005, 1e-5, initial_type="unknown")
    for kind in ("eigenmode", "multimodal_shock", "high_freq_packet"):
        times, states, _, _ = model.integrate_trajectory(
            data, 0.2, 0.01, 0.005, 1e-5, 0.0001, kind)
        assert times[-1] == 0.01
        assert np.isclose(np.max(np.abs(states[:4, 0] @ data[2])), 0.005)
    class Failed:
        success = False
        message = "test failure"
    monkeypatch.setattr(model, "solve_ivp", lambda *args, **kwargs: Failed())
    with pytest.raises(RuntimeError, match="test failure"):
        model.integrate_trajectory(data, 0.2, 0.01, 0.005, 1e-5)


def test_sampling_guard_and_tail_refinement(data):
    with pytest.raises(ValueError, match="Nyquist"):
        analysis.run_trajectory(data, 0.2, 0.1, 0.005, 1e-5, 0.05, "eigenmode")
    t, state, _, _, _, _ = analysis.run_trajectory(
        data, 0.2, 0.03, 0.005, 1e-6, 0.0001, "eigenmode")
    mass, _, _, gradient, bending = model.matrices(*data)
    series = analysis.modal_diagnostics(state, mass, bending, mass + 0.2 * gradient)
    fine = analysis.tail_means(t, series, 0.5)
    coarse = analysis.tail_means(t[::2], [s[::2] for s in series], 0.5)
    np.testing.assert_allclose(fine, coarse, rtol=0.01, atol=1e-4)


@pytest.mark.parametrize("experiment", ["window", "trajectories", "diagnostics"])
def test_experiment_outputs(experiment, tmp_path):
    output = tmp_path / "figure.png"
    summary = tmp_path / "summary.json"
    args = argparse.Namespace(experiment=experiment, output=output, summary=summary,
                              modes=4, quadrature=50, duration=0.02, sample_step=0.0001,
                              amplitude=0.005, rtol=1e-5, probe_x=0.37,
                              tail_fraction=0.5, viscosity_points=2, diagnostic_nu=0.2,
                              workers=1)
    result = analysis.run_experiment(args)
    assert output.stat().st_size > 0
    assert json.loads(summary.read_text(encoding="utf-8")) == result
    assert len(result["runs"]) == (2 if experiment == "window" else 3)
    if experiment == "diagnostics":
        assert all(run["nu"] == 0.2 for run in result["runs"])
    if experiment == "window":
        mass, stiffness, transport, gradient, _ = model.matrices(
            *model.modal_data(4, order=50, dps=35))
        for transition in result["transitions"]:
            assert abs(model.spectral_abscissa(mass, stiffness, transport, gradient,
                                               transition["nu"])) < 1e-7


def test_parallel_window_matches_serial(tmp_path):
    args = argparse.Namespace(experiment="window", output=tmp_path / "figure.png", summary=None,
                              modes=4, quadrature=50, duration=0.02, sample_step=0.0001,
                              amplitude=0.005, rtol=1e-5, probe_x=0.37,
                              tail_fraction=0.5, viscosity_points=3, diagnostic_nu=0.2,
                              workers=1)
    serial = analysis.run_experiment(args)
    args.workers = 2
    parallel = analysis.run_experiment(args)
    assert serial == parallel

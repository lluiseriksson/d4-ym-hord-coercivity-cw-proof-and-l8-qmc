"""Cycle #11 (ARR-2026-1K4F6BC1KC9D5SS3) comprehensive regression & verification test suite."""
import json
from fractions import Fraction
from pathlib import Path
import sys

import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))
import verify_zero_float as vzf


@pytest.fixture(scope="module")
def ctx():
    return vzf.build_complex_and_signed_wf4()


def test_01_signed_wf4_commutant_and_o4_classifier(ctx):
    res = vzf.cert_01(ctx)
    assert res.startswith("PASS:")


def test_02_upp24_gram_and_x_orbit_uniqueness(ctx):
    res = vzf.cert_02(ctx)
    assert res.startswith("PASS:")


def test_03_coercivity_laurent_gram_identity(ctx):
    res = vzf.cert_03(ctx)
    assert res.startswith("PASS:")


def test_04_twelve_signed_central_idempotents(ctx):
    res = vzf.cert_04(ctx)
    assert res.startswith("PASS:")


def test_05_all_24_isotypic_psd_blocks(ctx):
    res = vzf.cert_05(ctx)
    assert res.startswith("PASS:")


def test_06_d4_4design_and_24cell_bound(ctx):
    res = vzf.cert_06(ctx)
    assert res.startswith("PASS:")


def test_07_exact_bz_moments_k1_to_k6(ctx):
    res = vzf.cert_07(ctx)
    assert res.startswith("PASS:")


def test_08_zero_quadrature_cw_antiparadox_proof(ctx):
    res = vzf.cert_08(ctx)
    assert res.startswith("PASS:")


def test_09_l8_wrap_free_geometry(ctx):
    res = vzf.cert_09(ctx)
    assert res.startswith("PASS:")


def test_10_ast_zero_float_self_audit(ctx):
    res = vzf.cert_10(ctx)
    assert res.startswith("PASS:")


def test_11_exact_tables_json_consistency():
    tbl = json.loads((ROOT / "artifacts" / "cycle11_exact_tables.json").read_text(encoding="utf-8"))
    assert tbl["record_id"] == "ARR-2026-1K4F6BC1KC9D5SS3"
    assert tbl["signed_commutant_dim"] == 25
    assert tbl["vanishing_pairs"] == 1152
    assert tbl["glcm"] == 576
    assert sum(row["dim"] for row in tbl["E_idempotents"]) == 120
    assert tbl["upp24_ints"] == vzf.UPP24_INTS
    assert tbl["coerc_ints"] == vzf.COERC_INTS
    assert tbl["m_alt_k0_to_6"] == [11, 288, 9216, 342144, 14189760, 641772288, 31121411328]
    assert tbl["m_ord_k0_to_6"] == [11, 288, 8640, 279936, 9533376, 336763008, 12250559232]


def test_12_l8_tree_propagator_wrap_free():
    d = json.loads((ROOT / "artifacts" / "l8_tree_propagator.json").read_text(encoding="utf-8"))
    assert d["L"] == 8 and d["n_sites"] == 2048 and d["n_nonzero_momenta"] == 2047
    assert d["max_gauge_inv_err"] < 1e-13
    assert abs(d["R_tree_2x2"] - 1.258659) < 1e-4
    assert d["orth_90"]["avg_chi_3x3"] > 0.0045
    assert d["orth_90"]["disjoint_chi_3x3"] > 0.0055
    assert d["orth_90"]["coord_plane_chi_3x3"] > 0.0025
    assert abs(d["R_tree_3x3"] - 1.441583) < 1e-4


def test_13_numerical_spectrum_cross_check_hord_coercivity(ctx):
    """Verify 1/3 <= lambda_2(H_ord(p))/Delta_{D_4}(p) and lambda_12(H_ord(p)) <= 48 at 200 random momenta + X-orbit."""
    import numpy as np

    H_ord = ctx["H_ord"]
    rng = np.random.default_rng(202611)
    ps = list(rng.uniform(-np.pi, np.pi, size=(200, 4)))
    # Add exact 3-point X-orbit and near-Gamma acoustic probes
    ps.extend([
        np.array([np.pi, np.pi, 0.0, 0.0]),
        np.array([np.pi, 0.0, np.pi, 0.0]),
        np.array([np.pi, 0.0, 0.0, np.pi]),
        np.array([1e-3, 0.0, 0.0, 0.0]),
        np.array([1e-3, 1e-3, 1e-3, 1e-3]),
    ])
    min_ratio = 1e9
    max_eig = 0.0
    for p in ps:
        M = np.zeros((12, 12), dtype=complex)
        for i in range(12):
            for j in range(12):
                s = 0j
                for sh, v in H_ord[i][j].items():
                    s += v * np.exp(1j * (p[0] * sh[0] + p[1] * sh[1] + p[2] * sh[2] + p[3] * sh[3]))
                M[i, j] = s
        evs = np.linalg.eigvalsh(M)
        delta = 2.0 * sum(1.0 - np.cos(float(np.dot(p, e))) for e in vzf.POS_ROOTS)
        assert abs(evs[0]) < 1e-11
        max_eig = max(max_eig, float(evs[-1]))
        if delta > 1e-12:
            min_ratio = min(min_ratio, float(evs[1]) / delta)
    assert min_ratio >= 1.0 / 3.0 - 1e-10
    assert max_eig <= 48.0 + 1e-11
    assert abs(max_eig - 48.0) < 1e-11


def test_14_p_ker_in24_exact_properties(ctx):
    """Verify exact rank-2 B_24 nullspace projector properties."""
    vis = ctx["visited"]
    P = [Fraction(x, 24) for x in [2, -2, 0, 2, -1, 1] + [0] * 19]
    G = [Fraction(x) for x in vzf.UPP24_INTS]
    assert all(x == 0 for x in vzf.mul_25(G, P, ctx))
    assert vzf.mul_25(P, P, ctx) == P
    assert int(24 * P[0] + 96 * P[10]) == 2
    inner = [10 * i + s for i in range(12) for s in (0, 1)]
    for i in range(12):
        for c in inner:
            v0 = vis[(10 * i, c)][1] * P[vis[(10 * i, c)][0]] if vis[(10 * i, c)][0] >= 0 else 0
            v1 = vis[(10 * i + 1, c)][1] * P[vis[(10 * i + 1, c)][0]] if vis[(10 * i + 1, c)][0] >= 0 else 0
            assert v0 + v1 == 0


def test_15_lean_proof_clean_no_forbidden_tokens():
    import re
    lean_path = ROOT / "lean" / "D4HordCoercivityAndZeroQuadCW.lean"
    assert lean_path.exists()
    raw = lean_path.read_text(encoding="utf-8")
    code = re.sub(r"/-.*?-/", "", raw, flags=re.S)
    code = re.sub(r"--[^\n]*", "", code)
    for tok in ("import ", "sorry", "admit", "native_decide", "axiom "):
        assert tok not in code, f"Forbidden Lean token found: {tok!r}"
    for k in range(1, 12):
        assert f"thm{k:02d}_" in code


def test_16_qmc_campaign_artifact_present_and_equilibrated():
    qmc_path = ROOT / "artifacts" / "cycle11_qmc_results.json"
    assert qmc_path.exists()
    d = json.loads(qmc_path.read_text(encoding="utf-8"))
    assert d["record_id"] == "ARR-2026-1K4F6BC1KC9D5SS3"
    assert len(d["chains"]) == 21
    assert d["max_unitarity_err"] < 1e-13
    assert d["max_det_err"] < 1e-13
    for ch in d["chains"]:
        assert ch["stationarity_drift_sigma"] <= 3.0
    # Verify all 9 L=8 chains have strictly positive wrap-free chi_orth_33 > 0 (> 5 sigma!)
    l8 = [c for c in d["chains"] if c["L"] == 8]
    assert len(l8) == 9
    for ch in l8:
        val, err = ch["chi_orth_33"]
        assert val > 0.0 and val / err > 5.0
    # Verify monotonic equilibrium L=8 cold-start magic chi_orth_33
    mc = sorted([c for c in l8 if abs(c["w_k3"] - 2.0 / 3.0) < 1e-6 and c["start"] == "cold"], key=lambda x: x["beta"])
    assert len(mc) == 3
    assert mc[0]["chi_orth_33"][0] > mc[1]["chi_orth_33"][0] > mc[2]["chi_orth_33"][0] > 0.0

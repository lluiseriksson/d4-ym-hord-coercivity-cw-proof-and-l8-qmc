#!/usr/bin/env python3
"""
Exact finite-volume L=8 4D D_4 1-gluon tree-level propagator and Wilson-loop
Creutz-ratio benchmark (2,048 sites, 2,047 nonzero dual momenta; ZERO 3x3 diagonal wrap!).
"""
import json
import math
import os
import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
POS_ROOTS = [
    (1, 1, 0, 0), (1, -1, 0, 0), (0, 0, 1, 1), (0, 0, 1, -1),
    (1, 0, 1, 0), (1, 0, -1, 0), (0, 1, 0, 1), (0, 1, 0, -1),
    (1, 0, 0, 1), (1, 0, 0, -1), (0, 1, 1, 0), (0, 1, -1, 0),
]
ALL_ROOTS = POS_ROOTS + [tuple(-x for x in r) for r in POS_ROOTS]
ROOT_MAP = {r: (i, 1) for i, r in enumerate(POS_ROOTS)}
for i, r in enumerate(POS_ROOTS):
    ROOT_MAP[tuple(-x for x in r)] = (i, -1)


def build_k3_triangles():
    rset = set(ALL_ROOTS)
    tris = set()
    for u in ALL_ROOTS:
        for v in ALL_ROOTS:
            if tuple(v[m] - u[m] for m in range(4)) in rset:
                verts = [(0, 0, 0, 0), u, v]
                mn = min(verts)
                tri = tuple(sorted(tuple(x[m] - mn[m] for m in range(4)) for x in verts))
                tris.add(tri)
    assert len(tris) == 32
    return sorted(tris)


def edge_info(u, v):
    d = tuple(v[m] - u[m] for m in range(4))
    idx, sgn = ROOT_MAP[d]
    base = u if sgn == 1 else v
    return idx, base, sgn


def build_H_K3_terms():
    tris = build_k3_triangles()
    return [[edge_info(v0, v1), edge_info(v1, v2), edge_info(v2, v0)] for (v0, v1, v2) in tris]


def eval_H_K3(p, tri_edges):
    H = np.zeros((12, 12), dtype=np.complex128)
    for es in tri_edges:
        w = np.zeros(12, dtype=np.complex128)
        for idx, base, sgn in es:
            w[idx] += sgn * np.exp(-1j * sum(p[m] * base[m] for m in range(4)))
        H += np.outer(w, w.conj())
    return H


def loop_current(p, i, j, R, T):
    ei, ej = POS_ROOTS[i], POS_ROOTS[j]
    J = np.zeros(12, dtype=np.complex128)
    for a in range(R):
        J[i] += np.exp(-1j * sum(p[m] * (a * ei[m]) for m in range(4)))
    for b in range(T):
        J[j] += np.exp(-1j * sum(p[m] * (R * ei[m] + b * ej[m]) for m in range(4)))
    for a in range(R):
        J[i] -= np.exp(-1j * sum(p[m] * (a * ei[m] + T * ej[m]) for m in range(4)))
    for b in range(T):
        J[j] -= np.exp(-1j * sum(p[m] * (b * ej[m]) for m in range(4)))
    return J


def dual_momenta(L):
    moms = []
    half = L // 2
    for n0 in range(half):
        for n1 in range(L):
            for n2 in range(L):
                for n3 in range(L):
                    moms.append(tuple(2.0 * math.pi * n / L for n in (n0, n1, n2, n3)))
    assert len(moms) == (L ** 4) // 2
    return moms


def compute_tree_benchmark(L=8):
    tri_edges = build_H_K3_terms()
    moms = dual_momenta(L)
    V = len(moms)
    Gs, v0s = [], []
    max_H_v0_err = 0.0
    for p in moms:
        if all(abs(x) < 1e-14 for x in p):
            continue
        H = 3.0 * eval_H_K3(p, tri_edges)
        v0 = np.array([np.exp(1j * sum(p[m] * e[m] for m in range(4))) - 1.0 for e in POS_ROOTS])
        max_H_v0_err = max(max_H_v0_err, float(np.linalg.norm(H @ v0) / (np.linalg.norm(v0) + 1e-15)))
        evals, evecs = np.linalg.eigh(H)
        assert evals[0] < 1e-10 and evals[1] > 1e-6
        safe_evals = np.where(evals > 1e-10, evals, 1.0)
        inv_evals = np.where(evals > 1e-10, 1.0 / safe_evals, 0.0)
        G = (evecs * inv_evals) @ evecs.conj().T
        Gs.append((p, G))
        v0s.append(v0 / np.linalg.norm(v0))

    assert len(Gs) == V - 1
    assert max_H_v0_err < 1e-12

    orth_pairs, acute_pairs = [], []
    for i in range(12):
        for j in range(i + 1, 12):
            d = sum(POS_ROOTS[i][m] * POS_ROOTS[j][m] for m in range(4))
            if d == 0: orth_pairs.append((i, j))
            elif abs(d) == 1: acute_pairs.append((i, j))
    assert len(orth_pairs) == 18 and len(acute_pairs) == 48

    # Classify disjoint vs coord-plane orthogonal pairs
    disjoint_pairs, coord_plane_pairs = [], []
    for (i, j) in orth_pairs:
        s = tuple(POS_ROOTS[i][m] + POS_ROOTS[j][m] for m in range(4))
        if any(abs(x) == 2 for x in s):
            coord_plane_pairs.append((i, j))
        else:
            disjoint_pairs.append((i, j))
    assert len(disjoint_pairs) == 12 and len(coord_plane_pairs) == 6

    shapes = [(1, 1), (1, 2), (2, 1), (2, 2), (2, 3), (3, 2), (3, 3)]
    max_gauge_inv_err = 0.0

    # Vectorize across all 2,047 momenta for speed!
    p_arr = np.array([p for (p, _) in Gs])          # (M, 4)
    G_arr = np.array([G for (_, G) in Gs])          # (M, 12, 12)
    v0_arr = np.array(v0s)                          # (M, 12)
    roots_arr = np.array(POS_ROOTS, dtype=float)    # (12, 4)
    pe = p_arr @ roots_arr.T                        # (M, 12)

    def phi_pair(i, j, R, T):
        nonlocal max_gauge_inv_err
        pei = pe[:, i]
        pej = pe[:, j]
        # Geometric sums: sum_{a=0}^{R-1} exp(-i a pei)
        si = np.sum(np.exp(-1j * np.outer(pei, np.arange(R))), axis=1)
        sj = np.sum(np.exp(-1j * np.outer(pej, np.arange(T))), axis=1)
        J = np.zeros((len(Gs), 12), dtype=np.complex128)
        J[:, i] = si * (1.0 - np.exp(-1j * T * pej))
        J[:, j] = sj * (np.exp(-1j * R * pei) - 1.0)
        jnorm = np.linalg.norm(J, axis=1)
        vdot_v0 = np.abs(np.sum(v0_arr.conj() * J, axis=1))
        errs = np.where(jnorm > 1e-12, vdot_v0 / np.where(jnorm > 1e-12, jnorm, 1.0), vdot_v0)
        max_gauge_inv_err = max(max_gauge_inv_err, float(np.max(errs)))
        GJ = np.einsum("mij,mj->mi", G_arr, J)
        val = float(np.real(np.sum(J.conj() * GJ))) / V
        return val

    orth_data = {}
    for pair in orth_pairs:
        vals = {sh: phi_pair(pair[0], pair[1], sh[0], sh[1]) for sh in shapes}
        chi22 = vals[(2, 2)] + vals[(1, 1)] - vals[(1, 2)] - vals[(2, 1)]
        chi33 = vals[(3, 3)] + vals[(2, 2)] - vals[(2, 3)] - vals[(3, 2)]
        orth_data[pair] = {"phi": vals, "chi22": chi22, "chi33": chi33}

    acute_data = {}
    for pair in acute_pairs:
        vals = {sh: phi_pair(pair[0], pair[1], sh[0], sh[1]) for sh in shapes}
        chi22 = vals[(2, 2)] + vals[(1, 1)] - vals[(1, 2)] - vals[(2, 1)]
        chi33 = vals[(3, 3)] + vals[(2, 2)] - vals[(2, 3)] - vals[(3, 2)]
        acute_data[pair] = {"phi": vals, "chi22": chi22, "chi33": chi33}

    assert max_gauge_inv_err < 1e-13
    disj_22 = [orth_data[p]["chi22"] for p in disjoint_pairs]
    cp_22 = [orth_data[p]["chi22"] for p in coord_plane_pairs]
    disj_33 = [orth_data[p]["chi33"] for p in disjoint_pairs]
    cp_33 = [orth_data[p]["chi33"] for p in coord_plane_pairs]
    a_22 = [acute_data[p]["chi22"] for p in acute_pairs]
    a_33 = [acute_data[p]["chi33"] for p in acute_pairs]

    chi_perp_22 = float(np.mean([orth_data[p]["chi22"] for p in orth_pairs]))
    chi_perp_33 = float(np.mean([orth_data[p]["chi33"] for p in orth_pairs]))
    chi_60_22 = float(np.mean(a_22))
    chi_60_33 = float(np.mean(a_33))

    res = {
        "L": L,
        "n_sites": V,
        "n_nonzero_momenta": len(Gs),
        "max_H_v0_err": max_H_v0_err,
        "max_gauge_inv_err": max_gauge_inv_err,
        "acute_60": {
            "n_pairs": 48,
            "chi_2x2": chi_60_22,
            "chi_3x3": chi_60_33,
            "spread_2x2": float(max(a_22) - min(a_22)),
            "spread_3x3": float(max(a_33) - min(a_33)),
        },
        "orth_90": {
            "n_pairs": 18,
            "disjoint_chi_2x2": float(np.mean(disj_22)),
            "coord_plane_chi_2x2": float(np.mean(cp_22)),
            "avg_chi_2x2": chi_perp_22,
            "disjoint_chi_3x3": float(np.mean(disj_33)),
            "coord_plane_chi_3x3": float(np.mean(cp_33)),
            "avg_chi_3x3": chi_perp_33,
        },
        "R_tree_2x2": chi_60_22 / chi_perp_22,
        "R_tree_3x3": chi_60_33 / chi_perp_33,
    }
    out_path = os.path.join(ROOT, "artifacts", f"l{L}_tree_propagator.json")
    os.makedirs(os.path.dirname(out_path), exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(res, f, indent=2)
    print(f"Wrote {out_path} (L={L}, V={V}, gauge_err={max_gauge_inv_err:.2e})")
    print(f"  2x2: chi_60={chi_60_22:.6f}, chi_perp={chi_perp_22:.6f} (disj={np.mean(disj_22):.6f}, cp={np.mean(cp_22):.6f}), R_tree(2,2)={res['R_tree_2x2']:.6f}")
    print(f"  3x3: chi_60={chi_60_33:.6f}, chi_perp={chi_perp_33:.6f} (disj={np.mean(disj_33):+.6f}, cp={np.mean(cp_33):+.6f}), R_tree(3,3)={res['R_tree_3x3']:.6f}")
    return res


if __name__ == "__main__":
    compute_tree_benchmark(8)

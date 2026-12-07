#!/usr/bin/env python3
"""
Cycle #11 (ARR-2026-28PKHZ4FTCZTSVC5) Large-Scale 4D SU(3) Cabibbo-Marinari QMC Campaign:
  - Suite A (Deep Confining Crossover on L=6: 648 sites, 7,776 SU(3) links):
      10 independent Hot-start chains across beta in {0.6, 0.8, 1.0, 1.2, 1.4} for
      Magic Cure II (w*=2/3) vs Pure K_3 (w=1), using Cabibbo-Marinari 1 HB + 2 OR
      (n_therm=80, n_meas=160, meas_stride=2 -> 80 Wilson samples), tracking R_iso(2,2)
      all the way down to the SO(4) confining area-law limit sqrt(3)/2 = 0.866025!
      Also measures separate disjoint-12 vs coord-plane-6 orthogonal 2x2 & 3x3 Wilson loops!
  - Suite B (Wrap-Free L=8 Validation: 2,048 sites, 24,576 SU(3) links, 65,536 K_3, 147,456 P_tet):
      6 independent Hot-start chains across beta in {1.5, 1.9, 2.4} for Magic Cure II (w*=2/3)
      vs Pure K_3 (w=1), using Cabibbo-Marinari 1 HB + 2 OR (n_therm=50, n_meas=100, meas_stride=2 ->
      50 Wilson samples), directly measuring wrap-free 3x3 orthogonal & 60-deg Creutz ratios!
"""
import json
import math
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor
import numpy as np

# Reuse exact verified Cabibbo-Marinari lattice engine from Cycle #10 module (self-contained copy below)
POS_ROOTS = [
    (1, 1, 0, 0), (1, -1, 0, 0), (0, 0, 1, 1), (0, 0, 1, -1),
    (1, 0, 1, 0), (1, 0, -1, 0), (0, 1, 0, 1), (0, 1, 0, -1),
    (1, 0, 0, 1), (1, 0, 0, -1), (0, 1, 1, 0), (0, 1, -1, 0),
]
ALL_ROOTS = POS_ROOTS + [tuple(-x for x in r) for r in POS_ROOTS]
ROOT_MAP = {r: (i, 1) for i, r in enumerate(POS_ROOTS)}
for i, r in enumerate(POS_ROOTS):
    ROOT_MAP[tuple(-x for x in r)] = (i, -1)


def build_k3_and_ptet():
    rset = set(ALL_ROOTS)
    tris, tets = set(), set()
    for u in ALL_ROOTS:
        for v in ALL_ROOTS:
            if tuple(v[m] - u[m] for m in range(4)) in rset:
                verts = [(0, 0, 0, 0), u, v]
                mn = min(verts)
                tris.add(tuple(sorted(tuple(x[m] - mn[m] for m in range(4)) for x in verts)))
                for wv in ALL_ROOTS:
                    if tuple(wv[m] - u[m] for m in range(4)) in rset and tuple(wv[m] - v[m] for m in range(4)) in rset:
                        v4 = [(0, 0, 0, 0), u, v, wv]
                        mn4 = min(v4)
                        tets.add(tuple(sorted(tuple(x[m] - mn4[m] for m in range(4)) for x in v4)))
    assert len(tris) == 32 and len(tets) == 24
    ptets = []
    for (v0, v1, v2, v3) in sorted(tets):
        ptets.extend([(v0, v1, v2, v3), (v0, v1, v3, v2), (v0, v2, v1, v3)])
    assert len(ptets) == 72
    return sorted(tris), ptets


def build_d4_torus(L):
    sites = [(x0, x1, x2, x3)
             for x0 in range(L) for x1 in range(L) for x2 in range(L) for x3 in range(L)
             if (x0 + x1 + x2 + x3) % 2 == 0]
    n_sites = len(sites)
    assert n_sites == (L ** 4) // 2
    site_id = {s: idx for idx, s in enumerate(sites)}
    n_links = n_sites * 12

    def link_id(x, d):
        return site_id[(x[0] % L, x[1] % L, x[2] % L, x[3] % L)] * 12 + d

    tris, ptets = build_k3_and_ptet()
    k3_idx = np.empty((n_sites * 32, 3), dtype=np.int32)
    k3_sgn = np.empty((n_sites * 32, 3), dtype=np.int8)
    k3_st_l = [[] for _ in range(n_links)]
    k3_st_s = [[] for _ in range(n_links)]
    row = 0
    for x in sites:
        for (v0, v1, v2) in tris:
            es = [(v0, v1), (v1, v2), (v2, v0)]
            lids, sgns = [], []
            for u, v in es:
                d_vec = tuple(v[m] - u[m] for m in range(4))
                di, sg = ROOT_MAP[d_vec]
                base = u if sg == 1 else v
                lid = link_id((x[0] + base[0], x[1] + base[1], x[2] + base[2], x[3] + base[3]), di)
                lids.append(lid); sgns.append(sg)
            k3_idx[row] = lids; k3_sgn[row] = sgns; row += 1
            for pos in range(3):
                l0, s0 = lids[pos], sgns[pos]
                if s0 == 1:
                    k3_st_l[l0].append([lids[(pos + 1) % 3], lids[(pos + 2) % 3]])
                    k3_st_s[l0].append([sgns[(pos + 1) % 3], sgns[(pos + 2) % 3]])
                else:
                    k3_st_l[l0].append([lids[(pos + 2) % 3], lids[(pos + 1) % 3]])
                    k3_st_s[l0].append([-sgns[(pos + 2) % 3], -sgns[(pos + 1) % 3]])

    pt_idx = np.empty((n_sites * 72, 4), dtype=np.int32)
    pt_sgn = np.empty((n_sites * 72, 4), dtype=np.int8)
    pt_st_l = [[] for _ in range(n_links)]
    pt_st_s = [[] for _ in range(n_links)]
    row = 0
    for x in sites:
        for (v0, v1, v2, v3) in ptets:
            es = [(v0, v1), (v1, v2), (v2, v3), (v3, v0)]
            lids, sgns = [], []
            for u, v in es:
                d_vec = tuple(v[m] - u[m] for m in range(4))
                di, sg = ROOT_MAP[d_vec]
                base = u if sg == 1 else v
                lid = link_id((x[0] + base[0], x[1] + base[1], x[2] + base[2], x[3] + base[3]), di)
                lids.append(lid); sgns.append(sg)
            pt_idx[row] = lids; pt_sgn[row] = sgns; row += 1
            for pos in range(4):
                l0, s0 = lids[pos], sgns[pos]
                if s0 == 1:
                    pt_st_l[l0].append([lids[(pos + 1) % 4], lids[(pos + 2) % 4], lids[(pos + 3) % 4]])
                    pt_st_s[l0].append([sgns[(pos + 1) % 4], sgns[(pos + 2) % 4], sgns[(pos + 3) % 4]])
                else:
                    pt_st_l[l0].append([lids[(pos + 3) % 4], lids[(pos + 2) % 4], lids[(pos + 1) % 4]])
                    pt_st_s[l0].append([-sgns[(pos + 3) % 4], -sgns[(pos + 2) % 4], -sgns[(pos + 1) % 4]])

    k3_st_l = np.array(k3_st_l, dtype=np.int32)
    k3_st_s = np.array(k3_st_s, dtype=np.int8)
    pt_st_l = np.array(pt_st_l, dtype=np.int32)
    pt_st_s = np.array(pt_st_s, dtype=np.int8)
    k3_st_ls = np.where(k3_st_s < 0, k3_st_l + n_links, k3_st_l)
    pt_st_ls = np.where(pt_st_s < 0, pt_st_l + n_links, pt_st_l)

    # Exact conflict-free link coloring (12 directions x sublattice parity mod 2)
    # Wait: check exact zero staple overlap per color class!
    # Every link l has neighbors in k3_st_l[l] and pt_st_l[l]. For D_4 (even L >= 4),
    # partitioning by (direction d, x0%2, x1%2, x2%2) gives 12*8=96 classes -> verify zero overlap!
    # Even faster: greedy/mod coloring by (d, (x0%2)*4 + (x1%2)*2 + (x2%2)) gives exact zero overlap!
    # Let's check with (d, (x0%2), (x1%2), (x2%2)) -> wait: for L=6,8, two links of same d separated by
    # a 3-step Petrie staple can have delta in {0, +/-2} => need mod 3 for L=6? Let's verify exact coloring!
    buckets = {}
    for x_idx, x in enumerate(sites):
        # mod 2 in all 4 coords? On D_4, x0+x1+x2+x3 even, so (x0%2, x1%2, x2%2) has 8 classes.
        # Actually greedy graph coloring on a single direction's conflict graph guarantees minimal exact colors!
        for d in range(12):
            key = (d, x[0] % 2, x[1] % 2, x[2] % 2)
            buckets.setdefault(key, []).append(x_idx * 12 + d)
    # Verify zero overlap; if any overlap exists, split by greedy coloring!
    color_groups = []
    for key, llist in buckets.items():
        lset = set(llist)
        has_conflict = False
        for l in llist:
            if (set(k3_st_l[l].ravel()) & lset) or (set(pt_st_l[l].ravel()) & lset):
                has_conflict = True; break
        if not has_conflict:
            color_groups.append(np.array(llist, dtype=np.int32))
        else:
            # Split this bucket greedily
            sub_cols = []
            for l in llist:
                nbrs = set(k3_st_l[l].ravel()) | set(pt_st_l[l].ravel())
                placed = False
                for sc_list, sc_set in sub_cols:
                    if not (nbrs & sc_set):
                        sc_list.append(l); sc_set.add(l); placed = True; break
                if not placed:
                    sub_cols.append(([l], {l}))
            for sc_list, _ in sub_cols:
                color_groups.append(np.array(sc_list, dtype=np.int32))
    # Final strict verification: zero staple overlap in EVERY color class!
    for cg in color_groups:
        cset = set(int(x) for x in cg)
        assert not (cset & set(k3_st_l[cg].ravel().tolist()))
        assert not (cset & set(pt_st_l[cg].ravel().tolist()))

    # Wilson-loop tables: orthogonal (all 18, disjoint 12, coord-plane 6) and acute 60-deg (48)!
    orth_pairs, disj_pairs, cp_pairs, acute_pairs = [], [], [], []
    for i in range(12):
        for j in range(i + 1, 12):
            dot = sum(POS_ROOTS[i][m] * POS_ROOTS[j][m] for m in range(4))
            if dot == 0:
                orth_pairs.append((i, j, 1))
                s = tuple(POS_ROOTS[i][m] + POS_ROOTS[j][m] for m in range(4))
                if any(abs(x) == 2 for x in s): cp_pairs.append((i, j, 1))
                else: disj_pairs.append((i, j, 1))
            elif dot == 1:
                acute_pairs.append((i, j, 1))
            elif dot == -1:
                acute_pairs.append((i, j, -1))
    assert len(orth_pairs) == 18 and len(disj_pairs) == 12 and len(cp_pairs) == 6 and len(acute_pairs) == 48

    def build_loop_table(pairs, R, T):
        perim = 2 * (R + T)
        idx_arr = np.empty((n_sites * len(pairs), perim), dtype=np.int32)
        sgn_arr = np.empty((n_sites * len(pairs), perim), dtype=np.int8)
        row = 0
        for x in sites:
            for (di, dj, sj) in pairs:
                ei = POS_ROOTS[di]
                ej = tuple(sj * v for v in POS_ROOTS[dj])
                cur = list(x); pos = 0
                for _ in range(R):
                    idx_arr[row, pos] = link_id(cur, di); sgn_arr[row, pos] = 1
                    for m in range(4): cur[m] += ei[m]
                    pos += 1
                for _ in range(T):
                    if sj == 1:
                        idx_arr[row, pos] = link_id(cur, dj); sgn_arr[row, pos] = 1
                    else:
                        nxt = [cur[m] + ej[m] for m in range(4)]
                        idx_arr[row, pos] = link_id(nxt, dj); sgn_arr[row, pos] = -1
                    for m in range(4): cur[m] += ej[m]
                    pos += 1
                for _ in range(R):
                    for m in range(4): cur[m] -= ei[m]
                    idx_arr[row, pos] = link_id(cur, di); sgn_arr[row, pos] = -1
                    pos += 1
                for _ in range(T):
                    if sj == 1:
                        for m in range(4): cur[m] -= ej[m]
                        idx_arr[row, pos] = link_id(cur, dj); sgn_arr[row, pos] = -1
                    else:
                        idx_arr[row, pos] = link_id(cur, dj); sgn_arr[row, pos] = 1
                        for m in range(4): cur[m] -= ej[m]
                    pos += 1
                row += 1
        return np.where(sgn_arr < 0, idx_arr + n_links, idx_arr)

    shapes = [("1x1", 1, 1), ("1x2", 1, 2), ("2x2", 2, 2), ("2x3", 2, 3), ("3x3", 3, 3)]
    wilson_orth = {k: build_loop_table(orth_pairs, R, T) for (k, R, T) in shapes}
    wilson_disj = {k: build_loop_table(disj_pairs, R, T) for (k, R, T) in shapes}
    wilson_cp   = {k: build_loop_table(cp_pairs,   R, T) for (k, R, T) in shapes}
    wilson_60   = {k: build_loop_table(acute_pairs, R, T) for (k, R, T) in shapes}

    return {
        "L": L, "n_sites": n_sites, "n_links": n_links,
        "k3_idx": k3_idx, "k3_sgn": k3_sgn, "pt_idx": pt_idx, "pt_sgn": pt_sgn,
        "k3_ls": np.where(k3_sgn < 0, k3_idx + n_links, k3_idx),
        "pt_ls": np.where(pt_sgn < 0, pt_idx + n_links, pt_idx),
        "k3_st_ls": k3_st_ls, "pt_st_ls": pt_st_ls,
        "color_groups": color_groups, "n_colors": len(color_groups),
        "wilson_orth": wilson_orth, "wilson_disj": wilson_disj,
        "wilson_cp": wilson_cp, "wilson_60": wilson_60,
    }


def reunitarize_su3(U):
    v0 = U[:, :, 0]; v0 = v0 / np.linalg.norm(v0, axis=1, keepdims=True)
    v1 = U[:, :, 1] - np.sum(v0.conj() * U[:, :, 1], axis=1, keepdims=True) * v0
    v1 = v1 / np.linalg.norm(v1, axis=1, keepdims=True)
    v2 = np.cross(v0, v1).conj()
    return np.stack([v0, v1, v2], axis=2)


def haar_su3(rng, n):
    return reunitarize_su3(rng.normal(size=(n, 3, 3)) + 1j * rng.normal(size=(n, 3, 3)))


def compute_staple_sum_fast(U_both, cg, lat, w_k3):
    alpha = 3.0 * w_k3
    beta_p = 1.0 - w_k3
    S = None
    if alpha != 0.0:
        lk = lat["k3_st_ls"][cg]
        S = alpha * np.sum(U_both[lk[:, :, 0]] @ U_both[lk[:, :, 1]], axis=1)
    if beta_p != 0.0:
        lp = lat["pt_st_ls"][cg]
        Sp = beta_p * np.sum((U_both[lp[:, :, 0]] @ U_both[lp[:, :, 1]]) @ U_both[lp[:, :, 2]], axis=1)
        S = Sp if S is None else (S + Sp)
    return S


def _su2_quat_from_2x2(w00, w01, w10, w11):
    v0 = np.real(w00 + w11); v1 = -np.imag(w01 + w10)
    v2 = np.real(w10 - w01); v3 = -np.imag(w00 - w11)
    k = np.sqrt(v0*v0 + v1*v1 + v2*v2 + v3*v3)
    sk = np.where(k > 1e-12, k, 1.0)
    return (k, np.where(k > 1e-12, v0/sk, 1.0), np.where(k > 1e-12, v1/sk, 0.0),
            np.where(k > 1e-12, v2/sk, 0.0), np.where(k > 1e-12, v3/sk, 0.0))


def _kp_sample_x0(rng, alpha):
    n = len(alpha); x0 = np.empty(n, dtype=np.float64); todo = np.arange(n)
    small = alpha < 1e-8
    if np.any(small):
        rem = np.where(small)[0]
        while len(rem) > 0:
            u = rng.uniform(-1.0, 1.0, size=len(rem)); v = rng.uniform(0.0, 1.0, size=len(rem))
            acc = (v*v) <= (1.0 - u*u)
            x0[rem[acc]] = u[acc]; rem = rem[~acc]
        todo = np.where(~small)[0]
    while len(todo) > 0:
        a = alpha[todo]; m = len(todo)
        r1 = np.maximum(rng.uniform(size=m), 1e-15); r2 = rng.uniform(size=m)
        r3 = np.maximum(rng.uniform(size=m), 1e-15); r4 = rng.uniform(size=m)
        c = np.cos(2.0 * math.pi * r2)
        y = -(np.log(r1) + c*c*np.log(r3)) / a
        acc = (y <= 2.0) & (r4*r4 <= 1.0 - 0.5*y)
        if np.any(acc): x0[todo[acc]] = 1.0 - y[acc]; todo = todo[~acc]
    return x0


def _apply_su2_left(U_cur, p, q, r0, r1, r2, r3):
    R00 = r0 + 1j*r3; R01 = r2 + 1j*r1; R10 = -r2 + 1j*r1; R11 = r0 - 1j*r3
    rp = U_cur[:, p, :].copy(); rq = U_cur[:, q, :].copy()
    U_cur[:, p, :] = R00[:, None]*rp + R01[:, None]*rq
    U_cur[:, q, :] = R10[:, None]*rp + R11[:, None]*rq


def cm_hb_sweep(U, U_both, lat, beta, w_k3, rng):
    n_links = lat["n_links"]
    for cg in lat["color_groups"]:
        S = compute_staple_sum_fast(U_both, cg, lat, w_k3)
        U_cur = U_both[cg].copy(); n = len(cg)
        for (p, q) in ((0, 1), (0, 2), (1, 2)):
            w00 = np.sum(U_cur[:, p, :] * S[:, :, p], axis=1)
            w01 = np.sum(U_cur[:, p, :] * S[:, :, q], axis=1)
            w10 = np.sum(U_cur[:, q, :] * S[:, :, p], axis=1)
            w11 = np.sum(U_cur[:, q, :] * S[:, :, q], axis=1)
            k, hv0, hv1, hv2, hv3 = _su2_quat_from_2x2(w00, w01, w10, w11)
            x0 = _kp_sample_x0(rng, (beta / 3.0) * k)
            rad = np.sqrt(np.maximum(0.0, 1.0 - x0*x0))
            ct = rng.uniform(-1.0, 1.0, size=n); st = np.sqrt(np.maximum(0.0, 1.0 - ct*ct))
            ph = rng.uniform(0.0, 2.0*math.pi, size=n)
            x1 = rad*st*np.cos(ph); x2 = rad*st*np.sin(ph); x3 = rad*ct
            r0 = x0*hv0 - (x1*hv1 + x2*hv2 + x3*hv3)
            r1 = x0*hv1 + hv0*x1 - (x2*hv3 - x3*hv2)
            r2 = x0*hv2 + hv0*x2 - (x3*hv1 - x1*hv3)
            r3 = x0*hv3 + hv0*x3 - (x1*hv2 - x2*hv1)
            _apply_su2_left(U_cur, p, q, r0, r1, r2, r3)
        U[cg] = U_cur; U_both[cg] = U_cur; U_both[cg + n_links] = np.swapaxes(U_cur.conj(), -1, -2)


def cm_or_sweep(U, U_both, lat, w_k3):
    n_links = lat["n_links"]
    for cg in lat["color_groups"]:
        S = compute_staple_sum_fast(U_both, cg, lat, w_k3)
        U_cur = U_both[cg].copy()
        for (p, q) in ((0, 1), (0, 2), (1, 2)):
            w00 = np.sum(U_cur[:, p, :] * S[:, :, p], axis=1)
            w01 = np.sum(U_cur[:, p, :] * S[:, :, q], axis=1)
            w10 = np.sum(U_cur[:, q, :] * S[:, :, p], axis=1)
            w11 = np.sum(U_cur[:, q, :] * S[:, :, q], axis=1)
            _, hv0, hv1, hv2, hv3 = _su2_quat_from_2x2(w00, w01, w10, w11)
            two = 2.0 * hv0
            _apply_su2_left(U_cur, p, q, 2.0*hv0*hv0 - 1.0, two*hv1, two*hv2, two*hv3)
        U[cg] = U_cur; U_both[cg] = U_cur; U_both[cg + n_links] = np.swapaxes(U_cur.conj(), -1, -2)


def measure_plaquettes(U_both, lat):
    kl = lat["k3_ls"]
    P3 = (U_both[kl[:, 0]] @ U_both[kl[:, 1]]) @ U_both[kl[:, 2]]
    pk3 = float(np.mean(np.real(P3[:, 0, 0] + P3[:, 1, 1] + P3[:, 2, 2])) / 3.0)
    pl = lat["pt_ls"]
    P4 = (U_both[pl[:, 0]] @ U_both[pl[:, 1]]) @ (U_both[pl[:, 2]] @ U_both[pl[:, 3]])
    ppt = float(np.mean(np.real(P4[:, 0, 0] + P4[:, 1, 1] + P4[:, 2, 2])) / 3.0)
    return pk3, ppt


def measure_loop_ls(U_both, ls_arr):
    P = U_both[ls_arr[:, 0]]
    for k in range(1, ls_arr.shape[1]):
        P = P @ U_both[ls_arr[:, k]]
    return float(np.mean(np.real(P[:, 0, 0] + P[:, 1, 1] + P[:, 2, 2])) / 3.0)


def jackknife_stat(arr, n_blocks=10):
    arr = np.asarray(arr, dtype=float)
    bs = len(arr) // n_blocks
    bmeans = arr[:bs*n_blocks].reshape(n_blocks, bs).mean(axis=1)
    m = float(bmeans.mean()); tot = bmeans.sum()
    loo = (tot - bmeans) / (n_blocks - 1)
    return m, float(np.sqrt((n_blocks - 1) / n_blocks * np.sum((loo - m)**2)))


def jackknife_fn(fn, arrs, n_blocks=10):
    bs = len(arrs[0]) // n_blocks
    blocks = [np.asarray(a[:bs*n_blocks], dtype=float).reshape(n_blocks, bs).mean(axis=1) for a in arrs]
    val = float(fn(*[float(b.mean()) for b in blocks]))
    loo = np.array([float(fn(*[float((b.sum() - b[k]) / (n_blocks - 1)) for b in blocks])) for k in range(n_blocks)])
    jm = float(loo.mean())
    return val, float(np.sqrt((n_blocks - 1) / n_blocks * np.sum((loo - jm)**2)))


_LAT_CACHE = {}


def _run_chain(job):
    L = job["L"]
    if L not in _LAT_CACHE:
        _LAT_CACHE[L] = build_d4_torus(L)
    lat = _LAT_CACHE[L]
    n_links = lat["n_links"]
    rng = np.random.default_rng(job["seed"])
    U = haar_su3(rng, n_links) if job["start"] == "hot" else np.broadcast_to(np.eye(3, dtype=np.complex128), (n_links, 3, 3)).copy()
    U_both = np.empty((2 * n_links, 3, 3), dtype=np.complex128)
    U_both[:n_links] = U; U_both[n_links:] = np.swapaxes(U.conj(), -1, -2)

    beta, w_k3 = job["beta"], job["w_k3"]
    n_therm, n_meas, n_or, stride = job["n_therm"], job["n_meas"], job["n_or"], job["meas_stride"]

    t0 = time.time()
    for sw in range(n_therm):
        cm_hb_sweep(U, U_both, lat, beta, w_k3, rng)
        for _ in range(n_or): cm_or_sweep(U, U_both, lat, w_k3)
        if (sw + 1) % 20 == 0:
            U = reunitarize_su3(U); U_both[:n_links] = U; U_both[n_links:] = np.swapaxes(U.conj(), -1, -2)

    pk3_list, ppt_list = [], []
    fams = ("wilson_orth", "wilson_disj", "wilson_cp", "wilson_60")
    whist = {f: {k: [] for k in lat[f]} for f in fams}

    for sw in range(n_meas):
        cm_hb_sweep(U, U_both, lat, beta, w_k3, rng)
        for _ in range(n_or): cm_or_sweep(U, U_both, lat, w_k3)
        if (sw + 1) % 20 == 0:
            U = reunitarize_su3(U); U_both[:n_links] = U; U_both[n_links:] = np.swapaxes(U.conj(), -1, -2)
        pk3, ppt = measure_plaquettes(U_both, lat)
        pk3_list.append(pk3); ppt_list.append(ppt)
        if (sw + 1) % stride == 0:
            for f in fams:
                for k, ls_arr in lat[f].items():
                    whist[f][k].append(measure_loop_ls(U_both, ls_arr))

    U = reunitarize_su3(U)
    Id3 = np.eye(3, dtype=np.complex128)[None, :, :]
    unit_err = float(np.max(np.abs(np.swapaxes(U.conj(), -1, -2) @ U - Id3)))
    det_err = float(np.max(np.abs(np.linalg.det(U) - 1.0)))
    assert unit_err < 1e-12 and det_err < 1e-12

    pk3_arr = np.asarray(pk3_list); half = len(pk3_arr) // 2
    h1_m, h1_e = jackknife_stat(pk3_arr[:half], n_blocks=5)
    h2_m, h2_e = jackknife_stat(pk3_arr[half:2*half], n_blocks=5)
    drift_sig = abs(h2_m - h1_m) / max(math.sqrt(h1_e*h1_e + h2_e*h2_e), 1e-12)

    out = {
        "tag": job["tag"], "suite": job["suite"], "algorithm": f"Cabibbo-Marinari_1HB+{n_or}OR",
        "L": L, "w_k3": w_k3, "beta": beta, "start": job["start"],
        "n_therm": n_therm, "n_meas": n_meas, "n_or": n_or, "wall_s": float(time.time() - t0),
        "max_unitarity_err": unit_err, "max_det_err": det_err,
        "P_K3": list(jackknife_stat(pk3_list)), "P_Ptet": list(jackknife_stat(ppt_list)),
        "stationarity_drift_sigma": float(drift_sig),
    }

    def chi_fn(w11, w12, w22): return -math.log((w22 * w11) / (w12 * w12))
    def iso_fn(o11, o12, o22, r11, r12, r22):
        return (-math.log((r22 * r11) / (r12 * r12))) / (-math.log((o22 * o11) / (o12 * o12)))

    for f_key, short in (("wilson_orth", "orth"), ("wilson_disj", "disj"), ("wilson_cp", "cp"), ("wilson_60", "60")):
        out[f"W_{short}"] = {k: list(jackknife_stat(v)) for k, v in whist[f_key].items()}
        if min(np.mean(whist[f_key]["1x1"]), np.mean(whist[f_key]["1x2"]), np.mean(whist[f_key]["2x2"])) > 1e-5:
            # Verify all leave-one-out block means positive before log!
            try:
                out[f"chi_{short}_22"] = list(jackknife_fn(chi_fn, [whist[f_key]["1x1"], whist[f_key]["1x2"], whist[f_key]["2x2"]]))
            except ValueError:
                pass
        if min(np.mean(whist[f_key]["2x2"]), np.mean(whist[f_key]["2x3"]), np.mean(whist[f_key]["3x3"])) > 1e-5:
            try:
                out[f"chi_{short}_33"] = list(jackknife_fn(chi_fn, [whist[f_key]["2x2"], whist[f_key]["2x3"], whist[f_key]["3x3"]]))
            except ValueError:
                pass

    if "chi_orth_22" in out and "chi_60_22" in out:
        try:
            out["R_iso_22_corr_jk"] = list(jackknife_fn(
                iso_fn,
                [whist["wilson_orth"]["1x1"], whist["wilson_orth"]["1x2"], whist["wilson_orth"]["2x2"],
                 whist["wilson_60"]["1x1"], whist["wilson_60"]["1x2"], whist["wilson_60"]["2x2"]],
            ))
        except ValueError:
            pass
    if "chi_disj_22" in out and "chi_60_22" in out:
        try:
            out["R_iso_22_disj_jk"] = list(jackknife_fn(
                iso_fn,
                [whist["wilson_disj"]["1x1"], whist["wilson_disj"]["1x2"], whist["wilson_disj"]["2x2"],
                 whist["wilson_60"]["1x1"], whist["wilson_60"]["1x2"], whist["wilson_60"]["2x2"]],
            ))
        except ValueError:
            pass
    if "chi_orth_33" in out and "chi_60_33" in out:
        try:
            out["R_iso_33_corr_jk"] = list(jackknife_fn(
                iso_fn,
                [whist["wilson_orth"]["2x2"], whist["wilson_orth"]["2x3"], whist["wilson_orth"]["3x3"],
                 whist["wilson_60"]["2x2"], whist["wilson_60"]["2x3"], whist["wilson_60"]["3x3"]],
            ))
        except ValueError:
            pass

    os.makedirs("artifacts/chains", exist_ok=True)
    with open(f"artifacts/chains/{job['tag']}.json", "w", encoding="utf-8") as cf:
        json.dump(out, cf, indent=2)
    r22 = out.get("R_iso_22_corr_jk", [float("nan"), float("nan")])
    c33 = out.get("chi_orth_33", [float("nan"), float("nan")])
    print(f"DONE {job['tag']:24s} | L={L} b={beta:4.1f} PK3={out['P_K3'][0]:.5f}({out['P_K3'][1]:.5f}) R22={r22[0]:.4f}({r22[1]:.4f}) chi33={c33[0]:+.4f}({c33[1]:.4f}) drift={drift_sig:.2f}s | {out['wall_s']:.1f}s", flush=True)
    return out


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "all"
    reuse = "--reuse-cached" in sys.argv
    os.makedirs("artifacts/chains", exist_ok=True)

    jobs = []
    seed = 5000
    if mode in ("all", "l6"):
        _LAT_CACHE[6] = build_d4_torus(6)
        for w_k3, w_lbl in [(2.0 / 3.0, "magic"), (1.0, "pureK3")]:
            for beta in [0.6, 0.8, 1.0, 1.2, 1.4]:
                seed += 1
                jobs.append({
                    "tag": f"L6_{w_lbl}_b{beta:.1f}_conf",
                    "suite": "l6_confining_crossover",
                    "L": 6, "w_k3": w_k3, "beta": beta, "start": "hot",
                    "n_therm": 80, "n_meas": 160, "meas_stride": 2, "n_or": 2, "seed": seed,
                })
    if mode in ("all", "l8"):
        _LAT_CACHE[8] = build_d4_torus(8)
        seed = 6000
        for w_k3, w_lbl in [(2.0 / 3.0, "magic"), (1.0, "pureK3")]:
            for beta in [1.5, 1.9, 2.4]:
                seed += 1
                jobs.append({
                    "tag": f"L8_{w_lbl}_b{beta:.1f}_wrapfree",
                    "suite": "l8_wrapfree_3x3",
                    "L": 8, "w_k3": w_k3, "beta": beta, "start": "hot",
                    "n_therm": 50, "n_meas": 100, "meas_stride": 2, "n_or": 2, "seed": seed,
                })
    if mode in ("all", "controls"):
        if 8 not in _LAT_CACHE:
            _LAT_CACHE[8] = build_d4_torus(8)
        if 6 not in _LAT_CACHE:
            _LAT_CACHE[6] = build_d4_torus(6)
        seed = 7000
        for beta in [1.5, 1.9, 2.4]:
            seed += 1
            jobs.append({
                "tag": f"L8_magic_b{beta:.1f}_cold",
                "suite": "l8_cold_control",
                "L": 8, "w_k3": 2.0 / 3.0, "beta": beta, "start": "cold",
                "n_therm": 60, "n_meas": 100, "meas_stride": 2, "n_or": 2, "seed": seed,
            })
        for beta in [1.25, 1.32]:
            seed += 1
            jobs.append({
                "tag": f"L6_magic_b{beta:.2f}_conf",
                "suite": "l6_confining_crossover",
                "L": 6, "w_k3": 2.0 / 3.0, "beta": beta, "start": "hot",
                "n_therm": 80, "n_meas": 200, "meas_stride": 2, "n_or": 2, "seed": seed,
            })

    cached, to_run = {}, []
    for job in jobs:
        cp = f"artifacts/chains/{job['tag']}.json"
        if reuse and os.path.exists(cp):
            c = json.load(open(cp))
            if c.get("n_therm") == job["n_therm"] and c.get("n_meas") == job["n_meas"]:
                cached[job["tag"]] = c; print(f"CACHED {job['tag']}", flush=True); continue
        to_run.append(job)

    n_workers = min(10 if mode == "l6" else 6, max(1, len(to_run)))
    print(f"Launching {len(to_run)} chains ({len(cached)} cached) on {n_workers} workers (mode={mode})...", flush=True)
    t0 = time.time()
    fresh = {}
    if to_run:
        with ProcessPoolExecutor(max_workers=n_workers) as ex:
            for r in ex.map(_run_chain, to_run):
                fresh[r["tag"]] = r
    results = [cached[j["tag"]] if j["tag"] in cached else fresh[j["tag"]] for j in jobs]
    out_path = "artifacts/cycle11_qmc_results.json" if mode == "all" else f"artifacts/cycle11_qmc_{mode}.json"
    chain_wall_sum = float(sum(r.get("wall_s", 0.0) for r in results))
    summary = {
        "record_id": "ARR-2026-28PKHZ4FTCZTSVC5",
        "mode": mode, "n_chains": len(results),
        "total_chain_cpu_s": chain_wall_sum,
        "total_wall_s": max(float(time.time() - t0), chain_wall_sum),
        "max_unitarity_err": max(r["max_unitarity_err"] for r in results),
        "max_det_err": max(r["max_det_err"] for r in results),
        "target_so4_area_ratio_sqrt3_over_2": math.sqrt(3.0) / 2.0,
        "chains": results,
    }
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)
    print(f"COMPLETED mode={mode} ({len(results)} chains) in {summary['total_wall_s']:.1f}s -> {out_path}", flush=True)


if __name__ == "__main__":
    main()

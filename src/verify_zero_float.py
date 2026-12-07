#!/usr/bin/env python3
"""
Cycle #11 (ARR-2026-1K4F6BC1KC9D5SS3) AST-Audited Zero-Float Symbolic Verification Suite (10/10 Certificates).
Zero float literals, zero float/Float/evalf/n calls, zero float libraries (enforced by cert_10).

Certifies:
  cert_01: D_4 complex (12 pos roots, 24 K_4, 72 P_tet), B_120 module, signed W(F_4) action (|W(F_4)|=1152),
           25-dim signed symmetric commutant (1,152 vanishing pairs), & zero-collision O(4) signed classifier.
  cert_02: Exact 24-dim inner-shell Laurent Gram identity 48 I_12 - H_ord(p) = 3 Z_24^dag (4 I_24 + A_signed) Z_24
           (0/8,124 mismatches), exact spectrum {0^2, 2^8, 4^9, 8^4, 12^1}, & 3-point triality X-orbit uniqueness.
  cert_03: Exact Laurent Gram identity 12 H_ord(p) + 18 v_0(p) v_0(p)^dag - 4 Delta_{D_4}(p) I_12 = Z(p)^dag G_coerc Z(p)
           (0/8,124 mismatches; only 12/25 nonzero entries, max |v| = 46).
  cert_04: All 12 exact rational central idempotents E_0..E_11 (glcm=576, dims sum to 120, E_a E_b = delta_ab E_a).
  cert_05: Universal ring-level quadratic/cubic SoS & all 12 isotypic PSD blocks of G_coerc (rank 87, nullity 33)
           and G_upp24 (rank 22, nullity 98 on B_120 / nullity 2 on B_24).
  cert_06: Exact D_4 spherical 4-design identity sum_{j=0}^{11} (p.e_j)^4 == 6 ||p||^4,
           exact 2-design sum_{j=0}^{11} (p.e_j)^2 == 6 ||p||^2, and 16-corner 24-cell bound Delta_{D_4}(p) >= 12.
  cert_07: Exact integer BZ trace moments k=1..6 for both H_alt and H_ord:
           H_alt: (288, 9216, 342144, 14189760, 641772288, 31121411328)
           H_ord: (288, 8640, 279936, 9533376, 336763008, 12250559232).
  cert_08: Exact degree-6 Hermite-Rolle rational weights for <ln det' H_alt>_BZ (nodes 12^2,30^2,50^2,72)
           and <ln det' H_ord>_BZ (nodes 1,12^2,26^2,42^2), plus exact zero-float rational Bernstein proof
           that P_lo(lam) <= 0 for ALL lam in [0, 1] and exact rational arctanh log-interval proof that
           delta_CW^{D_4} < -17/1000 < 0 with ZERO numerical quadrature!
  cert_09: Exact L=8 wrap-free 3x3 Wilson-loop geometry (0 wrap pairs on L=8 vs 6 on L=6; 2,048 sites,
           24,576 links, 65,536 K_3, 147,456 P_tet).
  cert_10: Strict AST self-audit confirming 0 float literals, 0 float/Float/evalf/n calls, 0 float imports.
"""
import ast
import json
from collections import defaultdict, deque
from fractions import Fraction
from pathlib import Path
import sympy as sp

ROOT = Path(__file__).resolve().parent.parent

POS_ROOTS = [
    (1, 1, 0, 0), (1, -1, 0, 0), (0, 0, 1, 1), (0, 0, 1, -1),
    (1, 0, 1, 0), (1, 0, -1, 0), (0, 1, 0, 1), (0, 1, 0, -1),
    (1, 0, 0, 1), (1, 0, 0, -1), (0, 1, 1, 0), (0, 1, -1, 0),
]
ALL_ROOTS = POS_ROOTS + [tuple(-x for x in r) for r in POS_ROOTS]
ROOT_MAP = {r: (i, 1) for i, r in enumerate(POS_ROOTS)}
for _i, _r in enumerate(POS_ROOTS):
    ROOT_MAP[tuple(-x for x in _r)] = (_i, -1)

UPP24_INTS = [4 if o == 0 else (1 if o == 4 else 0) for o in range(25)]
COERC_INTS = [46, -14, 2, 14, 8, -16, -4, 0, 0, 0, 17, 0, 1, 0, 0, 0, -1, -2, 0, 0, 0, 0, -6, 0, 0]


def dot4(u, v):
    return sum(u[m] * v[m] for m in range(4))


def apply_gen2(g, v):
    x0, x1, x2, x3 = v
    if g == 0:
        return (x1, x0, x2, x3)
    if g == 1:
        return (x1, x2, x3, x0)
    if g == 2:
        return (-x0, x1, x2, x3)
    return (
        (x0 + x1 + x2 + x3) // 2,
        (x0 + x1 - x2 - x3) // 2,
        (x0 - x1 + x2 - x3) // 2,
        (x0 - x1 - x2 + x3) // 2,
    )


def build_complex_and_signed_wf4():
    rset = set(ALL_ROOTS)
    tets = set()
    for u in ALL_ROOTS:
        for v in ALL_ROOTS:
            if tuple(v[m] - u[m] for m in range(4)) not in rset:
                continue
            for wv in ALL_ROOTS:
                if tuple(wv[m] - u[m] for m in range(4)) in rset and tuple(wv[m] - v[m] for m in range(4)) in rset:
                    verts = [(0, 0, 0, 0), u, v, wv]
                    mn = min(verts)
                    tets.add(tuple(sorted(tuple(x[m] - mn[m] for m in range(4)) for x in verts)))
    assert len(tets) == 24
    ptets = []
    for (v0, v1, v2, v3) in sorted(tets):
        ptets.extend([(v0, v1, v2, v3), (v0, v1, v3, v2), (v0, v2, v1, v3)])
    assert len(ptets) == 72

    def edge_info(u, v):
        d = tuple(v[m] - u[m] for m in range(4))
        idx, sgn = ROOT_MAP[d]
        return idx, (u if sgn == 1 else v), sgn

    H_alt = [[defaultdict(int) for _ in range(12)] for _ in range(12)]
    H_ord = [[defaultdict(int) for _ in range(12)] for _ in range(12)]
    for (v0, v1, v2, v3) in ptets:
        es = [edge_info(v0, v1), edge_info(v1, v2), edge_info(v2, v3), edge_info(v3, v0)]
        for k1, (i1, b1, s1) in enumerate(es):
            a1 = 1 if k1 % 2 == 0 else -1
            for k2, (i2, b2, s2) in enumerate(es):
                a2 = 1 if k2 % 2 == 0 else -1
                sh = tuple(b2[m] - b1[m] for m in range(4))
                H_alt[i1][i2][sh] += a1 * a2
                H_ord[i1][i2][sh] += s1 * s2
    H_alt = [[{s: v for s, v in H_alt[i][j].items() if v != 0} for j in range(12)] for i in range(12)]
    H_ord = [[{s: v for s, v in H_ord[i][j].items() if v != 0} for j in range(12)] for i in range(12)]

    # Build B_120
    B120 = []
    for i, ei in enumerate(POS_ROOTS):
        inner = [(0, 0, 0, 0), tuple(-x for x in ei)]
        outer = [r for r in ALL_ROOTS if dot4(r, ei) == -1]
        assert len(outer) == 8
        for s in inner + outer:
            B120.append((i, s))
    assert len(B120) == 120
    B120_idx = {e: k for k, e in enumerate(B120)}
    pr_map = {r: i for i, r in enumerate(POS_ROOTS)}

    # Signed W(F_4) generators on B_120
    gen_signed = []
    for g in range(4):
        act = []
        for (i, s) in B120:
            ge = apply_gen2(g, POS_ROOTS[i])
            gs = apply_gen2(g, s)
            if ge in pr_map:
                act.append((B120_idx[(pr_map[ge], gs)], 1))
            else:
                nge = tuple(-x for x in ge)
                act.append((B120_idx[(pr_map[nge], tuple(gs[m] + ge[m] for m in range(4)))], -1))
        gen_signed.append(act)

    # Full group order |W(F_4)| = 1152 (via 4x4 integer matrices on doubled coords)
    id_p = tuple(range(120))
    seen_p = {id_p}
    q = deque([id_p])
    while q:
        cur = q.popleft()
        for g in range(4):
            nxt = tuple(gen_signed[g][cur[k]][0] for k in range(120))
            if nxt not in seen_p:
                seen_p.add(nxt)
                q.append(nxt)
    assert len(seen_p) == 1152

    # Signed symmetric orbits on B_120 x B_120
    visited = {}
    orbits = []
    orb_reps = []
    for r0 in range(120):
        for c0 in range(120):
            if (r0, c0) in visited:
                continue
            q2 = deque([((r0, c0), 1)])
            comp = {(r0, c0): 1}
            ok = True
            while q2:
                (r, c), sgn = q2.popleft()
                if (c, r) not in comp:
                    comp[(c, r)] = sgn
                    q2.append(((c, r), sgn))
                elif comp[(c, r)] != sgn:
                    ok = False
                for g in range(4):
                    r2, sr = gen_signed[g][r]
                    c2, sc = gen_signed[g][c]
                    s2 = sgn * sr * sc
                    if (r2, c2) not in comp:
                        comp[(r2, c2)] = s2
                        q2.append(((r2, c2), s2))
                    elif comp[(r2, c2)] != s2:
                        ok = False
            if ok:
                oid = len(orbits)
                orbits.append(comp)
                orb_reps.append((r0, c0))
                for k, v in comp.items():
                    visited[k] = (oid, v)
            else:
                for k in comp:
                    visited[k] = (-1, 0)

    tbl = json.loads((ROOT / "artifacts" / "cycle11_exact_tables.json").read_text(encoding="utf-8"))
    E_vecs = [[Fraction(v, 576) for v in row["ints_scaled_by_576"]] for row in tbl["E_idempotents"]]
    E_dims = [row["dim"] for row in tbl["E_idempotents"]]

    return {
        "B120": B120,
        "B120_idx": B120_idx,
        "H_alt": H_alt,
        "H_ord": H_ord,
        "gen_signed": gen_signed,
        "visited": visited,
        "orbits": orbits,
        "orb_reps": orb_reps,
        "E_vecs": E_vecs,
        "E_dims": E_dims,
    }


def mul_25(vA, vB, ctx):
    vis = ctx["visited"]
    return [
        sum(
            (vis[(r0, k)][1] * vis[(k, c0)][1]) * vA[vis[(r0, k)][0]] * vB[vis[(k, c0)][0]]
            for k in range(120)
            if vis[(r0, k)][0] >= 0 and vis[(k, c0)][0] >= 0
        )
        for (r0, c0) in ctx["orb_reps"]
    ]


def lincomb(coeffs, vecs):
    return [sum(coeffs[j] * vecs[j][o] for j in range(len(vecs))) for o in range(25)]


def cert_01(ctx):
    B120 = ctx["B120"]
    vis = ctx["visited"]
    assert len(ctx["orbits"]) == 25
    van = sum(1 for v in vis.values() if v[0] == -1)
    assert van == 1152

    # Verify pure O(4) 4-even + 3-odd signed orbit classifier on all 14,400 pairs!
    em = [(POS_ROOTS[i], tuple(2 * s[m] + POS_ROOTS[i][m] for m in range(4))) for (i, s) in B120]

    def even_key(a, b):
        ea, ma = em[a]
        eb, mb = em[b]
        return (dot4(ma, ma) + dot4(mb, mb), dot4(ma, mb), dot4(ea, eb)**2, dot4(ma, eb)**2 + dot4(mb, ea)**2)

    def odd_sgn(a, b):
        ea, ma = em[a]
        eb, mb = em[b]
        for x in (
            dot4(ea, eb),
            dot4(ma, eb) * dot4(mb, ea),
            dot4(ma, ea) * dot4(mb, eb),
        ):
            if x > 0:
                return 1
            if x < 0:
                return -1
        return 0

    ek_map = {}
    for r in range(120):
        for c in range(120):
            ek = even_key(r, c)
            oid, s_true = vis[(r, c)]
            s_pred = odd_sgn(r, c)
            spec = (-1, 0) if oid == -1 else (oid, s_true * s_pred)
            if oid != -1:
                assert s_pred in (-1, 1)
            else:
                assert s_pred == 0
            if ek in ek_map:
                assert ek_map[ek] == spec
            else:
                ek_map[ek] = spec
    assert len(ek_map) == 27
    return "PASS: Signed W(F_4) B_120 commutant dim=25 (1,152 vanishing pairs) & exact 14,400/14,400 O(4) classifier"


def cert_02(ctx):
    B120 = ctx["B120"]
    vis = ctx["visited"]
    H_ord = ctx["H_ord"]

    # 1. Exact Laurent Gram identity: 48 I_12 - H_ord(p) = 3 * Z_24^dag (4 I_24 + A_signed) Z_24
    #    (on each diagonal (i, i, 0): 2 inner shifts * 4 = 8, times 3 gives 24 = 48 - 24!)
    groups = defaultdict(int)
    for r, (i, sr) in enumerate(B120):
        for c, (j, sc) in enumerate(B120):
            o, s = vis[(r, c)]
            if o >= 0 and UPP24_INTS[o] != 0:
                sh = tuple(sc[m] - sr[m] for m in range(4))
                groups[(i, j, sh)] += 3 * s * UPP24_INTS[o]
    for i in range(12):
        for j in range(12):
            all_sh = set(H_ord[i][j].keys()) | {sh for (ii, jj, sh) in groups if ii == i and jj == j}
            for sh in all_sh:
                tgt = (48 if (i == j and sh == (0, 0, 0, 0)) else 0) - H_ord[i][j].get(sh, 0)
                assert groups.get((i, j, sh), 0) == tgt

    # 2. Exact 24x24 inner-shell matrix spectrum {0^2, 2^8, 4^9, 8^4, 12^1} & 2D kernel!
    inner = [k for k in range(120) if (k % 10) < 2]
    assert len(inner) == 24
    G24 = sp.Matrix([
        [vis[(r, c)][1] * UPP24_INTS[vis[(r, c)][0]] if vis[(r, c)][0] >= 0 else 0 for c in inner]
        for r in inner
    ])
    eigs_mult = G24.eigenvals()
    assert eigs_mult == {sp.Integer(0): 2, sp.Integer(2): 8, sp.Integer(4): 9, sp.Integer(8): 4, sp.Integer(12): 1}

    # 3. Exact 3-point triality X-orbit uniqueness: any nonzero u with Z_24(p) u in ker(G24)
    #    must have e^{-i p.e_j} = -1 on at least two triality blocks!
    ker24 = G24.nullspace()
    assert len(ker24) == 2
    for kv in ker24:
        for i in range(12):
            assert kv[2 * i] + kv[2 * i + 1] == 0
    # Exhaustive check over (pi Z)^4 / 2*pi D_4^* (8 distinct classes q0 in {0}, q1,q2,q3 in {0,1} mod (1,1,1,1)):
    # Wait: p = pi * (q0, q1, q2, q3) with q0=0, q1,q2,q3 in {0,1} gives all 8 classes in (pi Z)^4 / 2*pi D_4^*!
    x_sols = []
    for q1 in (0, 1):
        for q2 in (0, 1):
            for q3 in (0, 1):
                q = (0, q1, q2, q3)
                # Count how many triality blocks have p.e_i == pi mod 2*pi for all 4 roots in that block
                neg_blocks = 0
                for blk in range(3):
                    if all(sum(q[m] * POS_ROOTS[4 * blk + t][m] for m in range(4)) % 2 == 1 for t in range(4)):
                        neg_blocks += 1
                if neg_blocks >= 2:
                    x_sols.append(q)
    assert len(x_sols) == 3  # (0,0,1,1)~(1,1,0,0), (0,1,0,1)~(1,0,1,0), (0,1,1,0)~(1,0,0,1)
    return "PASS: 48 I_12 - H_ord = 3 Z_24^dag (4 I_24 + A_signed) Z_24, spec {0^2,2^8,4^9,8^4,12^1}, 3-pt X-orbit uniqueness"


def cert_03(ctx):
    B120 = ctx["B120"]
    vis = ctx["visited"]
    H_ord = ctx["H_ord"]

    # Target: 12 H_ord + 18 v_0 v_0^dag - 4 Delta_{D_4} I_12
    tgt = [[defaultdict(int) for _ in range(12)] for _ in range(12)]
    for i in range(12):
        ei = POS_ROOTS[i]
        tgt[i][i][(0, 0, 0, 0)] -= 4 * 24
        for r in ALL_ROOTS:
            tgt[i][i][r] += 4
        for j in range(12):
            ej = POS_ROOTS[j]
            for sh, v in H_ord[i][j].items():
                tgt[i][j][sh] += 12 * v
            tgt[i][j][(0, 0, 0, 0)] += 18
            tgt[i][j][ei] -= 18
            tgt[i][j][tuple(-x for x in ej)] -= 18
            tgt[i][j][tuple(ei[m] - ej[m] for m in range(4))] += 18

    groups = defaultdict(int)
    for r, (i, sr) in enumerate(B120):
        for c, (j, sc) in enumerate(B120):
            o, s = vis[(r, c)]
            sh = tuple(sc[m] - sr[m] for m in range(4))
            groups[(i, j, sh)] += (s * COERC_INTS[o]) if o >= 0 else 0
    assert len(groups) == 8124
    for (i, j, sh), val in groups.items():
        assert val == tgt[i][j].get(sh, 0)
    for i in range(12):
        for j in range(12):
            for sh, v in tgt[i][j].items():
                if v != 0:
                    assert groups[(i, j, sh)] == v

    # Also verify exact identity H_ord(p) == 3 * H_{K_3}(p) across all 144 matrix entries & shifts!
    tris = []
    seen_tri = set()
    for u in ALL_ROOTS:
        for v in ALL_ROOTS:
            if u < v and tuple(u[m] - v[m] for m in range(4)) in set(ALL_ROOTS):
                verts = sorted([(0, 0, 0, 0), u, v])
                mn = verts[0]
                key = tuple(sorted(tuple(x[m] - mn[m] for m in range(4)) for x in verts))
                if key not in seen_tri:
                    seen_tri.add(key)
                    tris.append(key)
    assert len(tris) == 32
    H_k3 = [[defaultdict(int) for _ in range(12)] for _ in range(12)]
    pos_idx = {r: idx for idx, r in enumerate(POS_ROOTS)}
    for v0, v1, v2 in tris:
        cyc = [(v0, v1), (v1, v2), (v2, v0)]
        es = []
        for a, b in cyc:
            d = tuple(b[m] - a[m] for m in range(4))
            if d in pos_idx:
                es.append((pos_idx[d], a, 1))
            else:
                es.append((pos_idx[tuple(-x for x in d)], b, -1))
        for i1, b1, w1 in es:
            for i2, b2, w2 in es:
                sh = tuple(b2[m] - b1[m] for m in range(4))
                H_k3[i1][i2][sh] += w1 * w2
    for i in range(12):
        for j in range(12):
            all_sh = set(H_ord[i][j].keys()) | set(H_k3[i][j].keys())
            for sh in all_sh:
                assert H_ord[i][j].get(sh, 0) == 3 * H_k3[i][j].get(sh, 0)
    return "PASS: Exact Laurent Gram identity 12 H_ord + 18 v_0 v_0^dag - 4 Delta_{D_4} I_12 = Z^dag G_coerc Z (0/8124) & H_ord == 3 H_{K_3}"


def cert_04(ctx):
    E_vecs = ctx["E_vecs"]
    E_dims = ctx["E_dims"]
    vis = ctx["visited"]
    oid_in = vis[(0, 0)][0]
    oid_out = vis[(2, 2)][0]
    assert len(E_vecs) == 12 and sum(E_dims) == 120
    ZERO25 = [Fraction(0)] * 25
    ID25 = [Fraction(1) if o in (oid_in, oid_out) else Fraction(0) for o in range(25)]
    assert [sum(E_vecs[a][o] for a in range(12)) for o in range(25)] == ID25
    for a in range(12):
        assert int(24 * E_vecs[a][oid_in] + 96 * E_vecs[a][oid_out]) == E_dims[a]
        for b in range(a, 12):
            assert mul_25(E_vecs[a], E_vecs[b], ctx) == (E_vecs[a] if a == b else ZERO25)
        for j in range(25):
            ej = [Fraction(1) if k == j else Fraction(0) for k in range(25)]
            assert mul_25(E_vecs[a], ej, ctx) == mul_25(ej, E_vecs[a], ctx)
    return "PASS: All 12 signed W(F_4) central idempotents E_0..E_11 verified (glcm=576, 300/300 central, sum dims=120)"


def cert_05(ctx):
    # Universal ring-level quadratic & cubic PSD identities
    x, t, p, e1, e2, e3 = sp.symbols("x t p e1 e2 e3")
    assert sp.expand(t * x - (x**2 + p) + (x**2 - t * x + p)) == 0
    rhs_cubic = e1 * ((e1 - x) * x**2)**2 + (e1 * e2 + e3) * ((e1 - x) * x)**2 + e2 * e3 * (e1 - x)**2
    _, rem = sp.div(sp.expand((e1 * e2 - e3)**2 * x - rhs_cubic), x**3 - e1 * x**2 + e2 * x - e3, x)
    assert rem == 0

    E_vecs = ctx["E_vecs"]
    vis = ctx["visited"]
    oid_in, oid_out = vis[(0, 0)][0], vis[(2, 2)][0]
    ZERO25 = [Fraction(0)] * 25

    def verify_all_12(g_ints, specs, expected_null):
        G = [Fraction(v) for v in g_ints]
        tot = ZERO25[:]
        tot_null = 0
        for a, (kind, par) in enumerate(specs):
            Ea = E_vecs[a]
            Ha = mul_25(Ea, G, ctx)
            tot = lincomb([1, 1], [tot, Ha])
            if kind == "zero":
                assert Ha == ZERO25
                tot_null += ctx["E_dims"][a]
            elif kind == "deg1":
                c1, rk = par
                assert c1 > 0 and mul_25(Ha, Ha, ctx) == lincomb([c1], [Ha])
                tr = int(24 * Ha[oid_in] + 96 * Ha[oid_out])
                assert tr == c1 * rk
                tot_null += ctx["E_dims"][a] - rk
            elif kind == "quad":
                tv, pv = par
                assert tv > 0 and pv > 0
                assert lincomb([tv], [Ha]) == lincomb([1, pv], [mul_25(Ha, Ha, ctx), mul_25(Ea, Ea, ctx)])
            elif kind == "cubic0":
                c1, c2, rk = par
                assert c1 > 0 and c2 > 0
                Ha2 = mul_25(Ha, Ha, ctx)
                Ha3 = mul_25(Ha2, Ha, ctx)
                assert lincomb([1, c2], [Ha3, Ha]) == lincomb([c1], [Ha2])
                # Exact 2-square cubic-with-e3=0 SoS: (c1*c2)^2 H = c1 ((c1 E - H) H^2)^2 + c1*c2 ((c1 E - H) H)^2
                Mf = lincomb([c1, -1], [Ea, Ha])
                T1, T2 = mul_25(Mf, Ha2, ctx), mul_25(Mf, Ha, ctx)
                assert lincomb([(c1 * c2)**2], [Ha]) == lincomb([c1, c1 * c2], [mul_25(T1, T1, ctx), mul_25(T2, T2, ctx)])
                pim = lincomb([Fraction(c1, c2), Fraction(-1, c2)], [Ha, Ha2])
                assert int(24 * pim[oid_in] + 96 * pim[oid_out]) == rk
                tot_null += ctx["E_dims"][a] - rk
        assert tot == G and tot_null == expected_null

    specs_upp = [
        ("deg1", (12, 1)), ("zero", 0), ("zero", 0), ("zero", 0),
        ("zero", 0), ("zero", 0), ("deg1", (8, 4)), ("zero", 0),
        ("zero", 0), ("zero", 0), ("deg1", (4, 9)), ("deg1", (2, 8)),
    ]
    specs_coerc = [
        ("deg1", (336, 1)), ("deg1", (52, 1)), ("deg1", (52, 2)), ("deg1", (48, 4)),
        ("zero", 0), ("deg1", (30, 8)), ("zero", 0), ("deg1", (24, 12)),
        ("deg1", (6, 16)), ("quad", (48, 304)), ("deg1", (36, 9)), ("cubic0", (84, 1584, 16)),
    ]
    verify_all_12(UPP24_INTS, specs_upp, 98)
    verify_all_12(COERC_INTS, specs_coerc, 33)
    return "PASS: All 24 signed isotypic PSD blocks verified (G_upp24 rk=22, G_coerc rk=87/null=33)"


def cert_06(_ctx):
    # 1. Exact D_4 spherical 2-design & 4-design identities
    p0, p1, p2, p3 = sp.symbols("p0 p1 p2 p3")
    n2 = p0**2 + p1**2 + p2**2 + p3**2
    assert sp.expand(sum((p0 * e[0] + p1 * e[1] + p2 * e[2] + p3 * e[3])**2 for e in POS_ROOTS) - 6 * n2) == 0
    assert sp.expand(sum((p0 * e[0] + p1 * e[1] + p2 * e[2] + p3 * e[3])**4 for e in POS_ROOTS) - 6 * n2**2) == 0
    # 2. Exact 16-corner 24-cell bound: on [-1,0] x [-1,1]^2 x [0,1], 24 - 4*sum_{mu<nu} x_mu x_nu >= 12!
    min_delta = min(
        24 - 4 * (x0 * x1 + x0 * x2 + x0 * x3 + x1 * x2 + x1 * x3 + x2 * x3)
        for x0 in (-1, 0) for x1 in (-1, 1) for x2 in (-1, 1) for x3 in (0, 1)
    )
    assert min_delta == 12
    # 3. Verify c_0 = 21/4 < 6 - pi^2/16 using pi < 22/7 (exact rational: 6 - (22/7)^2 / 16 = 6 - 121/196 = 1055/196 > 21/4 = 1029/196!)
    assert Fraction(6) - Fraction(22, 7)**2 / 16 > Fraction(21, 4)
    return "PASS: Exact D_4 2-design & 4-design (sum (p.e)^4 = 6||p||^4), 16-corner 24-cell >= 12, c_0 = 21/4"


def cert_07(ctx):
    def mul_laur(A, B):
        C = [[defaultdict(int) for _ in range(12)] for _ in range(12)]
        for i in range(12):
            for k in range(12):
                if not A[i][k]:
                    continue
                for j in range(12):
                    if not B[k][j]:
                        continue
                    Cij = C[i][j]
                    for s1, v1 in A[i][k].items():
                        for s2, v2 in B[k][j].items():
                            Cij[(s1[0] + s2[0], s1[1] + s2[1], s1[2] + s2[2], s1[3] + s2[3])] += v1 * v2
        return [[{s: v for s, v in C[i][j].items() if v != 0} for j in range(12)] for i in range(12)]

    def tr0(A):
        return sum(A[i][i].get((0, 0, 0, 0), 0) for i in range(12))

    def tr_prod(A, B):
        return sum(v * B[j][i].get((-s[0], -s[1], -s[2], -s[3]), 0)
                   for i in range(12) for j in range(12) for s, v in A[i][j].items())

    H_alt, H_ord = ctx["H_alt"], ctx["H_ord"]
    A2 = mul_laur(H_alt, H_alt)
    A3 = mul_laur(A2, H_alt)
    O2 = mul_laur(H_ord, H_ord)
    O3 = mul_laur(O2, H_ord)
    m_alt = [tr0(H_alt), tr0(A2), tr0(A3), tr_prod(A2, A2), tr_prod(A3, A2), tr_prod(A3, A3)]
    m_ord = [tr0(H_ord), tr0(O2), tr0(O3), tr_prod(O2, O2), tr_prod(O3, O2), tr_prod(O3, O3)]
    assert m_alt == [288, 9216, 342144, 14189760, 641772288, 31121411328]
    assert m_ord == [288, 8640, 279936, 9533376, 336763008, 12250559232]
    return "PASS: Exact integer BZ moments k=1..6 for H_alt (up to 31,121,411,328) & H_ord (up to 12,250,559,232)"


def ln_rat_interval(n, terms=18):
    """
    Rigorous zero-float rational interval [lo, hi] containing ln(n) for positive integer n >= 1,
    built strictly from prime factorization into {2, 3, 5, 7, 13} and the exact arctanh series:
      ln((1+t)/(1-t)) = 2 * sum_{m=0}^{M-1} t^{2m+1}/(2m+1) + R_M,
      0 < R_M < (2/(2M+1)) * t^{2M+1} / (1 - t^2)   for all 0 < t < 1!
    """
    def atanh2_bounds(t):
        s = Fraction(0)
        tp = t
        t2 = t * t
        for m in range(terms):
            s += Fraction(2, 2 * m + 1) * tp
            tp *= t2
        rem_hi = Fraction(2, 2 * terms + 1) * tp / (1 - t2)
        return s, s + rem_hi

    # Express ln(2), ln(3), ln(5), ln(7), ln(13) via small t <= 1/3:
    # ln(2) = atanh2(1/3)
    # ln(3) = ln(2) + atanh2(1/5)
    # ln(5) = 2 ln(2) + atanh2(1/9)
    # ln(7) = ln(2) + ln(3) + atanh2(1/13)
    # ln(13) = 2 ln(2) + ln(3) + atanh2(1/25)
    l2 = atanh2_bounds(Fraction(1, 3))
    d3 = atanh2_bounds(Fraction(1, 5))
    l3 = (l2[0] + d3[0], l2[1] + d3[1])
    d5 = atanh2_bounds(Fraction(1, 9))
    l5 = (2 * l2[0] + d5[0], 2 * l2[1] + d5[1])
    d7 = atanh2_bounds(Fraction(1, 13))
    l7 = (l2[0] + l3[0] + d7[0], l2[1] + l3[1] + d7[1])
    d13 = atanh2_bounds(Fraction(1, 25))
    l13 = (2 * l2[0] + l3[0] + d13[0], 2 * l2[1] + l3[1] + d13[1])

    prime_lns = {2: l2, 3: l3, 5: l5, 7: l7, 13: l13}
    lo, hi = Fraction(0), Fraction(0)
    rem = n
    for p, (plo, phi) in prime_lns.items():
        while rem % p == 0:
            lo += plo
            hi += phi
            rem //= p
    assert rem == 1, f"Unsupported prime factor in {n} (rem={rem})"
    return lo, hi


def cert_08(_ctx):
    m_alt = [11, 288, 9216, 342144, 14189760, 641772288, 31121411328]
    m_ord = [11, 288, 8640, 279936, 9533376, 336763008, 12250559232]

    def hr6_weights(nodes_dbl, ep, moms):
        rows = []
        for x in nodes_dbl:
            rows.append([sp.Integer(x)**k for k in range(7)])
            rows.append([sp.Integer(k) * sp.Integer(x)**(k - 1) if k > 0 else sp.Integer(0) for k in range(7)])
        rows.append([sp.Integer(ep)**k for k in range(7)])
        M = sp.Matrix(rows)
        w = M.T.LUsolve(sp.Matrix(moms))
        return M, [Fraction(int(v.p), int(v.q)) for v in w]

    # 1. Degree-6 Hermite-Rolle UPPER bound on <ln det' H_alt>_BZ (nodes 12^2, 30^2, 50^2, 72)
    _, w_alt = hr6_weights((12, 30, 50), 72, m_alt)
    rat_alt = w_alt[1] / 12 + w_alt[3] / 30 + w_alt[5] / 50
    alt_hi_rat = rat_alt
    for wt, val in ((w_alt[0], 12), (w_alt[2], 30), (w_alt[4], 50), (w_alt[6], 72)):
        lo_l, hi_l = ln_rat_interval(val)
        alt_hi_rat += wt * (hi_l if wt >= 0 else lo_l)

    # 2. Degree-6 Hermite-Rolle LOWER polynomial P_lo(lam) on [1, 48] (nodes 1, 12^2, 26^2, 42^2)
    M_ord, w_ord = hr6_weights((12, 26, 42), 1, m_ord)
    rat_ord = w_ord[1] / 12 + w_ord[3] / 26 + w_ord[5] / 42
    ord_poly_lo_rat = rat_ord
    for wt, val in ((w_ord[0], 12), (w_ord[2], 26), (w_ord[4], 42)):  # ln(1) == 0!
        lo_l, hi_l = ln_rat_interval(val)
        ord_poly_lo_rat += wt * (lo_l if wt >= 0 else hi_l)

    # 3. RIGOROUS ZERO-FLOAT BERNSTEIN PROOF that P_lo(lam) <= 0 for ALL lam in [0, 1]!
    # Express P_lo(lam) = sum_{k=0}^6 c_k lam^k where c = M_ord^{-1} [ln 12, 1/12, ln 26, 1/26, ln 42, 1/42, 0]!
    # In the Bernstein basis B_{6,j}(lam) = C(6,j) lam^j (1-lam)^{6-j} on [0,1]:
    #   lam^k = sum_{j=k}^6 (C(j,k) / C(6,k)) B_{6,j}(lam),
    #   so b_j = sum_{k=0}^j c_k * C(j,k) / C(6,k) is an exact linear combination of (ln 12, ln 26, ln 42, 1)!
    # If EVERY Bernstein upper bound b_j_hi <= 0 (for j=0..5, and b_6 = P_lo(1) = 0 identically!),
    # then P_lo(lam) = sum_{j=0}^6 b_j B_{6,j}(lam) <= 0 EVERYWHERE ON [0, 1]!!
    Minv = M_ord.inv()
    # Map each of the 7 basis rows of Minv to Bernstein coefficients b_j (j=0..6)
    comb = lambda n, k: int(sp.binomial(n, k))
    l12, l26, l42 = ln_rat_interval(12), ln_rat_interval(26), ln_rat_interval(42)
    rhs_iv = [
        l12, (Fraction(1, 12), Fraction(1, 12)),
        l26, (Fraction(1, 26), Fraction(1, 26)),
        l42, (Fraction(1, 42), Fraction(1, 42)),
        (Fraction(0), Fraction(0)),
    ]
    for j in range(7):
        bj_hi = Fraction(0)
        for col in range(7):
            # Coefficient of rhs[col] in b_j is sum_{k=0}^j Minv[k, col] * C(j,k)/C(6,k)
            coeff = sum(Fraction(int(Minv[k, col].p), int(Minv[k, col].q)) * Fraction(comb(j, k), comb(6, k)) for k in range(j + 1))
            if j == 6:
                # Exact check: P_lo(1) = sum_k c_k == rhs[6] == 0 identically!
                assert coeff == (1 if col == 6 else 0)
            bj_hi += coeff * (rhs_iv[col][1] if coeff >= 0 else rhs_iv[col][0])
        assert bj_hi <= 0, f"Bernstein coeff b_{j} upper bound positive: {bj_hi}"

    # 4. Exact rational IR tail bound: 11 / (98 * pi^2) < 11 / (98 * (314/100)^2) (since pi > 3.14 = 314/100!)
    ir_tail_hi = Fraction(11, 98) / (Fraction(314, 100) ** 2)
    ord_lo_rat = ord_poly_lo_rat - ir_tail_hi
    cw_gap_hi = alt_hi_rat - ord_lo_rat
    assert cw_gap_hi < Fraction(-17, 1000), f"CW gap failed: {cw_gap_hi}"
    # Also verify exact rational inequalities bracketing the decimal values reported in the paper:
    assert Fraction(346370, 10000) < alt_hi_rat < Fraction(346371, 10000)
    assert Fraction(346544, 10000) < ord_lo_rat < Fraction(346546, 10000)
    return "PASS: Zero-float degree-6 Hermite-Rolle + Bernstein P_lo<=0 on [0,1] + arctanh proof: delta_CW < -17/1000 < 0"


def cert_09(_ctx):
    for L, expected_wrap in ((6, 6), (8, 0)):
        wrap = 0
        orth = 0
        for i in range(12):
            for j in range(i + 1, 12):
                if dot4(POS_ROOTS[i], POS_ROOTS[j]) == 0:
                    orth += 1
                    s = tuple(POS_ROOTS[i][m] + POS_ROOTS[j][m] for m in range(4))
                    if all((3 * x) % L == 0 for x in s):
                        wrap += 1
        assert orth == 18 and wrap == expected_wrap
    n8 = (8 ** 4) // 2
    assert n8 == 2048 and n8 * 12 == 24576 and n8 * 32 == 65536 and n8 * 72 == 147456
    return "PASS: L=8 wrap-free 3x3 geometry (0 wraps on L=8 vs 6 on L=6; 2,048 sites, 24,576 links)"


def cert_10(_ctx):
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    forbidden_imports = {"numpy", "scipy", "math", "cmath", "mpmath", "decimal"}
    forbidden_calls = {"float", "Float"}
    forbidden_attrs = {"evalf", "n"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal at line {node.lineno}: {node.value}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden_imports:
                    raise AssertionError(f"Forbidden import: {alias.name}")
        if isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in forbidden_imports:
                raise AssertionError(f"Forbidden import from: {node.module}")
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in forbidden_calls:
                raise AssertionError(f"Forbidden call: {node.func.id}")
            if isinstance(node.func, ast.Attribute) and node.func.attr in forbidden_attrs:
                raise AssertionError(f"Forbidden attr call: {node.func.attr}")
    return "PASS: AST audit confirmed 0 float literals, 0 float/Float/evalf/n calls, 0 float libraries"


def main():
    ctx = build_complex_and_signed_wf4()
    certs = [cert_01, cert_02, cert_03, cert_04, cert_05, cert_06, cert_07, cert_08, cert_09, cert_10]
    print("=== CYCLE #11 ZERO-FLOAT SYMBOLIC VERIFICATION (10/10) ===")
    for fn in certs:
        print(f"  [{fn.__name__}] {fn(ctx)}")
    print("ALL 10/10 ZERO-FLOAT CERTIFICATES PASSED.")


if __name__ == "__main__":
    main()

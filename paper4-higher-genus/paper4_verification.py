#!/usr/bin/env python3
"""
Independent verification for

  A. Rodado Amaris, "Hyperelliptic loci in higher genus: a general theory,
  the genus-three case, and two Platonic exceptions".

Every numbered computational claim of the paper is recomputed here from
scratch and checked with an assertion.  Exact arithmetic (fractions, and
exact arithmetic in Q(sqrt d)) is used wherever a statement is exact.

Usage:
    python3 paper4_verification.py            # everything (about 5 minutes)
    python3 paper4_verification.py --quick    # skip the 12-vertex census
    python3 paper4_verification.py --maps PATH/Paper5FiniteChecks.lean
                                              # also re-check the genus-2/3
                                              # multigraph census of Section 6

Requires Python 3.8+, numpy and networkx.
"""
import sys, math, re, itertools
from fractions import Fraction
from functools import lru_cache
from collections import Counter, deque

import numpy as np
import networkx as nx

QUICK = '--quick' in sys.argv
MAPS = None
if '--maps' in sys.argv:
    MAPS = sys.argv[sys.argv.index('--maps') + 1]

NCHECK = 0
def check(cond, msg):
    global NCHECK
    assert cond, 'FAILED: ' + msg
    NCHECK += 1
    print('  ok  ' + msg)

# ---------------------------------------------------------------------------
# 1. Vertices of Pbar(T) = {x >= 0 : A x = 1}  (a loop counts twice)
#    By Balinski's theorem (Paper 2, Thm 6.1 / Cor 6.2) the vertices are the
#    spanning subgraphs whose components are single non-loop edges, loops, or
#    odd cycles of length >= 3.  We enumerate those, and cross-check against a
#    brute-force basis enumeration on small cases.
# ---------------------------------------------------------------------------

def adjacency(n, E):
    A = [[] for _ in range(n)]
    for i, (u, v) in enumerate(E):
        if u == v:
            A[u].append((i, u))
        else:
            A[u].append((i, v)); A[v].append((i, u))
    return A

def odd_cycles(n, E):
    """All odd components that are not single edges: loops and simple odd
    cycles of length >= 3 (parallel edges give distinct cycles).
    Returns a list of (min vertex, vertex mask, frozenset of edge ids)."""
    A = adjacency(n, E)
    out = []
    for i, (u, v) in enumerate(E):
        if u == v:
            out.append((u, 1 << u, frozenset([i])))
    for s in range(n):
        found = set()
        def dfs(cur, vm, used, L):
            for (i, w) in A[cur]:
                if i in used or w == cur:
                    continue
                if w == s and L >= 2:
                    if (L + 1) % 2 == 1:
                        found.add(frozenset(used | {i}))
                    continue
                if w > s and not (vm >> w) & 1:
                    dfs(w, vm | (1 << w), used | {i}, L + 1)
        dfs(s, 1 << s, frozenset(), 0)
        for es in found:
            vm = 0
            for e in es:
                vm |= (1 << E[e][0]) | (1 << E[e][1])
            out.append((s, vm, es))
    return out

def vertex_list(n, E):
    """List of vertices as dicts edge-id -> Fraction, with (m, c, h)."""
    cyc = odd_cycles(n, E)
    bymin = [[] for _ in range(n)]
    for s, vm, es in cyc:
        bymin[s].append((vm, es))
    A = adjacency(n, E)
    res = []
    def rec(mask, x, m, c, h):
        if mask == 0:
            res.append((dict(x), m, c, h)); return
        v = (mask & -mask).bit_length() - 1
        rest = mask & ~(1 << v)
        for (i, w) in A[v]:
            if w != v and (rest >> w) & 1:
                x[i] = Fraction(1); rec(rest & ~(1 << w), x, m + 1, c, h); del x[i]
        for vm, es in bymin[v]:
            if vm & mask == vm:
                for e in es: x[e] = Fraction(1, 2)
                rec(mask & ~vm, x, m, c + 1, h + bin(vm).count('1'))
                for e in es: del x[e]
    rec((1 << n) - 1, {}, 0, 0, 0)
    return res

def patterns(n, E):
    """Counter of (m, c, h) over the vertices of Pbar(T), by a memoised DP."""
    cyc = odd_cycles(n, E)
    bymin = [[] for _ in range(n)]
    for s, vm, es in cyc:
        bymin[s].append(vm)
    nb = [[] for _ in range(n)]
    for (u, v) in E:
        if u != v:
            nb[u].append(v); nb[v].append(u)
    @lru_cache(None)
    def f(mask):
        if mask == 0:
            return (((0, 0, 0), 1),)
        v = (mask & -mask).bit_length() - 1
        rest = mask & ~(1 << v)
        out = Counter()
        for w in nb[v]:
            if (rest >> w) & 1:
                for (m, c, h), k in f(rest & ~(1 << w)):
                    out[(m + 1, c, h)] += k
        for vm in bymin[v]:
            if vm & mask == vm:
                hh = bin(vm).count('1')
                for (m, c, h), k in f(mask & ~vm):
                    out[(m, c + 1, h + hh)] += k
        return tuple(out.items())
    return Counter(dict(f((1 << n) - 1)))

def basis_vertices(n, E):
    """Brute force: all basic feasible solutions of A x = 1, x >= 0."""
    m = len(E); A = np.zeros((n, m))
    for i, (u, v) in enumerate(E):
        A[u, i] += 1; A[v, i] += 1
    r = np.linalg.matrix_rank(A); found = set()
    for S in itertools.combinations(range(m), r):
        B = A[:, S]
        if np.linalg.matrix_rank(B) < r:
            continue
        sol = np.linalg.lstsq(B, np.ones(n), rcond=None)[0]
        if np.abs(B @ sol - 1).max() > 1e-9 or sol.min() < -1e-9:
            continue
        x = np.zeros(m); x[list(S)] = sol
        found.add(tuple(np.round(2 * x).astype(int)))
    return found

def is_fpm(n, E, x):
    s = [Fraction(0)] * n
    for i, (u, v) in enumerate(E):
        s[u] += x.get(i, 0); s[v] += x.get(i, 0)
    return all(t == 1 for t in s)

def strict_hall(n, E):
    """True iff |N(I)| > |I| for every nonempty independent set I."""
    adj = [0] * n
    for (u, v) in E:
        adj[u] |= 1 << v; adj[v] |= 1 << u
    for I in range(1, 1 << n):
        N = 0; x = I; ok = True
        while x:
            b = (x & -x).bit_length() - 1; x &= x - 1
            if adj[b] & I:
                ok = False; break
            N |= adj[b]
        if ok and bin(N).count('1') <= bin(I).count('1'):
            return False, I, N
    return True, None, None

# ---------------------------------------------------------------------------
# 2. Triangulations as rotation systems; flips; canonical codes
# ---------------------------------------------------------------------------

def bipyramid_rot(k):
    """k-gonal bipyramid: rim 0..k-1, hubs k (top) and k+1 (bottom)."""
    rot = [None] * (k + 2)
    for i in range(k):
        rot[i] = [(i + 1) % k, k, (i - 1) % k, k + 1]
    rot[k] = list(range(k))
    rot[k + 1] = list(reversed(range(k)))
    return rot

def edges_of(rot):
    return [(u, v) for u in range(len(rot)) for v in rot[u] if u < v]

def check_rot(rot):
    n = len(rot)
    if sum(len(r) for r in rot) != 2 * (3 * n - 6):
        return False
    for u in range(n):
        for v in rot[u]:
            w = rot[v][(rot[v].index(u) - 1) % len(rot[v])]
            x = rot[w][(rot[w].index(v) - 1) % len(rot[w])]
            if x != u:
                return False
    return True

def code(rot, u, v):
    lab = {u: 0}; order = [u]; ref = {u: v}; out = []; i = 0
    while i < len(order):
        a = order[i]; r = rot[a]; s = r.index(ref[a]); d = len(r)
        for j in range(d):
            b = r[(s + j) % d]
            if b not in lab:
                lab[b] = len(order); order.append(b); ref[b] = a
            out.append(lab[b])
        out.append(-1); i += 1
    return tuple(out)

def canon(rot):
    best = min((len(rot[u]), len(rot[v])) for u in range(len(rot)) for v in rot[u])
    return (best,) + min(code(rot, u, v) for u in range(len(rot)) for v in rot[u]
                         if (len(rot[u]), len(rot[v])) == best)

def mirror(rot):
    return [list(reversed(r)) for r in rot]

def flip(rot, u, v):
    """Flip edge uv; returns (new rot, w, x) or None if the result is not simple."""
    du = len(rot[u])
    iu = rot[u].index(v)
    w = rot[u][(iu + 1) % du]; x = rot[u][(iu - 1) % du]
    if len(rot[u]) <= 3 or len(rot[v]) <= 3 or w == x or x in rot[w]:
        return None
    new = [list(r) for r in rot]
    new[u].remove(v); new[v].remove(u)
    def ins(z, a, b, nv):
        r = new[z]; d = len(r)
        for t in range(d):
            if (r[t], r[(t + 1) % d]) in ((a, b), (b, a)):
                r.insert(t + 1, nv); return
        raise RuntimeError
    ins(w, u, v, x); ins(x, u, v, w)
    return new, w, x

def all_simple_triangulations(n):
    start = bipyramid_rot(n - 2)
    seen = {canon(start): start}; q = deque([start])
    while q:
        r = q.popleft()
        for u in range(n):
            for v in r[u]:
                if u < v:
                    f = flip(r, u, v)
                    if f:
                        c = canon(f[0])
                        if c not in seen:
                            seen[c] = f[0]; q.append(f[0])
    return list(seen.values())

def automorphisms(rot):
    c = min(code(rot, u, v) for u in range(len(rot)) for v in rot[u])
    plus = sum(1 for u in range(len(rot)) for v in rot[u] if code(rot, u, v) == c)
    m = mirror(rot)
    minus = sum(1 for u in range(len(m)) for v in m[u] if code(m, u, v) == c)
    return plus, plus + minus

# ---------------------------------------------------------------------------
# 3. Exact arithmetic in Q(sqrt d)
# ---------------------------------------------------------------------------

class Qd:
    def __init__(s, a, b, d):
        s.a, s.b, s.d = Fraction(a), Fraction(b), d
    def __add__(s, o): o = s.lift(o); return Qd(s.a + o.a, s.b + o.b, s.d)
    def __sub__(s, o): o = s.lift(o); return Qd(s.a - o.a, s.b - o.b, s.d)
    def __mul__(s, o):
        o = s.lift(o)
        return Qd(s.a * o.a + s.d * s.b * o.b, s.a * o.b + s.b * o.a, s.d)
    def lift(s, o): return o if isinstance(o, Qd) else Qd(o, 0, s.d)
    def __eq__(s, o): o = s.lift(o); return s.a == o.a and s.b == o.b
    def sign(s):   # sign of a + b sqrt d
        a, b, d = s.a, s.b, s.d
        if b == 0: return (a > 0) - (a < 0)
        if a >= 0 and b >= 0: return 1
        if a <= 0 and b <= 0: return -1
        # opposite signs: compare a^2 with d b^2
        return (1 if a > 0 else -1) * (1 if a * a > d * b * b else -1)

# ---------------------------------------------------------------------------
print('Section 3. Uniform triangulations and Platonic exceptions')
sols = [g for g in range(2, 20001) if (6 * g) % (g + 1) == 0]
check(sols == [2, 5], '6g/(g+1) is an integer for 2<=g<=20000 only at g = 2, 5')
for n, d in ((6, 4), (12, 5)):
    T = all_simple_triangulations(n)
    reg = [t for t in T if all(len(r) == d for r in t)]
    check(len(reg) == 1, f'exactly one {d}-regular simple triangulation with {n} vertices')
    E = edges_of(reg[0])
    check(strict_hall(n, E)[0], f'the {d}-regular one is realizable (strict Hall)')
# equilateral closed forms: cosh l = cos(a)/(1-cos a), a = pi/d
s2 = Qd(0, 1, 2); s5 = Qd(0, 1, 5)
cos4 = Qd(0, Fraction(1, 2), 2)                 # cos(pi/4) = sqrt2/2
cos5 = Qd(Fraction(1, 4), Fraction(1, 4), 5)    # cos(pi/5) = (1+sqrt5)/4
check(cos4 == (Qd(1, 1, 2)) * (Qd(1, 0, 2) - cos4), 'octahedron: cosh l = 1+sqrt2 exactly')
check(cos5 == (Qd(2, 1, 5)) * (Qd(1, 0, 5) - cos5), 'icosahedron: cosh l = 2+sqrt5 exactly')
for d, c in ((4, 1 + math.sqrt(2)), (5, 2 + math.sqrt(5))):
    a = math.pi / d
    check(abs(math.cos(a) / (1 - math.cos(a)) - c) < 1e-12, f'numerical check, degree {d}')

print('Section 4. Bipyramids')
def bipyr(g):
    n = 2 * g + 2; H1, H2 = 2 * g, 2 * g + 1
    E = [(i, (i + 1) % (2 * g)) for i in range(2 * g)] + [(H1, i) for i in range(2 * g)] \
        + [(H2, i) for i in range(2 * g)]
    return n, E
for g in range(2, 13):
    al = math.pi / (2 * g); x = 1 / math.tan(al / 2); y = 1 + 2 * math.cos(al)
    apex = math.acos((x * x - y) / (x * x - 1))
    base = math.acos(x * (y - 1) / math.sqrt((x * x - 1) * (y * y - 1)))
    ok = abs(apex - al) < 1e-12 and abs(base - math.pi / 4) < 1e-12
    u_hr = apex / 2; u_rr = (2 * base - apex) / 2
    ok &= abs(2 * u_hr - math.pi / (2 * g)) < 1e-12
    ok &= abs(2 * u_rr - (math.pi / 2 - math.pi / (2 * g))) < 1e-12
    ok &= u_hr > 0 and u_rr > 0
    ok &= abs(4 * g * (math.pi - apex - 2 * base) - 2 * math.pi * (g - 1)) < 1e-9
    check(ok, f'g={g}: triangle (l1,l1,l2) has angles pi/(2g), pi/4, pi/4; psi = prism values; area 2pi(g-1)')
# exact g=3
s3 = Qd(0, 1, 3); x = Qd(2, 1, 3); y = Qd(1, 1, 3)
check((x * x - y) * 2 == s3 * (x * x - 1), 'g=3 exact: cos(apex) = sqrt3/2')
lhs = (x * (y - 1)) * (x * (y - 1)) * 2; rhs = (x * x - 1) * (y * y - 1)
check(lhs == rhs and (x * (y - 1)).sign() > 0, 'g=3 exact: cos(base) = sqrt2/2')
for g in range(2, 9):
    n, E = bipyr(g)
    p = patterns(n, E)
    ok = sum(p.values()) == g * g * (g * g + 5) // 3 and p[(g + 1, 0, 0)] == 2 * g * g
    for h in range(6, 2 * g + 3, 2):
        ok &= p[((2 * g + 2 - h) // 2, 2, h)] == g * (h - 4) * (g - h // 2 + 2)
    ok &= set(p) == {(g + 1, 0, 0)} | {((2 * g + 2 - h) // 2, 2, h) for h in range(6, 2 * g + 3, 2)}
    check(ok, f'g={g}: |V(Pbar(T_g))| = {sum(p.values())} = g^2(g^2+5)/3 with the stated pattern counts')
    if g <= 3:
        vl = vertex_list(n, E)
        b = basis_vertices(n, E)
        check({tuple(int(2 * v[0].get(i, 0)) for i in range(len(E))) for v in vl} == b
              and all(is_fpm(n, E, v[0]) for v in vl),
              f'g={g}: combinatorial vertex list equals brute-force basis enumeration')

print('Section 7. Whitehead moves')
for g in range(2, 7):
    n, E = bipyr(g); H1, H2 = 2 * g, 2 * g + 1
    e = E.index((0, 1))
    vl = vertex_list(n, E)
    F = [v for v in vl if e not in v[0]]
    check(len(F) == g * (g + 1) * (g * g + g + 10) // 12,
          f'g={g}: rim facet x_e=0 has {len(F)} = g(g+1)(g^2+g+10)/12 vertices')
    E2 = [z for z in E if z != (0, 1)] + [(H1, H2)]
    vl2 = vertex_list(n, E2); enew = len(E2) - 1
    key = lambda v, EE: frozenset((tuple(sorted(EE[i])), val) for i, val in v[0].items())
    same = {key(v, E) for v in F} == {key(v, E2) for v in vl2 if enew not in v[0]}
    using = [v for v in vl2 if enew in v[0]]
    check(same and len(using) == 1 and using[0][0][enew] == 1,
          f'g={g}: rim-rim flip keeps the facet and adds exactly one vertex (e\' matched)')
for g, exp in ((3, (31, 2, 10, 43)), (4, (88, 3, 48, 139))):
    n, E = bipyr(g); H1 = 2 * g
    E2 = [z for z in E if z != (H1, 0)] + [(2 * g - 1, 1)]
    vl = vertex_list(n, E); vl2 = vertex_list(n, E2); e = E.index((H1, 0)); en = len(E2) - 1
    got = (sum(1 for v in vl if e not in v[0]), sum(1 for v in vl2 if v[0].get(en) == 1),
           sum(1 for v in vl2 if v[0].get(en) == Fraction(1, 2)), len(vl2))
    check(got == exp, f'g={g}: hub-rim flip: facet, matched, in cycles, total = {got}')

print('Section 8. Genus reduction')
def reducible_edges(rot):
    out = []
    for u in range(len(rot)):
        for v in rot[u]:
            if u < v and len(rot[u]) == 4 and len(rot[v]) == 4:
                pq = [w for w in rot[u] if w in rot[v]]
                if len(pq) != 2: continue
                a = [w for w in rot[u] if w not in (v, *pq)]
                b = [w for w in rot[v] if w not in (u, *pq)]
                if len(a) == 1 and len(b) == 1 and a[0] != b[0]:
                    out.append((u, v, pq[0], pq[1], a[0], b[0]))
    return out
def reduce_rot(rot, u, v, p, q, a, b):
    """Delete u, v and join a, b (the new edge goes where u resp. v sat)."""
    new = [list(r) for r in rot]
    ia = new[a].index(u); new[a][ia] = b
    ib = new[b].index(v); new[b][ib] = a
    new[p] = [w for w in new[p] if w not in (u, v)]
    new[q] = [w for w in new[q] if w not in (u, v)]
    keep = [z for z in range(len(rot)) if z not in (u, v)]
    m = {z: i for i, z in enumerate(keep)}
    return [[m[w] for w in new[z]] for z in keep], m
for g in range(3, 8):
    rot = bipyramid_rot(2 * g)
    R = [r for r in reducible_edges(rot) if (r[0], r[1]) == (1, 2)][0]
    red, m = reduce_rot(rot, *R)
    check(check_rot(red) and canon(red) == canon(bipyramid_rot(2 * g - 2)),
          f'g={g}: deleting r1,r2 and joining r0,r3 gives T_(g-1)')
for g in range(3, 7):
    n, E = bipyr(g); e = E.index((1, 2))
    k = sum(1 for v in vertex_list(n, E) if v[0].get(e) == 1)
    check(k == (g - 1) * g * ((g - 1) ** 2 + (g - 1) + 10) // 12,
          f'g={g}: {k} vertices with r1r2 matched = rim facet count of T_(g-1)')
# prism side (Proposition 8.3): glue two consecutive squares of the 2g-prism
for g in range(3, 8):
    k = 2 * g
    G = nx.Graph()
    for i in range(k):
        G.add_edge(('t', i), ('t', (i + 1) % k)); G.add_edge(('b', i), ('b', (i + 1) % k))
        G.add_edge(('t', i), ('b', i))
    H = nx.Graph()
    ident = lambda z: (z[0], 0) if z[1] == 2 else z
    for (a, b) in G.edges():
        if 1 in (a[1], b[1]): continue
        a2, b2 = ident(a), ident(b)
        if a2 != b2: H.add_edge(a2, b2)
    P = nx.circular_ladder_graph(k - 2)
    check(nx.is_isomorphic(H, P) and all(d == 3 for _, d in H.degree()),
          f'g={g}: gluing two consecutive squares of the {k}-prism gives the {k-2}-prism')
# transport example: T' = T_4 with (H1, r0) flipped
rot = bipyramid_rot(8)
f = flip(rot, 8, 0); Tp = f[0]
check({f[1], f[2]} == {1, 7}, 'hub-rim flip of (H1,r0) on T_4 creates the chord r7 r1')
R = sorted((r[0], r[1]) for r in reducible_edges(Tp) if r[0] < 8 and r[1] < 8 and 8 not in r[4:] and 9 not in r[4:])
check(R == [(2, 3), (3, 4), (4, 5), (5, 6)], f'reducible rim pairs of T\' = {R}')
nT = 10; ET = edges_of(Tp); e = ET.index((2, 3))
k = sum(1 for v in vertex_list(nT, ET) if v[0].get(e) == 1)
r23 = [r for r in reducible_edges(Tp) if (r[0], r[1]) == (2, 3)][0]
red, m = reduce_rot(Tp, *r23); Er = edges_of(red); enew = Er.index(tuple(sorted((m[r23[4]], m[r23[5]]))))
kk = sum(1 for v in vertex_list(8, Er) if enew not in v[0])
check(k == 29 and kk == 29, 'T\': 29 vertices with (2,3) matched, = vertices of Pbar(T\'_red) with x_ab = 0')
# commutation with flips whose triangles avoid u, v
def tri_vertices(rot, u, v):
    du = len(rot[u]); iu = rot[u].index(v)
    return {rot[u][(iu + 1) % du], rot[u][(iu - 1) % du]}
def comm_test(rot, R):
    u, v, p, q, a, b = R
    tested = 0
    for x in range(len(rot)):
        for y in rot[x]:
            if x >= y or {x, y} & {u, v}: continue
            if tri_vertices(rot, x, y) & {u, v}: continue
            f1 = flip(rot, x, y)
            if f1 is None: continue
            red1, m1 = reduce_rot(f1[0], u, v, p, q, a, b) if True else None
            red0, m0 = reduce_rot(rot, u, v, p, q, a, b)
            f2 = flip(red0, m0[x], m0[y])
            if f2 is None: return None
            if sorted(map(sorted, edges_of(red1))) != sorted(map(sorted, edges_of(f2[0]))):
                return None
            tested += 1
    return tested
for g in range(4, 8):
    rot = bipyramid_rot(2 * g)
    R = [r for r in reducible_edges(rot) if (r[0], r[1]) == (1, 2)][0]
    t = comm_test(rot, R)
    check(t is not None and t > 0, f'g={g}: reduction commutes with all {t} admissible flips away from u, v')

print('Sections 5-6. Census of simple triangulations')
known = {6: 2, 7: 5, 8: 14, 9: 50, 10: 233, 11: 1249, 12: 7595}
census = {}
for n in range(6, 11 if QUICK else 13):
    T = all_simple_triangulations(n)
    reps = {}
    for t in T:
        reps.setdefault(min(canon(t), canon(mirror(t))), t)
    check(len(reps) == known[n] and all(check_rot(t) for t in T),
          f'n={n}: {len(T)} oriented, {len(reps)} unoriented simple triangulations (known: {known[n]})')
    census[n] = (T, reps)
for n in [k for k in census if k % 2 == 0]:
    g = n // 2 - 1
    T, reps = census[n]
    full = {0} | set(range(6, n + 1, 2))
    stat = Counter(); cyc4 = 0; nonreal_only_pm = True; all_pm = True; eq = True
    for t in reps.values():
        E = edges_of(t); real = strict_hall(n, E)[0]; p = patterns(n, E)
        hs = {h for (_, _, h) in p}
        stat[real] += 1
        all_pm &= 0 in hs
        eq &= (real == (hs == full)) and (real == (n in hs))
        if not real: nonreal_only_pm &= hs == {0}
        if real and max(c for (_, c, _) in p) >= 4: cyc4 += 1
    check(eq, f'g={g}: realizable <=> h = 2g+2 occurs <=> all h in {{0,6,...,2g+2}} occur ({stat[True]} realizable, {stat[False]} not)')
    check(nonreal_only_pm, f'g={g}: every non-realizable one has only perfect-matching vertices')
    check(all_pm, f'g={g}: every simple triangulation with {n} vertices has a perfect matching')
    if g == 5:
        check(cyc4 == 5127, f'g=5: {cyc4} realizable ones have a vertex with four odd cycles')
# genus 3 automorphisms and symmetric members
T, reps = census[8]
auts = sorted((automorphisms(t)[1], sorted((len(r) for r in t), reverse=True)) for t in reps.values())
check(auts[-1][0] == auts[-2][0] == 24 and auts[-3][0] < 24 and
      {tuple(a[1]) for a in auts[-2:]} == {(6, 6, 4, 4, 4, 4, 4, 4), (6, 6, 6, 6, 3, 3, 3, 3)},
      'n=8: the largest |Aut| is 24, attained by the hexagonal bipyramid and the triakis tetrahedron')
check(automorphisms(bipyramid_rot(4)) == (24, 48) and automorphisms(bipyramid_rot(6)) == (12, 24),
      '|Aut+|, |Aut| = 24, 48 for the octahedron and 12, 24 for the hexagonal bipyramid')
tri_tet = [t for t in reps.values() if sorted(len(r) for r in t) == [3, 3, 3, 3, 6, 6, 6, 6]][0]
E = edges_of(tri_tet); ok, I, N = strict_hall(8, E)
p = patterns(8, E)
check(not ok and bin(I).count('1') == bin(N).count('1') == 4 and p == Counter({(4, 0, 0): 9}),
      'triakis tetrahedron: Hall-tight set of size 4, Pbar has exactly 9 vertices, all perfect matchings')
# icosahedron
ico = [t for t in census.get(12, ([], {}))[1].values() if all(len(r) == 5 for r in t)] if not QUICK else []
if ico:
    p = patterns(12, edges_of(ico[0]))
    check(sum(p.values()) == 2265 and p[(0, 4, 12)] == 10,
          'icosahedron: 2265 vertices, 10 of them four disjoint triangles')
# reductions and realizability
for n in [k for k in census if k >= 8 and k % 2 == 0]:
    T, reps = census[n]
    lifted_ok = True; down_fail = 0; nred = 0
    for t in reps.values():
        Rs = reducible_edges(t)
        nred += bool(Rs)
        rT = strict_hall(n, edges_of(t))[0]
        for R in Rs:
            u, v, p_, q_, a, b = R
            E = [(x, y) for (x, y) in edges_of(t) if u not in (x, y) and v not in (x, y)] + [(a, b)]
            keep = [z for z in range(n) if z not in (u, v)]; mm = {z: i for i, z in enumerate(keep)}
            E = [(mm[x], mm[y]) for x, y in E]
            rR = strict_hall(n - 2, E)[0]
            if rR and not rT: lifted_ok = False
            if rT and not rR: down_fail += 1
    check(lifted_ok, f'n={n}: T_red realizable => T realizable for every reducible edge ({nred} triangulations have one)')
    print(f'       (n={n}: {down_fail} reducible edges with T realizable but T_red not)')

# ---------------------------------------------------------------------------
if MAPS:
    print('Remark 5.7. Genus 2 and 3 multigraph census (maps of Paper 5)')
    txt = open(MAPS).read()
    maps = {6: [], 8: []}
    for mt in re.finditer(r'⟨(\d+), \[([^\]]*)\], \[([^\]]*)\], (true|false),', txt):
        n = int(mt.group(1))
        E = [tuple(map(int, q)) for q in re.findall(r'\((\d+), (\d+)\)', mt.group(2))]
        maps[n].append((E, mt.group(4) == 'true'))
    check(len(maps[6]) == 20 and len(maps[8]) == 862, '20 + 862 maps read')
    for n in (6, 8):
        tight_ok = True; simple_eq = True; real_pm = True; cnt = Counter()
        for E, real in maps[n]:
            ok, I, N = strict_hall(n, E)
            assert ok == real
            vl = vertex_list(n, E)
            hs = {v[3] for v in vl}
            loops = any(u == v for u, v in E)
            simple = not loops and len({tuple(sorted(e)) for e in E}) == len(E)
            if real:
                real_pm &= 0 in hs
                cnt[(loops, max(hs))] += 1
            elif vl:
                W = I | N
                for v in vl:
                    for i, val in v[0].items():
                        if val == Fraction(1, 2) and ((W >> E[i][0]) & 1 or (W >> E[i][1]) & 1):
                            tight_ok = False
            if simple:
                simple_eq &= real == (hs == ({0} | set(range(6, n + 1, 2))))
        check(tight_ok, f'n={n}: odd cycles of every vertex avoid I u N(I) for a Hall-tight I (Prop. 5.1)')
        check(real_pm, f'n={n}: every realizable map has a perfect matching')
        check(simple_eq, f'n={n}: for simple maps, realizable <=> full h-set')
        print(f'       (n={n}: realizable maps by (has loop, max h): {dict(sorted(cnt.items()))})')

print(f'\nALL {NCHECK} CHECKS PASSED')

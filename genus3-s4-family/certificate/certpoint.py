"""Pointwise certificate of Theorem 6.2: the Weierstrass-Delaunay type of X_lambda at lambda = lambda(t), for
t one of the 44 grid points of [P6] (Strebel-Delaunay paper), using its certified enclosure of d1(t).

In ball arithmetic (ball.py of [P6]): the five cells of the star of a flex w~ (1 triangle + 4 quadrilaterals
for lambda > 0, 3 triangles + 2 hexagons for lambda < 0), their cyclicity via the reflections in the
perpendicular bisectors of the pairing edges, the five Delaunay angles psi_e > 0, and the corner sum = 2 pi.

    python3 certpoint.py 0.6 0.65 ...     # t values as strings, one JSON line each
"""
import sys, math, json, glob, itertools
import os
HERE = os.path.dirname(os.path.abspath(__file__))
P6 = os.path.normpath(os.path.join(HERE, '..', '..', 'strebel-delaunay'))   # Paper 6 certified code
CERT = HERE
sys.path.insert(0, P6); sys.path.insert(0, CERT)
import numpy as np
from decimal import Decimal as Dec
from scipy.spatial import Delaunay
from scipy.optimize import brentq
from ball import Ball, mmul, minv, bsqrt, PI, real_part
from heun_cert import make_eq, monodromy
from geom_cert import mob_of, act, cosh_dist, angle, abs2
from ode import ident
import g3delaunay as G

def d1_record(t):
    for f in sorted(glob.glob(os.path.join(P6, 'final*/*')) + glob.glob(os.path.join(P6, 'small/*.jsonl'))):
        try:
            for l in open(f):
                if l.startswith('{'):
                    r = json.loads(l)
                    if r.get('t') == t and r.get('n', 2) == 2 and isinstance(r.get('d1'), list) and (r.get('ok') is True or (r.get('hp_ok') and r.get('cert_ok'))):   # uniformization certified
                        lo, hi = Dec(r['d1'][0]), Dec(r['d1'][1]); return lo, hi, f
        except Exception: pass
    raise KeyError(t)

def v1f(l): return -(2*l+5)*math.sqrt((2-l)/(l+1)**3)
def lam_ball(tb):
    target = tb*tb*tb - (tb*tb*tb).inv()
    l = brentq(lambda x: v1f(x) - target.m.real, -0.999999, 1.999999, xtol=1e-15)
    def V(x):
        xb = Ball(x); return (xb*2+5)*(-1)*bsqrt(real_part((Ball(2)-xb)/((xb+1)*(xb+1)*(xb+1))))
    d = 1e-12
    lo, hi = V(l-d), V(l+d)          # v1 increasing in lambda
    assert lo.re()[1] < target.re()[0] and hi.re()[0] > target.re()[1], (lo, hi, target)
    return Ball(l, d*1.0000001)
def wprime(lb):
    w = -lb/((lb-2)*(lb-2)*3)
    rec = (lb*2+5)/((Ball(2)-lb)*27)
    imc = bsqrt(real_part((lb+1)*(lb+1)*(lb+1)/(Ball(2)-lb)))*2/((Ball(2)-lb)*27)
    return (w-rec)*2/imc

def M2(X): return np.array([[X[i][j].m for j in range(2)] for i in range(2)], dtype=complex)
def fpin(X):
    A, B, C, D = X[0,0], X[0,1], X[1,0], X[1,1]
    return [r for r in np.roots([C, D-A, -B]) if abs(r) < 1][0]

def build(tstr):
    lo, hi, src = d1_record(tstr)
    tb = Ball(float(tstr), 1e-16)
    d1b = Ball(float((lo+hi)/2), float((hi-lo)/2) + 1e-17)
    lb = lam_ball(tb); wp = wprime(lb)
    E, v1 = make_eq(tb, 2, d1b)
    Ms = monodromy(E, v1.m)
    Ns = [mob_of(M) for M in Ms]
    # float normalisation matrix T (exact float entries) as in [P6]
    import delaunay_point as DP
    Nn_f = DP.normalise([[[Ball(x.m) for x in row] for row in N] for N in Ns])
    A = [M2(N) for N in Ns]; B = [M2(N) for N in Nn_f]
    Mx = []
    for Ai, Bi in zip(A, B):
        for i in range(2):
            for j in range(2):
                row = np.zeros(4, dtype=complex)
                for k in range(2): row[2*i+k] += Ai[k,j]; row[2*k+j] -= Bi[i,k]
                Mx.append(row)
    _, _, vh = np.linalg.svd(np.array(Mx)); T = vh[-1].conj().reshape(2, 2)
    Tb = [[Ball(complex(T[i,j])) for j in range(2)] for i in range(2)]; Ti = minv(Tb)
    gens = [mmul(mmul(Tb, N), Ti) for N in Ns]       # ball generators in the disc frame
    # lift of w': path avoiding v1
    wpm = wp.m.real
    path = [0.0, complex(wpm/2, 1.0), wpm] if wpm < v1.m.real else [0.0, wpm]
    Y = E.transport(ident(), path)
    Y = mmul(E.step(ident(), wpm, wp - Ball(wpm)), Y)     # last step onto the ball w'
    u = act(Tb, Y[0][1]/Y[0][0])
    return dict(t=tstr, lam=lb, wp=wp, gens=gens, u=u, src=src)

LET = [(i, s) for i in range(3) for s in (1, -1)]
def wmat(gens, w):
    M = [[Ball(1), Ball(0)], [Ball(0), Ball(1)]]
    for i, s in w: M = mmul(gens[i] if s == 1 else minv(gens[i]), M)
    return M
def float_words(B, uw, depth=6, R=0.995):
    """orbit points with a shortest word, float"""
    Bf = [M2(X) for X in B]; Bf = [X/np.sqrt(np.linalg.det(X)) for X in Bf]
    mats = {(): np.eye(2, dtype=complex)}; pts = {G.key2(uw): ((), uw)}; frontier = [()]
    for d in range(depth):
        new = []
        for w in frontier:
            for (i, s) in LET:
                M = (Bf[i] if s == 1 else np.linalg.inv(Bf[i])) @ mats[w]
                z = G.act(M, uw)
                if abs(z) < R and G.key2(z) not in pts:
                    w2 = w + ((i, s),); mats[w2] = M; pts[G.key2(z)] = (w2, z); new.append(w2)
        frontier = new
    return list(pts.values())

def representative_cells(P):
    """float Delaunay: cells at w~ = unions of triangles joined across psi~0 diagonals (words, cyclic order)"""
    Z = np.array([p[1] for p in P]); tri = Delaunay(np.c_[Z.real, Z.imag]); W = [p[0] for p in P]
    good = []
    for sx in tri.simplices:
        a, b, c = Z[sx]; ax, ay, bx, by, cx, cy = a.real, a.imag, b.real, b.imag, c.real, c.imag
        dd = 2*(ax*(by-cy)+bx*(cy-ay)+cx*(ay-by))
        ux = ((ax*ax+ay*ay)*(by-cy)+(bx*bx+by*by)*(cy-ay)+(cx*cx+cy*cy)*(ay-by))/dd
        uy = ((ax*ax+ay*ay)*(cx-bx)+(bx*bx+by*by)*(ax-cx)+(cx*cx+cy*cy)*(bx-ax))/dd
        if math.hypot(ux, uy) + math.hypot(ax-ux, ay-uy) < 0.999: good.append(tuple(int(v) for v in sx))
    def uc(sx, e):
        L, An = G.angles(*Z[list(sx)]); k = [x for x in range(3) if sx[x] not in e][0]
        return (An[(k+1)%3]+An[(k+2)%3]-An[k])/2
    edges = {}
    for sx in good:
        for e in itertools.combinations(sorted(sx), 2): edges.setdefault(e, []).append(sx)
    parent = {sx: sx for sx in good}
    def find(x):
        while parent[x] != x: parent[x] = parent[parent[x]]; x = parent[x]
        return x
    for e, ss in edges.items():
        if len(ss) == 2 and abs(sum(uc(x, e) for x in ss)) < 1e-6: parent[find(ss[0])] = find(ss[1])
    groups = {}
    for sx in good: groups.setdefault(find(sx), set()).update(sx)
    cells = [sorted(g) for g in groups.values() if 0 in g]
    out = []
    for c in cells:
        cen = np.mean(Z[c]); order = sorted(c, key=lambda k: np.angle(Z[k]-cen))
        out.append([W[k] for k in order])
    return out, Z

def certify(tstr, verbose=True):
    D = build(tstr); gens, u = D['gens'], D['u']
    P = float_words(gens, complex(u.m))
    assert G.key2(P[0][1]) == G.key2(complex(u.m))
    cellwords, Z = representative_cells(P)
    sizes = sorted(len(c) for c in cellwords)
    assert sizes in ([3, 4, 4, 4, 4], [3, 3, 3, 6, 6]), sizes
    quads = [c for c in cellwords if len(c) > 3]
    # ball positions of all vertices of the star cells
    pos = {}
    for c in cellwords:
        for w in c:
            if w not in pos: pos[w] = act(wmat(gens, w), u)
    # separation: distinct vertices have disjoint balls (cosh distance > 1 + margin)
    ws = list(pos); minch = min(cosh_dist(pos[a], pos[b]).re()[0] for a, b in itertools.combinations(ws, 2))
    assert minch > 1.001
    # order cells cyclically around w~ and compute corner angles at w~ and psi of the 5 edges at w~
    rad = lambda a, b: cosh_dist(pos[a], pos[b])
    def tri_data(a, b, c):  # angles at a, b, c from cosh of sides
        A, Bc, C = rad(b, c), rad(a, c), rad(a, b)
        return angle(A, Bc, C), angle(Bc, A, C), angle(C, A, Bc)
    e0 = ()
    corner_sum = Ball(0); psi = {}
    for c in cellwords:
        parts = [tuple(c)] if len(c) == 3 else [(c[0], c[k], c[k+1]) for k in range(1, len(c)-1)]   # fan, cyclic order
        for tri in parts:
            angs = tri_data(*tri)
            for k in range(3):
                if tri[k] == e0: corner_sum = corner_sum + angs[k]
            for k in range(3):
                e = tuple(sorted([tri[(k+1)%3], tri[(k+2)%3]], key=str))
                ucontrib = (angs[(k+1)%3] + angs[(k+2)%3] - angs[k]) * 0.5
                psi[e] = psi.get(e, Ball(0)) + ucontrib
    at_w = {e: v for e, v in psi.items() if e0 in e}
    real_edges = {e: v for e, v in at_w.items() if not v.contains0()}
    zero_edges = {e: v for e, v in at_w.items() if v.contains0()}
    # cyclicity of the non-triangular cells from symmetry:
    #  reflections R_p in the perpendicular bisector of each pairing edge p of the cell are symmetries of the
    #  orbit; if they permute the cell's vertices and generate a group transitive on them, the vertices are
    #  equidistant from the fixed point of that finite group (cyclic); for 4 vertices one R swapping two pairs suffices.
    def reflect_maker(Ap, Am):
        def Mz(z): return (z - Ap)/(Ball(1) - Ap.conj()*z)
        am = Mz(Am); rr = bsqrt(abs2(am)); rot = am/rr
        mid = rr/(Ball(1) + bsqrt(Ball(1) - rr*rr))
        def to(z): x = Mz(z)/rot; return (x - mid)/(Ball(1) - mid*x)
        def fro(y):
            x = (y + mid)/(Ball(1) + mid*y); x = x*rot; return (x + Ap)/(Ball(1) + Ap.conj()*x)
        return lambda z: fro(Ball(0) - to(z).conj())
    def close(z, w): return (Ball(1) + abs2(z - w)*2/((Ball(1)-abs2(z))*(Ball(1)-abs2(w)))).re()[1] < 1 + (minch-1)/4
    # pairing partner of w~: the real edge whose psi is not shared by another edge at w~ (one per vertex)
    uniq = [e for e, v in real_edges.items() if sum(1 for f, x in real_edges.items() if f != e and
            not (x.re()[1] < v.re()[0] or v.re()[1] < x.re()[0])) == 0]
    assert len(uniq) == 1, 'pairing edge not identified'
    pw = [x for x in uniq[0] if x != e0][0]
    for x in quads:
        for y in x:
            if y not in pos: pos[y] = act(wmat(gens, y), u)
    if pw not in pos: pos[pw] = act(wmat(gens, pw), u)
    sym_ok = []
    for q in quads:
        zs = {w: Z[[p[0] for p in P].index(w)] for w in q}
        prs = [(a, b) for a, b in itertools.permutations(q, 2) if close(act(wmat(gens, a), pos[pw]), pos[b])]
        prs = list({tuple(sorted(x, key=str)) for x in prs})
        perms = []
        for a, b in prs:
            R = reflect_maker(pos[a], pos[b]); perm = {}
            for v in q:
                img = [w for w in q if close(R(pos[v]), pos[w])]
                if len(img) != 1: perm = None; break
                perm[v] = img[0]
            if perm is None: sym_ok.append(False); break
            perms.append(perm)
        else:
            orbit = {q[0]}; changed = True
            while changed:
                changed = False
                for pm in perms:
                    for v in list(orbit):
                        if pm[v] not in orbit: orbit.add(pm[v]); changed = True
            ok = len(orbit) == len(q) or (len(q) == 4 and any(all(pm[v] != v for v in q) for pm in perms))
            sym_ok.append(ok)
    two_pi = PI * 2
    out = dict(t=tstr, lam=[D['lam'].m.real, D['lam'].r], src=D['src'].split('/')[-1],
               n_real_edges=len(real_edges), psi_min_over_2pi=min(v.re()[0] for v in real_edges.values())/(2*math.pi),
               psi=[[round(v.re()[0]/(2*math.pi), 6), round(v.re()[1]/(2*math.pi), 6)] for v in real_edges.values()],
               zero_edges=len(zero_edges), corner_sum_minus_2pi=[(corner_sum - two_pi).re()[0], (corner_sum - two_pi).re()[1]],
               cells=sizes, cyclic_by_symmetry=all(sym_ok), sep_cosh=minch)
    out['certified'] = bool(len(real_edges) == 5 and out['psi_min_over_2pi'] > 0 and all(sym_ok)
                            and out['corner_sum_minus_2pi'][0] < 0 < out['corner_sum_minus_2pi'][1]
                            and abs(out['corner_sum_minus_2pi'][1] - out['corner_sum_minus_2pi'][0]) < 1)
    return out

if __name__ == '__main__':
    for t in sys.argv[1:]:
        try: print(json.dumps(certify(t)), flush=True)
        except Exception as e:
            import traceback; traceback.print_exc(); print(json.dumps(dict(t=t, error=repr(e)[:300])), flush=True)

"""End t -> 1 (cone angle pi), Delaunay half: a_Del' < -m on [0.93, 1], so a_Del(t) >= m (1-t)
(a_Del(1) = 0 by the sixfold symmetry of Z_1).  Base point v = 1 (v1 -> 0 as t -> 1)."""
import json, sys, time, math
from ball import Ball, mmul, mtr, bsqrt
from heun_cert import make_eq, monodromy
from tjet import TJEquation, smonodromy, tim, tre, TM
from jet import Jet
from beta_jet import beta
BASE = 1.0

def Gpoint(t, d):
    E, v1 = make_eq(Ball(t), 2, Ball(d)); a, b, c = monodromy(E, v1.m, base=BASE)
    g = mtr(mmul(a, b)); return Ball(g.m.imag, g.r).re()

def root_d(t, d0):
    x0, x1 = d0, d0 * (1 + 1e-4) + 1e-9
    f0, f1 = sum(Gpoint(t, x0)) / 2, sum(Gpoint(t, x1)) / 2
    for _ in range(12):
        if f1 == f0: break
        x0, x1, f0 = x1, x1 - f1 * (x1 - x0) / (f1 - f0), f1
        f1 = sum(Gpoint(t, x1)) / 2
        if abs(x1 - x0) < 1e-15 * max(1, abs(x1)): break
    return x1

def box(ta, tb, da, db):
    o = dict(t=(ta, tb), d=(da, db)); T0 = time.time()
    pad = 1e-9 + 1e-3 * abs(db - da)
    dlo, dhi = min(da, db) - pad, max(da, db) + pad
    # G is monotone in t on the box (sign of G_t certified below): corner checks
    tB = Ball((ta + tb) / 2, (tb - ta) / 2 * (1 + 1e-12) + 1e-16)
    DB = Ball((dlo + dhi) / 2, (dhi - dlo) / 2 * (1 + 1e-12))
    E = TJEquation(tB, DB, 0.004, 0.05)
    a, b, c = smonodromy(E, E.pts[0].v.m, base=BASE)
    G = Jet.const(mtr(mmul(a, b)), 2); T = Jet.const(mtr(mmul(b, c)), 2)
    Gt, Gd = tim(G.d[0]), tim(G.d[1]); Tt, Td = tre(T.d[0]), tre(T.d[1])
    o['Gt'], o['Gd'] = Gt.re(), Gd.re()
    sg = 1 if o['Gt'][0] > 0 else (-1 if o['Gt'][1] < 0 else 0)
    # with G_d > 0: need G(t, dlo) < 0 < G(t, dhi) for all t; monotone in t with sign sg
    if sg < 0: g1, g2 = Gpoint(ta, dlo), Gpoint(tb, dhi)
    else: g1, g2 = Gpoint(tb, dlo), Gpoint(ta, dhi)
    o['G_corner'] = (g1, g2)
    dT = Tt - Td * (Gt / Gd)
    Tv = tre(T.v); lo, hi = Tv.re(); assert hi < -2
    dl = (-(dT * 3) / TM.of(bsqrt((Tv * Tv * 0.25 - 1).ball()))).re()
    ell = (6 * math.acosh(-hi / 2) * (1 - 1e-13), 6 * math.acosh(-lo / 2) * (1 + 1e-13))
    bj = beta(*ell)
    prods = [bj.d[i] * dl[j] for i in range(2) for j in range(2)]
    o['ell'] = ell; o['dell'] = dl; o['dbD'] = (min(prods) * (1 - 1e-12), max(prods) * (1 + 1e-12))
    o['ok'] = bool(sg != 0 and o['Gd'][0] > 0 and g1[1] < 0 and g2[0] > 0 and o['dbD'][0] > 0)
    o['time'] = time.time() - T0
    return o

if __name__ == '__main__':
    N = int(sys.argv[1]); lane, nl = int(sys.argv[2]), int(sys.argv[3])
    d093 = float(sys.argv[4])
    edges = [0.93 + 0.07 * k / N for k in range(N + 1)]
    # continuation of the root (float) along the edges
    ds = [root_d(0.93, d093)]
    for t in edges[1:]:
        ds.append(root_d(t, ds[-1] + (ds[-1] - ds[-2] if len(ds) > 1 else 0)))
    print(json.dumps(dict(edges=edges, ds=ds)), flush=True)
    for k in range(lane, N, nl):
        try: o = box(edges[k], edges[k + 1], ds[k], ds[k + 1])
        except Exception as e: o = dict(t=(edges[k], edges[k + 1]), ok=False, err=repr(e)[:300])
        o['k'] = k; print(json.dumps(o), flush=True)

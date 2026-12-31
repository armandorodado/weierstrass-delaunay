"""Window around t0 (cone angle pi), version with Taylor-model jets.  On each box T = [ta, tb]:
 Delaunay: D = [d_lo, d_hi]; G = Im tr(ab).  Certified: G_t < 0 and G_d > 0 on T x D (jets),
   G(ta, d_lo) < 0 and G(tb, d_hi) > 0 (point balls).  Then for every t in T,
   G(t, d_lo) <= G(ta, d_lo) < 0 < G(tb, d_hi) <= G(t, d_hi), so the unique root d1(t) of
   G(t, .) in D exists; by continuity from the certified endpoint t_L it is the uniformizing one.
   ell' = -3 T'/sqrt(T^2/4-1) with T' = T_t - T_d G_t/G_d over T x D;  b_Del' = beta'(ell) ell'.
 Strebel: s(t) in S for t in T (strebel_oct_box), Im J_s != 0 on T x S (jets); b_Str' over T x S.
 Claim: b_Str' > b_Del' on T."""
import json, sys, time, math
from ball import Ball, mmul, mtr
import numpy as np
import tjet, jstrebel as JS
from tjet import TJEquation, smonodromy, tim, tre, TM
from jet import Jet
from beta_jet import beta
from interval_proof import strebel_oct_box, psi_b_range
from window_proof import d1f
from heun_cert import make_eq, monodromy

def Gpoint(t, d):
    E, v1 = make_eq(Ball(t), 2, Ball(d)); a, b, c = monodromy(E, v1.m)
    return Ball(mtr(mmul(a, b)).m.imag, mtr(mmul(a, b)).r).re()

def root_d(t, d0):
    """float secant for the root of G(t, .) near d0"""
    x0, x1 = d0, d0 * (1 + 1e-6)
    f0, f1 = sum(Gpoint(t, x0)) / 2, sum(Gpoint(t, x1)) / 2
    for _ in range(8):
        if f1 == f0: break
        x0, x1, f0 = x1, x1 - f1 * (x1 - x0) / (f1 - f0), f1
        f1 = sum(Gpoint(t, x1)) / 2
        if abs(x1 - x0) < 1e-15: break
    return x1

def box(ta, tb):
    o = dict(t=(ta, tb)); T0 = time.time()
    da, db = root_d(ta, d1f(ta)), root_d(tb, d1f(tb))
    pad = 1e-9 + 1e-3 * abs(db - da)
    dlo, dhi = min(da, db) - pad, max(da, db) + pad
    g1, g2 = Gpoint(ta, dlo), Gpoint(tb, dhi)
    o['G_corner'] = (g1, g2); o['d_box'] = (dlo, dhi)
    tB = Ball((ta + tb) / 2, (tb - ta) / 2 * (1 + 1e-12) + 1e-16)
    DB = Ball((dlo + dhi) / 2, (dhi - dlo) / 2 * (1 + 1e-12))
    E = TJEquation(tB, DB, 0.004, 0.05)
    a, b, c = smonodromy(E, E.pts[0].v.m)
    G = Jet.const(mtr(mmul(a, b)), 2); T = Jet.const(mtr(mmul(b, c)), 2)
    Gt, Gd = tim(G.d[0]), tim(G.d[1]); Tt, Td = tre(T.d[0]), tre(T.d[1])
    o['Gt'], o['Gd'] = Gt.re(), Gd.re()
    dT = Tt - Td * (Gt / Gd)
    Tv = tre(T.v); lo, hi = Tv.re(); assert hi < -2
    from ball import bsqrt
    dl = (-(dT * 3) / TM.of(bsqrt((Tv * Tv * 0.25 - 1).ball()))).re()
    ell = (6 * math.acosh(-hi / 2) * (1 - 1e-13), 6 * math.acosh(-lo / 2) * (1 + 1e-13))
    bj = beta(*ell)
    prods = [bj.d[i] * dl[j] for i in range(2) for j in range(2)]
    o['ell'] = ell; o['dell'] = dl
    o['dbD'] = (min(prods) * (1 - 1e-12), max(prods) * (1 + 1e-12))
    o['del_oct'] = psi_b_range(*ell)[1] < math.pi / 2
    from strebel_box import root
    s1, s2 = root(ta), root(tb); sa, sb_ = min(s1, s2), max(s1, s2); spad = 0.02 * (sb_ - sa) + 1e-10
    sl, sh = sa - spad, sb_ + spad
    il, _ = JS.ImJ_range(sl, tB); ih, _ = JS.ImJ_range(sh, tB)
    sgnc = lambda iv: 1 if iv[0] > 0 else (-1 if iv[1] < 0 else 0)
    o['ImJ_signs'] = (sgnc(il), sgnc(ih))
    rs = JS.b_derivative_tm2(Ball((sl + sh) / 2, (sh - sl) / 2 * (1 + 1e-12)), tB)
    o['s_box'] = (sl, sh); o['dbS'] = rs['db']; o['ImJs'] = rs['ImJs']
    o['ok'] = bool(g1[1] < 0 and g2[0] > 0 and o['Gt'][1] < 0 and o['Gd'][0] > 0 and o['del_oct']
                   and o['ImJ_signs'][0] * o['ImJ_signs'][1] == -1 and rs['cond_ok']
                   and o['dbS'][0] > o['dbD'][1])
    o['time'] = time.time() - T0
    return o

if __name__ == '__main__':
    tL, tR, N = 0.5137, 0.5225, int(sys.argv[1])
    lane, nl = int(sys.argv[2]), int(sys.argv[3])
    edges = [tL + (tR - tL) * k / N for k in range(N + 1)]
    for k in range(lane, N, nl):
        try:
            o = box(edges[k], edges[k + 1])
        except Exception as e:
            o = dict(t=(edges[k], edges[k + 1]), ok=False, err=repr(e)[:300])
        o['k'] = k
        print(json.dumps(o), flush=True)

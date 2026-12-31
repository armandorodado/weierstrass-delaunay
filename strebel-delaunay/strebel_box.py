"""Certified enclosure of a_Str over a t-interval [tlo, thi] (all t in the interval at once)."""
import json, sys, math
from ball import Ball
import strebel_cert as S
from strebel_float import solve

def params(t):
    if t >= 0.8: return 4.0, 160
    return 0.5, 40

def root(t):
    kap, _ = params(t); eps = t ** 3
    rs = [r for r in solve(t, lo=-400 if t >= 0.8 else -20, hi=-0.5, kap=kap) if r[2]]
    return rs[0][0]

def sgn(b):
    lo, hi = b.im()
    return 1 if lo > 0 else (-1 if hi < 0 else 0)

def box(tlo, thi, slo_f=None, shi_f=None):
    kap, nsub = params(thi); S.KAP[0], S.NSUB[0] = kap, nsub
    tb = Ball((tlo + thi) / 2, (thi - tlo) / 2 * (1 + 1e-12) + 1e-16)
    eps = tb * tb * tb
    s1 = root(tlo) if slo_f is None else slo_f
    s2 = root(thi) if shi_f is None else shi_f
    a, b = min(s1, s2), max(s1, s2); pad = 0.5 * (b - a) + 1e-9 * abs(a)
    for _ in range(12):
        sl, sh = a - pad, b + pad
        Jl, _ = S.J(sl, eps); Jh, _ = S.J(sh, eps)
        if sgn(Jl) * sgn(Jh) == -1: break
        pad *= 2
    else:
        raise RuntimeError("no bracket over box")
    sb = Ball((sl + sh) / 2, (sh - sl) / 2)
    Jb, F = S.J(sb, eps)
    assert F.cond_ok
    se = S.bsqrt(eps)
    blo = se.re()[0] * Jb.inf() * (1 - 1e-15); bhi = se.re()[1] * Jb.sup() * (1 + 1e-15)
    return dict(t=(tlo, thi), s=(sl, sh), b=(blo, bhi), a=(0.5 - bhi, 0.5 - blo))

if __name__ == '__main__':
    import time
    T = time.time(); print(box(0.30, 0.305), time.time() - T)

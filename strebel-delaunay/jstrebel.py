"""Strebel side with jets: J(s, t) and its partials d/ds, d/dt enclosed over a box (s-ball x t-ball).
The integrand is the one of strebel_cert (same path, substitution and branch choices); each jet
component is analytic in x, and the Bernstein-ellipse error bound is applied to every component
with its own sup on the ellipse."""
import math, cmath
import numpy as np
import strebel_cert as S
from ball import Ball
from jet import Jet, jsqrt, jreal, comp

S.bsqrt = jsqrt          # csqrt and Integrand use the module-level names
S.real_part = jreal
NC = 3                   # value, d/ds, d/dt

def jintegrate(F, nsub=40, rho=2.2, ncover=48):
    tot = [Ball(0)] * NC
    for j in range(nsub):
        a, b = j / nsub, (j + 1) / nsub
        c, h = (a + b) / 2, (b - a) / 2
        side = 'left' if F.w_float(c).real < 0 else 'right'
        acc = Jet.const(Ball(0), NC - 1)
        for xb, wb in S.GN:
            acc = acc + F(Ball(c) + xb * h, side) * wb
        acc = acc * h
        pts = [c + h * (rho * cmath.exp(1j * phi) + cmath.exp(-1j * phi) / rho) / 2
               for phi in np.linspace(0, 2 * math.pi, ncover + 1)]
        M = [0.0] * NC
        for p, q in zip(pts[:-1], pts[1:]):
            cen = (p + q) / 2; rad = abs(q - p) / 2 * 1.0000001
            val = F(Ball(cen, rad), side)
            M = [max(M[i], comp(val, i).sup()) for i in range(NC)]
        a_ax, b_ax = h * (rho + 1 / rho) / 2, h * (rho - 1 / rho) / 2
        nx, ny = 10, 5
        for ix in range(nx):
            for iy in range(ny):
                cx = c - a_ax + (2 * ix + 1) * a_ax / nx; cy = -b_ax + (2 * iy + 1) * b_ax / ny
                rr = math.hypot(a_ax / nx, b_ax / ny) * 1.0000001
                F(Ball(complex(cx, cy), rr), side)
        for i in range(NC):
            err = h * 64 / 15 * M[i] * rho ** (-2 * S.NG) / (rho * rho - 1) * (1 + 1e-12)
            ci = comp(acc, i)
            tot[i] = tot[i] + Ball(ci.m, ci.r + err)
    return tot

def J_jet(sb, tb, kap, nsub):
    sJ = Jet.var(sb, 0, 2); tJ = Jet.var(tb, 1, 2)
    eps = tJ * tJ * tJ
    F = S.Integrand(sJ, eps, kap=kap)
    return jintegrate(F, nsub=nsub), F, eps

def b_derivative(sb, tb, kap, nsub):
    """Enclosure of db_Str/dt over the box, given that the root curve s(t) stays in sb for t in tb.
    b = sqrt(eps) |J| = sqrt(eps) sgn(Re J) Re J on the root curve, Im J = 0."""
    (Jv, Js, Jt), F, eps = J_jet(sb, tb, kap, nsub)
    from ball import bsqrt
    ImJs = Ball(Js.m.imag, Js.r); ImJt = Ball(Jt.m.imag, Jt.r)
    ReJ = Ball(Jv.m.real, Jv.r); ReJs = Ball(Js.m.real, Js.r); ReJt = Ball(Jt.m.real, Jt.r)
    assert not ImJs.contains0(), "Im J_s may vanish"
    sgn = 1 if ReJ.re()[0] > 0 else (-1 if ReJ.re()[1] < 0 else 0); assert sgn != 0
    sp = -(ImJt / ImJs)                               # ds/dt on the root curve
    e = eps.v; se = bsqrt(e)
    tv = tb
    # d/dt [sqrt(eps)] = 3 t^2 / (2 sqrt(eps))
    dse = tv * tv * 3 / (se * 2)
    db = (dse * ReJ + se * (ReJs * sp + ReJt)) * sgn
    return dict(db=db.re(), sp=sp.re(), ImJs=ImJs.re(), ReJ=ReJ.re(), cond_ok=F.cond_ok)


def J_jet_tm(sb, tb, kap, nsub):
    import tm
    from tm import TM
    tm.W[:] = [sb.r, tb.r]
    sJ = Jet(TM.param(sb.m.real, 0), [TM(Ball(1)), TM(Ball(0))])
    tJ = Jet(TM.param(tb.m.real, 1), [TM(Ball(0)), TM(Ball(1))])
    eps = tJ * tJ * tJ
    F = S.Integrand(sJ, eps, kap=kap)
    return jintegrate(F, nsub=nsub), F, eps

def b_derivative_tm(sb, tb, kap, nsub):
    (Jv, Js, Jt), F, eps = J_jet_tm(sb, tb, kap, nsub)
    from ball import bsqrt
    ImJs = Ball(Js.m.imag, Js.r); ImJt = Ball(Jt.m.imag, Jt.r)
    ReJ = Ball(Jv.m.real, Jv.r); ReJs = Ball(Js.m.real, Js.r); ReJt = Ball(Jt.m.real, Jt.r)
    assert not ImJs.contains0(), "Im J_s may vanish"
    sgn = 1 if ReJ.re()[0] > 0 else (-1 if ReJ.re()[1] < 0 else 0); assert sgn != 0
    sp = -(ImJt / ImJs)
    e = eps.v.ball(); se = bsqrt(e)
    dse = tb * tb * 3 / (se * 2)
    db = (dse * ReJ + se * (ReJs * sp + ReJt)) * sgn
    return dict(db=db.re(), sp=sp.re(), ImJs=ImJs.re(), ReJ=ReJ.re(), cond_ok=bool(F.cond_ok))


def jintegrate_tm(F, nsub=40, rho=2.2, ncover=48):
    """as jintegrate, but keeps Taylor models (quadrature error added to the remainder)."""
    from tm import TM
    tot = [TM(Ball(0)) for _ in range(NC)]
    for j in range(nsub):
        a, b = j / nsub, (j + 1) / nsub
        c, h = (a + b) / 2, (b - a) / 2
        side = 'left' if F.w_float(c).real < 0 else 'right'
        acc = Jet.const(Ball(0), NC - 1)
        for xb, wb in S.GN:
            acc = acc + F(Ball(c) + xb * h, side) * wb
        acc = acc * h
        pts = [c + h * (rho * cmath.exp(1j * phi) + cmath.exp(-1j * phi) / rho) / 2
               for phi in np.linspace(0, 2 * math.pi, ncover + 1)]
        M = [0.0] * NC
        for p, q in zip(pts[:-1], pts[1:]):
            cen = (p + q) / 2; rad = abs(q - p) / 2 * 1.0000001
            val = F(Ball(cen, rad), side)
            M = [max(M[i], comp(val, i).sup()) for i in range(NC)]
        a_ax, b_ax = h * (rho + 1 / rho) / 2, h * (rho - 1 / rho) / 2
        nx, ny = 10, 5
        for ix in range(nx):
            for iy in range(ny):
                cx = c - a_ax + (2 * ix + 1) * a_ax / nx; cy = -b_ax + (2 * iy + 1) * b_ax / ny
                rr = math.hypot(a_ax / nx, b_ax / ny) * 1.0000001
                F(Ball(complex(cx, cy), rr), side)
        for i in range(NC):
            err = h * 64 / 15 * M[i] * rho ** (-2 * S.NG) / (rho * rho - 1) * (1 + 1e-12)
            ci = TM.of(comp(acc, i))
            tot[i] = tot[i] + TM(ci.c0, ci.c, ci.rem + err)
    return tot

def _tmF(sb, tb, kap):
    import tm
    from tm import TM
    tm.W[:] = [sb.r, tb.r]
    sJ = Jet(TM.param(sb.m.real, 0), [TM(Ball(1)), TM(Ball(0))])
    tJ = Jet(TM.param(tb.m.real, 1), [TM(Ball(0)), TM(Ball(1))])
    eps = tJ * tJ * tJ
    return S.Integrand(sJ, eps, kap=kap), eps

def ImJ_range(s, tb, kap=0.5, nsub=40):
    """Im J at the point s over the t-box (Taylor model in t)."""
    F, eps = _tmF(Ball(s), tb, kap)
    from tjet import tim
    return tim(jintegrate_tm(F, nsub)[0]).re(), F

def b_derivative_tm2(sb, tb, kap=0.5, nsub=40):
    from tjet import tim, tre
    from tm import TM, tsqrt
    F, eps = _tmF(sb, tb, kap)
    Jv, Js, Jt = jintegrate_tm(F, nsub)
    ImJs, ImJt = tim(Js), tim(Jt)
    ReJ, ReJs, ReJt = tre(Jv), tre(Js), tre(Jt)
    assert not ImJs.contains0()
    lo, hi = ReJ.re(); sgn = 1 if lo > 0 else (-1 if hi < 0 else 0); assert sgn != 0
    sp = -(ImJt / ImJs)
    e = eps.v; se = tsqrt(e)
    t = TM.param(tb.m.real, 1)
    dse = t * t * 3 / (se * 2)
    db = (dse * ReJ + se * (ReJs * sp + ReJt)) * sgn
    return dict(db=db.re(), sp=sp.re(), ImJs=ImJs.re(), cond_ok=bool(F.cond_ok))

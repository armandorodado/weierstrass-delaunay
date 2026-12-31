"""Delaunay side with jets in (t, d1): monodromy traces and their partials over a parameter box.
Truncation tails: value tail as in ode.py; tails of the partial derivatives by Cauchy's estimate in
the parameters, from the tail bound over a complex polydisc of radii (rt, rd) around the box,
on which the Heun equation is extended holomorphically (d3 = -d1/2 - i im)."""
import math
import ode
from ode import Equation, ident
from ball import Ball, mmul, mtr, bsqrt
from jet import Jet, comp
from heun_cert import monodromy

K = ode.K

def coeffs_n2(t, d1, holo=False):
    eps = t * t * t
    v1 = eps - eps.inv() if not isinstance(eps, Jet) else eps - eps.inv()
    k1 = Ball(0.375); k2 = Ball(0.375)
    im = (k1 + Ball(0.75) - Ball(4) / 9 + d1 * v1) * 0.25
    d2 = d1 * (-0.5) + im * Ball(1j)
    d3 = (d1 * (-0.5) - im * Ball(1j)) if holo else d2.conj()
    return [v1, Ball(2j), Ball(-2j)], [k1, k2, k2], [d1, d2, d3]

class JEquation(Equation):
    def __init__(self, tb, db, rt, rd):
        tJ = Jet.var(tb, 0, 2); dJ = Jet.var(db, 1, 2)
        pts, ks, ds = coeffs_n2(tJ, dJ)
        self.pts, self.ks, self.ds = pts, ks, ds
        self.sumd_zero = True
        tP = Ball(tb.m, tb.r + rt); dP = Ball(db.m, db.r + rd)
        p2, k2, d2 = coeffs_n2(tP, dP, holo=True)
        self.EP = Equation(p2, k2, d2); self.EP.sumd_zero = True
        self.rpar = (rt, rd)

    FRAC = 0.12
    def transport(self, Y, path, frac=None, record=False):
        return Equation.transport(self, Y, path, frac=self.FRAC if frac is None else frac, record=record)

    def step(self, Y, v0, h, disc=False):
        assert not disc
        dist = self.dist(v0); rho = 0.62 * dist
        hb = h if isinstance(h, Ball) else Ball(h)
        s = hb.sup(); q = s / rho
        assert q <= 0.55
        Sc = self.S_coeffs(v0, K)
        half = [c * (-0.5) for c in Sc]
        coeffs = [[row[:] for row in Y]]
        for n in range(K):
            inv = Ball(1) / Ball(n + 1); Yn = coeffs[n]
            r0 = [Yn[1][c] * inv for c in range(2)]
            r1 = []
            for c in range(2):
                acc = Ball(0)
                for j in range(n + 1):
                    acc = acc + half[j] * coeffs[n - j][0][c]
                r1.append(acc * inv)
            coeffs.append([r0, r1])
        def tail(E, rho_):
            q_ = s / rho_
            assert q_ < 0.95, q_
            Sb = E.Sbound(v0, rho_)
            tz = math.sqrt(2) * math.exp(1 + rho_ * rho_ * Sb / 2) * (1 + 1e-12) * q_ ** (K + 1) / (1 - q_) * (1 + 1e-12)
            dsc = (1.0, rho_)
            return [[tz * dsc[j] / dsc[i] * (1 + 1e-12) for j in range(2)] for i in range(2)]
        tv = tail(self, rho)
        tP = tail(self.EP, 0.62 * self.EP.dist(v0))
        out = [[None, None], [None, None]]
        for i in range(2):
            for c in range(2):
                acc = coeffs[K][i][c]
                for n in range(K - 1, -1, -1):
                    acc = acc * hb + coeffs[n][i][c]
                acc = Jet.const(acc, 2)
                v = Ball(acc.v.m, acc.v.r + tv[i][c])
                d = [Ball(acc.d[k].m, acc.d[k].r + tP[i][c] / self.rpar[k]) for k in range(2)]
                out[i][c] = Jet(v, d)
        return out

def traces(tb, db, rt=None, rd=None, base=0.0):
    rt = rt if rt is not None else 0.02
    rd = rd if rd is not None else 0.02 * max(abs(db.m), 1e-3)
    E = JEquation(tb, db, rt, rd)
    a, b, c = monodromy(E, comp(E.pts[0], 0).m, base=base)
    return Jet.const(mtr(mmul(a, b)), 2), Jet.const(mtr(mmul(b, c)), 2)

def ImB(b): return Ball(b.m.imag, b.r)
def ReB(b): return Ball(b.m.real, b.r)

def dell_dt(tb, db, **kw):
    """Enclosure of d ell/dt over the box, assuming the root curve stays in db (checked separately)."""
    G, T = traces(tb, db, **kw)
    Gt, Gd = ImB(G.d[0]), ImB(G.d[1])
    assert not Gd.contains0(), ("G_d may vanish", Gd)
    Tt, Td = ReB(T.d[0]), ReB(T.d[1])
    dT = Tt - Td * (Gt / Gd)
    Tv = ReB(T.v)
    lo, hi = Tv.re(); assert hi < -2
    den = bsqrt(Tv * Tv * 0.25 - 1)
    dl = -(dT * 3) / den
    ell = (6 * math.acosh(-hi / 2) * (1 - 1e-13), 6 * math.acosh(-lo / 2) * (1 + 1e-13))
    return dict(dl=dl.re(), ell=ell, Gd=Gd.re(), G=ImB(G.v).re(), dT=dT.re())

def G_value(tb, d):
    """Im tr(ab) over t in tb at the point d1 = d (plain ball evaluation)."""
    from heun_cert import make_eq
    E, v1 = make_eq(tb, 2, Ball(d))
    a, b, c = monodromy(E, v1.m)
    return ImB(mtr(mmul(a, b))).re()

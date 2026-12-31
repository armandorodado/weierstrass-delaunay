"""Jets over Taylor models: d/dt and d/dd1 of the monodromy traces over a (t, d1) box without
wrapping of the parameter box."""
import math
import tm
from tm import TM
from ball import Ball, mmul, mtr, bsqrt
from jet import Jet
import djet
from djet import coeffs_n2, JEquation
from ode import Equation, _addrad
from heun_cert import monodromy, make_eq

def tjet_params(tb, db):
    tm.W[:] = [tb.r, db.r]
    tJ = Jet(TM.param(tb.m.real, 0), [TM(Ball(1)), TM(Ball(0))])
    dJ = Jet(TM.param(db.m.real, 1), [TM(Ball(0)), TM(Ball(1))])
    return tJ, dJ

class TJEquation(JEquation):
    def __init__(self, tb, db, rt, rd):
        tJ, dJ = tjet_params(tb, db)
        self.pts, self.ks, self.ds = coeffs_n2(tJ, dJ)
        self.sumd_zero = True
        tP = Ball(tb.m, tb.r + rt); dP = Ball(db.m, db.r + rd)
        p2, k2, d2 = coeffs_n2(tP, dP, holo=True)
        self.EP = Equation(p2, k2, d2); self.EP.sumd_zero = True
        self.rpar = (rt, rd)

    def step(self, Y, v0, h, disc=False):
        out = JEquation.step(self, Y, v0, h)   # computes with jets; tails were added via Ball(...) there
        return out

def _patch_jstep():
    """Make JEquation.step add tails without destroying Taylor-model structure."""
    import inspect
    src = inspect.getsource(JEquation.step)
    src = src.replace("v = Ball(acc.v.m, acc.v.r + tv[i][c])", "v = _addrad(acc.v, tv[i][c])")
    src = src.replace("d = [Ball(acc.d[k].m, acc.d[k].r + tP[i][c] / self.rpar[k]) for k in range(2)]",
                      "d = [_addrad(acc.d[k], tP[i][c] / self.rpar[k]) for k in range(2)]")
    src = "\n".join(l[4:] for l in src.splitlines())
    ns = dict(djet.__dict__); ns['_addrad'] = _addrad
    exec(src, ns)
    TJEquation.step = ns['step']
_patch_jstep()

def tim(x): x = TM.of(x); return TM(Ball(x.c0.m.imag, x.c0.r), [Ball(c.m.imag, c.r) for c in x.c], x.rem)
def tre(x): x = TM.of(x); return TM(Ball(x.c0.m.real, x.c0.r), [Ball(c.m.real, c.r) for c in x.c], x.rem)

def dell_dt(tb, db, rt=0.004, rd=0.05):
    E = TJEquation(tb, db, rt, rd)
    v1m = E.pts[0].v.m
    a, b, c = monodromy(E, v1m)
    G = Jet.const(mtr(mmul(a, b)), 2); T = Jet.const(mtr(mmul(b, c)), 2)
    Gt, Gd = tim(G.d[0]), tim(G.d[1]); Tt, Td = tre(T.d[0]), tre(T.d[1])
    Gdb = Gd.ball()
    assert not Gdb.contains0(), ("G_d may vanish", Gdb)
    dT = Tt - Td * (Gt / Gd)
    Tv = tre(T.v)
    lo, hi = Tv.re(); assert hi < -2
    den = (Tv * Tv * 0.25 - 1)
    dl = -(dT * 3) / TM.of(bsqrt(den.ball()))
    ell = (6 * math.acosh(-hi / 2) * (1 - 1e-13), 6 * math.acosh(-lo / 2) * (1 + 1e-13))
    return dict(dl=dl.re(), ell=ell, Gd=Gdb.re(), dT=dT.re(), dT_tm=repr(dT), T_tm=repr(Tv), G_tm=repr(tim(G.v)))

def G_value(tb, d):
    """Im tr(ab) over t in tb at d1 = d, with a Taylor model in t."""
    tm.W[:] = [tb.r, 0.0]
    t = TM.param(tb.m.real, 0)
    E, v1 = make_eq(t, 2, Ball(d))
    a, b, c = monodromy(E, v1.m)
    return tim(mtr(mmul(a, b))).re()

# ---- scaled transport: Z = D(v) Y D(v0)^{-1}, D = diag(1, sigma(v)), sigma = 0.5/dist(v); at the
# base point the scaling is the same for every loop, so traces of products are unchanged.
def _sig(eq, v):
    # a power of two near 1/(2 dist): the scalings 1/s and s'/s below are then exact
    return 2.0 ** round(math.log2(0.5 / max(eq.dist(v), 1e-300)))

def scaled_transport(eq, path, frac=0.12):
    from ode import ident
    Z = ident(); v = path[0]; s_cur = _sig(eq, v)
    for a, b in zip(path[:-1], path[1:]):
        v = a
        while True:
            rem = b - v
            if abs(rem) == 0: break
            smax = frac * eq.dist(v)
            v_next = b if abs(rem) <= smax else v + rem / abs(rem) * smax
            if v_next == v: break
            h = Ball(v_next) - Ball(v)
            P = eq.step(ident(), v, h)
            s_next = _sig(eq, v_next) if v_next != path[-1] else _sig(eq, path[0])
            Ps = [[P[0][0], P[0][1] * (1.0 / s_cur)], [P[1][0] * s_next, P[1][1] * (s_next / s_cur)]]
            Z = mmul(Ps, Z)
            v = v_next; s_cur = s_next
            if v == b: break
    return Z

def smonodromy(eq, v1mid, base=0.0, frac=0.12):
    from heun_cert import loop_path
    sing = [v1mid, 2j, -2j]; Ms = []
    for p in sing:
        others = [q for q in sing if q != p]
        r = 0.35 * min(abs(p - base), min(abs(p - q) for q in others))
        Ms.append(scaled_transport(eq, loop_path(base, p, r), frac))
    return Ms

def dell_dt_s(tb, db, rt=0.004, rd=0.05, frac=0.12):
    E = TJEquation(tb, db, rt, rd)
    a, b, c = smonodromy(E, E.pts[0].v.m, frac=frac)
    G = Jet.const(mtr(mmul(a, b)), 2); T = Jet.const(mtr(mmul(b, c)), 2)
    Gt, Gd = tim(G.d[0]), tim(G.d[1]); Tt, Td = tre(T.d[0]), tre(T.d[1])
    Gdb = Gd.ball(); assert not Gdb.contains0(), ("G_d may vanish", Gdb)
    dT = Tt - Td * (Gt / Gd)
    Tv = tre(T.v); lo, hi = Tv.re(); assert hi < -2
    dl = -(dT * 3) / TM.of(bsqrt((Tv * Tv * 0.25 - 1).ball()))
    return dict(dl=dl.re(), Gd=Gdb.re(), dT=dT.re(), dT_tm=repr(dT), T_tm=repr(Tv), G_tm=repr(tim(G.v)))

def G_value_s(tb, d, frac=0.12):
    tm.W[:] = [tb.r, 0.0]
    t = TM.param(tb.m.real, 0)
    E, v1 = make_eq(t, 2, Ball(d))
    a, b, c = smonodromy(E, v1.m, frac=frac)
    return tim(mtr(mmul(a, b))).re()

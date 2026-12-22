"""Uniformization certificate for the (2,2,3,n) quotient structure.
Checks |u| < 1 on closed curves and winding numbers (argument principle) as explained in the paper."""
import math, cmath
from ball import Ball, mmul, minv
from ode import ident, polygon
from geom_cert import mob_of, fixed_points, abs2, Disk, invariant_circle

FRAC = 0.12

def trace_path(eq, path):
    Y, rec = eq.transport(ident(), path, record=True, frac=FRAC)
    return Y, rec

def arg_increment(F0, F1, Fd):
    """Rigorous-safe arg increment between endpoint values F0, F1, given the enclosure Fd of F
    over the step disc.  Requires Fd inside a sector of half-angle < pi/4."""
    if not (Fd.r < abs(Fd.m) * math.sin(math.pi / 4)):
        raise ValueError("winding: enclosure too wide or contains 0 (%r)" % Fd)
    d = cmath.phase(F1.m) - cmath.phase(F0.m)
    d = (d + math.pi) % (2 * math.pi) - math.pi
    err = 0.0
    for F in (F0, F1):
        err += math.asin(min(1.0, F.r / abs(F.m))) + 1e-14
    return d, err

def check_curve(rec, D, Ffun, ufun):
    """Along recorded steps: max sup|u|^2 over step discs, and winding of F (in turns) with error."""
    worst = 0.0; wind = 0.0; err = 0.0
    for (v, h, Yd, Y0, Yn) in rec:
        u = ufun(Yd)
        worst = max(worst, abs2(u).re()[1])
        d, e = arg_increment(Ffun(Y0), Ffun(Yn), Ffun(Yd))
        wind += d; err += e
    return worst, wind / (2 * math.pi), err / (2 * math.pi)

U0 = [0j]      # recentring point (a float), u' = (u - u0)/(1 - conj(u0) u)

def nd(D, Y):
    """u' = N/Dn with N, Dn linear combinations of the solutions y1, y2 (f = y2/y1)."""
    y1, y2 = Y[0][0], Y[0][1]
    if D.inside:   # u = (f - m)/R
        N, Dn = y2 - D.m * y1, D.R * y1
    else:
        N, Dn = D.R * y1, y2 - D.m * y1      # u = R/(f - m)
    u0 = Ball(U0[0])
    return N - u0 * Dn, Dn - u0.conj() * N

HP = [None]       # optional high-precision transporter: path -> float ball matrix
HPEQ = [None]     # optional high-precision Equation (odeD) used for recorded transports
L0 = [None]       # optional initial frame (float matrix, exact entries): solutions (y1,y2) <- (y1,y2) L0

def _toF(M):
    return [[Ball(M[i][j].m, M[i][j].r + 2e-16 * M[i][j].absm()) for j in range(2)] for i in range(2)]

def _L0F():
    return ident() if L0[0] is None else [[Ball(L0[0][i][j]) for j in range(2)] for i in range(2)]

def _L0D():
    import odeD, dball
    return odeD.ident() if L0[0] is None else [[dball.Ball(L0[0][i][j]) for j in range(2)] for i in range(2)]

def rec_transport(eq, path, start=None):
    """Transport from the base point along [0, start] (unrecorded) then along path (recorded)."""
    if HPEQ[0] is None:
        Y0 = _L0F() if start is None else eq.transport(_L0F(), [0.0, start])
        return eq.transport(Y0, path, record=True, frac=FRAC)
    import odeD
    E = HPEQ[0]
    Y0 = _L0D() if start is None else E.transport(_L0D(), [0.0, start])
    Y, rec = E.transport(Y0, path, record=True, frac=FRAC)
    return _toF(Y), [(v, h, _toF(Yd), _toF(Ya), _toF(Yb)) for (v, h, Yd, Ya, Yb) in rec]

def recentre(u):
    u0 = Ball(U0[0]); return (u - u0) / (Ball(1) - u0.conj() * u)

def set_centre(D):
    """u0 = midpoint of u at the base point (Y = I there)."""
    U0[0] = 0j
    N, Dn = nd(D, _L0F())
    U0[0] = (N / Dn).m

HPD = [None]      # optional high-precision transporter returning the Decimal-ball matrix

def local_fixed_points(eq, path):
    """Fixed points of the local monodromy (Moebius action on f, in the frame L0).
    With HPD set, computed in 34-digit ball arithmetic and only then rounded to double balls."""
    if HPD[0] is None:
        return fixed_points(mob_of(local_monodromy(eq, path)))
    import dball as DBm
    M = HPD[0](path)
    if L0[0] is not None:
        L = _L0D(); M = DBm.mmul(DBm.mmul(DBm.minv(L), M), L)
    X = mob_of(M)
    A, B, C, Dd = X[0][0], X[0][1], X[1][0], X[1][1]
    s = DBm.bsqrt((A - Dd) * (A - Dd) + B * C * 4)
    E = Dd - A
    q = (E + s) * (-0.5) if abs(E.m + s.m) >= abs(E.m - s.m) else (E - s) * (-0.5)
    r1 = (-B) / q if not q.contains0() else None
    r2 = q / C if not C.contains0() else None
    return tuple(None if r is None else DBm.to_float_ball(r) for r in (r1, r2))

def local_monodromy(eq, path):
    M = HP[0](path) if HP[0] is not None else eq.transport(ident(), path)
    if L0[0] is None: return M
    from ball import minv as _minv
    L = _L0F(); return mmul(mmul(_minv(L), M), L)

def certificate(eq, D, v1, n, r1, r2, rho_inf, m_small=48, m_big=96, verbose=True):
    res = {}
    set_centre(D)
    u_of = lambda Y: (lambda N, Dn: N / Dn)(*nd(D, Y))
    y1 = lambda Y: nd(D, Y)[1]          # the denominator of u (its zeros are the poles of u)
    # ---- region R boundary (upper half plane part)
    big = polygon(0, rho_inf, 0.0, m_big)                     # vertices at angles 2 pi k/m_big
    q = m_big // 4
    arc1 = big[0:q + 1]; arc2 = big[q:2 * q + 1]
    arc1[0] = rho_inf; arc1[-1] = 1j * rho_inf; arc2[0] = 1j * rho_inf; arc2[-1] = -rho_inf
    sm2 = polygon(2j, r2, math.pi / 2, m_small, turns=-1)     # clockwise around 2i from 2i + i r2
    sm2[0] = 2j + 1j * r2; sm2[-1] = sm2[0]
    sm1 = polygon(v1, r1, math.pi, m_small)                   # ccw from v1 - r1 ...
    h1 = m_small // 2
    up1 = [v1 + r1 * cmath.exp(1j * (math.pi - math.pi * k / h1)) for k in range(h1 + 1)]  # cw over the top
    up1[0] = v1 - r1; up1[-1] = v1 + r1
    loopR = [0.0] + arc1 + sm2 + arc2 + up1 + [0.0]
    # note: arc1 ends at i rho_inf, sm2 starts at 2i + i r2 (slit down), sm2 returns, arc2 starts at i rho_inf (slit up)
    YR, rec = rec_transport(eq, loopR)
    worst, w, e = check_curve(rec, D, y1, u_of)
    res['R'] = dict(sup_u2=worst, winding_y1=w, err=e)
    # ---- local discs: (point, exponent alpha, polygon start path)
    def local(p, alpha, r, approach_from):
        a = p + r * (approach_from - p) / abs(approach_from - p)
        th0 = cmath.phase(a - p)
        poly = polygon(p, r, th0, m_small); poly[0] = a; poly[-1] = a
        _, poly_rec = rec_transport(eq, poly, start=a)     # all steps of the closed polygon
        # local monodromy and its inside fixed point
        cands = [recentre(D.u(fp)) for fp in local_fixed_points(eq, [0.0, a] + poly + [0.0]) if fp is not None]
        c = [cc for cc in cands if abs2(cc).re()[1] < 1]
        assert len(c) == 1
        c = c[0]
        def g_den(Y):
            N, Dn = nd(D, Y); return Dn - c.conj() * N      # eigen-solution of the local monodromy
        def g(Y):
            N, Dn = nd(D, Y); return (N - c * Dn) / (Dn - c.conj() * N)
        worst = 0.0; wind = 0.0; err = 0.0
        for (v, h, Yd, Y0_, Yn) in poly_rec:
            worst = max(worst, abs2(g(Yd)).re()[1])
            d, ee = arg_increment(g_den(Y0_), g_den(Yn), g_den(Yd)); wind += d; err += ee
        return dict(sup_g2=worst, winding=wind / (2 * math.pi), expected=(1 - alpha) / 2, err=err / (2 * math.pi), steps=len(poly_rec))
    res['v1'] = local(v1, 1.0 / n, r1, 0.0)
    res['2i'] = local(2j, 0.5, r2, 0.0)
    # infinity: big polygon traversed ccw from rho_inf; expected winding (1+alpha)/2 = 2/3 for Dloc ~ v^{2/3}
    resinf = local_inf(eq, D, rho_inf, m_big, u_of)
    res['inf'] = resinf
    return res

def local_inf(eq, D, rho, m, u_of):
    poly = polygon(0, rho, 0.0, m); poly[0] = rho; poly[-1] = rho
    cands = [recentre(D.u(fp)) for fp in local_fixed_points(eq, [0.0, rho] + poly + [0.0]) if fp is not None]
    c = [cc for cc in cands if abs2(cc).re()[1] < 1]; assert len(c) == 1; c = c[0]
    _, poly_rec = rec_transport(eq, poly, start=rho)
    def g_den(Y):
        N, Dn = nd(D, Y); return Dn - c.conj() * N
    def g(Y):
        N, Dn = nd(D, Y); return (N - c * Dn) / (Dn - c.conj() * N)
    worst = 0.0; wind = 0.0; err = 0.0
    for (v, h, Yd, Y0_, Yn) in poly_rec:
        worst = max(worst, abs2(g(Yd)).re()[1])
        d, ee = arg_increment(g_den(Y0_), g_den(Yn), g_den(Yd)); wind += d; err += ee
    return dict(sup_g2=worst, winding=wind / (2 * math.pi), expected=2 / 3, err=err / (2 * math.pi), steps=len(poly_rec))

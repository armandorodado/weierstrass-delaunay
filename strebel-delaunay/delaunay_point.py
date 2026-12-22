import math, sys, time
from ball import Ball, mmul, minv, mtr, PI, hull
from heun_cert import make_eq, monodromy
from geom_cert import *

def im_tr_ab(t, n, d1):
    eq, v1 = make_eq(t, n, d1)
    a, b, c = monodromy(eq, v1.m)
    return mtr(mmul(a, b)).im()

def bracket(t, n, d1f, rel=2e-12):
    lo, hi = d1f * (1 - rel), d1f * (1 + rel)
    for _ in range(30):
        fl, fh = im_tr_ab(t, n, lo), im_tr_ab(t, n, hi)
        sl = 1 if fl[0] > 0 else (-1 if fl[1] < 0 else 0)
        sh = 1 if fh[0] > 0 else (-1 if fh[1] < 0 else 0)
        if sl * sh == -1: return lo, hi
        lo, hi = d1f - 2 * (d1f - lo), d1f + 2 * (hi - d1f)
    raise RuntimeError("no bracket")

BASE = [None]
def normalise(Ns):
    """Conjugate by a fixed point-Moebius T (float entries, exact) sending the approximate invariant
    circle to the unit circle and the approximate fixed point of a to 0.  Records T(base f=0)."""
    import numpy as np
    mid = lambda X: np.array([[X[i][j].m for j in range(2)] for i in range(2)])
    def fp(X):
        A, B, C, Dd = X[0, 0], X[0, 1], X[1, 0], X[1, 1]
        r = np.roots([C, Dd - A, -B]); return r
    pa, pc = fp(mid(Ns[0])), fp(mid(Ns[2]))
    m, rad2 = invariant_circle(tuple(Ball(x) for x in pa), tuple(Ball(x) for x in pc))
    m = m.m; R = math.sqrt(rad2.m.real)
    inside = abs(m) < R
    # u = (f-m)/R  or R/(f-m)
    U = np.array([[1, -m], [0, R]]) if inside else np.array([[0, R], [1, -m]])
    ua = [ (x - m) / R if inside else R / (x - m) for x in pa ]
    c = ua[0] if abs(ua[0]) < 1 else ua[1]
    V = np.array([[1, -c], [-np.conj(c), 1]])
    T = V @ U
    Tb = [[Ball(complex(T[i, j])) for j in range(2)] for i in range(2)]
    Ti = minv(Tb)
    BASE[0] = act(Tb, Ball(0.0))
    return [mmul(mmul(Tb, X), Ti) for X in Ns]

def geometry(t, n, d1ball):
    eq, v1 = make_eq(t, n, d1ball)
    Ms = monodromy(eq, v1.m)
    Na, Nb, Nc = [mob_of(M) for M in Ms]
    Na, Nb, Nc = normalise([Na, Nb, Nc])
    r = mmul(mmul(Na, Nb), Nc)
    m, rad2 = invariant_circle(fixed_points(Nb), fixed_points(Nc))
    D = Disk(m, rad2, base_f=Ball(0.0, 0.0) if False else BASE[0])
    def inside_fp(X):
        f1, f2 = fixed_points(X)
        for f in (f1, f2):
            if f is None: continue
            u = D.u(f)
            if abs2(u).re()[1] < 1: return u, f
        raise ValueError("no fixed point inside")
    uP0, P0 = inside_fp(Na)
    uO3, O3 = inside_fp(r)
    P1 = act(minv(r), P0); Q = act(Nc, P0)
    uP1, uQ = D.u(P1), D.u(Q)
    ch01, ch0q, ch1q = cosh_dist(uP0, uP1), cosh_dist(uP0, uQ), cosh_dist(uP1, uQ)
    B0 = angle(ch1q, ch01, ch0q); B1 = angle(ch0q, ch01, ch1q); C = angle(ch01, ch0q, ch1q)
    ch0o, ch1o = cosh_dist(uP0, uO3), cosh_dist(uP1, uO3)
    s0 = angle(ch1o, ch01, ch0o); s1 = angle(ch0o, ch01, ch1o); o = angle(ch01, ch0o, ch1o)
    theta = PI * 2 / n
    tot = B0 + s0 + C + B1 + s1
    A = s0 + s1                         # angle of the cluster triangle at P0 (two sector halves)
    psi_a = (A + B0 + B1 - C) * 0.5
    psi_b = B0 + C - B1
    return dict(orient_T1=orient(uP0, uP1, uQ), orient_sector=orient(uP0, uO3, uP1),
                angle_O3=o, cycle_sum=tot, theta=theta, a=psi_a / theta, b=psi_b / theta,
                tr_bc=mtr(mmul(Nb, Nc)), tr_r=mtr(r), base_inside=D.inside, d1=d1ball)

if __name__ == '__main__':
    t = Ball(float(sys.argv[1]), 0) ; n = int(sys.argv[2]); d1f = float(sys.argv[3])
    T = time.time()
    lo, hi = bracket(t, n, d1f)
    g = geometry(t, n, Ball((lo + hi) / 2, (hi - lo) / 2))
    for k, v in g.items(): print(k, v)
    print('time', time.time() - T)

def geometry_traces(t, n, d1ball):
    """Side lengths from traces: for conjugate elliptics X, X' = gXg^{-1} (rotation phi about p, p'),
    tr(X X')/2 = cos^2(phi/2) - sin^2(phi/2) cosh d(p,p').  Angles by the hyperbolic law of cosines.
    Orientation (a sign) from coarse disk coordinates."""
    from geom_cert import angle, real_part
    eq, v1 = make_eq(t, n, d1ball)
    Ms = monodromy(eq, v1.m)
    Na, Nb, Nc = normalise([mob_of(M) for M in Ms])
    r = mmul(mmul(Na, Nb), Nc); ri = minv(r); ci = minv(Nc)
    X0 = Na                                   # rotation about P0
    X1 = mmul(mmul(ri, Na), r)                # rotation about r^{-1} P0 = P1
    XQ = mmul(mmul(Nc, Na), ci)               # rotation about c P0 = Q
    c2 = real_part(mtr(Na) * mtr(Na) * 0.25)  # cos^2(phi/2)
    s2 = Ball(1) - c2
    def chd(X, Y):
        return real_part((c2 - mtr(mmul(X, Y)) * 0.5) / s2)
    ch01, ch0q, ch1q = chd(X0, X1), chd(X0, XQ), chd(X1, XQ)
    B0 = angle(ch1q, ch01, ch0q); B1 = angle(ch0q, ch01, ch1q); C = angle(ch01, ch0q, ch1q)
    A = angle(ch01, ch01, ch01)               # equilateral cluster triangle, side d(P0,P1)
    theta = PI * 2 / n
    psi_a = (A + B0 + B1 - C) * 0.5
    psi_b = B0 + C - B1
    # coarse orientation from coordinates
    g = geometry(t, n, d1ball)
    return dict(orient_T1=g['orient_T1'], orient_sector=g['orient_sector'], cycle_sum=A + B0 + B1 + C,
                theta=theta, a=psi_a / theta, b=psi_b / theta, ch=(ch01, ch0q, ch1q), tr_bc=mtr(mmul(Nb, Nc)))

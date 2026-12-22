"""High-precision Delaunay certificate pipeline for the D3 family (quotient Heun equation)."""
import math, json, sys, time
from decimal import Decimal as Dec
import dball as D
from dball import Ball, mmul, mtr, minv, to_float_ball
from heun_certD import make_eq, monodromy
import ball as FB
from geom_cert import angle, real_part as freal, mob_of as fmob
from delaunay_point import normalise as fnormalise, geometry as fgeometry
from run_point import delaunay_cert, find_uniformizing   # float pipeline

def dec_ball(s): return Ball(Dec(str(s)), 0.0, Dec(0))

def imtr(t, n, d1):
    eq, v1 = make_eq(t, n, d1)
    a, b, c = monodromy(eq, v1.m)
    return mtr(mmul(a, b)), (a, b, c)

def refine_root(t, n, d1f):
    """Secant iteration in Decimal on Im tr(ab)."""
    x0, x1 = Dec(repr(d1f)), Dec(repr(d1f)) * (1 + Dec('1e-9'))
    f0 = Dec(imtr(t, n, Ball(x0, 0.0, Dec(0)))[0].y); f1 = Dec(imtr(t, n, Ball(x1, 0.0, Dec(0)))[0].y)
    for _ in range(6):
        if f1 == f0: break
        x2 = x1 - f1 * (x1 - x0) / (f1 - f0)
        x0, f0, x1 = x1, f1, x2
        f1 = Dec(imtr(t, n, Ball(x1, 0.0, Dec(0)))[0].y)
        if abs(x1 - x0) < abs(x1) * Dec('1e-27'): break
    return x1

def bracket_hp(t, n, x, rel=Dec('1e-24')):
    for _ in range(20):
        lo, hi = x * (1 - rel), x * (1 + rel)
        flo = imtr(t, n, Ball(lo, 0.0, Dec(0)))[0].im(); fhi = imtr(t, n, Ball(hi, 0.0, Dec(0)))[0].im()
        sl = 1 if flo[0] > 0 else (-1 if flo[1] < 0 else 0); sh = 1 if fhi[0] > 0 else (-1 if fhi[1] < 0 else 0)
        if sl * sh == -1: return lo, hi
        rel *= 10
    raise RuntimeError("no bracket")

def normalise_D(Ns):
    """Point Moebius T computed in floats (exact as a matrix), applied in high precision."""
    import numpy as np
    fl = [[[FB.Ball(X[i][j].m) for j in range(2)] for i in range(2)] for X in Ns]
    from delaunay_point import BASE
    # reuse float routine to get T: emulate by computing it here
    mid = lambda X: np.array([[X[i][j].m for j in range(2)] for i in range(2)])
    def fp(X):
        A, B, C, Dd = X[0, 0], X[0, 1], X[1, 0], X[1, 1]; return np.roots([C, Dd - A, -B])
    from geom_cert import invariant_circle
    pb, pc = fp(mid(Ns[1])), fp(mid(Ns[2]))
    m, rad2 = invariant_circle(tuple(FB.Ball(x) for x in pb), tuple(FB.Ball(x) for x in pc))
    m = m.m; R = math.sqrt(rad2.m.real); inside = abs(m) < R
    U = np.array([[1, -m], [0, R]]) if inside else np.array([[0, R], [1, -m]])
    pa = fp(mid(Ns[0])); ua = [(x - m) / R if inside else R / (x - m) for x in pa]
    c = ua[0] if abs(ua[0]) < 1 else ua[1]
    T = np.array([[1, -c], [-np.conj(c), 1]]) @ U
    Tb = [[Ball(complex(T[i, j])) for j in range(2)] for i in range(2)]
    Ti = minv(Tb)
    BASE_D[0] = (Tb[0][1] / Tb[1][1])          # image of f = 0
    return [mmul(mmul(Tb, X), Ti) for X in Ns]

BASE_D = [None]

def geometry_hp(t, n, d1):
    eq, v1 = make_eq(t, n, d1)
    Ms = monodromy(eq, v1.m)
    mob = lambda M: [[M[1][1], M[0][1]], [M[1][0], M[0][0]]]
    Na, Nb, Nc = normalise_D([mob(M) for M in Ms])
    # Sides as d(P0, g P0) with short words g (P1 = r^{-1} P0, Q = c P0 for n = 2 with r = abc;
    # Q = b P0 for n != 2 with r = acb):  n = 2: (P0P1, P0Q, P1Q) <-> (bc, c, b);  n != 2: (cb, b, c).
    def conjugate(g): return mmul(mmul(g, Na), minv(g))
    r = mmul(mmul(Na, Nb), Nc) if n == 2 else mmul(mmul(Na, Nc), Nb)
    g01 = mmul(Nb, Nc) if n == 2 else mmul(Nc, Nb)
    g0q, g1q = (Nc, Nb) if n == 2 else (Nb, Nc)
    c2 = D.real_part(mtr(Na) * mtr(Na) * 0.25); s2 = Ball(1) - c2
    chdD = lambda g: D.real_part((c2 - mtr(mmul(Na, conjugate(g))) * 0.5) / s2)
    ch01D, ch0qD, ch1qD = chdD(g01), chdD(g0q), chdD(g1q)
    def angle_hp(ch_opp, ch_b, ch_c):
        sb = D.bsqrt(D.real_part(ch_b * ch_b - 1)); sc = D.bsqrt(D.real_part(ch_c * ch_c - 1))
        cosA = to_float_ball(D.real_part((ch_b * ch_c - ch_opp) / (sb * sc)))
        return FB.bacos(freal(cosA))
    B0 = angle_hp(ch1qD, ch01D, ch0qD); B1 = angle_hp(ch0qD, ch01D, ch1qD); C = angle_hp(ch01D, ch0qD, ch1qD)
    A = angle_hp(ch01D, ch01D, ch01D)
    ch01, ch0q, ch1q = to_float_ball(ch01D), to_float_ball(ch0qD), to_float_ball(ch1qD)
    theta = FB.PI * 2 / n
    from run_point import orientation_from
    F = lambda X: [[to_float_ball(X[i][j]) for j in range(2)] for i in range(2)]
    ori = orientation_from(F(Na), F(Nb), F(Nc), to_float_ball(BASE_D[0]), n)
    return dict(orient=(ori['orient_T1'], ori['orient_sector']), psi_c=(B1 + C - B0) / theta, a=(A + B0 + B1 - C) * 0.5 / theta, b=(B0 + C - B1) / theta, cycle_sum=A + B0 + B1 + C, theta=theta,
                tr_r=to_float_ball(mtr(r)), tr_bc=to_float_ball(mtr(mmul(Nb, Nc))), ch=(ch01, ch0q, ch1q))

def run(t_str, n, d1f):
    T = time.time()
    t = dec_ball(t_str)
    import os
    tf = float(t_str); v1f = tf ** 3 - tf ** -3
    MU = json.loads(os.environ.get('MU', '{}'))
    if t_str in MU:
        d1f = find_uniformizing(tf, n, MU[t_str] / v1f, width=abs(MU.get('w', 0.06) / v1f)) if MU.get('scan', True) else MU[t_str] / v1f
    else:
        d1f = find_uniformizing(tf, n, None)
    x = refine_root(t, n, d1f)
    lo, hi = bracket_hp(t, n, x)
    d1 = Ball((lo + hi) / 2, float((hi - lo) / 2) * 1.000001, Dec(0))
    g = geometry_hp(t, n, d1)
    # float pipeline for orientation + uniformization certificate, with the certified d1 interval
    flo, fhi = float(lo), float(hi)
    flo, fhi = flo - 4e-16 * abs(flo), fhi + 4e-16 * abs(fhi)     # float interval containing [lo, hi]
    try:
        fc = delaunay_cert(float(t_str), n, float(x), interval=(flo, fhi))
    except Exception as e:
        fc = dict(ok=False, cert={'error': repr(e)[:200]})
    out = dict(t=t_str, n=n, d1=[str(lo), str(hi)], a=g['a'].re(), b=g['b'].re(),
               cycle_ok=abs(g['cycle_sum'].m - g['theta'].m) + g['cycle_sum'].r < 1.0,
               tr_bc=g['tr_bc'].re(), tr_r=g['tr_r'].re(), psi_c=g['psi_c'].re(), float_ok=fc['ok'], orient=g['orient'], cert=fc['cert'], time=time.time() - T)
    out['ok'] = bool(out['float_ok'] and out['cycle_ok'] and out['orient'][0] == out['orient'][1] != 0 and out['psi_c'][0] > 0 and abs(abs((out['tr_r'][0] + out['tr_r'][1]) / 2) - 1) + (out['tr_r'][1] - out['tr_r'][0]) < 1e-6 and out['a'][0] > 0 and out['b'][0] > 0 and out['tr_bc'][1] < -2)
    return out

if __name__ == '__main__':
    n = int(sys.argv[1]); d1f = float(sys.argv[2])
    for ts in sys.argv[3].split(','):
        r = run(ts, n, d1f); d1f = float(Dec(r['d1'][0])); print(json.dumps(r), flush=True)

import json, math, sys, time
from ball import Ball, mmul, mtr
from heun_cert import make_eq, monodromy
from geom_cert import mob_of, fixed_points, invariant_circle, Disk
from delaunay_point import bracket, im_tr_ab, normalise, BASE
from geom_cert import act, abs2, orient
from ball import minv
from uniform_cert import certificate
from scipy.optimize import brentq

def f_im(t, n, d1):
    lo, hi = im_tr_ab(Ball(t), n, d1); return (lo + hi) / 2

def all_roots(t, n, lo, hi, N=60):
    import numpy as np
    from heun_cert import make_eq, monodromy
    g = np.linspace(lo, hi, N); v = []
    for x in g:
        try: v.append(f_im(t, n, x))
        except (OverflowError, AssertionError, ZeroDivisionError, ValueError): v.append(float('nan'))
    out = []
    for i in range(N - 1):
        if v[i] * v[i + 1] < 0:
            x = brentq(lambda y: f_im(t, n, y), g[i], g[i + 1], xtol=1e-16, rtol=1e-15)
            eq, v1 = make_eq(Ball(t), n, x); a, b, c = monodromy(eq, v1.m)
            out.append((x, mtr(mmul(b, c)).m.real))
    return out

def find_uniformizing(t, n, guess=None, width=None):
    v1 = t ** 3 - t ** -3
    if guess is None: guess = {2: -0.44, 3: -0.52, 4: -0.55, 6: -0.57}.get(n, -0.5) / v1
    w = width if width is not None else 0.25 / abs(v1)
    for k in range(6):
        rts = [r for r in all_roots(t, n, guess - w, guess + w) if r[1] < -2 - 1e-6]
        if rts:
            return min(rts, key=lambda r: abs(r[1]))[0]
        w *= 2
    raise RuntimeError('no root')

def find_root(t, n, guess, width=None):
    width = width or max(1e-4, abs(guess) * 0.05)
    a, b = guess - width, guess + width
    fa, fb = f_im(t, n, a), f_im(t, n, b)
    k = 0
    while fa * fb > 0 and k < 12:
        width *= 1.5; a, b = guess - width, guess + width; fa, fb = f_im(t, n, a), f_im(t, n, b); k += 1
    # pick the sign change closest to guess on a fine grid
    import numpy as np
    g = np.linspace(a, b, 17); v = [f_im(t, n, x) for x in g]
    cands = [(abs((g[i] + g[i + 1]) / 2 - guess), i) for i in range(16) if v[i] * v[i + 1] < 0]
    _, i = min(cands)
    return brentq(lambda x: f_im(t, n, x), g[i], g[i + 1], xtol=1e-16, rtol=1e-15)

def orientation_from(Na, Nb, Nc, base_f, n=2):
    return _orient(Na, Nb, Nc, base_f, n)

def orientation(tb, n, d1):
    eq, v1 = make_eq(tb, n, d1)
    Ms = monodromy(eq, v1.m)
    Na, Nb, Nc = normalise([mob_of(M) for M in Ms])
    return _orient(Na, Nb, Nc, BASE[0])

def _orient(Na, Nb, Nc, base_f, n=2):
    r = mmul(mmul(Na, Nb), Nc)
    m, rad2 = invariant_circle(fixed_points(Nb), fixed_points(Nc)); D = Disk(m, rad2, base_f=base_f)
    def inside_fp(X):
        for f in fixed_points(X):
            if f is None: continue
            u = D.u(f)
            if abs2(u).re()[1] < 1: return u, f
        raise ValueError("no fixed point inside")
    if n != 2:
        r = mmul(mmul(Na, Nc), Nb); Ninv = Nb
    else:
        Ninv = Nc
    uP0, P0 = inside_fp(Na); uO3, _ = inside_fp(r)
    uP1, uQ = D.u(act(minv(r), P0)), D.u(act(Ninv, P0))
    return dict(orient_T1=orient(uP0, uP1, uQ), orient_sector=orient(uP0, uO3, uP1))

def delaunay_cert(t, n, d1f, interval=None):
    tb = Ball(t, 1e-16)   # contains the exact decimal t
    lo, hi = interval if interval is not None else bracket(tb, n, d1f)
    d1 = Ball((lo + hi) / 2, (hi - lo) / 2)
    try:
        g = orientation(tb, n, d1)
    except Exception:
        g = dict(orient_T1=None, orient_sector=None)
    eq, v1 = make_eq(tb, n, d1)
    Ms = monodromy(eq, v1.m); Na, Nb, Nc = [mob_of(M) for M in Ms]
    m, rad2 = invariant_circle(fixed_points(Nb), fixed_points(Nc)); D = Disk(m, rad2)
    av = abs(v1.m)
    import uniform_cert as UC
    for frac in (0.12, 0.05, 0.02):
        UC.FRAC = frac
        try:
            cert = certificate(eq, D, v1.m, n, r1=min(0.3 * av, 0.45 * abs(v1.m - 2j)), r2=min(1.0, 0.45 * abs(v1.m - 2j)), rho_inf=max(1.5 * av, 4.0))
            break
        except ValueError as e:
            err = e
    else:
        raise err
    ok = (cert['R']['sup_u2'] < 1 and abs(cert['R']['winding_y1']) + cert['R']['err'] < 0.01
          and all(cert[k]['sup_g2'] < 1 and abs(cert[k]['winding'] - cert[k]['expected']) + cert[k]['err'] < 0.01 for k in ('v1', '2i', 'inf'))
          and mtr(mmul(Nb, Nc)).re()[1] < -2)
    return dict(t=t, n=n, d1=(lo, hi), ok=ok, orient=(g['orient_T1'], g['orient_sector']), cert={k: {kk: (float(vv) if isinstance(vv, (int, float)) else vv) for kk, vv in v.items()} for k, v in cert.items()})

if __name__ == '__main__':
    n = int(sys.argv[1]); d1 = float(sys.argv[2]); ts = [float(x) for x in sys.argv[3].split(',')]
    t_prev = ts[0]
    for t in ts:
        T = time.time()
        d1 = find_root(t, n, d1)
        r = delaunay_cert(t, n, d1)
        r['time'] = time.time() - T
        print(json.dumps(r), flush=True)

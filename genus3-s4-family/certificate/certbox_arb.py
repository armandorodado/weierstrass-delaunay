"""Certified Weierstrass-Delaunay type of X_lambda(t) for ALL t in [ta, tb]  (Arb, Taylor models in t).

Everything is a univariate Taylor model (tmarb.TMA, order N) in tau = t - tc on [-r, r]:
 (1) lambda(t) in lam_p(t) +- eps_l: v1 is increasing on (-1, 2) and v1(lam_p - eps) < t^3 - t^-3 < v1(lam_p + eps)
     on the whole box (Taylor-model signs).
 (2) d1(t) in d_p(t) +- eps_d: G = Im tr(ab) has constant opposite signs on the two curves d_p +- eps_d over the
     box, and d1(ta) lies in the band at ta (from the previous box, or a grid point of [P6]); since d1 is
     continuous and G(t, d1(t)) = 0, it never meets the two curves.
 (3) The monodromy, the lift of w', the orbit points of the star of w~ and their cosh-distances are Taylor
     models in t (with d1, lambda the models of (1), (2)); angles, psi, corner sums and the cyclicity test are
     then enclosed over the box exactly as in certpoint.py."""
import sys, math, json, time, itertools
import os
HERE = os.path.dirname(os.path.abspath(__file__))
P6 = os.path.normpath(os.path.join(HERE, '..', '..', 'strebel-delaunay'))   # Paper 6 certified code
CERT = HERE
sys.path.insert(0, P6); sys.path.insert(0, CERT)
import numpy as np
from numpy.polynomial import polynomial as npoly
from scipy.optimize import brentq
from flint import acb, arb, acb_poly
import arbheun as AH, tmarb
from tmarb import TMA, tsqrt
import certpoint as CP
from ball import Ball
from geom_cert import invariant_circle
import g3delaunay as G3

ORDER = 10
K_TAYLOR, FRAC = 20, 0.12

# ---------------------------------------------------------------- helpers
def T(x): return x if isinstance(x, TMA) else TMA.of(x)
def mmul(X, Y): return [[T(X[i][0]) * Y[0][j] + T(X[i][1]) * Y[1][j] for j in range(2)] for i in range(2)]
def minv(X):
    d = (T(X[0][0]) * X[1][1] - T(X[0][1]) * X[1][0]).inv()
    return [[T(X[1][1]) * d, -T(X[0][1]) * d], [-T(X[1][0]) * d, T(X[0][0]) * d]]
def act(X, w): return (T(X[0][0]) * w + X[0][1]) / (T(X[1][0]) * w + X[1][1])
def abs2(z): return (z * z.conj()).real()
def lohi(x):
    b = x.ball() if isinstance(x, TMA) else x
    return float(b.real.lower()), float(b.real.upper())
def cosh_dist(u1, u2):
    a1, a2 = abs2(u1), abs2(u2)
    assert lohi(a1)[1] < 1 and lohi(a2)[1] < 1
    return 1 + abs2(u1 - u2) * 2 / ((1 - a1) * (1 - a2))
def angle(ch_opp, ch_b, ch_c):
    sb, sc = tsqrt((ch_b * ch_b - 1).real()), tsqrt((ch_c * ch_c - 1).real())
    cosA = ((ch_b * ch_c - ch_opp) / (sb * sc)).ball().real
    return cosA.acos()
def evalp(p, tau):  # Taylor model -> ball at a point tau (float)
    return p.p(acb(tau)) + acb(arb(0, p.rem), arb(0, p.rem))

def Gfloat(t, d):
    E, v1 = AH.make_eq(t, d); a, b, c = AH.monodromy(E, AH.fmid(v1))
    return float(AH.mtr(AH.mmul(a, b)).imag.mid())
def root_d(t, d0):
    x0, x1 = d0, d0 * (1 + 1e-7) + 1e-10
    f0, f1 = Gfloat(t, x0), Gfloat(t, x1)
    for _ in range(12):
        if f1 == f0: break
        x0, x1, f0 = x1, x1 - f1 * (x1 - x0) / (f1 - f0), f1
        f1 = Gfloat(t, x1)
        if abs(x1 - x0) < 1e-15 * max(1, abs(x1)): break
    return x1
def lam_float(t):
    target = t ** 3 - t ** -3
    return brentq(lambda x: CP.v1f(x) - target, -0.999999999, 1.999999999, xtol=1e-16)

def fit(tc, r, f, deg=8):
    n = deg + 1
    taus = [r * math.cos(math.pi * (j + 0.5) / n) for j in range(n)]
    vals = [f(tc + s) for s in taus]
    # fit in x = tau / r (well conditioned), then rescale to powers of tau
    from numpy.polynomial import chebyshev as Ch
    xs = [s / r for s in taus]
    cx = Ch.cheb2poly(Ch.chebfit(xs, vals, deg))
    c = [float(cx[k]) / r ** k for k in range(len(cx))]
    return TMA(acb_poly([acb(x) for x in c])), vals, taus

# ---------------------------------------------------------------- (1) lambda
def v1_of_lam(l):
    return -(l * 2 + 5) * tsqrt(((2 - l) / ((l + 1) * (l + 1) * (l + 1))).real())
def lam_model(t, tc, r):
    lp, _, _ = fit(tc, r, lam_float)
    target = t * t * t - (t * t * t).inv()
    for eps in (1e-14, 1e-13, 1e-12, 1e-11, 1e-9, 1e-7, 1e-5):
        lo = lohi(v1_of_lam(lp - eps) - target); hi = lohi(v1_of_lam(lp + eps) - target)
        if lo[1] < 0 < hi[0]: return lp.add_rad(eps), eps
    raise AssertionError("lambda band not certified")

# ---------------------------------------------------------------- (2) d1
def G_tm(t, d):
    E, v1 = AH.make_eq_tm(t, d, K=K_TAYLOR, frac=FRAC)
    a, b, c = AH.monodromy(E, v1.m)
    return (a[0][0] * b[0][0] + a[0][1] * b[1][0] + a[1][0] * b[0][1] + a[1][1] * b[1][1]).imag()

EPS_HINT = [0.0]
def poly_mid(x):
    """polynomial part with float midpoints (an exact float polynomial); coefficients that are not
    resolved by their balls (noise) are dropped -- this only affects the guess, never rigour"""
    out = []
    for c in x.p.coeffs():
        m = float(c.real.mid()); rad = float(c.real.rad())
        out.append(acb(m if abs(m) > 4 * rad else 0.0))
    return TMA(acb_poly(out))

def d_model(t, tc, r, prevI, dguess, side=-1):
    """side = -1: d1 known at the left end (prevI), chain goes right; side = +1: known at the right end."""
    dp = dguess if isinstance(dguess, TMA) else TMA.of(acb(dguess))
    dp = poly_mid(dp)
    if tc < 0.3:
        # G is strongly nonlinear in d here: start from an interpolant of float roots (a guess only)
        cache = {'g': dp.m.real}
        def df(s_):
            x = root_d(s_, cache['g']); cache['g'] = x; return x
        dp = poly_mid(fit(tc, r, df)[0])
    h = 1e-7
    gd = (Gfloat(tc, dp.m.real + h) - Gfloat(tc, dp.m.real - h)) / (2 * h)
    gs = []; gdinv = None
    for it in range(8):
        g = G_tm(t, dp)
        gsize = abs(g.m) + g.polybound(); gs.append(gsize)
        if gdinv is None and (tc < 0.3 or gsize > 1e-6 * abs(gd)):
            # derivative G_d as a polynomial in t (chord Newton): G_d varies along wide boxes at small t
            hh = 1e-6 * max(abs(dp.m.real), 1e-3)
            gdp = (G_tm(t, dp + hh) - g) * (1.0 / hh)
            gdinv = TMA(gdp.p).inv(); gdinv = TMA(gdinv.p)
        step = TMA(g.p) * gdinv if gdinv is not None else TMA(g.p) * (1.0 / gd)
        dp = poly_mid(dp - step)
        if it >= 1 and gsize < max(1e-11 * abs(gd), 0.05 * g.rem): break
    tj = tc + side * r
    v = dp.p(acb(side * r)); vm = float(v.real.mid())
    needed = max(prevI[1] - vm, vm - prevI[0]) * 1.01 + float(v.rad()) + 1e-16
    def band(cands):
        for eps in cands:
            gl, gh = lohi(G_tm(t, dp - eps)), lohi(G_tm(t, dp + eps))
            if (gl[1] < 0 < gh[0]) or (gh[1] < 0 < gl[0]): return eps, gl, gh
        return None
    def gball(x, y):
        # G(tj, d) for d in [x, y]: Taylor model in d (plain balls wrap far too much here)
        Rsave = tmarb.R[0]; tmarb.setup((y - x) / 2 * 1.0000001, ORDER)
        try:
            g = G_tm(TMA.of(acb(tj)), TMA.param((x + y) / 2)).ball().real
        finally:
            tmarb.setup(Rsave, ORDER)
        return g
    def junction(eps):
        clo = float(v.real.lower()) - eps; chi = float(v.real.upper()) + eps
        pieces = []
        if prevI[0] < clo: pieces.append((prevI[0], min(prevI[1], clo)))
        if prevI[1] > chi: pieces.append((max(prevI[0], chi), prevI[1]))
        nsub = 0
        for (x, y) in pieces:
            stack = [(x, y)]
            while stack:
                a_, b_ = stack.pop(); nsub += 1
                if nsub > 8: return None
                if not gball(a_, b_).contains(0): continue
                m_ = (a_ + b_) / 2; stack += [(a_, m_), (m_, b_)]
        return len(pieces), nsub
    out = band([e for e in (1e-15, 1e-14, 1e-13, 1e-12, 3e-12, 1e-11, 3e-11, 1e-10, 1e-9, 1e-8, 1e-7) if e >= EPS_HINT[0] / 10])
    jr = junction(out[0]) if out else None
    if out is None or jr is None:
        # fall back: a band that contains prevI at the junction (no junction test needed)
        out = band([e for e in (needed, 3 * needed, 10 * needed, 1e-7, 1e-6) if e >= needed])
        if out is None: raise AssertionError("d1 band not certified")
        jr = junction(out[0])
        assert jr is not None and jr[0] == 0, "junction"
    eps, gl, gh = out
    EPS_HINT[0] = eps
    vb = dp.p(acb(-side * r)); nextI = (float(vb.real.lower()) - eps, float(vb.real.upper()) + eps)
    info = dict(eps_d=eps, G_minus=gl, G_plus=gh, junction_pieces=jr[0], junction_evals=jr[1], newton_its=it + 1, newton_g=gs)
    tmarb.EPS[0] = eps
    return TMA(dp.p) + TMA.delta(), info, nextI, dp

# ---------------------------------------------------------------- (3) geometry
def wprime(l):
    w = -l / ((l - 2) * (l - 2) * 3)
    rec = (l * 2 + 5) / ((2 - l) * 27)
    imc = tsqrt(((l + 1) * (l + 1) * (l + 1) / (2 - l)).real()) * 2 / ((2 - l) * 27)
    return (w - rec) * 2 / imc

def frame(Ns):
    """float Moebius map (exact float entries) as in delaunay_point.normalise"""
    mid = lambda X: np.array([[X[i][j].m for j in range(2)] for i in range(2)])
    def fp(X):
        A_, B_, C_, D_ = X[0, 0], X[0, 1], X[1, 0], X[1, 1]; return np.roots([C_, D_ - A_, -B_])
    pa, pc = fp(mid(Ns[0])), fp(mid(Ns[2]))
    m, rad2 = invariant_circle(tuple(Ball(x) for x in pa), tuple(Ball(x) for x in pc))
    m = m.m; Rr = math.sqrt(rad2.m.real); inside = abs(m) < Rr
    U = np.array([[1, -m], [0, Rr]]) if inside else np.array([[0, Rr], [1, -m]])
    ua = [(x - m) / Rr if inside else Rr / (x - m) for x in pa]
    c = ua[0] if abs(ua[0]) < 1 else ua[1]
    V = np.array([[1, -c], [-np.conj(c), 1]])
    Tm = V @ U
    return [[acb(complex(Tm[i, j])) for j in range(2)] for i in range(2)]

def fixed_points_tm(X):
    A_, B_, C_, D_ = X[0][0], X[0][1], X[1][0], X[1][1]
    disc = (A_ - D_) * (A_ - D_) + B_ * C_ * 4
    sq = tsqrt(disc); E_ = D_ - A_
    q = (E_ + sq) * (-0.5) if abs(E_.m + sq.m) >= abs(E_.m - sq.m) else (E_ - sq) * (-0.5)
    return [(-B_) / q, q / C_]

def frame_tm(Ns):
    """Paper 6's normalisation as a Taylor model in t: invariant circle -> unit circle, fixed point of a -> 0"""
    pa, pc = fixed_points_tm(Ns[0]), fixed_points_tm(Ns[2])
    p1, q1 = pa; p2, q2 = pc
    R1 = p2 * q2.conj() - p1 * q1.conj()
    R2 = p2.conj() * q2 - p1.conj() * q1
    a11, a12 = q2.conj() - q1.conj(), p2 - p1
    a21, a22 = p2.conj() - p1.conj(), q2 - q1
    det = a11 * a22 - a12 * a21
    m = (R1 * a22 - a12 * R2) / det
    rad2 = ((p1 - m) * (q1.conj() - m.conj())).real()
    Rr = tsqrt(rad2)
    inside = abs(m.m) < abs(Rr.m)
    one, zero = TMA.of(1), TMA.of(0)
    U = [[one, -m], [zero, Rr]] if inside else [[zero, Rr], [one, -m]]
    ua = [((x - m) / Rr) if inside else (Rr / (x - m)) for x in pa]
    c = ua[0] if abs(ua[0].m) < 1 else ua[1]
    V = [[one, -c], [-(c.conj()), one]]
    return mmul(V, U)

def frame_pre(Ns):
    """The same normalisation, computed after a constant preconditioning C (exact float entries, the
    floating-point frame at the centre): Tb = frame_tm(C N C^-1) C.  Tb is the same Moebius map up to
    rounding, but frame_tm is evaluated near the identity, where it is well conditioned (the invariant
    circle in the basis at v = 0 passes close to infinity near lambda = 1/2).  The fixed point of a is
    moved to 0.25 rather than 0, so that neither fixed point is at infinity."""
    C0 = frame(Ns)        # unit circle invariant, fixed point of a at 0 (and infinity): move it to 0.25
    C = [[acb(complex(x)) for x in row] for row in
         (np.array([[1, 0.25], [0.25, 1]]) @ np.array([[complex(float(x.real.mid()), float(x.imag.mid())) for x in row] for row in C0]))]
    Ci = minv(C)
    Ns2 = [mmul(mmul(C, N), Ci) for N in Ns]
    return mmul(frame_tm(Ns2), C)

def certify_box(ta, tb, prevI, dguess, verbose=False, side=-1, order=None):
    T0 = time.time()
    r = (tb - ta) / 2; tc = (ta + tb) / 2
    global K_TAYLOR, ORDER
    K_TAYLOR = 30 if tc < 0.3 else 20       # long loops around v1 = t^3 - t^-3 for small t
    ORDER = order if order else (16 if tc < 0.3 else 10)   # Taylor-model order in t - tc
    tmarb.setup(r * (1 + 1e-12), ORDER)
    t = TMA.param(tc)
    lam, eps_l = lam_model(t, tc, r)
    dM, dinfo, nextI, dpoly = d_model(t, tc, r, prevI, dguess, side)
    out = dict(t=[ta, tb], order=ORDER, eps_lam=eps_l, lam=lohi(lam), d=lohi(dM), **dinfo)
    if verbose: print('bands', time.time() - T0, flush=True)
    E, v1 = AH.make_eq_tm(t, dM, K=K_TAYLOR, frac=FRAC)
    Ms = AH.monodromy(E, v1.m)
    Ns = [[[M[1][1], M[0][1]], [M[1][0], M[0][0]]] for M in Ms]
    Tb = frame_pre(Ns); Ti = minv(Tb)
    gens = [mmul(mmul(Tb, Nn), Ti) for Nn in Ns]
    wp = wprime(lam); wpm = wp.m.real
    path = [0.0, complex(wpm / 2, 1.0), wpm] if wpm < v1.m.real else [0.0, wpm]
    Y = E.transport(AH.ident(), path)
    Y = mmul(E.step(wpm, wp - acb(wpm)), Y)
    u = act(Tb, Y[0][1] / Y[0][0])
    if verbose: print('geometry', time.time() - T0, flush=True)
    sb = certify_star(gens, u, mode='box'); out.update(sb)
    if verbose: print('box star', time.time() - T0, flush=True)
    # identities between orbit points (pairing, reflections) at the centre t = tc only: both sides are
    # orbit points depending continuously on t and the orbit is discrete, so they hold on the whole box
    tmarb.setup(0.0, ORDER)
    tp = TMA.of(acb(tc))
    lam_c = TMA.of(lam.p(acb(0))).add_rad(lam.rem)
    # a tight enclosure of lambda(tc) (v1 is increasing in lambda)
    xl = lam_float(tc); target_c = tp * tp * tp - (tp * tp * tp).inv()
    for el in (1e-15, 1e-14, 1e-13, 1e-12):
        lo_ = lohi(v1_of_lam(TMA.of(acb(xl - el))) - target_c); hi_ = lohi(v1_of_lam(TMA.of(acb(xl + el))) - target_c)
        if lo_[1] < 0 < hi_[0]:
            lam_c = TMA.of(acb(xl)).add_rad(el); break
    # d1(tc) = dp(0) + delta, |delta| <= eps_d, carried linearly (tmarb.EPS = eps_d after d_model)
    d_c = TMA.of(dpoly.p(acb(0))) + TMA.delta()
    sp = dict(cyclic_by_symmetry=False)
    if tc >= 0.3:
        try: sp = centre_check(tp, lam_c, d_c, Tb, Ti, path, wpm)
        except (ZeroDivisionError, ValueError, AssertionError): pass
    if not sp['cyclic_by_symmetry']:
        # tighten d1(tc): a tiny bracket [x - delta, x + delta] with G of opposite signs at its ends, and
        # G(tc, .) != 0 on the rest of the band (Taylor models in d), so d1(tc) lies in the bracket
        x = float(dpoly.p(acb(0)).real.mid()); band = (x - tmarb.EPS[0], x + tmarb.EPS[0])
        for delta in (1e-16, 1e-15, 1e-14, 1e-13, 1e-12, 1e-11, 3e-11):
            ga = G_tm(tp, TMA.of(acb(x - delta))).ball().real; gb = G_tm(tp, TMA.of(acb(x + delta))).ball().real
            if (ga < 0 and gb > 0) or (ga > 0 and gb < 0): break
        else: delta = None
        if delta is not None:
            okp = True
            for (a_, b_) in ((band[0], x - delta), (x + delta, band[1])):
                tmarb.setup((b_ - a_) / 2 * 1.0000001, ORDER)
                gr = G_tm(tp, TMA.param((a_ + b_) / 2)).ball().real
                okp = okp and not gr.contains(0)
            tmarb.setup(0.0, ORDER)
            if okp:
                tmarb.EPS[0] = delta
                d_c = TMA.of(acb(x)) + TMA.delta()
                sp = centre_check(tp, lam_c, d_c, Tb, Ti, path, wpm)
                out['d_centre_delta'] = delta
    if 'cells' not in sp: sp = centre_check(tp, lam_c, d_c, Tb, Ti, path, wpm)
    out['cyclic_by_symmetry'] = sp['cyclic_by_symmetry']; out['pairing_word'] = sp.get('pairing_word')
    out['cells_centre'] = sp['cells']
    out['certified'] = bool(sb['box_ok'] and sp['cyclic_by_symmetry'] and sp['cellwords'] == sb['cellwords'])
    out.pop('cellwords', None)
    out['time'] = time.time() - T0
    return out, nextI, dpoly

def centre_check(tp, lam_c, d_c, Tb, Ti, path, wpm):
    Ep, v1p = AH.make_eq_tm(tp, d_c, K=K_TAYLOR, frac=FRAC)
    Mp = AH.monodromy(Ep, v1p.m)
    Np = [[[M[1][1], M[0][1]], [M[1][0], M[0][0]]] for M in Mp]
    Tb = frame_pre(Np); Ti = minv(Tb)
    gp = [mmul(mmul(Tb, Nn), Ti) for Nn in Np]
    wpp = wprime(lam_c)
    Yp = Ep.transport(AH.ident(), path)
    Yp = mmul(Ep.step(wpm, wpp - acb(wpm)), Yp)
    up = act(Tb, Yp[0][1] / Yp[0][0])
    return certify_star(gp, up, mode='full')

def wmat(gens, w):
    M = [[TMA.of(1), TMA.of(0)], [TMA.of(0), TMA.of(1)]]
    for i, s in w: M = mmul(gens[i] if s == 1 else minv(gens[i]), M)
    return M

def certify_star(gens, u, mode='full'):
    P = CP.float_words(gens, complex(u.m))
    cellwords, Z = CP.representative_cells(P)
    sizes = sorted(len(c) for c in cellwords)
    assert sizes in ([3, 4, 4, 4, 4], [3, 3, 3, 6, 6]), sizes
    quads = [c for c in cellwords if len(c) > 3]
    pos = {}
    for c in cellwords:
        for w in c:
            if w not in pos: pos[w] = act(wmat(gens, w), u)
    ch = {}
    def rad(a, b):
        k = (a, b) if str(a) < str(b) else (b, a)
        if k not in ch: ch[k] = cosh_dist(pos[a], pos[b])
        return ch[k]
    ws = list(pos); minch = min(lohi(rad(a, b))[0] for a, b in itertools.combinations(ws, 2))
    assert minch > 1.0005, minch
    e0 = ()
    corner_sum = arb(0); psi = {}
    for c in cellwords:
        parts = [tuple(c)] if len(c) == 3 else [(c[0], c[k], c[k + 1]) for k in range(1, len(c) - 1)]
        for tri in parts:
            a, b, c3 = tri
            A_, B_, C_ = rad(b, c3), rad(a, c3), rad(a, b)
            angs = (angle(A_, B_, C_), angle(B_, A_, C_), angle(C_, A_, B_))
            for k in range(3):
                if tri[k] == e0: corner_sum = corner_sum + angs[k]
            for k in range(3):
                e = tuple(sorted([tri[(k + 1) % 3], tri[(k + 2) % 3]], key=str))
                psi[e] = psi.get(e, arb(0)) + (angs[(k + 1) % 3] + angs[(k + 2) % 3] - angs[k]) / 2
    at_w = {e: v for e, v in psi.items() if e0 in e}
    real_edges = {e: v for e, v in at_w.items() if not v.contains(0)}
    zero_edges = {e: v for e, v in at_w.items() if v.contains(0)}
    out = dict(cells=sizes, n_real_edges=len(real_edges), zero_edges=len(zero_edges), sep_cosh=minch)
    out['cellwords'] = sorted(str(c) for c in cellwords)
    if mode == 'box':
        cs = corner_sum - 2 * arb.pi()
        psimin = min(float(v.lower()) for v in real_edges.values()) / (2 * math.pi)
        out.update(psi_min_over_2pi=psimin, corner_sum_minus_2pi=[float(cs.lower()), float(cs.upper())],
                   psi=[[float(v.lower()) / (2 * math.pi), float(v.upper()) / (2 * math.pi)] for v in real_edges.values()])
        out['box_ok'] = bool(len(real_edges) == 5 and psimin > 0 and cs.contains(0) and float(cs.upper()) - float(cs.lower()) < 1)
        return out
    # pairing neighbour: the neighbour whose distance to w~ differs (as a function on the box) from the
    # distances of the other four (each other edge class has two edges at w~)
    nbrs = [[x for x in e if x != e0][0] for e in real_edges]
    uniq = [p for p in nbrs if all(not (rad(e0, p) - rad(e0, q)).ball().real.contains(0) for q in nbrs if q != p)]
    if len(uniq) != 1:
        out['cyclic_by_symmetry'] = False; out['pairing_word'] = None; return out
    pw = uniq[0]
    def reflect_maker(Ap, Am):
        def Mz(z): return (z - Ap) / (1 - Ap.conj() * z)
        am = Mz(Am); rr = tsqrt(abs2(am)); rot = am / rr
        mid = rr / (1 + tsqrt((1 - rr * rr).real()))
        def to(z): x = Mz(z) / rot; return (x - mid) / (1 - mid * x)
        def fro(y):
            x = (y + mid) / (1 + mid * y); x = x * rot; return (x + Ap) / (1 + Ap.conj() * x)
        return lambda z: fro(-(to(z).conj()))
    def close(z, w): return lohi(1 + abs2(z - w) * 2 / ((1 - abs2(z)) * (1 - abs2(w))))[1] < 1 + (minch - 1) / 4
    sym_ok = []
    for q in quads:
        prs = [(a, b) for a, b in itertools.permutations(q, 2) if close(act(wmat(gens, a), pos[pw]), pos[b])]
        prs = list({tuple(sorted(x, key=str)) for x in prs})
        perms = []; bad = False
        for a, b in prs:
            Rf = reflect_maker(pos[a], pos[b]); perm = {}
            for v in q:
                img = [w for w in q if close(Rf(pos[v]), pos[w])]
                if len(img) != 1: bad = True; break
                perm[v] = img[0]
            if bad: break
            perms.append(perm)
        if bad or not perms: sym_ok.append(False); continue
        orbit = {q[0]}; changed = True
        while changed:
            changed = False
            for pm in perms:
                for v in list(orbit):
                    if pm[v] not in orbit: orbit.add(pm[v]); changed = True
        sym_ok.append(len(orbit) == len(q) or (len(q) == 4 and any(all(pm[v] != v for v in q) for pm in perms)))
    out['cyclic_by_symmetry'] = all(sym_ok)
    out['pairing_word'] = str(pw)
    return out

T0_LAM0 = None
def t_of_lam0():
    v = -5 * math.sqrt(2)   # v1(0)
    return brentq(lambda t: t ** 3 - t ** -3 - v, 0.3, 0.9, xtol=1e-16)

def shift_poly(dp, delta):
    """the polynomial q(tau) = dp(tau + delta) (float midpoints), as a guess for the next box"""
    c = [complex(float(x.real.mid()), 0) for x in dp.p.coeffs()]
    n = len(c); out = [0.0] * n
    for k in range(n):
        for j in range(k, n):
            out[k] += c[j].real * math.comb(j, k) * delta ** (j - k)
    return TMA(acb_poly([acb(x) for x in out]))

def chain(t_start, t_end, I0, kappa=0.1, wmax=0.02, log=None, budget=None, guess0=None, wprev0=0.0):
    """certify [t_start, t_end] (either direction) by a chain of boxes from a certified d1 interval I0 at t_start"""
    t0 = t_of_lam0(); side = -1 if t_end > t_start else 1
    t = t_start; prevI = I0; guess = (I0[0] + I0[1]) / 2 if guess0 is None else guess0; T00 = time.time(); k = 0; w_prev = wprev0; keff = kappa
    while (t_end - t) * (-side) > 1e-15:
        dist = min(abs(t - t0), abs(1 - t), t)
        w = min(keff * dist, wmax)
        if t < 0.3: w = min(w, (keff / kappa) * 0.02 * t)    # small t: v1 ~ -t^-3
        for attempt in range(6):
            tn = t - side * w
            if (t_end - tn) * (-side) < 0.3 * w: tn = t_end
            ta, tb = (t, tn) if side == -1 else (tn, t)
            # order 10 (16 for t < 0.3) first; on failure the same box again with order 16
            for order in ((None,) if (ta + tb) / 2 < 0.3 else (None, 16)):
                try:
                    g = guess if not isinstance(guess, TMA) else shift_poly(guess, -side * (abs(tn - t) / 2 + w_prev / 2))
                    o, nI, dp = certify_box(ta, tb, prevI, g, side=side, order=order)
                    ok = o['certified']
                    o['nextI'] = nI; o['dp'] = [float(x.real.mid()) for x in dp.p.coeffs()]; o['center'] = (ta + tb) / 2
                except Exception as e:
                    o = dict(t=[ta, tb], order=order, certified=False, error=repr(e)[:200]); ok = False
                o['k'] = k; o['attempt'] = attempt
                if log: print(json.dumps(o), file=log, flush=True)
                if ok: break
            if ok: break
            w /= 2; keff /= 1.5
        if not ok: return False, t
        prevI = nI; guess = dp; w_prev = abs(tn - t); t = tn; k += 1
        if attempt == 0: keff = min(kappa, keff * 1.15)
        if budget and time.time() - T00 > budget: return None, t
    return True, t

w_prev = 0.0

if __name__ == '__main__':
    if sys.argv[1] == 'chain':
        ts, te, i0, i1 = map(float, sys.argv[2:6])
        with open(sys.argv[6], 'a') as f:
            res = chain(ts, te, (i0, i1), log=f)
        print(json.dumps(dict(start=ts, end=te, result=res)))
        sys.exit()
    if sys.argv[1] == 'from-grid':  # chain from a grid point t (string, as in the logs of [P6])
        tstr, te, logf = sys.argv[2], float(sys.argv[3]), sys.argv[4]
        lo, hi, src = CP.d1_record(tstr)
        I0 = (math.nextafter(math.nextafter(float(lo), -math.inf), -math.inf),
              math.nextafter(math.nextafter(float(hi), math.inf), math.inf))   # outward rounding
        with open(logf, 'a') as f:
            res = chain(float(tstr), te, I0, log=f)
        print(json.dumps(dict(start=tstr, end=te, d1_source=src, result=res)))
        sys.exit()
    if sys.argv[1] == 'resume':     # resume a chain from the last certified box of a log
        logf, te = sys.argv[2], float(sys.argv[3])
        last = [json.loads(l) for l in open(logf) if '"certified": true' in l][-1]
        ta_, tb_ = last['t']; side = -1 if te > tb_ - 1e-15 and te > ta_ else 1
        ts = tb_ if side == -1 else ta_
        tmarb.setup((tb_ - ta_) / 2, ORDER)
        g0 = TMA(acb_poly([acb(x) for x in last['dp']]))
        with open(logf, 'a') as f:
            res = chain(ts, te, tuple(last['nextI']), log=f, guess0=g0, wprev0=tb_ - ta_)
        print(json.dumps(dict(start=ts, end=te, result=res)))
        sys.exit()
if __name__ == '__main__':
    ta, tb, p0, p1, dg = map(float, sys.argv[1:6])
    o, nI, _ = certify_box(ta, tb, (p0, p1), dg, verbose=True)
    o['nextI'] = nI
    print(json.dumps(o))

"""Arb (python-flint) port of the certified Heun transport of ode.py / heun_cert.py.

Same equation and the same truncation bound as ode.Equation.step:
  y'' + S(v)/2 y = 0,  S(v) = sum_p k_p/(v-p)^2 + d_p/(v-p),
one step from v0 to v0 + h with the Taylor polynomial of order K of the fundamental matrix
(started at the identity) plus the Gronwall/Cauchy tail of ode.py.  The Taylor coefficients are now
computed with Arb power-series arithmetic: the local solution is the fixed point of
  y = y(0) + y'(0) tau + double integral of (-S/2) y,
and each sweep fixes two more coefficients, so K/2 + 1 sweeps give the exact K-th order polynomial
(in ball arithmetic).  Everything is in Arb balls, so all rounding is accounted for by Arb.

holo=True gives the holomorphic continuation in (t, d1) of the real family (d3 = -d1/2 - i*im
instead of conj(d2)); for real t, d1 the two agree."""
import math, cmath
from flint import acb, arb, acb_series, ctx

K = 48
ctx.prec = 64
ctx.cap = K + 8          # series length cap (python-flint default is 10)
RF = 1 + 1e-12

def A(x): return x if isinstance(x, acb) else acb(x)
def sup(x): return float(abs(x).upper())          # upper bound of |x|
def fmid(x): return complex(float(x.real.mid()), float(x.imag.mid()))
def frad(x): return float(abs(x - acb(fmid(x))).upper())

class ArbEquation:
    def __init__(self, pts, ks, ds, sumd_zero=False):
        self.pts = [A(p) for p in pts]; self.ks = [A(k) for k in ks]; self.ds = [A(d) for d in ds]
        self.pm = [fmid(p) for p in self.pts]; self.pr = [frad(p) for p in self.pts]
        self.ksup = [sup(k) for k in self.ks]; self.dsup = [sup(d) for d in self.ds]
        self.sumd_zero = sumd_zero

    def dist(self, v0):
        return min(max(0.0, abs(v0 - pm) - pr) for pm, pr in zip(self.pm, self.pr))

    def S_series(self, v0, n):
        """S(v0 + tau) as a power series of length n."""
        S = acb_series([0], prec=n)
        for p, k, d in zip(self.pts, self.ks, self.ds):
            g = acb_series([acb(v0) - p, 1], prec=n).inv()
            S = S + g * d + g * g * k
        return S

    def Sbound(self, v0, rho):
        tot = 0.0
        for pm, pr, k, d in zip(self.pm, self.pr, self.ksup, self.dsup):
            dd = abs(v0 - pm) - pr - rho
            assert dd > 0
            tot += k / dd ** 2 + d / dd
        if self.sumd_zero:
            vmin = abs(v0) - rho
            if vmin > 0:
                alt = 0.0
                for pm, pr, k, d in zip(self.pm, self.pr, self.ksup, self.dsup):
                    dd = abs(v0 - pm) - pr - rho
                    alt += k / dd ** 2 + d * (abs(pm) + pr) / (vmin * dd)
                tot = min(tot, alt)
        return tot * RF

    def local_solution(self, v0):
        """Taylor polynomials (coefficient lists, length K+1) of the two solutions with
        (y, y')(v0) = (1, 0) and (0, 1)."""
        n = K + 1
        mS = self.S_series(v0, n) * (-0.5)
        cols = []
        for y0, y1 in ((1, 0), (0, 1)):
            base = acb_series([y0, y1], prec=n)
            y = base
            for _ in range(K // 2 + 1):
                y = base + (mS * y).integral().integral()
                y = acb_series(y.coeffs()[:n], prec=n)
            cols.append(y.coeffs() + [acb(0)] * (n - len(y.coeffs())))
        return cols

    def step(self, v0, h):
        """Transport matrix from v0 to v0 + h (h an acb ball), Y(v0) = I."""
        dist = self.dist(v0); rho = 0.62 * dist
        s = sup(h); q = s / rho
        assert q <= 0.55, (q, v0)
        cols = self.local_solution(v0)
        Sb = self.Sbound(v0, rho)
        tailZ = math.sqrt(2) * math.exp(1 + rho * rho * Sb / 2) * RF * q ** (K + 1) / (1 - q) * RF
        tails = [[tailZ * (1.0, rho)[j] / (1.0, rho)[i] * RF for j in range(2)] for i in range(2)]
        Y = [[None, None], [None, None]]
        for c in range(2):
            co = cols[c]
            y = acb(0); yp = acb(0)
            for m in range(K, -1, -1):
                y = y * h + co[m]
                if m >= 1: yp = yp * h + co[m] * m
            Y[0][c] = y + acb(0, 0) + _err(tails[0][c])
            Y[1][c] = yp + _err(tails[1][c])
        return Y

    def transport(self, Y, path, frac=0.3):
        for a, b in zip(path[:-1], path[1:]):
            v = a
            while True:
                rem = b - v
                if abs(rem) == 0: break
                smax = frac * self.dist(v)
                v_next = b if abs(rem) <= smax else v + rem / abs(rem) * smax
                if v_next == v: break
                h = acb(v_next) - acb(v)
                Y = mmul(self.step(v, h), Y)
                v = v_next
                if v == b: break
        return Y

def _err(r):
    """complex ball centred at 0 containing the disc of radius r"""
    e = arb(0, r)
    return acb(e, e)

def ident(): return [[acb(1), acb(0)], [acb(0), acb(1)]]
def mmul(X, Y): return [[X[i][0] * Y[0][j] + X[i][1] * Y[1][j] for j in range(2)] for i in range(2)]
def minv(X):
    d = X[0][0] * X[1][1] - X[0][1] * X[1][0]
    return [[X[1][1] / d, -X[0][1] / d], [-X[1][0] / d, X[0][0] / d]]
def mtr(X): return X[0][0] + X[1][1]

def make_eq(t, d1, holo=False):
    """The (2,2,3,2) quotient Heun equation of [P6] (cone angle pi at v1)."""
    t = A(t); d1 = A(d1)
    eps = t * t * t
    v1 = eps - 1 / eps
    k1 = acb(3) / 8; k2 = acb(3) / 8
    im = (k1 + acb(3) / 4 - acb(4) / 9 + d1 * v1) / 4
    d2 = -d1 / 2 + im * acb(0, 1)
    d3 = (-d1 / 2 - im * acb(0, 1)) if holo else d2.conjugate()
    E = ArbEquation([v1, acb(0, 2), acb(0, -2)], [k1, k2, k2], [d1, d2, d3], sumd_zero=True)
    return E, v1

def polygon(c, r, th0, m=24):
    return [c + r * cmath.exp(1j * (th0 + 2 * math.pi * k / m)) for k in range(m + 1)]

def loop_path(base, p, r, m=24):
    a = p + r * (base - p) / abs(base - p)
    th0 = cmath.phase(a - p)
    poly = polygon(p, r, th0, m); poly[0] = a; poly[-1] = a
    return [base] + poly + [base]

def monodromy(E, v1mid, base=0.0):
    sing = [v1mid, 2j, -2j]
    Ms = []
    for p in sing:
        others = [q for q in sing if q != p]
        r = 0.35 * min(abs(p - base), min(abs(p - q) for q in others))
        Ms.append(E.transport(ident(), loop_path(base, p, r)))
    return Ms


# ---------------------------------------------------------------------------------------------
# Taylor-model version: parameters enter as tmarb.TMA (univariate Taylor models in t of order N)
import tmarb
from tmarb import TMA

class TMEquation(ArbEquation):
    """Same equation and tail bound; coefficients are Taylor models.  K and frac chosen for speed:
    the Taylor recursion costs O(K^2) Taylor-model products per step."""
    def __init__(self, pts, ks, ds, sumd_zero=False, K=20, frac=0.12):
        self.pts = pts; self.ks = ks; self.ds = ds; self.K = K; self.frac = frac
        def mr(x):
            if isinstance(x, TMA): b = x.ball()
            else: b = acb(x)
            return fmid(b), frad(b)
        pr = [mr(p) for p in pts]
        self.pm = [a for a, _ in pr]; self.pr = [b for _, b in pr]
        self.ksup = [mr(k)[1] + abs(mr(k)[0]) for k in ks]; self.dsup = [mr(d)[1] + abs(mr(d)[0]) for d in ds]
        self.sumd_zero = sumd_zero

    def S_coeffs(self, v0, n):
        out = [TMA.of(0) for _ in range(n + 1)]
        for p, k, d in zip(self.pts, self.ks, self.ds):
            g = 1 / (acb(v0) - p) if not isinstance(p, TMA) else (TMA.of(acb(v0)) - p).inv()
            gp = g; sign = 1
            for j in range(n + 1):
                term = d * gp + (gp * g) * (k * (j + 1))
                out[j] = out[j] + (term if sign > 0 else -term)
                gp = gp * g; sign = -sign
        return out

    def step(self, v0, h):
        K = self.K
        dist = self.dist(v0); rho = 0.62 * dist
        hb = h.ball() if isinstance(h, TMA) else h
        s = sup(hb); q = s / rho
        assert q <= 0.55, (q, v0)
        half = [c * (-0.5) for c in self.S_coeffs(v0, K)]
        cols = []
        for y0, y1 in ((1, 0), (0, 1)):
            r0 = [TMA.of(y0), TMA.of(y1)]          # coefficients of y
            for n in range(1, K):                  # y_{n+1} = sum_j (-S_j/2) y_{n-1-j} / (n (n+1))
                acc = TMA.of(0)
                for j in range(n):
                    acc = acc + half[j] * r0[n - 1 - j]
                r0.append(acc * (acb(1) / (n * (n + 1))))      # Arb enclosure of 1/(n(n+1))
            cols.append(r0)
        Sb = self.Sbound(v0, rho)
        tailZ = math.sqrt(2) * math.exp(1 + rho * rho * Sb / 2) * RF * q ** (K + 1) / (1 - q) * RF
        tails = [[tailZ * (1.0, rho)[j] / (1.0, rho)[i] * RF for j in range(2)] for i in range(2)]
        Y = [[None, None], [None, None]]
        for c in range(2):
            co = cols[c]
            y = TMA.of(0); yp = TMA.of(0)
            for m in range(K, -1, -1):
                y = y * h + co[m]
                if m >= 1: yp = yp * h + co[m] * m
            Y[0][c] = y.add_rad(tails[0][c]); Y[1][c] = yp.add_rad(tails[1][c])
        return Y

    def transport(self, Y, path, frac=None):
        frac = self.frac if frac is None else frac
        return ArbEquation.transport(self, Y, path, frac)

def make_eq_tm(t, d1, holo=False, K=20, frac=0.12):
    t = TMA.of(t) if not isinstance(t, TMA) else t
    d1 = TMA.of(d1) if not isinstance(d1, TMA) else d1
    eps = t * t * t
    v1 = eps - eps.inv()
    k1 = acb(3) / 8; k2 = acb(3) / 8
    im = (d1 * v1 + (k1 + acb(3) / 4 - acb(4) / 9)) * 0.25
    d2 = d1 * (-0.5) + im * acb(0, 1)
    d3 = (d1 * (-0.5) - im * acb(0, 1)) if holo else d2.conj()
    E = TMEquation([v1, acb(0, 2), acb(0, -2)], [k1, k2, k2], [d1, d2, d3], sumd_zero=True, K=K, frac=frac)
    return E, v1

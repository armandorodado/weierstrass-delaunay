"""Univariate Taylor models of order N over Arb, in one real parameter tau in [-R, R], with an optional
exact linear dependence on a second real parameter delta in [-EPS, EPS]:
    x(tau, delta) = p(tau) + delta q(tau) + e,   |e| <= rem,
p, q polynomials of degree <= N with acb ball coefficients, rem a float.
Products keep degrees <= N in tau exactly and the delta-linear part exactly; degree > N terms and the
delta^2 terms are bounded into rem.  (Carrying delta linearly avoids the gross overestimation that results
when a small input uncertainty is pushed through ~10^6 products as a remainder.)
Division and square roots: truncated power series of p in Arb, with a-posteriori remainders, and the exact
first-order delta term.  conj() treats tau and delta as real."""
import math, cmath
from flint import acb, arb, acb_poly, acb_series, ctx

N = 6
R = [0.0]                      # half-width of the tau interval
EPS = [0.0]                    # half-width of the delta interval
RF = 1 + 1e-12

def _sup(x): return float(x.abs_upper())
def _err(r):
    e = arb(0, r); return acb(e, e)

def _absr(poly):
    r = R[0]; rk = 1.0; A = []
    for c in poly.coeffs():
        A.append(_sup(c) * rk); rk *= r
    return A

def _mul_trunc(a, b, A, B):
    """product of polynomials a, b truncated at degree N; bound on |tau| <= R of the dropped part"""
    q = a * b
    high = 0.0
    if q.length() > N + 1:
        suf = [0.0] * (len(B) + 1)
        for j in range(len(B) - 1, -1, -1): suf[j] = suf[j + 1] + B[j]
        for i, x in enumerate(A):
            j0 = N + 1 - i
            if j0 < 0: j0 = 0
            if j0 < len(B): high += x * suf[j0]
        high *= RF * RF
        q = q.truncate(N + 1)
    return q, high

class TMA:
    is_tm = True
    __slots__ = ('p', 'q', 'rem', '_A', '_Aq', '_pb', '_qb', '_b')
    def __init__(self, p, rem=0.0, q=None):
        self.p = p if isinstance(p, acb_poly) else acb_poly(p if isinstance(p, list) else [p])
        self.q = q if (q is None or isinstance(q, acb_poly)) else acb_poly(q if isinstance(q, list) else [q])
        if self.q is not None and self.q.length() == 0: self.q = None
        self.rem = float(rem); self._A = None; self._Aq = None; self._pb = None; self._qb = None; self._b = None
    def absr(self):
        if self._A is None: self._A = _absr(self.p)
        return self._A
    def absrq(self):
        if self._Aq is None: self._Aq = _absr(self.q) if self.q is not None else []
        return self._Aq
    def qbound(self):
        if self._qb is None: self._qb = sum(self.absrq()) * RF
        return self._qb
    def polybound(self):
        """sup over the box of |x - c0 - e| (tau variation of p, plus the delta part)"""
        if self._pb is None: self._pb = (sum(self.absr()[1:]) + EPS[0] * self.qbound()) * RF
        return self._pb
    def bound(self):
        if self._b is None:
            A = self.absr(); self._b = ((A[0] if A else 0.0) + self.polybound() + self.rem) * RF
        return self._b
    @staticmethod
    def of(x):
        return x if isinstance(x, TMA) else TMA(acb_poly([acb(x) if not isinstance(x, acb) else x]))
    @staticmethod
    def param(center):
        return TMA(acb_poly([acb(center), acb(1)]))
    @staticmethod
    def delta():
        return TMA(acb_poly([acb(0)]), 0.0, acb_poly([acb(1)]))
    def coeffs(self):
        c = self.p.coeffs(); return c + [acb(0)] * (N + 1 - len(c))
    def c0(self):
        c = self.p.coeffs(); return c[0] if c else acb(0)
    def ball(self): return self.c0() + _err(self.polybound() + self.rem)
    @property
    def m(self):
        c = self.c0(); return complex(float(c.real.mid()), float(c.imag.mid()))
    def __repr__(self):
        return "TMA(%s, poly %.3g, dq %.3g, rem %.3g)" % (self.c0().str(5, radius=False), self.polybound(),
                                                          EPS[0] * self.qbound(), self.rem)
    def add_rad(self, r): return TMA(self.p, (self.rem + r) * RF, self.q)

    @staticmethod
    def _qadd(a, b, sign=1):
        if a is None: return None if b is None else (b if sign > 0 else -b)
        if b is None: return a
        return a + b if sign > 0 else a - b
    def __add__(self, o):
        if isinstance(o, TMA): return TMA(self.p + o.p, (self.rem + o.rem) * RF, TMA._qadd(self.q, o.q))
        return TMA(self.p + acb(o), self.rem, self.q)
    __radd__ = __add__
    def __neg__(self): return TMA(-self.p, self.rem, -self.q if self.q is not None else None)
    def __sub__(self, o):
        if isinstance(o, TMA): return TMA(self.p - o.p, (self.rem + o.rem) * RF, TMA._qadd(self.q, o.q, -1))
        return TMA(self.p - acb(o), self.rem, self.q)
    def __rsub__(self, o): return TMA(acb(o) - self.p, self.rem, -self.q if self.q is not None else None)
    def __mul__(self, o):
        if not isinstance(o, TMA):
            o = acb(o) if not isinstance(o, acb) else o
            return TMA(self.p * o, self.rem * _sup(o) * RF, self.q * o if self.q is not None else None)
        P, high = _mul_trunc(self.p, o.p, self.absr(), o.absr())
        Q = None; e = EPS[0]
        if self.q is not None or o.q is not None:
            if o.q is not None:
                Q, h = _mul_trunc(self.p, o.q, self.absr(), o.absrq()); high += e * h
            if self.q is not None:
                Q2, h = _mul_trunc(self.q, o.p, self.absrq(), o.absr()); high += e * h
                Q = Q2 if Q is None else Q + Q2
            if self.q is not None and o.q is not None:
                high += e * e * self.qbound() * o.qbound()
        rem = high * RF
        if o.rem: rem += self.bound() * o.rem
        if self.rem: rem += o.bound() * self.rem + self.rem * o.rem
        return TMA(P, rem * RF, Q)
    __rmul__ = __mul__
    def inv(self):
        x0 = TMA(self.p)
        y = TMA(acb_poly(acb_series(self.coeffs(), prec=N + 1).inv().coeffs()))
        z0 = x0 * y - 1
        Z0 = z0.bound()
        if not Z0 < 0.5: raise ZeroDivisionError("TMA inv: residual %g" % Z0)
        By = y.bound(); e0 = By * Z0 / (1 - Z0) * RF          # |1/x0 - y| <= e0
        rem = e0; Q = None
        Binv0 = By + e0                                         # sup |1/x0|
        if self.q is not None:
            qq = TMA(self.q) * y * y                            # q y^2
            Q = -qq.p; rem += EPS[0] * qq.rem
            Bq = self.qbound(); W = EPS[0] * Bq * Binv0
            if not W < 0.5: raise ZeroDivisionError("TMA inv: delta part too large %g" % W)
            rem += EPS[0] * Bq * (2 * By * e0 + e0 * e0)        # 1/x0^2 versus y^2
            rem += Binv0 * W * W / (1 - W)                      # delta^2 and higher
            Binv = Binv0 / (1 - W)
        else:
            Binv = Binv0
        if self.rem:
            tt = self.rem * Binv
            if not tt < 0.5: raise ZeroDivisionError("TMA inv: remainder too large %g" % tt)
            rem += self.rem * Binv * Binv / (1 - tt)
        return TMA(y.p, rem * RF, Q)
    def __truediv__(self, o):
        if isinstance(o, TMA): return self * o.inv()
        return self * (1 / (acb(o) if not isinstance(o, acb) else o))
    def __rtruediv__(self, o): return TMA.of(o) * self.inv()
    def _map(self, f):
        return TMA(acb_poly([f(x) for x in self.p.coeffs()]), self.rem,
                   acb_poly([f(x) for x in self.q.coeffs()]) if self.q is not None else None)
    def conj(self): return self._map(lambda x: x.conjugate())
    conjugate = conj
    def real(self): return self._map(lambda x: acb(x.real))
    def imag(self): return self._map(lambda x: acb(x.imag))

def tsqrt(x):
    if not isinstance(x, TMA): return x.sqrt()
    m0 = x.m; th = cmath.phase(m0) if m0 != 0 else 0.0
    rot = acb(complex(math.cos(-th), math.sin(-th))); rot2 = acb(complex(math.cos(th / 2), math.sin(th / 2)))
    c = [ci * rot for ci in x.coeffs()]        # p e^{-i th}: centre on the positive real axis
    s = TMA(acb_poly([ci * rot2 for ci in acb_series(c, prec=N + 1).sqrt().coeffs()]))
    x0 = TMA(x.p)
    sinv = s.inv()
    z = x0 * sinv * sinv - 1
    Z = z.bound()
    if not Z < 0.5: raise ValueError("TMA sqrt: residual %g" % Z)
    rem = s.bound() * Z * RF                                    # |sqrt(x0) - s| <= |s| Z  (|sqrt(1+z)-1| <= |z|)
    A = x.absr(); A0 = A[0] if A else 0.0
    xinf = A0 - sum(A[1:]) - EPS[0] * x.qbound() - x.rem       # lower bound of |x| on the box
    if not xinf > 0: raise ValueError("TMA sqrt: range contains 0")
    Q = None
    if x.q is not None:
        hq = TMA(x.q) * sinv * 0.5                              # q / (2 s)
        Q = hq.p; rem += EPS[0] * hq.rem
        Bq = x.qbound()
        # |1/sqrt(x0) - 1/s| <= |1/s| (|1/sqrt(1+z) - 1|) <= |1/s| Z/(1-Z)
        rem += EPS[0] * Bq * 0.5 * sinv.bound() * Z / (1 - Z)
        rem += (EPS[0] * Bq) ** 2 / (8 * xinf ** 1.5)           # |f''| = |x|^{-3/2}/4
    if x.rem:
        rem += x.rem / (2 * math.sqrt(xinf))
    return TMA(s.p, rem * RF, Q)

def setup(halfwidth, order=None):
    global N
    R[0] = float(halfwidth)
    if order is not None: N = order

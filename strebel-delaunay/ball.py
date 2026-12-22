"""Minimal rigorous complex ball arithmetic in IEEE double precision.

A Ball is the closed disc {z : |z - m| <= r}.  Every operation returns a ball that contains the
exact result for all inputs in the argument balls.  The midpoint is computed in floating point;
the radius accounts for the input radii (exact first-order + second-order terms) and for the
floating-point error of the midpoint, inflated by a generous relative factor.

Trusted primitives: IEEE-754 +,-,*,/ and sqrt (correctly rounded), and the libm functions
exp, expm1, cos, sin, cosh, acos, which are assumed accurate to within LIBM_TOL (absolute, in the
ranges used; glibc is accurate to a few ulp).  This is the only non-elementary assumption.
"""
import cmath, math

EPS = 2.0 ** -50          # 8 unit roundoffs: covers the few roundings in one midpoint/radius computation
TINY = 1e-300
LIBM_TOL = 1e-13          # absolute slack for libm transcendental functions


def _pad(m, r):
    return (r + EPS * abs(m)) * (1 + EPS) + TINY


class Ball:
    __slots__ = ('m', 'r')

    def __init__(self, m, r=0.0):
        self.m = complex(m)
        self.r = float(r)

    # -- conversions
    @staticmethod
    def of(x):
        return x if (isinstance(x, Ball) or getattr(x, 'is_jet', False) or getattr(x, 'is_tm', False)) else Ball(x, 0.0)

    def __repr__(self):
        return f"Ball({self.m:.15g} +- {self.r:.3g})"

    # -- bounds
    def sup(self):          # upper bound of |z|
        return (abs(self.m) + self.r) * (1 + EPS)

    def inf(self):          # lower bound of |z|
        return max(0.0, (abs(self.m) - self.r) * (1 - EPS))

    def re(self):           # real interval (lo, hi)
        return (self.m.real - self.r * (1 + EPS) - TINY, self.m.real + self.r * (1 + EPS) + TINY)

    def im(self):
        return (self.m.imag - self.r * (1 + EPS) - TINY, self.m.imag + self.r * (1 + EPS) + TINY)

    def contains0(self):
        return abs(self.m) <= self.r * (1 + EPS)

    # -- arithmetic
    def __add__(self, o):
        if getattr(o, 'is_jet', False) or getattr(o, 'is_tm', False): return NotImplemented
        o = Ball.of(o); m = self.m + o.m
        return Ball(m, _pad(m, self.r + o.r))
    __radd__ = __add__

    def __neg__(self):
        return Ball(-self.m, self.r)

    def __sub__(self, o):
        if getattr(o, 'is_jet', False) or getattr(o, 'is_tm', False): return NotImplemented
        o = Ball.of(o); m = self.m - o.m
        return Ball(m, _pad(m, self.r + o.r))

    def __rsub__(self, o):
        if getattr(o, 'is_jet', False) or getattr(o, 'is_tm', False): return NotImplemented
        return Ball.of(o) - self

    def __mul__(self, o):
        if getattr(o, 'is_jet', False) or getattr(o, 'is_tm', False): return NotImplemented
        o = Ball.of(o); m = self.m * o.m
        r = abs(self.m) * o.r + abs(o.m) * self.r + self.r * o.r
        return Ball(m, _pad(m, r) + EPS * abs(self.m) * abs(o.m))
    __rmul__ = __mul__

    def inv(self):
        a = abs(self.m)
        if a <= self.r * (1 + 1e-12):
            raise ZeroDivisionError("ball contains 0")
        m = 1 / self.m
        r = self.r / (a * (a - self.r))
        return Ball(m, _pad(m, r))

    def __truediv__(self, o):
        if getattr(o, 'is_jet', False) or getattr(o, 'is_tm', False): return NotImplemented
        return self * Ball.of(o).inv()

    def __rtruediv__(self, o):
        if getattr(o, 'is_jet', False) or getattr(o, 'is_tm', False): return NotImplemented
        return Ball.of(o) * self.inv()

    def conj(self):
        return Ball(self.m.conjugate(), self.r)

    def __pow__(self, k):
        assert isinstance(k, int) and k >= 0
        out = Ball(1.0); b = self
        while k:
            if k & 1: out = out * b
            b = b * b; k >>= 1
        return out


def bsqrt(x, ref=None):
    """Square root on the branch whose value at the midpoint is closest to ref (default principal).
    Valid because sqrt(1+e) (principal) satisfies |sqrt(1+e)-1| <= |e| for |e| <= 1."""
    x = Ball.of(x)
    a = abs(x.m)
    if not (x.r < a):
        raise ValueError("sqrt: ball reaches 0")
    m = cmath.sqrt(x.m)
    if ref is not None and abs(-m - ref) < abs(m - ref):
        m = -m
    r = x.r / abs(m) if abs(m) > 0 else float('inf')
    return Ball(m, _pad(m, r))


def bexp(x):
    x = Ball.of(x); m = cmath.exp(x.m)
    return Ball(m, _pad(m, abs(m) * math.expm1(x.r) * (1 + 1e-12)) + LIBM_TOL * abs(m))


def bcos(x):
    """|cos z - cos m| <= |sin m| r + (r^2/2) cosh(|Im m| + r)  (Taylor, second order)."""
    x = Ball.of(x); m = cmath.cos(x.m); dm = abs(cmath.sin(x.m)) + LIBM_TOL
    bound = math.cosh(abs(x.m.imag) + x.r)
    return Ball(m, _pad(m, dm * x.r + 0.5 * x.r * x.r * bound) + LIBM_TOL * (1 + abs(m)))


def bsin(x):
    """|sin z - sin m| <= |cos m| r + (r^2/2) cosh(|Im m| + r)."""
    x = Ball.of(x); m = cmath.sin(x.m); dm = abs(cmath.cos(x.m)) + LIBM_TOL
    bound = math.cosh(abs(x.m.imag) + x.r)
    return Ball(m, _pad(m, dm * x.r + 0.5 * x.r * x.r * bound) + LIBM_TOL * (1 + abs(m)))


def bcosh_real(x):
    """x real ball (imag part ignored after check) -> real ball cosh."""
    lo, hi = x.re()
    vals = [math.cosh(lo), math.cosh(hi)]
    vmax = max(vals) * (1 + 1e-13) + LIBM_TOL
    vmin = 1.0 if lo <= 0 <= hi else min(vals) * (1 - 1e-13) - LIBM_TOL
    return Ball((vmax + vmin) / 2, (vmax - vmin) / 2)


def bacos(x):
    """Real ball x within [-1, 1] -> real ball acos(x)."""
    lo, hi = x.re()
    if lo < -1 or hi > 1:
        raise ValueError("acos domain: %r" % ((lo, hi),))
    a, b = math.acos(hi), math.acos(lo)
    return Ball((a + b) / 2, (b - a) / 2 + LIBM_TOL)


def bacosh(x):
    lo, hi = x.re()
    if lo < 1: raise ValueError("acosh domain")
    a, b = math.acosh(lo), math.acosh(hi)
    return Ball((a + b) / 2, (b - a) / 2 + LIBM_TOL * (1 + b))


def real_part(x):
    lo, hi = x.re(); return Ball((lo + hi) / 2, (hi - lo) / 2)


def hull(*bs):
    """Smallest (approx) ball containing all given balls."""
    cs = [b.m for b in bs]
    c = sum(cs) / len(cs)
    r = max(abs(b.m - c) + b.r for b in bs)
    return Ball(c, _pad(c, r))


PI = Ball(math.pi, 4.5e-16)

# ---- 2x2 matrices of balls (list of lists)
def mat(a, b, c, d): return [[Ball.of(a), Ball.of(b)], [Ball.of(c), Ball.of(d)]]
def mmul(X, Y): return [[X[i][0] * Y[0][j] + X[i][1] * Y[1][j] for j in range(2)] for i in range(2)]
def mtr(X): return X[0][0] + X[1][1]
def mdet(X): return X[0][0] * X[1][1] - X[0][1] * X[1][0]
def minv(X):
    d = mdet(X).inv()
    return [[X[1][1] * d, -X[0][1] * d], [-X[1][0] * d, X[0][0] * d]]
def mnorm_sup(X):   # upper bound of Frobenius norm (>= operator norm)
    return math.sqrt(sum(X[i][j].sup() ** 2 for i in range(2) for j in range(2))) * (1 + EPS)

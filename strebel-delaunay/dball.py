"""Complex ball arithmetic with Decimal midpoints (34 significant digits, correctly rounded
operations from Python's decimal module = IEEE 754-2008 decimal128) and float radii (upper bounds).
Same interface as ball.Ball for the operations used by the ODE and group computations."""
import math, cmath
from decimal import Decimal as Dec, getcontext

getcontext().prec = 34
EPSD = 1e-31          # relative error bound for one complex operation (>> 10^-33)
RF = 1 + 1e-14        # inflation of float radius computations
ZERO = Dec(0); ONE = Dec(1); HALF = Dec('0.5')


def _f(x):  # Decimal -> float (approx, for bounds only)
    return float(x)


class Ball:
    __slots__ = ('x', 'y', 'r')

    def __init__(self, m=0.0, r=0.0, y=None):
        if y is not None:                       # internal: Ball(xDec, r, yDec)
            self.x, self.y, self.r = m, y, float(r); return
        if isinstance(m, Ball):
            self.x, self.y, self.r = m.x, m.y, m.r + float(r); return
        m = complex(m)
        self.x, self.y, self.r = Dec(m.real), Dec(m.imag), float(r)

    @staticmethod
    def of(v):
        return v if isinstance(v, Ball) else Ball(v)

    @property
    def m(self):
        return complex(float(self.x), float(self.y))

    def absm(self):
        return math.hypot(float(self.x), float(self.y))

    def __repr__(self):
        return "DBall(%s%+si +- %.3g)" % (format(self.x, '.20g'), format(self.y, '.20g'), self.r)

    def sup(self): return (self.absm() + self.r) * RF + 1e-300
    def inf(self): return max(0.0, (self.absm() - self.r) / RF - 1e-300)
    def re(self):
        e = self.r * RF + 1e-300 + 2.3e-16 * abs(float(self.x))
        return (float(self.x) - e, float(self.x) + e)
    def im(self):
        e = self.r * RF + 1e-300 + 2.3e-16 * abs(float(self.y))
        return (float(self.y) - e, float(self.y) + e)
    def contains0(self): return self.absm() <= self.r * RF

    def _mk(self, x, y, r):
        return Ball(x, (r + EPSD * math.hypot(float(x), float(y))) * RF + 1e-300, y)

    def __add__(self, o):
        o = Ball.of(o); return self._mk(self.x + o.x, self.y + o.y, self.r + o.r)
    __radd__ = __add__
    def __sub__(self, o):
        o = Ball.of(o); return self._mk(self.x - o.x, self.y - o.y, self.r + o.r)
    def __rsub__(self, o): return Ball.of(o) - self
    def __neg__(self): return Ball(-self.x, self.r, -self.y)

    def __mul__(self, o):
        if not isinstance(o, Ball):
            if isinstance(o, (int, float)) and not isinstance(o, bool):
                c = Dec(o)
                return self._mk(self.x * c, self.y * c, self.r * abs(o) + EPSD * self.absm() * abs(o))
            o = Ball(o)
        a, b = self.absm(), o.absm()
        x = self.x * o.x - self.y * o.y
        y = self.x * o.y + self.y * o.x
        return self._mk(x, y, a * o.r + b * self.r + self.r * o.r + EPSD * a * b)
    __rmul__ = __mul__

    def inv(self):
        a = self.absm()
        if a <= self.r * (1 + 1e-12): raise ZeroDivisionError("ball contains 0")
        den = self.x * self.x + self.y * self.y
        x, y = self.x / den, -self.y / den
        return self._mk(x, y, self.r / (a * (a - self.r)) + EPSD / a)
    def __truediv__(self, o): return self * Ball.of(o).inv()
    def __rtruediv__(self, o): return Ball.of(o) * self.inv()
    def conj(self): return Ball(self.x, self.r, -self.y)
    def __pow__(self, k):
        out = Ball(1); b = self
        while k:
            if k & 1: out = out * b
            b = b * b; k >>= 1
        return out


def bsqrt(z, ref=None):
    z = Ball.of(z); a = z.absm()
    if not z.r < a: raise ValueError("sqrt: ball reaches 0")
    mod = (z.x * z.x + z.y * z.y).sqrt()
    # stable form: compute the larger component by the cancellation-free formula, the other from it
    if z.x >= 0:
        xr = ((mod + z.x) * HALF).sqrt()
        yr = z.y / (2 * xr) if xr != 0 else ZERO
    else:
        yr = ((mod - z.x) * HALF).sqrt()
        if z.y < 0: yr = -yr
        xr = z.y / (2 * yr)
    if ref is not None:
        mm = complex(float(xr), float(yr))
        if abs(-mm - ref) < abs(mm - ref): xr, yr = -xr, -yr
    sm = math.sqrt(a)
    return Ball(xr, (z.r / sm + 4 * EPSD * sm) * RF + 1e-300, yr)


def to_float_ball(b):
    import ball as fb
    return fb.Ball(b.m, b.r + 1e-16 * b.absm() * 2)


def real_part(b):
    return Ball(b.x, b.r, ZERO)

# 2x2 matrices
def mmul(X, Y): return [[X[i][0] * Y[0][j] + X[i][1] * Y[1][j] for j in range(2)] for i in range(2)]
def mtr(X): return X[0][0] + X[1][1]
def mdet(X): return X[0][0] * X[1][1] - X[0][1] * X[1][0]
def minv(X):
    d = mdet(X).inv()
    return [[X[1][1] * d, -X[0][1] * d], [-X[1][0] * d, X[0][0] * d]]
def mnorm_sup(X):
    return math.sqrt(sum(X[i][j].sup() ** 2 for i in range(2) for j in range(2))) * RF

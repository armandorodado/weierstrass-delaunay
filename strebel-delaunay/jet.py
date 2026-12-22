"""First-order jets over complex balls: value and partial derivatives w.r.t. k real parameters.
Evaluated with parameter balls, each component encloses the corresponding function / partial
derivative over the whole parameter box (forward-mode differentiation in ball arithmetic)."""
import ball as B
from ball import Ball

class Jet:
    is_jet = True
    __slots__ = ('v', 'd')

    def __init__(self, v, d):
        self.v = Ball.of(v); self.d = list(d)

    @staticmethod
    def const(x, k):
        return x if isinstance(x, Jet) else Jet(Ball.of(x), [Ball(0)] * k)

    @staticmethod
    def var(x, i, k):
        return Jet(Ball.of(x), [Ball(1) if j == i else Ball(0) for j in range(k)])

    def _k(self): return len(self.d)
    def _c(self, o): return Jet.const(o, self._k())

    # value-level queries (used for branch decisions and checks)
    @property
    def m(self): return self.v.m
    @property
    def r(self): return self.v.r
    def sup(self): return self.v.sup()
    def inf(self): return self.v.inf()
    def re(self): return self.v.re()
    def im(self): return self.v.im()
    def contains0(self): return self.v.contains0()
    def __repr__(self): return "Jet(%r; %r)" % (self.v, self.d)

    def __add__(self, o):
        o = self._c(o); return Jet(self.v + o.v, [a + b for a, b in zip(self.d, o.d)])
    __radd__ = __add__
    def __neg__(self): return Jet(-self.v, [-a for a in self.d])
    def __sub__(self, o):
        o = self._c(o); return Jet(self.v - o.v, [a - b for a, b in zip(self.d, o.d)])
    def __rsub__(self, o): return self._c(o) - self
    def __mul__(self, o):
        if isinstance(o, (int, float)) and not isinstance(o, bool):
            return Jet(self.v * o, [a * o for a in self.d])
        o = self._c(o)
        return Jet(self.v * o.v, [self.v * b + a * o.v for a, b in zip(self.d, o.d)])
    __rmul__ = __mul__
    def inv(self):
        iv = self.v.inv(); m2 = -(iv * iv)
        return Jet(iv, [m2 * a for a in self.d])
    def __truediv__(self, o): return self * self._c(o).inv()
    def __rtruediv__(self, o): return self._c(o) * self.inv()
    def conj(self): return Jet(self.v.conj(), [a.conj() for a in self.d])   # valid for real parameters
    def __pow__(self, k):
        out = Jet.const(Ball(1), self._k()); b = self
        while k:
            if k & 1: out = out * b
            b = b * b; k >>= 1
        return out

def _sqrt(x, ref=None):
    if getattr(x, 'is_tm', False):
        import tm; return tm.tsqrt(x, ref)
    return B.bsqrt(x, ref)

def _real(x):
    if getattr(x, 'is_tm', False):
        import tm; return tm.treal(x)
    return B.real_part(x)

def jsqrt(x, ref=None):
    if not isinstance(x, Jet): return _sqrt(x, ref)
    s = _sqrt(x.v, ref); h = (s * 2).inv()
    return Jet(s, [h * a for a in x.d])

def jreal(x):
    if not isinstance(x, Jet): return _real(x)
    return Jet(_real(x.v), [_real(a) for a in x.d])   # real parameters

def comp(x, i):
    """Component i (0 = value, 1.. = partials) as a Ball."""
    if not isinstance(x, Jet): return x if i == 0 else Ball(0)
    return x.v if i == 0 else x.d[i - 1]

"""First-order Taylor models over complex balls in P real parameters tau_i in [-w_i, w_i]:
x = c0 + sum_i c_i tau_i + E,  |E| <= rem.  Linear parameter dependence is propagated exactly, so
long products (transport) do not wrap the parameter box; only second-order terms enter rem."""
import math
import ball as B
from ball import Ball

W = [0.0, 0.0]          # half-widths of the parameter box (set by the caller)
RF = 1 + 1e-12

class TM:
    is_tm = True
    __slots__ = ('c0', 'c', 'rem')
    def __init__(self, c0, c=None, rem=0.0):
        self.c0 = Ball.of(c0); self.c = list(c) if c is not None else [Ball(0)] * len(W); self.rem = float(rem)
    @staticmethod
    def of(x):
        if isinstance(x, TM): return x
        return TM(Ball.of(x))
    @staticmethod
    def param(center, i):
        c = [Ball(0)] * len(W); c[i] = Ball(1); return TM(Ball(center), c, 0.0)
    def lin(self):                  # sup |sum c_i tau_i| (+ the c0 radius)
        return sum(ci.sup() * w for ci, w in zip(self.c, W)) * RF
    # ball-like interface (ranges over the box)
    @property
    def m(self): return self.c0.m
    @property
    def r(self): return (self.c0.r + self.lin() + self.rem) * RF
    def ball(self): return Ball(self.c0.m, self.r)
    def sup(self): return self.ball().sup()
    def inf(self): return self.ball().inf()
    def re(self): return self.ball().re()
    def im(self): return self.ball().im()
    def contains0(self): return self.ball().contains0()
    def __repr__(self): return "TM(%r, lin %.3g, rem %.3g)" % (self.c0, self.lin(), self.rem)

    def __add__(self, o):
        if getattr(o, 'is_jet', False): return NotImplemented
        o = TM.of(o); return TM(self.c0 + o.c0, [a + b for a, b in zip(self.c, o.c)], (self.rem + o.rem) * RF)
    __radd__ = __add__
    def __neg__(self): return TM(-self.c0, [-a for a in self.c], self.rem)
    def __sub__(self, o):
        if getattr(o, 'is_jet', False): return NotImplemented
        o = TM.of(o); return TM(self.c0 - o.c0, [a - b for a, b in zip(self.c, o.c)], (self.rem + o.rem) * RF)
    def __rsub__(self, o): return TM.of(o) - self
    def __mul__(self, o):
        if getattr(o, 'is_jet', False): return NotImplemented
        if isinstance(o, (int, float)) and not isinstance(o, bool):
            return TM(self.c0 * o, [a * o for a in self.c], self.rem * abs(o) * RF)
        o = TM.of(o)
        c0 = self.c0 * o.c0
        c = [self.c0 * b + a * o.c0 for a, b in zip(self.c, o.c)]
        la, lb = self.lin(), o.lin()
        rem = (la * lb + (self.c0.sup() + la) * o.rem + (o.c0.sup() + lb) * self.rem + self.rem * o.rem) * RF
        return TM(c0, c, rem)
    __rmul__ = __mul__
    def inv(self):
        a0 = self.c0; ia = a0.inv(); ia2 = ia * ia
        D = self.lin() + self.rem
        xinf = a0.inf() - D
        if xinf <= 0: raise ZeroDivisionError("TM inv: range contains 0")
        # 1/x = 1/a0 - (x-a0)/a0^2 + (x-a0)^2/(a0^2 x)
        rem = (self.rem * ia2.sup() + D * D * ia2.sup() / xinf) * RF
        return TM(ia, [-(ia2 * ci) for ci in self.c], rem)
    def __truediv__(self, o):
        if getattr(o, 'is_jet', False): return NotImplemented
        return self * TM.of(o).inv()
    def __rtruediv__(self, o): return TM.of(o) * self.inv()
    def conj(self): return TM(self.c0.conj(), [a.conj() for a in self.c], self.rem)   # real parameters

def tsqrt(x, ref=None):
    if not isinstance(x, TM): return B.bsqrt(x, ref)
    s0 = B.bsqrt(x.c0, ref)
    D = x.lin() + x.rem
    xb = x.ball()
    # the whole range must avoid the branch cut of the chosen branch near s0: require it to avoid 0
    # and to lie in the half-plane Re(x / x0) > 0 (then sqrt is analytic along every segment)
    if not (D < 0.5 * x.c0.inf()): raise ValueError("TM sqrt: range too wide")
    h = (s0 * 2).inv()
    xinf = x.c0.inf() - D
    rem = (x.rem * h.sup() + D * D / (8 * xinf ** 1.5)) * RF
    return TM(s0, [h * ci for ci in x.c], rem)

def treal(x):
    if not isinstance(x, TM): return B.real_part(x)
    return TM(B.real_part(x.c0), [B.real_part(ci) for ci in x.c], x.rem)

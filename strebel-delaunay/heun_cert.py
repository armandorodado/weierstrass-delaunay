import math, cmath
from ball import Ball, mmul, mtr, minv, mdet, bsqrt, PI
from ode import Equation, ident, polygon

def make_eq(t, n, d1):
    """t, d1: Balls (real).  Quotient (2,2,3,n) Heun equation."""
    t = Ball.of(t); d1 = Ball.of(d1)
    eps = t * t * t
    v1 = eps - eps.inv()
    k1 = Ball((1 - 1 / n ** 2) / 2) if n in (2, 4) else (Ball(1) - Ball(1) / (n * n)) * 0.5
    k2 = Ball(0.375)
    im = (k1 + Ball(0.75) - Ball(4) / 9 + d1 * v1) * 0.25
    d2 = d1 * (-0.5) + im * Ball(1j)
    E = Equation([v1, Ball(2j), Ball(-2j)], [k1, k2, k2], [d1, d2, d2.conj()])
    E.sumd_zero = True      # d1 + d2 + conj(d2) = 0 exactly for real t, d1
    return E, v1

def loop_path(base, p, r, m=24):
    a = p + r * (base - p) / abs(base - p)
    th0 = cmath.phase(a - p)
    poly = polygon(p, r, th0, m); poly[0] = a; poly[-1] = a
    return [base] + poly + [base]

def monodromy(eq, v1mid, base=0.0):
    sing = [v1mid, 2j, -2j]
    Ms = []
    for p in sing:
        others = [q for q in sing if q != p]
        r = 0.35 * min(abs(p - base), min(abs(p - q) for q in others))
        Ms.append(eq.transport(ident(), loop_path(base, p, r)))
    return Ms

if __name__ == '__main__':
    import time, sys
    t0 = time.time()
    eq, v1 = make_eq(0.3, 2, 0.011941055890237716)
    Ms = monodromy(eq, v1.m)
    print('time', time.time() - t0)
    a, b, c = Ms
    print('tr a', mtr(a), 'det a', mdet(a))
    print('tr ab', mtr(mmul(a, b)), 'tr bc', mtr(mmul(b, c)))

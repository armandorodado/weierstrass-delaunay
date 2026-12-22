"""Rigorous geometry from a ball monodromy group of the (2,2,3,n) quotient."""
import math
from ball import Ball, bsqrt, bacos, mmul, minv, mtr, EPS, real_part, PI

def mob_of(M):                      # Moebius matrix acting on f = y2/y1
    return [[M[1][1], M[0][1]], [M[1][0], M[0][0]]]

def act(X, w):
    return (X[0][0] * w + X[0][1]) / (X[1][0] * w + X[1][1])

def fixed_points(X):
    """Roots of C w^2 + (D-A) w - B = 0; numerically stable form, a root may be None if at ~infinity."""
    A, B, C, D = X[0][0], X[0][1], X[1][0], X[1][1]
    disc = (A - D) * (A - D) + B * C * 4
    s = bsqrt(disc)
    E = D - A
    # choose sign making |q| large: q = -(E + sgn s)/2
    q = (E + s) * (-0.5) if abs(E.m + s.m) >= abs(E.m - s.m) else (E - s) * (-0.5)
    r1 = (-B) / q if not q.contains0() else None          # = F/q
    r2 = q / C if not C.contains0() else None
    return r1, r2

def invariant_circle(pair1, pair2):
    p1, q1 = pair1; p2, q2 = pair2
    R1 = p2 * q2.conj() - p1 * q1.conj()
    R2 = p2.conj() * q2 - p1.conj() * q1
    a11, a12 = q2.conj() - q1.conj(), p2 - p1
    a21, a22 = p2.conj() - p1.conj(), q2 - q1
    det = a11 * a22 - a12 * a21
    m = (R1 * a22 - a12 * R2) / det
    R2c = (p1 - m) * (q1.conj() - m.conj())
    lo, hi = R2c.re()
    assert lo > 0, R2c
    rad2 = Ball((lo + hi) / 2, (hi - lo) / 2 + R2c.r)
    return m, rad2

class Disk:
    """Normalised coordinate u = (f - m)/R (developing image inside the circle) or R/(f-m) (outside)."""
    def __init__(self, m, rad2, base_f=Ball(0)):
        self.m = m; self.R = bsqrt(rad2)
        d = (base_f - m)
        if d.sup() ** 2 < rad2.re()[0]:
            self.inside = True
        elif d.inf() ** 2 > rad2.re()[1]:
            self.inside = False
        else:
            raise ValueError("base point on circle")
    def u(self, f):
        return (f - self.m) / self.R if self.inside else self.R / (f - self.m)
    def u_from(self, num, den):      # f = num/den, avoiding division by den when possible
        if self.inside:
            return (num - self.m * den) / (den * self.R)
        return (den * self.R) / (num - self.m * den)

def abs2(u):
    v = u * u.conj(); lo, hi = v.re(); return Ball((lo + hi) / 2, (hi - lo) / 2)

def cosh_dist(u1, u2):
    a1, a2 = abs2(u1), abs2(u2)
    assert a1.re()[1] < 1 and a2.re()[1] < 1
    return Ball(1) + abs2(u1 - u2) * 2 / ((Ball(1) - a1) * (Ball(1) - a2))

def sinh_from_cosh(ch):
    v = real_part(ch * ch - 1); return bsqrt(v)

def angle(ch_opp, ch_b, ch_c):
    """Angle opposite side a, from cosh of the three sides."""
    sb, sc = sinh_from_cosh(ch_b), sinh_from_cosh(ch_c)
    cosA = real_part((ch_b * ch_c - ch_opp) / (sb * sc))
    return bacos(cosA)

def klein(u):
    return u * 2 / (Ball(1) + abs2(u))

def orient(p, q, r):
    """Sign of the orientation of the hyperbolic triangle pqr (Klein model)."""
    kp, kq, kr = klein(p), klein(q), klein(r)
    x = (kq - kp) * (kr - kp).conj()
    lo, hi = x.im()
    # Im((q-p) conj(r-p)) < 0  <=> ccw
    if hi < 0: return +1
    if lo > 0: return -1
    return 0

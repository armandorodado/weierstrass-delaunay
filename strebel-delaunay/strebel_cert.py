"""Certified Strebel zigzag coordinate on the D3 family (quotient differential in w = z^3).

J(s, eps) = int_path sqrt(Psi_{eps,s}) dw over a path in the open upper half plane from w1 to w2,
Psi = |A| (w-w1)(w-w2) / (9 w (w-eps)^2 (1+eps w)^2),  |A| = 9(1+eps^2)^2/(4 pi^2 (1-eps^2-s eps)).
Path: w = w1 + D sig + i kap D sig(1-sig), sig = (1-cos(pi x))/2, x in [0,1]  (removes the endpoint
square-root singularities).  Quadrature: Gauss-Legendre on subintervals with the Bernstein-ellipse
error bound |E| <= h (64/15) M rho^{-2n}/(rho^2-1) (Trefethen, ATAP Thm 19.3), M bounded by ball
evaluation on a cover of the ellipse; nodes/weights enclosed rigorously (sign change of P_n).
"""
import math, cmath
import numpy as np
from ball import Ball, bsqrt, bcos, bsin, PI, real_part, hull

NG = 16

def legendre(n, x):
    p0, p1 = Ball(1), x
    for k in range(1, n):
        p0, p1 = p1, ((2 * k + 1) * x * p1 - k * p0) * (1.0 / (k + 1))
    return p0, p1     # P_{n-1}, P_n

def gauss_nodes(n):
    """Nodes: sign change of P_n at x -+ d (point evaluations).  Weights: w = 2(1-x^2)/(n P_{n-1}(x))^2,
    with P_{n-1} on the node interval enclosed by P_{n-1}(mid) +- d * n(n-1)/2 (Markov's inequality)."""
    xs, ws = np.polynomial.legendre.leggauss(n)
    out = []
    for x in xs:
        d = 1e-15
        while True:
            lo = legendre(n, Ball(x - d))[1].re(); hi = legendre(n, Ball(x + d))[1].re()
            if (lo[1] < 0 and hi[0] > 0) or (lo[0] > 0 and hi[1] < 0): break
            d *= 2
            assert d < 1e-8
        xb = Ball(x, d)
        pm1 = legendre(n, Ball(x))[0]
        pm1 = Ball(pm1.m, pm1.r + d * n * (n - 1) / 2 * (1 + 1e-12))
        w = (Ball(1) - xb * xb) * 2 / ((pm1 * n) * (pm1 * n))
        out.append((xb, real_part(w)))
    return out

GN = gauss_nodes(NG)

def csqrt(x, ref=None):
    """Principal sqrt, certified analytic on the ball: the ball must avoid the cut (-inf, 0]."""
    lo, hi = x.re(); ilo, ihi = x.im()
    if ilo <= 0 <= ihi and lo <= 0:
        raise ValueError("sqrt ball meets the branch cut")
    return bsqrt(x, ref)

class Integrand:
    def __init__(self, s, eps, kap=0.5):
        s = Ball.of(s); eps = Ball.of(eps)
        self.eps = eps
        disc = bsqrt(s * s + 4)
        self.w2 = (disc - s) * 0.5
        self.w1 = -(self.w2.inv())
        self.D = self.w2 - self.w1
        den = Ball(1) - eps * eps - s * eps
        assert den.re()[0] > 0
        self.cond_ok = (self.w2 - eps).re()[0] > 0
        self.Aabs = Ball(9) * (Ball(1) + eps * eps) * (Ball(1) + eps * eps) / (PI * PI * 4 * den)
        self.pref = bsqrt(real_part(self.Aabs)) * (1.0 / 3)
        self.kap = Ball(kap)

    def w_float(self, x):
        import math as _m
        sig = (1 - _m.cos(_m.pi * x)) / 2
        return self.w1.m + self.D.m * sig + 1j * self.kap.m * self.D.m * sig * (1 - sig)

    def __call__(self, x, side):
        sig = (Ball(1) - bcos(PI * x)) * 0.5
        sn = bsin(PI * x)
        ik = self.kap * Ball(1j)
        w = self.w1 + self.D * sig + ik * self.D * sig * (Ball(1) - sig)
        root = csqrt((Ball(1) + ik * (Ball(1) - sig)) * (Ball(1) - ik * sig))
        sqw = csqrt(w) if side == 'right' else Ball(1j) * csqrt(-w)
        dw = self.D * (Ball(1) + ik * (Ball(1) - sig * 2))
        val = self.pref * Ball(1j) * self.D * (sn * 0.5) * root * dw * (PI * 0.5) * sn
        return val / ((w - self.eps) * (Ball(1) + self.eps * w) * sqw)

def integrate(F, nsub=40, rho=2.2, ncover=48):
    tot = Ball(0)
    for j in range(nsub):
        a, b = j / nsub, (j + 1) / nsub
        c, h = (a + b) / 2, (b - a) / 2
        wc = F.w_float(c)
        side = 'left' if wc.real < 0 else 'right'
        acc = Ball(0)
        for xb, wb in GN:
            acc = acc + wb * F(Ball(c) + xb * h, side)
        acc = acc * h
        # bound M on the Bernstein ellipse: cover its boundary by balls
        pts = [c + h * (rho * cmath.exp(1j * phi) + cmath.exp(-1j * phi) / rho) / 2
               for phi in np.linspace(0, 2 * math.pi, ncover + 1)]
        M = 0.0
        for p, q in zip(pts[:-1], pts[1:]):
            cen = (p + q) / 2; rad = abs(q - p) / 2 * 1.0000001
            M = max(M, F(Ball(cen, rad), side).sup())
        # analyticity inside the ellipse: evaluate on a cover of the filled ellipse (raises on a pole
        # (inv) or on a ball meeting a branch cut (csqrt))
        a_ax, b_ax = h * (rho + 1 / rho) / 2, h * (rho - 1 / rho) / 2
        nx, ny = 10, 5
        for ix in range(nx):
            for iy in range(ny):
                cx = c - a_ax + (2 * ix + 1) * a_ax / nx; cy = -b_ax + (2 * iy + 1) * b_ax / ny
                rr = math.hypot(a_ax / nx, b_ax / ny) * 1.0000001
                F(Ball(complex(cx, cy), rr), side)
        err = h * 64 / 15 * M * rho ** (-2 * NG) / (rho * rho - 1) * (1 + 1e-12)
        tot = tot + Ball(acc.m, acc.r + err)
    return tot

KAP = [0.5]
NSUB = [40]
def J(s, eps, **kw):
    F = Integrand(s, eps, kap=KAP[0])
    return integrate(F, nsub=NSUB[0], **kw), F

def certify(t, s_float, rel=1e-12):
    t = Ball.of(t); eps = t * t * t
    lo, hi = s_float * (1 + rel), s_float * (1 - rel)    # s < 0
    lo, hi = min(lo, hi), max(lo, hi)
    for _ in range(40):
        Jl, _ = J(lo, eps); Jh, _ = J(hi, eps)
        il, ih = Jl.im(), Jh.im()
        sl = 1 if il[0] > 0 else (-1 if il[1] < 0 else 0)
        sh = 1 if ih[0] > 0 else (-1 if ih[1] < 0 else 0)
        if sl * sh == -1: break
        c = (lo + hi) / 2; w = (hi - lo); lo, hi = c - w, c + w
    else:
        raise RuntimeError("no bracket")
    sb = Ball((lo + hi) / 2, (hi - lo) / 2)
    Jb, F = J(sb, eps)
    assert F.cond_ok, "eps < w2 fails"
    absJ_lo, absJ_hi = Jb.inf(), Jb.sup()
    se = bsqrt(eps)
    b_lo = se.re()[0] * absJ_lo * (1 - 1e-15); b_hi = se.re()[1] * absJ_hi * (1 + 1e-15)
    return dict(s=(lo, hi), b=(b_lo, b_hi), a=(0.5 - b_hi, 0.5 - b_lo))

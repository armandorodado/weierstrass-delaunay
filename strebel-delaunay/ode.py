"""Rigorous transport for y'' + S(v)/2 y = 0, S(v) = sum_p k_p/(v-p)^2 + d_p/(v-p).

Fundamental matrix Y (2x2, columns = solutions, rows = (y, y')).  One step from v0 to v0+h:
  * Taylor coefficients Y_n computed exactly in ball arithmetic from the recurrence
    Y_{n+1} = (1/(n+1)) sum_j A_j Y_{n-j},  A(v) = [[0,1],[-S/2,0]];
  * truncation: if ||A|| <= B on the disc |v-v0| <= rho (rho < distance to singularities), then by
    Gronwall ||Y(v)|| <= ||Y(v0)|| e^{B rho} there, and by Cauchy |(Y_n)_{ij}| <= ||Y(v0)|| e^{B rho}/rho^n.
    Hence the tail for |tau| <= s is at most ||Y(v0)|| e^{B rho} q^{K+1}/(1-q), q = s/rho.
"""
import math, cmath
from ball import Ball, bexp, mnorm_sup, EPS, mmul

K = 48            # Taylor order


class Equation:
    def __init__(self, pts, ks, ds):
        self.pts = [Ball.of(p) for p in pts]
        self.ks = [Ball.of(k) for k in ks]
        self.ds = [Ball.of(d) for d in ds]

    def dist(self, v0):
        return min(max(0.0, abs(v0 - p.m) - p.r) for p in self.pts)

    def S_coeffs(self, v0, n):
        """Taylor coefficients S_0..S_{n} of S at v0 (balls)."""
        out = [Ball(0) for _ in range(n + 1)]
        for p, k, d in zip(self.pts, self.ks, self.ds):
            g = (Ball(v0) - p).inv()          # 1/(v0-p)
            gp = g                            # g^{j+1}
            sign = 1
            for j in range(n + 1):
                # d (-1)^j g^{j+1} + k (j+1) (-1)^j g^{j+2}
                term = d * gp + k * (j + 1) * (gp * g)
                out[j] = out[j] + (term if sign > 0 else -term)
                gp = gp * g; sign = -sign
        return out

    def Sbound(self, v0, rho):
        tot = 0.0
        for p, k, d in zip(self.pts, self.ks, self.ds):
            dd = abs(v0 - p.m) - p.r - rho
            assert dd > 0
            tot += k.sup() / dd ** 2 + d.sup() / dd
        if getattr(self, 'sumd_zero', False):
            # residues sum to 0 (regular at infinity): sum d_p/(v-p) = sum d_p p / (v (v-p))
            vmin = abs(v0) - rho
            if vmin > 0:
                alt = 0.0
                for p, k, d in zip(self.pts, self.ks, self.ds):
                    dd = abs(v0 - p.m) - p.r - rho
                    alt += k.sup() / dd ** 2 + d.sup() * (abs(p.m) + p.r) / (vmin * dd)
                tot = min(tot, alt)
        return tot * (1 + 1e-12)

    def step(self, Y, v0, h, disc=False):
        """Transport Y from v0 to v0+h.  If disc=True also return an enclosure of Y(v) for all
        |v - v0| <= |h| (as a ball matrix)."""
        dist = self.dist(v0)
        rho = 0.62 * dist
        hb = h if isinstance(h, Ball) else Ball(h)
        s = hb.sup()
        q = s / rho
        assert q <= 0.55, (q, v0, h)
        Sc = self.S_coeffs(v0, K)
        half = [c * (-0.5) for c in Sc]
        coeffs = [[row[:] for row in Y]]   # Y_0
        for n in range(K):
            # row0_{n+1} = row1_n/(n+1); row1_{n+1} = sum_j (-S_j/2) row0_{n-j} /(n+1)
            inv = Ball(1) / Ball(n + 1)          # enclosure of 1/(n+1)
            Yn = coeffs[n]
            r0 = [Yn[1][c] * inv for c in range(2)]
            r1 = []
            for c in range(2):
                acc = Ball(0)
                for j in range(n + 1):
                    acc = acc + half[j] * coeffs[n - j][0][c]
                r1.append(acc * inv)
            coeffs.append([r0, r1])
        # scaled system Z = D P D^{-1}, D = diag(1, rho): ||DAD^{-1}|| <= 1/rho + rho|S|/2,
        # so sup ||Z|| <= ||Z(v0)||_F exp(1 + rho^2 |S|/2) on the disc of radius rho.
        assert all(Y[i][j].r == 0 and Y[i][j].m == (1 if i == j else 0) for i in range(2) for j in range(2))
        Sb = self.Sbound(v0, rho)
        tailZ = math.sqrt(2) * math.exp(1 + rho * rho * Sb / 2) * (1 + 1e-12) * q ** (K + 1) / (1 - q) * (1 + 1e-12)
        dsc = (1.0, rho)
        tails = [[tailZ * dsc[j] / dsc[i] * (1 + 1e-12) for j in range(2)] for i in range(2)]
        def horner(tau):
            out = [[None, None], [None, None]]
            for i in range(2):
                for c in range(2):
                    acc = coeffs[K][i][c]
                    for n in range(K - 1, -1, -1):
                        acc = acc * tau + coeffs[n][i][c]
                    out[i][c] = _addrad(acc, tails[i][c])
            return out
        Ynew = horner(hb)
        if disc:
            return Ynew, horner(Ball(0, s))
        return Ynew

    def transport(self, Y, path, frac=0.3, record=False):
        """path: list of points (complex); straight segments between consecutive points.
        Steps of length <= frac * dist.  If record, also return list of (v0, h, disc-enclosure)."""
        rec = []
        for a, b in zip(path[:-1], path[1:]):
            v = a
            while True:
                rem = b - v
                if abs(rem) == 0: break
                smax = frac * self.dist(v)
                v_next = b if abs(rem) <= smax else v + rem / abs(rem) * smax
                if v_next == v: break
                # exact step: h is the ball difference of the two (exact, float) endpoints, so the next
                # step starts exactly where this one ended
                h = Ball(v_next) - Ball(v)
                if record:
                    P, Pd = self.step(ident(), v, h, disc=True)
                    Yn = mmul(P, Y); Yd = mmul(Pd, Y)
                    rec.append((v, h.m, Yd, Y, Yn))
                else:
                    Yn = mmul(self.step(ident(), v, h), Y)
                Y = Yn
                v = v_next
                if v == b: break
        return (Y, rec) if record else Y


def _addrad(x, r):
    if getattr(x, 'is_tm', False):
        from tm import TM
        return TM(x.c0, x.c, (x.rem + r) * (1 + 1e-12))
    return Ball(x.m, x.r + r)


def ident():
    return [[Ball(1), Ball(0)], [Ball(0), Ball(1)]]


def polygon(c, r, th0, m=24, turns=1):
    return [c + r * cmath.exp(1j * (th0 + 2 * math.pi * turns * k / m)) for k in range(m + 1)]

"""Complex lambda: (2,2,2,3) orbifold with cone points 0, c, c' (order 2), inf (order 3); flexes over w.
Affine normalisation u -> alpha u + beta with c -> 2i, c' -> -2i.  Complex accessory parameter d1 fixed by
Im tr(ab) = Im tr(bc) = 0 (real character); continuation in lambda from a real value."""
import sys, math, cmath, json
import os
HERE = os.path.dirname(os.path.abspath(__file__))
P6 = os.path.normpath(os.path.join(HERE, '..', '..', 'strebel-delaunay'))   # Paper 6 certified code
CERT = os.path.normpath(os.path.join(HERE, '..', 'certificate'))
sys.path.insert(0, P6)
import numpy as np
from scipy.optimize import fsolve
from ball import Ball, mmul, mtr
from ode import Equation, ident
from heun_cert import monodromy
from geom_cert import mob_of
from delaunay_point import normalise
import g3delaunay as G

def cone_pts(lam):
    a = 27*(lam-2)**3; b = 2*(lam-2)**2*(2*lam+5); cc = -(lam+2)
    disc = cmath.sqrt(b*b-4*a*cc)
    return (-b+disc)/(2*a), (-b-disc)/(2*a)
def norm_data(lam, prev=None):
    c1, c2 = cone_pts(lam)
    if prev is None and c1.imag < c2.imag: c1, c2 = c2, c1
    if prev is not None and abs(c1-prev[0]) > abs(c2-prev[0]): c1, c2 = c2, c1
    alpha = 4j/(c1-c2); beta = 2j-alpha*c1
    w = -lam/(3*(lam-2)**2)
    return c1, c2, beta, alpha*w+beta          # v1 = image of 0, w'
def make_eq_v(v1, d1):
    k = Ball(0.375)
    v1b = Ball(v1); d1b = Ball(d1)
    im = (k + Ball(0.75) - Ball(4)/9 + d1b*v1b)*0.25
    d2 = d1b*(-0.5) + im*Ball(1j); d3 = d1b*(-0.5) - im*Ball(1j)
    E = Equation([v1b, Ball(2j), Ball(-2j)], [k, k, k], [d1b, d2, d3]); E.sumd_zero = True
    return E
def traces(v1, d1):
    E = make_eq_v(v1, d1); a, b, c = monodromy(E, v1)
    return mtr(mmul(a, b)).m, mtr(mmul(b, c)).m, mtr(mmul(c, a)).m, (E, a, b, c)
def solve_d1(v1, guess):
    def f(x):
        try:
            tr = traces(v1, complex(x[0], x[1])); return [tr[0].imag, tr[1].imag]
        except (OverflowError, ZeroDivisionError, AssertionError, ValueError):
            return [1e6, 1e6]
    x, info, ier, msg = fsolve(f, [guess.real, guess.imag], full_output=True, xtol=1e-14)
    return complex(x[0], x[1]), ier
def continuation(lam_target, lam0=0.5, steps=24):
    t0 = G.t_of_v1(G.v1_of_lam(lam0))
    from run_point import find_root
    d1 = complex(find_root(t0, 2, G.d1_guess(t0)))
    c1, c2, v1, wp = norm_data(lam0)
    assert abs(v1 - G.v1_of_lam(lam0)) < 1e-9, (v1, G.v1_of_lam(lam0))
    prev = (c1, c2); d1prev = None; v1prev = v1
    for k in range(1, steps+1):
        lam = lam0 + (lam_target-lam0)*k/steps
        c1, c2, v1, wp = norm_data(lam, prev); prev = (c1, c2)
        guess = d1 if d1prev is None else d1 + (d1-d1prev)
        d1new, ier = solve_d1(v1, guess)
        d1prev, d1 = d1, d1new
        tab, tbc, tca, _ = traces(v1, d1)
        print(json.dumps(dict(k=k, lam=[lam.real, lam.imag], v1=[v1.real, v1.imag], d1=[d1.real, d1.imag], ier=int(ier),
              tr_ab=[tab.real, tab.imag], tr_bc=[tbc.real, tbc.imag], tr_ca=[tca.real, tca.imag])), flush=True)
    return lam, v1, wp, d1
if __name__ == '__main__':
    lamK = (-3+3*cmath.sqrt(-7))/2
    lam, v1, wp, d1 = continuation(lamK)
    json.dump(dict(lam=[lam.real, lam.imag], v1=[v1.real, v1.imag], wp=[wp.real, wp.imag], d1=[d1.real, d1.imag]), open('klein_point.json', 'w'))

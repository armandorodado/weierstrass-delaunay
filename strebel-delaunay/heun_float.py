"""Float prototype: D3-quotient (2,2,3,n) orbifold, v = w - 1/w, w = z^3.
Cone points: v1 = eps - 1/eps (order n), +-2i (order 2), infinity (order 3)."""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

def params(t, n, d1):
    eps = t**3; v1 = eps - 1/eps
    k1 = (1 - 1/n**2)/2; k2 = 3/8
    im = (k1 + 3/4 - 4/9 + d1*v1)/4
    d2 = -d1/2 + 1j*im
    pts = np.array([v1, 2j, -2j]); ks = np.array([k1, k2, k2]); ds = np.array([d1, d2, np.conj(d2)])
    return pts, ks, ds

def S(v, pts, ks, ds): return np.sum(ks/(v-pts)**2 + ds/(v-pts))

def transport(path, Y0, pts, ks, ds, N=400):
    Y = Y0.astype(complex)
    for z, dz in path:
        def rhs(u, y):
            Ym = y.reshape(2, 2); A = np.array([[0, 1], [-S(z(u), pts, ks, ds)/2, 0]])
            return (A @ Ym * dz(u)).reshape(-1)
        Y = solve_ivp(rhs, (0, 1), Y.reshape(-1), method='DOP853', rtol=1e-12, atol=1e-14).y[:, -1].reshape(2, 2)
    return Y
seg = lambda a, b: (lambda u: a + (b-a)*u, lambda u: (b-a))
circ = lambda c, r, th0: (lambda u: c + r*np.exp(1j*(th0+2*np.pi*u)), lambda u: 2j*np.pi*r*np.exp(1j*(th0+2*np.pi*u)))

def monodromy(t, n, d1, base=0.0):
    pts, ks, ds = params(t, n, d1)
    Ms = []
    for p in pts:
        r = 0.3*min(abs(p-base), min(abs(p-q) for q in pts if q != p))
        a = p + r*(base-p)/abs(base-p)
        F = transport([seg(base, a)], np.eye(2), pts, ks, ds)
        L = transport([circ(p, r, np.angle(a-p))], F, pts, ks, ds)
        B = transport([seg(a, base)], L, pts, ks, ds)
        Ms.append(B)          # columns transported; continuation matrix
    return Ms

if __name__ == '__main__':
    import sys
    t = float(sys.argv[1]); n = int(sys.argv[2])
    def f(d1):
        Ma, Mb, Mc = monodromy(t, n, d1)
        return np.trace(Ma @ Mb).imag
    for d1 in np.linspace(-3, 3, 13): print(d1, f(d1))

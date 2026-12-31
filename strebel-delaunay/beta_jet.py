"""b_Del = beta(ell) (Lemma fermi, n = 2) and its derivative over an interval of ell, in real-interval
jets.  Each elementary function is monotone on the (positive) range where it is used, and so is its
derivative; values and derivatives are therefore enclosed by endpoint evaluation (libm trusted to
1e-13 relative, as elsewhere)."""
import math
U = 1e-13
def _w(lo, hi): return (lo - abs(lo) * U - 1e-300, hi + abs(hi) * U + 1e-300)

class R:
    """real interval jet: value [a,b], derivative [c,d] (w.r.t. one variable)"""
    def __init__(self, v, d): self.v = v; self.d = d
    @staticmethod
    def var(lo, hi): return R((lo, hi), (1.0, 1.0))
    @staticmethod
    def const(x): return x if isinstance(x, R) else R((x, x), (0.0, 0.0))
def _add(a, b): return _w(a[0] + b[0], a[1] + b[1])
def _neg(a): return (-a[1], -a[0])
def _mul(a, b):
    ps = [a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]]; return _w(min(ps), max(ps))
def _inv(a):
    assert a[0] > 0 or a[1] < 0; return _w(1 / a[1], 1 / a[0])
def add(x, y): x, y = R.const(x), R.const(y); return R(_add(x.v, y.v), _add(x.d, y.d))
def sub(x, y): x, y = R.const(x), R.const(y); return R(_add(x.v, _neg(y.v)), _add(x.d, _neg(y.d)))
def mul(x, y):
    x, y = R.const(x), R.const(y)
    return R(_mul(x.v, y.v), _add(_mul(x.v, y.d), _mul(x.d, y.v)))
def div(x, y):
    x, y = R.const(x), R.const(y); iv = _inv(y.v)
    return R(_mul(x.v, iv), _add(_mul(x.d, iv), _neg(_mul(_mul(x.v, y.d), _mul(iv, iv)))))
def mono(x, f, fp, incr, fp_incr):
    """f monotone (incr?) on x.v; f' monotone (fp_incr?) there."""
    lo, hi = x.v
    v = _w(f(lo), f(hi)) if incr else _w(f(hi), f(lo))
    dlo, dhi = (fp(lo), fp(hi)) if fp_incr else (fp(hi), fp(lo))
    return R(v, _mul(_w(dlo, dhi), x.d))
def pos(x): assert x.v[0] > 0, x.v; return x
cosh = lambda x: mono(pos(x), math.cosh, math.sinh, True, True)
sinh = lambda x: mono(pos(x), math.sinh, math.cosh, True, True)
tanh = lambda x: mono(pos(x), math.tanh, lambda u: 1 / math.cosh(u) ** 2, True, False)
asinh = lambda x: mono(pos(x), math.asinh, lambda u: 1 / math.sqrt(1 + u * u), True, False)
def acosh(x): assert x.v[0] > 1; return mono(x, math.acosh, lambda u: 1 / math.sqrt(u * u - 1), True, False)
def atanh(x): assert 0 < x.v[0] and x.v[1] < 1; return mono(x, math.atanh, lambda u: 1 / (1 - u * u), True, True)
atan = lambda x: mono(pos(x), math.atan, lambda u: 1 / (1 + u * u), True, False)

def beta(l_lo, l_hi):
    """n = 2: b = psi_b/pi as a jet in ell over [l_lo, l_hi]."""
    l = R.var(l_lo, l_hi)
    c = mul(l, 1 / 6)
    D = asinh(div(0.5, sinh(c)))
    cD, sD, cc = cosh(D), sinh(D), cosh(c)
    delta = mul(acosh(add(mul(mul(cD, cD), cc), mul(sD, sD))), 0.5)
    rho = atanh(div(sub(cc, 1.0), mul(tanh(D), 2.0)))
    cr, sr = cosh(rho), sinh(rho)
    lam = acosh(add(mul(mul(cr, cr), cc), mul(sr, sr)))
    psi = mul(atan(div(tanh(mul(lam, 0.5)), sinh(delta))), 2.0)
    return mul(psi, 1 / math.pi)

if __name__ == '__main__':
    b = beta(3.78989, 3.78990); print(b.v, b.d)
    h = 1e-6; from interval_proof import psi_b_range
    print((psi_b_range(3.78989+h,3.78989+h)[0]-psi_b_range(3.78989-h,3.78989-h)[0])/(2*h)/math.pi)

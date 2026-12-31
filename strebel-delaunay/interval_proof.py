"""Interval part of the proof (cone angle pi):
 (1) Strebel octahedral on whole t-intervals: for every eps in the box a real root s with the hypotheses of
     Prop. strebelcert lies in [sl, sh] (sign change of Im J at sl and sh, hypotheses checked on the s-box).
 (2) Delaunay octahedral on whole t-intervals: by monotonicity of ell, psi_b over [ell_i, ell_{i+1}] is
     enclosed by corner evaluation of the monotone formulas (Lemma fermi), and psi_a = pi/2 - psi_b > 0.
 (3) Sandwich: both coordinates are strictly decreasing between grid points, so endpoint values suffice."""
import json, glob, math, sys
from decimal import Decimal as Dec
from ball import Ball
import strebel_cert as S
from strebel_box import params, root, sgn

U = 1e-12   # relative slack for libm in the corner evaluations (generous)

def strebel_oct_box(tlo, thi, s1=None, s2=None):
    kap, nsub = params(thi); S.KAP[0], S.NSUB[0] = kap, nsub
    tb = Ball((tlo + thi) / 2, (thi - tlo) / 2 * (1 + 1e-12) + 1e-16); eps = tb * tb * tb
    s1 = root(tlo) if s1 is None else s1; s2 = root(thi) if s2 is None else s2
    a, b = min(s1, s2), max(s1, s2); pad = 0.25 * (b - a) + 1e-9 * abs(a)
    for _ in range(20):
        sl, sh = a - pad, b + pad
        try:
            Jl, _ = S.J(sl, eps); Jh, _ = S.J(sh, eps)
            if sgn(Jl) * sgn(Jh) == -1:
                F = S.Integrand(Ball((sl + sh) / 2, (sh - sl) / 2), eps)   # asserts 1 - eps^2 - s eps > 0
                if F.cond_ok: return True, (sl, sh)
        except (ValueError, AssertionError, ZeroDivisionError):
            pass
        pad *= 1.6
    return False, None

def strebel_oct_interval(tlo, thi, depth=0):
    s1, s2 = root(tlo), root(thi)
    ok, br = strebel_oct_box(tlo, thi, s1, s2)
    if ok: return [(tlo, thi, br)]
    if depth > 6: raise RuntimeError("Strebel octahedral check failed on [%g,%g]" % (tlo, thi))
    m = (tlo + thi) / 2
    return strebel_oct_interval(tlo, m, depth + 1) + strebel_oct_interval(m, thi, depth + 1)

def psi_b_range(l1, l2, n=2):
    """Enclosure of psi_b for ell in [l1, l2] (corner evaluation; each intermediate is monotone)."""
    th = math.pi / n; a = math.cos(math.pi / n); sn = math.sin(math.pi / n)
    def D(c): return math.asinh((a * math.cosh(c) + 0.5) / (sn * math.sinh(c)))
    c1, c2 = l1 / 6, l2 / 6
    Dmin, Dmax = D(c2) * (1 - U), D(c1) * (1 + U)            # D decreasing in c
    def delta(Dv, c): return math.acosh(math.cosh(Dv) ** 2 * math.cosh(c) + math.sinh(Dv) ** 2) / 2
    def rho(Dv, c): return math.atanh((math.cosh(c) - 1) / (2 * math.tanh(Dv)))
    def lam(r, c): return math.acosh(math.cosh(r) ** 2 * math.cosh(c) + math.sinh(r) ** 2)
    dmin, dmax = delta(Dmin, c1) * (1 - U), delta(Dmax, c2) * (1 + U)          # increasing in D and c
    rmin, rmax = rho(Dmax, c1) * (1 - U), rho(Dmin, c2) * (1 + U)              # incr. in c, decr. in D
    lmin, lmax = lam(rmin, c1) * (1 - U), lam(rmax, c2) * (1 + U)              # increasing in rho, c
    pmin = 2 * math.atan(math.tanh(lmin / 2) / math.sinh(dmax)) * (1 - U)
    pmax = 2 * math.atan(math.tanh(lmax / 2) / math.sinh(dmin)) * (1 + U)
    return pmin, pmax

def load():
    G = {}
    for f in glob.glob('final[234]/recert*.jsonl'):
        for l in open(f):
            r = json.loads(l)
            if r['n'] != 2 or not (r['hp_ok'] and r['cert_ok']): continue
            G[float(r['t'])] = r
    # tr_bc from the hp logs; inline-certified records (ok = all checks incl. uniformization) also count
    TR = {}
    for f in glob.glob('final2/n2_*.log') + glob.glob('final[34]/lane*.log'):
        for l in open(f):
            if l.startswith('{'):
                r = json.loads(l)
                if r['n'] != 2: continue
                TR[float(r['t'])] = r['tr_bc']
                if r.get('ok') and float(r['t']) not in G:
                    G[float(r['t'])] = r
    SA = {}
    for f in ['final2/strebel.log', 'final3/strebel.log']:
        try:
            for l in open(f):
                if l.startswith('{'):
                    r = json.loads(l); SA[round(r['t'], 6)] = r['a']
        except FileNotFoundError: pass
    return G, TR, SA

def ell_of(tr):   # ell = 6 arccosh(|tr BC|/2); tr interval (negative)
    lo, hi = abs(tr[1]), abs(tr[0])
    return 6 * math.acosh(lo / 2) * (1 - U), 6 * math.acosh(hi / 2) * (1 + U)

def psi_b_max(l2, n=2):
    """Upper bound of psi_b for ell in (0, l2] (corner evaluation with c1 -> 0)."""
    a = math.cos(math.pi / n); sn = math.sin(math.pi / n); c2 = l2 / 6
    Dmin = math.asinh((a * math.cosh(c2) + 0.5) / (sn * math.sinh(c2))) * (1 - U)
    dmin = Dmin                                   # delta(Dmin, 0) = Dmin, delta increasing in c
    rmax = math.atanh((math.cosh(c2) - 1) / (2 * math.tanh(Dmin))) * (1 + U)
    lmax = math.acosh(math.cosh(rmax) ** 2 * math.cosh(c2) + math.sinh(rmax) ** 2) * (1 + U)
    return 2 * math.atan(math.tanh(lmax / 2) / math.sinh(dmin)) * (1 + U)

if __name__ == '__main__':
    G, TR, SA = load()
    t0 = 0.5176380902050415
    ts = sorted(t for t in G if round(t, 6) in SA and t >= 0.05)
    print('grid', ts)
    rows = []
    for t1, t2 in zip(ts[:-1], ts[1:]):
        d1, d2 = G[t1]['a'], G[t2]['a']; s1, s2 = SA[round(t1, 6)], SA[round(t2, 6)]
        l1, l2 = ell_of(TR[t1])[0], ell_of(TR[t2])[1]
        pmin, pmax = psi_b_range(l1, l2)
        side = 'L' if t2 <= t0 else ('R' if t1 >= t0 else 'W')
        cmp = (d1[1] < s2[0]) if side == 'L' else ((d2[0] > s1[1]) if side == 'R' else None)
        rows.append(dict(t1=t1, t2=t2, side=side, del_oct=pmax < math.pi / 2, cmp=cmp, ell=(l1, l2), psi_b=(pmin, pmax),
                         aD1=d1, aD2=d2, aS1=s1, aS2=s2))
    # window: largest left run and right run of successful intervals
    L = None
    for r in rows:
        if r['side'] != 'L': break
        if not (r['cmp'] and r['del_oct']): break
        L = r['t2']
    R = None; tmax = None
    for r in rows:
        if r['side'] != 'R': continue
        if r['cmp'] and r['del_oct']:
            if R is None: R = r['t1']
            tmax = r['t2']
        elif R is not None: break
    print('L', L, 'R', R, 'tmax', tmax)
    # direction of monotonicity (Prop. monotone): along the grid, ell strictly increasing and
    # a_Del, a_Str strictly decreasing, as strict inequalities between enclosures
    mono = dict(ell_incr=all(ell_of(TR[u])[1] < ell_of(TR[v])[0] for u, v in zip(ts[:-1], ts[1:])),
                aDel_decr=all(G[u]['a'][0] > G[v]['a'][1] for u, v in zip(ts[:-1], ts[1:])),
                aStr_decr=all(SA[round(u, 6)][0] > SA[round(v, 6)][1] for u, v in zip(ts[:-1], ts[1:])))
    print('monotone', mono)
    for r in rows: print(r['t1'], r['t2'], r['side'], r['del_oct'], r['cmp'])
    # Strebel octahedral on the needed intervals
    need = [r for r in rows if (r['side'] == 'L' and r['t2'] <= L) or (r['side'] == 'R' and R is not None and r['t1'] >= R and r['t2'] <= tmax)]
    for r in need:
        r['str_boxes'] = [(a, b) for a, b, _ in strebel_oct_interval(r['t1'], r['t2'])]
        print('strebel oct', r['t1'], r['t2'], len(r['str_boxes']), flush=True)
    # small-t: Delaunay octahedral for t <= 0.05 (psi_b < pi/2 for ell <= ell(0.15))
    small = dict(psi_b_max=psi_b_max(ell_of(TR[0.15])[1]))
    json.dump(dict(rows=rows, L=L, R=R, tmax=tmax, small=small, monotone=mono), open('final4/intervals.json', 'w'), indent=1)
    print('small', small)

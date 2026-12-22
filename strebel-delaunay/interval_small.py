"""Theorem interval on [0.05, 0.15] (cone angle pi).
Delaunay side: for t in [ta, tb], ell(t) lies in [Llow(ta), pi^2/ln(1/tb)] by Lemma length (both bounds
are monotone in t), or in [ell(ta), ell(tb)] from certified traces (Prop. monotone).  psi_b is enclosed by
corner evaluation (Lemma fermi); psi_a > 0 gives octahedral, and b_Del >= psi_b_min / pi.
Strebel side: certified b_Str(tb) and octahedral on [ta, tb] (so b_Str increases).  Need b_Del > b_Str."""
import json, math, sys, time
from ball import Ball
import strebel_cert as S
from strebel_float import solve
from interval_proof import psi_b_range, strebel_oct_interval, U

def B(t): return math.log(4 * (t + 1 / t) / math.sqrt(3)) / math.pi
def fmod(l): return (math.pi - 2 * math.atan(math.sinh(l))) / l      # collar modulus bound, k <= 2

def Llow(t):
    """Certified-safe lower bound for ell(t): fmod(ell) <= B(t) and fmod decreasing => ell > lo when fmod(lo) > B."""
    lo, hi = 0.01, 10.0
    for _ in range(80):
        m = (lo + hi) / 2
        if fmod(m) > B(t): lo = m
        else: hi = m
    lo *= (1 - 1e-9)
    assert fmod(lo) * (1 - U) > B(t) * (1 + U)
    return lo

def Lup(t): return math.pi ** 2 / math.log(1 / t) * (1 + U)

SB = {}
def bS(t):
    if t not in SB:
        S.KAP[0], S.NSUB[0] = 0.5, 40
        roots = [r for r in solve(t, lo=-20, hi=-0.5, kap=0.5) if r[2]]
        c = S.certify(Ball(t, 1e-16), roots[0][0]); c.update(t=t, nroots=len(roots))
        SB[t] = c
    return SB[t]['b'][1]

if __name__ == '__main__':
    ell01 = json.loads(sys.argv[1]) if len(sys.argv) > 1 else None   # certified [ell_lo(t*), t*] or None
    tstar = ell01[1] if ell01 else None
    ell015_hi = 6 * math.acosh(abs(-2.37) / 2)   # placeholder replaced below
    from interval_proof import load, ell_of
    G, TR, SA = load(); ell015_hi = ell_of(TR[0.15])[1]
    rows = []; ta = 0.05
    while ta < 0.15 - 1e-12:
        if tstar is not None and ta >= tstar - 1e-12:
            tb = 0.15; lo, hi = ell01[0], ell015_hi
        else:
            # largest tb on a 0.0025 grid (capped at tstar / 0.15) that works
            best = None; tb = round(ta + 0.0025, 4)
            cap = tstar if tstar is not None else 0.15
            while tb <= cap + 1e-12:
                pmin, pmax = psi_b_range(Llow(ta), min(Lup(tb), ell015_hi))
                if pmin / math.pi * (1 - U) > bS(tb) and pmax < math.pi / 2: best = tb
                else: break
                tb = round(tb + 0.0025, 4)
            if best is None: print('stuck at', ta); break
            tb = best; lo, hi = Llow(ta), min(Lup(tb), ell015_hi)
        pmin, pmax = psi_b_range(lo, hi)
        r = dict(ta=ta, tb=tb, ell=(lo, hi), bDel_min=pmin / math.pi * (1 - U), bStr_max=bS(tb), del_oct=pmax < math.pi / 2)
        r['ok'] = r['del_oct'] and r['bDel_min'] > r['bStr_max']
        r['str_boxes'] = len(strebel_oct_interval(ta, tb))
        print(json.dumps(r), flush=True); rows.append(r); ta = tb
    json.dump(dict(rows=rows, strebel=SB), open('small/interval_small.json', 'w'), indent=1)

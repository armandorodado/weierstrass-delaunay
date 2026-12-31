"""Lemma 9.12 (small t, theta = pi): the constant M in b_Str(t) <= M t^{3/2} for 0 < t <= 0.05.

eps = t^3 ranges over [0, 0.05^3], split into pieces [e_k, e_{k+1}].  On each piece, with one ball E
for eps and an interval [s_lo, s_hi] for s:
  * Im J(s_lo, E) and Im J(s_hi, E) have opposite signs (so for every eps in the piece the Strebel
    parameter s(eps), the zero of Im J(., eps), lies in [s_lo, s_hi]; Proposition 9.1);
  * sup |J| over [s_lo, s_hi] x E is enclosed; then b_Str = sqrt(eps)|J| <= sup|J| t^{3/2}.
M is the largest of these suprema.  Output: small/M.json.
"""
import json, sys
from ball import Ball
import strebel_cert as S

def sign(b):
    lo, hi = b.im()
    return 1 if lo > 0 else (-1 if hi < 0 else 0)

def piece(e0, e1, s_lo, s_hi):
    E = Ball((e0 + e1) / 2, (e1 - e0) / 2 * (1 + 1e-9))
    Jl, _ = S.J(s_lo, E); Jh, _ = S.J(s_hi, E)
    ok = sign(Jl) * sign(Jh) == -1
    Jb, F = S.J(Ball((s_lo + s_hi) / 2, (s_hi - s_lo) / 2 * (1 + 1e-9)), E)
    return dict(eps=[e0, e1], s=[s_lo, s_hi], sign_change=ok, sup_absJ=Jb.sup(), cond_ok=bool(F.cond_ok))

if __name__ == '__main__':
    emax = 0.05 ** 3
    k = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    cuts = [emax * i / k for i in range(k + 1)]
    boxes = [(-1.725, -1.717), (-1.727, -1.716), (-1.73, -1.71)]
    rows = []
    for e0, e1 in zip(cuts[:-1], cuts[1:]):
        for s_lo, s_hi in boxes:
            r = piece(e0, e1, s_lo, s_hi)
            if r['sign_change'] and r['cond_ok']: break
        rows.append(r); print(json.dumps(r), flush=True)
    M = max(r['sup_absJ'] for r in rows)
    ok = all(r['sign_change'] and r['cond_ok'] for r in rows)
    out = dict(pieces=k, M=M, all_ok=ok, M_times_005_32=M * 0.05 ** 1.5, rows=rows)
    json.dump(out, open('small/M.json', 'w'), indent=1)
    print(json.dumps(dict(M=M, all_ok=ok, bound_at_005=M * 0.05 ** 1.5)))

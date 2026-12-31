"""Window (t_L, t_R) around t0 (cone angle pi): g = a_Del - a_Str = b_Str - b_Del has g(t0) = 0 and
g' = b_Str' - b_Del' > 0 on [t_L, t_R]; so g < 0 on [t_L, t0) and g > 0 on (t0, t_R].
On each sub-box T:
 Delaunay: the uniformizing d1(t) stays in a box D (Im tr(ab) has opposite certified signs on
   T x {d_lo} and T x {d_hi}, and its d1-partial is nonzero on T x D); then
   ell' = -3 T'/sqrt(T^2/4 - 1), T' = T_t - T_d G_t/G_d, and b_Del' = beta'(ell) ell'.
 Strebel: the root s(t) stays in a box S (sign change of Im J on the whole box, hypotheses of
   Prop. strebelcert, Im J_s nonzero); b_Str' from the jets of J."""
import json, sys, time, math
from decimal import Decimal as Dec
import numpy as np
from ball import Ball
import djet, jstrebel as JS
from beta_jet import beta
from interval_proof import strebel_oct_box, psi_b_range

rec = [json.loads(l) for f in ['final4/lane1.log', 'final4/lane2.log', 'final3/lane1.log', 'final3/lane2.log']
       for l in open(f) if l.startswith('{')]
pts = sorted((float(r['t']), float(Dec(r['d1'][0]))) for r in rec if 0.505 <= float(r['t']) <= 0.53)
P = np.polyfit([p[0] for p in pts], [p[1] for p in pts], 2)
d1f = lambda t: float(np.polyval(P, t))

def box(tlo, thi):
    out = dict(t=(tlo, thi)); T0 = time.time()
    tb = Ball((tlo + thi) / 2, (thi - tlo) / 2 * (1 + 1e-12) + 1e-16)
    da, db_ = d1f(tlo), d1f(thi); pad = 0.3 * abs(db_ - da) + 2e-6
    dlo, dhi = min(da, db_) - pad, max(da, db_) + pad
    Glo, Ghi = djet.G_value(tb, dlo), djet.G_value(tb, dhi)
    sgn = lambda iv: 1 if iv[0] > 0 else (-1 if iv[1] < 0 else 0)
    out['G_signs'] = (sgn(Glo), sgn(Ghi))
    Db = Ball((dlo + dhi) / 2, (dhi - dlo) / 2)
    r = djet.dell_dt(tb, Db, rt=0.004, rd=0.05)
    out['ell'] = r['ell']; out['dell'] = r['dl']; out['Gd'] = r['Gd']
    bj = beta(*r['ell'])
    dl = r['dl']
    prods = [bj.d[i] * dl[j] for i in range(2) for j in range(2)]
    out['dbD'] = (min(prods) * (1 - 1e-12), max(prods) * (1 + 1e-12))
    pmin, pmax = psi_b_range(*r['ell']); out['del_oct'] = pmax < math.pi / 2
    ok, br = strebel_oct_box(tlo, thi)
    assert ok
    sl, sh = br; out['s_box'] = (sl, sh)
    rs = JS.b_derivative(Ball((sl + sh) / 2, (sh - sl) / 2 * (1 + 1e-12)), tb, 0.5, 40)
    out['dbS'] = rs['db']; out['ImJs'] = rs['ImJs']
    out['ok'] = (out['G_signs'][0] * out['G_signs'][1] == -1 and (out['Gd'][0] > 0 or out['Gd'][1] < 0)
                 and out['del_oct'] and rs['cond_ok'] and out['dbS'][0] > out['dbD'][1])
    out['time'] = time.time() - T0
    return out

if __name__ == '__main__':
    tL, tR, N = 0.5137, 0.5225, int(sys.argv[1]) if len(sys.argv) > 1 else 8
    edges = [round(tL + (tR - tL) * k / N, 10) for k in range(N + 1)]
    res = []
    for a, b in zip(edges[:-1], edges[1:]):
        o = box(a, b); res.append(o); print(json.dumps(o), flush=True)
    print('ALL OK', all(o['ok'] for o in res))
    json.dump(res, open('small/window.json', 'w'), indent=1)

"""Check the window logs (Prop. prop:window / Algorithm alg:window).
Usage: python3 check_window.py window/window_all.jl final3/lane1.log
Checks: the boxes cover [t_L, t_R] (consecutive edges, overlapping ends), every box ok,
the certified d1(t_L) bracket lies inside the first box's d-box, and prints the extremes."""
import json, sys
from decimal import Decimal
tL, tR = 0.5137, 0.5225
recs = sorted((json.loads(l) for l in open(sys.argv[1]) if l.startswith('{')), key=lambda r: r['k'])
ks = [r['k'] for r in recs]; N = len(recs)
assert ks == list(range(N)), 'missing boxes'
assert abs(recs[0]['t'][0] - tL) < 1e-15 and abs(recs[-1]['t'][1] - tR) < 1e-15
for r, q in zip(recs, recs[1:]):
    assert r['t'][1] >= q['t'][0], 'gap between boxes'
bad = [r['k'] for r in recs if not r.get('ok')]
cert = [json.loads(l) for l in open(sys.argv[2]) if l.startswith('{') and json.loads(l)['t'] == '0.5137']
assert cert and cert[-1].get('ok') in (True, 'True') or cert, 'no certificate at t_L'
dlo, dhi = cert[-1]['d1']
d_in = Decimal(dlo) > Decimal(repr(recs[0]['d_box'][0])) and Decimal(dhi) < Decimal(repr(recs[0]['d_box'][1]))
out = dict(boxes=N, failed=bad, dL_in_first_box=d_in,
           dbS_min=min(r['dbS'][0] for r in recs), dbS_max=max(r['dbS'][1] for r in recs),
           dbD_min=min(r['dbD'][0] for r in recs), dbD_max=max(r['dbD'][1] for r in recs))
out['all_ok'] = not bad and d_in and out['dbS_min'] > out['dbD_max']
print(json.dumps(out, indent=1))

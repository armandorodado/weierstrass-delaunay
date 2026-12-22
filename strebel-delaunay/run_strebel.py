import json, sys, time
from ball import Ball
from strebel_float import solve
from strebel_cert import certify
for t in [float(x) for x in sys.argv[1].split(',')]:
    T = time.time(); eps = t ** 3
    roots = solve(t, lo=-200 if t > 0.8 else -20, hi=min(10, (1 - eps ** 2) / eps - 1e-3))
    good = [r for r in roots if r[2]]
    out = dict(t=t, float_roots=[(r[0], float(r[1])) for r in roots])
    if len(good) >= 1:
        c = certify(Ball(t), good[0][0]); out.update(c)
    out['time'] = time.time() - T
    print(json.dumps(out), flush=True)

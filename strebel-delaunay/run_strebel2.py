import json, sys, time
from ball import Ball
import strebel_cert as S
from strebel_float import solve
for t in [float(x) for x in sys.argv[1].split(',')]:
    T = time.time(); eps = t ** 3
    if t >= 0.8: S.KAP[0], S.NSUB[0], kap = 4.0, 160, 4.0
    else: S.KAP[0], S.NSUB[0], kap = 0.5, 40, 0.5
    roots = [r for r in solve(t, lo=-400 if t >= 0.8 else -20, hi=-0.5, kap=kap) if r[2]]
    c = S.certify(Ball(t, 1e-16), roots[0][0])
    c.update(t=t, nroots=len(roots), time=time.time() - T)
    print(json.dumps(c), flush=True)

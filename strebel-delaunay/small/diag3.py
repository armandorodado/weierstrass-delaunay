import json, math
from decimal import Decimal as Dec
import heun_certD as HD, dball as DB, odeD
from odeD import ident
rec = json.loads(open('final4/t01.jl').readline())
lo, hi = Dec(rec['d1'][0]), Dec(rec['d1'][1])
eqD, v1D = HD.make_eq(DB.Ball(Dec(rec['t']), 0.0, Dec(0)), 2, DB.Ball((lo+hi)/2, 0.0, Dec(0)))
for v in [100.0, 500.0, 900.0, 1100.0, 1400.0]:
    d = eqD.dist(v); s = 0.2*d; rho=0.62*d
    P = eqD.step(ident(), v, DB.Ball(v+s)-DB.Ball(v))
    print(v, 'dist', d, 'Sb', eqD.Sbound(v, rho), 'q', s/rho, [[f"{P[i][j].absm():.3g}+-{P[i][j].r:.2g}" for j in range(2)] for i in range(2)])

import json, sys, time
from decimal import Decimal as Dec
import heun_certD as HD, dball as DB, odeD
from odeD import polygon, ident
rec = json.loads(open('final4/t01.jl').readline())
lo, hi = Dec(rec['d1'][0]), Dec(rec['d1'][1])
tD = DB.Ball(Dec(rec['t']), 0.0, Dec(0))
for rad in [float((hi-lo)/2)*1.000001, 0.0]:
    d1D = DB.Ball((lo+hi)/2, rad, Dec(0))
    eqD, v1D = HD.make_eq(tD, 2, d1D)
    print('d1 rad', rad, 'eq radii k', [k.r for k in eqD.ks], 'd', [d.r for d in eqD.ds], 'pts', [p.r for p in eqD.pts])
    Y = ident(); v = 0.0
    for b in [10.0, 100.0, 1000.0, 1500.0]:
        Y = eqD.transport(Y, [v, b]); v = b
        print(' at', b, [[f"{Y[i][j].absm():.3g}+-{Y[i][j].r:.2g}" for j in range(2)] for i in range(2)], flush=True)

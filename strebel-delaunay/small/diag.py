import json, sys, time
from decimal import Decimal as Dec
import heun_certD as HD, dball as DB, odeD
from ode import polygon
rec = json.loads(open('final4/t01.jl').readline())
lo, hi = Dec(rec['d1'][0]), Dec(rec['d1'][1])
tD = DB.Ball(Dec(rec['t']), 0.0, Dec(0)); d1D = DB.Ball((lo+hi)/2, float((hi-lo)/2)*1.000001, Dec(0))
eqD, v1D = HD.make_eq(tD, 2, d1D)
print('v1', v1D.m)
for rho in [float(sys.argv[1])]:
    for m in [96, 192]:
        poly = polygon(0, rho, 0.0, m); poly[0] = rho; poly[-1] = rho
        T=time.time(); M = eqD.transport(odeD.ident(), [0.0, rho] + poly + [0.0])
        X=[[M[1][1],M[0][1]],[M[1][0],M[0][0]]]
        disc=(X[0][0]-X[1][1])*(X[0][0]-X[1][1])+X[0][1]*X[1][0]*4
        print(rho, m, [[f"{M[i][j].absm():.3g}+-{M[i][j].r:.3g}" for j in range(2)] for i in range(2)], 'disc', disc.m, disc.r, 'tr', DB.mtr(M).m, round(time.time()-T,1), flush=True)

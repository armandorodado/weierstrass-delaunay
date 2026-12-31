import sys, json, cmath, math
import os
HERE = os.path.dirname(os.path.abspath(__file__))
P6 = os.path.normpath(os.path.join(HERE, '..', '..', 'strebel-delaunay'))   # Paper 6 certified code
CERT = os.path.normpath(os.path.join(HERE, '..', 'certificate'))
sys.path.insert(0,P6)
import tracewall as TW, kleincheck as KC
T=TW.Tracker(); r=float(sys.argv[1]); N=int(sys.argv[2])
T.move(complex(r,0.0))
for k in range(N+1):
    th=math.pi*k/N; lam=r*cmath.exp(1j*th)
    T.move(lam,nsteps=2)
    d=KC.decomp(T.v1,T.wp,T.d1)
    xs=[x for x in d['x'] if x>1e-7]
    print(json.dumps(dict(deg=round(math.degrees(th),2),degree=d['degree'],minx=min(xs),x=xs)),flush=True)

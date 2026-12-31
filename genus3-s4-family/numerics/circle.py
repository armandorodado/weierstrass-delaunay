import sys, json, cmath, math, numpy as np
import os
HERE = os.path.dirname(os.path.abspath(__file__))
P6 = os.path.normpath(os.path.join(HERE, '..', '..', 'strebel-delaunay'))   # Paper 6 certified code
CERT = os.path.normpath(os.path.join(HERE, '..', 'certificate'))
sys.path.insert(0,P6)
import tracewall as TW, g3delaunay as G
from tracewall import Tracker, ranked, word_mats
def gaps(uw,gens):
    out={}
    for name,X in zip('abc',gens):
        A,B,C,D=X[0,0],X[0,1],X[1,0],X[1,1]
        q=[r for r in np.roots([C,D-A,-B]) if abs(r)<1][0]
        pts=[]
        for w in TW.WORDS:
            z=G.act(word_mats(gens,w),uw)
            if abs(z)<0.995 and all(abs(z-p)>1e-6 for p in pts): pts.append(z)
        ds=sorted(G.hdist(q,p) for p in pts)
        out[name]=(ds[2]-ds[0], ds[:4])   # pairs (v,sv),(u,su): gap between 1st and 3rd
    return out
T=Tracker(); r=float(sys.argv[1]) if len(sys.argv)>1 else 0.1
T.move(complex(r,0.0))     # along the real axis from 0.5 to r
N=int(sys.argv[2]) if len(sys.argv)>2 else 36
for k in range(N+1):
    th=math.pi*k/N; lam=r*cmath.exp(1j*th)
    if k>0: uw,gens=T.move(lam,nsteps=2)
    else: uw,gens=T.move(lam,nsteps=1)
    g=gaps(uw,gens)
    print(json.dumps(dict(deg=round(math.degrees(th),2),lam=[lam.real,lam.imag],gap={k:v[0] for k,v in g.items()})),flush=True)

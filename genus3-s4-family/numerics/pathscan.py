import sys, json, cmath
import os
HERE = os.path.dirname(os.path.abspath(__file__))
P6 = os.path.normpath(os.path.join(HERE, '..', '..', 'strebel-delaunay'))   # Paper 6 certified code
CERT = os.path.normpath(os.path.join(HERE, '..', 'certificate'))
sys.path.insert(0,P6)
import complexlam as CL, kleincheck as KC, g3delaunay as G
from run_point import find_root
lam0=0.5; lamK=(-3+3*cmath.sqrt(-7))/2; steps=24
t0=G.t_of_v1(G.v1_of_lam(lam0)); d1=complex(find_root(t0,2,G.d1_guess(t0)))
c1,c2,v1,wp=CL.norm_data(lam0); prev=(c1,c2); d1prev=None
print(json.dumps(dict(k=0,lam=[lam0,0],**KC.decomp(v1,wp,d1))),flush=True)
for k in range(1,steps+1):
    lam=lam0+(lamK-lam0)*k/steps
    c1,c2,v1,wp=CL.norm_data(lam,prev); prev=(c1,c2)
    guess=d1 if d1prev is None else d1+(d1-d1prev)
    d1new,ier=CL.solve_d1(v1,guess); d1prev,d1=d1,d1new
    r=KC.decomp(v1,wp,d1)
    print(json.dumps(dict(k=k,lam=[round(lam.real,4),round(lam.imag,4)],**r)),flush=True)

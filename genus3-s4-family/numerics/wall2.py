import sys, numpy as np, cmath
import os
HERE = os.path.dirname(os.path.abspath(__file__))
P6 = os.path.normpath(os.path.join(HERE, '..', '..', 'strebel-delaunay'))   # Paper 6 certified code
CERT = os.path.normpath(os.path.join(HERE, '..', 'certificate'))
sys.path.insert(0,P6)
import wall as Wm, g3delaunay as G
def gap(s, tr):
    lam,v1,wp,d1=tr[s]; uw,gens=Wm.geom(v1,wp,d1)
    res={}
    O=[]
    for Gm in Wm.words(gens,5):
        z=G.act(Gm,uw)
        if abs(z)<0.99: O.append(z)
    for name,X in zip('abc',gens):
        A,B,C,D=X[0,0],X[0,1],X[1,0],X[1,1]
        q=[r for r in np.roots([C,D-A,-B]) if abs(r)<1][0]
        ds=sorted(set(np.round([G.hdist(q,z) for z in O],9)))[:3]
        res[name]=ds
    return lam,res
S=[0.09130,0.09136,0.09142]
tr=Wm.track(S)
for s in S:
    lam,res=gap(s,tr); print(s, np.round(lam,6), {k:[round(x,7) for x in v[:2]] for k,v in res.items()}, 'gap c:', res['c'][1]-res['c'][0], 'gap b:', res['b'][1]-res['b'][0])

import sys, json, math, cmath, numpy as np
import os
HERE = os.path.dirname(os.path.abspath(__file__))
P6 = os.path.normpath(os.path.join(HERE, '..', '..', 'strebel-delaunay'))   # Paper 6 certified code
CERT = os.path.normpath(os.path.join(HERE, '..', 'certificate'))
sys.path.insert(0,P6)
import g3delaunay as G, complexlam as CL
from geom_cert import mob_of
from delaunay_point import normalise
from heun_cert import monodromy
from ode import ident
from scipy.spatial import Delaunay

def decomp(v1, wp, d1, depth=7, R=0.995):
    E=CL.make_eq_v(v1,d1); Ms=monodromy(E,v1)
    Ns=[mob_of(M) for M in Ms]; Nn=normalise(Ns)
    # path from 0 to w' avoiding the singular points: straight if clear, else via a detour
    sing=[v1,2j,-2j]
    def clear(p,q): 
        for s in sing:
            # distance from s to segment pq
            d=abs(q-p); tt=max(0,min(1,((s-p)*np.conj(q-p)).real/d/d)); 
            if abs(p+tt*(q-p)-s)<0.3: return False
        return True
    path=[0.0,wp] if clear(0,wp) else [0.0, wp/2+1j*(1 if wp.imag>=0 else -1)*max(1,abs(wp)/2), wp]
    Y=E.transport(ident(),path); fw=complex(Y[0][1].m/Y[0][0].m)
    A=[G.M2(N) for N in Ns]; B=[G.M2(N) for N in Nn]
    Mx=[]
    for Ai,Bi in zip(A,B):
        for i in range(2):
            for j in range(2):
                row=np.zeros(4,dtype=complex)
                for k in range(2): row[2*i+k]+=Ai[k,j]; row[2*k+j]-=Bi[i,k]
                Mx.append(row)
    _,_,vh=np.linalg.svd(np.array(Mx)); T=vh[-1].conj().reshape(2,2)
    uw=G.act(T,fw); assert abs(uw)<1
    gens=[]
    for X in B: X=X/np.sqrt(np.linalg.det(X)); gens+=[X,np.linalg.inv(X)]
    pts={G.key2(uw):uw}; frontier=[np.eye(2,dtype=complex)]
    for d in range(depth):
        new=[]
        for Gm in frontier:
            for g in gens:
                H=g@Gm; z=G.act(H,uw)
                if abs(z)<R and G.key2(z) not in pts: pts[G.key2(z)]=z; new.append(H)
        frontier=new
    P=np.array(list(pts.values())); tri=Delaunay(np.c_[P.real,P.imag]); out=[]
    for s in tri.simplices:
        a,b,c=P[s]; ax,ay,bx,by,cx,cy=a.real,a.imag,b.real,b.imag,c.real,c.imag
        dd=2*(ax*(by-cy)+bx*(cy-ay)+cx*(ay-by))
        ux=((ax*ax+ay*ay)*(by-cy)+(bx*bx+by*by)*(cy-ay)+(cx*cx+cy*cy)*(ay-by))/dd
        uy=((ax*ax+ay*ay)*(cx-bx)+(bx*bx+by*by)*(ax-cx)+(cx*cx+cy*cy)*(bx-ax))/dd
        if math.hypot(ux,uy)+math.hypot(ax-ux,ay-uy)<0.999: out.append((a,b,c))
    psi={}
    for Tr in out:
        L,An=G.angles(*Tr)
        for k in range(3):
            e=tuple(sorted([G.key2(Tr[(k+1)%3]),G.key2(Tr[(k+2)%3])]))
            psi.setdefault(e,[]).append(((An[(k+1)%3]+An[(k+2)%3]-An[k])/2,L[k]))
    edges=[(sum(x[0] for x in v),v[0][1]) for e,v in psi.items() if len(v)==2 and G.key2(uw) in e]
    star=[Tr for Tr in out if min(abs(v-uw) for v in Tr)<1e-9]
    return dict(npts=len(P), degree=len([e for e in edges if e[0]>1e-6]), x=sorted(round(e[0]/2/math.pi,6) for e in edges),
                lengths=sorted(round(e[1],6) for e in edges), star=len(star))
if __name__=='__main__':
    k=json.load(open('klein_point.json')); c=lambda a: complex(*a)
    print('Klein:', decomp(c(k['v1']),c(k['wp']),c(k['d1'])))
    import math as m
    print('expected edge', m.acosh(m.cos(2*m.pi/7)/(1-m.cos(2*m.pi/7))), '1/7 =',1/7)

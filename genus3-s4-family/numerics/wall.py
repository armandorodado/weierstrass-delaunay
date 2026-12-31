import sys, json, cmath, math, numpy as np
import os
HERE = os.path.dirname(os.path.abspath(__file__))
P6 = os.path.normpath(os.path.join(HERE, '..', '..', 'strebel-delaunay'))   # Paper 6 certified code
CERT = os.path.normpath(os.path.join(HERE, '..', 'certificate'))
sys.path.insert(0,P6)
import complexlam as CL, kleincheck as KC, g3delaunay as G
from geom_cert import mob_of
from delaunay_point import normalise
from heun_cert import monodromy
from ode import ident
from run_point import find_root
lam0=0.5; lamK=(-3+3*cmath.sqrt(-7))/2

def state(s, d1guess):
    lam=lam0+(lamK-lam0)*s
    c1,c2,v1,wp=CL.norm_data(lam, CL.norm_data(lam0)[:2] if False else None)
    # keep branch: choose c1 continuously from s=0 (Im c1>0 initially) by stepping
    return lam
def track(svals):
    t0=G.t_of_v1(G.v1_of_lam(lam0)); d1=complex(find_root(t0,2,G.d1_guess(t0)))
    c1,c2,v1,wp=CL.norm_data(lam0); prev=(c1,c2); out={}; s_prev=0; d1prev=None
    grid=sorted(set(list(np.linspace(0,max(svals),40)[1:])+list(svals)))
    for s in grid:
        lam=lam0+(lamK-lam0)*s
        c1,c2,v1,wp=CL.norm_data(lam,prev); prev=(c1,c2)
        g=d1 if d1prev is None else d1+(d1-d1prev)*1.0
        dn,ier=CL.solve_d1(v1,g); d1prev,d1=d1,dn
        out[s]=(lam,v1,wp,d1)
    return out
def geom(v1,wp,d1):
    E=CL.make_eq_v(v1,d1); Ms=monodromy(E,v1)
    Ns=[mob_of(M) for M in Ms]; Nn=normalise(Ns)
    def clear(p,q):
        for s_ in [v1,2j,-2j]:
            d=abs(q-p); tt=max(0,min(1,((s_-p)*np.conj(q-p)).real/d/d))
            if abs(p+tt*(q-p)-s_)<0.3: return False
        return True
    path=[0.0,wp] if clear(0.0,wp) else [0.0, wp/2+1j*max(1.0,abs(wp)/2), wp]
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
    uw=G.act(T,fw)
    gens=[X/np.sqrt(np.linalg.det(X)) for X in B]
    return uw, gens
def words(gens, depth=6):
    allg=[g for X in gens for g in (X,np.linalg.inv(X))]
    W=[np.eye(2,dtype=complex)]; frontier=W[:]
    for d in range(depth):
        new=[]
        for Gm in frontier:
            for g in allg: new.append(g@Gm)
        frontier=new; W+=new
    return W
def order2_report(uw, gens):
    Ws=words(gens,5)
    orbit={}
    for Gm in Ws:
        z=G.act(Gm,uw)
        if abs(z)<0.99: orbit[G.key2(z)]=z
    O=np.array(list(orbit.values()))
    best=[]
    for Gm in Ws[:4000]:
        for X in gens:   # order-2 generators a,b,c
            Y=Gm@X@np.linalg.inv(Gm)
            A,Bq,C,D=Y[0,0],Y[0,1],Y[1,0],Y[1,1]
            for q in np.roots([C,D-A,-Bq]):
                if abs(q)<1 and G.hdist(q,uw)<1.5:
                    ds=sorted(G.hdist(q,z) for z in O)[:6]
                    best.append((round(q.real,7),round(q.imag,7),tuple(np.round(ds,6))))
    return sorted(set(best))
if __name__=='__main__':
    S=[0.0880,0.0914,0.0950]
    tr=track(S)
    for s in S:
        lam,v1,wp,d1=tr[s]; uw,gens=geom(v1,wp,d1)
        print('s=',s, 'lam',np.round(lam,4))
        for q in order2_report(uw,gens): print('   q',q[:2],'nearest dists',q[2])

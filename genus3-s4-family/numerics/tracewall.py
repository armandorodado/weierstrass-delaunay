"""Trace the wall F(lambda)=0, F = d(q_b, g1 w) - d(q_b, g2 w), through lambda* in the complex lambda-plane."""
import sys, json, cmath, math, itertools, numpy as np
import os
HERE = os.path.dirname(os.path.abspath(__file__))
P6 = os.path.normpath(os.path.join(HERE, '..', '..', 'strebel-delaunay'))   # Paper 6 certified code
CERT = os.path.normpath(os.path.join(HERE, '..', 'certificate'))
sys.path.insert(0,P6)
import complexlam as CL, wall as Wm, g3delaunay as G
from run_point import find_root
lam0=0.5; lamK=(-3+3*cmath.sqrt(-7))/2; sstar=0.0913615
class Tracker:
    def __init__(self):
        t0=G.t_of_v1(G.v1_of_lam(lam0)); self.d1=complex(find_root(t0,2,G.d1_guess(t0)))
        self.lam=lam0; self.prev=CL.norm_data(lam0)[:2]
    def move(self, lam, nsteps=None):
        # continue (cone branch, d1) from self.lam to lam in small steps
        n=nsteps or max(1,int(abs(lam-self.lam)/0.03)+1)
        a=self.lam; d1prev=None
        for k in range(1,n+1):
            l=a+(lam-a)*k/n
            c1,c2,v1,wp=CL.norm_data(l,self.prev); self.prev=(c1,c2)
            g=self.d1 if d1prev is None else self.d1+(self.d1-d1prev)
            dn,ier=CL.solve_d1(v1,g); d1prev,self.d1=self.d1,dn
        self.lam=lam; self.v1=v1; self.wp=wp
        return Wm.geom(v1,wp,self.d1)
def word_mats(gens, w): 
    M=np.eye(2,dtype=complex)
    for i,inv in w: M=(np.linalg.inv(gens[i]) if inv else gens[i])@M
    return M
def all_words(L):
    letters=[(i,b) for i in range(3) for b in (0,1)]
    out=[()]
    for n in range(1,L+1): out+= [w for w in itertools.product(letters,repeat=n) if all(not(w[k][0]==w[k+1][0]) for k in range(n-1))]
    return out
WORDS=all_words(5)
def fixed_b(gens):
    X=gens[1]; A,B,C,D=X[0,0],X[0,1],X[1,0],X[1,1]
    return [r for r in np.roots([C,D-A,-B]) if abs(r)<1][0]
def ranked(uw,gens):
    q=fixed_b(gens); res=[]
    for w in WORDS:
        z=G.act(word_mats(gens,w),uw)
        if abs(z)<0.995: res.append((G.hdist(q,z),w,z))
    res.sort(key=lambda r:r[0]); return q,res
def F(uw,gens,w1,w2):
    q=fixed_b(gens); return G.hdist(q,G.act(word_mats(gens,w1),uw))-G.hdist(q,G.act(word_mats(gens,w2),uw))
def nearest_ok(uw,gens,w1,w2,tol=1e-3):
    q,res=ranked(uw,gens)
    d1=G.hdist(q,G.act(word_mats(gens,w1),uw)); d2=G.hdist(q,G.act(word_mats(gens,w2),uw))
    pts=[]; 
    for r in res:
        if all(abs(r[2]-p)>1e-6 for p in pts): pts.append(r[2])
        if len(pts)>=5: break
    ds=sorted(G.hdist(q,p) for p in pts)
    return max(d1,d2) <= ds[3]+1e-9 and ds[4] > max(d1,d2)+1e-9, [round(x,6) for x in ds]
if __name__=='__main__':
    direction=int(sys.argv[1])   # +1 / -1 : step in Re(lambda)
    T=Tracker(); lst=lam0+(lamK-lam0)*sstar
    if len(sys.argv)>3: 
        uw,gens=T.move(lst); lst=complex(float(sys.argv[2]),float(sys.argv[3]))
    uw,gens=T.move(lst)
    q,res=ranked(uw,gens)
    # two distinct nearest distances (each attained twice: v, sigma v)
    w1=res[0][1]; z1=res[0][2]; zs=G.act(gens[1],z1)
    w2=[r[1] for r in res[1:] if abs(r[2]-z1)>1e-6 and abs(r[2]-zs)>1e-6][0]
    dvals=[res[0][0], G.hdist(q,G.act(word_mats(gens,w2),uw))]
    print(json.dumps(dict(start=[lst.real,lst.imag],d=dvals,w1=w1,w2=w2,F=F(uw,gens,w1,w2))),flush=True)
    re,im=lst.real,lst.imag; h=0.04*direction; dim_prev=0.0
    for step in range(int(sys.argv[4]) if len(sys.argv)>4 else 60):
        re2=re+h; guess=im+dim_prev
        # secant in Im(lambda)
        vals={}
        def f(y):
            uw,gens=T.move(complex(re2,y)); v=F(uw,gens,w1,w2); vals[y]=(v,uw,gens); return v
        y0,y1=guess-0.01,guess+0.01; f0,f1=f(y0),f(y1)
        ok=True
        for it in range(12):
            if f1==f0: break
            y2=y1-f1*(y1-y0)/(f1-f0); y0,f0=y1,f1; y1=y2
            if y1<0.02: ok=False; break
            f1=f(y1)
            if abs(f1)<1e-9: break
        if not ok or abs(f1)>1e-6:
            print(json.dumps(dict(stop='no convergence or reached real axis',re=re2,im=y1,F=f1)),flush=True); break
        uw,gens=vals[y1][1],vals[y1][2]
        near,dd=nearest_ok(uw,gens,w1,w2)
        dim_prev=y1-im; re,im=re2,y1
        print(json.dumps(dict(lam=[re,im],F=f1,nearest=near,dists=dd)),flush=True)
        if not near: print(json.dumps(dict(stop='equidistant pairs no longer nearest to q')),flush=True); break
        if abs(complex(re,im)-(-1))<0.15 or abs(complex(re,im)-2)<0.15 or abs(complex(re,im)+2)<0.15: print('{"stop":"near singular point"}'); break

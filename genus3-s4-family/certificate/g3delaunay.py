"""Genus-3 S4 quartics X_lambda as covers of the (2,2,2,3) orbifold O_t of Paper 6.
Float pipeline: uniformizing d1(t) -> monodromy group in the disc -> lift of the flex image w ->
orbit -> hyperbolic Delaunay triangulation -> triangle types and Delaunay angles psi_e."""
import sys, math, json, glob
import os
HERE = os.path.dirname(os.path.abspath(__file__))
P6 = os.path.normpath(os.path.join(HERE, '..', '..', 'strebel-delaunay'))   # Paper 6 certified code
CERT = HERE
sys.path.insert(0, P6)
import numpy as np
from decimal import Decimal as D
from scipy.spatial import Delaunay
from ball import Ball, mmul
from heun_cert import make_eq, monodromy
from geom_cert import mob_of
from delaunay_point import normalise, BASE
from run_point import find_root
from ode import ident

def v1_of_lam(l): return -(2*l+5)*math.sqrt((2-l)/(l+1)**3)
def t_of_v1(v): s=(v+math.sqrt(v*v+4))/2; return s**(1/3)
def w_scaled(l):
    c=complex(2*l+5, 2*math.sqrt((l+1)**3/(2-l)))/(27*(2-l)); w=-l/(3*(l-2)**2)
    return (w-c.real)*2/c.imag

REC={}
for f in glob.glob(os.path.join(P6, 'final*/*.jl*'))+glob.glob(os.path.join(P6, 'final*/*.jsonl'))+glob.glob(os.path.join(P6, 'final*/*.log')):
    for line in open(f):
        if line.startswith('{'):
            try: r=json.loads(line)
            except Exception: continue
            if r.get('n',2)==2 and 'd1' in r and isinstance(r['d1'],list):
                try: REC[float(r['t'])]=float(D(r['d1'][0]))
                except Exception: pass
def d1_guess(t):
    ks=sorted(REC); 
    if not ks: return None
    k=min(ks,key=lambda s:abs(s-t)); return REC[k]*( (k**3-k**-3)/(t**3-t**-3) )
def M2(X): return np.array([[X[i][j].m for j in range(2)] for i in range(2)],dtype=complex)

def setup(lam):
    v1=v1_of_lam(lam); t=t_of_v1(v1)
    d1=find_root(t,2,d1_guess(t))
    eq,v1b=make_eq(Ball(t),2,Ball(d1))
    Ms=monodromy(eq,v1b.m)
    Ns=[mob_of(M) for M in Ms]
    # developing map at w': transport from base 0 to w' (avoid v1: go via the upper half plane)
    wp=w_scaled(lam)
    path=[0.0, complex(wp/2, 1.0), wp] if wp<v1b.m.real else [0.0, wp]
    Y=eq.transport(ident(), path)
    fw=complex(Y[0][1].m/Y[0][0].m)
    Nn=normalise(Ns)   # sets BASE; returns conjugated generators; we need the conjugator T
    return t,d1,v1,wp,Ns,Nn,fw

def conj_T(Ns,Nn):
    # recover T with Nn = T N T^-1 from fixed points: solve via base mapping: use normalise's recorded BASE and fixed points
    return None

def act(A,z): return (A[0,0]*z+A[0,1])/(A[1,0]*z+A[1,1])

def run(lam, depth=7, R=0.995):
    import delaunay_point as DP
    t,d1,v1,wp,Ns,Nn,fw=setup(lam)
    # reconstruct T: T maps f -> u; T = V@U inside normalise; recompute exactly as there
    A=[M2(N) for N in Ns]; B=[M2(N) for N in Nn]
    # solve T from T A0 = B0 T and T A1 = B1 T (linear in T entries)
    Mx=[]
    for Ai,Bi in zip(A,B):
        for i in range(2):
            for j in range(2):
                row=np.zeros(4,dtype=complex)
                # (T A)_{ij} - (B T)_{ij} = sum_k T_ik A_kj - B_ik T_kj
                for k in range(2):
                    row[2*i+k]+=Ai[k,j]; row[2*k+j]-=Bi[i,k]
                Mx.append(row)
    _,_,vh=np.linalg.svd(np.array(Mx)); T=vh[-1].conj().reshape(2,2)
    uw=act(T,fw)
    assert abs(uw)<1, uw
    gens=[]
    for X in B:
        X=X/np.sqrt(np.linalg.det(X)); gens+= [X, np.linalg.inv(X)]
    pts={}; frontier=[np.eye(2,dtype=complex)]
    def key(z): return (round(z.real,9),round(z.imag,9))
    pts[key(uw)]=uw
    for d in range(depth):
        new=[]
        for G in frontier:
            for g in gens:
                H=g@G; z=act(H,uw)
                if abs(z)<R and key(z) not in pts:
                    pts[key(z)]=z; new.append(H)
        frontier=new
    P=np.array(list(pts.values()))
    tri=Delaunay(np.c_[P.real,P.imag])
    out=[]
    for s in tri.simplices:
        a,b,c=P[s]
        # circumcircle (Euclidean) inside disc?
        ax,ay,bx,by,cx,cy=a.real,a.imag,b.real,b.imag,c.real,c.imag
        dd=2*(ax*(by-cy)+bx*(cy-ay)+cx*(ay-by))
        ux=((ax*ax+ay*ay)*(by-cy)+(bx*bx+by*by)*(cy-ay)+(cx*cx+cy*cy)*(ay-by))/dd
        uy=((ax*ax+ay*ay)*(cx-bx)+(bx*bx+by*by)*(ax-cx)+(cx*cx+cy*cy)*(bx-ax))/dd
        rr=math.hypot(ax-ux,ay-uy)
        if math.hypot(ux,uy)+rr<0.999: out.append((a,b,c))
    return dict(t=t,d1=d1,v1=v1,wp=wp,uw=uw,npts=len(P),tris=out)

def hdist(z,w): return math.acosh(1+2*abs(z-w)**2/((1-abs(z)**2)*(1-abs(w)**2)))
def angles(a,b,c):
    A,B,C=hdist(b,c),hdist(a,c),hdist(a,b)
    ang=lambda opp,s1,s2: math.acos((math.cosh(s1)*math.cosh(s2)-math.cosh(opp))/(math.sinh(s1)*math.sinh(s2)))
    return (A,B,C),(ang(A,B,C),ang(B,A,C),ang(C,A,B))

def summary(lam, depth=7):
    r=run(lam,depth)
    tris=r['tris']; uw=r['uw']
    # triangles near w: those with a vertex at uw (the star of one vertex)
    star=[T for T in tris if min(abs(v-uw) for v in T)<1e-9]
    sides=[]; psi={}
    for T in tris:
        L,An=angles(*T)
        for k in range(3):
            e=tuple(sorted([key2(T[(k+1)%3]),key2(T[(k+2)%3])]))
            # contribution (beta+gamma-alpha)/2, alpha = angle opposite e
            u=(An[(k+1)%3]+An[(k+2)%3]-An[k])/2
            psi.setdefault(e,[]).append((u,L[k]))
    edges=[(sum(x[0] for x in v),v[0][1]) for e,v in psi.items() if len(v)==2 and (key2(uw) in e)]
    tri_types=sorted(set(tuple(np.round(sorted(angles(*T)[0]),6)) for T in star))
    return r, star, sorted(edges, key=lambda x:x[1]), tri_types
def key2(z): return (round(z.real,7),round(z.imag,7))

if __name__=='__main__':
    for lam in [float(a) for a in sys.argv[1:]]:
        r,star,edges,tt=summary(lam)
        print(json.dumps(dict(lam=lam,t=r['t'],npts=r['npts'],degree=len(edges),
              edge_len=[round(e[1],6) for e in edges], x=[round(e[0]/(2*math.pi),6) for e in edges],
              sum_x=round(sum(e[0] for e in edges)/(2*math.pi),9), star_triangles=len(star), tri_types=[list(x) for x in tt])), flush=True)

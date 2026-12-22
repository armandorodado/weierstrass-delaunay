import numpy as np, itertools
from collections import Counter
mats=[]
for perm in itertools.permutations(range(3)):
    for s in itertools.product([1,-1],repeat=3):
        A=np.zeros((3,3))
        for i,j in enumerate(perm): A[i,j]=s[i]
        if not any(np.allclose(A,-B) or np.allclose(A,B) for B in mats): mats.append(A)
lam=1.0
F=lambda p: p[0]**4+p[1]**4+p[2]**4+lam*(p[0]**2*p[1]**2+p[1]**2*p[2]**2+p[2]**2*p[0]**2)
def order(A):
    B=A.copy()
    for k in range(1,25):
        if np.allclose(B,np.eye(3)) or np.allclose(B,-np.eye(3)): return k
        B=B@A
def nfixed(A):
    w,V=np.linalg.eig(A); groups=[]
    for i,mu in enumerate(w):
        for g in groups:
            if abs(g[0]-mu)<1e-9: g[1].append(V[:,i]); break
        else: groups.append([mu,[V[:,i]]])
    cnt=0
    for mu,vs in groups:
        if len(vs)==1: cnt+= abs(F(vs[0]))<1e-9
        else:
            a,b=vs
            # binary quartic in (s,t): F(s a + t b); sample to get coefficients
            ts=np.exp(2j*np.pi*np.arange(5)/5)
            vals=[F(a*1+b*t) for t in ts]   # degree<=4 poly in t
            c=np.polyfit(ts,vals,4)
            roots=np.roots(c) if abs(c[0])>1e-9 else np.roots(c[1:])
            d=[r for r in roots]; uniq=[]
            for r in d:
                if all(abs(r-u)>1e-6 for u in uniq): uniq.append(r)
            cnt+=len(uniq)+(1 if abs(c[0])<1e-9 else 0)
    return cnt
C=Counter((order(A),nfixed(A)) for A in mats if order(A)>1)
print(len(mats), dict(C))

import numpy as np, itertools, mpmath as mp
from scipy.optimize import fsolve
def Fp(p,lam): x,y,z=p; return x**4+y**4+z**4+lam*(x*x*y*y+y*y*z*z+z*z*x*x)
def grad(p,lam):
    x,y,z=p; s=lam
    return np.array([4*x**3+2*s*x*(y*y+z*z),4*y**3+2*s*y*(x*x+z*z),4*z**3+2*s*z*(x*x+y*y)])
def hess(p,lam):
    x,y,z=p; s=lam
    return np.array([[12*x*x+2*s*(y*y+z*z),4*s*x*y,4*s*x*z],[4*s*x*y,12*y*y+2*s*(x*x+z*z),4*s*y*z],[4*s*x*z,4*s*y*z,12*z*z+2*s*(x*x+y*y)]])
u=lambda p: (p[0]*p[1]*p[2])**2/(p[0]**2+p[1]**2+p[2]**2)**3
def flexes(lam, tries=4000, seed=0):
    rng=np.random.default_rng(seed); found=[]
    def eqs(v):
        p=np.array([v[0]+1j*v[1],v[2]+1j*v[3],1.0])
        a=Fp(p,lam); b=np.linalg.det(hess(p,lam))
        return [a.real,a.imag,b.real,b.imag]
    for _ in range(tries):
        v0=rng.normal(size=4)*1.5
        v,info,ier,msg=fsolve(eqs,v0,full_output=True,xtol=1e-14)
        if ier!=1: continue
        p=np.array([v[0]+1j*v[1],v[2]+1j*v[3],1.0])
        if abs(Fp(p,lam))>1e-9 or abs(np.linalg.det(hess(p,lam)))>1e-7: continue
        q=p/np.linalg.norm(p); q=q*np.exp(-1j*np.angle(q[np.argmax(abs(q))]))
        if all(np.linalg.norm(q-f)>1e-6 for f in found): found.append(q)
        if len(found)>=24: break
    return found
def cone_values(lam):
    # order-2 fixed points: z=0 line, x=y line; order 3: (1,w,w^2)
    vals=[]
    for a,b,c in [(1,0,0)]: pass
    # line z=0: x^4+y^4+lam x^2y^2=0 with y=1
    r=np.roots([1,0,lam,0,1]); vals.append(u(np.array([r[0],1,0])))
    # line x=y: (x,x,z): 2x^4+z^4+lam(x^4+2x^2z^2)=0 with z=1 -> (2+lam)x^4+2lam x^2+1
    r=np.roots([2+lam,0,2*lam,0,1]); vals.append(u(np.array([r[0],r[0],1])))
    # line x=-y gives same u value set as x=y? include
    r=np.roots([2+lam,0,2*lam,0,1]); vals += [u(np.array([rr,rr,1])) for rr in r]
    w=np.exp(2j*np.pi/3); vals.append(u(np.array([1,w,w*w])))
    return vals
for lam in [-0.75,-0.5,-0.25,-0.1,0.1,0.25,0.5,1.0,1.5]:
    fl=flexes(lam)
    us=np.array([u(f) for f in fl])
    cv=cone_values(lam)
    cu=sorted(set(np.round(cv,10)),key=lambda c:(c.real,c.imag))
    print(lam,'flexes',len(fl),'u(flex) spread %.1e'%(np.ptp(us.real)+np.ptp(us.imag)),'w=',np.round(us.mean(),8),' cone u:',[np.round(c,6) for c in cu])

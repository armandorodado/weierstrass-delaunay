import numpy as np
from scipy.optimize import brentq
from scipy.integrate import quad
def Jf(s, eps, kap=0.5):
    w2 = (-s + np.sqrt(s*s+4))/2; w1 = -1/w2; D = w2-w1
    A = 9*(1+eps**2)**2/(4*np.pi**2*(1-eps**2-s*eps)); pref = np.sqrt(A)/3
    def G(x):
        sig=(1-np.cos(np.pi*x))/2; sn=np.sin(np.pi*x); ik=1j*kap
        w=w1+D*sig+ik*D*sig*(1-sig); root=np.sqrt((1+ik*(1-sig))*(1-ik*sig))
        sqw=np.sqrt(w) if x>=0.5 else 1j*np.sqrt(-w)
        return pref*1j*D*(sn/2)*root*D*(1+ik*(1-2*sig))*(np.pi/2)*sn/((w-eps)*(1+eps*w)*sqw)
    re=quad(lambda x: G(x).real,0,1,limit=200,epsabs=1e-14)[0]; im=quad(lambda x: G(x).imag,0,1,limit=200,epsabs=1e-14)[0]
    return re+1j*im
def solve(t, lo=-1.9, hi=-0.2, kap=0.5):
    eps=t**3
    grid=np.linspace(lo,hi,60); vals=[Jf(s,eps,kap).imag for s in grid]
    roots=[brentq(lambda s: Jf(s,eps,kap).imag, grid[i],grid[i+1],xtol=1e-15) for i in range(len(grid)-1) if vals[i]*vals[i+1]<0 and (1-eps**2-grid[i]*eps)>0]
    out=[]
    for s in roots:
        w2=(-s+np.sqrt(s*s+4))/2
        out.append((s, np.sqrt(eps)*abs(Jf(s,eps,kap)), w2>eps))
    return out
if __name__=='__main__':
    import sys
    for t in map(float, sys.argv[1:]): print(t, solve(t))

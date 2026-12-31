import numpy as np, itertools
from heun_float import monodromy
from scipy.optimize import brentq
def herm_form(Ns):
    basis=[np.array([[1,0],[0,0]],complex),np.array([[0,1],[1,0]],complex),np.array([[0,1j],[-1j,0]],complex),np.array([[0,0],[0,1]],complex)]
    rows=[]
    for N in Ns:
        cols=[]
        for B in basis:
            E=N.conj().T@B@N-B; cols.append(np.r_[E.real.ravel(),E.imag.ravel()])
        rows.append(np.array(cols).T)
    A=np.vstack(rows); U,s,Vt=np.linalg.svd(A); x=Vt[-1]
    return sum(xi*B for xi,B in zip(x,basis)), s
def to_disk(Ns):
    J,s=herm_form(Ns); ev,V=np.linalg.eigh(J)
    if ev[0]<0: ev=ev[::-1]; V=V[:,::-1]
    Q=np.diag(np.sqrt(abs(ev)))@V.conj().T
    u=Q@np.array([1,0])          # image of developing point f=y1/y2 at base: vector (f,1)~(y1,y2)=(1,0)?? 
    return [Q@N@np.linalg.inv(Q) for N in Ns], Q, J
mob=lambda X,w:(X[0,0]*w+X[0,1])/(X[1,0]*w+X[1,1])
def fix(X):
    r=np.roots([X[1,0],X[1,1]-X[0,0],-X[0,1]]); return r[np.argmin(abs(r))]
hd=lambda a,b: np.arccosh(1+2*abs(a-b)**2/((1-abs(a)**2)*(1-abs(b)**2)))
def angles(P,Q,R):
    a,b,c=hd(Q,R),hd(P,R),hd(P,Q)
    A=np.arccos((np.cosh(b)*np.cosh(c)-np.cosh(a))/(np.sinh(b)*np.sinh(c)))
    B=np.arccos((np.cosh(a)*np.cosh(c)-np.cosh(b))/(np.sinh(a)*np.sinh(c)))
    C=np.arccos((np.cosh(a)*np.cosh(b)-np.cosh(c))/(np.sinh(a)*np.sinh(b)))
    return A,B,C
def analyse(t,n,d1):
    Ma,Mb,Mc=monodromy(t,n,d1)
    Ns=[M.T/np.sqrt(np.linalg.det(M)) for M in (Ma,Mb,Mc)]
    D,Q,J=to_disk(Ns); a,b,c=D
    out={}
    for name,r in [('abc',a@b@c),('acb',a@c@b),('bac',b@a@c)]:
        out['tr_'+name]=np.trace(r)
    return D,out

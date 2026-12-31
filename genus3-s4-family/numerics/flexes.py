import sympy as sp, numpy as np, mpmath as mp
x,y,z,lam=sp.symbols('x y z lam')
def flexes(F, digits=30):
    H=sp.Matrix(3,3,lambda i,j: sp.diff(F,[x,y,z][i],[x,y,z][j])).det()
    pts=[]
    # chart z=1
    f=sp.expand(F.subs(z,1)); h=sp.expand(H.subs(z,1))
    R=sp.Poly(sp.resultant(f,h,y),x)
    mp.mp.dps=digits
    for r in sp.Poly(R).nroots(n=digits,maxsteps=500):
        ys=sp.Poly(f.subs(x,r),y).nroots(n=digits,maxsteps=500)
        for yy in ys:
            if abs(complex(h.subs({x:r,y:yy})))<1e-8*max(1,abs(complex(r))**6+abs(complex(yy))**6):
                pts.append((complex(r),complex(yy),1))
    # line z=0
    f0=sp.expand(F.subs(z,0).subs(x,1)); h0=sp.expand(H.subs(z,0).subs(x,1))
    if sp.degree(f0,y)>0:
        for yy in sp.Poly(f0,y).nroots(n=digits):
            if abs(complex(h0.subs(y,yy)))<1e-8: pts.append((1,complex(yy),0))
    # cluster
    def key(p):
        v=np.array(p,dtype=complex); i=np.argmax(abs(v)); return v/v[i]
    cl=[]
    for p in pts:
        v=key(p)
        for c in cl:
            if np.linalg.norm(c[0]-v)<1e-6: c[1]+=1; break
        else: cl.append([v,1])
    return cl, R.degree()
for name,F in [('Klein',x**3*y+y**3*z+z**3*x),('Fermat',x**4+y**4+z**4)]:
    cl,deg=flexes(F)
    print(name,'resultant degree',deg,'distinct flexes',len(cl),'multiplicities found',sorted(c[1] for c in cl)[:5],'...')

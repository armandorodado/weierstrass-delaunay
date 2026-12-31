import sympy as sp, mpmath as mp, numpy as np, sys
x,y,z=sp.symbols('x y z')
mp.mp.dps=40
M=sp.Matrix([[1,sp.Rational(3,11),sp.Rational(-2,13)],[sp.Rational(5,17),1,sp.Rational(1,19)],[sp.Rational(-4,23),sp.Rational(7,29),1]])
def flexes(lam):
    F=x**4+y**4+z**4+lam*(x**2*y**2+y**2*z**2+z**2*x**2)
    X=M*sp.Matrix([x,y,z]); G=sp.expand(F.subs({x:X[0],y:X[1],z:X[2]},simultaneous=True))
    H=sp.Matrix(3,3,lambda i,j: sp.diff(G,[x,y,z][i],[x,y,z][j])).det()
    g=sp.Poly(sp.expand(G.subs(z,1)),x,y); h=sp.Poly(sp.expand(H.subs(z,1)),x,y)
    R=sp.Poly(sp.resultant(g.as_expr(),h.as_expr(),y),x)
    rts=mp.polyroots([mp.mpf(c.p)/c.q if c.is_Rational else mp.mpf(str(c)) for c in R.all_coeffs()],maxsteps=400,extraprec=400)
    pts=[]
    for r in rts:
        gy=sp.Poly(g.as_expr().subs(x,sp.Float(mp.re(r),40)+sp.I*sp.Float(mp.im(r),40)),y)
        hy=sp.Poly(h.as_expr().subs(x,sp.Float(mp.re(r),40)+sp.I*sp.Float(mp.im(r),40)),y)
        best=None
        for yy in gy.nroots(n=30,maxsteps=200):
            v=abs(complex(hy.eval(yy)))
            if best is None or v<best[0]: best=(v,complex(yy))
        pts.append((complex(r),best[1]))
    P=np.array(pts)
    d=min(abs(P[i,0]-P[j,0])+abs(P[i,1]-P[j,1]) for i in range(len(P)) for j in range(i))
    return R.degree(), d
for lam in [sp.Rational(k,4) for k in range(-12,13)]:
    try:
        deg,d=flexes(lam); print(float(lam), deg, '%.3e'%d, flush=True)
    except Exception as e: print(float(lam),'ERR',e)

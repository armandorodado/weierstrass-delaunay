import sympy as sp, numpy as np
x,y,z=sp.symbols('x y z')
def flex_data(F, seed=1):
    rng=np.random.default_rng(seed)
    M=sp.Matrix(3,3,lambda i,j: sp.Rational(int(rng.integers(-9,10)),7)+ (1 if i==j else 0))
    X=M*sp.Matrix([x,y,z])
    G=sp.expand(F.subs({x:X[0],y:X[1],z:X[2]},simultaneous=True))
    H=sp.Matrix(3,3,lambda i,j: sp.diff(G,[x,y,z][i],[x,y,z][j])).det()
    g=sp.expand(G.subs(z,1)); h=sp.expand(H.subs(z,1))
    R=sp.Poly(sp.resultant(g,h,y),x)
    # multiplicities via squarefree factorisation
    sqf=sp.sqf_list(R)
    return R.degree(), [(f.degree(),m) for f,m in sqf[1]]
for name,F in [('Klein',x**3*y+y**3*z+z**3*x),('Fermat',x**4+y**4+z**4)]:
    print(name, flex_data(F))

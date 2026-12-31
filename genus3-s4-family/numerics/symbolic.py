import sympy as sp
x,y,z,l,u,s=sp.symbols('x y z lam u s')
F=x**4+y**4+z**4+l*(x**2*y**2+y**2*z**2+z**2*x**2)
# cone values on the line x=y: point (s,s,1)
G=sp.expand(F.subs({x:s,y:s,z:1}))           # (2+l)s^4+2l s^2+1
U=s**4/(2*s**2+1)**3
r=sp.factor(sp.resultant(G, sp.expand(u*(2*s**2+1)**3-s**4), s))
print('cone values on x=y: resultant factors ->', r)
c=(2*l+5+2*sp.I*sp.sqrt((l+1)**3/(2-l)))/(27*(2-l))
print('check root:', [sp.simplify(f.subs(u,c)) for f,m in sp.factor_list(r)[1]])
# flexes: Hessian
H=sp.Matrix(3,3,lambda i,j: sp.diff(F,[x,y,z][i],[x,y,z][j])).det()
Hs=sp.factor(H)
print('Hessian factorisation:', Hs if len(str(Hs))<400 else 'long')
# Claim: on F=0, H = k * (something) ; test whether H ≡ A*F + B*(x^2y^2z^2 + w*(x^2+y^2+z^2)^3) with w=-l/(3(l-2)^2)
w=-l/(3*(l-2)**2)
Q=sp.expand((x**2*y**2*z**2 - w*(x**2+y**2+z**2)**3)*3*(l-2)**2)
# reduce H modulo F (as polynomials in x with z=1) and compare with multiple of Q
Hz=sp.expand(H.subs(z,1)); Fz=sp.expand(F.subs(z,1)); Qz=sp.expand(Q.subs(z,1))
remH=sp.rem(Hz, Fz, x); remQ=sp.rem(Qz, Fz, x)
ratio=sp.simplify(sp.cancel(remH/remQ))
print('H/Q modulo F:', ratio)

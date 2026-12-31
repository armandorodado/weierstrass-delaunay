import sys, math, numpy as np
sys.argv=['x']
import g3delaunay as G
for lam in [0.5, -0.5, 1.5]:
    r=G.run(lam)
    uw=r['uw']; tris=r['tris']
    # recover disc generators again
    t,d1,v1,wp,Ns,Nn,fw=G.setup(lam)
    B=[G.M2(N) for N in Nn]
    def fp_inside(X):
        A,Bq,C,D=X[0,0],X[0,1],X[1,0],X[1,1]
        for z in np.roots([C,D-A,-Bq]):
            if abs(z)<1: return z
    Pa,Pb,Pc=[fp_inside(X) for X in B]
    # pairing edge: shortest edge at uw
    nb=set()
    for T in tris:
        if min(abs(v-uw) for v in T)<1e-9:
            for v in T:
                if abs(v-uw)>1e-9: nb.add(G.key2(v))
    L=sorted((G.hdist(uw,complex(*k)),k) for k in nb)
    print(lam,'2 d(w,Pa)=%.6f'%(2*G.hdist(uw,Pa)),' shortest edge at w=%.6f'%L[0][0])
    # quad centred at Pb: the 4 orbit points nearest Pb, equidistant?
    pts=set(G.key2(v) for T in tris for v in T)
    ds=sorted(G.hdist(Pb,complex(*k)) for k in pts)[:5]
    dc=sorted(G.hdist(Pc,complex(*k)) for k in pts)[:5]
    print('   distances from P_b to nearest vertices',np.round(ds,6),' from P_c',np.round(dc,6))

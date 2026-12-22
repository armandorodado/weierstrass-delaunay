"""At lambda=0.02 (near Fermat): classify the 10 edges at the pair (w~, a w~) as pairing/legs/bases and
measure angles at the midpoint P (fixed point of a) relative to the pair axis."""
import sys, math, cmath, numpy as np
import os
HERE = os.path.dirname(os.path.abspath(__file__))
P6 = os.path.normpath(os.path.join(HERE, '..', '..', 'strebel-delaunay'))   # Paper 6 certified code
CERT = os.path.normpath(os.path.join(HERE, '..', 'certificate'))
sys.path.insert(0,P6)
import g3delaunay as G, wall as Wm, tracewall as TW
for lam in [0.02, 0.02j*1]:
    T=TW.Tracker(); uw,gens=T.move(complex(lam))
    a,b,c=gens
    fp=lambda X:[r for r in np.roots([X[1,0],X[1,1]-X[0,0],-X[0,1]]) if abs(r)<1][0]
    P=fp(a); 
    # move P to 0: Mobius m(z)=(z-P)/(1-conj(P)z)
    m=lambda z:(z-P)/(1-np.conj(P)*z)
    pts=[]
    for w in TW.WORDS:
        z=G.act(TW.word_mats(gens,w),uw)
        if abs(z)<0.99 and all(abs(z-p)>1e-7 for p in pts): pts.append(z)
    Z=np.array([m(z) for z in pts]); near=sorted(Z,key=abs)[:2]
    axis=math.degrees(cmath.phase(near[0]))%180
    # Fermat neighbours of P: the 16 points at distance ~ l8 from P (8 neighbouring pairs)
    d=np.array([2*math.atanh(abs(z)) for z in Z])
    ring=[z for z,dd in zip(Z,d) if 1.2<dd<1.9]
    # group into pairs by proximity -> neighbour vertices (pair midpoints)
    mids=[]
    for z in ring:
        if all(abs(z-mm[0])>0.05 for mm in mids):
            q=[y for y in ring if abs(y-z)<0.3]; mids.append((np.mean(q),len(q)))
    angs=sorted((math.degrees(cmath.phase(mm[0]))%360) for mm in mids)
    # order-2 points of b,c conjugates near P: midpoints of legs
    legs=[]
    for w in TW.WORDS[:400]:
        M=TW.word_mats(gens,w)
        for X in (b,c):
            Y=M@X@np.linalg.inv(M); q=m(fp(Y))
            if 0.3<abs(q)<0.5 and all(abs(q-l)>1e-6 for l in legs): legs.append(q)
    print('lam',lam,'pair axis angle %.2f'%axis,'neighbour directions',[round(x,1) for x in angs])
    print('   leg-midpoint directions',sorted(round(math.degrees(cmath.phase(q))%360,1) for q in legs))
    # order-3 points (triangle centres of Z3 type): fixed points of r = a c b  (loop at infinity)
    r=a@c@b
    cents=[]
    for w in TW.WORDS[:600]:
        M=TW.word_mats(gens,w); Y=M@r@np.linalg.inv(M); q=m(fp(Y))
        if abs(q)<0.6 and all(abs(q-l)>1e-6 for l in cents): cents.append(q)
    print('   Z3-centre directions',sorted(round(math.degrees(cmath.phase(q))%360,1) for q in cents), [round(2*math.atanh(abs(q)),3) for q in cents][:3])

"""Re-run the uniformization certificate (Prop. 9.4) for every high-precision record,
with high-precision local monodromies and adaptive step refinement."""
import json, glob, sys, time
from decimal import Decimal as Dec
from ball import Ball
from heun_cert import make_eq, monodromy
from geom_cert import mob_of, fixed_points, invariant_circle, Disk
import uniform_cert as UC
import heun_certD as HD, dball as DB, odeD

def check(cert):
    return (cert['R']['sup_u2'] < 1 and abs(cert['R']['winding_y1']) + cert['R']['err'] < 0.01
            and all(cert[k]['sup_g2'] < 1 and abs(cert[k]['winding'] - cert[k]['expected']) + cert[k]['err'] < 0.01
                    for k in ('v1', '2i', 'inf')))

def recert(rec):
    n = rec['n']; t = float(rec['t'])
    lo, hi = Dec(rec['d1'][0]), Dec(rec['d1'][1])
    flo, fhi = float(lo), float(hi); flo -= 4e-16 * abs(flo); fhi += 4e-16 * abs(fhi)
    d1 = Ball((flo + fhi) / 2, (fhi - flo) / 2)
    eq, v1 = make_eq(Ball(t, 1e-16), n, d1)
    # high-precision group and local monodromies (t exact decimal, d1 = certified interval)
    tD = DB.Ball(Dec(rec['t']), 0.0, Dec(0))
    d1D = DB.Ball((lo + hi) / 2, float((hi - lo) / 2) * 1.000001, Dec(0))
    eqD, v1D = HD.make_eq(tD, n, d1D)
    toF = lambda M: [[Ball(M[i][j].m, M[i][j].r + 2e-16 * M[i][j].absm()) for j in range(2)] for i in range(2)]
    UC.HP[0] = lambda path: toF(eqD.transport(odeD.ident(), path))
    UC.HPD[0] = (lambda path: eqD.transport(odeD.ident(), path)) if '--hpfix' in sys.argv else None
    UC.HPEQ[0] = eqD if (len(sys.argv) > 1 and '--hp' in sys.argv) else None
    Ms = [toF(M) for M in HD.monodromy(eqD, v1D.m)]
    UC.L0[0] = None
    if '--frame' in sys.argv:
        # frame change: f^ = T(f) with T sending the invariant circle to the unit circle and f(0) to 0
        import numpy as np, math as _m
        Nb0, Nc0 = mob_of(Ms[1]), mob_of(Ms[2])
        m0, r20 = invariant_circle(fixed_points(Nb0), fixed_points(Nc0))
        mm, R = m0.m, _m.sqrt(r20.m.real); inside = abs(mm) < R
        U = np.array([[1, -mm], [0, R]]) if inside else np.array([[0, R], [1, -mm]])
        u0 = (U[0, 0] * 0 + U[0, 1]) / (U[1, 0] * 0 + U[1, 1])
        T = np.array([[1, -u0], [-np.conj(u0), 1]]) @ U
        UC.L0[0] = [[complex(T[1, 1]), complex(T[0, 1])], [complex(T[1, 0]), complex(T[0, 0])]]
        from ball import minv as _minv, mmul as _mmul
        L = [[Ball(UC.L0[0][i][j]) for j in range(2)] for i in range(2)]; Li = _minv(L)
        Ms = [_mmul(_mmul(Li, M), L) for M in Ms]
    Nb, Nc = mob_of(Ms[1]), mob_of(Ms[2])
    m, rad2 = invariant_circle(fixed_points(Nb), fixed_points(Nc)); D = Disk(m, rad2, base_f=Ball(UC.L0[0][0][1] / UC.L0[0][0][0]) if UC.L0[0] else Ball(0))
    av = abs(v1.m)
    last = None
    for frac in (0.12, 0.04, 0.015, 0.006):
        UC.FRAC = frac
        try:
            cert = UC.certificate(eq, D, v1.m, n, r1=min(0.3 * av, 0.45 * abs(v1.m - 2j)), r2=min(1.0, 0.45 * abs(v1.m - 2j)),
                                  rho_inf=max(1.5 * av, 4.0))
        except Exception as e:
            import traceback, os
            if os.environ.get('DEBUG'): traceback.print_exc(); sys.stderr.write('frac=%g\n' % frac); sys.stderr.flush()
            last = repr(e)[:150]; continue
        if check(cert):
            return True, frac, cert, D.inside
        last = cert
    return False, None, last, D.inside

if __name__ == '__main__':
    files = [f for f in sys.argv[1:] if not f.startswith('--')]
    for f in files:
        for l in open(f):
            if not l.startswith('{'): continue
            rec = json.loads(l); T = time.time()
            ok, frac, cert, inside = recert(rec)
            hp_ok = bool(rec['cycle_ok'] and rec['orient'][0] == rec['orient'][1] and rec['orient'][0] in (1, -1) and rec['psi_c'][0] > 0 and abs(abs((rec['tr_r'][0] + rec['tr_r'][1]) / 2) - 1) + (rec['tr_r'][1] - rec['tr_r'][0]) < 1e-6 and rec['a'][0] > 0 and rec['b'][0] > 0 and rec['tr_bc'][1] < -2)
            out = dict(t=rec['t'], n=rec['n'], a=rec['a'], b=rec['b'], d1=rec['d1'], hp_ok=hp_ok, cert_ok=ok, frac=frac,
                       inside=inside, cert=cert, time=time.time() - T)
            print(json.dumps(out), flush=True)

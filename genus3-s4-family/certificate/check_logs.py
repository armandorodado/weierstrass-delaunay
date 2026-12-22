"""Check the logs of the interval certificate of Theorem 6.2 (genus-three S4 family).

    python3 check_logs.py              # seconds: every logged box passed; boxes cover both t-intervals
    python3 check_logs.py --rerun 3    # also re-certify 3 random boxes from scratch (~1-4 min each)

A box record is accepted when: certified = true, all five psi_e > 0, the corner sum contains 2 pi,
the cyclicity check at the centre passed, and the d1 band has opposite signs of G on its two edges.
"""
import sys, os, json, glob, random, math
HERE = os.path.dirname(os.path.abspath(__file__))
LOGS = os.path.join(HERE, 'logs')
TARGETS = {'lambda<0': (0.1, 0.5155), 'lambda>0': (0.5191, 0.93)}
FILES = {'lambda<0': ['chainA.jl', 'chainB.jl', 'chainF.jl', 'chainG.jl', 'chainH.jl'],
         'lambda>0': ['chainC.jl', 'chainD.jl', 'chainD2.jl']}

def accepted(r):
    if not r.get('certified'): return False
    cs = r['corner_sum_minus_2pi']
    opp = (r['G_minus'][1] < 0 < r['G_plus'][0]) or (r['G_plus'][1] < 0 < r['G_minus'][0])
    return r['psi_min_over_2pi'] > 0 and cs[0] <= 0 <= cs[1] and r['cyclic_by_symmetry'] and opp

def load(name):
    out = []
    for f in FILES[name]:
        for l in open(os.path.join(LOGS, f)):
            r = json.loads(l); r['_file'] = f; out.append(r)
    return out

def coverage(boxes, a, b):
    iv = sorted({tuple(r['t']) for r in boxes})
    cur = a
    for lo, hi in iv:
        if lo <= cur + 1e-15 and hi > cur: cur = hi
    return cur >= b - 1e-15, cur

def main():
    ok_all = True; recs = {}
    for name, (a, b) in TARGETS.items():
        rs = load(name); good = [r for r in rs if accepted(r)]
        recs[name] = rs
        covered, reach = coverage(good, a, b)
        print(f"{name}: {len(good)} accepted boxes (of {len(rs)} attempts) cover t in [{a}, {b}]: {covered}"
              + ("" if covered else f"  (only up to t = {reach})"))
        print(f"    min psi/2pi = {min(r['psi_min_over_2pi'] for r in good):.4f},"
              f" max corner-sum width = {max(r['corner_sum_minus_2pi'][1] - r['corner_sum_minus_2pi'][0] for r in good):.2e},"
              f" widths {min(r['t'][1]-r['t'][0] for r in good):.1e} .. {max(r['t'][1]-r['t'][0] for r in good):.1e}")
        ok_all &= covered
    if '--rerun' in sys.argv:
        k = int(sys.argv[sys.argv.index('--rerun') + 1])
        import certbox_arb as CB, tmarb
        from tmarb import TMA
        from flint import acb, acb_poly
        cands = []
        for name, rs in recs.items():
            byfile = {}
            for r in rs:
                if accepted(r): byfile.setdefault(r['_file'], []).append(r)
            for f, L in byfile.items():
                for p, r in zip(L[:-1], L[1:]):
                    if 'nextI' in p and 'dp' in p:
                        side = -1 if abs(r['t'][0] - p['t'][1]) < 1e-15 else (1 if abs(r['t'][1] - p['t'][0]) < 1e-15 else 0)
                        if side: cands.append((p, r, side))
        random.seed(int(sys.argv[sys.argv.index('--seed') + 1]) if '--seed' in sys.argv else None)
        for p, r, side in random.sample(cands, min(k, len(cands))):
            ta, tb = r['t']
            g = CB.shift_poly(TMA(acb_poly([acb(x) for x in p['dp']])), ((ta + tb) / 2) - p['center'])
            CB.EPS_HINT[0] = p['eps_d']
            print(f"re-certifying [{ta:.6f}, {tb:.6f}] ({r['_file']}) ...", flush=True)
            try:
                o, _, _ = CB.certify_box(ta, tb, tuple(p['nextI']), g, side=side)
            except Exception as e:
                print("    failed:", repr(e)[:120]); ok_all = False; continue
            print(f"re-certified [{ta:.6f}, {tb:.6f}]: certified = {o['certified']}, psi_min/2pi = {o['psi_min_over_2pi']:.4f},"
                  f" logged {r['psi_min_over_2pi']:.4f}  ({o['time']:.0f} s)")
            ok_all &= bool(o['certified'])
    print("ALL CHECKS PASSED" if ok_all else "CHECK FAILED")
    sys.exit(0 if ok_all else 1)

if __name__ == '__main__':
    main()

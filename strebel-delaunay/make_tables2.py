import json, glob, math
def fl(x, d=8): return math.floor(x * 10**d) / 10**d
def ce(x, d=8): return math.ceil(x * 10**d) / 10**d
def iv(lo, hi, d=8): return "[%.*f,\\,%.*f]" % (d, fl(lo, d), d, ce(hi, d))
S = {}
for l in open('final2/strebel.log'):
    if not l.startswith('{'): continue
    r = json.loads(l); S[round(r['t'], 4)] = r['a']
D = {}
for f in glob.glob('final2/recert*.jsonl'):
    for l in open(f):
        try: r = json.loads(l)
        except: continue
        r['ok'] = bool(r['hp_ok'] and r['cert_ok'])
        k = (r['n'], round(float(r['t']), 4))
        if k not in D or (r['ok'] and not D[k]['ok']): D[k] = r
rows = []; bad = []
for t in sorted(S):
    k = (2, t)
    if k not in D: continue
    r = D[k]
    if not r['ok']: bad.append(k); continue
    ad, as_ = r['a'], S[t]
    sign = '$<$' if ad[1] < as_[0] else ('$>$' if ad[0] > as_[1] else '?')
    rows.append("$%s$ & $%s$ & $%s$ & %s\\\\" % (('%g' % t), iv(*ad), iv(*as_), sign))
print("\n".join(rows)); print('BAD', bad, 'missing', [t for t in S if (2, t) not in D])
print()
for t in [0.3, 0.48, 0.65, 0.85]:
    if (2, t) not in D: continue
    a2 = D[(2, t)]['a']; s = S[t]
    for n in (3, 4, 6):
        if (n, t) not in D or not D[(n, t)]['ok']: continue
        an = D[(n, t)]['a']
        # fraction of the gap closed: (a_n - a_2)/(a_S - a_2), interval
        num = (an[0] - a2[1], an[1] - a2[0]); den = (s[0] - a2[1], s[1] - a2[0])
        q = [num[i] / den[j] for i in range(2) for j in range(2)]
        print("$%g$ & $%d$ & $%s$ & $[%.4f,\\,%.4f]$\\\\" % (t, n, iv(*an), fl(min(q), 4), ce(max(q), 4)))

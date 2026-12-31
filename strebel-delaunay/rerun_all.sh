#!/bin/bash
# Regenerate every certificate of Section 9 from scratch (after the December 2026 audit fixes).
# Stage 1: high-precision uniformization + Delaunay points (two lanes, ~1 h on 2 cores).
# Stage 2: Strebel points; frame re-certification of points whose built-in check failed.
# Stage 3: interval proofs, window proof, tables (see README).
cd "$(dirname "$0")"
mu() { python3 -c "import json; print(json.dumps(json.load(open('mu_guess.json'))['$1']))"; }
MUALL="$(cat mu_all.json)"
L1=$(sed -n 1p lanes.txt); L2=$(sed -n 2p lanes.txt)
stage1() {
  lane1() {
    MU="$(mu 2)" python3 delaunay_hp.py 2 0 0.15,0.2,0.25,0.3,0.35,0.4,0.45,0.48,0.5 > final2/n2_a.log 2>&1
    MU="$MUALL"  python3 delaunay_hp.py 2 0 0.495,0.505,0.5105,0.5137,0.5155 > final3/lane1.log 2>&1
    MU="$MUALL"  python3 delaunay_hp.py 2 0 $L1 > final4/lane1.log 2>&1
    MU="$(mu 3)" python3 delaunay_hp.py 3 0 0.3,0.48,0.65,0.85 > final2/n3.log 2>&1
    MU="$(mu 6)" python3 delaunay_hp.py 6 0 0.3,0.48 > final2/n6a.log 2>&1
  }
  lane2() {
    MU="$(mu 2)" python3 delaunay_hp.py 2 0 0.54,0.56,0.6,0.65,0.7,0.75,0.8,0.85,0.9 > final2/n2_b.log 2>&1
    MU="$MUALL"  python3 delaunay_hp.py 2 0 0.534,0.527,0.5225,0.5203,0.5191 > final3/lane2.log 2>&1
    MU="$MUALL"  python3 delaunay_hp.py 2 0 $L2 > final4/lane2.log 2>&1
    MU="$(mu 4)" python3 delaunay_hp.py 4 0 0.3,0.48,0.65,0.85 > final2/n4.log 2>&1
    MU="$(mu 6)" python3 delaunay_hp.py 6 0 0.65,0.85 > final2/n6b.log 2>&1
  }
  lane1 & lane2 & wait
}
stage2() {
  python3 run_strebel2.py 0.15,0.2,0.25,0.3,0.35,0.4,0.45,0.48,0.5,0.54,0.56,0.6,0.65,0.7,0.75,0.8,0.85,0.9 > final2/strebel.log 2>&1 &
  python3 run_strebel2.py 0.495,0.505,0.5105,0.5137,0.5155,0.5165,0.534,0.527,0.5225,0.5203,0.5191,0.5184,0.1,0.07,0.05,0.0925,0.93,0.95,$L1,$L2 > final3/strebel.log 2>&1 &
  wait
  cat final2/n2_a.log final2/n3.log final2/n6a.log | grep '^{' > final2/lane1.jl
  cat final2/n2_b.log final2/n4.log final2/n6b.log | grep '^{' > final2/lane2.jl
  python3 recert.py --frame final2/lane1.jl > final2/recert1.jsonl 2> final2/recert1.err &
  python3 recert.py --frame final2/lane2.jl > final2/recert2.jsonl 2> final2/recert2.err &
  wait
  # final3/final4 points whose built-in check failed: frame re-certification (t = 0.1 also in 34 digits)
  cat final3/lane*.log final4/lane*.log | grep '^{' | python3 -c "
import sys, json
for l in sys.stdin:
    r = json.loads(l)
    if not r.get('ok'): print(l.strip())" > final4/redo.jl
  grep '\"t\": \"0.1\"' final4/redo.jl > final4/t01.jl || true
  python3 recert.py --frame final4/redo.jl > final4/recert1.jsonl 2> final4/recert1.err
  [ -s final4/t01.jl ] && python3 recert.py --hp --hpfix final4/t01.jl > small/t01_hp.jsonl 2> small/t01_hp.err
  echo DONE > final4/done
}
case "$1" in
  1) stage1 ;;
  2) stage2 ;;
  *) stage1; stage2 ;;
esac

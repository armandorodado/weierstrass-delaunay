#!/bin/bash
cd "$(dirname "$0")"
mu() { python3 -c "import json; print(json.dumps(json.load(open('mu_guess.json'))['$1']))"; }
lane1() {
  MU="$(mu 2)" python3 delaunay_hp.py 2 0 0.15,0.2,0.25,0.3,0.35,0.4,0.45,0.48,0.5 > final2/n2_a.log 2>&1
  MU="$(mu 3)" python3 delaunay_hp.py 3 0 0.3,0.48,0.65,0.85 > final2/n3.log 2>&1
  MU="$(mu 6)" python3 delaunay_hp.py 6 0 0.3,0.48 > final2/n6a.log 2>&1
}
lane2() {
  MU="$(mu 2)" python3 delaunay_hp.py 2 0 0.54,0.56,0.6,0.65,0.7,0.75,0.8,0.85,0.9 > final2/n2_b.log 2>&1
  MU="$(mu 4)" python3 delaunay_hp.py 4 0 0.3,0.48,0.65,0.85 > final2/n4.log 2>&1
  MU="$(mu 6)" python3 delaunay_hp.py 6 0 0.65,0.85 > final2/n6b.log 2>&1
}
lane1 & lane2 & wait
python3 run_strebel2.py 0.15,0.2,0.25,0.3,0.35,0.4,0.45,0.48,0.5,0.54,0.56,0.6,0.65,0.7,0.75,0.8,0.85,0.9 > final2/strebel.log 2>&1 &
cat final2/n2_a.log final2/n3.log final2/n6a.log | grep '^{' > final2/lane1.jl
cat final2/n2_b.log final2/n4.log final2/n6b.log | grep '^{' > final2/lane2.jl
python3 recert.py --frame final2/lane1.jl > final2/recert1.jsonl 2> final2/recert1.err &
python3 recert.py --frame final2/lane2.jl > final2/recert2.jsonl 2> final2/recert2.err &
wait
echo DONE > final2/done

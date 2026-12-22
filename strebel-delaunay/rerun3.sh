#!/bin/bash
cd "$(dirname "$0")"
export MU="$(cat mu_new.json)"
( python3 delaunay_hp.py 2 0 0.495,0.505,0.5105,0.5137,0.5155,0.5165,0.1,0.07,0.93 > final3/lane1.log 2>&1 ) &
( python3 delaunay_hp.py 2 0 0.534,0.527,0.5225,0.5203,0.5191,0.5184,0.05,0.95 > final3/lane2.log 2>&1 ) &
wait
grep '^{' final3/lane1.log > final3/l1.jl; grep '^{' final3/lane2.log > final3/l2.jl
python3 recert.py --frame final3/l1.jl > final3/recert1.jsonl 2> final3/recert1.err &
python3 recert.py --frame final3/l2.jl > final3/recert2.jsonl 2> final3/recert2.err &
wait
echo DONE > final3/done

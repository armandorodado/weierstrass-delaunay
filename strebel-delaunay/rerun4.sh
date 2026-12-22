#!/bin/bash
cd "$(dirname "$0")"
while [ ! -f final3/done ]; do sleep 30; done
mkdir -p final4
export MU="$(cat mu_new4.json)"
( python3 delaunay_hp.py 2 0 0.4301,0.4891,0.5122,0.5263,0.5473,0.5732,0.6235 > final4/lane1.log 2>&1 ) &
( python3 delaunay_hp.py 2 0 0.4668,0.508,0.5241,0.5301,0.5568,0.59,0.683 > final4/lane2.log 2>&1 ) &
wait
grep '^{' final4/lane1.log > final4/l1.jl; grep '^{' final4/lane2.log > final4/l2.jl
python3 recert.py --frame final4/l1.jl > final4/recert1.jsonl 2> final4/recert1.err &
python3 recert.py --frame final4/l2.jl > final4/recert2.jsonl 2> final4/recert2.err &
wait
echo DONE > final4/done

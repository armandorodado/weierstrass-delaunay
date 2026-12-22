#!/bin/bash
cd "$(dirname "$0")"
export MU="$(cat mu_all.json)"
L1=$(sed -n 1p lanes.txt); L2=$(sed -n 2p lanes.txt)
( python3 delaunay_hp.py 2 0 $L1 > final4/lane1.log 2>&1 ) &
( python3 delaunay_hp.py 2 0 $L2 > final4/lane2.log 2>&1 ) &
wait; echo DONE > final4/done

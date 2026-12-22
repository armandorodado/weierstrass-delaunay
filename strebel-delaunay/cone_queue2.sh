#!/bin/bash
cd "$(dirname "$0")"
while pgrep -f "delaunay_hp.py 2 0 0.85" >/dev/null || pgrep -f "delaunay_hp.py 3 0 0.3" >/dev/null; do sleep 15; done
MU='{"0.3": -0.565, "0.48": -0.546, "0.65": -0.428, "0.85": -0.112, "w": 0.06}' python3 delaunay_hp.py 6 0 0.3,0.48,0.65,0.85 > final/n6.log 2>&1 &
MU='{"0.3": -0.546, "0.48": -0.527, "0.65": -0.414, "0.85": -0.109, "w": 0.06}' python3 delaunay_hp.py 4 0 0.3,0.48,0.65,0.85 > final/n4.log 2>&1 &
wait

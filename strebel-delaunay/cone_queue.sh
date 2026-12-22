#!/bin/bash
cd "$(dirname "$0")"
while pgrep -f "delaunay_hp.py 2 0" >/dev/null; do sleep 20; done
python3 delaunay_hp.py 3 0 0.3,0.48,0.65,0.85 > hp_n3.log 2>&1 &
python3 delaunay_hp.py 6 0 0.3,0.48,0.65,0.85 > hp_n6.log 2>&1 &
wait
python3 delaunay_hp.py 4 0 0.3,0.48 > hp_n4a.log 2>&1 &
python3 delaunay_hp.py 4 0 0.65,0.85 > hp_n4b.log 2>&1 &
wait

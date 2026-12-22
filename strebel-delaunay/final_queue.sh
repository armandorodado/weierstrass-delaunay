#!/bin/bash
cd "$(dirname "$0")"
python3 delaunay_hp.py 2 0 0.3,0.25,0.2,0.15,0.1,0.48,0.5,0.54,0.56,0.07,0.05 > final/n2_a.log 2>&1 &
python3 delaunay_hp.py 2 0 0.35,0.4,0.45,0.6,0.65,0.7,0.75,0.8,0.85,0.9 > final/n2_b.log 2>&1 &
wait
python3 delaunay_hp.py 3 0 0.3,0.48,0.65,0.85 > final/n3.log 2>&1 &
python3 delaunay_hp.py 6 0 0.3,0.48,0.65,0.85 > final/n6.log 2>&1 &
wait
python3 delaunay_hp.py 4 0 0.3,0.48 > final/n4a.log 2>&1 &
python3 delaunay_hp.py 4 0 0.65,0.85 > final/n4b.log 2>&1 &
wait

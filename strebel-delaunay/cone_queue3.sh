#!/bin/bash
cd "$(dirname "$0")"
while pgrep -f "cone_queue2.sh" >/dev/null; do sleep 15; done
MU='{"0.85": -0.103, "w": 0.04}' python3 delaunay_hp.py 3 0 0.85 > final/n3b.log 2>&1

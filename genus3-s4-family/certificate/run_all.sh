#!/bin/bash
# Regenerate every genus-three certificate from the certified d1 brackets of Paper 6
# (../../strebel-delaunay/final*/, small/).  Two workers in parallel; logs go to new_logs/ (move them to logs/ to check them with check_logs.py).
cd "$(dirname "$0")"
mkdir -p new_logs
G1="0.1 0.2 0.3 0.4 0.45 0.48 0.495 0.505 0.5105 0.5137 0.5191 0.5225 0.5263 0.5301 0.54 0.5568 0.5732 0.6 0.65 0.7 0.8 0.9"
G2="0.15 0.25 0.35 0.4301 0.4668 0.4891 0.5 0.508 0.5122 0.5155 0.5203 0.5241 0.527 0.534 0.5473 0.56 0.59 0.6235 0.683 0.75 0.85 0.93"
if [ "$1" != chains ]; then
  python3 certpoint.py $G1 > new_logs/certAll1.jl 2> new_logs/certAll1.err &
  python3 certpoint.py $G2 > new_logs/certAll2.jl 2> new_logs/certAll2.err &
  wait
fi
# the eight chains (start grid point, end, log name), longest first
printf '%s\n' "0.4 0.2 chainB" "0.5155 0.4 chainA" "0.5191 0.6 chainC" "0.65 0.93 chainD2" \
              "0.2 0.15 chainF" "0.6 0.65 chainD" "0.15 0.12 chainH" "0.1 0.12 chainG" |
  xargs -P 2 -L 1 sh -c 'python3 certbox_arb.py from-grid "$0" "$1" new_logs/"$2".jl >> new_logs/chains.out 2>&1'
echo DONE > new_logs/done

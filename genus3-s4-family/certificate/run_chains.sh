#!/bin/sh
# Re-run the interval certificate of Theorem 6.2 from scratch (about 3-4 CPU-hours in total).
# Each chain starts at a grid point of [P6], whose certified enclosure of d1 is read from
# ../../strebel-delaunay/final*/.  Chains can run in parallel; the logs go to new_logs/.
cd "$(dirname "$0")"
mkdir -p new_logs
# lambda < 0  (t in [0.1, 0.5155])
python3 certbox_arb.py from-grid 0.5155 0.4  new_logs/chainA.jl
python3 certbox_arb.py from-grid 0.4    0.2  new_logs/chainB.jl
python3 certbox_arb.py from-grid 0.2    0.15 new_logs/chainF.jl
python3 certbox_arb.py from-grid 0.15   0.12 new_logs/chainH.jl
python3 certbox_arb.py from-grid 0.1    0.12 new_logs/chainG.jl
# lambda > 0  (t in [0.5191, 0.93])
python3 certbox_arb.py from-grid 0.5191 0.6  new_logs/chainC.jl
python3 certbox_arb.py from-grid 0.6    0.65 new_logs/chainD.jl
python3 certbox_arb.py from-grid 0.65   0.93 new_logs/chainD2.jl

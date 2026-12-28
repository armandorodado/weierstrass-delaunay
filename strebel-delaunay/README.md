# Certified computations for the Strebel–Delaunay comparison (Section 9)

Computer-assisted proofs for the D3-symmetric family Z_t = {t ω^k, −ω^k/t} in genus two
(Paper 6; theorem numbers refer to its January 2027 version). Pure Python 3: numpy and scipy are used for
floating-point root *guesses* only; every certified quantity uses the ball arithmetic below.

## Quick start

```bash
pip install numpy scipy
./rerun_all.sh 1          # Delaunay points, two lanes in parallel (~45 min on 2 cores)
./rerun_all.sh 2          # Strebel points and frame re-certification (~25 min)
python3 interval_proof.py                     # Thm 9.18 on [0.15, t_L] and [t_R, 0.93]
python3 interval_small.py "[2.1757632696115166, 0.1]"   # Lemma 9.17 on [0.05, 0.15] (see below)
python3 window_proof2.py 60 0 2 > window/w0.jl &         # Prop. 9.20, lane 0 of 2
python3 window_proof2.py 60 1 2 > window/w1.jl; wait     # lane 1 of 2 (~45 min in all)
cat window/w0.jl window/w1.jl > window/window_all.jl
python3 check_window.py window/window_all.jl final3/lane1.log
python3 lemma_smallt_M.py                     # the constant M of Lemma 9.16 (small/M.json)
python3 make_tables2.py > tables2.txt         # Tables 3 and 4 of the paper
```

The argument of `interval_small.py` is `[ell_lo(0.1), 0.1]`, where `ell_lo(0.1)` is the lower end
of the certified enclosure of ℓ(0.1); it is printed by

```bash
python3 -c "import json; from interval_proof import ell_of; \
r=[json.loads(l) for l in open('final4/lane1.log') if l.startswith('{') and json.loads(l)['t']=='0.1'][0]; \
print(ell_of(r['tr_bc'])[0])"
```

## Inputs

| file | role |
|---|---|
| `mu_guess.json`, `mu_all.json` | the fixed change of solution basis at the base point (one per cone order n, and per t for the extra grid points), read by `delaunay_hp.py` from the environment variable `MU`. It only moves the developing map near the centre of the disc; any value gives a valid certificate if the checks pass. |
| `lanes.txt` | the extra grid points (two lines, one per lane), and the small-t points 0.1, 0.07, 0.05 |

## Files

| file | role |
|---|---|
| `ball.py` | complex balls, IEEE double midpoints, outward-rounded radii |
| `dball.py` | complex balls with 34-digit `decimal` midpoints (correctly rounded) |
| `ode.py`, `odeD.py` | validated Taylor transport for y'' + S/2 y = 0 (Gronwall + Cauchy tail bound), double and decimal |
| `heun_cert.py`, `heun_certD.py` | the (2,2,3,n) quotient Heun equation, v = z^3 − z^-3, and its monodromy |
| `geom_cert.py` | fixed points, hyperbolic distances, orientation |
| `uniform_cert.py` | uniformization certificate (Prop. 9.4): \|u\|<1 on ∂R, winding numbers, local checks |
| `delaunay_hp.py` | Algorithm 9.9: root refinement and bracket for d1 (relative width ~2e-24), Delaunay certificate (Prop. 9.5) |
| `recert.py` | re-certification of logged brackets: `--frame` (frame change), `--hp --hpfix` (34-digit fixed points) |
| `strebel_cert.py`, `run_strebel2.py`, `strebel_box.py` | Algorithm 9.8: validated Gauss–Legendre quadrature of J(s, ε) (Prop. 9.1) |
| `interval_proof.py` | Algorithm 9.19: interval comparison, monotonicity direction checks, Strebel octahedral on intervals |
| `interval_small.py` | Lemma 9.17 on [0.05, 0.15] |
| `lemma_smallt_M.py` | the constant M = 0.72927 of Lemma 9.16 |
| `jet.py`, `tm.py`, `djet.py`, `tjet.py`, `jstrebel.py`, `beta_jet.py` | first-order jets and Taylor models for the window (Prop. 9.20) |
| `window_proof.py`, `window_proof2.py`, `check_window.py` | Algorithm 9.21 and its log checker |
| `make_tables2.py` | the LaTeX tables from `final2/` |
| `strebel_float.py`, `heun_float.py`, `heun_geom.py`, `delaunay_point.py`, `run_point.py` | floating-point pipeline (guesses only) |
| `end_proof.py` | experimental: the Delaunay derivative near t = 1 (not used in the paper's theorems) |

## Logs

| folder | content |
|---|---|
| `final2/` | the 18 points of Table 3 (n = 2) and the cone points n = 3, 4, 6; `strebel.log`; frame re-certification `recert*.jsonl` |
| `final3/`, `final4/` | extra grid points near t_0 and on [0.1, 0.93]; `final4/recert1.jsonl`; `final4/intervals.json` (output of `interval_proof.py`) |
| `small/` | `t01_hp.jsonl` (t = 0.1, 34-digit fixed points), `interval_small.json`, `M.json` |
| `window/` | `window_all.jl`, one JSON line per box |

A point is accepted if its inline certificate has `ok: true`, or if its re-certification has
`hp_ok` and `cert_ok` true. Points that fail both (0.05 and 0.07 for n = 2) are not used.

## Trusted primitives

IEEE-754 double arithmetic and `sqrt`; Python `decimal` (correctly rounded); libm/cmath accurate to
1e-13: relatively for exp, expm1, log, cosh, sinh, tanh, atan, asinh, acosh, atanh, hypot, and
absolutely for cos, sin, acos, asin, cmath.phase and complex exp, cos, sin (the interval comparison
allows 1e-12). Each result is widened accordingly.
Every constant (π, 1/3, cos(π/n), …) is enclosed in a ball before use.

## Changes after the second independent review (29 Dec 2026)

* `odeD.py`: the Taylor coefficient division used a double `1/(n+1)` and the transported values
  were rounded back to double midpoints, so the 34-digit enclosures could miss the true value by
  ~1e-17. Both fixed (`Ball(1)/Ball(n+1)`, decimal midpoints kept). The same division fixed in
  `ode.py` and `djet.py`.
* `strebel_cert.py`: Legendre recurrence and prefactor divisions now in ball arithmetic.
* `tjet.py`: step conjugation scales are powers of two (exact).
* `dball.py`: the slack in `re()`/`im()` raised from 1e-16 to 2.3e-16 relative.
* `arbheun.py`: `1/(n(n+1))` as an Arb ball.
* `interval_proof.py` checks the direction of monotonicity (ℓ increasing, a_Del and a_Str
  decreasing along the grid); `window_proof2.py` logs the d1-box and `check_window.py` checks that
  the certified d1(t_L) lies in the first box.
* All certificates were regenerated with `rerun_all.sh`; the conclusions (t_L = 0.5137,
  t_R = 0.5225, t_max = 0.93, the tables) are unchanged.

## Earlier changes

* Dec 2026, first review: exact step endpoints in the transport; stable decimal complex square
  root; Strebel analyticity on a cover of the filled Bernstein ellipse; ψ_c > 0 and |tr r| = 1
  checks.
* 9 Dec 2026: `Sbound` takes the smaller of the termwise bound and the bound from
  Σ d_p/(v−p) = Σ d_p p/(v(v−p)) (valid since d1 + d2 + conj(d2) = 0); `--hpfix` in
  `uniform_cert.py`.

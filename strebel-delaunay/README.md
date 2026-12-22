# Certified computations for the Strebel–Delaunay comparison (Section 9)

Code for *Strebel Differentials and the Weierstrass–Delaunay Decomposition of the Hyperelliptic
Locus* (in preparation). The genus-three certificate in
[`../genus3-s4-family/certificate/`](../genus3-s4-family/certificate/) imports `ball.py`,
`heun_cert.py`, `geom_cert.py`, `ode.py`, `delaunay_point.py`, `run_point.py`, and reads the
certified values of `d₁` from `final*/`.

Computer-assisted proofs at explicit points of the D3-symmetric family
Z_t = {t ω^k, −ω^k/t} in genus two. Pure Python 3 (numpy, scipy for floating-point
root *guesses* only; all certified quantities use the ball arithmetic below).

## Files

| file | role |
|---|---|
| `ball.py` | complex balls, IEEE double midpoints, outward-rounded radii |
| `dball.py` | complex balls with 34-digit `decimal` midpoints (correctly rounded) |
| `ode.py`, `odeD.py` | validated Taylor transport for y'' + S/2 y = 0 (Gronwall + Cauchy tail bound) |
| `heun_cert.py`, `heun_certD.py` | the (2,2,3,n) quotient Heun equation, v = z^3 − z^-3, and its monodromy |
| `geom_cert.py` | fixed points, invariant circle, hyperbolic distances, orientation |
| `uniform_cert.py` | uniformization certificate (Prop. 9.4): \|u\|<1 on ∂R, winding numbers, local checks |
| `delaunay_point.py`, `run_point.py` | float pipeline (root bracketing, orientation, certificate) |
| `delaunay_hp.py` | high-precision pipeline: root refinement and bracket (relative width ~1e-24), trace geometry (Prop. 9.5) |
| `strebel_cert.py`, `run_strebel2.py` | validated Gauss–Legendre quadrature of the quotient period J(s, ε) (Prop. 9.1) |
| `strebel_float.py`, `heun_float.py` | floating-point prototypes (guesses only) |
| `make_tables.py` | builds the LaTeX tables from the logs |
| `final/*.log`, `strebel_final.log` | certificate logs (JSON lines) |

## Running

```
python3 run_strebel2.py 0.05,0.07,...,0.9 > strebel_final.log
python3 delaunay_hp.py 2 0 0.3,0.25,...      # n = 2 (cone angle pi); also n = 3, 4, 6
python3 make_tables.py
```

Each Delaunay point takes about 5 minutes (two high-precision monodromy evaluations per
secant step, 34-digit decimals); each Strebel point about 3–13 seconds.

## Trusted primitives

IEEE-754 double arithmetic and sqrt; Python `decimal` (correctly rounded); libm
exp, cos, sin, cosh, acos assumed accurate to 1e-13 absolute.

## Changes after independent review (Dec 2026)

* Transport steps now run between exactly representable points with the step taken as the
  exact ball difference of the endpoints (previously the rounded endpoint `v + h` left
  unaccounted gaps of ~1e-16|v|, which invalidated the 34-digit enclosures).
* Stable decimal complex square root (no cancellation near the real axis).
* Strebel quadrature: analyticity on each Bernstein ellipse is certified on a cover of the
  filled ellipse (branch cuts and poles excluded), not only the boundary sup-norm.
* Delaunay acceptance also checks the third edge orbit (psi_c > 0) and |tr r| = 1.
* All certificates were rerun from scratch (`rerun.sh`, logs in `final2/`).

## Closing (0.05, 0.15) (9 Dec 2026)

* `ode.py`, `odeD.py`: `Sbound` takes the smaller of the termwise bound and the bound from
  sum_p d_p/(v-p) = sum_p d_p p/(v(v-p)), valid because d1 + d2 + conj(d2) = 0 (set by
  `heun_cert*.make_eq` via `sumd_zero`).  The termwise bound made rho^2 S_rho grow linearly
  in |v|, which blew up the truncation radius on the long paths near infinity at small t
  (10^5 at |v| = 1500 for t = 0.1; now 10^-10).  Both bounds are valid, so earlier
  certificates (computed with the looser bound) stand.
* `uniform_cert.py`: with `--hpfix`, fixed points of the local monodromies are computed in
  34-digit balls before rounding to double.
* `t = 0.1` certified: `python3 recert.py --hp --hpfix final4/t01.jl` (log
  `small/t01_hp.jsonl`; also passes with `--frame`).
* `interval_small.py "[ell_lo(0.1), 0.1]"`: Lemma 9.11, the three intervals on [0.05, 0.15]
  (pen-and-paper bounds for ell on [0.05, 0.1], certified ell(0.1), ell(0.15) on [0.1, 0.15];
  certified Strebel values at 0.0925, 0.1, 0.15).  Output `small/interval_small.json`.

## Window around t0 (9 Dec 2026)

* `jet.py` (first-order jets over balls), `tm.py` (first-order Taylor models over balls in the
  parameters), `tjet.py` (Heun transport with jets of Taylor models; derivative tails by Cauchy's
  estimate on a complex parameter polydisc; steps conjugated by diag(1, 0.5/dist)),
  `jstrebel.py` (Strebel quadrature with jets of Taylor models), `beta_jet.py` (b_Del = beta(ell)
  and beta' in real-interval jets).  `ball.py`: Ball arithmetic defers to jets / Taylor models.
* `window_proof2.py 60 <lane> 3`: Prop. 9.13, 60 boxes covering [0.5137, 0.5225];
  logs `window/window_all.jl` (all ok; b_Str' >= 0.6612 > 0.6069 >= b_Del').
* `end_proof.py`: Delaunay derivative at the end t -> 1 (base point v = 1); boxes must be
  ~3e-4 wide (not run to completion; see Section 9.7).

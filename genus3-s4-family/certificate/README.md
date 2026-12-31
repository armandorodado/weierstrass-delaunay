# Interval certificate for Theorem 6.2 (genus-three S₄ family)

Computer-assisted proof that the Weierstrass–Delaunay decomposition of the quartic
`X_λ : x⁴+y⁴+z⁴+λ(x²y²+y²z²+z²x²) = 0` has

* 24 triangles and 8 cyclic hexagons for every λ ∈ [−0.969, −0.0096], and
* 8 equilateral triangles and 24 cyclic quadrilaterals for every λ ∈ [0.0066, 1.937].

The quotient `X_λ/S₄` is the (2,2,2,3) orbifold `O_t` of the Strebel–Delaunay paper (Paper 6,
code in [`../../strebel-delaunay/`](../../strebel-delaunay/)), with `t³ − t⁻³ = v₁(λ)`; the
certificate works in the parameter `t ∈ [0.1, 0.5155] ∪ [0.5191, 0.93]`.

## Quick check (seconds)

```bash
pip install numpy scipy python-flint==0.9.0
python3 check_logs.py                 # every logged box passed; the boxes cover both t-intervals
python3 check_logs.py --rerun 3       # also re-certify 3 random boxes from scratch (1-4 min each)
```

## Files

| file | role |
|---|---|
| `arbheun.py` | the Heun transport of Paper 6 in Arb ball arithmetic (python-flint): same equation, steps and truncation bound; Taylor-model version `TMEquation` |
| `tmarb.py` | univariate Taylor models over Arb in `τ = t − t_c`, with the uncertainty `δ` of `d₁` carried as an exact linear term |
| `certbox_arb.py` | the box certificate and the chain driver (`from-grid`, `chain`, `resume`) |
| `certpoint.py` | the pointwise certificate at the 44 grid points of Paper 6 |
| `g3delaunay.py` | floating-point Delaunay pipeline (combinatorics at the box centre; guesses only) |
| `check_logs.py` | log checker and spot re-certification |
| `run_all.sh` | regenerates the 44 pointwise certificates and all eight chains, two workers in parallel (about 3.7 CPU-hours; logs in `new_logs/`; `run_all.sh chains` skips the pointwise part) |
| `logs/chain*.jl` | one JSON line per box attempt (`certified`, ψ enclosures, corner sum, bands of `λ` and `d₁`) |
| `logs/certAll*.jl` | the pointwise certificates at the 44 grid points |

## What a box certificate proves

For `t ∈ [t_a, t_b]`, all quantities are Taylor models of order 10 in `t − t_c` (16 for `t < 0.3`,
and 16 for a box that fails at order 10):

1. `λ(t) ∈ λ_p(t) ± ε_λ`, from `v₁(λ_p ∓ ε_λ) − (t³ − t⁻³)` having signs `∓` on the box;
2. `d₁(t) ∈ d_p(t) ± ε_d`, from `G = Im tr(ab)` having constant opposite signs on the two curves
   `d_p ± ε_d`, and the junction with the previous box (or a grid point of Paper 6);
3. with these models: the frame of Paper 6 (computed after a constant preconditioning by the
   floating-point frame at `t_c`, which keeps it well conditioned where the invariant circle in the
   basis at `v = 0` passes near infinity, around `λ = 1/2`), the star of a flex `w̃`, all cosh-distances, the
   five Delaunay angles `ψ_e > 0`, and a corner sum containing `2π`;
4. at the centre `t_c` only: the pairing edge and the reflection identities that make the
   quadrilaterals and hexagons cyclic.

The logic connecting these checks (band lemma, monotonicity, propagation of the identities in 4,
chaining) is formalized in Lean in [`../StageA/CertLogic.lean`](../StageA/CertLogic.lean).

## Provenance of the logs

All logs were regenerated on 29 December 2026 by `run_all.sh` with the present code, from the
corrected certificates of Paper 6 (second independent review). Changes in this regeneration:
`arbheun.py` encloses `1/(n(n+1))` in Arb; a grid point of Paper 6 is used only if its
uniformization is certified; the frame is preconditioned (see 3 above); a box that fails at
Taylor-model order 10 is retried at order 16 before it is halved. The earlier logs, produced by
development versions, did not all reproduce with the published scripts (the chain on
[0.6, 0.65] failed near `λ = 1/2`), which is why they were replaced.

## Trusted primitives

Arb (via python-flint 0.9.0) for all certified arithmetic; the ball arithmetic of Paper 6
(`ball.py`, IEEE doubles with outward-rounded radii) for the pointwise certificates and the
grid values of `d₁`. NumPy/SciPy are used only for guesses.

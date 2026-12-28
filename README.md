# weierstrass-delaunay

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.23870957.svg)](https://doi.org/10.5281/zenodo.23870957)

Code and formal proofs for the **Weierstrass–Delaunay cell decomposition** of the
moduli space of genus-two Riemann surfaces and of the hyperelliptic locus in every
genus.

A hyperelliptic Riemann surface *X* of genus *g* is a double cover of the sphere,
branched at its 2*g*+2 Weierstrass points. The quotient is a hyperbolic sphere with
2*g*+2 cone points of angle π, and the Delaunay decomposition of those cone points
is canonical: it involves no choices and no extra marked points. Grouping surfaces
by the combinatorial type of this decomposition gives a mapping-class-group
invariant cell decomposition of the moduli space. This repository contains the
code that classifies the types, decides which of them occur, formally verifies
the finite combinatorics, and checks the resulting cell complex against known
invariants of the moduli space.

The code accompanies a series of papers by A. Rodado Amaris, building on the
author's PhD thesis (University of Melbourne, 2007).

## Contents

| Folder | Paper | What it checks |
|---|---|---|
| [`paper1-genus2-combinatorics/`](paper1-genus2-combinatorics/) | *Delaunay Combinatorics of the Moduli and Teichmüller Space of Closed Genus-Two Riemann Surfaces*, [arXiv:2611.18684](https://arxiv.org/abs/2611.18684) | Lean 4 formalization of the classification, automorphism groups and flip orbit; all enumerations of the paper |
| [`paper2-circle-pattern-systems/`](paper2-circle-pattern-systems/) | *Circle-Pattern Linear Systems for the Twenty Trivalent Delaunay Types of a Genus-Two Surface: Rank, Feasibility and Polytope Dimension*, [arXiv:2611.29848](https://arxiv.org/abs/2611.29848) | Lean 4 formalization of the rank, infeasibility, forced coordinates, dimensions, vertices and facets of the twenty angle systems; independent check of every finite statement of the paper |
| [`paper4-higher-genus/`](paper4-higher-genus/) | *Hyperelliptic Loci in Higher Genus: A General Theory, the Genus-Three Case, and Two Platonic Exceptions* (arXiv number to be added) | Bipyramid vertex counts, closed-form realizations, census of all simple triangulations with up to 12 vertices (Hall condition and odd-cycle patterns), Whitehead moves and genus reduction; Lean 4 verification of the finite instances |
| [`paper5-hyperelliptic-genus-g/`](paper5-hyperelliptic-genus-g/) | *Face-Constraint Independence, a Hall Criterion, and the Combinatorial Immersion C<sub>g−1</sub> → C<sub>g</sub> for Hyperelliptic Surfaces of Arbitrary Genus*, [arXiv:2612.02288](https://arxiv.org/abs/2612.02288) | Euler characteristic and rational homology of the cell decomposition of the hyperelliptic locus, genus 2 and 3; Lean 4 verification of the counting lemma and the Hall criterion in genus 2 and 3 |
| [`genus3-s4-family/`](genus3-s4-family/) | *Weierstrass–Delaunay Decompositions in Genus Three: Triangle-Group Quartics and the S<sub>4</sub> Family* (in preparation) | Interval certificate (Arb) of the Delaunay type for all λ ∈ [−0.969, −0.0096] ∪ [0.0066, 1.937]; Lean 4 + Mathlib formalization of the exact parts (singular members, flexes, Hessian identity, cone values, identification with the (2,2,2,3) orbifold) and of the logic of the certificate |
| [`strebel-delaunay/`](strebel-delaunay/) | *Strebel Differentials and the Weierstrass–Delaunay Decomposition of the Hyperelliptic Locus* (in preparation) | Certified uniformization, Strebel quadrature and Delaunay comparison for the D<sub>3</sub>-symmetric genus-two family (ball arithmetic in pure Python); also used by the genus-three certificate |

## Requirements

- Python 3.9 or later, with `numpy`, `scipy` (1.6 or later, for the HiGHS LP solver) and `networkx`:

  ```bash
  pip install -r requirements.txt
  ```

- For the formal proofs: [Lean 4](https://lean-lang.org), version 4.15.0 (core library only, no Mathlib).
  With [elan](https://github.com/leanprover/elan) installed, the `lean-toolchain` file selects the right version automatically.
  Exception: `genus3-s4-family/` is a Lake project that uses Mathlib (Lean 4.38.0-rc2, pinned in its
  `lean-toolchain` and `lakefile.toml`).

- For the genus-three interval certificate: `python-flint` 0.9.0 (Arb ball arithmetic),
  `pip install python-flint==0.9.0`.

## Paper 1: genus two

```bash
cd paper1-genus2-combinatorics
lean Paper1Combinatorics.lean        # about 25 s; no output means every theorem checked
python3 paper1_verification.py       # about 15 s; ends with "ALL CHECKS PASSED"
```

**`Paper1Combinatorics.lean`** (Remark 4.6 of the paper) proves:

- every simplicial triangulation of the sphere on six vertices is isomorphic to the
  octahedron or to the stacked triangulation, and there are exactly
  195 = 6!/48 + 6!/4 labelled ones (Theorem 3.6);
- the automorphism groups have orders 48 and 4, and 24 and 2 when restricted to
  orientation-preserving automorphisms (Proposition 3.7);
- the Whitehead-move (flip) orbit: all 12 flips of the octahedron give the stacked
  type; of the stacked type's 12 edges, 1 flips back, 4 flip to itself (one orbit)
  and 7 are inadmissible (Propositions 4.3–4.4, Theorem 4.5);
- the pentagon lemma and the Euler-count arithmetic (Lemmas 3.2, 3.3, 8.5).

The finite checks use `native_decide`, so they trust the Lean compiler as well as
the kernel.

**`paper1_verification.py`** (Remark 8.12) recomputes, on the dual-triangulation
side and independently of the paper's own programs:

| Check | Value |
|---|---|
| six-vertex sphere maps without degree-one vertices, by number of edges 12…6 | 20, 55, 97, 71, 31, 5, 1 (280 in total) |
| trivalent types; distinct abstract graphs | 20; 17 |
| contraction hierarchy from the two generic types | 2, 6, 22, 32, 22, 5, 1 (90 in total) |
| closure from Θ₆ by expansion only | 128 types; 66 of the 90 reached |
| closure by expansion and contraction | all 280 |
| realizable types: trivalent; all; per hierarchy level | 10; 116; 2, 5, 13, 12, 6, 2, 1 |
| explicit stacked configuration (Prop. 7.3, §7.4, Lemma 7.5) | cone angles, Delaunay criterion, perfect matching, symmetry |

## Paper 2: circle-pattern linear systems

```bash
cd paper2-circle-pattern-systems
lean Paper2CirclePatterns.lean      # about 15 s; no output means every theorem checked
python3 paper2_verification.py      # about 25 s; ends with "ALL CHECKS PASSED"
```

For each of the twenty trivalent Delaunay types, the angle system is A x = 1, x ≥ 0, where A is
the vertex–edge incidence matrix of the dual triangulation T (a loop counts 2).

**`Paper2CirclePatterns.lean`** (Section 10.2 of the paper) proves:

- rank A = 6 for all twenty types (Theorem 3.2);
- the type of signature (2,2,2,2,8,8) is infeasible, and the forced coordinates of the nine
  lower-dimensional types (Table 2), by `omega`, checked by the kernel;
- the exact dimension of every polytope: 6 for ten types, 1–3 for nine (Theorem 4.3);
- every vertex is half-integral, and the vertex counts and (m,h) distributions (Theorem 7.1, Table 3);
- the facet and admissible-edge counts, and that every facet is at a Whitehead-admissible edge
  (Table 4, Theorem 8.3).

**`paper2_verification.py`** (Section 10.1) recomputes everything from scratch, independently of the
paper's tables:

| Check | Value |
|---|---|
| trivalent types; abstractly isomorphic pairs | 20; {11,12}, {16,17}, {18,19} |
| polytope dimensions | 6 (ten types), 1, 2, 3 (nine types), empty (one type) |
| vertices | half-integral; 12, 9, 7, 4, 8, 3, 7, 8, 2, 2, 2, 4, 8, 7, 0, 2, 3, 9, 2, 11 |
| facets of the ten full-dimensional types | 85, all at admissible edges; 13 of 98 admissible edges are not facets |
| facet orbits under the automorphism groups | 52, paired into 26 walls |
| free unfolding from the cube | 1, 12, 108, 828, 6012, …; growth rate 7.0928 |

## Paper 4: higher genus

```bash
cd paper4-higher-genus
lean Paper4Checks.lean                 # about 45 s; no output means every theorem checked
python3 paper4_verification.py --quick # about 10 s (up to 10 vertices)
python3 paper4_verification.py         # about 5 min; ends with "ALL 98 CHECKS PASSED"
python3 paper4_verification.py --maps ../paper5-hyperelliptic-genus-g/Paper5FiniteChecks.lean
                                       # also checks the genus-2/3 multigraph census
```

For a triangulation T of the sphere with 2*g*+2 vertices, the polytope is
P̄(T) = {x ≥ 0 : A x = 1}, the fractional perfect matching polytope of T; its vertices are
the spanning subgraphs whose components are single edges and odd cycles.

**`Paper4Checks.lean`** (Section 10 of the paper) proves:

- for every g ≥ 2, (g+1) ∣ 6g iff g ∈ {2, 5}: vertex-regular triangulations exist only in
  genus 2 and 5 (Theorem 3.1);
- the closed-form identities cosh ℓ = 1+√2 (octahedron), 2+√5 (icosahedron), and
  cosh ℓ₁ = 2+√3, cosh ℓ₂ = 1+√3 (hexagonal bipyramid), in ℤ[√d];
- the 2g-gonal bipyramid has g²(g²+5)/3 vertices with the counts of Theorem 4.4 (g ≤ 8), and
  the rim-flip counts of Theorem 7.2 (g ≤ 7);
- for all 14 and 233 simple triangulations with 8 and 10 vertices: strict Hall ⇔ some vertex
  has h = n ⇔ every h ∈ {0, 6, …, n} occurs; non-realizable ones have only perfect matchings;
  every one has a perfect matching (Theorem 5.5); the reduction-lifting instances of Theorem 8.5.

**`paper4_verification.py`** (Section 9) checks:

| Check | Value |
|---|---|
| simple triangulations with 6–12 vertices | 2, 5, 14, 50, 233, 1249, 7595 |
| realizable / not, *g* = 2, 3, 4, 5 | 2/0, 13/1, 230/3, 7550/45 |
| realizable ⇔ every odd-cycle pattern occurs | all 7844 with an even number of vertices |
| bipyramid vertices, *g* = 2…8 | 12, 42, 112, 250, 492, 882, 1472 = g²(g²+5)/3 |
| icosahedron | 2265 vertices, 10 partitions into four faces |
| reduction: T_red realizable ⇒ T realizable | every reducible edge, up to 12 vertices |

## Paper 5: the hyperelliptic locus in genus *g*

```bash
cd paper5-hyperelliptic-genus-g
lean Paper5FiniteChecks.lean                           # about 10 minutes; no output means every theorem checked
python3 weierstrass_delaunay_check.py 6 --homology    # genus 2: a few seconds
python3 weierstrass_delaunay_check.py 8 --homology    # genus 3: about 50 minutes
```

**`Paper5FiniteChecks.lean`** (Section 11 of the paper) checks, for all 20 genus-2 and 862
genus-3 dual triangulations (the sphere triangulations with 6 or 8 vertices and no vertex of
degree one):

- the counting lemma (Lemma 3.2): V<sub>K</sub> − 2χ(K) ≥ 1 for every proper set of triangles,
  and = n − 4 for all of them — about 3.5 million subcomplexes;
- the Hall criterion (Theorem 6.2): the strict Hall condition holds exactly for the 10 and 451
  realizable triangulations, each with a checked positive solution; for each of the other 421 an
  `omega` theorem, checked by the Lean kernel, shows that no positive solution exists.


The argument is the number of cone points, *n* = 2*g* + 2. The script enumerates
all realizable Delaunay cells of the moduli space of the sphere with *n* cone points
modulo permutations, with their dimensions, automorphism groups and faces, and
checks two invariants:

- the **orbifold Euler characteristic**, against χ(M<sub>0,n</sub>)/n!, and its half
  for the hyperelliptic locus;
- the **rational Borel–Moore homology** of the cell complex, which must be ℚ in the
  top degree only, because the hyperelliptic locus is rationally acyclic.

| | genus 2 (*n* = 6) | genus 3 (*n* = 8) |
|---|---|---|
| realizable cells | 116 | 45,871 |
| orbifold Euler characteristic of the hyperelliptic locus | −1/240 = ζ(−3)/(−2) | −1/672 |
| rational cohomology | ℚ in degree 0 | ℚ in degree 0 |

The complete genus-3 output is in [`output_genus3.txt`](paper5-hyperelliptic-genus-g/output_genus3.txt).
The script exits with a non-zero status if any check fails.

## Genus three: the S<sub>4</sub> family

```bash
cd genus3-s4-family
python3 certificate/check_logs.py            # seconds; ends with "ALL CHECKS PASSED"
python3 certificate/check_logs.py --rerun 3  # re-certify 3 random boxes from scratch (a few minutes)
lake exe cache get    # download the Mathlib binaries
lake build            # builds StageA; no errors means every theorem checked
```

**`certificate/`** proves Theorem 6.2 of the paper: the Weierstrass–Delaunay decomposition of
`X_λ` has 24 triangles and 8 cyclic hexagons for every λ ∈ [−0.969, −0.0096], and 8 equilateral
triangles and 24 cyclic quadrilaterals for every λ ∈ [0.0066, 1.937]. It covers the parameter
interval by 214 boxes of Taylor models in Arb ball arithmetic, chained from certified grid points
of the Strebel–Delaunay paper (`strebel-delaunay/`); `certificate/run_all.sh` regenerates all logs
(about 3.7 CPU-hours). `numerics/` holds the exploratory floating-point scripts (not part of
any proof).

**`StageA/`** (Lean 4 + Mathlib) proves 52 theorems, none with `sorry`; `#print axioms` shows only the standard
axioms `propext`, `Classical.choice` and `Quot.sound`. Among them:

- `F_λ = x⁴+y⁴+z⁴+λ(x²y²+y²z²+z²x²)` is singular exactly for λ ∈ {−2, −1, 2} (over any field
  of characteristic ≠ 2);
- the Hessian identity `Hess F_λ = 72(λ+2)(3(λ−2)²x²y²z² + λs₂³) − 24λ(λ+6)s₂F_λ`, so the
  flexes are the points with `x²y²z² = w(λ)s₂³`, `w(λ) = −λ/(3(λ−2)²)`;
- the cone values of the quotient `X_λ/S₄`: the discriminant `16(λ−2)³(λ+1)³`, the weight-2
  members λ = 0, 3, and `A(0) = v₁(λ) = −(2λ+5)√((2−λ)/(λ+1)³)`, with `v₁` strictly increasing;
- the special parameters t(0), t(1/2), t(1), and `cosh ℓ₈ = 1+√2`;
- the logical steps of the interval certificate (band lemma via the intermediate value
  theorem, propagation of orbit identities, chaining of boxes).

The interval computations themselves, the hyperbolic geometry and uniformization are not
formalized; [`genus3-s4-family/README.md`](genus3-s4-family/README.md) lists each statement
with its Lean name and the exact scope.

## Citing

If you use this code, please cite the corresponding paper:

```bibtex
@article{RodadoAmaris-genus2,
  author  = {Rodado Amaris, Armando},
  title   = {Delaunay Combinatorics of the Moduli and {T}eichm{\"u}ller Space
             of Closed Genus-Two {R}iemann Surfaces},
  journal = {arXiv preprint arXiv:2611.18684},
  year    = {2026},
  doi     = {10.48550/arXiv.2611.18684}
}
```

For Paper 2:

```bibtex
@article{RodadoAmaris-circlepatterns,
  author  = {Rodado Amaris, Armando},
  title   = {Circle-Pattern Linear Systems for the Twenty Trivalent {D}elaunay Types
             of a Genus-Two Surface: Rank, Feasibility and Polytope Dimension},
  journal = {arXiv preprint arXiv:2611.29848},
  year    = {2026},
  doi     = {10.48550/arXiv.2611.29848}
}
```

For Paper 5:

```bibtex
@article{RodadoAmaris-hyperelliptic-genus-g,
  author  = {Rodado Amaris, Armando},
  title   = {Face-Constraint Independence, a {H}all Criterion, and the Combinatorial
             Immersion {$C_{g-1}\to C_g$} for Hyperelliptic Surfaces of Arbitrary Genus},
  journal = {arXiv preprint arXiv:2612.02288},
  year    = {2026},
  doi     = {10.48550/arXiv.2612.02288}
}
```

For Paper 4 (update the arXiv number once it is posted):

```bibtex
@article{RodadoAmaris-higher-genus,
  author  = {Rodado Amaris, Armando},
  title   = {Hyperelliptic Loci in Higher Genus: A General Theory, the Genus-Three
             Case, and Two {P}latonic Exceptions},
  journal = {arXiv preprint},
  year    = {2026}
}
```

the software itself (this DOI always resolves to the latest version):

```bibtex
@software{RodadoAmaris-weierstrass-delaunay,
  author    = {Rodado Amaris, Armando},
  title     = {weierstrass-delaunay: code and formal proofs for the
               {W}eierstrass--{D}elaunay cell decomposition of genus-two and
               hyperelliptic moduli spaces},
  publisher = {Zenodo},
  year      = {2026},
  doi       = {10.5281/zenodo.23870957},
  url       = {https://github.com/armandorodado/weierstrass-delaunay}
}
```

and, for the original framework,

```bibtex
@phdthesis{RodadoAmaris2007,
  author = {Rodado Amaris, Armando J.},
  title  = {Weierstrass Points and Canonical Cell Decompositions of the Moduli
            and {T}eichm{\"u}ller Spaces of {R}iemann Surfaces of Genus Two},
  school = {University of Melbourne},
  year   = {2007},
  url    = {https://minerva-access.unimelb.edu.au/items/db3ae682-386e-51d5-87cb-d755f4d0cb96}
}
```

## Licence

The code is released under the MIT licence; see [`LICENSE`](LICENSE).

## Contact

Armando Rodado Amaris — armando@rodadolab.com

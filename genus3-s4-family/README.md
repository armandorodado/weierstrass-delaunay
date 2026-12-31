# Genus three: Lean 4 formalization

Formal proofs for *Weierstrass–Delaunay decompositions in genus three: triangle-group quartics and the S₄ family* (in preparation).

Lean 4 (v4.38.0-rc2) + Mathlib (commit `d945487e727d81451a4d705f63bb24b21da116ac`).
Every theorem below is proved without `sorry`; `#print axioms` reports only the standard axioms
`propext`, `Classical.choice`, `Quot.sound`.

```
lake exe cache get   # download Mathlib binaries
lake build
```

## What is formalized

| Paper | Statement | Lean |
|---|---|---|
| Prop. 4.2(1) | `F_λ` is singular only for `λ ∈ {-2,-1,2}` (over any field, char ≠ 2) | `StageA.singular_param` |
| Prop. 4.2(1) | the three singular members (`(1:1:1)`, `(1:1:0)`, `F₂ = s₂²`) | `singular_neg_one`, `singular_neg_two`, `F_two`, `singular_two` |
| §4 | `Fx` is `∂F/∂x`; Euler identity | `Fx_is_derivative`, `euler`, `Fxx_is_derivative`, `Fxy_is_derivative` |
| Prop. 4.2(3) | Hessian identity `Hess F_λ = 72(λ+2)(3(λ-2)²x²y²z² + λs₂³) − 24λ(λ+6)s₂F_λ` | `hessian_identity` |
| Prop. 4.2(3) | flexes are the points with `u = w(λ) = −λ/(3(λ−2)²)` (`λ ≠ ±2`) | `flex_iff` |
| Prop. 4.2(2) | fixed points of a transposition lie over the roots of `Q` (eq. (cone)); coordinate lines over `u = 0`; `s₂ = 0` points over `u = ∞` | `ucoord_fixed_transposition`, `ucoord_zero_of_z`, `F_on_s2_zero` |
| Remark 4.3 | weight-2 members: `Q(w(λ)) = −4(λ−3)(λ+1)²/(3(λ−2))`, `w(λ) = 0 ⇔ λ = 0` | `Q_at_w`, `flex_hits_c`, `flex_hits_zero` |
| Thm. 5.1(1) | `Q(u) = 27(λ−2)³((u−Re c)² + (Im c)²)`, `disc Q = 16(λ−2)³(λ+1)³`, `c` non-real on `(−1,2)` | `Q_complete_square`, `Q_discriminant`, `Q_no_real_root`, `imC_pos`, `imC_sq` |
| Thm. 5.1(1) | `A(0) = −2 Re c / Im c = v₁(λ) = −(2λ+5)√((2−λ)/(λ+1)³)` | `v1_eq_A0`, `v1_neg` |
| Thm. 5.1(2) | `v₁` strictly increasing on `(−1,2)`; `t ↦ t³−t⁻³` strictly increasing on `(0,∞)`; for `c<0` the unique `s∈(0,1)` with `s − 1/s = c` | `v1_strictMonoOn`, `cubeDiff_strictMonoOn`, `s_of_v1` |
| Thm. 5.1(2) | `t(0) = (√3−1)/√2`, `t(1/2) = (√5−1)/2`, `t(1) = 1/√2` | `v1_zero`, `s_fermat`, `t0_cube`, `v1_half`, `t_half`, `v1_one_eq_t` |
| Cor. 3.4, Rem. 3.5 | `cosh ℓ_p = cos α/(1−cos α)` (law of cosines), `cosh ℓ₈ = 1+√2` | `equilateral_cosh`, `cosh_l8` |
| Thm. 6.2, Cor. 3.3/3.4, the crossing in §6 | Euler characteristic and incidence counts of both cell types, Fermat and Klein | `counts_pos`, `counts_neg`, `counts_fermat`, `counts_klein` |
| Proof of Thm. 6.2 | d₁ stays in a certified band (continuity + IVT) | `band_invariant` |
| Proof of Thm. 6.2 | λ-band from monotonicity of `v₁` | `band_of_strictMonoOn` |
| Proof of Thm. 6.2 | identities between orbit points checked at the box centre hold on the box | `eq_of_separated` |
| Proof of Thm. 6.2 | certificates on adjacent boxes combine | `chain` |

## What is not formalized, and why

* **The interval-arithmetic computations** (Arb ball arithmetic, Taylor models, the Heun transport):
  their outputs enter the Lean lemmas of `CertLogic.lean` only as hypotheses (the certified sign
  conditions). Re-running them inside Lean is not feasible.
* **Hyperbolic geometry** (Lemma 3.1, Theorem 3.2, Lemma 7.2, Leibon's Delaunay criterion, the
  reflection argument for cyclicity): Mathlib has no hyperbolic plane or Delaunay theory yet.
  Only their algebraic content is formalized (`equilateral_cosh`, `cosh_l8`, the counts).
* **Uniformization and orbifold covering theory** (Thm. 5.1: that `A` is an isometry of orbifolds,
  `X_λ = H/K`): not in Mathlib. The algebra behind it (the cone values and `A(0) = v₁`) is formalized.
* **The local analysis at the Fermat point** (Thm. 7.6, Lemmas 7.7–7.8, Cor. 7.9): an
  implicit-function argument on the developing map; not formalized.
* **Standard inputs used as hypotheses**: in `band_invariant`, the continuity of `t ↦ d₁(t)`; in
  `eq_of_separated`, a uniform lower bound `m > 0` on the distance between distinct orbit points
  over the box (the displacement of the generic point `w̃` under the orbifold group varies
  continuously with `t` and is positive, hence bounded below on the compact box).

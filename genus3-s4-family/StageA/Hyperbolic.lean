/-
Stage A, Section 3 and Theorem 6.2: the algebraic and combinatorial parts.
* The edge length of the `{3, p}` tiling: for the equilateral triangle with angles `α = 2π/p`, the
  hyperbolic law of cosines gives `cosh ℓ = (cos α + cos² α)/sin² α = cos α / (1 - cos α)`.
* For `p = 8` (Fermat quartic, and the Bolza point), `cos α = √2/2` and `cosh ℓ₈ = 1 + √2`.
* Euler-characteristic and incidence counts of the two cell types of Theorem 6.2.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace StageA

open Real

/-- Law-of-cosines simplification: `(c + c²)/(1 - c²) = c/(1 - c)` for `c ≠ ±1`
(with `sin² α = 1 - cos² α`). -/
theorem equilateral_cosh (c : ℝ) (h1 : c ≠ 1) (h2 : c ≠ -1) :
    (c + c ^ 2) / (1 - c ^ 2) = c / (1 - c) := by
  have a : 1 - c ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have b : 1 + c ≠ 0 := by intro h; exact h2 (by linarith)
  have : 1 - c ^ 2 = (1 - c) * (1 + c) := by ring
  rw [this, div_eq_div_iff (mul_ne_zero a b) a]; ring

/-- **Fermat / Bolza edge length**: with `cos(2π/8) = √2/2`, `cosh ℓ₈ = 1 + √2`. -/
theorem cosh_l8 : (√2 / 2) / (1 - √2 / 2) = 1 + √2 := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hlt : √2 < 2 := by
    rw [show (2 : ℝ) = √(2 ^ 2) from (sqrt_sq (by norm_num)).symm]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hne : (1 : ℝ) - √2 / 2 ≠ 0 := by linarith
  rw [div_eq_iff hne]; nlinarith [h2]

/-! ### Counts for Theorem 6.2 (genus 3, 24 flexes) -/

/-- Euler characteristic of a closed surface of genus 3. -/
def chi3 : ℤ := 2 - 2 * 3

/-- `λ > 0`: 24 vertices, 60 edges, 8 triangles + 24 quadrilaterals. -/
theorem counts_pos : (24 : ℤ) - 60 + (8 + 24) = chi3 ∧ 5 * 24 = 2 * 60 ∧ 3 * 8 + 4 * 24 = 2 * 60 ∧
    12 + 24 + 24 = 60 := by decide

/-- `λ < 0`: 24 vertices, 60 edges, 24 triangles + 8 hexagons. -/
theorem counts_neg : (24 : ℤ) - 60 + (24 + 8) = chi3 ∧ 5 * 24 = 2 * 60 ∧ 3 * 24 + 6 * 8 = 2 * 60 := by
  decide

/-- Contracting the 12 pairing edges gives the Fermat `{3, 8}` triangulation:
12 vertices of degree 8, 48 edges, 32 triangles. -/
theorem counts_fermat : (12 : ℤ) - 48 + 32 = chi3 ∧ 8 * 12 = 2 * 48 ∧ 3 * 32 = 2 * 48 ∧
    (24 : ℤ) - 12 = 12 ∧ 60 - 12 = 48 := by decide

/-- Klein quartic: 24 points of weight 1, `{3,7}` triangulation with 56 triangles, 84 edges. -/
theorem counts_klein : (24 : ℤ) - 84 + 56 = chi3 ∧ 7 * 24 = 2 * 84 ∧ 3 * 56 = 2 * 84 := by decide

end StageA

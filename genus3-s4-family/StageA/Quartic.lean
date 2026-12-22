/-
Stage A (genus three), Section 4: the S₄-symmetric quartics
  F_λ = x⁴ + y⁴ + z⁴ + λ (x²y² + y²z² + z²x²).
Formalized here: the partial derivatives (as polynomial derivatives), Euler's identity, the singular
parameters λ ∈ {-2, -1, 2}, the Hessian identity, and the flex locus x²y²z² = w(λ) s₂³.
All statements hold over an arbitrary field (characteristic ≠ 2 where stated).
-/
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Derivative

namespace StageA

variable {K : Type*} [Field K]

/-- The quartic `F_λ`. -/
def F (l x y z : K) : K := x ^ 4 + y ^ 4 + z ^ 4 + l * (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2)

/-- `s₂ = x² + y² + z²`. -/
def s2 (x y z : K) : K := x ^ 2 + y ^ 2 + z ^ 2

/-- `∂F/∂x`. -/
def Fx (l x y z : K) : K := 4 * x ^ 3 + 2 * l * x * (y ^ 2 + z ^ 2)
/-- `∂F/∂y`. -/
def Fy (l x y z : K) : K := 4 * y ^ 3 + 2 * l * y * (z ^ 2 + x ^ 2)
/-- `∂F/∂z`. -/
def Fz (l x y z : K) : K := 4 * z ^ 3 + 2 * l * z * (x ^ 2 + y ^ 2)

open Polynomial in
/-- `F_λ` as a polynomial in `x` (with `y, z` fixed). -/
noncomputable def Fpolx (l y z : K) : K[X] :=
  X ^ 4 + C (l * (y ^ 2 + z ^ 2)) * X ^ 2 + C (y ^ 4 + z ^ 4 + l * y ^ 2 * z ^ 2)

open Polynomial in
/-- Derivative of a monic even quartic `X⁴ + a X² + b`. -/
theorem deriv_quartic (a b x : K) : (derivative (X ^ 4 + C a * X ^ 2 + C b)).eval x = 4 * x ^ 3 + 2 * a * x := by
  simp [derivative_X_pow]; ring

open Polynomial in
/-- Derivative of `4 X³ + a X`. -/
theorem deriv_cubic (a x : K) : (derivative (C 4 * X ^ 3 + C a * X)).eval x = 12 * x ^ 2 + a := by
  simp [derivative_X_pow]; ring

open Polynomial in
/-- Derivative of `b + a X²`. -/
theorem deriv_quad (a b y : K) : (derivative (C b + C a * X ^ 2)).eval y = 2 * a * y := by
  simp [derivative_X_pow]; ring

open Polynomial in
theorem Fpolx_eval (l x y z : K) : (Fpolx l y z).eval x = F l x y z := by
  simp [Fpolx, F]; ring

open Polynomial in
/-- `Fx` is the derivative of `F` in `x` (and, by the symmetry of `F`, likewise for `Fy`, `Fz`). -/
theorem Fx_is_derivative (l x y z : K) : (derivative (Fpolx l y z)).eval x = Fx l x y z := by
  rw [Fpolx, deriv_quartic]; unfold Fx; ring

theorem F_symm_xy (l x y z : K) : F l x y z = F l y x z := by unfold F; ring
theorem F_symm_yz (l x y z : K) : F l x y z = F l x z y := by unfold F; ring
theorem Fy_eq (l x y z : K) : Fy l x y z = Fx l y z x := by unfold Fy Fx; ring
theorem Fz_eq (l x y z : K) : Fz l x y z = Fx l z x y := by unfold Fz Fx; ring

/-- Euler's identity: every common zero of the partials lies on the curve. -/
theorem euler (l x y z : K) : x * Fx l x y z + y * Fy l x y z + z * Fz l x y z = 4 * F l x y z := by
  unfold Fx Fy Fz F; ring

/-! ### Singular members of the family -/

/-- The only singular members are `λ = -2, -1, 2`: a nonzero common zero of the three partials forces
`λ ∈ {-2, -1, 2}` (characteristic ≠ 2). -/
theorem singular_param (h2 : (2 : K) ≠ 0) {l x y z : K}
    (hx : Fx l x y z = 0) (hy : Fy l x y z = 0) (hz : Fz l x y z = 0)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) : l = -2 ∨ l = -1 ∨ l = 2 := by
  -- factor the partials: Fx = 2 x (2 x² + λ (y² + z²)), etc.
  have ex : x * (2 * x ^ 2 + l * (y ^ 2 + z ^ 2)) = 0 := by
    have : (2 : K) * (x * (2 * x ^ 2 + l * (y ^ 2 + z ^ 2))) = 0 := by
      rw [← hx]; unfold Fx; ring
    exact (mul_eq_zero.mp this).resolve_left h2
  have ey : y * (2 * y ^ 2 + l * (z ^ 2 + x ^ 2)) = 0 := by
    have : (2 : K) * (y * (2 * y ^ 2 + l * (z ^ 2 + x ^ 2))) = 0 := by
      rw [← hy]; unfold Fy; ring
    exact (mul_eq_zero.mp this).resolve_left h2
  have ez : z * (2 * z ^ 2 + l * (x ^ 2 + y ^ 2)) = 0 := by
    have : (2 : K) * (z * (2 * z ^ 2 + l * (x ^ 2 + y ^ 2))) = 0 := by
      rw [← hz]; unfold Fz; ring
    exact (mul_eq_zero.mp this).resolve_left h2
  -- two auxiliary facts
  have sq_ne {a : K} (ha : a ≠ 0) : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have case2 {c : K} (hc : c ≠ 0) (h : (4 - l ^ 2) * c ^ 2 = 0) : l = -2 ∨ l = -1 ∨ l = 2 := by
    have h4 : (l + 2) * (l - 2) = 0 := by
      have := (mul_eq_zero.mp h).resolve_right (sq_ne hc)
      linear_combination -this
    rcases mul_eq_zero.mp h4 with h | h
    · left; linear_combination h
    · right; right; linear_combination h
  have case3 {c : K} (hc : c ≠ 0) (h : 2 * (l - 2) ^ 2 * (l + 1) * c ^ 2 = 0) :
      l = -2 ∨ l = -1 ∨ l = 2 := by
    have h' : (l - 2) ^ 2 * (l + 1) = 0 := by
      have := (mul_eq_zero.mp h).resolve_right (sq_ne hc)
      have h2' : (2 : K) * ((l - 2) ^ 2 * (l + 1)) = 0 := by linear_combination this
      exact (mul_eq_zero.mp h2').resolve_left h2
    rcases mul_eq_zero.mp h' with h | h
    · right; right; have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h; linear_combination this
    · right; left; linear_combination h
  rcases mul_eq_zero.mp ex with hx0 | e1 <;> rcases mul_eq_zero.mp ey with hy0 | e2 <;>
    rcases mul_eq_zero.mp ez with hz0 | e3
  · -- x = y = z = 0
    rcases hne with h | h | h <;> contradiction
  · -- x = y = 0: 2 z² = 0
    subst hx0 hy0
    have : (2 : K) * z ^ 2 = 0 := by linear_combination e3
    have hz2 := (mul_eq_zero.mp this).resolve_left h2
    have : z = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hz2
    rcases hne with h | h | h <;> contradiction
  · -- x = z = 0
    subst hx0 hz0
    have : (2 : K) * y ^ 2 = 0 := by linear_combination e2
    have hy2 := (mul_eq_zero.mp this).resolve_left h2
    have : y = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hy2
    rcases hne with h | h | h <;> contradiction
  · -- x = 0, y z general: (4 - λ²) y² = 0 = (4 - λ²) z²
    subst hx0
    rcases hne with h | h | h
    · exact absurd rfl h
    · exact case2 h (by linear_combination 2 * e2 - l * e3)
    · exact case2 h (by linear_combination 2 * e3 - l * e2)
  · -- y = z = 0
    subst hy0 hz0
    have : (2 : K) * x ^ 2 = 0 := by linear_combination e1
    have hx2 := (mul_eq_zero.mp this).resolve_left h2
    have : x = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hx2
    rcases hne with h | h | h <;> contradiction
  · -- y = 0
    subst hy0
    rcases hne with h | h | h
    · exact case2 h (by linear_combination 2 * e1 - l * e3)
    · exact absurd rfl h
    · exact case2 h (by linear_combination 2 * e3 - l * e1)
  · -- z = 0
    subst hz0
    rcases hne with h | h | h
    · exact case2 h (by linear_combination 2 * e1 - l * e2)
    · exact case2 h (by linear_combination 2 * e2 - l * e1)
    · exact absurd rfl h
  · -- all three quadratic factors vanish: 2 (λ-2)² (λ+1) x² = 0 etc. (adjugate of [[2,λ,λ],[λ,2,λ],[λ,λ,2]])
    rcases hne with h | h | h
    · exact case3 h (by linear_combination (-(l - 2) * (l + 2)) * e1 + (l * (l - 2)) * e2 + (l * (l - 2)) * e3)
    · exact case3 h (by linear_combination (l * (l - 2)) * e1 + (-(l - 2) * (l + 2)) * e2 + (l * (l - 2)) * e3)
    · exact case3 h (by linear_combination (l * (l - 2)) * e1 + (l * (l - 2)) * e2 + (-(l - 2) * (l + 2)) * e3)

/-- `λ = -1`: the point `(1 : 1 : 1)` is singular. -/
theorem singular_neg_one : Fx (-1 : K) 1 1 1 = 0 ∧ Fy (-1 : K) 1 1 1 = 0 ∧ Fz (-1 : K) 1 1 1 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [Fx, Fy, Fz]

/-- `λ = -2`: the point `(1 : 1 : 0)` is singular. -/
theorem singular_neg_two : Fx (-2 : K) 1 1 0 = 0 ∧ Fy (-2 : K) 1 1 0 = 0 ∧ Fz (-2 : K) 1 1 0 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [Fx, Fy, Fz]

/-- `λ = 2`: `F₂ = s₂²` is a double conic; all its points are singular. -/
theorem F_two (x y z : K) : F 2 x y z = s2 x y z ^ 2 := by unfold F s2; ring

theorem singular_two {x y z : K} (h : s2 x y z = 0) :
    Fx (2 : K) x y z = 0 ∧ Fy (2 : K) x y z = 0 ∧ Fz (2 : K) x y z = 0 := by
  unfold s2 at h
  refine ⟨?_, ?_, ?_⟩
  · unfold Fx; linear_combination (4 * x) * h
  · unfold Fy; linear_combination (4 * y) * h
  · unfold Fz; linear_combination (4 * z) * h

/-! ### The Hessian and the flexes -/

/-- Second partial derivatives (the derivatives of `Fx, Fy, Fz`). -/
def Fxx (l x y z : K) : K := 12 * x ^ 2 + 2 * l * (y ^ 2 + z ^ 2)
def Fyy (l x y z : K) : K := 12 * y ^ 2 + 2 * l * (z ^ 2 + x ^ 2)
def Fzz (l x y z : K) : K := 12 * z ^ 2 + 2 * l * (x ^ 2 + y ^ 2)
def Fxy (l x y : K) : K := 4 * l * x * y

open Polynomial in
/-- `Fxx` is the `x`-derivative of `Fx`. -/
theorem Fxx_is_derivative (l x y z : K) :
    (derivative (C 4 * X ^ 3 + C (2 * l * (y ^ 2 + z ^ 2)) * X)).eval x = Fxx l x y z := by
  rw [deriv_cubic]; unfold Fxx; ring

open Polynomial in
/-- `Fxy` is the `y`-derivative of `Fx`. -/
theorem Fxy_is_derivative (l x y z : K) :
    (derivative (C (4 * x ^ 3 + 2 * l * x * z ^ 2) + C (2 * l * x) * X ^ 2)).eval y = Fxy l x y := by
  rw [deriv_quad]; unfold Fxy; ring

/-- The Hessian determinant `det (∂²F)`. -/
def hess (l x y z : K) : K :=
  Fxx l x y z * (Fyy l x y z * Fzz l x y z - Fxy l y z * Fxy l y z)
  - Fxy l x y * (Fxy l x y * Fzz l x y z - Fxy l y z * Fxy l x z)
  + Fxy l x z * (Fxy l x y * Fxy l y z - Fyy l x y z * Fxy l x z)

/-- **Hessian identity.**  `Hess F_λ = 72 (λ+2) (3 (λ-2)² x²y²z² + λ s₂³) - 24 λ (λ+6) s₂ F_λ`. -/
theorem hessian_identity (l x y z : K) :
    hess l x y z = 72 * (l + 2) * (3 * (l - 2) ^ 2 * (x ^ 2 * y ^ 2 * z ^ 2) + l * s2 x y z ^ 3)
      - 24 * l * (l + 6) * s2 x y z * F l x y z := by
  unfold hess Fxx Fyy Fzz Fxy s2 F; ring

/-- The flex value `w(λ) = -λ / (3 (λ-2)²)`. -/
def w (l : K) : K := -l / (3 * (l - 2) ^ 2)

/-- **Flexes.** For `λ ≠ ±2` (char ≠ 2, 3) a point of `F_λ = 0` is a flex (Hessian zero) iff
`x²y²z² = w(λ) s₂³`. -/
theorem flex_iff (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {l x y z : K} (hl1 : l ≠ 2) (hl2 : l ≠ -2)
    (hF : F l x y z = 0) :
    hess l x y z = 0 ↔ x ^ 2 * y ^ 2 * z ^ 2 = w l * s2 x y z ^ 3 := by
  have hl1' : l - 2 ≠ 0 := sub_ne_zero.mpr hl1
  have hl2' : l + 2 ≠ 0 := by intro h; exact hl2 (by linear_combination h)
  have hden : (3 : K) * (l - 2) ^ 2 ≠ 0 := mul_ne_zero h3 (pow_ne_zero 2 hl1')
  have h72 : (72 : K) ≠ 0 := by
    have : (72 : K) = 2 * 2 * 2 * 3 * 3 := by norm_num
    rw [this]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h2) h3) h3
  rw [hessian_identity, hF, mul_zero, sub_zero, w]
  constructor
  · intro h
    have h' := (mul_eq_zero.mp h).resolve_left (mul_ne_zero h72 hl2')
    field_simp
    linear_combination h'
  · intro h
    have : 3 * (l - 2) ^ 2 * (x ^ 2 * y ^ 2 * z ^ 2) + l * s2 x y z ^ 3 = 0 := by
      rw [h]; field_simp; ring
    rw [this, mul_zero]

end StageA

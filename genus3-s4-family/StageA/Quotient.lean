/-
Stage A, Section 4 (continued): the quotient coordinate `u = x²y²z² / s₂³` of `X_λ / S₄`, its order-2
cone values, and the weight-two flexes.
-/
import StageA.Quartic

namespace StageA

variable {K : Type*} [Field K]

/-- The quadratic whose roots are the cone values `c, c̄` (order 2) of the quotient. -/
def Q (l u : K) : K := 27 * (l - 2) ^ 3 * u ^ 2 + 2 * (l - 2) ^ 2 * (2 * l + 5) * u - (l + 2)

/-- The quotient coordinate. -/
def ucoord (x y z : K) : K := x ^ 2 * y ^ 2 * z ^ 2 / s2 x y z ^ 3

/-- Points of `X_λ` with `x = y` (fixed by the transposition `x ↔ y`, one of the involutions of `S₄`)
map to roots of `Q`.  (By the symmetry of `F` the same holds for the other transpositions.) -/
theorem ucoord_fixed_transposition {l x z : K} (hF : F l x x z = 0) (hs : s2 x x z ≠ 0) :
    Q l (ucoord x x z) = 0 := by
  set s := s2 x x z with hsdef
  set P := x ^ 2 * x ^ 2 * z ^ 2 with hP
  have key : 27 * (l - 2) ^ 3 * P ^ 2 + 2 * (l - 2) ^ 2 * (2 * l + 5) * P * s ^ 3 - (l + 2) * s ^ 6 = 0 := by
    rw [hP, hsdef]; unfold s2; unfold F at hF
    linear_combination (32*l^2*x^6*z^2 + 11*l^2*x^4*z^4 + 2*l^2*x^2*z^6 - 112*l*x^6*z^2 - 32*l*x^4*z^4
      - 8*l*x^2*z^6 - l*z^8 - 64*x^8 - 32*x^6*z^2 - 76*x^4*z^4 - 24*x^2*z^6 - 2*z^8) * hF
  have hs3 : s ^ 3 ≠ 0 := pow_ne_zero 3 hs
  have : Q l (ucoord x x z) =
      (27 * (l - 2) ^ 3 * P ^ 2 + 2 * (l - 2) ^ 2 * (2 * l + 5) * P * s ^ 3 - (l + 2) * s ^ 6) / s ^ 6 := by
    unfold Q ucoord; rw [← hsdef, ← hP]; field_simp
  rw [this, key, zero_div]

/-- Points with a coordinate equal to zero map to `u = 0` (the other order-2 cone value). -/
theorem ucoord_zero_of_z (x y : K) : ucoord x y 0 = 0 := by unfold ucoord; simp

/-- Points with `s₂ = 0` (`u = ∞`, the order-3 cone point): on `F_λ = 0` they satisfy `(λ-2) e₂ = 0`. -/
theorem F_on_s2_zero {l x y z : K} (hs : s2 x y z = 0) :
    F l x y z = (l - 2) * (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) := by
  unfold s2 at hs; unfold F
  linear_combination (x ^ 2 + y ^ 2 + z ^ 2) * hs

/-- **Weight-two flexes.** `Q(w(λ)) = -4 (λ-3)(λ+1)² / (3 (λ-2))`. -/
theorem Q_at_w (h3 : (3 : K) ≠ 0) {l : K} (hl : l ≠ 2) :
    Q l (w l) = -4 * (l - 3) * (l + 1) ^ 2 / (3 * (l - 2)) := by
  have hl' : l - 2 ≠ 0 := sub_ne_zero.mpr hl
  unfold Q w; field_simp; ring

/-- The flex value hits an order-2 cone value `c, c̄` exactly for `λ = 3` (and the singular `λ = -1`). -/
theorem flex_hits_c (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {l : K} (hl : l ≠ 2) :
    Q l (w l) = 0 ↔ l = 3 ∨ l = -1 := by
  have hl' : l - 2 ≠ 0 := sub_ne_zero.mpr hl
  rw [Q_at_w h3 hl, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · have h4 : (4 : K) ≠ 0 := by
        have : (4 : K) = 2 * 2 := by norm_num
        rw [this]; exact mul_ne_zero h2 h2
      rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exfalso; exact h4 (by linear_combination -h)
        · left; linear_combination h
      · right; have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h; linear_combination this
    · exfalso; exact mul_ne_zero h3 hl' h
  · rintro (h | h) <;> left <;> subst h <;> ring

/-- The flex value hits `u = 0` exactly for `λ = 0` (the Fermat quartic). -/
theorem flex_hits_zero (h3 : (3 : K) ≠ 0) {l : K} (hl : l ≠ 2) : w l = 0 ↔ l = 0 := by
  have hl' : l - 2 ≠ 0 := sub_ne_zero.mpr hl
  unfold w; rw [div_eq_zero_iff, neg_eq_zero]
  constructor
  · rintro (h | h)
    · exact h
    · exfalso; exact mul_ne_zero h3 (pow_ne_zero 2 hl') h
  · intro h; left; exact h

end StageA

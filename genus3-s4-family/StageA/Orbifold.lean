/-
Stage A, Section 5: identification of `X_λ / S₄` with the (2,2,2,3) orbifold of [P6] for real
`λ ∈ (-1, 2)`.  The Möbius map `A(u) = 2 (u - Re c) / Im c` sends the cone values `(0, c, c̄, ∞)` to
`(v₁, 2i, -2i, ∞)`; here we verify the real algebra behind it:
* `Q(u) = 27 (λ-2)³ ((u - re)² + im²)` with `im² = 4 (λ+1)³ / (729 (2-λ)³) > 0`, so `c = re + i·im`;
* `v₁ := A(0) = -2 re / im = -(2λ+5) √((2-λ)/(λ+1)³)`;
* `v₁` is strictly increasing on `(-1, 2)` and `t ↦ t³ - t⁻³` is strictly increasing on `(0, ∞)`;
* special values `λ = 0, 1/2, 1`.
-/
import StageA.Quotient
import Mathlib.Analysis.Real.Sqrt

namespace StageA

open Real

/-- `Re c`. -/
noncomputable def reC (l : ℝ) : ℝ := -(2 * l + 5) / (27 * (l - 2))
/-- `(Im c)²`. -/
noncomputable def imC2 (l : ℝ) : ℝ := 4 * (l + 1) ^ 3 / (729 * (2 - l) ^ 3)
/-- `Im c > 0`. -/
noncomputable def imC (l : ℝ) : ℝ := 2 / 27 * √((l + 1) ^ 3 / (2 - l) ^ 3)
/-- The cone point `v₁(λ) = A(0)`. -/
noncomputable def v1 (l : ℝ) : ℝ := -(2 * l + 5) * √((2 - l) / (l + 1) ^ 3)

/-- `Q` in completed-square form. -/
theorem Q_complete_square {l : ℝ} (hl : l ≠ 2) (u : ℝ) :
    Q l u = 27 * (l - 2) ^ 3 * ((u - reC l) ^ 2 + imC2 l) := by
  have h1 : l - 2 ≠ 0 := sub_ne_zero.mpr hl
  have h2 : 2 - l ≠ 0 := by intro h; exact hl (by linarith)
  unfold Q reC imC2; field_simp; ring

/-- The discriminant: `disc Q = 16 (λ-2)³ (λ+1)³`. -/
theorem Q_discriminant (l : ℝ) :
    (2 * (l - 2) ^ 2 * (2 * l + 5)) ^ 2 - 4 * (27 * (l - 2) ^ 3) * (-(l + 2)) = 16 * (l - 2) ^ 3 * (l + 1) ^ 3 := by
  ring

theorem imC_sq {l : ℝ} (h1 : -1 < l) (h2 : l < 2) : imC l ^ 2 = imC2 l := by
  have ha : 0 ≤ (l + 1) ^ 3 / (2 - l) ^ 3 := by
    apply div_nonneg <;> apply pow_nonneg <;> linarith
  unfold imC imC2
  rw [mul_pow, sq_sqrt ha]
  have : (2 - l) ^ 3 ≠ 0 := pow_ne_zero 3 (by linarith)
  field_simp; ring

theorem imC_pos {l : ℝ} (h1 : -1 < l) (h2 : l < 2) : 0 < imC l := by
  unfold imC
  apply mul_pos (by norm_num)
  apply sqrt_pos.mpr
  apply div_pos <;> apply pow_pos <;> linarith

/-- For `λ ∈ (-1,2)` the cone values are non-real: `Q(u) ≠ 0` for every real `u`. -/
theorem Q_no_real_root {l : ℝ} (h1 : -1 < l) (h2 : l < 2) (u : ℝ) : Q l u ≠ 0 := by
  rw [Q_complete_square (by linarith) u]
  have hneg : 27 * (l - 2) ^ 3 < 0 := by
    have : (l - 2) ^ 3 < 0 := Odd.pow_neg (by decide) (by linarith)
    linarith
  have hpos : 0 < (u - reC l) ^ 2 + imC2 l := by
    rw [← imC_sq h1 h2]; have := imC_pos h1 h2; positivity
  exact ne_of_lt (mul_neg_of_neg_of_pos hneg hpos)

/-- **`A(0) = v₁(λ)`.** `v₁ · Im c = -2 Re c`, i.e. `v₁ = -2 Re c / Im c`. -/
theorem v1_eq_A0 {l : ℝ} (h1 : -1 < l) (h2 : l < 2) : v1 l = -2 * reC l / imC l := by
  have ha : 0 < l + 1 := by linarith
  have hb : 0 < 2 - l := by linarith
  have hprod : √((2 - l) / (l + 1) ^ 3) * √((l + 1) ^ 3 / (2 - l) ^ 3) = 1 / (2 - l) := by
    rw [← sqrt_mul (div_nonneg hb.le (pow_nonneg ha.le 3))]
    have : (2 - l) / (l + 1) ^ 3 * ((l + 1) ^ 3 / (2 - l) ^ 3) = (1 / (2 - l)) ^ 2 := by
      field_simp
    rw [this, sqrt_sq (div_nonneg zero_le_one hb.le)]
  have him := imC_pos h1 h2
  rw [eq_div_iff him.ne']
  unfold v1 imC reC
  have hl2 : l - 2 ≠ 0 := by linarith
  calc -(2 * l + 5) * √((2 - l) / (l + 1) ^ 3) * (2 / 27 * √((l + 1) ^ 3 / (2 - l) ^ 3))
      = -(2 * l + 5) * (2 / 27) * (√((2 - l) / (l + 1) ^ 3) * √((l + 1) ^ 3 / (2 - l) ^ 3)) := by ring
    _ = -2 * (-(2 * l + 5) / (27 * (l - 2))) := by
        rw [hprod]; field_simp; ring

/-- `v₁ < 0` on `(-1, 2)`. -/
theorem v1_neg {l : ℝ} (h1 : -1 < l) (h2 : l < 2) : v1 l < 0 := by
  unfold v1
  have : 0 < √((2 - l) / (l + 1) ^ 3) := sqrt_pos.mpr (div_pos (by linarith) (pow_pos (by linarith) 3))
  nlinarith

/-- `v₁² = p(λ)² q(λ)` with `p = (2λ+5)/(λ+1)`, `q = (2-λ)/(λ+1)`. -/
theorem v1_sq {l : ℝ} (h1 : -1 < l) (h2 : l < 2) :
    v1 l ^ 2 = ((2 * l + 5) / (l + 1)) ^ 2 * ((2 - l) / (l + 1)) := by
  unfold v1
  rw [mul_pow, sq_sqrt (div_nonneg (by linarith) (pow_nonneg (by linarith) 3))]
  have : l + 1 ≠ 0 := by linarith
  field_simp

/-- **`v₁` is strictly increasing on `(-1, 2)`.** -/
theorem v1_strictMonoOn : StrictMonoOn v1 (Set.Ioo (-1) 2) := by
  intro a ha b hb hab
  obtain ⟨ha1, ha2⟩ := ha; obtain ⟨hb1, hb2⟩ := hb
  -- p and q are positive and strictly decreasing, so v₁² is strictly decreasing
  have hA : 0 < a + 1 := by linarith
  have hB : 0 < b + 1 := by linarith
  have hinv : 1 / (b + 1) < 1 / (a + 1) := one_div_lt_one_div_of_lt hA (by linarith)
  have pa : (2 * a + 5) / (a + 1) = 2 + 3 * (1 / (a + 1)) := by field_simp; ring
  have pb : (2 * b + 5) / (b + 1) = 2 + 3 * (1 / (b + 1)) := by field_simp; ring
  have qa : (2 - a) / (a + 1) = 3 * (1 / (a + 1)) - 1 := by field_simp; ring
  have qb : (2 - b) / (b + 1) = 3 * (1 / (b + 1)) - 1 := by field_simp; ring
  have hqb : 0 < (2 - b) / (b + 1) := div_pos (by linarith) hB
  have hpb : 0 < (2 * b + 5) / (b + 1) := div_pos (by linarith) hB
  have hp : (2 * b + 5) / (b + 1) < (2 * a + 5) / (a + 1) := by rw [pa, pb]; linarith
  have hq : (2 - b) / (b + 1) < (2 - a) / (a + 1) := by rw [qa, qb]; linarith
  have hsq : v1 b ^ 2 < v1 a ^ 2 := by
    rw [v1_sq ha1 ha2, v1_sq hb1 hb2]
    have h1' : ((2 * b + 5) / (b + 1)) ^ 2 < ((2 * a + 5) / (a + 1)) ^ 2 := by
      exact pow_lt_pow_left₀ hp hpb.le (by norm_num)
    calc ((2 * b + 5) / (b + 1)) ^ 2 * ((2 - b) / (b + 1))
        < ((2 * a + 5) / (a + 1)) ^ 2 * ((2 - b) / (b + 1)) := mul_lt_mul_of_pos_right h1' hqb
      _ < ((2 * a + 5) / (a + 1)) ^ 2 * ((2 - a) / (a + 1)) :=
          mul_lt_mul_of_pos_left hq (pow_pos (lt_trans hpb hp) 2)
  have hva := v1_neg ha1 ha2; have hvb := v1_neg hb1 hb2
  nlinarith

/-- `t ↦ t³ - t⁻³` is strictly increasing on `(0, ∞)`. -/
theorem cubeDiff_strictMonoOn : StrictMonoOn (fun t : ℝ => t ^ 3 - (t ^ 3)⁻¹) (Set.Ioi 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ioi] at ha hb
  have h3 : a ^ 3 < b ^ 3 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have h3' : (b ^ 3)⁻¹ < (a ^ 3)⁻¹ := inv_strictAnti₀ (pow_pos ha 3) h3
  simp only; linarith

/-- For every `c < 0` there is exactly one `s ∈ (0, 1)` with `s - 1/s = c`, namely
`s = (c + √(c² + 4)) / 2`  (so `t = s^{1/3}` is the parameter of [P6]). -/
theorem s_of_v1 {c : ℝ} (hc : c < 0) :
    let s := (c + √(c ^ 2 + 4)) / 2
    0 < s ∧ s < 1 ∧ s - s⁻¹ = c := by
  intro s
  have hq : 0 ≤ c ^ 2 + 4 := by positivity
  have hsq : √(c ^ 2 + 4) ^ 2 = c ^ 2 + 4 := sq_sqrt hq
  have hgt : -c < √(c ^ 2 + 4) := by
    rw [show -c = √((-c) ^ 2) from (sqrt_sq (by linarith)).symm]
    exact sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hlt : √(c ^ 2 + 4) < 2 - c := by
    rw [show 2 - c = √((2 - c) ^ 2) from (sqrt_sq (by linarith)).symm]
    exact sqrt_lt_sqrt hq (by nlinarith)
  have hs0 : 0 < s := by show 0 < (c + √(c ^ 2 + 4)) / 2; linarith
  refine ⟨hs0, by show (c + √(c ^ 2 + 4)) / 2 < 1; linarith, ?_⟩
  have : s * s - 1 = c * s := by
    show (c + √(c ^ 2 + 4)) / 2 * ((c + √(c ^ 2 + 4)) / 2) - 1 = c * ((c + √(c ^ 2 + 4)) / 2)
    nlinarith [hsq]
  field_simp
  linarith

/-! ### Special values -/

/-- `λ = 1/2`: `v₁ = -4`, and `t = (√5 - 1)/2` satisfies `t³ - t⁻³ = -4`. -/
theorem v1_half : v1 (1 / 2) = -4 := by
  unfold v1
  have : (2 - 1 / 2 : ℝ) / (1 / 2 + 1) ^ 3 = (2 / 3) ^ 2 := by norm_num
  rw [this, sqrt_sq (by norm_num)]; norm_num

theorem t_half : let t := (√5 - 1) / 2; t ^ 3 - (t ^ 3)⁻¹ = -4 := by
  intro t
  have h5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  have ht3 : t ^ 3 = √5 - 2 := by
    show ((√5 - 1) / 2) ^ 3 = √5 - 2; linear_combination ((√5 - 3) / 8) * h5
  have hpos : 0 < √5 - 2 := by
    have : (2 : ℝ) < √5 := by
      rw [show (2 : ℝ) = √(2 ^ 2) from (sqrt_sq (by norm_num)).symm]; exact sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  rw [ht3]
  have hinv : (√5 - 2)⁻¹ = √5 + 2 :=
    inv_eq_of_mul_eq_one_right (by linear_combination h5)
  rw [hinv]; ring

/-- `λ = 1`: `v₁ = -7/(2√2)`, and `t = 1/√2` satisfies `t³ - t⁻³ = v₁`. -/
theorem v1_one_eq_t : let t := 1 / √2; t ^ 3 - (t ^ 3)⁻¹ = v1 1 := by
  intro t
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h2pos : 0 < √2 := sqrt_pos.mpr (by norm_num)
  unfold v1
  have : (2 - 1 : ℝ) / (1 + 1) ^ 3 = (1 / (2 * √2)) ^ 2 := by
    rw [div_pow, mul_pow, h2]; norm_num
  rw [this, sqrt_sq (by positivity)]
  show (1 / √2) ^ 3 - ((1 / √2) ^ 3)⁻¹ = -(2 * 1 + 5) * (1 / (2 * √2))
  have h6 : √2 ^ 6 = 8 := by
    calc √2 ^ 6 = (√2 ^ 2) ^ 3 := by ring
      _ = 8 := by rw [h2]; norm_num
  field_simp
  linear_combination (-2) * h6 + 7 * h2

/-- `λ = 0` (Fermat): `v₁ = -5√2`, and `s = t³ = (3√6 - 5√2)/2` satisfies `s - 1/s = -5√2`. -/
theorem v1_zero : v1 0 = -5 * √2 := by
  unfold v1; norm_num

theorem s_fermat : let s := (3 * √6 - 5 * √2) / 2; s - s⁻¹ = -5 * √2 := by
  intro s
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h6 : √6 ^ 2 = 6 := sq_sqrt (by norm_num)
  have hprod : (3 * √6 - 5 * √2) * (3 * √6 + 5 * √2) = 4 := by nlinarith [h2, h6]
  have hne : (3 * √6 - 5 * √2) ≠ 0 := by intro h; rw [h, zero_mul] at hprod; norm_num at hprod
  have hinv : s⁻¹ = (3 * √6 + 5 * √2) / 2 := by
    show ((3 * √6 - 5 * √2) / 2)⁻¹ = (3 * √6 + 5 * √2) / 2
    rw [inv_div]; field_simp; linarith [hprod]
  rw [hinv]; show (3 * √6 - 5 * √2) / 2 - (3 * √6 + 5 * √2) / 2 = -5 * √2; ring

/-- The octahedral point of [P6]: `t₀ = (√3 - 1)/√2` has `t₀³ = (3√6 - 5√2)/2`, so `t(0) = t₀`. -/
theorem t0_cube : ((√3 - 1) / √2) ^ 3 = (3 * √6 - 5 * √2) / 2 := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h6 : √6 = √2 * √3 := by rw [← sqrt_mul (by norm_num)]; norm_num
  have h2pos : 0 < √2 := sqrt_pos.mpr (by norm_num)
  rw [h6, div_pow]
  have h23 : √2 ^ 3 = 2 * √2 := by
    calc √2 ^ 3 = √2 ^ 2 * √2 := by ring
      _ = 2 * √2 := by rw [h2]
  rw [h23, div_eq_div_iff (by positivity) (by norm_num)]
  linear_combination (2 * √3 - 6) * h3 + (10 - 6 * √3) * h2

end StageA

/-
The logical skeleton of the computer-assisted proof of Theorem 6.2 (interval version).
The interval-arithmetic computations themselves are not formalized; these lemmas show that the
certified inequalities imply the claims used in the proof.
* `band_invariant`: the accessory parameter `d₁(t)` stays in a certified band `(lo t, hi t)` on a box
  if `G(t, lo t) ≠ 0`, `G(t, hi t) ≠ 0` there and `d₁` starts in the band (continuity + IVT).
* `band_of_strictMonoOn`: the band for `λ(t)` from monotonicity of `v₁`.
* `eq_of_separated`: an identity between two continuously moving orbit points, checked at one parameter,
  holds on the whole box when distinct orbit points stay `m`-separated.
* `chain`: certificates on consecutive boxes combine.
-/
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Real.Sqrt

namespace StageA

open Set

/-- **Band lemma.**  Let `d, lo, hi` be continuous on `[a, b]`, `G(t, d t) = 0`, and `G(t, lo t) ≠ 0`,
`G(t, hi t) ≠ 0` for all `t ∈ [a, b]`.  If `lo t₀ ≤ d t₀ ≤ hi t₀` at one `t₀ ∈ [a, b]`, then
`lo t < d t < hi t` on all of `[a, b]`. -/
theorem band_invariant {a b t₀ : ℝ} {lo hi d : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    (hlo : ContinuousOn lo (Icc a b)) (hhi : ContinuousOn hi (Icc a b)) (hd : ContinuousOn d (Icc a b))
    (hG : ∀ t ∈ Icc a b, G t (d t) = 0)
    (hGlo : ∀ t ∈ Icc a b, G t (lo t) ≠ 0) (hGhi : ∀ t ∈ Icc a b, G t (hi t) ≠ 0)
    (ht₀ : t₀ ∈ Icc a b) (hstart : lo t₀ ≤ d t₀ ∧ d t₀ ≤ hi t₀) :
    ∀ t ∈ Icc a b, lo t < d t ∧ d t < hi t := by
  -- d never meets lo or hi
  have nlo : ∀ t ∈ Icc a b, d t ≠ lo t := fun t ht h => hGlo t ht (h ▸ hG t ht)
  have nhi : ∀ t ∈ Icc a b, d t ≠ hi t := fun t ht h => hGhi t ht (h ▸ hG t ht)
  intro t ht
  have hsub : uIcc t₀ t ⊆ Icc a b := uIcc_subset_Icc ht₀ ht
  constructor
  · by_contra hcon
    push Not at hcon
    -- f = d - lo goes from ≥ 0 to ≤ 0
    have hf : ContinuousOn (fun s => d s - lo s) (uIcc t₀ t) := (hd.sub hlo).mono hsub
    have h0 : (0 : ℝ) ∈ uIcc (d t₀ - lo t₀) (d t - lo t) := by
      rw [mem_uIcc]; right; constructor <;> linarith [hstart.1]
    obtain ⟨s, hs, hs0⟩ := intermediate_value_uIcc hf h0
    exact nlo s (hsub hs) (by simp only at hs0; linarith)
  · by_contra hcon
    push Not at hcon
    have hf : ContinuousOn (fun s => hi s - d s) (uIcc t₀ t) := (hhi.sub hd).mono hsub
    have h0 : (0 : ℝ) ∈ uIcc (hi t₀ - d t₀) (hi t - d t) := by
      rw [mem_uIcc]; right; constructor <;> linarith [hstart.2]
    obtain ⟨s, hs, hs0⟩ := intermediate_value_uIcc hf h0
    exact nhi s (hsub hs) (by simp only at hs0; linarith)

/-- **λ-band.**  If `v` is strictly increasing on `S`, `v λ = c` and `v (λp - ε) < c < v (λp + ε)`
(all points in `S`), then `λp - ε < λ < λp + ε`. -/
theorem band_of_strictMonoOn {S : Set ℝ} {v : ℝ → ℝ} (hv : StrictMonoOn v S) {lam lp ε c : ℝ}
    (hl : lam ∈ S) (h1 : lp - ε ∈ S) (h2 : lp + ε ∈ S) (hc : v lam = c)
    (hlo : v (lp - ε) < c) (hhi : c < v (lp + ε)) : lp - ε < lam ∧ lam < lp + ε := by
  rw [← hc] at hlo hhi
  exact ⟨(hv.lt_iff_lt h1 hl).mp hlo, (hv.lt_iff_lt hl h2).mp hhi⟩

/-- **Identities between orbit points propagate.**  Let `f, g : ℝ → E` be continuous on `[a, b]` with
values that are either equal or at least `m > 0` apart at every parameter (both are points of an orbit
whose distinct points are `m`-separated on the box).  If `f t₀ = g t₀` at one `t₀ ∈ [a, b]`, then
`f = g` on `[a, b]`. -/
theorem eq_of_separated {E : Type*} [MetricSpace E] {a b t₀ m : ℝ} {f g : ℝ → E}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) (hm : 0 < m)
    (hsep : ∀ t ∈ Icc a b, f t = g t ∨ m ≤ dist (f t) (g t))
    (ht₀ : t₀ ∈ Icc a b) (h0 : f t₀ = g t₀) : ∀ t ∈ Icc a b, f t = g t := by
  intro t ht
  rcases hsep t ht with h | h
  · exact h
  · exfalso
    have hsub : uIcc t₀ t ⊆ Icc a b := uIcc_subset_Icc ht₀ ht
    have hc : ContinuousOn (fun s => dist (f s) (g s)) (uIcc t₀ t) := (continuous_dist.comp_continuousOn (hf.prodMk hg)).mono hsub
    have hmid : m / 2 ∈ uIcc (dist (f t₀) (g t₀)) (dist (f t) (g t)) := by
      rw [h0, dist_self, mem_uIcc]; left; constructor <;> linarith
    obtain ⟨s, hs, hs2⟩ := intermediate_value_uIcc hc hmid
    simp only at hs2
    rcases hsep s (hsub hs) with h' | h'
    · rw [h', dist_self] at hs2; linarith
    · linarith

/-- **Chaining.**  A property certified on `[a, b]` and on `[b, c]` holds on `[a, c]`. -/
theorem chain {P : ℝ → Prop} {a b c : ℝ} (h1 : ∀ t ∈ Icc a b, P t) (h2 : ∀ t ∈ Icc b c, P t) :
    ∀ t ∈ Icc a c, P t := by
  intro t ht
  by_cases htb : t ≤ b
  · exact h1 t ⟨ht.1, htb⟩
  · exact h2 t ⟨(not_le.mp htb).le, ht.2⟩

end StageA

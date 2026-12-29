import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The angular interval and the pairing bound

The geometric decomposition produces three masses and chord lengths.
The last two lemmas bound the resulting sum and show that a nonzero
variance of the weights forces strict loss.
-/

namespace PerimeterDiagram

theorem gap_margin {p l : ℝ} (hp : 1/4 ≤ p) (hu : p ≤ 1)
    (hl : 0 < l) (h : 616/1000*p < l^2) :
    312/1000*(1+p) < l := by
  have q : (312/1000*(1+p))^2 < l^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hu)]
  by_contra! H
  nlinarith [mul_nonneg (sub_nonneg.mpr H) hl.le]

theorem weight_margin {x w : ℝ} (ht : x ≤ 1 / 25)
    (h : w*(1 - 1052/1000*x) ≤ 42265/100000 - 3735/10000*x) :
    w < 426/1000 := by
  by_contra! H
  have hd : 0 < 1 - 1052/1000*x := by linarith
  linarith [mul_le_mul_of_nonneg_right H hd.le]

theorem chord_sum {a b c x y z W : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hs : a + b + c = 1)
    (hw : W = (a - 1/3)^2 + (b - 1/3)^2 + (c - 1/3)^2)
    (hv : a*b*x^2 + a*c*y^2 + b*c*z^2 = 1) :
    (a*b*x + a*c*y + b*c*z)^2 ≤ 1/3 - W/2 := by
  have h1 : a*b+a*c+b*c = 1/3-W/2 := by
    rw [hw]
    linarith only [hs, congrArg (fun t : ℝ => t^2) hs]
  rw [← h1]
  have h2 := mul_nonneg (mul_nonneg (mul_nonneg ha hb) (mul_nonneg ha hc)) (sq_nonneg (x-y))
  have h3 := mul_nonneg (mul_nonneg (mul_nonneg ha hb) (mul_nonneg hb hc)) (sq_nonneg (x-z))
  have h4 := mul_nonneg (mul_nonneg (mul_nonneg ha hc) (mul_nonneg hb hc)) (sq_nonneg (y-z))
  linarith only [h2,h3,h4,congrArg (fun t => (a*b+a*c+b*c)*t) hv]

theorem strict_loss {A s W F D : ℝ} (ha : 0 < A) (ht : A ≤ 20/99)
    (hs : 0 < s) (he : s^2 = 3) (hw : 0 ≤ W)
    (h : F ≤ D + 2*(3*A^2*W - 3*A*s*W/4)) :
    F ≤ D ∧ (F = D → W = 0) := by
  have hm : 4*A < s := by
    by_contra! h0
    nlinarith [mul_nonneg (sub_nonneg.mpr h0) hs.le]
  rcases hw.eq_or_lt with h₀ | h₁
  · rw [← h₀] at h
    constructor
    · linarith only [h]
    · exact fun _ => h₀.symm
  · have hg := mul_lt_mul_of_pos_right hm (mul_pos ha h₁)
    constructor
    · linarith only [h,hg]
    · intro hf
      exfalso
      linarith only [h,hg,hf]

end PerimeterDiagram

#print axioms PerimeterDiagram.gap_margin
#print axioms PerimeterDiagram.weight_margin
#print axioms PerimeterDiagram.chord_sum
#print axioms PerimeterDiagram.strict_loss

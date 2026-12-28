import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace DeepScale

/-- The numerical square completion in Lemma 23.1 for a = √3. -/
theorem projection (a v : ℝ) (ha : 0 < a) (hs : a^2 = 3) :
    v + (1-v^2)*a/2 ≤ 2/a := by
  apply (le_div_iff₀ ha).2
  nlinarith only [sq_nonneg (a*v-1), hs]

/-- The derivative numerator remains positive up to 4q/3. -/
theorem order (q s L : ℝ) (qpos : 0 < q) (small : q ≤ 1/6)
    (hs : 1/2 ≤ s) (hl : L ≤ 4*q/3) :
    0 < s^2*(4*q-3*L) + 2*L*(L-q) := by
  rcases le_or_gt L q with h|h
  · have hh : 0 < s^2 - q/2 := by nlinarith
    nlinarith only [mul_pos qpos hh, sq_nonneg (L-q/2),
      mul_nonneg (sq_nonneg s) (sub_nonneg.mpr h)]
  · have bound : 0 ≤ 4*q-3*L := by linarith
    have pos : 0 < L*(L-q) := mul_pos (lt_trans qpos h) (sub_pos.mpr h)
    nlinarith only [pos, mul_nonneg (sq_nonneg s) bound]

/-- Sign of the elementary antiderivative used in Lemma 23.4. -/
theorem primitive (r : ℝ) (pos : 0 < r) (bound : r ≤ 1/2) :
    194/10*r^4/4 - 73/10*r^3/3 < 0 := by
  have factor : 0 < 73/30 - 194/40*r := by linarith
  nlinarith only [mul_pos (pow_pos pos 3) factor]

/-- The only positive interior crossing of the linear terms in Section 24. -/
theorem split (l w : ℝ) (pos : 0 < l)
    (shape : w^2 = 1-(1-l)^2) (tie : 2*l = w) : l = 2/5 := by
  have h : l*(5*l-2) = 0 := by rw [← tie] at shape; nlinarith
  have k := (mul_eq_zero.mp h).resolve_left pos.ne'
  linarith

#print axioms projection
#print axioms order
#print axioms primitive
#print axioms split
end DeepScale

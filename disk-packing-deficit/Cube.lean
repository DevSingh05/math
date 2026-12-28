import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- The third-moment estimate for the random cut.
   u is the reciprocal of (c times the square root of the count).
   The geometric weight bounds and near-optimality are hypotheses. -/
open Finset
namespace DiskCut

lemma pointwise (x w u : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hw : 0 < w) (hw' : w ≤ 1) (hu : 0 < u) :
    x ^ 3 ≤ 2 * u * x ^ 2 + 4 * (x ^ 2 / w - 2 * u * x + u ^ 2 * w) := by
  have hid : x ^ 2 / w - 2 * u * x + u ^ 2 * w = (x - u * w)^2 / w := by
    field_simp
    ring
  rw [hid]
  have hg : (x - u * w)^2 ≤ (x - u * w)^2 / w := by
    rw [le_div_iff₀ hw]
    exact mul_le_of_le_one_right (sq_nonneg _) hw'
  by_cases h : x ≤ 2 * u * w
  · have h1 := mul_le_mul_of_nonneg_right
      (h.trans (mul_le_of_le_one_right (by positivity) hw')) (sq_nonneg x)
    nlinarith [sq_nonneg (x - u*w)]
  · have h2 : x ≤ 2*(x-u*w) := by linarith
    have h3 := mul_self_le_mul_self hx h2
    nlinarith [mul_le_mul_of_nonneg_right hx' (sq_nonneg x),
      show 0 ≤ u * x^2 by positivity]

theorem cube_bound {n : ℕ} (r q : Fin n → ℝ) (u B : ℝ) (hu : 0 < u)
    (hr : ∀ i, 0 ≤ r i) (hr' : ∀ i, r i ≤ 1)
    (hq : ∀ i, 0 < q i) (hq' : ∀ i, q i ≤ 1)
    (area : ∑ i, r i ^ 2 ≤ 1)
    (cost : ∑ i, r i ^ 2 / q i ≤ 1)
    (weights : u^2 * ∑ i, q i ≤ 1)
    (near : 1 - B * u ≤ u * ∑ i, r i) :
    ∑ i, r i ^ 3 ≤ (2 + 8 * B) * u := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    pointwise (r i) (q i) u (hr i) (hr' i) (hq i) (hq' i) hu)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  linarith [mul_le_mul_of_nonneg_left area hu.le]

#print axioms cube_bound
end DiskCut

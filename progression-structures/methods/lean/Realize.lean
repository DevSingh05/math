import Mathlib.Tactic

namespace Realize
open Finset

/-- Counting the live constraints in the floating-variable argument.
    Each active quota uses at least two live entries and each large set
    uses more than four times the degree. -/
theorem slack (n q s t : ℕ) (hn : 0 < n) (ht : 0 < t)
    (hq : 2*q ≤ n) (hs : (4*t+1)*s ≤ t*n) : q+s < n := by
  have le : 4*s ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ ht
    nlinarith
  omega

/-- The high-pass correction remains inside the interval of admissible
probabilities on every site. -/
theorem valid {δ h z e : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1/4)
    (hh : |h| ≤ δ) (hz : |z| ≤ 1+δ) (he : |e| ≤ δ) :
    0 ≤ (1+h+(1-4*δ)*z)/2+e ∧ (1+h+(1-4*δ)*z)/2+e ≤ 1 := by
  rw [abs_le] at hh hz he
  constructor <;> nlinarith

/-- Uniform error and per-site coupling can be charged on different
events. These are inputs to the estimate, not independence assumptions. -/
theorem couple {δ h z e u : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1/4)
    (hu : |u| = 1) (hh : |h| ≤ δ) (hz : |u-z| ≤ δ) (he : |e| ≤ δ) :
    (1-u*(h+(1-4*δ)*z+2*e))/2 ≤ 4*δ := by
  rw [abs_le] at hh hz he
  rcases eq_or_eq_neg_of_abs_eq (hu.trans (by simp : (1:ℝ) = |(1:ℝ)|)) with h | h <;>
    rw [h,abs_one] at hz ⊢ <;> nlinarith

theorem telescope (e : ℕ → ℝ) (n : ℕ) (D : ℝ) (he : ∀ j, |e j| ≤ D) :
    |∑ j ∈ range n, 2*(e (j+1)-e j)| ≤ 4*D := by
  rw [← mul_sum, sum_range_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [abs_sub (e n) (e 0), he n, he 0]

#print axioms slack
#print axioms valid
#print axioms couple
#print axioms telescope
end Realize

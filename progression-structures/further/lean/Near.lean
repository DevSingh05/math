import Mathlib.Tactic

namespace Near
open Finset

/-- The width-doubling identity, before division by the window size. -/
theorem double (a : ℤ → ℝ) (t d : ℤ) (w : ℕ) :
    (∑ i ∈ range (2*w), a (t - i*d)) =
      (∑ i ∈ range w, a (t - i*d)) +
      (∑ i ∈ range w, a (t - w*d - i*d)) := by
  rw [two_mul, sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  push_cast
  congr 1
  ring

/-- The same error at the two ends of a displaced block. -/
theorem displacement (g φ : ℝ → ℝ)
    (lip : ∀ u v, |φ u - φ v| ≤ |u-v|) (t s k : ℝ) :
    |φ (g (t+s+k) - g (t+s)) - φ (g (t+k) - g t)| ≤
    |g (t+k+s) - g (t+k)| + |g (t+s) - g t| := by
  apply (lip _ _).trans
  rw [show t+s+k=t+k+s by ring]
  rw [show g (t+k+s) - g (t+s) - (g (t+k) - g t) =
    (g (t+k+s) - g (t+k)) - (g (t+s) - g t) by ring]
  exact abs_sub _ _

/-- Off-diagonal divisor sum, given the count of multiples of each divisor. -/
theorem divisors (M : ℕ) (D : Finset ℕ) :
    ∑ d ∈ D, d * (M / d) ≤ M * D.card := by
  calc
    _ ≤ ∑ _d ∈ D, M := sum_le_sum (fun d hd => Nat.mul_div_le M d)
    _ = M * D.card := by simp [mul_comm]

theorem balance {B M L X : ℝ} (hb : 0 < B) (hm : 0 < M) (hl : 0 < L) (hx : 0 < X)
    (eq : L^3 = X*M*B) :
    Real.sqrt (B*M) / L = Real.sqrt (L/X) := by
  have h : B*M/L^2 = L/X := by
    field_simp
    nlinarith
  rw [← h, Real.sqrt_div (by positivity), Real.sqrt_sq hl.le]

#print axioms double
#print axioms displacement
#print axioms divisors
#print axioms balance
end Near

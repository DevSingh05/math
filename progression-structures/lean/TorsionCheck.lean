import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace TorsionCheck

/-- The sample polynomial at -1 lies above the binary indicator
of the odd-length labels. If that indicator is killed, then the
alternating coefficient after division by two is still in the integer image. -/
theorem divide_two (x y z c : ℤ) (hx : x = 2*y+z) (hz : z = 0)
    (he : x = 2*c) : y = c := by omega

/-- Signed prefix matrix in the example. Its image contains no nonzero
multiple of the primitive count-kernel vector. -/
theorem signed_image (a b c k : ℤ)
    (h₁ : 3*a-3*b+2*c = k)
    (h₂ : 3*a-3*b = -k)
    (h₃ : 2*a-2*b+4*c = 0) : k = 0 := by
  linarith

theorem length_gap (a b : ℤ) : (6*a+2*b)-(4*a+4*b) = 2*(a-b) := by ring

/-- If the common divisor gains a factor four per level and
the length difference only doubles, the initial difference must vanish.
Here x is the absolute difference of lengths. -/
theorem obstruction (x : ℕ → ℕ)
    (step : ∀ n, x (n+1) = 2*x n)
    (div : ∀ n, 4^n ∣ x n) : x 0 = 0 := by
  have rep (n : ℕ) : x n = 2^n * x 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [step, ih, pow_succ]; ring
  have h := div (x 0)
  rw [rep (x 0), show (4:ℕ) = 2*2 by decide, mul_pow] at h
  obtain ⟨k,hk⟩ := h
  rw [mul_assoc] at hk
  have eq := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) hk
  by_contra! hne
  have low := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (show 2^(x 0) ∣ x 0 from ⟨k,eq⟩)
  exact Nat.not_le_of_gt (Nat.lt_two_pow_self) low

#print axioms divide_two
#print axioms signed_image
#print axioms length_gap
#print axioms obstruction
end TorsionCheck

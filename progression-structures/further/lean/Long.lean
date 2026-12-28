import Mathlib.Tactic
namespace LinearOffsets

/-- The fifth-power balance when summation by parts is local
to each group of lengths. -/
theorem long_balance {m x s e a : ℝ} (hm : 0 < m) (hx : 0 < x)
    (hs : 0 < s) (he : 0 < e) (h : m*a = x*s*e^5) :
    Real.sqrt (m/(x*e^2)) * Real.sqrt (a/(s*e)) = e := by
  rw [← Real.sqrt_mul (by positivity : 0 ≤ m/(x*e^2)), div_mul_div_comm, h]
  rw [show x*s*e^5/(x*e^2*(s*e)) = e^2 by field_simp, Real.sqrt_sq he.le]

#print axioms long_balance
end LinearOffsets

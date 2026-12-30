import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Numerical inequalities for primitive character comparisons.
The representation theory and arithmetic transfer are outside this file. -/

namespace PrimitiveTrace

/-- The atom bound on a coset, given the complementary second-moment estimate. -/
theorem half_support {a w : ℝ} (ha : 0 ≤ a) (hw : 1 ≤ w)
    (h : a^2*w ≤ (1-a)*(1-a*w)) : a ≤ 1/2 := by
  nlinarith only [h, mul_nonneg ha (sub_nonneg.mpr hw)]

/-- At scalar ratio order at least three there is a gap above the infimum. -/
theorem scalar_gap {q s d D : ℝ} (hq : 3 ≤ q) (hd : 0 ≤ d)
    (hs : 2*d ≤ s) (hb : (1-1/q)*s ≤ D) : 4*d/3 ≤ D := by
  have hq' : 0 < q := by linarith
  have h : 2/3 ≤ 1-1/q := by
    have h' : 1/q ≤ (1:ℝ)/3 := (div_le_div_of_nonneg_left zero_le_one (by norm_num) hq)
    linarith
  linarith only [mul_le_mul h hs (by linarith : 0 ≤ 2*d) (by linarith : 0 ≤ 1-1/q), hb]

/-- Transfer of the multiplicity-space bound across one prime divisor. -/
theorem divisor_gap {D da dn : ℝ} (h : dn ≤ 2*da/3) (hD : da ≤ D) :
    3*dn/2 ≤ D := by linarith

/-- Estimate for the exceptional proportion of the two-dimensional special linear group. -/
theorem exceptional {p : ℝ} (hp : 23 < p) :
    (1:ℝ)/3 < 1/2-p/(p^2-1) := by
  have he : 0 < p^2-1 := by nlinarith
  have h : p/(p^2-1) < (1:ℝ)/6 := by
    apply (div_lt_iff₀ he).mpr
    nlinarith
  linarith

end PrimitiveTrace
#print axioms PrimitiveTrace.half_support
#print axioms PrimitiveTrace.scalar_gap
#print axioms PrimitiveTrace.divisor_gap
#print axioms PrimitiveTrace.exceptional

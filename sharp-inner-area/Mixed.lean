import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Algebraic stability estimate for a mixed-area comparison.
   A is the reference area, T the comparison area, J the test area.
   V denotes the mixed area, G a difference of integrals, and B the
   nonnegative weighted deviation of the three contact weights.
   All geometric and integral estimates are inputs. -/
namespace Erosion

theorem mixed_deficit (A T J V q G H Q B e : ℝ)
    (ha : 0 < A) (ht : 0 < T) (hb : 0 ≤ B)
    (he : 0 ≤ e) (he' : e ≤ 21/100) (hq : 2*q^2 ≤ A)
    (ratio : 7*T ≤ 10*A)
    (area : T = A - q * G + (H-Q)/2)
    (mix : T * J ≤ V^2) (hv : 0 ≤ V) (upper : V ≤ A - q*G/2)
    (hgain : (339/100)*B ≤ H) (hcost : Q ≤ 12*e*B)
    (hg : G^2 ≤ 768 * e^4 * B) :
    B/6 ≤ A - J := by
  have e2 : e^2 ≤ (21/100:ℝ)^2 := by
    nlinarith [mul_self_le_mul_self he he']
  have e4 : e^4 ≤ (1/500:ℝ) := by
    nlinarith [mul_self_le_mul_self (sq_nonneg e) e2]
  have loss : G^2 ≤ (768/500)*B := by
    linarith [mul_le_mul_of_nonneg_right e4 hb]
  have term : q^2 * G^2 ≤ (384/500) * (A*B) := by
    linarith [mul_le_mul_of_nonneg_right hq (sq_nonneg G),
      mul_le_mul_of_nonneg_left loss ha.le]
  have net : (87/100)*B ≤ H-Q := by
    linarith [mul_le_mul_of_nonneg_right he' hb]
  have det : (24/100)*(A*B) ≤ T*A - V^2 := by
    have hs := mul_self_le_mul_self hv upper
    rw [area]
    nlinarith only [hs, term, mul_le_mul_of_nonneg_left net ha.le, mul_nonneg ha.le hb]
  apply le_of_mul_le_mul_left _ ht
  linarith [mul_le_mul_of_nonneg_right ratio hb, mul_nonneg ha.le hb]

#print axioms mixed_deficit
end Erosion

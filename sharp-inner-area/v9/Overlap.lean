import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Edition two. A is the model area, T the corrected trial area,
   J the tested area, V the mixed area, d the corrected integral
   difference, and S the odd gain less the even and overlap costs.
   B = q² x² U and C = m² e² U. The support and scalar estimates
   in the manuscript are hypotheses here. -/
namespace Erosion

theorem repaired_deficit (A T J V q d S B C : ℝ)
    (ha : 0 < A) (ht : 0 < T) (hb : 0 ≤ B)
    (trial : T ≤ 8/5*A) (sine : C ≤ 11/10*B)
    (area : A - q*d + S/2 ≤ T)
    (mixed : T*J ≤ V^2) (hv : 0 ≤ V) (upper : V ≤ A-q*d/2)
    (margin : 3/5*B*A+q^2*d^2/2 ≤ S*A) :
    C/6 ≤ A-J := by
  have det : 3/10*B*A ≤ T*(A-J) := by
    have h := mul_self_le_mul_self hv upper
    nlinarith only [mul_le_mul_of_nonneg_right area ha.le, margin, mixed, h]
  apply le_of_mul_le_mul_left _ ht
  nlinarith only [det, mul_le_mul_of_nonneg_left sine ht.le,
    mul_le_mul_of_nonneg_left trial hb, mul_nonneg ha.le hb]

/-- The excess in the contact area follows from the disk and
    width comparison after multiplication by the model area. -/
theorem margin_from_budget (A q d S B W : ℝ)
    (ha : 0 < A) (hw : 0 ≤ W)
    (ar : 246/100*q^2 ≤ A) (cost : d^2 ≤ 4*W)
    (net : 3/5*B + 2/(246/100)*W ≤ S) :
    3/5*B*A+q^2*d^2/2 ≤ S*A := by
  nlinarith only [mul_le_mul_of_nonneg_right ar hw,
    mul_le_mul_of_nonneg_right cost (sq_nonneg q),
    mul_le_mul_of_nonneg_right net ha.le]

#print axioms repaired_deficit
#print axioms margin_from_budget
end Erosion

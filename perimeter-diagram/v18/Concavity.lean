import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Quadratic forms in the comparison of two tilt parameters. -/

namespace PerimeterDiagram

theorem tiltForm {x y a b c : ℝ}
    (ha : a ≤ -(14/100)) (hb : -(3/100) ≤ b) (hb' : b ≤ 3/100)
    (hc : c ≤ -(16/100)) :
    a*x^2 + 2*b*x*y + c*y^2 ≤ -(11/100)*x^2 - (13/100)*y^2 := by
  have h : 2*b*x*y ≤ (3/100)*(x^2+y^2) := by
    linarith only [
      mul_nonneg (sub_nonneg.mpr hb') (sq_nonneg (x+y)),
      mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg (x-y))]
  linarith only [h, mul_le_mul_of_nonneg_right ha (sq_nonneg x),
    mul_le_mul_of_nonneg_right hc (sq_nonneg y)]

theorem tiltElimination {a b c d L : ℝ}
    (hd : a*d+b = 0) (hL : a*L = a*c-b^2) :
    a*(c+2*b*d+a*d^2) = a*L := by
  linarith only [hL, congrArg (fun t : ℝ => t^2) hd]

theorem activeConstraint {B v w g : ℝ}
    (hB : 0 < B) (hv : v < 0)
    (hw : w = B * v * g) (hs : w ≤ 0) : 0 ≤ g := by
  by_contra! hn
  have hp := mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hB hv) hn
  linarith only [hw, hs, hp]

end PerimeterDiagram

#print axioms PerimeterDiagram.tiltForm
#print axioms PerimeterDiagram.tiltElimination
#print axioms PerimeterDiagram.activeConstraint

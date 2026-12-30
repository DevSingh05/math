import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Algebra in the uniform excess comparison. The geometric and derivative
hypotheses are proved separately. -/

namespace PerimeterDiagram

theorem firstStrip {d c D W : ℝ}
    (hd : 0 < d) (h : d ≤ 6/1000) (hc : 0 < c) (hD : 0 < D)
    (hw : (c + 3/10)*d - 50*d^2 < W) :
    c*d*(D-d) < D*W := by
  have hw' : c*d < W := by
    linarith only [hw, mul_nonneg hd.le (sub_nonneg.mpr h)]
  linarith only [mul_lt_mul_of_pos_left hw' hD,
    mul_nonneg hc.le (sq_nonneg d)]

theorem continuedStrip {D s b c E F : ℝ}
    (hs : 0 < s)
    (h : c*b*(D-b) < D*F)
    (hconc : s*(s*(D*F) + (b-s)*b*D*c) ≤ b^2*(D*E)) :
    c*s*(D-s) < D*E := by
  apply lt_of_mul_lt_mul_left _ (sq_nonneg b)
  linarith only [hconc, mul_lt_mul_of_pos_left h (pow_pos hs 2)]

theorem composedCubic {a b c u v w h i j : ℝ}
    (h1 : h = a*u) (h2 : i = a*v+b*u^2)
    (h3 : j = a*w+2*b*u*v+c*u^3) :
    j*u^2 - h*w*u - 2*(i*u-h*v)*v = c*u^5 := by
  rw [h1,h2,h3]
  ring

end PerimeterDiagram

#print axioms PerimeterDiagram.firstStrip
#print axioms PerimeterDiagram.continuedStrip
#print axioms PerimeterDiagram.composedCubic

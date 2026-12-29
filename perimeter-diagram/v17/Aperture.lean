import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Algebraic implications used in the sweep, variable transfer and smaller tilts. -/

namespace PerimeterDiagram

theorem transferSign {r h D E Q : ℝ} (hr : 0 ≤ r) (hrh : r ≤ h)
    (hd : D + h * max (E + h * max Q 0) 0 < 0) :
    D + r*E + r^2*Q < 0 := by
  have hq : r*Q ≤ h * max Q 0 :=
    le_trans (mul_le_mul_of_nonneg_left (le_max_left Q 0) hr)
      (mul_le_mul_of_nonneg_right hrh (le_max_right _ _))
  have hu : E+r*Q ≤ max (E + h * max Q 0) 0 :=
    le_trans (add_le_add_right hq E) (le_max_left _ _)
  have hm : r*(E+r*Q) ≤ h * max (E + h * max Q 0) 0 :=
    le_trans (mul_le_mul_of_nonneg_left hu hr)
      (mul_le_mul_of_nonneg_right hrh (le_max_right _ _))
  linarith only [hm,hd]

theorem sweepMargin {Z h I M A B : ℝ}
    (hz : 0 < Z) (hm : M*Z ≤ h) (hi : 0 < I)
    (ha : A < B + I*M) : A*Z < B*Z + I*h := by
  linarith only [mul_lt_mul_of_pos_right ha hz, mul_le_mul_of_nonneg_left hm hi.le]

theorem relayCost {s T G : ℝ} (h : G ≤ T-s/2) :
    2*(s^3/6)+2*G*(s^2/2) ≤ s^2*(T-s/6) := by
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg s)]

theorem relayGap {P W M d : ℝ}
    (h : P < 97/100*W+3/100*M) (hg : M+d^2/8 < W) :
    3/800*d^2 < W-P := by
  linarith only [h,hg]

end PerimeterDiagram

#print axioms PerimeterDiagram.transferSign
#print axioms PerimeterDiagram.sweepMargin
#print axioms PerimeterDiagram.relayCost
#print axioms PerimeterDiagram.relayGap

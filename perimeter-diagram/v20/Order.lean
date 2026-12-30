import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Endpoint and derivative comparisons for the unrestricted order. -/

namespace PerimeterDiagram

theorem mergerCombination {a b h x y z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : a+b = h)
    (hx : x ≤ z) (hy : y ≤ z) : a*x+b*y ≤ h*z := by
  rw [← hs, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx ha.le)
    (mul_le_mul_of_nonneg_left hy hb.le)

theorem movingBound {x y A B d E : ℝ}
    (hx : x < A) (hy : y ≤ B)
    (hd : d ≤ x+y) (he : A+B ≤ E) : d < E := by
  linarith only [hx,hy,hd,he]

theorem endComparison {h f m s : ℝ}
    (hcut : h < max f m) (hf : f ≤ s) (hm : m ≤ s) : h < s := by
  exact lt_of_lt_of_le hcut (max_le hf hm)

theorem radialJump {x b l : ℝ}
    (hx : 1/2 < x) (hb : 0 < b) (hb1 : b < 1) (hl : 0 < l) :
    1/(4*l) < x^2/(b*l) := by
  apply (div_lt_div_iff₀ (by linarith) (mul_pos hb hl)).mpr
  have hz : 1/4 < x^2 := by
    linarith only [mul_pos (sub_pos.mpr hx) (show 0 < x+1/2 by linarith)]
  linarith only [mul_lt_mul_of_pos_right hz hl, mul_lt_mul_of_pos_right hb1 hl]

end PerimeterDiagram

#print axioms PerimeterDiagram.mergerCombination
#print axioms PerimeterDiagram.movingBound
#print axioms PerimeterDiagram.endComparison
#print axioms PerimeterDiagram.radialJump

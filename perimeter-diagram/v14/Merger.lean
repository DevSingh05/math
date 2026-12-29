import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Algebraic margins in the comparison at the shared corner. -/

namespace PerimeterDiagram

theorem atomAdjustment {a b c d z p : ℝ}
    (h : a - b = -z * (c+d))
    (hz : 0 < z) (hk : 0 < c+d) (hp : 0 < p) :
    p*a < p*b := by
  have hh : a < b := by linarith only [h, mul_pos hz hk]
  exact mul_lt_mul_of_pos_left hh hp

theorem implicitTilt {C D J K r s : ℝ}
    (hm : K + J * r = 0) (hv : s = C + D*r) :
    J * (s - C) = - D * K := by
  rw [hv]
  linarith only [congrArg (fun x : ℝ => D*x) hm]

theorem meanSlope {p q r u v : ℝ}
    (hp : p < -54) (hq : 12/10 < q) (hr : r < 24/10)
    (hu : u < -26) (hv : 6 < v) (hw : v < 7) :
    p + (q*u + r*v)/2 < -61 := by
  have hn : u ≤ 0 := by linarith
  have hpos : 0 ≤ v := by linarith
  linarith only [hp, hu, hw, mul_le_mul_of_nonpos_right hq.le hn,
    mul_le_mul_of_nonneg_right hr.le hpos]

theorem tieBracket {H H₀ m : ℝ} (hh : H₀ < 5/10000)
    (hm : m < -61) (he : H = H₀ + m * (9/1000000)) : H < 0 := by
  linarith

end PerimeterDiagram

#print axioms PerimeterDiagram.atomAdjustment
#print axioms PerimeterDiagram.implicitTilt
#print axioms PerimeterDiagram.meanSlope
#print axioms PerimeterDiagram.tieBracket

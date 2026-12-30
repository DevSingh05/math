import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Algebra for changing the depth in the disk comparison.
The geometry and the derivative enclosures are separate. -/

namespace PerimeterDiagram

theorem diskIdentity (x X y Z l : ℝ) (h : (1-2*x*y)*(y-l) = x*(1-2*y)) :
    (1-2*x*y)*(Z-l-X*((1-y)^2+Z^2-2*l*Z)) =
      (1-2*x*y)*(Z-y)*(1-X*(Z+y-2*l)) - (X-x)*(1-2*y) := by
  have hi := congrArg (fun a : ℝ => (1-2*X*y)*a) h
  linarith only [hi]

theorem pathStrict {x X y Z l : ℝ}
    (hx : 0 ≤ x) (hX : x < X) (hY : 0 < 1-2*y)
    (hb : 1-2*x*y > 996/1000)
    (hd : 1-2.02*x > 0)
    (hc : 1-X*(Z+y-2*l) > 999/1000)
    (h : (1-2*x*y)*(y-l) = x*(1-2*y))
    (hz : (1-2.02*x)*(Z-y) = 1.01*(X-x)*(1-2*y)) :
    0 < Z-l-X*((1-y)^2+Z^2-2*l*Z) := by
  have hh : 0 < (X-x)*(1-2*y) := mul_pos (sub_pos.mpr hX) hY
  have hmul : 1-2.02*x < (1-2*x*y)*(1-X*(Z+y-2*l))*1.01 := by
    linarith only [hx, mul_lt_mul_of_pos_right hb (show 0 < 1-X*(Z+y-2*l) by linarith), hc]
  have hpos : 0 < 1-2*x*y := by linarith
  apply pos_of_mul_pos_right _ hpos.le
  rw [diskIdentity x X y Z l h]
  apply pos_of_mul_pos_right _ hd.le
  have eq := congrArg (fun a : ℝ => a*((1-2*x*y)*(1-X*(Z+y-2*l)))) hz
  linarith only [mul_lt_mul_of_pos_right hmul hh, eq]

theorem costSlope {P V R Y y M : ℝ} (hy : 0 < y)
    (hδ : y < Y) (hv : V ≤ P)
    (hK : M*(P-R) < 3.65*y) (hM : 0 ≤ M)
    (H : ℝ) (hb : H ≤ V + (Y-y)*M*(V-R)/y) :
    H < P + 3.65*(Y-y) := by
  have h : M*(V-R) < 3.65*y := by
    linarith only [hK, mul_le_mul_of_nonneg_left (sub_le_sub_right hv R) hM]
  have h' : (Y-y)*M*(V-R)/y < 3.65*(Y-y) := by
    apply (div_lt_iff₀ hy).mpr
    linarith only [mul_lt_mul_of_pos_left h (sub_pos.mpr hδ)]
  linarith only [hb,hv,h']

end PerimeterDiagram
#print axioms PerimeterDiagram.diskIdentity
#print axioms PerimeterDiagram.pathStrict
#print axioms PerimeterDiagram.costSlope

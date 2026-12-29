import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Algebraic consequences of the comparison estimates on a diameter chord. -/

namespace PerimeterDiagram

theorem smallTilt {q x z loss : ℝ} (hx : x ≤ q)
    (hz : 0 < z) (hzq : z ≤ q)
    (hg : 3/1000*x^2 + 1/100*z*(2*q-z) < loss) :
    3/1000*(x+z)^2 < loss := by
  linarith only [hg, mul_le_mul_of_nonneg_right hx hz.le,
    mul_le_mul_of_nonneg_right hzq hz.le, sq_nonneg z]

theorem singleArc {g c m s h E : ℝ} (hc : 0 < c) (hh : 0 < h)
    (hs : 0 ≤ s) (hm : s ≤ h)
    (h0 : c*g^2 < E) (h1 : c*(g+h)^2 < E+m*h) :
    c*(g+s)^2 < E+m*s := by
  apply lt_of_mul_lt_mul_left _ hh.le
  by_cases hsh : s = h
  · rw [hsh]
    exact mul_lt_mul_of_pos_left h1 hh
  · have hp := sub_pos.mpr (lt_of_le_of_ne hm hsh)
    linarith only [mul_lt_mul_of_pos_left h0 hp,
      mul_le_mul_of_nonneg_left h1.le hs,
      mul_nonneg (mul_nonneg (mul_nonneg hc.le hh.le) hs) hp.le]

theorem lossGrowth {s T ds dT : ℝ}
    (hs : 0 < s) (ht : s < 2*T)
    (hv : 0 < ds) (hd : -2*dT < ds) :
    0 < s*(2*T-s/2)*ds+s^2*dT := by
  linarith only [mul_pos (mul_pos hs (sub_pos.mpr ht)) hv,
    mul_pos (pow_pos hs 2) (sub_pos.mpr hd)]

end PerimeterDiagram

#print axioms PerimeterDiagram.smallTilt
#print axioms PerimeterDiagram.singleArc
#print axioms PerimeterDiagram.lossGrowth

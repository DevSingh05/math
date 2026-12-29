import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Algebra for the sliding chord. The hypotheses on derivatives and
the Taylor expansion are supplied in Section 30. -/

namespace PerimeterDiagram

theorem shiftConvex {F G : ℝ} (h : -(30/100) < F) (g : 30/100 < G) :
    0 < F + G := by linarith

theorem mixedEdge {A B C u q : ℝ}
    (ha : 1 < A) (hb : (67/100)/4 < B) (hc : -18 < C)
    (hu : -(31/100)/2 ≤ u) (hu' : u ≤ (31/100)/2) (hq : 30/100 < q) :
    0 < A*B + C*u^2 + q := by
  have ab : B ≤ A*B := by
    linarith only [mul_nonneg (show 0 ≤ A-1 by linarith)
      (show 0 ≤ B by linarith)]
  have uu : u^2 ≤ ((31/100)/2)^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hu')]
  have c : -18*u^2 ≤ C*u^2 := mul_le_mul_of_nonneg_right hc.le (sq_nonneg u)
  linarith

theorem tieCorrection {A C l p r : ℝ}
    (h : C*l = -A) (hp : A*p = r) :
    r + (A+2*C*l)*p = 0 := by
  linarith only [hp, congrArg (fun a : ℝ => a*p) h]

end PerimeterDiagram

#print axioms PerimeterDiagram.shiftConvex
#print axioms PerimeterDiagram.mixedEdge
#print axioms PerimeterDiagram.tieCorrection

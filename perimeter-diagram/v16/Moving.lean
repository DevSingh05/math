import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Algebraic steps in the rotated comparison and the choice of cut. -/

namespace PerimeterDiagram

theorem angularLoss {B r z Z u v m : ℝ}
    (hB : 0 < B) (hr : 0 < r) (hrm : r ≤ m)
    (hu : 0 < 1 - r*u) (hv : 0 < 1 + r*v)
    (hmon : 0 ≤ z*v+Z*u)
    (h : z-Z+m*(z*v+Z*u) < 0) :
    B*r*(z/(1-r*u)-Z/(1+r*v)) < 0 := by
  apply mul_neg_of_pos_of_neg (mul_pos hB hr)
  apply sub_neg.mpr
  apply (div_lt_div_iff₀ hu hv).mpr
  linarith only [h, mul_nonneg (sub_nonneg.mpr hrm) hmon]

theorem pairingChange {K L a b c d s t : ℝ} :
    K*(2-a-s*c)-L*(2-b+t*d) =
      K*(2-a)-L*(2-b)-(K*s*c+L*t*d) := by
  ring

theorem coneBudget {P F M e g U : ℝ} (h : P ≤ M + e*F)
    (hF : F ≤ U) (he : 0 ≤ e)
    (hsmall : U*e < g) : P < M+g := by
  linarith only [h, mul_le_mul_of_nonneg_left hF he, hsmall]

theorem tiltProfit {gap slope D : ℝ}
    (hd : 0 < D) (hs : D/2 < slope) (hg : slope^2/2 ≤ gap) :
    D^2/8 < gap := by
  have hp : 0 < (slope-D/2)*(slope+D/2) :=
    mul_pos (by linarith) (by linarith)
  linarith only [hp,hg]

end PerimeterDiagram

#print axioms PerimeterDiagram.angularLoss
#print axioms PerimeterDiagram.pairingChange
#print axioms PerimeterDiagram.coneBudget
#print axioms PerimeterDiagram.tiltProfit

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing chord losses and the terminal slope

The geometric inequalities and the signs of the depth polynomial
are inputs to the argument in the paper.
-/

namespace PerimeterDiagram

theorem paired_exclusion {A C D X Y L Z v P P₀ : ℝ}
    (hz : 0 < Z) (hv : v ≤ Z / 2) (hc : 0 ≤ C)
    (hx : X = L + Z + v) (hy : L + Z - v ≤ Y)
    (hd : 0 ≤ D) (hcost : A + C / 2 < 2 * D)
    (hp : P - P₀ ≤ A * Z + C * v - D * (X + Y - 2 * L)) :
    P < P₀ := by
  have htotal : 2 * Z ≤ X + Y - 2 * L := by linarith
  linarith only [hp, mul_le_mul_of_nonneg_left hv hc,
    mul_le_mul_of_nonneg_left htotal hd, mul_lt_mul_of_pos_right hcost hz]

theorem switch_endpoint {A C D X L Z P P₀ : ℝ}
    (hz : 0 < Z) (hx : X = L + Z + Z / 2)
    (hcost : A + C / 2 < 3 * D / 2)
    (hp : P - P₀ ≤ A * Z + C * (Z / 2)) :
    P - D * (X - L) < P₀ := by
  rw [hx]
  linarith only [hp, mul_lt_mul_of_pos_right hcost hz]

theorem terminal_sign {x y A C S p z r : ℝ}
    (hs : S = y * A + x * C) (hc : C^2 = 1 - y^2)
    (hp : C * p = y - r) :
    y * C * (A - p * x - z) = (S - y * z) * C - x + x * r * y := by
  rw [hs]
  linarith only [congrArg (fun a : ℝ => a * x) hc,
    congrArg (fun a : ℝ => y * x * a) hp]

end PerimeterDiagram

#print axioms PerimeterDiagram.paired_exclusion
#print axioms PerimeterDiagram.switch_endpoint
#print axioms PerimeterDiagram.terminal_sign

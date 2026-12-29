import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic steps in the greater-depth comparison

The circular geometry, derivatives and interval estimates supply the
hypotheses. Here s and c are the sine and cosine of the angle j on one
lower arc. The pair p,v stands for tan (δ/2) and cot δ.
-/

namespace PerimeterDiagram

theorem stationaryDisplacement (s c k p v T : ℝ)
    (h : c^2 + s^2 = 1) (hp : 2*p*v = 1-p^2) :
    s + p*c - p*(k*(c+s*v)^2 + T*s^2*(1+v^2)) + k*(1-(c-p*s)^2) =
    (1-k*c)*(s+p*c) + k*p*(2+p)*s*c - p*s^2*(T+(T+k)*v^2-2*k*v) := by
  linarith only [congrArg (fun x : ℝ => k*x) h,
    congrArg (fun x : ℝ => k*s*c*x) hp, congrArg (fun x : ℝ => k*s^2*x) hp]

theorem stationaryLowerBound (k y v s : ℝ)
    (hk : 0 ≤ k) (hs : 0 ≤ s)
    (hu : k ≤ 1) (hr : 2*k*s*v ≤ 1)
    (hy : (1-y^2)*v^2 = (1-k^2)*s^2) :
    2*v^3 * (k*(1-y^2)) ≤ (1-k^2)*s := by
  have hk2 : 0 ≤ 1-k^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1+k by linarith)]
  linarith only [mul_le_mul_of_nonneg_right hr (mul_nonneg hk2 hs),
    congrArg (fun x : ℝ => 2*k*v*x) hy]

theorem sharedLossOverlap (A Q b d V P r : ℝ)
    (hd : 0 < d) (hb : 0 ≤ b)
    (h : (A-V-P)*b < (2*Q-A)*d) :
    A < V+P+d*r ∨ A < 2*Q-b*r := by
  by_contra! hh
  linarith only [h, mul_le_mul_of_nonneg_right hh.1 hb,
    mul_le_mul_of_nonneg_right hh.2 hd.le]

theorem lastCornerMargin (A Q b r θ l : ℝ)
    (hl : 0 < l) (ht' : θ < 18*l)
    (hr : r < 1/5) (hb : 0 ≤ b) (hu : b ≤ 3*θ)
    (h : 19*l - 12/100*θ ≤ 2*Q-A) :
    A + b*r < 2*Q := by
  linarith only [h, hl, ht', hu, mul_le_mul_of_nonneg_left hr.le hb]

end PerimeterDiagram

#print axioms PerimeterDiagram.stationaryDisplacement
#print axioms PerimeterDiagram.stationaryLowerBound
#print axioms PerimeterDiagram.sharedLossOverlap
#print axioms PerimeterDiagram.lastCornerMargin

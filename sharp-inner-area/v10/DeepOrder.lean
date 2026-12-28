import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Lemma 20.2. Clearing the positive factors in the derivative
   of L² (2q-L)/(s²-L) leaves this quadratic. -/
namespace DeepOrder

theorem quadratic (q s L : ℝ) (hq : 0 < q) (hs : s = q + 1/2)
    (top : s < 1) (bound : L ≤ 2*q*s) :
    0 < 4*q*s^2 - (3*s^2+2*q)*L + 2*L^2 := by
  have pos : 0 < s := by linarith
  have diff : 0 < 1 - s := by linarith
  have rest : 0 < (1-s)*(5*s-1) := mul_pos diff (by linarith)
  have slope : 0 < 3*s^2 + 2*q - 2*(L+2*q*s) := by
    have k : 3*s^2 + 2*q - 8*q*s = (1-s)*(5*s-1) := by
      rw [hs]
      ring
    nlinarith only [k, rest, bound]
  have endval : 0 < 2*q*s*(1-s)^2 :=
    mul_pos (mul_pos (by linarith) pos) (pow_pos diff 2)
  have identity : 4*q*s^2 - (3*s^2+2*q)*L + 2*L^2 =
      2*q*s*(1-s)^2 + (2*q*s-L)*(3*s^2+2*q-2*(L+2*q*s)) := by
    rw [hs]
    ring
  rw [identity]
  exact add_pos_of_pos_of_nonneg endval (mul_nonneg (sub_nonneg.mpr bound) slope.le)

/- The two continued area equations of Corollary 22.3 give a
   positive curvature jump when the first-order slopes agree. -/
theorem jump (a b v K C : ℝ) (speed : 0 < v) (gap : 0 < K)
    (rate : 0 < C) (identity : v*(a-b) = K*C^2) : b < a := by
  have r : 0 < v*(a-b) := by
    rw [identity]
    exact mul_pos gap (pow_pos rate 2)
  exact sub_pos.mp (pos_of_mul_pos_right r speed.le)

#print axioms quadratic
#print axioms jump
end DeepOrder

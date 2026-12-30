import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Algebra of the two endpoints in the odd sample problem. -/

namespace OddCircle

def threshold (k r : ℝ) := k*(k+1)*r-k+2*(1-r)^3

noncomputable def slope (k r s : ℝ) :=
  k*(1-r^2)^2/s^2-k-4-4*r^2/k+4*(k+2)*s/k^2

theorem lowerSlope {k r : ℝ} (hk : k ≠ 0) (hr : 1-r ≠ 0) :
    k^2*(1-r)^2*slope k r ((1-r)^2) = 4*(k+1-r)*threshold k r := by
  unfold slope threshold
  field_simp
  ring

theorem upperSlope {k r : ℝ} (hk : k ≠ 0) (hr : 1+r ≠ 0) :
    slope k r ((1+r)^2) =
      -4*k*r/(1+r)^2-4-4*r^2/k+4*(k+2)*(1+r)^2/k^2 := by
  unfold slope
  field_simp
  ring

theorem thresholdIncreasing {k r t : ℝ} (hk : 4 ≤ k)
    (hr : 0 ≤ r) (ht : t ≤ 1) (hrt : r < t) :
    threshold k r < threshold k t := by
  have h₁ : (1-r)^2 ≤ 1 := by nlinarith
  have h₂ : (1-t)^2 ≤ 1 := by nlinarith
  have h₃ : (1-r)*(1-t) ≤ 1 := by nlinarith
  have h₄ : 0 < k*(k+1)-2*((1-r)^2+(1-t)^2+(1-r)*(1-t)) := by
    nlinarith
  unfold threshold
  linarith only [mul_pos (sub_pos.mpr hrt) h₄]

theorem elementaryValue {k r : ℝ} (hk : k ≠ 0) :
    let s := (1-r)^2
    let H := (k+(1-2/k)*s)/2
    s+H^2-((1-r^2)+s)*H = ((k-1+r^2)/2-(1-r)^2/k)^2 := by
  dsimp
  field_simp
  ring

end OddCircle
#print axioms OddCircle.lowerSlope
#print axioms OddCircle.upperSlope
#print axioms OddCircle.thresholdIncreasing
#print axioms OddCircle.elementaryValue

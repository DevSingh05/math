import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Algebraic certificates for the second moment region. -/

namespace OddMomentRegion

def cross (k r u : ℝ) :=
  ((k+2)*u-2*r)*(1-2*r*u+r^2)-k^2*(u-r)

theorem exclude (k r u c : ℝ) (hk : 4 ≤ k)
    (hr : r^2 < 1) (hu : u^2 < 1)
    (him : 1-r^2=(k+2)*u*(u-r*c))
    (hre : (k+2)*u*(1-2*r*u*c+r^2*(2*c^2-1))-2*r*((1+r^2)*c-2*r*u)=k^2*(u-r*c)) :
    False := by
  have h : (k-2)*(1-r^2)*(1-u^2) = 0 := by
    calc
      _ = (2*c*r*u+k-2)*(1-r^2-(k+2)*u*(u-r*c)) -
          u*((k+2)*u*(1-2*r*u*c+r^2*(2*c^2-1))-2*r*((1+r^2)*c-2*r*u)-k^2*(u-r*c)) := by ring
      _ = 0 := by rw [him, hre]; ring
  exact (mul_pos (mul_pos (by linarith : 0 < k-2) (sub_pos.mpr hr)) (sub_pos.mpr hu)).ne' h

/-- Positive numerator of the real-part derivative, with denominator k² D². -/
theorem inward (k r u : ℝ) (hk : 4 ≤ k)
    (hr : 0 < r) (h1 : r < 1) (hu : r < u) (h2 : u < 1)
    (he : cross k r u = 0) :
    let D := 1-2*r*u+r^2
    0 < 4*k^2*u*D^2 + (2*k*D^2-k^3*D)*(4*u-2*r)
        - 2*k^3*r*(2*u^2-1-2*r*u+r^2) := by
  let D := 1-2*r*u+r^2
  have ha : 0 < k+1+r^2-(k+2)*r*u := by
    have h : 0 < (1-r)*(k+1-r) := mul_pos (sub_pos.mpr h1) (by linarith)
    linarith only [h, mul_pos (mul_pos (by linarith : 0 < k+2) hr) (sub_pos.mpr h2)]
  have hb : 0 < D := by
    unfold D
    linarith only [sq_nonneg (1-r), mul_pos hr (sub_pos.mpr h2)]
  change 0 < 4*k^2*u*D^2 + (2*k*D^2-k^3*D)*(4*u-2*r) - 2*k^3*r*(2*u^2-1-2*r*u+r^2)
  calc
    0 < 4*(k+1+r^2-(k+2)*r*u)*((k-2)*(u-r)*D + cross k r u) := by
      rw [he, add_zero]
      exact mul_pos (mul_pos (by norm_num) ha)
        (mul_pos (mul_pos (by linarith) (sub_pos.mpr hu)) hb)
    _ = _ := by unfold D cross; ring

theorem separatingValue {a b : ℝ} (ha : a^2 = 97) (hb : b^2 = 3) (hp : 0 ≤ b) :
    (23+3*a)/16 < 657/200 ∧ (657:ℝ)/200 < 11/16+3*b/2 := by
  constructor
  · by_contra! h
    nlinarith
  · by_contra! h
    nlinarith

end OddMomentRegion
#print axioms OddMomentRegion.exclude
#print axioms OddMomentRegion.inward
#print axioms OddMomentRegion.separatingValue

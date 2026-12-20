import Mathlib

/-! Selected algebraic identities for the quotient and local expansions at exponent 13. -/
namespace Thirteen
variable {K : Type*} [Field K]

theorem quotient (x y : K) (hf : x^13 + y^13 + 1 = 0) :
    (x^3*y)^13 = (-x^13)^3*(1-(-x^13)) := by
  linear_combination x^39 * hf

theorem minus_one (x : K) :
    x^13 + (1-x)^13 - 1 =
    13*x*(x-1)*(x^2-x+1)^2*(x^6-3*x^5+8*x^4-11*x^3+8*x^2-3*x+1) := by
  ring

theorem derivative (x y z t : K) (hf : x^13+y^13+z^13=0)
    (ht : z^12*t = y^12-x^12) (hs : x+y=1) :
    z^12*(y*t+z) = -x^12 := by
  linear_combination y*ht + hf - x^12*hs

theorem branch (r : K) (hr : r^2-r+1=0) : (1-2*r)^2 = -3 := by
  linear_combination 4*hr

theorem cusp_coefficient (i j k : ℚ) (ht : i+j+k=13) (hk : 0 < k) :
    1/26+(j-13)/(13*(k+13)) = (j-i)/(26*(k+13)) := by
  have h : k+13 ≠ 0 := by linarith
  field_simp
  linarith

theorem paired_term (s c b A : ℚ) (ha : A ≠ 0) :
    c*((s-b*s^2/(2*A))+(-s-b*s^2/(2*A))) = -b*c/A^2*(A*s^2) := by
  field_simp
  ring

theorem tail (n r w : ℚ) (hw : 1/12 ≤ w) (hr : 0 ≤ r) (hn : 16+12*r < n) :
    16*w < n*w-r := by
  nlinarith [mul_nonneg hr (sub_nonneg.mpr hw),
    mul_pos (sub_pos.mpr hn) (show 0 < w by linarith)]

#print axioms quotient
#print axioms minus_one
#print axioms derivative
#print axioms branch
#print axioms cusp_coefficient
#print axioms paired_term
#print axioms tail
end Thirteen

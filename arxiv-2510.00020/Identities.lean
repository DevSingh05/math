import Mathlib

/-! Algebraic identities for the Karapetyan–Hambardzumyan family.
The curve-theoretic arguments are in STATUS.md. -/
namespace FermatPencil

theorem foldedSix (x : ℚ) :
    x^6+(1-x)^6 = (1-2*(x*(1-x)))^3-3*(x*(1-x))^2*(1-2*(x*(1-x))) := by
  ring

theorem ellipticSix (u a : ℚ) (h : (1-2*u)^3-3*u^2*(1-2*u)+a^6 = 0)
    (hne : 2*u-1 ≠ 0) :
    (9*u/(2*u-1))^2 = (-3*a^2/(2*u-1))^3 + 27 := by
  generalize ht : 2*u-1 = t at hne ⊢
  have key : -t^3+3*u^2*t+a^6 = 0 := by
    rw [← ht]
    linear_combination h
  field_simp [hne]
  linear_combination 27 * key

theorem contact (X Y Z : ℚ) :
    (X^2+Y^2+Z^2)^2 - (X+Y+Z)*(-X+Y+Z)*(X-Y+Z)*(X+Y-Z)
      = 2*(X^4+Y^4+Z^4) := by
  ring

def conic (a X Y Z : ℚ) := (a^2*(X+Y)-Z)^2-4*a^4*X*Y

theorem parametrization (x a : ℚ) : conic a (x^2) ((1-x)^2) (a^2) = 0 := by
  unfold conic
  ring

theorem all_mixed_terms (a : ℚ) (h : a ≠ 0) :
    conic a 1 1 0 - conic a 1 0 0 - conic a 0 1 0 ≠ 0 ∧
    conic a 1 0 1 - conic a 1 0 0 - conic a 0 0 1 ≠ 0 ∧
    conic a 0 1 1 - conic a 0 1 0 - conic a 0 0 1 ≠ 0 := by
  unfold conic
  constructor
  · convert (show -2*a^4 ≠ 0 by positivity) using 1
    ring
  constructor <;> convert (show -2*a^2 ≠ 0 by exact mul_ne_zero (by norm_num) (pow_ne_zero 2 h)) using 1 <;> ring

theorem genus_bound (n d g : ℤ) (hn : 5 ≤ n) (hd : 2 ≤ d)
    (rh : -2*d+n*(d-1) ≤ 2*g-2) : 2 ≤ g := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hd)]

theorem cubic_descent (u v : ℚ) :
    (u^3-3*u^2*v-6*u*v^2+17*v^3)^2 +
    3*(u^3-9*u^2*v+24*u*v^2-19*v^3)^2 = 4*(u^2-5*u*v+7*v^2)^3 := by
  ring

theorem cube_sum (a b c t : ℚ) (h : a^2 + 3*b^2 = 4*c^3) (ha : a = t^3) :
    (a+b)^3 + (a-b)^3 = (2*t*c)^3 := by
  rw [ha] at h ⊢
  linear_combination 2*t^3*h

theorem ninth_resolvent (z : ℚ) :
    (z^3-3*z^2-6*z+17)*(z^3+3*z^2-6*z-17) =
      z^6 - 21*z^4 + 138*z^2 - 289 := by
  ring

#print axioms cubic_descent
#print axioms cube_sum
#print axioms ninth_resolvent
#print axioms foldedSix
#print axioms ellipticSix
#print axioms contact
#print axioms parametrization
#print axioms all_mixed_terms
#print axioms genus_bound
end FermatPencil

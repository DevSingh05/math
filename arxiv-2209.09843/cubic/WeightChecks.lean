import Mathlib

/-! Arithmetic lemmas used in the basis, two-versus-four and five-root arguments.
All polynomial identities and theorems here are local steps. -/
namespace WeightChecks

theorem bit_projection (T v : ℤ) (ht : T = 0) (hv : v=0 ∨ v=1)
    (hrev : 0 ≤ T-v) : v=0 := by omega

theorem last_discrepancy (d h x y : ℤ) (hd : d ≥ 3)
    (hh : h=0 ∨ h=1) (hy : y=0 ∨ y=1)
    (he : y = h+(d-1)*x) : x=0 := by
  by_contra e
  have bound : -1 ≤ (d-1)*x ∧ (d-1)*x ≤ 1 := by omega
  rcases (show x ≤ -1 ∨ 1 ≤ x by omega) with neg | pos
  · have := mul_le_mul_of_nonneg_left neg (by omega : 0 ≤ d-1)
    linarith
  · have := mul_le_mul_of_nonneg_left pos (by omega : 0 ≤ d-1)
    linarith

theorem three_digits (a b c : ℤ) (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1)
    (hc : c=0 ∨ c=1) (he : a+b=2*c) : a=c ∧ b=c := by omega

theorem basis_product {R : Type*} [CommRing R] (H x y z e : R) :
    (H*y^2*x^2)*(H*(z^2-e*y^2*x^2)+e*(H*y^2*x^2))=(H*y*x*z)^2 := by ring

theorem cubic_trace (T L N i : ℤ) (hT : T=0 ∨ T=1)
    (hn : 1 ≤ N) (hl : N ≤ L-T) (hi : i ≥ 0)
    (he : L + i*T ≤ 1) : T=0 ∧ L=1 ∧ N=1 := by
  rcases hT with h | h <;> subst T <;> simp at he <;> omega

theorem cubic_residual (a b : ℝ) (h : a^3+a=1) (hb : b=1-a) :
    1-a*b-a*b^2=2-5*b+3*b^2 := by
  rw [hb]
  linear_combination -h

theorem fourth_row (a j : ℝ) (h : a^3+a=1) :
    j*(a-a^2)+a*(1-a)^2+a*(-j+(j-1)*a+3*a^2) = 4-3*a-3*a^2 := by
  linear_combination 4*h

theorem impossible_counts (j jp r y : ℕ) (hj : j ≤ 2)
    (h0 : jp+r+3=j*y) (h2 : r+3*y=3) : False := by
  have hy : y ≤ 1 := by omega
  have := Nat.mul_le_mul hj hy
  omega

theorem exchange_prefix (a b u v : ℝ) (ha : 0 < a) (hb : b=1-a)
    (h1 : 0 ≤ u) (h2 : u < 1) (h3 : 0 ≤ v) (h4 : u+v=1-a*b)
    (h5 : 0 ≤ b) : b*(1-a*v-b*u) + u*v < 1 := by
  have hu : u*(a-u)<a := by nlinarith [mul_pos ha (sub_pos.mpr h2)]
  have hn : 0 ≤ a*b*v := mul_nonneg (mul_nonneg ha.le h5) h3
  have hid : b*(1-a*v-b*u)+u*v=b-a*b*v+u*(a-u) := by
    linear_combination u*h4 - u*(b+1)*hb
  linarith

#print axioms bit_projection
#print axioms last_discrepancy
#print axioms three_digits
#print axioms basis_product
#print axioms cubic_trace
#print axioms cubic_residual
#print axioms fourth_row
#print axioms impossible_counts
#print axioms exchange_prefix
end WeightChecks

import Mathlib

/-! The extra equality case in the long-gap argument. -/
namespace FiveLabels

theorem long_equality (k f D R z d q h u v p : ℤ)
    (hk : 4 ≤ k) (hf : f ≠ 0)
    (hd : 2*D ≥ k*(k-1)-2)
    (hr : R = D*f) (hr' : R = z+d+q-h+u+v+p)
    (hz : -1 ≤ z ∧ z ≤ 1) (hδ : -1 ≤ d ∧ d ≤ 1)
    (hq : 0 ≤ q ∧ q ≤ 1) (hh : 0 ≤ h ∧ h ≤ 1)
    (hu : -1 ≤ u ∧ u ≤ 0) (hv : -1 ≤ v ∧ v ≤ 1)
    (hp : 0 ≤ p ∧ p ≤ 1) (h4 : k = 4 → 0 ≤ d) :
    k = 4 ∧ f = 1 ∧ z = 1 ∧ d = 1 ∧ q = 1 ∧ v = 1 := by
  have hb : -5 ≤ R ∧ R ≤ 5 := by omega
  have hk4 : k = 4 := by
    by_contra e
    have h5 : 5 ≤ k := by omega
    have h9 : 9 ≤ D := by nlinarith
    rcases lt_or_gt_of_ne hf with hneg | hpos
    · have h : f ≤ -1 := by omega
      nlinarith
    · have h : 1 ≤ f := by omega
      nlinarith
  specialize h4 hk4
  rw [hk4] at hd
  have hD : 5 ≤ D := by omega
  have h1 : f = 1 := by
    by_contra e
    have hor : f ≤ -1 ∨ 2 ≤ f := by omega
    rcases hor with he | he <;> nlinarith
  rw [h1,mul_one] at hr
  omega

theorem three_bits (p q r : ℤ)
    (h1 : 0 ≤ p ∧ p ≤ 1) (h2 : 0 ≤ q ∧ q ≤ 1) (h3 : 0 ≤ r ∧ r ≤ 1)
    (hp : p+q ≤ 1) (hq : q+r ≤ 1) (he : p-q+r=0) :
    p=0 ∧ q=0 ∧ r=0 := by omega

theorem last_two_rows (z a b c i j : ℤ)
    (ha : 0 ≤ a) (hb : b+c ≥ 0) (hi : i ≤ 1) (hj : 0 ≤ j)
    (h2 : z - 1 - j = 0) (h3 : 1 + z + a + b + c - i = 0) : False := by
  omega

#print axioms long_equality
#print axioms three_bits
#print axioms last_two_rows
end FiveLabels

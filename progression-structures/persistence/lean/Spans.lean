import Mathlib.Tactic

namespace ShortPlateaus

theorem rounding {u v : ℝ} {x y : ℤ} (h : |v-u| < 1)
    (hx : |(x:ℝ)-u| ≤ 1) (hy : |(y:ℝ)-v| ≤ 1)
    (hp : Odd (y-x)) : y-x = 1 ∨ y-x = -1 := by
  have hd : |(y:ℝ)-x| < 3 := by
    obtain ⟨a,b⟩ := abs_lt.mp h
    obtain ⟨c,d⟩ := abs_le.mp hx
    obtain ⟨e,f⟩ := abs_le.mp hy
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  obtain ⟨lo,hi⟩ := abs_lt.mp hd
  have hl : (-3:ℤ) < y-x := by exact_mod_cast lo
  have hh : y-x < 3 := by exact_mod_cast hi
  obtain ⟨k,hk⟩ := hp
  omega

theorem hit {H : ℕ} (h : 0 < H) (a : ℕ) : ∃ j < H, H ∣ a+j := by
  by_cases he : a % H = 0
  · exact ⟨0,h,by simpa using Nat.dvd_of_mod_eq_zero he⟩
  refine ⟨H-a%H, by omega, ?_⟩
  use a/H + 1
  have hh := Nat.mod_add_div a H
  have hlt := Nat.mod_lt a h
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem trough {H : ℕ} (h : 0 < H) (Z : ℕ → ℤ)
    (low : ∀ i, -1 ≤ Z i) (zero : ∀ i, H ∣ i → Z i = 0)
    (a l : ℕ) :
    (∃ j < H, Z (a+j+l)-Z (a+j) ≤ 1) ∧
    (∃ j < H, -1 ≤ Z (a+j+l)-Z (a+j)) := by
  obtain ⟨j,hj,hj'⟩ := hit h (a+l)
  obtain ⟨k,hk,hk'⟩ := hit h a
  constructor
  · refine ⟨j,hj,?_⟩
    rw [show a+j+l = a+l+j by omega, zero _ hj']
    linarith [low (a+j)]
  · refine ⟨k,hk,?_⟩
    rw [zero _ hk']
    linarith [low (a+k+l)]

theorem score_changes (X : ℕ → ℤ) (a t : ℕ) :
    ∑ j ∈ Finset.range t, (X (a+j+1)-X (a+j)) = X (a+t)-X a := by
  simpa [Nat.add_assoc] using Finset.sum_range_sub (fun j => X (a+j)) t

theorem product_cost {B B' P P' M : ℝ} (hm : |B| ≤ M)
    (hp : |P'| ≤ 1) :
    (B'*P' - B*P)^2 ≤ 2*((B'-B)^2 + M^2*(P'-P)^2) := by
  have ha : (P')^2 ≤ 1 := by nlinarith [sq_le_sq.mpr (by simpa using hp : |P'| ≤ |(1:ℝ)|)]
  have hb : B^2 ≤ M^2 := sq_le_sq.mpr (hm.trans (le_abs_self M))
  nlinarith [sq_nonneg ((B'-B)*P' - B*(P'-P)),
    mul_le_mul_of_nonneg_left ha (sq_nonneg (B'-B)),
    mul_le_mul_of_nonneg_right hb (sq_nonneg (P'-P))]

#print axioms rounding
#print axioms hit
#print axioms trough
#print axioms score_changes
#print axioms product_cost
end ShortPlateaus

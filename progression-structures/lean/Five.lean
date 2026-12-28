import Mathlib.Tactic

namespace Five

theorem remaining (a b : ℝ) (t m : ℤ)
    (ha : 2 < a) (al : a ≤ 5/2) (hb : |b| < a)
    (ht : a+b = t) (hm : a*b = m) : (t = 1 ∧ m = -3) ∨ (t = 2 ∧ m = -1) := by
  have hab := abs_lt.mp hb
  have ht₁ : 0 < (t:ℝ) := by linarith
  have ht₂ : (t:ℝ) < 5 := by linarith
  have ht₃ : 0 < t := by exact_mod_cast ht₁
  have ht₄ : t < 5 := by exact_mod_cast ht₂
  have between (j : ℤ) (hl : (j:ℝ) < m) (hu : (m:ℝ) < (j:ℝ)+1) : False := by
    have : j < m := by exact_mod_cast hl
    have : m < j+1 := by exact_mod_cast hu
    omega
  interval_cases t <;> norm_num at ht
  · have lo : (-4:ℝ) < m := by nlinarith
    have hi : (m:ℝ) < -2 := by nlinarith
    have : -4 < m := by exact_mod_cast lo
    have : m < -2 := by exact_mod_cast hi
    omega
  · have lo : (-2:ℝ) < m := by nlinarith
    have hi : (m:ℝ) < 0 := by nlinarith
    have : -2 < m := by exact_mod_cast lo
    have : m < 0 := by exact_mod_cast hi
    omega
  · exfalso; apply between 1 <;> norm_num only [Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat] <;> nlinarith
  · exfalso; apply between 3 <;> norm_num only [Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat] <;> nlinarith [sq_pos_of_pos (sub_pos.mpr ha)]


theorem backward {ι : Type*} (x y z : ι → ℤ)
    (h : ∀ i, z i = 2*y i + x i) (g : ℤ)
    (hy : ∀ i, g ∣ y i) (hz : ∀ i, g ∣ z i) :
    ∀ i, g ∣ x i := by
  intro i
  have r := dvd_sub (hz i) (dvd_mul_of_dvd_right (hy i) (2:ℤ))
  rw [h,add_sub_cancel_left] at r
  exact r

/-- The rank-one constant exterior map kills a vector on its first
application whenever it kills the vector on any later application. -/
theorem immediate {V : Type*} [Zero V] (T : V → V)
    (hi : ∀ v, T (T v) = 0 → T v = 0) (n : ℕ) (v : V)
    (h : T^[n+1] v = 0) : T v = 0 := by
  induction n generalizing v with
  | zero => simpa using h
  | succ n ih =>
    apply hi
    exact ih (T v) (by rwa [Function.iterate_succ_apply] at h)

theorem odd_minor (c z d : ℤ) (hc : Odd c) (hz : Odd z) (h : 2*d = z*(2*c)) :
    Odd d := by
  have hd : d = z*c := by nlinarith
  exact hd.symm ▸ hz.mul hc

#print axioms remaining
#print axioms backward
#print axioms immediate
#print axioms odd_minor
end Five

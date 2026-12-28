import Mathlib.Tactic

namespace Threshold

/-- The open interval between 2 and 1 + sqrt(2) has just one
possible trace-norm pair under strict spectral dominance. -/
theorem gap (a b : ℝ) (t m : ℤ)
    (ha : 2 < a) (hlt : a < 1 + Real.sqrt 2) (hb : |b| < a)
    (ht : a+b = t) (hm : a*b = m) : t = 1 ∧ m = -3 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have sq : (a-1)^2 < 2 := by
    rw [← hs]
    exact pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
  have al : a < 5/2 := by nlinarith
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
  · exfalso; apply between (-1) <;> norm_num only [Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat] <;> nlinarith
  · exfalso; apply between 1 <;> norm_num only [Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat] <;> nlinarith
  · exfalso; apply between 3 <;> norm_num only [Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat] <;> nlinarith [sq_pos_of_pos (sub_pos.mpr ha)]

theorem odd_recurrence (a b c : ℤ) (ha : Odd a) (hb : Odd b) (hc : Odd c)
    (h : c = b+3*a) : False := by
  obtain ⟨_,ha⟩ := ha
  obtain ⟨_,hb⟩ := hb
  obtain ⟨_,hc⟩ := hc
  omega

/-- Propagation of a common error bound under doubling of the
fixed-point iteration scale, including negative multipliers. -/
theorem error (u v a b m : ℝ) (hu : |u-a| ≤ m) (hv : |v-b| ≤ m) :
    |(v-u)-(b-a)| ≤ 2*m := by
  rw [abs_le] at *
  constructor <;> linarith

theorem no_missed_pair (u v a m : ℝ) (hu : |u-a| ≤ 2*m) (hv : |v-a| ≤ 2*m) :
    |u-v| ≤ 4*m := by
  rw [abs_le] at *
  constructor <;> linarith

#print axioms gap
#print axioms odd_recurrence
#print axioms error
#print axioms no_missed_pair
end Threshold

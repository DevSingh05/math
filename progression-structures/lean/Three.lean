import Mathlib.Tactic

namespace Three

/-- The elementary arithmetic used to exclude a quadratic Perron root
strictly between 1 and 2 except for the golden ratio. -/
theorem golden_gap (a b : ℝ) (t m : ℤ)
    (ha : 1 < a) (hlt : a < 2) (hb : |b| < a)
    (ht : a+b = t) (hm : a*b = m) : t = 1 ∧ m = -1 := by
  have hab := abs_lt.mp hb
  have ht₁ : 0 < (t:ℝ) := by linarith
  have ht₂ : (t:ℝ) < 4 := by linarith
  have ht₃ : 0 < t := by exact_mod_cast ht₁
  have ht₄ : t < 4 := by exact_mod_cast ht₂
  have between (j : ℤ) (hl : (j:ℝ) < m) (hu : (m:ℝ) < (j:ℝ)+1) : False := by
    have : j < m := by exact_mod_cast hl
    have : m < j+1 := by exact_mod_cast hu
    omega
  interval_cases t <;> norm_num at ht
  · have lo : (-2:ℝ) < m := by nlinarith
    have hi : (m:ℝ) < 0 := by nlinarith
    have : -2 < m := by exact_mod_cast lo
    have : m < 0 := by exact_mod_cast hi
    omega
  · exfalso; apply between 0 <;> norm_num only [Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat] <;> nlinarith [sq_pos_of_pos (sub_pos.mpr ha)]
  · exfalso; apply between 2 <;> norm_num only [Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat] <;> nlinarith [sq_nonneg (2*a-3)]

/-- A killed sample changing no length parity gives an even quotient. -/
theorem parity (T : ℤ) {ι : Type} [Fintype ι] (u v s : ι → ℤ)
    (M : ι → ι → ℤ) (h : ∀ i, Even (u i - s i))
    (hl : ∀ i, ∑ j, M i j * u j = T * v i)
    (hs : ∀ i, ∑ j, M i j * s j = 0)
    (hv : ∃ i, Odd (v i)) : Even T := by
  obtain ⟨i,hi⟩ := hv
  have he : Even (T * v i) := by
    rw [← hl, ← sub_zero (∑ j, M i j * u j), ← hs i, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    unfold Even at h
    choose w hw using h
    refine ⟨∑ j, M i j * w j, ?_⟩
    simp_rw [hw, mul_add, Finset.sum_add_distrib]
  exact (Int.even_mul.mp he).resolve_right (Int.not_even_iff_odd.mpr hi)

/-- Three consecutive odd coordinates cannot follow this recurrence. -/
theorem fibonacci_obstruction (a b c : ℤ) (ha : Odd a) (hb : Odd b) (hc : Odd c)
    (h : c = b+a) : False := by
  obtain ⟨_,ha⟩ := ha
  obtain ⟨_,hb⟩ := hb
  obtain ⟨_,hc⟩ := hc
  omega

#print axioms fibonacci_obstruction
#print axioms golden_gap
#print axioms parity
end Three

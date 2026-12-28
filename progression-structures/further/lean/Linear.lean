import Mathlib.Tactic

namespace LinearOffsets

/-- The normalized periodic overlap for two starting-class masks.
    Both windows have width w and g is the gcd of the two lengths. -/
theorem overlap {w g a : ℝ} (hw : 0 < w) (hg : 0 < g)
    (h : a ≤ w * (w / g + 1)) :
    g * a / w ^ 2 - 1 ≤ g / w := by
  have aux := mul_le_mul_of_nonneg_left h hg.le
  have eq : g * (w * (w / g + 1)) = w ^ 2 + g * w := by field_simp
  rw [eq] at aux
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity : 0 < w ^ 2)]
  calc
    _ ≤ _ := aux
    _ = _ := by field_simp; ring

/-- A uniform row-sum bound controls the weighted quadratic form. -/
theorem rows {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (K : ι → ι → ℝ) (B : ℝ) (hs : ∀ i j, K i j = K j i)
    (hn : ∀ i j, 0 ≤ K i j) (hr : ∀ i ∈ s, ∑ j ∈ s, K i j ≤ B) :
    (∑ i ∈ s, ∑ j ∈ s, a i * a j * K i j) ≤
      B * ∑ i ∈ s, (a i)^2 := by
  have b : (∑ i ∈ s, ∑ j ∈ s, a i^2 * K i j) ≤ B * ∑ i ∈ s, a i^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i hi => ?_)
    rw [← Finset.mul_sum, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hr i hi) (sq_nonneg _)
  have c : (∑ i ∈ s, ∑ j ∈ s, a j^2 * K i j) ≤ B * ∑ i ∈ s, a i^2 := by
    rw [Finset.sum_comm]
    refine le_trans (le_of_eq ?_) b
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl
      (fun j _ => by rw [hs j i]))
  have h : (∑ i ∈ s, ∑ j ∈ s, a i * a j * K i j) ≤
      ∑ i ∈ s, ∑ j ∈ s, (a i^2 * K i j + a j^2 * K i j)/2 := by
    refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
    nlinarith [mul_nonneg (sq_nonneg (a i-a j)) (hn i j)]
  simp_rw [← Finset.sum_div, Finset.sum_add_distrib] at h
  linarith

/-- The seventh-power balance. s denotes the square root of the scale. -/
theorem balance {s e A : ℝ} (hs : 0 < s) (he : 0 < e)
    (ha : A = s * e ^ 7) :
    (1 / e ^ 2) * Real.sqrt (A / (s * e)) = e := by
  rw [ha, show s * e ^ 7 / (s * e) = (e ^ 3) ^ 2 by field_simp,
      Real.sqrt_sq (by positivity : 0 ≤ e ^ 3)]
  field_simp

/-- Charging a lost step when it loses at least half its marked lengths. -/
theorem density {b x lost : ℝ} (hb : 0 < b) (hx : 0 < x)
    (h : lost * (b ^ 2 * x / 2) ≤ b ^ 3 * x ^ 2 / 8) :
    lost ≤ b*x/4 := by
  apply le_of_mul_le_mul_right _ (show 0 < b ^ 2 * x / 2 by positivity)
  linarith

#print axioms overlap
#print axioms rows
#print axioms balance
#print axioms density
end LinearOffsets

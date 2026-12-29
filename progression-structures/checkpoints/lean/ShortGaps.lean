import Mathlib.Tactic

/-! Some finite arguments from "Prescribing long blocks while shortening the gaps".
The entropy and norm estimates used as inputs are explicit hypotheses. -/
namespace ShortGaps

open Finset

theorem entropy_jump (h n : ℕ → ℝ) (J : ℕ)
    (ini : h 0 ≤ 2 * n 0)
    (last : n J - n 0 / 4 ≤ h J)
    (scale : 4 * n 0 ≤ n J) (pos : 0 < n 0) :
    ∃ j < J, (n (j+1) - n j) / 2 ≤ h (j+1) - h j := by
  by_contra! hbad
  have hall := sum_le_sum (s := range J)
    (fun j hj => (hbad j (mem_range.mp hj)).le)
  rw [sum_range_sub, ← sum_div, sum_range_sub] at hall
  linarith

theorem entropy_tail {s m high : ℝ} (hs : 0 < s)
    (hl : s / 5 ≤ m) (hu : m ≤ s / 10 + s * high + s / 100) :
    9 / 100 ≤ high := by
  apply le_of_mul_le_mul_left _ hs
  linarith

variable {α : Type*}

/-- The fine masses over the inverse arcs are compared with disjoint coarse masses. -/
theorem inverse_arcs (I : Finset α) (fine coarse : α → ℝ)
    (rate cap : ℝ) (hr : 0 ≤ rate)
    (h : ∀ i ∈ I, fine i ≤ rate * coarse i)
    (ht : ∑ i ∈ I, coarse i ≤ cap) :
    ∑ i ∈ I, fine i ≤ rate * cap := by
  exact (sum_le_sum h).trans (by rw [← mul_sum]; gcongr)

/-- Two bounds for the integral over a cell. -/
theorem cell_choice {p q cost star u v : ℝ}
    (hp : p ≤ u + star) (hq : q ≤ v + star)
    (hb : |p-q| ≤ cost) :
    p ≤ cost + star + min u v := by
  have h := (abs_le.mp hb).2
  have hc := (abs_nonneg _).trans hb
  rcases le_total u v with h' | h'
  · rw [min_eq_left h']
    linarith
  · rw [min_eq_right h']
    linarith

theorem threshold {δ b bad small : ℝ} (hd : 0 < δ)
    (hb : b ≤ δ/16) (hbad : bad ≤ δ^2/256)
    (h : δ/4 ≤ b + 2*Real.sqrt bad + Real.sqrt small) :
    δ^2/256 ≤ small := by
  have ht : Real.sqrt bad ≤ δ/16 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · linarith
  have hr : δ/16 ≤ Real.sqrt small := by linarith
  have hs : 0 ≤ small := by
    by_contra! hn
    rw [Real.sqrt_eq_zero_of_nonpos hn.le] at hr
    linarith
  nlinarith [Real.sq_sqrt hs]

/-- Count the clusters that supply a pair of selected endpoints. -/
theorem clusters (I : Finset α) (q : α → ℕ) (M : ℕ)
    (hq : ∀ i ∈ I, q i ≤ M) :
    ∑ i ∈ I, q i ≤ I.card + (I.filter (fun i => 2 ≤ q i)).card * M := by
  calc
    _ ≤ ∑ i ∈ I, (1 + if 2 ≤ q i then M else 0) := by
      apply sum_le_sum
      intro i hi
      specialize hq i hi
      split <;> omega
    _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp

theorem gap_length {t₁ t₂ W T i j : ℕ}
    (h1 : t₁ < i*W+T) (h2 : j*W ≤ t₂) (hij : i < j) :
    W-T ≤ t₂-t₁ := by
  have h : (i+1)*W ≤ j*W := Nat.mul_le_mul_right W hij
  rw [Nat.add_mul, one_mul] at h
  omega

/-- Error after subtracting two moving averages of heights.
All sums have already been divided by the height bound. -/
theorem height_error (p x : ℕ → ℝ) (a m L : ℕ)
    (hL : 0 < L)
    (hs : ∀ j < L, p (a+m+j)-p (a+j) = ∑ i ∈ range m, x (a+j+i))
    (cap : ∀ i < m, |∑ j ∈ range L, x (a+i+j)| ≤ 1) :
    |(p (a+m) - (∑ j ∈ range L, p (a+m+j))/L) -
      (p a - (∑ j ∈ range L, p (a+j))/L) - (p (a+m)-p a)| ≤
       (m : ℝ)/L := by
  have eq : (∑ j ∈ range L, p (a+m+j)) - (∑ j ∈ range L, p (a+j)) =
      ∑ i ∈ range m, ∑ j ∈ range L, x (a+i+j) := by
    rw [← sum_sub_distrib, sum_comm (s := range m)]
    apply sum_congr rfl
    intro j hj
    rw [hs j (mem_range.mp hj)]
    apply sum_congr rfl
    intro i _
    rw [Nat.add_right_comm]
  rw [show (p (a+m) - (∑ j ∈ range L, p (a+m+j))/L) -
      (p a - (∑ j ∈ range L, p (a+j))/L) - (p (a+m)-p a) =
      -(((∑ j ∈ range L, p (a+m+j)) - (∑ j ∈ range L, p (a+j)))/L) by ring,
      abs_neg, eq, abs_div, abs_of_pos (show 0 < (L : ℝ) by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_sum (s := range m) (fun i hi => cap i (mem_range.mp hi))

theorem high_low {y z u e gain : ℝ} (hy : y ≤ u-e) (hz : u+e ≤ z)
    (ha : |z-y-gain| ≤ e) : e ≤ gain := by
  linarith [(abs_le.mp ha).2]

#print axioms entropy_jump
#print axioms entropy_tail
#print axioms inverse_arcs
#print axioms cell_choice
#print axioms threshold
#print axioms clusters
#print axioms gap_length
#print axioms height_error
#print axioms high_low
end ShortGaps

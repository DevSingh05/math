import Mathlib.Tactic

/-! The finite group argument for a fixed schedule of unit moves. -/
namespace FixedMoves
open Finset Real

theorem changes (s : Finset ℕ) (x y w : ℕ → ℝ) :
    (∑ i ∈ s, ((1+w i)/2 * y i + (1-w i)/2 * x i)) -
    (∑ i ∈ s, ((1-w i)/2 * y i + (1+w i)/2 * x i)) =
      2 * ∑ i ∈ s, w i * ((y i - x i)/2) := by
  rw [← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem one_large (x y t : ℝ) (h : 2*t ≤ x-y) : t ≤ |x| ∨ t ≤ |y| := by
  by_contra! he
  linarith [le_abs_self x, neg_le_abs y]

theorem prefix_diff (f : ℕ → ℝ) (s d : ℕ) :
    (∑ j ∈ range (s+d), f j) - (∑ j ∈ range s, f j) =
       ∑ j ∈ range d, f (s+j) := by
  rw [sum_range_add]
  ring

theorem translate (a d s j : ℕ) (h : s*d ≤ a) :
    a-s*d+(s+j)*d = a+j*d := by
  rw [add_mul]
  omega

theorem split_gain (k t : ℝ) (hk : 0 < k) (ht : 0 ≤ t) :
    sqrt (k*t)/2 ≤ k * sqrt (t/(4*k)) := by
  have hp := Real.sq_sqrt (show 0 ≤ k*t by positivity)
  have hq := Real.sq_sqrt (show 0 ≤ t/(4*k) by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,mul_pow,hp,hq]
  field_simp
  norm_num

theorem paley (p t : ℝ) (ht : 0 < t)
    (cs : (t/2)^2 ≤ 3*t^2*p) : 1/12 ≤ p := by
  apply le_of_mul_le_mul_left _ (show 0 < t^2 by positivity)
  linarith

theorem average {I J : Type*} (s : Finset I) (t : Finset J)
    (f : I → J → ℕ) (ht : t.Nonempty)
    (h : ∀ i ∈ s, 1 ≤ ∑ j ∈ t, f i j) :
    ∃ j ∈ t, s.card ≤ t.card * ∑ i ∈ s, f i j := by
  by_contra! hn
  have h1 := sum_le_sum h
  have h2 := sum_lt_sum_of_nonempty ht hn
  rw [sum_const,smul_eq_mul, mul_one,sum_comm] at h1
  rw [← mul_sum,sum_const,smul_eq_mul] at h2
  exact (not_lt_of_ge (Nat.mul_le_mul_left t.card h1)) h2

end FixedMoves
#print axioms FixedMoves.changes
#print axioms FixedMoves.one_large
#print axioms FixedMoves.prefix_diff
#print axioms FixedMoves.translate
#print axioms FixedMoves.split_gain
#print axioms FixedMoves.paley
#print axioms FixedMoves.average

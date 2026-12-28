import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Extreme
open Finset

/-- The weighted sum at a cut, with the index starting at zero. -/
def weighted (g : ℕ → ℤ) (q n : ℕ) : ℤ :=
  ∑ j ∈ range q, (j : ℤ) * g (n + j)

def total (g : ℕ → ℤ) (q n : ℕ) : ℤ :=
  ∑ j ∈ range q, g (n + j)

/-- Shifting the cut uses the same entries in the two sums. -/
theorem total_step (g : ℕ → ℤ) (q n : ℕ) :
    total g q (n+1) - total g q n = g (n+q) - g n := by
  have h := sum_range_succ' (fun j => g (n+j)) q
  rw [sum_range_succ, Nat.add_zero] at h
  unfold total
  simp only [Nat.add_assoc, Nat.add_comm 1]
  linarith

theorem weighted_step (g : ℕ → ℤ) (q n : ℕ) :
    weighted g q (n+1) - weighted g q n =
      (q : ℤ) * g (n+q) - total g q (n+1) := by
  have h := sum_range_succ' (fun j => (j : ℤ) * g (n+j)) q
  rw [sum_range_succ] at h
  simp only [Nat.cast_add, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero,
    add_mul, one_mul, sum_add_distrib] at h
  unfold total weighted
  simp only [Nat.add_assoc, Nat.add_comm 1]
  linarith

theorem constant_shift (g h : ℕ → ℤ) (q : ℕ)
    (hf : ∀ n, g (n+q) - g n = h (n+1) - h n) :
    ∀ n, total g q n - h n = total g q 0 - h 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => linarith [total_step g q n, hf n]

/-- The left side is the error in the proposed area identity. -/
theorem area_step (g h : ℕ → ℤ) (q : ℕ)
    (hf : ∀ n, g (n+q) - g n = h (n+1) - h n) (n : ℕ) :
    (q : ℤ) ∣ weighted g q (n+1) - weighted g q n +
      (h (n+1) + (total g q 0 - h 0)) := by
  refine ⟨g (n+q), ?_⟩
  linarith [weighted_step g q n, constant_shift g h q hf (n+1)]

theorem area_path (q c : ℤ) (s h : ℕ → ℤ)
    (hf : ∀ n, q ∣ s (n+1) - s n + (h (n+1) + c)) (m : ℕ) :
    q ∣ s m - s 0 + ((∑ i ∈ range m, h (i+1)) + (m : ℤ) * c) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have hs := dvd_add ih (hf m)
    rcases hs with ⟨v, hv⟩
    exact ⟨v, by linarith⟩

theorem area_loop (q c : ℤ) (s h : ℕ → ℤ)
    (hf : ∀ n, q ∣ s (n+1) - s n + (h (n+1) + c)) (m : ℕ)
    (hr : q ∣ s m - s 0) :
    q ∣ (∑ i ∈ range m, h (i+1)) + (m : ℤ) * c := by
  have hs := dvd_sub (area_path q c s h hf m) hr
  rcases hs with ⟨v, hv⟩
  exact ⟨v, by linarith⟩

/-- Two loops can have different duration and initial vertex. -/
theorem determinant {q c m n A B : ℤ}
    (ha : q ∣ A + m*c) (hb : q ∣ B + n*c) : q ∣ n*A - m*B := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  refine ⟨n*a - m*b, ?_⟩
  calc
    _ = n*(A+m*c) - m*(B+n*c) := by ring
    _ = _ := by rw [ha,hb]; ring

theorem short_loops {L D R m n A B : ℤ}
    (hd : L ∣ n*A - m*B) (hm : |m| ≤ R) (hn : |n| ≤ R)
    (ha : |A| ≤ D*R) (hb : |B| ≤ D*R) (hs : 2*D*R^2 < L) :
    n*A = m*B := by
  have hR := (abs_nonneg m).trans hm
  have hh : |n*A - m*B| < L := by
    apply lt_of_le_of_lt (abs_sub _ _)
    rw [abs_mul, abs_mul]
    have h₁ := mul_le_mul hn ha (abs_nonneg _) hR
    have h₂ := mul_le_mul hm hb (abs_nonneg _) hR
    linarith
  have hz : n*A - m*B = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
    rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs]
    exact lt_of_lt_of_le hh (le_abs_self _)
  exact sub_eq_zero.mp hz

/-- Concatenating two chosen paths with the same route back to the base. -/
theorem path_difference {m n A B j k C F a b : ℤ}
    (h₁ : b * (A + C + F) = a * (m + j + k))
    (h₂ : b * (B + F) = a * (n + k)) :
    b * C - a * j = (b * B - a * n) - (b * A - a * m) := by
  linarith

end Extreme

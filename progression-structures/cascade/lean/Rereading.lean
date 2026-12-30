import Mathlib.Tactic

/-! Finite identities for a clock reading a prescribed sign sequence. -/
namespace Rereading
open Finset

/-- The parity of the valuation of the positive integer n+1, indexed from zero. -/
def digit (n : ℕ) : ℤ :=
  if n % 2 = 0 then 0 else 1 - digit (n / 2)
termination_by n
decreasing_by omega

theorem even_digit (m : ℕ) : digit (2*m) = 0 := by
  rw [digit]
  simp

theorem odd_digit (m : ℕ) : digit (2*m+1) = 1 - digit m := by
  rw [digit, if_neg (by omega), show (2*m+1)/2 = m by omega]

theorem bits (m : ℕ) : digit m = 0 ∨ digit m = 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [digit]
    split
    · exact Or.inl rfl
    · rcases ih (m/2) (by omega) with h|h <;> simp [h]

theorem adjacent (m : ℕ) : digit m + digit (m+1) = 1 - digit (m/2) := by
  by_cases h : m % 2 = 0
  · nth_rw 1 2 [show m = 2*(m/2) by omega]
    rw [even_digit, odd_digit, zero_add]
  · nth_rw 1 2 [show m = 2*(m/2)+1 by omega]
    rw [odd_digit, show 2*(m/2)+1+1 = 2*(m/2+1) by omega, even_digit, add_zero]

theorem pairs (m n : ℕ) :
    (∑ i ∈ range (2*n), digit (m+i)) = (n:ℤ) - ∑ i ∈ range n, digit (m/2+i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    rw [← Nat.add_assoc, add_assoc, adjacent, show (m+2*n)/2 = m/2+n by omega]
    push_cast
    ring

def base : ℕ → ℤ
| 0 => 0
| j + 1 => 2^j - base j

theorem block (m j : ℕ) :
    (∑ i ∈ range (2^j), digit (m+i)) =
        base j + (-1:ℤ)^j * digit (m / 2^j) := by
  induction j generalizing m with
  | zero => simp [base]
  | succ j ih =>
    rw [pow_succ' (2:ℕ), pairs, ih, Nat.div_div_eq_div_mul, base, pow_succ]
    push_cast
    ring

theorem clock_sum (m j : ℕ) :
    (∑ i ∈ range (2^j), (1 + digit (m+i))) =
        (2:ℤ)^j + base j + (-1:ℤ)^j * digit (m / 2^j) := by
  rw [sum_add_distrib, block, sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

theorem separated (a b z : ℂ) (ha : ‖a‖ = 1) :
    ‖z - 1‖ ≤ ‖a*z-b‖ + ‖a-b‖ := by
  have hh := norm_add_le (a*z - b) (b - a)
  rw [sub_add_sub_cancel] at hh
  rw [norm_sub_rev b a, ← mul_sub_one, norm_mul, ha, one_mul] at hh
  exact hh

/-- Error on two clock atoms cannot both vanish for a nontrivial frequency. -/
theorem two_atoms (u v p q δ E : ℝ) (hδ : 0 ≤ δ) (hp : δ ≤ p) (hq : δ ≤ q)
    (h : p*u^2 + q*v^2 ≤ E) : δ*(u+v)^2 ≤ 2*E := by
  nlinarith only [h, mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg u),
    mul_nonneg (sub_nonneg.mpr hq) (sq_nonneg v), mul_nonneg hδ (sq_nonneg (u-v))]

theorem clock_prefix (k : ℕ → ℕ) (m n : ℕ) (h : m ≤ n)
    (hk : ∀ i, 1 ≤ k i) :
    m + ∑ i ∈ range (n-m), k i ≤ ∑ i ∈ range n, k i := by
  have split : n = n-m+m := by omega
  have sumle : m ≤ ∑ i ∈ range m, k (n-m+i) := by
    simpa using (sum_le_sum (s := range m) (f := fun _ => 1)
      (g := fun i => k (n-m+i)) (fun i _ => hk _))
  conv_rhs => rw [split, sum_range_add]
  omega

#print axioms bits
#print axioms clock_sum
#print axioms separated
#print axioms two_atoms
#print axioms clock_prefix
end Rereading

namespace Rereading
open Finset

theorem base_closed (j : ℕ) : 3 * base j = 2^j - (-1:ℤ)^j := by
  induction j with
  | zero => simp [base]
  | succ j ih =>
    rw [base,pow_succ,pow_succ]
    linarith

theorem many_blocks (m j r : ℕ) :
    (∑ i ∈ range (r*2^j), digit (m+i)) =
    (r:ℤ)*base j + (-1:ℤ)^j * ∑ i ∈ range r, digit (m / 2^j+i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul,sum_range_add,ih]
    have hr : (m+r*2^j)/2^j = m/2^j + r := by
      rw [Nat.mul_comm r, Nat.add_mul_div_left _ _ (by positivity)]
    simp_rw [← Nat.add_assoc m (r*2^j)]
    rw [block, hr, sum_range_succ]
    push_cast
    ring

/-- Unfolding the tower visits each input index exactly once, even with zero speeds. -/
theorem unfold_input (k : ℕ → ℕ) (F : ℕ → ℂ) (N : ℕ) :
    (∑ n ∈ range N, ∑ l ∈ range (k n), F ((∑ j ∈ range n, k j)+l)) =
    ∑ m ∈ range (∑ n ∈ range N, k n), F m := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,ih, sum_range_succ (f:=k), sum_range_add]

/-- A nontrivial intermediate power occurs in the limit polynomial for every r ≥ 2. -/
theorem intermediate (u r : ℕ) :
    0 < ∑ i ∈ range (r+2), digit (4*u+i) ∧
       (∑ i ∈ range (r+2), digit (4*u+i)) < (r:ℤ)+2 := by
  have l : 0 ≤ ∑ i ∈ range r, digit (4*u+(2+i)) := by
    refine sum_nonneg (fun i _ => ?_)
    rcases bits (4*u+(2+i)) with h|h <;> omega
  have h : ∑ i ∈ range r, digit (4*u+(2+i)) ≤ ∑ _ ∈ range r, (1:ℤ) := by
    refine sum_le_sum (fun i _ => ?_)
    rcases bits (4*u+(2+i)) with h|h <;> omega
  simp at h
  have pair : (∑ i ∈ range 2, digit (4*u+i)) = 1 := by
    rw [sum_range_succ,sum_range_succ]
    simp only [range_zero, sum_empty, zero_add, Nat.add_zero]
    rw [adjacent, show 4*u / 2 = 2*u by omega, even_digit]
    ring
  rw [Nat.add_comm r 2, sum_range_add, pair]
  omega

#print axioms base_closed
#print axioms many_blocks
#print axioms unfold_input
#print axioms intermediate
end Rereading

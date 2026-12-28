import Mathlib.Tactic
import Mathlib.Data.Nat.Log

/-!
Changing the growth multiplier. A prime valuation which is nondecreasing
can more than double across a fixed forward lag at few indices.
-/
namespace ChangingScales
open Finset

theorem growth (v : ℕ → ℕ) (n k : ℕ) (h : 2*v n < v (n+k)) :
    Nat.log 2 (1+v n) + 1 ≤ Nat.log 2 (1+v (n+k)) := by
  rw [← Nat.log_mul_base (by decide : 1 < 2) (by omega : 1+v n ≠ 0)]
  apply Nat.log_mono_right
  omega

theorem bad_count (v : ℕ → ℕ) (hv : Monotone v) (N k : ℕ) :
    ((range N).filter (fun n => 2*v n < v (n+k))).card ≤ k * Nat.log 2 (1+v (N+k)) := by
  let g := fun i => Nat.log 2 (1+v i)
  have hm : Monotone g := by
    intro i j hij
    exact Nat.log_mono_right (Nat.add_le_add_left (hv hij) 1)
  have hp (n : ℕ) : g n + (if 2*v n < v (n+k) then 1 else 0) ≤ g (n+k) := by
    split
    next h => exact growth v n k h
    next => simpa using hm (show n ≤ n+k by omega)
  have hs := sum_le_sum (s:=range N) (fun i _ => hp i)
  rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one] at hs
  have he : (∑ i ∈ range k, g i) + (∑ i ∈ range N, g (i+k)) =
      (∑ i ∈ range N, g i) + (∑ i ∈ range k, g (N+i)) := by
    simp_rw [Nat.add_comm _ k]
    rw [← sum_range_add, ← sum_range_add, Nat.add_comm k N]
  have hu : (∑ i ∈ range k, g (N+i)) ≤ k*g (N+k) := by
    calc
     _ ≤ ∑ _i ∈ range k, g (N+k) := by
       apply sum_le_sum
       intro i hi
       exact hm (Nat.add_le_add_left (mem_range.mp hi).le N)
     _ = _ := by simp
  change _ ≤ k*g (N+k)
  omega

theorem ratio {q r b : ℕ} (hr : 0 < r)
    (h : b*r=q^2) (k : ℕ) (hg : 2^k*q ≤ r) :
    4^k*b ≤ r := by
  apply le_of_mul_le_mul_right _ hr
  rw [mul_assoc,h]
  have hm := Nat.pow_le_pow_left hg 2
  rw [mul_pow, ← pow_mul, Nat.mul_comm k 2, pow_mul] at hm
  simpa [sq] using hm

end ChangingScales

#print axioms ChangingScales.growth
#print axioms ChangingScales.bad_count
#print axioms ChangingScales.ratio

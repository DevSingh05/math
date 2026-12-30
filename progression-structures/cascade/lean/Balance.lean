import Mathlib.Tactic

/-! The three-rate example and the exact two-rate obstruction.
The telescoping argument works for any additive group of coefficients. -/
namespace Balances
open Finset
section Repayment
variable {V : Type*} [AddCommGroup V]

def band (f : ℕ → V) (n : ℕ) := ∑ j ∈ Ico n (2*n), f j

theorem split_band (f : ℕ → V) (n : ℕ) :
    band f n + ∑ j ∈ range n, f j = ∑ j ∈ range (2*n), f j := by
  rw [band,add_comm]
  exact sum_range_add_sum_Ico f (by omega)

theorem exact_repayment (f : ℕ → V) (n : ℕ) :
    band f (n+1) - band f n = f (2*n) + f (2*n+1) - f n := by
  have a := split_band f (n+1)
  rw [show 2*(n+1) = 2*n+1+1 by omega, sum_range_succ, sum_range_succ,
      sum_range_succ] at a
  have b := split_band f n
  linear_combination (norm := abel) a - b

theorem mesh (n j : ℕ) (hj : j ∈ Ico n (2*n)) : (2:ℕ)^n ∣ 2^j :=
  pow_dvd_pow 2 (mem_Ico.mp hj).1

theorem sources (n : ℕ) : (2:ℕ)^(2*n) = 4^n ∧ (2:ℕ)^(2*n+1) = 2*4^n := by
  rw [pow_succ,pow_mul]
  norm_num [mul_comm]
end Repayment

def lengths (n : ℕ) : Fin 4 → ℤ :=
  let e := 3 * 72^n
  let v := 24^n
  let w := 12^n
  ![e+v+w,e+v-w,e-v+w,e-v-w]
def N : Matrix (Fin 4) (Fin 4) ℤ :=
  !![27,21,15,9;21,27,9,15;15,9,27,21;9,15,21,27]

theorem first : lengths 0 = ![5,3,3,1] := by decide

theorem evolve (n : ℕ) : N.mulVec (lengths n) = lengths (n+1) := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, N, lengths, pow_succ] <;> ring

theorem actual (n : ℕ) : (N^n).mulVec ![5,3,3,1] = lengths n := by
  induction n with
  | zero => rw [pow_zero,Matrix.one_mulVec,first]
  | succ n ih => rw [pow_succ',← Matrix.mulVec_mulVec,ih,evolve]

theorem relation : (72:ℕ)*24=12^3 := by decide

theorem split (n : ℕ) : (72:ℤ)^n-24^n = 2^(3*n)*(9^n-3^n) := by
  rw [pow_mul,mul_sub,← mul_pow,← mul_pow]
  norm_num

theorem valuation_test (n : ℕ) (hn : Odd n) : ¬ (4:ℤ) ∣ 9^n-3^n := by
  obtain ⟨m,rfl⟩ := hn
  intro h
  have hv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr (by exact h)
  push_cast at hv
  rw [pow_succ,pow_mul,pow_succ,pow_mul] at hv
  have he : (9:ZMod 4)^2 = 1 ∧ (3:ZMod 4)^2 = 1 := by decide
  rw [he.1,he.2,one_pow,one_mul,one_mul] at hv
  exact (by decide : (9:ZMod 4) - 3 ≠ 0) hv

#print axioms split_band
#print axioms exact_repayment
#print axioms mesh
#print axioms sources
#print axioms first
#print axioms evolve
#print axioms actual
#print axioms relation
#print axioms split
#print axioms valuation_test
end Balances

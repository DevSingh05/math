import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/- The path inequality for the third edition of the 35142 paper.
Lean 4.34.1 with Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.
The finite graph, its injection and the computer certificate are separate. -/
namespace CoverGrowth

theorem comparison :
    (12260699:ℚ)/1000000 - 195/16 = 73199/1000000 ∧
    (12260699:ℚ)/1000000 - 47/4 = 510699/1000000 ∧
    (12260699:ℚ)/1000000 - 11505368929169/1000000000000 =
      755330070831/1000000000000 := by
  norm_num

theorem productLimits :
    (120:ℕ)*10^30*1000000 < 2^128 ∧
    (12260699:ℕ)*10^30 < 2^128 := by
  decide +kernel

#print axioms productLimits

variable {ι : Type} [Fintype ι]

def paths (A : ι → ι → ℚ) : ℕ → ι → ℚ
  | 0, _ => 1
  | n+1, i => ∑ j, A i j * paths A n j

theorem lower (A : ι → ι → ℚ) (v : ι → ℚ) (M : ℚ)
    (hA : ∀ i j, 0 ≤ A i j) (hM : ∀ i, v i ≤ M)
    (hv : ∀ i, 12260699/1000000 * v i ≤ ∑ j, A i j * v j)
    (n : ℕ) (i : ι) : (12260699/1000000)^n * v i ≤ M * paths A n i := by
  induction n generalizing i with
  | zero => simpa [paths] using hM i
  | succ n ih =>
    have h : (0:ℚ) ≤ (12260699/1000000)^n := pow_nonneg (by norm_num) _
    calc
      (12260699/1000000)^(n+1) * v i = (12260699/1000000)^n * (12260699/1000000 * v i) := by rw [pow_succ, mul_assoc]
      _ ≤ (12260699/1000000)^n * ∑ j, A i j * v j := mul_le_mul_of_nonneg_left (hv i) h
      _ = ∑ j, A i j * ((12260699/1000000)^n * v j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
      _ ≤ ∑ j, A i j * (M * paths A n j) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (hA i j)
      _ = M * paths A (n+1) i := by
        rw [paths, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem uniformBound (A : ι → ι → ℚ) (v : ι → ℚ) (M : ℚ)
    (hA : ∀ i j, 0 ≤ A i j) (hM : ∀ i, v i ≤ M)
    (hv : ∀ i, 12260699/1000000 * v i ≤ ∑ j, A i j * v j)
    (i : ι) (hi : 0 < v i) :
    ∃ c : ℚ, 0 < c ∧ ∀ n : ℕ, c ≤ (1000000/12260699)^n * paths A n i := by
  have hm := lt_of_lt_of_le hi (hM i)
  refine ⟨v i / M, div_pos hi hm, fun n => ?_⟩
  apply (div_le_iff₀ hm).mpr
  have step := mul_le_mul_of_nonneg_left (lower A v M hA hM hv n i)
    (pow_nonneg (show (0:ℚ) ≤ 1000000/12260699 by norm_num) n)
  rw [← mul_assoc, ← mul_pow, show (1000000:ℚ)/12260699 * (12260699/1000000) = 1 by norm_num,
    one_pow, one_mul, mul_comm M, ← mul_assoc] at step
  exact step

#print axioms comparison
#print axioms lower
#print axioms uniformBound
end CoverGrowth

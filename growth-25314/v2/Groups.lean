import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/- Formal part of the weighted prefix argument.
Lean 4.34.1 with Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.
The finite graph, its injection and the computer certificate are separate. -/
namespace GroupGrowth

-- Rows have fixed j = 1 through 7. Columns have N = 1 through 11.
-- The counts are input data. Their enumeration is outside this proof.
def counts : List (List ℕ) :=
  [[1, 2, 6, 24, 119, 694, 4578, 33184, 258757, 2136978, 18478134],
   [0, 2, 11, 58, 328, 2020, 13491, 96830, 739567, 5956118, 50173741],
   [0, 0, 5, 48, 363, 2618, 19021, 141994, 1096744, 8777634, 72714031],
   [0, 0, 0, 14, 196, 1940, 17038, 143168, 1189629, 9935132, 84092606],
   [0, 0, 0, 0, 42, 780, 9570, 99250, 949510, 8731178, 78896436],
   [0, 0, 0, 0, 0, 132, 3069, 45012, 538978, 5793850, 58572163],
   [0, 0, 0, 0, 0, 0, 429, 12012, 205205, 2788422, 33310277]]

def floorWeight (row : List ℕ) : ℕ :=
  (1000000 * (((List.range 11).map fun i =>
    row[i]! * 50^(i+1) * 583^(10-i)).sum)) / 583^11

set_option maxRecDepth 4096 in
theorem completion :
    counts.map floorWeight = [106784,28263,10140,4107,1694,657,222] := by
  decide +kernel

theorem comparison :
    (583:ℚ)/50 - 45/4 = 41/100 ∧
    (583:ℚ)/50 - 687893907563/62500000000 = 40856092437/62500000000 := by
  norm_num

variable {ι : Type} [Fintype ι]

def paths (A : ι → ι → ℚ) : ℕ → ι → ℚ
  | 0, _ => 1
  | n+1, i => ∑ j, A i j * paths A n j

theorem lower (A : ι → ι → ℚ) (v : ι → ℚ) (M : ℚ)
    (hA : ∀ i j, 0 ≤ A i j) (hM : ∀ i, v i ≤ M)
    (hv : ∀ i, 583/50 * v i ≤ ∑ j, A i j * v j)
    (n : ℕ) (i : ι) : (583/50)^n * v i ≤ M * paths A n i := by
  induction n generalizing i with
  | zero => simpa [paths] using hM i
  | succ n ih =>
    have h : (0:ℚ) ≤ (583/50)^n := pow_nonneg (by norm_num) _
    calc
      (583/50)^(n+1) * v i = (583/50)^n * (583/50 * v i) := by rw [pow_succ, mul_assoc]
      _ ≤ (583/50)^n * ∑ j, A i j * v j := mul_le_mul_of_nonneg_left (hv i) h
      _ = ∑ j, A i j * ((583/50)^n * v j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
      _ ≤ ∑ j, A i j * (M * paths A n j) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (hA i j)
      _ = M * paths A (n+1) i := by
        rw [paths, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem uniformBound (A : ι → ι → ℚ) (v : ι → ℚ) (M : ℚ)
    (hA : ∀ i j, 0 ≤ A i j) (hM : ∀ i, v i ≤ M)
    (hv : ∀ i, 583/50 * v i ≤ ∑ j, A i j * v j)
    (i : ι) (hi : 0 < v i) :
    ∃ c : ℚ, 0 < c ∧ ∀ n : ℕ, c ≤ (50/583)^n * paths A n i := by
  have hm := lt_of_lt_of_le hi (hM i)
  refine ⟨v i / M, div_pos hi hm, fun n => ?_⟩
  apply (div_le_iff₀ hm).mpr
  have step := mul_le_mul_of_nonneg_left (lower A v M hA hM hv n i)
    (pow_nonneg (show (0:ℚ) ≤ 50/583 by norm_num) n)
  rw [← mul_assoc, ← mul_pow, show (50:ℚ)/583 * (583/50) = 1 by norm_num,
    one_pow, one_mul, mul_comm M, ← mul_assoc] at step
  exact step

#print axioms completion
#print axioms comparison
#print axioms lower
#print axioms uniformBound
end GroupGrowth

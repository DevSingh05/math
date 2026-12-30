import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- Exact coefficient calculation for Proposition 2.
   The translation from permutations to polynomials is proved in the paper.
   Lean 4.34.1, Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.
   Run lake env lean Ranks.lean in the indicated Mathlib checkout. -/
namespace IntervalRanks
open Polynomial

noncomputable def E (n : ℕ) : ℤ[X] :=
  match n with
  | 0 => 1
  | k + 1 => E k + X ^ (k + 1)

noncomputable def block (k : ℕ) : ℤ[X] := X^(k+1) + X^2 * E k

noncomputable def prefixWord : ℕ → ℤ[X]
  | 0 => E 2
  | k + 1 => E 1 + block 1 * prefixWord k

noncomputable def ranks : ℤ[X] :=
  prefixWord 7 - 1 + (E 6 + block 6 * E 7 - X^15) *
    (1 + X)^6 * (1 + 5*X + X^2)

set_option maxHeartbeats 4000000 in
theorem expansion : ranks =
    C 1 * X^0 +
    C 13 * X^1 +
    C 61 * X^2 +
    C 175 * X^3 +
    C 365 * X^4 +
    C 628 * X^5 +
    C 968 * X^6 +
    C 1377 * X^7 +
    C 1827 * X^8 +
    C 2294 * X^9 +
    C 2763 * X^10 +
    C 3196 * X^11 +
    C 3516 * X^12 +
    C 3660 * X^13 +
    C 3662 * X^14 +
    C 3659 * X^15 +
    C 3685 * X^16 +
    C 3441 * X^17 +
    C 2622 * X^18 +
    C 1473 * X^19 +
    C 565 * X^20 +
    C 136 * X^21 +
    C 18 * X^22 +
    C 1 * X^23 := by
  simp only [ranks, prefixWord, block, E, map_ofNat, map_one]
  ring

set_option maxHeartbeats 2000000 in
theorem threeRanks :
    ranks.coeff 14 = 3662 ∧ ranks.coeff 15 = 3659 ∧ ranks.coeff 16 = 3685 := by
  rw [expansion]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow]
  norm_num

theorem strictDip :
    ranks.coeff 15 < ranks.coeff 14 ∧ ranks.coeff 15 < ranks.coeff 16 := by
  rw [threeRanks.1, threeRanks.2.1, threeRanks.2.2]
  decide

#print axioms expansion
#print axioms threeRanks
#print axioms strictDip
end IntervalRanks

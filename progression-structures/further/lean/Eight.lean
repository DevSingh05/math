import Mathlib.Data.Nat.Basic
import Mathlib.Data.Int.Basic

/-! Finite arguments in the quotient at zero. -/
namespace Eight

/-- Subtracting the new first length reverses the exponent error. -/
theorem reverse_error (a b E E' : ℕ) (step : E' + E = a+4*b) :
    (E' : ℤ) - 4*b = -((E:ℤ)-a) := by
  omega

/-- An error of fixed absolute value divisible by unbounded positive
integers is zero. -/
theorem error_zero (a E q : ℕ → ℕ)
    (step : ∀ i, (E (i+1):ℤ) - a (i+1) = -((E i:ℤ)-a i))
    (div : ∀ i, q i ∣ ((E i:ℤ)-a i).natAbs)
    (large : ∀ n, ∃ i, n < q i) : E 0 = a 0 := by
  have same (i : ℕ) : ((E i : ℤ)-a i).natAbs = ((E 0 : ℤ)-a 0).natAbs := by
    induction i with
    | zero => rfl
    | succ i ih => rw [step,Int.natAbs_neg,ih]
  obtain ⟨i,hi⟩ := large (((E 0 : ℤ)-a 0).natAbs)
  have hd := div i
  rw [same i] at hd
  by_contra h
  have hp : 0 < ((E 0 : ℤ)-a 0).natAbs := by omega
  exact Nat.not_le_of_gt hi (Nat.le_of_dvd hp hd)

/-- Earlier exponents cannot reach the critical coefficient, even
after shifting by any exponent in the short denominator. -/
theorem gap (a b h i : ℕ) (lower : b < 2*a) (upper : 3*a < 2*b)
    (bound : i + a < b) :
    2*a+i < 2*b+h ∧ (2*b-a)+i < 2*b+h ∧ a+b < 2*b+h := by
  omega

/-- All terms omitted in the reciprocal expansion have higher order. -/
theorem tail (a b : ℕ) (lower : b < 2*a) (upper : 3*a < 2*b) :
    2*b < 2*a+b ∧ 2*b < 3*b-a ∧ 2*b < 2*(2*b-a) ∧ 2*a < 2*b-a := by
  omega

#print axioms reverse_error
#print axioms error_zero
#print axioms gap
#print axioms tail
end Eight

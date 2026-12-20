import Mathlib

/-! Identities and valuation comparisons used in the exponent-nine argument. -/
namespace Ninth
variable {K : Type*} [Field K]

theorem fold (x a : K) :
    let u := x*(1-x)
    x^9+(1-x)^9+a^9 = 9*u^4-30*u^3+27*u^2-9*u+1+a^9 := by
  dsimp only
  ring

theorem to_picard (u a : K) (h : 9*u^4-30*u^3+27*u^2-9*u+1+a^9 = 0)
    (ha : a ≠ 0) :
    let X := a^3/(3*u-1)
    let Y := -a*u/(3*u-1)
    3*u-1 ≠ 0 ∧ 3*Y^3 = X^4-X := by
  have he : a^9 = (3*u-1)^3-3*u^3*(3*u-1) := by linear_combination h
  have hn : 3*u-1 ≠ 0 := by
    intro hz
    rw [hz] at he
    apply pow_ne_zero 9 ha
    simpa using he
  dsimp only
  refine ⟨hn, ?_⟩
  generalize ht : 3*u-1 = t at hn he ⊢
  field_simp [hn]
  linear_combination -he

theorem divisor_factor (X : K) :
    (X^4-X)*(X+3)^3-3*(2*(X+1))^3 =
    (X^3+6*X^2+9*X+8)*(X^4+3*X^3-9*X-3) := by ring

theorem divisor_ordinate (X : K) (h : X^3+6*X^2+9*X+8 = 0) (hn : X+3 ≠ 0) :
    let Y := 2*(X+1)/(X+3)
    Y^3-6*Y^2+6*Y-4 = 0 := by
  dsimp only
  generalize ht : X+3 = t at hn ⊢
  field_simp [hn]
  rw [← ht]
  linear_combination -8*h

theorem direction_gap (w b : ℚ) (hw : 1/2 ≤ w) (hb : b ≤ 2*w) :
    1 < 5*w-b := by linarith

#print axioms fold
#print axioms to_picard
#print axioms divisor_factor
#print axioms divisor_ordinate
#print axioms direction_gap
end Ninth

import Mathlib.Tactic

namespace Bridge
open Finset

theorem geom (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) (n : ℕ) :
    (n+1:ℕ)*(1-x)*x^n ≤ 1 := by
  have h : (n+1:ℕ)*(1-x)*x^n ≤ 1 - x^(n+1) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      push_cast at *
      have he := mul_le_mul_of_nonneg_left ih hx
      have hp : x^(n+1) ≤ 1 := pow_le_one₀ hx hu
      rw [pow_succ _ (n+1),pow_succ _ n]
      rw [pow_succ] at he hp
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hp)]
  exact h.trans (sub_le_self _ (pow_nonneg hx _))

theorem cross (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) (j : ℕ) (hj : 16 ≤ j) :
    2*((j:ℝ)-1)*(1-x)*x^(j-2) ≤ 6*x^(j/2) := by
  let a := j-2-j/2
  have h : j-2 = a+j/2 := by unfold a; omega
  have h₁ : 2*(j-1) ≤ 6*(a+1) := by unfold a; omega
  have hr : 2*((j:ℝ)-1) ≤ 6*((a+1:ℕ):ℝ) := by
    have := (Nat.cast_le (α:=ℝ)).mpr h₁
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one, Nat.cast_ofNat,
        Nat.cast_mul, Nat.cast_ofNat] at this
    exact this
  have hh : 2*((j:ℝ)-1)*(1-x)*x^a ≤ 6 := by
    have he := mul_le_mul_of_nonneg_right hr (mul_nonneg (sub_nonneg.mpr hu) (pow_nonneg hx a))
    linarith only [he,geom x hx hu a]
  rw [h,pow_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (pow_nonneg hx _)


theorem negative {x m a b : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (hm : 0 ≤ m)
    (ha : |a| ≤ m) (hb : b^2 ≤ 2*m*(1-x)) (j : ℕ) (hj : 16 ≤ j) :
    j*a*(-x)^(j-1) - j*((j:ℝ)-1)*b^2*(-x)^(j-2) ≤ 7*j*m*x^(j/2) := by
  have h₁ : a * (-x)^(j-1) ≤ m*x^(j/2) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_pow,abs_neg,abs_of_nonneg hx]
    exact mul_le_mul ha (pow_le_pow_of_le_one hx hu (by omega)) (pow_nonneg hx _) hm
  have h₂ : -((j:ℝ)-1)*b^2*(-x)^(j-2) ≤ 6*m*x^(j/2) := by
    have hz : 0 ≤ (j:ℝ)-1 := by exact sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ j by omega))
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg hz,abs_of_nonneg (sq_nonneg b),
      abs_pow,abs_neg,abs_of_nonneg hx]
    have h := mul_le_mul_of_nonneg_left hb (mul_nonneg hz (pow_nonneg hx (j-2)))
    linarith only [h,mul_le_mul_of_nonneg_left (cross x hx hu j hj) hm]
  have hz : (0:ℝ) ≤ j := by positivity
  linarith only [mul_le_mul_of_nonneg_left h₁ hz,mul_le_mul_of_nonneg_left h₂ hz]

theorem return_estimate {D pos neg diag crossing budget : ℝ}
    (hab : |D - pos| ≤ neg) (hz : 1 ≤ pos) (hn : neg ≤ 1/16)
    (hc : 0 ≤ budget)
    (hd : diag ≤ budget*(2*pos + 1/16))
    (he : crossing ≤ 7*budget*neg) :
    1/2 ≤ D ∧ diag+crossing ≤ 16*budget*D := by
  rw [abs_le] at hab
  have hD : (15:ℝ)/16 ≤ D := by linarith
  constructor
  · linarith
  · have h : 2*pos + 1/16 + 7*neg ≤ 16*D := by linarith
    linarith only [hd,he,mul_le_mul_of_nonneg_left h hc]

end Bridge

#print axioms Bridge.geom
#print axioms Bridge.cross
#print axioms Bridge.negative
#print axioms Bridge.return_estimate

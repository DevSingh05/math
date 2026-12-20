import Mathlib

/-! Integer and real inequalities for the one-lighter-label spacing bound.
The combinatorial reduction to these hypotheses is in Spacing.md. -/
namespace OneLighter

theorem run_elimination (k f B M : ℤ) (hk : 4 ≤ k) (hf : f ≠ 0)
    (hD : |k*(k-1)*f+2*B| ≤ 2*M)
    (hH : |k*B+(k-1)*f| ≤ M) :
    (k-1)*(k-2) ≤ 2*M + 2 := by
  let d := k*(k-1)*f+2*B
  let h := k*B+(k-1)*f
  let q := k*k*(k-1)-2*(k-1)
  have he : q*f = k*d-2*h := by unfold q d h; ring
  have hq : (k+1)*((k-1)*(k-2)-2) ≤ q := by
    unfold q
    nlinarith
  have hp : 0 < k+1 := by linarith
  have hpos : 0 ≤ q := le_trans (mul_nonneg hp.le (by nlinarith)) hq
  have step : q ≤ (k+1)*(2*M) := by
    calc
      q ≤ q*|f| := le_mul_of_one_le_right hpos (by
        have hh : (0 : ℤ) < |f| := abs_pos.mpr hf
        omega)
      _ = |q*f| := by rw [abs_mul,abs_of_nonneg hpos]
      _ = |k*d-2*h| := by rw [he]
      _ ≤ |k*d|+|2*h| := abs_sub _ _
      _ ≤ (k+1)*(2*M) := by
        rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ k by omega),
          abs_of_nonneg (show (0:ℤ) ≤ 2 by decide)]
        have hd : |d| ≤ 2*M := hD
        have hh : |h| ≤ M := hH
        nlinarith
  have := le_of_mul_le_mul_left (hq.trans step) hp
  linarith

theorem early_failure (k B : ℤ) (hk : 4 ≤ k)
    (h2 : (k-1)*(k-2) + 2 + 2*B ≤ 2)
    (h3 : 2-k-(k-1)*B ≤ 1) : False := by
  have hb : B ≤ -3 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hb (by omega : 0 ≤ k-1)]

theorem only_four (k : ℤ) (hk : 4 ≤ k) (h : (k-2)*(k-3) ≤ 2) :
    k = 4 := by
  by_contra he
  have : 5 ≤ k := by omega
  nlinarith

theorem visible_span (k : ℤ) (T m : ℝ) (hT : 1 < T)
    (hspan : m ≤ (k+2:ℝ)*T + 1)
    (hvisible : ((k:ℝ)-1)*(k-2) ≤
       2*((k:ℝ)*T + 3 + max 0 (((k:ℝ)+2)*T + 2 - m)) + 2) :
    m < 9*T^2 := by
  by_contra! hm
  have hk : 7 ≤ k := by
    by_contra h
    have h6 : k ≤ 6 := by omega
    have h6r : (k:ℝ) ≤ 6 := by exact_mod_cast h6
    nlinarith [mul_pos (sub_pos.mpr hT) (show 0 < 9*T+1 by linarith)]
  have hk' : (7:ℝ) ≤ k := by exact_mod_cast hk
  have ht : 9*T < (k:ℝ) + 3 := by
    by_contra! ht
    nlinarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ T by linarith)]
  rcases le_total (((k:ℝ)+2)*T + 2 - m) 0 with h | h
  · rw [max_eq_left h] at hvisible
    nlinarith [mul_lt_mul_of_pos_left ht (show 0 < (k:ℝ) by linarith),
       mul_nonneg (show 0 ≤ (k:ℝ)-7 by linarith) (show 0 ≤ 7*(k:ℝ)+16 by linarith)]
  · rw [max_eq_right h] at hvisible
    nlinarith [sq_nonneg (9*T-((k:ℝ)+1)),
       mul_nonneg (show 0 ≤ (k:ℝ)-7 by linarith) (show 0 ≤ 7*(k:ℝ)+18 by linarith)]

#print axioms visible_span
#print axioms run_elimination
#print axioms early_failure
#print axioms only_four
end OneLighter

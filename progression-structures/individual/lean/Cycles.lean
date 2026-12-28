import Mathlib.Tactic

/-! Selected arithmetic steps in the length test with perturbations. -/
namespace CycleLengths

/-- A sampled cycle consisting of signs and with zero sum has even length. -/
theorem even_length {I : Type*} [Fintype I] (s : I → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hz : ∑ i, s i = 0) :
    (2:ℤ) ∣ (Fintype.card I : ℤ) := by
  have h : (2:ℤ) ∣ ∑ i, (s i+1) := by
    refine Finset.dvd_sum fun i _ => ?_
    rcases hs i with hi|hi <;> rw [hi] <;> norm_num
  simpa [Finset.sum_add_distrib,hz] using h

/-- Divisibility doubles in each h levels. The graph supplies the
doubling hypothesis for every coordinate simultaneously. -/
theorem powers {I : Type*} (y : ℕ → I → ℤ) (h : ℕ) (hh : 0 < h)
    (step : ∀ n d, (∀ i, d ∣ y n i) → ∀ i, 2*d ∣ y (n+h) i)
    (n : ℕ) : ∀ i, (2:ℤ)^(n/h) ∣ y n i := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < h
    · simp [Nat.div_eq_of_lt hn]
    have hsub : n-h < n := by omega
    have d := step (n-h) _ (ih (n-h) hsub)
    rw [Nat.sub_add_cancel (by omega : h ≤ n)] at d
    rw [Nat.div_eq_sub_div hh (by omega : h ≤ n),pow_succ']
    exact d

/-- A sufficiently small error in the characteristic recurrence
must be exactly zero, by integral divisibility. -/
theorem exact_recurrence (y : ℕ → ℤ) (h n : ℕ) (m : ℤ)
    (div : ∀ j, (2:ℤ)^(j/h) ∣ y j)
    (bound : |y (n+2)-(m^2+m)*y (n+1)+m^3*y n| < 2^(n/h)) :
    y (n+2)-(m^2+m)*y (n+1)+m^3*y n = 0 := by
  have d (j : ℕ) (hj : n ≤ j) : (2:ℤ)^(n/h) ∣ y j :=
    dvd_trans (pow_dvd_pow 2 (Nat.div_le_div_right hj)) (div j)
  let z := y (n+2)-(m^2+m)*y (n+1)+m^3*y n
  have dz : (2:ℤ)^(n/h) ∣ z :=
    dvd_add (dvd_sub (d _ (by omega)) (dvd_mul_of_dvd_right (d _ (by omega)) _))
      (dvd_mul_of_dvd_right (div n) _)
  have da : (2:ℤ)^(n/h) ∣ |z| := by
    rcases le_total 0 z with hz|hz
    · rwa [abs_of_nonneg hz]
    · rwa [abs_of_nonpos hz,dvd_neg]
  change z = 0
  by_contra hz
  exact (not_lt_of_ge (Int.le_of_dvd (abs_pos.mpr hz) da)) bound

/-- Cutting inside a repeated tile and appending the next prefix
cancels an endpoint difference in the length column. -/
theorem cut {H L a μ b c C : ℤ} (h : H*L = a+μ+c-b) :
    H*L+(C-c)-(C-b) = a+μ := by linarith

end CycleLengths

#print axioms CycleLengths.even_length
#print axioms CycleLengths.powers
#print axioms CycleLengths.exact_recurrence
#print axioms CycleLengths.cut

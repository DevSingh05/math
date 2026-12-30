import Mathlib.Tactic

/-! A triangular recurrence on coefficients with increasing divisibility.
The finite source at time n must leave an isolated coefficient.
Its persistence is impossible, even if its magnitude tends to zero. -/
namespace CoefficientDrift

open Finset

theorem divisible_at_tail {d : ℕ → ℤ} (growth : ∀ m : ℕ, ∃ j, m < (d j).natAbs)
    {a : ℤ} (ha : ∀ j, d j ∣ a) : a = 0 := by
  by_contra h
  obtain ⟨j,hj⟩ := growth a.natAbs
  exact hj.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr h) (Int.natAbs_dvd_natAbs.mpr (ha j)))

variable {K : Type*} [Field K]

theorem backward {c : K} (hc : c ≠ 0) (y : ℕ → K)
    (h : ∀ j, y (j+1) = c * y j) (i : ℕ) (hz : y i = 0) : y 0 = 0 := by
  induction i with
  | zero => exact hz
  | succ i ih =>
    rw [h] at hz
    exact ih ((mul_eq_zero.mp hz).resolve_left hc)

/-- Growth of divisors kills every unsupported tail frequency. -/
theorem no_tail {d : ℕ → ℤ} (growth : ∀ m : ℕ, ∃ j, m < (d j).natAbs)
    {a : ℤ} (ha : a ≠ 0) {c : K} (hc : c ≠ 0) (y : ℕ → K)
    (h : ∀ j, y (j+1) = c*y j)
    (support : ∀ j, y j ≠ 0 → d j ∣ a) : y 0 = 0 := by
  by_contra h0
  apply ha
  exact divisible_at_tail growth fun j =>
    support j (fun hz => h0 (backward hc y h j hz))

/-- A negative exponent inserted only once below the original
support necessarily has zero coefficient. -/
theorem isolated {d : ℕ → ℤ}
    (growth : ∀ n m : ℕ, ∃ j, m < (d (n+j)).natAbs)
    {a : ℤ} (ha : a ≠ 0) {c : K} (hc : c ≠ 0)
    (y f : ℕ → ℤ → K) (n : ℕ)
    (init : y 0 a = 0) (step : ∀ j, y (j+1) a = c*y j a + f j a)
    (supp : ∀ j, y j a ≠ 0 → d j ∣ a)
    (fresh : ∀ j, j ≠ n → f j a = 0) : f n a = 0 := by
  have before : ∀ j ≤ n, y j a = 0 := by
    intro j hj
    induction j with
    | zero => exact init
    | succ i ih =>
      rw [step, ih (by omega), fresh i (by omega),mul_zero,add_zero]
  have after := no_tail (growth (n+1)) ha hc (fun j => y (n+1+j) a)
    (fun j => by
      rw [← Nat.add_assoc, step, fresh _ (by omega),add_zero])
    (fun j => supp (n+1+j))
  simp only [Nat.add_zero, step n, before n le_rfl,mul_zero,zero_add] at after
  exact after

/-- Moving the positive-weight part to the left cancels a finite
sum up to its final boundary term. -/
theorem finite_correction (c : K) (u : ℕ → K) (n : ℕ) :
    (∑ j ∈ range n, (c*u j-c*u (j+1))) = c*u 0 - c*u n := by
  induction n with
  | zero => simp
  | succ i ih => rw [sum_range_succ, ih]; ring

/-- Verification of the sign of the correction in the transformed update. -/
theorem new_forcing {c y v b h : K} (hy : v = c*y + h) (a : K) :
    v - b = c*(y-a) + (h + c*a-b) := by rw [hy];ring

/-- Once normalized orders must strictly rise at every unmarked time,
a bounded order gives a uniform bound on the gap between marks. -/
theorem zero_gap (u : ℕ → ℕ) (mark : ℕ → Prop) (n k : ℕ)
    (bound : ∀ i, u i ≤ k)
    (rise : ∀ i, ¬mark i → u i+1 ≤ u (i+1)) :
    ∃ i, n ≤ i ∧ i ≤ n+k ∧ mark i := by
  by_contra! h
  have go : ∀ i ≤ k+1, i ≤ u (n+i) := by
    intro i hi
    induction i with
    | zero => omega
    | succ j ih =>
      have a := rise (n+j) (h _ (by omega) (by omega))
      have b := ih (by omega)
      rw [← Nat.add_assoc]
      omega
  have a := go (k+1) le_rfl
  have b := bound (n+(k+1))
  omega

/-- Summing over a row of factors before choosing a stride class. -/
theorem stride {ι : Type*} (s : Finset ι) (w : ι → ℝ) (a : ℝ)
    (large : s.card*a < |∑ i ∈ s, w i|) : ∃ i ∈ s, a < |w i| := by
  by_contra! h
  apply large.not_ge
  exact (abs_sum_le_sum_abs _ _).trans (by simpa using sum_le_sum h)

#print axioms divisible_at_tail
#print axioms backward
#print axioms no_tail
#print axioms isolated
#print axioms finite_correction
#print axioms new_forcing
#print axioms zero_gap
#print axioms stride
end CoefficientDrift

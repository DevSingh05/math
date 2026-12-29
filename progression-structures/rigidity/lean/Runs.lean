import Mathlib.Tactic

/-!
Count all overlapping translates using the extra sites at both ends.
The quotient rank and recurrence facts guaranteeing enough nonzero
images in each run are inputs to this finite calculation.
-/
namespace OverlapRuns
open Finset

/-- Each marked position belongs to exactly t of the translated runs.
Use an offset by t−1 to avoid negative start indices. -/
theorem count (hits : Finset ℕ) (H t r : ℕ) (pos : 0 < t)
    (inside : ∀ x ∈ hits, x < H)
    (run : ∀ y < H + t - 1, (hits.filter fun x => x ≤ y ∧ y < x+t).card ≤ r) :
    t * hits.card ≤ (H+t-1)*r := by
  classical
  let I := range (H+t-1)
  have each (x : ℕ) (hx : x ∈ hits) :
      (I.filter fun y => x ≤ y ∧ y < x+t) = Ico x (x+t) := by
    ext y
    simp only [I,mem_filter, mem_range, mem_Ico]
    have hh := inside x hx
    omega
  calc
    _ = ∑ x ∈ hits, ∑ y ∈ I, if x ≤ y ∧ y < x+t then 1 else 0 := by
      have hh (x) (hx : x ∈ hits) :
          (∑ y ∈ I, if x ≤ y ∧ y < x+t then 1 else 0) = t := by
        rw [← sum_filter,each x hx]
        simp
      rw [sum_congr rfl hh]
      simp [Nat.mul_comm]
    _ ≤ ∑ _y ∈ I, r := by
      rw [sum_comm]
      refine sum_le_sum fun y hy => ?_
      rw [← sum_filter]
      simpa using run y (mem_range.mp hy)
    _ = _ := by simp [I]

/-- Dividing by the number of possible starts bounds the rank increase. -/
theorem charge {H t rank h η : ℝ} (hH : 0 < H) (ht : 0 ≤ t)
    (hle : t ≤ H) (hr : rank ≤ t) (hh : η*H ≤ h)
    (hc : t*h ≤ (H+t-1)*(t-rank)) :
    rank ≤ (1-η/2)*t := by
  have a := mul_le_mul_of_nonneg_left hh ht
  have b := mul_le_mul_of_nonneg_right (show H+t-1 ≤ 2*H by linarith) (sub_nonneg.mpr hr)
  apply le_of_mul_le_mul_left _ hH
  linarith

theorem telescope (n : ℕ) (q d : ℕ → ℝ) (η r : ℝ)
    (start : q 0 = 0) (init : d 0 ≤ r)
    (step : ∀ i < n, d (i+1) - d i ≤ (1-η/2)*(q (i+1)-q i))
    (lower : q n ≤ d n) : η * q n ≤ 2*r := by
  have h (i : ℕ) (hi : i ≤ n) : d i ≤ r+(1-η/2)*q i := by
    induction i with
    | zero => simpa [start] using init
    | succ i ih => linarith [step i hi, ih (by omega)]
  linarith [h n le_rfl]

theorem no_cross {H n t q η r : ℝ} (h : 0 < η) (hn : 2*H ≤ n)
    (ht : 0 < t) (he : t ≤ H) (hr : 4*r ≤ η*H)
    (bound : η*q ≤ 2*r) : q+t < n := by
  have hx : q ≤ H/2 := by apply le_of_mul_le_mul_left _ h; linarith
  linarith


/-- A single repeated word has at least the period gap between starts. -/
theorem word_cost {s B p : ℝ} (hp : 0 < p) (hB : 0 < B)
    (h₁ : s ≤ 1/p) (h₂ : s ≤ p^2/B^3) : s ≤ 1/B := by
  rcases le_total p B with h|h
  · have hsq := pow_le_pow_left₀ hp.le h 2
    apply le_trans h₂
    apply (div_le_div_iff₀ (by positivity) hB).mpr
    linarith [mul_le_mul_of_nonneg_right hsq hB.le]
  · exact h₁.trans (one_div_le_one_div_of_le hB h)

/-- The common filter gives a cubic upper tail on the hit proportion. -/
theorem cubic {L M Q C prob : ℝ} (hl : 0 < L) (hq : 0 < Q)
    (hm : L/(8*Q) ≤ M) (h : L/2*prob ≤ 2*L*C^2*Q/M^2) :
    prob ≤ 256*C^2*Q^3/L^2 := by
  have hp : 0 < M := lt_of_lt_of_le (by positivity) hm
  have aux : L/2*prob ≤ 2*L*C^2*Q/(L/(8*Q))^2 := by
    apply le_trans h
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) hm _)
  apply le_of_mul_le_mul_left _ (show 0<L/2 by positivity)
  apply aux.trans_eq
  field_simp
  ring

end OverlapRuns

#print axioms OverlapRuns.count
#print axioms OverlapRuns.charge
#print axioms OverlapRuns.telescope
#print axioms OverlapRuns.no_cross

#print axioms OverlapRuns.word_cost
#print axioms OverlapRuns.cubic

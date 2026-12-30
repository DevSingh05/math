import Mathlib.Tactic

/-! Finite estimates for "One origin for many rising progressions".
The Fourier input and the count of successful steps are separate. -/
namespace CommonRise
open Finset

/-- A bounded overlap estimate on the frequency grid. -/
theorem packets {ι κ : Type*} [DecidableEq κ]
    (D : Finset ι) (grid : Finset κ) (E : ι → Finset κ)
    (coeff : ι → ℝ) (weight : κ → ℝ) (M P : ℝ)
    (hm : 0 ≤ M) (hw : ∀ t ∈ grid, 0 ≤ weight t)
    (overlap : ∀ t ∈ grid, (∑ i ∈ D, if t ∈ E i then (1:ℝ) else 0) ≤ P)
    (bessel : ∀ i ∈ D, coeff i ^ 2 ≤
       M * ∑ t ∈ grid, (if t ∈ E i then (1:ℝ) else 0) * weight t) :
    ∑ i ∈ D, coeff i ^ 2 ≤ M*P*∑ t ∈ grid, weight t := by
  refine le_trans (sum_le_sum bessel) ?_
  rw [← mul_sum, sum_comm, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hm
  rw [mul_sum]
  apply sum_le_sum
  intro t ht
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (overlap t ht) (hw t ht)

/-- The tails discarded in the frequency cut are small in total. -/
theorem discard {ι : Type*} (steps : Finset ι) (error : ι → ℝ)
    (η b : ℝ) (he : 0 < η)
    (hs : ∑ i ∈ steps, error i ^ 2 ≤ b*η^2) :
    ((steps.filter (fun i => η < error i)).card : ℝ) ≤ b := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos he)
  rw [← nsmul_eq_mul, ← sum_const]
  apply le_trans _ hs
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun i => η < error i) steps) (fun i _ _ => sq_nonneg (error i)))
  exact sum_le_sum fun i hi => by nlinarith [(mem_filter.mp hi).2]

/-- Squared mass of a family of trimmed posterior weights. -/
theorem posterior {ι : Type*} (cells : Finset ι) (w : ι → ℝ)
    (U : ℝ) (hu : 0 ≤ U) (hp : ∀ i ∈ cells, 0 ≤ w i)
    (ub : ∀ i ∈ cells, w i ≤ U) (mass : ∑ i ∈ cells, w i ≤ 1) :
    ∑ i ∈ cells, w i ^ 2 ≤ U := by
  calc
    _ ≤ ∑ i ∈ cells, U * w i := sum_le_sum fun i hi => by
      rw [sq]; exact mul_le_mul_of_nonneg_right (ub i hi) (hp i hi)
    _ = U * ∑ i ∈ cells, w i := by rw [mul_sum]
    _ ≤ U := by simpa using mul_le_mul_of_nonneg_left mass hu

/-- The information paid on a heavy atom, before summing. -/
theorem information {U w : ℝ} (hu : 0 < U) (hw : U ≤ w) :
    w * Real.log U ≤ w * Real.log w :=
  mul_le_mul_of_nonneg_left (Real.log_le_log hu hw) (le_trans hu.le hw)

/-- After integrating the heavy part and bounding the negative part. -/
theorem trimmed {info κ t L : ℝ}
    (hl : 0 < L) (large : 8 ≤ κ*L) (upper : info ≤ κ/8*L)
    (lower : t*(L/4)-1 ≤ info) : t ≤ κ := by
  apply le_of_mul_le_mul_right _ hl
  linarith

/-- The asymmetric choice of thresholds still prices every switch. -/
theorem cell {u v M corr bad τ p : ℝ}
    (h : u - M*v - M*bad - τ*p ≤ corr)
    (hu : 0 ≤ u) (hM : 1 ≤ M) (hb : 0 ≤ bad) (hτ : 0 ≤ τ*p) :
    u - |corr| - M*bad - τ*p ≤ M * min u v := by
  rcases le_total u v with huv|hvu
  · rw [min_eq_left huv]
    nlinarith [abs_nonneg corr]
  · rw [min_eq_right hvu]
    linarith [le_abs_self corr]

/-- Summing after averaging over the independent draws. -/
theorem edge_budget {ρ η M p corr bad τ : ℝ}
    (hm : 2 ≤ M) (he : 0 ≤ η) (he' : 128*M*η ≤ ρ)
    (hp : ρ-4*η ≤ p) (hc : corr ≤ 2*η)
    (hb : bad ≤ 3*η) (ht : τ ≤ ρ/32) :
    ρ/2 ≤ p-corr-M*bad-τ := by
  nlinarith

theorem origins {ω threshold U N count : ℝ}
    (hu : 0 < U) (hn : 0 < N) (ht : 0 < threshold)
    (tight : threshold*U ≤ N) (hw : 0 ≤ ω)
    (large : ω/(4*threshold) ≤ count*(U/N)) :
    ω/4 ≤ count := by
  have h1 : 0 ≤ count := nonneg_of_mul_nonneg_left
    (le_trans (by positivity) large) (by positivity : 0 < U/N)
  have h2 := (div_le_iff₀ (by positivity : 0 < 4*threshold)).mp large
  have h3 := mul_le_mul_of_nonneg_left tight h1
  field_simp at h2
  apply le_of_mul_le_mul_right _ hn
  nlinarith

theorem square {start stop left right δ B : ℝ}
    (large : B+6*δ < stop)
    (lo : start ≤ B+δ) (hl : |left| ≤ δ/2) (hr : |right| ≤ δ/2) :
    4*δ < stop+right-left-start := by
  linarith [(abs_le.mp hl).2, (abs_le.mp hr).1]

#print axioms packets
#print axioms discard
#print axioms posterior
#print axioms information
#print axioms trimmed
#print axioms cell
#print axioms edge_budget
#print axioms origins
#print axioms square
end CommonRise

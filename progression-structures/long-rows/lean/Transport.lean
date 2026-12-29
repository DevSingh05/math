import Mathlib.Tactic

/-! Finite estimates in the transport inequality and the low-frequency change
of measure. Logs and the circle transport enter through their inequalities. -/
namespace RowForecast
open Finset

theorem correction {I : Type*} (s : Finset I) (K L : I → ℝ)
    (negative : ∀ i ∈ s, L i ≤ 0) (n : ℝ) :
    n^2 * ∑ i ∈ s, L i ≤ ∑ i ∈ s, (n^2 - K i ^ 2) * L i := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  exact mul_le_mul_of_nonpos_right (sub_le_self _ (sq_nonneg _)) (negative i hi)

theorem monic {m I v : ℝ} (h : 0 < m) (f : ℕ → ℝ) (n : ℕ)
    (hn : (n:ℝ) = m)
    (hp : ∀ i < n, f i ≤ 0) (hv : ∀ i < n, f (n+i) ≤ v)
    (hdet : -(2*m)^2 * I ≤ ∑ i ∈ range (2*n), f i) :
    -4*m*I ≤ v := by
  rw [two_mul n, sum_range_add] at hdet
  have h1 : ∑ i ∈ range n, f i ≤ 0 :=
    sum_nonpos fun i hi => hp i (mem_range.mp hi)
  have h2 : ∑ i ∈ range n, f (n+i) ≤ m*v := by
    apply le_trans (sum_le_sum (g := fun _ => v) fun i hi => hv i (mem_range.mp hi))
    simp [hn]
  apply le_of_mul_le_mul_left _ h
  linarith only [hdet,h1,h2]

theorem cancel {I : Type*} (s : Finset I) (u v : I → ℝ)
    (R : ℝ) (a : ∑ i ∈ s, u i ^ 2 ≤ R) (b : ∑ i ∈ s, v i ^ 2 ≤ R) :
    |∑ i ∈ s, u i * v i| ≤ R := by
  have hp : 0 ≤ R := le_trans (by positivity) a
  have he := (sum_mul_sq_le_sq_mul_sq s u v).trans
    (mul_le_mul a b (by positivity) hp)
  apply le_of_sq_le_sq _ hp
  rw [sq_abs,sq R]
  exact he

theorem erase_mass {u m a r : ℝ} (hm : 0 ≤ m)
    (ha : 0 ≤ a) (ha' : a ≤ 1/4) (h : 0 ≤ r)
    (e : (1-2*a)^2 * (r+m) ≤ u+m) :
    r ≤ 4*u + 16*a*m := by
  have h1 : 1/4 ≤ (1-2*a)^2 := by nlinarith
  have h2 : 1-4*a ≤ (1-2*a)^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right h1 h, mul_le_mul_of_nonneg_right h2 hm,e]

theorem ridge {n : ℕ} (y : ℕ → ℝ) (t : ℝ)
    (h : ∀ i < n, y i ≥ t) (u : Finset ℕ) (r : ℝ) (ht : t ≤ 0)
    (h1 : ∀ i ∈ u, i < n) (h2 : (u.card : ℝ) ≤ r) :
    r*t ≤ ∑ i ∈ u, y i := by
  apply le_trans (mul_le_mul_of_nonpos_right h2 ht)
  simpa using (sum_le_sum (s := u) (f := fun _ => t) (g := y) fun i hi => h i (h1 i hi))

theorem diagonal_budget (n : ℕ) (y : ℕ → ℝ) :
    ((#{i ∈ range n | y i < 1/2} : ℕ):ℝ) ≤
       4 * ∑ i ∈ range n, (y i-1)^2 := by
  let s := (range n).filter fun i => y i < 1/2
  have h : ∑ _i ∈ s, (1:ℝ) ≤ ∑ i ∈ s, 4*(y i-1)^2 := by
    refine sum_le_sum fun i hi => ?_
    nlinarith [(mem_filter.mp hi).2]
  have e := sum_le_sum_of_subset_of_nonneg (filter_subset (fun i => y i < 1/2) (range n))
    (f := fun i => 4*(y i-1)^2) (fun _ _ _ => by positivity)
  rw [mul_sum]
  simpa [s] using h.trans e

end RowForecast
#print axioms RowForecast.correction
#print axioms RowForecast.monic
#print axioms RowForecast.cancel
#print axioms RowForecast.erase_mass
#print axioms RowForecast.ridge
#print axioms RowForecast.diagonal_budget

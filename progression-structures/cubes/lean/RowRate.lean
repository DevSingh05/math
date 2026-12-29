import Mathlib.Tactic

/-! Finite ingredients for the rate versus agreement bound in Rate.tex.
The entropy inequalities and the limiting arguments are separate. -/
namespace RowRate
open Finset

/-- Correctness bits and a strategy determine the full sequence. Causality
is expressed by agreement of the prediction when earlier signs coincide. -/
theorem adaptive_decode {n : ℕ} (f : (Fin n → Bool) → Fin n → Bool)
    (hf : ∀ x y i, (∀ j < i, x j = y j) → f x i = f y i) :
    Function.Injective (fun x => fun i => decide (f x i = x i)) := by
  intro x y he
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have ht := hf x y i ih
    have hk := congrFun he i
    simp only [ht] at hk
    revert hk
    cases f y i <;> cases x i <;> cases y i <;> decide

/-- The test of a missing word vanishes at any different candidate. -/
theorem vanish {n : ℕ} (u g : Fin n → ℝ) (t : ℝ)
    (hg : ∃ i, u i * g i = -1) :
    ∏ i, (t + u i * g i * t) = 0 := by
  obtain ⟨i,hi⟩ := hg
  apply prod_eq_zero (mem_univ i)
  simp [hi]

/-- A uniform true sign gives a factor of t in the product test. -/
theorem fair (u t : ℝ) : ((t+u)+(t-u))/2 = t := by ring

/-- The gap of the finite test gives an L1 separation of two laws. -/
theorem test_bound {ι : Type*} [Fintype ι] (p q f : ι → ℝ) (L : ℕ)
    (t : ℝ) (ht : 0 < t) (hf : ∀ i, |f i| ≤ (1+t)^L)
    (hp : ∑ i, p i * f i = t^L) (hq : ∑ i, q i * f i = 0) :
    (t/(1+t))^L ≤ ∑ i, |p i - q i| := by
  rw [div_pow]
  apply (div_le_iff₀ (by positivity : 0 < (1+t)^L)).mpr
  have he : ∑ i, (p i - q i) * f i = t^L := by
    simp_rw [sub_mul, sum_sub_distrib,hp,hq, sub_zero]
  calc
    _ = |∑ i, (p i - q i) * f i| := by rw [he, abs_of_pos (by positivity)]
    _ ≤ ∑ i, |(p i - q i) * f i| := abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      rw [sum_mul]
      apply sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)

/-- Combining a penalty per block with the cost of the language. -/
theorem deficit (d a b r e L t m k : ℝ) (hb : 0 < b)
    (hk : 0 < k) (h : b*d + (e-r)*b*k ≥ L) (hgap : m*t/2 ≤ L)
    (hr : d ≤ a) : r + (m/b)*t/(2*k) - a/k ≤ e := by
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hr hb.le]

end RowRate
#print axioms RowRate.adaptive_decode
#print axioms RowRate.vanish
#print axioms RowRate.fair
#print axioms RowRate.test_bound
#print axioms RowRate.deficit

import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Rank and averaging estimates for ordered prime-factor rules. -/
namespace PrimeRows
open Finset

/-- For a column indexed by m the surrounding factors are fixed.
Inserting the prime changes only a single r by r matrix. -/
theorem insertion {I J : Type*} [Fintype J] {r : ℕ}
    (A : I → Fin r → Fin r → ℂ) (L R : J → Fin r → ℂ)
    (Z : Matrix I J ℂ)
    (hz : ∀ p m, Z p m = ∑ i, ∑ j, L m i * A p i j * R m j) :
    Z.rank ≤ r^2 := by
  let U : Matrix I (Fin r × Fin r) ℂ := Matrix.of (fun p ij => A p ij.1 ij.2)
  let V : Matrix (Fin r × Fin r) J ℂ := Matrix.of (fun ij m => L m ij.1 * R m ij.2)
  have h : Z = U*V := by
    ext p m
    rw [hz,Matrix.mul_apply,Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      simp only [U,V,Matrix.of_apply]
      ring
  rw [h]
  exact (Matrix.rank_mul_le_left U V).trans (by
    simpa [sq] using Matrix.rank_le_card_width U)

/-- Squared Cauchy estimate for a single batch after Bessel's bound. -/
theorem batch {I : Type*} (s : Finset I) (X Y : I → ℝ) {M N L r : ℝ}
    (hx : ∑ i ∈ s, X i ^ 2 ≤ N*r)
    (hy : ∑ i ∈ s, Y i ^ 2 ≤ M*L) :
    (∑ i ∈ s, X i * Y i)^2 ≤ N*r*(M*L) := by
  have hn := (sum_nonneg (fun i (_ : i ∈ s) => sq_nonneg (X i))).trans hx
  exact (sum_mul_sq_le_sq_mul_sq s X Y).trans
    (mul_le_mul hx hy (sum_nonneg (fun i _ => sq_nonneg _)) hn)

/-- Combining relative ranks with the reciprocal-prime weights. -/
theorem average {I : Type*} (s : Finset I) (w e : I → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * e i)^2 ≤ (∑ i ∈ s, w i) * (∑ i ∈ s, w i * (e i)^2) := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i))
      (fun i => Real.sqrt (w i) * e i)
  have h1 (i) (hi : i ∈ s) : Real.sqrt (w i) * (Real.sqrt (w i) * e i) =
      w i * e i := by rw [← mul_assoc,← sq,Real.sq_sqrt (hw i hi)]
  have h2 (i) (hi : i ∈ s) : Real.sqrt (w i) ^ 2 = w i := Real.sq_sqrt (hw i hi)
  have h3 (i) (hi : i ∈ s) : (Real.sqrt (w i) * e i) ^ 2 =
      w i * e i ^ 2 := by rw [mul_pow,h2 i hi]
  rw [sum_congr rfl h1, sum_congr rfl h2, sum_congr rfl h3] at h
  exact h

theorem exceptions {I : Type*} (s : Finset I) (w : I → ℝ) {a : ℝ}
    (ha : ∀ i ∈ s, w i ≤ a) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∑ i ∈ s, w i ^ 2 ≤ a * ∑ i ∈ s, w i := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [sq]
  exact mul_le_mul_of_nonneg_right (ha i hi) (hw i hi)

end PrimeRows
#print axioms PrimeRows.insertion
#print axioms PrimeRows.batch
#print axioms PrimeRows.average
#print axioms PrimeRows.exceptions

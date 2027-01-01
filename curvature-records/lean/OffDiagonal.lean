import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite square estimates for the proposed several-time extension.
The kernel bound on a later event is a hypothesis. -/
open Finset
noncomputable section
namespace Weyl.OffDiagonal

theorem row {ι : Type*} [Fintype ι] (a x : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) {D : ℝ} (hD : ∑ i, a i ≤ D) :
    (∑ i, a i * x i)^2 ≤ D * ∑ i, a i * x i ^ 2 := by
  have hp : 0 ≤ ∑ i, a i * x i ^ 2 := sum_nonneg fun i _ =>
    mul_nonneg (ha i) (sq_nonneg _)
  have hv := sum_nonneg (s := univ) fun i (_ : i ∈ (univ : Finset ι)) =>
    mul_nonneg (ha i) (sum_nonneg (s := univ) fun j _ =>
      mul_nonneg (ha j) (sq_nonneg (x i - x j)))
  have he : ∀ i, ∑ j, a j * (x i-x j)^2 =
      (∑ j, a j)*x i^2 - (∑ j, a j*x j)*(2*x i) + (∑ j, a j*x j^2) := by
    intro i
    simp only [Finset.sum_mul,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [show (∑ i, a i * ∑ j, a j * (x i-x j)^2) =
      (∑ j, a j) * (∑ i, a i*x i^2) - 2*(∑ i, a i*x i)^2 +
      (∑ i, a i)*(∑ j, a j*x j^2) by
    simp_rw [he]
    set U := ∑ j, a j
    set V := ∑ j, a j*x j
    set W := ∑ j, a j*x j^2
    change (∑ i, a i * (U*x i^2-V*(2*x i)+W)) = U*W - 2*V^2+U*W
    have hh (i : ι) : a i * (U*x i^2-V*(2*x i)+W) =
        U*(a i*x i^2) - (2*V)*(a i*x i) + a i*W := by ring
    simp_rw [hh]
    rw [sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.sum_mul]
    change U*W - (2*V)*V + U*W = _
    ring] at hv
  linarith only [hv,mul_le_mul_of_nonneg_right hD hp]

theorem schur {ι : Type*} [Fintype ι] (a : ι → ι → ℝ) (x : ι → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) {D : ℝ} (hd : 0 ≤ D)
    (hr : ∀ i, ∑ j, a i j ≤ D) (hc : ∀ j, ∑ i, a i j ≤ D) :
    ∑ i, (∑ j, a i j * x j)^2 ≤ D^2 * ∑ j, x j^2 := by
  apply (sum_le_sum (s := univ) fun i _ => row (a i) x (ha i) (hr i)).trans
  rw [← Finset.mul_sum, Finset.sum_comm, sq D, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hd
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro j _
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _)

#print axioms row
#print axioms schur
end Weyl.OffDiagonal

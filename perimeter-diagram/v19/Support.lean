import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite upper certificate with residuals.
Each entry of x is a support value or a width integral.
The geometric estimates giving the constraint rows and caps
are proved in the paper. -/

namespace PerimeterDiagram

theorem supportCertificate {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : ι → κ → ℝ) (b w : ι → ℝ) (x c cap : κ → ℝ)
    (hx : ∀ j, 0 ≤ x j) (hu : ∀ j, x j ≤ cap j)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, ∑ j, A i j * x j ≤ b i) :
    ∑ j, c j * x j ≤
      ∑ i, w i * b i + ∑ j, max 0 (c j - ∑ i, w i * A i j) * cap j := by
  let r : κ → ℝ := fun j => ∑ i, w i * A i j
  have hm : ∑ j, r j * x j ≤ ∑ i, w i * b i := by
    unfold r
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (ha i) (hw i)
  calc
    _ ≤ ∑ j, (r j * x j + max 0 (c j - r j) * cap j) := by
      apply Finset.sum_le_sum
      intro j _
      have hp : (c j - r j) * x j ≤ max 0 (c j - r j) * cap j :=
        mul_le_mul (le_max_right _ _) (hu j) (hx j) (le_max_left _ _)
      linarith only [hp]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact add_le_add_left hm _

theorem quadraticGain (r s z q : ℝ) (hq : r*q = -s*z) :
    2*r*(s*z*q + r*q^2/2) = -(s*z)^2 := by
  linarith only [congrArg (fun t : ℝ => t*(r*q+s*z)) hq]

end PerimeterDiagram

#print axioms PerimeterDiagram.supportCertificate
#print axioms PerimeterDiagram.quadraticGain

import Mathlib.Tactic
/-!
Finite support function inequalities and the fourth moment estimate
in the block rounding argument. The Gaussian comparison is a written proof.
-/
namespace BlockRounding
open Finset

/-- Changing the weights in the two-support-function estimate. -/
theorem reweight {ι : Type*} (S : Finset ι) (b u h : ι → ℝ) (R δ A : ℝ)
    (hr : 0 ≤ R) (hh : ∀ i ∈ S, |h i| ≤ 2*R)
    (htv : ∑ i ∈ S, |u i - b i| ≤ 2*δ)
    (hp : A ≤ ∑ i ∈ S, u i * h i) :
    A - 4*R*δ ≤ ∑ i ∈ S, b i * h i := by
  have hl : (∑ i ∈ S, u i * h i) - ∑ i ∈ S, b i * h i ≤ 2*δ*(2*R) := by
    rw [← sum_sub_distrib]
    apply le_trans _ (mul_le_mul_of_nonneg_right htv (by positivity : 0 ≤ 2*R))
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [← sub_mul]
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hh i hi) (abs_nonneg _)
  linarith

/-- A near half-ball is contained in the body once the Gaussian
pair estimate has been applied and one support minimized. -/
theorem support {a b d r z : ℝ} (h : a ≤ b) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (pair : 6*r*d - 1/10 ≤ a+b)
    (point : z ≤ -1/10 + 2*r*d) : z ≤ b := by
  nlinarith [mul_nonneg hr hd]

/-- The small shifts work for every vector in the selected part of the cube. -/
theorem cube {x y : ℝ} (h : x ≤ -(1/Real.sqrt 2)) (hy : y ≤ 1/4) :
    x + y ≤ -1/10 := by
  have t : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hs : (1:ℝ)/2 ≤ 1/Real.sqrt 2 := one_div_le_one_div_of_le (by positivity) t
  linarith

/-- The one-sided probability is at least 1/24, from tail second moment
at least a half, fourth moment at most three and symmetry. -/
theorem fraction {a b p : ℝ} (h : 1/2 ≤ a) (hf : b ≤ 3) (hp : 0 ≤ p)
    (cs : a^2 ≤ (2*p)*b) : 1/24 ≤ p := by
  nlinarith

end BlockRounding

#print axioms BlockRounding.reweight
#print axioms BlockRounding.support
#print axioms BlockRounding.cube
#print axioms BlockRounding.fraction

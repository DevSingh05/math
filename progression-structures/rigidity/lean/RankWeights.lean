import Mathlib.Tactic

/-! Some finite-dimensional estimates for the entropy-sensitive sorting
and Gaussian support argument. -/
namespace RankWeights
open Finset Real

theorem bit {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x*log (2*x/(x+y)) + y*log (2*y/(x+y)))/2 ≤
      (sqrt x - sqrt y)^2 := by
  have ha := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (show 0 < 2*x/(x+y) by positivity)) hx.le
  have hb := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (show 0 < 2*y/(x+y) by positivity)) hy.le
  calc
    _ ≤ (x*(2*x/(x+y)-1) + y*(2*y/(x+y)-1))/2 := by linarith
    _ = (x-y)^2 / (2*(x+y)) := by field_simp; ring
    _ ≤ _ := by
      apply (div_le_iff₀ (by positivity : 0 < 2*(x+y))).mpr
      rw [show (x-y)^2 = (sqrt x - sqrt y)^2 * (sqrt x + sqrt y)^2 by
        rw [← mul_pow, show (sqrt x - sqrt y)*(sqrt x + sqrt y) = x-y from
          (by nlinarith [sq_sqrt hx.le,sq_sqrt hy.le])]]
      exact mul_le_mul_of_nonneg_left
        (by nlinarith [sq_nonneg (sqrt x - sqrt y),sq_sqrt hx.le,sq_sqrt hy.le])
        (sq_nonneg _)

theorem diameter {a d c h t : ℝ} (hc : 0 < c)
    (hh : h ≤ a) (ht : t ≤ a) (hpair : 3*c*d-a ≤ h+t) : d ≤ a/c := by
  apply (le_div_iff₀ hc).mpr
  linarith

theorem near {x y h l₀ c : ℝ} (hl : 0 < l₀) (hc : 0 < c)
    (hx : x ≤ -c) (hy : y-x ≤ c/2)
    (hh : -(c/(4*l₀)) ≤ h) : y ≤ l₀*h := by
  have := mul_le_mul_of_nonneg_left hh hl.le
  rw [show l₀ * -(c/(4*l₀)) = -c/4 by field_simp] at this
  linarith

/-- At a fixed output position, sorting increases every largest-k sum
of the mixture. The hypothesis orders the entries separately under each
input. The conclusion compares to any common choice of k output labels. -/
theorem mixture {α β : Type*} (I : Finset α) (w : α → ℝ) (A : α → β → ℝ)
    (S : α → Finset β) (J : Finset β)
    (hw : ∀ i ∈ I, 0 ≤ w i)
    (h : ∀ i ∈ I, ∀ B : Finset β, B.card=J.card →
        ∑ j ∈ B, A i j ≤ ∑ j ∈ S i, A i j) :
    ∑ j ∈ J, ∑ i ∈ I, w i*A i j ≤
        ∑ i ∈ I, w i*(∑ j ∈ S i, A i j) := by
  rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (h i hi J rfl) (hw i hi)

/-- Block information from the sum of the single-coordinate
Hellinger bounds, with r-squared copies of each coordinate. -/
theorem information {r m l₀ c : ℝ} (hr : 0 < r) (hm : 0 < m) :
    m*r^2*((2*l₀/r)^2*(c/m)) = 4*l₀^2*c := by
  field_simp
  ring

theorem filter {g : ℂ} : 1-(1-g)^2=g*(2-g) := by ring

end RankWeights

#print axioms RankWeights.bit
#print axioms RankWeights.diameter
#print axioms RankWeights.near
#print axioms RankWeights.mixture
#print axioms RankWeights.information
#print axioms RankWeights.filter

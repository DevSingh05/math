import Mathlib.Tactic

/-! Finite coverings by overlapping local inequalities. Each entry of
`part` is a share of a spectral test. Its upper estimate `walk` can
use a different horizon in every row. -/
open Finset
namespace StepCover

theorem cover {ι κ : Type*} (rows : Finset ι) (steps allSteps : Finset κ)
    (part walk : ι → κ → ℝ) (cost : ι → ℝ) (target : κ → ℝ) (e : ℝ)
    (sub : steps ⊆ allSteps)
    (pos : ∀ i ∈ rows, ∀ q ∈ allSteps, 0 ≤ part i q)
    (transfer : ∀ i ∈ rows, ∀ q ∈ allSteps, (1-e)*part i q ≤ walk i q)
    (assembly : ∀ q ∈ steps, ∑ i ∈ rows, part i q = target q)
    (price : ∀ i ∈ rows, ∑ q ∈ allSteps, walk i q ≤ cost i)
    (he : e ≤ 1) :
    (1-e)*(∑ q ∈ steps, target q) ≤ ∑ i ∈ rows, cost i := by
  have h : (∑ q ∈ steps, target q) = ∑ i ∈ rows, ∑ q ∈ steps, part i q := by
    rw [sum_comm]
    exact sum_congr rfl fun q hq => (assembly q hq).symm
  rw [h, mul_sum]
  refine sum_le_sum fun i hi => ?_
  calc
    _ ≤ (1-e)*(∑ q ∈ allSteps, part i q) :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg sub fun q hq _ => pos i hi q hq)
        (sub_nonneg.mpr he)
    _ ≤ ∑ q ∈ allSteps, walk i q := by
      rw [mul_sum]
      exact sum_le_sum (transfer i hi)
    _ ≤ _ := price i hi

/-- Three incident rows suffice at every depth beyond the first doubling.
The coefficient at step q is measured in units of 1/q. -/
theorem overlap (a p w₂ w₄ s : ℝ) :
    p + 2*((w₂-p)/2) = w₂ ∧
    p + 2*(w₄/2-2*a-p/2) + 4*a = w₄ ∧
    p + 2*((w₂-p)/2) + s = w₂+s := by
  constructor
  · ring
  constructor <;> ring

theorem bridge (m f c w δ κ : ℝ) (hf : 0 < f)
    (hw : w = 27*m/f) (hd : δ = 2*c*κ/f) :
    f*w/27 = m ∧ f*(4/3)*δ = c*16*κ/6 := by
  rw [hw,hd]
  constructor
  · field_simp
  · field_simp
    ring

/-- Contributions of the two lags at odd steps coprime to three. -/
theorem two_lags (A F : ℝ) :
    (5231/5000)*(1+A/(1331/1000)+(34/26155)*F)
    +(2848/10000)*(1+A/(1331/1000)) =
    1331/1000+A+(136/100000)*F := by ring

theorem second_step (E F : ℝ) :
    (419/20000)*(1+(21/1000)*(758/1000)/(419/20000)*E)
    +2*(14741/40000)*(1+(2567/73705)*F) =
    (758/1000)*(1+(21/1000)*E)+(2567/100000)*F := by ring

theorem second_step_multiple_three (E : ℝ) :
    (425817/40000000)*(1+(17/1000)*(569/1000)/(425817/40000000)*E)
    +2*(22334183/80000000) =
    (569/1000)*(1+(17/1000)*E) := by ring

theorem odd_multiple_three (m D : ℝ) :
    (80571267/400000000)*(1+D/(80571267/400000000))
    +m+(1054/1000-m-80571267/400000000) = 1054/1000+D := by ring

theorem positive_parent (A F : ℝ) (ha : 1399/100000 ≤ 1331/1000+A)
    (hf : -4 ≤ F) :
    1/200 ≤ 1+A/(1331/1000)+(34/26155)*F := by linarith

theorem positive_middle (F : ℝ) (hf : -4 ≤ F) :
    1/200 ≤ 1+(2567/73705)*F := by linarith

theorem even_rates :
    (21:ℝ)/1000*(758/1000) < 419/20000 ∧
    (17:ℝ)/1000*(569/1000) < 425817/40000000 := by norm_num

#print axioms cover
#print axioms overlap
#print axioms bridge
#print axioms two_lags
#print axioms second_step
#print axioms second_step_multiple_three
#print axioms odd_multiple_three
#print axioms positive_parent
#print axioms positive_middle
#print axioms even_rates
end StepCover

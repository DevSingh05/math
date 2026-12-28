import Discovery
namespace Passage
open Real

theorem thin_improved : Works (1/3) (1015/1000) := by
  apply (law (1/3) (1015/1000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).2
  norm_num [inferred]

theorem thin_margin : √(103/100) < (1015:ℝ)/1000 := by
  have h : (√(103/100))^2 = 103/100 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Gaps d above the near regime are covered by the two squared-deficit tests. -/
theorem ranges (d : ℝ) (lo : 1/50 < d) (hi : d ≤ 1) :
    (7 ≤ 200*(1-(1-d)^2) ∧ 200*(1-(1-d)^2) ≤ 36) ∨
      9/50 ≤ 1-(1-d)^2 := by
  rcases le_or_gt (9/50) (1-(1-d)^2) with h | h
  · exact Or.inr h
  · left
    constructor <;> nlinarith

/-- Combine the scalar bounds. The geometric premises are explicit. -/
theorem stability (d N : ℝ) (d0 : 0 ≤ d) (d1 : d ≤ 1)
    (near : d ≤ 1/50 → (2*√3-√6)*(1+4*d/9) ≤ N)
    (far : 1/50 < d → √(103/100) ≤ N) :
    (2*√3-√6)+d/3700 ≤ N := by
  have ha : (√3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hb : (√6)^2 = 6 := Real.sq_sqrt (by norm_num)
  have hc : (√(103/100))^2 = 103/100 := Real.sq_sqrt (by norm_num)
  have h1 := Real.sqrt_nonneg 3
  have h2 := Real.sqrt_nonneg 6
  have h3 := Real.sqrt_nonneg (103/100)
  rcases le_or_gt d (1/50) with l | l
  · have lo : 1 < 2*√3-√6 := by
      have m : 1.732 < √3 := by nlinarith
      have n : √6 < 2.45 := by nlinarith
      linarith
    nlinarith [near l]
  · have u : √3 < 173205081/100000000 := by nlinarith
    have u' : 244948974/100000000 < √6 := by nlinarith
    have l' : 1.014888 < √(103/100) := by nlinarith
    linarith [far l]
#print axioms stability
#print axioms thin_improved
#print axioms ranges
end Passage

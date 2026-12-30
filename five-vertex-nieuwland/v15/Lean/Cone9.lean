import Cone9Tail

/-! A closed tube in pole-distance units over the entire positive
height axis. The long-axis argument needs full dimensionality.
The height-dependent open tube in Cone9Profile has no such premise. -/
noncomputable section
namespace Five.Cone9
open Tetra FourVertex Real Cells Box7
open Nieuwland.Other.LowestNuTriangularBipyramid
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000

private lemma large_share {t : ℝ} (l : 1.6 < t) : 0.00027 ≤ share t := by
  unfold share
  rw [ite_eq_right (show ¬t ≤ 0.8 by linarith only [l])]
  rw [ite_eq_right (show ¬t ≤ 1.2 by linarith only [l])]
  rw [ite_eq_right (show ¬t ≤ 1.35 by linarith only [l])]
  rw [ite_eq_right (show ¬t ≤ 1.45 by linarith only [l])]
  rw [ite_eq_right (show ¬t ≤ 1.50 by linarith only [l])]
  rw [ite_eq_right (show ¬t ≤ 1.55 by linarith only [l])]
  rw [ite_eq_right (show ¬t ≤ 1.57 by linarith only [l])]
  rw [ite_eq_right (show ¬t ≤ 1.578 by linarith only [l])]
  rw [ite_eq_right (show ¬t ≤ 1.58023 by linarith only [l])]
  rw [ite_eq_right (show ¬t ≤ 1.585 by linarith only [l])]
  rw [ite_eq_right (show ¬t ≤ 1.595 by linarith only [l])]
  by_cases e11 : t ≤ 1.8
  · rw [ite_eq_left e11]
  rw [ite_eq_right e11]
  by_cases e12 : t ≤ 1.9
  · rw [ite_eq_left e12];norm_num
  rw [ite_eq_right e12]
  by_cases e13 : t ≤ 2.2
  · rw [ite_eq_left e13];norm_num
  rw [ite_eq_right e13]
  by_cases e14 : t ≤ 4
  · rw [ite_eq_left e14];norm_num
  rw [ite_eq_right e14]
  by_cases e15 : t ≤ 10
  · rw [ite_eq_left e15];norm_num
  rw [ite_eq_right e15]

  norm_num

private lemma finite_width {t : ℝ} (p : 0 < t) (u : t ≤ 200) :
    0.000000017 < width t := by
  rcases le_or_gt t 1.6 with h|h
  · have a : √(1+2*t^2) ≤ 2.48 := Real.sqrt_le_iff.mpr
      ⟨by norm_num,by nlinarith only [p,h]⟩
    have b : 1/4.96 ≤ radius t := by
      unfold radius
      exact one_div_le_one_div_of_le (by positivity) (by linarith only [a])
    linarith only [b,minimum t]
  · have a : √(1+2*t^2) ≤ 300 := Real.sqrt_le_iff.mpr
      ⟨by norm_num,by nlinarith only [p,u]⟩
    have b : 1/600 ≤ radius t := by
      unfold radius
      exact one_div_le_one_div_of_le (by positivity) (by linarith only [a])
    rw [width,ite_eq_right (show ¬core t by intro k;linarith only [k.2,h])]
    exact lt_of_lt_of_le (by norm_num)
      (mul_le_mul (large_share h) b (by norm_num) ((by norm_num : (0:ℝ) ≤ 0.00027).trans
        (large_share h)))

/-- A single absolute tolerance works at every positive height. -/
theorem uniform {t : ℝ} (p : 0 < t) {P : Solid} (f : Meter.Full P)
    (d : dist P (center t) ≤ 0.000000017) : rigid P := by
  rcases le_or_gt t 200 with a|a
  · exact all_heights p (d.trans_lt (finite_width p a))
  have z := far a.le f (d.trans (by norm_num))
  have s : Origin.scale < number (hull P) := by linarith only [z,Origin.scale_interval.2]
  exact ⟨s.le,fun k => (s.not_ge k).elim⟩

/-- Larger radii are available on individual height bands. -/
def reach (t : ℝ) :=
  if |t-theta| ≤ 0.00043 then (0.000021:ℝ)
  else max 0.000000017 (0.999*width t)

theorem reach_min (t : ℝ) : 0.000000017 ≤ reach t := by
  unfold reach
  split
  · norm_num
  · exact le_max_left _ _

theorem solid {t : ℝ} (p : 0 < t) {P : Solid} (f : Meter.Full P)
    (d : dist P (center t) ≤ reach t) : rigid P := by
  unfold reach at d
  split at d
  · rename_i h
    exact near h d
  · rcases le_max_iff.mp d with a|b
    · exact uniform p f a
    · exact all_heights p (b.trans_lt (by linarith only [width_pos t]))

/-- The eight coordinates vary independently. -/
theorem coordinates {t : ℝ} (p : 0 < t) {x : Cells.E} (f : Meter.Full (geom x))
    (d : ∀ i, |x i-Trap.chartR (1/(√2*t)) i| ≤ reach t / √3) :
    rigid (geom x) := by
  have pos : 0 ≤ reach t := by linarith only [reach_min t]
  apply solid p f
  apply (dist_pi_le_iff pos).mpr
  intro i
  have a (k : Fin 3) : |geom x i k-center t i k| ≤ reach t / √3 := by
    have z : 0 ≤ reach t / √3 := div_nonneg pos (sqrt_nonneg _)
    norm_num at d z
    fin_cases i <;> fin_cases k <;> norm_num [geom,center,data] <;>
      first | exact d _ | exact z
  have b (k : Fin 3) : dist (geom x i k) (center t i k)^2 ≤ (reach t)^2 / 3 := by
    rw [Real.dist_eq]
    have v := pow_le_pow_left₀ (abs_nonneg _) (a k) 2
    rwa [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at v
  apply le_of_sq_le_sq _ pos
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
  linarith only [b 0,b 1,b 2]

#print axioms uniform
#print axioms solid
#print axioms coordinates
end Five.Cone9

namespace Five.Cone9
open Arcs Axial
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

/-- The exact sign check fails one numerator step beyond these two
successful settings, with all frame and translation data held fixed. -/
theorem left_limit :
    test 1578000000000 1580230000000 1007224039260 path79 triples79 ∧
    ¬test 1578000000000 1580230000000 1007224039261 path79 triples79 := by
  decide +kernel

theorem right_limit :
    test 1580850000000 1585000000000 1007241039545 path80 triples80 ∧
    ¬test 1580850000000 1585000000000 1007241039546 path80 triples80 := by
  decide +kernel
#print axioms left_limit
#print axioms right_limit
end Five.Cone9

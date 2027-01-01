import Sector19Choice
/-! All permutations of the unmodified equator fail a strict Gram
test when the original equator is equilateral, even at scale one. -/
noncomputable section
namespace Five.Sector19
open Tetra FourVertex Real Gram18
open Chord15 (Cross)
open Oblique14 (family)
open Grid16 (length2)
set_option maxHeartbeats 4400000
set_option maxRecDepth 31000

theorem plain {h d e t s : ℝ} (eq : h^2=3/4) (ps : 1≤s)
    (b : Lift19.Choice) (σ : Order) :
    ¬Lift19.reaches (1/2) h d e t s 0 b σ := by
  intro m
  have w (i) : edge (1/2) h i=1 := by fin_cases i <;> norm_num [edge,eq]
  have zz (i) : Lift19.target (1/2) h d e t 0 b (σ i) = 1 := by
    rw [Lift19.target,w];ring
  let S := length2 d e t
  let g := (1/2)*d+h*e
  have expense (x y : ℝ) (ne : x≠0 ∨ y≠0) :
      0 < S*(1-s^2)*(x^2+x*y+y^2)+s^2*(d*x+g*y)^2 := by
    have cost := Gram18.positive m ne
    simp only [Lift19.difference,Lift19.source,Function.comp_apply,zz,image,w] at cost
    norm_num [dot] at cost
    unfold g S;linarith only [cost]
  have non (x y : ℝ) : S*(1-s^2)*(x^2+x*y+y^2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (by unfold S length2;positivity) (by nlinarith only [ps]))
        (by nlinarith only [sq_nonneg x,sq_nonneg y,sq_nonneg (x+y)])
  by_cases q : d=0
  · have c := expense 1 0 (.inl (by norm_num))
    rw [q,mul_zero,zero_mul,zero_add] at c
    linarith only [c,non 1 0]
  have c := expense g (-d) (.inr (neg_ne_zero.mpr q))
  rw [show d*g+g*(-d)=0 by ring] at c
  linarith only [c,non g (-d)]
#print axioms plain
end Five.Sector19

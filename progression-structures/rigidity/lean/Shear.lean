import Mathlib.Tactic

/-! Exact matrix shear calculation, a uniform lower bound in either
dominant regime and the simultaneous good-annulus test. -/
namespace HeckeShear

def mat (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a,b;c,d]

theorem conjugate (a b c d s z w : ℝ) (hz : z*w=1) :
    mat 1 (-s) 0 1 * mat z 0 0 w * mat a b c d * mat w 0 0 z * mat 1 s 0 1 =
    mat (a-c*w^2*s) (b*z^2+(a-d)*s-c*w^2*s^2) (c*w^2) (d+c*w^2*s) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat,Matrix.mul_apply,Fin.sum_univ_two]
  all_goals
    first | ring1 | linear_combination a * hz | linear_combination d * hz |
      linear_combination ((a-d)*s) * hz

theorem stays_out {u v w e r : ℝ}
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hw : |w| ≤ e)
    (h : (r ≤ |u| ∧ |v| ≤ e) ∨ (r ≤ |v| ∧ |u| ≤ e)) :
    r-2*e ≤ |w+u-v| ∧ |w+u-v| ≤ 2+e := by
  constructor
  · rcases h with h|h
    · have h1 := abs_sub_le (w+u) v 0
      rw [sub_zero,sub_zero] at h1
      have h2 := abs_sub_le (w+u) 0 w
      rw [sub_zero,zero_sub,abs_neg,add_sub_cancel_left] at h2
      linarith [h.1,h.2]
    · have h1 := abs_sub_le v (w+u) 0
      rw [sub_zero,sub_zero,abs_sub_comm v (w+u)] at h1
      linarith [abs_add_le w u,h.1,h.2]
  · have h1 := abs_sub_le (w+u) 0 v
    rw [sub_zero,zero_sub,abs_neg] at h1
    linarith [abs_add_le w u]

/-- Logarithmic separation gives either linear or quadratic dominance.
The gap variable d is τ/32. -/
theorem scales (L Q t d s : ℝ) (hd : 0 ≤ d)
    (hs : d < |L-(Q-t)|) (h : s ≤ min L (Q-t))
    (h' : min L (Q-t)-2 ≤ s) :
    (-2 ≤ s-L ∧ s-L ≤ 0 ∧ 2*(s-(Q-t)) ≤ -d) ∨
    (-4 ≤ 2*(s-(Q-t)) ∧ 2*(s-(Q-t)) ≤ 0 ∧ s-L ≤ -d) := by
  rcases le_total L (Q-t) with hl|hq
  · rw [min_eq_left hl] at h h'
    rw [abs_of_nonpos (by linarith : L-(Q-t) ≤ 0)] at hs
    left; constructor
    · linarith
    · constructor <;> linarith
  · rw [min_eq_right hq] at h h'
    rw [abs_of_nonneg (by linarith : 0 ≤ L-(Q-t))] at hs
    right; constructor
    · linarith
    · constructor <;> linarith

theorem good_annulus {outer inner bad₁ bad₂ : ℝ} (hp : 0 < outer)
    (hin : 2*inner < outer) (h1 : 10*bad₁ ≤ outer) (h2 : 10*bad₂ ≤ outer) :
    0 < outer-inner-bad₁-bad₂ := by linarith

theorem affine_shift (x a r b u : ℝ) (ha : a ≠ 0) :
    (b/a)*(a*x+r)+(u-r*(b/a)) = b*x+u := by
  field_simp
  ring

end HeckeShear
#print axioms HeckeShear.conjugate
#print axioms HeckeShear.stays_out
#print axioms HeckeShear.scales
#print axioms HeckeShear.good_annulus
#print axioms HeckeShear.affine_shift

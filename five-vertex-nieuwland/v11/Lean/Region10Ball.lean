import Region10

/-! Explicit perturbation radii include nonplanar configurations.
All five vertices may move independently. -/
noncomputable section
namespace Five.Strip10
open Tetra FourVertex Metric Meter
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

def radius (w y z : ℝ) := w*z/(5*(1+|y|+z))
def center (x y z : ℝ) : Space := !₂[1/4+x/2,y/2,z/2]

theorem inball {a b c d w x z : ℝ} (pw : 0 < w) (thin : w ≤ 1/64)
    (pa : 0.92*w ≤ a ∧ a ≤ w) (pb : 0.92*w ≤ b ∧ b ≤ w)
    (pc : 0.92*w ≤ c ∧ c ≤ w) (pd : 0.92*w ≤ d ∧ d ≤ w)
    (hx : 0 ≤ x ∧ x ≤ 1) (y : ℝ) (hz : 0 < z) :
    closedBall (center x y z) (radius w y z) ⊆ hull (tent a b c d x y z) := by
  let P := tent a b c d x y z
  let r := radius w y z
  have rp : 0 < r := by unfold r radius;positivity
  have cost : 5*r*(1+|y|+z) = w*z := by unfold r radius;field_simp
  have small : r ≤ w/5 := by
    apply le_of_mul_le_mul_right _ hz
    linarith only [cost,rp,mul_nonneg rp.le (abs_nonneg y)]
  have vsmall : r/z ≤ w/5 := (div_le_iff₀ hz).mpr
    (by linarith only [cost,mul_nonneg rp.le hz.le,mul_nonneg rp.le (abs_nonneg y)])
  have tilt : r/z*|y| ≤ w/5 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hz]
    linarith only [cost,rp,mul_nonneg rp.le hz.le]
  intro Q h
  have e (i : Fin 3) : |Q i-center x y z i| ≤ r := by
    rw [mem_closedBall,dist_eq_norm] at h
    have b := (Q-center x y z).norm_apply_le i
    rw [Real.norm_eq_abs] at b
    exact b.trans h
  let t := Q 2/z
  have k : |t-1/2| ≤ r/z := by
    rw [show t-1/2 = (Q 2-z/2)/z by unfold t;field_simp,abs_div,abs_of_pos hz]
    exact div_le_div_of_nonneg_right (e 2) hz.le
  have near := abs_le.mp (k.trans vsmall)
  have left : 0 ≤ t := by linarith only [near,thin]
  have right : 0.49 ≤ 1-t := by linarith only [near,thin]
  have pos : 0 < 1-t := by linarith only [right]
  let u := (Q 0-t*x)/(1-t)
  let v := (Q 1-t*y)/(1-t)
  have ex : |Q 0 - (1/4+x/2)| ≤ r := e 0
  have xx : |(t-1/2)*x| ≤ w/5 := by
    rw [abs_mul,abs_of_nonneg hx.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hx.2).trans (k.trans vsmall)
  have ul : 0 ≤ u := by
    apply div_nonneg _ pos.le
    linarith only [abs_le.mp ex,abs_le.mp xx,thin,small]
  have ur : u ≤ 1 := (div_le_one pos).mpr
    (by linarith only [abs_le.mp ex,abs_le.mp xx,thin,small,right])
  have ey : |Q 1-y/2| ≤ r := e 1
  have yy : |(t-1/2)*y| ≤ w/5 := by
    rw [abs_mul];exact (mul_le_mul_of_nonneg_right k (abs_nonneg _)).trans tilt
  have vy : |v| ≤ 0.92*w := by
    rw [show v=(Q 1-t*y)/(1-t) from rfl,abs_div,abs_of_pos pos,div_le_iff₀ pos,abs_le]
    constructor <;> linarith only [abs_le.mp ey,abs_le.mp yy,pw,small,
      mul_le_mul_of_nonneg_left right pw.le]
  have base : (!₂[u,v,0] : Space) ∈ hull P := ground x y z pw pa pb pc pd _ _ ul ur vy
  have tip : (!₂[x,y,z] : Space) ∈ hull P := subset_convexHull _ _ (Set.mem_range_self (f:=P) 4)
  have join := (convex_convexHull ℝ (Set.range P)) base tip pos.le left (by ring)
  have A : (1-t)*u=Q 0-t*x := mul_div_cancel₀ _ pos.ne'
  have B : (1-t)*v=Q 1-t*y := mul_div_cancel₀ _ pos.ne'
  have C : t*z=Q 2 := div_mul_cancel₀ _ hz.ne'
  change Q ∈ hull P
  have eq : (1-t) • (!₂[u,v,0] : Space) + t • (!₂[x,y,z] : Space) = Q := by
    ext i;fin_cases i <;> norm_num <;> linarith only [A,B,C]
  rw [←eq];exact join

theorem stable {a b c d w x z : ℝ} (pw : 0 < w) (thin : w ≤ 1/64)
    (pa : 0.92*w ≤ a ∧ a ≤ w) (pb : 0.92*w ≤ b ∧ b ≤ w)
    (pc : 0.92*w ≤ c ∧ c ≤ w) (pd : 0.92*w ≤ d ∧ d ≤ w)
    (hx : 0 ≤ x ∧ x ≤ 1) (y : ℝ) (hz : 0 < z) {Q : Solid}
    (gap : dist Q (tent a b c d x y z) ≤ w*z/(5000*(1+|y|+z))) :
    Full Q ∧ 1.0077 ≤ number (hull Q) ∧ passes (hull Q) Origin.scale := by
  have f := dimension (x:=x) (y:=y) (c:=c) (d:=d) (by linarith : 0<a+b) hz
  have w0 := (trapezoid pw thin pa pb pc pd hx y hz).1
  have m := inball pw thin pa pb pc pd hx y hz
  have rp : 0 < radius w y z := by unfold radius;positivity
  have l : 0.001*radius w y z = w*z/(5000*(1+|y|+z)) := by unfold radius;field_simp;ring
  have cl : dist Q (tent a b c d x y z) < 0.0011*radius w y z := by linarith only [rp,l,gap]
  obtain ⟨g,h⟩ := Bracket.persist (by norm_num : (0:ℝ)<0.0011) (by norm_num)
    (ball_subset_closedBall.trans m) cl
  have fq := Bracket.inflate (by norm_num : (0:ℝ)<1-0.0011) f g
  have j := Bracket.nested f (by norm_num) (by norm_num) g h
    (by norm_num : (0:ℝ)<1.0077) (by linarith)
  have val : 1.0077 ≤ number (hull Q) := le_csSup (bdd fq) j
  exact ⟨fq,val,Uniform.passes_below fq (by linarith only [Origin.scale_interval.1])
    (by linarith only [val,Origin.scale_interval.2])⟩
#print axioms inball
#print axioms stable
end Five.Strip10

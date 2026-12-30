import Hunt15Fit
/-! A displacement criterion independent of both heights. The exposed
coordinate may have arbitrary range on either side of the unit edge. -/
noncomputable section
namespace Five.Hunt15
open Tetra FourVertex Real Oblique14
set_option maxHeartbeats 4600000
set_option maxRecDepth 24000

lemma cost {K d h t : ℝ} (pt : 0<t) (bound : h ≤ 0.8661)
    (z : K ≤ 0.4837*|d|) :
    1.008*(K+h*t) ≤ Real.sqrt (d^2+t^2) := by
  apply le_trans (b:=1.008*(0.4837*|d|+0.8661*t))
  · linarith only [z,mul_le_mul_of_nonneg_right bound pt.le]
  apply le_sqrt_of_sq_le
  have r := sq_nonneg (0.8661*|d| - 0.4837*t)
  have c := sq_abs d
  have v : |d| ^ 2 = d^2 := c
  have cs : (0.4837*|d|+0.8661*t)^2 ≤
      (0.4837^2+0.8661^2)*(d^2+t^2) := by
    linarith only [r,v]
  linarith only [cs,sq_nonneg d,sq_nonneg t]

variable {a h x y u p q v w : ℝ}

structure Shear (a h x y u p q v w : ℝ) : Prop where
  height : 0 < h
  altitude : h ≤ 0.8661
  below : 0 < u
  above : 0 < v
  wide : width w (fun i => family a h x y u p q v i 0)
  meets : 0 ≤ v*y+u*q ∧ v*y+u*q ≤ h*(u+v)
  gap : (1+|p-x|)*w ≤ 0.4837*|q-y|

theorem shear (m : Shear a h x y u p q v w) :
    1.008 ≤ number (hull (family a h x y u p q v)) :=
  estimate m.height m.below m.above (by norm_num) m.wide m.meets
    (cost (add_pos m.below m.above) m.altitude m.gap)

theorem slab (ph : 0<h) (hh : h ≤ 0.8661) (pu : 0<u) (pv : 0<v)
    (pa : 0≤a ∧ a≤1) (px : 0≤x ∧ x≤1) (pp : 0≤p ∧ p≤1)
    (cross : 0 ≤ v*y+u*q ∧ v*y+u*q ≤ h*(u+v))
    (wide : 4.14 ≤ |q-y| ∨ (|p-x| ≤ 0.1 ∧ 2.28 ≤ |q-y|)) :
    Shear a h x y u p q v 1 := by
  have k (i) : 0≤family a h x y u p q v i 0 ∧ family a h x y u p q v i 0≤1 := by
    fin_cases i <;> norm_num [family] <;> assumption
  refine ⟨ph,hh,pu,pv,?_,cross,?_⟩
  · intro i j;linarith only [k i,k j]
  rcases wide with w|w
  · have t : |p-x|≤1 := by rw [abs_le];constructor <;> linarith only [px,pp]
    linarith only [w,t]
  linarith only [w]
#print axioms shear
#print axioms slab
end Five.Hunt15

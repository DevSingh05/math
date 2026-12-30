import Offset14Cost
import Offset14Host
noncomputable section
namespace Five.Offset14
open Tetra
set_option maxHeartbeats 4700000
set_option maxRecDepth 26000
structure Data (x y u v h b a : ℝ) : Prop where
  large : 0 < a
  small : a ≤ 0.055
  px : 0 ≤ x
  py : a/2 ≤ y
  norm : x^2+y^2=a^2
  next : u^2+v^2 ≤ a^2
  low : 1.095 ≤ h
  high : h ≤ 1.118
  near : h-0.04*a ≤ b
  top : b ≤ 1.12
  room : Room a h
variable {x y u v h b a : ℝ}

lemma Data.abs (g : Data x y u v h b a) :
    x ≤ a ∧ 0 ≤ y ∧ y ≤ a ∧ |u| ≤ a ∧ |v| ≤ a ∧ 1.092 ≤ b := by
  obtain ⟨p,z,_,t,d,e,l,_,f,_⟩ := g
  refine ⟨le_of_sq_le_sq (by nlinarith) p.le,by linarith,le_of_sq_le_sq (by nlinarith) p.le,
    le_of_sq_le_sq (by rw [sq_abs];nlinarith) p.le,
    le_of_sq_le_sq (by rw [sq_abs];nlinarith) p.le,by linarith⟩
lemma Data.bounds (g : Data x y u v h b a) : 1.482 ≤ W h y ∧ W h y ≤ 1.538 ∧ W h y^2=h^2+(1+y)^2 :=
    range g.low g.high g.abs.2.1 (g.abs.2.2.1.trans g.small)
lemma Data.estimates (g : Data x y u v h b a) :
    0.638 ≤ K h y ∧ K h y ≤ 0.691 ∧ -0.16 ≤ P h y ∧ P h y ≤ -0.08 ∧
    0.515*y ≤ h*(P h y-P h 0) :=
  basic g.low g.high g.abs.2.1 (g.abs.2.2.1.trans g.small)
lemma Data.vertical (g : Data x y u v h b a) :
    0 ≤ Z-K h y*x ∧ 0 ≤ Z+K h y*x ∧ Z+K h y*x ≤ 0.92 := by
  obtain ⟨k,l,_⟩ := g.estimates
  have t := mul_le_mul l (g.abs.1.trans g.small) g.px (by norm_num)
  have w := mul_nonneg (by linarith only [k] : 0 ≤ K h y) g.px
  unfold Z s
  split_ands <;> linarith only [Ana12.tlo,Ana12.thi,t,w]
lemma Data.margin (g : Data x y u v h b a) {j l : ℝ} (fj : F x y a ≥ j) (gl : G x y a ≥ l)
    (lj : |j| ≤ a) (ll : |l| ≤ a) :
    (m+j)*(Z+K h y*x) ≤ (h-0.04*a)*(m+P h y) ∧
    (m+l)*(Z-K h y*x) ≤ (h-0.04*a)*(m+P h y) := by
  obtain ⟨k,e,_,p,a1⟩ := g.estimates
  have b1 := base g.low g.high g.large.le g.room
  have z : 0.872 ≤ Z ∧ Z ≤ 0.873 := by
    unfold Z s;constructor <;>linarith only [Ana12.thi,Ana12.tlo]
  have f1 : (m+j)*K h y ≤ 0.48 := by
    have f := mul_le_mul (show m+j ≤ 0.694 by unfold m;linarith only [abs_le.mp lj,g.small]) e
      (by linarith only [k]) (by norm_num)
    linarith
  have g1 : 0.37 ≤ (m+l)*K h y := by
    have f := mul_le_mul (show 0.583 ≤ m+l by unfold m;linarith only [abs_le.mp ll,g.small]) k
      (by norm_num) (by linarith only [abs_le.mp ll,g.small,show m=0.638995079 from rfl])
    linarith
  have ey : y*Z ≤ 0.873*y := by rw [mul_comm];exact mul_le_mul_of_nonneg_right z.2 g.abs.2.1
  have ey' := mul_le_mul_of_nonneg_right z.1 g.large.le
  have mw : 0.04*a*(m+P h y) ≤ 0.0224*a := by
    unfold m; linarith only [mul_le_mul_of_nonneg_left p g.large.le,g.large]
  unfold F at fj;unfold G at gl
  constructor
  · linarith only [b1,a1,mul_le_mul_of_nonneg_right fj (by linarith : 0≤Z),
      mul_le_mul_of_nonneg_right f1 g.px,ey,ey',mw,mul_le_mul_of_nonneg_right z.1 g.px,
      g.px,g.large,g.abs.2.1]
  linarith only [b1,a1,mul_le_mul_of_nonneg_right gl (by linarith : 0≤Z),
    mul_le_mul_of_nonneg_right g1 g.px,ey,ey',mw,mul_le_mul_of_nonneg_right z.2 g.px,
    g.px,g.large,g.abs.2.1]

def TX (h y b v : ℝ) := r-s*(h*(1-v)+(1+y)*b)/W h y
def TY (x y h b u v : ℝ) := s*(u+x*((1+y)*(v-1)+h*b)/(W h y)^2)

lemma Data.other (g : Data x y u v h b a) :
    -0.57 ≤ TX h y b v ∧ TX h y b v ≤ -0.1 ∧ |TY x y h b u v| ≤ 0.065 := by
  obtain ⟨px,py,vy,pu,pv,b0⟩ := g.abs
  have v0 := abs_le.mp (pv.trans g.small)
  have u0 := pu.trans g.small
  have h0 := g.low;have h1 := g.high;have b1 := g.top
  have yu := vy.trans g.small
  obtain ⟨l,w,e⟩ := g.bounds
  have pw : 0 < W h y := by linarith
  have c : h*(1-v)+(1+y)*b ≤ W h y*1.54 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,e]
    have d : (1-v)^2+b^2 ≤ 1.54^2 := by nlinarith [v0.1,v0.2]
    linarith only [sq_nonneg (h*b-(1+y)*(1-v)),
      mul_le_mul_of_nonneg_left d (show 0 ≤ h^2+(1+y)^2 by positivity)]
  have z : h*(1-v)+(1+y)*b ≥ 2 := by nlinarith [v0.2]
  have za : |(1+y)*(v-1)+h*b| ≤ 0.32 := by rw [abs_le];constructor <;> nlinarith [v0.1,v0.2]
  have m1 : |x*((1+y)*(v-1)+h*b)/(W h y)^2| ≤ 0.009 := by
    rw [abs_div,abs_of_pos (sq_pos_of_pos pw),abs_mul,abs_of_nonneg g.px,div_le_iff₀ (sq_pos_of_pos pw)]
    nlinarith only [l,mul_le_mul (px.trans g.small) za (abs_nonneg _) (by norm_num)]
  unfold TX TY s r
  refine ⟨?_,?_,?_⟩
  · field_simp;linarith only [c,pw]
  · field_simp;linarith only [z,w]
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1.00722384)]
  linarith only [u0,m1,abs_add_le u (x*((1+y)*(v-1)+h*b)/(W h y)^2)]
#print axioms Data.margin
#print axioms Data.other
end Five.Offset14

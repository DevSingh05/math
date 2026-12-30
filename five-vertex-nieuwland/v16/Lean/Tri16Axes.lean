import Tri16Sign
/-! Two orthonormal frames from unnormalized directions. The opening
contains the selected triangle without foreshortening. -/
noncomputable section
namespace Five.Tri16
open Tetra FourVertex Tetra.Expansion Real Shadow9
open scoped RealInnerProductSpace
set_option maxRecDepth 34000
set_option maxHeartbeats 5000000

def size (x : Space) := ⟪x,x⟫
def cross (d e : Space) := size d*size e-⟪d,e⟫^2
def along (d e : Space) := size d • e-⟪d,e⟫ • d
def unit (x : Space) (l : ℝ) := l⁻¹ • x

lemma eval (x : Space) (l : ℝ) (v : Space) : ⟪unit x l,v⟫=⟪x,v⟫/l := by
  rw [unit,real_inner_smul_left,div_eq_inv_mul]
lemma along_dot (d e : Space) : ⟪along d e,d⟫=0 := by
  rw [along,inner_sub_left,real_inner_smul_left,real_inner_smul_left,real_inner_comm d e,size]
  ring
lemma along_dot' (d e : Space) : ⟪along d e,e⟫=cross d e := by
  rw [along,inner_sub_left,real_inner_smul_left,real_inner_smul_left,cross,size,size]
  ring
lemma length (d e : Space) : size (along d e) = size d * cross d e := by
  rw [size,show ⟪along d e,along d e⟫=⟪along d e,size d • e-⟪d,e⟫ • d⟫ from rfl,
    inner_sub_right,real_inner_smul_right,real_inner_smul_right,along_dot,along_dot']
  ring
lemma wedge_sq (d e : Space) : size (wedge d e)=cross d e := by
  unfold size cross
  rw [real_inner_self_eq_norm_sq,lagrange]
  simp [size]
lemma ort (d e : Space) : ⟪along d e,wedge d e⟫=0 := by
  unfold along
  rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left]
  have h : ⟪e,wedge d e⟫=0 := by simp [dot,wedge];ring
  have g : ⟪d,wedge d e⟫=0 := by simp [dot,wedge];ring
  rw [h,g];ring

lemma scaled {x y : Space} {l h r t : ℝ}
    (pl : 0<l) (ph : 0<h) (xx : size x=l^2) (yy : size y=h^2)
    (xy : ⟪x,y⟫=0) (pr : r^2=1) (pt : t^2=1) :
    Ortho2 (unit (r • x) l) (unit (t • y) h) := by
  unfold size at xx yy
  simp only [Ortho2,unit,real_inner_smul_left,real_inner_smul_right,xx,yy,xy,mul_zero]
  refine ⟨?_,?_,trivial⟩ <;> field_simp <;> first | linarith only [pr] | linarith only [pt]

lemma host {d e : Space} {l h : ℝ} (pl : 0<l) (ph : 0<h)
    (b : size d=l^2) (a : cross d e=h^2) :
    Ortho2 (unit d l) (unit (along d e) (l*h)) := by
  simpa only [one_smul] using scaled pl (mul_pos pl ph) b
    (show size (along d e)=(l*h)^2 by rw [length,b,a,mul_pow])
    (by rw [real_inner_comm,along_dot]) (by norm_num : (1:ℝ)^2=1) (by norm_num : (1:ℝ)^2=1)

lemma plug {d e : Space} {l h r t : ℝ} (pl : 0<l) (ph : 0<h)
    (b : size d=l^2) (a : cross d e=h^2) (pr : r^2=1) (pt : t^2=1) :
    Ortho2 (unit (r • along d e) (l*h)) (unit (t • wedge d e) h) :=
  scaled (mul_pos pl ph) ph (by rw [length,b,a,mul_pow])
    (by rw [wedge_sq,a]) (ort d e) pr pt
#print axioms host
#print axioms plug
end Five.Tri16

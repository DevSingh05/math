import AngleAttempt
/-! A thin plate with a freely skewed apex. Rotate the host around the
long chord to expose the full transverse distance of the apex. -/
noncomputable section
namespace Five.Strip10
open Tetra Tetra.Expansion FourVertex Real
open scoped RealInnerProductSpace
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

def s : ℝ := 1.01
def axis : Space := !₂[1,0,0]
def side : Space := !₂[0,1,0]
def A (b c : ℝ) : Space := !₂[0,b,c]
def C (b c : ℝ) : Space := !₂[0,c,-b]
def D (b c t : ℝ) : Space := !₂[t,8/17*b,8/17*c]

structure Data where
  P : Solid
  b : ℝ
  x : ℝ
  y : ℝ
  z : ℝ
  pb : 0 < b
  thin : b ≤ 1/64
  px : 0 ≤ x
  ux : x ≤ 1
  high : 0 < z
  tip : P 4 = !₂[x,y,z]
  foot : ∀ i, i ≠ 4 → (0 ≤ P i 0 ∧ P i 0 ≤ 1) ∧ |P i 1| ≤ b ∧ P i 2=0
  left : (0:Space) ∈ hull P
  right : axis ∈ hull P

def Plate (d : Data) : Prop :=
  ∀ x y : ℝ, 0.4 ≤ x → x ≤ 0.6 → |y| ≤ 0.92*d.b → (x,y) ∈ panel d.P axis side

namespace Data
variable (d : Data)
def H := √(d.y^2+d.z^2)
def u := d.y/d.H
def v := d.z/d.H
lemma pos : 0 < d.H := sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos d.high))
lemma sq : d.H^2 = d.y^2+d.z^2 := sq_sqrt (by positivity)
lemma unit : d.u^2+d.v^2=1 := by
  rw [u,v,div_pow,div_pow,←add_div,div_eq_iff (pow_ne_zero 2 d.pos.ne'),one_mul,sq]
lemma hu : |d.u| ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs];linarith only [d.unit,sq_nonneg d.v]
lemma hv : |d.v| ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs];linarith only [d.unit,sq_nonneg d.u]
lemma forward : ⟪A d.u d.v,d.P 4⟫=d.H := by
  rw [tip]
  simp only [A,Five.triple,zero_mul,zero_add]
  unfold u v
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,div_eq_iff d.pos.ne']
  linarith only [d.sq]
lemma normal : ⟪C d.u d.v,d.P 4⟫=0 := by
  rw [tip]
  simp only [C,Five.triple,u,v]
  ring
lemma first (p : Space) : ⟪axis,p⟫=p 0 := by
  simp [axis,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three]
lemma host : Ortho2 axis (A d.u d.v) := by
  simp only [Ortho2,A,axis,Five.triple]
  refine ⟨by norm_num,by linarith only [d.unit],by ring⟩
lemma plug : Ortho2 (A d.u d.v) (C d.u d.v) := by
  simp only [Ortho2,A,C,Five.triple]
  refine ⟨by linarith only [d.unit],by linarith only [d.unit],by ring⟩
lemma tall {t : ℝ} (ht : t^2=(15/17:ℝ)^2) : Ortho2 (C d.u d.v) (D d.u d.v t) := by
  simp only [Ortho2,D,C,Five.triple]
  refine ⟨by linarith only [d.unit],by linarith only [ht,d.unit],by ring⟩
lemma decomp (p : Space) (t : ℝ) :
    ⟪D d.u d.v t,p⟫=t*p 0+(8/17)*⟪A d.u d.v,p⟫ := by
  simp [D,A,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three]
  ring
lemma horizontal {i : Vertex} (h : i ≠ 4) :
    |⟪A d.u d.v,d.P i⟫| ≤ d.b ∧ |⟪C d.u d.v,d.P i⟫| ≤ d.b := by
  obtain ⟨_,b,e⟩ := d.foot i h
  simp [A,C,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three,e,abs_mul]
  constructor
  · exact (mul_le_of_le_one_right (abs_nonneg _) d.hu).trans b
  · exact (mul_le_of_le_one_right (abs_nonneg _) d.hv).trans b

lemma bridge {r : Space} (m : r ∈ hull d.P) :
    shot axis (A d.u d.v) r ∈ panel d.P axis (A d.u d.v) := by
  obtain ⟨F,_,q⟩ := frame d.host
  rw [←plane_hull _ _ _ _ q,←q]
  exact ⟨r,m,rfl⟩

lemma box {a X Y : ℝ} (x0 : 0 ≤ X) (x1 : X ≤ 1-a)
    (y0 : 0 ≤ Y) (y1 : Y ≤ a*d.H) :
    (a*d.x+X,Y) ∈ panel d.P axis (A d.u d.v) := by
  have l := d.bridge d.left
  have r := d.bridge d.right
  have m := corner (P:=d.P) (a:=axis) (b:=A d.u d.v) 4
  rw [shot,first,d.forward,d.tip] at m
  simp [shot] at l
  simp only [shot,axis,A,Five.triple] at r
  norm_num at r
  rw [mul_comm a]
  apply Radial.rectangle (convex_convexHull ℝ _) _ _ _ l r _ d.px d.ux d.pos _ _ x0 x1 y0 y1
  exact m
end Data
end Five.Strip10

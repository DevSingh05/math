import Core16Involution
/-! When all three equatorial images are prescribed, the exchange
has only one possible scale. Allow either sign on the normal. -/
noncomputable section
namespace Five.Core16
open Tetra FourVertex Real
set_option maxHeartbeats 4800000
set_option maxRecDepth 27000
variable {a h x y u p q v s k l d e : ℝ}

lemma energy (f : Lens s k l d e) : (s^2-1)*e^2=k^2*s^2 := by
  have e1 := congrArg (fun t => t*e^2) f.first
  have e2 := congrArg (fun t => k^2*t) f.last
  have e3 := congrArg (fun t : ℝ => t^2) f.dot
  linarith only [e1,e2,e3]

lemma fixed (f : Lens s k 1 d e) (p : 0≤k) : s=rate k := by
  have eq : (s^2-1)^2=(k*s)^2 := by
    rw [show s^2-1=e^2 by linarith only [f.last],mul_pow]
    have w := energy f
    rw [show s^2-1=e^2 by linarith only [f.last]] at w
    linarith only [w]
  have z := (sq_eq_sq₀ (show 0≤s^2-1 by linarith only [f.last,sq_nonneg e])
    (mul_nonneg p f.pos.le)).mp eq
  have t : s≤rate k := (order p f.pos).mpr (by linarith only [z])
  by_contra no
  have y := lt_of_le_of_ne t no
  have m : 0<rate k-k := by
    apply pos_of_mul_pos_left _ (rate_pos p).le
    linarith only [rate_sq k]
  linarith only [rate_sq k,z,mul_pos (sub_pos.mpr y) (add_pos m f.pos)]

/-- Raw coefficients of a planar affine image before identifying the camera. -/
def Exchange (a h s : ℝ) :=
  0<s ∧ ∃ b c d j k l r t : ℝ,
    b^2+c^2+d^2=s^2 ∧ j^2+k^2+l^2=s^2 ∧ b*j+c*k+d*l=0 ∧
    r=1 ∧ t=0 ∧ b+r=0 ∧ j+t=0 ∧ b*a+c*h+r=a ∧ j*a+k*h+t=h

theorem exact_scale (ph : 0<h) (pk : 0≤k) (f : k*h=1-2*a) :
    Exchange a h s ↔ s=rate k := by
  constructor
  · rintro ⟨pos,b,c,d,j,m,n,r,t,first,last,dot,rfl,rfl,x,y,z,w⟩
    have b0 : b= -1 := by linarith only [x]
    have j0 : j=0 := by linarith only [y]
    have c0 : c= -k := by
      apply mul_right_cancel₀ ph.ne'
      rw [b0] at z;linarith only [z,f]
    have m0 : m=1 := by
      apply mul_right_cancel₀ ph.ne'
      rw [j0] at w;linarith only [w]
    rw [b0,c0] at first
    rw [j0,m0] at last
    rw [b0,j0,c0,m0] at dot
    exact fixed (d:=d) (e:=n) ⟨pos,by linarith only [first],by linarith only [last],
      by linarith only [dot]⟩ pk
  rintro rfl
  have r := rates pk
  refine ⟨r.pos,-1,-k,run k,0,1,rise k,1,0,?_,?_,?_,rfl,rfl,?_,?_,?_,?_⟩
  all_goals linarith only [r.first,r.last,r.dot,f]
#print axioms exact_scale
end Five.Core16

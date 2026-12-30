import Tilt18Allocation
/-! Compute the two normalized frame pairs from raw segment vectors. -/
noncomputable section
namespace Five.Tilt18
open Tetra FourVertex Tetra.Expansion Real Chord15
open Shadow9 (wedge dot)
open Tri16 (size along cross eval unit)
open scoped RealInnerProductSpace
set_option maxHeartbeats 5400000
set_option maxRecDepth 33000
variable {P : Solid} {A B U V : Space} {L H D R s g Z f : ℝ}

lemma reverse {a b : Space} (p : Ortho2 a b) : Ortho2 b a :=
  ⟨p.2.1,p.1,by rw [real_inner_comm,p.2.2]⟩

lemma axis (u v i j : Space) : shot u v j-shot u v i=(⟪u,j-i⟫,⟪v,j-i⟫) := by
  ext <;> simp [shot,inner_sub_right]

lemma frames (meet : Meets P)
    (l : 0<L) (h : 0<H) (d : 0<D) (r : 0<R) (ps : 0<s)
    (i j k m : Vertex)
    (side : P j-P i = B) (long : P m-P k=A)
    (poles : P 4-P 3 = U)
    (el : size A=L^2) (eh : cross A B=H^2) (eg : ⟪A,B⟫=g)
    (ed : size U=D^2) (er : cross U V=R^2)
    (sign : f^2=1) {w : ℝ}
    (wide : ∀ u ∈ base, ∀ v ∈ base, f*⟪wedge U V,P u-P v⟫ ≤ w)
    (high : ∀ u ∈ base, ∀ v ∈ base,
      ⟪along U V,P u-P v⟫ - g*D/H*(f*⟪wedge U V,P u-P v⟫) ≤ Z)
    (cost : s*(Z+L^2*(w*D/H)) ≤ L*D*R) : Witness P s := by
  let n := unit A L
  let c := unit (along A B) (L*H)
  let u := unit (f • wedge U V) R
  let v := unit (along U V) (D*R)
  have a : Ortho2 c n := reverse (Tri16.host l h el eh)
  have b : Ortho2 u v := by
    have q := reverse (Tri16.plug d r ed er (by norm_num : (1:ℝ)^2=1) sign)
    rw [one_smul] at q;exact q
  have x (z : Space) : R*⟪u,z⟫=f*⟪wedge U V,z⟫ := by
    rw [eval,real_inner_smul_left,mul_div_cancel₀ _ r.ne']
  have y (z : Space) : D*R*⟪v,z⟫=⟪along U V,z⟫ := by
    rw [eval,mul_div_cancel₀ _ (mul_pos d r).ne']
  refine allocate (g:=g) meet a b l h d r ps i j k m ?_ ?_ ?_ ?_ ?_ ?_ cost
  · rw [axis,side,eval,eval,Tri16.along_dot',eh,eg]
    ext <;> dsimp;field_simp
  · rw [axis,long,eval,eval,Tri16.along_dot,zero_div,show ⟪A,A⟫=L^2 from el]
    ext <;> simp;field_simp
  · rw [poles,eval,real_inner_smul_left]
    have z : ⟪wedge U V,U⟫=0 := by simp [dot,wedge];ring
    rw [z,mul_zero,zero_div]
  · rw [poles,eval,Tri16.along_dot,zero_div]
  · intro i a j b;rw [x];exact wide i a j b
  intro i a j b;rw [x,y];exact high i a j b

#print axioms frames
end Five.Tilt18

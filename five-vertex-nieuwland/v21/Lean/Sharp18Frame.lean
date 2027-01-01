import Sharp18Cost
/-! Tilt around a raw equatorial edge. Scale both planar rows by the
same factor before eliminating the two translations. -/
noncomputable section
namespace Five.Sharp18
open Tetra FourVertex Real Tetra.Expansion
open Focus18 (s Edge raw)
open scoped RealInnerProductSpace
set_option maxHeartbeats 4800000
set_option maxRecDepth 30000

def H (t : ℝ) (F G Z : Space) := -(s⁻¹ • (F + Core16.Slide.K t • G - Core16.Slide.D t • Z))
def V (t : ℝ) (G Z : Space) := s⁻¹ • (Core16.Slide.L t • G + Core16.Slide.E t • Z)
lemma lens (t : ℝ) : Core16.Lens s (Core16.Slide.K t) (Core16.Slide.L t) (Core16.Slide.D t) (Core16.Slide.E t) := Core16.Slide.lens _

variable {a b h x y r : ℝ} {F G Z O : Space}
lemma unit (θ : ℝ) (f : Ortho2 F G) (g : Ortho2 F Z) (t : ⟪G,Z⟫=0) :
    Ortho2 (H θ F G Z) (V θ G Z) := by
  have fg : ⟪G,F⟫=0 := by rw [real_inner_comm,f.2.2]
  have zf : ⟪Z,F⟫=0 := by rw [real_inner_comm,g.2.2]
  have zg : ⟪Z,G⟫=0 := by rw [real_inner_comm,t]
  simp only [H,V,inner_neg_left,inner_neg_right,Ortho2,real_inner_smul_left,real_inner_smul_right,
    inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    f.1,f.2.1,g.2.1,f.2.2,g.2.2,t,fg,zf,zg]
  have ps := (lens θ).pos
  split_ands <;> field_simp <;> linarith only [(lens θ).first,(lens θ).last,(lens θ).dot]


lemma put (θ : ℝ) {P : Solid} (g : Edge a b h) (pr : 0<r)
    (f : Ortho2 (r⁻¹ • F) (r⁻¹ • G))
    (w : Ortho2 (r⁻¹ • F) Z) (t : ⟪r⁻¹ • G,Z⟫=0)
    (A B C : Vertex) (o : P A=O)
    (left : raw F O (P B)=a+b) (base : raw G O (P B)=0)
    (right : raw F O (P C)=a) (top : raw G O (P C)=h)
    (all : ∀ i, inside a b h θ (raw F O (P i)) (raw G O (P i)) (r*⟪Z,P i⟫)) :
    Witness P s := by
  let U := r⁻¹ • F
  let W := r⁻¹ • G
  let D : Plane := ((a+b)/r+2*⟪U,O⟫+Core16.Slide.K θ*⟪W,O⟫,(1-Core16.Slide.L θ)*⟪W,O⟫)
  let L := shot U W O
  have frame (i) : shot U W (P i) = L+((raw F O (P i)/r,raw G O (P i)/r) : Plane) := by
    ext <;> simp [L,U,W,raw,inner_sub_right,shot,real_inner_smul_left] <;> field_simp <;> ring
  let S := panel P U W
  have p : L ∈ S := by unfold L;rw [←o];exact Five.corner A
  have q : L+(((a+b)/r,0):Plane) ∈ S := by
    have m : shot U W (P B) ∈ S := Five.corner B
    rwa [frame,left,base,zero_div] at m
  have u : L+((a/r,h/r):Plane) ∈ S := by
    have m : shot U W (P C) ∈ S := Five.corner C
    rwa [frame,right,top] at m
  refine ⟨U,W,H θ U W Z,V θ W Z,D,f,unit θ f w t,?_⟩
  intro i
  let X := a+b-raw F O (P i) - Core16.Slide.K θ*raw G O (P i) + Core16.Slide.D θ*(r*⟪Z,P i⟫)
  let Y := Core16.Slide.L θ*raw G O (P i) + Core16.Slide.E θ*(r*⟪Z,P i⟫)
  have cost : 0≤Y ∧ a*Y≤h*X ∧ h*X+b*Y≤h*(a+b) := all i
  have id : s • shot (H θ U W Z) (V θ W Z) (P i)+D=L+((X/r,Y/r):Plane) := by
    have ps := (lens θ).pos
    ext <;> simp only [D,X,Y,H,V,U,W,shot,L,raw,inner_neg_left,inner_sub_right,
      Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul,
      inner_add_left,inner_sub_left,real_inner_smul_left] <;> field_simp <;> ring
  rw [id]
  apply Five.triangle (convex_convexHull ℝ _) _ _ _ p q u
  all_goals simp only [area,Prod.fst_add,Prod.snd_add,add_sub_cancel_left]
  all_goals field_simp
  · nlinarith only [g.lo,g.w,mul_pos (show 0<a+b by linarith only [g.w])
      (show 0<h by linarith only [g.lo])]
  · linarith only [mul_nonneg (show 0≤a+b by linarith only [g.w]) cost.1]
  · linarith only [cost.2.2]
  linarith only [cost.2.1]
#print axioms put
end Five.Sharp18

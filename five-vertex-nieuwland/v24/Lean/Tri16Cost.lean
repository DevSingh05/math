import Tri16Axes
/-! A polynomial test for fitting all five projected points into a triangle
selected in three dimensions. The two signs are independent. -/
noncomputable section
namespace Five.Tri16
open Tetra FourVertex Tetra.Expansion Real Shadow9
open scoped RealInnerProductSpace
set_option maxRecDepth 37000
set_option maxHeartbeats 6000000

def rowX (P : Solid) (d e : Space) (f : ℝ) (i : Vertex) := f*⟪along d e,P i⟫
def rowY (P : Solid) (d e : Space) (g : ℝ) (i : Vertex) := g*⟪wedge d e,P i⟫

def checks (P : Solid) (h w d e : Space) (s f g : ℝ) : Prop :=
  let X := rowX P d e f
  let Y := rowY P d e g
  ∀ i j k, compare (s*(X j-X i)) (s*(⟪h,w⟫*Y i+(size h-⟪h,w⟫)*Y j-size h*Y k))
    (cross h w) (size d) (size h*cross h w*size d*cross d e)

structure Valid (P : Solid) (i j k : Vertex) (d e : Space) (s f g : ℝ) : Prop where
  x : f^2=1
  y : g^2=1
  base : 0<size (P j-P i)
  triangle : 0<cross (P j-P i) (P k-P i)
  line : 0<size d
  transverse : 0<cross d e
  price : checks P (P j-P i) (P k-P i) d e s f g

lemma axis_fee (A : Plane) (s a X Y U V T W : ℝ) {L N D R : ℝ}
    (pl : 0<L) (pn : 0<N) (pd : 0<D) (pr : 0<R) :
    let B : Plane := A+(L,0)
    let C : Plane := A+(a/L,N/L)
    let project := fun x y : ℝ => s • ((x/(D*R),y/R):Plane)
    0 ≤ area B C (project U V) + area C A (project X Y) + area A B (project T W) ↔
    compare (s*(U-X)) (s*(a*Y+(L^2-a)*V-L^2*W)) (N^2) (D^2) (L^2*N^2*D^2*R^2) := by
  dsimp only
  rw [←mul_pow,←mul_pow,←mul_pow,compare_iff pn pd (by positivity)]
  rw [←mul_le_mul_iff_right₀ (show 0<L*D*R by positivity),mul_zero]
  simp only [area,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  field_simp
  constructor
  · intro t;apply le_of_mul_le_mul_left _ pl;linarith only [t]
  intro t;linarith only [mul_le_mul_of_nonneg_left t pl.le]

theorem project {P : Solid} {i j k : Vertex} {d e : Space} {s f g : ℝ}
    (t : Valid P i j k d e s f g) : Witness P s := by
  let h := P j-P i
  let w := P k-P i
  let L := √(size h)
  let N := √(cross h w)
  let D := √(size d)
  let R := √(cross d e)
  let a := ⟪h,w⟫
  have l : 0<L := sqrt_pos.mpr t.base
  have n : 0<N := sqrt_pos.mpr t.triangle
  have p : 0<D := sqrt_pos.mpr t.line
  have r : 0<R := sqrt_pos.mpr t.transverse
  have el : size h=L^2 := (sq_sqrt t.base.le).symm
  have en : cross h w=N^2 := (sq_sqrt t.triangle.le).symm
  have ep : size d=D^2 := (sq_sqrt t.line.le).symm
  have er : cross d e=R^2 := (sq_sqrt t.transverse.le).symm
  let H := unit h L
  let B := unit (along h w) (L*N)
  let X := unit (f • along d e) (D*R)
  let Y := unit (g • wedge d e) R
  let A := shot H B (P i)
  have m : shot H B (P j) = A+(L,0) := by
    have q : shot H B (P j)-A=(L,0) := by
      ext
      · change ⟪H,P j⟫-⟪H,P i⟫=L
        rw [←inner_sub_right,eval,show ⟪h,P j-P i⟫=L^2 from el,div_eq_iff l.ne']
        ring
      change ⟪B,P j⟫-⟪B,P i⟫=0
      rw [←inner_sub_right,eval,show P j-P i=h from rfl,along_dot,zero_div]
    exact (sub_eq_iff_eq_add.mp q).trans (add_comm _ _)
  have b : shot H B (P k) = A+(a/L,N/L) := by
    have q : shot H B (P k)-A=(a/L,N/L) := by
      ext
      · change ⟪H,P k⟫-⟪H,P i⟫=a/L
        rw [←inner_sub_right,eval]
      change ⟪B,P k⟫-⟪B,P i⟫=N/L
      rw [←inner_sub_right,eval,show P k-P i=w from rfl,along_dot',en]
      field_simp
    exact (sub_eq_iff_eq_add.mp q).trans (add_comm _ _)
  refine Support8.give (host l n el en) (plug p r ep er t.x t.y)
    (Five.corner i) (Five.corner j) (Five.corner k) ?_ ?_
  · rw [m,b]
    change 0 < area A (A+(L,0)) (A+(a/L,N/L))
    simpa only [area,Prod.fst_add,Prod.snd_add,add_sub_cancel_left,zero_mul,sub_zero] using
      mul_pos l (div_pos n l)
  intro u v z
  rw [m,b]
  have eq (i : Vertex) : shot X Y (P i) =
      (rowX P d e f i/(D*R),rowY P d e g i/R) := by
    simp only [shot,X,Y,eval,real_inner_smul_left,rowX,rowY]
  change 0 ≤ area (A+(L,0)) (A+(a/L,N/L)) (s • shot X Y (P u)) +
    area (A+(a/L,N/L)) A (s • shot X Y (P v)) + area A (A+(L,0)) (s • shot X Y (P z))
  rw [eq,eq,eq]
  apply (axis_fee A s a _ _ _ _ _ _ l n p r).mpr
  rw [←el,←en,←ep,←er]
  exact t.price v u z
#print axioms project
end Five.Tri16

import Line20
/-! Five-point lifting at an arbitrary pair of views. Contact is allowed.
The missing moving depths are recovered from a single line metric.
The squared separation of any two projected vertices is retained. -/
noncomputable section
namespace Five.Lift20
open Tetra FourVertex Tetra.Expansion Real Add18
open scoped RealInnerProductSpace
set_option maxHeartbeats 5800000
set_option maxRecDepth 38000

variable {P W : Solid} {s : ℝ} {a b c d n : Space} {v : Plane}

def gap (P W : Solid) (s : ℝ) (n : Space) (i j : Vertex) :=
  ‖n‖^2*(s^2*‖P i-P j‖^2-‖W i-W j‖^2)+⟪n,W i-W j⟫^2

def separation (W : Solid) (n : Space) (i j : Vertex) :=
  ‖n‖^2*‖W i-W j‖^2-⟪n,W i-W j⟫^2

def Valid (P W : Solid) (s : ℝ) (n : Space) :=
  (∀ i, W i ∈ hull P) ∧ n≠0 ∧ Line20.along (gap P W s n)

def certificate (P : Solid) (s : ℝ) :=
  ∃ W n, Valid P W s n

def Mapped (P W : Solid) (s : ℝ) (a b c d : Space) (v : Plane) :=
  ∀ i, shot a b (W i)=s • shot c d (P i)+v

lemma translated (m : Mapped P W s a b c d v) (i j : Vertex) :
    Add18.sq a b (W i-W j)=s^2*Add18.sq c d (P i-P j) := by
  have x : ⟪a,W i-W j⟫=s*⟪c,P i-P j⟫ := by
    have u := congrArg Prod.fst (m i)
    have w := congrArg Prod.fst (m j)
    simp only [shot,Prod.fst_add,Prod.smul_fst,smul_eq_mul] at u w
    rw [inner_sub_right,inner_sub_right,u,w];ring
  have y : ⟪b,W i-W j⟫=s*⟪d,P i-P j⟫ := by
    have u := congrArg Prod.snd (m i)
    have w := congrArg Prod.snd (m j)
    simp only [shot,Prod.snd_add,Prod.smul_snd,smul_eq_mul] at u w
    rw [inner_sub_right,inner_sub_right,u,w];ring
  rw [Add18.sq,Add18.sq,x,y];ring

lemma projects (m : Mapped P W s a b c d v) (host : Ortho2 a b)
    (x : ⟪a,n⟫=0) (y : ⟪b,n⟫=0) (i j : Vertex) :
    separation W n i j = ‖n‖^2*s^2*Add18.sq c d (P i-P j) := by
  rw [separation,Line20.depth host x y,translated m];ring

lemma pack (m : Mapped P W s a b c d v) (host : Ortho2 a b) (plug : Ortho2 c d)
    (x : ⟪a,n⟫=0) (y : ⟪b,n⟫=0) : Line20.along (gap P W s n) := by
  obtain ⟨r,k,_⟩ := Add18.pythag plug
  apply (Line20.exact_test _).mpr
  refine ⟨fun i => ‖n‖*s*⟪r,P i⟫,fun i j => ?_⟩
  have e := projects m host x y i j
  rw [separation] at e
  rw [gap,←mul_sub,←inner_sub_right,mul_pow,mul_pow,←k (P i-P j)]
  linarith only [e]

theorem recover (g : Valid P W s n) :
    ∃ c d, Add18.fits P s c d ∧
      ∀ i j, separation W n i j=‖n‖^2*s^2*Add18.sq c d (P i-P j) := by
  obtain ⟨a,b,host,x,y⟩ := Line20.normal n g.2.1
  obtain ⟨z,h⟩ := (Line20.exact_test _).mp g.2.2
  have pn := norm_pos_iff.mpr g.2.1
  let V := fun i => shot a b (W i)
  have f (i j) : s^2*‖P i-P j‖^2 =
      ((V i).1-(V j).1)^2+((V i).2-(V j).2)^2+(z i/‖n‖-z j/‖n‖)^2 := by
    simp only [V,shot,←inner_sub_right,←sub_div,div_pow]
    apply mul_left_cancel₀ (show ‖n‖^2≠0 by positivity)
    rw [mul_add (‖n‖^2),mul_div_cancel₀ _ (sq_pos_of_pos pn).ne']
    have l := Line20.depth host x y (W i-W j)
    have e := h i j
    rw [gap] at e
    rw [Add18.sq] at l
    linarith only [e,l]
  obtain ⟨c,d,plug,w,p⟩ := Length20.realize (V:=V) (z:=fun i => z i/‖n‖) f
  have m : Mapped P W s a b c d w := fun i => (p i).symm
  refine ⟨c,d,⟨plug,a,b,w,host,?_⟩,projects m host x y⟩
  intro i
  rw [p]
  exact Swivel.shot_hull P a b _ (g.1 i)

theorem equivalence : Witness P s ↔ certificate P s := by
  constructor
  · rintro ⟨a,b,c,d,t,u,v,f⟩
    obtain ⟨E,x,y⟩ := Tetra.Expansion.extend u
    have k : E 2≠0 := by
      intro z
      have l : ⟪E 2,E 2⟫=1 := by simp
      rw [z] at l;simp at l
    choose W w m using fun i => Contact13.lift_point P a b (f i)
    refine ⟨W,E 2,w,k,pack (P:=P) (W:=W) (s:=s) (v:=t) m u v ?_ ?_⟩
    · rw [←x];simp [E.inner_eq_ite]
    rw [←y];simp [E.inner_eq_ite]
  rintro ⟨W,n,g⟩
  obtain ⟨c,d,⟨p,a,b,t,h,u⟩,_⟩ := recover g
  exact ⟨a,b,c,d,t,h,p,u⟩
#print axioms projects
#print axioms recover
#print axioms equivalence
end Five.Lift20

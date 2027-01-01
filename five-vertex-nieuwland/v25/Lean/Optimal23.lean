import Cycle23
/-! Exact finite decision for the existence of any common pole fraction
and any translation in a swept triangular opening. -/
noncomputable section
namespace Five.Optimal23
open Tetra FourVertex Real Segment23 Opening23 Slide23 Hinge23
set_option maxHeartbeats 4300000
set_option maxRecDepth 30000

def first (D : Plane) := -D.2
def second (a h : ℝ) (D : Plane) := a*D.2-h*D.1
def third (a h : ℝ) (D : Plane) := (1-a)*D.2+h*D.1

def offer (a h : ℝ) (D : Plane) (Y : Vertex → Plane) :=
  Cycle23.check (A Y) (B a h Y) (Slide23.C a h Y) (first D) (second a h D) (third a h D) h

variable {a h t : ℝ} {D : Plane} {Y : Vertex → Plane}
lemma payment (w : Data) :
    room a h t (fun i => Y i-w i • D) ↔
    Cycle23.pay (A Y) (first D) w + Cycle23.pay (B a h Y) (second a h D) w +
      Cycle23.pay (Slide23.C a h Y) (third a h D) w ≤ h*(1-t) := by
  let l (i) := A Y i-first D*w i
  let m (i) := B a h Y i-second a h D*w i
  let n (i) := Slide23.C a h Y i-third a h D*w i
  have e (i j k) : price a h (fun i => Y i-w i • D) i j k = l i+m j+n k := by
    simp only [price,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      l,m,n,A,B,Slide23.C,first,second,third];ring
  unfold room
  simp only [e]
  change _ ↔ peak l+peak m+peak n≤_
  constructor
  · intro z
    obtain ⟨i,hi⟩ := Hinge23.point l
    obtain ⟨j,hj⟩ := Hinge23.point m
    obtain ⟨k,hk⟩ := Hinge23.point n
    rw [hi,hj,hk];exact z i j k
  exact fun z i j k => (add_le_add (add_le_add (atMost l i) (atMost m j)) (atMost n k)).trans z

theorem exact (ph : 0<h) :
    (∃ t, 0≤t ∧ t≤1 ∧ placeable a h t D Y) ↔ offer a h D Y := by
  have eq : first D+second a h D+third a h D=0 := by unfold first second third;ring
  rw [offer,←Cycle23.criterion eq ph]
  constructor
  · rintro ⟨l,p,u,z,k⟩
    choose w lo hi m using k
    refine ⟨l,p,u,w,fun i => ⟨lo i,hi i⟩,(payment w).mp ((translation ph).mpr ⟨z,?_⟩)⟩
    intro i
    dsimp only
    rw [←add_sub_right_comm]
    exact m i
  rintro ⟨l,p,u,w,g,m⟩
  obtain ⟨z,n⟩ := (translation ph).mp ((payment w).mpr m)
  refine ⟨l,p,u,z,fun i => ⟨w i,(g i).1,(g i).2,?_⟩⟩
  dsimp only
  rw [add_sub_right_comm];exact n i

theorem real_fit {x y u p q v : ℝ} (V : View) (ph : 0<h)
    (ok : offer a h (drift V (p-x) (q-y) (u+v)) (fun i => image V (Oblique14.family a h x y u p q v i))) :
    Witness (Oblique14.family a h x y u p q v) Grid16.trial := by
  obtain ⟨l,_,_,z,f⟩ := (exact ph).mpr ok
  let P := Oblique14.family a h x y u p q v
  refine ⟨V.a,V.b,V.c,V.d,shot V.a V.b (onPlane z)+l • shot V.a V.b (P 3),V.host,V.plug,?_⟩
  intro i
  rw [V.moving,←add_assoc,←Segment23.linear]
  exact Segment23.inside V ph (f i)
#print axioms exact
#print axioms real_fit
end Five.Optimal23

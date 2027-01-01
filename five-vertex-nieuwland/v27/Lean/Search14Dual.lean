import Search14Fan
/-! Combine three supporting rows. Their normals add to zero, so
the test is independent of translation. -/
namespace Five.Search14
open Tetra Open Vertex13
set_option maxHeartbeats 5600000
set_option maxRecDepth 28000
abbrev Shadow := Vertex → ℚ × ℚ
structure Line where
  x : ℚ
  y : ℚ
  i : Vertex
  h : ℚ

def legal (H : Shadow) (v : Line) : Prop :=
  ∀ i, v.x*(H i).1+v.y*(H i).2 ≤ v.h
instance (H v) : Decidable (legal H v) := by unfold legal;infer_instance

def first (Q : Shadow) (v : Line) := v.x*(Q v.i).1 + v.y*(Q v.i).2
def second (Q : Shadow) (v : Line) := v.x*(Q v.i).2 - v.y*(Q v.i).1

def balanced (H Q : Shadow) (a b c : Line) (r : Ray) : Prop :=
  legal H a ∧ legal H b ∧ legal H c ∧
  a.x+b.x+c.x=0 ∧ a.y+b.y+c.y=0 ∧
  first Q a+first Q b+first Q c=r.a ∧
  second Q a+second Q b+second Q c=r.b ∧
  a.h+b.h+c.h=r.c
instance (H Q a b c r) : Decidable (balanced H Q a b c r) := by unfold balanced;infer_instance

noncomputable section
def castP (X : Shadow) : Panel := fun i => ((X i).1,(X i).2)
def necessary (H Q : Shadow) (r : Ray) : Prop :=
  ∀ z : Vec, Panel13.fits (castP H) (castP Q) z → ok (z 0) (z 1) r

variable {Q H : Shadow} {a b c : Line} {r : Ray}

lemma individual (h : legal H a) {z : Vec} (f : Panel13.fits (castP H) (castP Q) z) :
    (first Q a:ℝ)*z 0+(second Q a:ℝ)*z 1+(a.x:ℝ)*z 2+(a.y:ℝ)*z 3 ≤ a.h := by
  let n : Plane := (a.x,a.y)
  have t := Panel13.support (f a.i) n
  obtain ⟨i,e⟩ := Panel13.hits (castP H) n
  rw [e] at t
  have g := (Rat.cast_le (K:=ℝ)).mpr (h i)
  simp only [n,Panel13.pay,Panel13.send,castP] at t
  unfold first second
  push_cast at g ⊢
  linarith only [g,t]

theorem combine (w : balanced H Q a b c r) : necessary H Q r := by
  obtain ⟨u,v,t,X,Y,A,B,C⟩ := w
  intro z f
  have X' := congrArg (fun x : ℚ => (x:ℝ)) X
  have Y' := congrArg (fun x : ℚ => (x:ℝ)) Y
  have A' := congrArg (fun x : ℚ => (x:ℝ)) A
  have B' := congrArg (fun x : ℚ => (x:ℝ)) B
  have C' := congrArg (fun x : ℚ => (x:ℝ)) C
  push_cast at X' Y' A' B' C'
  unfold ok
  rw [← A',← B',← C']
  linarith only [individual u f,individual v f,individual t f,
    congrArg (fun x => x*z 2) X',congrArg (fun y => y*z 3) Y']

theorem roof {t : List Ray} {d : ℚ} (h : cycle d r r t=true) (nn : 0≤d)
    (k : ∀ a ∈ r::t, necessary H Q a) (z : Vec) (f : Panel13.fits (castP H) (castP Q) z) :
    sqr z ≤ (d:ℝ) :=
  upper h (fun a m => k a m _ f) nn
#print axioms combine
#print axioms roof
end
end Five.Search14

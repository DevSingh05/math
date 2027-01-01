import Eliminate24
/-! Seven scalar inequalities per moving point. Eliminating two
local variables gives the same list of normals for every point. -/
noncomputable section
namespace Five.Seven24
open Tetra FourVertex Eliminate24 Segment23
set_option maxHeartbeats 3900000
set_option maxRecDepth 32000

abbrev Row := ℝ × ℝ × ℝ × ℝ × ℝ
def raw (W D : Plane) : List (ℝ × ℝ × Row) :=
  [(-1,0,0,0,0,0,0),(1,-1,0,0,0,0,0),
   (0,-1,0,0,1,0,0),(0,1,0,0,-1,-1,0),
   (D.2,W.2,0,-1,0,0,0),(D.1,W.1,-1,0,0,0,0),
   (-D.1-D.2,1-W.1-W.2,1,1,0,0,-1)]

def rows (W D : Plane) : List Row :=
  Eliminate24.drop (Eliminate24.drop (raw W D))

def eval2 (a b : ℝ) := push a (push b (LinearMap.id (R:=ℝ) (M:=ℝ)))
def eval3 (x a b : ℝ) := push x (eval2 a b)
def eval4 (x y a b : ℝ) := push x (eval3 y a b)

@[simp] lemma val2 (a b : ℝ) (r : ℝ × ℝ × ℝ) :
    eval2 a b r = a*r.1 + (b*r.2.1+r.2.2) := rfl
@[simp] lemma val3 (x a b : ℝ) (r : ℝ × ℝ × ℝ × ℝ) :
    eval3 x a b r = x*r.1 + eval2 a b r.2 := rfl
@[simp] lemma val4 (x y a b : ℝ) (r : Row) :
    eval4 x y a b r = x*r.1 + eval3 y a b r.2 := rfl

def member (W D Y : Plane) (a b : ℝ) :=
  ∃ l : ℝ, a ≤ l ∧ l ≤ a+b ∧ Y-l • W ∈ aperture 0 1 l D

variable {a b : ℝ} {W D Y : Plane}

theorem one :
    check (eval4 Y.1 Y.2 a b) (rows W D) ↔ member W D Y a b := by
  rw [rows,project]
  simp only [project]
  simp [check,raw,member,aperture]
  constructor
  · rintro ⟨l,w,c,d,e,f,g,h,i⟩
    refine ⟨l,by linarith,by linarith,w,?_⟩
    split_ands <;> linarith
  rintro ⟨l,k,n,w,c,d,e,f,g⟩
  exact ⟨l,w,by split_ands <;> linarith⟩

#print axioms one
end Five.Seven24

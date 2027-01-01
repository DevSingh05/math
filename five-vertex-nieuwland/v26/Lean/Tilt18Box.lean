import Tilt18Metric
/-! Interval evaluations for the dot products of the projected edges.
Computing both signed offsets independently avoids interval subtraction
of the long projected edge from itself. -/
noncomputable section
namespace Five.Tilt18
open Tetra FourVertex Real
open Grid16 (Cell I)
set_option maxHeartbeats 5500000
set_option maxRecDepth 33000
variable {a h d e t x y : ℝ} {b : Cell}
abbrev Span := Grid16.I

def add (u v : Span) : Span := ⟨u.lo+v.lo,u.hi+v.hi⟩
def power (u : Span) : Span := ⟨u.floor2,u.ceil2⟩
lemma plus {u v : Span} (p : u.has x) (q : v.has y) :
    (add u v).has (x+y) := ⟨add_le_add p.1 q.1,add_le_add p.2 q.2⟩
lemma up {u : Span} (p : u.has x) : (power u).has (x^2) := Grid16.I.powers p

def bound (b : Cell) (i : Fin 3) : Data Span :=
  let A := b.A
  let H := b.H
  let P := A.left
  let D := b.X
  let Y := b.Y
  let T := power b.T
  let q := (A.prod Y).sub (H.prod D)
  let r := (P.prod Y).sub (H.prod D)
  let l := add (power A) (power H)
  let n := add (power P) (power H)
  let z := add (A.prod T) (Y.prod q)
  let w := (((⟨1,1⟩ : Span).sub A).prod T).sub (Y.prod r)
  let f := add ((add (A.prod P) (power H)).prod T) (q.prod r)
  ![⟨⟨1,1⟩,D,add T (power Y),z,w⟩,⟨l,add (A.prod D) (H.prod Y),add (l.prod T) (power q),z,f⟩,
    ⟨n,add (P.prod D) (H.prod Y),add (n.prod T) (power r),w,f⟩] i

structure Contains (u : Data Span) (v : Data ℝ) : Prop where
  l : u.len.has v.len
  g : u.g.has v.g
  m : u.M.has v.M
  b : u.B.has v.B
  c : u.C.has v.C

lemma enclosed (f : b.contains a h d e t) (i : Fin 3) :
    Contains (bound b i) (data a h d e t i) := by
  obtain ⟨A,H,X,Y,T⟩ := f
  have P := Grid16.I.shift A
  have q := Grid16.I.minus (Grid16.I.times A Y) (Grid16.I.times H X)
  have r := Grid16.I.minus (Grid16.I.times P Y) (Grid16.I.times H X)
  have u : (⟨1,1⟩:Span).has 1 := ⟨le_rfl,le_rfl⟩
  have l := plus (up A) (up H)
  have n := plus (up P) (up H)
  have z := plus (Grid16.I.times A (up T)) (Grid16.I.times Y q)
  have w := Grid16.I.minus (Grid16.I.times (Grid16.I.minus u A) (up T)) (Grid16.I.times Y r)
  have g := plus (Grid16.I.times (plus (Grid16.I.times A P) (up H)) (up T)) (Grid16.I.times q r)
  fin_cases i
  · exact ⟨u,X,plus (up T) (up Y),z,w⟩
  · exact ⟨l,plus (Grid16.I.times A X) (Grid16.I.times H Y),plus (Grid16.I.times l (up T)) (up q),z,g⟩
  exact ⟨n,plus (Grid16.I.times P X) (Grid16.I.times H Y),plus (Grid16.I.times n (up T)) (up r),w,g⟩

def low (r : Span) := max 0 (max r.lo (-r.hi))
def high (r : Span) := max r.hi (-r.lo)
lemma absolute {r : Span} (u : r.has x) : low r ≤ |x| ∧ |x| ≤ high r := by
  unfold low high
  refine ⟨max_le (abs_nonneg _) (max_le (u.1.trans (le_abs_self _))
    ((neg_le_neg u.2).trans (neg_le_abs _))),?_⟩
  rw [abs_le];constructor <;> linarith only [u.1,u.2,le_max_left r.hi (-r.lo),le_max_right r.hi (-r.lo)]

#print axioms enclosed
end Five.Tilt18

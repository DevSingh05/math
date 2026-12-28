import SpikePattern
namespace Tetra.Spike

structure Tri (α : Type) where
  x : α
  y : α
  z : α

structure Six (α : Type) where
  x : α
  y : α
  z : α
  u : α
  v : α
  w : α

def Tri.fmap {α β : Type} (f : α → β) (u : Tri α) := Tri.mk (f u.x) (f u.y) (f u.z)
abbrev Net (α : Type) := Tri (Tri α)
def turn {α : Type} (f : Tri α → Tri α) (g : Net α) : Net α :=
  let a := f g.x
  let b := f g.y
  let c := f g.z
  ⟨⟨a.x,b.x,c.x⟩,⟨a.y,b.y,c.y⟩,⟨a.z,b.z,c.z⟩⟩
def mapNet {α β : Type} (f : α → β) (g : Net α) : Net β :=
  Tri.fmap (Tri.fmap f) g

/-- Integer arithmetic modulo X³ - 8 X² + 16 X - 4. -/
structure Cub where
  a : Int
  b : Int
  c : Int

namespace Cub
def ofZ (x : Int) : Cub := ⟨x,0,0⟩
def root : Cub := ⟨0,1,0⟩
def add (u v : Cub) : Cub := ⟨u.a+v.a,u.b+v.b,u.c+v.c⟩
def neg (u : Cub) : Cub := ⟨-u.a,-u.b,-u.c⟩
def sub (u v : Cub) : Cub := ⟨u.a-v.a,u.b-v.b,u.c-v.c⟩
def sc (z : Int) (u : Cub) : Cub := ⟨z*u.a,z*u.b,z*u.c⟩
def mul (u v : Cub) : Cub :=
  let d := u.b*v.c+u.c*v.b
  let e := u.c*v.c
  ⟨u.a*v.a+4*d+32*e,u.a*v.b+u.b*v.a-16*d-124*e,
    u.a*v.c+u.c*v.a+u.b*v.b+8*d+48*e⟩
instance : Add Cub := ⟨add⟩
instance : Mul Cub := ⟨mul⟩
instance : Sub Cub := ⟨sub⟩
instance : Neg Cub := ⟨neg⟩

def den : Int := 100000000000000000000
def low : Int := 29072464056307716077
def lower (u : Cub) : Int :=
  u.a*den*den + u.b*low*den + u.c*low*low -
    |u.b| *den - |u.c| *(2*low+1)
end Cub

def col {α : Type} [Sub α] (W : I → I → α) (j : I) : Tri α :=
  ⟨W 0 j - W 3 j,W 1 j - W 3 j,W 2 j - W 3 j⟩
def columns {α : Type} [Sub α] (W : I → I → α) : Net α :=
  ⟨col W 0,col W 1,col W 2⟩
def sum3 {α : Type} [Add α] (a : Tri α) := a.x+a.y+a.z
def dot3 {α : Type} [Add α] [Mul α] (a b : Tri α) := a.x*b.x+a.y*b.y+a.z*b.z

section
variable {α : Type} [Add α] [Sub α] [Mul α] [Neg α]
def forms (t : Six α) : Tri α :=
   ⟨-t.x-t.y-t.z,
    t.x*t.y+t.y*t.z+t.z*t.x-t.u*t.u-t.v*t.v-t.w*t.w,
    t.x*t.y*t.z+(t.u*t.v*t.w+t.u*t.v*t.w)-t.x*t.u*t.u-t.y*t.v*t.v-t.z*t.w*t.w⟩
end

def intH (a b : Tri Int) (diag : Bool) : Cub :=
  let U : Cub := ⟨6,-2,0⟩
  let V : Cub := ⟨-2,1,0⟩
  let d : Cub := ⟨4,-1,0⟩
  d*(Cub.sc (dot3 a b) U + Cub.sc (sum3 a * sum3 b) V) -
    Cub.sc 64 (if diag then U+V else V)
def intData (A : Net Int) : Six Cub :=
  ⟨intH A.x A.x true,intH A.y A.y true,intH A.z A.z true,
   intH A.y A.z false,intH A.z A.x false,intH A.x A.y false⟩
def invariants (t : Pattern) (a b : Int) :=
  forms (intData (columns (layout 2 a b t)))

def bern (r : Tri Cub) : Tri Cub :=
  ⟨Cub.sc 2 r.x,Cub.sc 4 r.y-r.x-r.z,Cub.sc 2 r.z⟩
def prepare (g : Net Cub) : Net Cub := turn bern (turn bern g)
def cut (hi : Bool) (v : Tri Cub) : Tri Cub :=
  let p : Cub := ⟨4,-2,0⟩
  let q := Cub.root
  let d := p+q
  let m := q*q*v.x + Cub.sc 2 (p*q*v.y) + p*p*v.z
  if hi then ⟨m,d*(q*v.y+p*v.z),d*d*v.z⟩
  else ⟨d*d*v.x,d*(q*v.x+p*v.y),m⟩

def rowOf (t : Pattern) (f : Tri Cub → Cub) (i : Int) : Tri Cub :=
  ⟨f (invariants t i 0),f (invariants t i 1),f (invariants t i 2)⟩
def sample (t : Pattern) (f : Tri Cub → Cub) : Net Cub :=
  ⟨rowOf t f 0,rowOf t f 1,rowOf t f 2⟩

abbrev Pack (α : Type) := Tri (Net α)
def compute (t : Pattern) : Pack Cub :=
  ⟨prepare (sample t Tri.x),prepare (sample t Tri.y),prepare (sample t Tri.z)⟩

abbrev Vec := Tri Int
abbrev Grid := Net Int
abbrev Check := Pack Int
def Vec.ok (v : Vec) : Bool :=
  decide (0 ≤ v.x) && decide (0 ≤ v.y) && decide (0 ≤ v.z)
def Grid.ok (g : Grid) : Bool :=
  Vec.ok g.x && Vec.ok g.y && Vec.ok g.z
def Vec.split (hi : Bool) (r : Vec) : Vec :=
  let m := r.x+2*r.y+r.z
  if hi then ⟨m, 2*(r.y+r.z),4*r.z⟩ else ⟨4*r.x,2*(r.x+r.y),m⟩
def Check.split (hi : Bool) (v : Check) : Check :=
  Tri.fmap (turn (Vec.split hi)) v
def accepts (c : Check) : Bool :=
  Grid.ok c.z || (Grid.ok c.x && Grid.ok c.y)
def verify : Nat → Check → Bool
 | 0, c => accepts c
 | n+1, c => accepts c || (verify n (Check.split false c) && verify n (Check.split true c))

def certify (c : Pack Cub) := verify 20 (Tri.fmap (mapNet Cub.lower) c)
def part (hi : Bool) (c : Pack Cub) := Tri.fmap (turn (cut hi)) c
def both (f : Pack Cub → Bool) (v : Pack Cub) : Bool :=
   f (part false v) && f (part true v)
def test (t : Pattern) := certify (compute t)
def testCut (t : Pattern) := both (both certify) (compute t)
end Tetra.Spike

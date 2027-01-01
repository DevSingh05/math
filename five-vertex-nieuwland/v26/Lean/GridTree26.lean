import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.Basic
/-! Integer data of a simplex certificate. The three coordinates
encode the crossing in the equator and the height below it. -/
namespace Five.Tree26

set_option maxHeartbeats 6500000
set_option maxRecDepth 35000

abbrev Idx := Fin 5
namespace QCalc
abbrev Q (K : Type) := Fin 4 → K
def den (q : Q ℤ) := q 0*q 0+q 1*q 1+q 2*q 2+q 3*q 3
def project (q : Q ℤ) (a : Fin 3 → ℤ) :=
  let twice (x : ℤ) := x+x
  ((q 0*q 0+q 1*q 1-q 2*q 2-q 3*q 3)*a 0+twice (q 1*q 2-q 0*q 3)*a 1+
     twice (q 1*q 3+q 0*q 2)*a 2,
   twice (q 1*q 2+q 0*q 3)*a 0+(q 0*q 0-q 1*q 1+q 2*q 2-q 3*q 3)*a 1+
     twice (q 2*q 3-q 0*q 1)*a 2)
end QCalc

abbrev Dot := Fin 3 → ℤ
abbrev Node := Fin 4 → Dot
abbrev Pt := ℤ × ℤ
def N : ℤ := 167772160000000000
def H : ℤ := 145290690560000000
def L : ℤ := 16777216

def root : Fin 3 → Node :=
  let a : Dot := ![0,0,0]
  let b : Dot := ![N,0,0]
  let c : Dot := ![N/2,H,0]
  let u : Dot := ![0,0,H]
  let v : Dot := ![N,0,H]
  let w : Dot := ![N/2,H,H]
  ![![a,b,c,w],![a,b,v,w],![a,u,v,w]]

def child (p : Node) (i j : Fin 4) : Node :=
  Function.update p i (fun k => (p i k+p j k)/2)

def even (p : Node) (i j : Fin 4) :=
  ∀ k, (p i k+p j k)%2=0
instance (p i j) : Decidable (even p i j) := by unfold even;infer_instance

def place (p : Dot) : Idx → Dot :=
  ![![0,0,0],![N,0,0],![N/2,H,0],![p 0,p 1,-p 2],![p 0,p 1,H-p 2]]

structure Label where
  host : QCalc.Q ℤ
  plug : QCalc.Q ℤ
  shift : Fin 4 → Pt
  path : Idx → Idx
  next : Idx → Idx

def off (p : Node) (v : Label) (a k : Idx) (i : Fin 4) : Pt :=
  let u := QCalc.den v.host
  let w := QCalc.den v.plug
  let g := QCalc.project v.host (place (p i) a)
  let f := QCalc.project v.plug (place (p i) k)
  let c := v.shift i
  (125*w*g.1-126*u*f.1-125*u*w*L*c.1,125*w*g.2-126*u*f.2-125*u*w*L*c.2)

def det (x y : Pt) := x.1*y.2-x.2*y.1
def pair (p : Node) (v : Label) (a b k : Idx) (i j : Fin 4) :=
  0 < det (off p v a k i) (off p v b k j) + det (off p v a k j) (off p v b k i)
instance (p v a b k i j) : Decidable (pair p v a b k i j) := by unfold pair;infer_instance

def good (p : Node) (v : Label) :=
  0<QCalc.den v.host ∧ 0<QCalc.den v.plug ∧
    ∀ a k i j, j ≤ i → pair p v (v.path a) (v.path (v.next a)) k i j
instance (p v) : Decidable (good p v) := by unfold good;infer_instance

inductive Tree where
 | leaf (v : Label)
 | fork (i j : Fin 4) (l r : Tree)

def check (p : Node) : Tree → Bool
  | .leaf v => decide (good p v)
  | .fork i j l r => decide (even p i j) && check (child p i j) l && check (child p j i) r
def done (p : Node) := ∃ t, check p t=true

theorem join (p : Node) (i j : Fin 4) (e : even p i j)
    (a : done (child p i j)) (b : done (child p j i)) : done p := by
  obtain ⟨l,u⟩ := a
  obtain ⟨r,v⟩ := b
  exact ⟨.fork i j l r,by simp [check,e,u,v]⟩
def card (a b c d e f g h x y z t u v w r : ℤ)
    (i j k m n s l o : Idx) : Tree :=
  .leaf ⟨![a,b,c,d],![e,f,g,h],![(x,y),(z,t),(u,v),(w,r)],![i,j,k,m,n],![1,2,s,l,o]⟩
#print axioms join
end Five.Tree26

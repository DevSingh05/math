import SpikeDefs
namespace Tetra.Spike

/-- Six permitted positions among four nonempty rows. -/
inductive Pattern
  | top (i j l a b c : I)
  | pair (i j a b c d : I)
  | middle3 (i j a b c l : I)
  | twins (i a b c d l : I)
  deriving DecidableEq
open Pattern

inductive Block
  | dot (i : I)
  | edge (i j : I)
  | face (i j k : I)
open Block

def slot : Pattern → I → Block
  | top i j l a b c => ![dot i,dot j,dot l,face a b c]
  | pair i j a b c d => ![dot i,dot j,edge a b,edge c d]
  | middle3 i j a b c l => ![dot i,dot j,face a b c,dot l]
  | twins i a b c d l => ![dot i,edge a b,edge c d,dot l]

def legal : Pattern → Bool
  | top _ _ _ a b c | middle3 _ _ a b c _ => decide (a < b ∧ b < c)
  | pair _ _ a b c d | twins _ a b c d _ => decide (a < b ∧ c < d)

def allowed (j : I) : Block → Prop
  | dot a => a=j
  | edge a b => a=j ∨ b=j
  | face a b c => a=j ∨ b=j ∨ c=j

def onSlots (W : I → Row) (t : Pattern) : Prop :=
  ∀ i j, 0 < W i j → allowed j (slot t i)

noncomputable def unit (x : ℝ) := 0 ≤ x ∧ x ≤ 1

variable {α : Type} [CommRing α]
def atom (a j : I) : α := if a=j then 1 else 0
def dotRow (D : α) (a j : I) := D*D*atom a j
def edgeRow (D x : α) (a b j : I) :=
  (D-x)*D*atom a j+x*D*atom b j
def faceRow (D x y : α) (a b c j : I) :=
  (D-x)*D*atom a j+x*(D-y)*atom b j+x*y*atom c j

/-- At D=1 these are the barycentric rows. D=2 gives 4 times
their values on a half-integer grid without any divisions. -/
def layout (D x y : α) : Pattern → I → I → α
 | top i j l a b c => ![dotRow D i,dotRow D j,dotRow D l,faceRow D x y a b c]
 | pair i j a b c d => ![dotRow D i,dotRow D j,edgeRow D x a b,edgeRow D y c d]
 | middle3 i j a b c l => ![dotRow D i,dotRow D j,faceRow D x y a b c,dotRow D l]
 | twins i a b c d l => ![dotRow D i,edgeRow D x a b,edgeRow D y c d,dotRow D l]

noncomputable def chart (t : Pattern) (x y : ℝ) : I → Row := layout 1 x y t

end Tetra.Spike

import Mathlib.Data.List.Basic

/- Five-entry checks for the template lemma.
Lean 4.34.1 with Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.
All lists use one-based values. Input is complete before the removals. -/
namespace PathBlocks

abbrev Word := List Nat
def low : Word := [2,4,5,3,1]
def high : Word := [5,4,1,2,3]
def leftEnd : Word := [2,4,3,1,5]
def rightEnd : Word := [5,1,2,3,4]
def common : Word := [4,5,2,1,3]

def emit : Word → Word → Bool
  | a, [] => a.isEmpty
  | [], _ :: _ => false
  | [a], x :: t => a == x && t.isEmpty
  | a :: b :: r, x :: t =>
      if a == x then emit (b :: r) t
      else if b == x then emit (a :: r) t else false

def minors (p : Word) : List Word :=
  p.map fun x => (p.filter fun y => y != x).map fun y => if y > x then y-1 else y

def separated (a b : Word) : Bool :=
  (minors a).all fun u => (minors b).all fun v => !emit u v

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem allowed :
    emit low leftEnd = true ∧ emit low common = true ∧
    emit high rightEnd = true ∧ emit high common = true := by
  decide +kernel

theorem incompatible :
    separated low rightEnd = true ∧ separated high leftEnd = true := by
  decide +kernel

theorem distinct :
    ((minors low).all fun p => !(minors high).contains p) = true := by
  decide +kernel

#print axioms allowed
#print axioms incompatible
#print axioms distinct
end PathBlocks
